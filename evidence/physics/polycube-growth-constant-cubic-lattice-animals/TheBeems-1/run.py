# SPDX-License-Identifier: Apache-2.0
"""Certified lower bound for the growth constant of fixed polycubes.

A finite automaton that reads the sites of a twisted cylinder (a quotient of
Z^3 in which sites are the integers and the neighbours of t are t+-1, t+-A,
t+-B) is built, audited edge by edge, and a row inequality Q(z)x >= x is
checked on an exact integer grid.  See README.md for the proof.
"""
# Modified from MoistGavin #267557 (4567f4d05edba8646aad091eef0309f2b365b863):
# https://github.com/lefttosolve2/open-math-agents/pull/267557
# MoistGavin adapted code from futurum-dev #227665. The exact integer
# row test was inspired by meowalka's polyhex #260568.
import os
for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction
import json
import resource
import sys
import time
import numpy as np


A = 25                # second step of the cylinder
B = 31                # third step of the cylinder = length of the boundary word
MAX_RUNS = 5          # key layout: label nibbles are reserved for runs 2..MAX_RUNS
SCORE_DEFAULT = 17    # proposal: limit contacts + 2*runs by partition
SCORE_TWO_BLOCKS = 18
SCORE_ONE_BLOCK = 19
STEPS = 72            # power iterations of the proposal
CLAIM_LO = "7.378968"  # certified lower end
PUBLISHED_HI = "9.3835"   # Barequet and Shalah, Algorithmica 84 (2022)
U64 = np.uint64


def label_bits(b):
    """Soundness-critical. Bits reserved for the labels of runs 2, 3, ..., min((b+1)//2, MAX_RUNS)."""
    return 4 * (min((b + 1) // 2, MAX_RUNS) - 1)


# ---------------------------------------------------------------------------
# Soundness-critical definitions: what a key means and what one step does.
def decode_blocks(keys, b, run_limit, shift):
    """Return the literal contact bitsets, in increasing order of label.

    The high bits encode occupied positions, oldest first at bit zero.
    The first run has label 1; successive low nibbles encode the other
    labels. A run contributes all its sites to its label's bitset.
    """
    m = keys >> np.uint64(shift)
    if np.any(m >> np.uint64(b)):
        raise ValueError("occupied position outside the boundary")
    remaining = m.astype(np.uint32 if b < 32 else np.uint64)
    fields = keys & np.uint64((1 << shift) - 1)
    label = np.ones(len(keys), dtype=np.uint8)
    blocks = np.zeros((run_limit + 1, len(keys)), dtype=remaining.dtype)
    col = np.arange(len(keys), dtype=np.intp)
    for _ in range(run_limit):
        # Isolate the first occupied position and the first vacancy after it.
        # Their difference selects every position of the intervening run.
        first = remaining & -remaining
        vacancy = ~remaining & -first
        end = vacancy & -vacancy
        run = end - first
        if np.any((first != 0) & ((label == 0) | (label > run_limit))):
            raise ValueError("invalid run label")
        blocks[np.where(first != 0, label, 0), col] |= run
        remaining ^= run
        label = (fields & np.uint64(15)).astype(np.uint8)
        fields >>= np.uint64(4)
    if np.any(remaining):
        raise ValueError("too many runs")
    return blocks[1:]


def exact_blocks(source, choice, a, b):
    """Join via positions 0, b-a, b-1, then shift the surviving contacts."""
    shifted = source >> 1
    singleton = source == 1
    if not choice:
        return shifted, ~singleton.any(axis=0)
    neighbours = (1 << (b - 1)) | (1 << (b - a)) | 1
    joining = (source & neighbours) != 0
    joined = np.bitwise_or.reduce(np.where(joining, shifted, 0), axis=0)
    joined |= 1 << (b - 1)
    blocks = np.concatenate((np.where(joining, 0, shifted), joined[None, :]))
    return blocks, ~(singleton & ~joining).any(axis=0)


# ---------------------------------------------------------------------------
# Proposal. Nothing below this line and above `check_ids` is trusted: it only
# produces the arrays (keys, successor IDs, vector) that are checked later.
# The proposal table is indexed by a restricted-growth word on occupied runs.
# This compresses the search only. Before the independent audit, expand the
# proposed states to the ordinary mask and nibbles read by decode_blocks().
W = [()]
for nrun in range(MAX_RUNS + 1):
    W += [row + (k,) for row in W if len(row) == nrun
          for k in range(1, max(row, default=0) + 2)]
NUMBER = {w:i for i,w in enumerate(W)}
PACKED = np.array([sum(t << (4*j) for j,t in enumerate(w[1:])) for w in W],
                  dtype=np.uint64)
RID_BITS = 10
if len(W) > (1 << RID_BITS):
    raise ValueError("increase run index width")


def canonical(row):
    seen = {}
    return NUMBER[tuple(seen.setdefault(c, len(seen)+1) for c in row)]


def rules():
    # t[oldest occupied, oldest run lost, newest occupied,
    #   run number of middle contact or 0, run word].
    t = np.zeros((2, 2, 2, MAX_RUNS+1, len(W)), np.uint16)
    empty = np.zeros((2,len(W)), np.uint16)
    lengths = np.array([len(w) for w in W], np.uint8)
    erase = np.zeros((MAX_RUNS+1,len(W)), np.uint16)
    for i,row in enumerate(W[1:], 1):
        for j,c in enumerate(row):
            if row.count(c)>1:
                erase[j,i] = canonical(row[:j]+row[j+1:])
        if len(row)>MAX_RUNS:
            continue
        empty[0,i] = i
        empty[1,i] = erase[0,i]
        for first in (0,1):
            for drop in range(first+1):
                for last in (0,1):
                    for mid in range(len(row)+1):
                        joined = set()
                        if first: joined.add(row[0])
                        if last: joined.add(row[-1])
                        if mid: joined.add(row[mid-1])
                        new = tuple(0 if c in joined else c for c in row[drop:])
                        if not last:
                            new += (0,)
                        t[first,drop,last,mid,i] = canonical(new)
    return t, empty, lengths, erase


OCC, VAC, LENGTH, ERASE = rules()
SCORE_LIMIT = np.array([
    SCORE_ONE_BLOCK if max(row, default=0) == 1
    else SCORE_TWO_BLOCKS if len(row) <= 4 and max(row, default=0) == 2
    else SCORE_DEFAULT
    for row in W
], dtype=np.uint8)


def starts(m):
    return m & ~(m << 1)


def keep_selected(m, ids):
    # A single insertion raises the score by at most three. It can
    # also lower the limit by two. Trimming never lowers the limit.
    # If there are too many runs, erase a redundant singleton first.
    for _ in range(1 + 3 + SCORE_ONE_BLOCK - SCORE_DEFAULT):
        runs = LENGTH[ids]
        over = np.flatnonzero((runs > MAX_RUNS) | (np.bitwise_count(m) + 2*runs > SCORE_LIMIT[ids]))
        if not len(over):
            break
        x = m[over]
        r = ids[over]
        must_erase_run = runs[over] > MAX_RUNS
        candidates = starts(x)
        unfilled = np.ones(len(over), bool)
        for j in range(MAX_RUNS+1):
            first = candidates & -candidates
            longer = (first & (x >> 1)) != 0
            single = ERASE[j,r]
            take = unfilled & np.where(longer, ~must_erase_run, single != 0)
            x[take] ^= first[take]
            r = np.where(take & ~longer, single, r)
            unfilled &= ~take
            if not unfilled.any():
                break
            candidates ^= first
        m[over] = np.where(unfilled, 0, x)
        ids[over] = np.where(unfilled, 0, r)
    if np.any((LENGTH[ids] > MAX_RUNS) | (np.bitwise_count(m) + 2*LENGTH[ids] > SCORE_LIMIT[ids])):
        raise ValueError("unfinished trimming")
    return m, ids


def images(keys, a, b):
    mask = keys >> RID_BITS
    ids = (keys & ((1<<RID_BITS)-1)).astype(np.uint16)
    first = (mask & 1).astype(np.uint8)
    drop = ((mask & 3) == 1).astype(np.uint8)
    last = (mask >> (b-1)).astype(np.uint8)
    mid = np.bitwise_count(starts(mask) & ((2 << (b-a))-1))
    mid *= ((mask >> (b-a)) & 1).astype(np.uint8)
    free = VAC[drop,ids]
    vacant = np.where(free!=0, ((mask>>1)<<RID_BITS) | free, U64(0))
    occupied = OCC[first,drop,last,mid,ids]
    newmask = (mask>>1) | (1 << (b-1))
    newmask, occupied = keep_selected(newmask, occupied)
    return vacant, (newmask << RID_BITS) | occupied


def absent(keys, table):
    """Proposal. The entries of keys that do not occur in the sorted array table."""
    if not len(table):
        return keys
    at = np.minimum(np.searchsorted(table, keys), len(table) - 1)
    return keys[table[at] != keys]


def merge(known, extra):
    """Proposal. Sorted union of two disjoint sorted arrays."""
    place = np.searchsorted(known, extra) + np.arange(len(extra))
    merged = np.empty(len(known) + len(extra), np.uint64)
    old = np.ones(len(merged), bool)
    old[place] = False
    merged[place] = extra
    merged[old] = known
    return merged


def propose_graph(a, b, chunk=1 << 16):
    """Proposal. Breadth-first closure of the seed under the trimmed update, then the edge table."""
    shift = RID_BITS
    seed_key = np.array([(1 << (b - 1 + shift)) | 1], np.uint64)
    known = seed_key.copy()             # large sorted array, rebuilt rarely
    recent = np.empty(0, np.uint64)     # small sorted array of states found since the last rebuild
    frontier = seed_key
    while len(frontier):
        parts = []
        for i in range(0, len(frontier), 16 * chunk):
            part = np.concatenate([key for j in range(i, min(i + 16 * chunk, len(frontier)), chunk)
                                   for key in images(frontier[j:j + chunk], a, b)])
            part = absent(absent(np.unique(part), known), recent)
            parts.append(part[part != 0])
        fresh = np.unique(np.concatenate(parts))
        del parts, part
        frontier = fresh
        recent = merge(recent, frontier)
        if 4 * len(recent) > len(known):
            known = merge(known, recent)
            recent = np.empty(0, np.uint64)
    known = merge(known, recent)
    del recent
    n = len(known) + 1
    if n >= 2**31:
        raise ValueError("ID overflow")
    table = np.concatenate((np.zeros(1, np.uint64), known))     # ID 0 = sink = key 0
    del known, frontier
    s = np.zeros((2, n), np.int32)
    for i in range(1, n, chunk):
        for q, key in enumerate(images(table[i:i + chunk], a, b)):
            s[q, i:i + chunk] = np.searchsorted(table, key)     # key 0 is found at ID 0
    seed = int(np.searchsorted(table, seed_key[0]))
    firsts = np.array([1 << (j + shift) for j in range(b)], np.uint64)
    cuts = np.append(np.searchsorted(table, firsts), n).astype(np.int64)
    for i in range(0,n,chunk):
        sl = slice(i,min(i+chunk,n))
        keys = table[sl]
        table[sl] = ((keys >> shift) << label_bits(b)) | PACKED[keys & ((1<<shift)-1)]
    return table, s, seed, cuts


def iterate(s, seed, cuts, iters):
    """Proposal. Power iteration for sum_j E^j B, in band order."""
    x = np.ones(s.shape[1], np.float32)
    x[0] = 0
    y = x.copy()
    spans = [slice(i, min(i + 131072, hi)) for lo, hi in zip(cuts[:-1], cuts[1:])
             for i in range(lo, hi, 131072)]
    for _ in range(iters):
        for sl in spans:
            y[sl] = x[s[1, sl]] + y[s[0, sl]]
        estimate = float(y[seed])
        y /= estimate
        x, y = y, x
    return x, estimate


# ---------------------------------------------------------------------------
# Soundness-critical checks of the final arrays.
def check_ids(s, n, seed):
    """Soundness-critical. Validate the two deterministic choices and the absorbing sink."""
    if (not 2 <= n < 2**31 or s.shape != (2, n) or s.dtype.kind not in "iu"
            or not 0 < seed < n or s.min() < 0 or s.max() >= n or np.any(s[:, 0])):
        raise ValueError("invalid successor IDs, seed or sink")


def audit(table, s, seed, a, b):
    """Soundness-critical audit of both literal boundary updates for every live state."""
    n = s.shape[1]
    run_limit = min((b + 1) // 2, MAX_RUNS)
    shift = label_bits(b)
    check_ids(s, n, seed)
    if (not 1 < a < b or not 3 <= b <= 40 or shift + b > 64
            or table.dtype != np.uint64 or table.shape != (n,)):
        raise ValueError("encoding range")
    initial = decode_blocks(table[np.array([0, seed])], b, run_limit, shift)
    if initial[:, 0].any() or np.bitwise_or.reduce(initial[:, 1]) != 1 << (b - 1):
        raise ValueError("seed or sink word")

    checked = 0
    for i in range(1, n, 32768):
        sl = slice(i, min(i + 32768, n))
        source = decode_blocks(table[sl], b, run_limit, shift)
        if not source.any(axis=0).all():
            raise ValueError("invalid source word")
        for choice in (0, 1):
            exact, legal = exact_blocks(source, choice, a, b)
            targets = s[choice, sl]
            live = targets != 0
            if np.any(live & ~legal):
                raise ValueError("edge survives illegal update")
            dest = decode_blocks(table[targets[live]], b, run_limit, shift)
            exact = exact[:, live]
            # Each retained block must be a subset of some exact output block.
            # In particular no retained bit can be absent from the exact output.
            for block in dest:
                if not ((block & ~exact) == 0).any(axis=0).all():
                    raise ValueError("invented contact or connection")
            # Every exact output block still needs a representative.
            retained = np.bitwise_or.reduce(dest, axis=0)
            if np.any((exact != 0) & ((exact & retained) == 0)):
                raise ValueError("lost exact block")
            checked += sl.stop - sl.start
    if checked != 2 * (n - 1):
        raise ValueError("incomplete audit")
    return checked


def verify(x, s, b, seed, rate, cuts):
    """Verify a rational subeigenvector using only integers."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (cuts.shape != (b+1,) or cuts[0] != 1 or cuts[-1] != n
            or np.any(cuts[:-1] > cuts[1:])):
        raise ValueError("bands must cover every live state")
    if x.shape != (n,) or x.dtype != np.float32:
        raise ValueError("witness shape")
    # The 32-bit patterns define exact weights m * 2**(e-150).
    raw = x.view(np.uint32)
    if raw[0] or not raw[seed] or int(raw.max()) >= 255 << 23:
        raise ValueError("invalid witness bits")
    p,q = rate.numerator,rate.denominator
    shift = 16
    if not (0 < q < p and (p << (24+shift)) < (1<<63)):
        raise ValueError("coefficient size")

    def parts(ids):
        bits = raw[ids]
        e = (bits >> 23).astype(np.int16)
        m = ((bits & 0x7fffff) + ((e!=0).astype(np.uint32)<<23)).astype(np.uint64)
        return m, np.maximum(e, 1)

    def deduct(remaining, exponent, factor, ids):
        # Each contribution is rounded down in row units and capped
        # at what remains. The cap is applied before the left shift.
        m, e = parts(ids)
        diff = e - exponent + shift
        right = np.minimum(63, np.maximum(0,-diff)).astype(np.uint64)
        left = np.minimum(63, np.maximum(0,diff)).astype(np.uint64)
        v = (m * factor) >> right
        enough = v > (remaining >> left)
        v[enough] = 0
        return np.where(enough, U64(0), remaining - (v << left))

    full = 0
    for lo,hi in zip(cuts[:-1],cuts[1:]):
        for i in range(lo,hi,65536):
            sl = slice(i,min(i+65536,hi))
            empty = s[0,sl]
            if np.any(empty>=lo):
                raise ValueError("vacancy did not decrease band")
            m,e = parts(sl)
            target = (p*m) << shift
            first = deduct(target,e,q,s[1,sl])
            need = deduct(first,e,p,empty) != 0
            if not need.any():
                continue
            remain, ex, ids = first[need], e[need], empty[need]
            full += len(ids)
            for _ in range(b-1):
                remain = deduct(remain,ex,q,s[1,ids])
                if not remain.any():
                    break
                ids = s[0,ids]
            if remain.any():
                raise ArithmeticError("row certificate failed")
    return full


def main():
    """Soundness-critical orchestration. Audit the graph and verify the row test before printing."""
    start = time.perf_counter()
    table, s, seed, cuts = propose_graph(A, B)
    for array in (table, s, cuts):
        array.setflags(write=False)
    print("live states", s.shape[1] - 1, "setup seconds", time.perf_counter() - start,
          file=sys.stderr)
    checked = audit(table, s, seed, A, B)
    del table
    print("audited state/choice pairs", checked, "at seconds", time.perf_counter() - start,
          file=sys.stderr)
    x, estimate = iterate(s, seed, cuts, STEPS)
    print("approximate rate", estimate, "at seconds", time.perf_counter() - start, file=sys.stderr)
    long_rows = verify(x, s, B, seed, Fraction(CLAIM_LO), cuts)
    if not Fraction(CLAIM_LO) < Fraction(PUBLISHED_HI):
        raise ValueError("empty interval")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print("verified", CLAIM_LO, "expanded rows", long_rows, "seconds",
          time.perf_counter() - start, "peak RSS bytes", peak, file=sys.stderr)
    print(json.dumps({"interval": [CLAIM_LO, PUBLISHED_HI]}))


if __name__ == "__main__":
    main()
