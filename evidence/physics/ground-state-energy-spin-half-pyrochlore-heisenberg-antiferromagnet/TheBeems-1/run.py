# SPDX-License-Identifier: Apache-2.0
# Adapted by TheBeems with Codex from green87945 PR 262964.
# Retune the ring spaces, iterate the pair vectors, group limb products,
# allow enhanced pairs and certify every spectator set by star deletion.
# Adapted by green87945 with Codex from lukisp2 PR 240208. Changes include
# joint ring optimization, weighted pair polar steps, and a new graph bound
# with vertex-dependent pair factors and exact fractional comparisons.
# Adapted from laurilehtinen/open-math-agents PR 237283 (Apache-2.0).
# Changes by lukisp2 with Codex: larger SU(2) spaces, higher dyadic precision,
# 19-bit exact limbs, and earlier release of discovery intermediates.
"""Certified thermodynamic ground-state energy enclosure for the spin-1/2
Heisenberg antiferromagnet on the pyrochlore lattice (J = 1).

Method summary:
  - Lower endpoint (-9/16): exact 7-spin weighted hourglass decomposition
    (weight 1 on the 6 inner bonds, weight 1/3 on the 6 outer bonds),
    evaluated algebraically in exact rational arithmetic by angular-momentum
    addition.
  - Upper endpoint: exact variational Rayleigh-Ritz bound on the infinite
    pyrochlore lattice from a 2-capacity (b = 2) orthogonal-label subgraph
    state built over a verified 48-site (2-ring) periodic tiling of 24-spin
    four-hexagon rings.
      1. Exact 48-site periodic tiling verified in integer coordinates:
         both 24-spin rings are isomorphic to the canonical 40-bond ring,
         all sites have total pyrochlore degree 6, and every ring has 12
         distinct neighbor rings (4 single-UP, 4 double-DN, 4 single-DN),
         forming a simple 12-regular graph with no parallel edges.
      2. Exact SU(2)-pure 12-spin dimer subspace (S = 0, 1, 2) built from
         exact {-1, 0, +1} non-crossing valence-bond bases of ker(S^+_12),
         verified identically in exact int64 arithmetic (S^+ V = 0), and
         orthonormalized via exact mpmath.iv Cholesky.
      3. Exact Wigner 6j coupled 24-spin ring sectors (S_tot = 0, 1, 2),
         guaranteeing algebraic SU(2) purity for all 377 local ring states
         (vacuum, 16 single-link triplet tags, and 120 x 3 two-link pair
         states across J = 0, 1, 2).
      4. Integer and interval evaluation of all Gram, Hamiltonian,
         and spin-transition matrices via certified dyadic operator splitting,
         exact integer limb multiplication, and certified Cauchy-Schwarz /
         Frobenius residual bounds, followed by mpmath.iv Cholesky
         orthonormalization.
      5. Rigorous thermodynamic upper bound for the simple-graph b = 2 state
         via conditional bounds for insertion of one or two half-edges on any
         finite L x L x L open supercell box as L -> infinity.
"""
import os

for _var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_var] = "1"

import gc
import itertools
import json
import math
import sys
import time
from fractions import Fraction
import mpmath
import numpy as np

mpmath.mp.dps = 35
mpmath.iv.dps = 30
IV = mpmath.iv


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ==============================================================================
# 1. LOWER ENDPOINT: EXACT 7-SPIN WEIGHTED HOURGLASS (-9/16)
# ==============================================================================
def certify_hourglass_lower():
    """Exact algebraic proof of e0 >= -9/16 via the 7-spin weighted hourglass."""
    w = Fraction(1, 3)
    min_ev = None
    for s2_a in (1, 3):
        for s2_b in (1, 3):
            sa = Fraction(s2_a, 2)
            sb = Fraction(s2_b, 2)
            outer = (w / 2) * (sa * (sa + 1) + sb * (sb + 1) - Fraction(9, 2))
            for sab_int in range(abs(s2_a - s2_b) // 2, (s2_a + s2_b) // 2 + 1):
                sab = Fraction(sab_int)
                for s2_tot in (abs(2 * sab_int - 1), 2 * sab_int + 1):
                    st = Fraction(s2_tot, 2)
                    inner = Fraction(1, 2) * (st * (st + 1) - Fraction(3, 4) - sab * (sab + 1))
                    ev = inner + outer
                    if min_ev is None or ev < min_ev:
                        min_ev = ev
    e_lo = min_ev / (2 * (1 + w))
    assert e_lo == Fraction(-9, 16)
    return e_lo


# ==============================================================================
# 2. EXACT 48-SITE 2-RING PYROCHLORE TILING VERIFICATION (PURE INTEGER)
# ==============================================================================
PERIODS = (
    (4, 6, 2),
    (4, 0, 4),
    (12, 12, 0),
)

RINGS_48 = (
    (
        (-2, 1, -1), (-2, 2, 0), (-1, 2, 1), (0, 1, 1), (0, 0, 0), (-1, 0, -1),
        (1, 0, 1), (1, 1, 0), (2, 2, 0), (3, 2, 1), (3, 1, 2), (2, 0, 2),
        (-2, 3, 1), (-2, 4, 2), (-1, 5, 2), (0, 5, 1), (0, 4, 0), (-1, 3, 0),
        (1, 4, 1), (1, 5, 0), (2, 5, -1), (3, 4, -1), (3, 3, 0), (2, 3, 1),
    ),
    (
        (7, 6, 1), (8, 6, 2), (9, 7, 2), (9, 8, 1), (8, 8, 0), (7, 7, 0),
        (9, 9, 0), (8, 9, 1), (8, 10, 2), (9, 11, 2), (10, 11, 1), (10, 10, 0),
        (9, 6, 3), (10, 6, 4), (10, 7, 5), (9, 8, 5), (8, 8, 4), (8, 7, 3),
        (9, 9, 4), (8, 9, 5), (7, 10, 5), (7, 11, 4), (8, 11, 3), (9, 10, 3),
    ),
)

CANON_BONDS = tuple(sorted({
    (min(u, v), max(u, v))
    for base in (0, 6, 12, 18)
    for k in range(6)
    for u, v in ((base + k, base + (k + 1) % 6),)
} | {
    (min(u, v), max(u, v))
    for p1, p2 in (((3, 4), (6, 7)), ((15, 16), (18, 19)), ((1, 2), (12, 17)), ((8, 9), (22, 23)))
    for u in p1
    for v in p2
}))


def is_pyrochlore_site(p):
    b = (p[0] & 1, p[1] & 1, p[2] & 1)
    if b not in ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)):
        return False
    r0, r1, r2 = p[0] - b[0], p[1] - b[1], p[2] - b[2]
    return ((r0 // 2) + (r1 // 2) + (r2 // 2)) % 2 == 0


def det3_int(m):
    a, b, c = m
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def adjugate3_int(m):
    t = [[m[r][c] for r in range(3)] for c in range(3)]
    adj = [[0] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rows = [i for i in range(3) if i != r]
            cols = [j for j in range(3) if j != c]
            minor = t[rows[0]][cols[0]] * t[rows[1]][cols[1]] - t[rows[0]][cols[1]] * t[rows[1]][cols[0]]
            adj[c][r] = minor if (r + c) % 2 == 0 else -minor
    return adj


def verify_tiling_and_extract_links():
    det = det3_int(PERIODS)
    assert abs(det) == 192
    for v in PERIODS:
        assert all(c % 2 == 0 for c in v) and ((v[0] + v[1] + v[2]) // 2) % 2 == 0
    adj_t = adjugate3_int(PERIODS)
    for r in range(3):
        for k in range(3):
            assert sum(adj_t[r][c] * PERIODS[k][c] for c in range(3)) == (det if r == k else 0)
    sign_det = 1 if det > 0 else -1
    abs_det = abs(det)

    def mod_cell(p):
        num = [sum(adj_t[r][c] * p[c] for c in range(3)) * sign_det for r in range(3)]
        k = [n // abs_det for n in num]
        return tuple(p[c] - sum(k[r] * PERIODS[r][c] for r in range(3)) for c in range(3))

    all_mod = set()
    for ring in RINGS_48:
        assert len(ring) == 24
        for p in ring:
            assert is_pyrochlore_site(p)
            mp = mod_cell(p)
            assert mp not in all_mod
            all_mod.add(mp)
        bnds = tuple(sorted(
            (i, j)
            for i in range(24)
            for j in range(i + 1, 24)
            if sum((ring[i][d] - ring[j][d]) ** 2 for d in range(3)) == 2
        ))
        assert bnds == CANON_BONDS
    assert len(all_mod) == 48

    max_diff = [
        max(abs(p[c] - q[c]) for r1 in RINGS_48 for p in r1 for r2 in RINGS_48 for q in r2) + 2
        for c in range(3)
    ]
    shift_box = max(
        (sum(abs(adj_t[r][c]) * max_diff[c] for c in range(3)) + abs_det - 1) // abs_det
        for r in range(3)
    )

    undir_links = []
    inc_by_ring = [[], []]
    for a in (0, 1):
        for sh in itertools.product(range(-shift_box, shift_box + 1), repeat=3):
            off = tuple(sum(sh[r] * PERIODS[r][c] for r in range(3)) for c in range(3))
            for b in (0, 1):
                if (sh, b) <= ((0, 0, 0), a):
                    continue
                copy = [tuple(q[c] + off[c] for c in range(3)) for q in RINGS_48[b]]
                bnds = [
                    (i, j)
                    for i in range(24)
                    for j in range(24)
                    if sum((RINGS_48[a][i][c] - copy[j][c]) ** 2 for c in range(3)) == 2
                ]
                if not bnds:
                    continue
                adj_m = {}
                for i, j in bnds:
                    adj_m.setdefault(i, set()).add(j)
                seen = set()
                contacts = []
                for i in sorted(adj_m):
                    if i in seen:
                        continue
                    assert len(adj_m[i]) == 2
                    partners = [k for k in adj_m if k != i and adj_m[k] == adj_m[i]]
                    assert len(partners) == 1
                    j2 = partners[0]
                    assert (min(i, j2), max(i, j2)) in CANON_BONDS
                    other_pair = tuple(sorted(adj_m[i]))
                    assert other_pair in CANON_BONDS
                    seen.add(i)
                    seen.add(j2)
                    contacts.append((tuple(sorted((i, j2))), other_pair))
                assert len(bnds) == 4 * len(contacts)
                contacts.sort()
                lid = len(undir_links)
                undir_links.append((a, b, sh, tuple(contacts)))
                inc_by_ring[a].append((lid, 0, tuple(contacts)))
                inc_by_ring[b].append((lid, 1, tuple((y, x) for x, y in contacts)))

    assert len(undir_links) == 12
    canon_ends = sorted(
        {x for lid in range(12) for x, y in undir_links[lid][3]}
        | {y for lid in range(12) for x, y in undir_links[lid][3]}
    )
    assert len(canon_ends) == 16
    for a in (0, 1):
        assert len(inc_by_ring[a]) == 12
        nbrs = set()
        used_ends = []
        for lid, side, cs in inc_by_ring[a]:
            la, lb, lsh, _ = undir_links[lid]
            nbr = (lb, lsh) if side == 0 else (la, tuple(-x for x in lsh))
            assert nbr != (a, (0, 0, 0)) and nbr not in nbrs
            nbrs.add(nbr)
            for x, _ in cs:
                used_ends.append(x)
        assert sorted(used_ends) == canon_ends
        for i in range(24):
            deg = sum(i in e for e in CANON_BONDS) + 2 * sum(i in end for end in used_ends)
            assert deg == 6

    return canon_ends, undir_links, inc_by_ring


# ==============================================================================
# 3. EXACT INTEGER LIMB MATMUL & FAST CERTIFIED DYADIC-INTERVAL ARITHMETIC
# ==============================================================================
# Representation of a certified matrix M:
#   DMat = (M_int: int64 array, exp2: int, rad: float64 array >= 0)
#   meaning EVERY true entry M[i, j] lies in [M_int[i, j] * 2^exp2 - rad[i, j],
#                                             M_int[i, j] * 2^exp2 + rad[i, j]].
# All products of M_int use 100% EXACT integer limb multiplication (sum <= 2^51 < 2^53).
# All radius upper bounds use conservative upward rounding (factor 1 + 1e-11 + 1e-300).

UP_PAD = 1.0 + 1e-10


def _split_centered(X, limb_bits=19):
    mask = (1 << limb_bits) - 1
    half = 1 << (limb_bits - 1)
    if X.size == 0 or int(np.max(np.abs(X))) == 0:
        return [np.zeros(X.shape, dtype=np.float64)]
    limbs = []
    cur = X.copy()
    while True:
        if int(np.max(np.abs(cur))) <= (1 << limb_bits):
            limbs.append(cur.astype(np.float64))
            break
        lo = cur & mask
        adj = (lo >= half).astype(np.int64)
        lo = lo - (adj << limb_bits)
        limbs.append(lo.astype(np.float64))
        cur = (cur >> limb_bits) + adj
    return limbs


def exact_int_matmul_i64(A, B, limb_bits=19, chunk_n=2048):
    """Exact int64 matrix product A @ B when certified < 2^61 (chunked along columns of B for low RAM)."""
    m, k = A.shape
    k2, n = B.shape
    assert k == k2 and A.dtype == np.int64 and B.dtype in (np.int32, np.int64)
    max_a = int(np.max(np.abs(A))) if A.size else 0
    max_b = int(np.max(np.abs(B))) if B.size else 0
    if max_a == 0 or max_b == 0:
        return np.zeros((m, n), dtype=np.int64)
    if k * max_a * max_b >= (1 << 61):
        raise OverflowError(f"int64 overflow risk: {k}*{max_a}*{max_b}")
    assert k * (1 << (2 * limb_bits)) < (1 << 52)
    Al = _split_centered(A, limb_bits)
    acc = np.zeros((m, n), dtype=np.int64)
    for c0 in range(0, n, chunk_n):
        c1 = min(n, c0 + chunk_n)
        Bc = np.ascontiguousarray(B[:, c0:c1], dtype=np.int64)
        Bl = _split_centered(Bc, limb_bits)
        del Bc
        sub = acc[:, c0:c1]
        for ia, al in enumerate(Al):
            for ib, bl in enumerate(Bl):
                P = al @ bl
                if not np.all(P == np.rint(P)):
                    raise ArithmeticError("Non-integer limb product!")
                sub += P.astype(np.int64) << (limb_bits * (ia + ib))
    return acc


def exact_int_matmul_to_obj(A, B, limb_bits=19, gram=False, chunk_k=4096):
    """100% exact arbitrary-precision integer matrix product A @ B (list of lists of Python ints).
    Chunked along the inner dimension k to limit temporary storage.
    If gram=True, computes A @ A.T while splitting A only once."""
    m, k = A.shape
    if gram:
        n = m
        assert A.dtype in (np.int32, np.int64)
    else:
        k2, n = B.shape
        assert k == k2 and A.dtype in (np.int32, np.int64) and B.dtype in (np.int32, np.int64)
    # Sum all products with the same shift in native signed integers.
    # A shift may arise multiple times in one chunk. Bound the total
    # number of contributing scalar products separately for each shift.
    grouped, counts = {}, {}
    res = [[0] * n for _ in range(m)]
    for k0 in range(0, k, chunk_k):
        k1 = min(k, k0 + chunk_k)
        assert (k1 - k0) * (1 << (2 * limb_bits)) < (1 << 52)
        Ac = np.ascontiguousarray(A[:, k0:k1], dtype=np.int64)
        Al = _split_centered(Ac, limb_bits)
        del Ac
        if gram:
            Bl = [al.T for al in Al]
        else:
            Bc = np.ascontiguousarray(B[k0:k1, :], dtype=np.int64)
            Bl = _split_centered(Bc, limb_bits)
            del Bc
        for ia, al in enumerate(Al):
            for ib, bl in enumerate(Bl):
                P = al @ bl
                if not np.all(P == np.rint(P)):
                    raise ArithmeticError("Non-integer limb product!")
                sh = limb_bits * (ia + ib)
                counts[sh] = counts.get(sh, 0) + (k1 - k0)
                assert counts[sh] * (1 << (2*limb_bits)) < (1 << 62)
                if sh in grouped:
                    grouped[sh] += P.astype(np.int64)
                else:
                    grouped[sh] = P.astype(np.int64)
    res = [[0] * n for _ in range(m)]
    for sh, part in grouped.items():
        for row, add in zip(res, part.tolist()):
            for j, v in enumerate(add):
                row[j] += v << sh
    return res


def exact_int_matmul_to_dmat(A, B, out_bits=28, limb_bits=19):
    """Exact integer product A @ B compressed into a certified DMat (M_int, exp2, rad)
    by exact integer right-shift with certified truncation error <= 2^(exp2 - 1)."""
    P_obj = exact_int_matmul_to_obj(A, B, limb_bits=limb_bits)
    m, n = len(P_obj), len(P_obj[0])
    max_abs = max((abs(x) for row in P_obj for x in row), default=0)
    if max_abs == 0:
        return np.zeros((m, n), dtype=np.int64), 0, np.zeros((m, n), dtype=np.float64)
    top_bit = max_abs.bit_length()
    sh = max(0, top_bit - out_bits)
    M_int = np.zeros((m, n), dtype=np.int64)
    rad = np.zeros((m, n), dtype=np.float64)
    if sh == 0:
        for i in range(m):
            for j in range(n):
                M_int[i, j] = P_obj[i][j]
    else:
        half = 1 << (sh - 1)
        for i in range(m):
            row = P_obj[i]
            for j in range(n):
                x = row[j]
                q = (x + half) >> sh
                rem = abs(x - (q << sh))
                M_int[i, j] = q
                rad[i, j] = float(rem) * UP_PAD if rem else 0.0
    return M_int, sh, rad


def iv_to_dmat(M_iv, bits=34):
    """Convert mpmath.iv matrix (list of lists) into certified DMat (M_int, exp2, rad)."""
    m, n = len(M_iv), len(M_iv[0])
    max_v = 0.0
    for i in range(m):
        row = M_iv[i]
        for j in range(n):
            v = max(abs(float(row[j].a)), abs(float(row[j].b)))
            if v > max_v:
                max_v = v
    if max_v == 0.0:
        assert all(x.a == 0 and x.b == 0 for row in M_iv for x in row)
        return np.zeros((m, n), dtype=np.int64), 0, np.zeros((m, n), dtype=np.float64)
    e = int(math.ceil(math.log2(max_v))) + 1
    exp2 = e - bits  # M ~ M_int * 2^exp2
    sh_f = mpmath.ldexp(mpmath.mpf(1), -exp2)
    inv_s = IV.mpf(mpmath.ldexp(mpmath.mpf(1), exp2))
    M_int = np.zeros((m, n), dtype=np.int64)
    rad = np.zeros((m, n), dtype=np.float64)
    for i in range(m):
        row = M_iv[i]
        for j in range(n):
            x = row[j]
            q = int(mpmath.nint(x.mid * sh_f))
            M_int[i, j] = q
            d = x - IV.mpf(q) * inv_s
            r = max(abs(float(d.a)), abs(float(d.b)))
            rad[i, j] = r * UP_PAD + 1e-300
    return M_int, exp2, rad


def dmat_transpose(D):
    M_int, exp2, rad = D
    return np.ascontiguousarray(M_int.T), exp2, np.ascontiguousarray(rad.T)


def dmat_matmul(DA, DB, out_bits=28):
    """Certified matrix product DA @ DB -> DMat using exact integer limb matmul +
    conservative vectorized radius propagation! Integer midpoint products with bounded rounding, ~1 ms for 135x135."""
    Ai, eA, rA = DA
    Bi, eB, rB = DB
    Pi, shP, rP = exact_int_matmul_to_dmat(Ai, Bi, out_bits=out_bits)
    exp2 = eA + eB + shP
    # Scale rP by 2^(eA + eB)!
    sc_AB = math.ldexp(1.0, eA + eB)
    sc_A = math.ldexp(1.0, eA)
    sc_B = math.ldexp(1.0, eB)
    # Conservative upper bound on |A_mid| and |B_mid| in float64 (padded by UP_PAD)!
    absA = np.abs(Ai.astype(np.float64)) * (sc_A * UP_PAD)
    absB = np.abs(Bi.astype(np.float64)) * (sc_B * UP_PAD)
    # Certified upper bound on |(Ai*2^eA + dA)(Bi*2^eB + dB) - Pi*2^exp2|!
    # Every term >= 0; multiply final sum by UP_PAD^2 to cover float64 rounding in radius accumulation!
    k = Ai.shape[1]
    rad_pad = 1.0 + 1e-9 * max(1, k)
    rad = (rP * sc_AB + (rA @ absB) + (absA @ rB) + (rA @ rB)) * rad_pad + 1e-300
    return Pi, exp2, rad


def dmat_to_f64_and_quant(D, bits=26):
    """Convert certified DMat to (M_int_fixed, M_f64, eps_F_iv, nrm_F_iv) at fixed scale 2^(-bits)!"""
    Ai, eA, rA = D
    m, n = Ai.shape
    sc = math.ldexp(1.0, eA)
    M_f64 = Ai.astype(np.float64) * sc
    # Shift Ai from 2^eA to 2^(-bits): net shift = eA + bits!
    net_sh = eA + bits
    M_q = np.zeros((m, n), dtype=np.int64)
    q_err = np.zeros((m, n), dtype=np.float64)
    if net_sh >= 0:
        # Exact upshift! Zero quantization error!
        max_a = int(np.max(np.abs(Ai))) if Ai.size else 0
        assert max_a == 0 or (max_a.bit_length() + net_sh) < 60
        M_q = Ai << net_sh
    else:
        rsh = -net_sh
        half = 1 << (rsh - 1)
        M_q = (Ai + half) >> rsh
        rem = np.abs(Ai - (M_q << rsh)).astype(np.float64) * sc
        q_err = rem * UP_PAD
    tot_err = (rA + q_err) * UP_PAD
    tot_abs = (np.abs(M_f64) + rA) * UP_PAD
    # Rigorous Frobenius norm upper bounds in mpmath.iv!
    eps_F = IV.mpf(math.sqrt(float(np.sum(tot_err * tot_err)) + 1e-300) * (1.0 + 1e-9))
    nrm_F = IV.mpf(math.sqrt(float(np.sum(tot_abs * tot_abs)) + 1e-300) * (1.0 + 1e-9))
    return M_q, M_f64, eps_F, nrm_F


def dmat_entry_iv(D, i, j):
    Ai, eA, rA = D
    val = IV.mpf(int(Ai[i, j])) * IV.mpf(mpmath.ldexp(mpmath.mpf(1), eA))
    r = mpmath.mpf(float(rA[i, j]))
    return val + IV.mpf([-r, r])


def iv_cholesky_lower(G_iv):
    n = len(G_iv)
    L = [[IV.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        Li = L[i]
        for j in range(i):
            Lj = L[j]
            s = G_iv[i][j]
            for k in range(j):
                s = s - Li[k] * Lj[k]
            Li[j] = s / Lj[j]
        s = G_iv[i][i]
        for k in range(i):
            s = s - Li[k] * Li[k]
        if not (s.a > 0):
            raise ArithmeticError(f"Cholesky pivot {i} not strictly positive: [{s.a}, {s.b}]")
        Li[i] = IV.sqrt(s)
    return L


def iv_invert_lower(L):
    n = len(L)
    Linv = [[IV.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        inv_d = IV.mpf(1) / L[i][i]
        Linv[i][i] = inv_d
        Li = L[i]
        for j in range(i):
            s = IV.mpf(0)
            for k in range(j, i):
                s = s + Li[k] * Linv[k][j]
            Linv[i][j] = -s * inv_d
    return Linv


# ==============================================================================
# 4. EXACT 30-DIGIT MPMATH.IV WIGNER 6j COUPLING TABLES (S_A, S_B, S_tot in {0,1,2})
# ==============================================================================
def build_exact_cg_iv():
    def spin_rep(S):
        d = 2 * S + 1
        Sz = [[IV.mpf(S - i) if i == j else IV.mpf(0) for j in range(d)] for i in range(d)]
        Sp = [[IV.mpf(0)] * d for _ in range(d)]
        for k in range(1, d):
            m = S - k
            Sp[k - 1][k] = IV.sqrt(IV.mpf(S * (S + 1) - m * (m + 1)))
        Sm = [[Sp[j][i] for j in range(d)] for i in range(d)]
        return Sz, Sp, Sm

    def kron_iv(A, B):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        out = [[IV.mpf(0)] * (ca * cb) for _ in range(ra * rb)]
        for i in range(ra):
            for j in range(ca):
                a = A[i][j]
                if a.a == 0 and a.b == 0:
                    continue
                for p in range(rb):
                    for q in range(cb):
                        out[i * rb + p][j * cb + q] = a * B[p][q]
        return out

    def eye_iv(n):
        return [[IV.mpf(1) if i == j else IV.mpf(0) for j in range(n)] for i in range(n)]

    def mv_iv(A, v):
        return [sum((A[i][j] * v[j] for j in range(len(v))), IV.mpf(0)) for i in range(len(A))]

    def dot_iv(u, v):
        return sum((a * b for a, b in zip(u, v)), IV.mpf(0))

    reps = {S: spin_rep(S) for S in (0, 1, 2)}
    cg = {}
    for S1 in (0, 1, 2):
        for S2 in (0, 1, 2):
            d1, d2 = 2 * S1 + 1, 2 * S2 + 1
            _, Sp1, _ = reps[S1]
            _, Sp2, _ = reps[S2]
            Sp_t = [[a + b for a, b in zip(r1, r2)]
                    for r1, r2 in zip(kron_iv(Sp1, eye_iv(d2)), kron_iv(eye_iv(d1), Sp2))]
            Sm_t = [[Sp_t[j][i] for j in range(d1 * d2)] for i in range(d1 * d2)]
            for St in range(abs(S1 - S2), min(2, S1 + S2) + 1):
                idx = [i1 * d2 + i2 for i1 in range(d1) for i2 in range(d2) if (S1 - i1) + (S2 - i2) == St]
                c_vec = [IV.mpf(1)]
                for p in range(1, len(idx)):
                    i1_prev, i2_prev = divmod(idx[p - 1], d2)
                    i1_curr, i2_curr = divmod(idx[p], d2)
                    assert i2_curr == i2_prev - 1
                    c_vec.append(-c_vec[-1] * Sp2[i2_prev - 1][i2_prev] / Sp1[i1_prev][i1_curr])
                nrm = IV.sqrt(sum((x * x for x in c_vec), IV.mpf(0)))
                hw = [IV.mpf(0)] * (d1 * d2)
                for p, pos in enumerate(idx):
                    hw[pos] = c_vec[p] / nrm
                chk = mv_iv(Sp_t, hw)
                assert all(x.a <= 0 <= x.b and abs(x.a) < 1e-25 and abs(x.b) < 1e-25 for x in chk)
                cols = [hw]
                v = hw
                for m in range(St, -St, -1):
                    v = [x / IV.sqrt(IV.mpf(St * (St + 1) - m * (m - 1))) for x in mv_iv(Sm_t, v)]
                    cols.append(v)
                cg[(S1, S2, St)] = [[cols[c][r] for c in range(2 * St + 1)] for r in range(d1 * d2)]

    def canon_T1_iv(S_out, S_in):
        C = cg[(S_in, 1, S_out)]
        d_in, d_out = 2 * S_in + 1, 2 * S_out + 1
        s2 = IV.sqrt(IV.mpf(2))
        Tz = [[C[mi * 3 + 1][mo] for mi in range(d_in)] for mo in range(d_out)]
        Tp = [[-s2 * C[mi * 3 + 0][mo] for mi in range(d_in)] for mo in range(d_out)]
        Tm = [[s2 * C[mi * 3 + 2][mo] for mi in range(d_in)] for mo in range(d_out)]
        sc = Tz[0][0] if S_out == S_in else (Tp[0][0] if S_out > S_in else Tm[0][0])
        return (
            [[x / sc for x in row] for row in Tz],
            [[x / sc for x in row] for row in Tp],
            [[x / sc for x in row] for row in Tm],
        )

    coef_hab = {}
    for St in (0, 1, 2):
        blks = [(sa, sb) for sa in (0, 1, 2) for sb in (0, 1, 2) if abs(sa - sb) <= St <= sa + sb]
        for sa1, sb1 in blks:
            cout = [row[0] for row in cg[(sa1, sb1, St)]]
            for sa0, sb0 in blks:
                if abs(sa1 - sa0) > 1 or abs(sb1 - sb0) > 1 or (sa1 == 0 and sa0 == 0) or (sb1 == 0 and sb0 == 0):
                    continue
                cin = [row[0] for row in cg[(sa0, sb0, St)]]
                tza, tpa, tma = canon_T1_iv(sa1, sa0)
                tzb, tpb, tmb = canon_T1_iv(sb1, sb0)
                k1, k2, k3 = kron_iv(tza, tzb), kron_iv(tpa, tmb), kron_iv(tma, tpb)
                half = IV.mpf(1) / IV.mpf(2)
                op = [[k1[i][j] + half * (k2[i][j] + k3[i][j]) for j in range(len(cin))] for i in range(len(cout))]
                val = dot_iv(cout, mv_iv(op, cin))
                coef_hab[(St, sa1, sb1, sa0, sb0)] = val

    coef_t = {}
    for side in (0, 1):
        for St_out, St_in in ((1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2)):
            blks_o = [(sa, sb) for sa in (0, 1, 2) for sb in (0, 1, 2) if abs(sa - sb) <= St_out <= sa + sb]
            blks_i = [(sa, sb) for sa in (0, 1, 2) for sb in (0, 1, 2) if abs(sa - sb) <= St_in <= sa + sb]
            for sa1, sb1 in blks_o:
                cout = [row[0] for row in cg[(sa1, sb1, St_out)]]
                for sa0, sb0 in blks_i:
                    if side == 0:
                        if sb1 != sb0 or abs(sa1 - sa0) > 1 or (sa1 == 0 and sa0 == 0):
                            continue
                        tz, tp, tm = canon_T1_iv(sa1, sa0)
                        mat = tz if St_out == St_in else (tp if St_out > St_in else tm)
                        op = kron_iv(mat, eye_iv(2 * sb0 + 1))
                    else:
                        if sa1 != sa0 or abs(sb1 - sb0) > 1 or (sb1 == 0 and sb0 == 0):
                            continue
                        tz, tp, tm = canon_T1_iv(sb1, sb0)
                        mat = tz if St_out == St_in else (tp if St_out > St_in else tm)
                        op = kron_iv(eye_iv(2 * sa0 + 1), mat)
                    cin = [row[0] for row in cg[(sa0, sb0, St_in)]]
                    val = dot_iv(cout, mv_iv(op, cin))
                    coef_t[(side, St_out, St_in, sa1, sb1, sa0, sb0)] = val

    assert len(coef_hab) == 56 and len(coef_t) == 112
    return coef_hab, coef_t


# ==============================================================================
# 5. EXACT SU(2)-PURE 12-SPIN DIMER BASIS & CERTIFIED DMAT OPERATORS
# ==============================================================================
DIMER_EDGES = tuple(
    [(i, (i + 1) % 6) for i in range(6)]
    + [(6 + i, 6 + (i + 1) % 6) for i in range(6)]
    + [(3, 6), (3, 7), (4, 6), (4, 7)]
)


def noncrossing_singlets(indices):
    n = len(indices)
    if n == 0:
        return [()]
    res = []
    first = indices[0]
    for k in range(1, n, 2):
        for l in noncrossing_singlets(indices[1:k]):
            for r in noncrossing_singlets(indices[k + 1:]):
                res.append(((first, indices[k]),) + l + r)
    return res


def noncrossing_spin_S(n, S):
    res = []

    def rec(pos, rem, unp):
        if rem == 0:
            if (n - pos) % 2 != 0:
                return
            pts = [-1] + unp + [n]
            gaps = [noncrossing_singlets(list(range(pts[i] + 1, pts[i + 1]))) for i in range(len(pts) - 1)]
            for prod in itertools.product(*gaps):
                res.append((tuple(unp), tuple(p for g in prod for p in g)))
            return
        for nxt in range(pos, n - rem + 1, 2):
            rec(nxt + 1, rem - 1, unp + [nxt])

    rec(0, 2 * S, [])
    return res


def build_certified_dimer_operators(n_keep, needed_pairs):
    t0 = time.time()
    states_by, idx_by, B_by, H4_full = {}, {}, {}, {}
    for S in (0, 1, 2):
        n_up = 6 + S
        st = [sum(1 << i for i in c) for c in itertools.combinations(range(12), n_up)]
        ix = {s: k for k, s in enumerate(st)}
        states_by[S], idx_by[S] = st, ix
        cfgs = noncrossing_spin_S(12, S)
        B = np.zeros((len(st), len(cfgs)), dtype=np.int64)
        for col, (unp, pairs) in enumerate(cfgs):
            base = sum(1 << i for i in unp)
            m = len(pairs)
            for bits in range(1 << m):
                s = base
                sgn = 1
                for k, (a, b) in enumerate(pairs):
                    if (bits >> k) & 1:
                        s |= 1 << b
                        sgn = -sgn
                    else:
                        s |= 1 << a
                B[ix[s], col] = sgn
        B_by[S] = B
        st_p = [sum(1 << i for i in c) for c in itertools.combinations(range(12), n_up + 1)]
        ix_p = {s: k for k, s in enumerate(st_p)}
        SpB = np.zeros((len(st_p), len(cfgs)), dtype=np.int64)
        for k, s in enumerate(st):
            row = B[k]
            if not np.any(row):
                continue
            for bit in range(12):
                if ((s >> bit) & 1) == 0:
                    SpB[ix_p[s | (1 << bit)]] += row
        assert int(np.max(np.abs(SpB))) == 0

        D = len(st)
        H4 = np.zeros((D, D), dtype=np.int64)
        for k, s in enumerate(st):
            dv = 0
            for a, b in DIMER_EDGES:
                if ((s >> a) & 1) == ((s >> b) & 1):
                    dv += 1
                else:
                    dv -= 1
                    H4[k, ix[s ^ (1 << a) ^ (1 << b)]] = 2
            H4[k, k] = dv
        H4_full[S] = H4

    V_int = {}
    Linv_dmat = {}
    Linv_T_dmat = {}
    H_hat_dmat = {}
    for S, nk in enumerate(n_keep):
        Bf = B_by[S].astype(np.float64)
        G_vb = Bf.T @ Bf
        H_vb = Bf.T @ (H4_full[S].astype(np.float64) @ Bf) / 4.0
        ev_g, ec_g = np.linalg.eigh(G_vb)
        X = ec_g @ np.diag(1.0 / np.sqrt(ev_g))
        Hs = X.T @ H_vb @ X
        Hs = 0.5 * (Hs + Hs.T)
        _, ec_h = np.linalg.eigh(Hs)
        C_f = X @ ec_h[:, :nk]
        C_int = np.rint(C_f * (1 << 16)).astype(np.int64)
        assert np.all((C_int >= -(1 << 30)) & (C_int <= (1 << 30)))
        Vs = exact_int_matmul_i64(B_by[S], C_int)
        V_int[S] = Vs
        # Explicit int64 verification S^+_12 @ Vs == 0!
        st_p = [sum(1 << i for i in c) for c in itertools.combinations(range(12), 6 + S + 1)]
        ix_p = {s: k for k, s in enumerate(st_p)}
        SpV = np.zeros((len(st_p), nk), dtype=np.int64)
        for k, s in enumerate(states_by[S]):
            row = Vs[k]
            for bit in range(12):
                if ((s >> bit) & 1) == 0:
                    SpV[ix_p[s | (1 << bit)]] += row
        assert int(np.max(np.abs(SpV))) == 0

        G_obj = exact_int_matmul_to_obj(Vs.T, Vs)
        G_iv = [[IV.mpf(x) for x in row] for row in G_obj]
        L_iv = iv_cholesky_lower(G_iv)
        Linv_iv = iv_invert_lower(L_iv)
        Li_dm = iv_to_dmat(Linv_iv, bits=34)
        LiT_dm = dmat_transpose(Li_dm)
        Linv_dmat[S] = Li_dm
        Linv_T_dmat[S] = LiT_dm

        H4V = exact_int_matmul_i64(H4_full[S], Vs)
        H4_dm = exact_int_matmul_to_dmat(Vs.T, H4V, out_bits=34)
        # Divide by 4 -> subtract 2 from exp2 and divide rad by 4!
        H_dm = (H4_dm[0], H4_dm[1] - 2, H4_dm[2] * 0.25)
        H_hat_dmat[S] = dmat_matmul(dmat_matmul(Li_dm, H_dm, out_bits=34), LiT_dm, out_bits=34)

    e0_d = dmat_entry_iv(H_hat_dmat[0], 0, 0)
    log(f"Certified 12-spin dimer SU(2) basis {n_keep} in {time.time() - t0:.2f}s "
        f"(dimer E0 in [{mpmath.nstr(e0_d.a, 10)}, {mpmath.nstr(e0_d.b, 10)}])")

    t1 = time.time()
    T_hat_dmat = {}
    for pair in sorted(needed_pairs):
        a, b = pair
        blks = {}
        for S in (1, 2):
            st = states_by[S]
            tz2 = np.array([((1 if (s >> a) & 1 else -1) + (1 if (s >> b) & 1 else -1)) for s in st], dtype=np.int64)
            TV = tz2[:, None] * V_int[S]
            M2_dm = exact_int_matmul_to_dmat(V_int[S].T, TV, out_bits=34)
            M_dm = (M2_dm[0], M2_dm[1] - 1, M2_dm[2] * 0.5)
            blks[(S, S)] = dmat_matmul(dmat_matmul(Linv_dmat[S], M_dm, out_bits=34), Linv_T_dmat[S], out_bits=34)
        for S in (0, 1):
            st0 = states_by[S]
            ix1 = idx_by[S + 1]
            TpV = np.zeros((len(states_by[S + 1]), n_keep[S]), dtype=np.int64)
            for k, s in enumerate(st0):
                row = V_int[S][k]
                for bit in (a, b):
                    if ((s >> bit) & 1) == 0:
                        TpV[ix1[s | (1 << bit)]] += row
            M_dm = exact_int_matmul_to_dmat(V_int[S + 1].T, TpV, out_bits=34)
            M_hat = dmat_matmul(dmat_matmul(Linv_dmat[S + 1], M_dm, out_bits=34), Linv_T_dmat[S], out_bits=34)
            blks[(S + 1, S)] = M_hat
            blks[(S, S + 1)] = dmat_transpose(M_hat)
        T_hat_dmat[pair] = blks
    log(f"Certified {len(needed_pairs)} dimer spin-1 reduced operators in {time.time() - t1:.2f}s")
    return H_hat_dmat, T_hat_dmat


# ==============================================================================
# 6. MAIN CERTIFIED PIPELINE
# ==============================================================================
def main():
    t_total = time.time()

    # Step 1: Lower bound (-9/16)
    e_lo = certify_hourglass_lower()
    log(f"[Step 1] Exact 7-spin hourglass lower bound: e0 >= {e_lo}")

    # Step 2: Exact 48-site 2-ring periodic tiling
    canon_ends, undir_links, inc_by_ring = verify_tiling_and_extract_links()
    log(f"[Step 2] Verified 48-site 2-ring pyrochlore tiling: 12 simple links/cell, 16 canonical ends")

    internal_A = ((1, 2), (8, 9))
    internal_B = ((0, 5), (10, 11))
    end_to_dimer = {e: (0, e) if e[0] < 12 else (1, (e[0] - 12, e[1] - 12)) for e in canon_ends}
    needed_pairs = set(internal_A) | set(internal_B) | {p for _, p in end_to_dimer.values()} | {(0, 0)}

    # Step 3: Exact 30-digit CG tables & certified SU(2)-pure 12-spin dimer operators
    coef_hab_iv, coef_t_iv = build_exact_cg_iv()
    n_keep = (125, 240, 137)
    H_hat_dmat, T_hat_dmat = build_certified_dimer_operators(n_keep, needed_pairs)

    # Fixed 32-bit quantized int64 copies + certified Frobenius residual bounds for Step 5!
    B_OP = 32
    H_q = {S: dmat_to_f64_and_quant(H_hat_dmat[S], bits=B_OP) for S in (0, 1, 2)}
    T_q = {
        p: {k: dmat_to_f64_and_quant(M, bits=B_OP) for k, M in blks.items()}
        for p, blks in T_hat_dmat.items()
    }
    del H_hat_dmat, T_hat_dmat
    gc.collect()
    chab_f = {k: float(v.mid) for k, v in coef_hab_iv.items()}
    ct_f = {k: float(v.mid) for k, v in coef_t_iv.items()}

    BLKS = {St: [(sa, sb) for sa in (0, 1, 2) for sb in (0, 1, 2) if abs(sa - sb) <= St <= sa + sb] for St in (0, 1, 2)}
    OFFS, DIMS = {}, {}
    for St in (0, 1, 2):
        off = {}
        D = 0
        for sa, sb in BLKS[St]:
            off[(sa, sb)] = D
            D += n_keep[sa] * n_keep[sb]
        OFFS[St], DIMS[St] = off, D
    log(f"[Step 3] Coupled 6j dims: S=0: {DIMS[0]}, S=1: {DIMS[1]}, S=2: {DIMS[2]} (elapsed {time.time() - t_total:.2f}s)")

    # --------------------------------------------------------------------------
    # Step 4: UNTRUSTED FLOAT64 DISCOVERY OF 377 TRIAL VECTORS (PURE NUMPY!)
    # --------------------------------------------------------------------------
    t_disc = time.time()

    def unpack_f(v, St):
        return {
            p: v[OFFS[St][p]:OFFS[St][p] + n_keep[p[0]] * n_keep[p[1]]].reshape(n_keep[p[0]], n_keep[p[1]])
            for p in BLKS[St]
        }

    def pack_f(d, St):
        return np.concatenate([d[p].ravel() for p in BLKS[St]])

    Hf = {S: H_q[S][1] for S in (0, 1, 2)}
    Tf = {p: {k: v[1] for k, v in blks.items()} for p, blks in T_q.items()}
    TA1f, TA2f = Tf[internal_A[0]], Tf[internal_A[1]]
    TB1f, TB2f = Tf[internal_B[0]], Tf[internal_B[1]]

    def H24_f(v, St):
        blk = unpack_f(v, St)
        out = {(sa, sb): Hf[sa] @ blk[(sa, sb)] + blk[(sa, sb)] @ Hf[sb].T for sa, sb in BLKS[St]}
        for (st_k, sa1, sb1, sa0, sb0), cf in chab_f.items():
            if st_k != St:
                continue
            M = blk[(sa0, sb0)]
            out[(sa1, sb1)] += cf * (TA1f[(sa1, sa0)] @ M @ TB1f[(sb1, sb0)].T + TA2f[(sa1, sa0)] @ M @ TB2f[(sb1, sb0)].T)
        return pack_f(out, St)

    def T24_f(v, St_in, St_out, side, pair):
        blk = unpack_f(v, St_in)
        out = {(sa, sb): np.zeros((n_keep[sa], n_keep[sb])) for sa, sb in BLKS[St_out]}
        Tp = Tf[pair]
        for (sd, so, si, sa1, sb1, sa0, sb0), cf in ct_f.items():
            if sd != side or so != St_out or si != St_in:
                continue
            M = blk[(sa0, sb0)]
            if side == 0:
                out[(sa1, sb1)] += cf * (Tp[(sa1, sa0)] @ M)
            else:
                out[(sa1, sb1)] += cf * (M @ Tp[(sb1, sb0)].T)
        return pack_f(out, St_out)

    # Pure-NumPy Lanczos for psi0
    rng = np.random.default_rng(20261209)
    q = rng.standard_normal(DIMS[0])
    q /= np.linalg.norm(q)
    Q_lan = [q]
    al_l, be_l = [], []
    w = H24_f(q, 0)
    a = float(q @ w)
    al_l.append(a)
    w = w - a * q
    for _ in range(44):
        for prev in Q_lan:
            w -= float(prev @ w) * prev
        b = float(np.linalg.norm(w))
        if b < 1e-12:
            break
        be_l.append(b)
        q = w / b
        Q_lan.append(q)
        w = H24_f(q, 0) - b * Q_lan[-2]
        a = float(q @ w)
        al_l.append(a)
        w = w - a * q
    Tmat = np.diag(al_l) + np.diag(be_l, 1) + np.diag(be_l, -1)
    ev_l, ec_l = np.linalg.eigh(Tmat)
    E0_f = float(ev_l[0])
    psi0_f = sum(ec_l[i, 0] * Q_lan[i] for i in range(len(al_l)))
    psi0_f /= np.linalg.norm(psi0_f)

    def cg_pure(mv, rhs, tol=1e-7, maxiter=45):
        x = np.zeros_like(rhs)
        r = rhs.copy()
        p = r.copy()
        rs = float(r @ r)
        r0 = math.sqrt(rs)
        for _ in range(maxiter):
            Ap = mv(p)
            al = rs / float(p @ Ap)
            x += al * p
            r -= al * Ap
            rs2 = float(r @ r)
            if math.sqrt(rs2) < tol * r0:
                break
            p = r + (rs2 / rs) * p
            rs = rs2
        return x

    up_set = {(0, 5), (10, 11), (13, 14), (20, 21)}
    V_bare = {
        e: -T24_f(psi0_f, 0, 1, end_to_dimer[e][0], end_to_dimer[e][1]) / math.sqrt(2.0)
        for e in canon_ends
    }
    mv_res = lambda v: H24_f(v, 1) - (E0_f - 1.2) * v
    V_raw, ws_tag = [], []
    for e in canon_ends:
        if e in up_set:
            r = cg_pure(mv_res, V_bare[e])
            r *= np.linalg.norm(V_bare[e]) / np.linalg.norm(r)
            V_raw.append(r)
            ws_tag.append(6.0)
        else:
            V_raw.append(V_bare[e])
            ws_tag.append(1.0)
    VW = np.column_stack(V_raw) * np.array(ws_tag)[None, :]
    ev_g, ec_g = np.linalg.eigh(VW.T @ VW)
    n_null = int(np.sum(ev_g < 1e-10))
    Ur = ec_g[:, n_null:]
    Qr = VW @ (Ur @ np.diag(1.0 / np.sqrt(ev_g[n_null:])))
    if n_null == 1:
        vx = T24_f(psi0_f, 0, 1, 0, (0, 0))
        vx -= Qr @ (Qr.T @ vx)
        vx /= np.linalg.norm(vx)
        Q16_f = Qr @ Ur.T + vx[:, None] @ ec_g[:, 0:1].T
    else:
        Q16_f = Qr @ Ur.T
    for k, e in enumerate(canon_ends):
        if float(Q16_f[:, k] @ V_bare[e]) < 0:
            Q16_f[:, k] *= -1.0

    del Q_lan, V_bare, V_raw, VW, Qr
    gc.collect()

    def refine(psi, q, iterations=26, step=0.155, mom=0.50):
        # Local proxy from each isolated ring pair, no spectator links.
        eidx = {e: i for i, e in enumerate(canon_ends)}
        links = [[tuple(eidx[e] for e in x) for x in zip(*cs)] for _,_,_,cs in undir_links]
        q = np.asfortranarray(q)
        v0 = 0
        v1 = 0
        for it in range(iterations):
            h0 = H24_f(psi, 0)
            e0 = psi @ h0
            h1 = np.column_stack([H24_f(v, 1) for v in q.T])
            d = np.einsum("ij,ij->j", q, h1) - e0
            bare = [-T24_f(psi, 0, 1, *end_to_dimer[e])/math.sqrt(2.) for e in canon_ends]
            cache = {}
            def blocks(a):
                if a not in cache:
                    x = q[:, a]
                    ts = [np.column_stack([T24_f(v, 1, 1, *end_to_dimer[canon_ends[k]]) for v in x.T]) for k in a]
                    cache[a] = (np.array([bare[k] @ x for k in a]),np.array([x.T @ t for t in ts]),ts)
                return cache[a]
            g0 = np.zeros_like(psi)
            g1 = np.zeros_like(q)
            scale = np.zeros(16)
            for a,b in links:
                n = len(a)
                xa, ya, ta = blocks(a)
                xb, yb, tb = blocks(b)
                V = math.sqrt(3/n)*np.sum(xa*xb)
                B = (sum(d[i] for i in a+b) - 2*np.sum(ya*yb))/n
                t = -2*V/(B+math.sqrt(B*B+4*V*V))
                W = t*t/(1+t*t)
                for marks, x, y, mat in ((a, xb, yb, ta), (b, xa, ya, tb)):
                    scale[list(marks)] += W/n
                    for m, k in enumerate(marks):
                        c = t/(1+t*t)*math.sqrt(3/n)*x[m]
                        g0 -= T24_f(q[:, marks] @ c, 1, 0, *end_to_dimer[canon_ends[k]])/math.sqrt(2)
                        g1[:, marks] += np.outer(bare[k], c) - (2*W/n)*(mat[m] @ y[m])
            # Half-gradient, rescaled by the effective occupation
            # of the vacuum and of each triplet. Remove the normal parts.
            g0 = h0 + g0 / (2 - scale.sum())
            g0 -= psi * (g0 @ psi)
            g1 += h1 * scale
            # Polar retraction below restores the orthogonality of
            # the 16 tags. Verification later uses their integer proposals.
            normal = q.T @ g1
            spin = (normal-normal.T)/(scale[:, None]+scale[None,:])
            g1 = (g1-q@normal) / scale + q @ spin
            v0 = mom*v0 - step*g0
            v1 = mom*v1 - step*g1
            psi = psi + v0
            psi /= np.linalg.norm(psi)
            y = q + v1
            lam, u = np.linalg.eigh(y.T @ y)
            q = np.asfortranarray(y @ ((u/np.sqrt(lam)) @ u.T))
        return psi,q
    psi0_f, Q16_f = refine(psi0_f, Q16_f)
    E0_f = float(psi0_f @ H24_f(psi0_f, 0))


    pairs_120 = [(i, j) for i in range(16) for j in range(i + 1, 16)]
    pair_to_idx = {p: k for k, p in enumerate(pairs_120)}
    # Pair discovery only.  For a contact e use a representative magnitude
    # r_e of its single-channel amplitude, and a vacuum transition v_e.
    # With the other endpoint empty, the two-tag trial energy in a fixed
    # spin sector has leading form sum w_ij [x.Hx - 2 x.b_ij], with
    # w_ij proportional to r_i^2 r_j^2 and b_ij the two signed sources
    # below, scaled by sqrt(3)*v_e/r_e.  Use two contact classes,
    # (r,v) about (.171,.493) and (.052,.340).  No estimate used here
    # enters the certificate except through the final rounded trial state.
    Q16_f = np.asfortranarray(Q16_f)
    weight = np.array([10.7 if e in up_set else 1.0 for e in canon_ends])
    drive = np.array([5.0 if e in up_set else 11.3 for e in canon_ends])
    weights = np.array([weight[i] * weight[j] for i, j in pairs_120])
    B_W = 18
    scale_w = 1 << B_W
    W_int = {}

    def build_sector_W_int(St, lead_cols):
        """Weighted polar initialization, then iterated projected gradient steps."""
        def project(v):
            if lead_cols is not None:
                v -= lead_cols @ (lead_cols.T @ v)
            return v

        def polar_factor(W):
            ev, ec = np.linalg.eigh(W.T @ W)
            return ec @ np.diag(1.0 / np.sqrt(np.maximum(ev, 1e-12))) @ ec.T

        W_damp = np.empty((DIMS[St], 120), dtype=np.float64, order="F")
        ai = (math.sqrt(1.5), -math.sqrt(2.0), -1.0 / math.sqrt(2.0))[St]
        aj = (math.sqrt(1.5),  math.sqrt(2.0), -1.0 / math.sqrt(2.0))[St]
        for k, (i, j) in enumerate(pairs_120):
            si, pi = end_to_dimer[canon_ends[i]]
            sj, pj = end_to_dimer[canon_ends[j]]
            b = (ai * drive[i] * T24_f(Q16_f[:, j], 1, St, si, pi)
                 + aj * drive[j] * T24_f(Q16_f[:, i], 1, St, sj, pj))
            W_damp[:, k] = weights[k] * project(b)

        # Maximize the source term over orthonormal X by polar decomposition.
        X = np.empty_like(W_damp)
        np.matmul(W_damp, polar_factor(W_damp), out=X)
        # Reuse the same source at every step. These proposals are
        # only for discovery. The verifier uses the final integers.
        source = W_damp.copy(order="F")
        for step_id in range(4):
            for k, x in enumerate(X.T):
                W_damp[:, k] = source[:, k] + weights[k] * project((6.0 + E0_f) * x - H24_f(x, St))
            if step_id != 3:
                np.matmul(W_damp, polar_factor(W_damp), out=X)
        del source
        del X
        M_polar = polar_factor(W_damp)

        n_lead = 0 if lead_cols is None else lead_cols.shape[1]
        out = np.empty((DIMS[St], n_lead + 120), dtype=np.int32)
        if lead_cols is not None:
            q_lead = np.rint(lead_cols * scale_w).astype(np.int64)
            assert np.all((q_lead >= -(1 << 20)) & (q_lead <= (1 << 20)))
            out[:, :n_lead] = q_lead.astype(np.int32)
        for r0 in range(0, DIMS[St], 4096):
            r1 = min(DIMS[St], r0 + 4096)
            q_blk = np.rint((W_damp[r0:r1] @ M_polar) * scale_w).astype(np.int64)
            assert np.all((q_blk >= -(1 << 20)) & (q_blk <= (1 << 20)))
            out[r0:r1, n_lead:] = q_blk.astype(np.int32)
        del W_damp
        return out

    W_int[0] = build_sector_W_int(0, psi0_f[:, None])
    W_int[1] = build_sector_W_int(1, Q16_f)
    W_int[2] = build_sector_W_int(2, None)
    del Q16_f, psi0_f, Hf, Tf, TA1f, TA2f, TB1f, TB2f
    gc.collect()
    log(f"[Step 4] Untrusted float64 discovery done in {time.time() - t_disc:.2f}s (E0_f/24 = {E0_f / 24:.8f})")

    # --------------------------------------------------------------------------
    # Step 5: INTEGER AND INTERVAL VERIFICATION
    # --------------------------------------------------------------------------
    t_cert = time.time()
    inv_w2 = IV.mpf(1) / IV.mpf(1 << (2 * B_W))

    # 5A. Exact integer Gram matrices G_S = W_S^T W_S -> 30-digit mpmath.iv Cholesky -> certified DMat Linv!
    Linv_24_dm = {}
    Linv_24_T_dm = {}
    for St in (0, 1, 2):
        G_obj = exact_int_matmul_to_obj(W_int[St].T, None, gram=True)
        G_s = [[IV.mpf(x) * inv_w2 for x in row] for row in G_obj]
        L_s = iv_cholesky_lower(G_s)
        Linv_s = iv_invert_lower(L_s)
        dm = iv_to_dmat(Linv_s, bits=34)
        Linv_24_dm[St] = dm
        Linv_24_T_dm[St] = dmat_transpose(dm)
        del G_obj, G_s, L_s, Linv_s
    gc.collect()
    log(f"[Step 5A] Exact integer Gram & 30-digit Cholesky for S=0,1,2 done in {time.time() - t_cert:.2f}s")

    W_blk_int = {
        St: {
            (sa, sb): W_int[St][OFFS[St][(sa, sb)]:OFFS[St][(sa, sb)] + n_keep[sa] * n_keep[sb], :]
            .reshape(n_keep[sa], n_keep[sb], -1)
            for sa, sb in BLKS[St]
        }
        for St in (0, 1, 2)
    }

    # Exact block column Euclidean norms (float64 upper-bound vectors padded by UP_PAD)!
    blk_norms_f = {St: {} for St in (0, 1, 2)}
    sc_w = math.ldexp(1.0, -B_W)
    for St in (0, 1, 2):
        for p in BLKS[St]:
            X = W_int[St][OFFS[St][p]:OFFS[St][p] + n_keep[p[0]] * n_keep[p[1]], :]
            sq = np.zeros(X.shape[1], dtype=np.int64)
            for r0 in range(0, X.shape[0], 4096):
                xc = X[r0:r0 + 4096].astype(np.int64)
                sq += np.sum(xc * xc, axis=0, dtype=np.int64)
            blk_norms_f[St][p] = np.sqrt(sq.astype(np.float64)) * (sc_w * UP_PAD)

    # Quantize scalar 6j constants to exact 34-bit integers for fast certified accumulation!
    B_C = 34
    def quant_scalar_iv(c_iv):
        q = int(mpmath.nint(c_iv.mid * mpmath.ldexp(mpmath.mpf(1), B_C)))
        d = c_iv - IV.mpf(q) * IV.mpf(mpmath.ldexp(mpmath.mpf(1), -B_C))
        err = max(abs(float(d.a)), abs(float(d.b))) * UP_PAD + 1e-300
        abs_cq = abs(q) * math.ldexp(1.0, -B_C) * UP_PAD
        return q, err, abs_cq

    chab_sq = {k: quant_scalar_iv(v) for k, v in coef_hab_iv.items()}
    ct_sq = {k: quant_scalar_iv(v) for k, v in coef_t_iv.items()}

    # Helper: convert exact-integer accumulator (scaled by 2^exp_acc) + float64 rad matrix into certified DMat!
    def obj_and_rad_to_dmat(acc_obj, exp_acc, rad_f64, out_bits=34):
        m, n = len(acc_obj), len(acc_obj[0])
        max_abs = max((abs(x) for row in acc_obj for x in row), default=0)
        if max_abs == 0:
            return np.zeros((m, n), dtype=np.int64), 0, rad_f64.copy()
        top_bit = max_abs.bit_length()
        sh = max(0, top_bit - out_bits)
        M_int = np.zeros((m, n), dtype=np.int64)
        q_rad = np.zeros((m, n), dtype=np.float64)
        sc_acc = math.ldexp(1.0, exp_acc)
        if sh == 0:
            for i in range(m):
                for j in range(n):
                    M_int[i, j] = acc_obj[i][j]
        else:
            half = 1 << (sh - 1)
            for i in range(m):
                row = acc_obj[i]
                for j in range(n):
                    x = row[j]
                    q = (x + half) >> sh
                    rem = abs(x - (q << sh))
                    M_int[i, j] = q
                    if rem:
                        q_rad[i, j] = float(rem) * sc_acc * UP_PAD
        return M_int, exp_acc + sh, (rad_f64 + q_rad) * UP_PAD

    # 5B. Exact certified Hamiltonian matrices H_orth_dm[St] = Linv @ (W^T H_24 W) @ Linv^T!
    t_h = time.time()
    H_orth_dm = {}
    for St in (0, 1, 2):
        m = W_int[St].shape[1]
        # Scale all terms to common exact integer exponent -(2*B_W + 2*B_OP + B_C)!
        acc_tot = [[0] * m for _ in range(m)]
        rad_tot = np.zeros((m, m), dtype=np.float64)
        sh_1op = B_OP + B_C  # H_A, H_B have exponent -(2*B_W + B_OP), multiply by 2^(B_OP + B_C)

        for sa, sb in BLKS[St]:
            na, nb = n_keep[sa], n_keep[sb]
            Wb = W_blk_int[St][(sa, sb)]
            W_flat = Wb.reshape(na * nb, m)
            bn = blk_norms_f[St][(sa, sb)]

            HA_i, _, eps_A, _ = H_q[sa]
            Y_A = exact_int_matmul_i64(HA_i, Wb.reshape(na, nb * m)).reshape(na * nb, m)
            P_A = exact_int_matmul_to_obj(W_flat.T, Y_A)
            del Y_A

            HB_i, _, eps_B, _ = H_q[sb]
            Wt = np.transpose(Wb, (1, 0, 2)).reshape(nb, na * m)
            Y_B = np.transpose(exact_int_matmul_i64(HB_i, Wt).reshape(nb, na, m), (1, 0, 2)).reshape(na * nb, m)
            del Wt
            P_B = exact_int_matmul_to_obj(W_flat.T, Y_B)
            del Y_B

            for i in range(m):
                ai, pa, pb = acc_tot[i], P_A[i], P_B[i]
                for j in range(m):
                    s_ab = pa[j] + pb[j]
                    if s_ab:
                        ai[j] += s_ab << sh_1op
            eps_sum = (float(eps_A.b) + float(eps_B.b)) * UP_PAD
            rad_tot += eps_sum * np.outer(bn, bn)

        for key_h, (cq_i, c_err, c_abs) in chab_sq.items():
            st_k, sa1, sb1, sa0, sb0 = key_h
            if st_k != St:
                continue
            na1, nb1, na0, nb0 = n_keep[sa1], n_keep[sb1], n_keep[sa0], n_keep[sb0]
            W_out = W_blk_int[St][(sa1, sb1)]
            W_in = W_blk_int[St][(sa0, sb0)]
            bn_o = blk_norms_f[St][(sa1, sb1)]
            bn_i = blk_norms_f[St][(sa0, sb0)]

            for pA, pB in zip(internal_A, internal_B):
                TA_i, _, eps_A, nrm_A = T_q[pA][(sa1, sa0)]
                TB_i, _, eps_B, nrm_B = T_q[pB][(sb1, sb0)]
                L_arr = exact_int_matmul_i64(TA_i.T, W_out.reshape(na1, nb1 * m)).reshape(na0 * nb1, m)
                Win_t = np.transpose(W_in, (1, 0, 2)).reshape(nb0, na0 * m)
                R_arr = np.transpose(exact_int_matmul_i64(TB_i, Win_t).reshape(nb1, na0, m), (1, 0, 2)).reshape(na0 * nb1, m)
                del Win_t
                P_ab = exact_int_matmul_to_obj(L_arr.T, R_arr)
                del L_arr, R_arr
                for i in range(m):
                    ai, pab = acc_tot[i], P_ab[i]
                    for j in range(m):
                        v = pab[j]
                        if v:
                            ai[j] += cq_i * v
                eA_f, nA_f = float(eps_A.b), float(nrm_A.b)
                eB_f, nB_f = float(eps_B.b), float(nrm_B.b)
                op_err = (c_abs * (eA_f * nB_f + nA_f * eB_f + eA_f * eB_f) + c_err * nA_f * nB_f) * UP_PAD
                rad_tot += op_err * np.outer(bn_o, bn_i)

        H_W_dm = obj_and_rad_to_dmat(acc_tot, -(2 * B_W + 2 * B_OP + B_C), rad_tot * UP_PAD, out_bits=34)
        H_orth_dm[St] = dmat_matmul(dmat_matmul(Linv_24_dm[St], H_W_dm, out_bits=34), Linv_24_T_dm[St], out_bits=34)

    E0_iv = dmat_entry_iv(H_orth_dm[0], 0, 0)
    log(f"[Step 5B] Certified H_24 for S=0,1,2 in {time.time() - t_h:.2f}s | "
        f"E0/24 in [{mpmath.nstr((E0_iv / 24).a, 10)}, {mpmath.nstr((E0_iv / 24).b, 10)}]")

    # 5C. Exact certified transition matrices T_orth_dm[(St_out, St_in, end)]!
    t_tr = time.time()

    def certify_T_block(St_out, St_in, end_e):
        side, pair = end_to_dimer[end_e]
        mo, mi = W_int[St_out].shape[1], W_int[St_in].shape[1]
        acc = [[0] * mi for _ in range(mo)]
        rad = np.zeros((mo, mi), dtype=np.float64)
        for key_c, (cq_i, c_err, c_abs) in ct_sq.items():
            sd, so, si, sa1, sb1, sa0, sb0 = key_c
            if sd != side or so != St_out or si != St_in:
                continue
            s_o, s_i = (sa1, sa0) if side == 0 else (sb1, sb0)
            Tp_i, _, eps_T, nrm_T = T_q[pair][(s_o, s_i)]
            na1, nb1, na0, nb0 = n_keep[sa1], n_keep[sb1], n_keep[sa0], n_keep[sb0]
            W_o = W_blk_int[St_out][(sa1, sb1)]
            W_i = W_blk_int[St_in][(sa0, sb0)]
            if side == 0:
                Y = exact_int_matmul_i64(Tp_i, W_i.reshape(na0, nb0 * mi)).reshape(na1 * nb1, mi)
            else:
                Wit = np.transpose(W_i, (1, 0, 2)).reshape(nb0, na0 * mi)
                Y = np.transpose(exact_int_matmul_i64(Tp_i, Wit).reshape(nb1, na0, mi), (1, 0, 2)).reshape(na1 * nb1, mi)
                del Wit
            P = exact_int_matmul_to_obj(W_o.reshape(na1 * nb1, mo).T, Y)
            del Y
            for r in range(mo):
                ar, pr = acc[r], P[r]
                for c in range(mi):
                    v = pr[c]
                    if v:
                        ar[c] += cq_i * v
            op_err = (c_abs * float(eps_T.b) + c_err * float(nrm_T.b)) * UP_PAD
            rad += op_err * np.outer(blk_norms_f[St_out][(sa1, sb1)], blk_norms_f[St_in][(sa0, sb0)])

        M_dm = obj_and_rad_to_dmat(acc, -(2 * B_W + B_OP + B_C), rad * UP_PAD, out_bits=34)
        return dmat_matmul(dmat_matmul(Linv_24_dm[St_out], M_dm, out_bits=34), Linv_24_T_dm[St_in], out_bits=34)

    T_orth_dm = {}
    for e in canon_ends:
        for pair_st in ((1, 0), (1, 1), (2, 1), (2, 2)):
            T_orth_dm[(pair_st[0], pair_st[1], e)] = certify_T_block(pair_st[0], pair_st[1], e)
    log(f"[Step 5C] Certified all 64 spin-transition matrices in {time.time() - t_tr:.2f}s")

    # --------------------------------------------------------------------------
    # Step 6: EXACT 30-DIGIT MPMATH.IV b = 2 RIGOROUS THERMODYNAMIC UPPER BOUND!
    # --------------------------------------------------------------------------
    t_b2 = time.time()
    e_to_idx = {e: k for k, e in enumerate(canon_ends)}
    s2_iv = IV.sqrt(IV.mpf(2))
    s3_iv = IV.sqrt(IV.mpf(3))
    s3_2_iv = IV.sqrt(IV.mpf(3) / IV.mpf(2))
    inv_s2_iv = IV.mpf(1) / s2_iv
    inv_9_iv = IV.mpf(1) / IV.mpf(9)

    C11 = IV.mpf(1) / IV.mpf(6)
    C22 = IV.mpf(5) / IV.mpf(12)
    C10 = -IV.mpf(1) / (IV.mpf(3) * s3_iv)
    C21 = -IV.mpf(5) / IV.mpf(18)

    dE1_iv = [dmat_entry_iv(H_orth_dm[1], k, k) - E0_iv for k in range(16)]
    Vz_iv = {e: [-dmat_entry_iv(T_orth_dm[(1, 0, e)], k, 0) * inv_s2_iv for k in range(16)] for e in canon_ends}
    Gp_iv = {e: [[dmat_entry_iv(T_orth_dm[(1, 1, e)], r, c) for c in range(16)] for r in range(16)] for e in canon_ends}

    dE2_iv = [[IV.mpf(0)] * 16 for _ in range(16)]
    for idx_p, (i, j) in enumerate(pairs_120):
        de0 = dmat_entry_iv(H_orth_dm[0], 1 + idx_p, 1 + idx_p) - E0_iv
        de1 = dmat_entry_iv(H_orth_dm[1], 16 + idx_p, 16 + idx_p) - E0_iv
        de2 = dmat_entry_iv(H_orth_dm[2], idx_p, idx_p) - E0_iv
        val = (de0 + IV.mpf(3) * de1 + IV.mpf(5) * de2) * inv_9_iv
        dE2_iv[i][j] = dE2_iv[j][i] = val

    def pair_pos_and_s1(a_tag, k_tag):
        if a_tag < k_tag:
            return pair_to_idx[(a_tag, k_tag)], IV.mpf(1)
        return pair_to_idx[(k_tag, a_tag)], IV.mpf(-1)

    def beta_iv(a_tag, k_tag, end_e):
        idx_p, s1 = pair_pos_and_s1(a_tag, k_tag)
        r0 = s3_2_iv * dmat_entry_iv(T_orth_dm[(1, 0, end_e)], k_tag, 1 + idx_p)
        r1 = -s2_iv * s1 * dmat_entry_iv(T_orth_dm[(1, 1, end_e)], 16 + idx_p, k_tag)
        r2 = -inv_s2_iv * dmat_entry_iv(T_orth_dm[(2, 1, end_e)], idx_p, k_tag)
        return (r0 + IV.mpf(3) * r1 + IV.mpf(5) * r2) * inv_9_iv

    def gamma2_iv(a_tag, b_tag, k_tag, end_e):
        ia, sa = pair_pos_and_s1(a_tag, k_tag)
        ib, sb = pair_pos_and_s1(b_tag, k_tag)
        t11 = sa * sb * dmat_entry_iv(T_orth_dm[(1, 1, end_e)], 16 + ia, 16 + ib)
        t22 = dmat_entry_iv(T_orth_dm[(2, 2, end_e)], ia, ib)
        t10 = (sa * dmat_entry_iv(T_orth_dm[(1, 0, end_e)], 16 + ia, 1 + ib)
               + sb * dmat_entry_iv(T_orth_dm[(1, 0, end_e)], 16 + ib, 1 + ia)) / IV.mpf(2)
        t21 = (sb * dmat_entry_iv(T_orth_dm[(2, 1, end_e)], ia, 16 + ib)
               + sa * dmat_entry_iv(T_orth_dm[(2, 1, end_e)], ib, 16 + ia)) / IV.mpf(2)
        return C11 * t11 + C22 * t22 + C10 * t10 + C21 * t21

    link_ch = []
    for lid in range(12):
        cs = undir_links[lid][3]
        if len(cs) == 1:
            link_ch.append([(e_to_idx[cs[0][0]], e_to_idx[cs[0][1]], IV.mpf(1))])
        else:
            link_ch.append([
                (e_to_idx[cs[0][0]], e_to_idx[cs[0][1]], inv_s2_iv),
                (e_to_idx[cs[1][0]], e_to_idx[cs[1][1]], inv_s2_iv),
            ])

    def inc_tags(ring_a, inc_k):
        lid, side, _ = inc_by_ring[ring_a][inc_k]
        return [(ip if side == 0 else jp, cp) for ip, jp, cp in link_ch[lid]]

    dE_inc = [[IV.mpf(0)] * 12 for _ in range(2)]
    exc_inc = [[[IV.mpf(0)] * 12 for _ in range(12)] for _ in range(2)]
    for ra in (0, 1):
        for k in range(12):
            dE_inc[ra][k] = sum((cp * cp * dE1_iv[it] for it, cp in inc_tags(ra, k)), IV.mpf(0))
        for k1 in range(12):
            t1 = inc_tags(ra, k1)
            for k2 in range(k1 + 1, 12):
                t2 = inc_tags(ra, k2)
                ex = sum(
                    (c1 * c1 * c2 * c2 * (dE2_iv[i1][i2] - dE1_iv[i1] - dE1_iv[i2]) for i1, c1 in t1 for i2, c2 in t2),
                    IV.mpf(0),
                )
                exc_inc[ra][k1][k2] = exc_inc[ra][k2][k1] = ex

    link_end_inc = []
    for lid in range(12):
        la, lb, _, _ = undir_links[lid]
        ka = next(k for k, (l2, s2, _) in enumerate(inc_by_ring[la]) if l2 == lid and s2 == 0)
        kb = next(k for k, (l2, s2, _) in enumerate(inc_by_ring[lb]) if l2 == lid and s2 == 1)
        link_end_inc.append((la, ka, lb, kb))

    V_tab, D_tab = {}, {}
    for lid in range(12):
        la, ka, lb, kb = link_end_inc[lid]
        cs = undir_links[lid][3]
        ch = link_ch[lid]
        nc, np_ch = len(cs), len(ch)
        cvec = [cp for _, _, cp in ch]

        u_v = {None: [[Vz_iv[cs[m][0]][ch[p][0]] for m in range(nc)] for p in range(np_ch)]}
        v_v = {None: [[Vz_iv[cs[m][1]][ch[p][1]] for m in range(nc)] for p in range(np_ch)]}
        u_g = {None: [[[Gp_iv[cs[m][0]][ch[p][0]][ch[q][0]] for m in range(nc)] for q in range(np_ch)] for p in range(np_ch)]}
        v_g = {None: [[[Gp_iv[cs[m][1]][ch[p][1]][ch[q][1]] for m in range(nc)] for q in range(np_ch)] for p in range(np_ch)]}

        for K in range(12):
            if K != ka:
                tK = inc_tags(la, K)
                u_v[K] = [[sum((ck * ck * beta_iv(ch[p][0], ik, cs[m][0]) for ik, ck in tK), IV.mpf(0))
                           for m in range(nc)] for p in range(np_ch)]
                u_g[K] = [[[sum((ck * ck * gamma2_iv(ch[p][0], ch[q][0], ik, cs[m][0]) for ik, ck in tK), IV.mpf(0))
                            for m in range(nc)] for q in range(np_ch)] for p in range(np_ch)]
            if K != kb:
                tK = inc_tags(lb, K)
                v_v[K] = [[sum((ck * ck * beta_iv(ch[p][1], jk, cs[m][1]) for jk, ck in tK), IV.mpf(0))
                           for m in range(nc)] for p in range(np_ch)]
                v_g[K] = [[[sum((ck * ck * gamma2_iv(ch[p][1], ch[q][1], jk, cs[m][1]) for jk, ck in tK), IV.mpf(0))
                            for m in range(nc)] for q in range(np_ch)] for p in range(np_ch)]

        for Ku in [None] + [K for K in range(12) if K != ka]:
            for Jv in [None] + [J for J in range(12) if J != kb]:
                vsum = IV.mpf(0)
                for p in range(np_ch):
                    for m in range(nc):
                        vsum = vsum + cvec[p] * u_v[Ku][p][m] * v_v[Jv][p][m]
                V_tab[(lid, Ku, Jv)] = s3_iv * vsum
                dsum = IV.mpf(0)
                for p in range(np_ch):
                    for q in range(np_ch):
                        cpq = cvec[p] * cvec[q]
                        for m in range(nc):
                            dsum = dsum + cpq * u_g[Ku][p][q][m] * v_g[Jv][p][q][m]
                D_tab[(lid, Ku, Jv)] = IV.mpf(-2) * dsum

    # Split a pair excess equally between its edges.  The amplitude
    # ratio for an allowed toggle now also depends on both spectators.
    keys = list(V_tab)
    gaps = {}
    for e, k, j in keys:
        a, i, b, h = link_end_inc[e]
        value = D_tab[e, k, j] + dE_inc[a][i] + dE_inc[b][h]
        if k is not None:
            value += exc_inc[a][i][k] / 2
        if j is not None:
            value += exc_inc[b][h][j] / 2
        gaps[e, k, j] = value

    # Discovery only: approximate remote insertion ratios by 1. Fit one
    # parameter per undirected link and one per unordered incident pair.
    def discover():
        fp = {}
        for a in range(2):
            for i, j in itertools.combinations(range(12), 2):
                fp[a, i, j] = fp[a, j, i] = 12 + len(fp) // 2
        unit = 144
        row = []
        for e, k, j in keys:
            a, i, b, h = link_end_inc[e]
            row.append([e, fp.get((a, i, k), unit), fp.get((b, h, j), unit),
                        inc_by_ring[a][k][0] if k is not None else unit,
                        inc_by_ring[b][j][0] if j is not None else unit])
        ids, p, q, l, r = np.array(row).T
        # Use all 24 local endpoint types, excluding the tested edge.
        two = []
        for e, (a, i, b, h) in enumerate(link_end_inc):
            for u, x in [(a, i), (b, h)]:
                two.append([(inc_by_ring[u][k][0], inc_by_ring[u][j][0], fp[u,k,j])
                            for k,j in itertools.combinations(range(12),2) if x not in (k,j)])
        left, right, factors = np.array(two).transpose(2, 0, 1)
        v = np.array([float(V_tab[key].mid) for key in keys])
        g = np.array([float(gaps[key].mid) for key in keys])
        def proxy(x):
            z = x[ids]*x[p]*x[q]
            w = x*x
            spectators = w[l]*w[r]
            num = (spectators*z*(2*v+z*g)).reshape(12,144).sum(axis=1)
            local = (w[left]*w[right]*w[factors]).sum(axis=1).reshape(12,2)
            one = spectators.reshape(12,12,12)
            blocked = (local[:,0]*(one[:,0,:].sum(axis=1)+local[:,1])
                       + one[:,:,0].sum(axis=1)*local[:,1])
            den = (spectators*(1+z*z)).reshape(12,144).sum(axis=1) + blocked
            return (num/den).sum()

        x = np.ones(unit+1)
        x[:12] = -2*v[::144]/(g[::144]+np.hypot(g[::144],2*v[::144]))
        for _ in range(4):
            for i in range(unit):
                h = 0.001 if i < 12 else 0.02
                start, mid = x[i], proxy(x)
                x[i] = start+h
                plus = proxy(x)
                x[i] = start-h
                minus = proxy(x)
                delta = h*(minus-plus)/(2*max(1e-15, plus+minus-2*mid))
                x[i] = np.clip(start+delta, -0.35 if i < 12 else 0, 0.35 if i < 12 else 1.25)
        pars = [Fraction(round(float(y)*32768), 32768) for y in x]
        return pars[:12], {key: pars[i] for key, i in fp.items()}

    t, f = discover()
    assert all(0 <= y <= 1.25 for y in f.values())
    F = {key: y*y for key, y in f.items()}
    w = [[t[e]**2 for e, _, _ in inc] for inc in inc_by_ring]
    log(f"t range {float(min(t)):.6f} to {float(max(t)):.6f}, "
        f"pair factors {float(min(f.values())):.6f} to {float(max(f.values())):.6f}")

    # Delete the endpoints of the observed link. Outside that pair, pins
    # consume a slot and carry their local factor, but carry no edge weight.
    # Enclose the partition-function ratios in 48-bit fixed-point arithmetic.
    from functools import lru_cache

    scale = 1 << 48
    weights = [[int(scale * value) for value in row] for row in w]
    factors = {position: int(scale * value) for position, value in F.items()}
    assert all(weights[a][k] == scale * w[a][k] for a in range(2) for k in range(12))
    assert all(factors[position] == scale * value for position, value in F.items())
    boosts = [
        [max(scale, *(factors[a, k, j] for j in range(12) if j != k)) for k in range(12)]
        for a in range(2)
    ]

    def ceil_div(n, d):
        return (n + d - 1) // d

    @lru_cache(maxsize=None)
    def star(x):
        a, origin = x
        ends = []
        for k, (e, side, _) in enumerate(inc_by_ring[a]):
            u, i, v, h = link_end_inc[e]
            shift = undir_links[e][2]
            if side:
                u, i, v, h = v, h, u, i
                shift = tuple(-s for s in shift)
            assert (u, i) == (a, k)
            ends.append(((v, tuple(s + t for s, t in zip(origin, shift))), h))
        return tuple(ends)

    @lru_cache(maxsize=None)
    def star_after(deleted, x):
        # The activity cap includes the largest possible far-end factor.
        return tuple(
            (k, y, pin_at_y, ceil_div(weights[x[0]][k] * boosts[y[0]][pin_at_y], scale))
            for k, (y, pin_at_y) in enumerate(star(x)) if y not in deleted
        )

    def star_pair_sum(a, singles):
        lo = hi = 0
        for (i, il, iu), (j, jl, ju) in itertools.combinations(singles, 2):
            factor = factors[a, i, j]
            lo += factor * il * jl
            hi += factor * iu * ju
        return lo // (scale * scale), ceil_div(hi, scale * scale)

    def single_pin_range(a, i, singles, pairs):
        # With one pin, the numerator retains only the single terms,
        # and multiplies each by its corresponding pair factor. Extremize
        # the resulting linear-fractional function over the interval box.
        entries = sorted((factors[a, i, j], lo, hi) for j, lo, hi in singles)
        start_den = scale + sum(lo for _, lo, _ in entries)
        start_num = scale * scale + sum(factor * lo for factor, lo, _ in entries)

        den, num = start_den + pairs[1], start_num
        for factor, lo, hi in entries:
            if factor * den >= num:
                break
            den += hi - lo
            num += factor * (hi - lo)
        lower = num // den

        den, num = start_den + pairs[0], start_num
        for factor, lo, hi in reversed(entries):
            if factor * den <= num:
                break
            den += hi - lo
            num += factor * (hi - lo)
        return lower, ceil_div(num, den)

    @lru_cache(maxsize=None)
    def conditional(a, free, pin, previous):
        # Pointwise conditional bound with only the effective activity caps.
        # It also applies when arbitrary other vertices already have pins.
        if len(previous) == 2:
            return 0, 0
        singles = [(j, 0, cap) for j, _, _, cap in free]
        if not previous:
            return single_pin_range(a, pin, singles, star_pair_sum(a, singles))
        old = previous[0]
        one_hi = ceil_div(sum(factors[a, old, j] * hi for j, _, hi in singles), scale)
        factor = factors[a, old, pin]
        return factor * scale // (scale + one_hi), factor

    @lru_cache(maxsize=None)
    def pin_range(deleted, x, pins, previous):
        a = x[0]
        removed = deleted + (x,)
        previous = dict(previous)
        singles = []
        for j, y, pin_at_y, _ in star_after(deleted, x):
            old = previous.get(y, ())
            free = star_after(removed, y)
            lo, hi = conditional(y[0], free, pin_at_y, old)
            weight = weights[a][j]
            singles.append((j, weight * lo // scale, ceil_div(weight * hi, scale)))
        pairs = star_pair_sum(a, singles)
        if len(pins) == 1:
            return single_pin_range(a, pins[0], singles, pairs)
        lo = scale + sum(lower for _, lower, _ in singles) + pairs[0]
        hi = scale + sum(upper for _, _, upper in singles) + pairs[1]
        factor = factors[a, pins[0], pins[1]]
        return factor * scale // hi, ceil_div(factor * scale, lo)

    @lru_cache(maxsize=None)
    def neighbors(x):
        return frozenset(y for y, _ in star(x))

    def spectator_range(deleted, subset_a, subset_b):
        groups = {}
        for x, subset in zip(deleted, (subset_a, subset_b)):
            for k in subset:
                y, pin = star(x)[k]
                groups.setdefault(y, []).append(pin)
        lower = upper = scale
        previous = []
        for x, selected in sorted(groups.items()):
            pins = tuple(sorted(selected))
            assert 1 <= len(pins) <= 2
            relevant = tuple((y, q) for y, q in previous if y in neighbors(x))
            lo, hi = pin_range(deleted, x, pins, relevant)
            lower = lower * lo // scale
            upper = ceil_div(upper * hi, scale)
            if upper == 0:
                break
            previous.append((x, pins))
        return lower, upper

    def blocked_bound(deleted, free_a, free_b):
        def choices(ring, free):
            yield (), Fraction(1)
            for k in free:
                if w[ring][k]:
                    yield (k,), w[ring][k]
            for k, j in itertools.combinations(free, 2):
                value = w[ring][k] * w[ring][j] * F[ring, k, j]
                if value:
                    yield (k, j), value

        a, b = deleted[0][0], deleted[1][0]
        right = list(choices(b, free_b))
        blocked = Fraction(0)
        for subset_a, weight_a in choices(a, free_a):
            for subset_b, weight_b in right:
                if len(subset_a) < 2 and len(subset_b) < 2:
                    continue
                # Insert every pin: factors above one preclude dropping pins
                # to obtain an upper bound.
                _, upper = spectator_range(deleted, subset_a, subset_b)
                blocked += weight_a * weight_b * upper
        return blocked / scale

    def dyadic_up(x):
        # The proposed rounding is untrusted. Compare with outward IV
        # endpoints before accepting a dyadic upper bound.
        iv_scale = 1 << 44
        n = math.ceil(float(x.b)*iv_scale)+1
        assert (IV.mpf(n)/iv_scale).a >= x.b
        return Fraction(n,iv_scale)

    def edge_bound(e):
        a, i, b, h = link_end_inc[e]
        deleted = ((a, (0, 0, 0)), (b, undir_links[e][2]))
        free_a = [k for k in range(12) if k != i]
        free_b = [j for j in range(12) if j != h]
        terms = []
        for k in [None] + free_a:
            for j in [None] + free_b:
                pins_a = () if k is None else (k,)
                pins_b = () if j is None else (j,)
                lower, upper = spectator_range(deleted, pins_a, pins_b)
                assert 0 <= lower <= upper
                weight = (w[a][k] if k is not None else 1) * (w[b][j] if j is not None else 1)
                lo, hi = weight * Fraction(lower, scale), weight * Fraction(upper, scale)
                key = (e, k, j)
                z = t[e]*f.get((a,i,k),1)*f.get((b,h,j),1)
                ziv = IV.mpf(z.numerator)/z.denominator
                c = dyadic_up(2*ziv*V_tab[key]+ziv*ziv*gaps[key])
                terms.append((c, 1+z*z, lo, hi))
        blocked = blocked_bound(deleted, free_a, free_b)
        pin_range.cache_clear()
        # Maximize a ratio over an interval box by updating the endpoint
        # choices. Only the final exact sign test is used as a certificate.
        m = Fraction(0)
        for _ in range(20):
            num, den = Fraction(0), blocked
            for c, d, lo, hi in terms:
                y = hi if c > m*d else lo
                num += c*y
                den += d*y
            if num == m*den:
                break
            m = num/den
        assert m < 0
        assert sum(max((c-m*d)*lo, (c-m*d)*hi) for c, d, lo, hi in terms) - m*blocked <= 0
        return m

    upper = (2*dyadic_up(E0_iv)+sum(edge_bound(e) for e in range(12)))/48
    n = math.floor(-upper*10**9)
    hi_str = f"-{n // 10**9}.{n % 10**9:09d}"
    lo_str = str(e_lo)
    assert e_lo < upper <= Fraction(hi_str) < Fraction(-3,8)
    log(f"[Step 6] Certified in {time.time()-t_b2:.2f}s, total {time.time()-t_total:.2f}s")
    print(json.dumps({"interval": [lo_str,hi_str]}))


if __name__ == "__main__":
    main()
