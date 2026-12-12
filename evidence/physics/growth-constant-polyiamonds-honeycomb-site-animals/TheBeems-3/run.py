# SPDX-License-Identifier: Apache-2.0
"""Upper certificate for fixed polyiamonds.

TheBeems with Codex. Price missing corner bonds with a cycle-conditioned
ordering of coarse tile edges, extending TheBeems #276583. Modified from MoistGavin #267433
(ac95cd5bc69fced9be797806bc82c463057a26ea).
Adapted from green87945 #263231, in turn from zainhash #231581 and rough93
#250030. The underlying method includes local path and star weights, product
checks, corner responses, and a fused two-site transfer.
"""
import json
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter
from fractions import Fraction
from math import prod

import numpy as np

D = 10**10
S = 10**22
SIDE = 7


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(size):
    words = [()]
    for _ in range(size):
        extended = []
        for w in words:
            for label in range(max(w, default=0) + 2):
                if label and label in w:
                    last = len(w) - 1 - w[::-1].index(label)
                    if (set(w[:last]) & set(w[last + 1:])) - {0}:
                        continue
                extended.append(w + (label,))
        words = extended
    return words


def geometry():
    steps, output = [], []
    for level in range(SIDE):
        for i in range(level + 1):
            j = level - i
            u = ('U', i, j)
            left = ('D', i-1, j) if i else ('L', j)
            right = ('D', i, j-1) if j else ('R', i)
            steps.append((u, [left, right]))
            if level + 1 == SIDE:
                output.append(u)
            else:
                steps.append((('D', i, j), [u]))
    return steps, output


def site_type(vertex):
    kind, i, j = vertex
    last = SIDE - (1 if kind == 'U' else 2) - i - j
    return tuple(sorted((i, j, last)))


def bond_type(vertex, other):
    if other[0] in ('L', 'R'):
        j = other[1]
        return ('outer', min(j, SIDE-1-j))
    return ('inner', *sorted((site_type(vertex), site_type(other))))


def motifs(vertex, mask):
    """Return roles of all present wedges and the possible star centred at U.

    The first two coordinates point to the scanned neighbours, the third to
    D(i,j) or to a port across the parent interface. A zero coordinate marks
    an external leg. At an output port mask 7 includes the parent leg
    for the complete planar product test.
    """
    _, i, j = vertex
    coords = i, j, SIDE - 1 - i - j
    wedges = []
    for missing in range(3):
        if mask | (1 << missing) == 7:
            pair = tuple(sorted(coords[h] for h in range(3) if h != missing))
            wedges.append((pair, coords[missing]))
    star = tuple(sorted(coords)) if mask == 7 else None
    return wedges, star


def prescription_bound():
    x, y, t = Fraction(899, 5000), Fraction(189, 1000), Fraction(461, 2500)
    steps = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    short, short1 = [0]*12, [0]*12
    seen = {(0, 0), (1, 0)}

    def visit(a, b):
        n = len(seen)  # length after closing to the origin
        if n >= 3 and (a, b) in steps:
            short[n] += 6
            short1[n] += sum(p not in seen for p in steps)
        if n == 11:
            return
        for da, db in steps:
            p = (a+da, b+db)
            if p in seen or max(abs(p[0]), abs(p[1]), abs(sum(p))) > 11-n:
                continue
            seen.add(p)
            visit(*p)
            seen.remove(p)

    visit(1, 0)
    m, tail = 26, Fraction(0)
    counts = Counter({(1, 0, 0, 0): 1})
    for n in range(2, m+1):
        nxt = Counter()
        for (a, b, d, last), count in counts.items():
            for turn in range(-2, 3):
                if turn == last and abs(turn) == 2:
                    continue
                e = (d+turn) % 6
                da, db = steps[e]
                nxt[a+da, b+db, e, turn] += count
        counts = nxt
        if n >= 12:
            tail += 6*x**n * sum(v for (a,b,d,_),v in counts.items()
                                 if a == b == 0 and d != 3)
    endpoints = Counter()
    for (a,b,_,_), v in counts.items():
        endpoints[a,b] += v
    require(4*x + 3*x*x < 1, 'cycle series')
    tail += 6*max(endpoints.values())*x**m * (6*x*(1+x)/(1-4*x-3*x*x))
    B = tail + sum(v*x**n for n,v in enumerate(short))
    B1 = 2*tail/3 + sum(v*x**n for n,v in enumerate(short1))
    require(B1 <= 6*x-1 and B <= x*(6-1/y), 'cycle sums')
    require(x <= t and x*y <= t*t and 17*y <= 18*t, 'prescription cost')
    return t


def corner_rewards():
    t = SIDE-1
    return (WEDGE_WEIGHTS[((0, 0), t)], WEDGE_WEIGHTS[((0, t), 0)],
            STAR_WEIGHTS[(0, 0, t)])


def verify_averages(steps):
    site_counts, bond_counts = Counter(), Counter()
    wedge_counts, star_counts = Counter(), Counter()
    for v, neighbors in steps:
        if v[0] == 'U':
            wedges, star = motifs(v, 7)
            wedge_counts.update(wedges)
            star_counts[star] += 1
        site_counts[site_type(v)] += 1
        for q in neighbors:
            key = bond_type(v, q)
            # The recurrence lists two of three outer sides. In the plane
            # every outer edge belongs to two tiles, giving 3/4 of this list.
            bond_counts[key] += 3 if key[0] == 'outer' else 4
    require(sum(site_counts.values()) == SIDE**2, 'tile size')
    require(sum(bond_counts.values()) == 6*SIDE**2, 'bond multiplicities')
    require(set(site_counts) == set(SITE_WEIGHTS), 'site roles')
    require(set(bond_counts) == set(BOND_WEIGHTS), 'bond roles')
    require(all(a > 0 for a in SITE_WEIGHTS.values()), 'site positivity')
    for key, a in BOND_WEIGHTS.items():
        require(a > 0 and (key[0] == 'inner' or a <= D), 'bond range')
    sites = prod(Fraction(SITE_WEIGHTS[k], D)**n for k, n in site_counts.items())
    bonds = prod(Fraction(BOND_WEIGHTS[k], D)**n for k, n in bond_counts.items())
    require(sites * UPPER**(SIDE**2) >= 1, 'site product')
    require(bonds >= 1, 'bond product')
    n_u = SIDE * (SIDE+1) // 2
    require(sum(wedge_counts.values()) == 3*n_u, 'wedge count')
    require(sum(star_counts.values()) == n_u, 'star count')
    for counts, weights, label in [(wedge_counts, WEDGE_WEIGHTS, 'wedge'),
                                    (star_counts, STAR_WEIGHTS, 'star')]:
        require(set(counts) == set(weights), label+' roles')
        for role, weight in weights.items():
            legs = role[0] if label == 'wedge' else role
            require(weight > 0, label+' positivity')
            coords = (*legs, role[1]) if label == 'wedge' else legs
            if min(legs) == 0 and sorted(coords) != [0, 0, SIDE-1]:
                require(weight == D, label+' untracked external role')
        product = prod(Fraction(weights[k], D)**n for k,n in counts.items())
        require(product >= 1, label+' product')
    # When a corner bond is lost, the factors lost at each end depend
    # on the occupancies of the other external leg and the internal leg.
    a, b, c = (Fraction(v, D) for v in corner_rewards())
    q = Fraction(BOND_WEIGHTS['outer', 0], D)
    require(q*max(1, a, b, a*b*c)**2 <= 1, 'corner deletion inequality')
    # Both endpoints of the missing bond still have the other
    # exterior leg. The internal leg may or may not be present.
    loss = q*max(a, a*b*c)**2
    require(prescription_bound()*loss <= Fraction(81, 2000), 'cycle discount')


def pack(word):
    return sum(v << (4*i) for i, v in enumerate(word))


def decode(key, length):
    rename = {0: 0}
    return tuple(rename.setdefault((int(key) >> (4*i)) & 15, len(rename))
                 for i in range(length))


DEAD = np.uint64(2**64 - 1)
CHUNK = 32000


def chunks(n):
    for start in range(0, n, CHUNK):
        yield slice(start, min(start + CHUNK, n))


def successor_keys(keys, length, neighbors, keep):
    """For each source, return vacant/occupied successors and incident bond mask."""
    require(length <= 14 and len(keep) <= 14, 'four-bit label capacity')
    dropped = [i for i in range(length + 1) if i not in keep]
    dest = [np.empty(len(keys), dtype=np.uint64) for _ in range(2)]
    masks = np.empty(len(keys), dtype=np.uint8)
    for sl in chunks(len(keys)):
        batch = keys[sl]
        columns = [((batch >> (4*i)) & 15).astype(np.uint8) for i in range(length)]
        near = [columns[i] for i in neighbors]
        masks[sl] = sum((v != 0).astype(np.uint8) << j for j, v in enumerate(near))
        for occupied in (0, 1):
            if occupied:
                # 15 is fresh. Relabel all the blocks meeting the inserted site.
                labels = []
                for column in columns:
                    joined = np.zeros(len(batch), dtype=bool)
                    for block in near:
                        joined |= (column != 0) & (column == block)
                    labels.append(np.where(joined, 15, column).astype(np.uint8))
                labels.append(np.full(len(batch), 15, dtype=np.uint8))
            else:
                labels = columns + [np.zeros(len(batch), dtype=np.uint8)]
            # The nibble at index b of names gives old block b its canonical
            # name: one plus the index of its first retained representative.
            names = np.zeros(len(batch), dtype=np.uint64)
            result = np.zeros(len(batch), dtype=np.uint64)
            for j, i in enumerate(keep):
                block = labels[i].astype(np.uint64)
                offset = 4*block
                new = (block != 0) & (((names >> offset) & 15) == 0)
                names |= (new.astype(np.uint64) * (j+1)) << offset
                result |= ((names >> offset) & 15) << (4*j)
            valid = np.ones(len(batch), dtype=bool)
            for j in dropped:
                block = labels[j].astype(np.uint64)
                valid &= (block == 0) | (((names >> (4*block)) & 15) != 0)
            dest[occupied][sl] = np.where(valid, result, DEAD)
    return dest, masks


def occupied_factors(u, earlier, d):
    """Occupied U, with d either None or the simultaneously occupied D site."""
    factors = []
    for mask in range(4):
        legs = mask + (4 if d else 0)
        wedges, star = motifs(u, legs)
        num = SITE_WEIGHTS[site_type(u)]
        num *= prod(BOND_WEIGHTS[bond_type(u, q)] if mask & (1 << j) else D
                    for j, q in enumerate(earlier))
        num *= prod(WEDGE_WEIGHTS[w] for w in wedges) * D**(3 - len(wedges))
        num *= STAR_WEIGHTS[star] if star else D
        if d:
            num *= SITE_WEIGHTS[site_type(d)] * BOND_WEIGHTS[bond_type(d, u)]
        factors.append(num)
    return np.array(factors, dtype=object), D**(9 if d else 7)


PARAM_SHIFT = 56   # four bits for each of at most 14 ordinary slots


# Each run uses the same ordered child-word lists. Until we reach
# the output side the combinatorial transitions are independent of
# supplied child weights and endpoint parameters.
CACHE = {}
FIXED = 1 << 86


def advance(keys, mass, ports, vertex, neighbors, keep_ports, d, far):
    full = ports + [vertex]
    keep = [i for i, p in enumerate(full) if p in keep_ports]
    near = [ports.index(q) for q in neighbors]
    if vertex in CACHE:
        new_keys, masks, indices, out_ports = CACHE[vertex]
        return new_keys, update(mass, vertex, neighbors, d, indices, masks, len(new_keys)), out_ports
    dest, masks = successor_keys(keys, len(ports), near, keep)
    require(keep[-1] == len(ports), 'U retained')
    out_ports = [full[i] for i in keep]
    u_factor, u_den = occupied_factors(vertex, neighbors, None)
    endpoint = False
    if d is not None:
        # Immediately following U, D only sees U and replaces its last slot.
        # An occupied D inherits U's label, or starts a fresh singleton.
        # An empty D drops U, rejecting a disappearing singleton.
        width = len(keep)
        shift = 4*(width-1)
        singleton = np.uint64(width << shift)
        vacant, occupied = dest
        only_d = vacant | singleton
        both = occupied
        only_u = np.where((occupied >> shift) >= width, DEAD,
                          occupied & np.uint64((1 << shift) - 1))
        dest = [vacant, only_u, only_d, both]
        out_ports[-1] = d
    else:
        # The two spare bits store the outgoing parent parameters.
        carried = keys & np.uint64(3 << PARAM_SHIFT)
        dest[0] |= carried
        dest[1] |= carried
        i = vertex[1]
        if i in (0, SIDE-1):
            endpoint = True
            side = 0 if i == 0 else 1
            require(neighbors[side] == ('LR'[side], SIDE-1), 'far contact')
            # The incoming child's chosen far parameter fixes our U
            # occupancy. Fork the surviving branch into parent cases 0,1.
            forced = far[side]
            branch = dest[forced]
            dest = [branch, branch | np.uint64(1 << (PARAM_SHIFT+1-side))]
            if forced:
                # The known wedge between s and d is already paid.
                # For an occupied parent neighbour, include exactly the
                # remaining incident wedges and the star at this U.
                a, b, c = corner_rewards()
                extra = []
                for mask in range(4):
                    s = (mask >> side) & 1
                    inner = (mask >> (1-side)) & 1
                    extra.append((a if s else D)*(b if inner else D)*
                                 (c if s and inner else D))
                parent_factor = u_factor * np.array(extra, dtype=object)
                parent_den = u_den * D**3

    new_keys = np.unique(np.concatenate(dest))
    if len(new_keys) and new_keys[-1] == DEAD:
        new_keys = new_keys[:-1]
    require(len(new_keys) < 2**31, 'transition index')
    indices = [np.searchsorted(new_keys, v).astype(np.int32) for v in dest]
    if d is not None:
        CACHE[vertex] = (new_keys, masks, indices, out_ports)
    values = update(mass, vertex, neighbors, d, indices, masks, len(new_keys),
                    endpoint, forced if endpoint else None,
                    parent_factor if endpoint and forced else None,
                    parent_den if endpoint and forced else None)
    return new_keys, values, out_ports


def update(mass, vertex, neighbors, d, indices, masks, size,
           endpoint=False, forced=None, parent_factor=None, parent_den=None):
    u_factor, u_den = occupied_factors(vertex, neighbors, None)
    u_coeff = (u_factor * FIXED + u_den-1)//u_den
    if d is not None:
        both_factor, both_den = occupied_factors(vertex, neighbors, d)
        both_coeff = (both_factor * FIXED + both_den-1)//both_den
        d_coeff = (SITE_WEIGHTS[site_type(d)]*FIXED + D-1)//D
    if endpoint and forced:
        parent_coeff = (parent_factor * FIXED + parent_den-1)//parent_den
    result = np.zeros(size + 1, dtype=object)
    # The last entry of result collects rejected configurations. Every
    # nontrivial weight product is rounded up on the 1/S grid.
    for sl in chunks(len(masks)):
        def add(branch, weight):
            np.add.at(result, indices[branch][sl], weight)
        m = masks[sl]
        if vertex == ('U', 0, 0):
            # The near parameter of each child is the occupancy
            # of this tile's apex, shared by the two children.
            lv, lo, rv, ro, caps = mass
            ii, jj = np.divmod(np.arange(sl.start, sl.stop), len(rv))
            x = (lv[ii]*rv[jj] + S - 1)//S
            if caps is None:
                y = (lo[ii]*ro[jj] + S - 1)//S
            else:
                # Discount exact total five by 81/2000. Use positive
                # combinations of the two lower sets H+K <= 4, <= 5.
                left, right = caps
                weight = 0
                previous = 0
                for h in range(6):
                    current = left[h][ii]
                    other = 81 * right[5-h][jj]
                    if h < 5:
                        other += 1919 * right[4-h][jj]
                    weight += (current-previous) * other
                    previous = current
                y = (weight + 2000*S - 1)//(2000*S)
        else:
            x = y = mass[sl]
        if endpoint:
            if forced:
                add(0, (x*u_coeff[m] + (FIXED-1)) >> 86)
                add(1, (x*parent_coeff[m] + (FIXED-1)) >> 86)
            else:
                add(0, x)
                add(1, x)
            continue
        add(0, x)
        add(1, (y*u_coeff[m] + (FIXED-1)) >> 86)
        if d is not None:
            add(2, (x*d_coeff + (FIXED-1)) >> 86)
            add(3, (y*both_coeff[m] + (FIXED-1)) >> 86)
    return result[:-1]


def child_inputs(table, far, offset):
    # Fixing a far parameter b leaves two entries X[0,b] and X[1,b].
    # Both are on the 1/S grid.
    names, vacant, occupied = [], [], []
    for w, row in table.items():
        a, b = row[far], row[2+far]
        if w in ACTIVE:
            names.append(pack(tuple(x+offset if x else 0 for x in w)))
            vacant.append(a)
            occupied.append(b)
    return (np.array(names, dtype=np.uint64),
            np.array(vacant, dtype=object), np.array(occupied, dtype=object))


def reverse(w):
    return decode(pack(w[::-1]), SIDE)


def transfer(table, far, steps, output, left_table=None, bounds=None):
    left, lv, lo = child_inputs(table if left_table is None else left_table, far[0], 0)
    right, rv, ro = child_inputs(table, far[1], SIDE)
    if not len(left) or not len(right):
        return
    keys = None if CACHE else (left[:, None] | (right << (4*SIDE))).ravel()
    caps = None
    if bounds is not None:
        def prefix(bit):
            words = [w for w,row in table.items() if w in ACTIVE]
            return [np.array([cap[w][bit] for w in words], dtype=object) for cap in bounds]
        caps = prefix(far[0]), prefix(far[1])
    mass = lv, lo, rv, ro, caps
    ports = [(side, j) for side in ('L', 'R') for j in range(SIDE)]
    for i, (vertex, neighbors) in enumerate(steps):
        if vertex[0] != 'U':
            continue
        keep = set(output)
        for _, later in steps[i + 1:]:
            keep.update(later)
        d = None
        if vertex not in output:
            d, ns = steps[i+1]
            require(d[0] == 'D' and ns == [vertex], 'fused neighbour')
            require(all(vertex not in later for _, later in steps[i+2:]), 'last U incidence')
            require(any(d in later for _, later in steps[i+2:]), 'D retained')
        keys, mass, ports = advance(keys, mass, ports, vertex, neighbors, keep, d, far)
    require(ports == output, 'output side order')
    for key, value in zip(keys, mass):
        yield decode(key, SIDE), int(key) >> PARAM_SHIFT, value


def verify_upper():
    steps, output = geometry()
    verify_averages(steps)
    words = partitions(SIDE)
    require(len(words) == len(WITNESS), 'witness length')
    table = dict(zip(words, WITNESS))
    for w, row in table.items():
        require(len(row) == 4 and all(type(x) is int and x >= 0 for x in row),
                'witness range')
    empty = (0,)*SIDE
    require(all(x == S for x in table[empty]), 'empty witness')
    # For endpoint zero occupied, require an occupied neighbour in
    # the parent (parameter 2+b). A run continues through the other
    # external bond into the *far* endpoint of the left child.
    global ACTIVE
    CACHE.clear()
    ACTIVE = {w for w,row in table.items() if any(row)}
    require(all(reverse(w) in ACTIVE for w in ACTIVE), 'reflection support')
    total = {w:row[2:] for w,row in table.items()}
    caps = [{w:[0,0] if w[0] else row for w,row in total.items()}]
    for h in range(1,DEPTH+1):
        left = {}
        for w,row in table.items():
            prev = caps[-1][reverse(w)]
            left[w] = [row[0], prev[0], row[2], prev[1]]
        partial = Counter()
        for bit in range(2):
            for w,p,x in transfer(table,(1,bit),steps,output,left_table=left):
                if p >= 2:
                    partial[w,p-2] += x
        caps.append({w:[min(partial[w,b],row[b]) for b in range(2)] if w[0] else row
                     for w,row in total.items()})
    while len(caps)<6:
        caps.append(total)
    # Enforce monotonicity by clipping to each later upper bound.
    for h in range(4,-1,-1):
        caps[h] = {w:[min(z,y) for z,y in zip(row,caps[h+1][w])]
                   for w,row in caps[h].items()}
    sums = Counter()
    for far in [(0,0), (1,0), (1,1)]:
        for w, params, value in transfer(table, far, steps, output, bounds=caps):
            sums[w, params] += value
            if far == (1,0):
                # Mirror the entire enumerated contribution for (0,1).
                sums[reverse(w), (params%2)*2+params//2] += value
    require(all(sums[empty, p] == S for p in range(4)), 'empty configuration')
    for (w, params), value in sums.items():
        require(value <= table[w][params], 'failed upper inequality ' + str((w, params)))
    return UPPER



# The witness is stored once per reflection orbit. A parent parameter
# opposite a vacant corner does not affect the response. This compression
# sets entries equal. The checker uses every expanded entry independently.
def representative(word, a, b):
    if not word[0]:
        a = 0
    if not word[-1]:
        b = 0
    rev = decode(pack(word[::-1]), SIDE)
    return min((word, a, b), (rev, b, a))


def expand(values):
    words = partitions(SIDE)
    keys = [[representative(w, p//2, p%2) for p in range(4)] for w in words]
    reps = sorted(set(k for row in keys for k in row))
    require(len(reps) == len(values), 'compressed witness size')
    data = dict(zip(reps, values))
    return [[data[k] for k in row] for row in keys]


UPPER = Fraction("3.105547")
DEPTH = 5

SITE_WEIGHTS = {(0, 0, 5): 3311453344,
 (0, 0, 6): 7317035695,
 (0, 1, 4): 3043336757,
 (0, 1, 5): 3825849974,
 (0, 2, 3): 2918477002,
 (0, 2, 4): 3190931017,
 (0, 3, 3): 3141022823,
 (1, 1, 3): 2887484102,
 (1, 1, 4): 2781725365,
 (1, 2, 2): 2846454311,
 (1, 2, 3): 2642289853,
 (2, 2, 2): 2634822139}

BOND_WEIGHTS = {('inner', (0, 0, 5), (0, 0, 6)): 5298202352,
 ('inner', (0, 0, 5), (0, 1, 5)): 8010515883,
 ('inner', (0, 1, 4), (0, 1, 5)): 9226236598,
 ('inner', (0, 1, 4), (0, 2, 4)): 10230489551,
 ('inner', (0, 1, 4), (1, 1, 4)): 11657016272,
 ('inner', (0, 2, 3), (0, 2, 4)): 10616475702,
 ('inner', (0, 2, 3), (0, 3, 3)): 10826763541,
 ('inner', (0, 2, 3), (1, 2, 3)): 12249595521,
 ('inner', (1, 1, 3), (1, 1, 4)): 11545495584,
 ('inner', (1, 1, 3), (1, 2, 3)): 12192668986,
 ('inner', (1, 2, 2), (1, 2, 3)): 12160947952,
 ('inner', (1, 2, 2), (2, 2, 2)): 12231978098,
 ('outer', 0): 4618775592,
 ('outer', 1): 8546013443,
 ('outer', 2): 10000000000,
 ('outer', 3): 10000000000}

WEDGE_WEIGHTS = {((0, 0), 6): 5101079539,
 ((0, 1), 5): 10000000000,
 ((0, 2), 4): 10000000000,
 ((0, 3), 3): 10000000000,
 ((0, 4), 2): 10000000000,
 ((0, 5), 1): 10000000000,
 ((0, 6), 0): 14714196357,
 ((1, 1), 4): 8578121323,
 ((1, 2), 3): 9108183149,
 ((1, 3), 2): 9415265203,
 ((1, 4), 1): 9739463421,
 ((1, 5), 0): 11957255621,
 ((2, 2), 2): 9516738028,
 ((2, 3), 1): 9686550168,
 ((2, 4), 0): 10659832903,
 ((3, 3), 0): 10429986346}

STAR_WEIGHTS = {(0, 0, 6): 9181833572,
 (0, 1, 5): 10000000000,
 (0, 2, 4): 10000000000,
 (0, 3, 3): 10000000000,
 (1, 1, 4): 10396756264,
 (1, 2, 3): 10225594167,
 (2, 2, 2): 10055110502}

# Positive integers in units of 10^-22, or zero.
WITNESS = expand([int(s) for s in """
10000000000000000000000 58280405982814924570335 42421850957973523676970 20061699374145818275395
10475478446745609684144 9710059880962937928218 26735646097958012390450 16953830671472465141392
17570208883488944717755 846168470737738986909 710187831230509880598 61565450114491184763211
44640354372662276460915 5080573023312219271830 2278435856755364197213 2082930383569290555546
6520526794110144130912 4310112200420753714170 6889355088467412624454 24578361096955162607
12537617489383162499 3664108742745837976607 3423268273138428408054 9632972389770333432324
6033744088079027179106 17317810905380150998667 393324970984535657315 317889709232555481289
72268876421547529886880 52596940066264998847601 402990669812968854702 185110703479657995319
172754679609840831878 394619917942179293525 270790636395215056354 21223619856537982997225
57715489000652537080 29441130002460804381 10451149315640162473784 9687966353268935293386
28933460365190133423142 18541988368124469044318 4760169793984235231399 214780001796476653631
177956490861502156232 15699796675981223526009 11401761574799094134392 1134084366681198108307
519985221611097975237 476954278948430385188 1445005812349137996887 953425287436801133234
1956750794767342094272 12173414190600106901 6209755404744247195 930001976132035640399
866223395651138927676 2760664973869789706740 1768940620865943058604 5904262664979572639013
31587270096489071699 24324625693048066745 235581374636584760241 200549075204466756284
21352594315011921288772 15476881455816688948346 5785680104929971039 4663248576899253241
4557909322340413981 0 0 1791788931481515245725
1040083196033712859 530554711014529727 796573126215221888336 727440766378023850880
2325732888423769073594 1537222181649315622121 2317177474535611347851 4175823012684953405
2130120532849255166 0 0 1285168029966276825871
1201856062173079220390 3233974997321379385440 2008906720558322755999 211461445579102860771
166575029270616889466 81259929849737382312469 59175684958151277825778 175423382971103755668
84701021141915661117 79284958412498083430 158420283944852614833 109181040904955430071
25481478279880520609880 37688317134796866203 19225110339565535095 12790769994057624714401
11855739400798908089741 34495422050871997754485 22050109574939531498217 375248010374023346914
20341826678949462109 16845207130489470420 1062289738693453916563 775610820866182992806
97247841504947574870 41897142675759663569 38447580463039018884 117833501242297286616
79335671004218833586 124188842500218624144 1077979677564114774 549886007668012317
52758393609704844555 49061158652711203341 174687986101245557036 114266833189195660820
18886334440482839269749 78998575458148201367 59863741368526533771 746794035421905477712
630441939319576899470 65995559002434456274955 47867216903322189480719 13418581668697769205
10942213103003080571 10653759508889252411 0 0
5160847407107076456612 3024957011291316508 1543054631665273286 2324110445554415094183
2126041217628625579206 6680359709167297266319 4409821230082263676664 7622010853056196966194
10629733425392333489 5422311568129318952 16193044727565288153 8260200913389514942
3959255890710249303766 3695863093222865880528 10705869868099500141768 6746033519670767697463
105582367970823032960 84545064739184432046 19084032253097693576649 13896825144971218790602
100558110820797210611 46970480077231611949 43878835446562172371 96017074595503761753
65966263777190977183 5514722092262460684254 16699656733234642930 8518627727022682695
2678089776061938209751 2482579650057147035991 7549409131208222323295 4852661797048061220750
1074420965159847973780 47113066826095784113 39046175121707749588 3553067831742187099309
2580467395865939095323 262075688709560335188 119635716764799008433 109673008215241622049
334870646878324199070 221133069282874218653 436356459245595129648 2480608892204334859
1265378326428498490 208902725521816906574 194590517517949541937 616118671063642583952
394460661362892386906 1707910670413448073202 15696262621411418738 12057415321959311789
54534088654834556032 46536121121989754840 6016240328025902472931 4365528141220643698617
2843602893885570035 2295745366168490680 2242644131028662385 0
0 462502562589445082031 529738423163652532 270223783142223087
207170087036561180461 189489453092791318434 603204119364365368150 398195844666271170365
698510290810896439240 2080926315210079858 1061497064868479896 0
0 364544890134484156353 340428533952318382317 979552817411844939378
617137558508831854387 20095126830456115815 15389853468077768166 104046379636310373785
85110317517185837128 25160423352771732474765 18304657554034213795547 13085197101446880211
6743824508397530714 6330699289693286466 10453154686577853256 7258215969444526111
116340570653793527051 5018505119510095 2559979378149971 52481319308414530259
48914653025349001323 117170112096474741265 80278800913186985217 7441765789884762227758
4199245340995774582 2142068448819461858 13753219337319993674 7015626575698220283
3688624519234813825542 3418460027335465944987 10150443888082203436341 6496994537409325198852
5242055558481173439 484574626767402505 409851028492280913 10508128009414389667
7749279562664724902 2640942347689425501 1030051126852868225 940044929985871204
2989778255338295765 2071650373418944009 0 0
0 0 0 0
0 1890623466784986662 1372723280647081268 74094754710757881889
61612650581532070471 5665550851156595513203 4113019937494279965052 257483406629449508
218439277280574051 209902134980189370 0 0
402291734568704026365 97121621451330267 49542511597988441 185124617825634593671
169837992033460109809 514388105484773136556 338990214742512507851 709592843256223876348
267356697835203983 136380778094176502 4094736922074329621 2088757873078120656
337706188945211469022 314470003353768401411 1002786993196124881723 642350105633362339353
2007026201547451593755 5708263378940226299 4286723689333324568 0
0 85714509769024768704 72954903205546244722 7346434164878562489421
5321876147252319055881 932306282017945524 765121383251545282 743322797365721420
0 0 0 0
0 0 0 0
0 634818070669217610070 234665046705112377 119704506826592869
0 0 281856892489781608869 257218828318178556470
824494566158664871081 545063564511944972924 774799424852667256714 776455739557941938
396076248599812781 0 0 0
0 440348189145294624525 411921420633592216821 1081561362101888523757
668136337841841593255 135504138407351176765 104892272329288674393 99284751486465943060012
72286658443438511767454 98178221979584191087 49065411258862887470 45991839289844793637
83112911580552201186 57539252723196035109 32088776376256191724679 26930081676766843766
13737248862495414146 16323448537916029899009 15126878666738685641491 43308143739433759833446
27616986439336748127005 10032240680352031652 8319827017304829570 479268864635547311992
350655841030862724939 48273470083798862563 20631788489046186224 18941274847664019404
56863426270024417659 38535744623897890196 53976487877852195527 483446945999659812
246610132443090206 22600508104877407162 21023176593492226040 75663112530582688279
49635516235897276724 59757341036809109858 44367566438102360588 1070028312865802383458
901950400011606867601 89213396251087342392339 64689618979233234341564 9238178751747055549
7654468373162485931 7412190015453306962 0 0
7082038163806044783755 2661629249335551113 1357718250418950713 3188785329462632267550
2915996184424379245038 9159101235837249221917 6047314879440919277443 10192924059857340068902
8242105120361850699 4204363378776494135 26037974179111108078 13282177732207394155
5331773882107370132744 4977069736568544011668 14323701938798851784896 9011831944994866949728
10871766400997325778 8701657704639002541 1462298802872848135781 1066889217919867044460
10351259494366853252 4834541237606451475 4516107621767464879 9871140096303035895
6785831064113513742 407294799664844817122 1725288339453599242 880083304726204350
190177693227555066891 176384534439229800907 559027968884637724290 362134220935391715202
4443156166808815756 3659558787793747918 314087080384519920507 228840492083881887065
23202907124315321972 10500242126445947372 9644139173357861193 29009765908261072113
19271687764512578263 39913175946674692152 274515675188486119 140032629383875645
17981172591934016688 16744265033686580799 56087236827099999984 36350463019680138121
1486307805451925180 1140944822281041643 2924625559569195050 2503736222826197168
397199664288484868835 288698509778904342793 268851732029455578 217097925676907867
212044687349962678 0 0 28223319465781192446
50442027394878646 25730879384969281 12683295095428355568 11621999514033248737
36942718640209618216 24382088895971887506 48877004293431496052 197244482581906739
100615979427920706 0 0 24105648644461006615
22489504309685286535 68610184257251686374 43763795495221193347 57478636449470677309
43592925213832922974 382929737454466775915 311211453917664172820 88451341237962299857145
64360131937068629781607 34540812711354234796 18219943747577634075 17109326507072865256
26310839808132298855 18329336225588457530 20274679110893123 10342275077236765
185759300835814170072 173253772068860806277 404041205370812700482 276986305200360022339
25899637901496048719708 12591942201937366634 6423249872257330183 53776199693410650302
27431667194123513128 12749985961578265136752 11815228323005486643638 35429333137165710532202
22710818565627168830190 1218077865041612587 1030034480752324653 25839845665762395909
19099700102441958833 6647493183144653501 2614434892838706729 2388602811322168985
7365157433674921059 5119071802363824899 0 0
0 0 0 0
0 6056542165717777220 4366839611180220222 235611337170070350711
196069701299316327681 18346711558501112016018 13317019806359309264110 800392197203833779
683548319094046348 655249197148225209 0 0
1316736915091886173102 320529412990413753 163504603025308100 604837694073695961162
554675982892685534576 1687435744648778102040 1112312922454653796312 2277822676209294849859
866249027673613842 441880519074451775 12431895491645469660 6341608772341904939
1089609275139695465651 1014569348775867380086 3222740300898727094925 2062832010143288707927
16215859781328429909 12057387185626725068 23238547798287031120 17961463938518647341
280876450888362105829 239343542022839236850 26825304091456319000031 19443185722284301863994
2530926972849532019 2093264641633626068 2028230273774542323 0
0 4323035900206822526 0 0
3475987142886246824 3400241835001149740 0 0
2200941871788788528619 715802432712412480 365136514347571176 739232788553142637
377088525224634976 981986449834334473863 896864902889790011065 2867271438953327700184
1893898708990573442890 2952421789886973679807 2231963654908151801 1138542413184363009
3056396177545233902 1559092000435380777 0 0
1615295862453762221201 1509577670077888178480 4136417246407103620598 2578856284733410664245
61083263086330755535 47811187843696161329 22866347503578885458353 16653343188150859788266
23591734386243334680 22094187497345260836 42658391970542023850 29441713924721621757
11347408804671158499 5788403487417648035 3532237826107818556843 3273539006753997115951
9621633796753311651529 6159099173849865715980 5362504686523464739 4443219892956292122
272466651115972485764 199042323663930591227 25698702402460059554 11045199558906467885
10136764848813954819 30870228749952412229 20825569599836721465 31477428926653858686
275436231005523057 140502212228155021 13323898426920346549 12390441634207295490
44250186418164916269 28965248698673250194 24351582262868024312 18304500289103647296
193216771846725400564 163448928706712050263 18021764545460394746357 13071344338086718916970
3986931654551228413 3270957027296455362 3178127945785053674 0
0 1389741349828824690250 993477349677568709 506780698090019612
626877299181421432373 573491626234404888729 1804929126994943011653 1190969325645571397221
2095244089285732136397 3308988745232970832 1687941478308918663 3816557679723333544
1946856428945001111 1081635109917321868612 1009306010478529247454 2949226289064048045497
1861505900493271026264 24291357997922543612 19453001061739826506 4559055235175564768646
3319171363579426770052 10834122418799674044 10118387530430770442 22201644004438175935
15249518540529200493 3839792110679334263 1958708496979997660 640240108339540925365
593376168132683373680 1805337720524176625681 1160232153822956108203 11357974168495685568
9416472903444937735 867694418172591380723 630060044259032892012 63555516244748798752
29075646475687946628 26653706572386253078 81302488334222544620 53668696114598304914
106794329312112998981 600293647429492946 306214564229426506 51072490246786526880
47560209333407706817 151034421070229910728 96720926246972420415 3378448276228605569
2584962525442657052 12954935582880616058 11057140844197548696 1421689591949573117092
1031354994497444138580 601608483650517521 486970858336934157 475279516665568931
0 0 109659167464334263848 118439806135560970
60417087168123673 49161232799499786709 44953803515573069125 143234226467784265397
94536419180913360689 164239711765943111055 449900337327756683 229497740533181836
0 0 86045071531915453406 80341299801952609922
230645917386100712810 145215656047382266764 10345807639305169401 7909743171276938492
24802406058420495804 20349792363852036402 7495278768717813511203 5454083210379784274480
3438815292214771167 3228270639126656645 5271070790937341326 3661897472404354896
2774610709695438 1415350991991767 12699064580753644319 11831847579152120296
28599255429119555504 19582358486448076495 2180493565005944520 1112287110937298652
3200729360388604841 1632717505015486191 1084071687438854930675 1004531708894521313536
3012099403368959649186 1930954210953786664984 244384876681772693 206693243600617842
5281759761601374001 3896456806552491643 1332135295287560217 520214313860489414
474834777598032624 1503175631658448678 1042060499448516109 0
0 0 0 0
0 0 994160172439782840 720687159110225775
18919014775017250954 15795506243133209702 1544626123090382385783 1121028512170205854171
134490037929939522 114268400842977776 109742422317590283 0
0 51401329796658522 26220227170312587 50448655640842341233
46272074268963328883 140965290363888155756 92857887957396405277 192314707915946202233
140970255478675671 71910048582987502 959133862684054734 489261812209967039
92076065110461239455 85726609768128937684 272314249468691531309 174293467226176550245
2935048200382424844 2200377910518806779 0 0
24012533791684434991 20468195393738633503 2288740488063134015385 1659008690884717085457
475725671760335268 390910383802931070 379608227905515073 0
0 0 0 0
0 0 0 0
188484425379798516132 122245597960229183 62358451848774517 0
0 84049884493711500555 76758389053787623447 245740618659160380000
162341175583689649454 251074785497607949614 399993610035404167 204039921988234419
0 0 0 0
137524122032413251283 128525754277536603810 351805754742696638604 219343271981854055775
14666525663356070296 11161225449032390577 60807191063503305065 48349400904061489576
32371074802795902769504 23565893874935417429129 4798133521436570028 4502267976861399832
7226221967533766333 5032359094590837688 747993026126718 381557192088970
25650749197532285266 23992071374074261381 50141983248355309622 34491201048437135357
3193885806216841808 1629226553599525004 10171613840158958385 5188621123864404659
5138419848644757426115 4761980392002424511411 13803397946389321937489 8815509779217933772344
825279066816811549 685239727665893880 34732998962400921280 25504759669500490748
1690003895043875530 1552511260410930033 4510962694298281716 3084695310246412148
3706883092255773126 35281490019250807 17997368684263297 1511412015734568281
1407245925507585991 5154315781265694091 3399102822829024734 12828154559427044
8695780470493645 6588273976240408567 5455918459330666524 356227423358075681593
259877429309774594935 1233641294921655 1134693891682173 1059953733936736
0 0 912175698831389 465308079328183
13612436002371948452 12488930146831187050 38555139000721163137 25892556798681825269
42152682793134754400 1940284516212399 989754564548958 359377208852672907
183321172686129687 18005603718847724201 16740458701841973589 59395064167388272533
38808009430393148286 7231795276012181490 5285709207662660919 20605622082077784327
15817993658287640355 306374512979338473051 258559860686646408868 26712167331240039835905
19368907048432288942053 1038217745963060634 872093571728731036 840520877704718133
0 0 0 0
2995265934662299265 2925372950982624982 0 0
354759031957363361 180965403919315347 705980209424184985 360126120123264310
944492591763821665030 863816074657179494567 2713235802315390743367 1790674806829112009066
3072636502784030776426 1017274412431457779 518919769080235529 2727649219224852857
1391395562175722014 6773302815086692077 3455115640148981056 1602367146643328688072
1495601258000875677379 4320431086554332722472 2719918964280809703383 250839426134580932
203696772580323985 17212995673659343185 12605466730058539297 122043860644262879
113881219673170462 264834139049705296 182122979827358453 35257121908550759
17984938317173692 1820804222510767873 1691685192927073090 5926647927935705003
3904945442634197794 137020994017206399 112229348053166816 8162614856852175045
5974491199234226516 270793433251295796 249628454152649572 715377036560299986
479811856444742401 1102833957982763026 10302266309609301 5255267987727700
453007021581695221 421684529479794099 1536760764760815139 1012012818340153224
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 1615497339481939766 1199211980413359541
40989653038731631643 32933788793917287246 7882865516840106279162 5738814579798645620912
448873651173363885 421686339800039927 530070367932243333 373065684165820779
963080463840563 491275004850773 18557835347847739284 17332350581141084314
38410295662986313967 26374229171972881150 388458977470329680 198156014171475922
6326043369435047168 3226965039465172492 1108537099740211223642 1027465184167556527806
3120968359864023100592 2005203920582704912868 24603229750970793 20794883600405991
483286984588628992 359994762231454708 54427069279171392 49874720952329148
138632508632365857 97354346165408621 0 0
0 0 0 0
0 203723291725519997 145255708768021997 18852024996055126612
15658488988318298215 1449376569971795314374 1052294189183015371559 25616079383108086
22116376477792128 21116970998824235 0 0
11335792654579557 5782477996862229 48781061594628952541 44713517018546760848
136769273851181649704 90271826934734903520 177498491219655468721 29601411216336284
15099915308117813 957549857915978388 488453798778755184 85333843994900571151
79479370014674151357 250892104272578096714 160492039743084721760 452992711803964176
329268338994626145 5951960867138470250 4595984758946599150 22688830619439787767
19361086361345649157 2504575970555407149476 1816992668786792664016 63486833834951250
53578262592469121 51555252253029223 0 0
0 0 887283136208010226 867767195196117897
0 0 22880120415942605 11671331410362097
191083743108056623 97473337220403993 86241336036802368481 78871261535384176028
251006914826929980467 165655751807102860629 290498794774446261747 64216473303387438
32757333803464952 783835564437944686 399840755969491671 0
0 151831910037632314415 141767583841269622508 407818549951684608535
256844355225654269459 4401385586402052413 3319614582113655267 0
0 43745702203860257693 35784884011822335956 9971476295993549898711
7251708354468247019753 1352547879132478734 1270064371042509166 1875159986596289740
1309059061203213888 0 0 0
0 0 0 1818541635780525
927652552909962 0 0 22059361489914532107
20558899401008617209 49235274889038033175 33728932743703051931 989578093243635975
504791656368774463 0 0 5782504506905369619
2949701542435029288 1468957967140569198517 1361111357704737623298 4029733104939833832070
2577123697538388213957 87188528357951537 73725330003183358 1823388574264513877
1349781361198442722 187956911579713964 171808699521939735 520322906588108211
362360544283198868 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 491610151664783764 352571404020850436
0 0 30655088484377339062 25478163365273039099
2318473225775124491044 1682779969066004466250 54515066847005669 52155270527412942
0 0 0 0
0 0 0 0
26528333516581724 13532313930520304 0 0
75701383945098437573 69443872660329584654 210011120872954683281 138364847541507691997
70986477026947938 36210766550785751 0 0
1721410480046235280 878105177798402313 138239329243831782224 128702415482580077161
410977813699340832621 263232034589484624465 1236423548697708367 914386536374837392
0 0 0 0
34512751167137005124 29365737502523923779 2860323600332353444209 2070986419161884861673
188264172705791860 156354221420592800 151279261782978002 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 56802920014074811
28975621303925067 0 0 0
0 111479754861752329565 101687883921199682253 326186363725752062615
215619222737727343764 296549205780232104369 171047168060611059 87252520919787772
0 0 0 0
0 0 171244669591722985247 160204887908299113686
414229216573385600198 254888507092565982926 208099759306251963498 158896289041428294409
121542084457631864581 302488841558034522449816 220119705360695938622940 160190352663506523356319
69687785113708546406 65361806979259964510 53742575593136799120 50404182139777804414
108156488116647100245 75226530237921416730 84391274951555600437 58658172856123503431
44653934751831651784 22778327289840953445 33772217533765223202 17227476784814675735
51001417532372927965412 47250150630329361689519 37124033123449375892733 34395183480210409499023
133878191569577928987656 85199795875401420630624 97433009334332076889496 62009119394144978087980
12677108459234684435 10519631064109522586 9921634947202395000 8232516023238783780
556326990623395509217 408160876885863416197 440617171077817143532 323132167897012961833
25980041626137220790 23862701805200127979 20345431826615410429 18686119643719367474
69832346541860833983 47635365243121003190 54895284418163357160 37411625273334634876
568171046136773891 289828569810052174 448837322905080075 228955488421063996
24959948306035669060 23236272799469514551 19906836258969475874 18529629473361753159
84686514239277390498 55780082186987246796 67407365531262338280 44371381894432937107
101551852167601625033 74287998071000975118 76612611800473710486 56150612460618004596
3547935416316878032284 2987799505104111186249 2586241259282206494952 2177772871109031338488
285640607405678856878240 207027417113801348591551 207901843642389145827565 150693310503745774298068
12306138947672259996 11864561837985540798 9349421245732528847 9019180212701288129
0 0 0 0
4959256062482304698 2529755962899019051 3700152724414368833 1887477335368524219
10306877894151229568820 9421725497805958360332 7503821072580769691030 6859668088667337793041
29569933309759357520364 19519850665956810509272 21528103386265913243847 14212397831834295836018
14264803711962897870 7276589834294518644 10736490009436198360 5476768950781291069
90811478640802235224 46323657560093153135 66337717436101562019 33839397307726115650
17053350941780580640739 15916999586343756334373 12411592029069435927369 11585195087501036770306
45546708606642773986551 28606803667984945782621 33144304752404867286942 20818093168759674860269
11330691230230025956 9072228403919250584 7264397918122199056 1383792763394829372637
1010772098373712291064 1123832167527548248077 820711193747979128599 5060949590443966423
4728863580564120467 4052243228480983885 3786124005660997257 10337944887879890223
7117605448197514631 8281495022957991674 5700120125775842142 1790195869625893879
913193152135096022 1433097016456364684 731034186804750225 176176210570819641311
163466686917940820512 143532054755175619149 133165864386098169170 524592078513119314254
340842721948303936653 426531825362952629611 276990175868676510862 4823228344769213004
3966206385389732504 3843240113499653082 3161110602998866079 319650720817058198176
233372875802177748295 257169804180364079683 187693391354728129906 10932210210457600931
10049613436427014962 8762008174628423650 8053578810922221122 29753267907762126661
19856951894636361810 23904320217562669872 15941873938993937361 306960509243786384
156582997298449898 243686658940023644 124306502984622617 17987915895209436683
16757000993837182883 14509459372171820431 13515444792663549971 57299714188904903728
37328785315174917159 46080397013107295135 29996377141715156387 1392047887392329205
1067737892209384959 1128992109313901974 866205209309359821 2510490556881287382
2150450175738594127 2068319666178565432 1771499460540744431 352251866482075140508
256186505871856678996 288630555471076286068 209886868410169430411 202696557390095314
197938062827401906 164566517128881332 160713494382620777 0
0 0 0 47582427409145780
24272174687274642 38497047631645313 19637650198569429 11127404484962818629
10200419448302506729 9133997132447905544 8372331263366724047 32460172264434949443
21434240666707445565 26636438600356757492 17586464693629389172 184926931185202356
94332698487889670 149923563483747768 76477202210091353 0
0 0 0 21340628033301883328
19910596864473515365 17492700112440387212 16320042892304694859 61324162739725190594
39212081280135795830 50183735594031986943 32073858641005507584 107525140393063423778
80376705270036458151 60192928925213743871 302495868473557365518901 220026530605557049113941
160051394164771245698376 31418878166124476932 29497471198954390223 23721334294682155583
22272478128179977117 40561134495756346122 28416455465567892585 31068017045627169433
21749281541121393003 56384695044970193 28762281420665200 40288823873114382
20551649510951848 668150478018224164290 623168384987260112751 487537367368631804899
454731390474842969707 1448390541076505222407 992836691582458658046 1056211045846399965154
724058611849557887120 25117289834061641910 12812529324766450297 18631086843867679989
9503865588858549175 195545011116462566503 99749065515971416241 143069898750382961534
72981093316238010091 43643515623434865347008 40435110585575966268835 31745865536243109694681
29413538682269306789863 121149590751995717141654 77615845049794440768665 88120667144372220036531
56459542778580820154844 1897288133764123760 1604160586640717866 1450134670064578535
1226103245711797948 38635729183435808809 28673584134300297670 29696781154436315519
22027431773027246476 4128308384921773188 3776593517752104392 3150086349054492634
2881336286543176632 11048389408301734477 7720630455396111690 8488409363890674249
5927378872859970358 0 0 0
0 0 0 0
0 0 0 0
0 12848484627626768126 9159204851635528592 9474470560362755791
6764154183879210773 824345199149341817391 685606152570621407705 600967198842801697545
499752261624602581170 63562102482714433193678 46124220355705665141955 46256608451591736397291
33568703246083888558360 1395758892067904662 1332383946665484528 1034441836257821222
988038957502377058 0 0 0
0 711437850448323295 362910106219208526 521578296432984469
266061237592077353 2097187696564795644783 1922898410390148637994 1526357256595444744641
1399563544925416513909 5844939552577016472768 3851866779457302492063 4253818273648066750071
2803549201055541839623 1871582023901138500 954708876768230712 1376821178367040183
702327434182997810 44020067886794472454 22454986760271824359 32159090934281799914
16404608075770532421 3773975277978335318708 3513280635882534141957 2746213629282263646303
2556642083144222143965 11168051170434194485637 7146611597703562690498 8127610904273659953035
5201490692339939547751 30163136022869812062 22099848514838108839 22557976254426147234
16558486206244497474 92235992528020664672 71342829508391249205 67652781556947613404
52308594179974405095 962938062208627959527 820410336343671275917 701032365196714718492
597257576869937995002 91083605354137766596523 65991928643900115147858 66233505880536958088101
47990470494329962036773 3684593818392915941 3555109500558845657 2774629461711632497
2678600694094432269 0 0 0
0 0 0 0
0 13832827318539687046 13533555020648882408 10132625008112058907
9912604914876638196 0 0 0
0 1464364735652581124 746984099067052267 1082847531981792774
552369138924897245 2915292919882914625 1487114106380630155 2145752291662476625
1094565311076181884 3348150589052650283329 3057024100937266730683 2435464663343961666531
2223784896298907909352 9773227393795430595347 6453459669946277621478 7109429244752422105691
4694875398271216027091 4223819221079080358 2154603780508141244 3151971941876847289
1607845958021009582 12116570855282091796 6180759167272319340 8892177535027381581
4535970488108363687 0 0 0
0 5485401595425623000324 5125608166397617182498 3988641706450473112256
3727232277139775340480 13991118797437396281680 8711308183977347630034 10170805275857142113694
6332797894051808151872 4901223258518803712 4589587579285658620 4065427907367564261
3806901140204891113 8868848739431059274 6121981398786593239 7354774000222653180
5076569556042514293 2355952534389750574 1201790126803075173 1955970574848429672
997756147824539346 523075272011464670330 484840416931374834642 441399707884770203803
409125736587455379745 1459290044600713986967 938070402583294771227 1230040581516926856410
790516589292257210176 1116546233240626248 925210675511058264 766722668280557583
56905156796383934634 41579274809238932209 47153280268564089911 34450761913861825507
2305519522094321621 2115935525982941550 1910605548222765315 1753445170388623202
6436162080225636511 4343103118878981922 5334288694464740886 3599214132162429324
57415131536236735 29287915270849072 47514632306601690 24237591866231405
2782310733091306705 2587426774740266499 2305907570781521763 2144300040514793586
9258755066624773213 6064130737923838612 7669784437968725977 5022496251207515719
5044777282689196993 3790824104037538280 4191263522197225434 3149024143115444243
24703539751196141803 20971966006333112726 17801851059385546874 2580780156896929633526
1873285381472495347844 2180452233112800120019 1582604874336898947985 677193285760321527
657920262498359193 562333994507981851 546310556263514451 0
0 0 0 206204154749349592
105186379464869709 171500886939395899 87483966528690432 87156686207156292696
79782803871218718056 73738826171123091763 67497387149398034579 251891929777783921130
166208711041764371775 213069395445681895874 140587021789074576029 685839325073873654
349852094817590585 569894815056032990 290707878046451899 402969898494591144
205558150404366533 344372033516061389 175666913397260173 154905911616163294298
144498735545530668928 130889091034567875416 122095580681611786539 431434599766261708820
273680843561780080820 364143313948492516885 230929126349398612661 2091319280748172335
1954202887051830742 1722092450490837713 1609084482316875504 4185986367060807144
2879410527350050021 3451815772191536738 2373925839094301999 791239043286172612
403617329416503063 649577996173104163 331354902526324224 112406831205874007535
104213892741782544055 93696798528951491525 86863150372262880328 323160732427435412606
208553892780618428671 268980263452442414085 173526308344266189110 2023496699595599125
1673556474339390067 1384484352836163615 152360673568390295186 110812998980692137969
126642784792245829268 92089826187436423650 5163250942833969406 4735591053914641347
4283567723658270738 3928474267267240941 14387158127239290870 9529023138745717787
11947574160140644103 7909879050233208738 109437406353160112 55824891434933362
90167398231156384 45995107020181679 8834452444358163780 8228160885623061203
7355164158188559881 6850107049570323135 26582246902691073279 17102874590099574355
22090619065545328420 14205782960792954443 776882382422454361 593036560404035723
636108462642964821 485605540801328927 2073889468580298083 1773515749899359708
1739545027684579241 1487433934985824957 256075112892065713533 186018170060041100611
213310078757457804999 154933554772804949612 111086287329495073 108359253647072124
90980706634662436 88748703734997897 0 0
0 0 27786142001256225 14173932043035670
22742460500140084 11601109992378030 8481762973431887726 7764584112198520596
7083209711837671090 6483704359707757577 24757806326750936462 16346126565682731879
20671261895392188148 13646944285998373250 103766492114590604 52932112975954280
84953083993736698 43335243853539869 0 0
0 0 15478091422502779969 14445991291996793539
12895819815199949851 12035858058679791902 43019945363471359321 27314441394518098813
35764579869895611608 22695328522039860849 630287233289759057 591625126964063532
532958047829909103 500264097661678610 966080516970918596 671116433541540643
817057796346144674 567583385848486968 520251886838620 265384625507863
440265270086696 224582816097156 1311749145696877652 1221577614643260446
1123032631940380821 1045851161424349188 2988221397876294084 2044318868086795040
2557575742844587575 1749755577261264696 400371737713516407 204232807924429377
338494564582192862 172668769745293731 313418618194561352 159877330041392939
268701166396257519 137066602200938417 137159081035782195319 127090959178463025481
116914655980761162530 108332553374755665571 385349350903688436798 247546151776508981113
328351450047609169647 210915008368989659316 44871152629230426 37952844603530915
32101217862586285 969252038250235888 714978545660122838 819848103022970690
604759896270121395 95460651138629622 87121841269169170 80735469247524747
73682525572814530 275850670320719888 191216747499273546 233328471399311946
161737739362940826 0 0 0
0 0 0 0
0 0 0 0
0 182509380077742436 132193719393543834 154278534726553282
111742331860209247 182873311916492073404 132715224761795428516 156055895365498163014
113252591569925811083 20920126997607081 20085742882200355 17682381537764793
16976959887851692 0 0 0
0 9469916302735368 4830679628792591 8006015890180359
4083932384630791 5953528767656096058 5460128925911446763 5081585959333863876
4660443045255490769 16740477288915089037 11025436944281713156 14286263320543429040
9409040929958403062 25915370855053364 13219636801430959 21908033110871310
11175461944160012 94742230530731239 48328765363953403 81207734916787884
41424711499256266 10892574810353011610 10140040630253683348 9295791485676173404
8653626011789389327 32174914130770446326 20592560889924203978 27454967322207905583
17571118638902993598 538274570907529345 403435467023643516 455115975361052025
341113541845732642 0 0 0
0 2882221545449976009 2460722477469756156 2100772937492891631
304125932130484000205 220620571043784047261 258984105685797875996 187868288786031747973
71650892471087632 69575260501691179 60585835703165975 58831073936644191
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
22462613081091693 11458357598043058 18990176797144946 9687040230190865
0 0 0 0
10736888978098886594 9812952807164005125 9151918394997639621 8364208344050580056
31405561934890625226 20740262897964655519 26767935053285006262 17677496780265093864
73375455957581055 37429403705001246 62038597061584733 31646381809911529
0 0 0 0
0 0 0 0
18287780996855765043 17079312049370226363 15574178955918252694 14545233007807057812
48452169017918099090 30449923331907686499 41225881317643207555 25903054768083261066
31651660474323276701 29699867314636717309 23398376711199217818 21956042141877685215
44811883668797129060 31314762424793293750 33587533929503609644 23452675189063821107
8213798451353952 4189923921767152 5511980842207036 2811705269354230
229433399440599726516 214670975803052076214 167961223015993393882 157159724577038209526
439837141124452407626 302758676189518703692 321426383044736210804 221274506859117474356
23073007971799270808 11769724886812917009 16726304547032022109 8532220988794768152
95714654649590204250 48824806641547596406 70415634589864736434 35919575283205949605
44879017866503412292901 41581697108772432969204 32533268985631118574986 30144404083356928225613
121178476087963264973269 77424974137965527631878 87835805905985768760047 56124658676438397009179
198317964902153566487 145968276463525319792 151331756407415505412 111324256806749032068
10309184596016781385 9472703678598034389 7750030147764553615 7120879919441354747
26901548541824649337 18487289334263999792 20332542927896462247 13957291351829425978
203703451453400018 103910750823261843 155006467089335980 79070031768208795
8258050053058445077 7694643338065942137 6364911002473087063 5929608681498468393
28485429538756094903 18849429598158473718 21896941312037577696 14478162968104477376
135979706659251539 91836494996199584 62067441721821892 3033312182020535541227
2213090031532622681266 1614785921398927681647 11869719063731091 11065947818262048
8036752434863540 7495423569116795 0 0
0 0 9799701405296663 4998905632686835
6601974039513156 3367719468996974 117697149316826413235 107980474798178328888
85957485057138790369 78863611530840226072 332357226085859616683 223407383869509562624
242664310655214231217 163138803040230734310 20635228412056723 10526194143533407
13927131078160395 7104340337977504 3039395283144370438 1550419708978085967
2221017247939370738 1132958563922961405 152055260313054222549 141353952161289361800
110873008908639446996 103074530446909638782 502178065314183852408 328144122603546695150
366250476720801423914 239350151673760648541 52347530201621488358 37941028020460009461
27549689077045595200 231693792480924578569557 167960883174326909283991 121766848236530478288842
6121232658938228090 5883776799986046875 4466425020970524901 4295731009212014514
0 0 0 0
0 0 0 0
28181496626797203874 27485192579670700633 20701903872704270627 20187795310634155250
0 0 0 0
2687623834292114764 1370978294963623099 1929211840974116095 984106304838957652
7177481325610516944 3661290313162641206 5306362945235636522 2706817944644928829
8139843204630524686750 7443739273139233780797 5901927223058845983772 5397419766570271670859
23398043877014922387048 15434574857020457727686 16965451070336134975492 11192185406776233858040
7443231630636701737 3796851657507851076 5382168423079558041 2745486921842303988
26439853169457558369 13487179401688422290 19475364811228381129 9934538495311767866
54220222553207839123 27658166786619486216 39456369573491797271 20127007951456126270
13907171431150422424850 12976029946667164693964 10081058493043582036109 9406575126451600654676
37645434025183304171947 23711736062131576474599 27286494334627864333243 17187975056503941306830
673900320411399137 629147538458050486 517473567090270329 483052075744978659
1452938965376371860 1001086251260271937 1117379420957685752 769524162754336023
197331640461970627 100660439355786299 151087600383092528 77070986691080175
9647348735128646576 8970208813517833308 7482172446153911167 6955705250160477364
31703190986200882260 20950470055517448829 24532546594644589339 16200555826251618938
44058613571413144175 32307212317328466538 34022570945882236495 24937149286651332480
1512792922762569480 1395033045497738503 1158736706559271486 1068457245041612116
3943681538030981626 2656500761414817705 3030755086957286960 2039494218100934272
57574806608278986 29369366795137390 44094937644808637 22493178419341415
2405991875207119896 2241217496591400806 1864923340493501280 1736908391692431806
8248356037418443869 5449355253430165653 6377565518126452303 4210199551950354969
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 3452844787835326868
3241204046809613286 2480111386117833683 2328521334211167919 3865968657001330085
2728729769567544940 2811617821031853703 1983176141807338239 8879346939518360
4529425499285940 6133731351074813 3128865149269055 145815216848225112645
136153014409071074914 106275760573349836724 99237617429407745662 303432941951352654065
208267512040220675873 220897468252713446991 151630456473377892707 3168487904100799973
1616270881717758865 2246015855527919907 1145710552490304734 48853971475642512732
24920799429328961694 35755020369426146997 18238920282300792164 8950632582650553947801
8293863249484734190276 6494109985585787558904 6017875654589343037416 25181994799894162895271
16170847789885589573800 18272559659755822636385 11734976520252515808096 3497034652328903887
2610314374659498602 2547956401455460981 1900944866095147809 405936180108212115
371999019461211980 293650031664733609 269098927596112251 1005050397907426689
707791411495924968 731951149061727588 515118240278966263 0
0 0 0 0
0 0 0 0
0 0 0 1664697406060125062
1179746506280114882 837200806014730377 11835448897891585051668 8589929871645435310868
6234837039947942471941 177043295525069727 168647277499677642 126046137252691000
120132188565483118 0 0 0
0 94887152167644799 48402691043635244 66889231365465443
34120728949781296 397208362409843182550 364038648062649239368 288337088126181043113
264268349473499412905 1113077033699375051335 734278211521251500394 807941845451862206140
533036117439044179745 244077647661913217 124505949441543609 172629819423157295
88059843968073273 7701405401423268033 3928548151474431871 5617865031429018991
2865717636468617333 697680917914220710685 649624930372425524184 506281868193404066548
471431669077891912779 2052578185264190557824 1312608983430743614385 1489735255090318954974
952778271837058932104 3615388896796726594 2610128119814030955 2575115063444396113
1861958758780297204 20081482970203858862135 14562796804225475177930 14569899829684584968704
10566582458636315511314 417461912205140357 400807610081125877 298967500759358580
287187088203779269 0 0 0
0 0 0 0
0 6566834753396406152 6422457626740371529 4807884001985587592
4701732626684610372 0 0 0
0 189039494177085122 96430549580963851 133616940162200167
68159063952518651 1416522694986966931 722579493592715442 1042894833844843265
531988949825473498 693741686154995540470 634260752783131348532 503319627559559515385
460186011468309008610 2019084483399476159793 1332033905299097875652 1464966378962499760075
966545074284440308699 517161879719660811 263808388298874086 367610095485145763
187520833640911321 5799001994485526724 2958117042069032302 4254973286445493412
2170495717047868118 0 0 0
0 1217144675672059556116 1136223031192370863663 883033943626074097067
824364836849727361523 3260870409525777890992 2051798787555809688854 2365940795180206945859
1488835430322477393351 8846121463432014528 8304762434930670944 6547584754729732443
6147347053985400623 11487620009715847954 8047166210446732868 8628229248826910095
6039392417143208195 140854344582676 71850921512995 84229276369436
42966023827291 13220521088995406366 12410265784747252609 9782652947817680866
9183202873703290607 20936983873142099577 14523103315190214955 15442409417702296186
10713453070231328518 15265422682003722 7787013529735563 10713771181916487
5465179896160202 8442352807126946 4306511316545449 6383415983991572
3256231266486495 179078626450748859545 166854221518726066054 130159310100102596636
121278487322787880548 401559328969872536553 274962276765648369615 291767999927580005959
199796997100786313806 7037243098496038467 3589753678070711340 5115205585322470453
2609307054906698275 7927900743474341648 4044085226975983471 5900112788907888127
3009694462529025213 45944183310657887854 23436493342206231317 33451224250983548070
17063735558119281274 13314242791804162813208 12334058046934854857569 9647673644495978750868
8937839748956178942408 36720701080139970251537 23498332639369183816314 26605750622978390218521
17026528886178862176593 10984424262396336875 8151665958273865420 8279808797320168052
6141018339305739363 1169261214344260303 1069566201195942758 874928113711556145
800215770859376150 3140643024024974864 2194430185517655039 2366277378173108786
1652111749158193921 0 0 0
0 0 0 0
0 0 0 0
0 170604887566543 102063613457560 61063554127675
21158903153080106490 15592895463499717186 11492376868530427593 0
0 0 0 0
0 0 0 43873673202895
22380309667606 26245237196220 13387904245784 2055167795810476542
1875037339425015518 1516645099170490185 1383788759536962784 6017008204879504110
4165418431412997607 4434534781996448241 3070365648659342524 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 391808310575507803
373873379732088537 284324575191522820 271470389492974848 0
0 0 0 0
0 0 0 408693159482965353
393179071657981250 304567692953371272 292958220223930492 0
0 0 0 200287356074213730
102168173399057922 143765956856961748 73336158092780450 176950243544606166
90263726676645734 132372288839181295 67524157412814591 655822680076331571142
601450580585255537014 475618147889014034058 436204154534650806463 1824717575667122171357
1201605487788572207420 1323262836442243295388 871461688023917324664 527921346984289571
269296878130287776 380185515774823791 193935655554311532 491662676926351924
250801042135898083 367294937842403507 187360069220616058 13726694991377781739
7002096295861096228 9991368117332948083 5096676346994405720 1197795444254007996011
1114911886528743845127 868563526551675013643 808501350238824967321 3550534482792167545462
2272244777306039464904 2574917639634837218666 1648031578505164684856 8444245764711698225
6191520864893257761 4548309385524958475 26905735246531237159218 19484251970584913760121
14110613075989542064548 1034114727730955371 998093889286873849 763576007112621333
737382304824165498 0 0 0
0 0 0 0
0 1492347010848860969 1451196548120529734 1105189335798022384
1074559561118699136 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 409928170525226274 209107620312593571 297047860285989043
151526476220858889 439039685210087776 223957635503417974 327227413588805514
166921306405774665 0 0 0
0 1019993004118801838143 930697875113265654657 739080345915518466260
674399666310267070780 2982491030254582620174 1970169884528152337567 2161183090047967547687
1427743836902956864333 1179455962687072301 601649867841457103 863007581714301078
440227031708469210 1487335767995284829 758701805374359297 1104567636826991515
563448737165974791 0 0 0
0 0 0 0
0 1614143107574083080281 1508960822789421341029 1168844929194729626021
1092744712168472326353 4009753586120125001813 2481961038868885638387 2901994378027077936544
1796191942592941515056 24706326243993854443 23162409219785375786 21715476287527853139
40923301810580608313 28363258315160641207 38344270481889524555 26576631845781862815
14154285966249365633 7220213853158945249 13278877857117868996 6773661213782411093
8284066958768118160706 7674885104155076964716 7110724292958884307226 22105550685040662450831
14103488912861494863904 20480400931471396397399 13067408300429763645667 10071963572016438306
9247513486191452940 9430981901941986766 8659130745771402008 27593038356034525934
18728094028587632947 25835751288202403464 17536572432813532247 231908465272698926
118298352712345684 217014001618293634 110700568333159032 10696360642809747515
9951104262480010930 10002037085632179380 9305317530099004855 35913659680964524039
23578896351007130710 33587528262463773113 22052959791259451640 3989719057037463481
3858655995447200153 3743677764415441045 3620718070581638933 0
0 0 0 1449896879677675156
739603930658373283 1360372583028869316 693936874870514228 1593875653019073135309
1457330244966243970595 1476810511463885755568 1350333253884928585987 4580696804108346786855
3022786883366215815450 4244418383044648024339 2801030394605025231059 4389109210620086564
2238919518873055655 4118282295055096911 2100768555113151229 12175315321095179014
6210725186531181400 11296762641978728114 5762568476993727533 2684186287398576675756
2504676641845843265700 2486826958468309201056 2320592381121278913181 7238887670598560530877
4556427753814348835527 6706942076695969756628 4221879242614362537367 2255797104136595159
2107273051201235474 1968546262021411893 4610424892513093824 3170190493772667967
4306241154276191255 2961090052946236469 800694930482725607 408440852686646104
748457557975049906 381794153479643434 86539986778299323595 80264312423894024901
80687365285298500578 74837685186815256986 254972951087495784684 165240142177180866779
237780811355173642141 154109449977186136610 4898733599173013022 4499965924328202280
4574320810192936712 4202062651161529977 13489488029797451832 8969188627243145345
12595615682315041383 8375393078197810497 129936221607840115 66281500141872312
121532582642835625 61994737064119552 8318491499518635997 7746406371647013680
7765699315626717944 7231747538159725726 26058924400679779957 16905288362074970786
24334845935665753124 15788275203715241777 98533162952162913 96245813512545656
91950600021257123 89813668968136161 0 0
0 0 22808768343679661 11634934150773520
21316560225227013 10873746920676670 5708328751490169065 5230631073785679949
5317706161926134129 4872815894654343081 16627953665509945334 10973833850759341993
15490976198399087141 10223856320399436066 89390154006030513 45598628558822118
83467288659308783 42577327835580693 0 0
0 0 10866948102037242343 10137722370717507093
10124546824270964745 9445306086376173676 30973286771818777340 19761367628197273883
28862609984017608724 18416100157275315085 9713084809751452824 9120553931574180203
8564412628337482502 13579017450761040123 9474466797575062600 12750569625452968289
8896504388344601659 12775425793619176 6516846311784361 11937591325045895
6089460285313553 189701601421187714125 129973229433093598329 175904688869379620398
120525051387991889718 7026248202711809490 3584145094278873398 6594527823273791355
3363921094866813050 24259632267459884693 12375031378320390085 22525617680236413587
11490496745199063698 6284857252634967750283 5822453844917525600522 5394243097542560372304
17481896894471171677310 11203507473098472946305 16196693907676931178941 10380540480697462157878
1358049243061815366 1241195991941520681 1274859339428494521 1165191965594422798
3771603946039114777 2625238062332690232 3540461206159321232 2464381253686362904
0 0 0 0
0 0 0 0
0 0 0 0
384796707928851344 368361970432152381 361421083753843984 346008493141405151
0 0 0 0
185560800371793783 94656040201702082 174063061597252700 88790952200944208
294625697269908469467 270131431971752308808 273001417849479052769 250312150289976123597
822841069098829563933 542071986951106962738 762462726759007142219 502324505144036495552
496911587147497736 253478552989011544 466314544530400203 237870758184212819
5772489587478154454 2944592852377536717 5356444740178291625 2732365066590766701
532060340779650711718 495270821732560345696 492986694655127913323 458913346142478875689
1571873979552068367749 1005494233858976321772 1456596888748889484511 931822150967362011765
1122716226522459078 1086461517103486460 1054201748390338930 1020179184724648411
0 0 0 0
0 0 0 0
1460734418514895962 1429964931749152374 1357317237832843021 1328674216549830380
0 0 0 0
402686994635498259 205413838895654156 377877442505755929 192758289021575966
296982337314134209 151493052431752592 276633541739264735 141112969956726612
484800637626294217420 442711359928548778276 449124982843562281510 410145215386160180704
1415329314948848837830 934403061840710091879 1311247340610114386906 865735114544019385142
1224130882475438839 624438899765347543 1149108470078755493 586169370481033322
1262544614977312936 644034050253540079 1174258143606781975 598998418985667681
0 0 0 0
801931594822209159457 749161539136425080887 742849223069648734175 693990350304283243333
2063271555512695976109 1287181118672909019285 1911302290946595705546 1192451777595675138644
18282733319450801980 12615063409611843287 16780358399172143683 11578750864010205029
4811545884762674121 2454407826372252450 4421073486262543443 2255224750118926673
4338866830679471986443 2776103364878703683161 3966759771810448587104 2538103485942999615333
4753302885201130110 4361804939988886583 4002618776997074642 13287188249839940961
8959702752730580936 12192664863702980857 8222002255856435171 118657961444986860
60528369926647314 108913770018691265 55557780375769778 5772109551391277133
5366900012914697927 5294684218464154992 4923099200519770068 19154332585210767475
12533086658252472201 17571146617787127172 11497686573301590680 1386236660428888824
1346944617283684384 1273508060565133169 1237397408150040293 0
0 0 0 420053869812735928
214272820057951739 386097078423136692 196951190681194188 283225948351426767836
259050159564609694396 236943932329288994843 815227858988862158496 537715861820478799316
745650046623307222183 491848638502054499866 1400754332696980357 714535926568616377
1287180264084877250 656600890812798332 1712312953463661120 873464457127814617
1570736309519066667 801245084965208037 488705310393920885904 455920992828330526315
446890058702764658705 416924716358690397589 1331733302875738600424 840135350283442716713
1217697147533505497297 768220181430581405824 10072013551769441655 6916188066000533144
9247461622624232776 6350222382489528533 1717709899731325674 876217482345720593
1580523391599789074 806237553380056879 830509317817052783451 533524608441086067856
761483966062055789293 489206582817385757234 13318327993111173189 12206628677580600319
11187942309924601807 37243367562640062457 24576293842371930814 34136882546384659209
22527284692252153888 269429330709961158 137438044609104708 247338626230315369
126169400546783016 23387409474277583849 21774680720472419822 21433576233767133446
19956169434806902454 69089533802259364693 44220876658836632059 63316513534472053035
40527455871844798169 219010314075400032 213805960336323502 201904119747702277
197102970910086234 0 0 0
0 52523962030046178 26792890801868150 48465184411296990
24722476055432883 22655286430329586376 20712475038200724859 20775562258951532115
18994507610731290078 65981195321677243299 43531560974008750784 60508367652126766185
39922665209454000560 201166476075228907 102616619504008302 185529283872122382
94639963384540626 0 0 0
0 39710769381678555010 37069542971444225007 36417814445910199999
33996581106999195638 106490781459275211246 67027289066834130558 97667283226173916972
61477450846952330644 2056995903971994421 1429765576376611258 1877687366314552648
1305221706381896896 1208940600507035 616690216111281 1107750211928266
565072194039020 12867833640071973251 8808366295461812117 11788433856498433880
8069836508546980939 878363479475147310 448060197295551929 804073562923080936
410164319967775717 1430538729840718593 729729184453753818 1312340040656858687
669435092960512949 1345981346024996694322 862414632900264099825 1229019511919981905157
787499574062846541267 203445956622113895 185717642982527848 169540569010721794
585064546249307107 405776178938061904 533802117988406327 370247444458219531
0 0 0 0
0 0 0 0
0 0 0 0
46338732432485824 44470158766951061 42462878814640749 40750599075710168
0 0 0 0
21165461635640887 10796670328305718 19396971153619860 9894549267030348
63278021095458138190 41665820273636975172 57848496558277253538 38092802896685668685
57771954159350697 29469933329030984 52942275549280168 27006275855253312
429096089627539196 218885328306394951 393563437965732758 200759840070549495
41372885811615175978 38510489070178685091 37823748500695275957 35207971502930670433
122317916337131085692 78252947026094116235 111840078698736931917 71554917928769680089
154658262066629488 150114310740551265 141388032304229305 137228719248864350
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
49406663071188632 25202731808270735 45240997917712788 23077792880198634
0 0 0 0
37535246511864765393 34270140266936996964 31289576614200705421 109719968009796952497
72457749498177400488 100180699920116751678 66161842301613177364 159673656437193172
81450802176908163 146084491172067455 74518860888305939 0
0 0 0 0
0 0 0 61294622038751186283
57272407973316284344 55924172373196107122 52256536082837786242 156481733375380890894
97479391439990441954 142698941015712357783 88888090199278069204 5943035188129652640
4141243424780277974 5769826899385894137 4019707120965975919 699074403941030
356603413818221 649585186865711 331358570555817 21163881245001769580
14548194132728059416 19679889272472277269 13528664216921261910 2702219181721279688
1378423497777174771 2597726839576645583 1325121122927555736 4090569712370578280
2086632146262666198 3811558376575684094 1944306244645427318 7244429574537126770296
4628207735067490502523 6761091988897874882625 4319797072298945384006 3685874717211668753
2522587385992706619 3586309847378389335 2453748381906446308 28684964102245714
14632428345891510 27957060219323994 14261118785538443 1217915704903496763
1134115071400094326 1190584465928284979 1108621232614961130 4160885244458535572
2745471225550025902 4065053015565168842 2681752157097910122 1045657444466780
976168288043492 911487521503414 0 0
0 0 847350696479009 432240330016648
788942447032596 402445817400657 16375738742797792385 10987751124695345224
15225488070696954497 10216550732481493019 1797464740585334 916901061027379
1675082206672244 854472757059876 151430089351666517 77245693038072765
140866299378386952 71857019749373812 7715730100418424732 7171607434371904964
6666047202398034562 25415546918603135196 16594268770281262078 23625656501067939832
15426616687362934133 733655131781359312 706718684179025316 680899187150574309
0 0 0 0
0 0 0 0
0 0 0 0
303113076522791627 154620391265375426 290395675292972197 148133143745106736
273003707416317909 139261362597252185 254779491713204701 129965045213504826
1404892552256499227426 926682951162321466577 1310732202114438804675 864621531470167875578
862940323597472307 440192722808110366 828824728134314025 422790086210318869
1086898608292773426 554435625172984115 1013013036641571450 516746007395257654
3260689355159200436 1663303575263769816 3042002925615641890 1551749888143608787
834544766786039227125 778620160319002940775 726465975303033084654 2259265499460409998279
1422991139518491876537 2108222900105356234502 1327985892906911602474 213582612456711407
146923687659066957 208699912418507260 143549770243757543 28532021783890394
14554411252810558 27850320212809156 14206669859215890 4761652376719290861
3138816035963707600 4659060375784013632 3070722121849977929 577367350322263390
387510630209719136 564069971709169261 378499951672178003 8334918024598241
4251707979452037 8136350273110679 4150416990030193 363553107914778466
338454119247735461 355851051739156639 331271977002732155 1235309223911008957
813908764411209774 1208481599682459038 796100520457181230 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 448998505488877820 316205265549678058
431693981642686858 303949114133335074 864516715845581 440996853032337
814190290569685 415324943207749 17475178030530026490 11989555831367216654
16269861887475828549 11162998570527242135 337675863059966900 172251143586936322
321639272965324174 164070751426225056 2696225439924251769 1375366042412888189
2513284189008315470 1282046255224252876 1496237681311655409733 960666698647206912521
1392903695113595075040 894383671212615888325 117283413338134531 82412533500827287
112814264628007432 79254431459049333 0 0
0 0 0 0
0 0 0 0
0 0 19124749174702370 18250267754250902
17419286186950847 0 0 0
0 9910620745717168 5055486470476678 9420401270348209
4805421616934286 65618231764169743931 43274442642803629539 61094859326195115682
40293511103227739462 25780612658267655 13150895573397348 24538928529600622
12517502623132913 434752529639086970 221770723347043762 405258371524888669
206725518699406910 41167484403050727191 38329800330931481680 35688793820812772691
120921502778431992631 77296069075608077326 112601483581647628108 71983387038842628139
46075447493243247 44311972616707453 44057386923396037 42379299486931317
0 0 0 0
0 0 0 0
0 0 0 0
19956701005153982 10180071916333168 18985985845131329 9684902392234306
74503565160672596 38004861182366006 69513663734469683 35459472775682966
120411913854066906366 79431141786111044562 112089365606446132729 73945324072571495464
55668391660776516 28396889366982527 53077492959625664 27075251331776321
315118264129465561 160744332951601367 293612985796595546 149774319423171114
0 0 0 0
72597288798830639928 67766252333311743570 67568081265208289680 63073781306878335882
194525284102196709124 122393500274880235452 181061455879458696461 113930762448855513181
1539030942715453432 1075034145024214583 1495194845247891085 1044203007448618414
0 0 0 0
0 0 0 0
1593492857119759 812853380899626 1513008863672088 771797855680333
0 0 0 0
24389412205155429174 16698321631493952527 22751922605187763563 15577708541596483813
834237440720658335 425551153952787631 802956170707742960 409594329311105765
0 0 0 0
2775918201286606139 1416017953852079345 2590564804896867968 1321467712071294125
2212144032350616407179 1415568774616081382245 2066934611542772248783 1322764987566488747995
425993777387716075 296833001363881213 414200864927175155 288560589595860296
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 22649339839643007 11553608402786055
21703741072556467 11071250950497169 0 0
0 0 110487600224185300580 72751310747048696798
103148172469080187664 67922457267529613365 60423172532218773 30822340908556783
57963343145317805 29567562373061645 0 0
0 0 829868705786598833 423322627514442803
774405081588776517 395030191659013263 215348481965492583035 137824662129703689323
201030147538087192172 128669546696179963597 130014405746187912 125739814871454615
121624256974107206 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 48009544627022298 24490050577361083 46168031400179719
23550680033136621 0 0 0
0 0 0 0
0 179284674607598538965 118429770853308163892 167527216337985430939
110668757812364855487 143302768976368047 73099882270739520 138229198858375423
70511813798882139 0 0 0
0 0 0 0
0 0 0 0
0 96776513119386856077 90467885155146587906 84572753567874262016
240142965721316936634 148606740780304856509 224603804260293492268 139016546142233642786
20500781676648055334 14315236876386615902 10457611794425550854 7302316192607398232
542101220046759 276530144164746 141060226031551 72415372020893506098
50024111950666104443 34562285799053463903 10058261529119561298 5130799208410265298
2617261486073900598 58523373472005530970819 37291195412614057680401 23759233426158914426197
12629383166478029381 8665020241444102182 6442348806071210082 4420095745865133949
99260042189263485 50633337025192888 50633337025192862 25828467949050245
14066944646988690116 9303682841529478014 7175660351499956467 4745882618027137484
0 0 0 0
610194155129393 311264891954794 311264891954794 158778697155965
50916165460547987976 34404426411383005891 35106191543923660585 23726871196041027235
1248519733623490 636879846722451 636879846722452 324877475491736
440303234054683095 224602181819187109 303513206190826694 154824500591631333
70484373234054320534 46161185221861187820 48469916723166061798 31748252135019223476
0 0 0 0
0 0 0 0
0 0 0 0
1185171734737734359 604565528627178987 604565528627179123 308393684806482165
1871561293410462912 954698301980049094 1314983347436499205 670783464773405761
12456536154146669037602 8221450292248505542503 7968833947866358347057 5260131117154097646349
3277683368653695664 1671972356715996182 1671972356715996182 852886397861757259
6106931154348569204 3115194155752913663 4272005402812883253 2179183935078625218
35571333469811626353 18145220133780203161 23061239764952260259 11763721830897113253
19429445468099610927482 12214565057760498056894 12401426425587942503626 7795418089365669933600
1632057496975102961 1125835603377497134 832525510429125212 574297696066667136
282644791741272661 144179356395632167 73547036485594845 73407476520657701999
47884038790982760489 37445737648914992693 24426029052136435070 4594068272534588085
3082216642417609488 2343470766579526478 1572263224940174953 51673076044319306
26358847092686835 26358847092686835 13445857557613443 8784552115115775578
5755473374132201231 4481069905369625476 2935912746604506891 0
0 0 0 6851629603662342
3495070758004868 3495070758004868 1782863393101586 4183398831360843297
2765220811249677661 2133985018213131876 1410561130108271768 26280636340771185
13405961630980774 13405961630980774 6838487657641507 0
0 0 0 8080625032733216879
5185412361966911877 4121991101680660508 2645120090090708919 10081589059409025
7245677652671954 5142698767155763 3696077802023446 92625083739429
47248791946137 24101984583891 9437650594165321880 6483773121098186784
4454779455596716894 15283464531926813 7796216820884407 7796216820884406
3976912210662108 555170656126261416464 359219093809975895116 380506713236504340304
246235906790687950064 2459819121522464 1763615110781647 1254773299043919
899634095627948 0 0 0
0 0 0 0
0 0 0 0
0 549717280324564 280415157089836 280415157089836
143042002025644 27960611558194136545 18543114515764131789 19194346345722819014
12731279221858380919 1356906393901360 692168744226850 692168744226851
353080781871091 254134979703737363 129636274511091475 175210920676190049
89376484247066467 54096679056769110192 34990441454979454885 37134631353553833322
24023332793565951339 0 0 0
0 0 0 0
0 0 0 0
0 887032429146231 452482297474731 452482297474731
230814818940806 48525466526402671 24753226441826214 33570693133599446
17124677585385182 37453868078460659380 24711372658259866432 25640994602579873438
16918635927659138752 2287208395418790 1166723194729980 1166723194729981
595154781631382 192312674538028107 98100224917630086 132595066528923000
67637798084303241 0 0 0
0 69185708967549565049 44086076775970046982 47384270872750959211
30198099147755669628 8474233906824320782 5959099412048562842 4322774119080155715
3039784008166785085 116968711204827 59666669943014 30436442920658
20941966549493568929 14544034122190843337 10102989848579432137 6058027695941808206
3090248112646407802 1576360141785395069 48534399395827412249105 31094555450966523402201
19922135369176601216168 2272202303703654261 1593695245672254574 1159068467989137429
812956620910031711 0 0 0
0 0 0 0
0 0 0 0
0 36239408529686 18486010535624 18486010535624
9429861010101 5957590108377770321 4128875010052911470 4133009524337305876
2864957295220178823 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 179259292362936540 91441590844819506 91441590844819506
46645082807211829 197255009631085766 100621349359437929 139647146754073385
71235120298693413 2316193794680749540316 1526194615159596201793 1487570896693291566671
980322341226591287278 465618547876996985 237515724755424077 237515724755424009
121158660374064935 545132413992707965 278076380306387896 385204259524947018
196495756659835247 17002608189003798941 8673165674256113007 11034462807611479518
5628767245176341701 4422056832207576504424 2829048615502658958754 2839690746359922468578
1816944456012996866879 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 357942545762325411 182589339632576847 182589339632576949
93140274443925966 471914885570081454 240727536693106855 332479553003554244
169600464496229670 997525380173164788 508845630643452876 663541279509405010
338477684418730707 3928446552264980851100 2593864607478976180844 2517113444061088722848
1662170329059493856239 994615298320673548 507361174743997047 507361174743997115
258808970736960677 1562144798653165694 796862486936493286 1095372280435881821
558758112731924605 4162497961123101816 2123323318061426466 2753555184825736292
1404610401282193331 0 0 0
0 5655597524595079583776 3523155901974694415025 3614810982894330337878
2251445923042245111923 333495827058122270 224661716289801435 170118873974807036
114601728416252917 3107749542104999 1585287760156844 808667895676321
504207815552064188 330482492419444249 257200417131652107 168581748007854832
0 0 0 0
7524446785014465 3838280153733161 3838280153733162 1957937235715801
4982990153674353050 3291990776621801438 2541862911594671370 1679270679320219666
27278637207293063 13915049810992682 13915049810992680 7098177587502059
3322929541674278 1695052789457331 864659910182567 9486902930352556461
6082815834028556602 4839344642650058259 3102892739046828942 744542042357194441
496170070732186006 379796817819355782 253100299567613757 6110383552096052
3116955251303930 1589983665640508 1339004071313788238 867495951894663490
683036627081646170 442516585037519681 0 0
0 0 1994199802629472 1017257180987104
1017257180987104 518910979183414 1254096371186694996 828742428043007602
639724533899459789 422748104279136635 7664567396272857 3909756792041397
3909756792041397 1994398037434865 0 0
0 0 2407530183158210181 1543521492215344231
1228100295683326438 787362590194644460 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
1053943443513837123 730442206273745925 537624933497163631 372604379284502364
964452372214860416 642635739714909866 491974826224523616 327813602288985735
0 0 0 0
713889252571896 364160585940651 185761211385211 37290603840139878965
25124936281148806117 16933315428304370268 1488983615058472 759542385268103
759542385268103 387448612049438 54275894773773685626 35501707398735999483
36435657930338166515 23837003810153523966 0 0
0 0 0 0
0 0 0 0
0 0 144943670799667147 73936919342373393
37715810643407419 2346104240004494301264 1547562830195866323547 1020911986085369510536
386890534761996327 197355939070718712 197355939070718645 100672834269377409
3629199223101241745 1851283389991643589 2497754270268276759 1274124320151537728
3824213133493393756979 2412059862597205894819 2522848889143853301498 1591438669443656361846
132948297354908541 90371276742057313 67817983938201156 46099107070221488
261603517897506099 174060699142394427 133446035247738847 88789747093930357
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 50956170849082511
35991372561571836 25993148050404307 18359485415436011 0
0 0 0 0
0 0 0 5514902835205595
2813195801224035 1435033554082462 104211201626723468095 68752039718279591222
45364513361291361818 14026821696945721 7155193315549109 7155193315549109
3649921021953714 193691977661443678894 123947623210661616450 127789807119766448546
81789559995821096983 0 0 0
0 0 0 0
0 0 0 0
0 10784599631699122 5501310051756736 5501310051756735
2806262014271131 184281303620107694830 121588197423981390217 121351972551295463066
80075214779920540071 28854455969227782 14718887495360427 14718887495360415
7508221583942596 522102388358008645 266328581051606911 352172046931166082
179645762280831792 295328604192423190001 185757202529292057836 194491797322724271902
122348416975632846849 125967570900259771 88521081502588978 64257059849684703
45155307762300788 0 0 0
0 0 0 0
0 11283682797321 5755896344198 2936128507000
1711177331311385423 1184727561479134619 820399655007640605 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 27932283052102581
14248479755463695 14248479755463680 7268262854245155 141412828956182510
72135808834048929 99698969577351763 50857237377041278 355845295690205426498
227651637889921196201 234753738825384701550 150198802816612873857 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 21298552977684492
10864561280477386 5542099124805482 320668101544177158724 211774078485851141585
139870194045206373141 58056152498317132 29614905162222914 29614905162222927
15106798677244086 425486288325224575 217043939950085657 297577062048407978
151796426249086698 0 0 0
0 457698390186822082205 285126033612494826642 302426435036245513933
188427117641501822021 3763253549975922484 2493087590088165240 1919665568385128113
1271743809473355517 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 3135145467217753
1599262639461308 815796592764322 83779268184409200205 54717832024809981429
35742999191561222739 0 0 0
0 0 0 0
0 0 0 1061454563042733591
541456415311547551 276201224140601981 6086163670957546178997 3829115485332911794636
2408712171271258084549 1084164403839544687 717064049302374064 553040885733802971
365780075004882755 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
35884709591687360 18305075786111348 9337564755237691 355174149432460686815
227071502097397036335 145193122011899843072 0 0
0 0 0 0
0 0 0 0
0 0 75777226449284929 38654565936261675
38654565936261675 19718001538639079 0 0
0 0 577917076252308925533 363754977229917980664
369959314108163211943 232895596839510186927 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
0 0 0 0
165057377463441467 84197081093976089 42949600761200534 579912427582841075169
356505401980928560147 218828360163229596048
""".split()])


if __name__ == "__main__":
    print(json.dumps({"interval": ["57/20", str(verify_upper())]}))
