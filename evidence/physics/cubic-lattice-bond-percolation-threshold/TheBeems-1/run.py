"""Exact finite comparison extending LTS pull requests #262674 and #267461."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
import json

P = Q(342226, 1000000)
Q0 = 1 - P
INITIAL_SEPARATE = Q(3, 10)
K = 5
M = 10**7
E, D, F = (Q(n, M) for n in (3083800, 1277460, 3083820))
A = E + D
LAW = {0: 1806340, 5: 329053, 6: 489523, 7: 458884, 8: 787937,
       9: 489523, 17: 489520, 18: 329050, 19: 458890, 20: 169958,
       24: 319565, 25: 483621, 26: 458887, 32: 787940, 34: 489520,
       36: 319562, 37: 458887, 38: 483621, 44: 169958, 45: 219761}
H, B = Q(616799, 1000000), Q(4361, 10000)
ARCS = tuple(permutations(range(3), 2))


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def closure(seed, graph):
    # A simple route in a graph on three vertices uses at most two arcs.
    for _ in range(2):
        before = seed
        for i, (a, b) in enumerate(ARCS):
            if (graph >> i) & 1 and (before >> a) & 1:
                seed |= 1 << b
    return seed


def audit_cells():
    check(0 < E < F and D > 0 and E + 3*D + F == 1, "reference law")
    check(A >= Q0**2 and 0 < INITIAL_SEPARATE <= P, "edge comparison")
    check((1-INITIAL_SEPARATE)**2 >= B >= H*H and 0 < H <= Q0, "exit constants")
    check(all(0 <= g < 64 and w > 0 for g, w in LAW.items())
          and sum(LAW.values()) == M, "directed law")
    # Empty, full, and undirected pairs 01, 02, 12.
    partitions = {0: E, 63: F, 5: D, 18: D, 40: D}
    for seed in range(8):
        ref = Counter()
        directed = Counter()
        for g, w in partitions.items():
            ref[closure(seed, g)] += w
        for g, w in LAW.items():
            directed[closure(seed, g)] += Q(w, M)
        check(ref == directed, ("seed law", seed))

    # Only the two cross arcs are exposed. External reach of a neighbour
    # additionally rules out that neighbour's incoming arc to terminal 0.
    checks = 0
    for cross in (0, 8, 32, 40):
        for reached, useful in product(range(4), (1, 2, 3)):
            if reached & useful:
                continue
            # A cross arc leading into usefulness makes its tail useful.
            if (useful == 1 and cross & 32) or (useful == 2 and cross & 8):
                continue
            forbidden = 4*int(bool(reached & 1)) + 16*int(bool(reached & 2))
            mass = miss = 0
            for g, w in LAW.items():
                if (g & 40) != cross or g & forbidden:
                    continue
                mass += w
                if not g & useful:
                    miss += w
            if mass:
                check(miss >= (B if useful == 3 else H)*mass,
                      ("conditional exit", cross, reached, useful))
                checks += 1
    return checks


def lifted(m):
    # Output counts (extra A records, B records, C records).
    p, q = P, Q0
    out = Counter()
    if m == 1:
        bound = 3*K-1
        tail = [q*p**j for j in range(bound)] + [p**bound]
        for r, s in product(range(bound+1), repeat=2):
            w = tail[r]*tail[s]
            extra = min(K-1, r//3+s//3)
            y = min(K, (r+2)//3 + (s+1)//3)
            z = min(K, (r+1)//3 + (s+2)//3)
            out[extra, y, z] += w
    else:
        hits = [comb(m, j)*p**j*q**(m-j) for j in range(m+1)]
        for y, z in product(range(m+1), repeat=2):
            w = hits[y]*hits[z]
            if y and z or not (y or z):
                out[0, y, z] += w
            else:
                cross = y+z
                for j in range(cross+1):
                    out[0, y or j, z or j] += w*comb(cross, j)*p**j*q**(cross-j)
    if isinstance(p, Q):
        check(sum(out.values()) == 1 and min(out.values()) > 0, "physical law")
    for (extra, y, z), w in out.items():
        if not y or not z:
            check(extra == 0, "return without both terminals")
    if isinstance(p, Q):
        d = q**m*((q+p*q)**m-q**m)
        check(out[0, 0, 0] == q**(2*m), "neither")
        for swap in (False, True):
            check(sum(w for (_, y, z), w in out.items()
                      if (z if swap else y) and not (y if swap else z)) == d, "one")
    return out


def geometry():
    a, b, c = (0, 0), (1, 0), (1, 1)
    def outside(x):
        return {(x[0]+i, x[1]+j)
                for i, j in [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]} - {a,b,c}
    la, lb, lc = map(outside, (a,b,c))
    check(len(la) == len(lb) == len(lc) == 4 and len(lb | lc) == 7, "geometry")
    # Ignore useful heads exclusive to A. Count all other useful patterns.
    heads = sorted(lb | lc)
    return Counter((len(s & lb), len(s & lc), len(s & la))
                   for mask in range(1 << len(heads))
                   for s in [{x for i, x in enumerate(heads) if mask >> i & 1}])


def cross_check():
    # Directly replay every extra directed wiring on the three pins.
    partitions = {0: E, 5: D, 18: D, 40: D, 63: F}
    for seed, extra in product(range(8), range(64)):
        ref, test = Counter(), Counter()
        for g, w in LAW.items():
            test[closure(seed, g | extra)] += Q(w, M)
        for g, w in partitions.items():
            ref[closure(seed, g | extra)] += w
        check(test == ref, ("external wiring", seed, extra))
    # Count visits on a line explicitly, and replay individual hit bits.
    trial = Counter()
    bound = 3*K-1
    for r, s in product(range(bound+1), repeat=2):
        counts = Counter(k % 3 for k in range(-s, r+1) if k)
        key = min(counts[0], K-1), min(counts[1], K), min(counts[2], K)
        trial[key] += P**(r+s)*Q0**((r < bound) + (s < bound))
    check(trial == lifted(1), "line audit")
    for m in set((2, K)):
        trial = Counter()
        for bits in product(range(2), repeat=3*m):
            left, right = bits[:m], bits[m:2*m]
            y, z = sum(left), sum(right)
            if y and not z:
                z = sum(a and b for a, b in zip(left, bits[2*m:]))
            elif z and not y:
                y = sum(a and b for a, b in zip(right, bits[2*m:]))
            n = sum(bits)
            trial[0, y, z] += P**n*Q0**(len(bits)-n)
        check(trial == lifted(m), ("multiple lift audit", m))


def certify():
    cross_check()
    n_exit = audit_cells()
    lo = (Q(1), H, H*H, B*H, B*B)
    cases = geometry()
    check(sum(cases.values()) == 128, "useful patterns")
    margins = []
    count = 0
    for m in range(1, K+1):
        prob = lifted(m)
        f = Q0**(m-1)
        dn = A*f*f - prob[0, 0, 0]
        d = sum(w for (_, y, z), w in prob.items() if y and not z)
        dd = min(0, (D + E*(1-f))*f - d)
        check(A*f >= Q0*prob[0,0,0] + d, "one exterior seed")
        for (t, u, v), copies in cases.items():
            gain = sum(w*(1-Q0**(extra*v+(y-1)*t+(z-1)*u))
                       for (extra, y, z), w in prob.items() if y and z)
            check(gain >= 0, "gain")
            for i, j in product(range(2), repeat=2):
                x, zeta = (Q(1), 1/lo[t])[i], (Q(1), 1/lo[u])[j]
                margin = dn*(x*zeta-1) + dd*(x+zeta-2) + gain
                check(margin >= 0, ("corner", m, t, u, v, x, zeta))
                if t+u:
                    margins.append((margin, m, t, u, v, i, j))
                count += copies
    worst, *where = min(margins)
    check(count == 512*K and worst > 0, "strict margins")
    print("nonempty exit tests", n_exit, "distinct count triples", len(cases))
    print("corner tests with multiplicity", count,
          "minimum nontrivial margin in billionths rounded down", worst*10**9//1,
          "at (m,t,u,v,upper_x,upper_w)", tuple(where))
    # Ponitz--Tittmann: mu_3 <= 4.7387, a lower endpoint allowed by the brief.
    lower = Q(211, 1000)
    check(lower*Q(47387, 10000) < 1 and P < Q(3423, 10000), "endpoints")
    return [str(lower), str(P)]


if __name__ == "__main__":
    print(json.dumps({"interval": certify()}))
