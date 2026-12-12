"""Hard-core model on the square lattice, upper bound.
Adapted from nikcron, #261465, 65434074c1cb819b0a8d7a86131194147d374931
(Apache-2.0). Changes include the vacancy estimate, two-sided pattern
charges, deeper exclusions, packed storage and fourth-power pricing.
This follow-up to TheBeems #268921 adds the observation square,
local corner and boundary tests, and two separate transfer bounds.
"""
import json
from array import array
from fractions import Fraction as R
from functools import lru_cache
from math import ceil, isqrt
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


P_MAX = 24
N_MAX = 20


def automaton(words, extras=None):
    """Prefix trie with suffix links. A transition to -1 is forbidden."""
    trie = array('i', [0, 0, 0])
    for s in words:
        v = 0
        for c in s[:-1]:
            u = trie[3*v+c]
            if u == 0:
                u = (len(trie)//3)
                trie[3*v+c] = u
                trie.extend((0, 0, 0))
            require(u > 0)
            v = u
        require(not trie[3*v+s[-1]])
        trie[3*v+s[-1]] = -1
    if extras is not None:
        flag = insert_double(trie, extras)
    suffix = array('i', [0])*(len(trie)//3)
    queue = array('i', [0])
    for v in queue:
        if extras is not None:
            flag[v] |= flag[suffix[v]]
        for c, u in enumerate(trie[3*v:3*v+3]):
            f = trie[3*suffix[v]+c] if v else 0
            if u > 0:
                require(f >= 0)
                suffix[u] = f
                queue.append(u)
            elif not u:
                trie[3*v+c] = f
    require(len(queue) == (len(trie)//3))
    require(trie.itemsize == 4)
    if extras is None:
        return trie
    return np.frombuffer(trie, dtype=np.int32).reshape(-1, 3), flag


W = 33


def squarebit(x, y):
    require(-15 <= x <= 15 and -15 <= y <= 15)
    return 1 << (x+16+(y+16)*W)


BOX = sum(squarebit(x, y) for y in range(-13, 14) for x in range(-13, 14))


def enclose(obstacles):
    # Start with every site outside BOX accessible. At each step
    # a non-obstacle becomes accessible from any accessible king neighbour.
    f = BOX
    obstacles &= BOX
    while True:
        t = f & (f >> 1) & (f << 1)
        z = obstacles | (t & (t >> W) & (t << W))
        if z == f:
            return z
        f = z


def impossible(a, b, pos):
    if a & b:
        return True
    # Every A cell touches an interior corner. No such corner touches B.
    block = b | (b << 1)
    block |= block << W
    c = block & (block >> 1)
    if a & c & (c >> W):
        return True
    # Either obstruction suffices. Use the accumulated turn to decide
    # which test to spend time on.
    if pos:
        f = enclose(block)
        c = f & (f >> 1)
        return bool(a & c & (c >> W))
    return bool(b & enclose(a))


# Search only at selected displacements of the last turn from the
# first, indexed by signed total turn in quarter-turns. These are
# search parameters. No completeness of this list is needed.
targets = {
    2: [(0, 1)],
    3: [(-2, 1), (-1, 2)],
    4: [(-3, -1), (-3, 0), (-3, 1), (-2, -2), (-2, 2)],
    5: [(0, -3), (-3, 0), (-2, -2), (-1, -3), (-3, -1)],
    6: [(0, -3), (1, -3), (-1, -3), (2, -2), (-2, -2), (3, -1), (-3, -1)],
    -3: [(0, -1), (-1, 0), (1, -1), (-1, 1)],
    -4: [(-1, -2), (-1, 2), (-2, 0), (-1, -1), (-1, 1), (-1, 0), (0, -2), (0, 2)],
    -5: [(-2, 1), (-1, 2), (-1, 1), (-2, -1), (1, 2), (-2, 0), (0, 2), (-1, -2), (2, 1)],
    -6: [(-1, 2), (1, 2), (0, 2), (-2, 1), (2, 1)],
    -7: [(1, 2), (2, 1)]
}
dx = (1, 0, -1, 0)
dy = (0, 1, 0, -1)
# A cell is labelled by its lower left corner.
left = ((0, 0), (-1, 0), (-1, -1), (0, -1))
right = ((0, -1), (0, 0), (-1, 0), (-1, -1))


def generate():
    neg = True

    @lru_cache(None)
    def branches(h, x, y, k):
        # h letters still to use, facing in direction k modulo 4.
        if abs(x)+abs(y) > h+3 or (not neg and k+(h+1)//2 < 2):
            return ()
        result = []
        for c in (0, 1, 2):
            r = k+1-c
            d = r % 4
            if h == 1:
                if (r < 0 and not neg) or (x, y) not in targets.get(r, ()):
                    continue
                more = (r > 0, x == -1 and y == 0 and d == 0)
            else:
                more = branches(h-1, x+dx[d], y+dy[d], r)
                if not more:
                    continue
            u, v = left[d]
            a = squarebit(x+u, y+v)
            u, v = right[d]
            b = squarebit(x+u, y+v)
            if c == 2:
                # The third A cell at a concave turn.
                u, v = left[k % 4]
                a |= squarebit(x+u, y+v)
            result.append((c, a, b, more))
        return result

    def visit(i, p, q, a, b):
        # One prefix with forced cells a,b and automaton state q.
        for c, u, v, more in p:
            t = g[3*q+c]
            if t < 0:
                continue
            if i == n-1 and c < word[0]:
                continue
            word[i] = c
            if i < n-1:
                visit(i+1, more, t, a | u, b | v)
            else:
                s = bytes(word)
                rev = s[::-1]
                if rev < s:
                    continue
                pos, repeat = more
                if repeat or impossible(a | u, b | v, pos):
                    bans.append(s)
                    if rev > s:
                        bans.append(rev)

    bans = []
    for n in range(2, P_MAX+1):
        if n == N_MAX+1:
            neg = False
            branches.cache_clear()
        word = bytearray(n)
        g = automaton(bans)
        visit(0, branches(n, 0, 0, 0), 0, squarebit(-1, 0), squarebit(-1, -1))
        del g
    branches.cache_clear()
    return bans


# Test whether the opposite corner cannot share this occupied witness.
def extra_charges(words, depth=14):
    # Reversed and reflected, with initial VCV starting at (0,0), facing east.
    forced = {(0, -1), (1, -1), (1, 0), (0, -2), (1, -2), (2, -1), (2, 0)}
    short = {s for s in words if len(s) <= depth}

    def visit(s, x, y, d):
        if len(s) >= depth or abs(x-1)+abs(y) > depth-len(s)+3:
            return
        for c in range(3):
            h = s + bytes((c,))
            if any(h[j:] in short for j in range(len(h)-1)):
                continue
            r = (d+1-c) % 4
            i, j = right[r]
            if (x+i, y+j) in forced:
                yield h[:0:-1]  # Prefix before completing VCV.
            else:
                yield from visit(h, x+dx[r], y+dy[r], r)
    return list(visit(bytes((0,2,0)), 1, 2, 1))



def double_charges(words, depth=14, reverse_depth=8):
    forward = [s + bytes((0,)) for s in extra_charges(words, depth)]
    reverse = [s[::-1] for s in forward if len(s) <= reverse_depth]
    short = {s for s in words if len(s) <= depth+reverse_depth-3}
    def legal(s):
        return not any(s[i:j] in short for i in range(len(s)-1)
                       for j in range(i+2, len(s)+1))
    both = [(a+b[3:], 4) for a in forward for b in reverse if legal(a+b[3:])]
    return [(s, 1) for s in forward] + [(s, 2) for s in reverse] + both


def windows(words, radius=6):
    # Bits 3-4 and 5-6 give small and large discounts in quarters.
    length = 2*radius+1
    short = {s for s in words if len(s) <= length}

    def mark(s):
        x = y = k = 0
        known = {(-1, 0)}
        missing = set()
        outside = {(-1, -1)}
        for index, c in enumerate(s):
            t = (k+1-c) % 4
            i, j = left[t]
            i += x
            j += y
            known.add((i, j))
            u, v = right[t]
            outside.add((x+u, y+v))
            if c == 0:
                # The opposite corner of the inner cell belongs to H.
                a, b = 2*i+1-x, 2*j+1-y
                known.update(((a-1,b-1),(a,b),(a-1,b),(a,b-1)))
            if c == 2:
                # Straight continuation's left cell, and occupied missing cell.
                a, b = left[k]
                known.add((x+a, y+b))
                missing.add((x+u, y+v))
            if index == radius:
                X, Y, I, J, T = x, y, i, j, t
            x, y, k = x+dx[t], y+dy[t], t
        single = False
        if s[radius] == 0:
            # At a double visit the opposite cell also has an H corner.
            a, b = 3*X-1-2*I, 3*Y-1-2*J
            single = not outside.isdisjoint(((a,b),(a-1,b),(a,b-1),(a-1,b-1)))
        xs, ys = zip(*(known | missing))
        inside = min(xs) < X <= max(xs) and min(ys) < Y <= max(ys)
        large = (1 + 2*single if s[radius] == 0 else 2) if inside and s[radius] != 2 else 0
        small = 2*single
        if s[radius] and s[radius+1]:
            # Test the interior cell on this separating edge.
            nx, ny = -dy[T], dx[T]
            if any((u-I)*nx + (v-J)*ny >= 0 for u,v in outside):
                small = 1
                corners = 0
                for a,b in ((I,J), (I+1,J), (I,J+1), (I+1,J+1)):
                    if all(p in known for p in ((a-1,b-1),(a,b),(a-1,b),(a,b-1))):
                        corners += 1
                if corners >= 2:
                    small = 2
        return 8*small + 32*large

    def visit(s):
        if len(s) == length:
            m = mark(s)
            if m:
                yield s, m
            return
        for c in range(3):
            t = s + bytes((c,))
            if not any(t[j:] in short for j in range(len(t)-1)):
                yield from visit(t)
    return list(visit(b''))


def insert_double(trie, extras):
    active = []
    for s, mark in extras:
        v = 0
        for c in s[:-1]:
            u = trie[3*v+c]
            if u == 0:
                u = (len(trie)//3)
                trie[3*v+c] = u
                trie.extend((0, 0, 0))
            require(u > 0)
            v = u
        active.append((v, mark << (7*s[-1])))
    require(array('I').itemsize == 4)
    flag = array('I', [0])*(len(trie)//3)
    for v, m in active:
        flag[v] |= m
    return flag


def prices(mem, flag, lam, tilt, z, large):
    t = lam/(1+lam)
    disc = 1/(1+lam/(1+lam)**4)
    tab = np.empty((3,4,7,3), dtype=np.int64)
    for bonus in range(3):
        for vac in range(4):
            for mode,(p,r) in enumerate(((0,0),(0,0),(1,2),(2,2),(2,0),(0,0),(0,0))):
                for c,(a,b,j) in enumerate(zip((p,r,0),(tilt,1,1/tilt),(0 if large else 1,2,1 if large else 2))):
                    s = t**(2*(a+bonus))*disc**(j+vac)*(b/z)**4/(1+lam)**2
                    w = isqrt(isqrt(int(s*Q**4)))+1
                    require(0 < w <= Q and w**4 >= s*Q**4)
                    tab[bonus,vac,mode,c] = w
    idx = np.frombuffer(mem, dtype=np.uint8)
    flags = np.frombuffer(flag, dtype=np.uint32)
    out = np.empty((len(idx),3), dtype=np.int64)
    for c in range(3):
        m = (flags >> (7*c)) & 127
        bonus = (m & 1) + ((m & 6) == 2)
        vac = (m >> 5) if large else ((m >> 3) & 3)
        out[:, c] = tab[bonus, vac, idx, c]
    return out


Q = 1 << 23


def modes(g):
    # Modes 0..6: neutral, lone V, VC, other C, VS (except VSVS),
    # VSV, VSVS. Check that the trie already remembers this information.
    n = len(g)
    require(n < 2**31)
    mem = bytearray([7])*n
    mem[0] = 0
    queue = array('i', [0])
    tag = [(1, 0, 3), (1, 4, 2), (1, 0, 3), (1, 0, 3),
           (5, 0, 3), (1, 6, 2), (5, 0, 3)]
    raw = memoryview(g).cast('B').cast('i')
    for i in queue:
        for j, k in zip(raw[3*i:3*i+3], tag[mem[i]]):
            if j < 0:
                continue
            if mem[j] == 7:
                mem[j] = k
                queue.append(j)
            require(mem[j] == k)
    require(len(queue) == n)
    del queue
    require(g.min() >= -1 and g.max() < n)
    return mem


def block_test(g, w):
    n = len(g)
    x = np.full(n+1, 1 << 34, np.int64)
    x[-1] = 0
    for i in range(1, 73):
        require(x.max() < 1 << 38 and x.min() >= 0)
        v = w[:, 0]*x[g[:, 0]]
        v += w[:, 1]*x[g[:, 1]]
        v += w[:, 2]*x[g[:, 2]]
        v += Q-1
        x[:-1] = v >> 23
        if i == 64:
            prev = x.copy()
    require(np.all(x <= prev))
    return int(prev[0])


def upper_bound(lam):
    tilt, z = R(151, 100), R(999999, 1000000)
    t = lam/(1+lam)
    disc = 1/(1+lam/(1+lam)**4)
    words = generate()
    require(len(words) == 3429119)
    extras = double_charges(words, 16, 11)
    require([sum(m == i for s, m in extras) for i in (1, 2, 4)]
            == [2432, 42, 97423])
    marks = windows(words)
    require(len(marks) == 182236)
    g, flag = automaton(words, extras + marks)
    del words, extras, marks
    require(len(g) == 8440861)
    mem = modes(g)
    k = ceil(z/(1-z))
    require(k*(1/z-1) >= 1)
    r = 128
    L = r*k
    require(L > max(64, P_MAX+1))
    tail = (L**2*(1-z)**2 + 2*L*z*(1-z) + z*(1+z))/(1-z)**3
    for large, expected in ((False, 29513218853), (True, 29887843633)):
        root = block_test(g, prices(mem, flag, lam, tilt, z, large))
        require(root == expected)
        factor = 36*(1+lam)*tilt**(-4)*t**(-4)*disc**(-64)*3**7*root / (1 << 34)
        require(factor*tail / (1 << r) < R(1, 4))


if __name__ == "__main__":
    hi = R(45821, 10000)
    upper_bound(hi)
    print(json.dumps({"interval": ["2.538", str(hi)]}))

