"""Entropy of the classical Henon map. Apache-2.0.
Adapted from ururk #270634, rgoldman73-dev #263399 and jaykobdetar #261688.
Conformal charts, transfer by return types, conditioned derivative
products, paired growth, and two-sided control of the first low exit.
See README.md for the argument and attribution.
"""
import json
from fractions import Fraction as Q
from math import isqrt

import numpy as np

LO = "0.46469925638150530472874437751318275375134370866588181847733776333828420806284360035578904685950136768245149775"
HI = "0.6055"
S = 10**8
RHO = 65427100
KAPPA = 54557000
ALPHA = 0
BETA = 7500000
LAG = 6
LEVEL = 12


def series(x, n):
    assert x >= 0
    p = u = Q(1)
    for j in range(1, n + 1):
        u = u * x / j
        p += u
    return p, u


def exp_lower(x, n=56):
    return series(x, n)[0]


def exp_hi(x, steps):
    # 0<=x<(steps+2)/2
    assert 0 <= 2 * x < steps + 2
    p = u = Q(1)
    for j in range(1, steps + 1):
        u = u * x / j
        p += u
    return p + 2 * u * x / (steps + 1)


def det_sign(a):
    d = 1
    # fraction free elimination
    n = len(a)
    for k in range(n - 1):
        pivot = a[k][k]
        assert pivot != 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                y = a[i][j] * pivot - a[i][k] * a[k][j]
                assert y % d == 0
                a[i][j] = y // d
        d = pivot
    return a[-1][-1]


def calc_tower(n):
    # compressed tower of Newhouse et al., equations (11), (12).
    r = (2, 2, 2, 2, 5, 5, 6, 5, 2, 2, 6, 7, 6)
    rows = (
        "1111110000110",
        "0000000100001",
        "0000000010000",
        "0000000001000",
        "1120000000000",
        "1100000000000",
        "2000000000000",
        "2220000000000",
        "0000000011000",
        "1111111100000",
        "2222200000000",
        "2220000000000",
        "2222200000000",
    )
    assert (
        len(r) == len(rows) == 13 and sum(r) == 52 and all(len(i) == 13 for i in rows)
    )

    def test(x, y):
        return (
            det_sign(
                [
                    [x**k * (i == j) - int(s) * y**k for j, s in enumerate(row)]
                    for i, (k, row) in enumerate(zip(r, rows))
                ]
            )
            < 0
        )

    x = Q(n)
    d = 10**115
    v = int(d * exp_hi(x, 96)) + 1
    assert test(v, d)
    return v


poly = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)]


def markers(d, x, z, outer):
    out = np.ones(len(x), dtype=bool)
    for (a, b), (c, e) in zip(poly, poly[1:] + poly[:1]):
        h, k = c - a, e - b
        if outer:
            out &= (
                h * (300 * (z + (h < 0)) - d * b) - k * (1000 * (x + (k > 0)) - d * a)
                <= 0
            )
        else:
            out &= (
                h * (300 * (z + (h > 0)) - d * b) - k * (1000 * (x + (k < 0)) - d * a)
                < 0
            )
    return out


def graph(K=10, start=5, outside=False):
    R = 3 * (1 << start) // 2
    x, z = np.mgrid[-R:R, -R:R].reshape(2, -1).astype(np.int64)
    for k in range(start, K + 1):
        d = 1 << k
        R = 3 * d // 2
        span = 2 * R
        if k > start:
            x = np.repeat(2 * x, 4) + np.tile([0, 0, 1, 1], len(x))
            z = np.repeat(2 * z, 4) + np.tile([0, 1, 0, 1], len(z))
        good = ~markers(d, x, z, False) if outside else markers(d, x, z, True)
        tag = np.sort((x[good] + R) * span + (z[good] + R))
        x = tag // span - R
        z = tag % span - R
        xl = np.minimum(x**2, (x + 1) ** 2)
        xh = np.maximum(x**2, (x + 1) ** 2)
        l = (10 * d * d + 3 * d * z - 14 * xh - 1) // (10 * d)
        h = (10 * d * d + 3 * d * (z + 1) - 14 * xl) // (10 * d) + 1
        cnt = h - l
        f = np.repeat(np.arange(len(x)), cnt)
        y = np.repeat(l - cnt.cumsum() + cnt, cnt) + np.arange(cnt.sum())
        nxt = (y + R) * span + (x[f] + R)
        g = np.minimum(len(x) - 1, np.searchsorted(tag, nxt))
        ok = tag[g] == nxt
        f = f[ok]
        g = g[ok]
        while True:
            a = np.bincount(g, minlength=len(x)) > 0
            b = np.bincount(f, minlength=len(x)) > 0
            ok = a[f] & b[g]
            if ok.all():
                break
            f = f[ok]
            g = g[ok]
        keep = a & b
        p = keep.cumsum() - 1
        f = p[f]
        g = p[g]
        x = x[keep]
        z = z[keep]

    return x, z, f, g


def trap():
    vertices = [(Q(x, 1000), Q(y, 1000)) for x, y in poly]
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    for (x, y), (u, v) in edges:

        def side(a, b, x=x, y=y, u=u, v=v):
            return (u - x) * (b - y) - (v - y) * (a - x)

        assert sum(side(*p) < 0 for p in vertices) == 2
        for (a, b), (c, d) in edges:

            def image(t, a=a, b=b, c=c, d=d, side=side):
                h = a + t * (c - a)
                return side(1 + b + t * (d - b) - Q(7, 5) * h * h, Q(3, 10) * h)

            f = image(0)
            A = (image(1) + image(-1)) / 2 - f
            B = image(1) - f - A
            assert max(f, image(1)) < 0
            if A < 0 and 0 < -B / (2 * A) < 1:
                assert image(-B / (2 * A)) < 0


def geometry():
    trap()
    out, _, _, _ = graph(5, outside=True)
    assert len(out) == 3 and 2 * (int(out.max()) + 1) < -(1 << 5)
    d = 1 << LEVEL
    x, z, f, g = graph(LEVEL)
    assert len(x) == 317622 and len(f) == 974424
    assert 10 * x.min() >= -13 * d and 10 * (x.max() + 1) <= 13 * d
    assert np.all(z[g] == x[f])

    return x, z, f, g


def log_fixed(a, b):
    # Bounds on S**2 times ln(a/b), for 1 <= a/b <= 2.
    assert b <= a <= 2 * b
    g, h = a - b, a + b
    s = S * S
    g2 = g * g
    h2 = h * h
    low = high = 0
    u, v = s * g // h, -(-s * g // h)
    for j in range(1, 24, 2):
        low += u // j
        high -= (-v) // j
        u = u * g2 // h2
        v = -(-v * g2 // h2)
    return 2 * low, 2 * high + 3 * v


LL, LU = log_fixed(2, 1)


def log_up(a, b):
    # Return an integer upper bound on S times ln(a/b).
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    a <<= max(-k, 0)
    b <<= max(k, 0)
    if a < b:
        a *= 2
        k -= 1
    return -(-(log_fixed(a, b)[1] + k * (LU if k >= 0 else LL)) // S)


def one(i, d):
    x = max(abs(i), abs(i + 1))
    x = 100 * x + d  # add 0.01 for the complex disk
    d *= 100
    h = 14 * x
    return log_up((h + isqrt(h * h + 30 * d * d) + 1), 10 * d)


def signmetric(x, z):
    if x < 0 <= z:
        return 26
    if z < 0 <= x:
        return -36
    return 0


def weight(x, z, y, d):
    # X coordinates in units of 1/m. Matrix denominators are 10*m.
    m = d * d
    scale = 10 * m
    h = d * x
    l = d * y
    coords = [(h, h + d), (l, l + d)]
    # enclose x_2,x_3,x_4
    for _ in range(3):
        (a, b), (c, e) = coords[-2:]
        low = (scale * m + 3 * m * a - 14 * max(c * c, e * e)) // scale
        x0 = min(max(0, c), e)
        high = -((-scale * m - 3 * m * b + 14 * x0 * x0) // scale)
        # for the final sign even an empty overapproximation can be left loose
        coords.append((low, high))
    p = signmetric(x, z)
    end = {signmetric(i, j) for i in coords[4] for j in coords[3]}
    v = 0
    mat = [(1, 0, 0, 1)]
    for aa, bb in coords[:4]:
        q = max(aa, min(bb, -m // 4))
        v += 14 * q * q + 7 * m * q - 10 * m * m
        mat = [
            (-28 * j * A + 3 * m * C, -28 * j * B + 3 * m * D, scale * A, scale * B)
            for j in (aa, bb)
            for A, B, C, D in mat
        ]
    mx = 0
    # Impose the trace bound on every corner of the four intervals.
    for A, B, C, D in mat:
        e = (
            30 * (100 * A * A + 30 * C * C)
            - 2 * p * (100 * A * B + 30 * C * D)
            + 100 * (100 * B * B + 30 * D * D)
        )
        h = 2 * (30 * A * C - p * (A * D + B * C) + 100 * B * D)
        for q in end:
            mx = max(mx, e + q * h)
    f = log_up(mx, (3000 - p * p) * scale**8)
    # W = log(norm)/4 - kappa*sum(f)/4 - rho
    w = -((-f + 2 * (KAPPA * v // (10 * m * m))) // 8) - RHO
    # A second bound from the positive half line avoids loss at the saddle.
    if p == 0 and end == {0} and all(a >= 0 for a, b in coords[:4]):
        w = min(0, w)
    return w


def potentials(x, f, g, d, w, beta, alpha, s=4, iters=100):
    # memory l=0,1,...,s-1 is the number of previous consecutive
    # positive (x>=1/2) steps, capped at s-1.
    bad = 2 * x[f] < d
    ii = f[bad]
    jj = g[bad]
    ww = w[bad]
    ff = f[~bad]
    gg = g[~bad]
    vv = w[~bad]
    u = np.zeros((s, len(x)), dtype=np.int64)
    for i in range(iters):
        r = np.zeros_like(u)
        out = np.zeros(len(x), np.int64)
        np.maximum.at(out, ii, ww + u[0, jj] + beta + alpha)
        r[:-1] = np.maximum(0, out - alpha)
        r[-1] = out
        for j in range(s):
            np.maximum.at(
                r[j], ff, vv + u[min(s - 1, j + 1), gg] + (beta if j < s - 1 else 0)
            )
        if np.all(r <= u):
            return (i, u.max())
        u = r
    return (iters, u.max())


def growth(x, z, f, g):
    d = 1 << LEVEL

    # Four-step norm, with the memory of low coordinates.
    w = np.array(
        [weight(int(i), int(j), int(l), d) for i, j, l in zip(x[f], z[f], x[g])],
        dtype=np.int64,
    )
    assert abs(w).max() < 2 * S
    rounds, m = potentials(x, f, g, d, w, BETA, ALPHA, LAG, 100)
    assert rounds < 100 and m < 132000000
    print(
        "Boxes, edges, potential sweeps, scaled maximum", len(x), len(f), rounds, int(m)
    )


    return w


def constants():
    # For x>=0, log(one-step norm) minus kappa * f(x) is concave.
    # Tangent at x=0.63135 with the exact quadratic correction.
    a, b, t, k = Q(7, 5), Q(3, 10), Q(63135, 100000), Q(KAPPA, S)
    h = (a * t) ** 2 + b
    v = isqrt(h.numerator * S**4 // h.denominator)
    y0, y1 = Q(v, S * S), Q(v + 1, S * S)
    assert y0 * y0 <= h <= y1 * y1
    lam = a * t + y1
    slope = max(abs(a / y - k * (2 * a * t + 1 - b)) for y in (y0, y1))
    top = Q(log_up(lam.numerator, lam.denominator), S) - k * (
        a * t * t + (1 - b) * t - 1
    )
    rho = Q(RHO, S)
    assert top + slope * slope / (4 * k * a) < rho
    assert exp_hi(rho, 32) < Q(193, 100)
    assert exp_hi(k * Q(338, 100), 32) < 7

FINE = 13
SHORT = 24
LAST = 180
NEG = -1000 * S


def neighbours(f, g, mask):
    return np.bincount(f[mask[g]], minlength=len(mask)) > 0


def highs(f, g, high, count):
    ok = np.ones_like(high)
    for _ in range(count):
        ok = neighbours(f, g, high & ok)
    return ok


def two(i,j,d):
    # Squared Frobenius bound after star conjugation, scale (1000*d)^4.
    t = 1000*d
    a = max(abs(i),abs(i+1))*2800
    b = max(abs(j),abs(j+1))*2800
    h = 28*d
    diag = 3*t*t//10
    corner = max(abs(2800**2*k*r+diag) for k in (i,i+1) for r in (j,j+1))
    u = corner + h*(a+b+h)
    v = u*u + diag*((a+h)**2+(b+h)**2+diag)
    # Det has modulus .09 even in the perturbed complex product.
    z = v*v-4*diag**4
    assert z>=0
    return -(-log_up(v+isqrt(z)+1,2*t**4)//2)


def twins(x,f,g,d):
    axis = np.arange(-3*d//2,3*d//2)
    L = np.array([one(int(i),d) for i in axis],dtype=np.int64)[x+3*d//2]
    W = np.array([two(int(i),int(j),d) for i,j in zip(x[f],x[g])],dtype=np.int64)
    assert abs(L).max()<2*S and abs(W).max()<4*S
    return L,W


def relax(L,W,f,g,rate):
    u = np.maximum(0,L-rate)
    for it in range(120):
        q = np.full(len(L),NEG,dtype=np.int64)
        np.maximum.at(q,f,u[g])
        assert q.min()>=0
        v = np.maximum(0,L-rate)
        np.maximum.at(v,f,np.minimum(L[f]+u[g]-rate,W+q[g]-2*rate))
        if np.all(v<=u):
            return it,int(u.max())
        u = v
    return 120,int(u.max())

def two_step(x,f,g,d):
    L,W = twins(x,f,g,d)
    rate = 68000000
    it,cost = relax(L,W,f,g,rate)
    assert it<120 and exp_hi(Q(cost,S),40) < 5
    print("Paired growth",it,cost)
    return L,W


def next_peak(L,W,peak,suffix,f,g):
    # Height of the largest prefix. The remaining piece can have size zero.
    following = np.full(len(L),NEG,dtype=np.int64)
    np.maximum.at(following,f,peak[g])
    h = np.full(len(L),NEG,dtype=np.int64)
    mask = peak[g]>=0
    assert np.all(suffix[g[mask]]>=0)
    v = np.maximum(0,np.maximum(L[f],np.minimum(L[f]+peak[g],W+suffix[g])))
    np.maximum.at(h,f[mask],v[mask])
    return h,following


def coarse(x, z, f, g, w):
    d = 1 << LEVEL
    high = 2*x >= d
    def propagate(a, src, dst, cost):
        out = np.full(len(x), NEG, dtype=np.int64)
        np.maximum.at(out, dst, a[src] + cost)
        return out

    # W at the last low and following step. Require six following highs.
    end = np.where(high & highs(f,g,high,4), 0, NEG)
    end = propagate(end, g, f, w)
    end[~high] = NEG
    end = propagate(end, g, f, w)
    end[high] = NEG
    paths = [end]
    start = np.where(highs(g,f,high,1), 0, NEG)
    for i in range(5):
        start = propagate(np.where(high,start,NEG),f,g,w if i else 0)
    start[high] = NEG
    first = np.flatnonzero(start > NEG//2)

    # Independent maximum log prefix cost on paths to a final low.
    logL,pair = two_step(x,f,g,d)
    suffix = np.zeros_like(x)
    peak = np.where(end > NEG//2,np.maximum(logL,0),NEG)
    out = {}
    for m in range(6,LAST+1):
        scores = start[first] + paths[0][first]
        ok = scores > NEG//2
        if ok.any():
            cells = first[ok]
            assert np.all(peak[cells] >= 0)
            if m > SHORT:
                bins = {}
                keys = {}
                for i in sorted(set(x[cells].tolist())):
                    if not keys or i>=left+3:
                        left=i
                    keys[i] = left
                for k,s,t in zip(x[cells].tolist(), scores[ok].tolist(), peak[cells].tolist()):
                    k = keys[k]
                    p,j = bins.get(k,(NEG,0))
                    bins[k] = (max(p,s),max(j,t))
                out[m] = [(Q(-p,S), Q(j,S)) for p,j in bins.values()]
        else:
            assert m in (6,7,8,10)
        # Paths grouped by number of initial consecutive high cells.
        candidates = [propagate(a,g,f,w) for a in paths]
        paths = [np.where(high,NEG,np.maximum.reduce(candidates))]
        paths += [np.where(high,a,NEG) for a in candidates[:5]]
        if m<LAST:
            peak,suffix = next_peak(logL,pair,peak,suffix,f,g)
    return out


def chart_count(rows,edges,x,d,m):
    # For each terminal cell, bound the *full* derivative product, with
    # a nonlinear distortion allowance computed for the chosen subdivision.
    identity = ((1,1),(0,0),(0,0),(1,1))
    R = 10**9
    table = {i:(identity,0) for i in rows[5]}
    def norm(M,den):
        a,b,c,e = [max(-l,u) for l,u in M]
        return isqrt((30*a*a+100*b*b+9*c*c+30*e*e)*R*R//(30*den*den))+1

    den = 1
    layers = []
    for j in range(5,m):
        info = {}
        for i,(M,_) in table.items():
            a = 14*max(abs(int(x[i])),abs(int(x[i])+1))
            L = a+isqrt(a*a+30*d*d)+1
            info[i] = (L,R if j==5 else norm(M,den))
        layers.append((info,edges[j]))
        moved = {i:(extend(M,int(x[i]),d,True),0) for i,(M,_) in table.items()}
        table = {}
        for i,k,_ in edges[j]:
            join(table,k,moved[i])
        den *= 10*d
    final = {i:norm(M,den) for i,(M,_) in table.items()}

    def check(J):
        error = dict.fromkeys(rows[5],0)
        for info,links in layers:
            nxt = {}
            for i,(L,D) in info.items():
                E = error[i]
                # Linear transport by the real derivative. On the rescaled
                # disk a coordinate perturbation costs at most 5r(D+E)/J.
                a = -(-(L*E)//(10*d)) - (-(28*(D+E)**2)//(1000*J*R))
                if a>10**24:
                    return False
                nxt[i] = a
            error = {}
            for i,k,_ in links:
                error[k] = max(error.get(k,0),nxt[i])
        return all(final[i]+e <= R*J for i,e in error.items())

    lo = (max(final.values())-1)//R
    hi = max(1,lo+1)
    while not check(hi):
        hi += (hi+7)//8
    for _ in range(6):
        if hi<=lo+1:
            break
        mid = (lo+hi)//2
        if check(mid):
            hi = mid
        else:
            lo = mid
    return hi


CAP = 7
PRODUCT = 24

# Integer matrix products in the star metric. At a fixed layer every
# interval entry has a common implicit denominator (10*d)^steps.
def join(table, key, val):
    old = table.get(key)
    if old is None:
        table[key] = val
    else:
        matrix, potential = val
        table[key] = (tuple((min(l,a),max(u,b)) for (l,u),(a,b) in zip(matrix,old[0])),
                      max(potential,old[1]))


def extend(M, k, d, left):
    a,b,c,e = M
    def times(v, w, r):
        lo,hi = v
        return lo*w*r,hi*w*r
    def update(v,w,scale):
        vals = [-28*t*u for t in (k,k+1) for u in v]
        return min(vals)+scale*d*w[0],max(vals)+scale*d*w[1]
    if left:
        return update(a,c,3),update(b,e,3),times(a,10,d),times(b,10,d)
    return update(a,b,10),times(a,3,d),update(c,e,10),times(c,3,d)


def product_log(early, late, d, steps):
    a,b,c,e = early
    A,B,C,D = late
    def dot(u,v,w,t):
        i = [s*r for s in u for r in v]
        j = [s*r for s in w for r in t]
        return max(abs(min(i)+min(j)),abs(max(i)+max(j)))
    u,v,w,t = dot(A,a,B,c),dot(A,b,B,e),dot(C,a,D,c),dot(C,b,D,e)
    return log_up(30*u*u+100*v*v+9*w*w+30*t*t,30*(10*d)**(2*steps))


def chains(cells,edges,x,z,d,m,past,future):
    one = ((1,1),(0,0),(0,0),(1,1))
    # Negative initial U or positive terminal U, in units of 1/(10*d).
    u = lambda j: 10*int(x[j])+3*int(z[j])
    out = {}
    for i in range(1,5):
        e = i + 4*((m-i)//4+1)
        assert m+1 <= e <= m+4
        early,late = {},{}
        for a in range(1,CAP+1):
            good = {v for v in cells[0] if past[a][v]}
            for j in range(i):
                good = {v for t,v,_ in edges[j] if t in good}
            table = {v:(one,-u(v)) for v in good}
            for j in range(i,5):
                new = {}
                pp = {v:(extend(M,int(x[v]),d,True),p) for v,(M,p) in table.items()}
                for t,v,_ in edges[j]:
                    if t in pp:
                        join(new,v,pp[t])
                table = new
            early[a] = table
        for b in range(1,CAP+1):
            good = {v for v in cells[m+4] if future[b][v]}
            for j in range(m+3,e-1,-1):
                good = {t for t,v,_ in edges[j] if v in good}
            table = {v:(one,u(v)+13) for v in good}
            for j in range(e-1,4,-1):
                new = {}
                for t,v,_ in edges[j]:
                    if v in table:
                        join(new,t,table[v])
                table = {v:(extend(M,int(x[v]),d,False),p) for v,(M,p) in new.items()}
            late[b] = table
        for a,pre in early.items():
            for b,post in late.items():
                scores = out.setdefault((a,b),{})
                for v in pre.keys() & post.keys():
                    A,U = pre[v]
                    B,V = post[v]
                    l = product_log(A,B,d,e-i)
                    scores.setdefault(v,[]).append(l - 2*((-KAPPA*(U+V))//(10*d)))
    return {key:{v:-((-sum(q))//8)-m*RHO for v,q in row.items() if len(q)==4} for key,row in out.items()}


# All intervals here use endpoints in units of 1/B.
B = 10**10
def sizes(m,layers,x,d,cap,narrow):
    # Bound oscillation of the first low coordinate on *one* incoming arc.
    I = {i:(int(x[r].min())*B//d,-(-(int(x[r].max())+1)*B//d))
         for i,r in enumerate(layers)}
    assert I[5][1]-I[5][0]<=3*B//1000
    def mul(p,q):
        s=[i*j for i in p for j in q]
        return min(s)//B,-(-max(s)//B)
    def sub(p,q):
        return p[0]-q[1],p[1]-q[0]
    def scale(p,num,den=10):
        return p[0]*num//den,-(-p[1]*num//den)
    def size(p):
        return max(-p[0],p[1])
    def down(p):
        return max(0,p[0],-p[1])

    # D4 = t D5 + error, t in [-1/1.4,0].
    a0,a1 = (-((5*B+6)//7),0),(B,B)
    b0,b1 = (B,B),(0,0)
    for i in range(5,m):
        c = scale(I[i],28)
        a0,a1 = a1,sub(scale(a0,3),mul(c,a1))
        b0,b1 = b1,sub(scale(b0,3),mul(c,b1))
    s = (0,(3*B+13)//14)
    slope = down(sub(a1,mul(s,a0)))
    error = size(sub(b1,mul(s,b0)))
    assert slope>0

    # An exit after L highs lies in [.04,.5]. Enforce each positive
    # square root constraint by interval propagation on the intervening highs.
    def amplification(L):
        lo = [(B//2,13*B//10)]*L
        term = (B//25,B//2)
        for _ in range(20):
            for i in range(L):
                u = I[m-1] if i==0 else lo[i-1]
                v = term if i==L-1 else lo[i+1]
                l = isqrt(max(0,(10*B+3*u[0]-10*v[1])*B//14))
                h = isqrt((10*B+3*u[1]-10*v[0])*B//14)+1
                lo[i] = max(lo[i][0],l),min(lo[i][1],h)
                assert lo[i][0]<=lo[i][1]
        a,b = 0,B
        for t,_ in lo:
            a,b=b,(28*t*b+3*B*a)//(10*B)
        return b

    amp = {L:amplification(L) for L in range(6,25)}
    amp[cap+5] = min([amp[L] for L in range(cap+5,25)]+[14**25*B//10**25])
    diameter = {}
    for a in range(1,cap+1):
        for b in range(1,cap+1):
            noise = Q(8,1000)*Q(3,14)**(a+5)
            diameter[a,b] = ((Q(3,1000) if narrow else Q(46,100))*B/amp[b+5]+Q(error,B)*noise)*B/slope
    return diameter


def fine():
    diam = {}
    d = 1 << FINE
    x,z,f,g = graph(FINE)
    assert len(x) == 751938 and len(f) == 2323969
    assert np.all(z[g] == x[f])
    high = 2*x >= d
    # masks(t) tests t neighboring highs followed by a low in direction (f,g).
    def runs(f,g,extra):
        mask = ~high
        out = {}
        for i in range(CAP+extra-1):
            mask = neighbours(f,g,mask)
            if i>=extra:
                out[i-extra+1] = mask
            mask = high & mask
        out[CAP] = highs(f,g,high,CAP+extra-1)
        return out
    # At local time 0 the previous n positions are high. At m+1 the next
    # n+3 are high, since m and m+1 already count toward n+5.
    past = runs(g,f,1)
    future = runs(f,g,4)
    past_any = highs(g,f,high,1)
    future_any = high & highs(f,g,high,4)
    after = runs(f,g,1)
    cache = {}
    out = {}
    for m in [9,*range(11,SHORT+1)]:
        end = m+4 if m<=PRODUCT else m+1
        # Index 5 is the first low. Index m-1 is the last low.
        rows = [high if i < 5 or i >= m else ~high if i == 5
                else np.ones_like(high) for i in range(end+1)]
        rows[0] = rows[0] & past_any
        rows[m-1] = ~high
        rows[m+1] = future_any
        if m<=PRODUCT:
            rows[m+4] = high & highs(f,g,high,1)
        for i in reversed(range(end)):
            rows[i] = rows[i] & neighbours(f,g,rows[i+1])
        for i in range(1,end+1):
            rows[i] = rows[i] & neighbours(g,f,rows[i-1])
        edges = []
        for i in range(end):
            layer = []
            for t in np.flatnonzero(rows[i][f] & rows[i+1][g]).tolist():
                u,v = int(f[t]),int(g[t])
                if 1<=i<=m and t not in cache:
                    cache[t] = weight(int(x[u]),int(z[u]),int(x[v]),d)
                layer.append((u,v,cache[t] if 1<=i<=m else 0))
            edges.append(layer)
        cells = [np.flatnonzero(r).tolist() for r in rows]
        charts = chart_count(cells,edges,x,d,m)
        if m in (9,11):
            for narrow in (False,True):
                diam[m,narrow] = sizes(m,cells,x,d,CAP,narrow)
        # The state is the excess high length over five, capped at CAP.
        # Exact left and right cut conditions apply to complete interior runs.
        direct = chains(cells,edges,x,z,d,m,past,after) if m<=PRODUCT else {}
        prefixes = {}
        for a in range(1,CAP+1):
            starts = {u:0 for u in cells[0] if past[a][u]}
            for i in range(5):
                nxt = {}
                for u,v,w in edges[i]:
                    if u in starts:
                        nxt[v] = max(nxt.get(v,NEG),starts[u]+w)
                starts = nxt
            prefixes[a] = starts
        for b in range(1,CAP+1):
            tail = {v:[0]*6 for v in cells[m+1] if future[b][v]}
            for i in range(m,4,-1):
                prev = {}
                for u,v,w in edges[i]:
                    if v not in tail:
                        continue
                    if high[u]:
                        vals = [w+t for t in tail[v][1:]]+[NEG]
                    else:
                        vals = [w+tail[v][0]]*6
                    if u in prev:
                        vals = [max(l,r) for l,r in zip(prev[u],vals)]
                    prev[u] = vals
                tail = prev
            for a,starts in prefixes.items():
                scores = {}
                for u,r in starts.items():
                    if u in tail and r+tail[u][0] > NEG//2:
                        k = int(x[u])
                        val = r+tail[u][0]
                        if m<=PRODUCT:
                            val = min(val,direct[a,b][u])
                        scores[k] = max(scores.get(k,NEG),val)
                prices = []
                for k in sorted(scores):
                    if not prices or k >= left+6:
                        left = k
                        prices.append(scores[k])
                    else:
                        prices[-1] = max(prices[-1],scores[k])
                out[m,a,b] = (charts, [Q(-p,S) for p in prices])
        print('length',m,charts,len(cells[5]),max(len(r) for r in cells),flush=True)
    return out,diam


def analytic():
    a, b = Q(7,5), Q(3,10)
    c, w, r, h = a, Q(19,1000), Q(2,1000), Q(75,100000)
    decay = Q(29,100)
    assert (5*r)**2 <= b*w*w and (1+b+2*a*w) < c
    assert decay*(c-2*a*w-decay) > b
    assert w*decay/(1-decay) < Q(8,1000)
    assert (2*r*b/Q(54,100)+h)/(c-1-b) < Q(31,1000)
    assert Q(39,1000)/(1-w) < Q(4,100)
    assert exp_hi(Q(4,100),24) < Q(105,100)
    assert Q(6,1<<FINE) < h and Q(1,1<<LEVEL) < h
    # U_0 <= 1.19, U_l >= .19 on high stretches of length >= 3.
    assert 1 + b*Q(13,10) - a*Q(8,10)**2 < Q(1,2)
    assert 1 + b*Q(8,10) - a/4 <= Q(89,100)
    assert 1 + b/2 - a*Q(89,100)**2 + b/2 >= Q(19,100)
    assert exp_hi(Q(KAPPA,S),32) < Q(173,100)
    # Chebyshev coefficient and tail bounds, degree m = ceil(l/3)+3.
    lam, y = Q(787,100), Q(517,100)
    assert (lam + 1/lam)/2 < 4 and Q(193,100)**3 < lam
    assert (4*r)**2*(1+decay**2/b) < Q(91,10000)**2
    tail = (2*Q(91,10000)/6)*Q(173,100)*Q(193,100)**6/(lam**6*h)
    assert tail/(1-1/lam) < Q(2,1000)
    assert exp_hi(y/5,32) < lam
    assert tail*exp_hi(6*y/5,48)/(1-exp_hi(y/5,32)/lam) < Q(118,100)
    delta, alpha = Q(118,1000), Q(158,1000)
    assert Q(525,1000)+Q(2,1000) < delta*Q(449,100)
    # Output bound and disk Schwarz-Pick.
    D, R, q = Q(647,100)*h, Q(552,100), Q(183,1000)
    assert Q(45,10)+Q(525,1000)+Q(118,100) <= Q(6205,1000)
    assert 2*Q(8,1000)+D*c/(c-1) < Q(4,100)
    assert exp_hi(Q(4,100),32)*Q(6205,1000)*h < D
    assert (D**2+b*(D/c+w*decay**5)**2)*R**2 < (r*(R**2-16))**2
    assert exp_hi(2*q,32) < (R+1)/(R-1)
    # Weighted length in each small gap and each of the two outer tails.
    g = Q(251,100)
    assert delta + Q(4,10)**2/4 <= alpha
    assert exp_hi(g,32)*alpha < 2*(1-alpha**2)
    assert exp_lower(g)*delta > 1
    assert delta + Q(45,100) < 1
    assert exp_hi(q*g/Q(45,100),32)*(delta+Q(45,200)) < 1
    # A medium gap has length in [i/100, (i+1)/100].
    for i in range(40,90):
        B = delta + Q(i+1,200)**2
        # 2(1-alpha*B) / (B + sqrt(B**2-alpha**2)) >= exp(2*q*g/L)
        t = 2*(1-alpha*B)/exp_hi(2*q*g/Q(i,100),32) - B
        assert B >= alpha and t > 0 and t*t > B*B-alpha*alpha
    assert Q(22,7)**2*(1/g+1/y) < 32*q
    # Scaled case with two extra Chebyshev degrees.
    assert Q(24) < lam**2
    scaled_tail = (2 * Q(91, 10000) / 7) * Q(173, 100) * Q(193, 100)**6 / (lam**6 * h)
    scaled_ellipse_ratio = exp_hi(y / 6, 32) / lam
    assert scaled_ellipse_ratio < 1
    assert scaled_tail / (1 - 1 / lam) < Q(2, 1000)
    assert scaled_tail * exp_hi(7 * y / 6, 48) / (1 - scaled_ellipse_ratio) < Q(777, 1000)
    scaled_amplitude = Q(605, 100) * h
    assert exp_hi(Q(4, 100), 32) * (Q(45, 10) + Q(525, 1000) + Q(777, 1000)) * h < scaled_amplitude
    assert 2 * Q(8, 1000) + scaled_amplitude * c / (c - 1) < Q(4, 100)
    scaled_radius_sq = scaled_amplitude**2 + b * (scaled_amplitude / c + 24 * w * decay**6)**2
    assert scaled_radius_sq * R**2 < (r * (R**2 - 16))**2


GRID = 10**30


def up(x):
    # ceil enclosure on GRID for exp(x). Scale by 256 and square 8 times.
    a, b = abs(x.numerator), 256*x.denominator
    assert a <= b
    total = term = GRID
    for k in range(1,22):
        if x >= 0:
            term = -(-(term*a)//(k*b))
        else:
            term = term*a//(k*b)
        total += term
    z = total+term if x >= 0 else -(-(GRID*GRID)//total)
    for _ in range(8):
        z = -(-z*z//GRID)
    return Q(z,GRID)


AA, SS = 107701, 794
VECTOR = [314305, 342453, 316196, 292055, 311216, 287461, 5498023, 111915, 120329, 111100, 102614, 108264, 100000, 1866822, 1679492, 1876773, 1733296, 1600982, 1735950, 1603444, 31930403]


def series_check(short, long, diam):
    A, s = Q(AA,10000), Q(SS,10000)
    t = up(-s)
    assert 0 < t < 1 and A > 0
    # Charge 4*(ceil((n+5)/3)+3)-1 on a high stretch. A scaled
    # chart uses two extra polynomial degrees, charged as eight arcs.
    def high(a,extra):
        def cost(i):
            return 4*((i+7)//3+3)-1+extra
        if a<CAP:
            return t**a*cost(a)
        v = t**3
        return sum(t**i*(cost(i)/(1-v)+4*v/(1-v)**2) for i in range(CAP,CAP+3))
    G = {a:high(a,0) for a in range(1,CAP+1)}
    H = {a:high(a,8) for a in range(1,CAP+1)}

    shared = Q(0)
    for m, boxes in long.items():
        shared += sum(up(j-s*m-A*p)+up(-s*m-A*p) for p,j in boxes)
    beta, rate = Q(BETA,S), Q(68,100)
    ratio = up(rate-s-A*beta)
    assert ratio < 1
    m = LAST+1
    shared += 4000*6*up(rate*(m-5)-s*m-A*(beta*(m-4)-Q(132,100)))/(1-ratio)
    # Row (a,k) to column (b,l). Type zero collects all lengths other
    # than 9 and 11. It also labels an exceptional successor.
    states = [(a,k) for k in (9,11,0) for a in range(1,CAP+1)]
    matrix = {}
    for a in G:
        for b in G:
            other = shared
            for m in range(12,SHORT+1):
                J, prices = short[m,a,b]
                other += J*sum(up(-s*m-A*p) for p in prices)
            for l in (9,11,0):
                matrix[a,0,b,l] = G[a]*other
            for m in (9,11):
                J, prices = short[m,a,b]
                assert prices and J in (8,24)
                ordinary = G[a]*J*sum(up(-s*m-A*p) for p in prices)
                unit = H[a]*up(-s*m-A*min(prices))
                for l in (9,11,0):
                    # An interior successor of type 9 or 11 has its
                    # own initial low values in an interval of width .003.
                    r = diam[m,l!=0][a,b]*J*4000/3
                    count = max(1,-(-r.numerator//r.denominator))
                    matrix[a,m,b,l] = min(ordinary,unit*count)

    assert len(VECTOR)==len(states) and min(VECTOR)>0 and min(matrix.values())>=0
    ratios = []
    for (a,k),v in zip(states,VECTOR):
        q = sum(matrix[a,k,b,l]*w for (b,l),w in zip(states,VECTOR))/v
        ratios.append(-(-(q.numerator*10**9)//q.denominator))
    print("Transfer ratios in billionths",ratios,flush=True)
    assert max(ratios)<10**9
    return (A*Q(RHO,S)+s)/(A+1)


def main():
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    constants()
    analytic()
    calc_tower(LO)
    x,z,f,g = geometry()
    weights = growth(x,z,f,g)
    long = coarse(x,z,f,g,weights)
    del x,z,f,g,weights
    short,diam = fine()
    upper = series_check(short,long,diam)
    assert Q(LO) < upper < Q(HI)
    print(json.dumps({"interval":[LO,str(upper)]}))


if __name__ == "__main__":
    main()
