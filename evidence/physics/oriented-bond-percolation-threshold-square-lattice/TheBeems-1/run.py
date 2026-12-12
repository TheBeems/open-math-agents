"""Exact survival bound for oriented bond percolation.

Modified by TheBeems from jaykobdetar, OMA #263658 (Apache-2.0).
Recomputed cone data, changed p and DELTA, used sparse products and added finite-row propagation.
Jacobi recurrence inspired by nikcron (#260597). Use a finite matrix
identity for each of the four transitions, then average the signed
one-vacancy terms over a random generation. All tests below are integer
or rational, including the error bounds for dyadic products.
"""

import json
from fractions import Fraction as F

import numpy as np


def require(x, msg):
    if not x:
        raise ArithmeticError(msg)


S = 1 << 180
N = 54
LIMIT = 20
G = 17
STATES = 16


def submatrix(A, m, n=None):
    return A[:m, : (m if n is None else n)]


def rational_matrices():
    p = F(P) / 10**6
    q = 1 - p
    m = len(DELTA) + 1
    n = m + 7
    eye = np.eye(n, dtype=object)
    d = [1 - q * q] + [1 + F(i, 10**8) for i in DELTA] + [F(1)] * (n - m)
    K = np.diag([(1 - t) / (q * q) for t in d])
    a = [(q / p) ** 2]
    b = [a[0] ** 2 / d[1]]
    u, v, y = 1 / (p * p), (1 + q) / p, 2 * a[0]
    for i in range(1, m):
        h = (1 - 1 / d[i]) * u
        a.append(1 + (y - 1 - h) / d[i])
        b.append((b[-1] - (1 - 1 / d[i]) * v + (1 - a[i]) * h) / (d[i] * d[i + 1]))
        y = a[i] - h / d[i]
        u, v = u / d[i] ** 2, v / d[i]
    a.extend([y] * (n - m))
    b.extend([b[-1]] * (n - m - 1))
    T = np.diag(a) + np.diag(b, 1) + np.eye(n, k=-1, dtype=object)
    w = [F(1)]
    for t in b:
        w.append(w[-1] * t)
    B = T + (eye - T) @ K
    E = T + q * (eye - T) @ K
    C = T + q * q * (eye - T) @ K
    require(all(x > 0 for x in b) and np.all(T >= 0) and np.all(B >= 0), "letters")
    require(np.array_equal(B[:, 0], eye[:, 0]), "vacant padding")

    def adj(A):
        return (A.T * np.array(w)) * np.array([1 / t for t in w])[:, None]

    require(np.array_equal(T, adj(T)), "Jacobi symmetry")
    z = F(999999, 10**6)
    y = F('4')
    require(1 / y + a[-1] + b[-1] * y <= z, "tail norm")
    for i in reversed(range(m)):
        y = 1 / (z - a[i] - b[i] * y)
        require(y > 0, "Schur vector")
    require(1 / y >= F(3900, 10000), "survival probability")
    # Propose a shift coefficient from two columns of the single-run
    # intertwiner. Only the explicit identities below are required.
    A = E[:, 0]
    D = 0 * A
    for j in range(m):
        A, D = C @ A - a[j] * A - (b[j - 1] * D if j else 0), A
    alpha = -A[0] / D[0]
    Q = eye + alpha * np.eye(n, k=1, dtype=object)

    def conjugate(A):
        out = A @ Q
        for i in reversed(range(n - 1)):
            out[i] -= alpha * out[i + 1]
        out[:, -1] = T[:, -1]
        return out

    U, V = conjugate(T), conjugate(B)
    for A, X in ((T, U), (B, V)):
        require(not np.any((Q @ X - A @ Q)[:, :-2]), "conjugation")
    s = m + 1
    for A in (B, C, E, U, V):
        require(
            not np.any((A - T)[s:]) and not np.any((A - T)[:, s:]), "letter support"
        )
    require(np.array_equal(V[:, 0], eye[:, 0]), "right padding")

    # Solve the 11 transition successively in columns. U has unit
    # subdiagonal. The two bridges have the same scalar tail.
    c = p
    for x in d[1:m]:
        c *= x
    H = -c * eye
    H[0, 0] = -p
    rhs = q * q * K @ Q
    for j in range(m - 1):
        H[:, j + 1] = adj(C) @ H[:, j] + rhs[:, j] - H[:, : j + 1] @ U[: j + 1, j]
    require(not np.any((H+c*eye)[s:]) and not np.any((H+c*eye)[:, s:]), "H support")
    J = -c * (eye - K)
    d00 = J @ V - adj(B) @ J
    d01 = -q * K @ Q + J @ U - adj(E) @ H
    d10 = p * K @ Q + H @ V - adj(E) @ J
    d11 = -rhs + H @ U - adj(C) @ H
    require(not np.any(d11), "11 identity")
    require(
        not np.any(d00[0])
        and not np.any(d00[:, 0])
        and not np.any(d01[0])
        and not np.any(d10[:, 0]),
        "end identities",
    )
    for A in (d00, d01, d10):
        require(not np.any(A[s:]) and not np.any(A[:, s:]), "residual support")

    # Rescale vectors by g_i -> g_i/4^i. All pairings below are ordinary
    # transposes, with W already absorbed into the residuals.
    def letter(A):
        out = np.zeros((N, N), dtype=object)
        for i in range(N):
            for j in range(N):
                if i < n and j < n:
                    out[i, j] = A[i, j] * F(4**j, 4**i)
                elif j == i:
                    out[i, j] = a[-1]
                elif j == i - 1:
                    out[i, j] = F(1, 4)
                elif j == i + 1:
                    out[i, j] = 4 * b[-1]
        return out

    def pair(A):
        out = np.zeros((N, N), dtype=object)
        for i in range(s):
            for j in range(s):
                out[i, j] = w[i] * A[i, j] * 4 ** (i + j)
        return out

    return (
        [letter(A) for A in (B, C, E, U, V)],
        [pair(A) for A in (d00, d01, d10)],
        a[-1],
        b[-1],
        q,
        s,
    )


def ratios(row):
    return [F(i, 10**8) for i in row] + [
        F(ETA * (j + 1), 10**8 * (j + 2)) for j in range(G, N)
    ]


def cones(letters, a, b):
    B, C, E, U, V = letters
    eta = F(ETA, 10**8)
    require(0 < eta <= 4 * a and eta**2 <= 16 * b, "uniform cone")
    projected = []
    for side, rows in enumerate((LEFT, RIGHT)):
        require(
            len(rows) == STATES and all(len(row) == G and min(row) > 0 for row in rows),
            "cone data",
        )
        rs = list(map(ratios, rows))
        for s, r in enumerate(rs):
            X = np.eye(G + 3, dtype=object)
            for i in range(G + 2):
                X[:, i + 1] += r[i] * X[:, i]
            for bit in (0, 1):
                A = (V, U)[bit] if side else (B, E, E, C)[2 * (s % 2) + bit]
                Y = A[: G + 2, : G + 3] @ X
                nxt = rs[(2 * s + bit) % STATES]
                for j in range(G + 1):
                    require(np.all(Y[j] >= nxt[j] * Y[j + 1]), f"cone transition {side} {s} {bit} {j}")
        # For a projected argument use lower ratios common to all its
        # possible histories. They need not themselves be invariant.
        for group in [rs] if side else [rs[::2], rs[1::2]]:
            projected.append(
                [(min(v).numerator, min(v).denominator) for v in zip(*group)]
            )
    return projected


def approximate(A):
    return np.array([[int(x * S // 1) for x in row] for row in A], dtype=object)


class Band:
    def __init__(self, A):
        self.M = approximate(A)
        self.norm = max(abs(self.M).sum(axis=0))
        self.block = {}

    def product(self, A, left):
        d = A.shape[0 if left else 1]
        if d not in self.block:
            require(d < N, "insufficient letter size")
            X = self.M[:d, :d+1]
            row, col = np.nonzero(X)
            extras = [(i,j,X[i,j]) for i,j in zip(row,col) if abs(i-j)>1]
            self.block[d] = np.diag(X), np.diag(X,1), np.diag(X,-1), extras
        diag, upper, lower, extras = self.block[d]
        if left:
            out = np.zeros((d+1,A.shape[1]),dtype=object)
            out[:d] = diag[:,None] * A
            out[1:] += upper[:,None] * A
            out[:d-1] += lower[:,None] * A[1:]
            for i,j,x in extras:
                out[j] += x * A[i]
        else:
            out = np.zeros((A.shape[0],d+1),dtype=object)
            out[:,:d] = A * diag
            out[:,1:] += A * upper
            out[:,:d-1] += A[:,1:] * lower
            for i,j,x in extras:
                out[:,j] += x * A[:,i]
        return out


class Pair:
    """Center/S with entrywise absolute error <= err/S on its rectangle.
    Identically zero off that rectangle."""

    def __init__(self, center, err=1):
        self.M = center
        self.err = err
        self.size = abs(center).max() + err

    def __add__(self, other):
        m, n = map(max, self.M.shape, other.M.shape)
        u = np.zeros((m, n), dtype=object)
        for v in (self.M, other.M):
            i, j = v.shape
            u[:i, :j] += v
        return Pair(u, self.err + other.err)

    def scale(self, x):
        a, b = x.numerator, x.denominator
        return Pair((a * self.M) // b, 1 + (abs(a) * self.err + b - 1) // b)

    def act(self, T, left=False):
        d = self.M.shape[0 if left else 1]
        Y = T.product(self.M,left)
        return Pair(Y // S, 1 + (T.norm * self.err + d * self.size + S - 1) // S)

    def l(self, T, k=1):
        x = self
        for _ in range(k):
            x = x.act(T, True)
        return x

    def r(self, T, k=1):
        x = self
        for _ in range(k):
            x = x.act(T)
        return x

    def positive(self, ratios, x, zero):
        m, n = self.M.shape
        lo = self.M - self.err
        # Only for the three long-gap terms. The indicated row or
        # column is known identically zero from the end identities.
        if "r" in zero:
            lo[0] = 0
        if "c" in zero:
            lo[:, 0] = 0
        for j, (a, b) in enumerate(ratios[: m - 1]):
            lo[j + 1] += (a * lo[j]) // b
        for j, (a, b) in enumerate(x[: n - 1]):
            lo[:, j + 1] += (a * lo[:, j]) // b
        return np.min(lo) >= 0


def tests(bands, res, s, q):
    B, C, E, U, V = bands
    d00, d01, d10 = [Pair(approximate(submatrix(A, s))) for A in res]
    R = d10.r(U) + d01.l(E)
    rho = 1 / (q * q) - 1
    # The isolated one-vacancy gap.
    yield "isolated", R.l(E).l(B, LIMIT - 2).r(V, LIMIT - 1), 0, ""
    # F_j is the error across j vacant symbols followed by one wet
    # symbol, starting in the vacant state.
    F0 = d01
    left = R.l(C)
    right = R.r(U)
    last = d00.r(U)
    front = d10.r(V)
    for k in range(2, LIMIT + 1):
        F0 = last + F0.l(B)
        base = front.r(U) + F0.l(E)
        for i in range(3):
            for j in range(3):
                M = base
                if i:
                    M = M + right.scale(i * rho / 2)
                if j:
                    M = M + left.scale(j * rho / 2)
                if i == 2:
                    M = M.l(E).l(B, LIMIT - 2)
                if j == 2:
                    M = M.r(V, LIMIT - 1)
                yield (k, i, j), M, int(i != 2), ""
        last = d00.r(V, k - 1).r(U)
        front = front.r(V)
        right = R.r(V, k - 1).r(U)
        left = R.l(E).l(B, k - 2).l(E)

    # Split a long gap at the first two and last one vacant symbols.
    # The central propagation only requires these three pairings.
    yield "prefix", (d10.r(V) + d00.l(E)).r(V), 1, "c"
    yield "suffix", (d00.r(U) + d01.l(B)).l(B), 0, "r"
    yield "middle", d00.l(B).r(V), 0, "rc"


def negative_control(letters, q):
    # An explicit obstruction to the deterministic one-step comparison.
    B, C, E = [submatrix(A, 21) for A in letters[:3]]
    T = (C - q * q * B) / (1 - q * q)
    word = [1] * 7 + [0, 1, 0] + [1] * 7 + [0]
    x = np.eye(len(B), dtype=object)[:, 0]
    y = x.copy()
    for i in reversed(range(len(word))):
        x = (B, T)[word[i]] @ x
        y = (B, E, C)[word[i - 1] + word[i]] @ y
    diff = x - y
    r = np.zeros_like(diff)
    for i in range(len(diff) - 2, 0, -1):
        r[i - 1] = 4 * ((1 - T[i, i]) * r[i] - T[i, i + 1] * r[i + 1] - diff[i])
    require(np.array_equal(diff, r - T @ r) and r[0] < -F(1, 10**6), "signed control")


def row_values(letters, q, k):
    """Lower bounds for survival, on masks of k sites."""
    B, C, E = letters[:3]
    T = (C-q*q*B)/(1-q*q)
    m = len(DELTA)+1
    require(k+2 < N and m < k, "row dimension")
    # Ratios for the unscaled Jacobi resolvent at 1.
    bot, top = F(0), F('4')
    a, b = T[m,m], T[m,m+1]/4
    require(1/top + a + b*top < 1, "tail bracket")
    for _ in range(60):
        mid = (bot+top)/2
        if 1/mid+a+b*mid < 1:
            top = mid
        else:
            bot = mid
    y = [top]*(k+2)
    for i in reversed(range(m)):
        y[i] = 1/(1-T[i,i]-T[i,i+1]*y[i+1]/4)
        require(y[i] > 0, "upper Green ratios")
    # Rescale row coordinates by 4^i, as in the letters.
    start = [F(1)]
    for i in range(k+1):
        start.append(start[-1]*T[i,i+1]*y[i+1])
    grid = 10**8
    v = np.array([[-(-x*grid//1) for x in start]], dtype=np.int64)
    def up(A):
        require(min(A.flat)>=0 and max(A.flat)<10, "nonnegative letter")
        return np.array([[-(-x*grid//1) for x in row] for row in A], dtype=np.int64)
    matrices = list(map(up,(B,E,C)))
    def step(v, parents):
        l = v.shape[1]
        A = matrices[parents][:l,:l-1]
        require(int(v.max())*int(A.sum(axis=0).max())+grid < 2**63, "row product")
        return (v @ A + (grid-1))//grid
    # Appending a new highest bit keeps the row array in mask order.
    v = np.concatenate((step(v,0),step(v,1)))
    for j in range(1,k):
        lo,hi = np.split(v,2)
        v = np.concatenate((step(lo,0),step(hi,1),step(lo,1),step(hi,2)))
    lo,hi = np.split(v,2)
    end = np.concatenate((step(lo,0),step(hi,1)))[:,0]
    return np.maximum(grid-end,0)*1000


def update(lower, k, num, den):
    # A (k+1)-bit child row contains both k-bit crop choices.
    image = np.maximum(np.tile(lower,2),np.repeat(lower,2))
    def wet(x,y):
        return x + ((y-x)*num)//den
    for j in range(k+1):
        a,b = image.reshape(-1,2,1<<j).transpose(1,0,2)
        one = wet(a,b)
        if j==0:
            image = np.stack((a,one),axis=1)
        else:
            half = 1<<(j-1)
            first = np.concatenate((a[:,:half],one[:,half:]),axis=1)
            if j==k:
                return first.ravel()
            second = np.concatenate((one[:,:half],wet(one[:,half:],b[:,half:])),axis=1)
            image = np.stack((first,second),axis=1)


def survival(letters,q,k,count):
    lower = row_values(letters,q,k)
    p = 1-q
    require(0 < p < 1 and p.denominator*10**11 < 2**63, "probability scale")
    for i in range(count):
        result = np.maximum(lower,update(lower,k,p.numerator,p.denominator))
        if np.array_equal(lower,result):
            break
        lower = result
    return int(lower[1])


def main():
    letters, res, a, b, q, s = rational_matrices()
    negative_control(letters, q)
    g0, g1, h = cones(letters, a, b)
    bands = list(map(Band, letters))
    B, C, E, U, V = bands
    prev = (((B, 0), (E, 1)), ((E, 0), (C, 1)))
    count = 0
    largest = 0
    for label, M, state, zero in tests(bands, res, s, q):
        stack = [(M, state, 0, 0)]
        begin = count
        while stack:
            A, i, j, k = stack.pop()
            count += 1
            largest = max(largest, j, k)
            require(count < 1000000, "context budget")
            if A.positive(g1 if i else g0, h, zero):
                continue
            require(not zero, "long gap")
            require(max(j, k) < 19, "unresolved context")
            if j <= k:
                stack.extend((A.l(T), bit, j + 1, k) for T, bit in prev[i])
            else:
                stack.extend((A.r(T), i, j, k + 1) for T in (U, V))
        if count - begin > 50:
            print("gap test", label, "nodes", count - begin, flush=True)
    print("context checks", count, "deepest side", largest)
    require(1-q == F("0.654895"), "endpoint")
    value = survival(letters,q,19,400)
    print("singleton lower bound in units of 10^-11", value)
    require(value >= 40495210000, "finite-row survival")
    print(json.dumps({"interval": ["0", str(F(P) / 10**6)]}))


P = 654895
DELTA = [1377489, 143358, -275968, 140634, -36377]
ETA = 95782484
LEFT = [
    [186880733, 47775233, 62897044, 77077299, 77956816, 82209376, 84146629, 85725774, 86909312, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [87923263, 63640102, 63672000, 75640356, 78730808, 81969906, 84181154, 85725774, 86909312, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [69111327, 63288537, 66256784, 75346379, 78762060, 82021537, 84147966, 85733163, 86909312, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [53598764, 66641049, 66470110, 74858384, 79030076, 81938692, 84159850, 85733163, 86909312, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [110609977, 53848157, 66772634, 77136738, 77961713, 82284098, 84110081, 85729672, 86910910, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [64020401, 62502174, 67377118, 75704410, 78735114, 82043757, 84144528, 85729672, 86910910, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [59553799, 62488834, 67907409, 75590833, 78746239, 82061485, 84133016, 85732215, 86910910, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [48365579, 65092344, 68106190, 75102490, 79014053, 81978502, 84144894, 85732215, 86910910, 87812921, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [147243017, 50914504, 65810636, 77862125, 77991977, 82236568, 84145333, 85721593, 86910921, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [75830721, 62284440, 66519911, 76413071, 78766479, 81996937, 84179879, 85721593, 86910921, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [63299819, 62322445, 67891751, 76080170, 78798217, 82048149, 84146495, 85728964, 86910921, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [50284893, 65208058, 68105963, 75588237, 79066414, 81965250, 84158385, 85728964, 86910921, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [104589683, 54054784, 67501182, 77569159, 78012420, 82296223, 84110796, 85727754, 86911473, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [61782270, 62103885, 68110853, 76129264, 78786693, 82055822, 84145255, 85727754, 86911473, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [58122505, 62152259, 68514107, 76011903, 78797767, 82073470, 84133715, 85730296, 86911473, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
    [47499112, 64642888, 68717245, 75520996, 79065883, 81990467, 84145597, 85730296, 86911473, 87813271, 88515533, 89069677, 89511644, 89867299, 90155557, 90390551, 90583031],
]
RIGHT = [
    [302476380, 39873887, 55379834, 76160266, 75811364, 81198571, 83380863, 85178598, 86506385, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [41272422, 72716235, 58551058, 72394377, 77660560, 80666473, 83453266, 85178598, 86506385, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [125232867, 48574465, 61002464, 75551957, 75843206, 81335490, 83306097, 85193991, 86506385, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [31146684, 64872209, 63767582, 71817652, 77692530, 80801009, 83378211, 85193991, 86506385, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [189826397, 43623533, 59255089, 76960045, 75753793, 81250429, 83376802, 85170306, 86509709, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [34765463, 65163235, 62291351, 73174039, 77601098, 80717771, 83449244, 85170306, 86509709, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [110651215, 48216631, 62215219, 76245402, 75788850, 81386744, 83301505, 85185641, 86509709, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [29395777, 62602700, 65024189, 72494005, 77636378, 80851706, 83373658, 85185641, 86509709, 87514720, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [245786865, 41885475, 58009188, 77263663, 75946026, 81211010, 83387240, 85174416, 86506207, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [38185138, 68574994, 61116192, 73461373, 77799190, 80678827, 83459671, 85174416, 86506207, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [116793756, 48075357, 61957034, 76609910, 75976444, 81347599, 83312391, 85189817, 86506207, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [30079318, 63185602, 64774028, 72840575, 77829697, 80813036, 83384534, 85189817, 86506207, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [181492652, 43828660, 59967614, 77506629, 75870326, 81263045, 83382766, 85165984, 86509519, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [34147147, 64535983, 63000056, 73701043, 77721060, 80730296, 83455236, 85165984, 86509519, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [108846747, 48135249, 62667358, 76795959, 75904183, 81399044, 83307389, 85181326, 86509519, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
    [29154858, 62330730, 65492595, 73024893, 77755109, 80863919, 83379569, 85181326, 86509519, 87515446, 88294146, 88906209, 89392828, 89783531, 90099704, 90357200, 90567998],
]

if __name__ == "__main__":
    main()
