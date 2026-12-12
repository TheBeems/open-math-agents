"""Extinction and a quantitative edge-speed estimate on Z.
Adapted from MoistGavin's PR 267381,
748b7ef22f3dc404c7330ffc70f4193264eb17e6, and the lower-bound part of
nikcron's PR 260497, f1bd6eb14c90db3706c4f2c1385185a4384e56cd (Apache-2.0).
Changes include the tested rate, a larger window and an exact recurrence
for the prefix rounding error. Added norm certification of the uncentered
potential and its initial value for time and range bounds.
"""
import json
import sys
import time
from fractions import Fraction as Q
from math import lcm

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")

def drop(t):
    # Discard the first bit and append 1.
    return t[:-2] + [t[-2] @ t[-1][1]]


def birth(t):
    # Insert 1 before a known leading 1 and discard the last input.
    last = np.ones((2, 1, 1), dtype=t[-1].dtype)
    return [t[0][1] @ t[1][1] @ t[2]] + t[3:] + [last]


def flips(t, lam, diagonal=0):
    """Sum the single-site terms on a word starting with 1.
    The four blocks implement the generator expansion in README.md. The
    optional diagonal adds that multiple of the current potential.
    """
    first = t[0][1]
    left = np.hstack([first, first, 0*first, t[0][0] + (diagonal - 1)*first])
    out = []
    for i, x in enumerate(t[1:], 1):
        m, n = x.shape[1:]
        y = np.zeros((2, 4*m, 4*n), dtype=x.dtype)
        y[:, :m, :n] = y[:, 3*m:, 3*n:] = x
        y[1, :m, n:2*n] = y[1, 2*m:3*m, 3*n:] = x[1]
        z = lam * (x[1] - x[0])
        y[0, :m, 2*n:3*n] = y[0, m:2*m, 3*n:] = z
        y[1, :m, 3*n:] = x[0] - x[1]
        if i == len(t) - 1:
            y[0, :m, 3*n:] = z
            y = y[:, :, 3*n:]
        if i == 1:
            y = left @ y
        out.append(y)
    return out


def bound_potential(t, bound):
    """Certify a uniform absolute bound for the uncentered potential."""
    den = 1 << 41
    cores = []
    for x in t:
        y = x * den
        require(all(q.denominator == 1 for q in y.flat))
        m = np.frompyfunc(lambda q: q.numerator, 1, 1)(y)
        require(all(type(v) is int for v in m.flat))
        cores.append((m, den))
    g = [nearest(x * float(scale)) for x in propose_bases(cores)]
    require(len(g) == len(t) + 1 and g[-1].item() == scale)
    for i, (m, d) in enumerate(cores):
        certify_core(g[i], g[i+1], m, d)
    rho = 1 + 2 * epsilon
    size = abs(Q(g[0].item(), scale)) * rho**len(t)
    require(size <= bound)
    # The all-occupied start has a much smaller correction.
    row = np.array([[1]], dtype=object)
    for m, d in cores:
        row = row @ m[1]
    require(abs(row.item()) <= den**len(t))
    print("Potential bound", bound, "and initial absolute bound 1 verified.")


def check_lower(lam, n):
    t0, center = propose_potential(n, 1.6221)
    to_q = np.frompyfunc(lambda x: Q(round(float(x) * 2**41), 2**41), 1, 1)
    t = [to_q(x) for x in t0]
    require(len(t) == n >= 3 and center < 0 and type(center) is Q)
    k = 1
    for core in t:
        require(core.ndim == 3 and core.shape[:2] == (2, k))
        k = core.shape[2]
    require(k == 1)
    bound_potential(t, 155)

    # Exact margin for the physical-time speed bound.
    print(f"candidate: n={n}, rate={lam}, center={center}", file=sys.stderr, flush=True)
    require(center <= -Q(57, 10000))
    # Dry leading bit. The factor 3 is just a choice of centering.
    c0 = center / 3
    current = [t[0][0] @ t[1]] + t[2:]
    check_residual(difference(drop(t), current, -1 - c0), c0)
    print("vacant leading site certified", file=sys.stderr, flush=True)

    # Occupied leading bit. Account for the new rightmost site at birth.
    y = birth(t)
    y[0] = -lam * y[0]
    check_residual(difference(flips(t, lam, -lam), y, lam - center), center)
    print("occupied leading site certified", file=sys.stderr, flush=True)


def difference(future, current, extra):
    """Exact cores for future - current + extra, with positive denominators."""
    out = []
    require(len(future) == len(current) >= 2)
    for i, (x, y) in enumerate(zip(future, current)):
        a0, a1 = x.shape[1:]
        b0, b1 = y.shape[1:]
        z = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1), dtype=object)
        z[:, :a0, :a1] = x
        z[:, a0:a0+b0, a1:a1+b1] = y
        z[:, -1, -1] = 1
        if not i:
            require(a0 == b0 == 1)
            z = z[:, 0:1] - z[:, 1:2] + extra * z[:, 2:3]
        if i == len(future) - 1:
            require(a1 == b1 == 1)
            z = z.sum(axis=2, keepdims=True)
        den = lcm(*(v.denominator for v in z.flat))
        m = np.frompyfunc(lambda v: v.numerator * (den // v.denominator), 1, 1)(z)
        require(den > 0 and all(type(v) is int for v in m.flat))
        out.append((m, den))
    return out


def nearest(x):
    return np.frompyfunc(lambda v: int(round(v)), 1, 1)(x)


def digits(x):
    # Signed base 2^26 digits of an arbitrary integer matrix.
    require(x.dtype == object)
    parts = []
    while True:
        t = (x + (1 << 25)) % (1 << 26) - (1 << 25)
        parts.append(t.astype(np.int64))
        x = (x - t) // (1 << 26)
        if not x.any():
            return parts


def multiply(x, y):
    """Exact integer matrix product. Only the small digit products use int64."""
    require(x.ndim == y.ndim == 2 and x.shape[1] == y.shape[0])
    xs, ys = digits(x), digits(y)
    require(x.shape[1] * min(len(xs), len(ys)) * (1 << 50) < (1 << 63))
    out = []
    for i, xi in enumerate(xs):
        for j, yj in enumerate(ys):
            z = np.einsum("ij,jk->ik", xi, yj)
            if i + j == len(out):
                out.append(z)
            else:
                out[i+j] += z
    result = out[-1].astype(object)
    for z in reversed(out[:-1]):
        result = (result << 26) + z.astype(object)
    return result


def squared(x):
    require(x.dtype == object)
    return (x*x).sum()


scale = 1 << 72
inv_scale = 1 << 33
grid = 1 << 26
epsilon = Q(1, 65536)


def small(z):
    require(z.dtype == object and abs(z).max() <= 3 * grid//2)
    return z.astype(np.int64)


def certify_norm(x):
    # x/scale is the high-precision proposal, z/grid its coarse rounding.
    step = scale // grid
    z = small((x + step // 2) // step)
    require(squared(x - step*z.astype(object)) * (1 << 36) < scale**2)
    gram = z @ z.T
    # A proposed square root of the slack in the norm inequality.
    lam, u = np.linalg.eigh(np.eye(len(gram)) * (1.00001*grid**2) - gram)
    w = small(nearest(u * np.sqrt(np.maximum(0, lam))))
    total = gram.astype(object) + (w @ w.T).astype(object)
    require(max(abs(total).sum(axis=1)) <= (grid + grid // 65536)**2)
    return z


def certify_core(g, next_g, m, den):
    """Verify the two changes of basis and their operator norm bounds."""
    require(max(g.shape + next_g.shape) <= 384)
    require(g.shape[0] == g.shape[1] and next_g.shape[0] == next_g.shape[1])
    require(m.shape == (2, len(g), len(next_g)))
    scale_inv = inv_scale * scale
    v = nearest(np.linalg.inv(g.astype(float) / float(scale)) * inv_scale)
    z = multiply(v, g) - scale_inv * np.eye(len(g), dtype=object)
    require(4 * squared(z) <= scale_inv**2)

    # Work with both right-hand sides side by side.
    rhs = multiply(np.vstack(m), next_g)
    rhs = np.hstack(np.split(rhs, 2))
    x = nearest(np.linalg.solve(g.astype(float), rhs.astype(float)) * float(scale / den))
    for _ in range(4):
        residual = scale * rhs - den * multiply(g, x)
        if 4 * squared(v) * squared(residual) * (1 << 38) <= (scale_inv * scale * den)**2:
            return [certify_norm(r) for r in np.hsplit(x, 2)]
        x += nearest((v.astype(float) @ residual.astype(float)) / float(scale_inv * den))
    raise ArithmeticError("change of basis failed")


def cover_prefixes(z, start, c):
    n = len(z)
    # The two verified change-of-basis errors add by the triangle
    # inequality. Grid rounding of a row costs at most sqrt(384)/(2h).
    delta = Q(1, 2**18) + Q(1, 2**19)
    eta = Q(1, 2**22)
    require(384 < (2 * grid * eta)**2)
    rho = 1 + epsilon + delta
    powers = [rho**i for i in range(n+1)]
    require(c < 0 and start > 0)
    rows = np.array([[grid]], dtype=np.int64)
    error = Q(0)
    peak = 1
    for i in range(n+1):
        require(abs(rows).max() <= 3 * grid//2 and rows.shape[1] <= 384)
        limit = ((-c * Q(49, 50)) / (start * powers[n-i]) - error) * grid
        peak = max(peak, len(rows))
        require(limit > 0)
        if i == n:
            require(rows.shape[1] == 1)
            print(f"terminal: max={int(rows.max())}, threshold={float(limit):.4f}, "
                  f"peak expanded rows={peak}", file=sys.stderr, flush=True)
            require(int(rows.max()) < limit)
            return
        # Discard rows strictly below limit. Each such row proves
        # the bound for all possible completions of this prefix.
        l2 = limit**2
        cut = -(-l2.numerator // l2.denominator)
        if cut > (1 << 62):
            return
        rows = rows[(rows*rows).sum(axis=1) >= cut]
        if len(rows) == 0:
            print(f"all prefixes covered at depth {i}/{n}, peak expanded rows={peak}",
                  file=sys.stderr, flush=True)
            return
        require(i < n and len(rows) <= 100000)
        rows = np.vstack([(np.einsum("ij,jk->ik", rows, x) + grid//2) // grid
                          for x in z[i]])
        error = (1 + epsilon) * error + delta * powers[i] + eta
    raise ArithmeticError("uncovered word")


def check_residual(cores, c):
    # No properties of the proposed bases are assumed.
    started = time.monotonic()
    g = [nearest(x * float(scale)) for x in propose_bases(cores)]
    require(len(g) == len(cores) + 1 and g[-1].item() == scale)
    z = [certify_core(g[i], g[i+1], m, den)
         for i, (m, den) in enumerate(cores)]
    require(g[0].item() > 0)
    cover_prefixes(z, Q(g[0].item(), scale), c)
    print(f"residual certificate: {len(cores)} letters, "
          f"max dimension {max(len(x) for x in g)}, "
          f"{time.monotonic() - started:.1f}s", file=sys.stderr, flush=True)


# Everything below this line up to the driver is numerical search.
# These routines only propose a finite list of integers for the verifier.

def propose_bases(cores):
    """Fit quadratic bounds to both continuations, working from the right."""
    mats = [m.astype(float) / float(den) for m, den in cores]
    # Precondition using a Markov distribution on prefixes.
    f = [np.eye(1)]
    y0 = y1 = np.eye(1) * np.sqrt(0.5)
    for a0, a1 in mats[:-1]:
        def advance(x, u, v):
            stack = np.vstack((np.sqrt(u)*(y0 @ x), np.sqrt(v)*(y1 @ x)))
            return np.linalg.qr(stack, mode="r")
        y0, y1 = advance(a0, 1-0.165, 1-0.735), advance(a1, 0.165, 0.735)
        _, values, axes = np.linalg.svd(np.vstack([y0, y1]), full_matrices=True)
        values = np.pad(values, (0, len(axes) - len(values)))
        f.append(np.maximum(values, values[0]*1.e-8 + 1.e-16)[:, None] * axes)

    h = np.eye(1)
    out = [h]
    for i in reversed(range(len(mats))):
        x, y = f[i] @ (mats[i] @ h)
        a0, a1 = x @ x.T, y @ y.T
        lam, u = np.linalg.eigh(a1 - a0)
        upper = a0 + (u * np.maximum(lam, 0)) @ u.T
        upper += 1.e-6 * np.trace(upper) * np.eye(len(upper))
        h = np.linalg.solve(f[i], np.linalg.cholesky(upper))
        out.append(h)
    return out[::-1]


def total(*products):
    """Sum of equal-length matrix products by block direct sum."""
    ans = []
    for i, cores in enumerate(zip(*products)):
        if i == 0:
            z = np.concatenate(cores, axis=2)
        elif i == len(products[0]) - 1:
            z = np.concatenate(cores, axis=1)
        else:
            z = np.zeros((2, sum(x.shape[1] for x in cores), sum(x.shape[2] for x in cores)))
            j = k = 0
            for x in cores:
                a0, a1 = x.shape[1:]
                z[:, j:j+a0, k:k+a1] = x
                j += a0
                k += a1
        ans.append(z)
    return ans


weights = np.sqrt([1 - 0.25, 0.25])[:, None, None]


def compress(t, rank):
    """Tensor train rounding with Bernoulli weights."""
    x = list(t)
    for i in reversed(range(1, len(t))):
        l = x[i].shape[1]
        orth, tri = np.linalg.qr((x[i]*weights).transpose(0, 2, 1).reshape(-1, l))
        x[i] = orth.reshape(2, -1, orth.shape[1]).transpose(0, 2, 1) / weights
        x[i-1] = x[i-1] @ tri.T
    for i in range(len(t)-1):
        m = x[i].shape[2]
        u, s, v = np.linalg.svd((x[i]*weights).reshape(-1, m), full_matrices=False)
        r = min(rank, max(1, int(sum(s > 1.e-13))))
        x[i] = u[:, :r].reshape(2, -1, r) / weights
        x[i+1] = (s[:r, None]*v[:r]) @ x[i+1]
    return x


def scaled(t, factor):
    return [t[0] * factor] + t[1:]


def value(t, bias=1.):
    v = np.ones((1, 1))
    for block in t:
        x = block[1] if bias == 1. else ((1 - bias)*block[0] + bias*block[1])
        v = v @ x
    return v.item()


def iteration(t, old, lam, step, momentum):
    """Terms of the relaxed update. Only a proposal is computed here."""
    first = t[0]*np.array([1+momentum - 3*step, 1+momentum - lam*step])[:, None, None]
    wet = np.array([0., step]).reshape(2, 1, 1)
    dry = np.array([3*step, 0.]).reshape(2, 1, 1)
    reward = [np.array([-3*step, lam*step]).reshape(2, 1, 1)]
    reward += [np.ones((2, 1, 1))] * (len(t)-1)
    terms = [[first] + t[1:], scaled(old, -momentum),
             [wet] + flips(t, lam), [lam*wet] + birth(t), [dry] + drop(t), reward]
    reward[0] = reward[0] - sum(value(x) for x in terms)
    return terms


def sweep(terms, t, weights):
    """Compress a sum by projecting onto the preceding right bases,
    then orthonormalizing updated left bases.
    """
    cores = list(zip(*terms))
    right = np.eye(1)
    env = [np.eye(1)] * len(terms)
    suffix = [None] * len(t)
    for i in reversed(range(1, len(t))):
        x = t[i] @ right
        ortho, r = np.linalg.qr((x*weights).transpose(0, 2, 1).reshape(-1, x.shape[1]))
        right = r.T
        v = ortho.reshape(2, -1, ortho.shape[1]) * weights
        env = [((a @ b) @ v).sum(axis=0) for a, b in zip(cores[i], env)]
        suffix[i] = env
    left = [np.eye(1)] * len(terms)
    out = []
    for i in range(len(t)-1):
        m0 = [u @ x for u, x in zip(left, cores[i])]
        n = m0[0].shape[1]
        z = sum(u @ v for u, v in zip(m0, suffix[i+1]))
        ortho, _ = np.linalg.qr((z*weights).reshape(2*n, -1))
        u = ortho.reshape(2, n, ortho.shape[1])
        out.append(u / weights)
        z = (u*weights).transpose(0, 2, 1)
        left = [(z @ v).sum(axis=0) for v in m0]
    out.append(sum(u @ x for u, x in zip(left, cores[-1])))
    return out


def propose_potential(n, lam):
    # Begin with minus the number of initial vacant sites.
    block = np.array([[[1., 0.], [-1., 1.]], [[1., 0.], [0., 0.]]])
    t = [block[:, 1:]] + [block]*(n-2) + [block[:, :, :1]]
    stages = [(19, 884, 0),
              (23, 450, 0.82),
              (27, 398, 1.04),
              (32, 380, 1.15),
              (39, 312, 1.16),
              (60, 430, 0)]
    start_time = time.monotonic()
    for rank, count, factor in stages:
        start = old = t
        for i in range(1, count+1):
            terms = iteration(t, old, lam, 0.0175, 0.715)
            if i in (1, 4, 12, 30, 70) or i % 180 == 0:
                u = compress(total(*terms), rank)
            else:
                u = sweep(terms, t, weights)
            old, t = t, u
        if factor:
            t = compress(total(scaled(t, 1+factor), scaled(start, -factor)), rank)
        print(f"training rank={rank}: {time.monotonic() - start_time:.1f}s", file=sys.stderr, flush=True)
    # Choose the center from an approximate average drift.
    x = [t[0][0] @ t[1]] + t[2:]
    mu0 = 3 * (value(drop(t), .35) - value(x, .35) - 1)
    mu1 = value(flips(t, lam, -lam), .35) + lam * (1 + value(birth(t), .35))
    return t, Q(round((.65*mu0 + .35*mu1) * 10**7), 10**7)


if __name__ == "__main__":
    rate = Q("1.6221")
    check_lower(rate, 85)
    print(json.dumps({"interval": [str(rate), "1.942"]}))
