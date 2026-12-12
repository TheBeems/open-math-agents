"""Exact rational checks for the planar XY lower temperature bound."""

import json
from fractions import Fraction as Q
from math import factorial, prod


# The fixed rational grid is finer than the uncertainty in the reported margins.
SCALE = 10**18
X, Y = Q("1.268"), Q("1.8098")
RHO_W, RHO_U = Q("0.01187"), Q("0.01861")
KAPPA = ((Q("0.03767"), Q("0.2288")), (Q("0.04654"), Q("0.23965")))


def down(x):
    return Q((x * SCALE) // 1, SCALE)


def up(x):
    return -down(-x)


def weights(x, power):
    half = x / 2
    partial = []
    tail = []
    for j in range(25):
        terms = [half ** (2 * i + j) / (factorial(i) * factorial(i + j))
                 for i in range(21)]
        # From the first omitted term onwards every term ratio is < 1/2.
        assert half**2 < Q(21 * (21 + j), 2)
        partial.append(sum(terms[:20]))
        tail.append(2 * terms[20])
    lo = [Q(1)]
    hi = [Q(1)]
    for j in range(1, 25):
        lo.append(down((partial[j] / (partial[0] + tail[0])) ** power))
        hi.append(up(((partial[j] + tail[j]) / partial[0]) ** power))
    return lo, hi


def leaf_bounds(w, W, u, U):
    def leaf(t, a, b):
        return a[abs(t)] / 4 + sum(a[j] * b[j] * a[abs(t - j)]
                                   for j in range(1, 23))

    alpha = W[1] * U[1]
    assert 0 < alpha < 1
    tail = up(alpha**23 / (1 - alpha))
    lo = {t: down(leaf(t, w, u)) for t in range(-2, 4)}
    hi = {t: up(leaf(t, W, U) + tail) for t in range(-2, 4)}
    return ({t: down(lo[t] / hi[0]) for t in lo},
            {t: up(hi[t] / lo[0]) for t in hi})


def kernel_bounds(a, b):
    # Each tuple is ordered by the plus and minus sign label.
    f = [(down((a[m] + a[m + 1]) / (1 + b[1])),
          down((a[m] - b[m + 1]) / (1 - a[1]))) for m in (1, 2)]
    h = (down((a[1]**2 + a[2]) / (1 + b[1])), f[0][1])
    far = (1 - b[3] / a[1]) / (b[1] + b[2] / a[1])
    boost = []
    for j in (0, 1):
        c = 1 + a[1] if j == 0 else 1 - b[1]
        diagonal = 1 + a[3] if j == 0 else 1 - b[3]
        v = b[1] + b[2] if j == 0 else b[1] - a[2]
        z = 1 + b[3] / a[2] if j == 0 else Q(1)
        boost.append(down(min(
            c * diagonal / v**2,
            c * (1 - b[3]) * a[1] / (b[2] * z * v),
            c * (1 - b[3]) / (b[2] * z)**2,
        ) - 1))
    return f, h, boost, far


def checks():
    w, W = weights(X, 1)
    u, U = weights(Y, 2)
    assert 0 < w[1] <= W[1] < 1 and 0 < u[1] <= U[1] < 1
    n, N = leaf_bounds(w, W, u, U)
    q = n[1]
    sqrt2 = Q("1.414213562373095048")
    reserve = min(1 / W[1], 1 / U[1], sqrt2 * 2 * u[1],
                  sqrt2, 2 * u[1] / W[1])
    needed_w = (1 - q) / (1 + q) * (1 + W[1]) / (1 - W[1])
    needed_u = (1 - q**2) / (1 + q**2) * (1 + U[1]) / (1 - U[1])
    strength_w, strength_u = ((1 + r) / (1 - r) for r in (RHO_W, RHO_U))
    a_gain = min(n[2] / N[1], n[-1])
    w_f, w_h, w_boost, w_far = kernel_bounds(w, W)
    u_f, u_h, u_boost, u_far = kernel_bounds(u, U)
    f = (w_f, u_f)
    h = (w_h, u_h)
    boost = (w_boost, u_boost)

    margins = {
        "W1 cap": Q(1, 2) - W[1]**2,
        "sqrt2": 2 - sqrt2**2,
        "q < 1": 1 - N[1],
        "N positivity": min(n.values()),
        "N finite gain": min(n[m + 1] - N[-m] for m in (1, 2)),
        "uniform leaf tilt": (1 - W[3]) * w[2] * u[2]
        - max(Q(0), Q(1, 4) - w[1] * u[1]) * W[1],
        "C_W reserve no leaves": 2 * w[1] - strength_w * strength_u,
        "C_W reserve with leaves": 2 * w[1] * q - strength_u,
        "other reserve no leaves": reserve - strength_u**2,
        "other reserve with leaves": reserve * q**2 - strength_u,
        "other reserve without edges": reserve * q**2 - 1,
        "transfer W": RHO_W - needed_w,
        "transfer U": RHO_U - needed_u,
        "rho_W <= rho_U": RHO_U - RHO_W,
        "positive rho": RHO_W,
        "rho < 1": 1 - RHO_U,
        "W far amplitude": w_far - 1,
        "U far amplitude": u_far - 1,
        "positive edge boost": min(w_boost + u_boost),
        "positive kernel bounds": min(v for bounds in f for pair in bounds for v in pair),
        "amplitude-one bounds < 1": 1 - max(v for bounds in f for v in bounds[0]),
        "compensated plus bound <= ordinary": min(w_f[0][0] - w_h[0], u_f[0][0] - u_h[0]),
    }

    # Cap each multiplier using every zero-leaf single-high pattern.
    # Products with three high factors are bounded by the largest one.
    caps = [[Q(1), Q(1)], [Q(1), Q(1)]]
    for pattern in range(8):
        signs = [(pattern >> j) & 1 for j in range(3)]
        incident = tuple(zip((0, 0, 1), signs))
        relative = prod(f[e][0][j] for e, j in incident)
        if sum(signs) % 2:
            relative *= 3
        for e, j in incident:
            caps[e][j] = min(caps[e][j], relative)

    # Sites with leaves and even parity have at most one high factor.
    for e in (0, 1):
        for j in (0, 1):
            caps[e][j] = min(caps[e][j], a_gain * f[e][0][j] * h[1 - e][j])
    caps[1][0] = min(caps[1][0], a_gain**2 * f[1][0][0])

    lift = tuple(tuple(1 + r * k / (1 + k) for r, k in zip(r_row, k_row))
                 for r_row, k_row in zip(boost, KAPPA))
    for e in (0, 1):
        for j in (0, 1):
            margins[f"kappa positive {e},{j}"] = KAPPA[e][j]
            margins[f"kappa cap {e},{j}"] = caps[e][j] - KAPPA[e][j]
            margins[f"kappa < 1 {e},{j}"] = 1 - KAPPA[e][j]
    for j in (0, 1):
        k = 1 - j
        low = lift[0][j] * lift[1][k]
        margins[f"odd site two high {j}"] = low - KAPPA[0][j] * KAPPA[1][k]
        gain = sum((n[m + 1] - N[-m]) * f[0][m - 1][j] * f[1][m - 1][k]
                   for m in (1, 2))
        margins[f"odd site one leaf W sign {j}"] = low * gain - (1 - q)
    gain = sum((n[m + 1]**2 - N[-m]**2) * f[1][m - 1][1]
               for m in (1, 2))
    margins["odd site two leaves"] = lift[1][1] * gain - (1 - q**2)
    for label, margin in margins.items():
        if margin <= 0:
            raise ArithmeticError(f"Unverified inequality: {label}")
    return margins


if __name__ == "__main__":
    checks()
    lower = 1 / (X + Y)
    assert lower == Q(5000, 15389) > Q(25, 77)
    print(json.dumps({"interval": [str(lower), "1.1346"]}))
