# A361826 up to n = 10^4998

Two exact integer computations exclude an extra root of `n cos(x) = √x` in every positive cosine arc whose centre exceeds `n²`, for every integer `1 ≤ n ≤ 10^4998`. This is a finite result for H2 of the registered reduction. The unbounded question remains open. [OEIS A361826](https://oeis.org/A361826) · [Registered H2](https://github.com/lefttosolve2/open-math-agents/blob/ba36828264e59a6a6d546c87ae4e33dbaa14e6c1/reductions/oeis-a361826.R1.lean)

Suppose such a root lies in the arc centred at `C = 2πk`. Put `N = n²`, `δ = C−N` and `t = C−x`. Since `0 ≤ x ≤ N < C`, we have `0 < t ≤ π/2`. Squaring the root equation gives `δ = t−N sin²(t)`. The chord bound `sin(t) ≥ 2t/π` and the maximum of the resulting quadratic give `0 < δ ≤ π²/(16N)`.

Write `N/(2k) = p/q` in lowest terms, with `g = gcd(N,2k)`. The arc bound gives `p/q ≥ 3π/4`. Consequently `0 < q²(π−p/q) ≤ π/(12g²) < 1/(3g²)`. By Legendre's criterion, `p/q` is a lower continued-fraction convergent of π. If `b` is the next partial quotient, the strict lower error bound `1/((b+2)q²)` requires `3g² < b+2`. The numerator `gp` must be a square, and `gq` must be even. [Legendre's criterion](https://www.staff.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=88)

The first computation encloses π using Machin's formula and alternating series with directed integer rounding. Both rational endpoints determine the same initial 19,466 continued-fraction coefficients. It checks 9,733 lower convergents and 8,680 candidate multipliers. None satisfies both arithmetic conditions. The denominator of the first untested convergent has 9,998 digits. The program checks the range using `q < n²/2`.

The independent implementation works with `2π` and the reduced fraction `n²/k`. It obtains 19,461 common coefficients, checks 9,730 lower convergents and tests 2,304 products for being a square. The first untested lower numerator exceeds `(10^4998)²`. Each program uses Node.js BigInt arithmetic without external packages. This result has been checked computationally and has no Lean verdict.

```sh
node routes-cf-search.mjs 20000
node verify-screen.mjs --digits=20000
```
