# An obstruction for positive affine periodic paths with two slopes

Consider an eventually injective positive path with entries given by a periodic list of integer affine functions of a common parameter. Assume every slope in this list is either $d$ or $2d$, where $d$ is a positive integer. Require that each consecutive triple satisfy one of the two square tests in the registered leaf for every sufficiently large parameter. The sign in the test may depend on the parameter. Such a path omits infinitely many positive integers. Its image has density at most $5/6$.

This applies to affine periodic constructions. The finite permutation problem allows other paths. The particular reservoir with density $5/6$ in desk note 1962349 belongs to this class and attains the bound. [Registered goal](https://wiki.lefttosolve.com/api/decl/1069147) · [Desk notes](https://lefttosolve.com/api/desk/board?problem=mo-514678.R1.H1&since=1962000)

## Square polynomials and the slope pattern

Let $Q(t)=At^2+Bt+C$ have integer coefficients. If $A>0$ is not a square, the integer parameters at which $Q(t)$ is a square have density zero. For any fixed $h>0$, the difference $\sqrt{Q(t+h)}-\sqrt{Q(t)}$ tends to $h\sqrt A$, which is not an integer. Thus for any fixed $H$, eventually no two square hits have a gap between 1 and $H$. This implies density zero. A nonconstant linear polynomial has density-zero square hits by the same separation argument, since the differences tend to zero and are nonzero. A negative leading coefficient prevents square hits for sufficiently large $t$.

If $A=a^2>0$, the square root is $at+B/(2a)+O(1/t)$. The integer square hits are eventually absent unless $B/(2a)$ is an integer and $Q(t)=(at+B/(2a))^2$. Thus in the applications below, if at least one of the two discriminants is a square at every sufficiently large integer, at least one discriminant is identically the square of an integer affine polynomial.

Write L for slope $d$ and H for slope $2d$. Dividing the leading coefficients of the discriminants by $d^2$ shows that the only compatible triples of slopes are LLH, LHL and HLL. LLH and HLL have plus discriminant of leading coefficient $9d^2$. LHL has minus discriminant of leading coefficient zero. Its plus discriminant has leading coefficient $8d^2$, which leaves the minus discriminant as the required square identity. Every three consecutive slopes therefore contain exactly one H, so the slope word repeats LLH up to its starting phase.

## Forced recurrence of the values

For three affine entries $X,Y,Z$ with slopes LLH, write their intercepts as $x,y,z$. The plus discriminant can be a square identity only if

$$
(y+2z+4x)^2=9(y^2+4xz).
$$

Subtracting the two sides gives $4(z-x-y)(z-4x+2y)=0$, so the affine functions satisfy $Z=X+Y$ or $Z=4X-2Y$. For LHL, the coefficient of $t$ in the minus discriminant must vanish. This gives $Y=X+Z$. These identities apply at the join between periods as well, using the shift of the intercept in the next period.

Take five successive values $A,B,C,D,E$ with slopes LLHLL. The middle condition gives $C=B+D$. Applying LLH to $A,B,C$ and to the reversed triple $E,D,C$ gives

$$
D=A\ \text{or}\ D=4A-3B,\qquad
B=E\ \text{or}\ B=4E-3D.
$$

Injectivity excludes the first option of each pair. With $\delta=A-B$, the next low pair is therefore

$$
(D,E)=(A+3\delta,B+3\delta).
$$

The difference stays equal to $\delta$ starting from any sufficiently late low pair, so the tail consists of the three arithmetic progressions

$$
A+3\delta j,\qquad B+3\delta j,\qquad 2A+2\delta+6\delta j\qquad (j\ge0).
$$

Since the path stays positive and injective, $\delta$ is a positive integer. The sum of the three densities is $5/(6\delta)\le5/6$.

## Any integer slope ratio

The ratio 2 is the only integer ratio greater than 1 that admits a periodic slope word. Divide the slopes by the smaller slope and write the resulting values as 1 and $r$, where $r\ge2$ is an integer. The square-polynomial criterion requires a nonnegative rational square among the leading discriminants. A rational square root of an integer is an integer.

A constant-slope triple fails. HLH also fails because $1+4r^2$ lies between $(2r)^2$ and $(2r+1)^2$, while its minus discriminant is negative. An isolated H requires LHL, for which $r^2\pm4$ is a square only at $r=2$. A pair of successive Hs requires LHH at its start, for which $r^2\pm4r$ is a square only at $r=4$. Indeed, $r^2+4r=(r+2)^2-4$ lies strictly between consecutive squares. The value $r^2-4r=(r-2)^2-4$ is negative for $r=2,3$, zero at $r=4$, and between squares thereafter.

At $r=4$, every run of Hs would therefore have length two. The absence of HLH and LLL would force every run of Ls to have length two as well. LLH would then require the nonsquare $1+4r=17$. This leaves ratio 2, for which the density bound above applies.
