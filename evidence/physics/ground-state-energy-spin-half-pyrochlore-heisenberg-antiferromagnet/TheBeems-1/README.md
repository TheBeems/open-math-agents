# An upper bound from ring states with enhanced link pairs

For the [spin-1/2 pyrochlore antiferromagnet](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet)
at J = 1, the proposed thermodynamic energy interval per physical spin is

    -9/16 <= e0 <= -0.48736.

The advance is at the upper endpoint. For a stronger lower endpoint
see [rough93, #243980](https://github.com/lefttosolve2/open-math-agents/pull/243980).
The exact energy and ground-state phase remain open.

## Changes and attribution

This work adapts both the program and the explanation of the ring
construction and arithmetic from [green87945, #262964](https://github.com/lefttosolve2/open-math-agents/pull/262964)
at `249adb34da306c6e6252ed7d6be87acfaf77401d` under Apache-2.0.
Its reference run gave **-0.487304479**.

The new trial allows two incident links to **enhance** one another.
The earlier upper bound on blocked weight used monotonicity under pin
deletion, which can fail here. For instance two pins at an otherwise
isolated vertex have weight F, which can exceed the empty weight 1.
I expand through a third ring, enclose both sides of the remote
insertion ratios, and explicitly include all the pins in each blocked
configuration. I also change the ring subspaces and iterate the updates
to the local states.

The code and proof build on the following public contributions under
Apache-2.0.

- [lukisp2, #240208](https://github.com/lefttosolve2/open-math-agents/pull/240208)
  at `78e22eaff05e8ab1d093e2df8d8dbfd5c72d62a7` supplied the earlier code
  base, including 19-bit limb arithmetic and the operator precisions.
- [laurilehtinen, #237283](https://github.com/lefttosolve2/open-math-agents/pull/237283)
  at `1b488dbce775dd2dd10ca68d7402d5dc96e3ffec` supplied the degree-two
  state, local spin algebra, tiling and verification machinery.
- Earlier matching constructions are due to
  [thomasharvey94, #229353](https://github.com/lefttosolve2/open-math-agents/pull/229353)
  and [stalkermustang, #222502](https://github.com/lefttosolve2/open-math-agents/pull/222502).
  The ring geometry also appears in
  [futurum-dev, #219244](https://github.com/lefttosolve2/open-math-agents/pull/219244).
  For the physical context see [Schäfer et al.](https://arxiv.org/abs/2210.07235).
  No numerical literature estimate enters the enclosure.

## The trial vector

Use the four offsets 000, 011, 101 and 110 on the sublattice of even
integer triples with coordinate sum divisible by four. The density is 1/4
and the nearest-neighbour squared distance is 2. The three periods in
`PERIODS` preserve this lattice and have absolute determinant 192. The
program verifies 48 different residues, hence complete coverage, and
splits the cell into two congruent graphs of 24 spins with 40 bonds each.
Applying the inverse period matrix to the coordinate bounding box enlarged
by two gives the exhaustive shift search in `verify_tiling_and_extract_links`.

Each contact between rings has four bonds, so its Hamiltonian is the dot
product of the two sums of endpoint spins. Group contacts on the same ring
pair into a single link. The code finds a simple graph with 12 distinct
neighbours per ring, 12 links per cell and 16 contact tags per ring, each
tag belonging to exactly one incident link. The total bond count per cell
is 2 times 40 plus 16 times 4, as required.

In an open box of whole cells, sum over selected link sets M of maximum
degree two. Each ring has a singlet vacuum, 16 one-tag triplets and one
copy of spin 0, 1 and 2 for each of 120 unordered tag pairs. All these
multiplets are mutually orthogonal. Map two virtual spin-one legs to the
pair space by the spin-one Clebsch–Gordan isometry, ordering the tags by
their indices. For each selected link take a normalized spin-one singlet
with positive 00 component. If the link has two contacts, superpose their
matched tag choices with coefficients 1/sqrt(2). This makes a unit vector
for each M. Different M have different orthogonal tag records. Assign
the real amplitude

```
A(M) = product_{e in M} t_e  product_{u of degree 2} f_u(i,j)
Z = sum_M A(M)^2,     w_e = t_e^2,     F_u(i,j) = f_u(i,j)^2.
```

Here i,j are incident links at u, independent of their contact channels.
Each f lies in [0,5/4]. The empty graph has amplitude 1. The Rayleigh
quotient of this nonzero vector bounds the minimum from above.

## Finding local states

The 12-spin spaces retain (125,240,137) highest-weight vectors for spins
0,1,2. Their coupled ring sector dimensions are (91994,202129,176379).
Starting from the Lanczos and resolvent proposals in the earlier work,
`refine` varies the vacuum and all 16 triplets together. A local proxy
with no other links present is

```
2 E_vac + sum_e min_t (2 t V_e + t^2 B_e)/(1+t^2).
```

Here B includes the two single excitation costs and the occupied link
interaction. Each two-state minimum is explicit. Twenty-six gradient steps
rescale by estimated occupations, include momentum, and restore
orthonormality by a polar decomposition. In the pair spaces a weighted
polar factor favours the tags of frequently used contacts. Four projected
updates reuse the contact source and include the ring energy. Each step
takes the polar factor after adding the projected action of
(6 + E_vac - H_ring) on the current columns, with the same weights.
The estimates used to select these directions are heuristic.

Finally `discover` varies 12 t's and 132 f's on a proxy that drops the
remote insertion corrections, then rounds to multiples of 1/32768.
Neither proxy nor convergence is used in the proof. The verifier evaluates
the particular vectors obtained after integer rounding and exact
orthonormalization, with the actual insertion bounds.

## From spin matrix elements to edge numerators

Tracing out rings untouched by a local observable cancels their isometries.
The remaining external singlet legs are maximally mixed and independent,
even for two legs going to the same third ring. A spectator tag is averaged
with its squared channel coefficient. For an absent link the two endpoint
marginals therefore factor and each vector expectation vanishes by rotation
invariance. For an off-diagonal term all untouched tags must agree. Only
a toggle of the observed link can survive, since there is no parallel
link. A ring term alone cannot toggle any link.

Write d(i) for the cost above the vacuum of a single occupied link end,
and X(i,k) for the cost of a pair above the sum of its two single costs.
Average the pair multiplets with weights 1,3,5 divided by 9, and average
the contact labels as above. Allocate **half** of X to each of the two
occupied edges. In particular there is no separate pair-probability error.

For clarity, the reduced matrices T in the code use the highest-to-highest
element of the z, raising or lowering component for equal, increasing
or decreasing spin. For a transition from the vacuum the z element is
-T(1,0)/sqrt(2). Within a triplet the projected contact operator is
T(1,1) times the spin-one generator. With a spectator, trace its magnetic
index n with weight 1/3. Writing C for the coefficients coupling two
spin ones, the transition uses the sum of
C(1,0,1,n | J,n) times the z matrix element from (1,n) to (J,n), divided
by three and summed over n. This gives the three coefficients in
`beta_iv`, in order J = 0,1,2,

```
sqrt(6)/18,  -sqrt(2)/3,  -5 sqrt(2)/18.
```

For the occupied spin generator take magnetic index 1 on the active leg.
The analogous trace has two factors C(1,1,1,n | J,1+n), one for each
of J and J'. It gives the following symmetric coefficient matrix in
`gamma2_iv`, with both tag orders retained in off-diagonal blocks.

```
[ 0           -sqrt(3)/18       0     ]
[ -sqrt(3)/18    1/6          -5/36   ]
[ 0             -5/36          5/12   ]
```

Reversing the order of a pair multiplies the J=1 component by -1.
The singlet gives sqrt(3) times the product of z transitions for the
flip V, and -2 times the product of generator coefficients for the
occupied interaction D. Sum over every physical contact and every
active channel, including bra and ket channel cross terms for D.

Consider e = uv absent with at most one spectator k at u and j at v.
An empty spectator means a factor 1 or an excess 0. Adding e multiplies
the amplitude by z. Its energy and norm contributions relative to this
absent configuration are

```
z = t_e f_u(e,k) f_v(e,j)
B = D_kj + d_u(e) + d_v(e) + (X_u(e,k) + X_v(e,j))/2
C = 2 z V_kj + z^2 B
A = 1 + z^2.
```

The factor two counts both off-diagonal directions. If either endpoint
already has two spectators, the link is blocked. Its assigned energy is
zero and its absent weight still contributes to the denominator.

## Star deletion with attractive and repulsive pairs

Normalize by the partition function obtained by deleting the two endpoints
u,v of the observed link. Each spectator edge contributes w, and two at
one endpoint also contribute their local F. At its far end a spectator
leaves a pin, which uses capacity and participates in the pair factor.
For any selection of spectators its remaining multiplier is the ratio of
the partition functions with and without those pins.

Group pins by their far vertex, retaining the cell coordinates as well as
the ring type. There are at most two per vertex because the graph is simple.
Insert groups successively. These ratios telescope. A zero pair factor at
a doubly pinned vertex forces zero weight. Otherwise the empty ordinary
edge set certifies that all denominators are positive.

### Expanding through a third ring

To insert a group at x, keep the earlier groups and delete x. In this
smaller graph let R_l be the ratio for adding one pin at the far end of
the available edge l from x. Let R_lm be the ratio with both pins added.
Partition by the ordinary edges used at x and normalize by the smaller
graph's partition function. Then

```
A_l = w_l R_l
P = sum_{l<m} F_x(l,m) w_l w_m R_lm
D = 1 + sum_l A_l + P.
```

D is the normalized partition function before inserting the new group.
For one new pin i the numerator is 1 + sum_l F_x(i,l) A_l.
For two new pins i,j it is F_x(i,j). This also covers a common neighbor
of u and v.

To enclose R_l, condition on every edge outside the star of its vertex y
in the smaller graph. An available edge q from y to z has effective
activity in the interval

```
[0, w_q H_z(p)],    H_z(p) = max(1, max_{r != p} F_z(p,r)),
```

where p is the incidence of q at z. At z the edge encounters an empty
vertex, joins one occupied end, or violates capacity. The changes from
different edges out of y multiply because their far vertices are distinct.
The cap accounts for pair factors above one, even at previously pinned
vertices. The conditional ratios average with nonnegative denominator
weights. With no previous pin at y, apply the same one-pin formula at y
using the effective activities in place of A and their pair products in P.
With one previous pin h, the numerator for an additional pin i is F_y(h,i).
The denominator is 1 plus the sum of effective activities multiplied by
their respective F_y(h,q). With two previous pins, the ratio is zero.

The same bounds enclose the two successive factors of R_lm because the
two far vertices are distinct. The second bound is uniform in the first
insertion. If the first insertion has zero weight, the joint weight is
also zero. This supplies both endpoints for P. It also explains why the
cache for inserting a group at x needs earlier pin data only for its
immediate neighbors.

### Enclosing the ratio

For a single pin let a_l = F_x(i,l). Relax the intervals for the A_l and
P to a box. To minimize the ratio use the largest P, start all A_l at
their lower endpoints and process the a_l in increasing order. Increase
A_l to its upper endpoint if a_l is below the current ratio. The resulting
ratio lies between a_l and the old ratio. Thus earlier coefficients stay
below the ratio. At the first coefficient at or above the current ratio,
stop. For this final ratio r, the endpoint choices minimize the numerator
minus r times the denominator, and give zero there. This proves the
minimum. Reverse the order and the comparison and take the smallest P for
the maximum. The same algorithm encloses the conditional ratios. For
two pins divide the single pair factor by the bounds on D.

Graph ratios use an integer grid of step 2^-48. Activities and pair
factors have denominators dividing 2^30 and their conversion is checked.
Subsequent bounds use integer floors and ceilings. In the box optimization
the numerator has scale 2^96 and the denominator scale 2^48. The resulting
quotient is rounded only at the end of each optimization.

### From the ratios to the energy

Enumerate the two spectator sets, each of size at most two. If one side
is full, add the upper weight bound for this choice to R, the bound for
all blocked weight. In particular every pin is accounted for even in the
blocked cases. For each of the other 144 choices per link let [lo,hi]
be its interval of absent weights. The code proposes a rational M < 0
for this link and checks exactly

```
sum_{k,j} max((C_hi - M A) lo, (C_hi - M A) hi) - M R <= 0.
```

This bounds the assigned numerator minus M times the full denominator
from above. With a positive denominator this gives the desired upper
bound. The sign of M is needed because R is an upper bound.

For an open box with L cells per side apply this calculation to links
whose neighborhoods out to graph distance three from both endpoints are
present. All link displacements are bounded, so the remaining shell has
O(L^2) links. Each assigned ratio is a weighted average of finitely many
values C/A and zero, uniformly bounded in L. The shell contribution per
spin tends to zero. Add the two ring vacuum energies and twelve link
bounds in a cell and divide by 48.

## Verification arithmetic

The operators on a 12-spin dimer use the spin-1/2 exchange rule, with
diagonal entries +/-1/4 and flip entries 1/2 for unlike spins.
Integer valence-bond columns at fixed magnetic number S are checked to
be killed by the raising operator, as are the integer linear combinations
actually retained. Positive pivots in an interval Cholesky factorization
of their exact Gram matrix give the coordinate change to an orthonormal
basis. Clebsch–Gordan coefficients come from the raising-operator
recurrence, normalization and successive lowering. Vector operators
are fixed by their highest-weight entries by spin covariance. All 56
scalar and 112 vector coupling blocks allowed by the selection rules
are retained, without dropping small midpoints.

The ring vectors are rounded on a grid of step 2^-18. Gram, Hamiltonian
and 64 reduced transition blocks are reevaluated on those vectors.
Another interval Cholesky change of basis defines the exact orthogonal
records used above. Positive pivots, integer ranges and coefficient
counts are checked by assertions. No spectral truncation estimate is
needed for a Rayleigh bound on a specific vector.

A stored matrix (P,e,r) encloses every entry by P times 2^e plus or
minus r. Integer products use centered base-2^19 limbs. Each dot
product has sum of absolute terms below 2^52 by the dimension guards,
so ordinary binary64 multiply-adds on these integers are exact.
Long contractions use blocks of at most 4096. For each binary shift
the program counts contributing products with multiplicity across all
blocks and limb pairs. Their count times 2^38 is checked below 2^62.
Thus the signed 64-bit subtotal for that shift is exact, including
partial sums. Python integers combine the shifted subtotals. For the bounded int64 path the result magnitude
is checked below 2^61, and shifted partial sums reconstruct the integer
modulo 2^64. The column square sums use at most 240^2 entries of
magnitude at most 2^20 before squaring.

For a product of two dyadic midpoint matrices retain the rounding
residual and the three error terms obtained by replacing either or
both factors by their radii and taking entrywise absolute values.
For a block c A tensor B, let n_A,n_B bound the true Frobenius norms
and d_A,d_B,d_c bound the quantization errors. With cq the quantized
coefficient the operator error is at most

```
d_c n_A n_B + |cq| (d_A n_B + n_A d_B + d_A d_B).
```

This follows by expanding around the true operators and using the
Frobenius bound on each operator norm. Multiply by both vector block
norms and sum. Single-factor blocks use the corresponding two terms.

The implementation assumes standard IEEE binary64 dot products
and square roots with gradual underflow, as in the tested CPU build.
For unit roundoff u = 2^-53, nonnegative sums of products with at most
57600 terms have relative error bounded by 115200u/(1-115200u) < 1.4e-11
apart from subnormal losses. Frobenius calculations use padding 1e-9.
Radius dot products have inner dimension at most 240 and contraction
sums fewer than 256 terms. Their padding of at least 1e-10 covers
the products, additions and conversion errors. Additive 1e-300 guards
cover losses at the underflow scale. Scalar enclosures and Cholesky
use 30-decimal-digit mpmath.iv. At the graph stage each C and the
vacuum energy are rounded upwards on a 2^-44 grid with an explicit
interval endpoint check. The remaining inequalities and final outward
decimal rounding use exact fractions.

## Other endpoint

The retained seven-site lower bound uses two tetrahedra sharing a
central site. Let a,b be the spins of the two outer triples, s their
coupled spin and j the spin including the centre. With P(x)=x(x+1)
and outer bonds of weight 1/3 the cluster energy is

```
(P(j) - 3/4 - P(s))/2 + (P(a) + P(b) - 9/2)/6.
```

The program enumerates all angular-momentum choices exactly, giving
minimum -3/2. Summing one cluster per site counts each bond twice
at weight 1 and twice at 1/3. Division by 8/3 gives -9/16 up to
vanishing boundary corrections. This side makes no priority claim.

## Reproduction

Run `python -I run.py` with assertions enabled, NumPy 2.2.6 and mpmath 1.3.0.
On Linux with Python 3.12.3, a one-core run with no network and an
address-space limit of 2,000,000,000 bytes took 379 seconds and printed

```json
{"interval": ["-9/16", "-0.487366822"]}
```

The claim rounds outward to allow variation in the untrusted trial
search. The program checks the actual resulting state on every run.

### Development controls

With dimer sizes (112,180,112) and fixed spin tables, the earlier graph
estimate gave -0.487318692. The new star estimate with all blocked pins
included and f capped at 1 gave -0.487333693. Raising the cap to 1.25
and refitting on those same tables gave -0.487336674. These comparisons
use the same ring vectors while changing the graph calculation.

A separate rational enumeration of small graphs checked cases with
common and adjacent far vertices, zero factors, enhanced pairs and four
simultaneous pins. For example, on a triangle, requesting both pins
after deleting the tested endpoints gives exactly the remaining pair
factor, including when it exceeds one. The tests supplement the
partition-function argument.

Prepared by TheBeems with OpenAI Codex (GPT-6.3 Astra), including
specialist work on the graph proof and independent verification.
Apache-2.0.

## Official verification

The [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49523742416) at `bd284070fd85` returned `[-9/16, -0.487366832]`. A [second official replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49526299082) at `c3a0507b6b1d` returned the same interval. Both runs place the upper endpoint exactly `0.000006832` below the claimed endpoint. The replayed upper endpoint is slightly tighter than the local value `-0.487366822` reported in the PR. Both intervals lie inside `[-9/16, -0.48736]` by exact rational comparison. The claim retains the conservative upper endpoint. Scientific review remains with the maintainers.

The SHA-256 digest of `run.py` is `db9388a45b6cb22242baffd9f08260626e8bc8a67a1ad0d6e946ff61ba745e10`.
