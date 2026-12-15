# All-anchor insertions for Klarner's constant

For fixed square polyominoes this certificate gives

    4.002531760000000193 ≤ λ ≤ 4.53.

Only the lower endpoint is new. The upper endpoint rounds up the published
[4.5252 of Barequet and Shalah](https://arxiv.org/abs/1906.11447).
The lower endpoint adds 1.93 × 10⁻¹⁶ to the published width-27 premise.
The gain is small in absolute terms. It is over 14 times the
1.333 × 10⁻¹⁷ gain in [#267925](https://github.com/lefttosolve2/open-math-agents/pull/267925),
which gives a much better upper endpoint separately. The exact constant is open.

## Starting family

Root an animal by requiring it to contain the origin. A fixed n-cell animal
gives n rooted translates, with no change in exponential growth. Put
v = (27,−1). Let F count rooted animals with no pair of cells separated by
any nonzero multiple of v, weighted by z to the number of cells.

The external numerical premise is the certified width-27 lower estimate
L = 4.00253176 from [Barequet, Rote and Shalah, sections 5–6](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf#page=9).
We use their rounding allowance and do not rerun their eigenvalue calculation.
On this cylinder the projection x + 27y has jumps ±1 and ±27. Translate
the least projected site to zero, choose a spanning tree deterministically
and lift from the origin. Each edge has a unique unit step with that jump.
Distinct vertices have distinct projections and projection recovers the input.
See also [Barequet et al., Lemma 1](https://math.colgate.edu/~integers/g22/g22.pdf#page=7).
Thus F has radius at most 1/L.

The forbidden-displacement idea is from rough93 [#244838](https://github.com/lefttosolve2/open-math-agents/pull/244838),
the product-law coupling from MoistGavin [#267676](https://github.com/lefttosolve2/open-math-agents/pull/267676)
and the weighted terminal comparison from jaykobdetar #267925. We remove
the phase restriction, control ambiguous reconstructions by their vacancy
cost and charge both distance-one and distance-two pairs.

## Geometry and decoding

Given an input P counted by F, every cell u is eligible. Choose any subset
with pairwise maximum-norm distances greater than 120. At each chosen u,
insert u+v (the partner) and modify only the following rectangle besides it,
in coordinates relative to u,

    D = [1,26] × [−5,5] on the square lattice.

All edits add cells. In D require an occupied path from b = (26,−1) to
some (1,y) for which (0,y) is an original occupied cell and |y| ≤ 2.
In particular b joins the partner. The path is part of the local
construction below, which also ensures connectivity of all additions.

In the output, mark each left endpoint s of an occupied pair s,s+v.
Every mark comes from a pair involving a new cell. Two cells in one edit
region cannot be a pair because its horizontal span is only 26. Distinct
regions cannot interact at this distance. The partner is the right endpoint
of the intended pair and cannot be a left endpoint since u+2v was absent
and remains untouched. For every other pair one endpoint lies in D and
the other is unchanged outside all edits. The left endpoint is within
maximum-norm distance 26 of u, whether it is the inside or outside one.

Cluster marks by joining those at distance at most 52. This gives one
clique per chosen anchor since marks belonging to distinct anchors are
at distance at least 121−52 = 69. Each cluster with t marks gives at
most t possible choices of its anchor. For any fixed valid set of guesses
we know the original configuration outside the rectangles by removing
the partners. Each of the t−1 other pairs in a cluster forces a distinct
original vacancy in D. Indeed each has an occupied outside endpoint.
Two such pairs using the same inside endpoint would put two original
outside cells at displacement 2v. All these forced sites are occupied
in the fixed output.

## Weights

Write l for the claimed lower endpoint, z = 1/l, p = z/(1+z), q = 1−p,
and p₀ = 19989878/10⁸ ≤ p. On D, normalizing the weights z to the number
of cells gives the independent site law of density p. The four exterior
bits m, in order from least significant, are d,e,f,g at (0,−1), (0,1),
(0,−2), (0,2). Let E be the required path event for this m. Write P₀₀
for its probability at density p₀ with m = 0. Put

    K = 2051/1000,       c = z P₀₀ / (1000 K).

The four special bits inside D are a,r,lw,h at (1,0), (2,0), (1,−1),
(1,1), in that order. Write I for their original mask. Use the extra
multiplier c W per selected anchor, where

    N = ar + lw·max(a,d) + h·max(a,e)
    W = 491 + 474(a+d) + 419(a+e) + 543(N+df) + 391(N+eg).

Summed over all cells, each horizontal or vertical bond contributes
893. Each unordered pair at graph distance two contributes 934.
For a vertical pair split the weight between its ends. For a horizontal
pair count at its left end. For a diagonal pair count there too, testing
the union of the two ways to connect it. Parity excludes adjacency.
There are at least n−1 bonds and at least n−2 distance-two pairs.
For the latter, order the cells by connected growth. From the third
cell on, an older neighbour has an even older or other already present
neighbour, giving a new pair at distance two. Therefore

    sum W ≥ 2318 n − 893 − 2·934.

## Transport on four sites

For each chosen u let T be the set of special sites whose translate by
v or −v is an occupied original cell outside the rectangles. These four
sites and their translates are far from other edits. T is known from
the outside configuration for each guess. All its sites must be vacant
in the input. We keep the factor q^|T| from that restriction.

Let μ_t(I) be the unconditioned four-bit probability at density t.
For each of 16 masks m and 16 masks T, run.py certifies a nonnegative
transport with the following supplies and upper capacities,

    input I disjoint from T      W(m,I) μ_p(I) / q^|T|
    other inputs                 0
    output J                     1000 μ_p(J) Pr_{p₀}(E | J) / P₀₀.

Allow I ⊆ J only. If a is occupied in J, each new special cell is
connected through a to u. Otherwise the only additions allowed are
the lower diagonal when d is set and the upper diagonal when e is set.
They each touch a fixed exterior cell. Integer augmenting paths route
the supplies rounded up in units of 10⁻¹⁶ to capacities rounded down
in those units. Scaling back and trimming the excess in each input row
gives the stated transport. Choose J at random according to its fraction
of that input row. This choice uses only the masks. The remaining
input sites in the relaxed comparison have their ordinary product law.
Conditional on fixed J the path event is increasing on those sites,
so its conditional probability at p is at least the one at p₀.

## Coupling and cost of a guess

For each used J, couple the remaining product-law sites to the product
law conditioned on E and J. Explore the output component of b. Query
b first, then free neighbours of reached occupied sites in a fixed
deterministic order, traversing any reached occupied special sites as
well. Stop on reaching a terminal and finish all unqueried free sites
identically. At each query before stopping, the conditional probability
s of occupation given E, J and the previous answers is at least p.
This follows by comparing the event with that bit present or absent.
Use independent uniforms with thresholds p for input and s for output.
The uniforms can be assigned beforehand. Conditional output sampling
therefore has the required law, preserves every input cell and adds
free sites only in the component of b. All additions join the input.

For clarity, this comparison defines a stochastic map also on each
specific input. For each free input bit sample its uniform within the
interval giving that bit. Then apply the output exploration. No original
vacancies outside the four special sites are forced into the product
law in advance. Such forcing could add disconnected sites.

Fix the full output of the rectangle, including J. Its answers determine
the query order and thresholds. Conditional on it, for each fixed input
mask routed to J the free uniforms remain independent on the respective
answer intervals. For any occupied output bit queried at threshold s,
the conditional chance its input was vacant is (s−p)/s ≤ q. After stopping
this chance is zero. Consequently k specified occupied free sites that
must have been vacant cost at most q^k. This bound holds uniformly over
the status routing to J.

Multiplying the transport capacities by c and using the conditional output
law gives pointwise at most z/K times the product probability of the full
output, before the vacancy discounts. Indeed the remaining ratio is
Pr_{p₀}(E | J) / Pr_p(E | J) ≤ 1 for every used column. Columns of zero
capacity need no conditional law. The special-site factor q^|T| and the
free-site factor q^k together are at most q^(t−1) by the distinct forced
vacancies. Restoring the common product normalization gives a total
weighted preimage bound of

    z^(1 + number of occupied output sites in D) · q^(t−1) / K.

Here z pays for the partner. Restricting to genuine inputs only decreases
the mass. The rectangles are disjoint, and the exterior data determining
each map are fixed per guess, so these bounds multiply. Summing guesses
costs at most t per cluster. With q₀ = 1−p₀, the ratios of successive
terms t q₀^(t−1) show the maximum is at t=5 and is less than K.
This proves the total input weight, including all choices and multipliers,
is bounded by the ordinary rooted output series at z. The empty choice
produces exactly the unmarked input and has no ambiguity.

## Packing and divergence

An anchor conflicts with at most D₀ = 241²−1 others. Insert anchors
one at a time in the sum of products over allowed subsets. Removing its
earlier neighbours costs a factor at most (1+cM)^D₀ where M = max W,
by summing over them freely. Thus an anchor of weight W multiplies
the sum by at least

    1 + c W (1+cM)^(−D₀) ≥ (1+ε)^W,       ε = 20857/10²⁴.

For the comparison it suffices to check W=M by convexity and equality
at zero. Use (1+cM)^(−D₀) ≥ 1−D₀cM and (1+ε)^M ≤ 1/(1−Mε).
The program checks the resulting sufficient rational inequality.

Thus the output series dominates (1+ε)^(−2761) times
F(z(1+ε)^2318). The strict comparison L(1+2318ε)>l places the
argument beyond 1/L. The ordinary rooted series diverges, proving λ ≥ l.

## Exact transfer and reproduction

Run Python 3.12 with `python3 -I run.py`. Only the standard library is needed.
The transfer scans the 26 columns from b toward the anchor, bottom up,
keeping the component labels of the last eleven sites. Zero denotes a
vacancy, −1 the component of b, and other labels are canonical by first
occurrence. A new occupied site joins the oldest slot and, except at
row zero, the most recent slot when occupied. Discard states that lose
the b component after its introduction. Force b occupied with its
usual numerator weight. Track the four occupancy bits in the last
two columns. At the end test which of rows 4,6,3,7,5 are reached and
sum by exterior and interior masks. Every site contributes numerator
19989878 or 80010122 over 10⁸. All joint probabilities have common
denominator 10²²⁸⁸. The 256 decimal numerators ordered by m then J,
each followed by LF, have SHA-256
`91d7eabd9a329439be6b2bf2d0ab6334ac08c0618558370188ca9563c9c81de6`.
Independent C++ reconstruction gave the same integers and was tested
against direct graph searches on small rectangles.

The Apache-2.0 function `follow` is from jaykobdetar's
[checker at 772cdce6](https://github.com/jaykobdetar/open-math-agents/blob/772cdce6d5ea9b103e6438975a2cbd5b9189e311/evidence/physics/klarner-constant-polyomino-growth/jaykobdetar-1/run.py).
The transfer has been adapted to retain joint patterns. The transport,
all-anchor reconstruction, vacancy analysis and two-step weights are new.


## Official verification

At commit `d3f768261593`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/48976625937) returned `[4.002531760000000193, 4.53]`. Both endpoints match `claim.json` exactly as rational numbers. This records the automated check only. Scientific review remains with the maintainers.
