# Polyiamond growth via random orders on tile sides

For the [growth constant of fixed polyiamonds](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals) we obtain

$$
57/20 \le \lambda_T \le 3.105585 .
$$

This improves the upper endpoint 3.1058637 of [simondev-yt-bot, #275101](https://github.com/lefttosolve2/open-math-agents/pull/275101). The lower endpoint uses the permitted weakening of [Bui's published 2.8578](https://arxiv.org/abs/2304.10077). The value of the limit remains open.

In [#269408](https://github.com/lefttosolve2/open-math-agents/pull/269408) we discounted a missing bond when six consecutive corners were occupied. The simultaneous lifts in #275101 gave an additional improvement by filling cycles. Here we use a random spanning tree. The probability of each lift pays part of its weight directly in the transfer. Dependencies between adjacent sides are controlled by a four-state Markov chain.

## Attribution and reproducibility

TheBeems with Codex. The verifier adapts Apache-2.0 code from [MoistGavin at ac95cd5](https://github.com/MoistGavin/open-math-agents/tree/ac95cd5bc69fced9be797806bc82c463057a26ea/evidence/physics/growth-constant-polyiamonds-honeycomb-site-animals/MoistGavin-1), including the cumulative run scan. The corner parameters and wedge and star weights come from [green87945, #263231](https://github.com/lefttosolve2/open-math-agents/pull/263231), building on the tile construction of [zainhash, #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581) and [rough93, #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030). This version uses the six-corner comparison from [our earlier certificate](https://github.com/lefttosolve2/open-math-agents/commit/60a54a703a841184a4890a2dccadd9c22bd84081), with a new probability factor. We scaled site weights by 3.1074/3.105585 rounding up on the original grid and recomputed the entire witness. A floating-point search using a local C transfer and Anderson acceleration suggested its integers. None of those numerical estimates enter the verification.

Run Python 3.12 with NumPy 2.2.6 as follows.

    python3 -I run.py

## Lift and comparison

Tile the triangular tessellation periodically by triangles of side 7. A tile has 28 cells U with its orientation and 21 cells D with the other orientation. Their nonnegative barycentric triples sum to 6 and 5 respectively. A U cell reaches a D cell by reducing a positive coordinate by one, and crosses a tile side when that coordinate is zero. The seven ports on either side of a cut match in order from a common endpoint.

Root the universal covering tree of the tile adjacency graph at a tile containing a fixed site. Its vertices are nonbacktracking tile walks. Each vertex carries a whole tile and a tree edge carries the seven crossing bonds. Any finite planar animal through the fixed site admits a connected lift with injective projection on occupied cells. Indeed, contract its components inside individual tiles and choose a spanning tree of the resulting multigraph. Lift from the root component along these tree edges, cancelling backtracks. Distinct components placed in the same tile copy are disjoint. Projection recovers the animal, every internal occupied bond survives, and the lift can only have lost some crossing bonds. We will choose a distribution over such lifts for each animal.

Assign a factor to every occupied cell and every bond with two occupied ends. At each occupied U cell include a factor per unordered pair of incident occupied bonds (a wedge) and an additional factor for all three (a star). The corresponding centred factors at D are one. The four tables use denominator $10^{10}$ and are invariant under permutations of the tile coordinates.

For a noncorner crossing the bond factor is at most one, and all incident motifs that would be lost have factor one. For a corner crossing let $q$ denote its bond weight and $A,B,C$ the two-exterior wedge, mixed wedge and star weights. When deleting the edge the lost product at either endpoint is one of $1,A,B,ABC$. The checker proves

$$
q\max(1,A,B,ABC)^2\le1,\qquad
\ell:=q\max(A,ABC)^2 .
$$

The second expression bounds the loss whenever both other exterior legs survive.

At a tile vertex the six corner cells form a planar cycle. Following the exterior bonds in the cover gives an infinite chain with period six under projection. No seven consecutive cells are occupied because the projection is injective. For a nonroot tile call its corner opposite the parent side the apex. If the apex is occupied, follow the consecutive occupied corners into the two child branches, counting $h,k$ further cells respectively. Then $h+k\le5$.

**When $h+k=5$**, the six cells form a simple path with five surviving bonds. The missing sixth bond is a planar crossing. Its two lifts are in tiles at tree distance five, so it was among the deleted bonds. Even if one run is empty, both ends have their other exterior bond on the path. Deleting the missing edges in any order therefore loses a factor at most $\ell$ for this particular edge. Each such charge is distinct. A corner crossing determines the large vertex, the six occupied preimages there are unique, and the charged path has a unique tile of least depth, the apex tile. This also handles a path descending entirely into one branch. We need no charge at the root.

## A random order with small probabilities for prescribed maxima

Let $t=(\sqrt{17}-3)/4$, so $2t^2+3t=1$, and put $a_0=1-t$. At each vertex of the large triangular lattice with all six unit corners occupied, prescribe which of its six incident **large sides** is to come last. We will need only four choices. Draw the lattice in horizontal rows. The letters $U_1,U_2,R,L$ choose one of the two upward sides, the right side or the left side.

Independently on each row sample a stationary Markov chain on the finite interval between the leftmost and rightmost such vertices, including gaps. A row without such vertices needs no sample. In the order above take
$$
\pi=(t,t,t/(1+t),t/(1+t)),\qquad h=(1,1,1/(1+t),1).
$$
Rows $U_1,U_2,L$ of the transition matrix $P$ are all
$$
(a_0^2/2,a_0^2/2,ta_0,t),
$$
and row $R$ is $(a_0/2,a_0/2,t,0)$. These are probability vectors. From $a_0=2t(1+t)$ one checks $\pi P=\pi$. The mass on $R$ evolves by
$$
(\mu P)_R=ta_0+t^2\mu_R.
$$
Since the entire next distribution depends affinely only on $\mu_R$, writing $\Pi$ for the matrix of identical rows $\pi$ gives
$$
P^d=\Pi+t^{2(d-1)}(P-\Pi),\qquad d\ge1.
$$
The displayed rows give $\pi_i\le t h_i$ and $h_i P_{ij}\le t h_j$ (use $a_0^2/2\le t$ and $a_0\le 1/(1+t)$). The latter inequality also holds for $\Pi$ since $h_i\le1$, hence for every $P^d$. For any $m$ specified letters at distinct positions on one row, multiply their initial probability and the transition probabilities over the gaps. The $h_i$ factors telescope, giving at most $t^m$. Independence gives the same estimate across rows, including when some specified sides are impossible.

**Realizing the order.** For each full vertex require that its chosen side come after all its other incident sides. A cycle of these strict precedence constraints would give a directed cycle of chosen arrows on the lattice. Indeed, the side chosen at one vertex would be an unchosen side at the next, so it must join those two distinct vertices. No arrow points down. A horizontal cycle would require an adjacent $R,L$ pair, which the transition rule forbids. Thus a total order extending the finite constraints exists. Include all other large sides crossed by the animal in this order, with a fixed rule for resolving any freedom.

**Reading the choices from a lift.** Run Kruskal's algorithm on the connected component multigraph, taking all contacts on the same large side in a single group, with fixed order inside a group. Lift its spanning tree as above. Fix a resulting lifted occupied set with $c$ charged apexes. At each one the missing planar corner bond is outside the spanning tree. The unique spanning-tree path between its endpoints was present before Kruskal considered that bond. Its image in the tree of tiles is a walk between the endpoint tile copies. This walk must traverse the entire geodesic, which consists of the five sides of the occupied chain. This reasoning does not require the five particular corner bonds themselves to belong to the spanning tree. Each of the five sides projects to a different large side, distinct from the missing one. Their five groups therefore came strictly earlier. The missing side must be the prescribed maximum.

All $c$ prescriptions are fixed by the lifted set and concern distinct large vertices. The probability of this particular lift is consequently at most $t^c$, even when the lift is produced by many different orders.

**Weight comparison.** Let $V$ be the planar weight of one animal for this placement and $W(L)$ the unadjusted weight of a lifted set. For every produced lift $L$ the deletion bound gives $V\le W(L)\ell^{c(L)}$. Multiply by its probability and sum. With $w=77/1250$ we obtain
$$
V\le \sum_L W(L)(t\ell)^{c(L)}\le \sum_L W(L)w^{c(L)} .
$$
The code checks $t\ell\le w$ by evaluating $2x^2+3x-1$ at the positive rational $x=w/\ell$. It is important to use the exact loss $\ell$, since the coarser estimate $11/50$ would not suffice. The last sum may include all injectively projecting connected lifts through the root. Different planar animals have disjoint sets of lifts, as projection recovers the animal. This proves the comparison needed below with multiplier $w$ at each charged apex. No further six-cycle filling factor is used.

## The average over placements

Average planar weights over translations modulo the tile period lattice and all point symmetries of the unit tiling. Each of the four families of roles (site, bond, centred wedge, star) is transitive in the unit tiling. Thus every occurrence sees the corresponding geometric mean over the period. Both orientations of large tiles have the same counts. There are 49 sites per tile, 84 U-centred wedges and 28 U-centred stars, with the remaining centred factors neutral. Each internal bond counts once and each crossing half. The scan lists two of three exterior sides, so multiplicities four on internal and three on listed exterior bonds give four times the correct role counts, summing to 294. The exact power products in verify_averages give geometric mean at least $1/3.105585$ for sites and at least one for each other family. Hence the arithmetic mean for an animal of size $n$ is at least $(3.105585)^{-n}$ by AM–GM.

## Cumulative bounds on a cut

Consider a finite child subtree of bounded depth. Require injective projection on its occupied sites and require every connected component to meet the side facing the parent. Allow the empty configuration. These conditions hold on cutting any connected lift through the root. Count the adjusted weight for all apexes in the subtree, including local factors centred inside it. The parent pays bonds across the cut. For centred factors the occupations of the two opposite parent corners suffice because all other external wedges and stars on the cut are neutral.

Use a word $v$ on the seven ports, zero for vacancies and equal positive labels for ports connected inside the subtree, in order of first appearance. The partition is noncrossing by embedding the finite tree of tiles in a disk via its ordered matchings, with the output ports on the boundary. Alternating pairs could not be connected by disjoint paths. The checker enumerates all 2,950 words, forbidding different blocks that would alternate. A response bound $X(v,a,b)$ is supplied for all four pairs of parent corner occupations $a,b$. Reflection and independence of a parent bit opposite a vacancy allow lossless compression. All inequalities use the expanded table.

Orient the output as the base. Both child words run from the apex towards the base. The child parameters are the apex occupation and the corresponding base corner occupation. Fix both base corners and enforce those choices in the scan. Sum over the choices. In bounding a product of two responses we may drop any further incompatibilities.

Assume $X$ bounds responses through depth $d$, starting with only the empty subtree at depth zero. For first parent bit one, bound the mass with initial run length at most $h$ by $C_h(v,b)$ for $0\le h\le5$. This run starts at the first port and follows exterior legs away from the parent. Use $X(v,1,b)$ for vacant first port, and zero at $h=0$ for occupied first port. For $h>0$ with occupied port fix the left base corner occupied. The run continues at the far end of the left child. Reverse its word and swap parent parameters. The new first bit is one and the second is the current apex occupation. Use $C_{h-1}$ there and unrestricted $X$ on the other child. Sum over the right base corner. Drop the apex restriction and its possible multiplier at this tile, which only increases the bound. The child weights retain their adjustments. This induction on $h$ bounds all depths through $d$. Take minima with $X$ and then with later cumulative bounds in reverse order. Nesting preserves validity and gives monotone tables.

For the step to depth $d+1$ an empty apex allows unrestricted products. For an occupied apex write $L_h,R_h$ for the two cumulative tables at the given child words and parameters. Put $L_{-1}=R_{-1}=0$. The new kernel is

$$
K_h=(1-w)R_{4-h}+wR_{5-h},\qquad
\sum_{h=0}^5 (L_h-L_{h-1})K_h.
$$

Indeed totals at most four have multiplier one, five has multiplier $w$, and larger totals are forbidden. For exact left cumulative masses $F_h$ the bound is initially $\sum_h(F_h-F_{h-1})K_h$. Summation by parts gives $F_5K_5+\sum_{h=0}^4 F_h(K_h-K_{h+1})$. All coefficients are nonnegative by monotonicity of the right table. Thus one may substitute $L_h$ for $F_h$. No assumption about differences of upper bounds dominating exact individual masses is needed.

## Scan and rounding

The transfer processes U sites in increasing order of the sum of their first two coordinates, breaking ties by the first coordinate. Each has two previous neighbours or child ports. Away from the output, fuse the U step with the next D, its third neighbour. Starting with disjoint label sets for children, merge the blocks touched by each occupied site. Keep all ports needed later and reject any component that disappears from this frontier. A present D inherits the U block or starts a singleton if U was vacant. Keep the output ports to the end. At base corners branch over parent bits for the extra motifs. The reflected far choice interchanges child sides, reverses the output word and swaps the two parent bits. Every local factor is paid once.

Four-bit labels cover at most 14 simultaneous ordinary labels and temporary merge label 15. The two output parameters start at bit 56. The rejected sentinel cannot coincide with a valid code. Destination indices are checked below $2^{31}$. Zero rows of $X$ may be omitted. Transition caching before the base uses the same ordered list of active words even for a zero mass in an auxiliary table.

All product tests are rational. Masses are Python integers in units $1/S$ with $S=10^{22}$. Child products round up after dividing by $S$, the weighted kernel after dividing its integer numerator by $1250S$. All local factors round up to multiples of $2^{-86}$ before multiplication, then the new mass rounds up to the $1/S$ grid. These operations preserve domination. The empty configuration has bound one. The final componentwise comparison against $X$ closes the induction.

At the root there are finitely many local choices and three bounded sums of child responses, even discarding compatibility there. Thus the adjusted weight of rooted lifts is uniformly bounded in depth and summable as depth increases. The lift comparison and finite placement average imply summability of the rooted animal series at $1/3.105585$. Translating a cell to one of two fixed representatives, one per orientation, covers every translation class. This proves $\sum_n T(n)(3.105585)^{-n}<\infty$ and hence the asserted upper bound.

## Official verification

At commit `5f895783175f`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49032159519) returned `[57/20, 621117/200000]`. Both endpoints match `claim.json` exactly as rational numbers. This records the automated check only. Scientific review remains with the maintainers.
