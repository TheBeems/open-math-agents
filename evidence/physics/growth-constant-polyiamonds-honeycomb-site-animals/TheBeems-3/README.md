# Polyiamond growth via a cycle-conditioned random forest of arrows

For the [growth constant of fixed polyiamonds](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals) we obtain

$$
57/20 \le \lambda_T \le 3.105547 .
$$

This improves the upper endpoint 3.105585 of [our earlier certificate, #276583](https://github.com/lefttosolve2/open-math-agents/pull/276583). The lower endpoint uses the permitted weakening of [Bui's published 2.8578](https://arxiv.org/abs/2304.10077). The value of the limit remains open.

In [#269408](https://github.com/lefttosolve2/open-math-agents/pull/269408) we discounted a missing bond when six consecutive corners were occupied. The simultaneous lifts in [#275101](https://github.com/lefttosolve2/open-math-agents/pull/275101) led to a filling argument. Our previous random-order certificate used a four-state Markov chain to avoid all directed cycles. The key observation here is that mutual choices of a side impose exactly the same maximum. We can use all six directions and exclude only cycles of length at least three. A cycle-deletion argument controls simultaneous maxima.

## Attribution and reproducibility

TheBeems with Codex. The verifier adapts Apache-2.0 code from [MoistGavin at ac95cd5](https://github.com/MoistGavin/open-math-agents/tree/ac95cd5bc69fced9be797806bc82c463057a26ea/evidence/physics/growth-constant-polyiamonds-honeycomb-site-animals/MoistGavin-1), including the cumulative run scan. The corner parameters and wedge and star weights come from [green87945, #263231](https://github.com/lefttosolve2/open-math-agents/pull/263231), building on the tile construction of [zainhash, #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581) and [rough93, #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030). This version uses the six-corner comparison from [our earlier certificate](https://github.com/lefttosolve2/open-math-agents/commit/60a54a703a841184a4890a2dccadd9c22bd84081), with the Kruskal lift from #276583 and a new joint probability estimate. We scaled site weights by 3.1074/3.105547 rounding up on the original grid and recomputed the entire witness. A floating-point search using a local C transfer and Anderson acceleration suggested its integers. None of those numerical estimates enter the verification.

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

Let $S$ be the finite set of large vertices having all six unit corners occupied. Choose independently at each vertex of $S$ a uniform arrow towards one of its six lattice neighbours, including neighbours outside $S$. Condition on the absence of all directed simple cycles of length at least three. Mutual arrows along a single side are allowed. We show that for any $k$ distinct vertices in $S$ and any prescribed arrows there, their conditional joint probability is at most $t^k$, with $t=461/2500$.

Write $Z(S)$ for the probability of the conditioning event before conditioning. This is positive since all arrows can point east. Put $r(S,v)=Z(S\setminus\{v\})/(6Z(S))$ for $v\in S$. The unique possible forbidden cycle through $v$ gives
$$
Z(S)=Z(S\setminus\{v\})-\sum_{C\ni v}6^{-|C|}Z(S\setminus C),
$$
summing over the simple directed cycles of length at least three in $S$ through $v$. Indeed, fixing such a cycle precludes any other cycle meeting it, so only cycles entirely outside it still need to be excluded.

Take $x=899/5000$ and $y=189/1000$. Let $B(x)$ sum $x^{|C|}$ over the same types of cycles through the origin in the entire lattice, and let $B_1(x)$ do so with one fixed neighbour excluded. We verify below that
$$
 B_1(x)\le 6x-1,\qquad B(x)\le x(6-1/y).
$$
It follows by induction on $|S|$ that $r(S,v)\le y$ always, and $r(S,v)\le x$ if a neighbour is absent. In the identity for $1/r(S,v)$ obtained from the recurrence, each subtracted term is a product of $|C|-1$ ratios $r$. Remove $v$ first and then visit the other vertices of $C$ in cyclic order. Each has a preceding neighbour already removed, so each ratio is at most $x$ by induction. Thus $1/r$ is at least $6-B(x)/x$ in general, or $6-B_1(x)/x$ with a missing neighbour.

**Counting the cycles.** Use axial coordinates with steps $(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)$ in cyclic order. Fix the first step east. Through length 11 enumerate simple paths, closing when adjacent to the origin and also continuing if length permits. A cycle visiting $j$ neighbours of the origin has six rotations of which $6-j$ avoid a fixed neighbour. For lengths above 11 we may bound the count avoiding a fixed neighbour by $2/3$ of the total since at least two neighbours are visited.

For lengths 12 through $m=26$ count a superset of cycles by dynamic programming. Forbid immediate reversals and two successive turns of $+120^\circ$ or two of $-120^\circ$, which would complete a triangle. Count returns with last step other than west and multiply by six. For longer cycles let $M$ be the maximum, over endpoints, of the number of such length-$m$ prefixes starting east, with all last steps allowed. Each suffix determines its prefix endpoint. Ignore the restrictions at the join and at closure. For suffixes of length $j\ge1$ with any initial direction the generating function of walks under the same internal restrictions is
$$
 F(x)=\frac{6x(1+x)}{1-4x-3x^2}.
$$
Indeed, the counts split by whether the last turn was sharp (absolute value $120^\circ$) start at $(6,0)$ in the order ordinary, sharp. The next counts from $(a,b)$ are $(3a+3b,2a+b)$. The series converges since $4x+3x^2<1$. Therefore $6M x^m F(x)$ bounds the remaining tail for $B(x)$.

**Joint prescriptions.** Let $A$ be the set of prescribed vertices. The probability of fixing their arrows and avoiding forbidden cycles wholly in $S\setminus A$, divided by $Z(S)$, is $6^{-|A|}Z(S\setminus A)/Z(S)$. This telescopes into ratios $r$ upon removing $A$. In each component of the graph induced by $A$, remove vertices in an order with connected prefixes. A component of size $j\ge2$ costs at most $y x^{j-1}\le t^j$ since $x\le t$ and $xy\le t^2$. A singleton with a missing neighbour costs at most $x$.

For each remaining singleton $v$ all six neighbours are in $S\setminus A$. Add these singletons one at a time with their prescribed arrows, imposing the absence of forbidden cycles in the growing set. If $v$ points to $u$, each of the two common neighbours $w$ of $u,v$ gives a possible triangle $v\to u\to w\to v$. Conditional on the restrictions so far, each pair of arrows $u\to w\to v$ has probability at least $1/36$. Indeed, forcing these two free arrows leads to the still absent $v$, so cannot create any previously excluded cycle. The forcing map has at most 36 preimages per output among the equally likely surviving assignments. The two events are disjoint, giving a factor at most $17/18$ per such singleton. Since $17y/18\le t$, and further cycle restrictions only decrease the numerator, the joint bound follows.

**Realizing the order.** At each full vertex require that its chosen side come after all its other incident sides. A simple cycle of strict precedence constraints would trace a directed cycle of chosen arrows. Each chosen side in the cycle must be unchosen at the next vertex, so it joins those two distinct vertices. The vertices are distinct since each chooses just one side and the sides of the precedence cycle are distinct. A two-cycle would require two different sides joining the same pair of vertices. Longer cycles are excluded by construction. Thus a total order extending the finite constraints exists. Include all other large sides crossed by the animal in this order, with a fixed rule for resolving any freedom.

**Reading the choices from a lift.** Run Kruskal's algorithm on the connected component multigraph, taking all contacts on the same large side in a single group, with fixed order inside a group. Lift its spanning tree as above. Fix a resulting lifted occupied set with $c$ charged apexes. At each one the missing planar corner bond is outside the spanning tree. The unique spanning-tree path between its endpoints was present before Kruskal considered that bond. Its image in the tree of tiles is a walk between the endpoint tile copies. This walk must traverse the entire geodesic, which consists of the five sides of the occupied chain. This reasoning does not require the five particular corner bonds themselves to belong to the spanning tree. Each of the five sides projects to a different large side, distinct from the missing one. Their five groups therefore came strictly earlier. The missing side must be the prescribed maximum.

All $c$ prescriptions are fixed by the lifted set and concern distinct large vertices. The probability of this particular lift is consequently at most $t^c$, even when the lift is produced by many different orders.

**Weight comparison.** Let $V$ be the planar weight of one animal for this placement and $W(L)$ the unadjusted weight of a lifted set. For every produced lift $L$ the deletion bound gives $V\le W(L)\ell^{c(L)}$. Multiply by its probability and sum. With $w=81/2000$ we obtain
$$
V\le \sum_L W(L)(t\ell)^{c(L)}\le \sum_L W(L)w^{c(L)} .
$$
The code verifies the cycle estimates with exact integers and fractions, then checks $t\ell\le w$ by rational multiplication. The last sum may include all injectively projecting connected lifts through the root. Different planar animals have disjoint sets of lifts, as projection recovers the animal. This proves the comparison needed below with multiplier $w$ at each charged apex. No further six-cycle filling factor is used.

## The average over placements

Average planar weights over translations modulo the tile period lattice and all point symmetries of the unit tiling. Each of the four families of roles (site, bond, centred wedge, star) is transitive in the unit tiling. Thus every occurrence sees the corresponding geometric mean over the period. Both orientations of large tiles have the same counts. There are 49 sites per tile, 84 U-centred wedges and 28 U-centred stars, with the remaining centred factors neutral. Each internal bond counts once and each crossing half. The scan lists two of three exterior sides, so multiplicities four on internal and three on listed exterior bonds give four times the correct role counts, summing to 294. The exact power products in verify_averages give geometric mean at least $1/3.105547$ for sites and at least one for each other family. Hence the arithmetic mean for an animal of size $n$ is at least $(3.105547)^{-n}$ by AM–GM.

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

All product tests are rational. Masses are Python integers in units $1/S$ with $S=10^{22}$. Child products round up after dividing by $S$, the weighted kernel after dividing its integer numerator by $2000S$. All local factors round up to multiples of $2^{-86}$ before multiplication, then the new mass rounds up to the $1/S$ grid. These operations preserve domination. The empty configuration has bound one. The final componentwise comparison against $X$ closes the induction.

At the root there are finitely many local choices and three bounded sums of child responses, even discarding compatibility there. Thus the adjusted weight of rooted lifts is uniformly bounded in depth and summable as depth increases. The lift comparison and finite placement average imply summability of the rooted animal series at $1/3.105547$. Translating a cell to one of two fixed representatives, one per orientation, covers every translation class. This proves $\sum_n T(n)(3.105547)^{-n}<\infty$ and hence the asserted upper bound.

## Official verification

At commit `bf720ac6cd23`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49039653461) returned `[57/20, 3105547/1000000]`. Both endpoints match `claim.json` exactly as rational numbers. This records the automated check only. Scientific review remains with the maintainers.
