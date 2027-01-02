# A loss at every slice of a double cover for cubic ice

For the number of Eulerian orientations of the diamond lattice, write $w$ for the limiting growth constant per vertex. We obtain
$$
 \boxed{\frac32\le w\le 1.50983999945}.
$$
The numerical input is the five-lane transfer estimate from detochenko's merged [PR #388870](https://github.com/lefttosolve2/open-math-agents/pull/388870). The upper bound follows by proving a strict loss at every slice when passing from five to ten lanes. This leaves the exact constant open.

Write $H_M$ for the five-lane ring with $M\ge7$ slices and $H'_M$ for its ten-lane double cover. Write $E(G)$ for the number of orientations of $G$ with indegree two at every vertex. The comparison proved here is
$$
 E(H'_M)\le E(H_M)^2
 \left(1-\frac{1}{2048}\left(\frac4{1026}\right)^2\right)^M. \tag{1}
$$

## Lower endpoint

On a finite 4-regular periodic graph with $n$ vertices, pairing the four incident edge ends at every vertex gives $3^n$ choices. For each pairing the resulting circuits can be directed, producing at least one compatible Eulerian orientation. Each Eulerian orientation occurs with exactly $2^n$ pairings, since at each vertex one matches the two incoming edge ends bijectively to the two outgoing ends. Double counting gives $E(G)\ge(3/2)^n$. Taking roots and the limit along periodic boxes gives the lower endpoint.

## Quotients and inputs

Use the finite-quotient comparison from [PR #388870](https://github.com/lefttosolve2/open-math-agents/pull/388870), which gives $w^{2m}\le E(G)$ for a quotient with $m$ cells, each containing two vertices. We also use that PR's five-lane transfer matrix $T$, its central-sector reduction $\rho(T)=\rho(T_{17})$ on the 35-bond cut, and its certified bound $\rho(T_{17})\le 1.50984^{10}$. In particular, the input controls the five-lane growth rate itself. An upper bound on $w$ alone would not suffice.

The ten-lane obstruction and difference-pairing experiment below follow PythonProgrammer77's [PR #391517](https://github.com/lefttosolve2/open-math-agents/pull/391517). The underlying double-cover inequality is due to [Csikvári and Imolay, Theorem 1.7](https://arxiv.org/abs/1905.06678). The new step is to insert the slice penalties successively, retaining a nonnegative pairing expansion after conditioning on either orientation.

Use lattice cells $x\in\mathbb Z^3$, with edges connecting $A_x$ to $B_{x+u}$ for $u=0,e_1,e_2,e_3$. With lane indices modulo five and time modulo $M$, the neighbors of $A(j,t)$ are $C(j,t-6),C(j+2,t),C(j+3,t),C(j,t+1)$. In the ten-lane graph use the same formula modulo ten. Both are finite lattice quotients, from the map
$$
 x\longmapsto (2x_1+3x_2,\;6x_1+6x_2+7x_3)
$$
modulo the lane count and $M$, with $C(j,t)=B(j,t+6)$. The map is onto since $e_2-e_1$ supplies a unit lane increment and $6,7$ generate the time coordinate. The two same-slice edge types form one cycle $C_t$ of length ten downstairs and one of length twenty upstairs, since the two lane increments differ by one. Thus $C_t$ has odd sheet-exchange parity. These cycles have disjoint vertex sets.

## Averaging the obstruction

Choose two independent uniform Eulerian orientations $\omega,\eta$ of $H_M$. At each vertex pair the incoming disagreement edges with outgoing disagreement edges uniformly and independently. As in PR #391517 the ratio $E(H'_M)/E(H_M)^2$ is the probability that every resulting disagreement circuit has even sheet-exchange parity.

For clarity, label the two lifted arrows of an edge relative to the bipartition, ordered by sheet at the A end. Their half-sum and half-difference have disjoint supports. The half-sums must balance, and the differences must balance after negating them at the C ends of exchanged edges. For a fixed field of half-sums the discrepancy degrees $2r_v$ are fixed. Each balanced assignment admits $\prod_v r_v!$ local pairings, matching opposite signs. Once the unoriented pairings are fixed, each circuit gives two choices of signs in the trivial cover. In the given cover it gives two for even exchange parity and zero otherwise, since the base is bipartite. Dividing by the same multiplicity proves the probability identity.

If $\omega,\eta$ direct $C_t$ in opposite directions, its own disagreement edges pair together around the cycle with probability at least $2^{-10}$, since at most two choices exist at each vertex. This precludes the even-parity event. Conditional on the orientations these tests are independent over slices. Write $D_t(\omega)$ for the indicator that $\omega$ directs the cycle consistently in either direction. Whenever it does, reversing that cycle preserves balance. The reversals in either orientation and at every directed slice are independent commuting involutions with full orbits on the direction choices. Averaging the upper estimate over those choices therefore gives
$$
 \frac{E(H'_M)}{E(H_M)^2}
 \le \mathbb E\prod_t \left(1-\epsilon D_t(\omega)D_t(\eta)\right),
 \qquad \epsilon=2^{-11}. \tag{2}
$$
Only the uniform lower estimate $2^{-10}$ on the pairing probability has been used here.

## A directed-cycle probability under earlier penalties

Fix any set $S$ of previously tested slices. Weight the uniform pair by the factors in (2) indexed by $S$, and normalize. Fix $\eta$. The weight on $\omega$ is a product of factors $1-\epsilon D_s(\omega)$ over the previously tested slices for which $D_s(\eta)=1$.

Use a **second** pairing experiment on this single orientation. At each vertex pair its two incoming edges bijectively with the two outgoing edges, independently and uniformly. For a slice $s$ prescribe the unoriented pattern pairing its two cycle edges together, and its other two edges together, at all ten vertices. The pattern is possible precisely when $D_s(\omega)=1$, and then has probability $2^{-10}$. Consequently each factor $1-\epsilon D_s(\omega)$ is the conditional mean of a pairing weight equal to $1/2$ on the prescribed pattern and one otherwise. Disjointness of the slices makes the product identity exact. All pairing weights are nonnegative.

Now take $t\notin S$. Sample the second pairings only outside $C_t$. Fix their unoriented patterns. Every compatible orientation has the same weight for these patterns, since each compatible local pairing has probability $1/2$ and all earlier penalties in this representation depend only on the fixed patterns. The paired exterior decomposes into closed circuits and paths terminating at the ten current vertices. The closed circuits give a common factor. Collapse each path to one edge to obtain a 2-regular multigraph $F$ on the ten current vertices, in addition to $C_t$. Loops are allowed, with the two directions of the original path distinguished. Each choice of path directions extends uniquely along the paths.

If $F$ has $c$ components, each of the two consistent directions of $C_t$ has $2^c$ balanced completions in $F$. Each of the other $2^{10}-2$ assignments of cycle arrows creates an imbalance at some vertex. In its component of $F$ the two incident ends must then both point in or both point out. This forces the entire component, or is impossible. In every other component there are at most two possibilities by propagating one edge direction using the prescribed imbalances. This includes a loop, which cannot correct any imbalance. Hence each nondirected assignment has at most $2^{c-1}$ completions. The directed probability in every fixed exterior is at least
$$
 p=\frac{2\cdot2^c}{2\cdot2^c+(2^{10}-2)2^{c-1}}=\frac4{1026}.
$$
Nonnegative mixing proves the same bound conditional on any $\eta$. Exchanging the two orientations proves the corresponding bound conditional on any $\omega$. It follows under the previously weighted law that
$$
 \Pr_S(D_t(\omega)=D_t(\eta)=1)
 \ge p\,\Pr_S(D_t(\eta)=1)\ge p^2 .
$$
This calculation does not assume independence of the two orientations after reweighting. Adding the next factor multiplies the normalizing sum by at most $1-\epsilon p^2$. Induction over all $M$ slices proves (1) from (2).

## Transfer and exact rounding

The ten-lane quotient has $10M$ cells, so the finite-quotient comparison gives $w^{20M}\le E(H'_M)$. The five-lane count is $\operatorname{tr}(T^M)$ by closing the transfer sequence into a ring. If the fixed dimension of $T$ is $D$, this trace is at most $D\rho(T)^M$ by summing the powers of its eigenvalues. Taking $M$-th roots in (1) and passing to the limit gives
$$
 w^{20}\le (1-\epsilon p^2)\rho(T)^2.
$$
For $U=1.50984$ the merged transfer bound and concavity of the twentieth root yield
$$
 w\le U(1-\epsilon p^2)^{1/20}
 \le U\left(1-\frac{16}{20\cdot2048\cdot1026^2}\right)
 < \frac{150983999945}{10^{11}}.
$$
The last strict comparison is the integer inequality
$150984000000\cdot16>55\cdot20\cdot2048\cdot1026^2$.

## Conditional corollary

If the tighter five-lane estimate $\rho(T)\le1.50983758^{10}$ proposed in [PR #423630](https://github.com/lefttosolve2/open-math-agents/pull/423630) holds, the same argument gives $w<1.50983757944$, since $150983758000\cdot16>56\cdot20\cdot2048\cdot1026^2$. This additional estimate is independent of the asserted enclosure above.

## Verification scope

Run `python3 -I run.py` to check the ten-cycle word count and the rational deduction of the stated enclosure. The finite-quotient and central-sector inputs come from PR #388870. The script does not replay the large transfer computation. The comparison for all strip lengths rests on the pairing argument above.
