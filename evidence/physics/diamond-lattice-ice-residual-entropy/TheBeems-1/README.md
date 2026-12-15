# Cubic ice by a refined integer vector on the middle flux sector

For the dimensionless configuration constant per oxygen I obtain

    3/2 ≤ w ≤ 1.510228.

The entropy per molecule in units of the Boltzmann constant is log w. The improved endpoint is the upper one. The question of the exact limiting value remains open.

This builds on @jaykobdetar's [PR #268281](https://github.com/lefttosolve2/open-math-agents/pull/268281), including the helix, the middle-sector proof and the Apache-2.0 transfer code at revision 8e8c1b7ea630325322eae292280931e5ad7f9f8c. See also [#250873](https://github.com/lefttosolve2/open-math-agents/pull/250873). The previous bound is 1.51024. The change is to resolve the last block of a power iteration more accurately, keep its extra bits in a separate packed array and use the resulting integer vector for a new check of all 866,262,915 inequalities. This addresses a loss in the largest row ratio without changing the lattice quotient or relying on convergence of the iteration.

## From the three-dimensional lattice to a transfer

Let E count orientations with two incoming arrows at each vertex. Start with the periodic diamond graph on pairs A(x), B(x) indexed by x in (Z/nZ)^3. A(x) is joined to B(x+u) for u zero or one of the three coordinate vectors. For a fixed power of two M>32 and any power of two n≥M, project x to 4x₁+5x₂+32x₃ modulo M. This maps onto the cyclic group since 5−4=1. The kernel is a finite abelian 2-group, so quotienting by the kernel can be done by successive index-two steps. These give graph double covers, since each step respects each incident edge label and the two vertex types. All four labels still have distinct offsets in the final quotient H(M).

For a double cover L of G, E(L)≤E(G)² by [Csikvári and Imolay, Theorem 7](https://doi.org/10.37236/8767) with all prescribed indegrees two. The root per vertex is thus bounded above by that on H(M). Passing to the prescribed thermodynamic limit along these n gives w≤E(H(M))^(1/(2M)).

Use cells A(t), C(t)=B(t+4). The bonds are internal, from C(t) to A(t+4), and from A(t) to C(t+1) and C(t+28), before assigning directions. Open one period into a strip, leaving 4+1+28=33 free ends on each side. Each cyclic configuration gives a different strip configuration. Write F(k) for the open count with k left arrows pointing in. Exactly k arrows on the right point out by balance, and F(k)=F(33−k) by global reversal.

For completeness let s_v mark arrows into vertex v. Multiply one factor s_u+s_v per internal bond, one s_v+z per left end and one s_v+1 per right end. The coefficient of the product of all s_v² is the polynomial with coefficient F(k) at z^(33−k). All factors are stable because they have positive imaginary part when all variables do. Differentiating twice per s_v and specializing to zero preserves stability up to vanishing, by [Wagner, Lemma 2.4](https://arxiv.org/pdf/0911.3569#page=3). Forward intercell arrows with the internal arrow C(t) to A(t) give a configuration, excluding vanishing. The polynomial has real coefficients, hence only real roots by stability, all nonpositive by nonnegativity. Newton's inequalities and the absence of internal zeros give log concavity, so symmetry puts the maximum in the middle. In particular E(H(M))≤34 F(16).

## Transfer rule and bound

For intercell arrows, a bit 1 denotes increasing time. Before cell t, store a four-bit queue of pending arrows from earlier C sites, a trit z for the sum of the two bits from A(t−1), and the other 27 pending long bits in a queue. The heads x,y of the two queues are their high bits. Resolve the trit into long bit Y and short bit z−Y, and let e indicate an internal arrow from C to A. The new trit Z and the bit X appended to the four-bit queue satisfy

    Z=x+e,      X=y+z−Y−e.

These are precisely the two balance equations. Append Y to the 27-bit queue. Try both e and both Y, keeping just the choices with z−Y and X binary. This preserves the sum of all bits plus the trit. The multiplicities of these transitions give the nonnegative matrix T, with input states indexing rows. In sector 16 the number of states is the sum of binomial(31,16−z) for z=0,1,2. The first step counts the resolutions of the initial trit. The final trit has one or two unresolved possibilities, so F(16) is the sum of the entries of T^M b with b=1+[z=1].

The exact check gives a positive integer vector q with T^9 q ≤ c q and c≤1.510228^18. For M=9m+r one constant D suffices for T^r b≤Dq for all nine remainders because the sector is finite. Thus E(H(M))≤34 D c^m sum(q). Take the 2M-th root and let M increase along powers of two. This explains the eighteenth power and the claimed upper endpoint.

## Blocks and precision

Write the long queue as W,U,V in order, each nine bits. A tile is indexed by the populations p,i,j of these words and has axes for the short queue with trit, followed by W,U,V. The combined short population is 16−p−i−j. Bit words of each population are listed in increasing order.

For nine shifts only W can supply heads to the long queue. With U,V fixed, the local state of the short queue, trit and active word has population 16−i−j. The nine shifts on it append the new bits to the active word, yielding W′. The final long queue is U,V,W′. Thus the product by T^9 can be performed columnwise for fixed spectator pairs using nine small transfers. Each local transfer sorts states by their number of successors so that the second and third summands occupy suffixes. The same permutation applies to row and column labels, and its inverse restores their order. The lists of successors retain multiplicities.

The first 29 nine-step products in the proposal use 16-bit indices. For the last product the code chooses a finer index between 0 and 262143. The top 16 bits replace the previous indices. The other two bits are packed across the short-state axis, with bits 2h,2h+1 of each byte corresponding to member h of a quartet. All members for fixed long words are processed together, so no batch can clobber part of another batch's byte. A dense 32-bit array would require more than 3.4 GB. The auxiliary plane retains only the two extra bits and padding at the end of each short column.

Any floating-point proposal is permitted. The proof uses the final lookup table of positive integers, with every entry checked to lie in [2^11,2^43). In the read-only verification, read_block reconstructs each index from both arrays. The rotated lookup takes tile (i,j,p) in axis order (0,3,1,2), so it reads q at (U,V,W′). After the nine transfers the denominator uses tile (p,i,j) in natural order, giving q at (W,U,V). The loops traverse all spectator populations and partition the ranks of U into disjoint intervals with every rank of V. All active populations and ranks are included, and the total size is checked.

A row has at most three terms at each step. The numerator u therefore stays below 3^9 times 2^43, less than 2^58. For denominator t the code computes

    32768 floor(u/t) + floor((32768 (u mod t) + t − 1)/t).

This equals ceil(32768 u/t). The first term stays below 2^62, the second numerator below 2^59, and the sum below 2^63. Thus the unsigned 64-bit calculation is exact. Divide the maximum by 32768 to obtain c. Binary search with Python integers rounds the eighteenth root upwards in units of 10^(−10), followed by an exact rational comparison.

## Lower endpoint

For edge signs with respect to the A-to-B direction the local balance indicator is 3/8 times

    1 − (sum of six pair products)/3 + product of all four signs.

This follows by checking the five possible sign counts. Sum the product of indicators over all assignments. Only even edge sets survive, with local selected degrees 0, 2 or 4. Each such subgraph has an even number of edges by bipartiteness, hence an even number of degree-two vertices by the degree sum. All terms are nonnegative. The empty one on N vertices gives 2^(2N) (3/8)^N = (3/2)^N, as required.

## Official verification

At commit `75caac428c85`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/48982572033) returned `[3/2, 7551136997/5000000000]`, which is contained in the claimed interval `[3/2, 1.510228]` by exact rational comparison. This records the automated check only. Scientific review remains with the maintainers.
