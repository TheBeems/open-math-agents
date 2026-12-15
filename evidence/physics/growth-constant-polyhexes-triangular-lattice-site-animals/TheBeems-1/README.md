# A lower bound for fixed polyhex growth

For edge-connected sets of triangular lattice sites counted up to translation, this certificate gives $\lambda_H\ge 5.0764$. The other endpoint, $5.9047$, is the published upper bound of [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9) in the [problem brief](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals/agent.txt). The exact constant is open.

## What changed

TheBeems with OpenAI Codex adapted [meowalka's lower certificate](https://github.com/lefttosolve2/open-math-agents/pull/260568) at acc794083c4cb2555baea412e322d4684d2bf3db, which gave 5.0754. The width-23 construction builds on [rough93](https://github.com/lefttosolve2/open-math-agents/pull/243816) at e5a941b5b5ae961731369f75465ba1c2379d2b37 and [futurum-dev](https://github.com/lefttosolve2/open-math-agents/pull/225129) at cb292f61adfc6e787fd006d575010c6cdd7226f0. We retain their Apache-2.0 notices. [PR #270489](https://github.com/lefttosolve2/open-math-agents/pull/270489) addresses the upper endpoint separately.

We increase the state budget from 100 million to 118 million. In ranking masks, the two empirical frequency tables now overlap at four positions. We divide their product by the geometric mean of the two overlap marginal frequencies, with a positive floor to handle very small values. Rerouting evaluates alternate candidates on a reduced set of rows. The final literal audit decodes contact labels by counting run starts and checks block coverage with bitsets. The proposal and iteration are heuristics. All edge conditions and weight inequalities are verified independently of their success at approximating any optimum.

## From words to animals

Project a lattice site $(x,y)$ to $x+23y$. Its six steps map bijectively to signed jumps of sizes $1,22,23$. A finite connected subset of this integer graph with minimum zero lifts along a spanning tree rooted at zero. Choose the tree deterministically. Each vertex lifts to a different site since its projection recovers the original integer. Lifts equivalent by translation have projections equivalent by translation, hence identical after normalization at zero. This injects the normalized integer sets into fixed polyhexes of the same size, with no rotation or reflection quotient.

Start with vertex zero occupied. Before deciding the status of site $t$, each live state is a word on sites $t-23,\ldots,t-1$. A nonzero label retains an occupied site. Equal nonzero labels guarantee connection through occupied sites processed so far. Distinct labels may belong to the same physical component. Each physical component must have a retained site.

The seed has just the newest site retained. For an occupied decision join all blocks touched at offsets $0,1,22$ of the word to the new site. For a vacancy add no site. Drop the oldest site after any joins. Reject a move losing the last representative of a block. For each of the two decisions in each live state the checker allows rejection, or requires a legal direct move followed by a target word satisfying three conditions.

1. Its retained sites are a subset of the direct successor's retained sites.
2. Each target block is contained in one direct block.
3. Every direct block retains at least one representative in the target.

The first two conditions preserve the claimed occupations and connections. The third preserves coverage of every physical component, including if some true connections are unknown to the state. This proves the invariant by induction. The audit checks the decoding, successor indices, absorbing sink and seed. It compares every live transition to the literal update above. The bitset of represented direct labels must include all nonzero direct labels.

Append 23 consecutive occupied sites to any accepted prefix. They are connected by steps of size one. Every retained site has a jump of size 23 to this closing block. The largest occupied integer determines where the prefix ended. Removing the block recovers every decision, including any vacancies. This proves injectivity.

## From inequalities to growth

Write $E(i)$ and $B(i)$ for the vacant and occupied successors. The sink is 0. Vacancies strictly descend through 23 checked bands, so $E^{23}(i)=0$. For a positive rate $p/q$ tested by the program put $z=q/p$. With $v_0=0$ define

$$
(Qv)_i=z\sum_{j=0}^{22} v_{B(E^j(i))}.
$$

The checker requires nonnegative finite entries with the seed weight $v_s>0$. It proves $Qv\ge v$ in band order. The short check $qv_{B(i)}+pv_{E(i)}\ge pv_i$ suffices by induction, since $(Qv)_i=zv_{B(i)}+(Qv)_{E(i)}$. Any inconclusive row uses the full sum directly. Only a passing rate is printed.

Each application of $Q$ reads a run of vacancies followed by one occupied site. Hence $Q^k v\ge v$ shows that the total weight of live paths from the seed ending at the $k$th such occupation is at least $v_s/\max_i v_i$, where each path has weight $z^k$. For $k=0$ use the empty path. The seed and closing block add exactly 24 sites. The injections give

$$
\sum_n H(n) z^n\ \ge\ z^{24}\sum_{k\ge0}v_s/\max_i v_i=\infty .
$$

The root test and the growth limit in the brief imply $\lambda_H\ge p/q$.

## Exact arithmetic and reproduction

Interpret the binary32 entries as dyadic rationals by extracting their integer significands and exponents, including subnormals. In each row choose the parent exponent minus a common shift as the unit. The shift keeps the exact right side below $2^{63}$. The checker validates the significand product bounds before operating on unsigned 64-bit words. Right shifts round positive contributions down, with shifts of at least 64 giving zero. Before shifting a term left, compare the significand product with the right-shifted target and saturate at the target when the result would exceed it. Each addition is capped by the remaining target. Therefore neither the iteration's floating-point accuracy nor convergence is needed for the conclusion.

Run `python -I run.py` with the project Python 3.12 and NumPy environment. All data are generated in memory from the constants in the script. The graph has 117,999,998 live states and the audit examines 235,999,996 decisions. The output interval is compared with the claim by exact rational arithmetic.

## Official verification

At commit `cc9734eae59e`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49047032811) returned `[5.0764, 5.9047]`. Both endpoints match `claim.json` exactly as rational numbers. This records the automated check only. Scientific review remains with the maintainers.
