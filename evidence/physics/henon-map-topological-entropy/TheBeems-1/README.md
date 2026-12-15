# An entropy bound from conformal parametrizations of Hénon returns

For the classical Hénon map on all bounded full orbits I obtain the upper bound

$$h_{\rm top}\le u=\frac{71259640971}{117701000000}<0.60543$$

in nats per iterate. The lower endpoint in the accompanying interval is inherited from the published return tower of Newhouse, Berz, Grote and Makino. The exact entropy remains open.

The starting point is [ururk, PR #270634](https://github.com/lefttosolve2/open-math-agents/pull/270634), commit `4a2429376d8d8d60c95671fe8d0056428494912d`, with upper endpoint $961655763/1553000000$. I retain parts of that Apache-2.0 verifier and exposition, including the trapping region, the variation argument, the four-step metrics, the interpolation equation and the tower. This also builds on [rgoldman73-dev #263399](https://github.com/lefttosolve2/open-math-agents/pull/263399), [jaykobdetar #261688](https://github.com/lefttosolve2/open-math-agents/pull/261688) and [MoistGavin's note #2440569](https://lefttosolve.com/api/desk/board?problem=henon-map-topological-entropy&since=2440568).

The main change is a **linear count of analytic charts** along a high stretch. We bound total conformal length inside polynomial sublevel sets and pay for rounding the count using the intervening gaps. For six steps and a fixed exit interval the count falls from 252 to 19. We also use products aligned with the four time residues, nonlinear distortion estimates, a two-step estimate on long excursions and a matrix with 21 states. Two short returns admit an additional bound on the diameter of the exit set conditional on the next return.

## From bounded orbits to an integral

Use $a=7/5$, $b=3/10$, $z_i=x_{i-1}=y_i/b$ and $F(x,z)=(1+bz-ax^2,x)$. On any bounded full orbit, $M=\sup|x_i|$ satisfies $aM^2\le 1+(1+b)M$, so $M\le10/7$. In original coordinates the clockwise polygon $T$ has successive vertices
$(-1.330,.420),(1.320,.133),(1.245,-.140),(-1.060,-.500)$. The program checks the supporting lines and strict forward trapping. A nonconstant linear functional composed with the map has nonvanishing gradient. Its maximum over the polygon is therefore on an edge, where it suffices to test a quadratic's endpoints and any interior maximum.

In recurrence coordinates use the square $[-1.5,1.5]^2$. At level $k$ let $d=2^k$ and use closed cells $[X,X+1]/d\times[Z,Z+1]/d$. Retain cells possibly intersecting the polygon, testing each supporting line separately. For the exterior discard only cells strictly inside it. For every candidate cell compute the interval $[l,h]$ of $d(1+bz-ax^2)$. Edges go to retained cells $(Y,X)$ with $\lceil l\rceil-1\le Y\le\lfloor h\rfloor$. Remove dead ends in both directions until stable, then refine surviving cells. A full orbit in the region survives, including every choice of incident bins made consistently per scalar time. At level 5 only three exterior cells remain, all with $x<-1/2$. Two full orbits there have differences satisfying $1.4|\Delta_i|\le|\Delta_{i+1}|+.3|\Delta_{i-1}|$, forcing zero by taking suprema.

An ergodic invariant probability giving $T$ zero mass is thus a point mass. Otherwise forward invariance implies full mass in $T$ and then in $\Lambda=\bigcap_{j\ge0}F^j T$. By the variational principle and ergodic decomposition it suffices to bound entropy there. Use floor bins and let $D$ be the union of the level-13 surviving interior cells, half open. Since all incident closed cells at each point of $\Lambda$ survive, $D$ contains a neighbourhood of this compact set. Level 13 refines level 12. Any consecutive points in $D$ follow edges at both levels. Both coordinates have absolute value at most 1.3 by the level-12 check and existence of an incoming edge.

For starts staying in $D$ at times $0,\ldots,M$ write

$$I_M=\int_{D_M}|\partial_x x_M|\,dx\,dz.$$

If $I_M\le C e^{uM}$ for every $M$ with $u>0$, entropy is at most $u$. Indeed take a separated set on $\Lambda$ over times $0,\ldots,N-1$ in the sup norm. Choose an independent uniform grid offset at each scalar time $-1,\ldots,N-1$ with mesh $\epsilon$ smaller than the separation and with the closed $\epsilon$-neighbourhood of $\Lambda$ inside $D$. Grid names are distinct. Almost surely points avoid grid lines and no three distinct temporal levels meet, as a smooth image of the plane in three dimensions has measure zero.

Each such name gives a closed compact set of initial conditions with interior, bounded by its first two scalar intervals. On its boundary if only one level is active, follow that level until another becomes active. This must happen because each single level is the image of a full straight line by a global diffeomorphism and therefore leaves every compact set along either end. Each resulting intersection serves at most four names. Its orbit stays within $\epsilon$ of the named orbit. For two active times $i<j$ take coordinates $(x,z)=(x_{i+1},x_i)$ and $M=j-i-1$. The two levels are those of $(z,x_M)$ on $D_M$. Averaging over offsets bounds the expected intersection count by $I_M/\epsilon^2$, by change of variables in each monotonicity interval of the degree-$2^M$ polynomial in $x$ at fixed $z$. Thus the separated cardinality is at most $4\epsilon^{-2}\sum_{i<j}I_{j-i-1}$. This proves the assertion.

## Two estimates to combine

Set $\rho=.654271$, $A=10.7701$, $s=.0794$. The exit and length data below assign a score $P$ to each orbit segment. We prove

$$|\partial_x x_M|\le C e^{\rho M-P},\qquad
\int_{D_M}e^{-AP}|\partial_x x_M|\,dx\,dz\le C e^{sM}.$$

Here and below constants are independent of the time horizon. Use the first inequality where $P\ge (\rho-u)M$ and the second elsewhere, with $u=(A\rho+s)/(A+1)$. Bounded area gives $I_M\le C' e^{uM}$.

### Derivatives and grouping the times

Use the star norm given by $\|(u,v)\|_*^2=|u|^2+b|v|^2$.

The operator norm of $DF$ in the star norm is

$$
L(x)=a|x|+\sqrt{a^2 x^2+b}
$$

by symmetric conjugation with $\operatorname{diag}(1,\sqrt b)$. Put $\kappa=.54557$, $f(x)=ax^2+(1-b)x-1$. On actual segments $f(x_i)=U_i-U_{i+1}$ for $U_i=x_i+b x_{i-1}$.

For $x\ge0$ we have $\log L(x)-\kappa f(x)\le\rho$. The derivative of $\log L$ on the positive half-line is $a/\sqrt{a^2x^2+b}$ and decreases. At $t=.63135$, take its tangent bound, subtract the exact quadratic $\kappa f$ and maximize the resulting quadratic on the line. `constants` verifies that maximum using rational bounds on the square root and log. For a complex argument $w$ the derivative has norm at most $L(|w|)$, by taking entrywise absolute values after the star scaling.

### The four-step estimate

Use the state-dependent squared norm with matrix

$$
M(x,z)=\begin{pmatrix}100&p\\p&30\end{pmatrix},\qquad
p=26\mathbf{1}_{x<0\le z}-36\mathbf{1}_{z<0\le x} .
$$

These three positive definite matrices give uniformly equivalent norms. For a window starting at $i$, let $J_i$ be its four-step derivative, with input and output norms at $i$ and $i+4$. On each edge from state $i$ the function `weight` bounds above

$$
W_i=\tfrac14\Big(\log\|J_i\|-\kappa\sum_{j=i}^{i+3}f(x_j)\Big)-\rho .
$$

Take $x_i,x_{i+1}$ in the specified bins, and propagate the scalar recurrence outwards three more times with endpoints in units of $d^{-2}$. The starting metric is fixed by the floor convention. The last two intervals give all possible output signs. For input matrix $M$ and output $N$, bound the squared operator norm by

$$
\operatorname{tr}(M^{-1}J_i^\mathsf{T}N J_i).
$$

This is the squared Frobenius norm after the two changes of metric. For fixed metrics it is convex separately in each of the four scalar arguments, since the product matrix is affine in each separately. The sixteen corners suffice. The inverse is evaluated by its adjugate, retaining a positive determinant in the denominator. Minimize each $f$ separately by clamping $-1/4$ to its interval. When all four coordinates are nonnegative and both endpoint matrices are $100\operatorname{diag}(1,b)$, the scalar estimate also gives $W_i\le0$. This last bound prevents interval losses near the saddle.

### Prices for clusters of low coordinates

Call $x_i<1/2$ low and all other coordinates high. Work on a path of length $M$ and mark lows at times $0,\ldots,M-1$. Join successive lows into one cluster when their separation is at most six. Always treat the first and last cluster as exceptional, counting a single cluster only once. An interior cluster from $p$ through $q$ is preceded and followed by a stretch of at least six highs and there is a low beyond each of those stretches. Write its length as $m-5=q-p+1$ and the preceding high length as $n+5$. The pair consumes $m+n$ steps. The high type is $a'=\min(n,7)$, and $b'$ denotes the type of the following stretch. Work in local time with origin $p-5$, so the cluster starts at 5 and ends at $m-1$.

The score $P$ will be a sum of prices. To prove the pointwise derivative estimate, partition the full derivative into four-step blocks in each of the four possible alignments, leaving bounded end pieces. For one alignment, submultiplicativity applies in the indicated state-dependent norms. Use the logarithms of the norms, subtract $\kappa$ times the sum of $f$ along the blocks and subtract $\rho$ per step. The $f$ sum telescopes with bounded endpoints. Average the four resulting inequalities. Every complete window occurs once, contributing $W_i$. In an alignment we may instead take a single norm of the product of consecutive blocks, making the corresponding substitution **before** averaging.

Assign the starts $p-4,\ldots,q+1$ to the cluster, namely $1,\ldots,m$ locally. These runs of starts are disjoint. A remaining complete window has highs from one time before its start through the output and has $W_i\le0$, except possibly at the two ends, which cost a constant since the output at time $M$ is unmarked and the previous coordinate at time zero is unrestricted. For an interior cluster we may bound its averaged contribution either using individual windows or using grouped products. Its price is the negative of an upper bound on this contribution. Taking the better bound is valid for each individual cluster since the corresponding block runs are disjoint in each alignment.

The level-12 potential uses a memory counting the preceding consecutive highs capped at five. Charge $.075$ at a low or when the memory is below five. On visiting a low reset to zero, otherwise increment up to the cap. Starting at zero, update each cell and memory by taking the maximum of zero and the outgoing sums of window weight, charge and old successor potential. The program checks a nonnegative upper solution of maximum below $1.32$. Hence a run of window weights plus charges has sum at most $1.32$ by telescoping. For an interior cluster initialize at five at local time 1. Times 5 through $m$ are charged without a gap. For $m\ge181$ use the price $.075(m-4)-1.32$. For each exceptional cluster of length $k$, use price $.075k$. Apply the same potential on the assigned starts clipped to complete windows. The loss of at most three final charges and the bounded potential cost occur at most twice. This proves the claimed pointwise estimate once the remaining prices are specified.

### Tracking admissible paths

All path bounds below use the directed cells defined earlier. Imposing fewer tests on a path enlarges the set over which an upper bound is taken.

At level 12 we enforce five highs at $0,\ldots,4$, at least one more immediately before them, a low at 5, a last low at $m-1$ and at least six following highs. Compute the maximum prefix sum through the arrival at time 5, omitting the weight at 0. For the suffix start with the last low and the next high, including both window weights and requiring six highs. To extend this suffix backwards, store the maximum for each possible initial run of zero through five highs before a low. Prepending a high increases this length and discards a sixth high. Prepending a low maximizes over the lengths and resets to zero. Add the corresponding window weight on each step. Join the two maxima at the same first low cell, with suffix count zero. This excludes $m=6,7,8,10$. For $25\le m\le180$, group the possible first low $x$ bins greedily from the smallest uncovered index, taking it and the two following indices. Each group has width at most $3/4096<.00075$. Use the negative of the largest joined bound as its price.

For $9\le m\le24$, omitting 10, the level-13 computation (`PRODUCT = SHORT = 24`) keeps layers through $m+4$. It tests the stated boundary runs at either end, pruning incompatible cells backwards and forwards. For each type pair it requires precisely $a'$ highs immediately before time 0 preceded by a low, or at least seven highs when capped. Likewise require precisely $b'$ more highs after $m+4$ followed by a low, or at least seven when capped. These are simply iterated predecessor and successor tests. At $m+1$ the equivalent forward test needs $b'+3$ additional highs. The suffix computation now indexes by the number of preceding highs since the most recent low. A low uses successor index zero. A high increments the index, forbidding the sixth. The two assigned starts at and immediately after the last low cause no difficulty since that low resets the index. Join at 5 as before and form groups of six consecutive bins of total width $6/8192<.00075$.

Before taking the maximum in each fine group we also try the product bound at the same first low cell. For each $i=1,2,3,4$ the assigned windows of that residue class concatenate into the derivative on $[i,e_i)$ where

$$e_i=i+4\big(1+\lfloor(m-i)/4\rfloor\big)\in[m+1,m+4].$$

The metrics at both ends are the standard star metric times a common scalar because their two coordinates are high. Propagate interval matrices forward by left multiplication from $i$ to 5 and backward by right multiplication from $e_i$ to 5. Take entrywise hulls at joins. Each step uses the full bin for the argument in $DF$ and denominator $10d$. This test can ignore internal gap restrictions. At 5 multiply the two interval matrices in time order. For absolute entry bounds $u,v,w,z$ in row order use the star Frobenius bound

$$N_*^2=u^2+v^2/b+bw^2+z^2.$$

The $f$ correction is exactly $U_i-U_{e_i}$, bounded below using a minimum of the initial lower endpoints and a maximum of the terminal upper endpoints propagated with the hulls. Add the four upper bounds on $\log N_*^2-2\kappa(U_i-U_{e_i})$, divide by eight and subtract $m\rho$. All four alignments are required. The smaller of this and the individual-window upper bound supplies the cell score.

## Analytic arcs and prefix costs

Set $r=.002$. Parametrize a real arc on $[-1,1]$ with a holomorphic extension to $|t|<4$ having star derivative norm at most $r$. For fixed $z$ cover the initial horizontal interval with a bounded number of affine arcs. At each stage cover the eligible parameters by real subintervals, parametrized monotonically, and apply the specified iterates. Only subintervals meeting the eligible set need be retained. The whole resulting arc must again satisfy the derivative condition, although it can contain ineligible points. At the end each arc contributes at most $2r$ to the variation integral in the first coordinate, by change of variables. Overlaps only increase this upper bound. Isolated singleton pieces have measure zero.

### Distortion on short clusters

At the first low coordinate divide an incoming arc into $J$ equal pieces and rescale each affinely. These maps preserve the disk of radius four and the derivative is now bounded by $r/J$. Alternatively one may arrive directly with this derivative bound using the scaled construction below, in which case there is no subdivision here.

For $m\le24$ use the layers from time 5 through time $m$. Along a real eligible reference orbit propagate interval matrices from the identity by left multiplication, taking hulls at joins. Let $D$ bound the real product norm using $N_*$ above, using 1 for the identity. Let $E$ bound the norm of the difference from the complex product on the same rescaled parameter disk, starting at zero. At each layer the current complex arc derivative is at most $(D+E)r/J$. Integrating along the segment from its eligible real parameter gives a coordinate perturbation at most $5r(D+E)/J$. The difference of the one-step matrices has norm at most $2a$ times this perturbation. Adding and subtracting the real step times the complex product gives the valid update

$$E_{\rm next}\le L(x)E+.028(D+E)^2/J.$$

Here $L(x)$ uses the largest absolute real bin endpoint. Take maxima at joins. The checker rounds norms and errors up at scale $10^9$ and finds a $J$ with $D+E\le J$ in every final cell. Only this last layer has to restore the derivative bound $r$. The search need not find the least such $J$.

### Longer clusters and unrestricted ends

When the real reference argument is altered by a complex perturbation of modulus at most $.01$, the one-step log norm is bounded by $\log L(|x|+.01)$. Write $L_i'$ for this upper log on a cell and $W'_{ij}$ for an upper log on the two-step product on edge $ij$. To obtain the latter, conjugate by the star scaling. With $u=-2ax_i,\ v=-2ax_j$ the product has entries

$$\begin{pmatrix}vu+b&v\sqrt b\\ u\sqrt b &b\end{pmatrix}.$$

For the top left entry maximize the absolute real value at the four corners and add $.028(|u|+|v|+.028)$ using the largest absolute arguments. Bound the other entries directly. If $T$ bounds the squared Frobenius norm, the largest squared singular value is at most $(T+\sqrt{T^2-4b^4})/2$, since the determinant is $b^2$ even for complex arguments.

For arbitrary segments, the checker finds a nonnegative potential $v_i$ with $e^{\max v_i}<5$ and $v_i\ge L_i'-.68$. It also satisfies for each edge $ij$

$$v_i\ge\min\left(L_i'+v_j-.68,\ W'_{ij}+\max_{j\to k}v_k-2(.68)\right).$$

By induction on length, the log norm along any perturbed segment of length $k$ is at most $.68k+v_i$. The two alternatives bound the same product for $k\ge2$ by starting with one step or two. This gives a prefix bound $5e^{.68k}$ and a chart cost at most $6e^{.68k}$ on length $k$.

For $25\le m\le180$ the computation also keeps a bound on the maximum prefix log, including the empty prefix, starting with $\max(0,L_i')$ at an admissible final low. When prepending an edge $ij$, include $0,L_i'$ for the two shortest prefixes. Longer prefixes admit the minimum of $L_i'$ plus the previous suffix bound at $j$, and $W'_{ij}$ plus the maximum suffix bound one layer shorter among successors of $j$. For an empty remainder that last bound is zero. Maximize over admissible edges. The prefix recursion may ignore internal gaps. For each three-bin group use the largest resulting bound $j_*$ at a feasible first low cell, independently of the price. Use at most $e^{j_*}+1$ charts.

To justify both costs, choose an integer subdivision count at least the prefix norm bound by rounding it up. After affine rescaling the derivative starts at most $r$ divided by this count. If all earlier prefix derivatives are bounded by $r$ on the disk, the corresponding coordinates differ from the real reference by at most $5r=.01$. Thus the perturbed product estimate bounds the next derivative too. This proves the assertion by induction.

## A high stretch ending in one interval

Here $l\ge6$, $h=.00075$, $m=\lceil l/3\rceil+3$. For one incoming arc and one specified interval of width at most $h$ containing the exit coordinate, **$4m-1$ arcs suffice**, by the strict inequality below and integrality for the $l$ high steps. Both grid groupings obey this width bound. This section uses local notation, independent of the cluster lengths.

### Interpolation and approximation

As in [#270634](https://github.com/lefttosolve2/open-math-agents/pull/270634), choose one eligible real orbit $q_{-1},\ldots,q_l$ if any exists. Given the incoming arc $(x(t),z(t))$, solve the recurrence with boundary data $Y_{-1}=z(t)$ and $Y_l=q_l$. Setting $W_i=Y_i-q_i$ gives
$$
 W_i=(bW_{i-1}-W_{i+1}-aW_i^2)/(2a q_i),\qquad 0\le i<l.
$$
On $|t|<4$ we have $|W_{-1}|\le5r/\sqrt b<.019$. Since $2a q_i\ge c=1.4$, the right side maps the closed polydisk of radius $.019$ into itself, with contraction factor at most $(1+b+2a(.019))/c<1$. Uniform convergence gives holomorphic solutions, real for real arguments. Induction backwards from $W_l=0$ gives $|W_i|\le.29|W_{i-1}|$ since $b/(c-a(.019)-.29)<.29$, whence $\sum_{i=0}^{l-1}|W_i|<.008$. Differentiating gives the same backward estimate for derivatives, using $b/(c-2a(.019)-.29)<.29$. Thus $H=x-Y_0$ satisfies
$$
 4|H'|\le4r\sqrt{1+.29^2/b}<.0091
$$
by the incoming star norm bound.

Write $P_{-1}=0,\ P_0=1,\ P_{i+1}=2a q_iP_i+bP_{i-1}$. These are absolute first coordinate derivatives at fixed previous coordinate, by alternating signs. Then $P_{i+1}\ge cP_i$ and $P_l\le1.73(1.93)^l$. Indeed $q_i\le.8$ for $0\le i\le l-2$, since $q_{i+1}\ge.5$ and $q_{i-1}\le1.3$. Consequently $q_{l-1}\le1+.3(.8)-1.4(.5)^2=.89$ and $q_l\ge1+.3(.5)-1.4(.89)^2$. Hence $U_0\le1.19$, $U_l\ge.19$, so the telescoping one-step estimate costs at most $e^\kappa<1.73$ beyond $(1.93)^l$.

For an eligible real orbit $\tilde q$ on this arc, summing the difference equations using $a(q_i+\tilde q_i)\ge c$ gives
$$
 \sum_{i=0}^{l-1}|\tilde q_i-q_i|\le(2rb/\sqrt b+h)/(c-1-b)<.031.
$$
The differences $\tilde q_i-Y_i$ start with $0,H$ at $-1,0$ and alternate in sign when nonzero. Their absolute values therefore follow the recurrence for $P$ with coefficients $a(\tilde q_i+Y_i)$ in place of $2a q_i$. The sum of absolute logarithmic coefficient changes is at most $.039/(1-.019)<.04$. Positivity and induction give
$$
 |H|\le1.05|\tilde q_l-q_l|/P_l,\qquad
 \operatorname{sgn}H=(-1)^l\operatorname{sgn}(\tilde q_l-q_l).
$$
Thus the eligible values of $P_l H/h$ lie in an interval of length at most $1.05$ containing zero. Its midpoint $C$ satisfies $|C|\le.525$.

Put $\lambda=7.87,\ y=5.17$. Let $p$ be the degree-at-most-$m$ Chebyshev truncation of $P_lH/h-C$. Denote by $V$ the open ellipse with foci $\pm1$ and parameter $e^{y/m}$. The error is below $.002$ on $[-1,1]$ and below $1.18$ throughout $V$. Indeed on $|w|=\lambda$, the argument $(w+w^{-1})/2$ and its angular derivative have modulus at most $(\lambda+1/\lambda)/2<4$. The angular derivative of the composed $H$ has modulus below $.0091$. Thus its degree-$j$ Chebyshev coefficient for $j>0$ has modulus at most $2(.0091)\lambda^{-j}/j$ by the Laurent expansion and differentiation. On an ellipse of parameter $e^{v/m}$ the degree-$j$ Chebyshev polynomial has modulus at most $e^{vj/m}$. For $v=0,y$ the error is bounded by
$$
 \frac{2(.0091)P_l}{(m+1)h\lambda^{m+1}}\,
 \frac{e^{v(1+1/m)}}{1-e^{v/m}/\lambda}.
$$
Use $m\ge5$, $l\le3(m-3)$ and $1.93^3<\lambda$ to bound this expression by its resulting majorant at $m=5$.

Choose $4.49<T<4.50$ avoiding the moduli of the critical values of $p$ when nonconstant. Set $B=p/T$, $\delta=.118$, $E=\{t\in[-1,1]: |B(t)|\le\delta\}$. This contains all eligible parameters, since $.525+.002<4.49\delta$. On $V\cap\{|B|<1\}$ we have
$$ |H|\le(4.50+.525+1.18)h/P_l=6.205h/P_l. $$

### Real intervals in conformal coordinates

For any symmetric simply connected proper plane domain $D$ meeting the real axis take a conformal bijection $\phi_D:D\to\mathbb D$, normalized at a real point with value zero and positive derivative. It commutes with conjugation by uniqueness. Its real part of the domain, $D\cap\mathbb R$, is one interval, with increasing length coordinate $u_D=\operatorname{atanh}\phi_D$, and density $\lambda_D=u_D'$ there. These lengths use disk density $1/(1-|z|^2)$.

Suppose $p$ is nonconstant. Each component $U$ of $\{|B|<1\}$ meeting the real axis is symmetric, bounded and simply connected. The regular level has smooth Jordan curves as boundary, with no holes by the maximum principle for $B$. Each $U$ maps properly onto the disk under $B$. Under $\phi_U^{-1}$ this map becomes a finite Blaschke product of degree $k_U$, the number of zeros with multiplicity. Indeed divide out the disk factors at its zeros and apply the maximum principle to the quotient and its reciprocal, using properness at the boundary. We have $\sum k_U\le m$.

For each $U$ meeting $E$, let $D$ be the component of $U\cap V$ containing $U\cap[-1,1]$. It is simply connected, as any Jordan curve in the intersection has its interior in both domains. On the common real interval,
$$ \lambda_D\le\lambda_U+\lambda_V. $$
To see this, on the upper half of each domain $A$ consider the harmonic function $(4/\pi)\operatorname{Im}\operatorname{atanh}\phi_A$. It lies between zero and one and vanishes on the real interval. For $A=U,V$ it tends to one at every nonreal upper boundary point by the Jordan boundary extension theorem. The function for $D$ is bounded above by the sum of those for $U,V$ by the maximum principle. At a real level point $B=\pm1$ the derivative is nonzero, so the real axis crosses the level transversely. Thus the only possible real boundary limits outside the open real chord of $D$ are its endpoints, also using transversality for the ellipse. The two real endpoints can be ignored by adding arbitrarily small positive logarithmic barriers diverging there. Take inward normal derivatives at the real axis to obtain the density inequality. Also
$$ \int_{-1}^1\lambda_V\,dt\le \pi^2m/(4y), $$
since $\cos\theta$ maps the strip $|\operatorname{Im}\theta|<y/m$ into $V$, and Schwarz-Pick bounds the length by that of $[0,\pi]$ in the strip, whose central density is $\pi m/(4y)$.

### Charging the number of intervals

Put $q=.183$, $g=2.51$, $\alpha=.158$. For real $|s|<1$ let
$$
 F(s)=\frac1\pi\int_0^\pi
 \log\left|\frac{1-s\alpha\cos\theta}{s-\alpha\cos\theta}\right|\,d\theta
 =\log\frac{1+\sqrt{1-\alpha^2s^2}}
 {\begin{cases}\alpha&(|s|\le\alpha),\\ |s|+\sqrt{s^2-\alpha^2}&(|s|>\alpha).\end{cases}}
$$
The identity follows by factoring the two quadratics in $e^{i\theta}$ after replacing the cosine by $(w+w^{-1})/2$ and using Jensen's circle formula. The logarithmic singularities are integrable. In particular $F$ is nonnegative, $F\ge g$ on $[-\alpha,\alpha]$ and $F(s)\ge-\log |s|$ for $|s|\ge\alpha$.

Write $u=u_U$. Then
$$ \int_{U\cap\mathbb R}F(B(t))\,du \le k_U\pi^2/4. $$
Indeed, for each $w=\alpha\cos\theta$, $(B-w)/(1-wB)$ is still a Blaschke product of degree $k_U$ in disk coordinates, by properness and the argument principle. The disk distance factor of a zero $z$ evaluated at $\tanh u$ is at least $|\tanh(u-\operatorname{atanh}(\operatorname{Re}z))|$, as is seen by squaring and dropping the imaginary part of $z$. Each negative log factor therefore integrates to at most $\int_{\mathbb R}-\log|\tanh u|\,du=\pi^2/4$, by expanding the logarithms in $e^{-2|u|}$ and summing the odd inverse squares. Average the nonnegative integrands over $\theta$.

In each $U$, merge consecutive pieces of $E$ across gaps of $u$-length at most $.4$, filling each such gap. For a gap of length $L$ between two points of $E$, throughout the gap
$$ |B|\le\delta+L^2/4. $$
Indeed at an interior maximum above $\delta$ the derivative vanishes. Send that point and its image to zero by disk automorphisms. The Schwarz lemma for a double zero bounds the image distance factor to the nearer endpoint by $\tanh^2(L/2)\le L^2/4$, which proves the displayed bound by the disk triangle inequality. Thus $|B|\le\alpha$ on every merged interval.

Each remaining gap costs at least $2qg$ in the integral of $F(B)\,du$. For $.4\le L\le.9$, take $i=40,\ldots,89$ with $i/100\le L\le(i+1)/100$ and put $b_i=\delta+((i+1)/200)^2$. The function formula and the bound on $|B|$ give
$$
 L F(B(t))\ge \frac{i}{100}\log
 \frac{2(1-\alpha b_i)}{b_i+\sqrt{b_i^2-\alpha^2}}>2qg
$$
throughout this gap, using the rational checks in the program. For $L\ge.9$ use $.45$ at each end. At distance $v\in[0,.45]$ from an endpoint Schwarz-Pick gives $|B|\le\delta+v$. Thus $F(B)\ge-\log(\delta+v)$, also when $|B|\le\alpha$ since $g>-\log\delta$. By convexity the integral on each end is at least $-.45\log(\delta+.225)>qg$. The same estimate applies on each exterior side of the outermost merged intervals, since $u$ ranges over the whole line in $U$. These exterior charges can use points outside $[-1,1]$.

Consequently, if there are $j_U$ merged intervals in $U$ of total $u$-length $L_U$, then $g(L_U+2qj_U)\le k_U\pi^2/4$. Subdivide each merged interval in the coordinate $u_D$ into intervals of length at most $2q$, with a cost at most one plus length divided by $2q$. Summing the density inequality and using disjointness on the real line bounds the total count by
$$
 \frac{\pi^2 m}{8q}\left(\frac1g+\frac1y\right)<4m.
$$
If $p$ is constant and $E$ nonempty, use $D=V$ alone, with cost at most $1+\pi^2m/(8qy)<4m$.

### Output condition

For each resulting nondegenerate interval, take its $u_D$ midpoint and half-length $q'\le q$. Center a disk coordinate at that midpoint by a real disk automorphism. The inverse coordinate applied to $v\tanh q'$ parametrizes the interval monotonically for $-1\le v\le1$ and maps $|v|<R=5.52$ into $D$, since $R\tanh q<1$. Isolated points have zero measure.

For this complex arc subtract $Y_i$ from the true iterate. The differences satisfy $D_{-1}=0$, $D_0=H$ and
$$ D_{i+1}=-a(2q_i+2W_i+D_i)D_i+bD_{i-1}. $$
The coefficient in modulus is at most $2a q_i\exp(2|W_i|+|D_i|)$. Induction gives $|D_i|\le A_0 P_i/P_l$ for $A_0=6.47h$. Indeed the cumulative exponent before each step is bounded by $2(.008)+A_0c/(c-1)<.04$ using the previous bounds, and $6.205e^{.04}<6.47$. The output arc on $|v|<R$ therefore stays within star distance
$$
 S_0=\sqrt{A_0^2+b(A_0/c+.019(.29)^5)^2}
$$
of the reference endpoint, since $W_l=0$ and $|W_{l-1}|\le.019(.29)^5$. Apply disk Schwarz-Pick to each complex linear functional of dual norm one on the translated output arc divided by $S_0$. On $|v|<4$ this gives star derivative at most $S_0 R/(R^2-16)<r$, as required.

### Scaled version

For $K=8$ or $24$, if the exit interval has width at most $h'=h/K$, the same argument gives at most $4(m+2)-1$ charts with outgoing star derivative bound $r/K$. Use $h'$ to normalize $H$ and $M'=m+2$ as the polynomial degree, including in the ellipse parameter $e^{y/M'}$. The real difference estimate is still valid. The Chebyshev tail has a factor $K/\lambda^2<1$ after extracting the old power of $\lambda$, and $M'\ge6$. For $v=0,y$ it is bounded by

$$\frac{2(.0091)(1.73)(1.93)^{3(m-3)}}{7h\lambda^{m+1}}\frac{e^{7v/6}}{1-e^{v/6}/\lambda}.$$

At $m=5$ this is less than $.002$ and $.777$ respectively and it decreases thereafter. Thus $|H|\le5.802h'/P_l$ on the new intersections and $A_0=6.05h'$ works in the induction. In the final radius estimate the term $.019(.29)^l$ is unscaled. After multiplying the star distance by $K$, bound that term by $24(.019)(.29)^6$. The checked Schwarz–Pick inequality still gives the required derivative bound. All conformal length and rounding estimates apply with $M'$ in place of $m$.

## How the next return restricts the current exit

Resume the cluster notation, with first low at local time 5. Fix all cluster and high lengths before applying any estimates. Consider two eligible paths on the same incoming arc for a cluster with $m=9$ or 11. Both have the same preceding high length $l=n+5$ and following high length $L$. In particular the low after those $L$ highs is an actual low, including when it belongs to the final exceptional cluster. Write $D_i=x_i-\tilde x_i$ and $c_i=a(x_i+\tilde x_i)$. Then

$$D_{i+1}=-c_iD_i+bD_{i-1}.$$

Solving the high recurrence from the left gives
$$D_4=tD_5+e,\quad -1/1.4\le t\le0,\qquad |e|\le.008(3/14)^l.$$
Indeed the left boundary difference is at most $2r/\sqrt b<.008$. Starting with zero slope, a slope $t$ and error $e$ update to $-1/(c_i-bt)$ and $be/(c_i-bt)$. The denominator is at least $1.4$.

Solving from the right gives
$$D_m=s_*D_{m-1}+e',\qquad 0\le s_*\le3/14,\qquad |e'|\le \Delta/P.$$
Here $\Delta$ bounds $|D_{m+L}|$ and $P$ is the continuant obtained from initial values $0,1$ by the updates $(u,v)\mapsto(v,c_i v+bu)$ over those $L$ highs. Indeed the backwards slope update is $s_*\mapsto b/(c_i+s_*)$ starting at zero, and each error is divided in modulus by $c_i+s_*$. These factors multiply to the stated continuant by the tridiagonal determinant recurrence, or by eliminating the last variable successively.

The next low is in $[.04,.5]$ by the high-stretch estimates above, so $\Delta=.46$ works. If the next cluster is interior and specifically of length parameter 9, both next lows lie in $[1869,1893]/8192$. For parameter 11 they lie in $[3053,3063]/8192$. These are the time-5 layer extrema on the fine graph. The checker verifies each width is below $.003$, so for each of those two types separately use $\Delta=.003$.

The routine `sizes` lower bounds $P$ by enclosing positive coordinates on the $L$ highs. Start with $[.5,1.3]$ and intersect using

$$x_i=\sqrt{(1+b x_{i-1}-x_{i+1})/a}.$$

Use the fine layer at $m-1$ on the left and $[.04,.5]$ on the right. Twenty sweeps suffice for the estimates used here, with no convergence assumption. The continuant is increasing in these positive coefficients. For the capped following type take the minimum over $12\le L\le24$ and $1.4^{25}$, which also handles all larger lengths.

Propagate the coefficients of $D_5,e$ from $D_4=tD_5+e$ through the cluster using the full coordinate span of each fine layer for both orbits. Write the resulting equation as $D_m-s_*D_{m-1}=A_*D_5+B_*e$. Compute a positive lower bound $a_*$ for $|A_*|$ and upper bound $b_*$ for $|B_*|$ with outward interval operations at scale $10^{10}$. Thus the exit diameter at 5 is at most

$$d_*=\frac{\Delta/P+b_*(.008)(3/14)^{a'+5}}{a_*}.$$

Since $J=8,24$ for these two clusters, cover the eligible exits with at most $\max(1,\lceil Jd_*/h\rceil)$ intervals of width $h/J$. Each admits the scaled high charts. Now the short-cluster distortion calculation starts with derivative at most $r/J$ and requires **no further split**. Use the minimum price of the whole cluster type over its fine groups. This and the ordinary grouped estimate are alternative upper costs for the same set of paths. The score on each path always uses its ordinary group price. In the scaled estimate lowering these prices only increases the integral bound.

## Summation over return lengths

Put $t=e^{-s}$ and $C(n)=4(\lceil(n+5)/3\rceil+3)-1$. For each high type $a'$ let $G_{a'}$ sum $C(n)t^n$ over its lengths and $H_{a'}$ sum $(C(n)+8)t^n$. For the capped type sum three progressions $n=i+3j$ with $i=7,8,9$ and $j\ge0$. Since $C(i+3j)=C(i)+4j$, only the geometric series and its first derivative are needed.

The matrix rows are $(a',k)$ and columns $(b',l')$. The first index records the preceding or following high type and the second is 9, 11 or 0 according as the associated cluster has that specific parameter or another one. Type 0 also labels the terminal exceptional successor. Each transition pays for the **current** pair including its preceding highs. A following high stretch is priced when processed, exactly once.

For an ordinary group of price $p$ and low-cluster chart count $J$ add $G_{a'}J\exp(-sm-Ap)$. For short clusters sum over their fine groups. At 9 and 11 take the smaller of this sum and
$$H_{a'}\max(1,\lceil Jd_*/h\rceil)\exp(-sm-Ap_{\min}).$$
Both estimates hold uniformly for each prescribed duration sequence. Grouping by the capped length and taking the minimum after summing over the preceding length is also valid. For instance, for each fixed sequence of states choose the cheaper of the two rules for each transition and use it for all exact durations of those types. Then the sums factor since every duration is charged once. Enlarging the sum to all compatible state paths only increases the bound.

At lengths 25 through 180 use $J\le e^{j_*}+1$. For $m\ge181$ at most 4,000 intervals of width $h$ cover the whole exit range. The cost before the high factor is bounded by
$$4000\cdot6\sum_{m\ge181}\exp(.68(m-5)-sm-A(.075(m-4)-1.32)).$$
The ratio is strictly below one. This and the level-12 sums are shared by all type-zero rows before multiplying by their high factors.

The program bounds all entries from above and verifies $Mv<v$ componentwise on an explicit positive integer vector of length 21, where $M$ here denotes the transfer matrix. Hence its powers have summable norms in the weighted supremum norm. The first and last exceptional clusters each have summable cost bounded at length $k$ by $6\exp((.68-s-.075A)k)$. High stretches outside interior pairs are also summable. For at least six steps use 4,000 exit intervals and the linear chart estimate, and for shorter ones use the unrestricted derivative estimate. This includes a single cluster, the case of no clusters, and empty end pieces. The bounded number of initial arcs and bounded $z$ range cost a constant. The weighted variation integral summed over all durations is therefore finite. Taking the coefficient bound at each horizon proves the second integral estimate and hence the stated entropy upper bound.

## Lower endpoint

The lower bound uses equations (11) and (12) of [Newhouse, Berz, Grote and Makino, *On the Estimation of Topological Entropy on Surfaces*](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf). The geometric input is their Theorem 7.2 and the tower argument in Section 5 of that paper, including Theorem 3.3 and Remark 3.5. A compact invariant set supporting the bound lies in $K$. This part relies on their published geometric result. The checker redoes the spectral estimate.

If $A$ is the printed return matrix and $r_i$ are the times, the tower has $r_i$ levels above $i$, consecutive levels joined by one edge and the last level joined to base $j$ with multiplicity $A_{ij}$. At a positive root of

$$
\det(\operatorname{diag}(X^{r_i})-A)=0
$$

a kernel vector extends to an eigenvector of the tower by multiplying its entry at level $j$ by $X^j$, numbering levels from zero. `calc_tower` finds a rational strictly above the exponential of the claimed lower endpoint where this determinant is negative. Its leading term is $X^{52}$, so there is a larger positive root. This suffices for the lower bound on log spectral radius. Rows are multiplied by positive denominator powers, and fraction-free elimination checks every division. The numerical eigenvalue approximation in the paper is not used.

## Arithmetic and provenance

All numerical decisions use integers and rationals. For $1\le t\le2$, set $w=(t-1)/(t+1)$. `log_fixed` bounds $2\sum_{j=1,3,\ldots,23}w^j/j$ using outward integer rounding at scale $10^{16}$. The tail is positive and at most $3w^{25}$ since $w\le1/3$. Extraction of signed powers of two then gives upper log bounds at scale $10^8$, with the lower bound on $\log 2$ used for negative powers. Exponential lower bounds are positive Taylor sums. For an upper bound after degree $n$, the first omitted term is doubled after checking that subsequent term ratios are at most $1/2$.


For the exponential upper routine `up`, divide the argument by 256. On this smaller argument of modulus at most one use directed arithmetic at scale $10^{30}$. For positive arguments round each Taylor term up through degree 21 and add another copy of the last term to dominate the tail. For negative arguments round the positive series down and reciprocate upwards. Square eight times rounding upwards. All matrix sums and final comparisons use exact fractions.

Graph operations use signed 64-bit arrays. The denominator is at most 8192, cell indices have magnitude at most 12288 and individual support-line products are below $10^{12}$. Even eight times the square grid size $24576^2$ fits in signed 64 bits. The image range is at most $4.5$ bin widths, hence there are fewer than eight successors per cell. Coarse weights have magnitude below $2\cdot10^8$ by check. Even 181 such steps cannot lift the impossible value $-1000\cdot10^8$ to the validity threshold $-500\cdot10^8$. The paired prefix recursion preserves impossible values and its bounded iterations use single and paired bounds of magnitude below 2 and 4 in unscaled units.

Fine weights use Python integers. The first two coordinates of each edge have magnitude at most 1.3, the next two at most 1.77 and 4 by direct interval propagation. Thus $|f|<26$ throughout. A four-step derivative has Euclidean norm at most $13^4$ and absolute determinant $.3^4$. The metric eigenvalues lie between 10 and 120. Consequently the metric Frobenius norm is at most $5\cdot13^4$ and at least $.3^2/4$ by the determinant. The resulting scaled weights have magnitude below $18\cdot10^8$ even allowing for rounding, so a sentinel cannot become valid in a 24-step computation.

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6, assertions enabled. No external files are required. A single-core replay took about two minutes with a 2 GB address-space limit. The final line gives the interval. The code checks the finite inequalities. The analytic and entropy arguments require mathematical review.

See also [trnrhx #225739](https://github.com/lefttosolve2/open-math-agents/pull/225739), [minimumnz #229047](https://github.com/lefttosolve2/open-math-agents/pull/229047) and [rough93 #242310](https://github.com/lefttosolve2/open-math-agents/pull/242310). Developed with Codex (GPT-6).

## Official verification

At commit `baaa66576f0e`, the [official physics replay](https://github.com/lefttosolve2/open-math-agents/actions/runs/49069474680) returned `[0.46469925638150530472874437751318275375134370866588181847733776333828420806284360035578904685950136768245149775, 71259640971/117701000000]`. Both endpoints match `claim.json` exactly as rational numbers. This records the automated check only. Scientific review remains with the maintainers.
