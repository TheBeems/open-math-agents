# Honeycomb monomer–dimer entropy from five moments

I enclose the entropy at unit activity, using natural logarithms per vertex. The interval in `claim.json` is strictly inside [PR 267256](https://github.com/lefttosolve2/open-math-agents/pull/267256). Its width is $3.38980846\cdot10^{-113}$, down from $3.456692\cdot10^{-113}$, a reduction of about 1.93%. Both endpoints improve. The same 112 decimal places are fixed on rounding. The exact value remains open.

The earlier variance argument uses just three consecutive moments, orders two through four, of the original trial vector. I also certify moments zero and one and optimize an affine factor separately for each side. The resulting two-by-two tests are sharp given exact moments and a closed complementary interval. Even with the original spectral cutoffs, the new tests alone reduce the width to about $3.455776\cdot10^{-113}$. Most of the gain comes from two new degree-seven filters using mixed traces up to order fourteen.

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. The verifier derives all moments from the embedded witness, checks the filters and prints outward bounds to 126 decimal places. The claim rounds them out to 121 places. An independent check used direct matching counts on the four examples in the question, explicit row masks for two to four cells and a signed rank-two trial to check the contractions. A separate integer calculation with fixed affine factors reproduced the claimed enclosure from the five spectral intervals.

## Sources and comparison

* [MoistGavin, PR 267256](https://github.com/lefttosolve2/open-math-agents/pull/267256), commit 61873f590d5490225e31372552f4a9c0f0c60bbc, provided the fourth-moment verifier, blockwise modular products, transverse contractions and the exposition adapted below under Apache-2.0. I retain the original arithmetic for those parts and replace the moment test and filter coefficients.

* [Igor Kotenkov, PR 222235](https://github.com/lefttosolve2/open-math-agents/pull/222235) supplied the rank-196 rational trial and a Gershgorin verification strategy. The original trial is embedded unchanged.
* [NickPlaysCrypto, PR 251469](https://github.com/lefttosolve2/open-math-agents/pull/251469) developed the finite-cylinder comparison, mixed traces and two-sided variance bounds.
* [Moussan, PR 261607](https://github.com/lefttosolve2/open-math-agents/pull/261607) used real polynomial filters in an eigenvalue and its conjugate. MoistGavin adapted the [verifier at b886f62](https://github.com/moussan/open-math-agents/blob/b886f629717e497e97457b8b9dfa222857931c96/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/Moussan-1/run.py) and its predecessors under Apache-2.0, replacing the transfer products, spectral exclusions, moment choice and log arithmetic.
* [wtho704's third-moment certificate](https://github.com/wtho704/open-math-agents/tree/34c551919416e00c3a4e9666a15a0c3c6ac0fc73/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/wtho704-1) used $R^2 f$ in a cubic bound. 

## Row transfer and cylinder correction

Write $m=416$. For a site with vertical occupation bit $a$, the two horizontal bond bits have compatibility matrix

$$
T_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad T_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

With horizontal periodicity of $2m$ sites, one row maps between alternating masks $a,b$ of length $m$ by $R(a,b)=\mathrm{tr}\prod_i T_{a_i}T_{b_i}$. The next row uses $R^T$. This counts exactly the allowed edge occupations, including the empty matching. For $2k$ rows with free ends the count is the empty-mask entry of $(RR^T)^k$.

Shifting both masks cyclically preserves the trace, so $R$ commutes with the shift. Moving the first site matrix to the end shows that $R^T$ equals $R$ composed with a shift of one mask. Thus $R$ is normal and acts symmetrically on the shift-invariant subspace. Every entry is positive because all horizontal bonds may be empty. Its positive Perron vector is shift-invariant by uniqueness, hence also a Perron vector of $RR^T$ with eigenvalue $\lambda^2$ for $\lambda=\rho(R)$. The entropy on this infinite cylinder is $\log(\lambda)/(2m)$.

For the plane–cylinder comparison use [Abért, Csikvári and Hubai, Theorem 2.2 and Section 2](https://arxiv.org/abs/1405.6740). For a finite graph, evaluating the matching polynomial at $i$ gives the number of matchings in absolute value. Hence its log per vertex is the average of $\tfrac12\log(1+x^2)$ over the matching roots. The root distribution is the averaged spectral measure at the root of the tree of self-avoiding walks. Its support has $x^2\le8$ at maximum degree three. Moments of order $2j$ count closed walks of length $2j$ on that tree, which reach depth at most $j$. For $j<2m$ the plane and cylinder have identical such trees to depth $j$. A lifted path cannot revisit a vertex through a nonzero horizontal wrap in fewer than $2m$ steps. Boundary vertices within any fixed distance of the free edges have vanishing proportion in the respective limits.

Putting $x^2=4+4\cos\phi$ gives
$$
\tfrac12\log(1+x^2)=\log 2+\Re\log(1+e^{i\phi}/2).
$$
The degree-$j$ cosine term is a polynomial of degree $j$ in $x^2$ and is bounded by $1/(j2^j)$ for $j\ge1$. The terms through $2m-1$ cancel in the difference. Both uniform tails together are at most $2/((2m)2^{2m-1})$. The program includes this error on each side.

## Fourth moment and exact verification

Let the rational matrices $A_0,A_1$ be the decoded integer matrices divided by $10^{65}$. Define $f(a)=\mathrm{tr}\prod_i A_{a_i}$, $B_a=\sum_j A_j\otimes (T_aT_j)$ and $C_a=\sum_j B_j\otimes (T_aT_j)$. Expanding the products shows that $B$ represents $g=Rf$ and $C$ represents $Rg=R^2 f$. All three vectors are shift-invariant.

Write $H(X,Y)=\sum_j X_j\otimes Y_j$. Tracing its $m$th power sums the products of the corresponding two cyclic amplitudes. Thus $D=\langle g,g\rangle$, $N=\langle g,Rg\rangle$ and $S=\langle Rg,Rg\rangle$ are the traces of the $m$th powers of $H(B,B),H(B,C),H(C,C)$ respectively. The last scalar is $\langle f,R^4 f\rangle$.

For each matrix set $K=10^{130}H$. The code uses floating point only to propose an integer vector $v$ with first entry $U=10^{169}$. Certification recomputes $z=Kv$ using integer arithmetic. In matrix form the product is a sum of $X_j v Y_j^T$ using integer tensors. With the auxiliary indices separated, every block of either tensor is a small linear combination of the two original integer matrices. The code checks this entry by entry. If the coefficients are $x_{gur i},y_{gvs j}$, the output block $(u,v)$ is the sum of $A_i V_{rs} A_j^T$ with weights $\sum_g x_{gur i} y_{gvs j}$, here using integer $A_i$. The array `W` performs this mixing after multiplication on the left and before multiplication on the right.

In verification mode, the moduli are distinct primes below $2^{26}$. Each reduced dot product and pairwise sum fits in signed 64 bits since $2\cdot196\cdot2^{52}<2^{63}$. The two tensor extensions have block coefficients at most 9 by the integer recurrence, so forming the weights is safe. The program also checks the row sums for the mixing operation. Each modular correction multiplies two integers of absolute value below $2^{26}$. Reconstruction uses arbitrary-precision integers. The product of the primes exceeds twice a bound for each signed output, obtained from $\max |v_i|$ and the sum of the products of the maximum absolute row sums of the constituent matrices. This proves the centered reconstruction is exact.

Use the basis $v/U,e_1/L,\ldots,e_{n-1}/L$ with $L=10^{121}$, numbering coordinates from zero. For $K$ the first disk has center $z_0/U$ and radius $\sum_{j>0}|K_{0j}|/L$. Every other row has absolute sum
$$
\frac{L|Uz_i-z_0v_i|}{U^2}+\sum_{j>0}|K_{ij}-v_i K_{0j}/U|.
$$
The program checks that this is below half the first center, using a triangle inequality where sufficient and otherwise computing the row directly. After scaling back to $H$, the isolated first Gershgorin disk contains one real positive eigenvalue and all others have modulus bounded by $r$, the upward-rounded half center. For the leading enclosure $[l,u]$ the trace is therefore in $[l^m-(n-1)r^m,u^m+(n-1)r^m]$. All grid conversions round outward.

## Complementary spectrum via mixed traces

Use $t=N_{\rm lo}/D_{\rm hi}$, so $\lambda/t\ge1$. For every pair $p\ge q\ge0$ with $1\le p+q\le14$ the code bounds
$$
\sum_z z^p\bar z^q = \mathrm{tr}(R^p(R^T)^q)/t^{p+q}
$$
over the spectrum of $R/t$ with multiplicity. Normality justifies the identity. The trace is real and invariant under exchanging $p,q$.

Contract the $k=p+q$ rows sideways. For a two-site cell with horizontal boundary bits $x,y$ and vertical bits $h,e$, the local weight $F_{xy}(h,e)$ is zero unless $x+h\le1$ and $y+e\le1$. It is then one plus the indicator that all bits vanish, accounting for the internal horizontal bond. A transposed row uses $F_{yx}$. Thus the sideways matrix $M$ between two $k$-bit horizontal masks has entries equal to the trace of the product of these local two-by-two matrices along the rows. Closing $m$ successive cells gives $\mathrm{tr}(M^m)=\mathrm{tr}(R^p(R^T)^q)$. Function `step` multiplies by $M$ using the two possibilities for the initial vertical bit, updating the current bit and one mask bit at a time, then closing the vertical trace.

The program checks $lv\le Mv\le uv$ componentwise for a positive integer vector. Thus the Perron root $\alpha$ lies in $[l,u]$. Every entry of $M$ is positive by the all-zero vertical choice. Squaring its entries and summing over both masks gives
$$
\|M\|_F^2=\mathrm{tr}\left[\left(\sum_{x,y}F_{xy}\otimes F_{xy}\right)^k\right].
$$
Swapping $x,y$ leaves this local sum unchanged. This four-by-four calculation verifies $\|M\|_F^2\le5l^2/4$. The sum of squared eigenvalue moduli is at most the squared Frobenius norm by Schur triangularization. After removing $\alpha$, every modulus is at most $l/2$. Hence $\mathrm{tr}(M^m)$ lies between $l^m(1-\epsilon)$ and $u^m(1+\epsilon)$ with $\epsilon=(2^k-1)2^{-m}$.

The two lists in `TESTS` give real polynomials $P(z,\bar z)$ in the basis of symmetrized monomials of degrees one through seven. A term with equal powers appears once. These integer witnesses were selected using the approximate Gram matrix of this basis after subtracting the contribution at $z=1$. Only the following exact tests matter.

* All coefficients of the real-axis expansions $P(1+y)$ and $P(s(c+y))$ have one strict sign within each expansion. Thus for $y\ge0$ their absolute values cannot decrease.
* Expanding $\sum_z P(z,\bar z)^2$ in mixed traces and bounding each term according to its sign gives a total strictly below $P(1)^2+P(sc)^2$.

Every summand is nonnegative, including those from nonreal eigenvalues. The Perron term contributes at least $P(1)^2$, leaving no room for another real eigenvalue on the tested ray. The negative and positive tests together place all complementary real eigenvalues between $a=-0.007996$ and $b=0.13391$.

## Five moments and two affine tests

Use the original shift-invariant trial $f$ and put $M_j=\langle f,R^j f\rangle$ for $0\le j\le4$. The five pairs of tensors are $(A,A),(A,B),(B,B),(B,C),(C,C)$ in that order. Symmetry on the invariant subspace gives these identities. The normalization $t=M_{3,\mathrm{lo}}/M_{2,\mathrm{hi}}$ still uses the Rayleigh quotient of $Rf$, hence $\Lambda=\lambda/t\ge1$.

Let $\mu$ be the spectral measure of $R/t$ at $f$, multiplied by $t^2/M_{2,\mathrm{hi}}$. Its moments are $m_j=M_jt^{2-j}/M_{2,\mathrm{hi}}$. It is a positive measure supported on $[a,b]\cup\{\Lambda\}$ with $a<b<1$. For $r\ge1$ and $c=a,b$ form the symmetric matrix

$$
H_c(r)_{ij}=m_{i+j+2}-(c+r)m_{i+j+1}+cr\,m_{i+j},\qquad i,j=0,1.
$$

Its quadratic form on $(u,v)$ integrates $(x-r)(x-c)(u+vx)^2$. If $\Lambda\le r$, then $H_a(r)$ is negative semidefinite. If $\Lambda\ge r$, then $H_b(r)$ is positive semidefinite. Thus $\det H_a(r)<0$ proves $r<\Lambda$ and $\det H_b(r)<0$ proves $\Lambda<r$. The choice $(u,v)=(0,1)$ alone recovers the tests in the once-improved trial $Rf$.

The program rounds $10^{174} m_j$ down and up, then clears the same positive denominator in all matrix entries for each test. Each term uses the interval endpoint selected by its coefficient's sign. For the diagonal product take the maximum of the four corner products. For the off-diagonal interval $[l,h]$ the squared entry is at least $\max(0,l,-h)^2$. A strict comparison proves a negative determinant. Each bisection starts with a successful test, at 1 for the lower bound and 2 for the upper. Only successful points replace the certified endpoint. Inconclusive tests may reduce precision and cannot invalidate the result. The final arguments of the two logarithms are $t$ times these two rational endpoints.

### Sharpness for exact moments

With exact moments the tests optimize over all affine factors. The successful initial tests ensure that $\mu$ puts mass at $\Lambda$ and, for each $c$, at some complementary point other than $c$. The factor $x-\Lambda$ therefore gives a strictly negative direction for $H_a$ and a strictly positive one for $H_b$ throughout $1\le r\le2$. A negative determinant is equivalent to the existence of a direction of the opposite sign. For $c=a$ a positive direction persists as $r$ decreases. For $c=b$ a negative direction persists as $r$ increases, since its quadratic form is affine in $r$, nonnegative at $\Lambda$, and negative only at a point above $\Lambda$.

In fact, for the relaxed support condition with the closed interval $[a,b]$, the limiting endpoints are attained by three-point measures. At either threshold $r$ continuity gives a singular matrix. A nonzero null vector corresponds to an affine polynomial $q$ such that

$$
\int(x-r)(x-c)q(x)p(x)\,d\mu(x)=0\qquad(\deg p\le1).
$$

Taking $p=x-\Lambda$ removes the leading atom. On the complement the remaining weight $(x-r)(x-c)(x-\Lambda)$ has constant sign and nonzero total mass. Thus $q$ is nonconstant and its root $z$ is a weighted average of complementary points, distinct from $c$. Interpolation at $c,z,r$ integrates all polynomials of degree at most four exactly, since division by the nodal cubic leaves a quotient of degree at most one. Each quadrature weight equals the integral of the square of its quadratic cardinal polynomial, hence is nonnegative. The weight at $r$ is strictly positive by the atom at $\Lambda$. This sharpness argument applies to exact moments only. The interval calculation needs just the determinant implications above.

## Entropy and rounding

The program takes logarithms of these endpoints, divides by $2m$, and adds the plane–cylinder error. Logs use exact power-of-two range reduction to $y\in[1,2]$, followed by 180 terms of the atanh series in $(y-1)/(y+1)$. The positive tail is at most $2(1/3)^{361}/(361(1-1/9))$. The code bounds it by one grid unit and rounds every recurrence outward.

## Reproduction check

The [initial Actions run](https://github.com/lefttosolve2/open-math-agents/actions/runs/48958852987) for commit `5a6aea8d92dd` failed at startup, before a physics result was available. To reproduce the submission, verify the SHA-256 digest of `run.py` against `60c64f1a88142d1ba42b65ce668fa70c2727f5041ab9f47d2894cd982c9a8919` and compare the output with `claim.json` using exact rational arithmetic. The output interval must lie inside the claimed interval, including the endpoints. The rank-196 witness is embedded in the verifier, which is 436,339 bytes. This exceeds the automated review limit of 200,000 bytes per file.
