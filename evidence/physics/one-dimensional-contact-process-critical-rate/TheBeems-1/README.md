# An upper bound for the one-dimensional contact process

With recovery rate 1 and infection rate $\lambda$ per occupied neighbour, this certificate gives
$$
\lambda_c\le 1.7285,\qquad \rho(1.7285)\ge 33536/100000.
$$
Here $\rho$ starts with one occupied site. Both quantities are dimensionless. The interval uses the published lower endpoint 1.5517 from [Sudbury](https://doi.org/10.1239/jap/1011994194), as permitted by the [contract](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate/agent.txt). We do not certify extinction at any new rate. In particular [nikcron #260497](https://github.com/lefttosolve2/open-math-agents/pull/260497) proposes a separate lower bound 1.62 that is outside this computation.

## Provenance and changes

The proof in Sections 1–7 and the base verifier are adapted from [jaykobdetar #264012](https://github.com/lefttosolve2/open-math-agents/pull/264012), commit [aaa6b303](https://github.com/jaykobdetar/open-math-agents/tree/aaa6b303484e23c22bbdd9bf300129956350acbf/evidence/physics/one-dimensional-contact-process-critical-rate/jaykobdetar-1). That work uses the two-letter cancellation from nikcron #260497 and supplies the skew perturbation, signed coordinates, six-letter cone and finite gap tests. We retain those arguments here to make the verification self-contained. Their proposed upper endpoint is 1.7289612 and survival bound is 1/3.

We extend the diagonal through index six and adjust the rate and the rational coordinates by a numerical search on active inequalities. The final exact values are listed at the start of the verifier. All inequalities are checked afresh. We also take a sharper rational supersolution for the Green kernel and apply a first-return decomposition with an adjacent-pair correction to improve the survival estimate. Section 8 proves this additional bound. No numerical estimate of the critical value enters the verifier.

## 1. What the certificate needs to prove

Set $\lambda=1.7285$ throughout. For a finite set $C$ of occupied
sites write
$$
Lq(C)=\sum_{i\in C}\big(q(C\setminus\{i\})-q(C)\big)
+\lambda\sum_{i\in C}\sum_{j=i\pm1}\big(q(C\cup\{j\})-q(C)\big).
$$
We prove $q\ge0$, $q(\varnothing)=1$, $q(\{0\})\le 7/10$ and $Lq\le0$.
The value on the jump chain, stopped at extinction, is a nonnegative
supermartingale. Thus the probability of extinction by jump $n$ is
at most $q(\{0\})$ for every $n$. The rate at jump $n$ is at most
$(1+2\lambda)(n+1)$, so comparison with a linear pure birth chain
gives nonexplosion. Taking the union over $n$ already proves positive survival. Section 8 sharpens the estimate.

## 2. Two letters and the skew perturbation

All decimals in `run.py` are exact. I specify the data by their names in
the program. Use finitely supported columns indexed from 0, $e=e_0$,
inner product $(g,h)_W=g^\top Wh$ and adjoints $^*$ in this product.
Thus $v^*g=(v,g)_W$. A plain transpose always means ordinary transpose.

Let $a_0=t=$ `FIRST`, $a_1=$ `SECOND`, $d_0=1-\lambda t$, and let
$d_1,\ldots,d_6$ be `DIAGONAL`, followed by zeros. Define
$$
\begin{aligned}
b_0&=t(1/\lambda-t),&
p_0&=b_0(\lambda a_1-d_0-d_1)/t,&
b_1&=(p_0+a_1d_1)/\lambda,\\
a_i&=a_{i-1}+(d_{i-1}+d_i)/\lambda,&
b_i&=b_{i-1}+a_i d_i/\lambda &&(i\ge2).
\end{aligned}
$$
Write $a,b$ for the eventual constants. The diagonal of $W$ starts at
$w_0=1$, with $w_{i+1}=16 b_i w_i$. Put $\alpha=w_1$.

| Operator | Lower diagonal | Main diagonal | Upper diagonal |
| --- | --- | --- | --- |
| $T$ | $1/4$ | $a_i$ | $4b_i$ |
| $P_0$ | $-\lambda/4$ | $d_i$ | $4p_0$ at 0 and $4\lambda b_i$ at $i\ge1$ |

Let $R$ have rows $e_1^\top-e_0^\top/(4t), e_2^\top,\ldots,e_5^\top$.
Let $H$ be skew-symmetric with strict upper triangle `SKEW` in row order.
Use
$$
P=P_0+W^{-1}R^\top HRT,\quad
K=P+P^*,\quad c=e-Ke,\quad m=c_0 .
$$
We have $T=T^*$, $(TP)^*=-TP$, $Pe=e-\lambda Te$, and $K$ is
supported in $0,\ldots,6$ on each axis. Indeed, these identities for
$P_0$ follow by substitution in the three diagonals. The change to
$WTP$ is $(RT)^\top HRT$, and $RTe=0$. The program also checks the
identities directly, excluding the artificial last diagonal entry of
$TP$. Beyond the leading corner $P$ is skew and the two tridiagonal
stencils commute since their coefficients are constant.

Set $\gamma=$ `GAMMA`, $\theta=$ `THETA` and
$v_0=0$, $v_i=4^{1-i}u_i$ where $(u_1,\ldots,u_5)$ consists of
1, `TAU` and the three entries of `PROFILE`. All later entries vanish.
Write $G=\sum_{k\ge0}T^k$ entrywise, whose finiteness is proved below.
For $x=(s,p,g)$ and $x'=(s',p',h)$ define
$$
[x,x']=mss'-\theta\alpha pp'+(g,Gh)_W,\qquad {\bf1}=(1,0,e).
$$
Use the following letters for an occupied and a vacant site respectively.
$$
\begin{aligned}
Ax &= (0,0,Tg),\\
Bx &= \left(c^*g/m,\ v^*g/\alpha+\gamma p,\
Tg+(I-T)(cs-\theta pv+Kg)\right).
\end{aligned}
$$
Both are self-adjoint for $[\, ,\,]$ by $G(I-T)=I$, $T^*=T$ and
$K^*=K$. Also $B{\bf1}={\bf1}$. For a finite interval containing $C$,
let $Q_C$ be the left-to-right product of its letters. Put
$$
q(C)=[{\bf1},Q_C{\bf1}]/(m+G_{00}).
$$
Padding with vacancies at either end preserves this value. In particular
$q(\varnothing)=1$ and $q(\{0\})=(G_{00}-1)/(m+G_{00})$.

## 3. Green kernel and signed coordinates

The program checks $a_i,b_i,m,\theta,\gamma>0$. In `green` take $y_i$
constant for $i\ge7$, using $2/(1-a+\sqrt{(1-a)^2-4b})$ with the square root rounded down to 30 decimal places and explicitly checking the result, with $1+ay_7+by_7^2\le y_7$. For $i=6,\ldots,0$
take $y_i=1/(1-a_i-b_i y_{i+1})$. All are positive. Then
$V_i=4^{-i}\prod_{j=0}^i y_j$ satisfies $V\ge e+TV$, so $Ge\le V$.
Every $e_i$ is bounded by $4^iT^i e$, proving entrywise finiteness.
Telescoping gives $G(I-T)=(I-T)G=I$, and $G$ is self-adjoint for
$W$. The code checks $(1+m)/(m+y_0)\ge3/10$.

Write $\sigma_i=$ `shift(i)`, i.e. `SMOOTH` for $1\le i\le5$, then
$\sigma=1/4$. Change the sequence coordinates by
$$
f_0=g_0,\quad f_1=g_1,\quad f_{i+1}=g_{i+1}+\sigma_i f_i\quad(i\ge1).
$$
A finite $g$ gives an eventually geometric $f$. If $s\ge0$ and
$f\ge0$, then $[{\bf1},x]\ge0$. To see this, for fixed $i$ and $j\ge i$,
$$G_{j0}\le G_{i0}V_j/V_i.$$
Induct on partial sums defining $Ge$, with the boundary at $i$ bounded
by $G_{i0}$ and the supersolution inequality at $j>i$. Weighted symmetry
gives $G_{0,i+1}\le4b_i y_{i+1}G_{0i}$. For $i\ge1$ the code checks
$4\sigma_i b_i y_{i+1}\le1$. Replacing $g$ by $f$ in a finite sum
$\sum_{i=0}^j G_{0i}g_i$ through the support gives nonnegative coefficients
$G_{0i}-\sigma_i G_{0,i+1}$ for $1\le i<j$, and nonnegative end terms.

## 4. Which states can arise

Call a product of any finite word applied to ${\bf1}$ a context.
Let $r_i=$ `ratios(i)`, namely four times `RATIOS` at $0,\ldots,4$
and $8\eta i/(i+1)$ thereafter for $\eta=$ `ETA`. Write $D_0=4$ times
`CAP` and let $(l_0,l_1,l_2)$ be `MEMORY`. Our cone is given by
$$
\begin{gathered}
s\ge0,\qquad 0\le f_0-s\le D_0 f_1,\qquad f_i\ge r_i f_{i+1}\quad(i\ge0),\\
0\le p\le L(f):=l_0 f_1+l_1r_1 f_2+l_2r_1r_2 f_3 .
\end{gathered}
$$
The eventually geometric tail and $8\eta\sigma<1$ imply $f_i\ge0$
throughout. We prove that **every six-letter product** maps this cone
into itself. This suffices because ${\bf1}$ is in the cone and we may
pad any word on the right by $B$ to a multiple of six. In particular
all contexts have $p\ge0$ and Section 3 gives $q\ge0$.

### Projecting onto a finite prefix

For a cutoff $j_{\max}\ge3$, `generate` first includes ${\bf1}$. Its
other rays have $f_1=1$. For each $1\le j\le j_{\max}$ set
$f_i=r_i f_{i+1}$ for $1\le i<j$ and $f_i=0$ for $i>j$. For each
$\delta\in\{0,r_0,D_0\}$ take $f_0=\max(r_0,\delta)$,
$s=f_0-\delta$ and either $p=0$ or $p=L(f)$. Convert back to $g$.

These rays generate the projection to $s,p,g_0,\ldots,g_{j_{\max}}$.
If $f_1=0$ only a multiple of the first ray is needed. Otherwise normalize
to $f_1=1$ and subtract a multiple of the first ray until
$f_0=\max(r_0,\delta)$ at $\delta=f_0-s$. The sequence
$f_i\prod_{u=1}^{i-1}r_u$ for $1\le i\le j_{\max}$ decreases weakly
from 1 and stays nonnegative. It is a convex combination of prefixes of
ones. Independently interpolate $\delta$ on either side of $r_0$.
The linear upper endpoint $L(f)$ is nonnegative on every ray by the
partial sums of `MEMORY`, so convex interpolation also covers $p$.

### All later indices

Let $f'$ denote the transformed output of any six letters, and
$h=13$. For $i\ge h$ we have
$$
f'_i=(T^6 f)_i+\sigma^{i-h}\big(f'_h-(T^6 f)_h\big).
$$
Indeed the two letters act by $T$ on sequence rows from index 8 on.
For $i\ge14$, tracing back six steps encounters only those rows,
and all input indices are at least 8. Substitution of
$g_j=f_j-\sigma f_{j-1}$ commutes with the constant stencil there.
Consequently $f'_i-\sigma f'_{i-1}=(T^6 f)_i-\sigma(T^6 f)_{i-1}$.

The ratios are preserved for $T^6 f$ at $i\ge13$. For one application
at constant rows, if the input is $z$ with the required nearby ratios,
$$
\begin{aligned}
(Tz)_i-r_i(Tz)_{i+1}
&\ge (r_{i-1}/4+a-r_i/4)z_i
 +(4b-ar_i-4br_i/r_{i+1})z_{i+1}\\
&\ge (4b-16\eta^2)z_{i+1}/(i+1)^2 \ge0 .
\end{aligned}
$$
The first coefficient is nonnegative since $a\ge 2\eta$. In six
applications starting from the desired inequality at $i\ge13$ and
tracing back, all needed indices are in the constant region.
The geometric correction preserves the ratios too if its coefficient
is nonnegative.

`check_cone` tests $f'_h\ge(T^6 f)_h$, all output ratio constraints at
$i<h$ and all remaining cone inequalities. These linear tests use the
input only through $h+6=19$, so $64(1+6\cdot19)=7360$ images suffice.
The routine clears positive denominators, keeping track of the product
of the six scales in the comparison with the input.

## 5. Where the drift goes

Suppress the denominator $m+G_{00}$. At a site let $x=(s,p,g)$ and
$x'=(s',p',u)$ be the contexts from the left and right, approaching
the site from the respective outer ends. Write $\Delta=B-A$ and
$$
\Phi(x,x')=s c^*u-\theta p v^*u+g^*Pu .
$$
At a recovery the contribution to the generator is
$$
[x,\Delta x']=\Phi(x,x')+\Phi(x',x)-\theta\alpha\gamma pp'.
$$
Assign the first share to the edge on the side of $x$ and the second
to the opposite edge. At an adjacent occupied pair with exterior
contexts $x,x'$, the shares sum to
$\Phi(Ax',x)+\Phi(Ax,x')=0$ by skewness of $TP$.
On an outer edge the share
$\Phi({\bf1},x')=\lambda e^*Tu=\lambda[{\bf1},\Delta Ax']$
cancels the birth, since $c+P^*e=e-Pe$.

Take a gap of $k\ge1$ vacant sites between occupied sites. Now let
$x,x'$ be the contexts **outside both occupied endpoints**. In
$-Lq$ the left end gives the following expression with $z=B^{k-1}Ax'$,
and the right end gives its reflection.
$$
\lambda[Ax,\Delta z]-\Phi(Bz,x).
$$
For $k=1$ both births into the same site are counted. The expression
vanishes for $z={\bf1}$, so it depends only on
$\pi z=(p_z,g_z-s_z e)$. Put
$$
E=T+(I-T)K,\quad S=-cc^*/m-E^*P+\lambda KT,\quad
J=\begin{pmatrix}\gamma&v^*/\alpha\\
-\theta(I-T)v&E-ec^*/m\end{pmatrix},\quad U=\binom{0}{T}.
$$
Then $\pi Bz=J\pi z$, $\pi Ax=Ug$. Substitution of $z=(0,p_z,y)$
in the left-end expression gives $g^\top F\pi z$ with
$$
g^\top F\binom{p_z}{y}=
-\theta p_z v^*(\lambda T-(I-T)P-\gamma I)g
+\big((S+\theta vv^*/\alpha)g,y\big)_W .
$$
Thus the two ends contribute $g^\top R_k u$ for
$$R_k=FJ^{k-1}U+(FJ^{k-1}U)^\top.$$

There is also the nonnegative $\theta\alpha\gamma pp'$ at each
recovery, with the two memory coordinates taken immediately outside
that site. Give half to each incident edge. For $1\le k\le8$ the
quantity we check is therefore
$$
g^\top R_k u+\tfrac12\theta\alpha\gamma
\big(p (J^k Uu)_p+p'(J^k Ug)_p\big) \ge0 .
$$
Here the subscript denotes the scalar memory component. At longer gaps
and on outer or occupied edges any unused shares can be discarded.

## 6. A finite split for unbounded gaps

On the centered coordinates let
$$
Z=\operatorname{diag}(0,W(P-P^*)/2),\quad
M=ZJ-J^\top Z,\quad D=F-U^\top Z.
$$
Here $Z$ is skew and $M$ is symmetric. **Both $M$ and $D$ vanish if a
sequence index on either axis exceeds 11.** To check this support
claim, the exceptional corner of $P$ and $K$ is inside $0,\ldots,6$.
All couplings to scalar coordinates and changes made by one extra
factor $I-T$ are within $0,\ldots,7$. In entries with a sequence index
above 11 all contributing factors in the two products are therefore
the constant stencils with their diagonal weights. There $J$ acts by
$T$, $Z$ by $WP$, and the sequence block of $F$ is
$(-TP)^\top W=WTP$. Thus $U^\top Z$ agrees with $F$, and $M$ reduces
to $W(PT-TP)=0$. This argument also covers vanishing entries far
from the diagonal, since none of the exceptional terms couple to
distant indices.

Set $Y_i=J^iU$ and $E_i=FJ^i-Y_i^\top Z$. We have
$$E_0=D,\qquad E_{i+1}=E_iJ+Y_i^\top M.$$
For $n=k-1\ge2t'$ the identity used in `check_gaps` is
$$
R_k = E_{t'}Y_{n-t'}+(E_{t'}Y_{n-t'})^\top
      +\sum_{i=t'}^{n-1-t'} Y_i^\top M Y_{n-1-i}.
$$
The summands telescope as
$Y_i^\top ZY_{n-i}-Y_{i+1}^\top ZY_{n-1-i}$.
Skewness of $Z$ gives the two missing boundary terms. An empty sum
is zero.

For $n\ge8$, take $t'=4$. The program checks
$$
g^\top E_4 J^4\,\pi x'\ge0,\qquad
(\pi x)^\top(J^4)^\top M J^4\,\pi x'\ge0
$$
on all projected cone rays. Each $J^j Uu=\pi B^j Ax'$ is the
projection of a context. Removing four powers at the appropriate
ends therefore proves nonnegativity of both boundary terms and each
summand for every $n\ge8$. This uses no assumption on the decay or
spectrum of $J$.

For $0\le n\le7$, the verifier takes $t'=0$ and checks the resulting
form against its original formula on the required corner. It includes
the recovery shares from Section 5 and tests all pairs of cone rays
after six arbitrary letters on each side. Every context has this form,
by padding with $B$ if needed and applying the cone result to the
remaining word. Bilinearity extends the tests to nonnegative combinations.

### Exact cutoffs

Multiplication on the appropriate side by $J$, $J^\top$, $U$ or
$U^\top$ expands a leading index bound of at least 11 by at most one.
For a short gap the products starting at $D,M$ cost at most $n+1\le8$
indices per side, as does the recurrence through $E_4J^4$.
The first row of $J$ reaches through sequence index 5 only, so the
row $(J^kU)_p$ is covered as well. Thus the forms need sequence
indices only through $11+8=19$. For the short tests allow six more
indices, through 25, before applying the exterior letters. For $j\ge7$, the
output prefix through sequence index $j$ needs input only through
$j+1$, since the non-stencil part uses input indices at most 6.
The working size 29 consequently leaves room even for the local
products defining the operators. `operators` removes the artificial
far-boundary terms of $D,M$ using the support proof above.

There are $64(1+6\cdot25)=9664$ exterior inputs for each short form.
Each long test uses 115 cone rays on sequence arguments and 114 on
centered ones, omitting the zero projection of ${\bf1}$. The number of
ordered pairs is $8\cdot9664^2+115\cdot114+114^2=747169274$.

## 7. Arithmetic and reproduction

Run `python -I run.py` with the project's NumPy environment and
assertions enabled. All operators and rays use fractions or arbitrary
precision integers. Positive row scales are immaterial to signs. The
following integer filter in `certify` accelerates the bilinear tests
$a^\top H b\ge0$ after zero axes are removed. Let $H$ be $k\times r$.

* Normalize $a,H,b$ separately by their respective largest absolute
  entries (using 1 for a zero array). With $P=2^{80}$, round $Pa$ and
  $PH$ down entrywise. Their integer product $w$ differs from
  $P^2a^\top H$ by at most $2kP$ per coordinate, by expanding one
  error at a time.
* Put $S=2^{29}$, $d=\max_i|w_i|$. The code checks $d\ge2kPS$.
  The integer row $x=\lfloor Sw/d\rfloor$ is within 2 per coordinate
  of the exact left row $X=SP^2a^\top H/d$. Also
  $y=\lfloor Sb\rfloor$ is within 1 of $Y=Sb$.
* Both $x$ and $Y$ have entries of magnitude at most $S$. Thus
  $|xy-XY|\le3rS$ by writing the difference as
  $x(y-Y)+(x-X)Y$. A score of at least $3rS$ proves the desired sign.
  All smaller scores are checked directly on the original integers.
  Signed 64-bit arithmetic is used only for the final dot products
  and comparisons, with $rS^2<2^{63}$ checked before multiplication.
  This bounds every partial sum as well.

## 8. Returns to a singleton

All states here are taken up to translation. Let $S$ be a singleton, $D$
an adjacent pair and $z(C)$ the probability of ever visiting $S$ from
$C$, counting time zero. We first bound $z$ by the supermartingale of
Section 1. This also supplies boundary data for a finite computation.

Write $t=G_{00}$ and $y=y_0$. We have $1<1+a_0\le t\le y$. Define
$g_0(r)=r$ and, by the row equation $G(I-T)=I$,
$$
g_{j+1}(r)=4((1-a_j)g_j(r)-4b_{j-1}g_{j-1}(r)-[j=0])
$$
with the $b$ term absent at zero. Thus $g_j(t)=G_{0j}$. These functions
are affine and their slopes form a row $h$ with $hT=h$ and $h_0=1$.
For $(s,p,u)=Q_C{\bf1}$ we have $hu=1$, since either letter preserves
this functional on the sequence component by Section 2. Every column
used here has finite support. Consequently
$$
V(C)=\frac{ms+\sum_j g_j(y)u_j}{y-1}
=\frac{(m+t)q(C)+y-t}{y-1}.
$$
This is a nonnegative supermartingale on the jump chain with $V(S)=1$.
Stopping at the first singleton or step $n$, dropping the nonnegative
remainder and taking $n$ to infinity gives $z(C)\le V(C)$.

### A stronger bound from a visit to a pair

For $|C|\ge2$ stop on first reaching $S$ or $D$. Denote their respective
first-hit probabilities by $\alpha,\beta$, allowing no hit. Then
$$
z(C)=\alpha+\beta z(D),\qquad V(C)\ge\alpha+\beta V(D).
$$
Before stopping, every jump to $S$ is a recovery from a nonadjacent
pair, with conditional probability $2/(2+4\lambda)$ there. From each
such pair there is also probability at least
$$
\frac{4\lambda}{2+4\lambda}\frac1{3+4\lambda}
$$
of a birth and then recovery of the original site other than the parent,
leaving an adjacent pair. Count the parent by the ordered birth clock,
even when both sites can infect the same vacant site. After this birth
there are at most two occupied blocks, giving total rate at most
$3+4\lambda$. The two-step successes from distinct visits are disjoint,
since the intermediate state has three sites and success stops the
chain. Summing over visit times gives $\beta\ge k\alpha$ for
$k=2\lambda/(3+4\lambda)$. This also holds starting at $D$.

Given $z(D)\le u\le V(D)$, cross multiplication now yields
$$
z(C)\le V(C)\frac{1+ku}{1+kV(D)}\qquad (|C|\ge2).
$$
Indeed the slack after replacing $V(C)$ by $\alpha+\beta V(D)$ and
$z(C)$ by $\alpha+\beta u$ in the cross-multiplied inequality is
$(\beta-k\alpha)(V(D)-u)$.

### Finite replay and renewal

Encode each nonempty set by an odd mask with lowest site at bit zero.
Prepending bits starting from the highest occupied bit applies the
letters in the required order. For words of length at most fourteen,
the first letter produces support through index 1 and later letters
extend the support at most to index 7 or one beyond the previous
maximum, whichever is greater. The working size 29 suffices.

Store lower bounds on $1-z(C)$ in units of $10^{-12}$, initially zero.
Seed every mask of span at most fourteen by raising its bound to at
least $1-V(C)$ rounded down. Keep the singleton at zero. For each
other mask of span at most thirteen, list every recovery once with
weight the denominator of $\lambda$, and every ordered birth into a
vacant site with weight its numerator. Translate each successor to
start at zero. Its span is at most fourteen and it is nonempty.
The first jump expresses $1-z(C)$ as the corresponding weighted mean.

In each sweep visit the 4095 nonsingleton interior masks in increasing
order. Take the maximum of the existing bound and the weighted mean of
the current successor bounds rounded down. Every individual update
preserves the lower-bound property. After 150 sweeps use the current
bound at $D$ to obtain $u$ and apply the stronger inequality above to
all nonsingletons including the boundary, again rounding escape
probabilities down and retaining previous bounds. Perform 150 further
sweeps. No convergence assumption is required.

Finally let $X$ denote singleton survival. Its first jump is a birth
with probability $2\lambda/(1+2\lambda)$. Extinction from $D$ must
pass through $S$, so by the strong Markov property
$$
X=\frac{2\lambda}{1+2\lambda}(1-z(D)(1-X))
 =\frac{2\lambda(1-z(D))}{1+2\lambda(1-z(D))}.
$$
Substituting our lower bound for $1-z(D)$ gives the asserted result.
