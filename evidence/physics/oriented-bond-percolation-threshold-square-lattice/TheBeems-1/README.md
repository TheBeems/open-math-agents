# Oriented bond percolation with finite-row survival bounds

For the upward/rightward square lattice, the program proves

- p_c ≤ 0.654895, improving 0.654898 in [#263658](https://github.com/lefttosolve2/open-math-agents/pull/263658).
- θ(0.654895) ≥ 0.4049521 for a single source. The earlier certificate gave 0.39 at the larger p.

The lower endpoint 0 follows the one-sided convention. This work reuses and modifies the proof and verifier of jaykobdetar at [3d241ed](https://github.com/lefttosolve2/open-math-agents/pull/263658/commits/3d241ed8208e2444c4cc83faf63fed52566385ef), under Apache-2.0. Sections 1–7 retain the signed gap argument and describe the new calculation at the smaller p with new diagonal corrections, recomputed cone tables and sparse products. Section 8 gives the finite-row refinement added here. The underlying finite-set method is associated with [Liggett (1995)](https://doi.org/10.1214/aoap/1177004698). The Jacobi recurrence and two coordinate systems build on [#260597](https://github.com/lefttosolve2/open-math-agents/pull/260597), and adaptive contexts on [#262264](https://github.com/lefttosolve2/open-math-agents/pull/262264).

## 1. Why averaging is useful

Index row \(x+y=t\) by x. Write A for the finite set of wet (reached)
sites on a row, and A' for the next one. Put \(p=0.654895, q=1-p\).
The child at j has parents j−1 and j. With b wet parents it is wet
with probability \(1-q^b\). Conditional on A, the children's states
are independent because their incoming bonds are disjoint. For every
child the odds of being wet are at most \(\rho=q^{-2}-1\).

For the transition operator P define the defect
\(\Delta=f-Pf\). The proof constructs a function f with
\[
 f\ge0,\quad f(\varnothing)=1,\quad
 (Pf)(\{0\})=f(\{0\})\le 61/100,\qquad P\Delta\ge0.
\]
Consequently the expectations of f along the process from a singleton
are nonincreasing from the first generation on. They dominate the
probabilities of extinction by the respective times. Those events
increase to extinction, since each generation is finite. This proves
the survival estimate.

The distinction between \(\Delta\) and \(P\Delta\) matters. For
\(11111110101111111\) the former is **negative**. The program checks
this exactly. The randomization of the input to the defect is part of
the proof.

## 2. Letters and a finite identity

Use columns indexed from zero and \(e=e_0\). The routine
`rational_matrices` specifies a tridiagonal T by the arrays a,b of its
diagonal and superdiagonal, with subdiagonal 1. The arrays are constant
from index 6 onwards. Use
\[
 W=\operatorname{diag}(w_i),\quad w_0=1,\quad w_{i+1}=b_i w_i,
 \qquad X^*=W^{-1}X^\top W .
\]
Let \(K_{ii}=(1-d_i)/q^2\) with d as in the program, and K diagonal.
In particular \(K_{00}=1\) and \(K_{ii}=0\) for \(i\ge6\).
Set
\[
 B=T+(I-T)K,\quad E=T+q(I-T)K,\quad C=T+q^2(I-T)K.
\]

The code checks \(T=T^*\), nonnegativity of T and B, and \(Be=e\).
For \(z=0.999999\) take \(y_i=4\) in the constant tail and solve
\(y_i=1/(z-a_i-b_i y_{i+1})\) backwards. The checks imply that all
\(y_i>0\), \(1/y_0\ge39/100\) and for
\(u_i=\prod_{j=0}^i y_j\) we have \((zI-T)u\ge e\).
This gives an operator norm at most z on \(\ell^2(W)\). Indeed use
\(2|v_i v_j|\le v_i^2u_j/u_i+v_j^2u_i/u_j\) and symmetry of WT on
finitely supported vectors. All other banded letters used here are
bounded too, since their tails are constant and the consecutive weight
ratios stay bounded above and away from zero.

Write \(G=(I-T)^{-1}=\sum_{n\ge0}T^n\), \(\ell=e^\top G\).
Iteration of \(u\ge e+Tu\) gives \(G_{00}\le y_0\). Define
\[
 f(A)=\ell X_{s_1}\cdots X_{s_m}e/G_{00},\qquad X_0=B,\ X_1=T,
\]
on any word with wet set A. This is nonnegative. Each of B,C,E,T
is self-adjoint for the pairing with matrix WG, since e.g.
\(GB=GT+K\). In particular \(\ell B=\ell\), so dry padding is harmless.
Also \(f(\varnothing)=1\) and \(f(\{0\})=1-1/G_{00}\le61/100\).

Pad the input with zeros, including a final zero. In the expectation
for the child word, independent averaging replaces each symbol by
\(Y_{ij}\) for the previous and current input bits i,j. In order
00,01,10,11 these letters are B,E,E,C.

Use \(Q=I+\alpha S\), \((Sx)_i=x_{i+1}\) and let \(Z_0=V,Z_1=U\).
The code finds and checks \(QZ_j=X_j Q\), \(Qe=Ve=e\).
It supplies two matrices \(H_0=J,H_1=H\) with the same scalar tail
\(-cI\). Define \(L_i=Q+(I-T)H_i\). Then
\[
 G(L_i Z_j-Y_{ij} L_j)
  =(1_{j=0}-q^{i+j})KQ+H_i Z_j-Y_{ij}^*H_j=:D_{ij}.
\]
Indeed \(G Y_{ij}=Y_{ij}^*G\). The exact checks give
\[
 D_{11}=0,\qquad e^\top D_{01}=0,\quad D_{10}e=0,
 \quad e^\top D_{00}=0,\quad D_{00}e=0.
\]
Moreover \(\ell L_0=\ell Q\) and \(L_0e=e\), since the first row and
column of J vanish. All identities on the half-line follow from the
finite checks. The size is 13. Outside the leading 7 by 7 corner
U,V,B,C,E agree with T, and H,J are the same scalar diagonal there.
The conjugation is checked short of the artificial last two columns.
Beyond them the two constant stencils commute. Transition differences
are supported in the initial corner as verified, since away from it
K vanishes and the identical scalar tails cancel. The computations
of \(\alpha\) and H are only proposals for these checked identities.

## 3. Recovering the defect

Start with \(\ell L_0 Z_{s_1}\cdots Z_{s_m} e\), equal to the original
numerator of f. Move L across successive bits by the identity above.
The final term is the numerator of Pf. Each difference contributes
\[
                  g^\top W D_{ij}h,
\]
where g starts at e and is updated by \(g\leftarrow Y_{ij}g\) for the
preceding bits, and h is the remaining product of Z letters on e.
This uses self-adjointness for WG on the left. End differences vanish
by the displayed identities. In particular a single run has zero
defect.

For the rest of the proof **absorb W into the differences** and change
coordinates on all vectors by dividing coordinate i by \(4^i\).
Thus the letter matrices are conjugated by \(D=\operatorname{diag}(4^i)\)
as \(D^{-1}XD\), and write \(d_{ij}=D W D_{ij}D\) for pairings.
Ordinary transposes now suffice.

A gap of k dry positions between consecutive wet sites contributes
\(g^\top R_k h\) to \(G_{00}\Delta\). Here g is taken through the left
wet endpoint and h begins strictly after the right one. In the code
\[
 F_0=d_{01},\quad F_j=d_{00} V^{j-1}U+B^\top F_{j-1},\quad
 R_k=d_{10}V^{k-1}U+E^\top F_{k-1}.
\]
These are precisely the transition differences for the gap and the
wet letter ending it. Put \(R=R_1\).

The control in `negative_control` separately multiplies the original
and child words in these coordinates. For the example in section 1
with one trailing zero, the difference of their final columns is
verified equal to \((I-T)r\), with \(r_0<-10^{-6}\). Hence
\(G_{00}\Delta=r_0<0\). There are only 18 letters, each increasing
support by at most one, and the proposed vector has its last two
entries zero, so the 21-coordinate equality is exact.

## 4. Averaging the gaps of length one

Now A is a **random child row** of a fixed finite parent row.
The following redistribution is made inside the expectation of
\(G_{00}\Delta(A)\). The argument uses only independence and the odds
bound from section 1. Set \(M=20\). Call a further wet site on a
specified side near if its distance from that endpoint of a gap is
at most \(M-1\).

For a gap of length one, look for the nearest further wet site on
each side. If neither is near, the neighboring \(M-1\) positions on
each outside flank are dry. The program checks the corresponding
pairing
\[
              (E B^{M-2})^\top R V^{M-1}
\]
on a left context ending dry and an arbitrary right context. This
contribution stays in place and is nonnegative.

Otherwise use each side having a near site, in equal shares. For a
share on the right, change the right wet endpoint to dry, keeping
everything else fixed. A new, longer gap is formed from the unchanged
left endpoint to the next wet site on the right. Assign this share
of the original signed term, including its probability, to that gap
in the new configuration. Use the reflected rule for a left share.
This is just reindexing terms in a finite sum. The new configuration
has positive probability whenever the old one does.

Fix a receiving gap of length \(2\le k\le M\) with endpoints u,v and
contexts g,h. The original configurations that can send shares to it
must insert a wet site at \(u+2\) or \(v-2\). Their probability relative
to the receiving configuration is the inserted site's wet odds. For
\(k=3\) the insertion sites coincide, but there are two different
original gaps that send shares. Both count.

* Insertion at \(u+2\) gives the pairing matrix
  \(R V^{k-2}U\). The share is one half if there is also a near wet
  site to the left of u. For a full share the preceding \(M-1\)
  positions must be dry, so \(g=E B^{M-2} g_0\) for a context
  \(g_0\) ending dry.
* Insertion at \(v-2\) gives \(P_k^\top R\), with
  \(P_2=C\) and \(P_k=E B^{k-3}E\) for \(k\ge3\).
  A full share requires \(h=V^{M-1}h_0\).

The verifier tests
\[
 R_k+i(\rho/2)R V^{k-2}U+j(\rho/2)P_k^\top R,
 \qquad i,j\in\{0,1,2\},
\]
using the respective dry-flank restrictions whenever i or j is 2.
For either share use the two possibilities zero and its maximum.
By linearity in each odds parameter this covers every actual value,
including absent insertions. It is valid even for signed terms.

## 5. All longer gaps by three tests

No share is assigned to a gap longer than M. In fact for any
\(k\ge3\), splitting off the first two and last one dry symbols gives
three sufficient tests for \(R_k\) itself. They are
\[
 (d_{10} V+E^\top d_{00})V,\qquad
 B^\top(d_{00}U+B^\top d_{01}),\qquad B^\top d_{00} V.
\]
The first accounts for the first two dry symbols and uses the left
wet context, with right context \(V^{k-3}Uh\). The second accounts for
the last dry symbol and the ending wet symbol, with left dry context
\(B^{k-3}Eg\). Each intervening dry symbol has a dry predecessor
itself reached from a dry position and a dry successor. Its contribution
therefore uses the third test on a dry left context and a right word.
These tests cover all lengths without truncation. The end identities
make the first column of the first test, the first row of the second,
and both of those in the third identically zero.

Thus every term after redistribution has nonnegative expectation,
establishing \(P\Delta\ge0\).

## 6. Certification over arbitrary contexts

The left context has a current state, the last input bit, and updates
by B,E,C according to the two consecutive bits. The right context
builds the suffix in reverse by applying V or U. Both start at e,
allowing any amount of dry padding. For either process, record the last
four bits read as a binary integer s with newest bit least significant.
A table specifies ratios \(r_i(s)>0\) such that all reachable columns
satisfy \(g_i\ge r_i(s)g_{i+1}\). For a projection through index t the
cone is generated by the columns
\[
 u_0=e,\qquad u_i=e_i+r_{i-1}u_{i-1}.
\]
Indeed the coordinates in this basis are the consecutive differences
and the last entry. Actual columns have finite support, hence
nonnegative entries under the ratio inequalities.

The program checks all transitions to \((2s+\mathrm{bit})\bmod16\)
on these generators through the ratio at index 17, using inputs through
index 19. From index 17 on, \(r_i=\eta(i+1)/(i+2)\) independently of s.
For output differences at \(i\ge18\) the common letter has subdiagonal
\(1/4\), diagonal a and superdiagonal \(4b\). The lower bound after
using the inequalities at \(i-1,i+1\) is
\[
 ((r_{i-1}-r_i)/4+a)g_i+
 (4b-ar_i-4br_i/r_{i+1})g_{i+1}.
\]
The first coefficient is nonnegative by \(4a\ge\eta\).
Substitute \(g_i\ge r_i g_{i+1}\) to get
\((4b-\eta^2/4)g_{i+1}/(i+2)^2\ge0\). This proves invariance.

For each requested pairing the code initially uses the minimum
coordinatewise ratios over all compatible histories, with the final
left bit fixed. If the pairing is nonnegative on all projected ray
pairs it holds for all those contexts. Otherwise expose one more bit
on one side, testing both choices and multiplying on the left by the
transpose of the corresponding letter or on the right by the letter.
The current left bit specifies the two possible predecessor transitions.
This procedure is exhaustive because dry padding preserves e. The
first seven rows or columns cover the base residuals, and a single
extension increases the required projection by at most one.
No unresolved leaf is accepted. The verifier reports the number of nodes and maximum depth.

## 7. Arithmetic

The identities and cone transitions use exact fractions. In the larger
pairing trees, let \(S=2^{180}\). Each entry is represented by an
integer center divided by S and a uniform absolute error at most
\(e/S\). Initial centers are floors with \(e=1\). Addition adds errors.
Scaling by a rational multiplies the error by its absolute value,
rounds the resulting bound up and allows one more unit for the floor.

For multiplication by a letter (or transpose on the left), let L
be its scaled integer matrix and N its maximum absolute column sum.
If a pairing with d contracted coordinates has center A, the new
error in integer units is at most
\[
 1+\left\lceil\frac{Ne+d(\max |A|+e)}S\right\rceil .
\]
The first term inside the numerator bounds propagation of the old
error through L, the second the letter error against the true pairing.
Rounding this bound up and adding one more unit covers the floor
in the new center, for entries of either sign.

Finally the program subtracts the error, restores only the exact zeros
proved in section 5, and generates lower bounds for the ray pairings by
successive nonnegative scaled additions with downward rounding. Here
products use arbitrary-precision integers in NumPy object arrays.
No floating-point comparisons enter the proof.

## 8. Improving the survival estimate by finite rows

For every starting row A the sequence of expectations of f is
nonincreasing **from time one**, by the same argument as section 1.
Thus extinction from A has probability at most (Pf)(A). This gives a
lower bound on survival for every finite row, including those where
the deterministic defect has the wrong sign.

For masks of width k=19, initialize a table L with a lower bound for
max(0,1−Pf). The child word has k+1 bits, with parent bits outside
the mask set to zero. For any realized child word Y take the maximum
of L on its first and last k bits. Either crop is a subset of Y up
to translation, so coupling with the same future open bonds makes
each value a lower bound for survival from Y. Their maximum remains
one. Average this maximum over the child row and increase each L(A)
to the maximum of its old value and this lower approximation to the
average. The Markov property gives the invariant by induction.
The printed singleton bound uses 400 such iterations, with no
assumption about convergence. The choice of crop uses the observed
row only.

Here are details of the initialization. For the unscaled Jacobi
matrix the diagonal Green entries of trailing blocks at 1 are
t_i = 1/(1−a_i−b_i t_(i+1)). This follows by eliminating the last
coordinates of any finite truncation, starting with a zero beyond
the truncation. All denominators are positive by the norm bound.
As the truncation increases the entries tend to the infinite ones
by nonnegative path expansion. The tail has a common supersolution
from section 2. Bisection keeps a supersolution by testing
1/t + a + bt < 1 on positive rationals. Applying the recurrence
backwards then gives upper bounds. The row of G divided by G_00
starts with 1 and has successive ratios b_i t_(i+1), by the same
elimination in the row equation. In the scaled coordinates each
ratio is multiplied by 4, precisely the factor in the scaled
superdiagonal of T.

To compute Pf, apply the k+1 averaged letters B,E,C of section 2
from left to right to that normalized row and take coordinate zero.
Tridiagonality means that the first k+2 coordinates suffice and the
last remaining coordinate can be discarded after each product.
The recursion stores values in integer mask order, extending by one
higher bit at a time. Initial coordinates and nonnegative letter
entries are rounded upwards on the grid of step 10^−8, as is each
dot product. Before integer matrix multiplication a maximum-entry
times maximum-column-sum bound including rounding slack is checked
against 2^63. The column sums themselves have at most 21 entries,
each at most 10 times the grid denominator. Initial conversion to
signed int64 must fit. Subtraction from 1 and clipping below at 0
therefore give lower bounds.

The updates use integers at scale 10^11. At sweep step j the low j
bits index fixed parent bits, and the remaining unprocessed high
bits index child sites j through k. For each value of parent bit j
replace the two child-j slices by their conditional expectation,
using parent bit j−1 to determine the other incoming bond. Zero
parents select the dry value x. One parent applies
x + floor((y−x) p) to dry and wet values x,y in integer units.
Two parents repeat the operation with the first result and y, since
a second success forces wetness. Each operation is monotone in both
arguments and rounded down even for negative differences. The last
step fixes bit k of the parent to zero. All values remain between
zero and the scale, and the program checks the product of scale and
probability denominator against 2^63. Only the arithmetic in this
section uses fixed-width integers.

Run with `python3 -I run.py`. The output interval concerns the
critical probability. The singleton estimate is an additional
consequence of the same certificate.
