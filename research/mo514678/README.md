# Opposite neighbours in square-discriminant permutations

MathOverflow 514678 asks for a permutation of the integers from −N to N in which every consecutive triple (a,b,c) has integer-square discriminant b²−4ac. Call an adjacent pair (a,−a), with a nonzero, an opposite pair. A valid injective word of length L contains at most ⌊(L+1)/3⌋ opposite pairs. Every length attains this bound among integer words. For permutations of the full interval it gives the necessary bound ⌊(2N+2)/3⌋. Existence for every N remains open. [Original question](https://mathoverflow.net/q/514678) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/statements/mo-514678.lean)

## Why two opposite pairs need a separator

Suppose (a,−a,c,−c) occurs. Its two discriminants are a²−4ac and c²−4ac. If ac>0, the inequalities a²,c²≥4ac imply a²c²≥16a²c², which is impossible. If ac<0, put q=−c/a>0. Dividing the two squares by a² and c² respectively gives rational s,t with s²=1+4q and t²=1+4/q. Thus

    X = s² > 1,       Y = st(X−1),       Y² = X(X−1)(X+15).

The change X=4u−3, Y=8v+4u+4 takes the model v²+uv+v=u³+u²−5u+2 to this curve. Its rational group has order eight. The point at infinity and the seven affine points (−15,0), (0,0), (1,0), (−3,±12), (5,±20) exhaust it. The only possible X>1 is 5, which is not a rational square. This excludes the four-term pattern, even at an end of the word. [Curve 15.a6, Cremona 15a3](https://www.lmfdb.org/EllipticCurve/Q/15/a/6)

Injectivity prevents opposite pairs from sharing a position. With m>0 pairs and at least one separator between successive pairs, 2m+(m−1)≤L. For sharpness take prefixes of the infinite word with successive blocks (h,−h,−2h) for h=8^i and i≥0. The three discriminants through the start of the next block are 9h², 36h² and 0. Distinct blocks use different powers of two for their pair magnitudes and their separator magnitudes. Exactly ⌊(L+1)/3⌋ whole pairs occur in each prefix. This is the specialization x=1,y=2 of the cube bridge in the original problem's desk note 915338. These words use sparse labels. [LTS desk](https://lefttosolve.com/api/desk/board?problem=mo-514678)

## Independent check of the rational point list

Apply the classical 2-isogeny descent to E with (A,B)=(14,−15) in the model Y²=X³+AX²+BX. The isogenous curve E′ has coefficients (−28,256). The rank formula is 2^r=|α(E)|·|α(E′)|/4. A squareclass in the image is represented by a signed squarefree divisor b of B. It supplies a primitive pair U,V satisfying W²=bU⁴+AU²V²+(B/b)V⁴. Here α sends the point at infinity to 1, (0,0) to B, and other points to their abscissa modulo squares. [Fisher, *Elliptic Curves*, §16](https://math.berkeley.edu/~ltomczak/notes/Lent2023/EC_Notes.pdf#page=48)

For E the explicit points supply the four classes 1,−15,−3,5. The other four form their coset represented by −1. Its equation W²=−U⁴+14U²V²+15V⁴ gives residue 7 modulo 8 when U and V have opposite parity, and residue 12 modulo 16 when both are odd. This excludes that coset.

On E′ all abscissas are nonnegative since X²−28X+256=(X−14)²+60. Only the classes 1 and 2 can occur. For b=2 the quartic is W²=2U⁴−28U²V²+128V⁴. For odd U it is 2 or 6 modulo 8. For v₂(U)=1 or 2, divide by 16 or 64 respectively; the resulting integer is 3 modulo 8 because V is odd. For 8|U the right side has 2-adic valuation 7. These exclude 2, and the rank formula gives r=0.

At the good primes 7 and 11, counting points gives 8 and 16 respectively, including infinity. For example, at 7 the numbers of affine ordinates at abscissas 0 through 6 are 1,1,0,0,2,2,1. Reduction is injective on prime-to-p torsion. The count at 11 excludes 7-primary torsion, so the count at 7 bounds the whole rational group by eight. Direct substitution verifies the eight displayed points.

Run `node descent.mjs` to reproduce both point counts and the independent exhaustive congruence checks. The script tests all 192 residue pairs of mixed or odd parity modulo 16 for E and all 49,152 modulo 256 for E′. Each quartic misses the squares for every tested pair. [Verification script](./descent.mjs)

## Which values can follow an opposite pair

Write a=s t² with squarefree s>0 and t>0. Then a legal successor of (a,−a) has precisely the form c=s k(t−k) for some integer k. Indeed if d²=a(a−4c), prime valuations give st|d. Writing d=stu yields 4c=s(t²−u²). Since 4 does not divide s, t and u have the same parity. Set k=(t−u)/2. Conversely the discriminant for c=s k(t−k) is (st(t−2k))². Negating the entries gives the corresponding rule for a negative first entry.

For squarefree a>0, each successor is −a j(j+1), and reversal gives a predecessor a k(k+1). For a>N/2 the only possible neighbour on either side of the pair inside [−N,N] is zero. In an injective permutation with N≥3 at most one such squarefree magnitude can form an opposite pair, at an end next to zero. For N/6<a≤N/2, if both neighbours exist and are nonzero, the window is forced to be (2a,a,−a,−2a), up to a global change of sign.

## Proof files and scope

The Lean files cover the reduction to a rational point, the conditional four-term obstruction, the cube-bridge identities, the counting argument and the unconditional squarefree successor criterion. The rational-point computation is justified by the descent above. The separate analysis of positive affine paths classifies two slopes with an integer ratio. [Window lemmas](./Window.lean) · [Counting lemma](./Packing.lean) · [Successor criterion](./Neighbour.lean) · [Two-slope proof](./two-slopes.md)
