import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open scoped BigOperators

/-! First-descending inverse words at the fifteenth ordinary iterate, with sharp budgets on every suffix. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open CollatzConjecture

private theorem halve (x : ℕ) : collatzStep (2*x) = x := by
  simp [collatzStep]

private theorem halvePow (e x : ℕ) : (collatzStep^[e]) (2^e*x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_add_apply, Function.iterate_one]
    have he : 2^(e+1)*x = 2*(2^e*x) := by
      rw [pow_succ]
      ring
    rw [he, halve, ih]

-- One odd step and e halvings, uniformly for all q.
private theorem oddStep (x : ℕ) (h : x%2=1) : collatzStep x = 3*x+1 := by
  rw [collatzStep, if_neg]
  intro he
  have hh := Nat.even_iff.mp he
  omega

private theorem inverseEdge (e x y : ℕ) (hy : y%2=1)
    (h : 3*y+1=2^e*x) : (collatzStep^[e+1]) y=x := by
  rw [Function.iterate_add_apply,Function.iterate_one,oddStep y hy,h,halvePow]

private theorem arbitraryInverse (a e : ℕ→ℕ) (s T v : ℕ)
    (hs : (collatzStep^[T]) (a 0)=v)
    (hp : ∀ k<s,0<e k∧3*a (k+1)+1=2^(e k)*a k) :
    ∃ U : ℕ,(collatzStep^[U]) (a s)=v := by
  induction s with
  | zero => exact ⟨T,hs⟩
  | succ s ih =>
    obtain ⟨U,hreach⟩ := ih (fun k hk => hp k (by omega))
    obtain ⟨he,hR⟩ := hp s (by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e s≠0)
    have hdiv : 2 ∣ 2^(e s)*a s := by
      rw [hu,pow_succ]
      exact ⟨2^u*a s,by ring⟩
    have ho : a (s+1)%2=1 := by
      obtain ⟨z,hz⟩ := hdiv
      omega
    have hf : (collatzStep^[e s+1]) (a (s+1))=a s :=
      inverseEdge (e s) (a s) (a (s+1)) ho hR
    exact ⟨U+(e s+1),by rw [Function.iterate_add_apply,hf,hreach]⟩




private theorem affineEdge (e a b c d q : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hc : 3*a = 2^e*c) (hd : 3*b+1 = 2^e*d) :
    (collatzStep^[e+1]) (a*q+b) = c*q+d := by
  have hp : (a*q+b)%2 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hb]
    simp
  have ho : ¬ Even (a*q+b) := by
    intro hh
    have hz := Nat.even_iff.mp hh
    omega
  have hcalc : 3*(a*q+b)+1 = 2^e*(c*q+d) := by
    calc
      3*(a*q+b)+1 = (3*a)*q+(3*b+1) := by ring
      _ = 2^e*c*q+2^e*d := by rw [hc,hd]
      _ = 2^e*(c*q+d) := by ring
  rw [Function.iterate_add_apply, Function.iterate_one,
    collatzStep, if_neg ho, hcalc, halvePow]


private theorem stepBound (N x y e : ℕ)
    (hN : 0<N) (hx : N≤x) (he : 0<e)
    (h : 3*y+1=2^e*x) :
    (2*N-1)*(2^e*x) ≤ (6*N)*y := by
  have hpow : 2≤2^e := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    rw [hu,pow_succ]
    have hpos : 0<2^u := by positivity
    omega
  have hmul : 2*N≤2^e*x :=
    (Nat.mul_le_mul_left 2 hx).trans (Nat.mul_le_mul_right x hpow)
  have hL : 2*N-1+1=2*N := by omega
  have hle : (2*N-1)*(2^e*x)+2*N ≤ (6*N)*y+2*N := calc
    (2*N-1)*(2^e*x)+2*N ≤ (2*N-1)*(2^e*x)+2^e*x := Nat.add_le_add_left hmul _
    _ = (2*N-1+1)*(2^e*x) := by ring
    _ = (2*N)*(3*y+1) := by rw [hL,←h]
    _ = (6*N)*y+2*N := by ring
  omega

private theorem grow (N n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hN : 0<N) (hNn : N≤n) (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k) :
    (2*N-1)^s*2^(∑ k ∈ Finset.range s, e k)*a 0 ≤ (6*N)^s*a s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hprev := ih (fun k hk => hpre k (by omega)) (fun k hk => hp k (by omega))
    obtain ⟨he,hh⟩ := hp s (by omega)
    have hstep := stepBound N (a s) (a (s+1)) (e s) hN (hNn.trans (hpre s (by omega))) he hh
    rw [Finset.sum_range_succ,pow_succ,pow_add,pow_succ]
    calc
      ((2*N-1)^s*(2*N-1))*(2^(∑ k ∈ Finset.range s,e k)*2^(e s))*a 0 =
          ((2*N-1)*2^(e s))*((2*N-1)^s*2^(∑ k ∈ Finset.range s,e k)*a 0) := by ring
      _ ≤ ((2*N-1)*2^(e s))*((6*N)^s*a s) := Nat.mul_le_mul_left _ hprev
      _ = (6*N)^s*((2*N-1)*(2^(e s)*a s)) := by ring
      _ ≤ (6*N)^s*((6*N)*a (s+1)) := Nat.mul_le_mul_left _ hstep
      _ = ((6*N)^s*(6*N))*a (s+1) := by ring

/-- Exact threshold-adaptive multiplicative budget for all first descents.
The parameter N can equal the initial threshold n or any positive lower bound.
No upper bound on the length or exponents is assumed. -/
private theorem exact_product_bound (N n s : ℕ) (a e : ℕ→ℕ)
    (hN : 0<N) (hNn : N≤n) (hs : 0<s)
    (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    (2*N-1)^s*2^(∑ k ∈ Finset.range s, e k) < (6*N)^s := by
  let E := ∑ k ∈ Finset.range s,e k
  have hprod : (2*N-1)^s*2^E*a 0 ≤ (6*N)^s*a s := grow N n a e s hN hNn hpre hp
  have hsmall : a s<a 0 := lt_of_lt_of_le hm (hpre 0 hs)
  by_contra! hge
  have hbad : (6*N)^s*a 0 ≤ (2*N-1)^s*2^E*a 0 := Nat.mul_le_mul_right _ hge
  have hcontra : (6*N)^s*a s < (6*N)^s*a 0 :=
    Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
  exact (not_lt_of_ge (hbad.trans hprod)) hcontra

/-- For any positive denominator q and nonnegative numerator p whose exact
integer ratio bound holds, every first descent satisfies qE < ps.
This is a reusable family of arbitrary precision bounds without real logs. -/
private theorem exponent_sum_lt_of_ratio (N n s p q : ℕ) (a e : ℕ→ℕ)
    (hN : 0<N) (hNn : N≤n) (hs : 0<s) (hq : 0<q)
    (hcoef : (6*N)^q < (2*N-1)^q*2^p)
    (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    q*(∑ k ∈ Finset.range s, e k) < p*s := by
  let E := ∑ k ∈ Finset.range s,e k
  have hlt : (2*N-1)^s*2^E < (6*N)^s := exact_product_bound N n s a e hN hNn hs hpre hp hm
  have hlq : ((2*N-1)^s*2^E)^q < ((6*N)^s)^q := Nat.pow_lt_pow_left hlt (by omega)
  have hleft : (2*N-1)^(s*q)*2^(E*q) < (6*N)^(s*q) := by
    simpa only [mul_pow,←pow_mul] using hlq
  have hrq : ((6*N)^q)^s < ((2*N-1)^q*2^p)^s := Nat.pow_lt_pow_left hcoef (by omega)
  have hright : (6*N)^(s*q)<(2*N-1)^(s*q)*2^(p*s) := by
    simpa only [mul_pow,←pow_mul,Nat.mul_comm q s] using hrq
  have hresult := hleft.trans hright
  change q*E<p*s
  by_contra! hnot
  have hle : p*s≤E*q := by simpa only [Nat.mul_comm q E] using hnot
  have hpw : 2^(p*s)≤2^(E*q) := Nat.pow_le_pow_right (by decide) hle
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hpw)) hresult

/-- Every terminal suffix, measured from any preterminal position, satisfies
exactly the same rational cap. Thus reverse partial weights remain positive. -/
private theorem suffix_exp_sum_lt_of_ratio (N n s p q k : ℕ) (a e : ℕ→ℕ)
    (hN : 0<N) (hNn : N≤n) (hk : k<s) (hq : 0<q)
    (hcoef : (6*N)^q < (2*N-1)^q*2^p)
    (hpre : ∀ j<s,n≤a j)
    (hp : ∀ j<s,0<e j ∧ 3*a (j+1)+1=2^(e j)*a j)
    (hm : a s<n) :
    q*(∑ j ∈ Finset.range (s-k), e (k+j)) < p*(s-k) := by
  apply exponent_sum_lt_of_ratio N n (s-k) p q (fun j => a (k+j)) (fun j => e (k+j)) hN hNn (by omega) hq hcoef
  · intro j hj
    exact hpre (k+j) (by omega)
  · intro j hj
    simpa only [Nat.add_assoc] using hp (k+j) (by omega)
  · change a (k+(s-k))<n
    simpa only [show k+(s-k)=s from by omega] using hm

/-- A concrete stronger uniform cap at threshold > 300; 127/80 = 1.5875
rather than 8/5 = 1.6. All comparisons are exact integers. -/
private theorem exponent_sum_lt_127_over_80 (n s : ℕ) (a e : ℕ→ℕ)
    (hn : 300<n) (hs : 0<s)
    (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    80*(∑ k ∈ Finset.range s,e k) < 127*s := by
  apply exponent_sum_lt_of_ratio 301 n s 127 80 a e (by decide) (by omega) hs (by decide) (by decide) hpre hp hm

/-- The stronger concrete ratio also applies to every terminal suffix. -/
private theorem suffix_exp_sum_lt_127_over_80 (n s k : ℕ) (a e : ℕ→ℕ)
    (hn : 300<n) (hk : k<s)
    (hpre : ∀ j<s,n≤a j)
    (hp : ∀ j<s,0<e j ∧ 3*a (j+1)+1=2^(e j)*a j)
    (hm : a s<n) :
    80*(∑ j ∈ Finset.range (s-k),e (k+j)) < 127*(s-k) := by
  exact suffix_exp_sum_lt_of_ratio 301 n s 127 80 k a e (by decide) (by omega) hk (by decide) (by decide) hpre hp hm

private theorem fifteenthAffine (q : ℕ) :
    (collatzStep^[15]) (1024*q+859)=1458*q+1225 := by
  rw [show (15:ℕ)=13+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1024 859 1536 1289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=10+(2+1) by decide,Function.iterate_add_apply,affineEdge 2 1536 1289 1152 967 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1152 967 1728 1451 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1728 1451 2592 2177 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=3+(2+1) by decide,Function.iterate_add_apply,affineEdge 2 2592 2177 1944 1633 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 1944 1633 1458 1225 q (by decide) (by decide) (by decide) (by decide)

private theorem fifteenthTail (n : ℕ) (h : n%16384=859) :
    (collatzStep^[15]) n=(729*n+989)/512 := by
  have hmod : n%1024=859 := (Nat.mod_mod_of_dvd n (by decide : 1024 ∣ 16384)).symm.trans (by rw [h])
  let q := n/1024
  have hn : n=1024*q+859 := by
    calc
      n=n%1024+1024*(n/1024) := (Nat.mod_add_div n 1024).symm
      _=1024*q+859 := by rw [hmod,Nat.add_comm]
  have hraw : 729*n+989=512*(1458*q+1225) := by rw [hn]; ring
  calc
    (collatzStep^[15]) n=(collatzStep^[15]) (1024*q+859) := congrArg (collatzStep^[15]) hn
    _=1458*q+1225 := fifteenthAffine q
    _=(729*n+989)/512 := by rw [hraw]; simp
private theorem firstDescent (n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hn : 300<n) (hstart : n ≤ a 0)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) (hu : a s%3≠0) :
    ∃ t ≤ s, 0<a t ∧ a t<n ∧ a t%3≠0 ∧ (∀ k<t,n ≤ a k) ∧
      (∀ k<t,80*(∑ j ∈ Finset.range (t-k),e (k+j))<127*(t-k)) := by
  classical
  let hEx : ∃ k, a k<n := ⟨s,hm⟩
  let t := Nat.find hEx
  have ht : a t<n := Nat.find_spec hEx
  have hle : t ≤ s := Nat.find_min' hEx hm
  have hpre : ∀ k<t,n ≤ a k := by
    intro k hk
    exact Nat.le_of_not_gt (Nat.find_min hEx hk)
  have hpos : 0<t := by
    by_contra! hz
    have heq : t=0 := by omega
    exact (not_lt_of_ge hstart) (by simpa only [heq] using ht)
  have hpath : ∀ k<t,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k :=
    fun k hk => hp k (lt_of_lt_of_le hk hle)
  have hunit : a t%3≠0 := by
    by_cases hts : t=s
    · simpa only [hts] using hu
    · intro hz
      have hts' : t<s := lt_of_le_of_ne hle hts
      obtain ⟨_,heq⟩ := hp t hts'
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
      have hbad : 3*a (t+1)+1=3*(2^(e t)*q) := by rw [heq,hq]; ring
      omega
  have hpositive : 0<a t := Nat.pos_of_ne_zero (fun hz => hunit (by simp [hz]))
  exact ⟨t,hle,hpositive,ht,hunit,hpre,fun k hk => suffix_exp_sum_lt_127_over_80 n t k a e hn hk hpre hpath ht⟩


private theorem fifteenthDichotomy (n : ℕ) (hn : 300<n) (hr:n%16384=859) :
    (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m) ∨
    (∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(729*n+989)/512→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→(∀ k<t,80*(∑ j ∈ Finset.range (t-k),f (k+j))<127*(t-k))→(c t=0∨n≤c t∨c t%3=0)) := by
  classical
  have htail := fifteenthTail n hr
  by_cases hw : ∃ (c f:ℕ→ℕ) (t:ℕ),c 0=(729*n+989)/512∧(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨c,f,t,hc0,hchain,hpos,hlt,h3⟩ := hw
    have hseed : n ≤ c 0 := by rw [hc0]; omega
    obtain ⟨u,hu,hup,hus,hu3,hupre,hucap⟩ := firstDescent n c f t hn hseed hchain hlt h3
    have hstart : (collatzStep^[0]) (c 0)=(729*n+989)/512 := hc0
    obtain ⟨V,hV⟩ := arbitraryInverse c f u 0 ((729*n+989)/512) hstart
      (fun k hk => hchain k (lt_of_lt_of_le hk hu))
    exact Or.inl ⟨c u,15,V,hup,hus,hu3,htail.trans hV.symm⟩
  · right
    intro c f t hc0 hchain hpre hcap
    by_cases hz : c t=0
    · exact Or.inl hz
    by_cases hge : n ≤ c t
    · exact Or.inr (Or.inl hge)
    by_cases hdiv : c t%3=0
    · exact Or.inr (Or.inr hdiv)
    exact False.elim (hw ⟨c,f,t,hc0,hchain,Nat.pos_of_ne_zero hz,lt_of_not_ge hge,hdiv⟩)

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→n%2541865828329=1783110772886→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(729*n+989)/512→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→(∀ k<t,80*(∑ j ∈ Finset.range (t-k),f (k+j))<127*(t-k))→(c t=0∨n≤c t∨c t%3=0))→n%7625597484987=1783110772886→n%22876792454961=1783110772886→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→n%2541865828329=1783110772886→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(729*n+989)/512→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→(∀ k<t,80*(∑ j ∈ Finset.range (t-k),f (k+j))<127*(t-k))→(c t=0∨n≤c t∨c t%3=0))→n%7625597484987=1783110772886→n%22876792454961≠1783110772886→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 holdInv hnext holdInv2 hnewSplit g hfail
  rcases fifteenthDichotomy n hn hr with hw | hguard
  · exact Or.inr hw
  · by_cases hs : n%22876792454961=1783110772886
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnext hguard hnewSplit hs hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnext hguard hnewSplit hs hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
