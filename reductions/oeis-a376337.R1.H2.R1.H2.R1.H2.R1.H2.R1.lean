import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1
import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1

/-!
For an index of the form two to the k times an odd number, the order
modulo every prime divisor of the companion contains two to the k+4.
The totient is therefore divisible by a higher power of two than the
nonconstant term in the totient equation. This fixes the exact two-part
of three times the base minus one, and separates the two index parities.
-/
namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a376337
open OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1 (companion_structure)
open Finset
open scoped BigOperators

-- Reuse the totient identity from the parent reduction, PR #231939.
private theorem totient_relations {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 4 ≤ a) (haEven : Even a) (hTerm : IsTerm (p^a)) :
    let m := (p^a+1)/2
    Odd m ∧ 2*m = p^a+1 ∧ 2*m.totient = (p-1)*p^(a-1)+2 ∧
      2*m+1 = 2*m.totient+p^(a-1) := by
  let m := (p^a+1)/2
  obtain ⟨j, hj⟩ := haEven
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have hpSq : p^2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have hMod : p^a ≡ 1 [MOD 4] := by
    rw [show a = 2*j by omega, pow_mul]
    simpa only [one_pow] using hpSq.pow j
  have hRem : p^a % 4 = 1 := hMod
  have hm : 2*m = p^a+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
  have hNat : (p^a).totient+2 = 2*(p^a+1).totient := by
    have hQ : (Nat.totient (p^a) : ℚ)+2 = 2*(Nat.totient (p^a+1) : ℚ) := by
      linear_combination 2 * hTerm.2
    exact_mod_cast hQ
  rw [← hm, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp (by omega : 0 < a)] at hNat
  have hPhi : 2*m.totient = (p-1)*p^(a-1)+2 := by
    simpa only [mul_comm (p^(a-1)) (p-1)] using hNat.symm
  have hPow : p^a = p*p^(a-1) := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hGap : 2*m+1 = 2*m.totient+p^(a-1) := by omega
  exact ⟨hmOdd, hm, hPhi, hGap⟩

private theorem two_part {u : ℕ} (h : 0 < u) : ∃ k s : ℕ, u=2^k*s ∧ Odd s := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j,hj⟩ := he
      have hEq : u=2*j := by omega
      obtain ⟨k,s,hks,hs⟩ := ih j (by omega) (by omega)
      refine ⟨k+1,s,?_,hs⟩
      rw [hEq,hks,pow_succ]
      ring
    · exact ⟨0,u,by simp,ho⟩

private theorem index_exp {u k s : ℕ} (hu : u=2^k*s) : 8*u=2^(k+3)*s := by
  rw [hu,pow_add]
  ring

private theorem factor_order {p u k s m q : ℕ}
    (hu : u=2^k*s) (hm : 2*m=p^(8*u)+1) (hmOdd : Odd m) (hq : q ∈ m.primeFactors) :
    2^(k+4) ∣ q-1 := by
  have hPrime := Nat.prime_of_mem_primeFactors hq
  have hqD := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun h => hmOdd.not_two_dvd_nat (h ▸ hqD)
  have : Fact q.Prime := ⟨hPrime⟩
  let z := (p : ZMod q)^s
  have hD : q ∣ p^(8*u)+1 := hm ▸ dvd_mul_of_dvd_right hqD 2
  have hZ := (ZMod.natCast_eq_zero_iff (p^(8*u)+1) q).mpr hD
  push_cast at hZ
  have hPow : z^(2^(k+3)) = -1 := by
    have h := eq_neg_of_add_eq_zero_left hZ
    unfold z
    rwa [← pow_mul,mul_comm s (2^(k+3)),← index_exp hu]
  have hNZ : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : 2^(k+3) ≠ 0)] at hPow
    exact (neg_ne_zero.mpr one_ne_zero) hPow.symm
  have hSign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hTwo : (2 : ZMod q) = 0 := by linear_combination -he
    have hD := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hTwo)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hPrime Nat.prime_two).mp hD)
  have hSquare : z^(2^(k+4))=1 := by
    rw [show k+4=k+3+1 by omega, pow_succ (2 : ℕ), pow_mul, hPow]
    ring
  obtain ⟨j,hj,hOrd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hSquare)
  have hNo : ¬ j ≤ k+3 := by
    intro h
    have hDvd : orderOf z ∣ 2^(k+3) := hOrd.symm ▸ Nat.pow_dvd_pow 2 h
    exact hSign (hPow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hDvd))
  have hE : orderOf z=2^(k+4) := hOrd.trans (congrArg (fun n => (2 : ℕ)^n) (by omega))
  exact hE ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNZ)

private theorem eighth_mod_sixty_four {p : ℕ} (h : p%8=3) : p^8%64=33 := by
  have hCert : ∀ r : Fin 64, r.val%8=3 → r.val^8%64=33 := by decide
  have hRem : (p%64)%8=3 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 8 ∣ 64)] using h
  rw [Nat.pow_mod]
  exact hCert ⟨p%64,Nat.mod_lt _ (by decide)⟩ hRem

private theorem exact_power_two {p : ℕ} (hp : p%8=3) (k : ℕ) :
    ∃ w : ℕ, Odd w ∧ p^(2^(k+3))=1+2^(k+5)*w := by
  induction k with
  | zero =>
    have h := eighth_mod_sixty_four hp
    refine ⟨2*(p^8/64)+1,⟨p^8/64,by ring⟩,?_⟩
    change p^8=1+32*(2*(p^8/64)+1)
    omega
  | succ k ih =>
    obtain ⟨w,hw,he⟩ := ih
    let v := w+2^(k+4)*w^2
    have hEven : Even (2^(k+4)*w^2) := by
      refine ⟨2^(k+3)*w^2,?_⟩
      rw [show k+4=k+3+1 by omega, pow_succ (2 : ℕ)]
      ring
    have hv : Odd v := hw.add_even hEven
    refine ⟨v,hv,?_⟩
    have hExp : (2 : ℕ)^(k+1+3)=2^(k+3)*2 := by rw [show k+1+3=k+3+1 by omega,pow_succ]
    have hDouble : (2 : ℕ)^(k+1+5)=2^(k+5)*2 := by rw [show k+1+5=k+5+1 by omega,pow_succ]
    have hHalf : (2 : ℕ)^(k+5)=2^(k+4)*2 := by rw [show k+5=k+4+1 by omega,pow_succ]
    change p^(2^(k+1+3))=1+2^(k+1+5)*v
    rw [hExp,pow_mul,he,hDouble,hHalf]
    dsimp [v]
    ring

private theorem power_coefficient (d v s : ℕ) (hd : Even d) (hv : Odd v) :
    ∃ w : ℕ, (1+d*v)^s=1+d*w ∧ w%2=s%2 := by
  have hV := Nat.odd_iff.mp hv
  obtain ⟨e,he⟩ := hd
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨w,hw,hPar⟩ := ih
    have hEven : (d*w*v)%2=0 := Nat.even_iff.mp ⟨e*w*v,by rw [he]; ring⟩
    refine ⟨w+v+d*w*v,?_,?_⟩
    · rw [pow_succ,hw]
      ring
    · omega

private theorem odd_power_coefficient {p u k s : ℕ} (hp : p%8=3)
    (hu : u=2^k*s) (hs : Odd s) : ∃ w : ℕ, Odd w ∧ p^(8*u)=1+2^(k+5)*w := by
  obtain ⟨v,hv,he⟩ := exact_power_two hp k
  have hEven : Even ((2 : ℕ)^(k+5)) := by
    refine ⟨2^(k+4),?_⟩
    rw [show k+5=k+4+1 by omega,pow_succ]
    ring
  obtain ⟨w,hEq,hPar⟩ := power_coefficient _ _ s hEven hv
  refine ⟨w,Nat.odd_iff.mpr (hPar.trans (Nat.odd_iff.mp hs)),?_⟩
  rw [index_exp hu,pow_mul,he,hEq]

private theorem squarefree_totient {m : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    m.totient = ∏ q ∈ m.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self hm,one_mul]

private theorem totient_two_part {m k : ℕ} (hm : 0 < m) (hs : Squarefree m)
    (hCard : 4 ≤ m.primeFactors.card) (hDvd : ∀ q ∈ m.primeFactors, 2^(k+4) ∣ q-1) :
    2^(k+7) ∣ 2*m.totient := by
  have hPhi : (2^(k+4))^m.primeFactors.card ∣ m.totient := by
    rw [squarefree_totient hm hs]
    simpa only [Finset.prod_const] using
      Finset.prod_dvd_prod_of_dvd (s := m.primeFactors) (fun _ => (2 : ℕ)^(k+4))
        (fun q => q-1) hDvd
  have hL : k+7 ≤ (k+4)*m.primeFactors.card+1 := by
    have := Nat.mul_le_mul_left (k+4) hCard
    omega
  have hPow : (2 : ℕ)^((k+4)*m.primeFactors.card+1)=2*(2^(k+4))^m.primeFactors.card := by
    rw [pow_succ,pow_mul,mul_comm]
  exact (Nat.pow_dvd_pow 2 hL).trans (hPow.symm ▸ Nat.mul_dvd_mul_left 2 hPhi)

private theorem base_two_part {p u m k w : ℕ} (hp : p%4=3) (hu : 0 < u)
    (hPower : p^(8*u)=1+2^(k+5)*w) (hw : Odd w)
    (hPhi : 2*m.totient=(p-1)*p^(8*u-1)+2) (hBig : 2^(k+7) ∣ 2*m.totient) :
    2^(k+6) ∣ 3*p-1 ∧ ¬ 2^(k+7) ∣ 3*p-1 := by
  let c := (p-1)*(p^(8*u)-1)
  let b := 3*p-1
  have hpPos : 0 < p := by omega
  have hPow : p^(8*u)=p*p^(8*u-1) := by
    conv_lhs => rw [show 8*u=8*u-1+1 by omega,pow_succ]
    rw [mul_comm]
  have hProd : (p-1)*p^(8*u)=c+(p-1) := by
    have hPos : 1 ≤ p^(8*u) := Nat.succ_le_of_lt (by positivity)
    dsimp [c]
    calc
      _ = (p-1)*((p^(8*u)-1)+1) := by rw [Nat.sub_add_cancel hPos]
      _ = _ := by ring
  have hIdent : p*(2*m.totient)=c+b := by
    calc
      _ = (p-1)*p^(8*u)+2*p := by rw [hPhi,hPow]; ring
      _ = _ := by rw [hProd]; dsimp [b]; omega
  let t := (p-1)/2
  have hT : p-1=2*t := by dsimp [t]; omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hSub : p^(8*u)-1=2^(k+5)*w := by omega
  have hCorr : c=2^(k+6)*(t*w) := by
    dsimp [c]
    rw [hT,hSub,show k+6=k+5+1 by omega,pow_succ (2 : ℕ)]
    ring
  have hBigSum : 2^(k+7) ∣ c+b := hIdent ▸ dvd_mul_of_dvd_right hBig p
  have hSmallSum := (Nat.pow_dvd_pow 2 (show k+6 ≤ k+7 by omega)).trans hBigSum
  change 2^(k+6) ∣ b ∧ ¬ 2^(k+7) ∣ b
  constructor
  · have hCorrD : 2^(k+6) ∣ c := ⟨t*w,hCorr⟩
    have h := Nat.dvd_sub hSmallSum hCorrD
    rwa [show c+b-c=b by omega] at h
  · intro hb
    have h := Nat.dvd_sub hBigSum hb
    rw [show c+b-b=c by omega] at h
    obtain ⟨j,hj⟩ := h
    rw [hCorr,show k+7=k+6+1 by omega,pow_succ (2 : ℕ),mul_assoc] at hj
    exact (htOdd.mul hw).not_two_dvd_nat ⟨j,mul_left_cancel₀ (by positivity) hj⟩

private theorem odd_index_residue {p u k s : ℕ} (hp : 0 < p) (hu : u=2^k*s) (hOdd : Odd u)
    (hD : 2^(k+6) ∣ 3*p-1) (hNo : ¬ 2^(k+7) ∣ 3*p-1) : p%128=107 := by
  have hk : k=0 := by
    by_contra h
    exact hOdd.not_two_dvd_nat (hu.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) s)
  subst k
  obtain ⟨j,hj⟩ := hD
  change 3*p-1=64*j at hj
  have hJ : j%2≠0 := by
    intro h
    exact hNo ⟨j/2,by change 3*p-1=128*(j/2); omega⟩
  have hMod : (3*p)%128=65 := by omega
  omega

private theorem even_index_residue {p u k s : ℕ} (hp : 0 < p) (hu : u=2^k*s)
    (hEven : Even u) (hs : Odd s) (hD : 2^(k+6) ∣ 3*p-1) : p%128=43 := by
  have hk : 0 < k := by
    by_contra! h
    have he : u=s := by simpa [show k=0 by omega] using hu
    exact (Nat.not_even_iff_odd.mpr (he.symm ▸ hs)) hEven
  have hD' : 128 ∣ 3*p-1 := (Nat.pow_dvd_pow 2 (show 7 ≤ k+6 by omega)).trans hD
  have hRem := Nat.mod_eq_zero_of_dvd hD'
  have hMod : (3*p)%128=1 := by omega
  omega

private def rules (p u k : ℕ) : Prop :=
  let m := (p^(8*u)+1)/2
  (∃ s : ℕ, u=2^k*s ∧ Odd s) ∧ p%3=1 ∧ Squarefree m ∧ u.Coprime m ∧
  4 ≤ m.primeFactors.card ∧ m.primeFactors.card < 8*u ∧ Even m.primeFactors.card ∧
  (∀ q ∈ m.primeFactors, p < q ∧ q%48=17 ∧ 2^(k+4) ∣ q-1) ∧
  ¬ p ∣ u ∧ 2^(k+6) ∣ 3*p-1 ∧ ¬ 2^(k+7) ∣ 3*p-1 ∧
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) ∧
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1)

/-- An odd index forces the base to be 107 modulo 128. -/
def H1 : Prop := ∀ p u k : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → ¬ 5 ∣ u →
  Odd u → p%128=107 → rules p u k → ¬ IsTerm (p^(8*u))

/-- An even index forces the base to be 43 modulo 128. -/
def H2 : Prop := ∀ p u k : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → ¬ 5 ∣ u →
  Even u → p%128=43 → rules p u k → ¬ IsTerm (p^(8*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hOne hTwo p u hp hp8 hp11 hu hu3 hu5
  dsimp only
  intro hs hCop hDiv hMod ht
  let m := (p^(8*u)+1)/2
  change Squarefree m at hs
  change u.Coprime m at hCop
  change (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) at hDiv
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have hEvenA : Even (8*u) := ⟨4*u,by omega⟩
  obtain ⟨hmOdd,hmEq,hPhi,_⟩ := totient_relations hp hp4 (by omega) hEvenA ht
  change 2*m=p^(8*u)+1 at hmEq
  change 2*m.totient=(p-1)*p^(8*u-1)+2 at hPhi
  have hmPos : 0 < m := by omega
  obtain ⟨hp3,_,hCount,hUpper,hEvenCount,hEach⟩ := companion_structure hp hp4 (by omega) hEvenA ht
  obtain ⟨k,s,huPow,hsOdd⟩ := two_part hu
  have hOrder (q : ℕ) (hq : q ∈ m.primeFactors) : 2^(k+4) ∣ q-1 :=
    factor_order huPow hmEq hmOdd hq
  have hFactors (q : ℕ) (hq : q ∈ m.primeFactors) : p < q ∧ q%48=17 ∧ 2^(k+4) ∣ q-1 := by
    obtain ⟨hLarge,h12⟩ := hEach q hq
    have hD : 16 ∣ q-1 := (Nat.pow_dvd_pow 2 (show 4 ≤ k+4 by omega)).trans (hOrder q hq)
    have h16 : q%16=1 := by
      obtain ⟨j,hj⟩ := hD
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      omega
    have hr12 : (q%48)%12=5 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 12 ∣ 48)] using h12
    have hr16 : (q%48)%16=1 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 16 ∣ 48)] using h16
    have hCrt : ∀ a : Fin 48, a.val%12=5 → a.val%16=1 → a.val=17 := by decide
    exact ⟨hLarge,hCrt ⟨q%48,Nat.mod_lt _ (by decide)⟩ hr12 hr16,hOrder q hq⟩
  have hNoP : ¬ p ∣ u := by
    intro h
    have hPD := hDiv p hp (by omega) h
    have hD : p ∣ (p-1)*p^(8*u-1)+2 := hPhi ▸ dvd_mul_of_dvd_right hPD 2
    have hPow : p ∣ p^(8*u-1) := dvd_pow_self p (by omega)
    have hTwo := (Nat.dvd_add_right (dvd_mul_of_dvd_right hPow (p-1))).mp hD
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hTwo
    omega
  have hBig := totient_two_part hmPos hs hCount hOrder
  obtain ⟨w,hw,hPower⟩ := odd_power_coefficient hp8 huPow hsOdd
  obtain ⟨hBase,hBaseNo⟩ := base_two_part hp4 hu hPower hw hPhi hBig
  have hRules : rules p u k :=
    ⟨⟨s,huPow,hsOdd⟩,hp3,hs,hCop,hCount,hUpper,hEvenCount,hFactors,hNoP,hBase,hBaseNo,hDiv,hMod⟩
  rcases Nat.even_or_odd u with he | ho
  · exact hTwo p u k hp hp8 hp11 hu hu3 hu5 he (even_index_residue hp.pos huPow he hsOdd hBase) hRules ht
  · exact hOne p u k hp hp8 hp11 hu hu3 hu5 ho (odd_index_residue hp.pos huPow ho hBase hBaseNo) hRules ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H2_R1
