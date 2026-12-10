import Mathlib

/-!
# A componentwise multiplicative-order criterion

The converse in Theorem 6 of J. Klaška, INTEGERS 26 (2026), A77, fails for
composite moduli as early as a = 2, D = 15, n = 1. This file proves the
correct criterion for odd moduli by checking every full prime power, gives
a counterexample with D = 3 F_n at every n ≥ 1 and verifies the odd-base
counterexample a = 17, D = 15. The prime-square result in Theorem 5 is valid.
Source: https://doi.org/10.5281/zenodo.20931052
Lean formalization: @TheBeems. Reused lemmas are credited below.
-/

namespace FermatOrderNote

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c6e9da0bd695e88719649144ce29be28f4f890c/proofs/oeis-a092147.lean#L736-L786 (via LTS Wiki)
private lemma sq_eq_one_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) (x : ZMod (p ^ k)) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  set s := x.val with hs_def
  have hs0 : s ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, ← hs_def, h0]; simp
    rw [hx0] at hx
    have h01 : ((0 : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by simpa using hx
    have hmod : 0 ≡ 1 [MOD p ^ k] := (ZMod.natCast_eq_natCast_iff 0 1 (p ^ k)).mp h01
    have : 0 % p ^ k = 1 % p ^ k := hmod
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at this
    omega
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hdvd : p ^ k ∣ (s - 1) * (s + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (((s - 1) * (s + 1) : ℕ) : ZMod (p ^ k)) = (x - 1) * (x + 1) := by
      push_cast [Nat.cast_sub hs1]
      rw [ZMod.natCast_zmod_val]
    rw [hcast]
    linear_combination hx
  have hnotboth : ¬ (p ∣ s - 1 ∧ p ∣ s + 1) := by
    rintro ⟨h1, h2⟩
    have hsub : p ∣ (s + 1) - (s - 1) := Nat.dvd_sub h2 h1
    have htwo : (s + 1) - (s - 1) = 2 := by omega
    rw [htwo] at hsub
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hsub
    omega
  by_cases h1 : p ∣ s - 1
  · have h2 : ¬ (p ∣ s + 1) := fun h => hnotboth ⟨h1, h⟩
    have hcop : Nat.Coprime (p ^ k) (s + 1) :=
      (hp.coprime_iff_not_dvd.mpr h2).pow_left k
    have hdvd1 : p ^ k ∣ s - 1 := hcop.dvd_of_dvd_mul_right hdvd
    left
    have h0 : ((s - 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
    rw [Nat.cast_sub hs1, ZMod.natCast_zmod_val, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  · have hcop : Nat.Coprime (p ^ k) (s - 1) :=
      (hp.coprime_iff_not_dvd.mpr h1).pow_left k
    have hdvd2 : p ^ k ∣ s + 1 := hcop.dvd_of_dvd_mul_left hdvd
    right
    have h0 : ((s + 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c6e9da0bd695e88719649144ce29be28f4f890c/reductions/Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H3.R1.H3.R2.lean#L37-L40 (via LTS Wiki)
private theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

-- Adapted from: https://github.com/lefttosolve2/open-math-agents/blob/5c6e9da0bd695e88719649144ce29be28f4f890c/reductions/mo-452005.R1.lean#L116-L144 (via LTS Wiki)
/-- Divisibility by an odd prime power is equivalent to exact order modulo that prime power. -/
theorem odd_prime_pow_dvd_pow_two_add_one_iff_order {p j a n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j) :
    p ^ j ∣ a ^ (2 ^ n) + 1 ↔ orderOf (a : ZMod (p ^ j)) = 2 ^ (n + 1) := by
  have hpgt : 2 < p := by
    have := hp.two_le
    omega
  have hpow : p ≤ p ^ j := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj
  letI : Fact (2 < p ^ j) := ⟨hpgt.trans_le hpow⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [dvd_pow_add_one_iff]
  constructor
  · intro h
    apply orderOf_eq_prime_pow
    · rw [h]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, h, neg_one_sq]
  · intro h
    have hsq : ((a : ZMod (p ^ j)) ^ (2 ^ n)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← h, pow_orderOf_eq_one]
    apply (sq_eq_one_odd_prime_pow hp hp2 hj _ hsq).resolve_left
    intro hhalf
    have hdiv := orderOf_dvd_of_pow_eq_one hhalf
    rw [h] at hdiv
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) n) hdiv
    rw [pow_succ] at hle
    omega

/-- For an odd modulus, check the exact order at each full prime-power factor.
The criterion holds for arbitrary natural bases. -/
theorem odd_dvd_pow_two_add_one_iff_orders {D a n : ℕ} (hD : 1 < D) (hodd : Odd D) :
    D ∣ a ^ (2 ^ n) + 1 ↔ ∀ p ∈ D.primeFactors,
      orderOf (a : ZMod (p ^ D.factorization p)) = 2 ^ (n + 1) := by
  have localCriterion (p : ℕ) (hp : p ∈ D.primeFactors) :
      p ^ D.factorization p ∣ a ^ (2 ^ n) + 1 ↔
        orderOf (a : ZMod (p ^ D.factorization p)) = 2 ^ (n + 1) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hnonzero : D.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    exact odd_prime_pow_dvd_pow_two_add_one_iff_order hprime hp2 (by omega)
  constructor
  · intro hd p hp
    exact (localCriterion p hp).mp ((Nat.ordProj_dvd D p).trans hd)
  · intro horders
    have hD₀ : D ≠ 0 := by omega
    have hsum : a ^ (2 ^ n) + 1 ≠ 0 := Nat.succ_ne_zero _
    apply (Nat.factorization_le_iff_dvd hD₀ hsum).mp
    intro p
    by_cases hp : p ∈ D.primeFactors
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hsum).mp
        ((localCriterion p hp).mpr (horders p hp))
    · have hzero : D.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      rw [hzero]
      exact Nat.zero_le _

end FermatOrderNote

namespace FermatOrderNote

open scoped BigOperators

private theorem order_eq_two_pow {G : Type*} [Monoid G] (u : G) (n : ℕ)
    (hFull : u ^ ((2 : ℕ) ^ (n + 1)) = 1) (hHalf : u ^ ((2 : ℕ) ^ n) ≠ 1) :
    orderOf u = 2 ^ (n + 1) := by
  obtain ⟨e, he, hOrder⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hFull)
  have heq : e = n + 1 := by
    by_contra hne
    have hdiv : orderOf u ∣ (2 : ℕ) ^ n := by
      rw [hOrder]
      exact pow_dvd_pow _ (by omega)
    exact hHalf (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  rw [hOrder, heq]

/-- At every positive index the modulus 3 F_n has the stated order and exceeds F_n. -/
theorem fermat_order_counterexample (n : ℕ) (hn : 1 ≤ n) :
    orderOf (2 : ZMod (3 * Nat.fermatNumber n)) = 2 ^ (n + 1) ∧
      ¬ (3 * Nat.fermatNumber n) ∣ Nat.fermatNumber n := by
  let F : ℕ := Nat.fermatNumber n
  let D : ℕ := 3 * F
  let X : ℕ := 2 ^ ((2 : ℕ) ^ n)
  change orderOf (2 : ZMod D) = 2 ^ (n + 1) ∧ ¬ D ∣ F
  have hF : 3 ≤ F := Nat.three_le_fermatNumber n
  have hFX : F = X + 1 := rfl
  have h3 : 3 ∣ ∏ i ∈ Finset.range n, Nat.fermatNumber i := by
    rw [← Nat.fermatNumber_zero]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hD : D ∣ Nat.fermatNumber (n + 1) - 2 := by
    change 3 * F ∣ Nat.fermatNumber (n + 1) - 2
    rw [← Nat.prod_fermatNumber, Finset.prod_range_succ]
    exact mul_dvd_mul h3 (dvd_refl F)
  have hDPow : D ∣ 2 ^ ((2 : ℕ) ^ (n + 1)) - 1 := by
    have hexponent : Nat.fermatNumber (n + 1) - 2 = 2 ^ ((2 : ℕ) ^ (n + 1)) - 1 := by
      unfold Nat.fermatNumber
      omega
    rwa [← hexponent]
  have hFull : (2 : ZMod D) ^ ((2 : ℕ) ^ (n + 1)) = 1 := by
    have hpos : 0 < (2 : ℕ) ^ ((2 : ℕ) ^ (n + 1)) := by positivity
    have hmod : 1 ≡ 2 ^ ((2 : ℕ) ^ (n + 1)) [MOD D] :=
      (Nat.modEq_iff_dvd' (show 1 ≤ (2 : ℕ) ^ ((2 : ℕ) ^ (n + 1)) by omega)).mpr hDPow
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ D).mpr hmod
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hcast.symm
  have hHalf : (2 : ZMod D) ^ ((2 : ℕ) ^ n) ≠ 1 := by
    intro heq
    have hcast : (X : ZMod D) = ((1 : ℕ) : ZMod D) := by
      simpa only [X, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq
    have hm : 1 ≡ X [MOD D] := (ZMod.natCast_eq_natCast_iff 1 X D).mp hcast.symm
    have hdivide : F ∣ X - 1 := (dvd_mul_left F 3).trans hm.dvd'
    have hle := Nat.le_of_dvd (show 0 < X - 1 by omega) hdivide
    omega
  refine ⟨order_eq_two_pow (2 : ZMod D) n hFull hHalf, ?_⟩
  intro h
  have hle := Nat.le_of_dvd (show 0 < F by omega) h
  change 3 * F ≤ F at hle
  omega

/-- The order criterion also fails at the odd base 17 with modulus 15. -/
theorem order_counterexample_odd_base :
    orderOf (17 : ZMod 15) = 2 ^ (1 + 1) ∧ ¬ 15 ∣ (17 : ℕ) ^ ((2 : ℕ) ^ 1) + 1 := by
  exact ⟨order_eq_two_pow (17 : ZMod 15) 1 (by decide) (by decide), by decide⟩

end FermatOrderNote
