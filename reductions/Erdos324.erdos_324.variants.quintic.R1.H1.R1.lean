import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1
import Mathlib

/-!
For a prime `p` with `5 ∤ p - 1`, the exponent of `p` in a fifth-power
difference with gap `h` is the exponent in `h` plus a multiple of four,
with a possible extra one at `p = 5`. For square `h*k`, the exponents in
the two gaps have equal parity. An equality of differences therefore forces
the two extra terms equal and the gap exponents congruent modulo four.

The valuation observation for `p ≠ 5` was recorded by @ehsanmok in the
Left to Solve brief. The proof below also handles `p = 5`.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1

private theorem fifth_power_injective (p : ℕ) [Fact p.Prime]
    (hc : Nat.Coprime 5 (p - 1)) : Function.Injective (fun a : ZMod p => a ^ 5) := by
  intro a b hab
  change a ^ 5 = b ^ 5 at hab
  by_cases hb : b = 0
  · subst b
    by_contra ha
    exact pow_ne_zero 5 ha (by simpa using hab)
  have hr : (a / b) ^ 5 = 1 := by
    rw [div_pow, hab, div_self (pow_ne_zero 5 hb)]
  have hr0 : a / b ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have hd5 : orderOf (a / b) ∣ 5 := orderOf_dvd_of_pow_eq_one hr
  have hdp : orderOf (a / b) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hr0
  have hone : orderOf (a / b) = 1 := Nat.eq_one_of_dvd_coprimes hc hd5 hdp
  exact (div_eq_one_iff_eq hb).mp (orderOf_eq_one_iff.mp hone)

/-- A primitive fifth cyclotomic factor has valuation at most one at these primes. -/
private theorem primitive_factorization (p a b f : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime 5 (p - 1)) (hab : Nat.Coprime a b)
    (hf : f = 5 * a^4 + 10 * a^3 * b + 10 * a^2 * b^2 + 5 * a * b^3 + b^4) :
    f.factorization p ≤ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hpb : p ∣ b
  · have hpa : ¬ p ∣ a := by
      intro ha
      have h := Nat.dvd_gcd ha hpb
      rw [hab.gcd_eq_one] at h
      exact hp.not_dvd_one h
    by_cases h5 : p = 5
    · subst p
      obtain ⟨c, hc'⟩ := hpb
      let w := a^4 + 10 * a^3 * c + 50 * a^2 * c^2 + 125 * a * c^3 + 125 * c^4
      have hfw : f = 5 * w := by
        rw [hf, hc']
        dsimp only [w]
        ring
      have hw : ¬ 5 ∣ w := by
        intro h
        have hcast : (w : ZMod 5) = (a : ZMod 5)^4 := by
          dsimp only [w]
          push_cast
          have h10 : (10 : ZMod 5) = 0 := by
            simpa only [Nat.cast_ofNat] using
              (ZMod.natCast_eq_zero_iff 10 5).mpr (by decide : 5 ∣ 10)
          have h50 : (50 : ZMod 5) = 0 := by
            simpa only [Nat.cast_ofNat] using
              (ZMod.natCast_eq_zero_iff 50 5).mpr (by decide : 5 ∣ 50)
          have h125 : (125 : ZMod 5) = 0 := by
            simpa only [Nat.cast_ofNat] using
              (ZMod.natCast_eq_zero_iff 125 5).mpr (by decide : 5 ∣ 125)
          simp [h10, h50, h125]
        have ha : (a : ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a 5).mp hpa
        exact (pow_ne_zero 4 ha) (hcast.symm.trans ((ZMod.natCast_eq_zero_iff w 5).mpr h))
      have hw0 : w ≠ 0 := by
        intro h
        apply hw
        rw [h]
        exact dvd_zero _
      simpa only [hfw, Nat.factorization_mul (by decide : (5 : ℕ) ≠ 0) hw0, Finsupp.add_apply,
        (by decide : Nat.Prime 5).factorization_self, Nat.factorization_eq_zero_of_not_dvd hw,
        add_zero] using (le_rfl : (1 : ℕ) ≤ 1)
    · have hfive : (5 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with hp1 | hp5
        · exact hp.ne_one hp1
        · exact h5 hp5
      have hpa0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
      have hpb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
      have hf0 : ¬ p ∣ f := by
        intro h
        have hcast : (f : ZMod p) = (5 : ZMod p) * (a : ZMod p)^4 := by
          rw [hf]
          push_cast
          simp [hpb0]
        exact (mul_ne_zero hfive (pow_ne_zero 4 hpa0))
          (hcast.symm.trans ((ZMod.natCast_eq_zero_iff f p).mpr h))
      simp [Nat.factorization_eq_zero_of_not_dvd hf0]
  · have hf0 : ¬ p ∣ f := by
      intro h
      have heq : ((a : ZMod p) + (b : ZMod p))^5 - (a : ZMod p)^5 =
          (b : ZMod p) * (f : ZMod p) := by
        rw [hf]
        push_cast
        ring
      rw [(ZMod.natCast_eq_zero_iff f p).mpr h, mul_zero, sub_eq_zero] at heq
      have hsum : (a : ZMod p) + (b : ZMod p) = (a : ZMod p) :=
        fifth_power_injective p hc heq
      have hb0 : (b : ZMod p) = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
      exact hpb ((ZMod.natCast_eq_zero_iff b p).mp hb0)
    simp [Nat.factorization_eq_zero_of_not_dvd hf0]

private theorem gap_factorization (p x h : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime 5 (p - 1)) (hh : 0 < h) :
    ∃ e : ℕ, e ≤ 1 ∧ ((x+h)^5 - x^5).factorization p =
      h.factorization p + 4 * (x.gcd h).factorization p + e := by
  let d := x.gcd h
  let a := x / d
  let b := h / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hh
  have hxa : x = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x h)).symm
  have hhb : h = d * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x h)).symm
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hhb, hb0, mul_zero] at hh
    exact Nat.lt_irrefl 0 hh
  let f := 5 * a^4 + 10 * a^3 * b + 10 * a^2 * b^2 + 5 * a * b^3 + b^4
  have hf : 0 < f := by dsimp only [f]; positivity
  have hscaled : (x+h)^5 - x^5 = d^5 * (b*f) := by
    have heq : (x+h)^5 = x^5 + d^5 * (b*f) := by
      rw [hxa, hhb]
      dsimp only [f]
      ring
    omega
  have hdiff : ((x+h)^5 - x^5).factorization p =
      5 * d.factorization p + (b.factorization p + f.factorization p) := by
    rw [hscaled, Nat.factorization_mul (pow_ne_zero _ hd.ne') (mul_ne_zero hb.ne' hf.ne'),
      Nat.factorization_pow, Nat.factorization_mul hb.ne' hf.ne']
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
  have hgap : h.factorization p = d.factorization p + b.factorization p := by
    rw [hhb, Nat.factorization_mul hd.ne' hb.ne', Finsupp.add_apply]
  refine ⟨f.factorization p, primitive_factorization p a b f hp hc hab rfl, ?_⟩
  change ((x+h)^5 - x^5).factorization p = h.factorization p + 4 * d.factorization p +
    f.factorization p
  omega

private theorem compatible_exponents (h k m x y : ℤ) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m^2 = h*k)
    (heq : (x+h)^5 - x^5 = (y+k)^5 - y^5) :
    ∀ p : ℕ, p.Prime → ¬ 5 ∣ p - 1 → h.toNat.factorization p % 4 = k.toNat.factorization p % 4 := by
  intro p hp hp5
  have hcop : Nat.Coprime 5 (p - 1) := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hp5
  let hn := h.toNat
  let kn := k.toNat
  let xn := x.toNat
  let yn := y.toNat
  have ht : (hn : ℤ) = h := Int.toNat_of_nonneg hh.le
  have kt : (kn : ℤ) = k := Int.toNat_of_nonneg hk.le
  have xt : (xn : ℤ) = x := Int.toNat_of_nonneg hx
  have yt : (yn : ℤ) = y := Int.toNat_of_nonneg hy
  have hnp : 0 < hn := by exact_mod_cast (show (0 : ℤ) < hn by rw [ht]; exact hh)
  have knp : 0 < kn := by exact_mod_cast (show (0 : ℤ) < kn by rw [kt]; exact hk)
  have heqN : (xn+hn)^5 + yn^5 = (yn+kn)^5 + xn^5 := by
    exact_mod_cast (show ((xn : ℤ)+(hn : ℤ))^5 + (yn : ℤ)^5 =
      ((yn : ℤ)+(kn : ℤ))^5 + (xn : ℤ)^5 by
        rw [xt, yt, ht, kt]
        omega)
  have hdiff : (xn+hn)^5 - xn^5 = (yn+kn)^5 - yn^5 := by omega
  have hmN : m.natAbs ^ 2 = hn * kn := by
    exact_mod_cast (show ((m.natAbs : ℕ) : ℤ)^2 = (hn : ℤ)*(kn : ℤ) by
      rw [Int.natCast_natAbs, sq_abs, ht, kt]
      exact hm)
  have hparity : hn.factorization p + kn.factorization p = 2 * m.natAbs.factorization p := by
    have h := congrArg (fun z : ℕ => z.factorization p) hmN.symm
    simpa only [Nat.factorization_pow, Nat.factorization_mul hnp.ne' knp.ne', Finsupp.add_apply,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using h
  obtain ⟨ex, hex, hvx⟩ := gap_factorization p xn hn hp hcop hnp
  obtain ⟨ey, hey, hvy⟩ := gap_factorization p yn kn hp hcop knp
  rw [hdiff] at hvx
  have he : ex = ey := by omega
  change hn.factorization p % 4 = kn.factorization p % 4
  omega

/-- For gaps prime to five, use the necessary conditions on all prime exponents. -/
def H1 : Prop :=
  ∀ h k m x y : ℤ, 0 < k → k < h → (h : ZMod 5) = k → ¬ (5 : ℤ) ∣ h →
    0 ≤ x → x+h < y → m^2 = h*k → 5 * ((x+h)^2 + x^2) ≤ h^5 - k^5 →
    (∀ p : ℕ, p.Prime → ¬ 5 ∣ p - 1 → h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    (x+h)^5 - x^5 ≠ (y+k)^5 - y^5

/-- For gaps divisible by five, the same constraints include the five-adic exponent. -/
def H2 : Prop :=
  ∀ h k m x y : ℤ, 0 < k → k < h → (h : ZMod 5) = k → (5 : ℤ) ∣ h →
    0 ≤ x → x+h < y → m^2 = h*k → 5 * ((x+h)^2 + x^2) ≤ h^5 - k^5 →
    (∀ p : ℕ, p.Prime → ¬ 5 ∣ p - 1 → h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    (x+h)^5 - x^5 ≠ (y+k)^5 - y^5

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1.H1 := by
  intro h1 h2 h k m x y hk hkh hmod hx hxy hm hbound heq
  have hv := compatible_exponents h k m x y (by omega) hk hx (by omega) hm heq
  by_cases h5 : (5 : ℤ) ∣ h
  · exact h2 h k m x y hk hkh hmod h5 hx hxy hm hbound hv heq
  · exact h1 h k m x y hk hkh hmod h5 hx hxy hm hbound hv heq

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1
