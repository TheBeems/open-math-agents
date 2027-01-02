import OMAStatements.S_lieb_simon_monotonicity_electronic_energy
import Mathlib
-- Reduction lieb-simon-monotonicity-electronic-energy.R2
-- Credit: @TheBeems

namespace OMA.R_lieb_simon_monotonicity_electronic_energy_R2
open OMA.S_lieb_simon_monotonicity_electronic_energy
open scoped BigOperators

/- At a maximizer of the tilted graph every outgoing secant has negative
slope bounded away from zero. Semiconcavity propagates this strict sign
to all secants in a short interval on the right. -/
private theorem compare_graph (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ x y z : ℝ, a ≤ x → x < y → y < z → z ≤ b →
      (f z - f y)*(y-x) ≤ (z-y)*((f y-f x)+C*(z-x)*(y-x)))
    (hr : ∀ q : ℚ, 0 < (q : ℝ) → ∀ u : ℝ, (q : ℝ) < u →
      ∃ z : ℝ, (q : ℝ) < z ∧ z < u ∧ f q ≤ f z) : f a ≤ f b := by
  by_contra! h
  let m := (f a - f b)/(2*(b-a))
  have hd : 0 < b-a := sub_pos.mpr hab
  have hm : 0 < m := div_pos (sub_pos.mpr h) (by positivity)
  have he : m*(2*(b-a)) = f a-f b := div_mul_cancel₀ _ (by positivity)
  have ht : f b+m*b < f a+m*a := by nlinarith
  have hcont : ContinuousOn (fun t => f t + m*t) (Set.Icc a b) :=
    hc.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hcont
  have top : ∀ y ∈ Set.Icc a b, f y + m*y ≤ f x + m*x := fun _ hy => hmax hy
  have hxb : x < b := by
    rcases hx.2.eq_or_lt with e | lt
    · subst x
      exact (ht.not_ge (top a ⟨le_rfl,hab.le⟩)).elim
    · exact lt
  let u := min b (x+m/(C+1))
  have hxu : x < u := lt_min hxb (lt_add_of_pos_right _ (by positivity))
  obtain ⟨q,hxq,hqu⟩ := exists_rat_btwn hxu
  obtain ⟨z,hqz,hzu,hval⟩ := hr q ((ha.trans_le hx.1).trans hxq) u hqu
  have hzb : z ≤ b := hzu.le.trans (min_le_left _ _)
  have hcz : C*(z-x) < m := by
    have hu : z < x+m/(C+1) := hzu.trans_le (min_le_right _ _)
    have hw := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp
      (show z-x < m/(C+1) by linarith)
    nlinarith only [hw,hxq,hqz]
  have hq := top q ⟨hx.1.trans hxq.le,hqz.le.trans hzb⟩
  have hn : (f q-f x)+C*(z-x)*(q-x) < 0 := by
    nlinarith only [hq,mul_lt_mul_of_pos_right hcz (sub_pos.mpr hxq)]
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr hqz) hn).not_ge
    ((mul_nonneg (sub_nonneg.mpr hval) (sub_nonneg.mpr hxq.le)).trans
      (hs x q z hx.1 hxq hqz hzb))

/- Compact semiconcavity, a regularity question independent of the sign
of the first variation. Uniform dilation suggests studying t² f(t)
as a lower envelope of affine functions. -/
def H1 : Prop :=
  ∀ (M : ℕ) (z : Fin M → ℕ) (R : Fin M → E3), 2 ≤ M → (∀ j, 1 ≤ z j) → Function.Injective R →
    let f := fun t : ℝ => groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) (t • R)
    ∀ a b : ℝ, 0 < a → a < b → ContinuousOn f (Set.Icc a b) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z : ℝ, a ≤ x → x < y → y < z → z ≤ b →
        (f z - f y)*(y-x) ≤ (z-y)*((f y-f x)+C*(z-x)*(y-x))

/- Only a sequence of nondecreasing returns at each rational base scale. -/
def H2 : Prop :=
  ∀ (M : ℕ) (z : Fin M → ℕ) (R : Fin M → E3), 2 ≤ M → (∀ j, 1 ≤ z j) → Function.Injective R →
    let f := fun t : ℝ => groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) (t • R)
    ∀ q : ℚ, 0 < (q : ℝ) → ∀ u : ℝ, (q : ℝ) < u →
      ∃ w : ℝ, (q : ℝ) < w ∧ w < u ∧ f q ≤ f w

theorem main : H1 → H2 → type_of% @OMA.S_lieb_simon_monotonicity_electronic_energy.main := by
  intro reg ret M z R hM hz hR a b ha hab
  rcases hab.eq_or_lt with e | lt
  · subst b
    exact le_rfl
  obtain ⟨hc,C,hC,hs⟩ := reg M z R hM hz hR a b ha lt
  exact compare_graph _ a b ha lt hc C hC hs (ret M z R hM hz hR)

end OMA.R_lieb_simon_monotonicity_electronic_energy_R2
