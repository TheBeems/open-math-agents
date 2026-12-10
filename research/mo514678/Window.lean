import Mathlib

/-!
# Adjacent pairs of opposite values in MathOverflow 514678

The four-term obstruction reduces to a rational-point computation on the
elliptic curve with LMFDB label 15.a6. The five-term construction is a
specialization of the cube-scale bridge in LTS desk note 915338.
-/

namespace MO514678Window

/-- Two square discriminants on `(a, -a, c, -c)` give a rational point
whose first coordinate is a square greater than one. -/
theorem rational_point_of_two_pairs {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hfirst : IsSquare (a ^ 2 - 4 * a * c))
    (hsecond : IsSquare (c ^ 2 - 4 * a * c)) :
    ∃ X Y : ℚ, 1 < X ∧ IsSquare X ∧ Y ^ 2 = X * (X - 1) * (X + 15) := by
  obtain ⟨u, hu⟩ := hfirst.exists_sq
  obtain ⟨v, hv⟩ := hsecond.exists_sq
  have hneg : a * c < 0 := by
    by_contra h
    have hpos : 0 < a * c :=
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (mul_ne_zero ha hc))
    have ha_bound : 4 * (a * c) ≤ a ^ 2 := by nlinarith [sq_nonneg u]
    have hc_bound : 4 * (a * c) ≤ c ^ 2 := by nlinarith [sq_nonneg v]
    have hmul := mul_le_mul ha_bound hc_bound (show 0 ≤ 4 * (a * c) by positivity)
      (sq_nonneg a)
    have hpositive : 0 < (a * c) ^ 2 := by positivity
    nlinarith only [hmul, hpositive]
  let s := u / a
  let t := v / c
  have hs : s ^ 2 - 1 = (-4 * (a * c)) / a ^ 2 := by
    dsimp [s]
    rw [div_pow, ← hu]
    field_simp [ha] <;> ring
  have ht : t ^ 2 - 1 = (-4 * (a * c)) / c ^ 2 := by
    dsimp [t]
    rw [div_pow, ← hv]
    field_simp [hc] <;> ring
  have hlarge : 1 < s ^ 2 := by
    have hratio : 0 < (-4 * (a * c)) / a ^ 2 :=
      div_pos (by linarith only [hneg]) (by positivity)
    linarith only [hs, hratio]
  have hprod : (s ^ 2 - 1) * (t ^ 2 - 1) = 16 := by
    rw [hs, ht]
    field_simp [ha, hc] <;> ring
  have hrel : t ^ 2 * (s ^ 2 - 1) = s ^ 2 + 15 := by
    nlinarith only [hprod]
  refine ⟨s ^ 2, s * t * (s ^ 2 - 1), hlarge, ⟨s, by ring⟩, ?_⟩
  calc
    (s * t * (s ^ 2 - 1)) ^ 2 = s ^ 2 * (s ^ 2 - 1) * (t ^ 2 * (s ^ 2 - 1)) := by ring
    _ = s ^ 2 * (s ^ 2 - 1) * (s ^ 2 + 15) := by rw [hrel]

/-- The rational-point computation needed for the four-term obstruction.
See https://www.lmfdb.org/EllipticCurve/Q/15/a/6 for rank and torsion data. -/
def UniqueLargeAbscissa : Prop :=
  ∀ X Y : ℚ, 1 < X → Y ^ 2 = X * (X - 1) * (X + 15) → X = 5

/-- Given the rational-point computation, two opposite pairs cannot be adjacent. -/
theorem no_adjacent_four (hcurve : UniqueLargeAbscissa) {a c : ℤ}
    (ha : a ≠ 0) (hc : c ≠ 0)
    (hfirst : IsSquare ((-a) ^ 2 - 4 * a * c))
    (hsecond : IsSquare (c ^ 2 - 4 * (-a) * (-c))) : False := by
  have hfirstRat : IsSquare ((a : ℚ) ^ 2 - 4 * a * c) := by
    obtain ⟨u, hu⟩ := hfirst.exists_sq
    refine (isSquare_iff_exists_sq _).mpr ⟨(u : ℚ), ?_⟩
    exact_mod_cast (show a ^ 2 - 4 * a * c = u ^ 2 by
      calc
        a ^ 2 - 4 * a * c = (-a) ^ 2 - 4 * a * c := by ring
        _ = u ^ 2 := hu)
  have hsecondRat : IsSquare ((c : ℚ) ^ 2 - 4 * a * c) := by
    obtain ⟨v, hv⟩ := hsecond.exists_sq
    refine (isSquare_iff_exists_sq _).mpr ⟨(v : ℚ), ?_⟩
    exact_mod_cast (show c ^ 2 - 4 * a * c = v ^ 2 by
      calc
        c ^ 2 - 4 * a * c = c ^ 2 - 4 * (-a) * (-c) := by ring
        _ = v ^ 2 := hv)
  obtain ⟨X, Y, hX, hXsq, hY⟩ :=
    rational_point_of_two_pairs (by exact_mod_cast ha) (by exact_mod_cast hc) hfirstRat hsecondRat
  rw [hcurve X Y hX hY] at hXsq
  have hprime : Nat.Prime 5 := by norm_num
  exact hprime.not_isSquare (Rat.isSquare_ofNat_iff.mp hXsq)

/-- The five terms are `kx³, -kx³, kxy(x-y), ky³, -ky³`, in that order. -/
theorem cube_bridge (k x y : ℤ) :
    IsSquare ((-(k * x ^ 3)) ^ 2 - 4 * (k * x ^ 3) * (k * x * y * (x - y))) ∧
    IsSquare ((k * x * y * (x - y)) ^ 2 - 4 * (-(k * x ^ 3)) * (k * y ^ 3)) ∧
    IsSquare ((k * y ^ 3) ^ 2 - 4 * (k * x * y * (x - y)) * (-(k * y ^ 3))) := by
  refine ⟨⟨k * x ^ 2 * (x - 2 * y), ?_⟩, ⟨k * x * y * (x + y), ?_⟩,
    ⟨k * y ^ 2 * (2 * x - y), ?_⟩⟩ <;> ring

end MO514678Window

#print axioms MO514678Window.rational_point_of_two_pairs
#print axioms MO514678Window.no_adjacent_four
#print axioms MO514678Window.cube_bridge
