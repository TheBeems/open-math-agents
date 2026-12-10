import OMAReductions.R_oeis_a081169_R1_H1_R1

-- Credit: @TheBeems
-- Related positive 3x+1 residue tables: https://arxiv.org/abs/1504.00212

namespace OMA.A081169ResidueDescent

open OMA.S_oeis_a081169

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8afc68ee6b7388896b1fbd38af488f94e47dad09/reductions/oeis-a081169.R1.H1.R1.lean
private def residues : List ℕ :=
  [25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065,
   2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333,
   3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641,
   4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433,
   6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961]

-- Adapted to tmap from the affine halving argument in the following declaration.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.lean#L58-L68 (via LTS Wiki)
private theorem affine_even {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    tmap (a * q + b) = (a / 2) * q + b / 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u := ⟨a / 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = 2 * v := ⟨b / 2, by omega⟩
  have hfactor : 2 * u * q + 2 * v = 2 * (u * q + v) := by ring
  have heven : (2 * u * q + 2 * v) % 2 = 0 := by rw [hfactor]; omega
  rw [tmap, if_pos heven, hfactor,
    Nat.mul_div_cancel_left (u * q + v) (by decide : 0 < 2),
    Nat.mul_div_cancel_left u (by decide : 0 < 2),
    Nat.mul_div_cancel_left v (by decide : 0 < 2)]

private theorem affine_odd {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    tmap (a * q + b) = (3 * a) * q + (3 * b - 1) := by
  have hodd : (a * q + b) % 2 ≠ 0 := by
    rw [Nat.add_mod, Nat.mul_mod, ha]
    simp [hb]
  rw [tmap, if_neg hodd, Nat.mul_add, Nat.mul_assoc]
  omega

-- A successful computation gives coefficients for every choice of the quotient.
private def propagate : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
      if a % 2 = 0 then
        if b % 2 = 0 then propagate k (a / 2) (b / 2)
        else propagate k (3 * a) (3 * b - 1)
      else none

private theorem propagate_sound (k a b A B q : ℕ)
    (h : propagate k a b = some (A, B)) :
    (tmap^[k]) (a * q + b) = A * q + B := by
  induction k generalizing a b with
  | zero =>
      change some (a, b) = some (A, B) at h
      obtain ⟨ha, hb⟩ := Prod.mk.inj (Option.some.inj h)
      subst A
      subst B
      rfl
  | succ k ih =>
      by_cases ha : a % 2 = 0
      · by_cases hb : b % 2 = 0
        · simp only [propagate, if_pos ha, if_pos hb] at h
          rw [Function.iterate_succ_apply, affine_even ha hb]
          exact ih (a / 2) (b / 2) h
        · simp only [propagate, if_pos ha, if_neg hb] at h
          rw [Function.iterate_succ_apply, affine_odd ha hb]
          exact ih (3 * a) (3 * b - 1) h
      · simp [propagate, ha] at h

private def descendsIn (k r : ℕ) : Bool :=
  match propagate k 8192 r with
  | some (a, b) => decide (a ≤ 8192 ∧ b < r)
  | none => false

private theorem descendsIn_sound {k r : ℕ} (h : descendsIn k r = true) (q : ℕ) :
    (tmap^[k]) (8192 * q + r) < 8192 * q + r := by
  cases hcoeff : propagate k 8192 r with
  | none => simp [descendsIn, hcoeff] at h
  | some p =>
      obtain ⟨a, b⟩ := p
      have hbounds : a ≤ 8192 ∧ b < r := by
        simpa [descendsIn, hcoeff] using h
      rw [propagate_sound k 8192 r a b q hcoeff]
      exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hbounds.1) hbounds.2

private def certificate (r : ℕ) : Bool :=
  descendsIn 16 r || (descendsIn 19 r || descendsIn 21 r)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
private theorem all_certified : residues.all certificate = true := by
  decide +kernel

private theorem class_descent {r : ℕ} (hr : r ∈ residues) (q : ℕ) :
    ∃ k : ℕ, (tmap^[k]) (8192 * q + r) < 8192 * q + r := by
  have h := List.all_eq_true.mp all_certified r hr
  have hcases : descendsIn 16 r = true ∨ descendsIn 19 r = true ∨
      descendsIn 21 r = true := by
    simpa only [certificate, Bool.or_eq_true_iff] using h
  rcases hcases with h16 | h19 | h21
  · exact ⟨16, descendsIn_sound h16 q⟩
  · exact ⟨19, descendsIn_sound h19 q⟩
  · exact ⟨21, descendsIn_sound h21 q⟩

theorem result : OMA.R_oeis_a081169_R1_H1_R1.H1 := by
  intro y _ _ _ hy
  change y % 8192 ∈ residues at hy
  obtain ⟨k, hk⟩ := class_descent hy (y / 8192)
  exact ⟨k, by simpa only [Nat.div_add_mod] using hk⟩

end OMA.A081169ResidueDescent

theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1.H1 := by
  exact OMA.A081169ResidueDescent.result
