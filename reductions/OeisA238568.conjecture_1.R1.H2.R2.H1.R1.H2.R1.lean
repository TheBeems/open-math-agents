import OMAReductions.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1
import Mathlib

-- Reduction OeisA238568.conjecture_1.R1.H2.R2.H1.R1.H2.R1
-- Credit: @TheBeems
-- A plateau of length L contributes L copies in the raw sum
-- and exactly L-1 in the local correction.

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1
open Finset ArithmeticFunction

private theorem splitMass (f : ℕ → ℕ) (hf : Antitone f) (w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Ico 1 N, w (f i)) =
      (∑ m ∈ (Ico 1 N).image f, w m) +
      ∑ i ∈ Ico 1 N, if 1 < i ∧ f (i-1) = f i then w (f i) else 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · have cut : Ico 1 (n+1) = insert n (Ico 1 n) := by
        ext i
        simp only [mem_Ico, mem_insert]
        omega
      have fresh : n ∉ Ico 1 n := by simp
      have seen : f n ∈ (Ico 1 n).image f ↔ 1 < n ∧ f (n-1) = f n := by
        constructor
        · intro h
          obtain ⟨i,hi,e⟩ := mem_image.mp h
          obtain ⟨l,r⟩ := mem_Ico.mp hi
          exact ⟨by omega, le_antisymm
            ((hf (show i ≤ n-1 by omega)).trans_eq e) (hf (by omega))⟩
        · rintro ⟨h,e⟩
          exact mem_image.mpr ⟨n-1,mem_Ico.mpr ⟨by omega,by omega⟩,e⟩
      rw [cut, sum_insert fresh, image_insert, sum_insert fresh, ih]
      by_cases old : f n ∈ (Ico 1 n).image f
      · rw [insert_eq_of_mem old, if_pos (seen.mp old)]
        ring
      · rw [sum_insert old, if_neg (mt seen.mpr old)]
        ring
    · have : n = 0 := by omega
      subst n
      simp

def H1 : Prop :=
  ∀ n : ℕ, 360 < n → (n : ℝ) / 3 <
    ∑ k ∈ Ico 1 n, vonMangoldt (n^2 - Nat.primeCounting (k*n))

def H2 : Prop :=
  ∀ n : ℕ, 360 < n →
    let f := fun k : ℕ => n^2 - Nat.primeCounting (k*n)
    (∑ k ∈ Ico 1 n, if 1 < k ∧ f (k-1) = f k then vonMangoldt (f k) else 0) ≤ (n : ℝ) / 12

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1.H2 := by
  intro raw repeatBound n hn
  let f := fun k : ℕ => n^2 - Nat.primeCounting (k*n)
  have mono : Antitone f := by
    intro i j h
    exact Nat.sub_le_sub_left (Nat.monotone_primeCounting (Nat.mul_le_mul_right n h)) _
  have e := splitMass f mono vonMangoldt n
  have h := raw n hn
  change (n : ℝ) / 3 < ∑ k ∈ Ico 1 n, vonMangoldt (f k) at h
  rw [e] at h
  have r := repeatBound n hn
  change (∑ k ∈ Ico 1 n, if 1 < k ∧ f (k-1) = f k then vonMangoldt (f k) else 0) ≤
    (n : ℝ) / 12 at r
  change (n : ℝ) / 4 < ∑ m ∈ (Ico 1 n).image f, vonMangoldt m
  linarith

end OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1
