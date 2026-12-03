import OMAReductions.R_oeis_a033502_R1

-- Step oeis-a033502.R1.H2: hypothesis H2 of reduction oeis-a033502.R1
-- Credit: @TheBeems
-- H2 := ∃ B : ℕ, ∀ T ≥ B, 2 * ((Finset.range (T ^ 5)).filter fun n =>     ∃ p e : ℕ, 2 ≤ p ∧ 5 ≤ e ∧       (p^e = 6 * (14*n+13) + 1 ∨ p^e = 12 * (14*n+13) + 1 ∨         p^e = 18 * (14*n+13) + 1)).card ≤ T ^ 2

open Finset

private theorem exponential_bound (k : ℕ) (hk : 100 ≤ k) :
    252 * 32 ^ 5 * (k + 1) ^ 5 < (2 : ℕ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hscaled : (8 * (k + 2)) ^ 5 ≤ (9 * (k + 1)) ^ 5 :=
      Nat.pow_le_pow_left (by omega) 5
    rw [Nat.mul_pow, Nat.mul_pow] at hscaled
    change 32768 * (k + 2) ^ 5 ≤ 59049 * (k + 1) ^ 5 at hscaled
    have hstep : (k + 2) ^ 5 ≤ 2 * (k + 1) ^ 5 := by omega
    calc
      252 * 32 ^ 5 * (k + 1 + 1) ^ 5 ≤ 252 * 32 ^ 5 * (2 * (k + 1) ^ 5) :=
        Nat.mul_le_mul_left _ hstep
      _ = (252 * 32 ^ 5 * (k + 1) ^ 5) * 2 := by ac_rfl
      _ < 2 ^ k * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm

private theorem power_witness_bounds {T n p e : ℕ} (hT : 3200 ≤ T) (hn : n < T ^ 5)
    (hp : 2 ≤ p) (he : 5 ≤ e)
    (hform : p ^ e = 6 * (14 * n + 13) + 1 ∨ p ^ e = 12 * (14 * n + 13) + 1 ∨
      p ^ e = 18 * (14 * n + 13) + 1) :
    p < 4 * T ∧ e < T / 32 := by
  have hpower : p ^ e ≤ 252 * T ^ 5 := by rcases hform with h | h | h <;> omega
  constructor
  · by_contra hpT
    have hbase : 4 * T ≤ p := by omega
    have hraised := (Nat.pow_le_pow_left hbase 5).trans
      ((Nat.pow_le_pow_right (by omega : 0 < p) he).trans hpower)
    rw [Nat.mul_pow] at hraised
    change 1024 * T ^ 5 ≤ 252 * T ^ 5 at hraised
    have hpositive : 0 < T ^ 5 := Nat.pow_pos_iff.mpr (Or.inl (by omega))
    omega
  · have hsize : T ≤ 32 * (T / 32 + 1) := by omega
    have hscale := Nat.mul_le_mul_left 252 (Nat.pow_le_pow_left hsize 5)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at hscale
    have hexp : p ^ e < 2 ^ (T / 32) :=
      hpower.trans_lt (hscale.trans_lt (exponential_bound _ (by omega)))
    by_contra heT
    have hcut : T / 32 ≤ e := by omega
    exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide) hcut).trans
      (Nat.pow_le_pow_left hp e))) hexp

private def recover_index (w : ℕ × ℕ × ℕ) : ℕ :=
  match w.2.2 with
  | 0 => (w.1 ^ w.2.1 - 79) / 84
  | 1 => (w.1 ^ w.2.1 - 157) / 168
  | _ => (w.1 ^ w.2.1 - 235) / 252

theorem OMA.solution : OMA.R_oeis_a033502_R1.H2 := by
  classical
  refine ⟨3200, ?_⟩
  intro T hT
  let bad := (range (T ^ 5)).filter fun n => ∃ p e : ℕ, 2 ≤ p ∧ 5 ≤ e ∧
    (p ^ e = 6 * (14 * n + 13) + 1 ∨ p ^ e = 12 * (14 * n + 13) + 1 ∨
      p ^ e = 18 * (14 * n + 13) + 1)
  let witnesses := (range (4 * T)).product ((range (T / 32)).product (range 3))
  change 2 * bad.card ≤ T ^ 2
  have hsubset : bad ⊆ witnesses.image recover_index := by
    intro n hn
    have ⟨hrange, hex⟩ := mem_filter.mp hn
    obtain ⟨p, e, hp, he, hform⟩ := hex
    have ⟨hpT, heT⟩ := power_witness_bounds hT (mem_range.mp hrange) hp he hform
    have hwitness (j : ℕ) (hj : j < 3) : (p, e, j) ∈ witnesses := by
      simp [witnesses, hpT, heT, hj]
    apply mem_image.mpr
    rcases hform with h | h | h
    · refine ⟨(p, e, 0), hwitness 0 (by decide), ?_⟩
      simp only [recover_index]
      omega
    · refine ⟨(p, e, 1), hwitness 1 (by decide), ?_⟩
      simp only [recover_index]
      omega
    · refine ⟨(p, e, 2), hwitness 2 (by decide), ?_⟩
      simp only [recover_index]
      omega
  have hcount : bad.card ≤ (4 * T) * (T / 32) * 3 := by
    calc
      bad.card ≤ (witnesses.image recover_index).card := card_le_card hsubset
      _ ≤ witnesses.card := card_image_le
      _ = (4 * T) * (T / 32) * 3 := by simp [witnesses, mul_assoc]
  have hlinear : 24 * (T / 32) ≤ T := by omega
  calc
    2 * bad.card ≤ 2 * ((4 * T) * (T / 32) * 3) := Nat.mul_le_mul_left 2 hcount
    _ = T * (24 * (T / 32)) := by
      rw [show (24 : ℕ) = 2 * 4 * 3 by decide]
      ac_rfl
    _ ≤ T * T := Nat.mul_le_mul_left T hlinear
    _ = T ^ 2 := (Nat.pow_two T).symm
