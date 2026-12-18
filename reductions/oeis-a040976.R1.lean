import OMAStatements.S_oeis_a040976

-- Credit: @TheBeems
-- Indexed twin-prime correspondence via Nat.nth_count from desk #580374.
namespace OMA.R_oeis_a040976_R1

-- The following lemma is due to @Alewawa.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fe3f990541c58ce06db00c43a81db6f3f8da91d/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- Joint lower bound with neither endpoint assumed prime.
def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧ ∃ A : Finset ℕ,
    7 * X < (Nat.log 2 X + 1) ^ 2 * A.card ∧
    ∀ v ∈ A, X ≤ v ∧ v < 2 * X ∧
      v < v.minFac ^ 3 ∧ v + 2 < (v + 2).minFac ^ 3

-- Upper bounds on lower endpoints with an ordered factorization
-- on the left (H2) or right (H3). Either cover may overcount.
def H2 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ P : Finset ℕ,
    2 * ((Nat.log 2 X + 1) ^ 2 * P.card) ≤ 7 * X ∧
    ∀ v a b : ℕ, X ≤ v → v < 2 * X → a.Prime → b.Prime → a ≤ b →
      v = a * b → v < a ^ 3 → v + 2 < (v + 2).minFac ^ 3 → v ∈ P

def H3 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ Q : Finset ℕ,
    2 * ((Nat.log 2 X + 1) ^ 2 * Q.card) ≤ 7 * X ∧
    ∀ v a b : ℕ, X ≤ v → v < 2 * X → a.Prime → b.Prime → a ≤ b →
      v + 2 = a * b → v + 2 < a ^ 3 → v < v.minFac ^ 3 → v ∈ Q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a040976.main := by
  intro h1 h2 h3
  change Set.Infinite {n : ℕ | Nat.Prime (Nat.nth Nat.Prime n - 2)}
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image (Nat.nth Nat.Prime)).bddAbove
  have bound : ∀ p : ℕ, p.Prime → (p - 2).Prime → p ≤ B := by
    intro p hp ht
    apply hB
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    change (Nat.nth Nat.Prime (Nat.count Nat.Prime p) - 2).Prime
    rw [Nat.nth_count hp]
    exact ht
  obtain ⟨L, hl⟩ := h2
  obtain ⟨R, hr⟩ := h3
  obtain ⟨X, hx, A, ha, hs⟩ := h1 (B + L + R + 3)
  obtain ⟨P, hp, hP⟩ := hl X (by omega)
  obtain ⟨Q, hq, hQ⟩ := hr X (by omega)
  have hsub : A ⊆ P ∪ Q := by
    intro v hv
    obtain ⟨h, u, f, g⟩ := hs v hv
    by_cases hpr : v.Prime
    · have hcomp : ¬ (v + 2).Prime := by
        intro ht
        have := bound (v + 2) ht (by simpa using hpr)
        omega
      obtain ⟨b, hb, ho, he⟩ := semiprime_of_rough_composite (by omega) hcomp g
      exact Finset.mem_union.mpr (Or.inr
        (hQ v (v + 2).minFac b h u (Nat.minFac_prime (by omega)) hb ho he g f))
    · obtain ⟨b, hb, ho, he⟩ := semiprime_of_rough_composite (by omega) hpr f
      exact Finset.mem_union.mpr (Or.inl
        (hP v v.minFac b h u (Nat.minFac_prime (by omega)) hb ho he f g))
  have hc : A.card ≤ P.card + Q.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le P Q)
  have hm := Nat.mul_le_mul_left ((Nat.log 2 X + 1) ^ 2) hc
  rw [Nat.mul_add] at hm
  omega

end OMA.R_oeis_a040976_R1
