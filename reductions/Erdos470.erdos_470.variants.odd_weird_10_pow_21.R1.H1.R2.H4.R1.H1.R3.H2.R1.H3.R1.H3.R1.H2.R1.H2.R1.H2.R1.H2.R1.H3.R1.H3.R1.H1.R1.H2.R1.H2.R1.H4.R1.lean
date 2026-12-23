import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1
-- Credit: @TheBeems

/-!
For the given branch of the odd weird number search (Fang, arXiv:2207.12906),
separate divisor spacing from the small positive abundance problem.
The six smallest divisors cover the interval [19,41] by distinct subset sums.
If the sum of the earlier divisors is at least a+37 at each subsequent a,
the current interval and its translate by a overlap or are adjacent.
This leaves a margin of 19 at each end. H1 asks for these spacing conditions.
H2 excludes positive excesses below 19 for primitive abundant candidates.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

lemma seed_interval (t : ℕ) (hl : 19 ≤ t) (hu : t ≤ 41) :
    ∃ T ⊆ ({1, 3, 7, 9, 19, 21} : Finset ℕ), ∑ x ∈ T, x = t := by
  interval_cases t
  · exact ⟨{3, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{3, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 19}, by decide, by decide⟩
  · exact ⟨{3, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 21}, by decide, by decide⟩
  · exact ⟨{7, 19}, by decide, by decide⟩
  · exact ⟨{1, 7, 19}, by decide, by decide⟩
  · exact ⟨{9, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 19}, by decide, by decide⟩
  · exact ⟨{3, 9, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 21}, by decide, by decide⟩
  · exact ⟨{7, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{7, 9, 21}, by decide, by decide⟩
  · exact ⟨{3, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 9, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, by decide, by decide⟩

lemma below_insert (S : Finset ℕ) (a b : ℕ) (h : b ≤ a) :
    (insert a S).filter (fun x => x < b) = S.filter (fun x => x < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨he | he, hx⟩
    · omega
    · exact ⟨he, hx⟩
  · exact fun ⟨he, hx⟩ => ⟨Or.inr he, hx⟩

lemma extend_interval (S : Finset ℕ) (a : ℕ) (ha : a ∉ S)
    (hgap : a + 37 ≤ ∑ x ∈ S, x)
    (h : ∀ t : ℕ, 19 ≤ t → t + 19 ≤ ∑ x ∈ S, x → ∃ T ⊆ S, ∑ x ∈ T, x = t)
    (t : ℕ) (hl : 19 ≤ t) (hu : t + 19 ≤ ∑ x ∈ insert a S, x) :
    ∃ T ⊆ insert a S, ∑ x ∈ T, x = t := by
  by_cases ht : t + 19 ≤ ∑ x ∈ S, x
  · obtain ⟨T, hTS, hT⟩ := h t hl ht
    exact ⟨T, hTS.trans (Finset.subset_insert a S), hT⟩
  · rw [Finset.sum_insert ha] at hu
    have hl' : 19 ≤ t - a := by omega
    have hu' : t - a + 19 ≤ ∑ x ∈ S, x := by omega
    obtain ⟨T, hTS, hT⟩ := h (t - a) hl' hu'
    have haT : a ∉ T := fun hm => ha (hTS hm)
    refine ⟨insert a T, Finset.insert_subset_insert a hTS, ?_⟩
    rw [Finset.sum_insert haT, hT]
    omega

lemma fill_interval (S : Finset ℕ)
    (hb : S.filter (fun x => x < 23) = ({1, 3, 7, 9, 19, 21} : Finset ℕ))
    (hg : ∀ a ∈ S, 23 ≤ a → a + 37 ≤ ∑ x ∈ S.filter (fun x => x < a), x) :
    ∀ t : ℕ, 19 ≤ t → t + 19 ≤ ∑ x ∈ S, x → ∃ T ⊆ S, ∑ x ∈ T, x = t := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h : 1 ∈ (∅ : Finset ℕ).filter (fun x => x < 23) := by
      rw [hb]
      decide
    simp at h
  | insert a S hmax ih =>
    by_cases ha : 23 ≤ a
    · have hgap := hg a (Finset.mem_insert_self _ _) ha
      rw [below_insert S a a le_rfl, Finset.filter_eq_self.mpr hmax] at hgap
      rw [below_insert S a 23 ha] at hb
      have hsmall : ∀ b ∈ S, 23 ≤ b → b + 37 ≤ ∑ x ∈ S.filter (fun x => x < b), x := by
        intro b hmem hle
        have h := hg b (Finset.mem_insert_of_mem hmem) hle
        rw [below_insert S a b (hmax b hmem).le] at h
        exact h
      have hout : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
      exact extend_interval S a hout hgap (ih hb hsmall)
    · have hall : ∀ x ∈ insert a S, x < 23 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · omega
        · exact lt_trans (hmax x h) (by omega)
      rw [Finset.filter_eq_self.mpr hall] at hb
      rw [hb]
      intro t hl hu
      have hsum : (∑ x ∈ ({1, 3, 7, 9, 19, 21} : Finset ℕ), x) = 60 := by decide
      rw [hsum] at hu
      exact seed_interval t hl (by omega)

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → 19 ≤ n ∧
        n.properDivisors.filter (fun x => x < 23) = ({1, 3, 7, 9, 19, 21} : Finset ℕ) ∧
        ∀ a ∈ n.properDivisors, 23 ≤ a →
          a + 37 ≤ ∑ x ∈ n.properDivisors.filter (fun x => x < a), x
  closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (31, 1, false), (43, 1, false)] 61 4 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
        n + 19 ≤ ∑ x ∈ n.properDivisors, x
  closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (31, 1, false), (43, 1, false)] 61 4 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂
  dsimp only [H1, H2, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4] at h₁ h₂ ⊢
  intro xs ys hslot hpr hbound hw hd
  obtain ⟨hn, hb, hg⟩ := h₁ xs ys hslot hpr hbound
  have hu := h₂ xs ys hslot hpr hbound hw.1 hd
  exact hw.2 ⟨lt_of_lt_of_le (by decide : 0 < 19) hn, fill_interval _ hb hg _ hn hu⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
