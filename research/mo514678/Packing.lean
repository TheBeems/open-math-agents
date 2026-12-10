import Mathlib

namespace MO514678Window

/-- In an injective word with no two consecutive pairs of opposite values,
the number of such pairs is at most `(L + 1) / 3`. -/
theorem count_opposite_pairs (v : ℕ → ℤ) (L : ℕ)
    (hinj : Set.InjOn v (Set.Iio L))
    (hforbidden : ∀ i, i + 3 < L → v (i + 1) = -v i → v (i + 3) ≠ -v (i + 2)) :
    ((Finset.range L).filter (fun i => i + 1 < L ∧ v (i + 1) = -v i)).card ≤
      (L + 1) / 3 := by
  let starts := (Finset.range L).filter (fun i => i + 1 < L ∧ v (i + 1) = -v i)
  change starts.card ≤ _
  have starts_spec {i : ℕ} (hi : i ∈ starts) : i + 1 < L ∧ v (i + 1) = -v i :=
    (Finset.mem_filter.mp hi).2
  have gap {i j : ℕ} (hi : i ∈ starts) (hj : j ∈ starts) (hlt : i < j) : i + 3 ≤ j := by
    by_contra hshort
    have hcases : j = i + 1 ∨ j = i + 2 := by omega
    obtain ⟨hi_bound, hi_pair⟩ := starts_spec hi
    rcases hcases with rfl | rfl
    · obtain ⟨hj_bound, hj_pair⟩ := starts_spec hj
      have hrepeat : v ((i + 1) + 1) = v i := by rw [hj_pair, hi_pair, neg_neg]
      have hi_mem : i ∈ Set.Iio L := by
        change i < L
        omega
      have hlast_mem : (i + 1) + 1 ∈ Set.Iio L := hj_bound
      have hindex := hinj hlast_mem hi_mem hrepeat
      omega
    · obtain ⟨hj_bound, hj_pair⟩ := starts_spec hj
      have hlast : i + 3 < L := by omega
      exact hforbidden i hlast hi_pair (by simpa only [Nat.add_assoc] using hj_pair)
  calc
    starts.card ≤ (Finset.range ((L + 1) / 3)).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => i / 3)
      · intro i hi
        have hbound := (starts_spec (Finset.mem_coe.mp hi)).1
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        change i / 3 < (L + 1) / 3
        omega
      · intro i hi j hj heq
        change i / 3 = j / 3 at heq
        have hi' := Finset.mem_coe.mp hi
        have hj' := Finset.mem_coe.mp hj
        rcases lt_trichotomy i j with hij | hij | hij
        · have hgap := gap hi' hj' hij
          omega
        · exact hij
        · have hgap := gap hj' hi' hij
          omega
    _ = (L + 1) / 3 := Finset.card_range _

end MO514678Window

#print axioms MO514678Window.count_opposite_pairs
