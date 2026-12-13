import OMAStatements.S_mo_411871

-- Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/bc8dc6abaffdcd0e6900d9e9c37a1f9267d77b73/proofs/mo-411871.lean

open OMA.S_mo_411871 Finset
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  refine fun n _ f _ => ⟨fun h L c a b hab => ?_, fun h P hp a b hab A hA => ?_⟩
  · refine h {{x | L x < c}, {x | c ≤ L x}} ⟨fun S hS => ?_, fun x => ?_⟩ a b hab {x | L x < c} (by simp)
    · rcases mem_insert.1 hS with rfl | hS
      exacts [.lt L c, mem_singleton.1 hS ▸ .ge L c]
    · by_cases hx : L x < c <;>
      refine ⟨if L x < c then {z | L z < c} else {z | c ≤ L z}, by simp [hx, ← not_lt], ?_⟩ <;>
      rintro B ⟨hB, hxB⟩ <;>
      simp only [mem_insert, mem_singleton] at hB <;>
      rcases hB with rfl | rfl <;> simp_all [← not_lt]
  · replace hA := hp.1 A hA
    induction hA with
    | whole => exact ⟨∅, by simp⟩
    | lt L c => exact h L c a b hab
    | ge L c =>
      let ⟨D, d⟩ := h L c a b hab
      exact ⟨D, fun s t hs hst ht hu => by simpa [not_lt] using (d s t hs hst ht hu).not⟩
    | meet _ _ i j =>
      let ⟨D, d⟩ := i; let ⟨F, e⟩ := j
      refine ⟨D ∪ F, fun s t hs hst ht hu => (d s t hs hst ht ?_).and (e s t hs hst ht ?_)⟩ <;>
        exact fun u h => hu u (by simp [h])
