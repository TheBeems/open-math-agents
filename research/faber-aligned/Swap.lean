import Mathlib

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

/-- A bijection which fixes or advances each point on a single cycle makes the
same choice throughout that cycle. -/
private theorem fixes_or_advances_cycle {V : Type*} (U p : Equiv.Perm V)
    (orbit : ∀ v w : V, ∃ k : ℕ, (U ^ k) v = w)
    (choice : ∀ v, p v = v ∨ p v = U v) :
    (∀ v, p v = v) ∨ ∀ v, p v = U v := by
  classical
  by_cases fixed : ∀ v, p v = v
  · exact Or.inl fixed
  · right
    obtain ⟨b, hb⟩ := Classical.not_forall.mp fixed
    have start : p b = U b ∧ p b ≠ b := ⟨(choice b).resolve_left hb, hb⟩
    have advance (v : V) (hv : p v = U v ∧ p v ≠ v) :
        p (U v) = U (U v) ∧ p (U v) ≠ U v := by
      have hn : p (U v) ≠ U v := by
        intro he
        have h : v = U v := p.injective (hv.1.trans he.symm)
        exact hv.2 (hv.1.trans h.symm)
      exact ⟨(choice (U v)).resolve_left hn, hn⟩
    have all_steps (k : ℕ) :
        p ((U ^ k) b) = U ((U ^ k) b) ∧ p ((U ^ k) b) ≠ (U ^ k) b := by
      induction k with
      | zero => simpa using start
      | succ k ih =>
        simpa only [pow_succ', Equiv.Perm.mul_apply] using advance ((U ^ k) b) ih
    intro w
    obtain ⟨k, hk⟩ := orbit b w
    rw [← hk]
    exact (all_steps k).1

/-- On one alternating cycle an automorphism preserves both directed matchings
or exchanges them globally. -/
theorem global_color_of_single_orbit {V : Type*} (E : V → V → Prop)
    (F : Fin 2 → Equiv.Perm V) (valid : ∀ v i, E v (F i v))
    (cover : ∀ v w, E v w → ∃! i, F i v = w)
    (orbit : ∀ v w : V, ∃ k : ℕ, (((F 0)⁻¹ * F 1) ^ k) v = w)
    (r : Equiv.Perm V) (aut : ∀ v w, E (r v) (r w) ↔ E v w) :
    (Commute r (F 0) ∧ Commute r (F 1)) ∨
      (r * F 0 = F 1 * r ∧ r * F 1 = F 0 * r) := by
  let U : Equiv.Perm V := (F 0)⁻¹ * F 1
  let p : Equiv.Perm V := (F 0)⁻¹ * r * F 0 * r⁻¹
  have hU (v : V) : F 0 (U v) = F 1 v := (F 0).apply_symm_apply (F 1 v)
  have hpr (v : V) : F 0 (p (r v)) = r (F 0 v) := by
    change F 0 ((F 0).symm (r (F 0 (r.symm (r v))))) = r (F 0 v)
    rw [r.symm_apply_apply, (F 0).apply_symm_apply]
  have distinct (v : V) : F 0 v ≠ F 1 v := by
    intro he
    obtain ⟨i, _, hu⟩ := cover v (F 0 v) (valid v 0)
    exact (by decide : (0 : Fin 2) ≠ 1) ((hu 0 rfl).trans (hu 1 he.symm).symm)
  have local_color (j : Fin 2) (v : V) :
      r (F j v) = F 0 (r v) ∨ r (F j v) = F 1 (r v) := by
    obtain ⟨i, hi, _⟩ := cover (r v) (r (F j v)) ((aut v (F j v)).mpr (valid v j))
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  have choice (w : V) : p w = w ∨ p w = U w := by
    obtain ⟨v, rfl⟩ := r.surjective w
    rcases local_color 0 v with h | h
    · exact Or.inl ((F 0).injective ((hpr v).trans h))
    · exact Or.inr ((F 0).injective (((hpr v).trans h).trans (hU (r v)).symm))
  rcases fixes_or_advances_cycle U p orbit choice with fixed | advances
  · have h0 (v : V) : r (F 0 v) = F 0 (r v) :=
      (hpr v).symm.trans (congrArg (F 0) (fixed (r v)))
    have h1 (v : V) : r (F 1 v) = F 1 (r v) :=
      (local_color 1 v).resolve_left (fun h => distinct v (r.injective ((h0 v).trans h.symm)))
    exact Or.inl ⟨Equiv.ext h0, Equiv.ext h1⟩
  · have h0 (v : V) : r (F 0 v) = F 1 (r v) :=
      ((hpr v).symm.trans (congrArg (F 0) (advances (r v)))).trans (hU (r v))
    have h1 (v : V) : r (F 1 v) = F 0 (r v) :=
      (local_color 1 v).resolve_right (fun h => distinct v (r.injective ((h0 v).trans h.symm)))
    exact Or.inr ⟨Equiv.ext h0, Equiv.ext h1⟩

end OMA.R_arxiv_2509_13432_R1_H2_R1

#print axioms OMA.R_arxiv_2509_13432_R1_H2_R1.global_color_of_single_orbit
