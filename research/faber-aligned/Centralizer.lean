import Mathlib

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

/-- A power chosen at one base point determines the first matching on the
entire orbit of its common centralizer with the second matching. -/
theorem first_matching_pow_of_transitive_centralizer {V : Type*}
    (F : Fin 2 → Equiv.Perm V) (b : V)
    (horbit : ∀ w : V, ∃ k : ℕ, (((F 0)⁻¹ * F 1) ^ k) b = w)
    (hcentral : ∀ w : V, ∃ g : Equiv.Perm V,
      g b = w ∧ ∀ i : Fin 2, Commute g (F i)) :
    ∃ k : ℕ, F 0 = ((F 0)⁻¹ * F 1) ^ k := by
  let U : Equiv.Perm V := (F 0)⁻¹ * F 1
  obtain ⟨k, hk⟩ := horbit (F 0 b)
  change (U ^ k) b = F 0 b at hk
  refine ⟨k, ?_⟩
  apply Equiv.ext
  intro w
  obtain ⟨g, hgw, hg⟩ := hcentral w
  have hgU : Commute g U := (hg 0).inv_right.mul_right (hg 1)
  rw [← hgw]
  calc
    F 0 (g b) = g (F 0 b) :=
      congrArg (fun p : Equiv.Perm V => p b) (hg 0).eq.symm
    _ = g ((U ^ k) b) := congrArg g hk.symm
    _ = (U ^ k) (g b) :=
      congrArg (fun p : Equiv.Perm V => p b) (hgU.pow_right k).eq

end OMA.R_arxiv_2509_13432_R1_H2_R1

#print axioms OMA.R_arxiv_2509_13432_R1_H2_R1.first_matching_pow_of_transitive_centralizer
