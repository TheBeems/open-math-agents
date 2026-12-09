import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

/-!
Take two distinct spanning degree-two edge sets that preserve the components
of the original graph. Their symmetric difference is a nonempty union of
cycles. Each edge in the difference is absent from one of the two factors.
That factor witnesses the required parity condition after deletion, since
none of its closed cuts has any original crossing edges.

The remaining case of a unique such factor is related to Smith's parity
theorem for Hamilton cycles, as presented by Thomason in
https://www.dpmms.cam.ac.uk/~agt2/HC.pdf.
-/

namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H1_R1

open OMA.S_opg_black_and_white_cycle_conjecture
open scoped BigOperators

-- Degree as a sum of endpoint indicators, following the parent reduction by @Air-crypto.
private theorem deg_add_of_disjoint {V E : Type} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (A B : Finset E) (h : Disjoint A B) (v : V) :
    degIn src tgt (A ∪ B) v = degIn src tgt A v + degIn src tgt B v := by
  have hsum (C : Finset E) : degIn src tgt C v =
      ∑ e ∈ C, ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
    simp only [degIn, Finset.sum_add_distrib, Finset.card_filter]
  simp only [hsum, Finset.sum_union h]

private theorem deletion_witness {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (src tgt : E → V) (P : Finset E → Prop)
    (hP : ∀ D, P D ↔ ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
      ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
        Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card))
    (A : Finset E) (hA : ∀ v, degIn src tgt A v = 2)
    (hcut : ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
      ∀ e : E, src e ∈ S ↔ tgt e ∈ S) (e : E) (he : e ∉ A) :
    P (Finset.univ.erase e) := by
  apply (hP _).mpr
  refine ⟨A, ?_, ?_, ?_⟩
  · intro f hf
    exact Finset.mem_erase.mpr ⟨fun h => he (h ▸ hf), Finset.mem_univ _⟩
  · intro v
    rw [hA v]
    exact ⟨1, rfl⟩
  · intro S hS
    have hEmpty : ((Finset.univ.erase e).filter fun f =>
        decide (src f ∈ S) != decide (tgt f ∈ S)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro f _
      have h := hcut S hS f
      by_cases hsrc : src f ∈ S
      · simp [hsrc, h.mp hsrc]
      · have htgt : tgt f ∉ S := fun ht => hsrc (h.mpr ht)
        simp [hsrc, htgt]
    rw [hEmpty, Finset.card_empty]
    exact ⟨0, rfl⟩

private theorem two_factors {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (src tgt : E → V) (P : Finset E → Prop)
    (hP : ∀ D, P D ↔ ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
      ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
        Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card))
    (A B : Finset E) (hne : A ≠ B)
    (hA : ∀ v, degIn src tgt A v = 2) (hB : ∀ v, degIn src tgt B v = 2)
    (hcutA : ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
      ∀ e : E, src e ∈ S ↔ tgt e ∈ S)
    (hcutB : ∀ S : Finset V, (∀ e ∈ B, src e ∈ S ↔ tgt e ∈ S) →
      ∀ e : E, src e ∈ S ↔ tgt e ∈ S) :
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e) := by
  let W := (A \ B) ∪ (B \ A)
  have hW : W.Nonempty := by
    by_contra h
    have hempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    apply hne
    ext e
    have hmissing : e ∉ W := by simp [hempty]
    simp only [W, Finset.mem_union, Finset.mem_sdiff] at hmissing
    tauto
  have hdisA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_left.mpr fun e h₁ h₂ =>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have hdisB : Disjoint (B \ A) (A ∩ B) := Finset.disjoint_left.mpr fun e h₁ h₂ =>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1
  have hdisW : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun e h₁ h₂ =>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have heqA : (A \ B) ∪ (A ∩ B) = A := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have heqB : (B \ A) ∪ (A ∩ B) = B := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  refine ⟨W, hW, ?_, ?_⟩
  · intro v
    have hsumA := deg_add_of_disjoint src tgt _ _ hdisA v
    have hsumB := deg_add_of_disjoint src tgt _ _ hdisB v
    rw [heqA, hA v] at hsumA
    rw [heqB, hB v] at hsumB
    have heq : degIn src tgt (A \ B) v = degIn src tgt (B \ A) v := by omega
    change Even (degIn src tgt ((A \ B) ∪ (B \ A)) v)
    rw [deg_add_of_disjoint src tgt _ _ hdisW v, heq]
    exact ⟨degIn src tgt (B \ A) v, rfl⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact deletion_witness src tgt P hP B hB hcutB e (Finset.mem_sdiff.mp he).2
    · exact deletion_witness src tgt P hP A hA hcutA e (Finset.mem_sdiff.mp he).2

-- Exactly one spanning degree-two edge set preserves all components.
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ¬ (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z))) →
    (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e)) →
    (∃ A : Finset E, (∀ v, degIn src tgt A v = 2) ∧
      (∀ U : Finset V, (∀ e ∈ A, src e ∈ U ↔ tgt e ∈ U) → ∀ e, src e ∈ U ↔ tgt e ∈ U) ∧
      ∀ B : Finset E, (∀ v, degIn src tgt B v = 2) →
        (∀ U : Finset V, (∀ e ∈ B, src e ∈ U ↔ tgt e ∈ U) → ∀ e, src e ∈ U ↔ tgt e ∈ U) → B = A) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔ ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
      ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
        Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ → ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

-- No spanning degree-two edge set preserves all components.
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ¬ (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z))) →
    (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e)) →
    (¬ ∃ A : Finset E, (∀ v, degIn src tgt A v = 2) ∧
      ∀ U : Finset V, (∀ e ∈ A, src e ∈ U ↔ tgt e ∈ U) → ∀ e, src e ∈ U ↔ tgt e ∈ U) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔ ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
      ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
        Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ → ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ V E _ _ _ _ src tgt hV hcubic htri hbip P hP hfull
  by_cases hOne : ∃ A : Finset E, (∀ v, degIn src tgt A v = 2) ∧
      ∀ U : Finset V, (∀ e ∈ A, src e ∈ U ↔ tgt e ∈ U) → ∀ e, src e ∈ U ↔ tgt e ∈ U
  · obtain ⟨A, hA, hcutA⟩ := hOne
    by_cases hTwo : ∃ B : Finset E, B ≠ A ∧ (∀ v, degIn src tgt B v = 2) ∧
        ∀ U : Finset V, (∀ e ∈ B, src e ∈ U ↔ tgt e ∈ U) → ∀ e, src e ∈ U ↔ tgt e ∈ U
    · obtain ⟨B, hne, hB, hcutB⟩ := hTwo
      exact two_factors src tgt P hP A B hne.symm hA hB hcutA hcutB
    · refine h₁ V E src tgt hV hcubic htri hbip ⟨A, hA, hcutA, ?_⟩ P hP hfull
      intro B hB hcutB
      by_contra hne
      exact hTwo ⟨B, hne, hB, hcutB⟩
  · exact h₂ V E src tgt hV hcubic htri hbip hOne P hP hfull

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H1_R1
