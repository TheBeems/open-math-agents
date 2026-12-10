import Mathlib

namespace FaberTransport

/-- This is the conclusion of the unaligned LTS hypothesis, with the original
vertex indexing of its family. -/
def AdmitsSharp {V : Type*} (E : V → V → Prop) : Prop :=
  ∃ F : Fin 2 → Equiv.Perm V,
    (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
    ∃ P : V → Equiv.Perm V,
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm V) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

private def relabel {V X : Type*} (e : V ≃ X) : Equiv.Perm V →* Equiv.Perm X where
  toFun p := e.symm.trans (p.trans e)
  map_one' := by
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    change e (p (q (e.symm x))) = e (p (e.symm (e (q (e.symm x)))))
    rw [e.symm_apply_apply]

private theorem value {V X : Type*} (e : V ≃ X) (p : Equiv.Perm V) (x : X) :
    relabel e p x = e (p (e.symm x)) := rfl

/-- Transfer both factors and the indexed family to the registered vertex type. -/
theorem transport {V X : Type*} (e : V ≃ X) (E : X → X → Prop)
    (h : AdmitsSharp (fun v u : V => E (e v) (e u))) : AdmitsSharp E := by
  obtain ⟨F, edges, cover, P, mem, sharp, one, zeroLetter, oneLetter⟩ := h
  let F' := fun i => relabel e (F i)
  let P' := fun x => relabel e (P (e.symm x))
  have hrange (g : Equiv.Perm V) (hg : g ∈ Set.range P) :
      relabel e g ∈ Set.range P' := by
    obtain ⟨i, rfl⟩ := hg
    exact ⟨e i, by simp only [P', e.symm_apply_apply]⟩
  refine ⟨F', ?_, ?_, P', ?_, ?_, ?_, hrange _ zeroLetter, hrange _ oneLetter⟩
  · intro x i
    simpa only [F', value, e.apply_symm_apply] using edges (e.symm x) i
  · intro x y hxy
    obtain ⟨i, hi, hu⟩ := cover (e.symm x) (e.symm y) (by simpa only [e.apply_symm_apply] using hxy)
    refine ⟨i, ?_, ?_⟩
    · simpa only [F', value, e.apply_symm_apply] using congrArg e hi
    · intro j hj
      apply hu j
      apply e.injective
      simpa only [F', value, e.apply_symm_apply] using hj
  · intro x
    let M := (Subgroup.closure (Set.range F')).comap (relabel e)
    have hle : Subgroup.closure (Set.range F) ≤ M := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure (Set.mem_range_self i : F' i ∈ Set.range F')
    exact hle (mem (e.symm x))
  · intro x y
    obtain ⟨i, hi, hu⟩ := sharp (e.symm x) (e.symm y)
    refine ⟨e i, ?_, ?_⟩
    · simpa only [P', value, e.symm_apply_apply, e.apply_symm_apply] using congrArg e hi
    · intro j hj
      have he : P (e.symm j) (e.symm x) = e.symm y := by
        apply e.injective
        simpa only [P', value, e.apply_symm_apply] using hj
      simpa only [e.apply_symm_apply] using congrArg e (hu (e.symm j) he)
  · simpa only [map_one] using hrange _ one

/-- Strong connectivity becomes transitivity of the factor group. -/
theorem reachable_in_closure {V : Type*} (E : V → V → Prop) (F : Fin 2 → Equiv.Perm V)
    (cover : ∀ v w, E v w → ∃ i, F i v = w)
    {v w : V} (path : Relation.ReflTransGen E v w) :
    ∃ p ∈ Subgroup.closure (Set.range F), p v = w := by
  induction path with
  | refl => exact ⟨1, Subgroup.one_mem _, rfl⟩
  | tail hxy hstep ih =>
    obtain ⟨p, hp, hx⟩ := ih
    obtain ⟨i, hi⟩ := cover _ _ hstep
    exact ⟨F i * p, Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) hp,
      (congrArg (F i) hx).trans hi⟩

end FaberTransport

#print axioms FaberTransport.transport
#print axioms FaberTransport.reachable_in_closure


namespace FaberTransport

/-- In regular coordinates the two neighbours of the identity determine both
factors. Strong connectivity ensures all right translations are words. -/
theorem sharp_of_regular_chart {K : Type*} [Group K] [Fintype K] (E : K → K → Prop)
    (invariant : ∀ k x y, E (k * x) (k * y) ↔ E x y)
    (degree : {y | E 1 y}.ncard = 2)
    (connected : ∀ x y, Relation.ReflTransGen E x y) : AdmitsSharp E := by
  classical
  let e : Fin 2 ≃ {y : K // E 1 y} :=
    (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard {y : K | E 1 y}).trans degree)).symm
  let F (i : Fin 2) : Equiv.Perm K := Equiv.mulRight (e i).val
  have edges (v : K) (i : Fin 2) : E v (F i v) := by
    change E v (v * (e i).val)
    simpa only [mul_one] using (invariant v 1 (e i).val).mpr (e i).property
  have cover (x y : K) (h : E x y) : ∃! i, F i x = y := by
    have h₀ : E 1 (x⁻¹ * y) := by simpa only [inv_mul_cancel] using (invariant x⁻¹ x y).mpr h
    obtain ⟨i, hi⟩ := e.surjective ⟨x⁻¹ * y, h₀⟩
    have hc : F i x = y := by
      change x * (e i).val = y
      rw [hi]
      exact mul_inv_cancel_left x y
    refine ⟨i, hc, ?_⟩
    intro j hj
    exact e.injective (Subtype.ext (mul_left_cancel (hj.trans hc.symm)))
  let R (k : K) : Equiv.Perm K := Equiv.mulRight k
  have mem (k : K) : R k ∈ Subgroup.closure (Set.range F) := by
    obtain ⟨g, hg, hk⟩ := reachable_in_closure E F (fun a b hab => (cover a b hab).exists)
      (connected 1 k)
    have sub : Subgroup.closure (Set.range F) ≤ Subgroup.centralizer (Set.range (Equiv.mulLeft : K → Equiv.Perm K)) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact Equiv.ext fun y => (mul_assoc x y (e i).val).symm
    have hgR : R k = g := by
      apply Equiv.ext
      intro x
      have h := (Subgroup.mem_centralizer_iff.mp (sub hg)) (Equiv.mulLeft x) (Set.mem_range_self x)
      have hx := congrArg (fun p : Equiv.Perm K => p 1) h
      change x * g 1 = g (x * 1) at hx
      change x * k = g x
      simpa only [hk, mul_one] using hx
    exact hgR.symm ▸ hg
  refine ⟨F, edges, cover, R, mem, ?_, ?_, ⟨(e 0).val, rfl⟩, ⟨(e 1).val, rfl⟩⟩
  · intro x y
    exact ⟨x⁻¹ * y, mul_inv_cancel_left x y, fun j hj => by
      change x * j = y at hj
      rw [← hj, inv_mul_cancel_left]⟩
  · exact ⟨1, Equiv.ext fun x => mul_one x⟩

end FaberTransport

#print axioms FaberTransport.sharp_of_regular_chart
