import Mathlib

namespace FaberAlternating

private theorem transport {V W : Type*} (f : V → W) {R : V → V → Prop}
    {S : W → W → Prop} (h : ∀ a b, R a b → S (f a) (f b)) {x y : V}
    (hxy : Relation.EqvGen R x y) : Relation.EqvGen S (f x) (f y) := by
  induction hxy with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (h a b hab)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Two source vertices share an out-neighbour precisely when their images
under the first matching share an in-neighbour. -/
theorem common_source_target {V : Type*} (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y) (x y : V) :
    (∃ z, E x z ∧ E y z) ↔ ∃ z, E z (A x) ∧ E z (A y) := by
  constructor
  · rintro ⟨z, hx, hy⟩
    rcases (he _ _).mp hx with hax | hbx <;> rcases (he _ _).mp hy with hay | hby
    · have hxy := A.injective (hax.trans hay.symm)
      subst y
      exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
    · exact ⟨y, (he _ _).mpr (Or.inr (hby.trans hax.symm)), (he _ _).mpr (Or.inl rfl)⟩
    · exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inr (hbx.trans hay.symm))⟩
    · have hxy := B.injective (hbx.trans hby.symm)
      subst y
      exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
  · rintro ⟨z, hx, hy⟩
    rcases (he _ _).mp hx with hax | hbx <;> rcases (he _ _).mp hy with hay | hby
    · have hxy := A.injective (hax.symm.trans hay)
      subst y
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
    · have hzx := A.injective hax
      subst z
      exact ⟨A y, (he _ _).mpr (Or.inr hby), (he _ _).mpr (Or.inl rfl)⟩
    · have hzy := A.injective hay
      subst z
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inr hbx)⟩
    · have hxy := A.injective (hbx.symm.trans hby)
      subst y
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩

-- Adapted equivalence-relation induction from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/mo-254756.lean#L147-L159 (via LTS Wiki)
theorem source_component_iff_cycle {V : Type*} [Finite V] (A B : Equiv.Perm V)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ A x = y ∨ B x = y) (x y : V) :
    Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔ (A⁻¹ * B).SameCycle x y := by
  let U := A⁻¹ * B
  change _ ↔ U.SameCycle x y
  have hau (a : V) : A (U a) = B a := by simp [U, Equiv.Perm.mul_apply]
  have next (a : V) : U.SameCycle a (U a) :=
    Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl U a)
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨z, ha, hb⟩ := h
      rcases (he _ _).mp ha with ha | ha <;> rcases (he _ _).mp hb with hb | hb
      · have hab := A.injective (ha.trans hb.symm)
        subst b
        exact Equiv.Perm.SameCycle.refl U _
      · have ht : U b = a := A.injective ((hau b).trans (hb.trans ha.symm))
        exact ht ▸ (next b).symm
      · have ht : U a = b := A.injective ((hau a).trans (ha.trans hb.symm))
        exact ht ▸ next a
      · have hab := B.injective (ha.trans hb.symm)
        subst b
        exact Equiv.Perm.SameCycle.refl U _
    | refl a => exact Equiv.Perm.SameCycle.refl U a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using
        (Relation.EqvGen.refl x : Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x x)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply Relation.EqvGen.trans _ _ _ ih
      apply Relation.EqvGen.rel
      exact ⟨B ((U ^ k) x), (he _ _).mpr (Or.inr rfl), (he _ _).mpr (Or.inl (hau _))⟩

theorem aligned_cycle {V : Type*} [Finite V] (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y)
    (same : ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) (x y : V) :
    (A⁻¹ * B).SameCycle x y ↔ (A⁻¹ * B).SameCycle (A x) (A y) := by
  rw [← source_component_iff_cycle A B E he x y,
    ← source_component_iff_cycle A B E he (A x) (A y), same (A x) (A y)]
  constructor
  · exact transport A (fun a b => (common_source_target A B E he a b).mp)
  · intro h
    have hback (a b : V) (hab : ∃ z, E z a ∧ E z b) :
        ∃ z, E (A.symm a) z ∧ E (A.symm b) z :=
      (common_source_target A B E he (A.symm a) (A.symm b)).mpr (by simpa using hab)
    simpa using transport A.symm hback h

theorem reach_classes {V : Type*} [Finite V] (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y)
    (same : ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y)
    (hconn : ∀ x y, Relation.ReflTransGen E x y) (x v : V) :
    ∃ i : ℕ, (A⁻¹ * B).SameCycle ((A : V → V)^[i] x) v := by
  let U := A⁻¹ * B
  have halign := aligned_cycle A B E he same
  have step (a : V) : U.SameCycle (A a) (B a) := by
    have h : U.SameCycle a (U a) :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl U a)
    have h' := (halign a (U a)).mp h
    have hprod : A (U a) = B a := by simp [U, Equiv.Perm.mul_apply]
    rwa [hprod] at h'
  induction hconn x v with
  | refl => exact ⟨0, Equiv.Perm.SameCycle.refl U x⟩
  | tail hpath hedge ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i+1, ?_⟩
    rw [Function.iterate_succ_apply']
    have hnext := (halign _ _).mp hi
    rcases (he _ _).mp hedge with h | h
    · simpa only [← h] using hnext
    · simpa only [← h] using hnext.trans (step _)

end FaberAlternating

#print axioms FaberAlternating.reach_classes
