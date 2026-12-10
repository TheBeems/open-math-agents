import Mathlib

namespace FaberLayers

/-- A horizontal factor moves all layers one step. The other available maps
translate inside the layers, and each layer sees every translation exactly once.
Their products give sharp routing permutations with the three required maps. -/
theorem lift_translations {V I M : Type*} [AddGroup M] {d : ℕ} (hd : 2 ≤ d)
    (F : Fin 2 → Equiv.Perm V) (e : V ≃ ZMod d × M) (Q : I → Equiv.Perm V)
    (c : ZMod d → I → M) (hc : ∀ i, Function.Bijective (c i))
    (hQ : ∀ j v, e (Q j v) = ((e v).1, (e v).2 + c (e v).1 j))
    (hA : ∀ v, (e (F 0 v)).1 = (e v).1 + 1)
    (hgroup : ∀ j, Q j ∈ Subgroup.closure (Set.range F))
    (j₀ j₁ : I) (h₀ : Q j₀ = 1) (h₁ : Q j₁ = (F 0)⁻¹ * F 1) :
    ∃ P : ZMod d × I → Equiv.Perm V, (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm V) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P := by
  letI : NeZero d := ⟨by omega⟩
  let P (p : ZMod d × I) : Equiv.Perm V := F 0 ^ p.1.val * Q p.2
  have powA (k : ℕ) (v : V) : (e ((F 0 ^ k) v)).1 = (e v).1 + (k : ZMod d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hA, ih]
      simp only [Nat.cast_succ, add_assoc]
  have hOne := ZMod.val_one'' (show d ≠ 1 by omega)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    let G := Subgroup.closure (Set.range F)
    have hmem : F 0 ∈ G := Subgroup.subset_closure ⟨0,rfl⟩
    exact G.mul_mem (G.pow_mem hmem _) (hgroup p.2)
  · intro v u
    let i := (e u).1 - (e v).1
    let x := (F 0 ^ i.val).symm u
    have himg : (F 0 ^ i.val) x = u := (F 0 ^ i.val).apply_symm_apply u
    have hi : (e u).1 = (e v).1 + i := by dsimp [i]; abel
    have hx : (e x).1 = (e v).1 := by
      have h := powA i.val x
      rw [himg, ZMod.natCast_zmod_val] at h
      exact add_right_cancel (h.symm.trans hi)
    obtain ⟨j,hj⟩ := (hc (e v).1).surjective (-(e v).2 + (e x).2)
    have hq : Q j v = x := by
      apply e.injective
      rw [hQ]
      apply Prod.ext hx.symm
      change (e v).2 + c (e v).1 j = (e x).2
      rw [hj, ← add_assoc, add_neg_cancel, zero_add]
    refine ⟨(i,j), ?_, ?_⟩
    · change (F 0 ^ i.val) (Q j v) = u
      rw [hq, himg]
    · rintro ⟨k,l⟩ hl
      change (F 0 ^ k.val) (Q l v) = u at hl
      have hh := powA k.val (Q l v)
      rw [hl, hQ, ZMod.natCast_zmod_val] at hh
      have hk : k = i := add_left_cancel (hh.symm.trans hi)
      subst k
      have hreach : Q l v = x := (F 0 ^ i.val).injective (hl.trans himg.symm)
      have equality := congrArg (fun z => (e z).2) (hreach.trans hq.symm)
      change (e (Q l v)).2 = (e (Q j v)).2 at equality
      rw [hQ, hQ] at equality
      have equalDigits : l = j := (hc (e v).1).injective (add_left_cancel equality)
      exact congrArg (fun t : I => (i,t)) equalDigits
  · exact ⟨(0,j₀), by simp [P,h₀]⟩
  · exact ⟨(1,j₀), by simp [P,h₀,hOne]⟩
  · exact ⟨(1,j₁), by simp [P,h₁,hOne]⟩

end FaberLayers
#print axioms FaberLayers.lift_translations
