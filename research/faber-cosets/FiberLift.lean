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
      apply Prod.ext
      · exact hx.symm
      · change (e v).2 + c (e v).1 j = (e x).2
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


namespace FaberLayers

variable {d : ℕ} {N : Type*} [AddCommGroup N]

def vertical (f : ZMod d → N) : Equiv.Perm (ZMod d × N) where
  toFun := fun p => (p.1, p.2 + f p.1)
  invFun := fun p => (p.1, p.2 - f p.1)
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

def step (w : ZMod d → N) : Equiv.Perm (ZMod d × N) where
  toFun := fun p => (p.1+1, p.2+w p.1)
  invFun := fun p => (p.1-1, p.2-w (p.1-1))
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

private theorem vertical_zero : vertical (0 : ZMod d → N) = 1 := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  change (i, x + (0 : N)) = (i,x)
  rw [add_zero]

private theorem vertical_add (f g : ZMod d → N) :
    vertical (f+g) = vertical f * vertical g := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  change (i, x+(f i+g i)) = (i,(x+g i)+f i)
  apply congrArg (Prod.mk i)
  abel

private theorem vertical_neg (f : ZMod d → N) :
    vertical (-f) = (vertical f)⁻¹ := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  change (i,x + -f i) = (i,x - f i)
  rw [sub_eq_add_neg]

/-- All vertical translations that are words in the two matching factors. -/
def translations (F : Fin 2 → Equiv.Perm (ZMod d × N)) : AddSubgroup (ZMod d → N) where
  carrier := {f | vertical f ∈ Subgroup.closure (Set.range F)}
  zero_mem' := by
    change vertical 0 ∈ Subgroup.closure (Set.range F)
    rw [vertical_zero]
    exact Subgroup.one_mem _
  add_mem' := by
    intro f g hf hg
    change vertical (f + g) ∈ Subgroup.closure (Set.range F)
    rw [vertical_add]
    exact (Subgroup.closure (Set.range F)).mul_mem hf hg
  neg_mem' := by
    intro f hf
    change vertical (-f) ∈ Subgroup.closure (Set.range F)
    rw [vertical_neg]
    exact (Subgroup.closure (Set.range F)).inv_mem hf

private theorem conjugate_step (w f : ZMod d → N) :
    (step w)⁻¹ * vertical f * step w = vertical (fun i => f (i+1)) := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  change ((i+1)-1, ((x+w i)+f (i+1))-w ((i+1)-1)) = (i,x+f (i+1))
  rw [add_sub_cancel_right]
  apply congrArg (Prod.mk i)
  abel

theorem conjugate_step_pow (w f : ZMod d → N) (j : ℕ) :
    ((step w)^j)⁻¹ * vertical f * (step w)^j = vertical (fun i : ZMod d => f (i+(j : ZMod d))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_inv_rev]
    calc
      _ = (step w)⁻¹ * (((step w)^j)⁻¹ * vertical f * (step w)^j) * step w := by group
      _ = _ := by
        rw [ih, conjugate_step]
        apply congrArg vertical
        funext i
        apply congrArg f
        push_cast <;> abel

/-- All cyclic shifts of the voltage difference belong to the vertical subgroup. -/
theorem shifted_voltage_mem {F : Fin 2 → Equiv.Perm (ZMod d × N)}
    (w δ : ZMod d → N) (hA : F 0 = step w) (hB : F 1 = step w * vertical δ) (j : ℕ) :
    (fun i : ZMod d => δ (i+(j : ZMod d))) ∈ translations F := by
  let G := Subgroup.closure (Set.range F)
  have ha : step w ∈ G := by rw [← hA]; exact Subgroup.subset_closure ⟨0,rfl⟩
  have hb : step w * vertical δ ∈ G := by rw [← hB]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have hv : vertical δ ∈ G := by simpa only [inv_mul_cancel_left] using G.mul_mem (G.inv_mem ha) hb
  change vertical _ ∈ G
  rw [← conjugate_step_pow w δ j]
  exact G.mul_mem (G.mul_mem (G.inv_mem (G.pow_mem ha j)) hv) (G.pow_mem ha j)

/-- It suffices to find simultaneous representatives for all the fiber
translations, using voltages in the generated additive subgroup. -/
theorem sharp_of_voltage_representatives {I : Type*} (hd : 2 ≤ d)
    (F : Fin 2 → Equiv.Perm (ZMod d × N)) (w δ : ZMod d → N)
    (hA : F 0 = step w) (hB : F 1 = step w * vertical δ)
    (σ : I → translations F) (hσ : ∀ i, Function.Bijective (fun j => (σ j).val i))
    (j₀ j₁ : I) (h₀ : (σ j₀).val = 0) (h₁ : (σ j₁).val = δ) :
    ∃ P : ZMod d × I → Equiv.Perm (ZMod d × N), (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm (ZMod d × N)) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P := by
  refine lift_translations hd F (Equiv.refl _) (fun j => vertical (σ j).val)
    (fun i j => (σ j).val i) hσ (fun _ _ => rfl) ?_ (fun j => (σ j).property) j₀ j₁ ?_ ?_
  · intro v
    rw [hA]
    rfl
  · rw [h₀, vertical_zero]
  · rw [h₁,hA,hB,inv_mul_cancel_left]

end FaberLayers

#print axioms FaberLayers.shifted_voltage_mem
#print axioms FaberLayers.sharp_of_voltage_representatives
