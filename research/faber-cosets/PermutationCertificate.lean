import Mathlib

namespace FaberPermutationCertificate

inductive Operation where
  | one
  | generator (letter : Fin 2)
  | inverse (previous : ℕ)
  | product (left right : ℕ)

structure Row (n : ℕ) where
  operation : Operation
  table : Array (Fin n)

def arrayMap {n : ℕ} (a : Array (Fin n)) (x : Fin n) : Fin n :=
  a[x.val]?.getD x

def rowAt {n : ℕ} (program : Array (Row n)) (i : ℕ) : Row n :=
  program[i]?.getD ⟨.one, #[]⟩

def rowMap {n : ℕ} (program : Array (Row n)) (i : ℕ) : Fin n → Fin n :=
  arrayMap (rowAt program i).table

def agrees {n : ℕ} (f g : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun x => f x == g x)

theorem agrees_sound {n : ℕ} {f g : Fin n → Fin n} (h : agrees f g = true) :
    ∀ x, f x = g x := by
  intro x
  unfold agrees at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_finRange x))

def rowOK {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (program : Array (Row n)) (i : ℕ) : Bool :=
  match (rowAt program i).operation with
  | .one => agrees (rowMap program i) id
  | .generator j => agrees (rowMap program i) (F j)
  | .inverse j =>
      decide (j < i) && agrees (fun x => rowMap program j (rowMap program i x)) id
  | .product j k =>
      decide (j < i ∧ k < i) &&
        agrees (rowMap program i) (fun x => rowMap program j (rowMap program k x))

def programOK {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (program : Array (Row n)) : Bool :=
  (List.range program.size).all (rowOK F program)

/-- Every checked row evaluates to a member of the generated subgroup. Tables at intermediate
rows need no independent certificate of bijectivity. -/
theorem program_sound {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (program : Array (Row n)) (h : programOK F program = true) :
    ∀ i < program.size, ∃ p ∈ Subgroup.closure (Set.range F),
      ∀ v, p v = rowMap program i v := by
  unfold programOK at h
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hrow : rowOK F program i = true :=
      List.all_eq_true.mp h i (List.mem_range.mpr hi)
    cases hop : (rowAt program i).operation with
    | one =>
      have heq : agrees (rowMap program i) id = true := by
        simpa only [rowOK, hop] using hrow
      exact ⟨1, (Subgroup.closure (Set.range F)).one_mem, fun v => (agrees_sound heq v).symm⟩
    | generator j =>
      have heq : agrees (rowMap program i) (F j) = true := by
        simpa only [rowOK, hop] using hrow
      exact ⟨F j, Subgroup.subset_closure ⟨j, rfl⟩, fun v => (agrees_sound heq v).symm⟩
    | inverse j =>
      simp only [rowOK, hop, Bool.and_eq_true, decide_eq_true_eq] at hrow
      obtain ⟨p, hp, hpmap⟩ := ih j hrow.1 (hrow.1.trans hi)
      refine ⟨p⁻¹, (Subgroup.closure (Set.range F)).inv_mem hp, ?_⟩
      intro v
      apply p.injective
      change p (p.symm v) = p (rowMap program i v)
      exact (p.apply_symm_apply v).trans
        ((hpmap (rowMap program i v)).trans (agrees_sound hrow.2 v)).symm
    | product j k =>
      simp only [rowOK, hop, Bool.and_eq_true, decide_eq_true_eq] at hrow
      obtain ⟨p, hp, hpmap⟩ := ih j hrow.1.1 (hrow.1.1.trans hi)
      obtain ⟨q, hq, hqmap⟩ := ih k hrow.1.2 (hrow.1.2.trans hi)
      refine ⟨p * q, (Subgroup.closure (Set.range F)).mul_mem hp hq, ?_⟩
      intro v
      change p (q v) = rowMap program i v
      rw [hqmap, hpmap]
      exact (agrees_sound hrow.2 v).symm

def outputRow {n : ℕ} (selected : Array ℕ) (j : Fin n) : ℕ :=
  selected[j.val]?.getD 0

def outputIndex {n : ℕ} (indices : Array (Array (Fin n))) (v u : Fin n) : Fin n :=
  arrayMap (indices[v.val]?.getD #[]) u

def sharpOK {n : ℕ} (program : Array (Row n)) (selected : Array ℕ)
    (indices : Array (Array (Fin n))) : Bool :=
  (List.finRange n).all fun v =>
    agrees (fun u => rowMap program (outputRow selected (outputIndex indices v u)) v) id &&
    agrees (fun j => outputIndex indices v (rowMap program (outputRow selected j) v)) id

theorem sharp_sound {n : ℕ} (program : Array (Row n)) (selected : Array ℕ)
    (indices : Array (Array (Fin n))) (h : sharpOK program selected indices = true) :
    ∀ v u : Fin n, ∃! j : Fin n, rowMap program (outputRow selected j) v = u := by
  intro v u
  unfold sharpOK at h
  have hv := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at hv
  refine ⟨outputIndex indices v u, agrees_sound hv.1 u, ?_⟩
  intro j hj
  have hleft := agrees_sound hv.2 j
  rw [hj] at hleft
  exact hleft.symm

theorem checked_family {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (program : Array (Row n)) (selected : Array ℕ) (indices : Array (Array (Fin n)))
    (hp : programOK F program = true) (hs : sharpOK program selected indices = true)
    (hbound : ∀ j : Fin n, outputRow selected j < program.size) :
    ∃ P : Fin n → Equiv.Perm (Fin n),
      (∀ j, P j ∈ Subgroup.closure (Set.range F)) ∧
      (∀ j v, P j v = rowMap program (outputRow selected j) v) ∧
      ∀ v u : Fin n, ∃! j, P j v = u := by
  classical
  have hmem (j : Fin n) := program_sound F program hp (outputRow selected j) (hbound j)
  let P (j : Fin n) := Classical.choose (hmem j)
  have hspec (j : Fin n) :=
    Classical.choose_spec (hmem j)
  refine ⟨P, fun j => (hspec j).1, fun j => (hspec j).2, ?_⟩
  intro v u
  obtain ⟨j, hj, hjUnique⟩ := sharp_sound program selected indices hs v u
  exact ⟨j, ((hspec j).2 v).trans hj,
    fun k hk => hjUnique k (((hspec k).2 v).symm.trans hk)⟩

end FaberPermutationCertificate
