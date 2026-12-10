import Mathlib
namespace OMA.S_arxiv_2509_13432
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b2abc7d1cd8fd694e960aa39fcb6d9ba25dda95/statements/arxiv-2509.13432.lean#L15-L17 (via LTS Wiki)
def endpoint {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n)) (w : List (Fin 2)) (v : Fin n) : Fin n :=
  w.foldr (fun i u => F i u) v
end OMA.S_arxiv_2509_13432

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

open OMA.S_arxiv_2509_13432

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R1.lean#L9-L35 (via LTS Wiki)
private theorem positive_word {V : Type} [Fintype V] (F : Fin 2 → Equiv.Perm V)
    {p : Equiv.Perm V} (hp : p ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List (Fin 2), (w.map F).prod = p := by
  classical
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    obtain ⟨i,rfl⟩ := hg
    exact ⟨[i], by simp⟩
  · exact ⟨[], rfl⟩
  · intro g h _ _ hg hh
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨a++b, by simp [ha,hb]⟩
  · intro g _ hg
    obtain ⟨a,ha⟩ := hg
    have hpow (j : ℕ) : ∃ b : List (Fin 2), (b.map F).prod = g^j := by
      induction j with
      | zero => exact ⟨[], by simp⟩
      | succ j hj =>
        obtain ⟨b,hb⟩ := hj
        exact ⟨b++a, by simp [hb,ha,pow_succ]⟩
    have hfinite : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hInv : g^(orderOf g-1) = g⁻¹ := by
      have h := hfinite.unit.inv_val
      change g^(orderOf g-1)*g=1 at h
      exact eq_inv_of_mul_eq_one_left h
    simpa only [hInv] using hpow (orderOf g-1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R3.lean#L90-L96 (via LTS Wiki)
private theorem endpoint_eq_prod_map {n : ℕ}
    (F : Fin 2 → Equiv.Perm (Fin n)) (w : List (Fin 2)) (v : Fin n) :
    endpoint F w v = (w.map F).prod v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show F i (endpoint F w v) = (F i * (w.map F).prod) v
    rw [Equiv.Perm.mul_apply, ih]

-- Word representatives adapted from @MBimrose's free_words.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R3.lean#L98-L179 (via LTS Wiki)
/-- Realize a sharply transitive permutation family by positive words containing the prescribed
empty and one-letter words. -/
theorem words_of_sharp_family {n : ℕ} {I : Type*} [Fintype I] [Nonempty (Fin n)]
    (F : Fin 2 → Equiv.Perm (Fin n)) (P : I → Equiv.Perm (Fin n))
    (hp : ∀ i, P i ∈ Subgroup.closure (Set.range F))
    (hsharp : ∀ v u : Fin n, ∃! i, P i v = u)
    (hone : ∃ i, P i = 1) (hgen : ∀ j, ∃ i, P i = F j)
    (hnonid : ∀ j, F j ≠ 1) (hdiff : Function.Injective F) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  classical
  let word (i : I) : List (Fin 2) :=
    if P i = 1 then []
    else if P i = F 0 then [0]
    else if P i = F 1 then [1]
    else Classical.choose (positive_word F (hp i))
  have hproduct (i : I) : ((word i).map F).prod = P i := by
    unfold word
    by_cases h1 : P i = 1
    · rw [if_pos h1]
      simp [h1]
    · rw [if_neg h1]
      by_cases h0 : P i = F 0
      · rw [if_pos h0]
        simp [h0]
      · rw [if_neg h0]
        by_cases hgen1 : P i = F 1
        · rw [if_pos hgen1]
          simp [hgen1]
        · rw [if_neg hgen1]
          exact Classical.choose_spec (positive_word F (hp i))
  have heval (i : I) (v : Fin n) : endpoint F (word i) v = P i v := by
    rw [endpoint_eq_prod_map, hproduct]
  have hinj : Function.Injective word := by
    intro i j hij
    obtain ⟨v⟩ := ‹Nonempty (Fin n)›
    obtain ⟨q, _, hq⟩ := hsharp v (P i v)
    have hj : P j v = P i v := by rw [← heval i v, hij, heval]
    exact (hq i rfl).trans (hq j hj).symm
  let e : I ↪ List (Fin 2) := ⟨word, hinj⟩
  let W : Finset (List (Fin 2)) := (Finset.univ : Finset I).map e
  refine ⟨W, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hone
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change word i = []
    simp [word, hi]
  · intro j
    obtain ⟨i, hi⟩ := hgen j
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change word i = [j]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simp [word, hi, hnonid 0]
    · have h10 : F 1 ≠ F 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (hdiff h)
      simp [word, hi, hnonid 1, h10]
  · intro v u
    obtain ⟨i, hi, hui⟩ := hsharp v u
    refine ⟨word i, ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, (heval i v).trans hi⟩, ?_⟩
    rintro w ⟨hw, hwu⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hw
    change word j = w at hj
    have hju : P j v = u := by rw [← heval j v, hj]; exact hwu
    rw [← hj, hui j hju]

end OMA.R_arxiv_2509_13432_R1_H2_R1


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


/-!
# A sharply transitive family for Faber’s second 30-vertex coset digraph

Source: https://arxiv.org/pdf/2509.13432v2, §6.3, h = (0 1)(2 3) and s = (0 1 2 3 4).
The program and indexed table are generated from the audited a5-63-slp.json.
Uses the generic permutation certificate verifier and the word-realization lemma.
-/

namespace FaberA5Second

open FaberPermutationCertificate
open OMA.S_arxiv_2509_13432

set_option maxHeartbeats 0
set_option maxRecDepth 8192

local instance : DecidableEq (Equiv.Perm (Fin 5)) :=
  fun p q => decidable_of_iff (∀ x : Fin 5, p x = q x)
    ⟨fun h => Equiv.ext h, fun h x => congrArg (fun f : Equiv.Perm (Fin 5) => f x) h⟩

private def makePerm {n : ℕ} (f g : Fin n → Fin n)
    (hl : agrees (g ∘ f) id = true) (hr : agrees (f ∘ g) id = true) :
    Equiv.Perm (Fin n) where
  toFun := f
  invFun := g
  left_inv := agrees_sound hl
  right_inv := agrees_sound hr

private def aTable : Array (Fin 30) := #[13, 11, 5, 9, 1, 8, 17, 22, 2, 19, 26, 28, 15, 20, 24, 7, 23, 29, 12, 16, 0, 14, 25, 3, 21, 4, 27, 10, 18, 6]
private def aInverse : Array (Fin 30) := #[20, 4, 8, 23, 25, 2, 29, 15, 5, 3, 27, 1, 18, 0, 21, 12, 19, 6, 28, 9, 13, 24, 7, 16, 14, 22, 10, 26, 11, 17]
private def bTable : Array (Fin 30) := #[7, 17, 19, 13, 22, 26, 3, 10, 28, 6, 0, 4, 5, 23, 1, 18, 2, 14, 11, 24, 29, 8, 15, 27, 9, 20, 12, 16, 21, 25]
private def bInverse : Array (Fin 30) := #[10, 14, 16, 6, 11, 12, 9, 0, 21, 24, 7, 18, 26, 3, 17, 22, 27, 1, 15, 2, 25, 28, 4, 13, 19, 29, 5, 23, 8, 20]
private def involutionTable : Array (Fin 5) := #[1, 0, 3, 2, 4]
private def stepTable : Array (Fin 5) := #[1, 2, 3, 4, 0]
private def stepInverse : Array (Fin 5) := #[4, 0, 1, 2, 3]

private def A : Equiv.Perm (Fin 30) :=
  makePerm (arrayMap aTable) (arrayMap aInverse) (by decide +kernel) (by decide +kernel)

private def B : Equiv.Perm (Fin 30) :=
  makePerm (arrayMap bTable) (arrayMap bInverse) (by decide +kernel) (by decide +kernel)

def factors (i : Fin 2) : Equiv.Perm (Fin 30) :=
  if i = 0 then A else B

def involution : Equiv.Perm (Fin 5) :=
  makePerm (arrayMap involutionTable) (arrayMap involutionTable)
    (by decide +kernel) (by decide +kernel)

def step : Equiv.Perm (Fin 5) :=
  makePerm (arrayMap stepTable) (arrayMap stepInverse) (by decide +kernel) (by decide +kernel)

private def representativeTables : Array (Array (Fin 5)) := #[
  #[0, 1, 2, 3, 4],
  #[0, 1, 3, 4, 2],
  #[0, 1, 4, 2, 3],
  #[0, 2, 1, 4, 3],
  #[0, 2, 3, 1, 4],
  #[0, 2, 4, 3, 1],
  #[0, 3, 1, 2, 4],
  #[0, 3, 2, 4, 1],
  #[0, 3, 4, 1, 2],
  #[0, 4, 1, 3, 2],
  #[0, 4, 2, 1, 3],
  #[0, 4, 3, 2, 1],
  #[1, 2, 0, 3, 4],
  #[1, 2, 3, 4, 0],
  #[1, 2, 4, 0, 3],
  #[1, 3, 0, 4, 2],
  #[1, 3, 2, 0, 4],
  #[1, 3, 4, 2, 0],
  #[1, 4, 0, 2, 3],
  #[1, 4, 2, 3, 0],
  #[1, 4, 3, 0, 2],
  #[2, 3, 0, 1, 4],
  #[2, 3, 1, 4, 0],
  #[2, 3, 4, 0, 1],
  #[2, 4, 0, 3, 1],
  #[2, 4, 1, 0, 3],
  #[2, 4, 3, 1, 0],
  #[3, 4, 0, 1, 2],
  #[3, 4, 1, 2, 0],
  #[3, 4, 2, 0, 1]]

private def representativeInverseTables : Array (Array (Fin 5)) := #[
  #[0, 1, 2, 3, 4],
  #[0, 1, 4, 2, 3],
  #[0, 1, 3, 4, 2],
  #[0, 2, 1, 4, 3],
  #[0, 3, 1, 2, 4],
  #[0, 4, 1, 3, 2],
  #[0, 2, 3, 1, 4],
  #[0, 4, 2, 1, 3],
  #[0, 3, 4, 1, 2],
  #[0, 2, 4, 3, 1],
  #[0, 3, 2, 4, 1],
  #[0, 4, 3, 2, 1],
  #[2, 0, 1, 3, 4],
  #[4, 0, 1, 2, 3],
  #[3, 0, 1, 4, 2],
  #[2, 0, 4, 1, 3],
  #[3, 0, 2, 1, 4],
  #[4, 0, 3, 1, 2],
  #[2, 0, 3, 4, 1],
  #[4, 0, 2, 3, 1],
  #[3, 0, 4, 2, 1],
  #[2, 3, 0, 1, 4],
  #[4, 2, 0, 1, 3],
  #[3, 4, 0, 1, 2],
  #[2, 4, 0, 3, 1],
  #[3, 2, 0, 4, 1],
  #[4, 3, 0, 2, 1],
  #[2, 3, 4, 0, 1],
  #[4, 2, 3, 0, 1],
  #[3, 4, 2, 0, 1]]

private def repMap (i : Fin 30) : Fin 5 → Fin 5 :=
  arrayMap (representativeTables[i.val]?.getD #[])

private def repInverse (i : Fin 30) : Fin 5 → Fin 5 :=
  arrayMap (representativeInverseTables[i.val]?.getD #[])

private theorem repInvChecks :
    ∀ i : Fin 30, agrees (repInverse i ∘ repMap i) id = true ∧
      agrees (repMap i ∘ repInverse i) id = true := by decide +kernel

def representative (i : Fin 30) : Equiv.Perm (Fin 5) :=
  makePerm (repMap i) (repInverse i) (repInvChecks i).1 (repInvChecks i).2

def cosetMember (label : Fin 30 × Fin 2) : Equiv.Perm (Fin 5) :=
  if label.2 = 0 then representative label.1 else representative label.1 * involution

private def programPart0 : Array (Row 30) := #[
  ⟨.one, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.generator 0, #[13, 11, 5, 9, 1, 8, 17, 22, 2, 19, 26, 28, 15, 20, 24, 7, 23, 29, 12, 16, 0, 14, 25, 3, 21, 4, 27, 10, 18, 6]⟩,
  ⟨.generator 1, #[7, 17, 19, 13, 22, 26, 3, 10, 28, 6, 0, 4, 5, 23, 1, 18, 2, 14, 11, 24, 29, 8, 15, 27, 9, 20, 12, 16, 21, 25]⟩,
  ⟨.inverse 1, #[20, 4, 8, 23, 25, 2, 29, 15, 5, 3, 27, 1, 18, 0, 21, 12, 19, 6, 28, 9, 13, 24, 7, 16, 14, 22, 10, 26, 11, 17]⟩,
  ⟨.inverse 2, #[10, 14, 16, 6, 11, 12, 9, 0, 21, 24, 7, 18, 26, 3, 17, 22, 27, 1, 15, 2, 25, 28, 4, 13, 19, 29, 5, 23, 8, 20]⟩,
  ⟨.product 1 1, #[20, 28, 8, 19, 11, 2, 29, 25, 5, 16, 27, 18, 7, 0, 21, 22, 3, 6, 15, 23, 13, 24, 4, 9, 14, 1, 10, 26, 12, 17]⟩,
  ⟨.inverse 5, #[13, 25, 5, 16, 22, 8, 17, 12, 2, 23, 26, 4, 28, 20, 24, 18, 9, 29, 11, 3, 0, 14, 15, 19, 21, 7, 27, 10, 1, 6]⟩,
  ⟨.product 2 1, #[23, 4, 26, 6, 17, 28, 14, 15, 19, 24, 12, 21, 18, 29, 9, 10, 27, 25, 5, 2, 7, 1, 20, 13, 8, 22, 16, 0, 11, 3]⟩,
  ⟨.product 1 2, #[22, 29, 16, 20, 25, 27, 9, 26, 18, 17, 13, 1, 8, 3, 11, 12, 5, 24, 28, 21, 6, 2, 7, 10, 19, 0, 15, 23, 14, 4]⟩,
  ⟨.product 2 2, #[10, 14, 24, 23, 15, 12, 13, 0, 21, 3, 7, 22, 26, 27, 17, 11, 19, 1, 4, 9, 25, 28, 18, 16, 6, 29, 5, 2, 8, 20]⟩,
  ⟨.product 2 5, #[29, 21, 28, 24, 4, 19, 25, 20, 26, 2, 16, 11, 10, 7, 8, 15, 13, 3, 18, 27, 23, 9, 22, 6, 1, 17, 0, 12, 5, 14]⟩,
  ⟨.product 1 7, #[3, 1, 27, 17, 29, 18, 24, 7, 16, 21, 15, 14, 12, 6, 19, 26, 10, 4, 8, 5, 22, 11, 0, 20, 2, 25, 23, 13, 28, 9]⟩,
  ⟨.product 2 7, #[27, 22, 12, 3, 14, 21, 1, 18, 24, 9, 5, 8, 11, 25, 6, 0, 16, 20, 26, 19, 10, 17, 29, 23, 28, 15, 2, 7, 4, 13]⟩,
  ⟨.product 1 8, #[25, 6, 23, 0, 4, 10, 19, 27, 12, 29, 20, 11, 2, 9, 28, 15, 8, 21, 18, 14, 17, 5, 22, 26, 16, 13, 7, 3, 24, 1]⟩,
  ⟨.product 2 8, #[15, 25, 2, 29, 20, 16, 6, 12, 11, 14, 23, 17, 28, 13, 4, 5, 26, 9, 21, 8, 3, 19, 10, 0, 24, 7, 18, 27, 1, 22]⟩,
  ⟨.product 1 9, #[26, 24, 21, 3, 7, 15, 20, 13, 14, 9, 22, 25, 27, 10, 29, 28, 16, 11, 1, 19, 4, 18, 12, 23, 17, 6, 8, 5, 2, 0]⟩]

private def programPart1 : Array (Row 30) := #[
  ⟨.product 1 11, #[9, 11, 10, 29, 6, 12, 21, 22, 23, 14, 7, 24, 15, 17, 16, 27, 26, 1, 2, 8, 25, 28, 13, 0, 5, 4, 3, 20, 18, 19]⟩,
  ⟨.product 2 12, #[16, 15, 5, 13, 1, 8, 17, 11, 9, 6, 26, 28, 4, 20, 3, 7, 2, 29, 12, 24, 0, 14, 25, 27, 21, 18, 19, 10, 22, 23]⟩,
  ⟨.product 1 13, #[4, 17, 3, 13, 1, 26, 16, 10, 15, 6, 0, 28, 5, 19, 18, 7, 2, 14, 12, 24, 29, 8, 25, 27, 23, 20, 22, 9, 21, 11]⟩,
  ⟨.product 1 16, #[19, 28, 26, 6, 17, 15, 14, 25, 3, 24, 22, 21, 7, 29, 23, 10, 27, 11, 5, 2, 4, 18, 20, 13, 8, 1, 9, 0, 12, 16]⟩,
  ⟨.product 2 17, #[2, 18, 26, 23, 17, 28, 14, 4, 6, 3, 12, 21, 22, 29, 13, 10, 19, 25, 5, 9, 7, 1, 20, 16, 8, 11, 24, 0, 15, 27]⟩,
  ⟨.product 1 18, #[1, 29, 9, 20, 11, 27, 23, 26, 7, 17, 13, 18, 8, 16, 12, 22, 5, 24, 15, 21, 6, 2, 4, 10, 3, 0, 25, 19, 14, 28]⟩,
  ⟨.product 1 5, #[0, 18, 2, 16, 28, 5, 6, 4, 8, 23, 10, 12, 22, 13, 14, 25, 9, 17, 7, 3, 20, 21, 1, 19, 24, 11, 26, 27, 15, 29]⟩,
  ⟨.product 22 18, #[28, 17, 16, 13, 18, 26, 9, 10, 25, 6, 0, 15, 5, 3, 7, 4, 2, 14, 22, 24, 29, 8, 11, 27, 19, 20, 1, 23, 21, 12]⟩,
  ⟨.product 22 22, #[0, 7, 2, 9, 15, 5, 6, 28, 8, 19, 10, 22, 1, 13, 14, 11, 23, 17, 4, 16, 20, 21, 18, 3, 24, 12, 26, 27, 25, 29]⟩,
  ⟨.product 2 9, #[0, 1, 9, 27, 18, 5, 23, 7, 8, 13, 10, 15, 12, 16, 14, 4, 24, 17, 22, 6, 20, 21, 11, 2, 3, 25, 26, 19, 28, 29]⟩,
  ⟨.product 25 22, #[0, 22, 9, 24, 28, 5, 23, 18, 8, 2, 10, 12, 11, 16, 14, 25, 13, 17, 7, 27, 20, 21, 1, 6, 3, 15, 26, 19, 4, 29]⟩,
  ⟨.product 25 26, #[0, 11, 13, 3, 28, 5, 2, 22, 8, 9, 10, 12, 15, 24, 14, 25, 16, 17, 7, 19, 20, 21, 1, 23, 27, 4, 26, 6, 18, 29]⟩,
  ⟨.product 22 27, #[0, 12, 13, 16, 15, 5, 2, 1, 8, 23, 10, 22, 25, 24, 14, 11, 9, 17, 4, 3, 20, 21, 18, 19, 27, 28, 26, 6, 7, 29]⟩,
  ⟨.inverse 28, #[0, 7, 6, 19, 18, 5, 27, 28, 8, 16, 10, 15, 1, 2, 14, 4, 3, 17, 22, 23, 20, 21, 11, 9, 13, 12, 26, 24, 25, 29]⟩,
  ⟨.product 25 25, #[0, 1, 13, 19, 22, 5, 2, 7, 8, 16, 10, 4, 12, 24, 14, 18, 3, 17, 11, 23, 20, 21, 15, 9, 27, 25, 26, 6, 28, 29]⟩,
  ⟨.product 25 30, #[0, 1, 16, 6, 11, 5, 9, 7, 8, 24, 10, 18, 12, 3, 14, 22, 27, 17, 15, 2, 20, 21, 4, 13, 19, 25, 26, 23, 28, 29]⟩]

private def programPart2 : Array (Row 30) := #[
  ⟨.inverse 31, #[0, 1, 19, 13, 22, 5, 3, 7, 8, 6, 10, 4, 12, 23, 14, 18, 2, 17, 11, 24, 20, 21, 15, 27, 9, 25, 26, 16, 28, 29]⟩,
  ⟨.product 25 31, #[0, 1, 24, 23, 15, 5, 13, 7, 8, 3, 10, 22, 12, 27, 14, 11, 19, 17, 4, 9, 20, 21, 18, 16, 6, 25, 26, 2, 28, 29]⟩,
  ⟨.inverse 33, #[0, 1, 27, 9, 18, 5, 24, 7, 8, 19, 10, 15, 12, 6, 14, 4, 23, 17, 22, 16, 20, 21, 11, 3, 2, 25, 26, 13, 28, 29]⟩,
  ⟨.product 25 33, #[0, 1, 3, 2, 4, 5, 16, 7, 8, 27, 10, 11, 12, 19, 14, 15, 6, 17, 18, 13, 20, 21, 22, 24, 23, 25, 26, 9, 28, 29]⟩,
  ⟨.product 25 5, #[20, 28, 8, 6, 15, 9, 29, 25, 5, 24, 19, 22, 7, 0, 21, 11, 27, 23, 4, 2, 16, 3, 18, 13, 14, 1, 10, 26, 12, 17]⟩,
  ⟨.product 6 36, #[0, 1, 2, 17, 18, 23, 6, 7, 8, 21, 3, 15, 12, 13, 14, 4, 10, 19, 22, 5, 9, 16, 11, 20, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 5, #[9, 28, 8, 5, 15, 2, 29, 25, 23, 10, 27, 22, 7, 0, 16, 11, 17, 6, 4, 20, 13, 24, 18, 21, 14, 1, 3, 26, 12, 19]⟩,
  ⟨.product 37 25, #[0, 1, 21, 27, 22, 23, 20, 7, 8, 13, 3, 4, 12, 10, 14, 18, 24, 19, 11, 6, 9, 16, 15, 2, 17, 25, 26, 5, 28, 29]⟩,
  ⟨.product 37 31, #[0, 1, 10, 6, 15, 23, 21, 7, 8, 24, 3, 22, 12, 17, 14, 11, 27, 19, 4, 2, 9, 16, 18, 13, 5, 25, 26, 20, 28, 29]⟩,
  ⟨.inverse 37, #[0, 1, 2, 10, 15, 19, 6, 7, 8, 20, 16, 22, 12, 13, 14, 11, 21, 3, 4, 17, 23, 9, 18, 5, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 37, #[0, 1, 2, 19, 22, 20, 6, 7, 8, 16, 17, 4, 12, 13, 14, 18, 3, 5, 11, 23, 21, 10, 15, 9, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 42, #[0, 1, 2, 16, 11, 17, 6, 7, 8, 23, 21, 18, 12, 13, 14, 22, 9, 10, 15, 3, 5, 20, 4, 19, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 42, #[0, 1, 2, 5, 11, 9, 6, 7, 8, 10, 19, 18, 12, 13, 14, 22, 17, 23, 15, 20, 16, 3, 4, 21, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 44, #[0, 1, 2, 23, 15, 21, 6, 7, 8, 3, 5, 22, 12, 13, 14, 11, 19, 20, 4, 9, 10, 17, 18, 16, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 45, #[0, 1, 2, 9, 18, 10, 6, 7, 8, 19, 20, 15, 12, 13, 14, 4, 23, 21, 22, 16, 17, 5, 11, 3, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 1, #[13, 15, 23, 21, 1, 8, 19, 11, 2, 5, 26, 28, 4, 9, 24, 7, 20, 29, 12, 10, 0, 14, 25, 17, 16, 18, 27, 3, 22, 6]⟩]

private def programPart3 : Array (Row 30) := #[
  ⟨.product 3 47, #[0, 12, 16, 24, 4, 5, 9, 1, 8, 2, 10, 11, 25, 3, 14, 15, 13, 17, 18, 27, 20, 21, 22, 6, 19, 28, 26, 23, 7, 29]⟩,
  ⟨.product 29 48, #[0, 1, 3, 13, 18, 5, 16, 7, 8, 6, 10, 15, 12, 19, 14, 4, 2, 17, 22, 24, 20, 21, 11, 27, 23, 25, 26, 9, 28, 29]⟩,
  ⟨.product 35 49, #[0, 1, 2, 19, 18, 5, 6, 7, 8, 16, 10, 15, 12, 13, 14, 4, 3, 17, 22, 23, 20, 21, 11, 9, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 43 50, #[0, 1, 2, 3, 15, 17, 6, 7, 8, 9, 21, 22, 12, 13, 14, 11, 16, 10, 4, 19, 5, 20, 18, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 51 5, #[5, 28, 8, 19, 22, 2, 29, 25, 17, 16, 27, 4, 7, 0, 20, 18, 3, 6, 11, 23, 13, 24, 15, 9, 14, 1, 21, 26, 12, 10]⟩,
  ⟨.product 51 8, #[18, 29, 16, 5, 25, 27, 9, 26, 4, 10, 13, 1, 8, 3, 22, 12, 17, 24, 28, 20, 6, 2, 7, 21, 19, 0, 11, 23, 14, 15]⟩,
  ⟨.product 51 9, #[21, 14, 24, 23, 11, 12, 13, 0, 20, 3, 7, 18, 26, 27, 10, 22, 19, 1, 15, 9, 25, 28, 4, 16, 6, 29, 17, 2, 8, 5]⟩,
  ⟨.product 1 52, #[8, 18, 2, 16, 25, 5, 6, 4, 29, 23, 10, 1, 22, 13, 0, 12, 9, 17, 28, 3, 20, 21, 7, 19, 24, 11, 14, 27, 15, 26]⟩,
  ⟨.product 51 22, #[0, 4, 2, 16, 28, 17, 6, 15, 8, 23, 21, 12, 18, 13, 14, 25, 9, 10, 7, 3, 5, 20, 1, 19, 24, 22, 26, 27, 11, 29]⟩,
  ⟨.product 22 56, #[0, 28, 2, 9, 15, 17, 6, 25, 8, 19, 21, 22, 7, 13, 14, 11, 23, 10, 4, 16, 5, 20, 18, 3, 24, 1, 26, 27, 12, 29]⟩,
  ⟨.product 51 56, #[0, 15, 2, 16, 28, 10, 6, 11, 8, 23, 20, 12, 4, 13, 14, 25, 9, 21, 7, 3, 17, 5, 1, 19, 24, 18, 26, 27, 22, 29]⟩,
  ⟨.product 22 58, #[0, 25, 2, 9, 15, 10, 6, 12, 8, 19, 20, 22, 28, 13, 14, 11, 23, 21, 4, 16, 17, 5, 18, 3, 24, 7, 26, 27, 1, 29]⟩,
  ⟨.product 51 39, #[0, 1, 20, 27, 18, 23, 5, 7, 8, 13, 3, 15, 12, 21, 14, 4, 24, 19, 22, 6, 9, 16, 11, 2, 10, 25, 26, 17, 28, 29]⟩,
  ⟨.product 51 60, #[0, 1, 5, 27, 4, 23, 17, 7, 8, 13, 3, 11, 12, 20, 14, 15, 24, 19, 18, 6, 9, 16, 22, 2, 21, 25, 26, 10, 28, 29]⟩,
  ⟨.product 37 61, #[0, 1, 23, 27, 18, 20, 19, 7, 8, 13, 17, 15, 12, 9, 14, 4, 24, 5, 22, 6, 21, 10, 11, 2, 16, 25, 26, 3, 28, 29]⟩,
  ⟨.product 51 37, #[0, 1, 2, 10, 4, 23, 6, 7, 8, 20, 3, 11, 12, 13, 14, 15, 21, 19, 18, 17, 9, 16, 22, 5, 24, 25, 26, 27, 28, 29]⟩]

private def programPart4 : Array (Row 30) := #[
  ⟨.product 51 63, #[0, 1, 2, 21, 15, 23, 6, 7, 8, 5, 3, 22, 12, 13, 14, 11, 20, 19, 4, 10, 9, 16, 18, 17, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 64, #[0, 1, 2, 16, 4, 20, 6, 7, 8, 23, 17, 11, 12, 13, 14, 15, 9, 5, 18, 3, 21, 10, 22, 19, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 51, #[0, 1, 2, 3, 18, 20, 6, 7, 8, 9, 17, 15, 12, 13, 14, 4, 16, 5, 22, 19, 21, 10, 11, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 51 51, #[0, 1, 2, 3, 11, 10, 6, 7, 8, 9, 20, 18, 12, 13, 14, 22, 16, 21, 15, 19, 17, 5, 4, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 67, #[0, 1, 2, 3, 22, 21, 6, 7, 8, 9, 5, 4, 12, 13, 14, 18, 16, 20, 11, 19, 10, 17, 15, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 2, #[7, 19, 5, 13, 11, 26, 17, 3, 28, 6, 0, 18, 23, 20, 1, 22, 2, 14, 15, 24, 29, 8, 4, 27, 21, 9, 12, 10, 16, 25]⟩,
  ⟨.product 4 69, #[0, 2, 12, 3, 18, 5, 1, 6, 8, 9, 10, 15, 13, 25, 14, 4, 16, 17, 22, 19, 20, 21, 11, 23, 28, 24, 26, 7, 27, 29]⟩,
  ⟨.product 70 1, #[25, 15, 5, 9, 2, 8, 17, 11, 12, 19, 26, 27, 4, 20, 28, 6, 23, 29, 13, 16, 0, 14, 24, 3, 21, 18, 7, 10, 22, 1]⟩,
  ⟨.product 70 2, #[6, 17, 19, 25, 11, 26, 3, 10, 27, 1, 0, 18, 5, 23, 2, 22, 12, 14, 15, 28, 29, 8, 4, 7, 9, 20, 13, 16, 21, 24]⟩,
  ⟨.product 22 71, #[11, 25, 5, 23, 2, 8, 17, 12, 22, 3, 26, 27, 28, 20, 15, 6, 19, 29, 13, 9, 0, 14, 24, 16, 21, 7, 4, 10, 1, 18]⟩,
  ⟨.product 70 71, #[24, 4, 5, 9, 12, 8, 17, 15, 13, 19, 26, 7, 18, 20, 27, 1, 23, 29, 25, 16, 0, 14, 28, 3, 21, 22, 6, 10, 11, 2]⟩,
  ⟨.product 70 20, #[12, 22, 26, 23, 17, 27, 14, 18, 1, 3, 13, 21, 11, 29, 25, 10, 19, 24, 5, 9, 6, 2, 20, 16, 8, 15, 28, 0, 4, 7]⟩,
  ⟨.product 70 22, #[0, 22, 12, 16, 27, 5, 1, 18, 8, 23, 10, 13, 11, 25, 14, 24, 9, 17, 6, 3, 20, 21, 2, 19, 28, 15, 26, 7, 4, 29]⟩,
  ⟨.product 70 70, #[0, 12, 13, 3, 22, 5, 2, 1, 8, 9, 10, 4, 25, 24, 14, 18, 16, 17, 11, 19, 20, 21, 15, 23, 27, 28, 26, 6, 7, 29]⟩,
  ⟨.inverse 77, #[0, 7, 6, 3, 11, 5, 27, 28, 8, 9, 10, 18, 1, 2, 14, 22, 16, 17, 15, 19, 20, 21, 4, 23, 13, 12, 26, 24, 25, 29]⟩,
  ⟨.product 25 70, #[0, 9, 12, 27, 22, 5, 1, 23, 8, 13, 10, 4, 16, 25, 14, 18, 24, 17, 11, 6, 20, 21, 15, 2, 28, 3, 26, 7, 19, 29]⟩]

private def programPart5 : Array (Row 30) := #[
  ⟨.product 70 24, #[0, 6, 12, 9, 4, 5, 1, 27, 8, 19, 10, 11, 2, 25, 14, 15, 23, 17, 18, 16, 20, 21, 22, 3, 28, 13, 26, 7, 24, 29]⟩,
  ⟨.product 70 76, #[0, 11, 13, 16, 7, 5, 2, 22, 8, 23, 10, 25, 15, 24, 14, 28, 9, 17, 1, 3, 20, 21, 12, 19, 27, 4, 26, 6, 18, 29]⟩,
  ⟨.inverse 81, #[0, 18, 6, 19, 25, 5, 27, 4, 8, 16, 10, 1, 22, 2, 14, 12, 3, 17, 28, 23, 20, 21, 7, 9, 13, 11, 26, 24, 15, 29]⟩,
  ⟨.product 70 77, #[0, 13, 25, 3, 11, 5, 12, 2, 8, 9, 10, 18, 24, 28, 14, 22, 16, 17, 15, 19, 20, 21, 4, 23, 7, 27, 26, 1, 6, 29]⟩,
  ⟨.product 22 79, #[0, 23, 22, 27, 1, 5, 18, 19, 8, 13, 10, 28, 9, 11, 14, 7, 24, 17, 12, 6, 20, 21, 25, 2, 15, 16, 26, 4, 3, 29]⟩,
  ⟨.product 70 57, #[0, 27, 12, 9, 4, 17, 1, 24, 8, 19, 21, 11, 6, 25, 14, 15, 23, 10, 18, 16, 5, 20, 22, 3, 28, 2, 26, 7, 13, 29]⟩,
  ⟨.product 70 59, #[0, 24, 12, 9, 4, 10, 1, 13, 8, 19, 20, 11, 27, 25, 14, 15, 23, 21, 18, 16, 17, 5, 22, 3, 28, 6, 26, 7, 2, 29]⟩,
  ⟨.product 78 48, #[0, 1, 16, 13, 11, 5, 9, 7, 8, 6, 10, 18, 12, 3, 14, 22, 2, 17, 15, 24, 20, 21, 4, 27, 19, 25, 26, 23, 28, 29]⟩,
  ⟨.product 32 87, #[0, 1, 2, 23, 4, 5, 6, 7, 8, 3, 10, 11, 12, 13, 14, 15, 19, 17, 18, 9, 20, 21, 22, 16, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 46 88, #[0, 1, 2, 3, 18, 10, 6, 7, 8, 9, 20, 15, 12, 13, 14, 4, 16, 21, 22, 19, 17, 5, 11, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 51 89, #[0, 1, 2, 3, 4, 21, 6, 7, 8, 9, 5, 11, 12, 13, 14, 15, 16, 20, 18, 19, 10, 17, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 90 39, #[0, 1, 17, 27, 22, 23, 10, 7, 8, 13, 3, 4, 12, 5, 14, 18, 24, 19, 11, 6, 9, 16, 15, 2, 20, 25, 26, 21, 28, 29]⟩,
  ⟨.product 37 91, #[0, 1, 19, 27, 11, 20, 3, 7, 8, 13, 17, 18, 12, 23, 14, 22, 24, 5, 15, 6, 21, 10, 4, 2, 9, 25, 26, 16, 28, 29]⟩,
  ⟨.product 25 92, #[0, 1, 6, 19, 15, 20, 27, 7, 8, 16, 17, 22, 12, 2, 14, 11, 3, 5, 4, 23, 21, 10, 18, 9, 13, 25, 26, 24, 28, 29]⟩,
  ⟨.product 90 37, #[0, 1, 2, 20, 18, 23, 6, 7, 8, 17, 3, 15, 12, 13, 14, 4, 5, 19, 22, 21, 9, 16, 11, 10, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 94, #[0, 1, 2, 9, 22, 20, 6, 7, 8, 19, 17, 4, 12, 13, 14, 18, 23, 5, 11, 16, 21, 10, 15, 3, 24, 25, 26, 27, 28, 29]⟩]

private def programPart6 : Array (Row 30) := #[
  ⟨.inverse 90, #[0, 1, 2, 3, 4, 10, 6, 7, 8, 9, 20, 11, 12, 13, 14, 15, 16, 21, 18, 19, 17, 5, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 90 90, #[0, 1, 2, 3, 4, 17, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 10, 18, 19, 5, 20, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 97, #[0, 1, 2, 3, 4, 20, 6, 7, 8, 9, 17, 11, 12, 13, 14, 15, 16, 5, 18, 19, 21, 10, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 7, #[20, 18, 26, 6, 19, 28, 14, 4, 5, 24, 12, 16, 22, 29, 21, 3, 27, 25, 23, 2, 7, 1, 9, 13, 8, 11, 10, 0, 15, 17]⟩,
  ⟨.product 6 99, #[0, 11, 27, 17, 3, 1, 24, 22, 8, 21, 28, 9, 15, 6, 14, 16, 10, 7, 19, 5, 12, 25, 23, 20, 2, 4, 26, 13, 18, 29]⟩,
  ⟨.product 82 100, #[0, 1, 24, 17, 19, 18, 13, 7, 8, 21, 15, 16, 12, 27, 14, 3, 10, 4, 23, 5, 22, 11, 9, 20, 6, 25, 26, 2, 28, 29]⟩,
  ⟨.product 34 101, #[0, 1, 2, 17, 16, 22, 6, 7, 8, 21, 4, 23, 12, 13, 14, 9, 10, 18, 3, 5, 11, 15, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 41 102, #[0, 1, 2, 3, 21, 18, 6, 7, 8, 9, 15, 5, 12, 13, 14, 20, 16, 4, 10, 19, 22, 11, 17, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 103 8, #[17, 29, 16, 22, 25, 27, 9, 26, 10, 4, 13, 1, 8, 3, 5, 12, 18, 24, 28, 11, 6, 2, 7, 15, 19, 0, 20, 23, 14, 21]⟩,
  ⟨.product 2 104, #[14, 25, 2, 15, 20, 16, 6, 12, 0, 22, 23, 17, 28, 13, 26, 5, 11, 9, 21, 4, 3, 19, 10, 18, 24, 7, 29, 27, 1, 8]⟩,
  ⟨.product 103 22, #[0, 10, 2, 16, 28, 18, 6, 21, 8, 23, 15, 12, 17, 13, 14, 25, 9, 4, 7, 3, 22, 11, 1, 19, 24, 5, 26, 27, 20, 29]⟩,
  ⟨.product 103 76, #[0, 17, 12, 16, 27, 18, 1, 10, 8, 23, 15, 13, 5, 25, 14, 24, 9, 4, 6, 3, 22, 11, 2, 19, 28, 20, 26, 7, 21, 29]⟩,
  ⟨.product 37 106, #[0, 3, 2, 10, 28, 22, 6, 16, 8, 20, 4, 12, 19, 13, 14, 25, 21, 18, 7, 17, 11, 15, 1, 5, 24, 23, 26, 27, 9, 29]⟩,
  ⟨.product 37 107, #[0, 19, 12, 10, 27, 22, 1, 3, 8, 20, 4, 13, 23, 25, 14, 24, 21, 18, 6, 17, 11, 15, 2, 5, 28, 9, 26, 7, 16, 29]⟩,
  ⟨.product 90 107, #[0, 20, 12, 16, 27, 18, 1, 5, 8, 23, 15, 13, 21, 25, 14, 24, 9, 4, 6, 3, 22, 11, 2, 19, 28, 10, 26, 7, 17, 29]⟩,
  ⟨.product 103 60, #[0, 1, 22, 27, 10, 23, 18, 7, 8, 13, 3, 20, 12, 11, 14, 21, 24, 19, 17, 6, 9, 16, 5, 2, 15, 25, 26, 4, 28, 29]⟩]

private def programPart7 : Array (Row 30) := #[
  ⟨.product 103 91, #[0, 1, 4, 27, 17, 23, 15, 7, 8, 13, 3, 21, 12, 18, 14, 10, 24, 19, 5, 6, 9, 16, 20, 2, 22, 25, 26, 11, 28, 29]⟩,
  ⟨.product 103 61, #[0, 1, 18, 27, 21, 23, 4, 7, 8, 13, 3, 5, 12, 22, 14, 20, 24, 19, 10, 6, 9, 16, 17, 2, 11, 25, 26, 15, 28, 29]⟩,
  ⟨.product 103 37, #[0, 1, 2, 4, 10, 23, 6, 7, 8, 11, 3, 20, 12, 13, 14, 21, 15, 19, 17, 18, 9, 16, 5, 22, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 37 114, #[0, 1, 2, 18, 3, 20, 6, 7, 8, 15, 17, 9, 12, 13, 14, 16, 4, 5, 19, 22, 21, 10, 23, 11, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 103 94, #[0, 1, 2, 22, 10, 23, 6, 7, 8, 4, 3, 20, 12, 13, 14, 21, 18, 19, 17, 11, 9, 16, 5, 15, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 103 51, #[0, 1, 2, 3, 20, 4, 6, 7, 8, 9, 11, 17, 12, 13, 14, 5, 16, 15, 21, 19, 18, 22, 10, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.inverse 117, #[0, 1, 2, 3, 5, 15, 6, 7, 8, 9, 22, 10, 12, 13, 14, 17, 16, 11, 20, 19, 4, 18, 21, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 90 103, #[0, 1, 2, 3, 17, 18, 6, 7, 8, 9, 15, 21, 12, 13, 14, 10, 16, 4, 5, 19, 22, 11, 20, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 90 117, #[0, 1, 2, 3, 10, 4, 6, 7, 8, 9, 11, 20, 12, 13, 14, 21, 16, 15, 17, 19, 18, 22, 5, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨.product 105 24, #[14, 12, 2, 22, 5, 16, 6, 1, 0, 4, 23, 10, 25, 13, 26, 17, 18, 9, 20, 11, 3, 19, 21, 15, 24, 28, 29, 27, 7, 8]⟩,
  ⟨.product 121 30, #[14, 12, 13, 11, 21, 16, 2, 1, 0, 18, 23, 5, 25, 24, 26, 20, 22, 9, 10, 15, 3, 19, 17, 4, 27, 28, 29, 6, 7, 8]⟩,
  ⟨.product 122 64, #[14, 12, 13, 19, 20, 4, 2, 1, 0, 16, 11, 17, 25, 24, 26, 5, 3, 15, 21, 23, 18, 22, 10, 9, 27, 28, 29, 6, 7, 8]⟩,
  ⟨.product 123 117, #[14, 12, 13, 19, 18, 20, 2, 1, 0, 16, 17, 15, 25, 24, 26, 4, 3, 5, 22, 23, 21, 10, 11, 9, 27, 28, 29, 6, 7, 8]⟩,
  ⟨.product 15 81, #[26, 25, 10, 16, 13, 15, 21, 12, 14, 23, 22, 6, 28, 17, 29, 2, 9, 11, 24, 3, 4, 18, 27, 19, 5, 7, 8, 20, 1, 0]⟩,
  ⟨.product 125 113, #[26, 25, 24, 20, 18, 19, 13, 12, 14, 17, 16, 15, 28, 27, 29, 4, 5, 3, 22, 21, 23, 9, 11, 10, 6, 7, 8, 2, 1, 0]⟩,
  ⟨.product 126 94, #[26, 25, 24, 23, 22, 10, 13, 12, 14, 3, 20, 4, 28, 27, 29, 18, 19, 21, 11, 9, 17, 5, 15, 16, 6, 7, 8, 2, 1, 0]⟩]

private def programPart8 : Array (Row 30) := #[
  ⟨.product 127 66, #[26, 25, 24, 23, 11, 17, 13, 12, 14, 3, 21, 18, 28, 27, 29, 22, 19, 10, 15, 9, 5, 20, 4, 16, 6, 7, 8, 2, 1, 0]⟩,
  ⟨.product 128 96, #[26, 25, 24, 23, 11, 21, 13, 12, 14, 3, 5, 18, 28, 27, 29, 22, 19, 20, 15, 9, 10, 17, 4, 16, 6, 7, 8, 2, 1, 0]⟩,
  ⟨.product 10 70, #[29, 28, 10, 24, 18, 19, 21, 25, 26, 2, 16, 15, 7, 17, 8, 4, 13, 3, 22, 27, 23, 9, 11, 6, 5, 1, 0, 20, 12, 14]⟩,
  ⟨.product 130 92, #[29, 28, 27, 20, 15, 23, 24, 25, 26, 17, 3, 22, 7, 6, 8, 11, 5, 19, 4, 21, 9, 16, 18, 10, 2, 1, 0, 13, 12, 14]⟩,
  ⟨.product 131 64, #[29, 28, 27, 16, 11, 10, 24, 25, 26, 23, 20, 18, 7, 6, 8, 22, 9, 21, 15, 3, 17, 5, 4, 19, 2, 1, 0, 13, 12, 14]⟩,
  ⟨.product 132 66, #[29, 28, 27, 16, 15, 17, 24, 25, 26, 23, 21, 22, 7, 6, 8, 11, 9, 10, 4, 3, 5, 20, 18, 19, 2, 1, 0, 13, 12, 14]⟩,
  ⟨.product 133 97, #[29, 28, 27, 16, 15, 10, 24, 25, 26, 23, 20, 22, 7, 6, 8, 11, 9, 21, 4, 3, 17, 5, 18, 19, 2, 1, 0, 13, 12, 14]⟩,
  ⟨.product 55 76, #[8, 7, 22, 9, 27, 5, 18, 28, 29, 19, 10, 13, 1, 11, 0, 24, 23, 17, 6, 16, 20, 21, 2, 3, 15, 12, 14, 4, 25, 26]⟩,
  ⟨.product 135 113, #[8, 7, 6, 4, 21, 3, 27, 28, 29, 11, 9, 5, 1, 2, 0, 20, 15, 16, 10, 18, 19, 23, 17, 22, 13, 12, 14, 24, 25, 26]⟩,
  ⟨.product 136 118, #[8, 7, 6, 4, 3, 20, 27, 28, 29, 11, 17, 9, 1, 2, 0, 16, 15, 5, 19, 18, 21, 10, 23, 22, 13, 12, 14, 24, 25, 26]⟩,
  ⟨.product 137 96, #[8, 7, 6, 4, 3, 17, 27, 28, 29, 11, 21, 9, 1, 2, 0, 16, 15, 10, 19, 18, 5, 20, 23, 22, 13, 12, 14, 24, 25, 26]⟩,
  ⟨.product 21 59, #[1, 0, 9, 17, 22, 13, 23, 8, 7, 21, 6, 4, 14, 16, 12, 18, 10, 2, 11, 5, 24, 27, 15, 20, 3, 26, 25, 19, 29, 28]⟩,
  ⟨.product 139 33, #[1, 0, 3, 20, 18, 13, 16, 8, 7, 17, 6, 15, 14, 19, 12, 4, 5, 2, 22, 21, 24, 27, 11, 10, 23, 26, 25, 9, 29, 28]⟩,
  ⟨.product 140 37, #[1, 0, 3, 2, 22, 10, 16, 8, 7, 27, 20, 4, 14, 19, 12, 18, 6, 21, 11, 13, 17, 5, 15, 24, 23, 26, 25, 9, 29, 28]⟩,
  ⟨.product 141 103, #[1, 0, 3, 2, 5, 11, 16, 8, 7, 27, 18, 10, 14, 19, 12, 17, 6, 22, 20, 13, 15, 4, 21, 24, 23, 26, 25, 9, 29, 28]⟩,
  ⟨.product 142 90, #[1, 0, 3, 2, 5, 4, 16, 8, 7, 27, 11, 10, 14, 19, 12, 17, 6, 15, 20, 13, 18, 22, 21, 24, 23, 26, 25, 9, 29, 28]⟩]

private def programPart9 : Array (Row 30) := #[
  ⟨.product 75 80, #[12, 14, 11, 3, 17, 27, 22, 0, 1, 9, 13, 21, 26, 15, 25, 10, 16, 24, 5, 19, 6, 2, 20, 23, 4, 29, 28, 18, 8, 7]⟩,
  ⟨.product 144 62, #[12, 14, 23, 18, 5, 6, 19, 0, 1, 15, 24, 10, 26, 9, 25, 17, 4, 27, 20, 22, 2, 13, 21, 11, 16, 29, 28, 3, 8, 7]⟩,
  ⟨.product 145 63, #[12, 14, 23, 24, 5, 11, 19, 0, 1, 2, 18, 10, 26, 9, 25, 17, 13, 22, 20, 27, 15, 4, 21, 6, 16, 29, 28, 3, 8, 7]⟩,
  ⟨.product 146 66, #[12, 14, 23, 24, 20, 15, 19, 0, 1, 2, 22, 17, 26, 9, 25, 5, 13, 11, 21, 27, 4, 18, 10, 6, 16, 29, 28, 3, 8, 7]⟩,
  ⟨.product 147 90, #[12, 14, 23, 24, 20, 18, 19, 0, 1, 2, 15, 17, 26, 9, 25, 5, 13, 4, 21, 27, 22, 11, 10, 6, 16, 29, 28, 3, 8, 7]⟩,
  ⟨.product 71 106, #[25, 26, 5, 23, 22, 13, 17, 14, 12, 3, 6, 4, 29, 20, 28, 18, 19, 2, 11, 9, 24, 27, 15, 16, 21, 8, 7, 10, 0, 1]⟩,
  ⟨.product 149 92, #[25, 26, 9, 10, 4, 24, 23, 14, 12, 20, 2, 11, 29, 16, 28, 15, 21, 13, 18, 17, 27, 6, 22, 5, 3, 8, 7, 19, 0, 1]⟩,
  ⟨.product 150 94, #[25, 26, 9, 27, 18, 5, 23, 14, 12, 13, 10, 15, 29, 16, 28, 4, 24, 17, 22, 6, 20, 21, 11, 2, 3, 8, 7, 19, 0, 1]⟩,
  ⟨.product 151 103, #[25, 26, 9, 27, 21, 22, 23, 14, 12, 13, 4, 5, 29, 16, 28, 20, 24, 18, 10, 6, 11, 15, 17, 2, 3, 8, 7, 19, 0, 1]⟩,
  ⟨.product 23 110, #[28, 29, 5, 2, 23, 22, 17, 26, 25, 27, 4, 3, 8, 20, 7, 19, 6, 18, 9, 13, 11, 15, 16, 24, 21, 0, 1, 10, 14, 12]⟩,
  ⟨.product 153 111, #[28, 29, 16, 10, 4, 24, 9, 26, 25, 20, 2, 11, 8, 3, 7, 15, 21, 13, 18, 17, 27, 6, 22, 5, 19, 0, 1, 23, 14, 12]⟩,
  ⟨.product 154 64, #[28, 29, 16, 6, 15, 5, 9, 26, 25, 24, 10, 22, 8, 3, 7, 11, 27, 17, 4, 2, 20, 21, 18, 13, 19, 0, 1, 23, 14, 12]⟩,
  ⟨.product 155 120, #[28, 29, 16, 6, 10, 15, 9, 26, 25, 24, 22, 20, 8, 3, 7, 21, 27, 11, 17, 2, 4, 18, 5, 13, 19, 0, 1, 23, 14, 12]⟩,
  ⟨.product 156 97, #[28, 29, 16, 6, 10, 11, 9, 26, 25, 24, 18, 20, 8, 3, 7, 21, 27, 22, 17, 2, 15, 4, 5, 13, 19, 0, 1, 23, 14, 12]⟩,
  ⟨.product 20 86, #[2, 8, 22, 3, 17, 12, 18, 29, 6, 9, 7, 21, 0, 11, 13, 10, 16, 1, 5, 19, 25, 28, 20, 23, 15, 14, 24, 4, 26, 27]⟩,
  ⟨.product 158 91, #[2, 8, 1, 4, 20, 23, 7, 29, 6, 11, 3, 17, 0, 12, 13, 5, 15, 19, 21, 18, 9, 16, 10, 22, 25, 14, 24, 28, 26, 27]⟩]

private def programPart10 : Array (Row 30) := #[
  ⟨.product 159 42, #[2, 8, 1, 18, 10, 9, 7, 29, 6, 15, 19, 20, 0, 12, 13, 21, 4, 23, 17, 22, 16, 3, 5, 11, 25, 14, 24, 28, 26, 27]⟩,
  ⟨.product 160 66, #[2, 8, 1, 18, 17, 16, 7, 29, 6, 15, 23, 21, 0, 12, 13, 10, 4, 9, 5, 22, 3, 19, 20, 11, 25, 14, 24, 28, 26, 27]⟩,
  ⟨.product 161 98, #[2, 8, 1, 18, 17, 3, 7, 29, 6, 15, 9, 21, 0, 12, 13, 10, 4, 16, 5, 22, 19, 23, 20, 11, 25, 14, 24, 28, 26, 27]⟩,
  ⟨.product 74 84, #[24, 3, 28, 10, 4, 8, 25, 16, 13, 20, 26, 11, 19, 7, 27, 15, 21, 29, 18, 17, 0, 14, 22, 5, 1, 23, 6, 12, 9, 2]⟩,
  ⟨.product 163 60, #[24, 3, 0, 12, 18, 5, 8, 16, 13, 7, 10, 15, 19, 14, 27, 4, 1, 17, 22, 25, 20, 21, 11, 28, 26, 23, 6, 29, 9, 2]⟩,
  ⟨.product 164 44, #[24, 3, 0, 5, 15, 7, 8, 16, 13, 10, 25, 22, 19, 14, 27, 11, 17, 28, 4, 20, 1, 12, 18, 21, 26, 23, 6, 29, 9, 2]⟩,
  ⟨.product 165 103, #[24, 3, 0, 5, 12, 4, 8, 16, 13, 10, 11, 7, 19, 14, 27, 1, 17, 15, 25, 20, 18, 22, 28, 21, 26, 23, 6, 29, 9, 2]⟩,
  ⟨.product 166 97, #[24, 3, 0, 5, 12, 15, 8, 16, 13, 10, 22, 7, 19, 14, 27, 1, 17, 11, 25, 20, 4, 18, 28, 21, 26, 23, 6, 29, 9, 2]⟩,
  ⟨.product 12 109, #[27, 19, 11, 5, 7, 29, 22, 3, 24, 10, 14, 25, 23, 15, 6, 28, 17, 26, 1, 20, 8, 0, 12, 21, 4, 9, 2, 18, 16, 13]⟩,
  ⟨.product 168 33, #[27, 19, 4, 21, 28, 29, 15, 3, 24, 5, 14, 12, 23, 18, 6, 25, 20, 26, 7, 10, 8, 0, 1, 17, 22, 9, 2, 11, 16, 13]⟩,
  ⟨.product 169 65, #[27, 19, 4, 20, 28, 8, 15, 3, 24, 17, 26, 12, 23, 18, 6, 25, 5, 29, 7, 21, 0, 14, 1, 10, 22, 9, 2, 11, 16, 13]⟩,
  ⟨.product 170 117, #[27, 19, 4, 20, 0, 28, 15, 3, 24, 17, 12, 29, 23, 18, 6, 8, 5, 25, 14, 21, 7, 1, 26, 10, 22, 9, 2, 11, 16, 13]⟩,
  ⟨.product 171 90, #[27, 19, 4, 20, 0, 1, 15, 3, 24, 17, 28, 29, 23, 18, 6, 8, 5, 7, 14, 21, 12, 25, 26, 10, 22, 9, 2, 11, 16, 13]⟩,
  ⟨.product 72 83, #[6, 23, 20, 25, 18, 26, 5, 19, 27, 1, 0, 15, 9, 21, 2, 4, 12, 14, 22, 28, 29, 8, 11, 7, 10, 16, 13, 17, 3, 24]⟩,
  ⟨.product 173 112, #[6, 23, 18, 17, 14, 7, 4, 19, 27, 21, 25, 8, 9, 22, 2, 0, 10, 28, 26, 5, 1, 12, 29, 20, 11, 16, 13, 15, 3, 24]⟩,
  ⟨.product 174 95, #[6, 23, 18, 21, 29, 1, 4, 19, 27, 5, 28, 14, 9, 22, 2, 26, 20, 7, 8, 10, 12, 25, 0, 17, 11, 16, 13, 15, 3, 24]⟩]

private def programPart11 : Array (Row 30) := #[
  ⟨.product 175 67, #[6, 23, 18, 21, 14, 28, 4, 19, 27, 5, 12, 8, 9, 22, 2, 0, 20, 25, 26, 10, 7, 1, 29, 17, 11, 16, 13, 15, 3, 24]⟩,
  ⟨.product 176 96, #[6, 23, 18, 21, 14, 12, 4, 19, 27, 5, 7, 8, 9, 22, 2, 0, 20, 1, 26, 10, 25, 28, 29, 17, 11, 16, 13, 15, 3, 24]⟩,
  ⟨.product 11 86, #[3, 2, 12, 21, 29, 15, 1, 6, 16, 5, 22, 14, 13, 25, 19, 26, 20, 11, 8, 10, 4, 18, 0, 17, 28, 24, 23, 7, 27, 9]⟩,
  ⟨.product 178 40, #[3, 2, 22, 1, 26, 17, 18, 6, 16, 28, 21, 0, 13, 11, 19, 14, 7, 10, 29, 12, 5, 20, 8, 25, 15, 24, 23, 4, 27, 9]⟩,
  ⟨.product 179 37, #[3, 2, 22, 10, 29, 25, 18, 6, 16, 20, 1, 14, 13, 11, 19, 26, 21, 12, 8, 17, 28, 7, 0, 5, 15, 24, 23, 4, 27, 9]⟩,
  ⟨.product 180 51, #[3, 2, 22, 10, 26, 12, 18, 6, 16, 20, 7, 0, 13, 11, 19, 14, 21, 1, 29, 17, 25, 28, 8, 5, 15, 24, 23, 4, 27, 9]⟩,
  ⟨.product 181 98, #[3, 2, 22, 10, 26, 25, 18, 6, 16, 20, 1, 0, 13, 11, 19, 14, 21, 12, 29, 17, 28, 7, 8, 5, 15, 24, 23, 4, 27, 9]⟩,
  ⟨.product 19 84, #[19, 13, 20, 0, 28, 15, 5, 2, 3, 29, 22, 12, 24, 21, 23, 25, 8, 11, 7, 14, 4, 18, 1, 26, 10, 27, 9, 17, 6, 16]⟩,
  ⟨.product 183 91, #[19, 13, 11, 17, 1, 26, 22, 2, 3, 21, 0, 28, 24, 15, 23, 7, 10, 14, 12, 5, 29, 8, 25, 20, 4, 27, 9, 18, 6, 16]⟩,
  ⟨.product 184 117, #[19, 13, 11, 17, 29, 1, 22, 2, 3, 21, 28, 14, 24, 15, 23, 26, 10, 7, 8, 5, 12, 25, 0, 20, 4, 27, 9, 18, 6, 16]⟩,
  ⟨.product 185 96, #[19, 13, 11, 17, 29, 28, 22, 2, 3, 21, 12, 14, 24, 15, 23, 26, 10, 25, 8, 5, 7, 1, 0, 20, 4, 27, 9, 18, 6, 16]⟩,
  ⟨.product 7 79, #[23, 24, 18, 0, 20, 28, 4, 13, 19, 29, 12, 17, 27, 22, 9, 5, 8, 25, 21, 14, 7, 1, 10, 26, 11, 6, 16, 15, 2, 3]⟩,
  ⟨.product 187 112, #[23, 24, 20, 15, 25, 26, 5, 13, 19, 22, 0, 1, 27, 21, 9, 12, 11, 14, 28, 4, 29, 8, 7, 18, 10, 6, 16, 17, 2, 3]⟩,
  ⟨.product 188 95, #[23, 24, 20, 22, 7, 29, 5, 13, 19, 4, 14, 25, 27, 21, 9, 28, 18, 26, 1, 11, 8, 0, 12, 15, 10, 6, 16, 17, 2, 3]⟩,
  ⟨.product 189 117, #[23, 24, 20, 22, 8, 7, 5, 13, 19, 4, 25, 26, 27, 21, 9, 29, 18, 28, 0, 11, 1, 12, 14, 15, 10, 6, 16, 17, 2, 3]⟩,
  ⟨.product 38 106, #[9, 27, 8, 17, 12, 4, 29, 24, 23, 21, 11, 7, 6, 0, 16, 1, 10, 15, 25, 5, 18, 22, 28, 20, 14, 2, 3, 26, 13, 19]⟩]

private def programPart12 : Array (Row 30) := #[
  ⟨.product 191 25, #[9, 27, 21, 26, 25, 4, 20, 24, 23, 0, 11, 1, 6, 10, 16, 12, 14, 15, 28, 29, 18, 22, 7, 8, 17, 2, 3, 5, 13, 19]⟩,
  ⟨.product 192 63, #[9, 27, 21, 11, 25, 8, 20, 24, 23, 18, 26, 1, 6, 10, 16, 12, 22, 29, 28, 15, 0, 14, 7, 4, 17, 2, 3, 5, 13, 19]⟩,
  ⟨.product 193 98, #[9, 27, 21, 11, 25, 0, 20, 24, 23, 18, 29, 1, 6, 10, 16, 12, 22, 8, 28, 15, 14, 26, 7, 4, 17, 2, 3, 5, 13, 19]⟩,
  ⟨.product 17 79, #[16, 6, 4, 10, 25, 8, 15, 27, 9, 20, 26, 1, 2, 18, 3, 12, 21, 29, 28, 17, 0, 14, 7, 5, 22, 13, 19, 11, 24, 23]⟩,
  ⟨.product 195 35, #[16, 6, 10, 4, 25, 8, 21, 27, 9, 11, 26, 1, 2, 17, 3, 12, 15, 29, 28, 18, 0, 14, 7, 22, 5, 13, 19, 20, 24, 23]⟩,
  ⟨.product 196 65, #[16, 6, 10, 15, 25, 0, 21, 27, 9, 22, 29, 1, 2, 17, 3, 12, 11, 8, 28, 4, 14, 26, 7, 18, 5, 13, 19, 20, 24, 23]⟩,
  ⟨.product 197 66, #[16, 6, 10, 15, 28, 14, 21, 27, 9, 22, 8, 12, 2, 17, 3, 25, 11, 0, 7, 4, 26, 29, 1, 18, 5, 13, 19, 20, 24, 23]⟩,
  ⟨.product 18 85, #[4, 9, 5, 6, 1, 14, 17, 23, 15, 24, 8, 28, 16, 20, 18, 7, 27, 0, 12, 2, 26, 29, 25, 13, 21, 3, 22, 10, 19, 11]⟩,
  ⟨.product 199 93, #[4, 9, 17, 2, 7, 26, 10, 23, 15, 27, 0, 25, 16, 5, 18, 28, 6, 14, 1, 13, 29, 8, 12, 24, 20, 3, 22, 21, 19, 11]⟩,
  ⟨.product 200 63, #[4, 9, 17, 0, 7, 24, 10, 23, 15, 29, 2, 25, 16, 5, 18, 28, 8, 13, 1, 14, 27, 6, 12, 26, 20, 3, 22, 21, 19, 11]⟩,
  ⟨.product 201 96, #[4, 9, 17, 0, 7, 2, 10, 23, 15, 29, 27, 25, 16, 5, 18, 28, 8, 6, 1, 14, 13, 24, 12, 26, 20, 3, 22, 21, 19, 11]⟩,
  ⟨.product 53 108, #[18, 5, 16, 13, 14, 7, 9, 17, 4, 6, 25, 8, 20, 3, 22, 0, 2, 28, 26, 24, 1, 12, 29, 27, 19, 21, 11, 23, 10, 15]⟩,
  ⟨.product 203 112, #[18, 5, 14, 23, 28, 27, 0, 17, 4, 3, 13, 12, 20, 26, 22, 25, 19, 24, 7, 9, 6, 2, 1, 16, 29, 21, 11, 8, 10, 15]⟩,
  ⟨.product 204 116, #[18, 5, 14, 1, 13, 16, 0, 17, 4, 28, 23, 6, 20, 26, 22, 2, 7, 9, 24, 12, 3, 19, 27, 25, 29, 21, 11, 8, 10, 15]⟩,
  ⟨.product 205 51, #[18, 5, 14, 1, 2, 9, 0, 17, 4, 28, 19, 27, 20, 26, 22, 6, 7, 23, 13, 12, 16, 3, 24, 25, 29, 21, 11, 8, 10, 15]⟩,
  ⟨.product 206 96, #[18, 5, 14, 1, 2, 19, 0, 17, 4, 28, 16, 27, 20, 26, 22, 6, 7, 3, 13, 12, 23, 9, 24, 25, 29, 21, 11, 8, 10, 15]⟩]

private def programPart13 : Array (Row 30) := #[
  ⟨.product 8 108, #[22, 20, 16, 13, 14, 7, 9, 5, 18, 6, 25, 8, 21, 3, 11, 0, 2, 28, 26, 24, 1, 12, 29, 27, 19, 10, 15, 23, 17, 4]⟩,
  ⟨.product 208 113, #[22, 20, 26, 23, 12, 27, 14, 5, 18, 3, 13, 7, 21, 29, 11, 1, 19, 24, 25, 9, 6, 2, 28, 16, 8, 10, 15, 0, 17, 4]⟩,
  ⟨.product 209 114, #[22, 20, 26, 12, 13, 16, 14, 5, 18, 7, 23, 6, 21, 29, 11, 2, 1, 9, 24, 25, 3, 19, 27, 28, 8, 10, 15, 0, 17, 4]⟩,
  ⟨.product 210 96, #[22, 20, 26, 12, 13, 23, 14, 5, 18, 7, 3, 6, 21, 29, 11, 2, 1, 19, 24, 25, 9, 16, 27, 28, 8, 10, 15, 0, 17, 4]⟩,
  ⟨.product 73 86, #[11, 21, 28, 3, 2, 26, 25, 20, 22, 9, 0, 27, 10, 7, 15, 6, 16, 14, 13, 19, 29, 8, 24, 23, 1, 17, 4, 12, 5, 18]⟩,
  ⟨.product 212 60, #[11, 21, 29, 12, 13, 23, 26, 20, 22, 7, 3, 6, 10, 8, 15, 2, 1, 19, 24, 25, 9, 16, 27, 28, 0, 17, 4, 14, 5, 18]⟩,
  ⟨.product 213 42, #[11, 21, 29, 25, 27, 9, 26, 20, 22, 1, 19, 13, 10, 8, 15, 24, 12, 23, 6, 28, 16, 3, 2, 7, 0, 17, 4, 14, 5, 18]⟩,
  ⟨.product 214 51, #[11, 21, 29, 25, 24, 23, 26, 20, 22, 1, 3, 2, 10, 8, 15, 13, 12, 19, 27, 28, 9, 16, 6, 7, 0, 17, 4, 14, 5, 18]⟩,
  ⟨.product 215 98, #[11, 21, 29, 25, 24, 9, 26, 20, 22, 1, 19, 2, 10, 8, 15, 13, 12, 23, 27, 28, 16, 3, 6, 7, 0, 17, 4, 14, 5, 18]⟩,
  ⟨.product 14 76, #[15, 10, 28, 26, 27, 16, 25, 21, 11, 0, 23, 13, 17, 7, 4, 24, 14, 9, 6, 29, 3, 19, 2, 8, 1, 5, 18, 12, 20, 22]⟩,
  ⟨.product 217 62, #[15, 10, 8, 12, 6, 3, 29, 21, 11, 7, 9, 24, 17, 0, 4, 27, 1, 16, 2, 25, 19, 23, 13, 28, 14, 5, 18, 26, 20, 22]⟩,
  ⟨.product 218 45, #[15, 10, 8, 28, 27, 23, 29, 21, 11, 12, 3, 13, 17, 0, 4, 24, 25, 19, 6, 7, 9, 16, 2, 1, 14, 5, 18, 26, 20, 22]⟩,
  ⟨.product 219 90, #[15, 10, 8, 28, 27, 16, 29, 21, 11, 12, 23, 13, 17, 0, 4, 24, 25, 9, 6, 7, 3, 19, 2, 1, 14, 5, 18, 26, 20, 22]⟩,
  ⟨.product 52 79, #[5, 16, 7, 26, 15, 2, 28, 9, 17, 0, 27, 22, 3, 1, 20, 11, 14, 6, 4, 29, 13, 24, 18, 8, 12, 19, 21, 25, 23, 10]⟩,
  ⟨.product 221 112, #[5, 16, 15, 25, 6, 8, 11, 9, 17, 1, 26, 24, 3, 4, 20, 27, 12, 29, 2, 28, 0, 14, 13, 7, 18, 19, 21, 22, 23, 10]⟩,
  ⟨.product 222 45, #[5, 16, 15, 7, 27, 14, 11, 9, 17, 25, 8, 13, 3, 4, 20, 24, 28, 0, 6, 1, 26, 29, 2, 12, 18, 19, 21, 22, 23, 10]⟩]

private def programPart14 : Array (Row 30) := #[
  ⟨.product 223 66, #[5, 16, 15, 7, 6, 26, 11, 9, 17, 25, 0, 24, 3, 4, 20, 27, 28, 14, 2, 1, 29, 8, 13, 12, 18, 19, 21, 22, 23, 10]⟩,
  ⟨.product 224 98, #[5, 16, 15, 7, 6, 29, 11, 9, 17, 25, 14, 24, 3, 4, 20, 27, 28, 26, 2, 1, 8, 0, 13, 12, 18, 19, 21, 22, 23, 10]⟩,
  ⟨.product 5 76, #[20, 4, 7, 3, 26, 2, 28, 15, 5, 9, 27, 0, 18, 1, 21, 14, 16, 6, 29, 19, 13, 24, 8, 23, 12, 22, 10, 25, 11, 17]⟩,
  ⟨.product 226 33, #[20, 4, 12, 23, 14, 2, 1, 15, 5, 3, 27, 8, 18, 25, 21, 0, 19, 6, 26, 9, 13, 24, 29, 16, 28, 22, 10, 7, 11, 17]⟩,
  ⟨.product 227 114, #[20, 4, 12, 14, 27, 16, 1, 15, 5, 8, 23, 13, 18, 25, 21, 24, 0, 9, 6, 26, 3, 19, 2, 29, 28, 22, 10, 7, 11, 17]⟩,
  ⟨.product 228 103, #[20, 4, 12, 14, 19, 6, 1, 15, 5, 8, 24, 16, 18, 25, 21, 3, 0, 27, 23, 26, 2, 13, 9, 29, 28, 22, 10, 7, 11, 17]⟩,
  ⟨.product 229 90, #[20, 4, 12, 14, 19, 13, 1, 15, 5, 8, 6, 16, 18, 25, 21, 3, 0, 2, 23, 26, 24, 27, 9, 29, 28, 22, 10, 7, 11, 17]⟩,
  ⟨.product 54 81, #[21, 18, 27, 19, 0, 12, 24, 4, 20, 16, 7, 29, 22, 6, 10, 8, 3, 1, 14, 23, 25, 28, 26, 9, 2, 11, 17, 13, 15, 5]⟩,
  ⟨.product 231 60, #[21, 18, 25, 13, 14, 9, 12, 4, 20, 6, 19, 8, 22, 28, 10, 0, 2, 23, 26, 24, 16, 3, 29, 27, 7, 11, 17, 1, 15, 5]⟩,
  ⟨.product 232 115, #[21, 18, 25, 26, 13, 16, 12, 4, 20, 0, 23, 6, 22, 28, 10, 2, 14, 9, 24, 29, 3, 19, 27, 8, 7, 11, 17, 1, 15, 5]⟩,
  ⟨.product 233 120, #[21, 18, 25, 26, 23, 13, 12, 4, 20, 0, 6, 3, 22, 28, 10, 19, 14, 2, 9, 29, 24, 27, 16, 8, 7, 11, 17, 1, 15, 5]⟩,
  ⟨.product 234 98, #[21, 18, 25, 26, 23, 24, 12, 4, 20, 0, 2, 3, 22, 28, 10, 19, 14, 13, 9, 29, 27, 6, 16, 8, 7, 11, 17, 1, 15, 5]⟩,
  ⟨.product 9 81, #[10, 22, 27, 19, 0, 12, 24, 18, 21, 16, 7, 29, 11, 6, 17, 8, 3, 1, 14, 23, 25, 28, 26, 9, 2, 15, 5, 13, 4, 20]⟩,
  ⟨.product 236 39, #[10, 22, 28, 13, 26, 9, 25, 18, 21, 6, 19, 0, 11, 7, 17, 14, 2, 23, 29, 24, 16, 3, 8, 27, 1, 15, 5, 12, 4, 20]⟩,
  ⟨.product 237 115, #[10, 22, 28, 29, 13, 16, 25, 18, 21, 14, 23, 6, 11, 7, 17, 2, 26, 9, 24, 8, 3, 19, 27, 0, 1, 15, 5, 12, 4, 20]⟩,
  ⟨.product 238 119, #[10, 22, 28, 29, 9, 24, 25, 18, 21, 14, 2, 19, 11, 7, 17, 23, 26, 13, 16, 8, 27, 6, 3, 0, 1, 15, 5, 12, 4, 20]⟩]

private def programPart15 : Array (Row 30) := #[
  ⟨.product 239 98, #[10, 22, 28, 29, 9, 27, 25, 18, 21, 14, 13, 19, 11, 7, 17, 23, 26, 24, 16, 8, 6, 2, 3, 0, 1, 15, 5, 12, 4, 20]⟩,
  ⟨.product 104 84, #[17, 15, 7, 23, 29, 27, 28, 11, 10, 3, 13, 14, 4, 1, 5, 26, 19, 24, 8, 9, 6, 2, 0, 16, 12, 18, 20, 25, 22, 21]⟩,
  ⟨.product 241 115, #[17, 15, 7, 8, 23, 6, 28, 11, 10, 26, 24, 3, 4, 1, 5, 19, 29, 27, 9, 0, 2, 13, 16, 14, 12, 18, 20, 25, 22, 21]⟩,
  ⟨.product 242 68, #[17, 15, 7, 8, 16, 13, 28, 11, 10, 26, 6, 23, 4, 1, 5, 9, 29, 2, 3, 0, 24, 27, 19, 14, 12, 18, 20, 25, 22, 21]⟩,
  ⟨.product 243 96, #[17, 15, 7, 8, 16, 6, 28, 11, 10, 26, 24, 23, 4, 1, 5, 9, 29, 27, 3, 0, 2, 13, 19, 14, 12, 18, 20, 25, 22, 21]⟩]

private def program : Array (Row 30) := programPart0 ++ programPart1 ++ programPart2 ++ programPart3 ++ programPart4 ++ programPart5 ++ programPart6 ++ programPart7 ++ programPart8 ++ programPart9 ++ programPart10 ++ programPart11 ++ programPart12 ++ programPart13 ++ programPart14 ++ programPart15

private def selected : Array ℕ := #[0, 1, 2, 124, 129, 134, 138, 143, 148, 152, 157, 162, 167, 172, 177, 182, 186, 190, 194, 198, 202, 207, 211, 216, 220, 225, 230, 235, 240, 244]

private def inverseAddress : Array (Array (Fin 30)) := #[
  #[0, 7, 11, 15, 20, 25, 14, 2, 6, 18, 28, 23, 8, 1, 3, 24, 19, 29, 21, 16, 26, 27, 22, 17, 12, 9, 4, 13, 10, 5],
  #[7, 0, 15, 12, 26, 21, 19, 6, 11, 20, 24, 1, 3, 16, 8, 29, 25, 2, 27, 13, 22, 23, 28, 14, 17, 4, 9, 18, 5, 10],
  #[12, 11, 0, 7, 13, 1, 6, 29, 24, 9, 19, 16, 26, 3, 21, 25, 10, 20, 14, 2, 17, 18, 15, 8, 4, 27, 22, 5, 28, 23],
  #[20, 21, 7, 0, 6, 12, 10, 25, 29, 1, 15, 18, 22, 2, 26, 19, 5, 16, 11, 3, 13, 14, 17, 4, 8, 23, 27, 9, 24, 28],
  #[13, 1, 21, 6, 0, 7, 25, 20, 17, 28, 10, 4, 12, 22, 14, 5, 29, 11, 3, 26, 8, 9, 2, 27, 23, 18, 15, 24, 19, 16],
  #[18, 13, 20, 11, 7, 0, 29, 17, 1, 23, 5, 10, 14, 26, 19, 12, 24, 6, 8, 21, 3, 4, 9, 22, 27, 15, 2, 28, 16, 25],
  #[21, 26, 3, 2, 14, 17, 0, 11, 12, 10, 20, 25, 27, 4, 22, 13, 7, 1, 15, 8, 18, 19, 16, 9, 5, 28, 23, 6, 29, 24],
  #[8, 3, 16, 13, 27, 22, 15, 0, 7, 25, 2, 29, 4, 17, 9, 26, 12, 21, 28, 14, 23, 24, 1, 20, 18, 5, 10, 19, 6, 11],
  #[3, 8, 1, 16, 21, 26, 11, 7, 0, 19, 29, 24, 9, 12, 4, 20, 15, 25, 22, 17, 27, 28, 23, 18, 13, 10, 5, 14, 2, 6],
  #[27, 23, 8, 4, 17, 14, 2, 22, 26, 0, 12, 6, 24, 9, 28, 11, 3, 13, 18, 1, 15, 16, 19, 5, 10, 25, 29, 7, 21, 20],
  #[2, 15, 27, 22, 9, 4, 26, 14, 19, 11, 0, 7, 16, 28, 25, 8, 21, 3, 10, 23, 5, 6, 12, 24, 29, 17, 1, 20, 13, 18],
  #[15, 18, 23, 27, 2, 9, 22, 12, 14, 6, 7, 0, 19, 24, 16, 3, 26, 8, 4, 28, 10, 11, 5, 29, 25, 20, 17, 21, 1, 13],
  #[11, 6, 19, 25, 29, 2, 18, 5, 10, 14, 23, 28, 0, 15, 7, 1, 20, 24, 26, 12, 21, 22, 27, 13, 16, 3, 8, 17, 4, 9],
  #[24, 29, 6, 10, 25, 20, 5, 28, 23, 8, 18, 15, 11, 0, 12, 16, 9, 19, 13, 7, 1, 17, 14, 2, 3, 26, 21, 4, 27, 22],
  #[6, 2, 14, 19, 24, 29, 13, 10, 5, 17, 27, 22, 7, 11, 0, 23, 18, 28, 20, 15, 25, 26, 21, 16, 1, 8, 3, 12, 9, 4],
  #[14, 12, 22, 26, 3, 8, 21, 1, 13, 29, 11, 5, 18, 23, 15, 0, 6, 7, 2, 27, 9, 10, 4, 28, 24, 19, 16, 25, 20, 17],
  #[26, 22, 2, 3, 11, 13, 7, 21, 20, 5, 16, 19, 23, 8, 27, 6, 0, 12, 17, 4, 14, 15, 18, 1, 9, 24, 28, 10, 25, 29],
  #[19, 14, 26, 21, 8, 3, 20, 13, 18, 24, 6, 12, 15, 27, 2, 7, 11, 0, 9, 22, 4, 5, 10, 23, 28, 16, 25, 29, 17, 1],
  #[17, 20, 25, 29, 5, 11, 24, 19, 16, 27, 9, 2, 1, 21, 13, 4, 28, 10, 0, 6, 7, 8, 3, 26, 22, 12, 14, 23, 18, 15],
  #[29, 25, 10, 5, 19, 16, 9, 24, 28, 4, 14, 17, 21, 7, 20, 18, 1, 15, 6, 0, 12, 13, 11, 3, 2, 22, 26, 8, 23, 27],
  #[1, 17, 29, 24, 12, 6, 28, 16, 25, 22, 4, 9, 13, 20, 18, 10, 23, 5, 7, 11, 0, 3, 8, 21, 26, 14, 19, 27, 15, 2],
  #[25, 16, 28, 23, 10, 5, 27, 15, 2, 21, 3, 8, 17, 29, 1, 9, 22, 4, 12, 24, 6, 0, 7, 11, 20, 13, 18, 26, 14, 19],
  #[16, 19, 24, 28, 4, 10, 23, 18, 15, 26, 8, 3, 20, 25, 17, 2, 27, 9, 5, 29, 11, 7, 0, 6, 21, 1, 13, 22, 12, 14],
  #[28, 24, 9, 1, 18, 15, 8, 23, 27, 3, 13, 11, 25, 10, 29, 17, 4, 14, 19, 5, 16, 12, 6, 0, 7, 21, 20, 2, 22, 26],
  #[23, 28, 5, 9, 16, 19, 4, 27, 22, 2, 17, 14, 29, 6, 24, 15, 8, 18, 25, 10, 20, 1, 13, 7, 0, 11, 12, 3, 26, 21],
  #[10, 5, 18, 20, 1, 24, 17, 4, 9, 13, 22, 27, 6, 19, 11, 28, 14, 23, 29, 25, 2, 21, 26, 12, 15, 0, 7, 16, 3, 8],
  #[5, 10, 13, 18, 23, 28, 12, 9, 4, 16, 26, 21, 2, 14, 6, 22, 17, 27, 24, 19, 29, 25, 20, 15, 11, 7, 0, 1, 8, 3],
  #[22, 27, 4, 8, 15, 18, 3, 26, 21, 7, 1, 13, 28, 5, 23, 14, 2, 17, 16, 9, 19, 20, 25, 10, 6, 29, 24, 0, 11, 12],
  #[9, 4, 17, 14, 28, 23, 16, 3, 8, 12, 21, 26, 5, 18, 10, 27, 13, 22, 1, 20, 24, 2, 29, 25, 19, 6, 11, 15, 0, 7],
  #[4, 9, 12, 17, 22, 27, 1, 8, 3, 15, 25, 20, 10, 13, 5, 21, 16, 26, 23, 18, 28, 29, 24, 19, 14, 2, 6, 11, 7, 0]]

theorem involution_square : involution * involution = 1 := by decide +kernel

theorem involution_ne_one : involution ≠ 1 := by decide +kernel

theorem step_even : step ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide +kernel

private theorem cosetEven : ∀ label, Equiv.Perm.sign (cosetMember label) = 1 := by
  decide +kernel

/-- Every element of A5 occurs exactly once among the two entries of the 30 cosets. -/
def enumeratedCosets (label : Fin 30 × Fin 2) : alternatingGroup (Fin 5) :=
  ⟨cosetMember label, Equiv.Perm.mem_alternatingGroup.mpr (cosetEven label)⟩

private theorem distinctCosetEntries :
    ∀ a b, cosetMember a = cosetMember b → a = b := by decide +kernel

theorem cosets_bijective : Function.Bijective enumeratedCosets := by
  refine (Fintype.bijective_iff_injective_and_card enumeratedCosets).mpr ⟨?_, ?_⟩
  · intro a b hab
    exact distinctCosetEntries a b (congrArg Subtype.val hab)
  · rw [card_alternatingGroup, Fintype.card_prod]
    norm_num

/-- The two possible arcs from a coset of the order-two subgroup are gsH and ghsH. -/
def edge (v u : Fin 30) : Prop :=
  ∃ i j : Fin 2, cosetMember (v, i) * step = cosetMember (u, j)

instance (v u : Fin 30) : Decidable (edge v u) := by
  unfold edge
  infer_instance

private theorem edgesChecked :
    ∀ v u : Fin 30, edge v u ↔ factors 0 v = u ∨ factors 1 v = u := by
  decide +kernel

private theorem factorsDisjoint : ∀ v : Fin 30, factors 0 v ≠ factors 1 v := by
  decide +kernel

private theorem factorsLoopless : ∀ (i : Fin 2) (v : Fin 30), factors i v ≠ v := by
  decide +kernel

theorem factorization :
    (∀ v i, edge v (factors i v)) ∧
      (∀ v u, edge v u → ∃! i, factors i v = u) := by
  constructor
  · intro v i
    apply (edgesChecked v (factors i v)).mpr
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro v u hvu
    rcases (edgesChecked v u).mp hvu with hp | hp
    · refine ⟨0, hp, ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exact False.elim (factorsDisjoint v (hp.trans hi.symm))
    · refine ⟨1, hp, ?_⟩
      intro i hi
      fin_cases i
      · exact False.elim (factorsDisjoint v (hi.trans hp.symm))
      · rfl

private theorem programVerifies : programOK factors program = true := by decide +kernel

private theorem sharpVerifies : sharpOK program selected inverseAddress = true := by
  decide +kernel

private theorem outputBounds :
    ∀ j : Fin 30, outputRow selected j < program.size := by decide +kernel

private def letterIndex (i : Fin 2) : Fin 30 :=
  if i = 0 then 1 else 2

private theorem outputOne :
    ∀ v : Fin 30, rowMap program (outputRow selected (0 : Fin 30)) v = v := by
  decide +kernel

private theorem outputLetters :
    ∀ (i : Fin 2) (v : Fin 30),
      rowMap program (outputRow selected (letterIndex i)) v = factors i v := by
  decide +kernel

theorem sharply_transitive_permutations :
    ∃ P : Fin 30 → Equiv.Perm (Fin 30),
      (∀ j, P j ∈ Subgroup.closure (Set.range factors)) ∧
      (P 0 = 1) ∧ (∀ i, P (letterIndex i) = factors i) ∧
      ∀ v u : Fin 30, ∃! j, P j v = u := by
  obtain ⟨P, hp, hmap, hsharp⟩ :=
    checked_family factors program selected inverseAddress programVerifies sharpVerifies outputBounds
  refine ⟨P, hp, ?_, ?_, hsharp⟩
  · exact Equiv.ext fun v => (hmap 0 v).trans (outputOne v)
  · intro i
    exact Equiv.ext fun v => (hmap (letterIndex i) v).trans (outputLetters i v)

theorem prescribed_spanning_words :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u : Fin 30, ∃! w, w ∈ W ∧ endpoint factors w v = u := by
  obtain ⟨P, hp, hone, hletters, hsharp⟩ := sharply_transitive_permutations
  have hnonid (i : Fin 2) : factors i ≠ 1 := by
    intro hi
    exact factorsLoopless i 0 (by rw [hi]; rfl)
  have hdiff : Function.Injective factors := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (factorsDisjoint 0 (congrArg (fun p : Equiv.Perm (Fin 30) => p 0) hij))
    · exact False.elim (factorsDisjoint 0 (congrArg (fun p : Equiv.Perm (Fin 30) => p 0) hij.symm))
    · rfl
  exact OMA.R_arxiv_2509_13432_R1_H2_R1.words_of_sharp_family
    factors P hp hsharp ⟨0, hone⟩ (fun i => ⟨letterIndex i, hletters i⟩) hnonid hdiff

end FaberA5Second

#print axioms FaberA5Second.cosets_bijective
#print axioms FaberA5Second.factorization
#print axioms FaberA5Second.prescribed_spanning_words