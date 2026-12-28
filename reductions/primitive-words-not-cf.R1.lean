import OMAStatements.S_primitive_words_not_cf
import Mathlib

namespace OMA.R_primitive_words_not_cf_R1
open OMA.S_primitive_words_not_cf

private theorem boundedWords (N : ℕ) :
    ∃ U : Finset (List Bool), ∀ w, w ∈ U ↔ w.length ≤ N := by
  let layer (m : ℕ) : Finset (List Bool) :=
    (Finset.univ : Finset (Fin m → Bool)).image List.ofFn
  refine ⟨(Finset.range (N + 1)).biUnion layer, ?_⟩
  intro w
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm, hw⟩
    change w ∈ (Finset.univ : Finset (Fin m → Bool)).image List.ofFn at hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  · intro hw
    refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hw), ?_⟩
    change w ∈ (Finset.univ : Finset (Fin w.length → Bool)).image List.ofFn
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, by simp⟩

/-- A uniform binary factorization property for epsilon-free context-free languages. -/
def H1 : Prop :=
  ∀ L : Language Bool, [] ∉ L → L.IsContextFree →
    ∃ k : ℕ, ∃ s : Fin k, ∃ X : Fin k → Language Bool, X s = L ∧
      ∀ i, ∀ w ∈ X i, 2 ≤ w.length →
        ∃ a b : Fin k, ∃ u ∈ X a, ∃ v ∈ X b, u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
          ∀ x ∈ X a, ∀ y ∈ X b, x ++ y ∈ X i

/-- For one label and word, every typed split admits a bad recombination
inside the same finite cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ s : Fin k, ∀ F : Fin k → Finset (List Bool),
    (∀ i, ∀ w ∈ F i, w.length ≤ N) →
    (∀ w, w ∈ F s ↔ w.length ≤ N ∧ w ∈ primitive) →
    ∃ i, ∃ w ∈ F i, 2 ≤ w.length ∧
      ∀ a b, ∀ u ∈ F a, ∀ v ∈ F b, u ≠ [] → v ≠ [] → w = u ++ v →
        ∃ x ∈ F a, ∃ y ∈ F b, (x ++ y).length ≤ N ∧ x ++ y ∉ F i

theorem main : H1 → H2 → type_of% @OMA.S_primitive_words_not_cf.main := by
  classical
  intro encode obstruct cf
  have ne : [] ∉ primitive := by
    intro h
    change ([] : List Bool) ≠ [] ∧ _ at h
    exact h.1 rfl
  obtain ⟨k, s, X, root, split⟩ := encode primitive ne cf
  obtain ⟨N, fail⟩ := obstruct k
  obtain ⟨U, hu⟩ := boundedWords N
  let F := fun i => U.filter (fun w => w ∈ X i)
  have mem (i) (w) : w ∈ F i ↔ w.length ≤ N ∧ w ∈ X i := by
    simp only [F, Finset.mem_filter, hu]
  have start (w) : w ∈ F s ↔ w.length ≤ N ∧ w ∈ primitive := by
    rw [mem, root]
  obtain ⟨i, w, hw, len, bad⟩ := fail s F (fun i w h => ((mem i w).mp h).1) start
  obtain ⟨bound, typed⟩ := (mem i w).mp hw
  obtain ⟨a, b, u, hU, v, hV, un, vn, eq, prod⟩ := split i w typed len
  rw [eq, List.length_append] at bound
  have left : u ∈ F a := (mem a u).mpr ⟨by omega, hU⟩
  have right : v ∈ F b := (mem b v).mpr ⟨by omega, hV⟩
  obtain ⟨x, hx, y, hy, short, out⟩ := bad a b u left v right un vn eq
  exact out ((mem i _).mpr ⟨short, prod x ((mem a x).mp hx).2 y ((mem b y).mp hy).2⟩)

end OMA.R_primitive_words_not_cf_R1
