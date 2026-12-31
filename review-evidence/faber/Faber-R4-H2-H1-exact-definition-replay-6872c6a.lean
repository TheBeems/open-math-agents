import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Local exact definition replay from pinned public source. These definitions
    are reproduced without the unrelated theorem declarations. This is not
    an import of the complete upstream module or official checker verdict. -/
namespace OMA.S_arxiv_2509_13432

/-- A directed graph is vertex-transitive if an automorphism sends any
prescribed vertex to any other. -/
def vertexTransitive {n : ℕ} (edge : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x = y ∧
    ∀ u v, edge (σ u) (σ v) ↔ edge u v

/-- A word in the two factors acts on a vertex from right to left. -/
def endpoint {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (w : List (Fin 2)) (v : Fin n) : Fin n :=
  w.foldr (fun i u => F i u) v
end OMA.S_arxiv_2509_13432

namespace OMA.R_arxiv_2509_13432_R4
open OMA.S_arxiv_2509_13432
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (edge : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n)),
    (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
        vertexTransitive edge →
          (∀ v, {u : Fin n | edge v u}.ncard = 2) →
            (∀ v i, edge v (F i v)) →
              (∀ v u, edge v u → ∃! i, F i v = u) →
                (∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v = v) →
                  ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
                    ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u
end OMA.R_arxiv_2509_13432_R4

namespace OMA.R_arxiv_2509_13432_R4_H2_R1
open OMA.S_arxiv_2509_13432
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_ : 0 < n) (edge : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n)),
    (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
        vertexTransitive edge →
          (∀ v, {u : Fin n | edge v u}.ncard = 2) →
            (∀ v i, edge v (F i v)) →
              (∀ v u, edge v u → ∃! i, F i v = u) →
                (∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v = v) →
                  ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
                    ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u
end OMA.R_arxiv_2509_13432_R4_H2_R1

/-! Counterexample to the fixed-factorization H2 only.
It does not refute the existential-factorization original statement. -/

namespace FaberR197Counterexample
open OMA.S_arxiv_2509_13432
open scoped BigOperators

private abbrev Key := Fin 6 × Fin 4 × Fin 4

private def block (v : Fin 24) : Fin 3 := Fin.ofNat 3 (v.val / 8)
private def bit (v : Fin 24) : Fin 2 := Fin.ofNat 2 (v.val / 4)
private def coord (v : Fin 24) : Fin 4 := Fin.ofNat 4 v.val
private def pack (i : Fin 3) (u : Fin 2) (v : Fin 4) : Fin 24 :=
  Fin.ofNat 24 (8*i.val+4*u.val+v.val)
private def top (s : Fin 6) (i : Fin 3) : Fin 3 :=
  (![![0,1,2],
  ![0,2,1],
  ![1,0,2],
  ![1,2,0],
  ![2,0,1],
  ![2,1,0]] : Fin 6 → Fin 3 → Fin 3) s i
private def parity (s : Fin 6) : Fin 2 := (![0,1,1,0,0,1] : Fin 6 → Fin 2) s
private def shift (k : Key) (i : Fin 3) : Fin 4 :=
  (![k.2.1,k.2.2,-k.2.1-k.2.2] : Fin 3 → Fin 4) i
private def rowMap (k : Key) (v : Fin 24) : Fin 24 :=
  pack (top k.1 (block v)) (bit v+parity k.1) (coord v+shift k (block v))
private def gen (i : Fin 2) : Key := if i=0 then (1,3,0) else (5,0,1)
private def genInv (i : Fin 2) : Key := if i=0 then (1,1,3) else (5,1,3)
private def leftTop (i : Fin 2) (s : Fin 6) : Fin 6 :=
  (![![1,0,4,5,2,3],
  ![5,4,3,2,1,0]] : Fin 2 → Fin 6 → Fin 6) i s
private def leftKey (i : Fin 2) (k : Key) : Key :=
  (leftTop i k.1, shift k 0 + shift (gen i) (top k.1 0),
    shift k 1 + shift (gen i) (top k.1 1))
private def stepInv (i : Fin 2) : Equiv.Perm (Fin 24) where
  toFun := rowMap (gen i)
  invFun := rowMap (genInv i)
  left_inv := by intro v; fin_cases i <;> fin_cases v <;> decide
  right_inv := by intro v; fin_cases i <;> fin_cases v <;> decide
private def F := stepInv
private def edge (x y : Fin 24) : Prop := y=F 0 x ∨ y=F 1 x

private theorem idRow (v : Fin 24) : rowMap (0,0,0) v=v := by fin_cases v <;> decide

private theorem unpack_block (i : Fin 3) (b : Fin 2) (l : Fin 4) :
    block (pack i b l)=i := by fin_cases i <;> fin_cases b <;> fin_cases l <;> decide
private theorem unpack_bit (i : Fin 3) (b : Fin 2) (l : Fin 4) :
    bit (pack i b l)=b := by fin_cases i <;> fin_cases b <;> fin_cases l <;> decide
private theorem unpack_coord (i : Fin 3) (b : Fin 2) (l : Fin 4) :
    coord (pack i b l)=l := by fin_cases i <;> fin_cases b <;> fin_cases l <;> decide
private theorem top_comp (i : Fin 2) (s : Fin 6) (b : Fin 3) :
    top (gen i).1 (top s b)=top (leftTop i s) b := by
  fin_cases i <;> fin_cases s <;> fin_cases b <;> decide
private theorem parity_comp (i : Fin 2) (s : Fin 6) :
    parity s + parity (gen i).1=parity (leftTop i s) := by
  fin_cases i <;> fin_cases s <;> decide
private theorem shift_comp (i : Fin 2) (k : Key) (b : Fin 3) :
    shift k b + shift (gen i) (top k.1 b) = shift (leftKey i k) b := by
  rcases k with ⟨s,x,y⟩
  fin_cases b
  · rfl
  · rfl
  · let a := shift (gen i) (top s 0)
    let c := shift (gen i) (top s 1)
    let d := shift (gen i) (top s 2)
    have hsum : a+c+d=0 := by fin_cases i <;> fin_cases s <;> decide
    have hd : d= -a-c := by
      calc
        d = (-a-c)+(a+c+d) := by abel
        _ = -a-c := by rw [hsum,add_zero]
    change (-x-y)+d = -(x+a)-(y+c)
    rw [hd]
    abel
private theorem rowStep (i : Fin 2) (k : Key) (v : Fin 24) :
    F i (rowMap k v) = rowMap (leftKey i k) v := by
  change rowMap (gen i) (rowMap k v) = rowMap (leftKey i k) v
  simp only [rowMap,unpack_block,unpack_bit,unpack_coord]
  rw [top_comp, add_assoc,parity_comp,add_assoc,shift_comp]
  rfl

private def wordKey : List (Fin 2) → Key
  | [] => (0,0,0)
  | i::w => leftKey i (wordKey w)

private theorem endpoint_row (w : List (Fin 2)) (v : Fin 24) :
    endpoint F w v = rowMap (wordKey w) v := by
  induction w with
  | nil => exact (idRow v).symm
  | cons i w ih =>
    change F i (endpoint F w v) = rowMap (leftKey i (wordKey w)) v
    rw [ih,rowStep]

private def translate (v : Fin 24) : Fin 24 := pack (block v) (bit v) (coord v+1)

private theorem translate_ne (v : Fin 24) : translate v≠v := by fin_cases v <;> decide
private theorem translate_twice_ne (v : Fin 24) : translate (translate v)≠v := by fin_cases v <;> decide
private theorem translate_injective : Function.Injective translate := by
  intro x y h
  have hinv (v : Fin 24) : translate (translate (translate (translate v)))=v := by
    fin_cases v <;> decide
  have hh := congrArg (fun z => translate (translate (translate z))) h
  simpa only [hinv] using hh
private theorem row_commute (k : Key) (v : Fin 24) :
    rowMap k (translate v)=translate (rowMap k v) := by
  simp only [translate,rowMap,unpack_block,unpack_bit,unpack_coord]
  congr 1
  abel
private theorem top_identity (s : Fin 6) (i : Fin 3) :
    top s i=i ∧ parity s=0 ↔ s=0 := by fin_cases s <;> fin_cases i <;> decide
private theorem decode_identity (k : Key) (i : Fin 3) (l : Fin 4) :
    rowMap k (pack i 0 0)=pack i 0 l ↔ k.1=0 ∧ shift k i=l := by
  constructor
  · intro h
    have hblock := congrArg block h
    have hbit := congrArg bit h
    have hcoord := congrArg coord h
    simp only [rowMap,unpack_block,unpack_bit,unpack_coord,zero_add] at hblock hbit hcoord
    exact ⟨(top_identity k.1 i).mp ⟨hblock,hbit⟩,hcoord⟩
  · rintro ⟨hs,hl⟩
    obtain ⟨hi,hp⟩ := (top_identity k.1 i).mpr hs
    simp only [rowMap,unpack_block,unpack_bit,unpack_coord,zero_add,hi,hp,hl]
private theorem shift_sum (k : Key) : ∑ i : Fin 3, shift k i=0 := by
  rw [Fin.sum_univ_three]
  change k.2.1+k.2.2+(-k.2.1-k.2.2)=0
  abel

private theorem no_sharp (W : Finset (List (Fin 2)))
    (hw : ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v=u) : False := by
  classical
  let S := W.filter (fun w => (wordKey w).1=0)
  have hsharp (i : Fin 3) (l : Fin 4) :
      ∃! w, w∈S ∧ shift (wordKey w) i=l := by
    obtain ⟨w,⟨hW,he⟩,hu⟩ := hw (pack i 0 0) (pack i 0 l)
    rw [endpoint_row] at he
    have h := (decode_identity (wordKey w) i l).mp he
    refine ⟨w,⟨Finset.mem_filter.mpr ⟨hW,h.1⟩,h.2⟩,?_⟩
    intro z hz
    have hS := Finset.mem_filter.mp hz.1
    apply hu z
    refine ⟨hS.1,?_⟩
    rw [endpoint_row]
    exact (decode_identity (wordKey z) i l).mpr ⟨hS.2,hz.2⟩
  have hsum (i : Fin 3) : ∑ w ∈ S, shift (wordKey w) i = (2 : Fin 4) := by
    let f := fun w => shift (wordKey w) i
    have hImage : S.image f = Finset.univ := by
      ext x
      simp only [Finset.mem_univ,iff_true]
      obtain ⟨w,hw,_⟩ := hsharp i x
      exact Finset.mem_image.mpr ⟨w,hw.1,hw.2⟩
    have hinj : Set.InjOn f S := by
      intro x hx y hy he
      obtain ⟨w,hw,hu⟩ := hsharp i (f x)
      exact (hu x ⟨hx,rfl⟩).trans (hu y ⟨hy,he.symm⟩).symm
    calc
      ∑ w ∈ S, shift (wordKey w) i = ∑ x ∈ S.image f, x := by
        symm
        exact Finset.sum_image hinj
      _ = ∑ x : Fin 4, x := by rw [hImage]
      _ = 2 := by decide
  have hz : ∑ w ∈ S, ∑ i : Fin 3, shift (wordKey w) i=0 := by
    exact Finset.sum_eq_zero (fun w _ => shift_sum (wordKey w))
  have ht : ∑ i : Fin 3, ∑ w ∈ S, shift (wordKey w) i=2 := by
    simp_rw [hsum]
    decide
  rw [Finset.sum_comm] at hz
  exact (by decide : (0:Fin 4)≠2) (hz.symm.trans ht)

private theorem nonfree :
    ¬ ∀ (g : Subgroup.closure (Set.range F)) x, g.val x=x → g=1 := by
  intro h
  let g := F 0 * F 0 * F 0 * F 0
  have hg0 : F 0∈Subgroup.closure (Set.range F) := Subgroup.subset_closure ⟨0,rfl⟩
  have hg : g∈Subgroup.closure (Set.range F) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg0 hg0) hg0) hg0
  let z : Subgroup.closure (Set.range F) := ⟨g,hg⟩
  have hfix : z.val 0=0 := by
    change (F 0 * F 0 * F 0 * F 0) 0=0
    decide
  have he := congrArg Subtype.val (h z 0 hfix)
  have hm : g 8≠8 := by decide
  apply hm
  change z.val 8=8
  rw [he]
  rfl

private def fromZero : Fin 24 → List (Fin 2) := ![[],
  [1,1,0,0],
  [0,0],
  [1,1],
  [1,1,0,0,0],
  [0,0,0],
  [1,1,0],
  [0],
  [0,1,1,1],
  [0,1],
  [0,0,0,1],
  [0,1,0,0],
  [0,1,0],
  [0,0,0,1,0],
  [1,0,1],
  [0,1,1,1,0],
  [0,0,1,0],
  [1,0,0,0],
  [1,1,1,0],
  [1,0],
  [1],
  [0,0,1],
  [1,0,0],
  [1,1,1]]
private def toZero : Fin 24 → List (Fin 2) := ![[],
  [1,1],
  [0,0],
  [1,1,0,0],
  [1,1,0,0,0],
  [0],
  [1,1,0],
  [0,0,0],
  [1,0,0,0],
  [1,0],
  [1,1,1,0],
  [0,0,1,0],
  [1,0,1],
  [0,1,0,0,0],
  [0,1,0],
  [1,0,1,0,0],
  [0,0,0,1],
  [0,1,0,0],
  [0,1],
  [1,0,1,0],
  [1,0,0],
  [1],
  [1,1,1],
  [0,0,1]]
private theorem fromZero_ok (v : Fin 24) : endpoint F (fromZero v) 0=v := by fin_cases v <;> decide
private theorem toZero_ok (v : Fin 24) : endpoint F (toZero v) v=0 := by fin_cases v <;> decide
private theorem connectedWord (w : List (Fin 2)) (v : Fin 24) :
    Relation.ReflTransGen edge v (endpoint F w v) := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons i w ih =>
    apply Relation.ReflTransGen.tail ih
    change edge (endpoint F w v) (F i (endpoint F w v))
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
private theorem connected : ∀ x y, Relation.ReflTransGen edge x y := by
  intro x y
  have h1 := connectedWord (toZero x) x
  have h2 := connectedWord (fromZero y) 0
  rw [toZero_ok] at h1
  rw [fromZero_ok] at h2
  exact h1.trans h2

private def Ptable : Fin 24 → Fin 24 := ![8,18,3,17,5,23,14,20,16,10,19,1,21,7,22,12,0,2,11,9,13,15,6,4]
private def Qtable : Fin 24 → Fin 24 := ![16,11,17,2,23,4,22,13,0,19,9,18,15,20,6,21,8,3,1,10,7,12,14,5]
private def baseMap (i : Fin 3) (v : Fin 24) : Fin 24 :=
  if i=0 then v else if i=1 then Ptable v else Qtable v
private def baseInv (i : Fin 3) (v : Fin 24) : Fin 24 :=
  if i=0 then v else if i=1 then Qtable v else Ptable v
private theorem base_left (i : Fin 3) (v : Fin 24) : baseInv i (baseMap i v)=v := by
  fin_cases i <;> fin_cases v <;> decide
private theorem base_right (i : Fin 3) (v : Fin 24) : baseMap i (baseInv i v)=v := by
  fin_cases i <;> fin_cases v <;> decide
private theorem base_zero (i : Fin 3) : baseMap i 0=pack i 0 0 := by
  fin_cases i <;> decide
private theorem base_fwd (i : Fin 3) (v : Fin 24) (j : Fin 2) :
    edge (baseMap i v) (baseMap i (F j v)) := by
  fin_cases i <;> fin_cases v <;> fin_cases j <;> unfold edge <;> decide
private theorem base_rev (i : Fin 3) (v : Fin 24) (j : Fin 2) :
    edge (baseInv i v) (baseInv i (F j v)) := by
  fin_cases i <;> fin_cases v <;> fin_cases j <;> unfold edge <;> decide
private theorem base_edge (i : Fin 3) (x y : Fin 24) :
    edge (baseMap i x) (baseMap i y) ↔ edge x y := by
  constructor
  · intro h
    rcases h with h|h
    · have hp := base_rev i (baseMap i x) 0
      rw [← h,base_left,base_left] at hp
      exact hp
    · have hp := base_rev i (baseMap i x) 1
      rw [← h,base_left,base_left] at hp
      exact hp
  · rintro (rfl | rfl)
    · exact base_fwd i x 0
    · exact base_fwd i x 1
private def base (i : Fin 3) : Equiv.Perm (Fin 24) :=
  ⟨baseMap i,baseInv i,base_left i,base_right i⟩
private theorem pack_decode (v : Fin 24) : pack (block v) (bit v) (coord v)=v := by
  fin_cases v <;> decide
private def fiber (b : Fin 2) (l : Fin 4) (v : Fin 24) : Fin 24 :=
  pack (block v) (bit v+b) (coord v+l)
private def fiberPerm (b : Fin 2) (l : Fin 4) : Equiv.Perm (Fin 24) where
  toFun := fiber b l
  invFun := fiber (-b) (-l)
  left_inv := by
    intro v
    simp only [fiber,unpack_block,unpack_bit,unpack_coord,add_neg_cancel_right,pack_decode]
  right_inv := by
    intro v
    simp only [fiber,unpack_block,unpack_bit,unpack_coord,neg_add_cancel_right,pack_decode]
private theorem fiber_commute (b : Fin 2) (l : Fin 4) (i : Fin 2) (v : Fin 24) :
    fiber b l (F i v) = F i (fiber b l v) := by
  change fiber b l (rowMap (gen i) v)=rowMap (gen i) (fiber b l v)
  simp only [fiber,rowMap,unpack_block,unpack_bit,unpack_coord]
  congr 1 <;> abel
private theorem fiber_edge (b : Fin 2) (l : Fin 4) (x y : Fin 24) :
    edge (fiber b l x) (fiber b l y) ↔ edge x y := by
  unfold edge
  rw [← fiber_commute b l 0 x,← fiber_commute b l 1 x]
  have hf : Function.Injective (fiber b l) := (fiberPerm b l).injective
  rw [hf.eq_iff,hf.eq_iff]
private def auto (t : Fin 24) : Equiv.Perm (Fin 24) :=
  (base (block t)).trans (fiberPerm (bit t) (coord t))
private theorem autozero (t : Fin 24) : auto t 0=t := by
  change fiber (bit t) (coord t) (baseMap (block t) 0)=t
  rw [base_zero]
  simp only [fiber,unpack_block,unpack_bit,unpack_coord,zero_add,pack_decode]
private theorem autoedge (t x y : Fin 24) : edge (auto t x) (auto t y) ↔ edge x y := by
  change edge (fiber (bit t) (coord t) (baseMap (block t) x))
    (fiber (bit t) (coord t) (baseMap (block t) y)) ↔ edge x y
  rw [fiber_edge,base_edge]
private theorem vt : vertexTransitive edge := by
  intro x y
  let σ := (auto x).symm.trans (auto y)
  refine ⟨σ,?_ ,?_⟩
  · change auto y ((auto x).symm x)=y
    have hix : (auto x).symm x=0 := by
      calc
        (auto x).symm x = (auto x).symm (auto x 0) := congrArg (auto x).symm (autozero x).symm
        _ = 0 := (auto x).symm_apply_apply 0
    rw [hix,autozero]
  · intro u v
    change edge (auto y ((auto x).symm u)) (auto y ((auto x).symm v)) ↔ edge u v
    rw [autoedge]
    have h := autoedge x ((auto x).symm u) ((auto x).symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
private theorem disjoint (v : Fin 24) : F 0 v≠F 1 v := by fin_cases v <;> decide
private theorem loopless (v : Fin 24) : ¬edge v v := by fin_cases v <;> unfold edge <;> decide
private theorem deg : ∀ v, {u | edge v u}.ncard=2 := by
  intro v
  have hs : {u | edge v u}=({F 0 v,F 1 v}:Set (Fin 24)) := by
    ext u
    simp [edge]
  rw [hs,Set.ncard_pair (disjoint v)]
private theorem legal : ∀ v i, edge v (F i v) := by
  intro v i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem labels (v u : Fin 24) (h : edge v u) : ∃! i, F i v=u := by
  rcases h with rfl|rfl
  · refine ⟨0,rfl,?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((disjoint v) hj.symm)
  · refine ⟨1,rfl,?_⟩
    intro j hj
    fin_cases j
    · exact False.elim ((disjoint v) hj)
    · rfl

private theorem R4Nonfree :
    ∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v = v := by
  let g := F 0 * F 0 * F 0 * F 0
  have hg0 : F 0 ∈ Subgroup.closure (Set.range F) :=
    Subgroup.subset_closure ⟨0,rfl⟩
  have hg : g ∈ Subgroup.closure (Set.range F) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg0 hg0) hg0) hg0
  have hfix : g 0 = 0 := by decide
  have hm : g 8 ≠ 8 := by decide
  refine ⟨g,hg,?_,0,hfix⟩
  intro he
  apply hm
  rw [he]
  rfl

theorem disproofR4H2 : ¬ OMA.R_arxiv_2509_13432_R4.H2 := by
  intro h
  obtain ⟨W,_,_,hw⟩ := h 24 (by decide) edge F loopless connected vt deg legal labels R4Nonfree
  exact no_sharp W hw

theorem disproofR4H2R1H1 : ¬ OMA.R_arxiv_2509_13432_R4_H2_R1.H1 := by
  intro h
  obtain ⟨W,_,_,hw⟩ := h 24 (by decide) (by decide) edge F loopless connected vt deg legal labels R4Nonfree
  exact no_sharp W hw

end FaberR197Counterexample

#print axioms FaberR197Counterexample.disproofR4H2
#print axioms FaberR197Counterexample.disproofR4H2R1H1
