import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1_H1_R1
open SimpleGraph Finset Filter Function
open scoped SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/235515
-- The existing codegree-budget proof works for deleting a single square side.
set_option maxHeartbeats 1500000 in
private theorem single_side_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac₂ : Fintype.card (G.commonNeighbors a c) = 2) :
    (cycleGraph 4).Free (G.deleteEdges {s(a, b)}) := by
  classical
  let D := G.deleteEdges {s(a, b)}
  let j (u v : V) : D.commonNeighbors u v → G.commonNeighbors u v :=
    fun z => ⟨z.1, G.deleteEdges_le {s(a, b)} z.2.1, G.deleteEdges_le {s(a, b)} z.2.2⟩
  have ji (u v : V) : Injective (j u v) := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : G.commonNeighbors u v => (z : V)) he)
  have decrease : Fintype.card (D.commonNeighbors a c) < 2 := by
    rw [← hac₂]
    apply Fintype.card_lt_of_injective_not_surjective (j a c) (ji a c)
    intro hs
    obtain ⟨z, hz⟩ := hs ⟨b, hab, hcb⟩
    have hz' : z.1 = b := congrArg Subtype.val hz
    have hzedge : s(a, z.1) ∉ ({s(a, b)} : Set (Sym2 V)) :=
      (deleteEdges_adj.mp z.2.1).2
    exact hzedge (by simp [hz'])
  let d (u v : V) := (Fintype.card (D.commonNeighbors u v)).choose 2
  let g (u v : V) := (Fintype.card (G.commonNeighbors u v)).choose 2
  have le (u v : V) : d u v ≤ g u v :=
    Nat.choose_le_choose 2 (Fintype.card_le_of_injective _ (ji u v))
  have lt : d a c < g a c := by
    have hd : d a c = 0 := by
      dsimp [d]
      interval_cases Fintype.card (D.commonNeighbors a c) <;> decide
    rw [hd]
    change 0 < (Fintype.card (G.commonNeighbors a c)).choose 2
    rw [hac₂]
    decide
  have budget : (∑ u : V, ∑ v : {v : V // v ≠ u}, g u v.1) = 4 := by
    rw [← four]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h := bound u v.1 v.2.symm
    dsimp [g]
    interval_cases Fintype.card (G.commonNeighbors u v.1) <;> decide
  have small : (∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1) < 4 := by
    rw [← budget]
    apply sum_lt_sum
    · exact fun u _ => sum_le_sum (fun v _ => le u v.1)
    · refine ⟨a, mem_univ a, ?_⟩
      exact sum_lt_sum (fun v _ => le a v.1) ⟨⟨c, hac.symm⟩, mem_univ _, lt⟩
  have hc := OMA.R_Erdos60_erdos_60_variants_two_copies_R4.count_codegrees D
  change 4 * D.copyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1 at hc
  have hz : D.copyCount (cycleGraph 4) = 0 := by omega
  exact copyCount_eq_zero.mp hz

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/220891
-- Adapted from alternatePath and the path extraction in c4Saturation:
-- no extremal-size hypothesis is required for this direction.
private theorem alternatePathLocal : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
    ∃ c d : Fin 4, (cycleGraph 4).Adj a c ∧ (cycleGraph 4).Adj c d ∧
      (cycleGraph 4).Adj d b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ b ∧ c ≠ d ∧ c ≠ b ∧ d ≠ b := by
  decide +kernel

private theorem free_sup_edge_of_no_three_path {V : Type*} (D : SimpleGraph V)
    (hfree : (cycleGraph 4).Free D) (u v : V)
    (hnop : ∀ x y : V, ¬ (D.Adj u x ∧ D.Adj x y ∧ D.Adj y v)) :
    (cycleGraph 4).Free (D ⊔ edge u v) := by
  classical
  intro hcopy
  obtain ⟨f⟩ := hcopy
  have hex : ∃ a b : Fin 4, (cycleGraph 4).Adj a b ∧ ¬ D.Adj (f a) (f b) := by
    by_contra! h
    exact hfree ⟨⟨⟨f, fun he => h _ _ he⟩, f.injective⟩⟩
  obtain ⟨a,b,hab,hnot⟩ := hex
  have hnew := ((sup_adj _ _ _ _).mp (f.toHom.map_adj hab)).resolve_left hnot
  have hent := ((edge_adj _ _ _ _).mp hnew).1
  obtain ⟨c,d,hac,hcd,hdb,hac',had',_,hcd',hcb',hdb'⟩ := alternatePathLocal a b hab
  have old' (x y : Fin 4) (hx : (cycleGraph 4).Adj x y)
      (no : ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)) : D.Adj (f x) (f y) := by
    rcases (sup_adj _ _ _ _).mp (f.toHom.map_adj hx) with he | he
    · exact he
    have eqs := ((edge_adj _ _ _ _).mp he).1
    exfalso
    apply no
    rcases hent with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rcases eqs with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
    · exact Or.inl ⟨f.injective (hx'.trans ha.symm), f.injective (hy'.trans hb.symm)⟩
    · exact Or.inr ⟨f.injective (hx'.trans hb.symm), f.injective (hy'.trans ha.symm)⟩
    · exact Or.inr ⟨f.injective (hx'.trans ha.symm), f.injective (hy'.trans hb.symm)⟩
    · exact Or.inl ⟨f.injective (hx'.trans hb.symm), f.injective (hy'.trans ha.symm)⟩
  have eac := old' a c hac (by grind)
  have ecd := old' c d hcd (by grind)
  have edb := old' d b hdb (by grind)
  rcases hent with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact hnop (f c) (f d) ⟨ha ▸ eac, ecd, hb ▸ edb⟩
  · exact hnop (f d) (f c) ⟨hb ▸ edb.symm, ecd.symm, ha ▸ eac.symm⟩

private theorem swappable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4)
    {a b c u v : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac₂ : Fintype.card (G.commonNeighbors a c) = 2)
    (huv : u ≠ v) (habs : ¬ G.Adj u v)
    (hgap : let D := G.deleteEdges {s(a, b)}
      ∀ x y, ¬ (D.Adj u x ∧ D.Adj x y ∧ D.Adj y v)) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard := by
  classical
  let D := G.deleteEdges {s(a, b)}
  let F := D ⊔ edge u v
  have hD : (cycleGraph 4).Free D := single_side_free G bound four hac hab hcb hac₂
  have hF : (cycleGraph 4).Free F := free_sup_edge_of_no_three_path D hD u v hgap
  have hnon : ¬ D.Adj u v := fun hh => habs (G.deleteEdges_le {s(a, b)} hh)
  have hm : s(a, b) ∈ G.edgeFinset := by simpa using hab
  have he : D.edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext x
    simp [D, edgeSet_deleteEdges, and_comm]
  have dsize : D.edgeFinset.card = G.edgeFinset.card - 1 := by
    rw [he, Finset.card_erase_of_mem hm]
  have fsize : F.edgeFinset.card = D.edgeFinset.card + 1 := by
    exact card_edgeFinset_sup_edge D hnon huv
  refine ⟨F, hF, ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card ≤ F.edgeFinset.card
  omega

def AllSideDeletionsSaturated {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  ∀ a b c, a ≠ c → G.Adj a b → G.Adj c b →
    Fintype.card (G.commonNeighbors a c) = 2 →
    ∀ u v, u ≠ v → ¬ G.Adj u v →
      let D := G.deleteEdges {s(a, b)}
      ∃ x y, D.Adj u x ∧ D.Adj x y ∧ D.Adj y v

def HasDegreeThreeTip {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  ∃ a b c, a ≠ c ∧ G.Adj a c ∧
    Fintype.card (G.commonNeighbors a c) = 2 ∧ G.Adj a b ∧ G.Adj c b ∧ G.degree b = 3

/-- The saturated remainder with a cubic tip of the chorded square. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∃ u v, u ≠ v ∧ c u v = 2 ∧ G.Adj u v) →
    (∀ a b d, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b ≠ 2) →
    AllSideDeletionsSaturated G → HasDegreeThreeTip G →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

/-- The saturated remainder with no cubic tip of the chorded square. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∃ u v, u ≠ v ∧ c u v = 2 ∧ G.Adj u v) →
    (∀ a b d, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b ≠ 2) →
    AllSideDeletionsSaturated G → ¬ HasDegreeThreeTip G →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1.H1 := by
  intro low high
  filter_upwards [low, high] with n low high
  intro G inst bound four chord deg
  classical
  by_contra noF
  have hs : AllSideDeletionsSaturated G := by
    intro a b c hac hab hcb htwo u v huv hnon
    by_contra hg
    apply noF
    exact swappable G bound four hac hab hcb htwo huv hnon
      (fun x y h => hg ⟨x, y, h⟩)
  by_cases hd : HasDegreeThreeTip G
  · exact noF (low G bound four chord deg hs hd)
  · exact noF (high G bound four chord deg hs hd)

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1_H1_R1
