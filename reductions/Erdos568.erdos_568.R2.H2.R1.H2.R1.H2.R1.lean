import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1
import Mathlib

/-
Peel low-degree vertices before applying the quadratic Ramsey cutoff.
Use the full host at the bottom of the recursion. The induced core
need not remain connected. The Ramsey embedding lemma is from #373685.
-/

open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1 (ramsey_embed_of_le)

private theorem spare {W : Type} [Fintype W] (R : SimpleGraph W)
    [DecidableRel R.Adj] {t m : ℕ} (size : (t + 1) * m ≤ Fintype.card W)
    (deg : ∀ x, R.degree x ≤ m) (used near : Finset W)
    (hu : used.card < m) (hn : near.card ≤ t) :
    ∃ w : W, w ∉ used ∧ ∀ y ∈ near, ¬ R.Adj y w := by
  classical
  let blocked : Finset W := near.biUnion R.neighborFinset
  have hb : blocked.card ≤ t * m := calc
    blocked.card ≤ ∑ y ∈ near, (R.neighborFinset y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ near, m := Finset.sum_le_sum fun y _ =>
      (R.card_neighborFinset_eq_degree y).trans_le (deg y)
    _ = near.card * m := by simp
    _ ≤ t * m := Nat.mul_le_mul_right m hn
  have hlt : (used ∪ blocked).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_univ]
    have hU := Finset.card_union_le used blocked
    rw [Nat.add_mul, Nat.one_mul] at size
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨w, fun h => hw (Finset.mem_union.mpr (Or.inl h)), ?_⟩
  intro y hy hadj
  exact hw (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
    ⟨y, hy, (R.mem_neighborFinset y w).mpr hadj⟩)))

/-- A single vertex can be restored when every set of at most t
prescribed neighbors has a compatible unused image. -/
def H1 : Prop :=
  ∀ (U W : Type) [Fintype U] [Fintype W] (H : SimpleGraph U) (R : SimpleGraph W)
    [DecidableRel H.Adj] (t : ℕ),
    (∀ used near : Finset W, used.card < Fintype.card U → near.card ≤ t →
      ∃ w : W, w ∉ used ∧ ∀ y ∈ near, ¬ R.Adj y w) →
    ∀ (S : Finset U) (x : U), x ∈ S → (S.filter (H.Adj x)).card ≤ t →
      (H.induce (↑(S.erase x) : Set U)).IsContained Rᶜ →
      (H.induce (S : Set U)).IsContained Rᶜ

/-- Only large induced cores of internal minimum degree strictly above t. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ),
    0 < a →
    3 ≤ Fintype.card V →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    (∀ s : Finset V, 3 ≤ s.card →
      (∑ x ∈ s, (s.filter (G.Adj x)).card) + 6 ≤ 4 * s.card) →
    ∀ L : ℕ, ∃ t ≥ max L 1, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      H.Connected →
      (∑ x, H.degree x) ≤ m →
      (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W →
      (∀ x, R.degree x ≤ m) →
      ∀ S : Finset U,
        (∀ x ∈ S, t < (S.filter (H.Adj x)).card) →
        (Fintype.card W : ℝ) < a * (Fintype.card (S : Set U) : ℝ) ^ 2 →
        G.IsContained R ∨ (H.induce (S : Set U)).IsContained Rᶜ

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1.H2 := by
  intro restore core V _ G _ a ha hv ram sparse L
  obtain ⟨t,ht,hard⟩ := core V G a ha hv ram sparse L
  refine ⟨t,ht,?_⟩
  intro m U W _ _ H R _ _ conn total deg size red _
  by_cases found : G.IsContained R
  · exact Or.inl found
  right
  have order : Fintype.card U ≤ m := by
    calc
      Fintype.card U = ∑ _x : U, (1 : ℕ) := by simp
      _ ≤ ∑ x, H.degree x := Finset.sum_le_sum
        (fun x _ => (le_max_right L 1).trans (ht.trans (deg x)))
      _ ≤ m := total
  have supply := fun (used near : Finset W) (hu : used.card < Fintype.card U)
      (hn : near.card ≤ t) => spare R size red used near (hu.trans_le order) hn
  have pack (S : Finset U) : (H.induce (S : Set U)).IsContained Rᶜ := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases dense : ∀ x ∈ S, t < (S.filter (H.Adj x)).card
      · by_cases large : (Fintype.card W : ℝ) < a * (Fintype.card (S : Set U) : ℝ) ^ 2
        · exact (hard m U W H R conn total deg size red S dense large).resolve_left found
        · have ok : graphRamsey G (completeGraph (Fin (Fintype.card (S : Set U)))) ≤
              Fintype.card W := by
            exact_mod_cast (ram (Fintype.card (S : Set U))).trans (le_of_not_gt large)
          exact (ramsey_embed_of_le G (H.induce (S : Set U)) R ok).resolve_left found
      · push Not at dense
        obtain ⟨x,hx,low⟩ := dense
        exact restore U W H R t supply S x hx low (ih _ (Finset.erase_ssubset hx))
  obtain ⟨f⟩ := pack univ
  refine ⟨⟨⟨fun x => f ⟨x,mem_univ x⟩, ?_⟩, ?_⟩⟩
  · intro x y e
    exact f.toHom.map_rel' (induce_adj.mpr e)
  · intro x y eq
    exact congrArg Subtype.val (f.injective eq)

end OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1
