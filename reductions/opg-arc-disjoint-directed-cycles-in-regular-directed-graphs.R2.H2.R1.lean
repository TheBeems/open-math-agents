import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

/-
A nonempty balanced arc set contains a directed cycle. Removing the
cycle removes one incoming and one outgoing arc at each of its vertices.
If every cycle has length at most L, a balanced arc set with at least qL
arcs therefore contains q arc-disjoint cycles. Apply this to the k|V|
arcs of a regular digraph.

The finite successor argument is adapted from @PhantasticUniverse's
proof of the degree-at-most-one case, commit
99bdb82729901bf630ba6375087b6b79c47510ec. For the conjecture and the
related cycle-packing bounds, see Alon, McDiarmid and Molloy,
"Edge-disjoint cycles in regular directed graphs", J. Graph Theory
22(3), 231–237 (1996).
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

private theorem rotate_value {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ m =>
          simp only [finRotate_apply]
          by_cases h : i.val + 1 < m + 2
          · rw [if_pos h]
            have he : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
            rw [he, Nat.mod_eq_of_lt h]
          · rw [if_neg h]
            have he : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
            have hlast : i.val + 1 = m + 2 := by omega
            rw [he, hlast, Nat.mod_self]

private theorem successor_cycle {W : Type} [Fintype W] [Nonempty W]
    (nxt : W → W) (hfix : ∀ w, nxt w ≠ w) :
    ∃ (d : ℕ) (c : Fin d → W), 2 ≤ d ∧ Function.Injective c ∧
      ∀ i, nxt (c i) = c (finRotate d i) := by
  classical
  let w₀ : W := Classical.arbitrary W
  let f : ℕ → W := fun n => nxt^[n] w₀
  have hstep (n : ℕ) : nxt (f n) = f (n + 1) := by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
  have hdup : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f a = f (a + d) := by
    have hlt : Fintype.card W < Fintype.card (Fin (Fintype.card W + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card W + 1) => f i.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · refine ⟨j.val - i.val, by omega, i.val, ?_⟩
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    · refine ⟨i.val - j.val, by omega, j.val, ?_⟩
      rw [show j.val + (i.val - j.val) = i.val by omega]
      exact heq.symm
  let d := Nat.find hdup
  obtain ⟨hd1, a, ha⟩ := Nat.find_spec hdup
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_eq1 : Nat.find hdup = 1 := by omega
    rw [hd_eq1] at ha
    exact hfix _ ((hstep a).trans ha.symm)
  refine ⟨d, (fun i => f (a + i.val)), hd2, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply Nat.find_min hdup (show j.val - i.val < d by omega)
      refine ⟨by omega, a + i.val, ?_⟩
      rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]
    · apply Nat.find_min hdup (show i.val - j.val < d by omega)
      refine ⟨by omega, a + j.val, ?_⟩
      rw [show a + j.val + (i.val - j.val) = a + i.val by omega]
      exact hij.symm
  · intro i
    change nxt (f (a + i.val)) = f (a + (finRotate d i).val)
    rw [rotate_value hd2 i]
    split_ifs with h
    · rw [← add_assoc]
      exact hstep (a + i.val)
    · have hlast : a + Nat.find hdup = (a + i.val) + 1 := by omega
      rw [add_zero, ha, hlast]
      exact hstep (a + i.val)

private def Balanced {V : Type} [DecidableEq V] (A : Finset (V × V)) : Prop :=
  ∀ v, (A.filter (fun a => a.1 = v)).card = (A.filter (fun a => a.2 = v)).card

private theorem find_cycle {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    (A : Finset (V × V)) (hA : ∀ a ∈ A, G.Adj a.1 a.2) (hbal : Balanced A)
    (hloop : ∀ v, ¬ G.Adj v v) (hne : A.Nonempty) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ i, (c i, c (finRotate m i)) ∈ A := by
  classical
  let S := A.image Prod.fst
  obtain ⟨a, ha⟩ := hne
  letI : Nonempty S := ⟨⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩
  have step (x : S) : ∃ y : S, (x.val, y.val) ∈ A := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_image.mp x.property
    have hin : (A.filter (fun e => e.2 = p.2)).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨q, hq⟩ : (A.filter (fun e => e.1 = p.2)).Nonempty :=
      Finset.card_pos.mp (by rw [hbal p.2]; exact Finset.card_pos.mpr hin)
    obtain ⟨hqA, hqf⟩ := Finset.mem_filter.mp hq
    refine ⟨⟨p.2, Finset.mem_image.mpr ⟨q, hqA, hqf⟩⟩, ?_⟩
    simpa only [← hx] using hp
  choose nxt hnxt using step
  have hfix (x : S) : nxt x ≠ x := by
    intro he
    have hh := hA _ (hnxt x)
    rw [he] at hh
    exact hloop x.val hh
  obtain ⟨m, p, hm, hp, hnext⟩ := successor_cycle nxt hfix
  let c (i : Fin m) := (p i).val
  have harc (i : Fin m) : (c i, c (finRotate m i)) ∈ A := by
    have he := hnxt (p i)
    rw [hnext i] at he
    exact he
  exact ⟨m, c, ⟨hm, Subtype.val_injective.comp hp, fun i => hA _ (harc i)⟩, harc⟩

private def cycleArcs {V : Type} [DecidableEq V] {m : ℕ} (c : Fin m → V) :
    Finset (V × V) :=
  Finset.univ.image (fun i => (c i, c (finRotate m i)))

private theorem cycle_mem {V : Type} [DecidableEq V] {m : ℕ} (c : Fin m → V) (a : V × V) :
    a ∈ cycleArcs c ↔ a ∈ arcSet c := by
  simp [cycleArcs, arcSet]

private theorem cycle_card {V : Type} [DecidableEq V] {m : ℕ} (c : Fin m → V)
    (hinj : Function.Injective c) : (cycleArcs c).card = m := by
  have he : Function.Injective (fun i : Fin m => (c i, c (finRotate m i))) :=
    fun _ _ h => hinj (congrArg Prod.fst h)
  simp [cycleArcs, Finset.card_image_of_injective _ he]

private theorem cycle_balanced {V : Type} [DecidableEq V] {m : ℕ} (c : Fin m → V)
    (hinj : Function.Injective c) : Balanced (cycleArcs c) := by
  classical
  let arc (i : Fin m) := (c i, c (finRotate m i))
  have he : Function.Injective arc := fun _ _ h => hinj (congrArg Prod.fst h)
  intro v
  change ((Finset.univ.image arc).filter (fun a => a.1 = v)).card =
    ((Finset.univ.image arc).filter (fun a => a.2 = v)).card
  simp only [Finset.filter_image, Finset.card_image_of_injective _ he, arc]
  let T := Finset.univ.filter (fun i : Fin m => c (finRotate m i) = v)
  let S := Finset.univ.filter (fun i : Fin m => c i = v)
  change S.card = T.card
  have himg : T.image (finRotate m) = S := by
    ext i
    simp only [T, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      exact ⟨(finRotate m).symm i, by simpa using hi, (finRotate m).apply_symm_apply i⟩
  rw [← himg, Finset.card_image_of_injective _ (finRotate m).injective]

private theorem balanced_sdiff {V : Type} [DecidableEq V] {A C : Finset (V × V)}
    (hsub : C ⊆ A) (ha : Balanced A) (hc : Balanced C) : Balanced (A \ C) := by
  classical
  have filterDiff (p : V × V → Prop) [DecidablePred p] :
      (A \ C).filter p = A.filter p \ C.filter p := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have filterSub (p : V × V → Prop) [DecidablePred p] : C.filter p ⊆ A.filter p := by
    intro a hx
    obtain ⟨ha', hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub ha', hp⟩
  intro v
  rw [filterDiff (fun a => a.1 = v), filterDiff (fun a => a.2 = v),
    Finset.card_sdiff_of_subset (filterSub _), Finset.card_sdiff_of_subset (filterSub _),
    ha v, hc v]

private theorem pack_short_cycles {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    {L : ℕ} (hL : 0 < L) (hloop : ∀ v, ¬ G.Adj v v)
    (hshort : ∀ m (c : Fin m → V), IsDirectedCycle G c → m ≤ L) :
    ∀ (r : ℕ) (A : Finset (V × V)), (∀ a ∈ A, G.Adj a.1 a.2) →
      Balanced A → r * L ≤ A.card →
      ∃ (len : Fin r → ℕ) (c : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle G (c j)) ∧ (∀ j, arcSet (c j) ⊆ (A : Set (V × V))) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j)) := by
  intro r
  induction r with
  | zero =>
      intro A hA hbal hbudget
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
      intro A hA hbal hbudget
      have hne : A.Nonempty :=
        Finset.card_pos.mp ((Nat.mul_pos (Nat.succ_pos r) hL).trans_le hbudget)
      obtain ⟨m, p, hp, hArc⟩ := find_cycle G A hA hbal hloop hne
      let C := cycleArcs p
      let B := A \ C
      have hCA : C ⊆ A := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact hArc i
      have hCcard : C.card ≤ L := (cycle_card p hp.2.1).trans_le (hshort m p hp)
      have htotal : B.card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
      have hsum : r * L + C.card ≤ B.card + C.card := by
        calc
          r * L + C.card ≤ r * L + L := Nat.add_le_add_left hCcard _
          _ = (r + 1) * L := (Nat.succ_mul r L).symm
          _ ≤ A.card := hbudget
          _ = B.card + C.card := htotal.symm
      have hremain : r * L ≤ B.card := Nat.le_of_add_le_add_right hsum
      have hBA : B ⊆ A := fun _ h => (Finset.mem_sdiff.mp h).1
      have hB : Balanced B := balanced_sdiff hCA hbal (cycle_balanced p hp.2.1)
      obtain ⟨len, c, hc, hsub, hdis⟩ := ih B (fun a ha => hA a (hBA ha)) hB hremain
      have separated (j : Fin r) : Disjoint (arcSet p) (arcSet (c j)) := by
        apply Set.disjoint_left.mpr
        intro a ha hsmall
        exact (Finset.mem_sdiff.mp (hsub j hsmall)).2 ((cycle_mem p a).mpr ha)
      let len' : Fin (r + 1) → ℕ := Fin.cons m len
      let c' : (i : Fin (r + 1)) → Fin (len' i) → V :=
        Fin.cases (motive := fun i => Fin (len' i) → V) p c
      refine ⟨len', c', ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa only [c', Fin.cases_zero] using hp
        | succ i => simpa only [c', Fin.cases_succ] using hc i
      · intro i
        induction i using Fin.cases with
        | zero =>
            intro a ha
            exact hCA ((cycle_mem p a).mpr (by simpa only [c', Fin.cases_zero] using ha))
        | succ i =>
            intro a ha
            exact hBA (hsub i (by simpa only [c', Fin.cases_succ] using ha))
      · intro i
        induction i using Fin.cases with
        | zero =>
            intro j
            induction j using Fin.cases with
            | zero => exact fun h => (h rfl).elim
            | succ j =>
                intro _
                simpa only [c', Fin.cases_zero, Fin.cases_succ] using separated j
        | succ i =>
            intro j
            induction j using Fin.cases with
            | zero =>
                intro _
                simpa only [c', Fin.cases_zero, Fin.cases_succ] using (separated i).symm
            | succ j =>
                intro h
                have hij : i ≠ j := fun h' => h (congrArg Fin.succ h')
                simpa only [c', Fin.cases_succ] using hdis i j hij

private theorem arc_fibers {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ}
    (hout : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k)
    (hin : ∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) :
    let A : Finset (V × V) := Finset.univ.filter (fun a => G.Adj a.1 a.2)
    Balanced A ∧ A.card = Fintype.card V * k := by
  classical
  intro A
  have out_card (v : V) : (A.filter (fun a => a.1 = v)).card = k := by
    have he : A.filter (fun a => a.1 = v) =
        (Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (v, w)) := by
      ext a
      rcases a with ⟨x, y⟩
      by_cases h : x = v
      · subst x
        simp [A]
      · simp [A, h, Ne.symm h]
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), hout v]
  have in_card (v : V) : (A.filter (fun a => a.2 = v)).card = k := by
    have he : A.filter (fun a => a.2 = v) =
        (Finset.univ.filter (fun w => G.Adj w v)).image (fun w => (w, v)) := by
      ext a
      rcases a with ⟨x, y⟩
      by_cases h : y = v
      · subst y
        simp [A]
      · simp [A, h, Ne.symm h]
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hin v]
  refine ⟨fun v => (out_card v).trans (in_card v).symm, ?_⟩
  have h := Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset V) Prod.fst
  calc
    A.card = ∑ j : V, (A.filter (fun a => a.1 = j)).card := by simpa using h.symm
    _ = Fintype.card V * k := by simp [out_card, nsmul_eq_mul]

/-- Oriented digraphs outside the bounded-circumference case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (¬ ∃ L : ℕ, 0 < L ∧ (k + 1).choose 2 * L ≤ Fintype.card V * k ∧
      ∀ m (c : Fin m → V), IsDirectedCycle G c → m ≤ L) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Digraphs with a digon outside the bounded-circumference case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (¬ ∃ L : ℕ, 0 < L ∧ (k + 1).choose 2 * L ≤ Fintype.card V * k ∧
      ∀ m (c : Fin m → V), IsDirectedCycle G c → m ≤ L) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H2 := by
  classical
  intro hOriented hDigon V _ _ _ G _ k hk hloop hout hin
  by_cases h : ∃ L : ℕ, 0 < L ∧ (k + 1).choose 2 * L ≤ Fintype.card V * k ∧
      ∀ m (c : Fin m → V), IsDirectedCycle G c → m ≤ L
  · obtain ⟨L, hL, hcard, hshort⟩ := h
    let A : Finset (V × V) := Finset.univ.filter (fun a => G.Adj a.1 a.2)
    have ha : Balanced A ∧ A.card = Fintype.card V * k := arc_fibers G hout hin
    have hbudget : (k + 1).choose 2 * L ≤ A.card := ha.2.symm ▸ hcard
    obtain ⟨len, c, hc, _, hdis⟩ := pack_short_cycles G hL hloop hshort
      ((k + 1).choose 2) A (fun a h => (Finset.mem_filter.mp h).2) ha.1 hbudget
    exact ⟨len, c, hc, hdis⟩
  · by_cases hd : ∃ u v, G.Adj u v ∧ G.Adj v u
    · exact hDigon V G k hk hloop hout hin h hd
    · exact hOriented V G k hk hloop hout hin h (fun u v huv hvu => hd ⟨u, v, huv, hvu⟩)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1
