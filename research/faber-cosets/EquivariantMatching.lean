import Mathlib

open scoped BigOperators

namespace FaberEquivariant

-- The Hall counting argument generalizes the degree-two argument used by @lennyRug.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b2abc7d1cd8fd694e960aa39fcb6d9ba25dda95/proofs/arxiv-2509.13432.R2.H1.lean#L17-L150 (via LTS Wiki)
/-- A nonnegative square matrix with positive common row and column sums has
a permutation supported on its positive entries. -/
theorem weighted_hall {D : Type*} [Fintype D] (w : D → D → ℕ)
    (degree : ℕ) (hpos : 0 < degree)
    (hrow : ∀ i, ∑ j, w i j = degree)
    (hcol : ∀ j, ∑ i, w i j = degree) :
    ∃ σ : Equiv.Perm D, ∀ i, 0 < w i (σ i) := by
  classical
  let neighbors (i : D) : Finset D := Finset.univ.filter (fun j => 0 < w i j)
  have hall : ∀ A : Finset D, A.card ≤ (A.biUnion neighbors).card := by
    intro A
    let B := A.biUnion neighbors
    have outside (i : D) (hi : i ∈ A) (j : D) (hj : j ∉ B) : w i j = 0 := by
      by_contra h
      exact hj (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩⟩)
    have row_at (i : D) (hi : i ∈ A) : ∑ j ∈ B, w i j = degree := by
      calc
        ∑ j ∈ B, w i j = ∑ j, w i j :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => outside i hi j hj)
        _ = degree := hrow i
    have col_at (j : D) : ∑ i ∈ A, w i j ≤ degree := by
      calc
        ∑ i ∈ A, w i j ≤ ∑ i, w i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
        _ = degree := hcol j
    have bound : A.card * degree ≤ B.card * degree := calc
      A.card * degree = ∑ i ∈ A, ∑ j ∈ B, w i j := by
        rw [Finset.sum_congr rfl row_at, Finset.sum_const, smul_eq_mul]
      _ = ∑ j ∈ B, ∑ i ∈ A, w i j := Finset.sum_comm
      _ ≤ ∑ _j ∈ B, degree := Finset.sum_le_sum (fun j _ => col_at j)
      _ = B.card * degree := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right bound hpos
  obtain ⟨f, hf, hselected⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro i
  exact (Finset.mem_filter.mp (hselected i)).2


/-- The action of the same left multiplication on each fiber commutes with p.
Its values at the fiber identities determine its values everywhere. -/
def FiberEquivariant {D K : Type*} [Group K] (p : Equiv.Perm (D × K)) : Prop :=
  ∀ (i : D) (k : K), p (i, k) = ((p (i, 1)).1, k * (p (i, 1)).2)

/-- Evaluating the family at any point is injective. -/
def PointwiseDisjoint {V : Type*} (P : Finset (Equiv.Perm V)) : Prop :=
  ∀ x : V, Set.InjOn (fun p : Equiv.Perm V => p x) (↑P : Set (Equiv.Perm V))

private noncomputable def unused {I X : Type*} [Fintype X]
    (P : Finset I) (eval : I → X) : Finset X := by
  classical
  exact Finset.univ \ P.image eval

private theorem mem_unused {I X : Type*} [Fintype X]
    (P : Finset I) (eval : I → X) (x : X) :
    x ∈ unused P eval ↔ ∀ p ∈ P, eval p ≠ x := by
  classical
  simp only [unused, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    not_exists, not_and]

private theorem card_unused {I X : Type*} [Fintype X] (P : Finset I) (eval : I → X)
    (hinj : Set.InjOn eval (↑P : Set I)) :
    (unused P eval).card = Fintype.card X - P.card := by
  classical
  rw [unused, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_image_of_injOn hinj]

private noncomputable def fiber {D K : Type*} [Fintype K]
    (S : Finset (D × K)) (i : D) : Finset K := by
  classical
  exact Finset.univ.filter (fun k => (i, k) ∈ S)

private theorem card_by_fibers {D K : Type*} [Fintype D] [Fintype K]
    (S : Finset (D × K)) :
    (∑ i : D, (fiber S i).card) = S.card := by
  classical
  calc
    (∑ i : D, (fiber S i).card) =
        ∑ i : D, (S.filter (fun v => v.1 = i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      unfold fiber
      refine Finset.card_bij (fun k _ => (i, k)) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro a _ b _ hab
        exact congrArg Prod.snd hab
      · rintro ⟨j, k⟩ hv
        obtain ⟨hS, hji⟩ := Finset.mem_filter.mp hv
        change j = i at hji
        subst j
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
    _ = S.card :=
      (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := Prod.fst)
        (fun _ _ => Finset.mem_univ _)).symm

/-- Until every possible destination is used, there is a fiber-equivariant
permutation pointwise disjoint from all existing ones. -/
theorem exists_fresh_perm {D K : Type*} [Fintype D] [Group K] [Fintype K]
    (P : Finset (Equiv.Perm (D × K)))
    (he : ∀ p ∈ P, FiberEquivariant p) (hd : PointwiseDisjoint P)
    (hsmall : P.card < Fintype.card (D × K)) :
    ∃ p : Equiv.Perm (D × K), FiberEquivariant p ∧
      ∀ x q, q ∈ P → p x ≠ q x := by
  classical
  let free (i j : D) : Finset K :=
    fiber (unused P (fun p => p (i, 1))) j
  let degree := Fintype.card (D × K) - P.card
  have inv_injOn (y : D × K) :
      Set.InjOn (fun p : Equiv.Perm (D × K) => p.symm y) (↑P : Set _) := by
    intro p hp q hq hpq
    apply hd (p.symm y) hp hq
    calc
      p (p.symm y) = y := p.apply_symm_apply y
      _ = q (q.symm y) := (q.apply_symm_apply y).symm
      _ = q (p.symm y) := congrArg q hpq.symm
  have row (i : D) : (∑ j, (free i j).card) = degree := by
    calc
      (∑ j, (free i j).card) = (unused P (fun p => p (i, 1))).card := card_by_fibers _
      _ = degree := card_unused _ _ (hd (i, 1))
  have offset (i j : D) (k : K) :
      k ∈ free i j ↔ (i, k⁻¹) ∈ unused P (fun p => p.symm (j, 1)) := by
    simp only [free, fiber, Finset.mem_filter, Finset.mem_univ, true_and, mem_unused]
    have inverse_offset (p : Equiv.Perm (D × K)) (hp : p ∈ P) :
        p (i, 1) = (j, k) ↔ p.symm (j, 1) = (i, k⁻¹) := by
      constructor
      · intro h
        apply p.injective
        rw [p.apply_symm_apply, he p hp i k⁻¹, h]
        simp
      · intro h
        have hpre : p (i, k⁻¹) = (j, 1) := by
          rw [← h, p.apply_symm_apply]
        rw [he p hp i k⁻¹] at hpre
        apply Prod.ext
        · have first := congrArg Prod.fst hpre
          exact first
        have hmul : k⁻¹ * (p (i, 1)).2 = 1 := congrArg Prod.snd hpre
        calc
          (p (i, 1)).2 = k * (k⁻¹ * (p (i, 1)).2) := by simp [← mul_assoc]
          _ = k := by rw [hmul, mul_one]
    exact ⟨fun h p hp heq => h p hp ((inverse_offset p hp).mpr heq),
      fun h p hp heq => h p hp ((inverse_offset p hp).mp heq)⟩
  have cell (i j : D) : (free i j).card =
      (fiber (unused P (fun p => p.symm (j, 1))) i).card := by
    unfold fiber
    refine Finset.card_bij (fun k _ => k⁻¹) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (offset i j k).mp hk⟩
    · intro a _ b _ hab
      exact inv_injective hab
    · intro k hk
      have hinv : k⁻¹ ∈ free i j :=
        (offset i j k⁻¹).mpr (by simpa only [inv_inv] using (Finset.mem_filter.mp hk).2)
      exact ⟨k⁻¹, hinv, inv_inv _⟩
  have col (j : D) : (∑ i, (free i j).card) = degree := by
    simp_rw [cell _ j]
    rw [card_by_fibers, card_unused _ _ (inv_injOn (j, 1))]
  obtain ⟨σ, hσ⟩ := weighted_hall (fun i j => (free i j).card) degree
    (Nat.sub_pos_of_lt hsmall) row col
  have hnonempty (i : D) : (free i (σ i)).Nonempty :=
    Finset.card_pos.mp (hσ i)
  choose c hc using hnonempty
  let f : D × K → D × K := fun x => (σ x.1, x.2 * c x.1)
  have hf : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have hij : i = j := σ.injective (congrArg Prod.fst h)
    subst j
    exact Prod.ext rfl (mul_right_cancel (congrArg Prod.snd h))
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨p, ?_, ?_⟩
  · intro i k
    change (σ i, k * c i) = (σ i, k * (1 * c i))
    rw [one_mul]
  · rintro ⟨i, k⟩ q hq heq
    have hmem : (σ i, c i) ∈ unused P (fun q => q (i, 1)) :=
      (Finset.mem_filter.mp (hc i)).2
    have havoid := (mem_unused _ _ _).mp hmem q hq
    rw [he q hq i k] at heq
    have hfst : σ i = (q (i, 1)).1 := congrArg Prod.fst heq
    have hsnd : c i = (q (i, 1)).2 := mul_left_cancel (congrArg Prod.snd heq)
    exact havoid (Prod.ext hfst.symm hsnd.symm)

/-- In the centralizer of the free fiber action of a finite group, every
pointwise-disjoint family of permutations extends to a sharply transitive one. -/
theorem extend_perm_family {D K : Type*} [Fintype D] [Group K] [Fintype K]
    (P : Finset (Equiv.Perm (D × K)))
    (he : ∀ p ∈ P, FiberEquivariant p) (hd : PointwiseDisjoint P) :
    ∃ Q : Finset (Equiv.Perm (D × K)), P ⊆ Q ∧
      (∀ p ∈ Q, FiberEquivariant p) ∧ (∀ x y, ∃! p, p ∈ Q ∧ p x = y) := by
  classical
  let admissible (Q : Finset (Equiv.Perm (D × K))) :=
    P ⊆ Q ∧ (∀ p ∈ Q, FiberEquivariant p) ∧ PointwiseDisjoint Q
  let candidates : Finset (Finset (Equiv.Perm (D × K))) := Finset.univ.filter admissible
  have hmembers (Q : Finset (Equiv.Perm (D × K))) :
      Q ∈ candidates ↔ admissible Q := by simp [candidates]
  have hnonempty : candidates.Nonempty := ⟨P, (hmembers P).mpr ⟨fun _ h => h, he, hd⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  obtain ⟨hPQ, hQe, hQd⟩ := (hmembers Q).mp hQ
  have full : Fintype.card (D × K) ≤ Q.card := by
    by_contra! hsmall
    obtain ⟨p, hp, hfresh⟩ := exists_fresh_perm Q hQe hQd hsmall
    have hnotin : p ∉ Q := by
      intro hin
      have hV : Nonempty (D × K) :=
        Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hsmall)
      obtain ⟨x⟩ := hV
      exact hfresh x p hin rfl
    have hadd : admissible (insert p Q) := by
      refine ⟨fun q hq => Finset.mem_insert_of_mem (hPQ hq), ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · exact hQe q hq
      · intro x a ha b hb hab
        by_cases hap : a = p
        · subst a
          by_cases hbp : b = p
          · exact hbp.symm
          · exact (hfresh x b ((Finset.mem_insert.mp hb).resolve_left hbp) hab).elim
        · have haq := (Finset.mem_insert.mp ha).resolve_left hap
          by_cases hbp : b = p
          · subst b
            exact (hfresh x a haq hab.symm).elim
          · exact hQd x haq ((Finset.mem_insert.mp hb).resolve_left hbp) hab
    have hle := hmax _ ((hmembers _).mpr hadd)
    rw [Finset.card_insert_of_notMem hnotin] at hle
    omega
  refine ⟨Q, hPQ, hQe, ?_⟩
  intro x y
  have himage : Q.image (fun p => p x) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_image_of_injOn (hQd x)]
    exact full
  obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp (show y ∈ Q.image (fun p => p x) by simp [himage])
  exact ⟨p, ⟨hp, hpy⟩, fun q hq => hQd x hq.1 hp (hq.2.trans hpy.symm)⟩

end FaberEquivariant


namespace FaberEquivariant

/-- Turn any completed family into an indexed set of group elements.  The
evaluation at the chosen origin is used only to label the family. Sharpness
itself remains simultaneous at all starting points. -/
theorem indexed_closure_family {D K : Type*} [Fintype D] [Fintype K] [Group K]
    (x₀ : D × K) (G : Subgroup (Equiv.Perm (D × K)))
    (P : Finset (Equiv.Perm (D × K))) (hp : ∀ p ∈ P, FiberEquivariant p)
    (hd : PointwiseDisjoint P) (hG : ∀ g, FiberEquivariant g → g ∈ G) :
    ∃ T : (D × K) → Equiv.Perm (D × K),
      (∀ i, T i ∈ G) ∧ (∀ p ∈ P, p ∈ Set.range T) ∧
      ∀ v w, ∃! i, T i v = w := by
  classical
  obtain ⟨Q, hPQ, hE, hsharp⟩ := extend_perm_family P hp hd
  let eval (v : D × K) (q : ↥Q) : D × K := q.val v
  have bij (v : D × K) : Function.Bijective (eval v) := by
    constructor
    · intro a b hab
      obtain ⟨c, _, hc⟩ := hsharp v (a.val v)
      exact Subtype.ext ((hc a.val ⟨a.property, rfl⟩).trans
        (hc b.val ⟨b.property, hab.symm⟩).symm)
    · intro w
      obtain ⟨c, ⟨hc, hcw⟩, _⟩ := hsharp v w
      exact ⟨⟨c,hc⟩, hcw⟩
  let e : ↥Q ≃ D × K := Equiv.ofBijective (eval x₀) (bij x₀)
  refine ⟨fun i => (e.symm i).val, fun i => hG _ (hE _ (e.symm i).property), ?_, ?_⟩
  · intro p hp'
    let q : ↥Q := ⟨p,hPQ hp'⟩
    exact ⟨e q, congrArg Subtype.val (e.symm_apply_apply q)⟩
  · intro v w
    obtain ⟨q,hq⟩ := (bij v).surjective w
    refine ⟨e q, ?_, ?_⟩
    · simpa only [e.symm_apply_apply] using hq
    · intro i hi
      have heq : e.symm i = q := (bij v).injective (hi.trans hq.symm)
      exact (e.apply_symm_apply i).symm.trans (congrArg e heq)

end FaberEquivariant

#print axioms FaberEquivariant.indexed_closure_family
