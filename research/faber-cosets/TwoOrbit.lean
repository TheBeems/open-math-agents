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


end FaberEquivariant

namespace FaberTwoOrbits

/-- A perfect matching in a disjoint union of complete bipartite components
can be changed to pass through any prescribed edge. Every previously prescribed
edge disjoint from that edge remains in the matching. -/
theorem insert_edge {D : Type*} [DecidableEq D] (R : D → D → Prop)
    (rectangle : ∀ a b c e, R a b → R a c → R e b → R e c)
    (p : Equiv.Perm D) (hp : ∀ x, R x (p x)) (a b : D) (hab : R a b) :
    ∃ q : Equiv.Perm D, (∀ x, R x (q x)) ∧ q a = b ∧
      ∀ x, x ≠ a → p x ≠ b → q x = p x := by
  let q := Equiv.swap b (p a) * p
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x
    change R x (Equiv.swap b (p a) (p x))
    by_cases h : p x = b
    · rw [h, Equiv.swap_apply_left]
      exact rectangle a b (p a) x hab (hp a) (h ▸ hp x)
    · by_cases ha : p x = p a
      · have : x = a := p.injective ha
        subst x
        rw [Equiv.swap_apply_right]
        exact hab
      · rw [Equiv.swap_apply_of_ne_of_ne h ha]
        exact hp x
  · change Equiv.swap b (p a) (p a) = b
    exact Equiv.swap_apply_right _ _
  · intro x hxa hxb
    change Equiv.swap b (p a) (p x) = p x
    exact Equiv.swap_apply_of_ne_of_ne hxb (fun he => hxa (p.injective he))

/-- Subdirect products supply the complete bipartite components using their
group operation, even when the groups are nonabelian. -/
theorem subgroup_rectangle {K : Type*} [Group K] (L : Subgroup (K × K))
    (a b c e : K) (hab : (a,b) ∈ L) (hac : (a,c) ∈ L) (heb : (e,b) ∈ L) :
    (e,c) ∈ L := by
  have h := L.mul_mem (L.mul_mem heb (L.inv_mem hab)) hac
  have heq : (e,b) * (a,b)⁻¹ * (a,c) = (e,c) := by
    apply Prod.ext
    · change e * a⁻¹ * a = e
      group
    · change b * b⁻¹ * c = c
      group
  rwa [heq] at h

/-- Prescribe the identity edge and a second edge of the subdirect product. -/
theorem prescribe_two {K : Type*} [Group K] [DecidableEq K]
    (L : Subgroup (K × K)) (p : Equiv.Perm K) (hp : ∀ x, (x,p x) ∈ L)
    (a b : K) (hab : (a,b) ∈ L) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ q : Equiv.Perm K, (∀ x, (x,q x) ∈ L) ∧ q 1 = 1 ∧ q a = b := by
  let R (x y : K) := (x,y) ∈ L
  have rect : ∀ x y z u, R x y → R x z → R u y → R u z := subgroup_rectangle L
  obtain ⟨p',hp',hone,_⟩ := insert_edge R rect p hp 1 1 L.one_mem
  obtain ⟨q,hq,hqab,hretain⟩ := insert_edge R rect p' hp' a b hab
  exact ⟨q,hq,(hretain 1 (Ne.symm ha) (by rwa [hone, ne_comm])).trans hone,hqab⟩

/-- A subdirect product of two copies of a finite group has a bijective system
of representatives for both projections. Left translation shows that the
incidence matrix has constant row sums and constant column sums. -/
theorem subdirect_matching {K : Type*} [Group K] [Fintype K] (L : Subgroup (K × K))
    (hleft : ∀ a : K, ∃ b, (a,b) ∈ L) (hright : ∀ b : K, ∃ a, (a,b) ∈ L) :
    ∃ p : Equiv.Perm K, ∀ a, (a,p a) ∈ L := by
  classical
  let w (a b : K) : ℕ := if (a,b) ∈ L then 1 else 0
  have invariant (a b x y : K) (hab : (a,b) ∈ L) : w (a*x) (b*y) = w x y := by
    have equiv : (a*x,b*y) ∈ L ↔ (x,y) ∈ L := by
      change (a,b) * (x,y) ∈ L ↔ _
      constructor
      · intro h
        simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem hab) h
      · exact L.mul_mem hab
    simp only [w, equiv]
  let r := ∑ y, w 1 y
  let c := ∑ x, w x 1
  have row (x : K) : ∑ y, w x y = r := by
    obtain ⟨b,hb⟩ := hleft x
    calc
      _ = ∑ y, w x (b*y) := (Equiv.sum_comp (Equiv.mulLeft b) (w x)).symm
      _ = _ := Finset.sum_congr rfl fun y _ => by simpa only [mul_one] using invariant x b 1 y hb
  have col (y : K) : ∑ x, w x y = c := by
    obtain ⟨a,ha⟩ := hright y
    calc
      _ = ∑ x, w (a*x) y := (Equiv.sum_comp (Equiv.mulLeft a) (fun x => w x y)).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by simpa only [mul_one] using invariant a y x 1 ha
  have total : (∑ x, ∑ y, w x y) = ∑ y, ∑ x, w x y := Finset.sum_comm
  simp only [row,col,Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  have eqRC : r = c := Nat.eq_of_mul_eq_mul_left Fintype.card_pos total
  have hpos : 0 < r := by
    have one : w 1 1 = 1 := if_pos L.one_mem
    have bound : w 1 1 ≤ ∑ y, w 1 y :=
      Finset.single_le_sum (fun y _ => Nat.zero_le (w 1 y)) (Finset.mem_univ 1)
    exact lt_of_lt_of_le (by rw [one]; decide) bound
  obtain ⟨p,hp⟩ := FaberEquivariant.weighted_hall w r hpos row (fun j => (col j).trans eqRC.symm)
  exact ⟨p,fun a => by by_contra hn; simpa [w,hn] using hp a⟩

theorem subdirect_matching_with_two {K : Type*} [Group K] [Fintype K]
    (L : Subgroup (K × K)) (hleft : ∀ a : K, ∃ b, (a,b) ∈ L)
    (hright : ∀ b : K, ∃ a, (a,b) ∈ L) (a b : K) (hab : (a,b) ∈ L)
    (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ q : Equiv.Perm K, (∀ x, (x,q x) ∈ L) ∧ q 1 = 1 ∧ q a = b := by
  classical
  obtain ⟨p,hp⟩ := subdirect_matching L hleft hright
  exact prescribe_two L p hp a b hab ha hb

end FaberTwoOrbits
#print axioms FaberTwoOrbits.prescribe_two
#print axioms FaberTwoOrbits.subdirect_matching_with_two


namespace FaberTwoOrbits

variable {K : Type*} [Group K]

/-- The left regular action in the same coordinates on two orbits. -/
def diagonalLeft (k : K) : Equiv.Perm (Bool × K) :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.mulLeft k)

/-- Independent right translations in the two layers. -/
def rightLayers (p : K × K) : Equiv.Perm (Bool × K) where
  toFun v := (v.1, v.2 * (if v.1 then p.2 else p.1))
  invFun v := (v.1, v.2 * (if v.1 then p.2 else p.1)⁻¹)
  left_inv := by
    rintro ⟨i, x⟩
    cases i <;> simp [mul_assoc]
  right_inv := by
    rintro ⟨i, x⟩
    cases i <;> simp [mul_assoc]

private theorem rightLayers_one : rightLayers (1 : K × K) = 1 := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  cases i <;> exact Prod.ext rfl (mul_one x)

private theorem rightLayers_mul (p q : K × K) :
    rightLayers (p * q) = rightLayers q * rightLayers p := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  cases i
  · exact Prod.ext rfl (mul_assoc x p.1 q.1).symm
  · exact Prod.ext rfl (mul_assoc x p.2 q.2).symm

private theorem rightLayers_inv (p : K × K) :
    rightLayers p⁻¹ = (rightLayers p)⁻¹ := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  cases i <;> rfl

/-- The pairs of right translations that occur in a given permutation group. -/
def verticalSubgroup (G : Subgroup (Equiv.Perm (Bool × K))) : Subgroup (K × K) where
  carrier := {p | rightLayers p ∈ G}
  one_mem' := by
    change rightLayers 1 ∈ G
    rw [rightLayers_one]
    exact G.one_mem
  mul_mem' := by
    intro p q hp hq
    change rightLayers (p * q) ∈ G
    rw [rightLayers_mul]
    exact G.mul_mem hq hp
  inv_mem' := by
    intro p hp
    change rightLayers p⁻¹ ∈ G
    rw [rightLayers_inv]
    exact G.inv_mem hp

private theorem centralizer_evaluation {g : Equiv.Perm (Bool × K)}
    (hg : g ∈ Subgroup.centralizer (Set.range diagonalLeft)) (i : Bool) (x : K) :
    g (i, x) = ((g (i, 1)).1, x * (g (i, 1)).2) := by
  have h := (Subgroup.mem_centralizer_iff.mp hg) (diagonalLeft x) (Set.mem_range_self x)
  have he := congrArg (fun p : Equiv.Perm (Bool × K) => p (i, 1)) h
  change ((g (i, 1)).1, x * (g (i, 1)).2) = g (i, x * 1) at he
  simpa only [mul_one] using he.symm

private theorem distinct_layers {g : Equiv.Perm (Bool × K)}
    (hg : g ∈ Subgroup.centralizer (Set.range diagonalLeft)) :
    (g (false, 1)).1 ≠ (g (true, 1)).1 := by
  intro h
  let x := (g (false, 1)).2 * (g (true, 1)).2⁻¹
  have he : g (false, 1) = g (true, x) := calc
    g (false, 1) = ((g (true, 1)).1, x * (g (true, 1)).2) := by
      apply Prod.ext
      · exact h
      · dsimp [x]
        group
    _ = g (true, x) := (centralizer_evaluation hg true x).symm
  have hfalse : false = true := congrArg Prod.fst (g.injective he)
  cases hfalse

private theorem layer_action {g : Equiv.Perm (Bool × K)}
    (hg : g ∈ Subgroup.centralizer (Set.range diagonalLeft)) (i : Bool) (x : K) :
    (g (i, x)).1 = if (g (false, 1)).1 = false then i else !i := by
  have he := congrArg Prod.fst (centralizer_evaluation hg i x)
  change (g (i, x)).1 = (g (i, 1)).1 at he
  rw [he]
  have hne := distinct_layers hg
  cases h₀ : (g (false, 1)).1 <;> cases h₁ : (g (true, 1)).1 <;> cases i <;>
    simp_all

private theorem preserving_is_rightLayers {g : Equiv.Perm (Bool × K)}
    (hg : g ∈ Subgroup.centralizer (Set.range diagonalLeft))
    (h₀ : (g (false, 1)).1 = false) :
    g = rightLayers ((g (false, 1)).2, (g (true, 1)).2) := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  have hfirst : (g (i, 1)).1 = i := by
    rw [layer_action hg i 1, if_pos h₀]
  rw [centralizer_evaluation hg i x, hfirst]
  cases i <;> rfl

/-- Transitivity of a group commuting with the diagonal left action makes
both projections of its vertical subgroup onto. -/
theorem verticalSubdirect (G : Subgroup (Equiv.Perm (Bool × K)))
    (hcentral : G ≤ Subgroup.centralizer (Set.range diagonalLeft))
    (htrans : ∀ x y, ∃ g ∈ G, g x = y) :
    (∀ u : K, ∃ v, (u, v) ∈ verticalSubgroup G) ∧
    (∀ v : K, ∃ u, (u, v) ∈ verticalSubgroup G) := by
  constructor
  · intro u
    obtain ⟨g, hg, hu⟩ := htrans (false, 1) (false, u)
    have hfirst : (g (false, 1)).1 = false := congrArg Prod.fst hu
    have hsecond : (g (false, 1)).2 = u := congrArg Prod.snd hu
    refine ⟨(g (true, 1)).2, ?_⟩
    change rightLayers (u, (g (true, 1)).2) ∈ G
    rw [← hsecond, ← preserving_is_rightLayers (hcentral hg) hfirst]
    exact hg
  · intro v
    obtain ⟨g, hg, hv⟩ := htrans (true, 1) (true, v)
    have htrue : (g (true, 1)).1 = true := congrArg Prod.fst hv
    have hfalse : (g (false, 1)).1 = false := by
      have hne := distinct_layers (hcentral hg)
      cases h : (g (false, 1)).1 <;> simp_all
    have hsecond : (g (true, 1)).2 = v := congrArg Prod.snd hv
    refine ⟨(g (false, 1)).2, ?_⟩
    change rightLayers ((g (false, 1)).2, v) ∈ G
    rw [← hsecond, ← preserving_is_rightLayers (hcentral hg) hfalse]
    exact hg

private theorem swapped_layer {g : Equiv.Perm (Bool × K)}
    (hg : g ∈ Subgroup.centralizer (Set.range diagonalLeft))
    (hs : (g (false, 1)).1 = true) (v : Bool × K) :
    (g v).1 = !v.1 := by
  obtain ⟨i, x⟩ := v
  simpa [hs] using layer_action hg i x

private theorem extend_layers_sharp (S : Equiv.Perm (Bool × K))
    (hS : ∀ v, (S v).1 = !v.1) (q : Equiv.Perm K)
    (W : Bool × K → Equiv.Perm (Bool × K))
    (hW : ∀ i, W i = if i.1 then S * rightLayers (i.2, q i.2) else rightLayers (i.2, q i.2))
    (v : Bool × K) : Function.Bijective (fun p => W p v) := by
  let T (k : K) := rightLayers (k, q k)
  let c : K ≃ K := if v.1 then q.trans (Equiv.mulLeft v.2) else Equiv.mulLeft v.2
  have hc (k : K) : T k v = (v.1, c k) := by
    obtain ⟨i, x⟩ := v
    cases i <;> rfl
  have hTinj {k l : K} (h : T k v = T l v) : k = l :=
    c.injective (by simpa only [hc] using congrArg Prod.snd h)
  have hTsurj (y : Bool × K) (hy : y.1 = v.1) : ∃ k, T k v = y := by
    refine ⟨c.symm y.2, ?_⟩
    rw [hc]
    exact Prod.ext hy.symm (c.apply_symm_apply y.2)
  have h₀ (k : K) : W (false, k) v = T k v :=
    congrArg (fun p : Equiv.Perm (Bool × K) => p v) (hW (false, k))
  have h₁ (k : K) : W (true, k) v = S (T k v) :=
    congrArg (fun p : Equiv.Perm (Bool × K) => p v) (hW (true, k))
  have hneq : v.1 ≠ !v.1 := by cases h : v.1 <;> decide
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    cases i <;> cases j
    · exact Prod.ext rfl (hTinj (by simpa only [h₀] using h))
    · have hbits : v.1 = !v.1 := by
        simpa only [h₀, h₁, hS, hc] using congrArg Prod.fst h
      exact (hneq hbits).elim
    · have hbits : (!v.1) = v.1 := by
        simpa only [h₀, h₁, hS, hc] using congrArg Prod.fst h
      exact (hneq hbits.symm).elim
    · exact Prod.ext rfl (hTinj (S.injective (by simpa only [h₁] using h)))
  · intro y
    by_cases hy : y.1 = v.1
    · obtain ⟨k, hk⟩ := hTsurj y hy
      exact ⟨(false, k), (h₀ k).trans hk⟩
    · have hz : (S.symm y).1 = v.1 := by
        have hbits := hS (S.symm y)
        rw [Equiv.apply_symm_apply] at hbits
        cases h : v.1 <;> cases h' : (S.symm y).1 <;> simp_all
      obtain ⟨k, hk⟩ := hTsurj (S.symm y) hz
      refine ⟨(true, k), ?_⟩
      change W (true, k) v = y
      rw [h₁, hk, Equiv.apply_symm_apply]

/-- Prescribe a swap and a fixed-point-free layer-preserving element. The
sharp family also contains their product. -/
theorem sharp_two_layers [Fintype K] (G : Subgroup (Equiv.Perm (Bool × K)))
    (hcentral : G ≤ Subgroup.centralizer (Set.range diagonalLeft))
    (htrans : ∀ x y, ∃ g ∈ G, g x = y)
    (S P : Equiv.Perm (Bool × K)) (hSG : S ∈ G) (hPG : P ∈ G)
    (hS : (S (false, 1)).1 = true) (hP : (P (false, 1)).1 = false)
    (hfree : ∀ v, P v ≠ v) :
    ∃ W : Bool × K → Equiv.Perm (Bool × K),
      (∀ i, W i ∈ G) ∧ (∀ v, Function.Bijective (fun i => W i v)) ∧
      W (false, 1) = 1 ∧ W (true, 1) = S ∧ P ∈ Set.range W ∧ S * P ∈ Set.range W := by
  let a := (P (false, 1)).2
  let b := (P (true, 1)).2
  have hR : P = rightLayers (a, b) := preserving_is_rightLayers (hcentral hPG) hP
  have hab : (a, b) ∈ verticalSubgroup G := by
    change rightLayers (a, b) ∈ G
    rwa [← hR]
  have ha : a ≠ 1 := fun h => hfree (false, 1) (Prod.ext hP h)
  have hb : b ≠ 1 := by
    intro h
    apply hfree (true, 1)
    apply Prod.ext _ h
    rw [layer_action (hcentral hPG) true 1, if_pos hP]
  obtain ⟨hleft, hright⟩ := verticalSubdirect G hcentral htrans
  obtain ⟨q, hq, hq₁, hqa⟩ :=
    subdirect_matching_with_two (verticalSubgroup G) hleft hright a b hab ha hb
  let W (i : Bool × K) : Equiv.Perm (Bool × K) :=
    if i.1 then S * rightLayers (i.2, q i.2) else rightLayers (i.2, q i.2)
  have hW (i : Bool × K) : W i ∈ G := by
    have hi : rightLayers (i.2, q i.2) ∈ G := hq i.2
    dsimp only [W]
    split
    · exact G.mul_mem hSG hi
    · exact hi
  have hW₀ : W (false, 1) = 1 := by
    change rightLayers (1, q 1) = 1
    rw [hq₁]
    exact rightLayers_one
  have hWP : W (false, a) = P := by
    change rightLayers (a, q a) = P
    rw [hqa, ← hR]
  refine ⟨W, hW, extend_layers_sharp S (swapped_layer (hcentral hSG) hS) q W (fun _ => rfl),
    hW₀, ?_, ⟨(false, a), hWP⟩, ?_⟩
  · change S * W (false, 1) = S
    rw [hW₀, mul_one]
  · refine ⟨(true, a), ?_⟩
    change S * W (false, a) = S * P
    rw [hWP]

private def preservingSubgroup : Subgroup (Equiv.Perm (Bool × K)) where
  carrier := {g | ∀ v, (g v).1 = v.1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh v
    change (g (h v)).1 = v.1
    exact (hg (h v)).trans (hh v)
  inv_mem' := by
    intro g hg v
    change (g.symm v).1 = v.1
    have h := hg (g.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Two fixed-point-free, disjoint generators commuting with a two-orbit
regular action admit one sharply transitive family containing both. -/
theorem twoOrbitSharp [Fintype K] (A B : Equiv.Perm (Bool × K))
    (hA : ∀ k : K, Commute (diagonalLeft k) A)
    (hB : ∀ k : K, Commute (diagonalLeft k) B)
    (htrans : ∀ x y, ∃ g ∈ Subgroup.closure ({A, B} : Set _), g x = y)
    (hAfree : ∀ v, A v ≠ v) (hBfree : ∀ v, B v ≠ v) (hdiff : ∀ v, A v ≠ B v) :
    ∃ W : Bool × K → Equiv.Perm (Bool × K),
      (∀ i, W i ∈ Subgroup.closure ({A, B} : Set _)) ∧
      (∀ v, Function.Bijective (fun i => W i v)) ∧
      1 ∈ Set.range W ∧ A ∈ Set.range W ∧ B ∈ Set.range W := by
  let G := Subgroup.closure ({A, B} : Set (Equiv.Perm (Bool × K)))
  have hAG : A ∈ G := Subgroup.subset_closure (by simp)
  have hBG : B ∈ G := Subgroup.subset_closure (by simp)
  have hcentral : G ≤ Subgroup.centralizer (Set.range diagonalLeft) := by
    dsimp only [G]
    rw [Subgroup.closure_le]
    intro g hg
    have him : g = A ∨ g = B := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨k, rfl⟩
    rcases him with rfl | rfl
    · exact (hA k).eq
    · exact (hB k).eq
  have hsome : (A (false, 1)).1 = true ∨ (B (false, 1)).1 = true := by
    by_contra hn
    have ap : (A (false, 1)).1 = false := by
      cases h : (A (false, 1)).1 <;> simp_all
    have bp : (B (false, 1)).1 = false := by
      cases h : (B (false, 1)).1 <;> simp_all
    have hpres : G ≤ preservingSubgroup := by
      dsimp only [G]
      rw [Subgroup.closure_le]
      intro g hg
      have him : g = A ∨ g = B := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg
      change ∀ v, (g v).1 = v.1
      rintro ⟨i, x⟩
      rcases him with rfl | rfl
      · rw [layer_action (hcentral hAG) i x, if_pos ap]
      · rw [layer_action (hcentral hBG) i x, if_pos bp]
    obtain ⟨g, hg, he⟩ := htrans (false, 1) (true, 1)
    have hgp := hpres hg
    change ∀ v, (g v).1 = v.1 at hgp
    have hp := hgp (false, (1 : K))
    rw [he] at hp
    cases hp
  by_cases ha : (A (false, 1)).1 = false
  · have hb : (B (false, 1)).1 = true := hsome.resolve_left (by rw [ha]; decide)
    obtain ⟨W, hm, hs, h₀, h₁, hp, _⟩ :=
      sharp_two_layers G hcentral htrans B A hBG hAG hb ha hAfree
    exact ⟨W, hm, hs, ⟨(false, 1), h₀⟩, hp, ⟨(true, 1), h₁⟩⟩
  · have ha' : (A (false, 1)).1 = true := by
      cases h : (A (false, 1)).1 <;> simp_all
    by_cases hb : (B (false, 1)).1 = false
    · obtain ⟨W, hm, hs, h₀, h₁, hp, _⟩ :=
        sharp_two_layers G hcentral htrans A B hAG hBG ha' hb hBfree
      exact ⟨W, hm, hs, ⟨(false, 1), h₀⟩, ⟨(true, 1), h₁⟩, hp⟩
    · have hb' : (B (false, 1)).1 = true := by
        cases h : (B (false, 1)).1 <;> simp_all
      let P := A⁻¹ * B
      have hPG : P ∈ G := G.mul_mem (G.inv_mem hAG) hBG
      have hAP : A * P = B := by dsimp [P]; group
      have hp : (P (false, 1)).1 = false := by
        have h := congrArg (fun g : Equiv.Perm (Bool × K) => (g (false, 1)).1) hAP
        change (A (P (false, 1))).1 = (B (false, 1)).1 at h
        rw [swapped_layer (hcentral hAG) ha', hb'] at h
        cases h₀ : (P (false, 1)).1 <;> simp_all
      have hPfree (v : Bool × K) : P v ≠ v := by
        intro he
        have hv := congrArg (fun g : Equiv.Perm (Bool × K) => g v) hAP
        change A (P v) = B v at hv
        rw [he] at hv
        exact hdiff v hv
      obtain ⟨W, hm, hs, h₀, h₁, _, hbW⟩ :=
        sharp_two_layers G hcentral htrans A P hAG hPG ha' hp hPfree
      rw [hAP] at hbW
      exact ⟨W, hm, hs, ⟨(false, 1), h₀⟩, ⟨(true, 1), h₁⟩, hbW⟩

end FaberTwoOrbits

#print axioms FaberTwoOrbits.verticalSubdirect
#print axioms FaberTwoOrbits.twoOrbitSharp

#print axioms FaberTwoOrbits.verticalSubdirect
#print axioms FaberTwoOrbits.twoOrbitSharp