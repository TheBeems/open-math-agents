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


namespace FaberTwoOrbits

variable {K : Type*} [Group K]

private theorem anchor_neighbours [Fintype K] (E : Bool × K → Bool × K → Prop)
    (hout : ∀ v, {u | E v u}.ncard = 2) (i : Bool) :
    ∃ d : Fin 2 → Bool × K, Function.Injective d ∧
      ∀ v, E (i, 1) v ↔ ∃ r, d r = v := by
  letI : Fintype {v : Bool × K // E (i, 1) v} := Fintype.ofFinite _
  have hcard : Fintype.card {v : Bool × K // E (i, 1) v} = 2 :=
    (Set.fintypeCard_eq_ncard {v | E (i, 1) v}).trans (hout (i, 1))
  let e : Fin 2 ≃ {v : Bool × K // E (i, 1) v} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun r => (e r).val, fun r s h => e.injective (Subtype.ext h), ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := e.surjective ⟨v, hv⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  · rintro ⟨r, hr⟩
    exact hr ▸ (e r).property

private theorem edge_translate (E : Bool × K → Bool × K → Prop)
    (hE : ∀ (k : K) v w, E (diagonalLeft k v) (diagonalLeft k w) ↔ E v w)
    (i j : Bool) (x z : K) : E (i, x) (j, x * z) ↔ E (i, 1) (j, z) := by
  have he := hE x (i, 1) (j, z)
  change E (i, x * 1) (j, x * z) ↔ E (i, 1) (j, z) at he
  simpa only [mul_one] using he

private def labels_to_false (f : Bool → Fin 2 → Bool) : Finset (Bool × Fin 2) :=
  Finset.univ.filter (fun z => f z.1 z.2 = false)

private theorem counts_to_false (E : Bool × K → Bool × K → Prop)
    (hE : ∀ (k : K) v w, E (diagonalLeft k v) (diagonalLeft k w) ↔ E v w)
    (d : Bool → Fin 2 → Bool × K) (hd : ∀ i, Function.Injective (d i))
    (hcover : ∀ i v, E (i, 1) v ↔ ∃ r, d i r = v) :
    (labels_to_false (fun i r => (d i r).1)).card = {v | E v (false, 1)}.ncard := by
  let D := labels_to_false (fun i r => (d i r).1)
  have hlabel (z : Bool × Fin 2) : z ∈ D ↔ (d z.1 z.2).1 = false := by
    simp [D, labels_to_false]
  have horbit (i j : Bool) (z : K) :
      E (i, z⁻¹) (j, 1) ↔ E (i, 1) (j, z) := by
    simpa only [inv_mul_cancel] using edge_translate E hE i j z⁻¹ z
  change D.card = _
  rw [← Set.ncard_coe_finset D]
  refine Set.ncard_congr (fun z _ => (z.1, (d z.1 z.2).2⁻¹)) ?_ ?_ ?_
  · intro z hz
    change E (z.1, (d z.1 z.2).2⁻¹) (false, 1)
    apply (horbit z.1 false (d z.1 z.2).2).mpr
    have hhead : d z.1 z.2 = (false, (d z.1 z.2).2) := Prod.ext ((hlabel z).mp hz) rfl
    rw [← hhead]
    exact (hcover z.1 _).mpr ⟨z.2, rfl⟩
  · rintro ⟨i, r⟩ ⟨j, s⟩ hr hs he
    have hij : i = j := congrArg Prod.fst he
    subst j
    have hfirst : (d i r).1 = (d i s).1 :=
      ((hlabel (i, r)).mp hr).trans ((hlabel (i, s)).mp hs).symm
    have hsecond : (d i r).2 = (d i s).2 := inv_injective (congrArg Prod.snd he)
    exact Prod.ext rfl (hd i (Prod.ext hfirst hsecond))
  · rintro ⟨i, z⟩ hz
    change E (i, z) (false, 1) at hz
    have htarget : E (i, 1) (false, z⁻¹) := by
      apply (horbit i false z⁻¹).mp
      simpa only [inv_inv] using hz
    obtain ⟨r, hr⟩ := (hcover i (false, z⁻¹)).mp htarget
    refine ⟨(i, r), (hlabel (i, r)).mpr (congrArg Prod.fst hr), ?_⟩
    change (i, (d i r).2⁻¹) = (i, z)
    rw [hr, inv_inv]

private def reorderTwo (s : Bool) : Equiv.Perm (Fin 2) :=
  if s then Equiv.swap 0 1 else Equiv.refl _

private def fourTargets (a b c d : Bool) (i : Bool) (r : Fin 2) : Bool :=
  if i then (if r = 0 then c else d) else if r = 0 then a else b

private theorem balanced_four_targets : ∀ a b c d : Bool,
    (labels_to_false (fourTargets a b c d)).card = 2 →
    ∃ s : Bool, ∀ r : Fin 2, fourTargets a b c d false r ≠
      fourTargets a b c d true (reorderTwo s r) := by
  decide +kernel

private theorem balance_targets (f : Bool → Fin 2 → Bool)
    (hf : (labels_to_false f).card = 2) :
    ∃ s : Bool, ∀ r : Fin 2, f false r ≠ f true (reorderTwo s r) := by
  have hrep : fourTargets (f false 0) (f false 1) (f true 0) (f true 1) = f := by
    funext i r
    cases i <;> fin_cases r <;> rfl
  have h := balanced_four_targets (f false 0) (f false 1) (f true 0) (f true 1)
  rw [hrep] at h
  exact h hf

/-- In the two regular orbit coordinates, a degree-two invariant edge relation
has two equivariant permutation factors that partition its outgoing edges. -/
theorem equivariantTwoFactors [Fintype K] (E : Bool × K → Bool × K → Prop)
    (hE : ∀ (k : K) v w, E (diagonalLeft k v) (diagonalLeft k w) ↔ E v w)
    (hout : ∀ v, {u | E v u}.ncard = 2)
    (hin : ∀ v, {u | E u v}.ncard = 2) :
    ∃ F : Fin 2 → Equiv.Perm (Bool × K),
      (∀ i k, Commute (diagonalLeft k) (F i)) ∧
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (∀ v, F 0 v ≠ F 1 v) := by
  classical
  choose d hd hc using anchor_neighbours E hout
  have hcount : (labels_to_false (fun i r => (d i r).1)).card = 2 :=
    (counts_to_false E hE d hd hc).trans (hin (false, 1))
  obtain ⟨s, hs⟩ := balance_targets (fun i r => (d i r).1) hcount
  let τ (i : Bool) : Equiv.Perm (Fin 2) := if i then reorderTwo s else Equiv.refl _
  let dest (i : Bool) (r : Fin 2) := d i (τ i r)
  have hsep (r : Fin 2) : (dest false r).1 ≠ (dest true r).1 := hs r
  let f (r : Fin 2) (v : Bool × K) : Bool × K := ((dest v.1 r).1, v.2 * (dest v.1 r).2)
  have hinj (r : Fin 2) : Function.Injective (f r) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      have hfirst := congrArg (Prod.fst : Bool × K → Bool) h
      change (dest i r).1 = (dest j r).1 at hfirst
      cases i <;> cases j
      · rfl
      · exact (hsep r hfirst).elim
      · exact (hsep r hfirst.symm).elim
      · rfl
    subst j
    have hsecond := congrArg (Prod.snd : Bool × K → K) h
    change x * (dest i r).2 = y * (dest i r).2 at hsecond
    exact Prod.ext rfl (mul_right_cancel hsecond)
  let F (r : Fin 2) : Equiv.Perm (Bool × K) :=
    Equiv.ofBijective (f r) (Finite.injective_iff_bijective.mp (hinj r))
  have hdisjoint (v : Bool × K) : Function.Injective (fun r : Fin 2 => F r v) := by
    obtain ⟨i, x⟩ := v
    intro r t h
    apply (τ i).injective
    apply hd i
    have hfirst := congrArg (Prod.fst : Bool × K → Bool) h
    change (dest i r).1 = (dest i t).1 at hfirst
    have hsecond := congrArg (Prod.snd : Bool × K → K) h
    change x * (dest i r).2 = x * (dest i t).2 at hsecond
    exact Prod.ext hfirst (mul_left_cancel hsecond)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro r k
    change diagonalLeft k * F r = F r * diagonalLeft k
    apply Equiv.ext
    rintro ⟨i, x⟩
    change ((dest i r).1, k * (x * (dest i r).2)) =
      ((dest i r).1, (k * x) * (dest i r).2)
    exact Prod.ext rfl (mul_assoc k x (dest i r).2).symm
  · rintro ⟨i, x⟩ r
    change E (i, x) ((dest i r).1, x * (dest i r).2)
    apply (edge_translate E hE i (dest i r).1 x (dest i r).2).mpr
    exact (hc i (dest i r)).mpr ⟨τ i r, rfl⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have horigin : E (i, 1) (j, x⁻¹ * y) :=
      (edge_translate E hE i j x (x⁻¹ * y)).mp (by simpa only [mul_inv_cancel_left] using h)
    obtain ⟨r, hr⟩ := (hc i (j, x⁻¹ * y)).mp horigin
    let t := (τ i).symm r
    have ht : dest i t = (j, x⁻¹ * y) := by
      change d i (τ i ((τ i).symm r)) = _
      rw [Equiv.apply_symm_apply, hr]
    have hF : F t (i, x) = (j, y) := by
      change ((dest i t).1, x * (dest i t).2) = (j, y)
      rw [ht]
      exact Prod.ext rfl (mul_inv_cancel_left x y)
    exact ⟨t, hF, fun p hp => hdisjoint (i, x) (hp.trans hF.symm)⟩
  · intro v h
    have he : (0 : Fin 2) = 1 := hdisjoint v h
    exact (by decide : (0 : Fin 2) ≠ 1) he

end FaberTwoOrbits

#print axioms FaberTwoOrbits.equivariantTwoFactors


namespace FaberTransport

/-- This is the conclusion of the unaligned LTS hypothesis, with the original
vertex indexing of its family. -/
def AdmitsSharp {V : Type*} (E : V → V → Prop) : Prop :=
  ∃ F : Fin 2 → Equiv.Perm V,
    (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
    ∃ P : V → Equiv.Perm V,
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm V) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

private def relabel {V X : Type*} (e : V ≃ X) : Equiv.Perm V →* Equiv.Perm X where
  toFun p := e.symm.trans (p.trans e)
  map_one' := by
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    change e (p (q (e.symm x))) = e (p (e.symm (e (q (e.symm x)))))
    rw [e.symm_apply_apply]

private theorem value {V X : Type*} (e : V ≃ X) (p : Equiv.Perm V) (x : X) :
    relabel e p x = e (p (e.symm x)) := rfl

/-- Transfer both factors and the indexed family to the registered vertex type. -/
theorem transport {V X : Type*} (e : V ≃ X) (E : X → X → Prop)
    (h : AdmitsSharp (fun v u : V => E (e v) (e u))) : AdmitsSharp E := by
  obtain ⟨F, edges, cover, P, mem, sharp, one, zeroLetter, oneLetter⟩ := h
  let F' := fun i => relabel e (F i)
  let P' := fun x => relabel e (P (e.symm x))
  have hrange (g : Equiv.Perm V) (hg : g ∈ Set.range P) :
      relabel e g ∈ Set.range P' := by
    obtain ⟨i, rfl⟩ := hg
    exact ⟨e i, by simp only [P', e.symm_apply_apply]⟩
  refine ⟨F', ?_, ?_, P', ?_, ?_, ?_, hrange _ zeroLetter, hrange _ oneLetter⟩
  · intro x i
    simpa only [F', value, e.apply_symm_apply] using edges (e.symm x) i
  · intro x y hxy
    obtain ⟨i, hi, hu⟩ := cover (e.symm x) (e.symm y) (by simpa only [e.apply_symm_apply] using hxy)
    refine ⟨i, ?_, ?_⟩
    · simpa only [F', value, e.apply_symm_apply] using congrArg e hi
    · intro j hj
      apply hu j
      apply e.injective
      simpa only [F', value, e.apply_symm_apply] using hj
  · intro x
    let M := (Subgroup.closure (Set.range F')).comap (relabel e)
    have hle : Subgroup.closure (Set.range F) ≤ M := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure (Set.mem_range_self i : F' i ∈ Set.range F')
    exact hle (mem (e.symm x))
  · intro x y
    obtain ⟨i, hi, hu⟩ := sharp (e.symm x) (e.symm y)
    refine ⟨e i, ?_, ?_⟩
    · simpa only [P', value, e.symm_apply_apply, e.apply_symm_apply] using congrArg e hi
    · intro j hj
      have he : P (e.symm j) (e.symm x) = e.symm y := by
        apply e.injective
        simpa only [P', value, e.apply_symm_apply] using hj
      simpa only [e.apply_symm_apply] using congrArg e (hu (e.symm j) he)
  · simpa only [map_one] using hrange _ one

/-- Strong connectivity becomes transitivity of the factor group. -/
theorem reachable_in_closure {V : Type*} (E : V → V → Prop) (F : Fin 2 → Equiv.Perm V)
    (cover : ∀ v w, E v w → ∃ i, F i v = w)
    {v w : V} (path : Relation.ReflTransGen E v w) :
    ∃ p ∈ Subgroup.closure (Set.range F), p v = w := by
  induction path with
  | refl => exact ⟨1, Subgroup.one_mem _, rfl⟩
  | tail hxy hstep ih =>
    obtain ⟨p, hp, hx⟩ := ih
    obtain ⟨i, hi⟩ := cover _ _ hstep
    exact ⟨F i * p, Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) hp,
      (congrArg (F i) hx).trans hi⟩

end FaberTransport

#print axioms FaberTransport.transport
#print axioms FaberTransport.reachable_in_closure


namespace FaberTwoOrbits

/-- Every connected loopless digraph of degree two on two copies of a regular
group, invariant under the simultaneous left action, has the full registered
sharp-family conclusion. Both factors are constructed from the graph. -/
theorem sharp_of_two_orbit_chart {K : Type*} [Group K] [Fintype K]
    (E : Bool × K → Bool × K → Prop)
    (invariant : ∀ (k : K) v w, E (diagonalLeft k v) (diagonalLeft k w) ↔ E v w)
    (hout : ∀ v, {u | E v u}.ncard = 2) (hin : ∀ v, {u | E u v}.ncard = 2)
    (loopless : ∀ v, ¬ E v v) (connected : ∀ v u, Relation.ReflTransGen E v u) :
    FaberTransport.AdmitsSharp E := by
  obtain ⟨F, comm, edges, cover, distinct⟩ := equivariantTwoFactors E invariant hout hin
  have hr : Set.range F = ({F 0, F 1} : Set _) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩
  have trans : ∀ v u, ∃ g ∈ Subgroup.closure ({F 0, F 1} : Set _), g v = u := by
    rw [← hr]
    intro v u
    exact FaberTransport.reachable_in_closure E F (fun a b hab => (cover a b hab).exists)
      (connected v u)
  have free (i : Fin 2) (v : Bool × K) : F i v ≠ v := by
    intro he
    have hv := edges v i
    rw [he] at hv
    exact loopless v hv
  obtain ⟨P, mem, bij, hone, hA, hB⟩ :=
    twoOrbitSharp (F 0) (F 1) (comm 0) (comm 1) trans (free 0) (free 1) distinct
  refine ⟨F, edges, cover, P, ?_, ?_, hone, hA, hB⟩
  · simpa only [hr] using mem
  · intro v u
    obtain ⟨i, hi⟩ := (bij v).surjective u
    exact ⟨i, hi, fun j hj => (bij v).injective (hj.trans hi.symm)⟩

end FaberTwoOrbits

#print axioms FaberTwoOrbits.sharp_of_two_orbit_chart


open scoped BigOperators

namespace FaberTwoOrbits

variable {K V : Type*} [Group K] [MulAction K V]

private theorem anchor_injective
    (hfree : ∀ (k : K) (v : V), k • v = v → k = 1) (v : V) :
    Function.Injective (fun k : K => k • v) := by
  intro k l h
  have hfix : (l⁻¹ * k) • v = v := by
    rw [mul_smul, h, inv_smul_smul]
  have he := hfree (l⁻¹ * k) v hfix
  calc
    k = l * (l⁻¹ * k) := (mul_inv_cancel_left l k).symm
    _ = l := by rw [he, mul_one]

/-- A transitive free action is the left regular action in the coordinates
given by the orbit of any anchor. -/
theorem regularOrbitCoordinates (anchor : V)
    (hfree : ∀ (k : K) (v : V), k • v = v → k = 1)
    (htrans : ∀ v : V, ∃ k : K, k • anchor = v) :
    ∃ c : K ≃ V, ∀ (k x : K), c (k * x) = k • c x := by
  refine ⟨Equiv.ofBijective (fun k : K => k • anchor) ⟨anchor_injective hfree anchor, htrans⟩,
    ?_⟩
  intro k x
  exact mul_smul k x anchor

/-- Two free orbits give two copies of the group, with the same left action
in both copies. -/
theorem orbitCoordinates (e : MulAction.orbitRel.Quotient K V ≃ Bool)
    (hfree : ∀ (k : K) (v : V), k • v = v → k = 1) :
    ∃ c : Bool × K ≃ V, ∀ (k : K) (v : Bool × K), c (diagonalLeft k v) = k • c v := by
  let q : V → MulAction.orbitRel.Quotient K V := Quotient.mk (MulAction.orbitRel K V)
  let anchor (i : Bool) : V := (e.symm i).out
  have han (i : Bool) : q (anchor i) = e.symm i := Quotient.out_eq (e.symm i)
  let f (z : Bool × K) : V := z.2 • anchor z.1
  have hq (z : Bool × K) : q (f z) = e.symm z.1 := by
    change q (z.2 • anchor z.1) = e.symm z.1
    have h : q (z.2 • anchor z.1) = q (anchor z.1) :=
      MulAction.orbitRel.Quotient.quotient_smul_eq
    exact h.trans (han z.1)
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have hij : i = j := e.symm.injective
      ((hq (i, k)).symm.trans ((congrArg q h).trans (hq (j, l))))
    subst j
    exact Prod.ext rfl (anchor_injective hfree (anchor i) h)
  have hsurj : Function.Surjective f := by
    intro v
    let i := e (q v)
    have h : q v = q (anchor i) := by
      rw [han]
      exact (e.symm_apply_apply (q v)).symm
    have hrel : v ∈ MulAction.orbit K (anchor i) :=
      Quotient.exact (s := MulAction.orbitRel K V) (a := v) (b := anchor i) h
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hrel
    exact ⟨(i, k), hk⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  rintro k ⟨i, x⟩
  exact mul_smul k x (anchor i)

private theorem pullbackOutDegree {X Y : Type*} (c : X ≃ Y) (E : Y → Y → Prop)
    (d : ℕ) (h : ∀ v, {u | E v u}.ncard = d) (v : X) :
    {u | E (c v) (c u)}.ncard = d := by
  let e : {u : X // E (c v) (c u)} ≃ {u : Y // E (c v) u} :=
    c.subtypeEquiv (fun _ => Iff.rfl)
  exact (Set.ncard_congr' (S := {u | E (c v) (c u)}) (T := {u | E (c v) u}) e).trans (h (c v))

private theorem pullbackReachability {X Y : Type*} (c : X ≃ Y) (E : Y → Y → Prop)
    (h : ∀ v w, Relation.ReflTransGen E v w) (v w : X) :
    Relation.ReflTransGen (fun x y => E (c x) (c y)) v w := by
  have hlift (x y : Y) (he : E x y) : E (c (c.symm x)) (c (c.symm y)) := by
    simpa only [Equiv.apply_symm_apply] using he
  have he := Relation.ReflTransGen.lift (p := fun x y => E (c x) (c y)) c.symm
    hlift (c v) (c w) (h (c v) (c w))
  change Relation.ReflTransGen (fun x y => E (c x) (c y)) (c.symm (c v)) (c.symm (c w)) at he
  simpa only [Equiv.symm_apply_apply] using he

/-- The chart carries edge invariance and the graph hypotheses to regular
group coordinates. -/
theorem regularChartEdgeHypotheses (c : K ≃ V)
    (hc : ∀ (k x : K), c (k * x) = k • c x) (E : V → V → Prop)
    (hE : ∀ (k : K) v w, E (k • v) (k • w) ↔ E v w)
    (hout : ∀ v, {u | E v u}.ncard = 2)
    (hconn : ∀ v w, Relation.ReflTransGen E v w) :
    let E' (v w : K) := E (c v) (c w)
    (∀ k v w, E' (k * v) (k * w) ↔ E' v w) ∧
      {u | E' 1 u}.ncard = 2 ∧ ∀ v w, Relation.ReflTransGen E' v w := by
  dsimp only
  refine ⟨?_, pullbackOutDegree c E 2 hout 1, pullbackReachability c E hconn⟩
  intro k v w
  simpa only [hc] using hE k (c v) (c w)

/-- Transport the loopless, regular and strongly connected graph to its two
orbit coordinates. -/
theorem orbitChartEdgeHypotheses (c : Bool × K ≃ V)
    (hc : ∀ (k : K) (v : Bool × K), c (diagonalLeft k v) = k • c v)
    (E : V → V → Prop) (hE : ∀ (k : K) v w, E (k • v) (k • w) ↔ E v w)
    (hout : ∀ v, {u | E v u}.ncard = 2) (hin : ∀ v, {u | E u v}.ncard = 2)
    (hloop : ∀ v, ¬ E v v) (hconn : ∀ v w, Relation.ReflTransGen E v w) :
    let E' (v w : Bool × K) := E (c v) (c w)
    (∀ k v w, E' (diagonalLeft k v) (diagonalLeft k w) ↔ E' v w) ∧
      (∀ v, {u | E' v u}.ncard = 2) ∧ (∀ v, {u | E' u v}.ncard = 2) ∧
      (∀ v, ¬ E' v v) ∧ (∀ v w, Relation.ReflTransGen E' v w) := by
  dsimp only
  refine ⟨?_, pullbackOutDegree c E 2 hout, pullbackOutDegree c (fun a b => E b a) 2 hin,
    (fun v => hloop (c v)), pullbackReachability c E hconn⟩
  intro k v w
  simpa only [hc] using hE k (c v) (c w)

-- Degree count adapted from the directed factorization proof by @lennyRug.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5cf3f43c6edd1300ce6fa6d34114a584608bcfed/proofs/arxiv-2509.13432.R2.H1.lean#L17-L150 (via LTS Wiki)
/-- Constant outdegree on a finite vertex-transitive graph determines its
indegree, by counting the same directed edges twice. -/
theorem indegree_of_vertexTransitive {X : Type*} [Fintype X] (E : X → X → Prop)
    (hvt : ∀ x y, ∃ p : Equiv.Perm X, p x = y ∧
      ∀ v w, E (p v) (p w) ↔ E v w)
    (d : ℕ) (hout : ∀ v, {u | E v u}.ncard = d) :
    ∀ v, {u | E u v}.ncard = d := by
  classical
  have hNcard (v : X) : ((Finset.univ : Finset X).bipartiteAbove E v).card = d := by
    rw [← hout v, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Finset.mem_bipartiteAbove]
  have hIconst (x y : X) : ((Finset.univ : Finset X).bipartiteBelow E x).card =
      ((Finset.univ : Finset X).bipartiteBelow E y).card := by
    obtain ⟨p, hp, hauto⟩ := hvt x y
    refine Finset.card_bij (fun u _ => p u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hu ⊢
      have h := (hauto u x).mpr hu
      rwa [hp] at h
    · intro a _ b _ hab
      exact p.injective hab
    · intro w hw
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨p.symm w, ?_, by simp⟩
      exact (hauto (p.symm w) x).mp (by rwa [Equiv.apply_symm_apply, hp])
  intro v
  letI : Nonempty X := ⟨v⟩
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset X)) E
  rw [Finset.sum_congr rfl (fun v _ => hNcard v),
    Finset.sum_congr rfl (fun w _ => hIconst w v)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hIcard : ((Finset.univ : Finset X).bipartiteBelow E v).card = d :=
    (Nat.eq_of_mul_eq_mul_left Fintype.card_pos hsum).symm
  rw [← hIcard, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [Finset.mem_bipartiteBelow]

end FaberTwoOrbits

#print axioms FaberTwoOrbits.orbitCoordinates
#print axioms FaberTwoOrbits.regularOrbitCoordinates
#print axioms FaberTwoOrbits.indegree_of_vertexTransitive


namespace FaberTransport

/-- In regular coordinates the two neighbours of the identity determine both
factors. Strong connectivity ensures all right translations are words. -/
theorem sharp_of_regular_chart {K : Type*} [Group K] [Fintype K] (E : K → K → Prop)
    (invariant : ∀ k x y, E (k * x) (k * y) ↔ E x y)
    (degree : {y | E 1 y}.ncard = 2)
    (connected : ∀ x y, Relation.ReflTransGen E x y) : AdmitsSharp E := by
  classical
  let e : Fin 2 ≃ {y : K // E 1 y} :=
    (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard {y : K | E 1 y}).trans degree)).symm
  let F (i : Fin 2) : Equiv.Perm K := Equiv.mulRight (e i).val
  have edges (v : K) (i : Fin 2) : E v (F i v) := by
    change E v (v * (e i).val)
    simpa only [mul_one] using (invariant v 1 (e i).val).mpr (e i).property
  have cover (x y : K) (h : E x y) : ∃! i, F i x = y := by
    have h₀ : E 1 (x⁻¹ * y) := by simpa only [inv_mul_cancel] using (invariant x⁻¹ x y).mpr h
    obtain ⟨i, hi⟩ := e.surjective ⟨x⁻¹ * y, h₀⟩
    have hc : F i x = y := by
      change x * (e i).val = y
      rw [hi]
      exact mul_inv_cancel_left x y
    refine ⟨i, hc, ?_⟩
    intro j hj
    exact e.injective (Subtype.ext (mul_left_cancel (hj.trans hc.symm)))
  let R (k : K) : Equiv.Perm K := Equiv.mulRight k
  have mem (k : K) : R k ∈ Subgroup.closure (Set.range F) := by
    obtain ⟨g, hg, hk⟩ := reachable_in_closure E F (fun a b hab => (cover a b hab).exists)
      (connected 1 k)
    have sub : Subgroup.closure (Set.range F) ≤ Subgroup.centralizer (Set.range (Equiv.mulLeft : K → Equiv.Perm K)) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact Equiv.ext fun y => (mul_assoc x y (e i).val).symm
    have hgR : R k = g := by
      apply Equiv.ext
      intro x
      have h := (Subgroup.mem_centralizer_iff.mp (sub hg)) (Equiv.mulLeft x) (Set.mem_range_self x)
      have hx := congrArg (fun p : Equiv.Perm K => p 1) h
      change x * g 1 = g (x * 1) at hx
      change x * k = g x
      simpa only [hk, mul_one] using hx
    exact hgR.symm ▸ hg
  refine ⟨F, edges, cover, R, mem, ?_, ?_, ⟨(e 0).val, rfl⟩, ⟨(e 1).val, rfl⟩⟩
  · intro x y
    exact ⟨x⁻¹ * y, mul_inv_cancel_left x y, fun j hj => by
      change x * j = y at hj
      rw [← hj, inv_mul_cancel_left]⟩
  · exact ⟨1, Equiv.ext fun x => mul_one x⟩

end FaberTransport

#print axioms FaberTransport.sharp_of_regular_chart


namespace FaberTwoOrbits

variable {K V : Type*} [Group K] [Fintype K] [MulAction K V]

/-- Faber's conclusion for any regular subgroup of automorphisms. -/
theorem sharp_of_regular_action [Nonempty V] (E : V → V → Prop)
    (invariant : ∀ (k : K) v w, E (k • v) (k • w) ↔ E v w)
    (free : ∀ (k : K) (v : V), k • v = v → k = 1)
    (trans : ∀ v w : V, ∃ k : K, k • v = w)
    (out : ∀ v, {w | E v w}.ncard = 2) (reach : ∀ v w, Relation.ReflTransGen E v w) :
    FaberTransport.AdmitsSharp E := by
  let o : V := Classical.choice ‹Nonempty V›
  obtain ⟨c, hc⟩ := regularOrbitCoordinates o free (trans o)
  obtain ⟨invE, degE, reachE⟩ := regularChartEdgeHypotheses c hc E invariant out reach
  exact FaberTransport.transport c E
    (FaberTransport.sharp_of_regular_chart _ invE degE reachE)

/-- Faber's conclusion for any semiregular subgroup of automorphisms with
exactly two orbits. It constructs the permutation factors as well as the
vertex-indexed sharp family. -/
theorem sharp_of_two_free_orbits [Fintype V] (E : V → V → Prop)
    (invariant : ∀ (k : K) v w, E (k • v) (k • w) ↔ E v w)
    (free : ∀ (k : K) (v : V), k • v = v → k = 1)
    (orbits : MulAction.orbitRel.Quotient K V ≃ Bool)
    (trans : ∀ v w, ∃ p : Equiv.Perm V, p v = w ∧ ∀ x y, E (p x) (p y) ↔ E x y)
    (out : ∀ v, {w | E v w}.ncard = 2) (loopless : ∀ v, ¬ E v v)
    (reach : ∀ v w, Relation.ReflTransGen E v w) : FaberTransport.AdmitsSharp E := by
  obtain ⟨c, hc⟩ := orbitCoordinates orbits free
  have ind := indegree_of_vertexTransitive E trans 2 out
  obtain ⟨invE, outE, inE, loopsE, reachE⟩ :=
    orbitChartEdgeHypotheses c hc E invariant out ind loopless reach
  exact FaberTransport.transport c E (sharp_of_two_orbit_chart _ invE outE inE loopsE reachE)

end FaberTwoOrbits

#print axioms FaberTwoOrbits.sharp_of_regular_action
#print axioms FaberTwoOrbits.sharp_of_two_free_orbits
