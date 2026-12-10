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
      _ = ∑ y, w x (b*y) := ((Equiv.mulLeft b).sum_comp (w x)).symm
      _ = _ := Finset.sum_congr rfl fun y _ => by simpa only [mul_one] using invariant x b 1 y hb
  have col (y : K) : ∑ x, w x y = c := by
    obtain ⟨a,ha⟩ := hright y
    calc
      _ = ∑ x, w (a*x) y := ((Equiv.mulLeft a).sum_comp (fun x => w x y)).symm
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
