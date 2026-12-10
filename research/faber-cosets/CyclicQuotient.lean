import Mathlib

namespace FaberCyclicQuotient

/-- A commutative subgroup which acts transitively in a faithful action
has trivial point stabilizers and a unique move between each pair. -/
theorem regular_of_commutative_transitive {G V : Type*} [Group G] [MulAction G V]
    (K : Subgroup G) [IsMulCommutative (↥K)]
    (faithful : ∀ g : G, (∀ x : V, g • x = x) → g = 1)
    (transitive : ∀ x y : V, ∃ k : K, k • x = y) :
    (∀ g ∈ K, ∀ x : V, g • x = x → g = 1) ∧
      ∀ x y : V, ∃! k : K, k • x = y := by
  have fixes (g : K) (x : V) (h : g • x = x) : (g : G) = 1 := by
    apply faithful (g : G)
    intro y
    obtain ⟨k, hk⟩ := transitive x y
    change (k : G) • x = y at hk
    change (g : G) • x = x at h
    have hgk : (g : G) * (k : G) = (k : G) * (g : G) :=
      congrArg (fun a : K => (a : G)) (mul_comm' g k)
    calc
      (g : G) • y = (g : G) • ((k : G) • x) := congrArg (fun a : V => (g : G) • a) hk.symm
      _ = ((g : G) * (k : G)) • x := (mul_smul _ _ _).symm
      _ = ((k : G) * (g : G)) • x := congrArg (fun a : G => a • x) hgk
      _ = (k : G) • ((g : G) • x) := mul_smul _ _ _
      _ = y := by rw [h, hk]
  refine ⟨fun g hg x hx => fixes ⟨g, hg⟩ x hx, ?_⟩
  intro x y
  obtain ⟨a, ha⟩ := transitive x y
  refine ⟨a, ha, ?_⟩
  intro k hk
  have fixed : (a⁻¹ * k) • x = x := by rw [mul_smul, hk, ← ha, inv_smul_smul]
  have hid : a⁻¹ * k = 1 := Subtype.ext (fixes (a⁻¹ * k) x fixed)
  calc
    k = a * (a⁻¹ * k) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = a := by rw [hid, mul_one]

/-- A lift of a cyclic motion on an involution quotient, together with the
fiber involution, generates a regular subgroup upstairs. The lift and the
involution need only commute with one another. -/
theorem regular_of_cyclic_projection {G V Q : Type*} [Group G] [MulAction G V]
    (p : V → Q) (t τ : G) (commute : Commute t τ)
    (pair : ∀ x y : V, p x = p y → x = y ∨ τ • x = y)
    (move : ∀ x y : V, ∃ n : ℕ, p ((t ^ n) • x) = p y)
    (faithful : ∀ g : G, (∀ x : V, g • x = x) → g = 1) :
    ∃ K : Subgroup G, t ∈ K ∧ τ ∈ K ∧
      (∀ g ∈ K, ∀ x : V, g • x = x → g = 1) ∧ ∀ x y : V, ∃! k : K, k • x = y := by
  let generators : Set G := {t, τ}
  let K := Subgroup.closure generators
  have ht : t ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hτ : τ ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hcomm : generators.Pairwise Commute := by
    intro a ha b hb _
    have ha' : a = t ∨ a = τ := by simpa only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] using ha
    have hb' : b = t ∨ b = τ := by simpa only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Commute.refl _
    · exact commute
    · exact commute.symm
    · exact Commute.refl _
  letI : IsMulCommutative (↥K) := Subgroup.isMulCommutative_closure hcomm
  have transitive (x y : V) : ∃ k : K, k • x = y := by
    obtain ⟨n, hn⟩ := move x y
    have hp : t ^ n ∈ K := K.pow_mem ht n
    rcases pair ((t ^ n) • x) y hn with h | h
    · exact ⟨⟨t ^ n, hp⟩, h⟩
    · refine ⟨⟨τ * t ^ n, K.mul_mem hτ hp⟩, ?_⟩
      change (τ * t ^ n) • x = y
      simpa only [mul_smul] using h
  exact ⟨K, ht, hτ, regular_of_commutative_transitive K faithful transitive⟩

end FaberCyclicQuotient

#print axioms FaberCyclicQuotient.regular_of_cyclic_projection