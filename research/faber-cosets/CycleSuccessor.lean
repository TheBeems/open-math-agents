import Mathlib

namespace FaberRotation

variable {G X : Type*} [Group G] [MulAction G X]

/-- In a strongly connected relation with unique successor, any vertex can be
sent to any other by a nonnegative power of a single group element. -/
theorem transitive_rotation [Nonempty X] (E : X → X → Prop)
    (out : ∀ x, ∃! y, E x y)
    (edgeAction : ∀ (g : G) {x y}, E x y → E (g • x) (g • y))
    (connected : ∀ x y, Relation.ReflTransGen E x y)
    (trans : ∀ x y : X, ∃ g : G, g • x = y) :
    ∃ t : G, ∀ x y : X, ∃ k : ℕ, (t ^ k) • x = y := by
  classical
  choose next edge unique using out
  let o : X := Classical.choice ‹Nonempty X›
  obtain ⟨t, ho⟩ := trans o (next o)
  have commute (x : X) : t • next x = next (t • x) :=
    unique (t • x) _ (edgeAction t (edge x))
  have oneStep (x : X) : t • x = next x := by
    induction connected o x with
    | refl => exact ho
    | tail _ hstep ih =>
      have he := unique _ _ hstep
      rw [he, commute, ih]
  refine ⟨t, ?_⟩
  intro x y
  induction connected x y with
  | refl => exact ⟨0, by rw [pow_zero, one_smul]⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [pow_succ', mul_smul, hn, oneStep]
    exact (unique _ _ hstep).symm

end FaberRotation

#print axioms FaberRotation.transitive_rotation
