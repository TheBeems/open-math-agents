import Mathlib

namespace FaberDoubleCover

variable {G H V Q : Type*} [Group G] [Group H] [MulAction G V] [MulAction H Q]

/-- Every point stabilizer in the subgroup is trivial. -/
def ActsFreelyOn (V : Type*) {G : Type*} [Group G] [MulAction G V] (K : Subgroup G) : Prop :=
  ∀ g ∈ K, ∀ x : V, g • x = x → g = 1

/-- An automorphism over the identity on the base fixes every vertex
reachable from a fixed vertex, provided that outgoing lifts are unique. -/
theorem fixes_of_reachable (E : V → V → Prop) (p : V → Q)
    (localUnique : ∀ {x y z : V}, E x y → E x z → p y = p z → y = z)
    (g : G) (hgE : ∀ {x y : V}, E x y → E (g • x) (g • y))
    (hgp : ∀ y : V, p (g • y) = p y) {x y : V}
    (hfix : g • x = x) (hpath : Relation.ReflTransGen E x y) : g • y = y := by
  induction hpath with
  | refl => exact hfix
  | tail _ hedge hfixed =>
    have lifted := hgE hedge
    rw [hfixed] at lifted
    exact localUnique lifted hedge (hgp _)

/-- The kernel of the action on the base of a strongly connected cover
acts freely on the vertices of the cover. -/
theorem kernel_actsFreely (E : V → V → Prop) (p : V → Q) (ρ : G →* H)
    (equivariance : ∀ g x, p (g • x) = ρ g • p x)
    (edgeAction : ∀ (g : G) {x y : V}, E x y → E (g • x) (g • y))
    (localUnique : ∀ {x y z : V}, E x y → E x z → p y = p z → y = z)
    (connected : ∀ x y, Relation.ReflTransGen E x y)
    (faithful : ∀ g : G, (∀ x : V, g • x = x) → g = 1) :
    ActsFreelyOn V ρ.ker := by
  intro g hker x hfix
  change ρ g = 1 at hker
  have hp (y : V) : p (g • y) = p y := by
    rw [equivariance, hker, one_smul]
  apply faithful g
  intro y
  exact fixes_of_reachable E p localUnique g (edgeAction g) hp hfix (connected x y)

/-- The inverse image of a freely acting subgroup of the base acts freely
when the kernel acts freely on the cover. -/
theorem comap_actsFreely (p : V → Q) (ρ : G →* H)
    (equivariance : ∀ g x, p (g • x) = ρ g • p x)
    (K : Subgroup H) (hK : ActsFreelyOn Q K) (hker : ActsFreelyOn V ρ.ker) :
    ActsFreelyOn V (K.comap ρ) := by
  intro g hg x hfix
  have hbase : ρ g • p x = p x := (equivariance g x).symm.trans (congrArg p hfix)
  exact hker g (hK (ρ g) hg (p x) hbase) x hfix

private theorem orbits_comap_iff (p : V → Q) (ρ : G →* H) (K : Subgroup H)
    (equivariance : ∀ g x, p (g • x) = ρ g • p x)
    (surj : Function.Surjective ρ)
    (fiber : ∀ {x y : V}, p x = p y → ∃ k ∈ ρ.ker, k • x = y) (x y : V) :
    MulAction.orbitRel (K.comap ρ) V x y ↔ MulAction.orbitRel K Q (p x) (p y) := by
  change (∃ g : K.comap ρ, g • y = x) ↔ ∃ k : K, k • p y = p x
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨ρ (g : G), g.property⟩,
      (equivariance (g : G) y).symm.trans (congrArg p hg)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨g, hg⟩ := surj (k : H)
    have hxy : p (g • y) = p x := by rw [equivariance, hg]; exact hk
    obtain ⟨b, hb, hby⟩ := fiber hxy
    have hB : ρ b = 1 := hb
    have hmem : ρ (b * g) ∈ K := by rw [map_mul, hB, one_mul, hg]; exact k.property
    exact ⟨⟨b * g, hmem⟩, by change (b * g) • y = x; rw [mul_smul]; exact hby⟩

/-- If the kernel is transitive on each fiber, pulling back a subgroup
preserves the entire orbit quotient. -/
noncomputable def comapOrbitEquiv (p : V → Q) (ρ : G →* H) (K : Subgroup H)
    (equivariance : ∀ g x, p (g • x) = ρ g • p x)
    (surj : Function.Surjective ρ) (pSurj : Function.Surjective p)
    (fiber : ∀ {x y : V}, p x = p y → ∃ k ∈ ρ.ker, k • x = y) :
    MulAction.orbitRel.Quotient (K.comap ρ) V ≃ MulAction.orbitRel.Quotient K Q := by
  let R := MulAction.orbitRel (K.comap ρ) V
  let T := MulAction.orbitRel K Q
  have same (x y : V) : R.r x y ↔ T.r (p x) (p y) :=
    orbits_comap_iff p ρ K equivariance surj fiber x y
  let f : Quotient R → Quotient T :=
    Quotient.map p (fun {x y} h => (same x y).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    change Quotient.mk T (p x) = Quotient.mk T (p y) at h
    exact Quotient.sound ((same x y).mpr (Quotient.exact h))
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    obtain ⟨x, rfl⟩ := pSurj y
    exact ⟨Quotient.mk R x, rfl⟩

/-- If the projection has involution pairs as fibers, the involution makes
the kernel transitive on them as soon as its image on the base is trivial. -/
theorem kernel_transitive_of_pairs (p : V → Q) (ρ : G →* H) (τ : G)
    (image : ρ τ = 1)
    (pair : ∀ x y, p x = p y → x = y ∨ τ • x = y)
    {x y : V} (h : p x = p y) : ∃ k ∈ ρ.ker, k • x = y := by
  rcases pair x y h with rfl | hτ
  · exact ⟨1, ρ.ker.one_mem, one_smul G _⟩
  · exact ⟨τ, image, hτ⟩

/-- The orbits of an involution are the vertices themselves and their
partners. Fixed points are allowed in this setoid. -/
def pairSetoid (τ : G) (square : τ * τ = 1) : Setoid V where
  r x y := x = y ∨ τ • x = y
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := by
        intro x y h
        rcases h with h | h
        · exact Or.inl h.symm
        · right
          rw [← h, ← mul_smul, square, one_smul]
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · left
            rw [← hyz, ← hxy, ← mul_smul, square, one_smul] }

/-- Centrality descends the action to the quotient by involution pairs. -/
def pairAction (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ) :
    MulAction G (Quotient (pairSetoid (V := V) τ square)) where
  smul g :=
    Quotient.map (fun x : V => g • x) (by
      intro x y h
      change x = y ∨ τ • x = y at h
      change g • x = g • y ∨ τ • (g • x) = g • y
      rcases h with rfl | h
      · exact Or.inl rfl
      · right
        rw [← h, ← mul_smul, ← mul_smul, (central g).eq])
  one_smul q := by
    refine Quotient.inductionOn q ?_
    intro x
    exact congrArg (Quotient.mk _) (one_smul G x)
  mul_smul g h q := by
    refine Quotient.inductionOn q ?_
    intro x
    exact congrArg (Quotient.mk _) (mul_smul g h x)

/-- Membership in a fiber gives exactly the two translations by the identity
and the involution. -/
theorem pair_projection_eq_iff (τ : G) (square : τ * τ = 1) (x y : V) :
    Quotient.mk (pairSetoid τ square) x = Quotient.mk (pairSetoid τ square) y ↔
      x = y ∨ τ • x = y := ⟨Quotient.exact, Quotient.sound⟩

end FaberDoubleCover

#print axioms FaberDoubleCover.kernel_actsFreely
#print axioms FaberDoubleCover.comapOrbitEquiv
#print axioms FaberDoubleCover.pair_projection_eq_iff