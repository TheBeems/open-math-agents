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
abbrev pairAction (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ) :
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
      x = y ∨ τ • x = y :=
  ⟨Quotient.exact (s := pairSetoid τ square), Quotient.sound (s := pairSetoid τ square)⟩

abbrev PairQuotient (V : Type*) {G : Type*} [Group G] [MulAction G V]
    (τ : G) (square : τ * τ = 1) :=
  Quotient (pairSetoid (V := V) τ square)

/-- The action represented as permutations of the involution fibers. -/
def pairPerm (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ) :
    G →* Equiv.Perm (PairQuotient V τ square) :=
  letI := pairAction (V := V) τ square central
  MulAction.toPermHom G _

/-- The faithful induced permutation group on the involution fibers. -/
def pairMap (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ) :
    G →* (pairPerm (V := V) τ square central).range :=
  (pairPerm (V := V) τ square central).rangeRestrict

theorem pairMap_equivariant (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ)
    (g : G) (x : V) :
    Quotient.mk (pairSetoid τ square) (g • x) =
      pairMap (V := V) τ square central g • Quotient.mk (pairSetoid τ square) x := rfl

theorem pairMap_involution (τ : G) (square : τ * τ = 1) (central : ∀ g : G, Commute g τ) :
    pairMap (V := V) τ square central τ = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  change Quotient.mk (pairSetoid τ square) (τ • x) = Quotient.mk (pairSetoid τ square) x
  exact ((pair_projection_eq_iff τ square x (τ • x)).2 (Or.inr rfl)).symm

/-- Local injectivity makes the inverse image of a freely acting subgroup of
the induced group freely acting, with the same orbit quotient. -/
theorem free_pair_pullback (E : V → V → Prop) (τ : G) (square : τ * τ = 1)
    (central : ∀ g : G, Commute g τ)
    (edgeAction : ∀ (g : G) {x y : V}, E x y → E (g • x) (g • y))
    (localUnique : ∀ {x y z : V}, E x y → E x z →
      Quotient.mk (pairSetoid τ square) y = Quotient.mk (pairSetoid τ square) z → y = z)
    (connected : ∀ x y, Relation.ReflTransGen E x y)
    (faithful : ∀ g : G, (∀ x : V, g • x = x) → g = 1)
    (K : Subgroup (pairPerm (V := V) τ square central).range)
    (hK : ActsFreelyOn (PairQuotient V τ square) K) :
    ActsFreelyOn V (K.comap (pairMap τ square central)) ∧
      Nonempty (MulAction.orbitRel.Quotient (K.comap (pairMap τ square central)) V ≃
        MulAction.orbitRel.Quotient K (PairQuotient V τ square)) := by
  let p : V → PairQuotient V τ square := Quotient.mk (pairSetoid τ square)
  let ρ := pairMap (V := V) τ square central
  have equi (g : G) (x : V) : p (g • x) = ρ g • p x := pairMap_equivariant τ square central g x
  have psurj : Function.Surjective p := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact ⟨x, rfl⟩
  have fiber {x y : V} (h : p x = p y) : ∃ k ∈ ρ.ker, k • x = y :=
    kernel_transitive_of_pairs p ρ τ (pairMap_involution τ square central)
      (fun a b => (pair_projection_eq_iff τ square a b).1) h
  have hfree := kernel_actsFreely E p ρ equi edgeAction localUnique connected faithful
  exact ⟨comap_actsFreely p ρ equi K hK hfree,
    ⟨comapOrbitEquiv p ρ K equi (MonoidHom.rangeRestrict_surjective _) psurj fiber⟩⟩

/-- A projected edge is witnessed by an edge upstairs. -/
def projectedEdge (p : V → Q) (E : V → V → Prop) (a b : Q) : Prop :=
  ∃ x y, p x = a ∧ p y = b ∧ E x y

/-- For an involution-invariant cover, each projected edge lifts at each
of its two possible source vertices. Local injectivity gives uniqueness. -/
theorem existsUnique_lift_of_pairs (p : V → Q) (E : V → V → Prop) (τ : G)
    (τp : ∀ x, p (τ • x) = p x)
    (τE : ∀ {x y}, E x y → E (τ • x) (τ • y))
    (pairs : ∀ x y, p x = p y → x = y ∨ τ • x = y)
    (localUnique : ∀ {x y z}, E x y → E x z → p y = p z → y = z)
    (x : V) (b : Q) (h : projectedEdge p E (p x) b) :
    ∃! w, E x w ∧ p w = b := by
  obtain ⟨v, w, hv, hw, hvw⟩ := h
  have lift : ∃ y, E x y ∧ p y = b := by
    rcases pairs v x hv with h | h
    · exact ⟨w, h ▸ hvw, hw⟩
    · exact ⟨τ • w, h ▸ τE hvw, (τp w).trans hw⟩
  obtain ⟨y, hy, hpy⟩ := lift
  exact ⟨y, ⟨hy, hpy⟩, fun z hz => localUnique hz.1 hy (hz.2.trans hpy.symm)⟩

/-- Each fiber of a fixed-point-free involution has one representative
and one other point, with the representative chosen from its quotient class. -/
noncomputable def pairFiberEquiv (τ : G) (square : τ * τ = 1)
    (fixed : ∀ x : V, τ • x ≠ x) : Bool × PairQuotient V τ square ≃ V := by
  let f : Bool × PairQuotient V τ square → V :=
    fun p => if p.1 then τ • p.2.out else p.2.out
  let project : V → PairQuotient V τ square := Quotient.mk (pairSetoid τ square)
  have project_f (b : Bool) (q : PairQuotient V τ square) : project (f (b, q)) = q := by
    cases b with
    | false => exact Quotient.out_eq q
    | true =>
      change project (τ • q.out) = q
      exact ((pair_projection_eq_iff τ square q.out (τ • q.out)).2 (Or.inr rfl)).symm.trans
        (Quotient.out_eq q)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨b, q⟩ ⟨b', q'⟩ h
    have hq : q = q' :=
      (project_f b q).symm.trans ((congrArg project h).trans (project_f b' q'))
    subst q'
    have hb : b = b' := by
      cases b <;> cases b'
      · rfl
      · exact ((fixed q.out) h.symm).elim
      · exact ((fixed q.out) h).elim
      · rfl
    cases hb
    rfl
  · intro x
    let q := project x
    have hx : project q.out = project x := Quotient.out_eq q
    rcases (pair_projection_eq_iff τ square q.out x).1 hx with h | h
    · exact ⟨(false, q), h⟩
    · exact ⟨(true, q), h⟩

/-- The involution quotient has half as many vertices. -/
theorem card_eq_double_pairQuotient (τ : G) (square : τ * τ = 1)
    (fixed : ∀ x : V, τ • x ≠ x) : Nat.card V = 2 * Nat.card (PairQuotient V τ square) := by
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← Nat.card_congr (pairFiberEquiv τ square fixed), Nat.card_prod, two]

end FaberDoubleCover


namespace FaberPairGraph

/-- The bound on outgoing degree in a form preserved by projection, including
loops and one-vertex quotients. -/
def Binary {V : Type*} (E : V → V → Prop) : Prop :=
  ∀ x a b c, E x a → E x b → E x c → a = b ∨ a = c ∨ b = c

variable {G V Q : Type*} [Group G] [MulAction G V]

private theorem projected_reachable (p : V → Q) (E : V → V → Prop) {x y : V}
    (h : Relation.ReflTransGen E x y) :
    Relation.ReflTransGen (FaberDoubleCover.projectedEdge p E) (p x) (p y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨_, _, rfl, rfl, step⟩

/-- Projecting by a central pair action preserves the hypotheses for induction.
Every projected outgoing edge can be lifted from either representative. -/
theorem project_binary (p : V → Q) (E : V → V → Prop) (s : G)
    (surj : Function.Surjective p) (ps : ∀ x, p (s • x) = p x)
    (pairs : ∀ x y, p x = p y → x = y ∨ s • x = y)
    (pres : ∀ {x y}, E x y → E (s • x) (s • y))
    (out : ∀ x, ∃ y, E x y) (binary : Binary E)
    (connected : ∀ x y, Relation.ReflTransGen E x y) :
    (∀ x, ∃ y, FaberDoubleCover.projectedEdge p E x y) ∧
    Binary (FaberDoubleCover.projectedEdge p E) ∧
    (∀ a b, Relation.ReflTransGen (FaberDoubleCover.projectedEdge p E) a b) := by
  let D := FaberDoubleCover.projectedEdge p E
  have lift (x : V) {b : Q} (hb : D (p x) b) : ∃ y, E x y ∧ p y = b := by
    obtain ⟨u, v, hu, hv, he⟩ := hb
    rcases pairs u x hu with hx | hx
    · exact ⟨v, hx ▸ he, hv⟩
    · exact ⟨s • v, hx ▸ pres he, (ps v).trans hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, he⟩ := out x
    exact ⟨p y, x, y, rfl, rfl, he⟩
  · intro a b c d hb hc hd
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨u, hu, rfl⟩ := lift x hb
    obtain ⟨v, hv, rfl⟩ := lift x hc
    obtain ⟨w, hw, rfl⟩ := lift x hd
    rcases binary x u v w hu hv hw with h | h | h
    · exact Or.inl (congrArg p h)
    · exact Or.inr (Or.inl (congrArg p h))
    · exact Or.inr (Or.inr (congrArg p h))
  · intro a b
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    exact projected_reachable p E (connected x y)

/-- A collision at one vertex forces a unique successor at every projected
vertex. This needs transitivity on vertices and at most two successors. -/
theorem unique_after_collision [MulAction G Q] (p : V → Q) (E : V → V → Prop)
    (s : G) (ps : ∀ x, p (s • x) = p x)
    (pairs : ∀ x y, p x = p y → x = y ∨ s • x = y)
    (surj : Function.Surjective p) (equivariance : ∀ (g : G) x, p (g • x) = g • p x)
    (pres : ∀ (g : G) {x y}, E x y → E (g • x) (g • y))
    (trans : ∀ x y : V, ∃ g : G, g • x = y)
    (binary : Binary E) {x a b : V} (ha : E x a) (hb : E x b) (hne : a ≠ b)
    (same : p a = p b) : ∀ v, ∃! w, FaberDoubleCover.projectedEdge p E v w := by
  intro v
  obtain ⟨u, rfl⟩ := surj v
  obtain ⟨g, hg⟩ := trans x u
  have hga : E u (g • a) := hg ▸ pres g ha
  have hgb : E u (g • b) := hg ▸ pres g hb
  have distinct : g • a ≠ g • b := fun he => hne ((MulAction.injective g) he)
  have equal : p (g • a) = p (g • b) := by rw [equivariance, equivariance, same]
  refine ⟨p (g • a), ⟨u, g • a, rfl, rfl, hga⟩, ?_⟩
  rintro w ⟨u', y, hu, hy, he⟩
  have lift : ∃ z, E u z ∧ p z = w := by
    rcases pairs u' u hu with h | h
    · exact ⟨y, h ▸ he, hy⟩
    · exact ⟨s • y, h ▸ pres s he, (ps y).trans hy⟩
  obtain ⟨z, hz, rfl⟩ := lift
  rcases binary u (g • a) (g • b) z hga hgb hz with h | h | h
  · exact (distinct h).elim
  · exact congrArg p h.symm
  · exact (congrArg p h.symm).trans equal.symm

end FaberPairGraph

#print axioms FaberPairGraph.project_binary
#print axioms FaberPairGraph.unique_after_collision
