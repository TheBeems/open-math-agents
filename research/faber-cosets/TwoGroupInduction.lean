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


namespace FaberCentralInvolution

/-- A nontrivial finite 2-group in a faithful transitive permutation action
has a central involution acting without fixed points. -/
theorem exists_central_involution {G V : Type*} [Group G] [MulAction G V]
    [Finite G] [Nontrivial G] (hG : IsPGroup 2 G)
    (transitive : ∀ x y : V, ∃ g : G, g • x = y)
    (faithful : ∀ g : G, (∀ x : V, g • x = x) → g = 1) :
    ∃ τ : G, τ * τ = 1 ∧ (∀ g : G, Commute g τ) ∧ (∀ x : V, τ • x ≠ x) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hc : IsPGroup 2 (Subgroup.center G) := hG.to_subgroup _
  have hn : Nat.card (Subgroup.center G) ≠ 1 := ne_of_gt Finite.one_lt_card
  have hdvd : 2 ∣ Nat.card (Subgroup.center G) := hc.card_eq_or_dvd.resolve_left hn
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  let τ : G := z
  have horder : orderOf τ = 2 := (Subgroup.orderOf_coe z).trans hz
  have hne : τ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at horder
    omega
  have square := pow_orderOf_eq_one τ
  rw [horder, pow_two] at square
  have central (g : G) : Commute g τ := Subgroup.mem_center_iff.mp z.property g
  refine ⟨τ, square, central, ?_⟩
  intro x hfix
  apply hne
  apply faithful τ
  intro y
  obtain ⟨g, hg⟩ := transitive x y
  calc
    τ • y = τ • (g • x) := congrArg (fun w : V => τ • w) hg.symm
    _ = (τ * g) • x := (mul_smul _ _ _).symm
    _ = (g * τ) • x := congrArg (fun h : G => h • x) (central g).eq.symm
    _ = g • (τ • x) := mul_smul _ _ _
    _ = y := by rw [hfix, hg]

/-- Every Sylow subgroup for the relevant prime is transitive on a
transitive finite set of prime-power size. The index of this Sylow
subgroup is coprime to the cardinality of the set. -/
theorem sylow_transitive_of_card_pow {G V : Type*} [Group G] [Finite G]
    [MulAction G V] [Finite V] [Nonempty V] {p n : ℕ} [hp : Fact p.Prime]
    (card : Nat.card V = p ^ n) (transitive : ∀ a b : V, ∃ g : G, g • a = b)
    (P : Sylow p G) : ∀ a b : V, ∃ k : (P : Subgroup G), k • a = b := by
  intro a b
  let S := MulAction.stabilizer G a
  let K : Subgroup G := P
  let toOrbit : V ≃ MulAction.orbit G a :=
    { toFun := fun v => ⟨v, transitive a v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hS : S.index = Nat.card V :=
    (Nat.card_congr (toOrbit.trans (MulAction.orbitEquivQuotientStabilizer G a))).symm
  have hIndex : S.relIndex K * K.index = K.relIndex S * S.index := by
    calc
      _ = (S ⊓ K).index := by
        rw [← Subgroup.inf_relIndex_right S K]
        exact Subgroup.relIndex_mul_index inf_le_right
      _ = _ := by
        rw [← Subgroup.inf_relIndex_left S K]
        exact (Subgroup.relIndex_mul_index inf_le_left).symm
  have cop : (Nat.card V).Coprime K.index := by
    rw [card]
    exact (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm
  have hdiv : Nat.card V ∣ S.relIndex K := cop.dvd_of_dvd_mul_right (by
    refine ⟨K.relIndex S, ?_⟩
    rw [hIndex, hS, mul_comm])
  have horbit : Nat.card (MulAction.orbit K a) = S.relIndex K := by
    have hstab : MulAction.stabilizer K a = S.subgroupOf K := by
      ext k
      rfl
    change Nat.card (MulAction.orbit K a) = Nat.card (K ⧸ S.subgroupOf K)
    rw [← hstab]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K a)
  let incl : MulAction.orbit K a → V := Subtype.val
  have hinj : Function.Injective incl := Subtype.val_injective
  have hle : Nat.card V ≤ Nat.card (MulAction.orbit K a) := by
    rw [horbit]
    exact Nat.le_of_dvd Nat.card_pos hdiv
  obtain ⟨x, hx⟩ := (hinj.bijective_of_nat_card_le hle).surjective b
  obtain ⟨g, hg⟩ := x.property
  exact ⟨g, hg.trans hx⟩

/-- For purposes of an induction on the action, a transitive group on
a set of prime-power size can be replaced by a transitive p-subgroup. -/
theorem exists_transitive_pSubgroup {G V : Type*} [Group G] [Finite G]
    [MulAction G V] [Finite V] [Nonempty V] {p n : ℕ} [Fact p.Prime]
    (card : Nat.card V = p ^ n) (transitive : ∀ a b : V, ∃ g : G, g • a = b) :
    ∃ K : Subgroup G, IsPGroup p K ∧ (∀ a b : V, ∃ k : K, k • a = b) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact ⟨P, P.isPGroup', sylow_transitive_of_card_pow card transitive P⟩

end FaberCentralInvolution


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
  have hcomm : ∀ a ∈ generators, ∀ b ∈ generators, a * b = b * a := by
    intro a ha b hb
    have ha' : a = t ∨ a = τ := by simpa only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] using ha
    have hb' : b = t ∨ b = τ := by simpa only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact commute.eq
    · exact commute.eq.symm
    · rfl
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


namespace FaberTwoGroup

open FaberDoubleCover FaberPairGraph

universe u

def HasRegular (G V : Type*) [Group G] [MulAction G V] : Prop :=
  ∃ K : Subgroup G, ActsFreelyOn V K ∧ ∀ x y : V, ∃ k : K, k • x = y

private theorem transitive_comap {G H V Q : Type*} [Group G] [Group H]
    [MulAction G V] [MulAction H Q] (p : V → Q) (ρ : G →* H) (K : Subgroup H)
    (equi : ∀ (g : G) x, p (g • x) = ρ g • p x) (onto : Function.Surjective ρ)
    (fiber : ∀ {x y : V}, p x = p y → ∃ k ∈ ρ.ker, k • x = y)
    (trans : ∀ a b : Q, ∃ k : K, k • a = b) (x y : V) :
    ∃ k : K.comap ρ, k • x = y := by
  obtain ⟨k, hk⟩ := trans (p x) (p y)
  obtain ⟨g, hg⟩ := onto (k : H)
  have hxy : p (g • x) = p y := by rw [equi, hg]; exact hk
  obtain ⟨b, hb, hby⟩ := fiber hxy
  have hb₁ : ρ b = 1 := hb
  have hbg : ρ (b * g) ∈ K := by rw [map_mul, hb₁, one_mul, hg]; exact k.property
  exact ⟨⟨b*g, hbg⟩, by change (b*g) • x = y; rw [mul_smul]; exact hby⟩

/-- Induction on the number of vertices. Quotients may have loops. -/
private theorem by_card (m : ℕ) : ∀ {G V : Type u} [Group G] [MulAction G V]
    [Finite G] [Finite V] [Nonempty V],
    Nat.card V = m → IsPGroup 2 G → ∀ E : V → V → Prop,
    (∀ x, ∃ y, E x y) → Binary E → (∀ x y, Relation.ReflTransGen E x y) →
    (∀ (g : G) {x y}, E x y → E (g • x) (g • y)) →
    (∀ x y : V, ∃ g : G, g • x = y) →
    (∀ g : G, (∀ x : V, g • x = x) → g = 1) → HasRegular G V := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G V instG instA finG finV neV card hG E out two reach act trans faith
    classical
    cases subsingleton_or_nontrivial G with
    | inl hs =>
      letI := hs
      refine ⟨⊤, fun g _ _ _ => Subsingleton.elim g 1, ?_⟩
      intro x y
      obtain ⟨g, h⟩ := trans x y
      exact ⟨⟨g, trivial⟩, h⟩
    | inr hnt =>
      letI := hnt
      obtain ⟨s, sq, cent, fixed⟩ :=
        FaberCentralInvolution.exists_central_involution hG trans faith
      let Q := PairQuotient V s sq
      let p : V → Q := Quotient.mk (pairSetoid s sq)
      letI : MulAction G Q := pairAction s sq cent
      let H := (pairPerm (V := V) s sq cent).range
      let ρ : G →* H := pairMap s sq cent
      let D := projectedEdge p E
      have onto : Function.Surjective p := Quotient.mk_surjective
      have ontoρ : Function.Surjective ρ := MonoidHom.rangeRestrict_surjective _
      have ps (x : V) : p (s • x) = p x :=
        ((pair_projection_eq_iff s sq x (s • x)).2 (Or.inr rfl)).symm
      have pairs (x y : V) : p x = p y → x = y ∨ s • x = y :=
        (pair_projection_eq_iff s sq x y).1
      have equi (g : G) (x : V) : p (g • x) = ρ g • p x := rfl
      have up (g : G) (x : V) : p (g • x) = g • p x := rfl
      obtain ⟨outQ, twoQ, reachQ⟩ := project_binary p E s onto ps pairs (act s) out two reach
      have transQ : ∀ a b : Q, ∃ g : G, g • a = b := by
        intro a b
        obtain ⟨x, rfl⟩ := onto a
        obtain ⟨y, rfl⟩ := onto b
        obtain ⟨g, h⟩ := trans x y
        exact ⟨g, (up g x).symm.trans (congrArg p h)⟩
      have actQ (g : G) {a b : Q} (h : D a b) : D (g • a) (g • b) := by
        obtain ⟨x, y, rfl, rfl, hxy⟩ := h
        exact ⟨g • x, g • y, up g x, up g y, act g hxy⟩
      by_cases localInj : ∀ {x y z : V}, E x y → E x z → p y = p z → y = z
      · have cardQ : Nat.card Q < m := by
          have h := card_eq_double_pairQuotient s sq fixed
          have pos : 0 < Nat.card Q := Nat.card_pos
          change Nat.card V = 2 * Nat.card Q at h
          omega
        have hHQ : IsPGroup 2 H := hG.of_surjective ρ ontoρ
        have image_act (g : H) {a b : Q} (h : D a b) : D (g • a) (g • b) := by
          obtain ⟨g, rfl⟩ := ontoρ g
          exact actQ g h
        have image_trans (a b : Q) : ∃ g : H, g • a = b := by
          obtain ⟨g, h⟩ := transQ a b
          exact ⟨ρ g, h⟩
        have image_faith (g : H) (h : ∀ a : Q, g • a = a) : g = 1 :=
          Subtype.ext (Equiv.ext h)
        obtain ⟨K, freeK, transK⟩ :=
          ih (Nat.card Q) cardQ rfl hHQ D outQ twoQ reachQ image_act image_trans image_faith
        have kerfree := kernel_actsFreely E p ρ equi act localInj reach faith
        have fiber {x y : V} (h : p x = p y) : ∃ g ∈ ρ.ker, g • x = y :=
          kernel_transitive_of_pairs p ρ s (pairMap_involution s sq cent) pairs h
        exact ⟨K.comap ρ, comap_actsFreely p ρ equi K freeK kerfree,
          transitive_comap p ρ K equi ontoρ fiber transK⟩
      · push_neg at localInj
        obtain ⟨x, a, b, ha, hb, same, distinct⟩ := localInj
        have single := unique_after_collision p E s ps pairs onto up act trans two ha hb distinct same
        obtain ⟨t, ht⟩ := FaberRotation.transitive_rotation D single actQ reachQ transQ
        have move (x y : V) : ∃ n : ℕ, p ((t ^ n) • x) = p y := by
          obtain ⟨n, hn⟩ := ht (p x) (p y)
          exact ⟨n, (up (t ^ n) x).trans hn⟩
        obtain ⟨K, _, _, hfree, htrans⟩ :=
          FaberCyclicQuotient.regular_of_cyclic_projection p t s (cent t) pairs move faith
        exact ⟨K, hfree, fun x y => (htrans x y).exists⟩

/-- Every faithful transitive 2-group on a strongly connected binary digraph
contains a regular subgroup, including when the graph has loops. -/
theorem regular_subgroup {G V : Type u} [Group G] [MulAction G V]
    [Finite G] [Finite V] [Nonempty V] (hG : IsPGroup 2 G) (E : V → V → Prop)
    (out : ∀ x, ∃ y, E x y) (two : Binary E) (reach : ∀ x y, Relation.ReflTransGen E x y)
    (act : ∀ (g : G) {x y}, E x y → E (g • x) (g • y))
    (trans : ∀ x y : V, ∃ g : G, g • x = y)
    (faith : ∀ g : G, (∀ x : V, g • x = x) → g = 1) : HasRegular G V :=
  by_card (Nat.card V) rfl hG E out two reach act trans faith

end FaberTwoGroup

#print axioms FaberTwoGroup.regular_subgroup

#print axioms FaberCentralInvolution.exists_central_involution
#print axioms FaberCentralInvolution.exists_transitive_pSubgroup