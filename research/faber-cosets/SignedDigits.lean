import Mathlib

namespace FaberSignedDigits

universe u

/-- Choose the sign of a lift of a quotient generator. -/
def signed {A : Type*} [Neg A] (negative : Bool) (a : A) : A :=
  if negative then -a else a

private theorem neg_nsmul {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    -(n • x) = n • (-x) := by
  let f : A →+ A :=
    { toFun := fun a => -a
      map_zero' := neg_zero
      map_add' := fun a b => (neg_add_rev a b).trans (add_comm _ _) }
  exact map_nsmul f n x

private theorem positive_digit_bijective {A : Type*} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (d : A)
    (hgen : AddSubgroup.zmultiples (QuotientAddGroup.mk' H d) = ⊤) :
    Function.Bijective
      (fun p : H × Fin (addOrderOf (QuotientAddGroup.mk' H d)) =>
        (p.1 : A) + p.2.val • d) := by
  classical
  let q := QuotientAddGroup.mk' H
  have qzero (h : H) : q (h : A) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := H) (h : A)).2 h.property
  constructor
  · rintro ⟨h, i⟩ ⟨h', j⟩ heq
    change (h : A) + i.val • d = (h' : A) + j.val • d at heq
    have himage : i.val • q d = j.val • q d := by
      simpa only [map_add, map_nsmul, qzero, zero_add] using congrArg q heq
    have hij : i = j := Fin.ext
      (nsmul_injOn_Iio_addOrderOf (x := q d) i.isLt j.isLt himage)
    subst j
    exact congrArg (fun a : H => (a, i)) (Subtype.ext (add_right_cancel heq))
  · intro a
    have hmem : q a ∈ AddSubgroup.zmultiples (q d) := by
      change q a ∈ AddSubgroup.zmultiples (QuotientAddGroup.mk' H d)
      rw [hgen]
      trivial
    have hfinite := isOfFinAddOrder_of_finite (q d)
    obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp
      (hfinite.mem_zmultiples_iff_mem_range_addOrderOf.mp hmem)
    have hkernel : a - k • d ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff (N := H) _).1
      change q (a - k • d) = 0
      rw [map_sub, map_nsmul, ← hka, sub_self]
    refine ⟨(⟨a - k • d, hkernel⟩, ⟨k, Finset.mem_range.mp hk⟩), ?_⟩
    exact sub_add_cancel a (k • d)

/-- Either sign of a generator of a finite cyclic quotient gives a unique
representative of each coset, with the same range of digits. -/
theorem signed_digit_bijective {A : Type*} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (d : A)
    (hgen : AddSubgroup.zmultiples (QuotientAddGroup.mk' H d) = ⊤)
    (negative : Bool) :
    Function.Bijective
      (fun p : H × Fin (addOrderOf (QuotientAddGroup.mk' H d)) =>
        (p.1 : A) + p.2.val • signed negative d) := by
  have hpos := positive_digit_bijective H d hgen
  cases negative with
  | false => simpa [signed] using hpos
  | true =>
    change Function.Bijective (fun p : H × Fin (addOrderOf (QuotientAddGroup.mk' H d)) =>
      (p.1 : A) + p.2.val • (-d))
    constructor
    · rintro ⟨h, i⟩ ⟨h', j⟩ hneg
      change (h : A) + i.val • (-d) = (h' : A) + j.val • (-d) at hneg
      have hab : (-(h : A)) + i.val • d = (-(h' : A)) + j.val • d := by
        rw [add_comm (-(h : A)), add_comm (-(h' : A))]
        simpa only [neg_add_rev, neg_nsmul, neg_neg] using
          congrArg (fun a : A => -a) hneg
      have heq : (-h, i) = (-h', j) := hpos.injective hab
      have hh : h = h' := neg_injective (congrArg Prod.fst heq)
      have hi : i = j := congrArg Prod.snd heq
      exact Prod.ext hh hi
    · intro a
      obtain ⟨⟨h, i⟩, hi⟩ := hpos.surjective (-a)
      change (h : A) + i.val • d = -a at hi
      refine ⟨(-h, i), ?_⟩
      change -(h : A) + i.val • (-d) = a
      rw [add_comm (-(h : A))]
      simpa only [neg_add_rev, neg_nsmul, neg_neg] using
        congrArg (fun b : A => -b) hi

/-- The order of the chosen generator at one step of a subgroup chain. -/
noncomputable def chainRadix {A : Type*} [AddCommGroup A] (chain : ℕ → AddSubgroup A)
    (d : (j : ℕ) → chain (j + 1)) (j : ℕ) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' ((chain j).addSubgroupOf (chain (j + 1))) (d j))

/-- The indices of the first `n` digits, with an initial choice in the base
of the chain. This type depends on the digit orders and is shared by every
sign pattern. -/
def DigitTuples (radix : ℕ → ℕ) (base : Type u) : ℕ → Type u
  | 0 => base
  | j + 1 => DigitTuples radix base j × Fin (radix j)

/-- Evaluate a tuple by adding each signed lift with its prescribed
multiplicity. -/
noncomputable def evaluate {A : Type*} [AddCommGroup A] (chain : ℕ → AddSubgroup A)
    (d : (j : ℕ) → chain (j + 1)) (negative : ℕ → Bool) :
    (n : ℕ) → DigitTuples (chainRadix chain d) (chain 0) n → A
  | 0, h => ((show chain 0 from h) : A)
  | j + 1, p => evaluate chain d negative j p.1 + p.2.val • signed (negative j) (d j : A)

/-- A chain with cyclic successive quotients admits a unique mixed-radix
representation for every choice of signs on the generators. -/
theorem signed_chain_equiv {A : Type*} [AddCommGroup A] [Finite A]
    (chain : ℕ → AddSubgroup A) (d : (j : ℕ) → chain (j + 1))
    (negative : ℕ → Bool) (n : ℕ)
    (hle : ∀ j < n, chain j ≤ chain (j + 1))
    (hgen : ∀ j < n, AddSubgroup.zmultiples
      (QuotientAddGroup.mk' ((chain j).addSubgroupOf (chain (j + 1))) (d j)) = ⊤) :
    ∃ e : DigitTuples (chainRadix chain d) (chain 0) n ≃ chain n,
      ∀ p, (e p : A) = evaluate chain d negative n p := by
  induction n with
  | zero => exact ⟨Equiv.refl (chain 0), fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
      (fun i hi => hle i (Nat.lt_succ_of_lt hi)) (fun i hi => hgen i (Nat.lt_succ_of_lt hi))
    let K := (chain j).addSubgroupOf (chain (j + 1))
    let embed : chain j ≃ K :=
      (AddSubgroup.addSubgroupOfEquivOfLe (hle j (Nat.lt_succ_self j))).symm.toEquiv
    let step : K × Fin (chainRadix chain d j) ≃ chain (j + 1) :=
      Equiv.ofBijective _
        (signed_digit_bijective K (d j) (hgen j (Nat.lt_succ_self j)) (negative j))
    refine ⟨((e.trans embed).prodCongr (Equiv.refl _)).trans step, ?_⟩
    rintro ⟨p, k⟩
    change (e p : A) + k.val • ((signed (negative j) (d j) : chain (j + 1)) : A) =
      evaluate chain d negative j p + k.val • signed (negative j) (d j : A)
    rw [he]
    cases negative j <;> simp [signed]

/-- If the larger subgroup is generated by the smaller one and a lift,
then the image of the lift generates the quotient. -/
theorem quotient_generated_by_lift {A : Type*} [AddCommGroup A]
    {H K : AddSubgroup A} (d : K) (hgen : H ⊔ AddSubgroup.zmultiples (d : A) = K) :
    AddSubgroup.zmultiples (QuotientAddGroup.mk' (H.addSubgroupOf K) d) = ⊤ := by
  have hle : H ≤ K := by rw [← hgen]; exact le_sup_left
  have htop : H.addSubgroupOf K ⊔ AddSubgroup.zmultiples d = ⊤ := by
    apply top_unique
    intro x _
    have hx : (x : A) ∈ H ⊔ AddSubgroup.zmultiples (d : A) := by
      rw [hgen]
      exact x.property
    obtain ⟨y, hy, z, hz, hsum⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    refine AddSubgroup.mem_sup.mpr ⟨⟨y, hle hy⟩, hy, k • d,
      AddSubgroup.zsmul_mem_zmultiples d k, ?_⟩
    exact Subtype.ext hsum
  simpa only [AddSubgroup.map_sup, QuotientAddGroup.map_mk'_self,
    AddMonoidHom.map_zmultiples, bot_sup_eq,
    AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective (H.addSubgroupOf K))]
    using congrArg (fun L : AddSubgroup K => L.map (QuotientAddGroup.mk' (H.addSubgroupOf K))) htop

end FaberSignedDigits


namespace FaberSignedDigits

/-- Evaluate fixed digit indices in an additive monoid. The terms may live
in a subgroup of a pointwise function group. -/
def evalDigits {C B : Type*} [AddMonoid B] (radix : ℕ → ℕ)
    (start : C → B) (terms : ℕ → B) : (n : ℕ) → DigitTuples radix C n → B
  | 0, c => start c
  | j + 1, p => evalDigits radix start terms j p.1 + p.2.val • terms j

/-- Keep the same base entry and provide a digit at every step. -/
def mkDigits {C : Type*} (radix : ℕ → ℕ) (base : C) (digits : ∀ j, Fin (radix j)) :
    (n : ℕ) → DigitTuples radix C n
  | 0 => base
  | j + 1 => (mkDigits radix base digits j, digits j)

private theorem map_evalDigits {A B C : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) (radix : ℕ → ℕ) (start : C → A) (terms : ℕ → A)
    (n : ℕ) (p : DigitTuples radix C n) :
    f (evalDigits radix start terms n p) =
      evalDigits radix (fun c => f (start c)) (fun j => f (terms j)) n p := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rcases p with ⟨p, k⟩
    change f (evalDigits radix start terms j p + k.val • terms j) =
      evalDigits radix (fun c => f (start c)) (fun l => f (terms l)) j p + k.val • f (terms j)
    rw [map_add, map_nsmul, ih]

private theorem evalDigits_congr {C B : Type*} [AddMonoid B] (radix : ℕ → ℕ)
    (start start' : C → B) (terms terms' : ℕ → B)
    (hstart : ∀ c, start c = start' c)
    (n : ℕ) (hterms : ∀ j < n, terms j = terms' j) (p : DigitTuples radix C n) :
    evalDigits radix start terms n p = evalDigits radix start' terms' n p := by
  induction n with
  | zero => exact hstart p
  | succ j ih =>
    rcases p with ⟨p, k⟩
    change evalDigits radix start terms j p + k.val • terms j =
      evalDigits radix start' terms' j p + k.val • terms' j
    rw [ih (fun l hl => hterms l (Nat.lt_trans hl (Nat.lt_succ_self j))) p,
      hterms j (Nat.lt_succ_self j)]

/-- Adding an element of the smaller subgroup to the signed lift has the
same effect on quotient representatives. It only changes their base entries
by an explicit shear. -/
private theorem shifted_signed_digit_bijective {A : Type*} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (d : A) (hgen : AddSubgroup.zmultiples (QuotientAddGroup.mk' H d) = ⊤)
    (negative : Bool) (shift : H) :
    Function.Bijective
      (fun p : H × Fin (addOrderOf (QuotientAddGroup.mk' H d)) =>
        (p.1 : A) + p.2.val • (signed negative d + (shift : A))) := by
  let B := H × Fin (addOrderOf (QuotientAddGroup.mk' H d))
  let shear : B ≃ B :=
    { toFun := fun p => (p.1 + p.2.val • shift, p.2)
      invFun := fun p => (p.1 - p.2.val • shift, p.2)
      left_inv := by
        rintro ⟨h, k⟩
        simp <;> rfl
      right_inv := by
        rintro ⟨h, k⟩
        simp <;> rfl }
  let eval : B → A := fun p => (p.1 : A) + p.2.val • signed negative d
  have heq : (fun p : B => (p.1 : A) + p.2.val • (signed negative d + (shift : A))) =
      eval ∘ shear := by
    funext p
    change (p.1 : A) + p.2.val • (signed negative d + (shift : A)) =
      (p.1 : A) + p.2.val • (shift : A) + p.2.val • signed negative d
    rw [nsmul_add]
    ac_rfl
  rw [heq]
  exact (signed_digit_bijective H d hgen negative).comp shear.bijective

/-- Each layer may change a signed lift by any element from the earlier
subgroup. Its mixed-radix representation remains unique. -/
theorem shifted_chain_equiv {A : Type*} [AddCommGroup A] [Finite A]
    (chain : ℕ → AddSubgroup A) (d : (j : ℕ) → chain (j + 1))
    (negative : ℕ → Bool) (terms : ℕ → A) (n : ℕ)
    (hle : ∀ j < n, chain j ≤ chain (j + 1))
    (hgen : ∀ j < n, AddSubgroup.zmultiples
      (QuotientAddGroup.mk' ((chain j).addSubgroupOf (chain (j + 1))) (d j)) = ⊤)
    (hterm : ∀ j < n, ∃ a : chain j, terms j = signed (negative j) (d j : A) + (a : A)) :
    ∃ e : DigitTuples (chainRadix chain d) (chain 0) n ≃ chain n,
      ∀ p, (e p : A) = evalDigits (chainRadix chain d) (fun h : chain 0 => (h : A)) terms n p := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ j ih =>
    have below (i : ℕ) (hi : i < j) : i < j + 1 := Nat.lt_trans hi (Nat.lt_succ_self j)
    obtain ⟨e, he⟩ := ih (fun i hi => hle i (below i hi))
      (fun i hi => hgen i (below i hi)) (fun i hi => hterm i (below i hi))
    obtain ⟨a, ha⟩ := hterm j (Nat.lt_succ_self j)
    let K := (chain j).addSubgroupOf (chain (j + 1))
    let embed : chain j ≃ K :=
      (AddSubgroup.addSubgroupOfEquivOfLe (hle j (Nat.lt_succ_self j))).symm.toEquiv
    let step : K × Fin (chainRadix chain d j) ≃ chain (j + 1) :=
      Equiv.ofBijective _ (shifted_signed_digit_bijective K (d j)
        (hgen j (Nat.lt_succ_self j)) (negative j) (embed a))
    refine ⟨((e.trans embed).prodCongr (Equiv.refl _)).trans step, ?_⟩
    rintro ⟨p, k⟩
    change (e p : A) + k.val • (((signed (negative j) (d j) : chain (j + 1)) : A) + (a : A)) =
      evalDigits (chainRadix chain d) (fun h : chain 0 => (h : A)) terms j p + k.val • terms j
    rw [he, ha]
    cases negative j <;> simp [signed]

private theorem eval_zero_digits {C B : Type*} [AddMonoid B] (radix : ℕ → ℕ)
    (base : C) (terms : ℕ → B) (hpos : ∀ j, 0 < radix j) (n : ℕ) :
    evalDigits radix (fun _ => (0 : B)) terms n
      (mkDigits radix base (fun j => ⟨0, hpos j⟩) n) = 0 := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change evalDigits radix (fun _ => (0 : B)) terms j
      (mkDigits radix base (fun l => ⟨0, hpos l⟩) j) + 0 • terms j = 0
    rw [ih, zero_nsmul, add_zero]

private def firstDigits (radix : ℕ → ℕ) (hpos : ∀ j, 0 < radix j) (hone : 1 < radix 0)
    (j : ℕ) : Fin (radix j) :=
  if h : j = 0 then ⟨1, h.symm ▸ hone⟩ else ⟨0, hpos j⟩

private theorem eval_first_digits {C B : Type*} [AddMonoid B] (radix : ℕ → ℕ)
    (base : C) (terms : ℕ → B) (hpos : ∀ j, 0 < radix j) (hone : 1 < radix 0) (n : ℕ) :
    evalDigits radix (fun _ => (0 : B)) terms (n + 1)
      (mkDigits radix base (firstDigits radix hpos hone) (n + 1)) = terms 0 := by
  induction n with
  | zero => simp [evalDigits, mkDigits, firstDigits]
  | succ j ih =>
    change evalDigits radix (fun _ => (0 : B)) terms (j + 1)
      (mkDigits radix base (firstDigits radix hpos hone) (j + 1)) +
      (firstDigits radix hpos hone (j + 1)).val • terms (j + 1) = terms 0
    rw [ih]
    simp [firstDigits]

/-- A fixed list of voltages spanning cyclic quotient steps yields a common
family of representatives on all layers. Layer automorphisms, signs and
changes by earlier subgroup entries preserve each digit's range. -/
theorem voltage_representatives {I A : Type*} [AddCommGroup A] [Finite A]
    (S : AddSubgroup (I → A)) (g : ℕ → S) (θ : I → A ≃+ A) (negative : I → ℕ → Bool)
    (chain : ℕ → AddSubgroup A) (d : (j : ℕ) → chain (j + 1)) (n : ℕ) (hn : 0 < n)
    (hbase : chain 0 = ⊥) (hend : chain n = ⊤)
    (hle : ∀ j < n, chain j ≤ chain (j + 1))
    (hgen : ∀ j < n, AddSubgroup.zmultiples
      (QuotientAddGroup.mk' ((chain j).addSubgroupOf (chain (j + 1))) (d j)) = ⊤)
    (hterm : ∀ i j, j < n → ∃ a : chain j,
      (θ i).symm ((g j : I → A) i) = signed (negative i j) (d j : A) + (a : A))
    (hunit : 1 < chainRadix chain d 0) :
    ∃ σ : DigitTuples (chainRadix chain d) (chain 0) n → S,
      (∀ i, Function.Bijective (fun p => (σ p : I → A) i)) ∧ ∃ p₀ p₁, σ p₀ = 0 ∧ σ p₁ = g 0 := by
  let r := chainRadix chain d
  let σ : DigitTuples r (chain 0) n → S := evalDigits r (fun _ => 0) g n
  have hpos (j : ℕ) : 0 < r j := addOrderOf_pos _
  refine ⟨σ, ?_, ?_⟩
  · intro i
    let f : S →+ A :=
      (θ i).symm.toAddMonoidHom.comp
        { toFun := fun b => (b : I → A) i
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
    let terms (j : ℕ) : A := f (g j)
    obtain ⟨e, he⟩ := shifted_chain_equiv chain d (negative i) terms n hle hgen (hterm i)
    have hstart (h : chain 0) : f (0 : S) = (h : A) := by
      rw [map_zero]
      have hzero : h.val ∈ (⊥ : AddSubgroup A) :=
        Eq.mp (congrArg (fun K : AddSubgroup A => h.val ∈ K) hbase) h.property
      exact (AddSubgroup.mem_bot.mp hzero).symm
    have hEval (p : DigitTuples r (chain 0) n) :
        (θ i).symm ((σ p : I → A) i) = (e p : A) := by
      change f (evalDigits r (fun _ => 0) g n p) = (e p : A)
      rw [map_evalDigits, he]
      exact evalDigits_congr r _ _ _ _ hstart n (fun j _ => rfl) p
    constructor
    · intro p q hpq
      apply e.injective
      apply Subtype.ext
      exact (hEval p).symm.trans ((congrArg (θ i).symm hpq).trans (hEval q))
    · intro a
      have ha : (θ i).symm a ∈ chain n := by rw [hend]; trivial
      let x : chain n := ⟨(θ i).symm a, ha⟩
      refine ⟨e.symm x, (θ i).symm.injective ?_⟩
      rw [hEval, e.apply_symm_apply]
  · let p₀ := mkDigits r (0 : chain 0) (fun j => ⟨0, hpos j⟩) n
    let p₁ := mkDigits r (0 : chain 0) (firstDigits r hpos hunit) n
    refine ⟨p₀, p₁, eval_zero_digits r (0 : chain 0) g hpos n, ?_⟩
    have evalUnit (m : ℕ) (positive : 0 < m) :
        evalDigits r (fun _ => 0) g m
          (mkDigits r (0 : chain 0) (firstDigits r hpos hunit) m) = g 0 := by
      cases m with
      | zero => omega
      | succ k => exact eval_first_digits r (0 : chain 0) g hpos hunit k
    exact evalUnit n hn

end FaberSignedDigits

#print axioms FaberSignedDigits.signed_chain_equiv
#print axioms FaberSignedDigits.quotient_generated_by_lift
#print axioms FaberSignedDigits.voltage_representatives