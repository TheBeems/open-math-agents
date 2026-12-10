import Mathlib

namespace FaberSignedDigits

universe u

/-- Choose the sign of a lift of a quotient generator. -/
def signed {A : Type*} [Neg A] (negative : Bool) (a : A) : A :=
  if negative then -a else a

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
        simpa only [neg_add_rev, nsmul_neg, neg_neg] using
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
      rw [nsmul_neg, add_comm (-(h : A))]
      simpa only [neg_add_rev, neg_neg] using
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
  | 0, h => (h : A)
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
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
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
    cases hs : negative j <;> simp [signed, hs]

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

#print axioms FaberSignedDigits.signed_chain_equiv
#print axioms FaberSignedDigits.quotient_generated_by_lift
