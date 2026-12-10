import Mathlib

namespace FaberSignedDigits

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
        simpa [neg_add, nsmul_neg] using congrArg (fun a : A => -a) hneg
      have heq : (-h, i) = (-h', j) := hpos.injective hab
      have hh : h = h' := neg_injective (congrArg Prod.fst heq)
      have hi : i = j := congrArg Prod.snd heq
      exact Prod.ext hh hi
    · intro a
      obtain ⟨⟨h, i⟩, hi⟩ := hpos.surjective (-a)
      change (h : A) + i.val • d = -a at hi
      refine ⟨(-h, i), ?_⟩
      change -(h : A) + i.val • (-d) = a
      simpa [neg_add, nsmul_neg] using congrArg (fun b : A => -b) hi

/-- The order of the chosen generator at one step of a subgroup chain. -/
def chainRadix {A : Type*} [AddCommGroup A] (chain : ℕ → AddSubgroup A)
    (d : (j : ℕ) → chain (j + 1)) (j : ℕ) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' ((chain j).subgroupOf (chain (j + 1))) (d j))

/-- The indices of the first `n` digits, with an initial choice in the base
of the chain. This type depends on the digit orders and is shared by every
sign pattern. -/
def DigitTuples (radix : ℕ → ℕ) (base : Type*) : ℕ → Type*
  | 0 => base
  | j + 1 => DigitTuples radix base j × Fin (radix j)

/-- Evaluate a tuple by adding each signed lift with its prescribed
multiplicity. -/
def evaluate {A : Type*} [AddCommGroup A] (chain : ℕ → AddSubgroup A)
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
      (QuotientAddGroup.mk' ((chain j).subgroupOf (chain (j + 1))) (d j)) = ⊤) :
    ∃ e : DigitTuples (chainRadix chain d) (chain 0) n ≃ chain n,
      ∀ p, (e p : A) = evaluate chain d negative n p := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
      (fun i hi => hle i (Nat.lt.step hi)) (fun i hi => hgen i (Nat.lt.step hi))
    let K := (chain j).subgroupOf (chain (j + 1))
    let embed : chain j ≃ K :=
      (AddSubgroup.subgroupOfEquivOfLe (hle j (Nat.lt_succ_self j))).symm.toEquiv
    let step : K × Fin (chainRadix chain d j) ≃ chain (j + 1) :=
      Equiv.ofBijective _
        (signed_digit_bijective K (d j) (hgen j (Nat.lt_succ_self j)) (negative j))
    refine ⟨((e.trans embed).prodCongr (Equiv.refl _)).trans step, ?_⟩
    rintro ⟨p, k⟩
    change (e p : A) + k.val • (signed (negative j) (d j) : A) =
      evaluate chain d negative j p + k.val • signed (negative j) (d j : A)
    rw [he]
    cases hs : negative j <;> simp [signed, hs]

end FaberSignedDigits

#print axioms FaberSignedDigits.signed_chain_equiv
