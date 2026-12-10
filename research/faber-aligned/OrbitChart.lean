import Mathlib

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

private theorem cycle_period_pos {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V) :
    0 < Function.minimalPeriod U x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (U.injective.mem_periodicPts x)

private theorem cycle_iterate {V : Type*} (U : Equiv.Perm V) (x : V) (n : ℕ) :
    U.SameCycle x ((U : V → V)^[n] x) := by
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]

/-- The orbit of an anchor is enumerated by the iterates below its minimal period. -/
noncomputable def cycleFin {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V) :
    Fin (Function.minimalPeriod U x) ≃ {y // U.SameCycle x y} := by
  refine Equiv.ofBijective (fun i => ⟨(U : V → V)^[i.val] x, cycle_iterate U x i.val⟩) ?_
  constructor
  · intro i j h
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨n, hn⟩ := y.property.exists_nat_pow_eq
    refine ⟨⟨n % Function.minimalPeriod U x, Nat.mod_lt _ (cycle_period_pos U x)⟩,
      Subtype.ext ?_⟩
    change (U : V → V)^[n % Function.minimalPeriod U x] x = y.val
    rw [Function.iterate_mod_minimalPeriod_eq]
    simpa only [Equiv.Perm.coe_pow] using hn

theorem cycleFin_apply_val {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (i : Fin (Function.minimalPeriod U x)) :
    (cycleFin U x i).val = (U : V → V)^[i.val] x := rfl

theorem cycleFin_apply_succ {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (i : Fin (Function.minimalPeriod U x)) :
    (cycleFin U x
      ⟨(i.val + 1) % Function.minimalPeriod U x, Nat.mod_lt _ (cycle_period_pos U x)⟩).val =
      U (cycleFin U x i).val := by
  simp only [cycleFin_apply_val, Function.iterate_mod_minimalPeriod_eq,
    Function.iterate_succ_apply']

private theorem cycle_period_preserved {V : Type*} [Finite V] (U A : Equiv.Perm V)
    (hA : ∀ v w, U.SameCycle v w ↔ U.SameCycle (A v) (A w)) (x : V) :
    Function.minimalPeriod U (A x) = Function.minimalPeriod U x := by
  have e := (cycleFin U (A x)).trans
    ((A.subtypeEquiv (hA x)).symm.trans (cycleFin U x).symm)
  simpa only [Fintype.card_fin] using Fintype.card_congr e

private theorem iterate_zmod_succ {V : Type*} (f : V → V) (x : V)
    (k : ℕ) [NeZero k] (hk : Function.minimalPeriod f x = k) (i : ZMod k) :
    f^[(i + 1).val] x = f (f^[i.val] x) := by
  have hcast : ((i.val + 1 : ℕ) : ZMod k) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hval : (i + 1).val = (i.val + 1) % k := by
    rw [← hcast, ZMod.val_natCast]
  rw [hval]
  calc
    f^[(i.val + 1) % k] x = f^[i.val + 1] x := by
      simpa only [hk] using
        (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i.val + 1))
    _ = f (f^[i.val] x) := Function.iterate_succ_apply' _ _

private theorem zmod_iterates_bijective {V : Type*} (f : V → V) (x : V)
    (k : ℕ) [NeZero k] (hk : Function.minimalPeriod f x = k)
    (htrans : ∀ y, ∃ n : ℕ, f^[n] x = y) :
    Function.Bijective (fun i : ZMod k => f^[i.val] x) := by
  constructor
  · intro i j hij
    apply ZMod.val_injective k
    have hi : i.val < Function.minimalPeriod f x := by
      rw [hk]
      exact ZMod.val_lt i
    have hj : j.val < Function.minimalPeriod f x := by
      rw [hk]
      exact ZMod.val_lt j
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp hij
  · intro y
    obtain ⟨n, hn⟩ := htrans y
    refine ⟨(n : ZMod k), ?_⟩
    change f^[(n : ZMod k).val] x = y
    rw [ZMod.val_natCast]
    calc
      f^[n % k] x = f^[n] x := by
        simpa only [hk] using (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := n))
      _ = y := hn

theorem singleOrbitChart {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (hfree : U x ≠ x) (hall : ∀ v, U.SameCycle x v) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ e : V ≃ ZMod m, ∀ v, e (U v) = e v + 1 := by
  let m := Function.minimalPeriod U x
  have hpos : 0 < m := cycle_period_pos U x
  have hone : m ≠ 1 := fun h =>
    hfree (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  letI : NeZero m := ⟨ne_of_gt hpos⟩
  have hf : ∀ v, ∃ i : ℕ, (U : V → V)^[i] x = v := by
    intro v
    simpa only [← Equiv.Perm.coe_pow] using (hall v).exists_nat_pow_eq
  let toV : ZMod m ≃ V :=
    Equiv.ofBijective _ (zmod_iterates_bijective (U : V → V) x m rfl hf)
  refine ⟨m, by omega, toV.symm, ?_⟩
  intro v
  apply toV.injective
  rw [Equiv.apply_symm_apply]
  change U v = (U : V → V)^[(toV.symm v + 1).val] x
  rw [iterate_zmod_succ (U : V → V) x m rfl]
  exact congrArg U (toV.apply_symm_apply v).symm

/-- Coordinates for a finite set with several cycles of `U`, cyclically permuted by `A`. -/
theorem orbitChart {V : Type*} [Finite V] (U A : Equiv.Perm V) (x : V)
    (hA : ∀ v w, U.SameCycle v w ↔ U.SameCycle (A v) (A w))
    (htrans : ∀ v, ∃ i : ℕ, U.SameCycle ((A : V → V)^[i] x) v)
    (hfree : U x ≠ x) (hmulti : ∃ v, ¬ U.SameCycle x v) :
    ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ ∃ e : V ≃ ZMod d × ZMod m,
      (∀ v, e (U v) = ((e v).1, (e v).2 + 1)) ∧
      ∀ v, (e (A v)).1 = (e v).1 + 1 := by
  let S := Equiv.Perm.SameCycle.setoid U
  let Q := Quotient S
  let q : V → Q := Quotient.mk S
  let aq : Q → Q := Quotient.map (sa := S) (sb := S) A (fun {v w} h => (hA v w).mp h)
  have hqA (v : V) : aq (q v) = q (A v) := rfl
  have hq_eq (v w : V) : q v = q w ↔ U.SameCycle v w :=
    ⟨Quotient.exact, Quotient.sound⟩
  have haq : Function.Injective aq := by
    intro v w
    refine Quotient.inductionOn₂ v w ?_
    intro v w h
    exact (hq_eq v w).mpr ((hA v w).mpr ((hq_eq (A v) (A w)).mp h))
  have hqIter (i : ℕ) (v : V) : q ((A : V → V)^[i] v) = aq^[i] (q v) := by
    have h : Function.Semiconj q (A : V → V) aq := fun w => (hqA w).symm
    exact h.iterate_right i v
  have hqU (j : ℕ) (v : V) : q ((U : V → V)^[j] v) = q v :=
    ((hq_eq v _).mpr (cycle_iterate U v j)).symm
  let d := Function.minimalPeriod aq (q x)
  let m := Function.minimalPeriod U x
  have hdpos : 0 < d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (haq.mem_periodicPts (q x))
  have hmpos : 0 < m := cycle_period_pos U x
  have hdone : d ≠ 1 := by
    intro h
    have hfix : aq (q x) = q x := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
    obtain ⟨v, hv⟩ := hmulti
    obtain ⟨i, hi⟩ := htrans v
    apply hv
    exact (hq_eq x v).mp
      ((Function.iterate_fixed hfix i).symm.trans
        ((hqIter i x).symm.trans ((hq_eq _ v).mpr hi)))
  have hmone : m ≠ 1 := fun h =>
    hfree (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  letI : NeZero d := ⟨ne_of_gt hdpos⟩
  letI : NeZero m := ⟨ne_of_gt hmpos⟩
  have hPeriod (i : ℕ) : Function.minimalPeriod U ((A : V → V)^[i] x) = m := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', cycle_period_preserved U A hA, ih]
  let toQ : ZMod d → Q := fun i => aq^[i.val] (q x)
  have hQ : Function.Bijective toQ := by
    apply zmod_iterates_bijective aq (q x) d rfl
    intro w
    refine Quotient.inductionOn w ?_
    intro v
    obtain ⟨i, hi⟩ := htrans v
    exact ⟨i, (hqIter i x).symm.trans ((hq_eq _ v).mpr hi)⟩
  let toV : ZMod d × ZMod m → V := fun p =>
    (U : V → V)^[p.2.val] ((A : V → V)^[p.1.val] x)
  have hproject (p : ZMod d × ZMod m) : q (toV p) = toQ p.1 := by
    change q ((U : V → V)^[p.2.val] ((A : V → V)^[p.1.val] x)) = aq^[p.1.val] (q x)
    rw [hqU, hqIter]
  have hinj : Function.Injective toV := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := hQ.injective (by simpa only [hproject] using congrArg q h)
    subst i'
    apply Prod.ext rfl
    apply ZMod.val_injective m
    have hj : j.val < Function.minimalPeriod U ((A : V → V)^[i.val] x) := by
      rw [hPeriod]
      exact ZMod.val_lt j
    have hj' : j'.val < Function.minimalPeriod U ((A : V → V)^[i.val] x) := by
      rw [hPeriod]
      exact ZMod.val_lt j'
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hj').mp h
  have hsurj : Function.Surjective toV := by
    intro v
    obtain ⟨i, hi⟩ := hQ.surjective (q v)
    have hc : U.SameCycle ((A : V → V)^[i.val] x) v :=
      (hq_eq _ v).mp ((hqIter i.val x).trans hi)
    obtain ⟨j, hj⟩ := hc.exists_nat_pow_eq
    refine ⟨(i, (j : ZMod m)), ?_⟩
    change (U : V → V)^[(j : ZMod m).val] ((A : V → V)^[i.val] x) = v
    rw [ZMod.val_natCast]
    have hmod := Function.iterate_mod_minimalPeriod_eq
      (f := (U : V → V)) (x := (A : V → V)^[i.val] x) (n := j)
    rw [hPeriod] at hmod
    rw [hmod]
    simpa only [Equiv.Perm.coe_pow] using hj
  let e : V ≃ ZMod d × ZMod m := (Equiv.ofBijective toV ⟨hinj, hsurj⟩).symm
  have hE (v : V) : toV (e v) = v := e.symm_apply_apply v
  have hev (v : V) : toQ (e v).1 = q v := (hproject (e v)).symm.trans (congrArg q (hE v))
  refine ⟨d, m, by omega, by omega, e, ?_, ?_⟩
  · intro v
    apply e.symm.injective
    change toV (e (U v)) = toV ((e v).1, (e v).2 + 1)
    rw [hE]
    calc
      U v = U (toV (e v)) := congrArg U (hE v).symm
      _ = toV ((e v).1, (e v).2 + 1) :=
        (iterate_zmod_succ (U : V → V) ((A : V → V)^[(e v).1.val] x)
          m (hPeriod (e v).1.val) (e v).2).symm
  · intro v
    apply hQ.injective
    calc
      toQ (e (A v)).1 = q (A v) := hev (A v)
      _ = aq (q v) := (hqA v).symm
      _ = aq (toQ (e v).1) := congrArg aq (hev v).symm
      _ = toQ ((e v).1 + 1) := (iterate_zmod_succ aq (q x) d rfl (e v).1).symm

end OMA.R_arxiv_2509_13432_R1_H2_R1

#print axioms OMA.R_arxiv_2509_13432_R1_H2_R1.orbitChart
