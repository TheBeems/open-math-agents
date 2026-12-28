import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @TheBeems

namespace FaberR274
open Equiv Equiv.Perm

theorem odd_midpoint_invariant_legal_pair
    {X:Type*} (E:X→X→Prop) (p q a b:Perm X)
    (hpq:∀x,p x≠q x) (hab:∀x,a x≠b x)
    (hE:∀x y,E x y↔y=p x∨y=q x)
    (hE':∀x y,E x y↔y=a x∨y=b x)
    (r s:ℕ) (hpow:(p⁻¹*q)^r=1) (hs:s+s=r+1) :
    a*(a⁻¹*b)^s=p*(p⁻¹*q)^s := by
  classical
  let d:=p⁻¹*q
  let e:=a⁻¹*b
  have hd(x:X):p (d x)=q x:=by change p (p.symm (q x))=q x;simp
  have hdi(x:X):q (d⁻¹ x)=p x:=by change q (q.symm (p x))=p x;simp
  have hdn(x:X):d x≠x:=by intro h;exact hpq x ((congrArg p h).symm.trans (hd x))
  let f(x:X):Prop:=a x=q x
  have hpairs(x:X):(a x=p x∧b x=q x)∨(a x=q x∧b x=p x):=by
    have ha: a x=p x∨a x=q x:=(hE _ _).mp ((hE' _ _).mpr (Or.inl rfl))
    have hb: b x=p x∨b x=q x:=(hE _ _).mp ((hE' _ _).mpr (Or.inr rfl))
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact (hab x (ha.trans hb.symm)).elim
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact (hab x (ha.trans hb.symm)).elim
  have h0(x:X)(h:¬f x):a x=p x∧b x=q x:=by
    rcases hpairs x with h'|h'
    · exact h'
    · exact (h h'.1).elim
  have h1(x:X)(h:f x):a x=q x∧b x=p x:=by
    rcases hpairs x with h'|h'
    · exact (hpq x (h'.1.symm.trans h)).elim
    · exact h'
  have hflag(x:X):f (d x)↔f x:=by
    constructor
    · intro he
      by_contra hf
      have h:b x=b (d x):=((h0 x hf).2.trans (hd x).symm).trans (h1 _ he).2.symm
      exact hdn x (b.injective h).symm
    · intro hf
      by_contra he
      have h:a x=a (d x):=((h1 x hf).1.trans (hd x).symm).trans (h0 _ he).1.symm
      exact hdn x (a.injective h).symm
  have hflagInv (x:X):f (d⁻¹ x)↔f x:=by
    have h:=hflag (d⁻¹ x)
    rw [show d (d⁻¹ x)=x from d.apply_symm_apply x] at h
    exact h.symm
  have heApply(x:X): e x=if f x then d⁻¹ x else d x:=by
    by_cases hf:f x
    · rw [if_pos hf]
      apply a.injective
      change a (a.symm (b x))=a (d⁻¹ x)
      rw [a.apply_symm_apply,(h1 x hf).2,(h1 _ ((hflagInv x).mpr hf)).1,hdi]
    · rw [if_neg hf]
      apply a.injective
      change a (a.symm (b x))=a (d x)
      rw [a.apply_symm_apply,(h0 x hf).2,(h0 _ (fun hh=>hf ((hflag x).mp hh))).1,hd]
  have heFlag(x:X):f (e x)↔f x:=by
    rw [heApply]
    by_cases he:f x
    · rw [if_pos he]
      exact hflagInv x
    · rw [if_neg he]
      exact hflag x
  have hePow(n:ℕ)(x:X):(e^n) x=if f x then ((d⁻¹)^n) x else (d^n) x:=by
    induction n generalizing x with
    | zero=>simp
    | succ n ih =>
      rw [pow_succ,mul_apply,ih,heFlag,heApply]
      by_cases he:f x <;> simp [he,pow_succ,mul_apply]
  have hfPow(n:ℕ)(x:X):f ((d^n) x)↔f x:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ',mul_apply,hflag,ih]
  have hfInvPow(n:ℕ)(x:X):f (((d⁻¹)^n) x)↔f x:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ',mul_apply,hflagInv,ih]
  have hds:d^s*d^s=d:=by rw [←pow_add,hs,pow_succ,hpow,one_mul]
  have hrev:q*(d⁻¹)^s=p*d^s:=by
    apply mul_right_cancel (b:=d^s)
    rw [mul_assoc,inv_pow,inv_mul_cancel,mul_one,mul_assoc,hds]
    change q=p*(p⁻¹*q)
    simp
  apply Equiv.ext
  intro x
  change a ((e^s) x)=p ((d^s) x)
  rw [hePow]
  by_cases hf:f x
  · rw [if_pos hf,(h1 _ ((hfInvPow s x).mpr hf)).1]
    exact congrArg (fun g:Perm X=>g x) hrev
  · rw [if_neg hf,(h0 _ (fun h=>hf ((hfPow s x).mp h))).1]

theorem odd_midpoint_commutes_automorphism
    {X:Type*} (E:X→X→Prop) (p q g:Perm X)
    (hpq:∀x,p x≠q x) (hE:∀x y,E x y↔y=p x∨y=q x)
    (hg:∀x y,E x y↔E (g x) (g y))
    (r s:ℕ) (hpow:(p⁻¹*q)^r=1) (hs:s+s=r+1) :
    Commute g (p*(p⁻¹*q)^s) := by
  let a:Perm X:=MulAut.conj g p
  let b:Perm X:=MulAut.conj g q
  have ha(x:X):a x=g (p (g.symm x)):=rfl
  have hb(x:X):b x=g (q (g.symm x)):=rfl
  have hab(x:X):a x≠b x:=by rw [ha,hb];exact fun h=>hpq _ (g.injective h)
  have hE'(x y:X):E x y↔y=a x∨y=b x:=by
    rw [ha,hb]
    have he:=hg (g.symm x) (g.symm y)
    rw [g.apply_symm_apply,g.apply_symm_apply] at he
    rw [←he,hE]
    constructor
    · rintro (h|h)
      · left;rw [←h,g.apply_symm_apply]
      · right;rw [←h,g.apply_symm_apply]
    · rintro (h|h)
      · left;rw [h,g.symm_apply_apply]
      · right;rw [h,g.symm_apply_apply]
  have h:=odd_midpoint_invariant_legal_pair E p q a b hpq hab hE hE' r s hpow hs
  have hconj:MulAut.conj g (p*(p⁻¹*q)^s)=p*(p⁻¹*q)^s:=by
    rw [map_mul,map_pow,map_mul,map_inv]
    exact h
  change g*(p*(p⁻¹*q)^s)=(p*(p⁻¹*q)^s)*g
  have h' := congrArg (fun t:Perm X=>t*g) hconj
  simpa [MulAut.conj_apply,mul_assoc] using h'

end FaberR274

namespace FaberR287
open Equiv Equiv.Perm Subgroup

/-- Every midpoint conjugate is a preserved undirected signed color. -/
theorem midpoint_conjugate_color
    {X : Type*} (M d g : Perm X) (hgM : Commute g M)
    (hgD : ∀ x : X, g (d x) = d (g x) ∨ g (d x) = d⁻¹ (g x))
    (j : ℤ) (x : X) :
    let t := M^j*d*(M^j)⁻¹
    g (t x) = t (g x) ∨ g (t x) = t⁻¹ (g x) := by
  let f : Perm X := M^j*d*(M^j)⁻¹
  have hM := hgM.zpow_right j
  have hi := hM.inv_right
  have h1(z:X):g ((M^j) z)=(M^j) (g z):=congrArg (fun u:Perm X=>u z) hM.eq
  have h2(z:X):g ((M^j)⁻¹ z)=(M^j)⁻¹ (g z):=congrArg (fun u:Perm X=>u z) hi.eq
  change g ((M^j) (d ((M^j)⁻¹ x)))=(M^j) (d ((M^j)⁻¹ (g x)))∨
    g ((M^j) (d ((M^j)⁻¹ x)))=f⁻¹ (g x)
  rw [h1]
  rcases hgD ((M^j)⁻¹ x) with h|h
  · left;rw [h,h2]
  · right;rw [h,h2]
    simp only [f,mul_inv_rev,inv_inv,mul_apply]

/-- The inverse of a signed color has the same signed color. -/
theorem signed_inverse_color
    {X : Type*} (d g : Perm X)
    (h : ∀ x : X, g (d x)=d (g x)∨g (d x)=d⁻¹ (g x)) (x : X) :
    g (d⁻¹ x)=d⁻¹ (g x)∨g (d⁻¹ x)=d (g x) := by
  obtain h1|h2 := h (d⁻¹ x)
  · left
    change g (d.symm x)=d.symm (g x)
    apply d.injective
    have hh : g x=d (g (d.symm x)) := by simpa using h1
    rw [←hh,d.apply_symm_apply]
  · right
    change g (d.symm x)=d (g x)
    have hh : g x=d.symm (g (d.symm x)) := by simpa using h2
    rw [hh,d.apply_symm_apply]

theorem signed_preserves_mul {X:Type*} (S:Set (Perm X)) (g h:Perm X)
    (hg:∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))(hh:∀ t∈S,∀x:X,h (t x)=t (h x)∨h (t x)=t⁻¹ (h x)):∀ t∈S,∀x:X,(g*h) (t x)=t ((g*h) x)∨(g*h) (t x)=t⁻¹ ((g*h) x):=by
  intro t ht x
  change g (h (t x))=t (g (h x))∨g (h (t x))=t⁻¹ (g (h x))
  rcases hh t ht x with h1|h1
  · rw [h1];exact hg t ht (h x)
  · rw [h1]
    exact (signed_inverse_color t g (hg t ht) (h x)).elim Or.inr Or.inl

/-- Full reversible signed palette-preserving permutation group.
The inverse condition is explicit so closure needs no oddness assumption. -/
theorem exists_signed_palette_group {X:Type*}(S:Set (Perm X)):
    ∃ T:Subgroup (Perm X),∀g:Perm X,g∈T↔(∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))∧(∀ t∈S,∀x:X,(g⁻¹) (t x)=t ((g⁻¹) x)∨(g⁻¹) (t x)=t⁻¹ ((g⁻¹) x)):=by
  let T:Subgroup (Perm X):={
    carrier:={g | (∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))∧(∀ t∈S,∀x:X,(g⁻¹) (t x)=t ((g⁻¹) x)∨(g⁻¹) (t x)=t⁻¹ ((g⁻¹) x))}
    one_mem':=by constructor <;> intro t ht x <;> left <;> simp
    mul_mem':=by
      intro g h hg hh
      exact ⟨signed_preserves_mul S g h hg.1 hh.1,by
        rw [mul_inv_rev];exact signed_preserves_mul S h⁻¹ g⁻¹ hh.2 hg.2⟩
    inv_mem':=by
      intro g hg
      exact ⟨hg.2,by simpa only [inv_inv] using hg.1⟩ }
  exact ⟨T,fun _=>Iff.rfl⟩

theorem midpoint_palette_color {X:Type*}(M d g:Perm X)(hgM:Commute g M)
    (hgD:∀x:X,g (d x)=d (g x)∨g (d x)=d⁻¹ (g x)):
    ∀ t∈Set.range (fun j:ℤ=>M^j*d*(M^j)⁻¹),∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x):=by
  rintro t ⟨j,rfl⟩ x
  exact midpoint_conjugate_color M d g hgM hgD j x

end FaberR287

namespace FaberR287
open Equiv Equiv.Perm Subgroup MulAction

theorem odd_signed_palette_fixer_trivial {X:Type*}(S:Set (Perm X))
    (htr:∀x y:X,∃k:closure S,k.val x=y)
    (g:Perm X)(r:ℕ)(hr:Odd r)(hpow:g^r=1)
    (hcol:∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))(x0:X)(h0:g x0=x0):g=1:=by
  have hlocal(t:Perm X)(ht:t∈S)(x:X)(hx:g x=x):
      g (t x)=t x ∧ g (t⁻¹ x)=t⁻¹ x :=by
    have h1:=hcol t ht x
    have h2:=signed_inverse_color t g (hcol t ht) x
    rw [hx] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact ⟨h1,h2⟩
    · have he:t x=t⁻¹ x:=g.injective (h1.trans h2.symm)
      exact ⟨h1,h2.trans he⟩
    · have he:t x=t⁻¹ x:=g.injective (h1.trans h2.symm)
      exact ⟨h1.trans he.symm,h2⟩
    · have hsq:(g^2) (t x)=t x:=by rw [pow_two,mul_apply,h1,h2]
      obtain ⟨m,hm⟩:=hr
      have hh:(g^r) (t x)=t x:=by rw [hpow];rfl
      rw [show r=1+2*m by omega,pow_add,pow_one,pow_mul,mul_apply,Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hsq m] at hh
      exact ⟨hh,h2.trans (hh.symm.trans h1)⟩
  let Q:Subgroup (Perm X):={
    carrier:={a|∀x:X,g x=x↔g (a x)=a x}
    one_mem':=by intro x;rfl
    mul_mem':=by intro a b ha hb x;exact (hb x).trans (ha (b x))
    inv_mem':=by
      intro a ha x
      have hh:=ha (a.symm x)
      change (g (a.symm x)=a.symm x↔g (a (a.symm x))=a (a.symm x)) at hh
      rw [a.apply_symm_apply] at hh
      exact hh.symm }
  have hSQ:closure S≤Q:=by
    apply (closure_le Q).mpr
    intro t ht x
    exact ⟨fun hx=>(hlocal t ht x hx).1,fun hy=>by
      have hh: g (t⁻¹ (t x))=t⁻¹ (t x):=(hlocal t ht (t x) hy).2
      change g (t.symm (t x))=t.symm (t x) at hh
      rwa [t.symm_apply_apply] at hh⟩
  ext x
  obtain ⟨k,hk⟩:=htr x0 x
  have he:∀y:X,g y=y↔g (k.val y)=k.val y:=hSQ k.property
  exact hk ▸ (he x0).mp h0

theorem signed_palette_point_two_group {X:Type*}[Finite X]
    (S:Set (Perm X))(htr:∀x y:X,∃k:closure S,k.val x=y)(T:Subgroup (Perm X))
    (hcol:∀g:T,∀ t∈S,∀x:X,g.val (t x)=t (g.val x)∨g.val (t x)=t⁻¹ (g.val x))(x0:X):IsPGroup 2 (stabilizer T x0):=by
  classical
  let P:=stabilizer T x0
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  apply (isPGroup_iff_card_dvd_pow (p:=2)).2
  refine ⟨Nat.card P,(Nat.dvd_pow_self_iff (Nat.card_pos:0<Nat.card P).ne' (by decide : (2:ℕ)≠0)).mpr ?_⟩
  intro l hl
  obtain ⟨hlp,hld,_⟩:=Nat.mem_primeFactors.mp hl
  have he:l=2:=by
    by_contra hne
    obtain ⟨g,hg⟩:=exists_prime_orderOf_dvd_card' l (hp:=⟨hlp⟩) hld
    let f:Perm X:=g.val.val
    have hpow:f^l=1:=by
      have hh:=congrArg (fun z:P=>z.val.val) (show g^l=1 by rw [←hg,pow_orderOf_eq_one])
      simpa only [f,Subgroup.coe_pow,Subgroup.coe_one] using hh
    have h1:f x0=x0:=g.property
    have hg1:f=1:=odd_signed_palette_fixer_trivial S htr f l (hlp.odd_of_ne_two hne) hpow (hcol g.val) x0 h1
    have he:g=1:=Subtype.ext (Subtype.ext hg1)
    exact hlp.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr he))
  subst l
  exact Nat.mem_primeFactors.mpr ⟨by decide,dvd_rfl,by decide⟩

/-- Every transitive subgroup of the same signed palette action
has index a power of two, whether or not its order is odd. -/
theorem transitive_signed_palette_index_two {X:Type*}[Finite X][Nonempty X]
    (S:Set (Perm X))(htr:∀x y:X,∃k:closure S,k.val x=y)
    (T B:Subgroup (Perm X))(hBT:B≤T)
    (hcol:∀g:T,∀ t∈S,∀x:X,g.val (t x)=t (g.val x)∨g.val (t x)=t⁻¹ (g.val x))
    (hB:∀x y:X,∃g:B,g.val x=y):
    ∃a:ℕ,(B.subgroupOf T).index=2^a:=by
  classical
  let x:=Classical.choice (inferInstance:Nonempty X)
  let A:=B.subgroupOf T
  let P:=stabilizer T x
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype T:=Fintype.ofFinite _
  letI:Fintype B:=Fintype.ofFinite _
  letI:MulAction.IsPretransitive T X:=⟨fun u v=>by
    obtain ⟨g,hg⟩:=hB u v;exact ⟨⟨g.val,hBT g.property⟩,hg⟩⟩
  letI:MulAction.IsPretransitive B X:=⟨hB⟩
  have hcardOrbit (C:Subgroup (Perm X)) [MulAction.IsPretransitive C X]:
      Nat.card (orbit C x)=Nat.card X:=by
    rw [orbit_eq_univ];exact Nat.card_congr (Equiv.Set.univ X)
  letI:Fintype P:=Fintype.ofFinite _
  letI:Fintype (stabilizer B x):=Fintype.ofFinite _
  letI:Fintype (orbit T x):=Fintype.ofFinite _
  letI:Fintype (orbit B x):=Fintype.ofFinite _
  have hT:Nat.card X*Nat.card P=Nat.card T:=by
    have h:=card_orbit_mul_card_stabilizer_eq_card_group (G:=T) x
    simp only [←Nat.card_eq_fintype_card] at h;rw [hcardOrbit T] at h;exact h
  have hb:Nat.card X*Nat.card (stabilizer B x)=Nat.card B:=by
    have h:=card_orbit_mul_card_stabilizer_eq_card_group (G:=B) x
    simp only [←Nat.card_eq_fintype_card] at h;rw [hcardOrbit B] at h;exact h
  have hc:=A.card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe hBT).toEquiv,←hb,←hT,mul_assoc] at hc
  have hdiv:A.index∣Nat.card P:=⟨Nat.card (stabilizer B x),by
    have he:=Nat.eq_of_mul_eq_mul_left Nat.card_pos hc
    exact he.symm.trans (Nat.mul_comm _ _)⟩
  have hP:=signed_palette_point_two_group S htr T hcol x
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  obtain ⟨k,hk⟩:=hP.exists_card_eq
  obtain ⟨a,ha,he⟩:=Nat.dvd_prime_pow (by decide:Nat.Prime 2) |>.mp (hk ▸ hdiv)
  exact ⟨a,he⟩


end FaberR287

namespace FaberR287
open Equiv Equiv.Perm Subgroup

/-- Inverse chart of a regular permutation group. -/
theorem regular_inverse_chart {X : Type*} (K : Subgroup (Perm X)) (x0 : X)
    (htrans : ∀ y : X, ∃ k : K, k.val x0 = y)
    (hfree : ∀ k : K, k.val x0 = x0 → k = 1) :
    ∃ e : K ≃ X, ∀ a b : K, e (a*b) = b.val.symm (e a) := by
  let f : K → X := fun a => a.val.symm x0
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have he : (b*a⁻¹ : K).val x0 = x0 := by
        change b.val (a.val.symm x0) = x0
        change a.val.symm x0 = b.val.symm x0 at h
        rw [h,b.val.apply_symm_apply]
      exact mul_inv_eq_one.mp (hfree _ he) |>.symm
    · intro x
      obtain ⟨a,ha⟩ := htrans x
      exact ⟨a⁻¹,ha⟩
  let e := Equiv.ofBijective f hf
  exact ⟨e,fun a b=>rfl⟩

/-- The centralizer of a regular action is itself regular, via
explicit opposite left translations in inverse coordinates. -/
theorem regular_action_centralizer_regular {X:Type*}[Nonempty X]
    (K:Subgroup (Perm X))(htr:∀x y:X,∃k:K,k.val x=y)
    (hfree:∀k:K,∀x:X,k.val x=x→ k=1):
    let L:=centralizer (K:Set (Perm X));
    (∀x y:X,∃g:L,g.val x=y)∧(∀g:L,∀x:X,g.val x=x→ g=1):=by
  let L:=centralizer (K:Set (Perm X))
  let x0:=Classical.choice (inferInstance:Nonempty X)
  obtain ⟨e,he⟩:=regular_inverse_chart K x0 (htr x0) (fun k=>hfree k x0)
  change (∀x y:X,∃g:L,g.val x=y)∧(∀g:L,∀x:X,g.val x=x→ g=1)
  constructor
  · intro x y
    let z:=e.symm y*(e.symm x)⁻¹
    let g:Perm X:=(e.symm.trans (Equiv.mulLeft z)).trans e
    have hge(a:K):g (e a)=e (z*a):=by simp [g]
    have hg:g∈L:=by
      apply mem_centralizer_iff.mpr
      intro k hk
      let b:K:=⟨k,hk⟩
      ext u
      obtain ⟨a,rfl⟩:=e.surjective u
      have hb(a:K):k (e a)=e (a*b⁻¹):=(he a b⁻¹).symm
      change k (g (e a))=g (k (e a))
      rw [hge,hb,hb,hge,mul_assoc]
    refine ⟨⟨g,hg⟩,?_⟩
    change g x=y
    have hx:=hge (e.symm x)
    simpa [z,mul_assoc] using hx
  · intro g x hx
    apply Subtype.ext
    ext y
    obtain ⟨k,hk⟩:=htr x y
    have h:=congrArg (fun f:Perm X=>f x) ((mem_centralizer_iff.mp g.property) k.val k.property)
    change k.val (g.val x)=g.val (k.val x) at h
    rw [hx,hk] at h
    exact h.symm

theorem palette_centralizer_le {X:Type*}(S:Set (Perm X))(T:Subgroup (Perm X))
    (hT:∀g:Perm X,g∈T↔(∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))∧(∀ t∈S,∀x:X,(g⁻¹) (t x)=t ((g⁻¹) x)∨(g⁻¹) (t x)=t⁻¹ ((g⁻¹) x))):
    centralizer (closure S:Set (Perm X))≤T:=by
  intro g hg
  have col(h:Perm X)(hh:h∈centralizer (closure S:Set (Perm X))):∀ t∈S,∀x:X,h (t x)=t (h x)∨h (t x)=t⁻¹ (h x):=by
    intro t ht x
    left
    exact (congrArg (fun f:Perm X=>f x) ((mem_centralizer_iff.mp hh) t (subset_closure ht))).symm
  exact (hT g).mpr ⟨col g hg,col g⁻¹ ((centralizer (closure S:Set (Perm X))).inv_mem hg)⟩

/-- A regular direction group gives the opposite Hall subgroup of
the same actual signed palette group, with no normality of the
color graph assumed. -/
theorem regular_palette_opposite_hall {X:Type*}[Finite X][Nonempty X]
    (S:Set (Perm X))(htr:∀x y:X,∃k:closure S,k.val x=y)
    (hfree:∀k:closure S,∀x:X,k.val x=x→ k=1)
    (T:Subgroup (Perm X))(hT:∀g:Perm X,g∈T↔(∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))∧(∀ t∈S,∀x:X,(g⁻¹) (t x)=t ((g⁻¹) x)∨(g⁻¹) (t x)=t⁻¹ ((g⁻¹) x))):
    let L:=centralizer (closure S:Set (Perm X))
    L≤T ∧ Nat.card L=Nat.card X ∧ ∃a:ℕ,(L.subgroupOf T).index=2^a:=by
  let L:=centralizer (closure S:Set (Perm X))
  have hLT:L≤T:=palette_centralizer_le S T hT
  obtain ⟨hLtr,hLfree⟩:=regular_action_centralizer_regular (closure S) htr hfree
  let x:=Classical.choice (inferInstance:Nonempty X)
  have hBij:Function.Bijective (fun g:L=>g.val x):=by
    constructor
    · intro a b he
      change a.val x=b.val x at he
      have hh:(b⁻¹*a:L).val x=x:=by
        change b.val.symm (a.val x)=x
        rw [he,b.val.symm_apply_apply]
      exact inv_mul_eq_one.mp (hLfree _ _ hh) |>.symm
    · exact hLtr x
  have hcard:Nat.card L=Nat.card X:=Nat.card_congr (Equiv.ofBijective _ hBij)
  exact ⟨hLT,hcard,transitive_signed_palette_index_two S htr T L hLT (fun g=>((hT g.val).mp g.property).1) hLtr⟩


end FaberR287

namespace FaberR287
open Equiv Equiv.Perm Subgroup FaberR274

/-- Tail direction as a signed graph-intrinsic adjacency. -/
theorem actual_graph_tail_color {X:Type*}(E:X→X→Prop)(p q g:Perm X)
    (hpq:∀x,p x≠q x)(hE:∀x y,E x y↔y=p x∨y=q x)
    (hg:∀x y,E x y↔E (g x) (g y))(x:X):
    let d:=p⁻¹*q
    g (d x)=d (g x)∨g (d x)=d⁻¹ (g x):=by
  let d:=p⁻¹*q
  have hd:p (d x)=q x:=by change p (p.symm (q x))=q x;simp
  have hdne:d x≠x:=by intro he;rw [he] at hd;exact hpq x hd
  have hne:g (d x)≠g x:=fun he=>hdne (g.injective he)
  have ha:E (g x) (g (q x)):=(hg _ _).mp ((hE _ _).mpr (Or.inr rfl))
  have hb:E (g (d x)) (g (q x)):=(hg _ _).mp ((hE _ _).mpr (Or.inl hd.symm))
  rcases (hE _ _).mp ha with ha|ha <;> rcases (hE _ _).mp hb with hb|hb
  · exact (hne (p.injective (hb.symm.trans ha))).elim
  · right
    apply q.injective
    change q (g (d x))=q (q.symm (p (g x)))
    rw [q.apply_symm_apply,←ha,hb]
  · left
    apply p.injective
    change p (g (d x))=p (p.symm (q (g x)))
    rw [p.apply_symm_apply,←ha,hb]
  · exact (hne (q.injective (hb.symm.trans ha))).elim

theorem actual_binary_automorphism_in_palette {X:Type*}(E:X→X→Prop)(p q g:Perm X)
    (hpq:∀x,p x≠q x)(hE:∀x y,E x y↔y=p x∨y=q x)
    (hg:∀x y,E x y↔E (g x) (g y))(r s:ℕ)(hpow:(p⁻¹*q)^r=1)(hs:s+s=r+1):
    let S:=Set.range (fun j:ℤ=>(p*(p⁻¹*q)^s)^j*(p⁻¹*q)*((p*(p⁻¹*q)^s)^j)⁻¹);
    (∀ t∈S,∀x:X,g (t x)=t (g x)∨g (t x)=t⁻¹ (g x))∧(∀ t∈S,∀x:X,(g⁻¹) (t x)=t ((g⁻¹) x)∨(g⁻¹) (t x)=t⁻¹ ((g⁻¹) x)):=by
  let S:=Set.range (fun j:ℤ=>(p*(p⁻¹*q)^s)^j*(p⁻¹*q)*((p*(p⁻¹*q)^s)^j)⁻¹)
  have hcol(h:Perm X)(hh:∀x y,E x y↔E (h x) (h y)):
      ∀ t∈S,∀x:X,h (t x)=t (h x)∨h (t x)=t⁻¹ (h x):=
    midpoint_palette_color _ _ h
      (odd_midpoint_commutes_automorphism E p q h hpq hE hh r s hpow hs)
      (actual_graph_tail_color E p q h hpq hE hh)
  refine ⟨hcol g hg,hcol g⁻¹ ?_⟩
  intro x y
  have hh:=hg (g.symm x) (g.symm y)
  change E x y ↔ E (g.symm x) (g.symm y)
  simpa only [g.apply_symm_apply] using hh.symm

end FaberR287


namespace FaberR292
universe u v

theorem rigidIndex_surjective {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (h : ((∀ H : Subgroup G, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup G, H.Normal → Odd H.index → H = ⊤))) :
    ((∀ H : Subgroup G', (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup G', H.Normal → Odd H.index → H = ⊤)) := by
  constructor
  · intro B hB
    have hc : (∃ a : ℕ, ((B.comap f)).index = 2^a) := by
      obtain ⟨a,ha⟩ := hB
      exact ⟨a,(B.index_comap_of_surjective hf).trans ha⟩
    have he := h.1 (B.comap f) hc
    have hh := congrArg (fun H : Subgroup G => H.map f) he
    rw [Subgroup.map_comap_eq_self_of_surjective hf B, Subgroup.map_top_of_surjective f hf] at hh
    exact hh
  · intro B hBN ho
    letI : B.Normal := hBN
    have hc : Odd (B.comap f).index := by
      rw [B.index_comap_of_surjective hf]
      exact ho
    have he := h.2 (B.comap f) inferInstance hc
    have hh := congrArg (fun H : Subgroup G => H.map f) he
    rw [Subgroup.map_comap_eq_self_of_surjective hf B, Subgroup.map_top_of_surjective f hf] at hh
    exact hh

theorem rigidIndex_odd_subsingleton {G : Type*} [Group G] [Finite G]
    (h : ((∀ H : Subgroup G, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup G, H.Normal → Odd H.index → H = ⊤))) (ho : Odd (Nat.card G)) : Subsingleton G := by
  have hb := h.2 ⊥ inferInstance (by simpa only [Subgroup.index_bot] using ho)
  exact ⟨fun x y => by
    have hx : x ∈ (⊥ : Subgroup G) := hb.symm ▸ Subgroup.mem_top x
    have hy : y ∈ (⊥ : Subgroup G) := hb.symm ▸ Subgroup.mem_top y
    exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩

theorem index_subgroupOf_normal_dvd {G : Type*} [Group G] [Finite G]
    (B N : Subgroup G) [N.Normal] : (B.subgroupOf N).index ∣ B.index := by
  have hN := Subgroup.relIndex_mul_index (show N ≤ B ⊔ N from le_sup_right)
  rw [Subgroup.relIndex_sup_right B N] at hN
  have hB := Subgroup.relIndex_mul_index (show B ⊓ N ≤ N from inf_le_right)
  have hB' := Subgroup.relIndex_mul_index (show B ⊓ N ≤ B from inf_le_left)
  rw [Subgroup.inf_relIndex_right B N] at hB
  rw [Subgroup.inf_relIndex_left B N] at hB'
  have hr : N.relIndex B * (B.relIndex N * (B ⊔ N).index) =
      N.relIndex B * B.index := by
    calc
      _ = B.relIndex N * (N.relIndex B * (B ⊔ N).index) := by ac_rfl
      _ = B.relIndex N * N.index := by rw [hN]
      _ = (B ⊓ N).index := hB
      _ = N.relIndex B * B.index := hB'.symm
  have hp : 0 < N.relIndex B :=
    Nat.zero_lt_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  exact ⟨(B ⊔ N).index, (Nat.mul_left_cancel hp hr).symm⟩

theorem twoIndex_subgroupOf_normal {G : Type*} [Group G] [Finite G]
    (B N : Subgroup G) [N.Normal] (hB : (∃ a : ℕ, (B).index = 2^a)) :
    (∃ a : ℕ, ((B.subgroupOf N)).index = 2^a) := by
  obtain ⟨a, ha⟩ := hB
  have hd := index_subgroupOf_normal_dvd B N
  rw [ha] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

theorem twoIndex_map_surj {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (H : Subgroup G)
    (hH : (∃ a : ℕ, (H).index = 2^a)) : (∃ a : ℕ, ((H.map f)).index = 2^a) := by
  obtain ⟨a, ha⟩ := hH
  have hd := H.index_map_dvd hf
  rw [ha] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

theorem oddHall_restrict_normal {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (h : (∃ H : Subgroup G, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a))) : (∃ H : Subgroup N, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) := by
  obtain ⟨H, ho, hi⟩ := h
  exact ⟨H.subgroupOf N,
    ho.of_dvd_nat (Subgroup.card_comap_dvd_of_injective H N.subtype N.subtype_injective),
    twoIndex_subgroupOf_normal H N hi⟩

theorem oddHall_map_surjective {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (h : (∃ H : Subgroup G, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a))) :
    (∃ H : Subgroup G', Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) := by
  obtain ⟨H,ho,hi⟩ := h
  exact ⟨H.map f, ho.of_dvd_nat (H.card_map_dvd f), twoIndex_map_surj f hf H hi⟩

theorem subgroup_card_lt {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (hnt : N ≠ ⊤) : Nat.card N < Nat.card G := by
  rw [← N.index_mul_card]
  exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hnt)

theorem quotient_card_lt {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (hn0 : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  change N.index < Nat.card G
  rw [← N.index_mul_card]
  exact lt_mul_of_one_lt_right
    (Nat.zero_lt_of_ne_zero (Subgroup.index_ne_zero_of_finite))
    ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn0)

/-- The finite-simple base suffices to exclude every rigid-index subgroup of
2-power index in any finite group with odd Hall. This requires neither odd
Hall inheritance, conjugacy, Schur–Zassenhaus, nor odd-order solvability.
Proof only uses normal restriction and image of an odd Hall witness. -/
theorem rigidIndex_twoIndex_bot_of_simple
    (simple : ∀ (S : Type u) [Group S] [Finite S],
      IsSimpleGroup S → (∃ H : Subgroup S, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) → ∀ B : Subgroup S,
      B ≠ ⊤ → (∃ a : ℕ, (B).index = 2^a) → Odd (Nat.card B)) :
    ∀ (G : Type u) [Group G] [Finite G], (∃ H : Subgroup G, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) →
      ∀ B : Subgroup G, (∃ a : ℕ, (B).index = 2^a) → ((∀ H : Subgroup B, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup B, H.Normal → Odd H.index → H = ⊤)) → B = ⊥ := by
  classical
  have aux : ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G],
      Nat.card G = n → (∃ H : Subgroup G, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) →
      ∀ B : Subgroup G, (∃ a : ℕ, (B).index = 2^a) → ((∀ H : Subgroup B, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup B, H.Normal → Odd H.index → H = ⊤)) → B = ⊥ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro G _ _ rfl hhall B hB hRigid
      by_cases hsub : Subsingleton G
      · letI := hsub
        exact Subgroup.eq_bot_of_subsingleton B
      haveI : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hbtop : B = ⊤
      · have hf : Function.Surjective B.subtype :=
          fun x => ⟨⟨x,hbtop.symm ▸ Subgroup.mem_top x⟩,rfl⟩
        have hRG := rigidIndex_surjective B.subtype hf hRigid
        obtain ⟨L,ho,hi⟩ := hhall
        have hL := hRG.1 L hi
        have hoG : Odd (Nat.card G) := by
          have hc := L.card_mul_index
          have hiL : L.index = 1 := by rw [hL, Subgroup.index_top]
          rw [hiL, mul_one] at hc
          exact hc ▸ ho
        letI := rigidIndex_odd_subsingleton hRG hoG
        exact Subgroup.eq_bot_of_subsingleton B
      by_cases hs : IsSimpleGroup G
      · letI := rigidIndex_odd_subsingleton hRigid (simple G hs hhall B hbtop hB)
        exact Subgroup.eq_bot_of_subsingleton B
      have hN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hn
        apply hs
        constructor
        intro N h
        by_cases hb : N = ⊥
        · exact Or.inl hb
        · exact Or.inr (hn N h hb)
      obtain ⟨N,hN,hn0,hnt⟩ := hN
      letI : N.Normal := hN
      let q : G →* G ⧸ N := QuotientGroup.mk' N
      have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
      let Bq : Subgroup (G ⧸ N) := B.map q
      let f : B →* Bq := q.subgroupMap B
      have hf : Function.Surjective f := q.subgroupMap_surjective B
      have hBq : Bq = ⊥ :=
        ih (Nat.card (G ⧸ N)) (quotient_card_lt N hn0)
          (G ⧸ N) rfl (oddHall_map_surjective q hq hhall) Bq
          (twoIndex_map_surj q hq B hB) (rigidIndex_surjective f hf hRigid)
      have hBN : B ≤ N := by
        have hh := (Subgroup.map_eq_bot_iff (f := q) B).mp hBq
        rwa [show q.ker = N from QuotientGroup.ker_mk' N] at hh
      let e : B.subgroupOf N ≃* B := Subgroup.subgroupOfEquivOfLe hBN
      have hb : B.subgroupOf N = ⊥ :=
        ih (Nat.card N) (subgroup_card_lt N hnt) N rfl
          (oddHall_restrict_normal N hhall) (B.subgroupOf N)
          (twoIndex_subgroupOf_normal B N hB)
          (rigidIndex_surjective e.symm.toMonoidHom e.symm.surjective hRigid)
      have hh := congrArg (fun H : Subgroup N => H.map N.subtype) hb
      rwa [Subgroup.map_subgroupOf_eq_of_le hBN, Subgroup.map_bot] at hh
  intro G _ _ hG B hB hR
  exact aux (Nat.card G) G rfl hG B hB hR

end FaberR292

-- Append after R292 rigid-index core, or import its checked module.
namespace FaberR292
open MulAction

/-- In an odd finite transitive action with 2-group point stabilizers,
a subgroup of 2-power index is still transitive. This is the precise
minimality application, not a Hall existence assumption. -/
theorem twoIndex_preserves_transitive {G X : Type*}
    [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    (x : X) (hodd : Odd (Nat.card X))
    (hP : IsPGroup 2 (stabilizer G x))
    (C : Subgroup G) (hC : (∃ a : ℕ, (C).index = 2^a)) :
    IsPretransitive C X := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype (orbit G x) := Fintype.ofFinite _
  letI : Fintype (orbit C x) := Fintype.ofFinite _
  letI : Fintype (stabilizer G x) := Fintype.ofFinite _
  letI : Fintype (stabilizer C x) := Fintype.ofFinite _
  have hoG : Nat.card (orbit G x) = Nat.card X := by
    rw [orbit_eq_univ]
    exact Nat.card_congr (Equiv.Set.univ X)
  have hG := card_orbit_mul_card_stabilizer_eq_card_group (G := G) x
  simp only [← Nat.card_eq_fintype_card] at hG
  rw [hoG] at hG
  have hCG := card_orbit_mul_card_stabilizer_eq_card_group (G := C) x
  simp only [← Nat.card_eq_fintype_card] at hCG
  have hQ : IsPGroup 2 (stabilizer C x) := by
    change IsPGroup 2 ((stabilizer G x).comap C.subtype)
    exact hP.comap_subtype
  obtain ⟨r,hr⟩ := hP.exists_card_eq
  obtain ⟨s,hs⟩ := hQ.exists_card_eq
  obtain ⟨a,ha⟩ := hC
  have he : Nat.card (orbit C x) * 2^(s+a) = Nat.card X * 2^r := by
    rw [pow_add, ← mul_assoc, ← hs, hCG, ← ha, C.card_mul_index, ← hr]
    exact hG.symm
  have hd : Nat.card X ∣ Nat.card (orbit C x) * 2^(s+a) := ⟨2^r,he⟩
  have hd' : Nat.card X ∣ Nat.card (orbit C x) :=
    (hodd.coprime_two_right.pow_right (s+a)).dvd_of_dvd_mul_right hd
  letI : Nonempty (orbit C x) := ⟨⟨x,mem_orbit_self x⟩⟩
  have hle : Nat.card (orbit C x) ≤ Nat.card X :=
    Nat.card_le_card_of_injective (fun y : orbit C x => y.val) Subtype.val_injective
  have heq : Nat.card (orbit C x) = Nat.card X :=
    Nat.le_antisymm hle (Nat.le_of_dvd Nat.card_pos hd')
  have hbi := (Nat.bijective_iff_injective_and_card
    (fun y : orbit C x => y.val)).mpr ⟨Subtype.val_injective,heq⟩
  apply (isPretransitive_iff_orbit_eq_univ (G := C) x).mpr
  exact Set.eq_univ_of_forall (fun y => by
    obtain ⟨z,hz⟩ := hbi.surjective y
    exact hz ▸ z.property)

theorem noTwoIndex_of_minimal_transitive {G X : Type*}
    [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    (x : X) (hodd : Odd (Nat.card X)) (hP : IsPGroup 2 (stabilizer G x))
    (hmin : ∀ C : Subgroup G, IsPretransitive C X → C = ⊤) :
    (∀ H : Subgroup G, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) :=
  fun C hC => hmin C (twoIndex_preserves_transitive x hodd hP C hC)

/-- Every odd-index normal subgroup contains an odd power of an arc-swap.
Such a power fixes the swapped arc's base vertex but is nonidentity.
Therefore proper-normal semiregularity alone rules out odd quotient;
no Feit–Thompson or order counts of normal subgroups are needed. -/
theorem noOddQuotient_of_swap {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (x y z : X) (hyz : y ≠ z) (g : G)
    (hx : g • x = x) (hy : g • y = z) (hz : g • z = y)
    (hsemi : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∀ h ∈ N, h • x = x → h = 1) :
    (∀ H : Subgroup G, H.Normal → Odd H.index → H = ⊤) := by
  intro N hN ho
  by_contra hn
  letI : N.Normal := hN
  have hgN : g^N.index ∈ N := N.pow_index_mem g
  have hfixed {t : G} {w : X} (htw : t • w = w) (k : ℕ) :
      t^k • w = w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,ih,htw]
  have hpow1 : g^N.index = 1 := by
    by_cases h0 : N = ⊥
    · apply Subgroup.mem_bot.mp
      rw [← h0]
      exact hgN
    · exact hsemi N hN h0 hn _ hgN (hfixed hx _)
  have htwo : (g^2) • y = y := by rw [pow_two,mul_smul,hy,hz]
  have hh : (g^N.index) • y = y := by rw [hpow1,one_smul]
  obtain ⟨m,hm⟩ := ho
  rw [show N.index = 1+2*m by omega,pow_add,pow_one,pow_mul,mul_smul,
    hfixed htwo m,hy] at hh
  exact hyz hh.symm
end FaberR292


namespace FaberR292
open Equiv Equiv.Perm Subgroup FaberR287 MulAction

theorem odd_regular_pair_impossible_given_simple
    {X:Type}[Finite X][Nonempty X]
    (hsimple:∀(S:Type)[Group S][Finite S],IsSimpleGroup S→(∃ H : Subgroup S, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a))→
      ∀ C:Subgroup S,C≠⊤→(∃ a : ℕ, (C).index = 2^a)→Odd (Nat.card C))
    (E:X→X→Prop)(p q:Perm X)(hpq:∀x,p x≠q x)
    (hE:∀x y,E x y↔y=p x∨y=q x)(hodd:Odd (Nat.card X))
    (B:Subgroup (Perm X))(hB:∀g:B,∀x y,E x y↔E (g.val x) (g.val y))
    (hBtr:∀x y:X,∃g:B,g.val x=y)
    (hmin:∀H:Subgroup (Perm X),H≤B→
      ((∀g:H,∀x y,E x y↔E (g.val x) (g.val y))∧
      (∀x y:X,∃g:H,g.val x=y))→H=B)
    (harc:∀x y z w,E x y→E z w→∃g:B,g.val x=z∧g.val y=w)
    (hsemi:∀N:Subgroup B,N.Normal→N≠⊥→N≠⊤→
      ∀ (g : N) (x : X), (g.val.val x = x) → g = 1):
    let d:=p⁻¹*q;let r:=orderOf d;let M:=p*d^((r+1)/2);
    let K:=closure (Set.range (fun j:ℤ=>M^j*d*(M^j)⁻¹));
    Odd r→¬∀x y:X,∃!k:K,k.val x=y:=by
  classical
  let d:=p⁻¹*q
  let r:=orderOf d
  let s:=(r+1)/2
  let M:=p*d^s
  let S:=Set.range (fun j:ℤ=>M^j*d*(M^j)⁻¹)
  let K:=closure S
  obtain ⟨T,hT⟩:=exists_signed_palette_group S
  let L:=centralizer (K:Set (Perm X))
  change Odd r → ¬ (∀ x y:X,∃!k:K,k.val x=y)
  intro hr hreg
  have htr:∀x y:X,∃k:K,k.val x=y:=fun x y=>(hreg x y).exists
  have hfree:∀k:K,∀x:X,k.val x=x→ k=1:=by
    intro k x hk
    obtain ⟨u,hu,huniq⟩:=hreg x x
    exact (huniq k hk).trans (huniq 1 rfl).symm
  have hs:s+s=r+1:=by obtain ⟨m,hm⟩:=hr;dsimp [s];omega
  have hpow:d^r=1:=pow_orderOf_eq_one d
  have hBT:B≤T:=fun g hg=>(hT g).mpr (actual_binary_automorphism_in_palette E p q g hpq hE (hB ⟨g,hg⟩) r s hpow hs)
  obtain ⟨hLT,hLc,hLidx⟩:=regular_palette_opposite_hall S htr hfree T hT
  have hBidx:=transitive_signed_palette_index_two S htr T B hBT (fun g=>((hT g.val).mp g.property).1) hBtr
  have hLodd:Odd (Nat.card L):=hLc.symm ▸ hodd
  let x:=Classical.choice (inferInstance:Nonempty X)
  letI : IsPretransitive B X := ⟨hBtr⟩
  have hBP : IsPGroup 2 (stabilizer B x) :=
    signed_palette_point_two_group S htr B
      (fun g=>((hT g.val).mp (hBT g.property)).1) x
  have hBmin : ∀ C:Subgroup B, IsPretransitive C X → C=⊤ := by
    intro C hC
    letI := hC
    let C' : Subgroup (Perm X) := C.map B.subtype
    have hC'B : C'≤B := by rintro t ⟨g,hg,rfl⟩; exact g.property
    have hC'tr : ∀ u v:X,∃g:C',g.val u=v := by
      intro u v
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq C u v
      exact ⟨⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,hg⟩
    have he := hmin C' hC'B ⟨fun g=>hB ⟨g.val,hC'B g.property⟩,hC'tr⟩
    apply top_unique
    intro g _
    have hg : g.val ∈ C' := he.symm ▸ g.property
    obtain ⟨c,hc,hce⟩ := hg
    exact (Subtype.ext hce : c=g) ▸ hc
  have hBNoTwo := noTwoIndex_of_minimal_transitive x hodd hBP hBmin
  obtain ⟨g,hgx,hgp⟩:=harc x (p x) x (q x)
    ((hE _ _).mpr (Or.inl rfl)) ((hE _ _).mpr (Or.inr rfl))
  have hq:E (g.val x) (g.val (q x)):=(hB g _ _).mp ((hE _ _).mpr (Or.inr rfl))
  rw [hgx] at hq
  have hgq:g.val (q x)=p x:=by
    rcases (hE _ _).mp hq with h|h
    · exact h
    · exact (hpq x (g.val.injective (hgp.trans h.symm))).elim
  have hBNoOdd := noOddQuotient_of_swap (G:=B) x (p x) (q x) (hpq x)
    g hgx hgp hgq (fun N hN h0 ht k hk hfix =>
      congrArg Subtype.val (hsemi N hN h0 ht ⟨k,hk⟩ x hfix))
  have hR : ((∀ H : Subgroup B, (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup B, H.Normal → Odd H.index → H = ⊤)) := ⟨hBNoTwo,hBNoOdd⟩
  let B' : Subgroup T := B.subgroupOf T
  let L' : Subgroup T := L.subgroupOf T
  have hL'odd : Odd (Nat.card L') := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hLT).toEquiv]
    exact hLodd
  let e : B'≃*B := subgroupOfEquivOfLe hBT
  have hR' : ((∀ H : Subgroup B', (∃ a : ℕ, (H).index = 2^a) → H = ⊤) ∧ (∀ H : Subgroup B', H.Normal → Odd H.index → H = ⊤)) := rigidIndex_surjective e.symm.toMonoidHom e.symm.surjective hR
  have hb : B'=⊥ := rigidIndex_twoIndex_bot_of_simple hsimple T ⟨L',hL'odd,hLidx⟩ B' hBidx hR'
  have hg' : (⟨g.val,hBT g.property⟩:T) ∈ B' := g.property
  rw [hb,Subgroup.mem_bot] at hg'
  have hg1 : g.val=1 := congrArg Subtype.val hg'
  rw [hg1,one_apply] at hgp
  exact hpq x hgp

end FaberR292


namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
open OMA.S_arxiv_2509_13432 FaberR287

/-- The only classification input: proper two-power-index subgroups of a finite simple group with an odd Hall subgroup have odd order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ H : Subgroup S, Odd (Nat.card H) ∧ (∃ a : ℕ, (H).index = 2^a)) →
    ∀ C : Subgroup S, C ≠ ⊤ → (∃ a : ℕ, (C).index = 2^a) → Odd (Nat.card C)

/-- Exact previous residual, with odd legal block factor pair required to have nonregular midpoint closure. -/
def H2 : Prop :=
  ∀n:ℕ,0< n→let A:=Fin n;let T:=Equiv.Perm A;∀E:A→A→Prop,let V(F:Fin 2→T):=(∀v i,E v (F i v))∧(∀v u,E v u→∃!i,F i v=u);let G(F:Fin 2→T):=Subgroup.closure (Set.range F);let S(B:Subgroup T):=(∀g:B,∀x y,E x y↔E (g.val x) (g.val y))∧(∀x y,∃g:B,g.val x=y);(∀v,¬E v v)→(∀x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀v,{u|E v u}.ncard=2)→(¬∃m k:ℕ,2≤ m∧ 0< k∧∃e:A≃ZMod m×(ZMod k→ZMod 2),∀v u,E v u↔(e u).1=(e v).1+1∧∀i:ZMod k,i ≠ 0→(e u).2 i=(e v).2 (i+1))→(∃v u,E v u∧¬E u v)→let R(a b:A):=∃z,E a z∧E b z;(¬∀x y,Relation.EqvGen R x y↔Relation.EqvGen (fun a b=> ∃z,E z a∧E z b) x y)→(¬2∣n→45≤Nat.card (Quot R))→(¬∃p r s:ℕ,p.Prime∧n=2^r*p^s)→(¬∃p q:ℕ,p.Prime∧q.Prime∧n=p*q)→(∃F:Fin 2→T,V F∧(∃k:ℕ,1< k∧k< n∧∃π:A→Fin k,Function.Surjective π∧∃σ:Fin 2→Equiv.Perm (Fin k),∀i x,π (F i x)=σ i (π x))∧(let d:=(F 0)⁻¹*F 1;let M:=F 0*d^((orderOf d+1)/2);(¬2∣n→Odd (orderOf d)→¬∀x y,∃!k:Subgroup.closure (Set.range fun j:ℤ=>M^j*d*(M^j)⁻¹),k.1 x=y)))→let C:=∃F:Fin 2→T,V F∧∃k m:ℕ,1< k∧k< n∧ 1< m∧∃e:A≃Fin k×Fin m,∃q:Equiv.Perm (Fin k),(∀i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃i,∀x,(e (F i x)).1=q (e x).1);(¬C)→let W:=∃F:Fin 2→T,V F∧∃k m:ℕ,1< k∧k< n∧ 1< m∧∃e:A≃Fin k×ZMod m,(∀q:Equiv.Perm (Fin k),∀c:Fin k→ZMod m,∃g∈G F,∀x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀i,∃q:Equiv.Perm (Fin k),∃c:Fin k→ZMod m,∀x,e (F i x)=(q (e x).1,(e x).2+c (e x).1));(¬W)→(¬∃F:Fin 2→T,V F∧(∃k m:ℕ,1< k∧k< n∧ 1< m∧∃e:A≃Fin k×Fin m,∃q:Fin k→Equiv.Perm (Fin k),(∀u v,∃!i,q i u=v)∧∃L:Fin k→T,(∀i,L i∈G F)∧(∀i x,(e (L i x)).1=q i (e x).1)∧∃D:Fin m→T,(∀j,D j∈G F)∧(∀j x,(e (D j x)).1=(e x).1)∧(∀x y,(e x).1=(e y).1→∃!j,D j x=y)∧(∀g:T,g=1∨g=F 0∨g=F 1→∃i j,g=L i*D j)))→(¬∃B:Subgroup T,S B∧Group.IsSolvable B)→(∃B:Subgroup T,S B∧commutator B=⊤∧(∀K:Subgroup T,K≤ B→S K→K=B)∧(∀x y z w,E x y→E z w→∃g:B,g.val x=z∧g.val y=w)∧∀N:Subgroup B,N.Normal→N≠⊥→N≠⊤→(∀g:N,∀x,g.val.val x=x→ g=1)∧¬∃p r s:ℕ,p.Prime∧n=Nat.card N*(2^r*p^s))→∃F:Fin 2→T,V F∧∃P:A→T,(∀i,P i∈G F)∧(∀v u,∃!i,P i v=u)∧(1:T)∈Set.range P∧F 0∈Set.range P∧F 1∈Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 n hn A T E V G S hloop hconn hvt hdeg hshift hasym R hneq h45 hnoBad hnoPQ hblock C hnoC W hnoW hnoD hS hB
  refine h2 n hn E hloop hconn hvt hdeg hshift hasym hneq h45 hnoBad hnoPQ ?_ hnoC hnoW hnoD hS hB
  obtain ⟨F,hVF,hproj⟩:=hblock
  refine ⟨F,hVF,hproj,?_⟩
  let d := (F 0)⁻¹ * F 1
  let M := F 0 * d^((orderOf d+1)/2)
  let K := Subgroup.closure (Set.range (fun j:ℤ=>M^j*d*(M^j)⁻¹))
  change (¬ 2 ∣ n) → Odd (orderOf d) → ¬ (∀ x y:A,∃! k:K,k.val x=y)
  intro hodd hr
  letI : Nonempty A := ⟨⟨0,hn⟩⟩
  have hnodd:Odd n:=Nat.not_even_iff_odd.mp (fun he=>hodd (even_iff_two_dvd.mp he))
  have hAodd:Odd (Nat.card A):=by
    change Odd (Nat.card (Fin n))
    simpa only [Nat.card_fin] using hnodd
  have hpq:∀ x:A,F 0 x≠F 1 x:=by
    intro x he
    obtain ⟨i,hi,hu⟩:=hVF.2 x (F 0 x) (hVF.1 x 0)
    exact (by decide : (0:Fin 2)≠1) ((hu 0 rfl).trans (hu 1 he.symm).symm)
  have hE:∀ x y:A,E x y↔y=F 0 x∨y=F 1 x:=by
    intro x y
    constructor
    · intro h
      obtain ⟨i,hi,_⟩:=hVF.2 x y h
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
    · rintro (h|h)
      · rw [h];exact hVF.1 x 0
      · rw [h];exact hVF.1 x 1
  obtain ⟨B,hSB,hperf,hmin,harc,hN⟩:=hB
  exact FaberR292.odd_regular_pair_impossible_given_simple h1 E (F 0) (F 1) hpq hE hAodd B hSB.1 hSB.2 hmin harc (fun N hnorm h0 ht => (hN N hnorm h0 ht).1) hr

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

