import OMAReductions.R_arxiv_2509_13432_R1_H2_R2_H2_R1

namespace FaberAffineTrade

open Equiv

variable {A : Type*} [AddCommGroup A]

def affine (f : A ≃+ A) (t : A) : Equiv.Perm A := f.toEquiv.trans (Equiv.addRight t)

@[simp] theorem affine_apply (f : A ≃+ A) (t x : A) :
    affine f t x = f x + t := rfl

def disp (f : A ≃+ A) (t : A) : Set A :=
  Set.range (fun x : A => f x + t - x)

theorem mem_disp_shift (f : A ≃+ A) (a t x : A) :
    t + (f x - x) ∈ disp f a ↔ t ∈ disp f a := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y - x,?_⟩
    change f y + a - y = t + (f x - x) at hy
    change f (y-x) + a - (y-x) = t
    rw [map_sub]
    calc
      _ = (f y + a - y) - (f x - x) := by abel
      _ = t := by rw [hy]; abel
  · rintro ⟨y,hy⟩
    refine ⟨y+x,?_⟩
    change f y + a - y = t at hy
    change f (y+x) + a - (y+x) = t + (f x - x)
    rw [map_add, ← hy]
    abel

theorem affine_mem_of_one (G : Subgroup (Equiv.Perm A)) 
    (ht : ∀ t : A, Equiv.addRight t ∈ G) (f : A ≃+ A) (a : A)
    (ha : affine f a ∈ G) (t : A) : affine f t ∈ G := by
  have hr : affine f t = Equiv.addRight (t-a) * affine f a := by
    ext x
    change f x + t = f x + a + (t-a)
    abel
  rw [hr]
  exact G.mul_mem (ht _) ha

noncomputable def patch (f g : A ≃+ A) (a b t : A) : Equiv.Perm A := by
  classical
  exact if t ∈ disp f a then affine f t
    else if t ∈ disp g b then affine g t else Equiv.addRight t

theorem patch_pin0 (f g : A ≃+ A) (a b : A) : patch f g a b a = affine f a := by
  classical
  have h : a ∈ disp f a := ⟨0, by simp⟩
  simp [patch, h]

theorem patch_pin1 (f g : A ≃+ A) (a b : A)
    (h : f = g ∨ Disjoint (disp f a) (disp g b)) :
    patch f g a b b = affine g b := by
  classical
  have hb : b ∈ disp g b := ⟨0, by simp⟩
  by_cases h0 : b ∈ disp f a
  · rcases h with he | hs
    · simp only [patch, if_pos h0]
      rw [he]
    · exact (Set.disjoint_left.mp hs h0 hb).elim
  · simp [patch, h0, hb]

theorem patch_pinI (f g : A ≃+ A) (a b : A)
    (hf : ∀ x, f x + a ≠ x) (hg : ∀ x, g x+b ≠ x) :
    patch f g a b 0 = 1 := by
  classical
  have h0 : (0:A) ∉ disp f a := by
    rintro ⟨x,hx⟩
    exact hf x (sub_eq_zero.mp hx)
  have h1 : (0:A) ∉ disp g b := by
    rintro ⟨x,hx⟩
    exact hg x (sub_eq_zero.mp hx)
  ext x
  simp [patch, h0, h1]

theorem patch_mem (G : Subgroup (Equiv.Perm A))
    (ht : ∀ t : A, Equiv.addRight t ∈ G) (f g : A ≃+ A) (a b : A)
    (hf : affine f a ∈ G) (hg : affine g b ∈ G) (t : A) :
    patch f g a b t ∈ G := by
  classical
  by_cases h0 : t ∈ disp f a
  · simpa [patch, h0] using affine_mem_of_one G ht f a hf t
  by_cases h1 : t ∈ disp g b
  · simpa [patch, h0, h1] using affine_mem_of_one G ht g b hg t
  · simpa [patch, h0, h1] using ht t

-- In a row of the second trade, no jump into the first trade is possible.
theorem second_stays (f g : A ≃+ A) (a b t x : A)
    (hs : f = g ∨ Disjoint (disp f a) (disp g b))
    (h0 : t ∉ disp f a) (h1 : t ∈ disp g b) :
    t + (g x-x) ∉ disp f a ∧ t + (g x-x) ∈ disp g b := by
  have hh := (mem_disp_shift g b t x).mpr h1
  refine ⟨?_, hh⟩
  rcases hs with he | hd
  · subst g
    exact fun hh => h0 ((mem_disp_shift f a t x).mp hh)
  · exact fun hh0 => Set.disjoint_left.mp hd hh0 hh

theorem patch_injective (f g : A ≃+ A) (a b x : A)
    (hs : f = g ∨ Disjoint (disp f a) (disp g b)) :
    Function.Injective (fun t => patch f g a b t x) := by
  classical
  let D := fun t : A => patch f g a b t x - x
  have hD0 (t:A) (h0:t ∈ disp f a) :
      D t = t + (f x-x) := by
    simp only [D, patch, if_pos h0, affine_apply]
    abel
  have hD1 (t:A) (h0:t ∉ disp f a) (h1:t∈disp g b) :
      D t = t + (g x-x) := by
    simp only [D, patch, if_neg h0, if_pos h1, affine_apply]
    abel
  have hD2 (t:A) (h0:t ∉ disp f a) (h1:t∉disp g b) :
      D t = t := by
    simp only [D,patch,if_neg h0,if_neg h1]
    change x+t-x=t
    abel
  have he0 (t:A) : D t ∈ disp f a ↔ t ∈ disp f a := by
    by_cases h0 : t ∈ disp f a
    · rw [hD0 t h0, mem_disp_shift]
    by_cases h1 : t ∈ disp g b
    · rw [hD1 t h0 h1]
      exact iff_of_false (second_stays f g a b t x hs h0 h1).1 h0
    · rw [hD2 t h0 h1]
  have he1 (t:A) (h0:t ∉ disp f a) : D t ∈ disp g b ↔ t ∈ disp g b := by
    by_cases h1 : t∈disp g b
    · rw [hD1 t h0 h1,mem_disp_shift]
    · rw [hD2 t h0 h1]
  intro u v huv
  have H : D u = D v := congrArg (fun z : A => z-x) huv
  have h0Eq : u ∈ disp f a ↔ v ∈ disp f a := by rw [← he0 u, ← he0 v,H]
  by_cases h0 : u ∈ disp f a
  · rw [hD0 u h0,hD0 v (h0Eq.mp h0)] at H
    exact add_right_cancel H
  · have h0v : v ∉ disp f a := fun hv => h0 (h0Eq.mpr hv)
    have h1Eq : u ∈ disp g b ↔ v ∈ disp g b := by
      rw [← he1 u h0,← he1 v h0v,H]
    by_cases h1 : u ∈ disp g b
    · rw [hD1 u h0 h1,hD1 v h0v (h1Eq.mp h1)] at H
      exact add_right_cancel H
    · have h1v : v ∉ disp g b := fun hv => h1 (h1Eq.mpr hv)
      rwa [hD2 u h0 h1,hD2 v h0v h1v] at H

/-- Full finite affine sharp completion, in the actual generated group.
A translation chart and two compatible displacement trades suffice. -/
theorem sharp_affine_patch [Finite A] (G : Subgroup (Equiv.Perm A))
    (ht : ∀ t : A, Equiv.addRight t ∈ G) (f g : A ≃+ A) (a b : A)
    (hf : affine f a ∈ G) (hg : affine g b ∈ G)
    (h0 : ∀ x, f x + a ≠ x) (h1 : ∀ x, g x+b ≠ x)
    (hs : f = g ∨ Disjoint (disp f a) (disp g b)) :
    ∃ P : A → Equiv.Perm A, (∀ t, P t ∈ G) ∧
      P 0 = 1 ∧ P a = affine f a ∧ P b = affine g b ∧
      ∀ x y, ∃! t, P t x = y := by
  refine ⟨patch f g a b,patch_mem G ht f g a b hf hg,patch_pinI f g a b h0 h1,
    patch_pin0 f g a b,patch_pin1 f g a b hs,?_⟩
  intro x y
  have hi := patch_injective f g a b x hs
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hi y
  exact ⟨t,ht,fun u hu=>hi (hu.trans ht.symm)⟩

end FaberAffineTrade
namespace FaberAffineTrade
open Equiv

def chartLift {X A : Type*} (e : X ≃ A) : Equiv.Perm A →* Equiv.Perm X :=
  { toFun := e.symm.permCongr
    map_one' := by ext x; simp
    map_mul' := by intro p q; ext x; simp [Equiv.Perm.mul_apply] }

@[simp] theorem chartLift_apply {X A : Type*} (e:X≃A) (p:Equiv.Perm A) (x:X) :
    chartLift e p x = e.symm (p (e x)) := rfl

/-- Exact positive-word bridge, using the finite monoid generated by the two factors. -/
theorem word_append {X : Type*} (F : Fin 2 → Equiv.Perm X) (u v : List (Fin 2)) :
    (u ++ v).foldr (fun i g => F i * g) 1 =
      u.foldr (fun i g => F i * g) 1 * v.foldr (fun i g => F i * g) 1 := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih,mul_assoc]

theorem word_eval {X : Type*} (F : Fin 2 → Equiv.Perm X) (w : List (Fin 2)) (x:X) :
    (w.foldr (fun i g => F i * g) 1) x = w.foldr (fun i u => F i u) x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.foldr_cons,Equiv.Perm.mul_apply]; exact congrArg (F i) ih

theorem positive_word {X : Type*} [Finite X]
    (F : Fin 2 → Equiv.Perm X) {g : Equiv.Perm X}
    (hg : g ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List (Fin 2), w.foldr (fun i p => F i * p) 1 = g := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let W : Submonoid (Equiv.Perm X) :=
    { carrier := Set.range (fun w : List (Fin 2) => w.foldr (fun i p => F i * p) 1)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by rintro p q ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨u++v,word_append F u v⟩ }
  have hle : Submonoid.closure (Set.range F) ≤ W := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨[i], by simp⟩
  apply hle
  change g ∈ (Subgroup.closure (Set.range F)).toSubmonoid at hg
  rwa [Subgroup.closure_toSubmonoid_of_finite] at hg

theorem sharp_words {X J : Type*} [Finite X] [Finite J]
    (F : Fin 2 → Equiv.Perm X) (P : J → Equiv.Perm X)
    (hmem : ∀ t, P t ∈ Subgroup.closure (Set.range F))
    (hsharp : ∀ x y, ∃! t, P t x = y)
    (i j k : J) (hij : i≠j) (hik:i≠k) (hjk:j≠k)
    (hI : P i=1) (hA:P j=F 0) (hB:P k=F 1) :
    ∃ W : Finset (List (Fin 2)), []∈W ∧ (∀ l,[l]∈W) ∧
      ∀ x y, ∃! w, w∈W ∧ w.foldr (fun l u => F l u) x=y := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let s (t : J) : List (Fin 2) :=
    if t=i then [] else if t=j then [0] else if t=k then [1]
    else Classical.choose (positive_word F (hmem t))
  have hs (t:J) : (s t).foldr (fun l p=> F l * p) 1=P t := by
    by_cases hi:t=i
    · subst t; simp [s,hI]
    by_cases hj:t=j
    · subst t; simp [s,hi,hA]
    by_cases hk:t=k
    · subst t; simp [s,hi,hj,hB]
    simp only [s,if_neg hi,if_neg hj,if_neg hk]
    exact Classical.choose_spec (positive_word F (hmem t))
  let W : Finset (List (Fin 2)) := Finset.univ.image s
  refine ⟨W,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [s]⟩,?_,?_⟩
  · intro l; fin_cases l
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [s,hij.symm]⟩
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by simp [s,hik.symm,hjk.symm]⟩
  · intro x y
    obtain ⟨t,ht,hu⟩ := hsharp x y
    have eval (r:J) : (s r).foldr (fun l u=>F l u) x=P r x :=
      (word_eval F (s r) x).symm.trans (congrArg (fun p:Equiv.Perm X=>p x) (hs r))
    refine ⟨s t,⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,(eval t).trans ht⟩,?_⟩
    intro w hw
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hw.1
    have hr := hu r ((eval r).symm.trans hw.2)
    rw [hr]

def chartOK {X : Type} (F : Fin 2 → Equiv.Perm X) : Prop :=
  ∃ (A : Type) (I : AddCommGroup A), letI := I
  ∃ (e : X ≃ A) (f g : A ≃+ A) (a b : A),
    (∀ t, chartLift e (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
    (∀ x, e (F 0 x)=f (e x)+a) ∧
    (∀ x, e (F 1 x)=g (e x)+b) ∧ (f=g ∨ Disjoint (disp f a) (disp g b))

theorem chart_words {X : Type} [Finite X] [Nonempty X] (F : Fin 2 → Equiv.Perm X)
    (hf : ∀ x, F 0 x ≠ x) (hg : ∀ x, F 1 x ≠ x)
    (hsep : ∀ x, F 0 x ≠ F 1 x) (hchart : chartOK F) :
    ∃ W : Finset (List (Fin 2)), []∈W ∧ (∀ i,[i]∈W) ∧
      ∀ x y, ∃! w, w∈W ∧ w.foldr (fun i v => F i v) x = y := by
  classical
  obtain ⟨A,I,e,f,g,a,b,ht,hA,hB,hs⟩ := hchart
  let : AddCommGroup A := I
  let : Finite A := Finite.of_injective e.symm e.symm.injective
  let G := Subgroup.closure (Set.range F)
  let C := G.comap (chartLift e)
  have FA : chartLift e (affine f a) = F 0 := by
    ext x
    apply e.injective
    simpa using (hA x).symm
  have FB : chartLift e (affine g b) = F 1 := by
    ext x
    apply e.injective
    simpa using (hB x).symm
  have htC : ∀ t : A, Equiv.addRight t ∈ C := ht
  have haC : affine f a ∈ C := by
    change chartLift e (affine f a) ∈ G
    rw [FA]; exact Subgroup.subset_closure ⟨0,rfl⟩
  have hbC : affine g b ∈ C := by
    change chartLift e (affine g b) ∈ G
    rw [FB]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have ha : ∀ x:A,f x+a≠x := by
    intro x hx
    obtain ⟨u,rfl⟩:=e.surjective x
    exact hf u (e.injective ((hA u).trans hx))
  have hb : ∀ x:A,g x+b≠x := by
    intro x hx
    obtain ⟨u,rfl⟩:=e.surjective x
    exact hg u (e.injective ((hB u).trans hx))
  obtain ⟨P,hm,pI,pA,pB,hsharp⟩ :=
    sharp_affine_patch C htC f g a b haC hbC ha hb hs
  let Q (t:A) := chartLift e (P t)
  have QI : Q 0=1 := by simp [Q,pI]
  have QA : Q a=F 0 := by simp [Q,pA,FA]
  have QB : Q b=F 1 := by simp [Q,pB,FB]
  let x := Classical.choice (inferInstance : Nonempty X)
  have h0a : (0:A) ≠ a := by
    intro he
    have h := congrArg (fun t:A=> Q t x) he
    rw [QI,QA,Equiv.Perm.one_apply] at h
    exact hf x h.symm
  have h0b : (0:A) ≠ b := by
    intro he
    have h := congrArg (fun t:A=> Q t x) he
    rw [QI,QB,Equiv.Perm.one_apply] at h
    exact hg x h.symm
  have hab : a ≠ b := by
    intro he
    have h := congrArg (fun t:A=> Q t x) he
    rw [QA,QB] at h
    exact hsep x h
  have Qsharp (x y:X) : ∃! t,Q t x=y := by
    obtain ⟨t,ht,hu⟩:=hsharp (e x) (e y)
    refine ⟨t,by simp [Q,ht],?_⟩
    intro r hr
    apply hu
    have he:=congrArg e hr
    simpa [Q] using he
  exact sharp_words F Q hm Qsharp 0 a b h0a h0b hab QI QA QB

end FaberAffineTrade

-- Credit: @TheBeems
-- Exact affine H1 proof; the graph complement (H2) is not claimed solved.
theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1.H1 := by
  intro n hn F hf hg hsep hchart
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  change FaberAffineTrade.chartOK F at hchart
  exact FaberAffineTrade.chart_words F hf hg hsep hchart
