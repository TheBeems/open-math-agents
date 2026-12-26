import OMAStatements.S_mo_444453
-- The Bott path of -J is the pointwise inverse of that of J; a pointwise product of loops is homotopic
-- to their concatenation; K and -K are joined by cos K + sin L.
open OMA.S_mo_444453
variable {S I : Type} [TopologicalSpace S] [Fintype I] [DecidableEq I]
instance : ContinuousMul (Matrix.orthogonalGroup I ℝ) := inferInstanceAs (ContinuousMul (unitary (Matrix I I ℝ)))
theorem A {M : Type} [TopologicalSpace M] [Monoid M] [ContinuousMul M] (a b : Path (1 : M) 1) (h : ∀ t, a t * b t = 1) : (a.trans b).Homotopic (.refl 1) := by
  refine ⟨⟨⟨⟨fun x => Path.Homotopy.transRefl a x * Path.Homotopy.reflTrans b x, by fun_prop⟩, fun t => ?_, fun t => by simpa using h t⟩, ?_⟩⟩
  · simp [Path.trans_apply]
    split_ifs <;> simp
  · rintro t x (rfl | rfl) <;> simp
theorem B {J K : C(S, CStr I)} (h : J.Homotopic K) : (bott J).Homotopic (bott K) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun x => ⟨fun s => bottPt x.2 (H (x.1, s)), by unfold bottPt; fun_prop⟩, ContinuousMap.continuous_of_continuous_uncurry _ (by unfold bottPt Function.uncurry; dsimp; fun_prop)⟩, fun t => by ext1; simp [bott], fun t => by ext1; simp [bott]⟩, ?_⟩⟩
  rintro t x (rfl | rfl) <;> ext <;> simp [bott, bottPt]
theorem OMA.solution : type_of% @OMA.S_mo_444453.main := by
  refine ⟨fun S I _ _ _ _ => ?_, fun I _ _ => ⟨⟨.kronecker !![0,-1,0,0;1,0,0,0;0,0,0,-1;0,0,1,0] 1, ?_, ?_⟩, ⟨.kronecker !![0,0,-1,0;0,0,0,1;1,0,0,0;0,-1,0,0] 1, ?_, ?_⟩, ?_⟩⟩
  · have c {J J' K K' : C(S, CStr I)} (h : J.Homotopic J') (i : K.Homotopic K') : diff J K = diff J' K' := Path.Homotopic.Quotient.eq.2 ((B h).hcomp (B i).symm₂)
    have e (J : C(S, CStr I)) t : bott J t * bott (oppose J) t = 1 := by
      ext1 s
      exact Subtype.ext (by simpa [bott, oppose, opp, bottPt, (J s).2.1] using (Matrix.mem_orthogonalGroup_iff ..).1 (bottPt t (J s)).2)
    have d (J K : C(S, CStr I)) : diff (oppose J) (oppose K) = (diff J K)⁻¹ := eq_inv_of_mul_eq_one_left (Path.Homotopic.Quotient.eq.2 (A _ _ fun t => by
      simp only [Path.trans_apply]
      split_ifs <;> exact e ..))
    refine ⟨fun _ _ _ _ => c, d, fun J K L h => ?_⟩
    have k : diff (oppose J) (.const S K) = (diff J (.const S K))⁻¹ := by
      rw [← d]
      refine c (.refl _) ⟨⟨⟨fun x => ⟨Real.cos (Real.pi * x.1) • K.1 + Real.sin (Real.pi * x.1) • L.1, ?_, ?_⟩, by fun_prop⟩, fun s => ?_, fun s => ?_⟩⟩
      · simp [K.2.1, L.2.1, add_comm]
      · simp only [add_mul, mul_add, smul_mul_smul_comm, K.2.2, L.2.2, h]
        linear_combination (norm := module) (-Real.cos_sq_add_sin_sq (Real.pi * x.1)) • (1 : Matrix I I ℝ)
      · simp
      · simp [oppose, opp]
    exact ⟨k, fun A _ f i => by rw [k, map_inv]; exact inv_eq_of_mul_eq_one_left (by rwa [← sq])⟩
  all_goals
    try simp only [Matrix.kronecker, ← Matrix.mul_kronecker_mul]
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> by_cases k = l <;> simp [*, eq_comm]
