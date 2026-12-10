import Mathlib

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

private theorem swap_has_fixed_of_cycle {V : Type*}
    (A B : Equiv.Perm V) (b : V)
    (hcycle : ∀ w : V, ∃ k : ℕ, ((A⁻¹ * B) ^ k) b = w) {s : Equiv.Perm V}
    (hsA : SemiconjBy s A B) (hsB : SemiconjBy s B A) :
    ∃ x : V, s x = x := by
  let U : Equiv.Perm V := A⁻¹ * B
  have hsU : SemiconjBy s U U⁻¹ := by
    change SemiconjBy s (A⁻¹ * B) ((A⁻¹ * B)⁻¹)
    simpa only [mul_inv_rev, inv_inv] using hsA.inv_right.mul_right hsB
  have hreflect (j : ℕ) : s ((U ^ j) b) = ((U⁻¹) ^ j) (s b) :=
    congrArg (fun p : Equiv.Perm V => p b) (hsU.pow_right j).eq
  have hcancel (i j : ℕ) :
      ((U⁻¹) ^ i) ((U ^ (i + j)) b) = (U ^ j) b := by
    have hproduct : (U⁻¹) ^ i * U ^ (i + j) = U ^ j := by
      rw [pow_add U i j, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg (fun p : Equiv.Perm V => p b) hproduct
  obtain ⟨k, hk⟩ := hcycle (s b)
  change (U ^ k) b = s b at hk
  let j := k / 2
  have hparity : k = j + j ∨ k = (j + 1) + j := by
    dsimp [j]
    omega
  rcases hparity with heven | hodd
  · rw [heven] at hk
    exact ⟨(U ^ j) b, by rw [hreflect j, ← hk]; exact hcancel j j⟩
  · rw [hodd] at hk
    have hmid : s ((U ^ (j + 1)) b) = (U ^ j) b := by
      rw [hreflect (j + 1), ← hk]
      exact hcancel (j + 1) j
    have hnext : U ((U ^ j) b) = (U ^ (j + 1)) b :=
      congrArg (fun p : Equiv.Perm V => p b) (pow_succ' U j).symm
    have hAU : A * U = B := by simp [U]
    refine ⟨A ((U ^ (j + 1)) b), ?_⟩
    calc
      s (A ((U ^ (j + 1)) b)) = B (s ((U ^ (j + 1)) b)) :=
        congrArg (fun p : Equiv.Perm V => p ((U ^ (j + 1)) b)) hsA.eq
      _ = B ((U ^ j) b) := congrArg B hmid
      _ = A ((U ^ (j + 1)) b) := by
        rw [← hnext]
        exact congrArg (fun p : Equiv.Perm V => p ((U ^ j) b)) hAU.symm

/-- If the relative permutation has one orbit, transitivity by maps preserving or swapping the
two colors already gives transitivity by maps preserving both. -/
theorem centralizer_transitive_of_swaps_of_cycle {V : Type*}
    (A B : Equiv.Perm V) (b : V)
    (hcycle : ∀ w : V, ∃ k : ℕ, ((A⁻¹ * B) ^ k) b = w)
    (htrans : ∀ v w : V, ∃ g : Equiv.Perm V, g v = w ∧
      ((Commute g A ∧ Commute g B) ∨ (g * A = B * g ∧ g * B = A * g))) :
    ∀ w : V, ∃ g : Equiv.Perm V, g b = w ∧ Commute g A ∧ Commute g B := by
  intro w
  obtain ⟨g, hgw, hcol⟩ := htrans b w
  rcases hcol with hcomm | ⟨hgA, hgB⟩
  · exact ⟨g, hgw, hcomm⟩
  · have hgAB : SemiconjBy g A B := hgA
    have hgBA : SemiconjBy g B A := hgB
    obtain ⟨x, hx⟩ := swap_has_fixed_of_cycle A B b hcycle hgAB hgBA
    obtain ⟨h, hhb, hhcol⟩ := htrans x b
    let c : Equiv.Perm V := h * g * h⁻¹
    have hcfix : c b = b := by
      have hinv : h⁻¹ b = x := by
        rw [← hhb]
        exact h.symm_apply_apply x
      change h (g (h⁻¹ b)) = b
      rw [hinv, hx, hhb]
    have hcswap : SemiconjBy c A B ∧ SemiconjBy c B A := by
      rcases hhcol with ⟨hhA, hhB⟩ | ⟨hhA, hhB⟩
      · have hhAA : SemiconjBy h A A := hhA
        have hhBB : SemiconjBy h B B := hhB
        exact ⟨(hhBB.mul_left hgAB).mul_left hhAA.inv_symm_left,
          (hhAA.mul_left hgBA).mul_left hhBB.inv_symm_left⟩
      · have hhAB : SemiconjBy h A B := hhA
        have hhBA : SemiconjBy h B A := hhB
        exact ⟨(hhAB.mul_left hgBA).mul_left hhBA.inv_symm_left,
          (hhBA.mul_left hgAB).mul_left hhAB.inv_symm_left⟩
    refine ⟨g * c, ?_, hgBA.mul_left hcswap.1, hgAB.mul_left hcswap.2⟩
    change g (c b) = w
    rw [hcfix, hgw]

end OMA.R_arxiv_2509_13432_R1_H2_R1

#print axioms OMA.R_arxiv_2509_13432_R1_H2_R1.centralizer_transitive_of_swaps_of_cycle
