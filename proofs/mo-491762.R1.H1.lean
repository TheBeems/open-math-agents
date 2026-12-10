import OMAReductions.R_mo_491762_R1

-- Credit: @TheBeems
-- Positivity of the top Newton coefficient of Sun's Turán difference.

namespace OMA.Mo491762Leading

open Finset Polynomial
open OMA.S_mo_491762 OMA.R_mo_491762_R1
open scoped fwdDiff

abbrev diff : (ℕ → ℤ) → (ℕ → ℤ) := fwdDiff (1 : ℕ)

theorem diff_product_top (n p q : ℕ) (f g : ℕ → ℤ) (hpq : p + q = n)
    (hf : diff^[p+1] f = 0) (hg : diff^[q+1] g = 0) (x : ℕ) :
    diff^[n] (f * g) x = (n.choose p : ℤ) * (diff^[p] f x * diff^[q] g x) := by
  induction n generalizing p q f g with
  | zero =>
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p
      subst q
      simp
  | succ n ih =>
      have hf' : diff^[p] (diff f) = 0 := hf
      have hg' : diff^[q] (diff g) = 0 := hg
      have hcross : diff^[n] (diff f * diff g) = 0 :=
        difference_product n _ _ p q hf' hg' (by omega)
      have hprod : diff (f * g) = (diff f * g + f * diff g) + diff f * diff g := by
        ext y
        simp only [diff, fwdDiff, Pi.mul_apply, Pi.add_apply]
        ring
      rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add, fwdDiff_iter_add, hcross, add_zero]
      cases p with
      | zero =>
          have hdf : diff f = 0 := hf'
          rw [hdf, zero_mul, difference_zero, zero_add]
          cases q with
          | zero => omega
          | succ q =>
              have hq : q = n := by omega
              subst q
              rw [ih 0 n f (diff g) (by omega) hf hg']
              simp only [Nat.choose_zero_right, Nat.cast_one, Function.iterate_succ_apply, one_mul]
      | succ p =>
          cases q with
          | zero =>
              have hdg : diff g = 0 := hg'
              rw [hdg, mul_zero, difference_zero, add_zero]
              have hp : p = n := by omega
              subst p
              rw [ih n 0 (diff f) g (by omega) hf' hg]
              simp only [Nat.choose_self, Nat.cast_one, Function.iterate_succ_apply, one_mul]
          | succ q =>
              simp only [Pi.add_apply]
              rw [ih p (q+1) (diff f) g (by omega) hf' hg,
                ih (p+1) q f (diff g) (by omega) hf hg', Nat.choose_succ_succ]
              simp only [Nat.cast_add, Function.iterate_succ_apply]
              ring

private abbrev chooseSeq (i : ℕ) : ℕ → ℤ := fun n => n.choose i

private theorem diff_chooseSq_top (i x : ℕ) :
    diff^[2*i] (chooseSeq i ^ 2) x = (2*i).choose i := by
  have hi : diff^[i] (chooseSeq i) = (fun _ => 1) := by
    simpa only [chooseSeq, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one] using
      fwdDiff_iter_choose 0 i
  rw [pow_two, diff_product_top (2*i) i i _ _ (by omega)
    (difference_choose i) (difference_choose i), hi]
  ring

def franel (m : ℕ) : ℤ := ∑ i ∈ range (m+1), (m.choose i : ℤ)^3

noncomputable abbrev row (i : ℕ) (x : ℕ) : ℤ := (a x).coeff i

theorem scaled_row_top (m x : ℕ) :
    (m.factorial : ℤ)^2 * diff^[2*m] (row m) x = ((2*m).factorial : ℤ) * franel m := by
  have hrow : row m =
      ∑ i ∈ range (m+1),
        (m.choose i : ℤ) • (chooseSeq i ^ 2 * chooseSeq (m-i) ^ 2) := by
    funext y
    change (a y).coeff m = _
    rw [row_coefficient, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    change (y.choose i : ℤ)^2 * (y.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) =
      (m.choose i : ℤ) * ((y.choose i : ℤ)^2 * (y.choose (m-i) : ℤ)^2)
    ring
  rw [hrow, fwdDiff_iter_finsetSum, Finset.sum_apply, franel, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  let j := m-i
  have hij : i + j = m := by
    dsimp [j]
    omega
  change (m.factorial : ℤ)^2 *
      diff^[2*m] ((m.choose i : ℤ) • (chooseSeq i ^ 2 * chooseSeq j ^ 2)) x =
      ((2*m).factorial : ℤ) * (m.choose i : ℤ)^3
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
    diff_product_top (2*m) (2*i) (2*j) (chooseSeq i ^ 2) (chooseSeq j ^ 2) (by omega)
      (difference_choose_squared i) (difference_choose_squared j) x,
    diff_chooseSq_top, diff_chooseSq_top]
  have hm : (m.choose i : ℤ) * i.factorial * j.factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hi' : ((2*i).choose i : ℤ) * i.factorial * i.factorial = (2*i).factorial := by
    exact_mod_cast (show (2*i).choose i * i.factorial * i.factorial = (2*i).factorial from by
      simpa only [show 2*i-i=i by omega] using
        (Nat.choose_mul_factorial_mul_factorial (n := 2*i) (k := i) (by omega)))
  have hj' : ((2*j).choose j : ℤ) * j.factorial * j.factorial = (2*j).factorial := by
    exact_mod_cast (show (2*j).choose j * j.factorial * j.factorial = (2*j).factorial from by
      simpa only [show 2*j-j=j by omega] using
        (Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega)))
  have hpair : ((2*m).choose (2*i) : ℤ) * (2*i).factorial * (2*j).factorial =
      (2*m).factorial := by
    exact_mod_cast (show (2*m).choose (2*i) * (2*i).factorial * (2*j).factorial =
        (2*m).factorial from by
      simpa only [show 2*m-2*i=2*j by omega] using
        (Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := 2*i) (by omega)))
  rw [← hm]
  calc
    _ = ((2*m).choose (2*i) : ℤ) *
        (((2*i).choose i : ℤ) * i.factorial * i.factorial) *
        (((2*j).choose j : ℤ) * j.factorial * j.factorial) * (m.choose i : ℤ)^3 := by ring
    _ = _ := by rw [hi', hj', hpair]

theorem scaled_top_row_product (i j m s t d : ℕ) (hm : i + j = m)
    (hd : d + s + t = 2*m) :
    (m.factorial : ℤ)^2 *
        diff^[d] (diff^[s] (row i) * diff^[t] (row j)) 0 =
      (d.factorial : ℤ) * ((m.choose i : ℤ)^2 * franel i * franel j) *
        ((2*i).descFactorial s : ℤ) * ((2*j).descFactorial t : ℤ) := by
  by_cases hs : s ≤ 2*i
  · by_cases ht : t ≤ 2*j
    · let p := 2*i-s
      let q := 2*j-t
      have hps : p+s = 2*i := Nat.sub_add_cancel hs
      have hqt : q+t = 2*j := Nat.sub_add_cancel ht
      have hpq : p+q = d := by omega
      have hzeroi : diff^[p+1] (diff^[s] (row i)) = 0 :=
        difference_after (row i) (difference_row i) (by omega)
      have hzeroj : diff^[q+1] (diff^[t] (row j)) = 0 :=
        difference_after (row j) (difference_row j) (by omega)
      have hrowi : (i.factorial : ℤ)^2 * diff^[p] (diff^[s] (row i)) 0 =
          ((2*i).factorial : ℤ) * franel i := by
        rw [← Function.iterate_add_apply, hps, scaled_row_top]
      have hrowj : (j.factorial : ℤ)^2 * diff^[q] (diff^[t] (row j)) 0 =
          ((2*j).factorial : ℤ) * franel j := by
        rw [← Function.iterate_add_apply, hqt, scaled_row_top]
      have hsfact : (p.factorial : ℤ) * ((2*i).descFactorial s : ℤ) =
          (2*i).factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hs
      have htfact : (q.factorial : ℤ) * ((2*j).descFactorial t : ℤ) =
          (2*j).factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial ht
      have hmfact : (m.choose i : ℤ) * i.factorial * j.factorial = m.factorial := by
        exact_mod_cast (show m.choose i * i.factorial * j.factorial = m.factorial from by
          simpa only [show m-i=j by omega] using
            (Nat.choose_mul_factorial_mul_factorial (n := m) (k := i) (by omega)))
      have hdfact : (d.choose p : ℤ) * p.factorial * q.factorial = d.factorial := by
        exact_mod_cast (show d.choose p * p.factorial * q.factorial = d.factorial from by
          simpa only [show d-p=q by omega] using
            (Nat.choose_mul_factorial_mul_factorial (n := d) (k := p) (by omega)))
      have hscale :
          ((i.factorial : ℤ)^2 * (j.factorial : ℤ)^2 * p.factorial * q.factorial) ≠ 0 := by
        positivity
      rw [diff_product_top d p q _ _ hpq hzeroi hzeroj]
      apply mul_left_cancel₀ hscale
      calc
        _ = (m.factorial : ℤ)^2 * ((d.choose p : ℤ) * p.factorial * q.factorial) *
            ((i.factorial : ℤ)^2 * diff^[p] (diff^[s] (row i)) 0) *
            ((j.factorial : ℤ)^2 * diff^[q] (diff^[t] (row j)) 0) := by ring
        _ = (m.factorial : ℤ)^2 * d.factorial *
            (((2*i).factorial : ℤ) * franel i) *
            (((2*j).factorial : ℤ) * franel j) := by rw [hdfact, hrowi, hrowj]
        _ = _ := by rw [← hmfact, ← hsfact, ← htfact]; ring
    · have hrowj : diff^[t] (row j) = 0 :=
        difference_weaken _ (difference_row j) (by omega)
      have hfactor := Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge ht)
      rw [hrowj, mul_zero, difference_zero, Pi.zero_apply, hfactor]
      simp
  · have hrowi : diff^[s] (row i) = 0 :=
      difference_weaken _ (difference_row i) (by omega)
    have hfactor := Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hs)
    rw [hrowi, zero_mul, difference_zero, Pi.zero_apply, hfactor]
    simp

noncomputable abbrev gap (m : ℕ) (x : ℕ) : ℤ := (a x * a (x+2) - a (x+1)^2).coeff m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b3f5c77de1cbe1eaa6176b402214266804ad336a/reductions/mo-491762.R1.lean (via LTS Wiki)
private theorem gap_shape (m : ℕ) :
    gap m = ∑ ij ∈ antidiagonal m,
      (row ij.1 * diff^[2] (row ij.2) - diff (row ij.1) * diff (row ij.2)) := by
  funext n
  change (a n * a (n+2) - a (n+1)^2).coeff m = _
  have det : a n * a (n+2) - a (n+1)^2 =
      a n * ((a (n+2) - a (n+1)) - (a (n+1) - a n)) -
        (a (n+1) - a n) * (a (n+1) - a n) := by ring
  rw [det, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib, Finset.sum_apply]
  apply sum_congr rfl
  intro ij _
  simp [row, diff, fwdDiff, coeff_sub, Function.iterate_succ_apply]

private theorem cast_double_descFactorial_two (j : ℕ) :
    ((2*j).descFactorial 2 : ℤ) = (2*(j : ℤ)) * (2*(j : ℤ)-1) := by
  cases j with
  | zero => simp [Nat.descFactorial_succ]
  | succ j =>
      rw [Nat.descFactorial_succ (2*(j+1)) 1, Nat.descFactorial_one,
        Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*(j+1) by omega)]
      push_cast
      ring

theorem scaled_gap_top (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℤ)^2 * diff^[2*m-2] (gap m) 0 =
      ((2*m-2).factorial : ℤ) *
        ∑ i ∈ range (m+1),
          (m.choose i : ℤ)^2 * franel i * franel (m-i) *
            (2*(2*(i : ℤ) - (m : ℤ))^2 - m) := by
  let d := 2*m-2
  let w (ij : ℕ × ℕ) : ℤ := (m.choose ij.1 : ℤ)^2 * franel ij.1 * franel ij.2
  let z (ij : ℕ × ℕ) : ℤ :=
    ((2*ij.2).descFactorial 2 : ℤ) - (2*(ij.1 : ℤ)) * (2*(ij.2 : ℤ))
  let k (ij : ℕ × ℕ) : ℤ := 2*(2*(ij.1 : ℤ) - (m : ℤ))^2 - m
  change (m.factorial : ℤ)^2 * diff^[d] (gap m) 0 =
    (d.factorial : ℤ) * ∑ i ∈ range (m+1), w (i,m-i) * k (i,m-i)
  have hwd (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal m) : w ij.swap = w ij := by
    have hc : m.choose ij.1 = m.choose ij.2 :=
      Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm
    change (m.choose ij.2 : ℤ)^2 * franel ij.2 * franel ij.1 =
      (m.choose ij.1 : ℤ)^2 * franel ij.1 * franel ij.2
    rw [← hc]
    ring
  have hexpand : (m.factorial : ℤ)^2 * diff^[d] (gap m) 0 =
      (d.factorial : ℤ) * ∑ ij ∈ antidiagonal m, w ij * z ij := by
    rw [gap_shape, fwdDiff_iter_finsetSum, Finset.sum_apply, mul_sum, mul_sum]
    apply sum_congr rfl
    intro ij hij
    have hs := mem_antidiagonal.mp hij
    have hd : d+0+2=2*m := by omega
    have hd' : d+1+1=2*m := by omega
    have hl := scaled_top_row_product ij.1 ij.2 m 0 2 d hs hd
    have hr := scaled_top_row_product ij.1 ij.2 m 1 1 d hs hd'
    simp only [Function.iterate_zero, id_eq, Function.iterate_one,
      Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_ofNat] at hl hr
    rw [difference_sub, Pi.sub_apply, mul_sub, hl, hr]
    change (d.factorial : ℤ) * w ij * ((2*ij.2).descFactorial 2 : ℤ) -
        (d.factorial : ℤ) * w ij * (2*(ij.1 : ℤ)) * (2*(ij.2 : ℤ)) = _
    dsimp only [z]
    ring
  have hflip : (∑ ij ∈ antidiagonal m, w ij * z ij.swap) =
      ∑ ij ∈ antidiagonal m, w ij * z ij := by
    calc
      _ = ∑ ij ∈ antidiagonal m, (fun p => w p * z p) ij.swap := by
        apply sum_congr rfl
        intro ij hij
        change w ij * z ij.swap = w ij.swap * z ij.swap
        rw [hwd ij hij]
      _ = _ := Finset.Nat.sum_antidiagonal_swap (n := m) (f := fun ij => w ij * z ij)
  have havg : (∑ ij ∈ antidiagonal m, w ij * z ij) =
      ∑ ij ∈ antidiagonal m, w ij * k ij := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    calc
      _ = (∑ ij ∈ antidiagonal m, w ij * z ij) +
          (∑ ij ∈ antidiagonal m, w ij * z ij.swap) := by rw [hflip]; ring
      _ = _ := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro ij hij
        have hcast : (ij.1 : ℤ) + (ij.2 : ℤ) = m := by
          exact_mod_cast (mem_antidiagonal.mp hij)
        change w ij * (((2*ij.2).descFactorial 2 : ℤ) - 2*(ij.1 : ℤ)*(2*(ij.2 : ℤ))) +
          w ij * (((2*ij.1).descFactorial 2 : ℤ) - 2*(ij.2 : ℤ)*(2*(ij.1 : ℤ))) =
            2 * (w ij * (2*(2*(ij.1 : ℤ) - (m : ℤ))^2 - m))
        rw [cast_double_descFactorial_two, cast_double_descFactorial_two, ← hcast]
        ring
  rw [hexpand, havg, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end OMA.Mo491762Leading

namespace OMA.MO491762Franel

open Finset

/-- The sum of the cubed binomial coefficients in row n. -/
def franel (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), (n.choose k) ^ 3

theorem franel_pos (n : ℕ) : 0 < franel n := by
  have h : n.choose 0 ^ 3 ≤ franel n :=
    Finset.single_le_sum (f := fun k => n.choose k ^ 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0 < n + 1))
  have hOne : 1 ≤ franel n := by simpa only [Nat.choose_zero_right, one_pow] using h
  omega

private theorem franel_zero : franel 0 = 1 := by decide
private theorem franel_one : franel 1 = 2 := by decide
private theorem franel_two : franel 2 = 10 := by decide

private theorem franel_pos_rat (n : ℕ) : 0 < (franel n : ℚ) := by
  exact_mod_cast franel_pos n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/reductions/oeis-a242169.R1.H3.R1.lean#L134-L218 (via LTS Wiki)
-- Credit: @nixhound

-- Telescoping certificate and recurrence adapted from the accepted H1 proof by @julianibarz.
private lemma c1 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma c0 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [c1 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma cs (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
  induction e with
  | zero => unfold franel; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem franel_recurrence_rat (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
    (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3
  have term (k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    dsimp only [H]
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    dsimp only [Pc]
    push_cast
    field_simp
    ring
  have htel := Finset.sum_range_sub (H n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
      + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => term k (by simp at hk; omega))
  have h0 : H n 0 = 0 := by simp [H, Pc]
  have h3 : H n (n + 3) = 0 := by simp [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith

private theorem ratio_bounds_step (t x y z : ℚ) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (previousLower : 8 * (t + 1) * x ≤ (t + 2) * y)
    (previousUpper : (t + 3) * y ≤ 8 * (t + 2) * x)
    (recurrence : (t + 3)^2 * z = (7 * (t + 2) * (t + 3) + 2) * y + 8 * (t + 2)^2 * x) :
    8 * (t + 2) * y ≤ (t + 3) * z ∧ (t + 4) * z ≤ 8 * (t + 3) * y := by
  constructor
  · refine le_of_mul_le_mul_right ?_ (show 0 < t + 3 by positivity)
    linear_combination recurrence.symm + (t + 2) * previousUpper + 2 * hy
  · refine le_of_mul_le_mul_right ?_ (show 0 < (t + 1) * (t + 3)^2 by positivity)
    linear_combination (t + 1) * (t + 4) * recurrence +
      ((t + 4) * (t + 2)^2) * previousLower + (5 * t^2 + 16 * t + 8) * hy

/-- Bounds for the next ratio, stated after multiplying by positive denominators. -/
private theorem ratio_bounds (n : ℕ) :
    8 * ((n : ℚ) + 1) * franel (n + 1) ≤ ((n : ℚ) + 2) * franel (n + 2) ∧
    ((n : ℚ) + 3) * franel (n + 2) ≤ 8 * ((n : ℚ) + 2) * franel (n + 1) := by
  induction n with
  | zero => norm_num [franel_one, franel_two]
  | succ n ih =>
    have recurrence := franel_recurrence_rat (n + 1)
    push_cast at recurrence
    have recurrence' : ((n : ℚ) + 3)^2 * franel (n + 3) =
        (7 * ((n : ℚ) + 2) * ((n : ℚ) + 3) + 2) * franel (n + 2) +
          8 * ((n : ℚ) + 2)^2 * franel (n + 1) := by
      linear_combination recurrence
    obtain ⟨hl, hu⟩ := ratio_bounds_step (n : ℚ) (franel (n + 1)) (franel (n + 2)) (franel (n + 3))
      (by positivity) (franel_pos_rat (n + 2)).le ih.1 ih.2 recurrence'
    push_cast
    constructor
    · linear_combination hl
    · linear_combination hu

private def ratio (n : ℕ) : ℚ := (franel (n + 1) : ℚ) / franel n

private theorem ratio_step (n : ℕ) : ratio n ≤ ratio (n + 1) := by
  cases n with
  | zero => norm_num [ratio, franel_zero, franel_one, franel_two]
  | succ n =>
    calc
      ratio (n + 1) ≤ 8 * ((n : ℚ) + 2) / ((n : ℚ) + 3) := by
        apply (div_le_div_iff₀ (franel_pos_rat (n + 1)) (by positivity)).mpr
        linear_combination (ratio_bounds n).2
      _ ≤ ratio (n + 2) := by
        apply (div_le_div_iff₀ (by positivity) (franel_pos_rat (n + 2))).mpr
        have h := (ratio_bounds (n + 1)).1
        push_cast at h
        linear_combination h

theorem franel_product_le {i j : ℕ} (hij : i ≤ j) :
    franel (i + 1) * franel j ≤ franel i * franel (j + 1) := by
  have hmono : Monotone ratio := monotone_nat_of_le_succ ratio_step
  have hr := hmono hij
  change (franel (i + 1) : ℚ) / franel i ≤ (franel (j + 1) : ℚ) / franel j at hr
  have h := (div_le_div_iff₀ (franel_pos_rat i) (franel_pos_rat j)).mp hr
  rw [mul_comm (franel (j + 1) : ℚ)] at h
  exact_mod_cast h

theorem franel_logconvex (n : ℕ) :
    franel (n + 1)^2 ≤ franel n * franel (n + 2) := by
  simpa only [pow_two] using (franel_product_le (show n ≤ n + 1 by omega))

/-- Franel products at mirrored indices are larger at greater distances from the centre. -/
theorem weight_difference_sign (m i : ℕ) (hi : i < m) :
    0 ≤ (2 * (i : ℤ) + 1 - m) *
      (((franel (i + 1) * franel (m - (i + 1)) : ℕ) : ℤ) -
        ((franel i * franel (m - i) : ℕ) : ℤ)) := by
  let j := m - (i + 1)
  have hj : j + 1 = m - i := by dsimp [j]; omega
  have hsum : m = i + j + 1 := by dsimp [j]; omega
  change 0 ≤ (2 * (i : ℤ) + 1 - m) *
    (((franel (i + 1) * franel j : ℕ) : ℤ) - ((franel i * franel (m - i) : ℕ) : ℤ))
  rw [← hj]
  rcases le_total i j with hij | hji
  · have hs : 2 * (i : ℤ) + 1 - m ≤ 0 := by omega
    apply mul_nonneg_of_nonpos_of_nonpos hs
    exact sub_nonpos.mpr (by exact_mod_cast franel_product_le hij)
  · have hs : 0 ≤ 2 * (i : ℤ) + 1 - m := by omega
    apply mul_nonneg hs
    have h : franel i * franel (j + 1) ≤ franel (i + 1) * franel j := by
      simpa only [Nat.mul_comm] using franel_product_le hji
    exact sub_nonneg.mpr (by exact_mod_cast h)

end OMA.MO491762Franel

namespace OMA.MO491762Moment

open Finset

private theorem telescope (b : ℕ → ℤ) (s : ℕ) :
    ∑ i ∈ range s, (b i - b (i + 1)) = b 0 - b s := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih]; ring

/-- A weight which increases away from the centre preserves strict positivity
of the signed second moment of the squared binomial coefficients. -/
theorem weighted_positive (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ)
    (hw : ∀ i ≤ m, 0 < w i)
    (hstep : ∀ i < m, 0 ≤ (2 * (i : ℤ) + 1 - m) * (w (i + 1) - w i)) :
    0 < ∑ i ∈ range (m + 1), (m.choose i : ℤ)^2 * w i * (2 * (2 * (i : ℤ) - m)^2 - m) := by
  let c (i : ℕ) : ℤ := m.choose i
  let b (i : ℕ) : ℤ := (c i)^2 * (i : ℤ)^2 * (2 * (i : ℤ) - m - 1)
  let z (i : ℕ) : ℤ := 2 * (2 * (i : ℤ) - m)^2 - m
  have local_balance (i : ℕ) (hi : i ≤ m) :
      4 * (b (i + 1) - b i) = (c i)^2 * (m - (2 * (m : ℤ) - 1) * z i) := by
    have hc : c (i + 1) * ((i : ℤ) + 1) = c i * ((m : ℤ) - i) := by
      dsimp [c]
      rw [← Nat.cast_sub hi]
      exact_mod_cast Nat.choose_succ_right_eq m i
    have hc2 : c (i + 1)^2 * ((i : ℤ) + 1)^2 = (c i)^2 * ((m : ℤ) - i)^2 := by
      calc
        _ = (c (i + 1) * ((i : ℤ) + 1))^2 := (mul_pow _ _ 2).symm
        _ = (c i * ((m : ℤ) - i))^2 := congrArg (fun t : ℤ => t^2) hc
        _ = _ := mul_pow _ _ 2
    dsimp only [b, z]
    push_cast
    rw [hc2]
    ring
  have b_last : b (m + 1) = 0 := by
    simp [b, c]
  have compare (i : ℕ) (hi : i ∈ range (m + 1)) :
      (m : ℤ) * ((c i)^2 * w i) + 4 * (b i * w i - b (i+1) * w (i+1)) ≤
        (2 * (m : ℤ) - 1) * ((c i)^2 * w i * z i) := by
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcor : 0 ≤ b (i + 1) * (w (i + 1) - w i) := by
      rcases lt_or_eq_of_le him with hlt | rfl
      · have h := mul_nonneg
          (mul_nonneg (sq_nonneg (c (i+1))) (sq_nonneg ((i : ℤ)+1))) (hstep i hlt)
        dsimp only [b]
        push_cast
        nlinarith only [h]
      · simp [b_last]
    have hbalance := congrArg (fun t : ℤ => t * w i) (local_balance i him)
    nlinarith only [hbalance, hcor]
  have summed := sum_le_sum compare
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at summed
  have ht := telescope (fun i => b i * w i) (m + 1)
  change (∑ i ∈ range (m+1), (b i * w i - b (i+1) * w (i+1))) =
    b 0 * w 0 - b (m+1) * w (m+1) at ht
  have b_first : b 0 = 0 := by simp [b]
  rw [ht, b_first, b_last] at summed
  simp only [zero_mul, sub_zero, mul_zero, add_zero] at summed
  have hmass : 0 < ∑ i ∈ range (m + 1), (c i)^2 * w i := by
    apply sum_pos'
    · intro i hi
      exact mul_nonneg (sq_nonneg _) (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi))).le
    · exact ⟨0, by simp, by simpa [c] using hw 0 (Nat.zero_le m)⟩
  have hmz : 0 < (m : ℤ) := by exact_mod_cast hm
  have hp := lt_of_lt_of_le (mul_pos hmz hmass) summed
  exact pos_of_mul_pos_right hp (by omega)

end OMA.MO491762Moment

namespace OMA.Mo491762Leading

private theorem franel_cast (i : ℕ) :
    franel i = (OMA.MO491762Franel.franel i : ℤ) := by
  simp [franel, OMA.MO491762Franel.franel]

theorem top_positive (m : ℕ) (hm : 0 < m) : 0 < diff^[2*m-2] (gap m) 0 := by
  let w (i : ℕ) : ℤ := (OMA.MO491762Franel.franel i * OMA.MO491762Franel.franel (m-i) : ℕ)
  have hw (i : ℕ) (_hi : i ≤ m) : 0 < w i := by
    change (0 : ℤ) < ((OMA.MO491762Franel.franel i * OMA.MO491762Franel.franel (m-i) : ℕ) : ℤ)
    exact_mod_cast Nat.mul_pos (OMA.MO491762Franel.franel_pos i) (OMA.MO491762Franel.franel_pos (m-i))
  have hp := OMA.MO491762Moment.weighted_positive m hm w hw
    (fun i hi => OMA.MO491762Franel.weight_difference_sign m i hi)
  have hsum : 0 < ∑ i ∈ Finset.range (m+1),
      (m.choose i : ℤ)^2 * franel i * franel (m-i) * (2*(2*(i : ℤ)-m)^2-m) := by
    simpa only [w, franel_cast, Nat.cast_mul, mul_assoc] using hp
  have hscaled := scaled_gap_top m hm
  have hpos : 0 < (m.factorial : ℤ)^2 * diff^[2*m-2] (gap m) 0 := by
    rw [hscaled]
    exact mul_pos (by positivity) hsum
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

end OMA.Mo491762Leading

theorem OMA.solution : OMA.R_mo_491762_R1.H1 := by
  intro m hm
  exact OMA.Mo491762Leading.top_positive m (by omega)
