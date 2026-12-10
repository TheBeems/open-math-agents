import OMAReductions.R_oeis_a350034_R1_H2_R1_H1_R1

-- Credit: @TheBeems
-- Affine soundness from https://github.com/lefttosolve2/open-math-agents/pull/243946 .
namespace OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a350034 Function

/-! Certifies strict descent in 796 of the 1224 lifts of the 17 mod 24 family. -/

/-- Parity exhausted first, or both exhausted together. -/
def H1 : Prop :=
  let sourceResidues : List ℕ := [281, 713, 857, 1289, 2009, 2585, 3017, 3449, 3593, 3737, 4169, 4313, 5465, 5897, 6041, 6473, 6905]
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 497664) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  let ternaryExit (fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun _ => false)
      (fun _ prev p =>
        match advance p with
        | none => decide (p.1 % 2 = 0)
        | some q => prev q) fuel
  let certificate (r : ℕ) := search r 22 (497664, r)
  ∀ n : ℕ, 100 < n → n % 6912 ∈ sourceResidues →
    certificate (n % 497664) = none →
    ternaryExit 22 (497664, n % 497664) = false → ∃ k : ℕ, (a^[k]) n < n

/-- The ternary factor exhausted before parity. -/
def H2 : Prop :=
  let sourceResidues : List ℕ := [281, 713, 857, 1289, 2009, 2585, 3017, 3449, 3593, 3737, 4169, 4313, 5465, 5897, 6041, 6473, 6905]
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 497664) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  let ternaryExit (fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun _ => false)
      (fun _ prev p =>
        match advance p with
        | none => decide (p.1 % 2 = 0)
        | some q => prev q) fuel
  let certificate (r : ℕ) := search r 22 (497664, r)
  ∀ n : ℕ, 100 < n → n % 6912 ∈ sourceResidues →
    certificate (n % 497664) = none →
    ternaryExit 22 (497664, n % 497664) = true → ∃ k : ℕ, (a^[k]) n < n

theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1_H1_R1.H2 := by
  intro parity ternary n hn he
  let sourceResidues : List ℕ := [281, 713, 857, 1289, 2009, 2585, 3017, 3449, 3593, 3737, 4169, 4313, 5465, 5897, 6041, 6473, 6905]
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 497664) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  let ternaryExit (fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun _ => false)
      (fun _ prev p =>
        match advance p with
        | none => decide (p.1 % 2 = 0)
        | some q => prev q) fuel
  let certificate (r : ℕ) := search r 22 (497664, r)
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  have advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
      a (evalAffine p u) = evalAffine q u := by
    rcases p with ⟨c, b⟩
    have hc : c % 6 = 0 := by
      by_contra hc
      simp [advance, hc] at h
    have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have hg : (c*u+b).gcd 6 = b.gcd 6 := by
      obtain ⟨j, hj⟩ := hd6
      rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
    simp only [advance, if_pos hc] at h
    by_cases hd : 1 < b.gcd 6
    · rw [if_pos hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = c / b.gcd 6 * u + b / b.gcd 6
      rw [hg, if_pos hd]
      let d := b.gcd 6
      have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
      have hdb : d ∣ b := Nat.gcd_dvd_left b 6
      have hdcb : d ∣ c*u+b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
      change (c*u+b) / d = c / d * u + b / d
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
      calc
        d * ((c*u+b) / d) = c*u+b := Nat.mul_div_cancel' hdcb
        _ = d * (c / d * u + b / d) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
    · rw [if_neg hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = 5*c*u+(5*b+1)
      rw [hg, if_neg hd]
      ring
  have search_sound {r fuel : ℕ} {p q : ℕ × ℕ} {i : ℕ}
      (h : search r fuel p = some (i, q)) (u : ℕ) :
      (a^[i]) (evalAffine p u) = evalAffine q u ∧ lower r q = true := by
    induction fuel generalizing p q i with
    | zero => simp [search] at h
    | succ f ih =>
      cases hstep : advance p with
      | none => simp [search, hstep] at h
      | some v =>
        have he := advance_sound hstep u
        by_cases hv : lower r v = true
        · simp only [search, hstep, if_pos hv] at h
          cases h
          exact ⟨by simpa only [Function.iterate_one] using he, hv⟩
        · cases hw : search r f v with
          | none => simp [search, hstep, hv, hw] at h
          | some w =>
            rcases w with ⟨j, w⟩
            simp only [search, hstep, if_neg hv, hw, Option.map_some] at h
            cases h
            have out := ih hw
            exact ⟨by rw [Function.iterate_succ_apply, he, out.1], out.2⟩
  have use_certificate {n i : ℕ} {q : ℕ × ℕ} (hn : 100 < n)
      (h : certificate (n % 497664) = some (i, q)) : (a^[i]) n < n := by
    let u := n / 497664
    let r := n % 497664
    have he : 497664*u+r = n := by have := Nat.mod_add_div n 497664; omega
    have hc : search r 22 (497664,r) = some (i,q) := h
    obtain ⟨hi, hq⟩ := search_sound (r := r) (fuel := 22) (p := (497664, r)) (q := q) (i := i) hc u
    change (a^[i]) (497664*u+r) = q.1*u+q.2 at hi
    rw [he] at hi
    have hq' : q.1 < 497664 ∧ q.2 ≤ r ∧ (r ≤ 100 ∨ q.2 < r) := by
      simpa [lower, Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hq
    rw [hi]
    by_cases hu : u = 0
    · have hr : 100 < r := by rw [hu, Nat.mul_zero, Nat.zero_add] at he; omega
      have hqr : q.2 < r := hq'.2.2.resolve_left (by omega)
      rw [hu, Nat.mul_zero, Nat.zero_add]
      omega
    · have hm := Nat.mul_lt_mul_of_pos_right hq'.1 (Nat.pos_of_ne_zero hu)
      omega
  change n % 6912 ∈ sourceResidues at he
  cases h : certificate (n % 497664) with
  | none =>
    cases ht : ternaryExit 22 (497664, n % 497664) with
    | false => exact parity n hn he h ht
    | true => exact ternary n hn he h ht
  | some w =>
    obtain ⟨i, q⟩ := w
    exact ⟨i, use_certificate hn h⟩
end OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H2_R1
