import OMAReductions.R_oeis_a350034_R1_H2_R1

/-!
Lift the surviving five-modulo-twelve classes from 432 to 3456.
The affine certificate removes 34 of the 88 lifts; split the remaining
54 classes into the lower and upper halves of the modulus.
-/

namespace OMA.R_oeis_a350034_R1_H2_R1_H1_R1

open OMA.S_oeis_a350034 Function

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e98db32669600d5c43e852aebc3e73bd47d4010d/reductions/oeis-a350034.R1.H2.R1.lean
-- The accepted affine certificate is reused with a larger modulus and
-- a finite check restricted to this companion residue family.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem certified_descent {n : ℕ} (hn : 100 < n)
    (hfive : n % 12 = 5) (h432 : n % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ))
    (hlift : n % 3456 ∉ ([137,149,173,221,281,317,365,437,509,605,713,749,797,857,1013,1037,1085,1289,1301,1373,1469,1517,1589,1613,1661,1865,1877,1901,1949,2009,2045,2093,2165,2237,2333,2441,2453,2477,2525,2585,2741,2765,2813,2885,2957,3017,3029,3101,3197,3245,3317,3341,3389,3449] : List ℕ)) :
    ∃ k : ℕ, (a^[k]) n < n := by
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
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

  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 3456) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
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

  let certificate (r : ℕ) := search r 12 (3456, r)
  have certificate_complete : ∀ r : Fin 3456,
      r.val % 12 = 5 → r.val % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) →
      r.val ∉ ([137,149,173,221,281,317,365,437,509,605,713,749,797,857,1013,1037,1085,1289,1301,1373,1469,1517,1589,1613,1661,1865,1877,1901,1949,2009,2045,2093,2165,2237,2333,2441,2453,2477,2525,2585,2741,2765,2813,2885,2957,3017,3029,3101,3197,3245,3317,3341,3389,3449] : List ℕ) → (certificate r.val).isSome = true := by
    decide +kernel
  have use_certificate {n i : ℕ} {q : ℕ × ℕ} (hn : 100 < n)
      (h : certificate (n % 3456) = some (i, q)) : (a^[i]) n < n := by
    let u := n / 3456
    let r := n % 3456
    have he : 3456*u+r = n := by have := Nat.mod_add_div n 3456; omega
    have hc : search r 12 (3456,r) = some (i,q) := h
    obtain ⟨hi, hq⟩ := search_sound (r := r) (fuel := 12) (p := (3456, r)) (q := q) (i := i) hc u
    change (a^[i]) (3456*u+r) = q.1*u+q.2 at hi
    rw [he] at hi
    have hq' : q.1 < 3456 ∧ q.2 ≤ r ∧ (r ≤ 100 ∨ q.2 < r) := by
      simpa [lower, Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hq
    rw [hi]
    by_cases hu : u = 0
    · have hr : 100 < r := by rw [hu, Nat.mul_zero, Nat.zero_add] at he; omega
      have hqr : q.2 < r := hq'.2.2.resolve_left (by omega)
      rw [hu, Nat.mul_zero, Nat.zero_add]
      omega
    · have hm := Nat.mul_lt_mul_of_pos_right hq'.1 (Nat.pos_of_ne_zero hu)
      omega

  have hmod12 : (n % 3456) % 12 = 5 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 3456)]
    exact hfive
  have hmod432 : (n % 3456) % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 432 ∣ 3456)]
    exact h432
  have hsome := certificate_complete ⟨n % 3456, Nat.mod_lt _ (by decide)⟩ hmod12 hmod432 hlift
  cases hc : certificate (n % 3456) with
  | none => simp [hc] at hsome
  | some w =>
    obtain ⟨i,q⟩ := w
    exact ⟨i, use_certificate hn hc⟩

/-- Descent on the lower half of the uncertified lifts. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 3456 < 1728 →
  n % 3456 ∈ ([137,149,173,221,281,317,365,437,509,605,713,749,797,857,1013,1037,1085,1289,1301,1373,1469,1517,1589,1613,1661,1865,1877,1901,1949,2009,2045,2093,2165,2237,2333,2441,2453,2477,2525,2585,2741,2765,2813,2885,2957,3017,3029,3101,3197,3245,3317,3341,3389,3449] : List ℕ) →
  ∃ k : ℕ, (a^[k]) n < n

/-- Descent on the upper half of the uncertified lifts. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1728 ≤ n % 3456 →
  n % 3456 ∈ ([137,149,173,221,281,317,365,437,509,605,713,749,797,857,1013,1037,1085,1289,1301,1373,1469,1517,1589,1613,1661,1865,1877,1901,1949,2009,2045,2093,2165,2237,2333,2441,2453,2477,2525,2585,2741,2765,2813,2885,2957,3017,3029,3101,3197,3245,3317,3341,3389,3449] : List ℕ) →
  ∃ k : ℕ, (a^[k]) n < n

theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1.H1 := by
  intro hlow hhigh n hn hfive h432
  by_cases hmem : n % 3456 ∈ ([137,149,173,221,281,317,365,437,509,605,713,749,797,857,1013,1037,1085,1289,1301,1373,1469,1517,1589,1613,1661,1865,1877,1901,1949,2009,2045,2093,2165,2237,2333,2441,2453,2477,2525,2585,2741,2765,2813,2885,2957,3017,3029,3101,3197,3245,3317,3341,3389,3449] : List ℕ)
  · by_cases hhalf : n % 3456 < 1728
    · exact hlow n hn hhalf hmem
    · exact hhigh n hn (by omega) hmem
  · exact certified_descent hn hfive h432 hmem

end OMA.R_oeis_a350034_R1_H2_R1_H1_R1
