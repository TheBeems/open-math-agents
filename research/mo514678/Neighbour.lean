import Mathlib

/-!
# Neighbours of adjacent opposite entries in MathOverflow 514678

In the signed path of https://mathoverflow.net/questions/514678, a triple
`(a, -a, c)` has discriminant `a^2 - 4*a*c`. The lemmas below determine
exactly when this is an integer square from the squarefree decomposition
of `a`. Reversal gives the corresponding criterion for preceding entries.
-/

namespace DiscriminantNeighbours

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/oeis-a328538.lean#L1300-L1302 (via LTS Wiki)
private lemma int_sq_emod_two (x : ℤ) : (x ^ 2) % 2 = x % 2 := by
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h | h <;> simp [sq, Int.mul_emod, h]

private lemma dvd_of_squarefree_mul_sq_dvd_sq {s t r : ℤ}
    (hs : Squarefree s) (ht : t ≠ 0) (h : s * t ^ 2 ∣ r ^ 2) :
    s * t ∣ r := by
  obtain ⟨q, hq⟩ := h
  have htSq : t ^ 2 ∣ r ^ 2 := ⟨s * q, by rw [hq]; ring⟩
  obtain ⟨u, hu⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp htSq
  have hcancel : t ^ 2 * u ^ 2 = t ^ 2 * (s * q) := calc
    t ^ 2 * u ^ 2 = r ^ 2 := by rw [hu, mul_pow]
    _ = t ^ 2 * (s * q) := by rw [hq]; ring
  have hdiv : s ∣ u ^ 2 := ⟨q, mul_left_cancel₀ (pow_ne_zero 2 ht) hcancel⟩
  obtain ⟨k, hk⟩ := (hs.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hdiv
  exact ⟨k, by rw [hu, hk]; ring⟩

/-- Every allowed successor of `(s*t², -s*t²)` is `s*k*(t-k)` for some integer `k`. -/
theorem square_iff_antipodal_successor {s t c : ℤ} (hs : Squarefree s) (ht : t ≠ 0) :
    IsSquare ((s * t ^ 2) ^ 2 - 4 * (s * t ^ 2) * c) ↔
      ∃ k : ℤ, c = s * k * (t - k) := by
  let a := s * t ^ 2
  change IsSquare (a ^ 2 - 4 * a * c) ↔ _
  have ha : a ≠ 0 := mul_ne_zero hs.ne_zero (pow_ne_zero 2 ht)
  constructor
  · rintro ⟨z, hz⟩
    have hzSq : z ^ 2 = a ^ 2 - 4 * a * c := by simpa [pow_two] using hz.symm
    have hparity : z % 2 = a % 2 := by
      rw [← int_sq_emod_two z, ← int_sq_emod_two a, hzSq,
        show 4 * a * c = 2 * (2 * (a * c)) by ring]
      omega
    let r := (a + z) / 2
    have hr : 2 * r = a + z := by dsimp [r]; omega
    have hroot : r * (a - r) = a * c := by
      have hrewrite : z = 2 * r - a := by omega
      rw [hrewrite] at hzSq
      nlinarith only [hzSq]
    have hdiv : s * t ^ 2 ∣ r ^ 2 := ⟨r - c, by
      change r ^ 2 = a * (r - c)
      nlinarith only [hroot]⟩
    obtain ⟨k, hk⟩ := dvd_of_squarefree_mul_sq_dvd_sq hs ht hdiv
    refine ⟨k, mul_left_cancel₀ ha ?_⟩
    calc
      a * c = r * (a - r) := hroot.symm
      _ = a * (s * k * (t - k)) := by rw [hk]; dsimp [a]; ring
  · rintro ⟨k, rfl⟩
    refine ⟨s * t * (t - 2 * k), ?_⟩
    dsimp [a]
    ring

/-- For squarefree `a`, the successors of `(a,-a)` are the signed triangular multiples
`-a*k*(k+1)`. -/
theorem square_iff_squarefree_antipodal_successor {a c : ℤ} (ha : Squarefree a) :
    IsSquare (a ^ 2 - 4 * a * c) ↔ ∃ k : ℤ, c = -a * k * (k + 1) := by
  have h := square_iff_antipodal_successor (c := c) ha (t := 1) (by norm_num)
  simp only [one_pow, mul_one] at h
  rw [h]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    ring

/-- Above half the interval radius, a positive squarefree first entry forces successor zero. -/
theorem squarefree_antipodal_successor_eq_zero {a c N : ℤ}
    (ha : 0 < a) (hs : Squarefree a) (hc : |c| ≤ N) (hN : N < 2 * a) :
    IsSquare (a ^ 2 - 4 * a * c) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (square_iff_squarefree_antipodal_successor hs).mp h
    by_cases hz : k = 0 ∨ k = -1
    · rcases hz with h0 | h1
      · simpa [h0] using hk
      · simpa [h1] using hk
    have hmin : 2 ≤ k * (k + 1) := by
      have hkBounds : k ≤ -2 ∨ 1 ≤ k := by omega
      rcases hkBounds with hneg | hpos
      · have hm := mul_nonneg (show 0 ≤ 1 - k by omega) (show 0 ≤ -2 - k by omega)
        nlinarith only [hm]
      · have hm := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ k + 2 by omega)
        nlinarith only [hm]
    have hmul := mul_le_mul_of_nonneg_left hmin ha.le
    have hbound := (abs_le.mp hc).1
    exfalso
    nlinarith only [hmul, hbound, hk, hN]
  · rintro rfl
    exact ⟨a, by ring⟩

end DiscriminantNeighbours

#print axioms DiscriminantNeighbours.square_iff_antipodal_successor
#print axioms DiscriminantNeighbours.square_iff_squarefree_antipodal_successor
#print axioms DiscriminantNeighbours.squarefree_antipodal_successor_eq_zero
