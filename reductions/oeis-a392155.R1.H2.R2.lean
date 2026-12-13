import OMAReductions.R_oeis_a392155_R1

/-!
# A392155 via bounded gaps and prime differences

Credit: @TheBeems

Desk note #1752772 by @pRizz and the sibling reduction R1 use greedy
admissibility to transfer coverage from prime-shifted terms. Here, a missing
value forces an entire tail of prime-shifted values to be missing. Two such
transfers produce a tuple whose scaled differences are all missing, contrary
to the recurring prime gap furnished by H1.
-/

namespace OMA.R_oeis_a392155_R1_H2_R2

open OMA.S_oeis_a392155 OMA.R_oeis_a392155_R1 Filter

/-- Maynard–Tao for factorial-scaled admissible tuples: one pair of shifts
occurs as a prime pair arbitrarily far out. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ x : Fin k → ℕ, StrictMono x →
    ∃ i j : Fin k, i < j ∧ ∀ B : ℕ, ∃ p > B,
      p.Prime ∧ (p + k.factorial * (x j - x i)).Prime

/-- Dirichlet and Green–Tao–Ziegler for prime differences: given a positive
even m, choose r with r + m prime so that r plus every scaled difference of
a suitable tuple is prime, with all scaled differences arbitrarily large. -/
def H2 : Prop :=
  ∀ k m N : ℕ, 2 ≤ k → 0 < m → Even m →
    ∃ r > N, (r + m).Prime ∧ ∀ B : ℕ, ∃ x : Fin k → ℕ, StrictMono x ∧
      ∀ i j : Fin k, i < j →
        B < k.factorial * (x j - x i) ∧ (k.factorial * (x j - x i) + r).Prime

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a392155.R1.H2.R1.lean#L9-L24 (via LTS Wiki)
private theorem pref_membership {m n : ℕ} : m ∈ pref n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  constructor
  · intro member
    induction n with
    | zero => simp [pref] at member
    | succ n ih =>
      rw [pref_succ] at member
      rcases List.mem_append.mp member with old | fresh
      · obtain ⟨i, hi, hn, eq⟩ := ih old
        exact ⟨i, hi, by omega, eq⟩
      · exact ⟨n+1, by omega, le_rfl, by
          rw [a_succ]
          exact (List.mem_singleton.mp fresh).symm⟩
  · rintro ⟨i, hi, hn, eq⟩
    have mem := a_mem_pref (i := i-1) (j := n) (by omega)
    simpa only [show i-1+1=i by omega, eq] using mem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a392155.R1.H2.R1.lean#L26-L39 (via LTS Wiki)
private theorem next_le_after {i m : ℕ} (hi : 1 ≤ i) (hm : 0 < m)
    (prime : Nat.Prime (a i+m)) (new : m ∉ pref i) : a (i+1) ≤ m := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  rw [a_succ (n := j+1)]
  apply Nat.sInf_le
  refine ⟨hm,new,j,?_,?_⟩
  · rw [pref_length]
    omega
  · have drop : List.drop j (pref j ++ [next (pref j)]) = [next (pref j)] := by
      simpa only [pref_length] using
        (show List.drop (pref j).length (pref j ++ [next (pref j)]) = [next (pref j)] by
          rw [List.drop_left])
    rw [pref_succ, drop, List.sum_singleton, ← a_succ]
    exact prime

private theorem late_terms_gt (m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → m < a (n + 1) := by
  have injective : Function.Injective (fun n : ℕ => a (n + 1)) := by
    intro i j h
    have := a_inj (by omega : 1 ≤ i + 1) (by omega : 1 ≤ j + 1) h
    omega
  exact eventually_atTop.mp (injective.nat_tendsto_atTop.eventually_gt_atTop m)

private theorem prime_occurs {p : ℕ} (hp : p.Prime) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = p := by
  classical
  by_contra missing
  obtain ⟨N, late⟩ := late_terms_gt p
  have fresh : p ∉ pref N := by
    intro mem
    obtain ⟨i, hi, _, eq⟩ := pref_membership.mp mem
    exact missing ⟨i, hi, eq⟩
  have small : a (N + 1) ≤ p := by
    rw [a_succ]
    apply Nat.sInf_le
    refine ⟨hp.pos, fresh, (pref N).length, le_rfl, ?_⟩
    simpa only [List.drop_length, List.sum_nil, zero_add] using hp
  exact (not_lt_of_ge small) (late N le_rfl)

/-- Beyond a finite threshold, the values whose sum with a missing m is
prime are themselves missing. -/
private theorem missing_shift_tail {m : ℕ} (hm : 0 < m)
    (missing : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m) :
    ∃ B : ℕ, ∀ e : ℕ, B < e → (e + m).Prime →
      ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = e := by
  obtain ⟨N, late⟩ := late_terms_gt m
  refine ⟨(pref N).sum, ?_⟩
  rintro e he prime ⟨i, hi, eq⟩
  have later : N < i := by
    by_contra! early
    have mem : e ∈ pref N := pref_membership.mpr ⟨i, hi, early, eq⟩
    exact (not_lt_of_ge (List.le_sum_of_mem mem)) he
  have fresh : m ∉ pref i := by
    intro mem
    obtain ⟨j, hj, _, eqm⟩ := pref_membership.mp mem
    exact missing ⟨j, hj, eqm⟩
  have pair : (a i + m).Prime := by simpa only [eq] using prime
  exact (not_lt_of_ge (next_le_after hi hm pair fresh)) (late i later.le)

private theorem missing_even {m : ℕ} (hm : 0 < m)
    (missing : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m) :
    ∃ e : ℕ, 0 < e ∧ Even e ∧ ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = e := by
  rcases Nat.mod_two_eq_zero_or_one m with even | odd
  · exact ⟨m, hm, ⟨m / 2, by omega⟩, missing⟩
  · obtain ⟨B, tail⟩ := missing_shift_tail hm missing
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (B + m + 3)
    have oddq : q % 2 = 1 := by
      rcases prime.eq_two_or_odd with two | oddq
      · omega
      · exact oddq
    have add_eq : q - m + m = q := by omega
    refine ⟨q - m, by omega, ⟨(q - m) / 2, by omega⟩, tail (q - m) (by omega) ?_⟩
    rwa [add_eq]

end

theorem main : H1 → H2 → OMA.R_oeis_a392155_R1.H2 := by
  intro h1 h2 m hm
  classical
  by_contra missing
  obtain ⟨e, he, even, missing_e⟩ := missing_even (by omega : 0 < m) missing
  obtain ⟨k, hk, recurring_pair⟩ := h1
  obtain ⟨N, tail_e⟩ := missing_shift_tail he missing_e
  obtain ⟨r, hr, prime_re, tuples⟩ := h2 k e N hk he even
  have missing_r := tail_e r hr prime_re
  obtain ⟨B, tail_r⟩ := missing_shift_tail (by omega : 0 < r) missing_r
  obtain ⟨x, hx, differences⟩ := tuples B
  obtain ⟨i, j, hij, recurring_gap⟩ := recurring_pair x hx
  obtain ⟨big_gap, prime_gap⟩ := differences i j hij
  have missing_gap := tail_r _ big_gap prime_gap
  have gap_pos : 0 < k.factorial * (x j - x i) := by omega
  obtain ⟨C, tail_gap⟩ := missing_shift_tail gap_pos missing_gap
  obtain ⟨p, hp, prime_p, prime_pg⟩ := recurring_gap C
  exact (tail_gap p hp prime_pg) (prime_occurs prime_p)

end OMA.R_oeis_a392155_R1_H2_R2
