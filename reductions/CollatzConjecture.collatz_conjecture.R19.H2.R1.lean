import OMAReductions.R_CollatzConjecture_collatz_conjecture_R19
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
-- Credit: @TheBeems
/-!
An all-prefix arithmetic reduction of odd Collatz convergence. A same-slice coalescence witness with distortion at most 16/3 yields an exact necessary trajectory-prefix bound for the least bad start. Inspired by the public Witness-State-Theory Collatz witness-preservation methods. Both residual convergence obligations remain open.
-/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R19_H2_R1
open CollatzConjecture
open scoped BigOperators
private def Bad (n : ℕ) : Prop := ¬ ∃ t : ℕ, collatzStep^[t] n = 1

private theorem goodStep (n : ℕ) : (∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1) ↔ (∃ t : ℕ, collatzStep^[t] n = 1) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      have h : n = 1 := by simpa using ht
      subst n
      exact ⟨2, by decide⟩
    | succ t => exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩

private theorem badIter (j n : ℕ) : Bad (collatzStep^[j] n) ↔ Bad n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (not_congr (goodStep _)).trans ih

private theorem evenC (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  unfold collatzStep
  rw [if_pos ⟨n/2, by omega⟩]

private theorem oddC (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  unfold collatzStep
  have hn : ¬Even n := by rintro ⟨k,hk⟩; omega
  rw [if_neg hn]

private theorem halfPow (e y : ℕ) : collatzStep^[e] ((2:ℕ)^e*y)=y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, show (2:ℕ)^(e+1)*y=2*(2^e*y) by rw [pow_succ]; ring,
      evenC _ (by omega), show 2*(2^e*y)/2=2^e*y by omega, ih]

private theorem realOddEdge (n e y : ℕ) (hn : n%2=1) (he : 3*n+1=2^e*y) :
    collatzStep^[e+1] n=y := by
  rw [Function.iterate_succ_apply, oddC _ hn, he, halfPow]

private def grow (n : ℕ) : ℕ := 4*n+1

private theorem growBadIff (n : ℕ) (ho : n%2=1) : Bad (grow n) ↔ Bad n := by
  have he : collatzStep^[3] (grow n) = collatzStep n := by
    rw [oddC n ho]
    exact realOddEdge (grow n) 2 (3*n+1) (by unfold grow; omega) (by unfold grow; ring)
  have h := badIter 3 (grow n)
  rw [he] at h
  exact h.symm.trans (not_congr (goodStep n))


private def clock (e : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => clock e k+e k

private def Word (n k : ℕ) (x e : ℕ→ℕ) : Prop :=
  x 0=n ∧
  (∀ i≤k, x i%2=1) ∧
  (∀ i<k, 0<e i ∧ 3*x i+1=2^(e i)*x (i+1))

private theorem reachWord (n k : ℕ) (x e : ℕ→ℕ) (h : Word n k x e) :
    ∃ t : ℕ, collatzStep^[t] n=x k := by
  induction k with
  | zero => exact ⟨0, by simpa using h.1.symm⟩
  | succ k ih =>
    have hw : Word n k x e :=
      ⟨h.1, fun i hi => h.2.1 i (by omega), fun i hi=>h.2.2 i (by omega)⟩
    obtain ⟨t,ht⟩ := ih hw
    have he := realOddEdge (x k) (e k) (x (k+1))
      (h.2.1 k (by omega)) ((h.2.2 k (by omega)).2)
    refine ⟨e k+1+t, ?_⟩
    rw [Function.iterate_add_apply,ht,he]

/-- Actual odd-orbit coalescence to 1 mod 12 with distortion at most 16/3.
The expensive residue 4 mod 9 reduces recursively via exact inverse steps 2,1. -/
private theorem back16 (y : ℕ) (hy : y%2=1) :
    ∃ z : ℕ, z%12=1 ∧ 3*z≤16*y ∧ (Bad z ↔ Bad y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h0 : y%3=0
    · refine ⟨grow y, ?_, ?_, growBadIff y hy⟩ <;> unfold grow <;> omega
    by_cases h2 : y%3=2
    · let t : ℕ := 2*(y/3)+1
      have he : 3*t+1=2^1*y := by dsimp [t]; norm_num <;> omega
      have ht := realOddEdge t 1 y (by dsimp [t]; omega) he
      have hb : Bad t ↔ Bad y := by
        simpa only [ht] using (badIter (1+1) t).symm
      obtain ⟨z,hz,hbound,hbad⟩ := ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
      exact ⟨z,hz,by dsimp [t] at hbound; omega,hbad.trans hb⟩
    have hcases : y%9=1 ∨ y%9=4 ∨ y%9=7 := by omega
    rcases hcases with h|h|h
    · let z : ℕ := 12*(y/9)+1
      have he : 3*z+1=2^2*y := by dsimp [z]; norm_num <;> omega
      have hz := realOddEdge z 2 y (by dsimp [z]; omega) he
      refine ⟨z,by dsimp [z]; omega,by dsimp [z]; omega,?_⟩
      simpa only [hz] using (badIter (2+1) z).symm
    · let t : ℕ := 12*(y/9)+5
      let u : ℕ := 8*(y/9)+3
      have het : 3*t+1=2^2*y := by dsimp [t]; norm_num <;> omega
      have heu : 3*u+1=2^1*t := by dsimp [t,u]; norm_num <;> omega
      have ht := realOddEdge t 2 y (by dsimp [t]; omega) het
      have hu := realOddEdge u 1 t (by dsimp [u]; omega) heu
      have hbt : Bad t ↔ Bad y := by
        simpa only [ht] using (badIter (2+1) t).symm
      have hbu : Bad u ↔ Bad t := by
        simpa only [hu] using (badIter (1+1) u).symm
      obtain ⟨z,hz,hbound,hbad⟩ := ih u (by dsimp [u]; omega) (by dsimp [u]; omega)
      exact ⟨z,hz,by dsimp [u] at hbound; omega,hbad.trans (hbu.trans hbt)⟩
    · let z : ℕ := 48*(y/9)+37
      have he : 3*z+1=2^4*y := by dsimp [z]; norm_num <;> omega
      have hz := realOddEdge z 4 y (by dsimp [z]; omega) he
      refine ⟨z,by dsimp [z]; omega,by dsimp [z]; omega,?_⟩
      simpa only [hz] using (badIter (4+1) z).symm

/-- Exact multiplicative envelope under the lower bound forced by minimum badness.
No real arithmetic or statistical estimate occurs. -/
private theorem prefixBudget (n k : ℕ) (x e : ℕ → ℕ)
    (h0 : x 0=n)
    (hs : ∀ i<k, 3*x i+1=2^(e i)*x (i+1))
    (hm : ∀ i≤k, 3*n≤16*x i)
    (hk : 16*k≤9*n) :
    (9*n-16*k)*2^(clock e k)*x k≤9*n*n*3^k := by
  induction k with
  | zero => simp [clock,h0]
  | succ k ih =>
    have hprev := ih (fun i hi=>hs i (by omega)) (fun i hi=>hm i (by omega)) (by omega)
    let B : ℕ := 9*n-16*(k+1)
    have hB : B+16=9*n-16*k := by dsimp [B]; omega
    have hcoef : B≤48*x k := by
      have hh := hm k (by omega)
      dsimp [B]
      omega
    have hlocal : B*(3*x k+1)≤3*(B+16)*x k := by
      nlinarith only [hcoef]
    have hstep := hs k (by omega)
    calc
      (9*n-16*(k+1))*2^(clock e (k+1))*x (k+1) =
          2^(clock e k)*(B*(2^(e k)*x (k+1))) := by
            simp only [clock,pow_add,B]
            ring
      _ = 2^(clock e k)*(B*(3*x k+1)) := by rw [←hstep]
      _ ≤ 2^(clock e k)*(3*(B+16)*x k) := Nat.mul_le_mul_left _ hlocal
      _ = 3*((9*n-16*k)*2^(clock e k)*x k) := by rw [hB]; ring
      _ ≤ 3*(9*n*n*3^k) := Nat.mul_le_mul_left _ hprev
      _ = 9*n*n*3^(k+1) := by rw [pow_succ]; ring

private theorem prefixBarrier (n k : ℕ) (x e : ℕ → ℕ) (hn : 0<n)
    (h0 : x 0=n)
    (hs : ∀ i<k, 3*x i+1=2^(e i)*x (i+1))
    (hm : ∀ i≤k, 3*n≤16*x i)
    (hk : 16*k≤9*n) :
    (9*n-16*k)*2^(clock e k)≤48*n*3^k := by
  let B : ℕ := 9*n-16*k
  let P : ℕ := 2^(clock e k)
  have hupper : B*P*x k≤9*n*n*3^k := prefixBudget n k x e h0 hs hm hk
  have hlower := hm k (by omega)
  have hfin : (3*n)*(B*P)≤(3*n)*(48*n*3^k) := by
    calc
      _ = (B*P)*(3*n) := by ring
      _ ≤ (B*P)*(16*x k) := Nat.mul_le_mul_left _ hlower
      _ = 16*(B*P*x k) := by ring
      _ ≤ 16*(9*n*n*3^k) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- A minimum counterexample in the slice obeys the exact barrier at every
actual prefix with 16*k≤9*n. -/
private theorem minimumBadPrefixBarrier (n k : ℕ) (x e : ℕ → ℕ)
    (hn : n%12=1) (hb : Bad n)
    (hmin : ∀ z : ℕ, z%12=1 → Bad z → n≤z)
    (hw : Word n k x e) (hk : 16*k≤9*n) :
    (9*n-16*k)*2^(clock e k)≤48*n*3^k := by
  apply prefixBarrier n k x e (by omega) hw.1 (fun i hi=>(hw.2.2 i hi).2) _ hk
  intro i hi
  have hp : Word n i x e :=
    ⟨hw.1,fun j hj=>hw.2.1 j (by omega),fun j hj=>hw.2.2 j (by omega)⟩
  obtain ⟨t,ht⟩ := reachWord n i x e hp
  have hb' : Bad (x i) := by
    have h := (badIter t n).mpr hb
    rwa [ht] at h
  obtain ⟨z,hz,hbound,hbad⟩ := back16 (x i) (hw.2.1 i hi)
  have hsmall := hmin z hz (hbad.mpr hb')
  omega

/-- Consequence on any prefix of length at most n/32. -/
private theorem sixClockObstruction (n k : ℕ) (x e : ℕ → ℕ) (hn : n%12=1)
    (hb : Bad n) (hmin : ∀ z : ℕ, z%12=1 → Bad z → n≤z)
    (hw : Word n k x e) (hk : 32*k≤n) :
    2^(clock e k)<6*3^k := by
  have hp := minimumBadPrefixBarrier n k x e hn hb hmin hw (by omega)
  have hcoef : 17*n≤2*(9*n-16*k) := by omega
  by_contra! hh
  have hfirst := Nat.mul_le_mul_right (2^(clock e k)) hcoef
  have hsecond := Nat.mul_le_mul_left 2 hp
  have hthird := Nat.mul_le_mul_left (17*n) hh
  have hcontra : 102*n*3^k≤96*n*3^k := by
    calc
      _ = (17*n)*(6*3^k) := by ring
      _ ≤ (17*n)*2^(clock e k) := hthird
      _ ≤ (2*(9*n-16*k))*2^(clock e k) := hfirst
      _ = 2*((9*n-16*k)*2^(clock e k)) := by ring
      _ ≤ 2*(48*n*3^k) := hsecond
      _ = _ := by ring
  have hcancel := Nat.le_of_mul_le_mul_right hcontra (by positivity : 0<(3:ℕ)^k)
  omega

/-- All-prefix arithmetic residual, without an artificial depth cutoff. -/
private def Residual (n : ℕ) : Prop :=
  ∀ (k : ℕ) (x e : ℕ→ℕ), Word n k x e → 16*k≤9*n →
    (9*n-16*k)*2^(clock e k)≤48*n*3^k

private theorem barrierClosure (N : ℕ)
    (baseline : ∀ n : ℕ, n<N → n%12=1 → ¬Bad n)
    (seed : ∀ n : ℕ, N≤n → n%12=1 → Residual n → ¬Bad n) :
    ∀ n : ℕ, n%12=1 → ¬Bad n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hb
    by_cases hsmall : n<N
    · exact baseline n hsmall hn hb
    · apply seed n (by omega) hn _ hb
      intro k x e hw hk
      apply minimumBadPrefixBarrier n k x e hn hb _ hw hk
      intro z hz hbad
      by_contra! hlt
      exact ih z hlt hz hbad

private theorem allPositiveClosure (N : ℕ)
    (baseline : ∀ n : ℕ, n<N → n%12=1 → ¬Bad n)
    (seed : ∀ n : ℕ, N≤n → n%12=1 → Residual n → ¬Bad n) :
    ∀ n : ℕ, 0<n → ∃ t : ℕ, collatzStep^[t] n=1 := by
  classical
  have hs := barrierClosure N baseline seed
  have hnot : ∀ n : ℕ, 0<n → ¬Bad n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hb
      by_cases ho : n%2=1
      · obtain ⟨z,hz,_,hbad⟩ := back16 n ho
        exact hs z hz (hbad.mpr hb)
      · have hC := evenC n (by omega)
        have hb' := (not_congr (goodStep n)).mpr hb
        rw [hC] at hb'
        exact ih (n/2) (by omega) (by omega) hb'
  intro n hn
  exact not_not.mp (hnot n hn)


private theorem clock_sum (e : ℕ→ℕ) (k : ℕ) :
    clock e k = ∑ i ∈ Finset.range k, e i := by
  induction k with
  | zero => simp [clock]
  | succ k ih => rw [clock, ih, Finset.sum_range_succ]

/-- A finite baseline for the canonical residue slice. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 2^29 → n % 12 = 1 → ∃ t : ℕ, collatzStep^[t] n = 1

/-- Convergence only on seeds obeying the necessary exact prefix-clock barrier. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^29 ≤ n → n % 12 = 1 →
    (∀ (k : ℕ) (x e : ℕ→ℕ),
      x 0 = n → (∀ i ≤ k, x i % 2 = 1) →
      (∀ i < k, 0 < e i ∧ 3*x i+1 = 2^(e i)*x (i+1)) →
      16*k ≤ 9*n → (9*n-16*k)*2^(∑ i ∈ Finset.range k, e i) ≤ 48*n*3^k) →
    ∃ t : ℕ, collatzStep^[t] n = 1

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R19.H2 := by
  intro hb hs
  have hbase : ∀ n : ℕ, n < 2^29 → n%12=1 → ¬Bad n := by
    intro n hlt hm hbad
    exact hbad (hb n hlt hm)
  have hseed : ∀ n : ℕ, 2^29≤n → n%12=1 → Residual n → ¬Bad n := by
    intro n hlarge hm hres hbad
    apply hbad
    apply hs n hlarge hm
    intro k x e h0 ho hsteps hk
    have hh := hres k x e ⟨h0, ho, hsteps⟩ hk
    rw [clock_sum] at hh
    exact hh
  have hfull := allPositiveClosure (2^29) hbase hseed
  intro n hn _
  exact hfull n hn

end OMA.R_CollatzConjecture_collatz_conjecture_R19_H2_R1
