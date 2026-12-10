import OMAReductions.R_oeis_a256224_R2

/-!
# A256224 on supports of three primes

Given a prime p and four other distinct primes, at least one pair among the
four forms a triple with p on which every positive exponent pattern occurs.
Two successive greedy choices after a late pure power of p prove this covering
result. Applying it above a specified target reduces the remaining question to
first and subsequent visits under an ordered exchange of one prime.

Credit: @TheBeems. The list invariants from the
upstream two-prime proof are credited at their point of reuse below.
-/

namespace OMA.R_oeis_a256224_R2_H1_R1

open OMA.S_oeis_a256224

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/oeis-a256224.R2.lean#L32-L181 (via LTS Wiki)
-- Credit: @jh005479-sudo, with the list invariants adapted from @perturbedmuffin's R1.
private theorem greedy_facts :
    (∀ k : ℕ, IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4)))) ∧
    (∀ k : ℕ, Nat.gcd (a (k + 2)) (a (k + 3)) = 1) ∧
    (∀ k m : ℕ, (∀ i < k + 3, a (i + 1) ≠ m) →
      IsPrimePow (Nat.gcd (a (k + 2)) m) →
      Nat.gcd (a (k + 3)) m = 1 → a (k + 4) ≤ m) ∧
    (∀ B : ℕ, ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1)) ∧
    (∀ n : ℕ, 0 < a (n + 1)) := by
  classical
  have adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
      (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
      {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
        Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
    set x := L.getD 0 0
    set y := L.getD 1 0
    obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have hqx : ¬ q ∣ x := by
      intro hqx
      have := Nat.dvd_gcd hqx hqy
      rw [hxy] at this
      exact hq.not_dvd_one this
    set E := L.sum + 1 with hE
    refine ⟨q ^ E, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
      omega
    · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso
          rw [h, pow_zero] at hjd
          have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
          rw [hjd] at this
          exact hq.not_dvd_one this
        · exact h
      rw [hjd]
      exact ⟨q, j, hq.prime, hj0, rfl⟩
    · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

  have f_succ (k : ℕ) : f (k + 1) =
      sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

  have inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
      2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
    induction k with
    | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
      have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
      rw [f_succ]
      set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} with hm
      obtain ⟨hmL, _, hmx⟩ := hs
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          interval_cases m
          · rw [Nat.gcd_zero_right] at hmx
            omega
          · exact hmL h1
        · exact h
      refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hpos z hz
      · rw [List.length_cons, hlen]
      · simpa using hm2
      · simpa using hx
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [Nat.gcd_comm]
        exact hmx

  let v (i : ℕ) : ℕ := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | k+3 => (f (k+1)).headD 0

  let rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

  let unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

  have history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
      rfl

  have original (i : ℕ) : a (i+1)=v i := by
    unfold a
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
    have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
      rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
    unfold unused
    rw [eq];push Not;rfl

  have shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
    induction k with
    | zero => exact ⟨[1],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩:=ih
      exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

  have greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
      ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
    let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
    have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
    have eq : v (k+3)=sInf S := rfl
    have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
      change (_ ∧ _ ∧ _) ↔ _
      rw [earlier]
      obtain ⟨l,hl⟩:=shape k
      rw [hl];rfl
    have hx := (ef _).mp (Nat.sInf_mem h)
    rw [eq]
    exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

  have positive (i : ℕ) : 0<v i := by
    have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
    exact (inv i).2.1 _ h

  have adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
    rcases i with _|i
    · decide
    rcases i with _|i
    · decide
    exact (greedy i).1.1.2

  have v_inj : Function.Injective v := by
    intro i j h
    let k:=max i j
    have nd := List.nodup_reverse.mpr (inv k).1
    rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
    exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

  have large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
    induction B with
    | zero => exact ⟨0,fun i _ => positive i⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
      · obtain ⟨j,hj,eq⟩ := h
        refine ⟨j+1,?_⟩
        intro i hi
        have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
        have := hK i (by omega)
        omega
      · refine ⟨K,fun i hi => ?_⟩
        have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
        have := hK i hi
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change IsPrimePow (Nat.gcd (a ((k + 1) + 1)) (a ((k + 3) + 1)))
    rw [original, original]
    exact (greedy k).1.1.1
  · intro k
    change Nat.gcd (a ((k + 1) + 1)) (a (((k + 1) + 1) + 1)) = 1
    rw [original, original]
    exact adjacent (k + 1)
  · intro k m missing hg hc
    change a ((k + 3) + 1) ≤ m
    rw [original]
    apply (greedy k).2 m
    · change IsPrimePow (Nat.gcd (v (k + 1)) m) ∧ Nat.gcd (v (k + 2)) m = 1
      refine ⟨?_, ?_⟩
      · rw [← original (k + 1)]
        exact hg
      · rw [← original (k + 2)]
        exact hc
    · intro i hi
      rw [← original i]
      exact missing i hi
  · intro B
    obtain ⟨K, hK⟩ := large B
    refine ⟨K, ?_⟩
    intro n hn
    rw [original]
    exact hK n hn
  · intro n
    rw [original]
    exact positive n

theorem gap_gcd (k : ℕ) : IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4))) :=
  greedy_facts.1 k

theorem step_coprime (k : ℕ) : Nat.gcd (a (k + 2)) (a (k + 3)) = 1 :=
  greedy_facts.2.1 k

theorem greedy_bound (k m : ℕ) (_hm : 0 < m) (miss : ∀ i ≥ 1, a i ≠ m)
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    a (k + 4) ≤ m :=
  greedy_facts.2.2.1 k m (fun i _ => miss (i + 1) (by omega)) hgap hcop

theorem smaller_seen (k m : ℕ) (hlt : m < a (k + 4))
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    ∃ i < k + 3, a (i + 1) = m := by
  by_contra absent
  have unused (i : ℕ) (hi : i < k + 3) : a (i + 1) ≠ m := fun e => absent ⟨i, hi, e⟩
  exact hlt.not_ge (greedy_facts.2.2.1 k m unused hgap hcop)

theorem sequence_large (B : ℕ) : ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1) :=
  greedy_facts.2.2.2.1 B

theorem term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact greedy_facts.2.2.2.2 i

theorem eventually_large (B : ℕ) : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → B < a n := by
  obtain ⟨K, hK⟩ := sequence_large B
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact hK i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/oeis-a256224.R2.lean#L264-L271 (via LTS Wiki)
theorem late_prime_power (p B : ℕ) (hp : p.Prime) :
    ∃ k e : ℕ, 0 < e ∧ a (k + 2) = p ^ e ∧ B < a (k + 4) ∧ B < a (k + 6) := by
  obtain ⟨K, hK⟩ := sequence_large B
  let M := (Finset.range (K + 1)).sup (fun n => a (n + 1))
  obtain ⟨j, hj, hpow⟩ := ParallelA256224.all_prime_powers p hp (M + 1)
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : K + 1 ≤ i := by
    by_contra! hbad
    have hsmall : a (i + 1) ≤ M := Finset.le_sup (Finset.mem_range.mpr hbad)
    have hlarge := Nat.lt_pow_self (n := M + 1) hp.one_lt
    omega
  refine ⟨i - 1, M + 1, by omega, ?_, ?_, ?_⟩
  · rwa [show i - 1 + 2 = i + 1 by omega]
  · exact hK (i - 1 + 3) (by omega)
  · exact hK (i - 1 + 5) (by omega)

/-- Two prime divisors common to the same pair coalesce when its gcd is a prime power. -/
theorem no_two_primes {u v p q : ℕ} (hg : IsPrimePow (Nat.gcd u v))
    (hp : p.Prime) (hq : q.Prime) (hpu : p ∣ u) (hpv : p ∣ v)
    (hqu : q ∣ u) (hqv : q ∣ v) : p = q := by
  obtain ⟨l, _, hl⟩ := isPrimePow_iff_unique_prime_dvd.mp hg
  exact (hl p ⟨hp, Nat.dvd_gcd hpu hpv⟩).trans
    (hl q ⟨hq, Nat.dvd_gcd hqu hqv⟩).symm

/-- Translate the two support conditions into the gcd tests of the greedy rule. -/
theorem factor_rule {x y m : ℕ} (_hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hpm : p ∣ m)
    (huniq : ∀ l : ℕ, l.Prime → l ∣ x → l ∣ m → l = p)
    (hdisj : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ∣ y) :
    IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l hl (hld.trans (Nat.gcd_dvd_left x m)) (hld.trans (Nat.gcd_dvd_right x m))
  · change y.Coprime m
    apply (Nat.disjoint_primeFactors hy.ne' hm.ne').mp
    apply Finset.disjoint_left.mpr
    intro l hly hlm
    exact hdisj l (Nat.prime_of_mem_primeFactors hlm)
      (Nat.dvd_of_mem_primeFactors hlm) (Nat.dvd_of_mem_primeFactors hly)

/-- Replacing a positive candidate by a number with the same prime support preserves both gcd tests. -/
theorem same_rule {x y m z : ℕ} (hm : 0 < m) (hz : 0 < z)
    (hs : m.primeFactors = z.primeFactors) (hg : IsPrimePow (Nat.gcd x z))
    (hc : Nat.gcd y z = 1) : IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  have sameDvd {l : ℕ} (hl : l.Prime) : l ∣ m ↔ l ∣ z := by
    constructor
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [← hs]
      exact hl.mem_primeFactors h hm.ne'
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [hs]
      exact hl.mem_primeFactors h hz.ne'
  obtain ⟨p, ⟨hp, hpd⟩, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hg
  have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left x z)
  have hpm : p ∣ m := (sameDvd hp).mpr (hpd.trans (Nat.gcd_dvd_right x z))
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l ⟨hl, Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left x m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right x m)))⟩
  · by_contra hn
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hn
    have h₁ : l ∣ Nat.gcd y z := Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left y m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right y m)))
    rw [hc] at h₁
    exact hl.not_dvd_one h₁

/-- A product of three primes has precisely their prime support. -/
theorem support_prod {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).primeFactors = {p, q, r} := by
  rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr.primeFactors]
  ext i
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
private theorem four_cover (Y T : Fin 4 → Bool) :
    (∀ i j : Fin 4, i < j → Y i = true ∨ Y j = true) →
    (∀ i j : Fin 4, i < j → Y i = true → Y j = true → T i = true ∨ T j = true) →
    ∃ i j : Fin 4, i < j ∧ Y i = true ∧ Y j = true ∧ T i = true ∧ T j = true := by
  have table : ∀ Y T : Fin 4 → Bool,
      (∀ i j : Fin 4, i < j → Y i = true ∨ Y j = true) →
      (∀ i j : Fin 4, i < j → Y i = true → Y j = true → T i = true ∨ T j = true) →
      ∃ i j : Fin 4, i < j ∧ Y i = true ∧ Y j = true ∧ T i = true ∧ T j = true := by
    decide +kernel
  exact table Y T

private theorem prime_not_dvd_of_gcd_one {r x y : ℕ} (hr : r.Prime)
    (hxy : Nat.gcd x y = 1) (hx : r ∣ x) : ¬ r ∣ y := by
  intro hy
  exact hr.not_dvd_one (hxy ▸ Nat.dvd_gcd hx hy)

private theorem triple_prime_divisor {r m p u v : ℕ} (hm : 0 < m)
    (hs : m.primeFactors = {p, u, v}) (hr : r.Prime) (hd : r ∣ m) :
    r = p ∨ r = u ∨ r = v := by
  have hi := hr.mem_primeFactors hd hm.ne'
  rw [hs] at hi
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

theorem four_block (p : ℕ) (hp : p.Prime) (q : Fin 4 → ℕ) (hq : ∀ i, (q i).Prime)
    (_hne : ∀ i, p ≠ q i) (hinj : Function.Injective q) :
    ∃ i j : Fin 4, i < j ∧ ∀ m : ℕ, 0 < m → m.primeFactors = {p, q i, q j} →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  by_contra fails
  have bad (i j : Fin 4) (hij : i < j) : ∃ m : ℕ,
      0 < m ∧ m.primeFactors = {p, q i, q j} ∧ ∀ n ≥ 1, a n ≠ m := by
    by_contra none
    apply fails
    refine ⟨i, j, hij, ?_⟩
    intro m hm hs
    by_contra missing
    exact none ⟨m, hm, hs, fun n hn h => missing ⟨n, hn, h⟩⟩
  let badValue (ij : Fin 4 × Fin 4) : ℕ :=
    if h : ij.1 < ij.2 then Classical.choose (bad ij.1 ij.2 h) else 0
  let B := (Finset.univ : Finset (Fin 4 × Fin 4)).sup badValue
  have bad_spec (i j : Fin 4) (hij : i < j) :
      0 < badValue (i, j) ∧ (badValue (i, j)).primeFactors = {p, q i, q j} ∧
      ∀ n ≥ 1, a n ≠ badValue (i, j) := by
    simpa only [badValue, dif_pos hij] using Classical.choose_spec (bad i j hij)
  have bad_le (i j : Fin 4) : badValue (i, j) ≤ B :=
    Finset.le_sup (f := badValue) (Finset.mem_univ (i, j))
  obtain ⟨k, e, he, pivot, nextLarge, laterLarge⟩ := late_prime_power p B hp
  have pivotDvd : p ∣ a (k+2) := pivot ▸ dvd_pow_self p he.ne'
  have pivotOnly {r : ℕ} (hr : r.Prime) (hd : r ∣ a (k+2)) : r = p := by
    rw [pivot] at hd
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
  have nextDvd : p ∣ a (k+4) := by
    obtain ⟨r, d, hr, hd, heq⟩ := (isPrimePow_nat_iff _).mp (gap_gcd k)
    have hrg : r ∣ Nat.gcd (a (k+2)) (a (k+4)) := heq ▸ dvd_pow_self r hd.ne'
    have same := pivotOnly hr (hrg.trans (Nat.gcd_dvd_left _ _))
    rw [same] at hrg
    exact hrg.trans (Nat.gcd_dvd_right _ _)
  have nextCoprime : Nat.gcd (a (k+3)) (a (k+4)) = 1 := step_coprime (k+1)
  have pivotDisjoint : ¬ p ∣ a (k+3) := prime_not_dvd_of_gcd_one hp (step_coprime k) pivotDvd
  have nextDisjoint : ¬ p ∣ a (k+5) := prime_not_dvd_of_gcd_one hp (step_coprime (k+2)) nextDvd
  have first_cover (i j : Fin 4) (hij : i < j) :
      q i ∣ a (k+3) ∨ q j ∣ a (k+3) := by
    by_contra none
    obtain ⟨hm, hs, absent⟩ := bad_spec i j hij
    have hpm : p ∣ badValue (i, j) := Nat.dvd_of_mem_primeFactors (by simp [hs])
    have hdisj : ∀ r : ℕ, r.Prime → r ∣ badValue (i, j) → ¬ r ∣ a (k+3) := by
      intro r hr hdr
      rcases triple_prime_divisor hm hs hr hdr with rfl | rfl | rfl
      · exact pivotDisjoint
      · exact fun h => none (Or.inl h)
      · exact fun h => none (Or.inr h)
    have rule := factor_rule (term_pos (k+2) (by omega)) (term_pos (k+3) (by omega))
      hm p hp pivotDvd hpm (fun _ hr hx _ => pivotOnly hr hx) hdisj
    have bound := greedy_bound k _ hm absent rule.1 rule.2
    exact (not_le_of_gt nextLarge) (bound.trans (bad_le i j))
  have second_cover (i j : Fin 4) (hij : i < j)
      (hi : q i ∣ a (k+3)) (hj : q j ∣ a (k+3)) :
      q i ∣ a (k+5) ∨ q j ∣ a (k+5) := by
    by_contra none
    obtain ⟨hm, hs, absent⟩ := bad_spec i j hij
    have hpm : p ∣ badValue (i, j) := Nat.dvd_of_mem_primeFactors (by simp [hs])
    have huniq : ∀ r : ℕ, r.Prime → r ∣ a (k+4) → r ∣ badValue (i, j) → r = p := by
      intro r hr hx hm'
      rcases triple_prime_divisor hm hs hr hm' with rfl | rfl | rfl
      · rfl
      · exact (prime_not_dvd_of_gcd_one (hq i) nextCoprime hi hx).elim
      · exact (prime_not_dvd_of_gcd_one (hq j) nextCoprime hj hx).elim
    have hdisj : ∀ r : ℕ, r.Prime → r ∣ badValue (i, j) → ¬ r ∣ a (k+5) := by
      intro r hr hdr
      rcases triple_prime_divisor hm hs hr hdr with rfl | rfl | rfl
      · exact nextDisjoint
      · exact fun h => none (Or.inl h)
      · exact fun h => none (Or.inr h)
    have rule := factor_rule (term_pos (k+4) (by omega)) (term_pos (k+5) (by omega))
      hm p hp nextDvd hpm huniq hdisj
    have bound := greedy_bound (k+2) _ hm absent rule.1 rule.2
    exact (not_le_of_gt laterLarge) (bound.trans (bad_le i j))
  let Y (i : Fin 4) : Bool := decide (q i ∣ a (k+3))
  let T (i : Fin 4) : Bool := decide (q i ∣ a (k+5))
  have hY (i j : Fin 4) (hij : i < j) : Y i = true ∨ Y j = true := by
    simpa only [Y, decide_eq_true_eq] using first_cover i j hij
  have hT (i j : Fin 4) (hij : i < j) (hi : Y i = true) (hj : Y j = true) :
      T i = true ∨ T j = true := by
    simpa only [T, decide_eq_true_eq] using
      second_cover i j hij (by simpa only [Y, decide_eq_true_eq] using hi)
        (by simpa only [Y, decide_eq_true_eq] using hj)
  obtain ⟨i, j, hij, hiY, hjY, hiT, hjT⟩ := four_cover Y T hY hT
  have same := no_two_primes (gap_gcd (k+1)) (hq i) (hq j)
    (by simpa only [Y, decide_eq_true_eq] using hiY)
    (by simpa only [T, decide_eq_true_eq] using hiT)
    (by simpa only [Y, decide_eq_true_eq] using hjY)
    (by simpa only [T, decide_eq_true_eq] using hjT)
  exact (ne_of_lt hij) (hinj same)

private theorem cofinal_coverage (S : Finset ℕ)
    (first : ∃ n : ℕ, 1 ≤ n ∧ (a n).primeFactors = S)
    (again : ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = S →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = S) :
    ∀ m : ℕ, 0 < m → m.primeFactors = S → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm hs
  have recur (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ 1 ≤ n ∧ (a n).primeFactors = S := by
    induction k with
    | zero =>
      obtain ⟨n, hn, hsn⟩ := first
      exact ⟨n, Nat.zero_le _, hn, hsn⟩
    | succ k ih =>
      obtain ⟨n, hn, hn1, hsn⟩ := ih
      obtain ⟨j, hj, hjs⟩ := again n hn1 hsn
      exact ⟨j, by omega, by omega, hjs⟩
  obtain ⟨K, hK⟩ := eventually_large m
  obtain ⟨n, hn, _, hsn⟩ := recur (K + 4)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  have hz := term_pos (k + 4) (by omega)
  have hr := same_rule (x := a (k+2)) (y := a (k+3)) hm hz (hs.trans hsn.symm)
    (gap_gcd k) (step_coprime (k+1))
  obtain ⟨i, _, hi⟩ := smaller_seen k m (hK (k+4) (by omega)) hr.1 hr.2
  exact ⟨i+1, by omega, hi⟩

private theorem sort_three (m : ℕ) (hc : m.primeFactors.card = 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      m.primeFactors = {p,q,r} := by
  let E := m.primeFactors.orderIsoOfFin hc
  let P : Fin 3 → ℕ := fun i => (E i : ℕ)
  have mono : StrictMono P := fun _ _ h => E.strictMono h
  have pf (i : Fin 3) : (P i).Prime := Nat.prime_of_mem_primeFactors (E i).property
  refine ⟨P 0, P 1, P 2, pf 0, pf 1, pf 2, mono (by decide : (0 : Fin 3) < 1),
    mono (by decide : (1 : Fin 3) < 2), ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := E.surjective (⟨x, hx⟩ : ↥m.primeFactors)
    have hix : P i = x := congrArg Subtype.val hi
    fin_cases i <;> aesop
  · rintro (rfl | rfl | rfl) <;> exact (E _).property

/-- A fully covered support with larger primes forces a first visit after exchanging one prime. -/
def H1 : Prop :=
  ∀ p x y z : ℕ, p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∃ n : ℕ, 1 ≤ n ∧ (a n).primeFactors = {p,x,y}

/-- Under the same exchange, each visit to the new support has a strictly later successor. -/
def H2 : Prop :=
  ∀ p x y z : ℕ, p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = {p,x,y} →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = {p,x,y}

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2.H1 := by
  intro hfirst hagain m hm hc
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hs⟩ := sort_three m hc
  obtain ⟨v0, b0, h0⟩ := Nat.exists_infinite_primes (r + 1)
  obtain ⟨v1, b1, h1⟩ := Nat.exists_infinite_primes (v0 + 1)
  obtain ⟨v2, b2, h2⟩ := Nat.exists_infinite_primes (v1 + 1)
  obtain ⟨v3, b3, h3⟩ := Nat.exists_infinite_primes (v2 + 1)
  let Q : Fin 4 → ℕ := ![v0,v1,v2,v3]
  have mono : StrictMono Q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Q] at hij ⊢ <;> omega
  have qp (i : Fin 4) : (Q i).Prime := by
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have above (i : Fin 4) : r < Q i := by
    fin_cases i <;> dsimp [Q] <;> omega
  have ne (i : Fin 4) : p ≠ Q i := ne_of_lt (lt_trans (lt_trans hpq hqr) (above i))
  obtain ⟨i, j, hij, H⟩ := four_block p hp Q qp ne mono.injective
  have exchange (t x y z : ℕ) (ht : t.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
      (htx : t < x) (hxy : x < y) (hyz : y < z)
      (full : ∀ u : ℕ, 0 < u → u.primeFactors = {t,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = u) :
      ∀ u : ℕ, 0 < u → u.primeFactors = {t,x,y} → ∃ n : ℕ, 1 ≤ n ∧ a n = u :=
    cofinal_coverage _ (hfirst t x y z ht hx hy hz htx hxy hyz full)
      (hagain t x y z ht hx hy hz htx hxy hyz full)
  have H' := exchange p r (Q i) (Q j) hp hr (qp i) (qp j) (lt_trans hpq hqr)
    (above i) (mono hij) H
  exact exchange p q r (Q i) hp hq hr (qp i) hpq hqr (above i) H' m hm hs

end OMA.R_oeis_a256224_R2_H1_R1
