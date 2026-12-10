import OMAStatements.S_oeis_a393840

/-!
# A393840 and prime factors of Fermat numbers

The registered sequence counts distinct prime factors attaining the minimum of
v₂(p − 1). The parity theorem of M. Křížek and J. Chleboun, Math. Bohem.
119 (1994), Theorem 10, counts those factors with multiplicity.
https://dml.cz/bitstream/handle/10338.dmlcz/126115/MathBohem_119-1994-4_11.pdf#page=8

For an even total of at least four prime factors, we prove the desired bound
when the valuations differ or when at least two factors are lost on removing
repetitions. A single repetition yields a squared base-two Wieferich divisor.
Three explicit divisors establish the bound at index twelve independently of
the unknown cofactor. Three minimum-valuation divisors also force a lower
bound at index twelve. In the presence of the second conjecture, any later
Fermat number with at most four factors forces a drop. The remaining cases are H1–H3.
Factor data: http://www.prothsearch.com/fermat.html

Lean formalization: @TheBeems. Additional reuse credit appears below.
-/

namespace OMA.R_oeis_a393840_R1

open OMA.S_oeis_a393840

private theorem valuationTwo_dvd_iff {k x : ℕ} (hx : x ≠ 0) :
    2 ^ k ∣ x ↔ k ≤ padicValNat 2 x := by
  rw [padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) k x]
  simp only [hx, false_or]

theorem min_val_le {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors) :
    A228845 n ≤ padicValNat 2 (p - 1) := by
  unfold A228845
  exact Nat.sInf_le (show padicValNat 2 (p - 1) ∈
    {m : ℕ | ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q - 1) = m}
    from ⟨p, hp, rfl⟩)

theorem min_val_attained (n : ℕ) :
    ∃ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p - 1) = A228845 n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr
    (lt_trans (by decide : 1 < 2) (Nat.two_lt_fermatNumber n))
  have hne : {m : ℕ | ∃ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q - 1) = m}.Nonempty := ⟨_, p, hp, rfl⟩
  exact Nat.sInf_mem hne

theorem min_val_pos (n : ℕ) : 0 < A228845 n := by
  obtain ⟨p, hp, hmin⟩ := min_val_attained n
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := (Nat.odd_fermatNumber n).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp1 : 1 < p := hprime.one_lt
  have hdvd : 2 ^ 1 ∣ p - 1 := by
    rw [pow_one]
    exact even_iff_two_dvd.mp (hprime.even_sub_one hp2)
  have hpos := (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mp hdvd
  omega

theorem factor_mod {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors) :
    p ≡ (if padicValNat 2 (p - 1) = A228845 n then 1 + 2 ^ A228845 n else 1)
      [MOD 2 ^ (A228845 n + 1)] := by
  have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hne : p - 1 ≠ 0 := by omega
  have hle := min_val_le hp
  by_cases he : padicValNat 2 (p - 1) = A228845 n
  · simp only [if_pos he]
    obtain ⟨t, ht⟩ := (valuationTwo_dvd_iff hne).mpr hle
    have hodd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨q, hq⟩
      have hdvd : 2 ^ (A228845 n + 1) ∣ p - 1 := by
        refine ⟨q, ?_⟩
        rw [ht, hq, pow_succ]
        ring
      have hnext := (valuationTwo_dvd_iff hne).mp hdvd
      omega
    obtain ⟨q, hq⟩ := hodd
    have hrepr : p = (1 + 2 ^ A228845 n) + 2 ^ (A228845 n + 1) * q := by
      calc
        p = (p - 1) + 1 := by omega
        _ = _ := by
          rw [ht, hq, pow_succ]
          ring
    have hbound : 1 + 2 ^ A228845 n ≤ p := by
      rw [hrepr]
      exact Nat.le_add_right _ _
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hbound).mpr
    exact ⟨q, by rw [hrepr, Nat.add_sub_cancel_left]⟩
  · simp only [if_neg he]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mpr
    exact (valuationTwo_dvd_iff hne).mpr (by omega)

theorem fermat_mod {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors)
    (hproper : p < Nat.fermatNumber n) :
    Nat.fermatNumber n ≡ 1 [MOD 2 ^ (A228845 n + 1)] := by
  have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hdiv : 2 ^ A228845 n ∣ p - 1 :=
    (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mpr (min_val_le hp)
  have hpow := Nat.le_of_dvd (show 0 < p - 1 by omega) hdiv
  have hlt : 2 ^ A228845 n < 2 ^ (2 ^ n) := by
    unfold Nat.fermatNumber at hproper
    omega
  have hex : A228845 n + 1 ≤ 2 ^ n :=
    Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 2)).mp hlt)
  have hdivF : 2 ^ (A228845 n + 1) ∣ 2 ^ (2 ^ n) := by
    refine ⟨2 ^ (2 ^ n - (A228845 n + 1)), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hex]
  have hbound : 1 ≤ Nat.fermatNumber n :=
    le_trans (by decide : 1 ≤ 2) (Nat.two_lt_fermatNumber n).le
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' hbound).mpr
  simpa only [Nat.fermatNumber, Nat.add_sub_cancel] using hdivF

/-- A product congruent to one has an even number of factors with residue 1 + 2^k. -/
theorem parity_of_two_residues (k : ℕ) (hk : 0 < k) (L : List ℕ)
    (hprod : L.prod ≡ 1 [MOD 2 ^ (k + 1)])
    (hres : ∀ p ∈ L, p ≡
      (if padicValNat 2 (p - 1) = k then 1 + 2 ^ k else 1) [MOD 2 ^ (k + 1)]) :
    Even ((L.filter (fun p => decide (padicValNat 2 (p - 1) = k))).length) := by
  let M : ℕ := 2 ^ (k + 1)
  let t : ZMod M := ((2 ^ k : ℕ) : ZMod M)
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = k)
  have ht : t * t = 0 := by
    change ((2 ^ k : ℕ) : ZMod M) * ((2 ^ k : ℕ) : ZMod M) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact pow_dvd_pow 2 (show k + 1 ≤ k + k by omega)
  have expand (A : List ℕ)
      (hA : ∀ p ∈ A, p ≡
        (if padicValNat 2 (p - 1) = k then 1 + 2 ^ k else 1) [MOD M]) :
      (A.prod : ZMod M) = 1 + ((A.filter marked).length : ZMod M) * t := by
    induction A with
    | nil => simp
    | cons p A ih =>
      have hRest (q : ℕ) (hq : q ∈ A) := hA q (List.mem_cons_of_mem _ hq)
      have hp := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hA p List.mem_cons_self)
      by_cases hMark : padicValNat 2 (p - 1) = k
      · have hp' : (p : ZMod M) = 1 + t := by simpa [t, hMark] using hp
        have hLen : ((p :: A).filter marked).length = (A.filter marked).length + 1 := by
          simp [marked, hMark]
        rw [List.prod_cons, Nat.cast_mul, hp', ih hRest, hLen, Nat.cast_add, Nat.cast_one]
        calc
          (1 + t) * (1 + ((A.filter marked).length : ZMod M) * t) =
              1 + (((A.filter marked).length : ZMod M) + 1) * t +
                ((A.filter marked).length : ZMod M) * (t * t) := by ring
          _ = _ := by simp [ht]
      · have hp' : (p : ZMod M) = 1 := by simpa [hMark] using hp
        have hLen : ((p :: A).filter marked).length = (A.filter marked).length := by simp [marked, hMark]
        rw [List.prod_cons, Nat.cast_mul, hp', ih hRest, hLen, one_mul]
  have hProdCast : (L.prod : ZMod M) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff L.prod 1 M).mpr hprod
  have hex := expand L hres
  rw [hProdCast] at hex
  have hzero : ((L.filter marked).length : ZMod M) * t = 0 := add_eq_left.mp hex.symm
  have hdiv : M ∣ (L.filter marked).length * 2 ^ k := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul]
    exact hzero
  have hcancel : 2 * 2 ^ k ∣ (L.filter marked).length * 2 ^ k := by
    simpa only [M, pow_succ'] using hdiv
  change Even ((L.filter marked).length)
  exact even_iff_two_dvd.mpr ((mul_dvd_mul_iff_right (by positivity : (2 : ℕ) ^ k ≠ 0)).mp hcancel)

theorem count_distinct_le (n : ℕ) : a n ≤ (Nat.fermatNumber n).primeFactors.card := by
  unfold a
  exact Finset.card_filter_le _ _

/-- If the minimal valuation does not occur at every prime, the complementary part of
the prime factorization has even positive length, counted with multiplicity. -/
theorem mixed_valuation_bound (n m : ℕ) (hm : 1 < m) (hΩ : A046052 n = 2 * m)
    (hmix : ∃ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q - 1) ≠ A228845 n) : a n + 1 < A046052 n := by
  let L : List ℕ := (Nat.fermatNumber n).primeFactorsList
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 n)
  obtain ⟨q, hq, hqne⟩ := hmix
  have hF : 0 < Nat.fermatNumber n := (by decide : 0 < 2).trans (Nat.two_lt_fermatNumber n)
  obtain ⟨hqP, hqD, _⟩ := Nat.mem_primeFactors.mp hq
  have hproper : q < Nat.fermatNumber n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hF hqD) ?_
    intro hqeq
    have hprime : (Nat.fermatNumber n).Prime := hqeq ▸ hqP
    have hone : A046052 n = 1 := ArithmeticFunction.cardFactors_apply_prime hprime
    omega
  have hProd : L.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)] := by
    change (Nat.fermatNumber n).primeFactorsList.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)]
    rw [Nat.prod_primeFactorsList hF.ne']
    exact fermat_mod hq hproper
  have hFactor : ∀ p ∈ L, p ≡
      (if padicValNat 2 (p - 1) = A228845 n then 1 + 2 ^ A228845 n else 1)
      [MOD 2 ^ (A228845 n + 1)] := by
    intro p hp
    exact factor_mod (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have heven : Even ((L.filter marked).length) :=
    parity_of_two_residues (A228845 n) (min_val_pos n) L hProd hFactor

  have hFiltered :
      (L.filter marked).toFinset =
        (Nat.fermatNumber n).primeFactors.filter (fun p => padicValNat 2 (p - 1) = A228845 n) := by
    ext p
    simp only [L, List.mem_toFinset, List.mem_filter, Finset.mem_filter, marked, decide_eq_true_eq,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hCard : a n ≤ (L.filter marked).length := by
    unfold a
    rw [← hFiltered]
    exact List.toFinset_card_le _

  have hqL : q ∈ L := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  have hOther : q ∈ L.filter (fun p => !marked p) :=
    List.mem_filter.mpr ⟨hqL, by simp [marked, hqne]⟩
  have hPos : 0 < (L.filter (fun p => !marked p)).length := by
    refine List.length_pos_iff.mpr ?_
    intro hempty
    simpa [hempty] using hOther
  have hSplit : L.length = (L.filter marked).length + (L.filter (fun p => !marked p)).length :=
    List.length_eq_length_filter_add (l := L) marked
  obtain ⟨j, hj⟩ := heven
  change L.length = 2 * m at hΩ
  have hOtherTwo : 2 ≤ (L.filter (fun p => !marked p)).length := by omega
  change a n + 1 < L.length
  omega

/-- A proper prime factor allows the congruence argument to count the minimum
valuation with multiplicity. -/
theorem count_le_even_weight (n : ℕ) {q : ℕ}
    (hq : q ∈ (Nat.fermatNumber n).primeFactors) (hproper : q < Nat.fermatNumber n) :
    let c := ((Nat.fermatNumber n).primeFactorsList.filter
      (fun p => decide (padicValNat 2 (p - 1) = A228845 n))).length
    Even c ∧ a n ≤ c ∧ c ≤ A046052 n := by
  let L : List ℕ := (Nat.fermatNumber n).primeFactorsList
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 n)
  have hF : 0 < Nat.fermatNumber n := (by decide : 0 < 2).trans (Nat.two_lt_fermatNumber n)
  have hProd : L.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)] := by
    change (Nat.fermatNumber n).primeFactorsList.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)]
    rw [Nat.prod_primeFactorsList hF.ne']
    exact fermat_mod hq hproper
  have hFactor : ∀ p ∈ L, p ≡
      (if padicValNat 2 (p - 1) = A228845 n then 1 + 2 ^ A228845 n else 1)
      [MOD 2 ^ (A228845 n + 1)] := by
    intro p hp
    exact factor_mod (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have heven : Even ((L.filter marked).length) :=
    parity_of_two_residues (A228845 n) (min_val_pos n) L hProd hFactor

  have hFiltered :
      (L.filter marked).toFinset =
        (Nat.fermatNumber n).primeFactors.filter (fun p => padicValNat 2 (p - 1) = A228845 n) := by
    ext p
    simp only [L, List.mem_toFinset, List.mem_filter, Finset.mem_filter, marked, decide_eq_true_eq,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hCard : a n ≤ (L.filter marked).length := by
    unfold a
    rw [← hFiltered]
    exact List.toFinset_card_le _
  have hSplit : L.length = (L.filter marked).length + (L.filter (fun p => !marked p)).length :=
    List.length_eq_length_filter_add (l := L) marked
  change Even ((L.filter marked).length) ∧ a n ≤ (L.filter marked).length ∧
    (L.filter marked).length ≤ L.length
  exact ⟨heven, hCard, by omega⟩

theorem few_factors (n : ℕ) (h : A046052 n ≤ 3) : a n ≤ 2 := by
  by_cases hPrime : (Nat.fermatNumber n).Prime
  · have hc := count_distinct_le n
    rw [hPrime.primeFactors, Finset.card_singleton] at hc
    omega
  · have hF : 1 < Nat.fermatNumber n := by
      unfold Nat.fermatNumber
      have hpow : 0 < (2 : ℕ) ^ (2 ^ n) := by positivity
      omega
    obtain ⟨q, hqP, hqD⟩ := Nat.exists_prime_and_dvd (show Nat.fermatNumber n ≠ 1 by omega)
    have hproper : q < Nat.fermatNumber n := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqD) ?_
      intro hqeq
      exact hPrime (hqeq ▸ hqP)
    have hq : q ∈ (Nat.fermatNumber n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqP, hqD, by omega⟩
    obtain ⟨⟨j, hj⟩, hCount, hTotal⟩ := count_le_even_weight n hq hproper
    omega

theorem count_eq_distinct_of_uniform (n : ℕ)
    (uniform : ∀ p ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (p - 1) = A228845 n) :
    a n = (Nat.fermatNumber n).primeFactors.card := by
  unfold a
  rw [Finset.filter_eq_self.mpr uniform]

/-- At even multiplicity at least four, failure of the strict bound requires
uniform valuation and at most one excess factor counted with multiplicity. -/
theorem failure_iff_uniform_and_count (n m : ℕ) (hm : 1 < m) (hΩ : A046052 n = 2 * m) :
    (¬ (a n + 1 < A046052 n)) ↔
      (∀ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p - 1) = A228845 n) ∧
        A046052 n ≤ (Nat.fermatNumber n).primeFactors.card + 1 := by
  constructor
  · intro hFailure
    have uniform : ∀ p ∈ (Nat.fermatNumber n).primeFactors,
        padicValNat 2 (p - 1) = A228845 n := by
      intro p hp
      by_contra hne
      exact hFailure (mixed_valuation_bound n m hm hΩ ⟨p, hp, hne⟩)
    refine ⟨uniform, ?_⟩
    rw [← count_eq_distinct_of_uniform n uniform]
    exact le_of_not_gt hFailure
  · rintro ⟨uniform, hcount⟩
    rw [count_eq_distinct_of_uniform n uniform]
    exact not_lt_of_ge hcount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H1.R1.lean#L264-L277 (via LTS Wiki)
private lemma wieferich_from_power {q a e : ℕ} (hd : q^e ∣ 2^a+1) (ha : 2*a ∣ q-1) :
    q^e ∣ 2^(q-1)-1 := by
  obtain ⟨k,hk⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) (q^e)).mpr hd
  push_cast at hz
  have hn : (2:ZMod (q^e))^a = -1 := eq_neg_of_add_eq_zero_left hz
  have he : (2:ZMod (q^e))^(q-1) = 1 := by
    rw [hk, mul_comm 2 a, pow_mul, pow_mul, hn]
    norm_num
  have hcast : ((2^(q-1)-1:ℕ):ZMod (q^e))=0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _) : 1≤2^(q-1))]
    push_cast
    rw [he,sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- A deficit in distinct prime factors produces a squared Wieferich divisor. -/
theorem repeated_wieferich (n : ℕ) (h : (Nat.fermatNumber n).primeFactors.card < A046052 n) :
    ∃ p ∈ (Nat.fermatNumber n).primeFactors,
      p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1 := by
  let F := Nat.fermatNumber n
  have hF : 0 < F := (by decide : 0 < 3).trans_le (Nat.three_le_fermatNumber n)
  change F.primeFactors.card < F.primeFactorsList.length at h
  have nonsquarefree : ¬ Squarefree F := by
    intro hs
    have hn := (Nat.squarefree_iff_nodup_primeFactorsList hF.ne').mp hs
    have same : F.primeFactors.card = F.primeFactorsList.length := by
      rw [← Nat.toFinset_factors]
      exact List.toFinset_card_of_nodup hn
    exact (ne_of_lt h) same
  have hn : 1 < n := by
    by_contra! small
    change ¬ Squarefree (Nat.fermatNumber n) at nonsquarefree
    interval_cases n
    · exact nonsquarefree (show Squarefree (Nat.fermatNumber 0) from
        (by decide : (Nat.fermatNumber 0).Prime).squarefree)
    · exact nonsquarefree (show Squarefree (Nat.fermatNumber 1) from
        (by decide : (Nat.fermatNumber 1).Prime).squarefree)
  obtain ⟨p, hp, hpMul⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ F := by
    by_contra none
    refine nonsquarefree (Nat.squarefree_iff_prime_squarefree.mpr ?_)
    intro q hq hqd
    exact none ⟨q, hq, hqd⟩
  have hpSq : p^2 ∣ Nat.fermatNumber n := by simpa only [F, pow_two] using hpMul
  have hpDvd : p ∣ Nat.fermatNumber n := (dvd_mul_right p p).trans hpMul
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt n p hn hp hpDvd
  have exponentDvd : 2 * 2 ^ n ∣ p - 1 := by
    refine ⟨2 * k, ?_⟩
    calc
      p - 1 = k * 2 ^ (n + 2) := by omega
      _ = (2 * 2 ^ n) * (2 * k) := by norm_num [pow_add] <;> ring
  refine ⟨p, hp.mem_primeFactors hpDvd hF.ne', hpSq, ?_⟩
  exact wieferich_from_power (by simpa only [Nat.fermatNumber] using hpSq) exponentDvd

theorem a_at_prime (n : ℕ) (h : (Nat.fermatNumber n).Prime) : a n = 1 := by
  obtain ⟨p, hp, he⟩ := min_val_attained n
  rw [h.primeFactors, Finset.mem_singleton] at hp
  subst p
  have hu : ∀ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q-1) = A228845 n := by
    intro q hq
    rw [h.primeFactors, Finset.mem_singleton] at hq
    simpa only [hq] using he
  rw [count_eq_distinct_of_uniform n hu, h.primeFactors, Finset.card_singleton]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem a_five : a 5 = 2 := by
  have hp : Nat.Prime 641 := by norm_num1
  have hq : Nat.Prime 6700417 := by norm_num1
  have hprod : Nat.fermatNumber 5 = 641 * 6700417 := by norm_num [Nat.fermatNumber]
  have hs : (Nat.fermatNumber 5).primeFactors = {641, 6700417} := by
    rw [hprod, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext u
    simp
  have hv : padicValNat 2 (641 - 1) = 7 := by decide +kernel
  have hw : padicValNat 2 (6700417 - 1) = 7 := by decide +kernel
  obtain ⟨p, hp', he⟩ := min_val_attained 5
  rw [hs] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  have hmin : A228845 5 = 7 := by
    rcases hp' with rfl | rfl
    · exact he.symm.trans hv
    · exact he.symm.trans hw
  rw [a, hs, hmin]
  decide +kernel

theorem not_monotone_of_later_prime {n : ℕ} (hn : 5 < n)
    (hp : (Nat.fermatNumber n).Prime) : ¬ Monotone a := by
  intro mono
  have hh := mono hn.le
  rw [a_five, a_at_prime n hp] at hh
  omega

-- Every prime divisor of F₁₂ is at least 2^14 + 1, so a nontrivial divisor below
-- the square of this bound is itself prime.
private theorem twelve_small_factor {d : ℕ} (hd₁ : 2 ≤ d) (hd₂ : d < 16385 ^ 2)
    (hd : d ∣ Nat.fermatNumber 12) : d ∈ (Nat.fermatNumber 12).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨?_, hd, ?_⟩
  · refine Nat.prime_def_le_sqrt.mpr ⟨hd₁, fun m hm hms hmd => ?_⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 q (by decide) hq
      (hqm.trans (hmd.trans hd))
    have hkn : k ≠ 0 := by
      intro he
      subst k
      simp only [zero_mul, zero_add] at hk
      exact hq.ne_one hk
    have hqmin : 16385 ≤ q := by
      change q = k * 16384 + 1 at hk
      omega
    have hql := Nat.le_of_dvd (show 0 < m by omega) hqm
    exact (not_le_of_gt (Nat.sqrt_lt'.mpr hd₂)) (hqmin.trans (hql.trans hms))
  · have := Nat.two_lt_fermatNumber 12
    omega

private theorem twelve_exact_valuation {p k : ℕ} (hp : 1 < p)
    (hd : 2 ^ k ∣ p - 1) (hnd : ¬ 2 ^ (k + 1) ∣ p - 1) :
    padicValNat 2 (p - 1) = k := by
  have hval (i : ℕ) : 2 ^ i ∣ p - 1 ↔ i ≤ padicValNat 2 (p - 1) := by
    have hn : p - 1 ≠ 0 := by omega
    simpa only [hn, false_or] using
      padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) i (p - 1)
  have hl := (hval k).mp hd
  have hu : ¬ k + 1 ≤ padicValNat 2 (p - 1) := fun h => hnd ((hval (k + 1)).mpr h)
  omega

/-- Three published small factors of `F₁₂` suffice for the strict inequality.
Factor values: https://www.fermatsearch.org/factors/faclist.php -/
theorem twelve_bound : a 12 + 1 < A046052 12 := by
  let F : Finset ℕ := (Nat.fermatNumber 12).primeFactors
  let M := F.filter (fun p => padicValNat 2 (p - 1) = A228845 12)
  have ha : 114689 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hb : 26017793 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hc : 63766529 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hva : padicValNat 2 (114689 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvb : padicValNat 2 (26017793 - 1) = 16 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvc : padicValNat 2 (63766529 - 1) = 16 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hmin : A228845 12 ≤ 14 := by simpa only [hva] using min_val_le (n := 12) ha
  have hnot {p : ℕ} (hv : padicValNat 2 (p - 1) = 16) : p ∉ M := by
    intro hp
    have he := (Finset.mem_filter.mp hp).2
    change padicValNat 2 (p - 1) = A228845 12 at he
    omega
  have hbni : 26017793 ∉ insert 63766529 M := by
    simpa only [Finset.mem_insert, (by decide : (26017793 : ℕ) ≠ 63766529), false_or]
      using hnot (p := 26017793) hvb
  have hsub : insert 26017793 (insert 63766529 M) ⊆ F := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hb
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hc
    exact (Finset.mem_filter.mp hp).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hbni,
    Finset.card_insert_of_notMem (hnot (p := 63766529) hvc)] at hcard
  have hcount : F.card ≤ A046052 12 := by
    change (Nat.fermatNumber 12).primeFactorsList.toFinset.card ≤
      (Nat.fermatNumber 12).primeFactorsList.length
    exact List.toFinset_card_le _
  change M.card + 1 < A046052 12
  omega

-- Check the 2200 candidates 16384*k+1 in blocks of a hundred.
private theorem twelve_anchor_prime_factor {d : ℕ} (h₂ : 2 ≤ d)
    (hbound : d < (2201 * 16384 + 1) ^ 2) (hd : d ∣ Nat.fermatNumber 12)
    (htrial : ((List.range 22).all (fun j => (List.range 100).all (fun i =>
      decide (d % ((100 * j + i + 1) * 16384 + 1) ≠ 0)))) = true) :
    d ∈ (Nat.fermatNumber 12).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨?_, hd, ?_⟩
  · refine Nat.prime_def_le_sqrt.mpr ⟨h₂, fun m hm hms hmd => ?_⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 q (by decide) hq
      (hqm.trans (hmd.trans hd))
    change q = k * 16384 + 1 at hk
    have hqlo := hq.one_lt
    have hqm' := Nat.le_of_dvd (show 0 < m by omega) hqm
    have hqhi := lt_of_le_of_lt (hqm'.trans hms) (Nat.sqrt_lt'.mpr hbound)
    have hklo : 1 ≤ k := by omega
    have hkhi : k ≤ 2200 := by omega
    let j := (k - 1) / 100
    let i := (k - 1) % 100
    have hj : j ∈ List.range 22 := List.mem_range.mpr (by dsimp [j]; omega)
    have hi : i ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hindex : 100 * j + i + 1 = k := by
      dsimp [j, i]
      have := Nat.mod_add_div (k - 1) 100
      omega
    have hblock := List.all_eq_true.mp htrial j hj
    have htest := List.all_eq_true.mp hblock i hi
    have hnot : d % ((100 * j + i + 1) * 16384 + 1) ≠ 0 := of_decide_eq_true htest
    apply hnot
    rw [hindex, ← hk]
    exact Nat.dvd_iff_mod_eq_zero.mp (hqm.trans hmd)
  · have := Nat.two_lt_fermatNumber 12
    omega

private theorem twelve_anchor_val_le {p : ℕ} (hp : p ∈ (Nat.fermatNumber 12).primeFactors) :
    14 ≤ padicValNat 2 (p - 1) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp₁ := hprime.one_lt
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 p (by decide) hprime
    (Nat.dvd_of_mem_primeFactors hp)
  have hdiv : 2 ^ 14 ∣ p - 1 := by
    refine ⟨k, ?_⟩
    change p = k * 16384 + 1 at hk
    change p - 1 = 16384 * k
    omega
  exact (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mp hdiv

private theorem twelve_anchor_one_mem : 114689 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_small_factor (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem twelve_anchor_two_mem : 190274191361 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_anchor_prime_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide +kernel)

private theorem twelve_anchor_three_mem : 1256132134125569 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_anchor_prime_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide +kernel)

private theorem twelve_anchor_min : A228845 12 = 14 := by
  have hv : padicValNat 2 (114689 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  obtain ⟨p, hp, hval⟩ := min_val_attained 12
  refine le_antisymm ?_ (hval ▸ twelve_anchor_val_le hp)
  simpa only [hv] using min_val_le (n := 12) twelve_anchor_one_mem

/-- Three different published prime factors of `F₁₂` attain the minimum valuation.
Factor values: https://www.fermatsearch.org/factors/faclist.php -/
theorem three_le_a_twelve : 3 ≤ a 12 := by
  let F : Finset ℕ := (Nat.fermatNumber 12).primeFactors
  let M := F.filter (fun p => padicValNat 2 (p - 1) = A228845 12)
  have hva : padicValNat 2 (114689 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvb : padicValNat 2 (190274191361 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvc : padicValNat 2 (1256132134125569 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  let anchors : Finset ℕ := {114689, 190274191361, 1256132134125569}
  have hsub : anchors ⊆ M := by
    intro p hp
    change p ∈ ({114689, 190274191361, 1256132134125569} : Finset ℕ) at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨twelve_anchor_one_mem, hva.trans twelve_anchor_min.symm⟩
    · exact Finset.mem_filter.mpr ⟨twelve_anchor_two_mem, hvb.trans twelve_anchor_min.symm⟩
    · exact Finset.mem_filter.mpr ⟨twelve_anchor_three_mem, hvc.trans twelve_anchor_min.symm⟩
  have hcard : anchors.card = 3 := by decide
  change 3 ≤ M.card
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- A remaining drop when every later Fermat number has at least five prime factors
with multiplicity, and there is no Fermat prime after index five. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → ¬ (Nat.fermatNumber n).Prime) →
    (∀ n : ℕ, 12 < n → 5 ≤ A046052 n) →
    ∃ n : ℕ, 5 ≤ n ∧ a (n+1) < a n

/-- An even factorization into at least four distinct primes has a nonminimal valuation. -/
def H2 : Prop :=
  ∀ n m : ℕ, n ≠ 12 → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card = 2*m →
    ∃ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p-1) ≠ A228845 n

/-- The one-repetition case with a squared base-two Wieferich divisor. -/
def H3 : Prop :=
  ∀ n m : ℕ, n ≠ 12 → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

theorem bound_of_remaining (h₂ : H2) (h₃ : H3) (n m : ℕ) (hm : 1 < m)
    (hΩ : A046052 n = 2*m) : a n + 1 < A046052 n := by
  by_cases hn : n = 12
  · subst n
    exact twelve_bound
  by_contra hf
  obtain ⟨hu, hgap⟩ := (failure_iff_uniform_and_count n m hm hΩ).mp hf
  have hcard : (Nat.fermatNumber n).primeFactors.card ≤ A046052 n := by
    change (Nat.fermatNumber n).primeFactorsList.toFinset.card ≤
      (Nat.fermatNumber n).primeFactorsList.length
    exact List.toFinset_card_le _
  by_cases hdist : (Nat.fermatNumber n).primeFactors.card = 2*m
  · obtain ⟨q, hq, hne⟩ := h₂ n m hn hm hΩ hdist
    exact hne (hu q hq)
  · have hrep := repeated_wieferich n (by omega)
    obtain ⟨q, hq, hne⟩ := h₃ n m hn hm hΩ (by omega) hrep
    exact hne (hu q hq)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393840.main := by
  intro h₁ h₂ h₃
  have hb := bound_of_remaining h₂ h₃
  refine ⟨?_, hb⟩
  intro mono
  have hnoprime (n : ℕ) (hn : 5 < n) (hp : (Nat.fermatNumber n).Prime) : False :=
    not_monotone_of_later_prime hn hp mono
  have hmany (n : ℕ) (hn : 12 < n) : 5 ≤ A046052 n := by
    have hlarge := le_trans three_le_a_twelve (mono hn.le)
    by_contra! hsmall
    by_cases ht : A046052 n ≤ 3
    · have := few_factors n ht
      omega
    · have := hb n 2 (by decide) (by omega)
      omega
  obtain ⟨n, _, hd⟩ := h₁ hnoprime hmany
  exact hd.not_ge (mono (Nat.le_succ n))

end OMA.R_oeis_a393840_R1
