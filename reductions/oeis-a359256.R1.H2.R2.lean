import OMAReductions.R_oeis_a359256_R1

/-!
A polynomial bound on omissions at sparse scales implies surjectivity.
The argument up to cover_iff follows the reduction in PR #193073.
-/

-- Credit: @Deldor14
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/277a11d27f27c44fb0971174970eb9aba4aec562/reductions/oeis-a359256.R1.H2.R1.lean
namespace OMA.R_oeis_a359256_R1_H2_R2
open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)

private def Seen (m : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ a n=m
private def Allowed (x m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x+m → p ∣ m

private theorem from_mem {k v : ℕ} (h : v ∈ terms k) : Seen v := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have b : i < k+2 := by simpa only [length_terms] using hi
  refine ⟨i+1,by omega,?_⟩
  rw [a_eq k (i+1) (by omega) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

private theorem persist {u v x : ℕ} (hu : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  induction v,hu using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact List.mem_append_left _ ih

private theorem stable_prefix (m : ℕ) : ∃ K : ℕ, ∀ v ≤ m, Seen v → v ∈ terms K := by
  induction m with
  | zero =>
    by_cases h : Seen 0
    · obtain ⟨n,hn,he⟩ := h
      exact ⟨n,fun v hv _ => by
        obtain rfl : v=0 := by omega
        exact he ▸ mem_terms n n hn (by omega)⟩
    · refine ⟨0,fun v hv hs => ?_⟩
      obtain rfl : v=0 := by omega
      exact (h hs).elim
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : Seen (m+1)
    · obtain ⟨n,hn,he⟩ := h
      refine ⟨max K n,fun v hv hs => ?_⟩
      rcases eq_or_lt_of_le hv with eq|lt
      · subst v
        exact he ▸ mem_terms (max K n) n hn (by omega)
      · exact persist (le_max_left _ _) (hK v (by omega) hs)
    · refine ⟨K,fun v hv hs => hK v ?_ hs⟩
      by_contra! hh
      obtain rfl : v=m+1 := by omega
      exact h hs

private theorem last_eq (k : ℕ) : (terms k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => rw [show k+1+2=k+3 by omega, a_add_three, terms_succ]; simp

/-- An omitted positive value has only bounded admissible predecessors among all values ever seen. -/
theorem forcing {m : ℕ} (hm : 0 < m) (visits : ∀ B : ℕ, ∃ x : ℕ, B < x ∧ Seen x ∧ Allowed x m) :
    Seen m := by
  by_contra missing
  obtain ⟨K,hK⟩ := stable_prefix m
  obtain ⟨x,hx,⟨n,hn,he⟩,ok⟩ := visits ((terms K).toFinset.sup id)
  have late : K+2 < n := by
    by_contra! small
    have mem : x ∈ (terms K).toFinset := List.mem_toFinset.mpr (he ▸ mem_terms K n hn small)
    have le := Finset.le_sup (f:=id) mem
    change x ≤ _ at le
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have admissible : m ∈ {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Allowed ((terms k).getLastD 0) v} := by
    exact ⟨hm,fun h => missing (from_mem h), by rwa [last_eq,he]⟩
  have bound : next (terms k) ≤ m := Nat.sInf_le admissible
  have fresh : next (terms k) ∉ terms k :=
    (Nat.sInf_mem (Set.nonempty_of_mem admissible)).2.1
  have occurs : Seen (next (terms k)) := ⟨k+3,by omega,a_add_three k⟩
  exact fresh (persist (by omega : K ≤ k) (hK _ bound occurs))

/-- Multiplying m by q^e-1 gives an admissible predecessor whenever q divides m. -/
theorem powers_allowed {m q e : ℕ} (hq : 0 < q) (div : q ∣ m) :
    Allowed (m*(q^e-1)) m := by
  have pos : 1 ≤ q^e := Nat.pow_pos hq
  have sum : m*(q^e-1)+m=m*q^e := by
    conv_rhs => rw [← Nat.sub_add_cancel pos]
    rw [Nat.mul_add,Nat.mul_one]
  intro p hp h
  rw [sum] at h
  exact (hp.dvd_mul.mp h).elim id (fun d => dvd_trans (hp.dvd_of_dvd_pow d) div)

/-- Coverage of large multiples of d forces the appearance of every target m
having a divisor q > 1 coprime to d. -/
theorem lift_multiple {d T m q : ℕ} (hd : 0 < d) (hm : 0 < m) (hq : 1 < q)
    (div : q ∣ m) (cop : q.Coprime d)
    (cover : ∀ x : ℕ, T < x → d ∣ x → Seen x) : Seen m := by
  apply forcing hm
  intro B
  let k := T+B+2
  let e := d.totient*k
  have hp : 1 ≤ d.totient := Nat.totient_pos.mpr hd
  have high : k ≤ e := Nat.le_mul_of_pos_left k hp
  have bigger : e < q^e := Nat.lt_pow_self hq
  have hm1 : q^e-1 ≤ m*(q^e-1) := Nat.le_mul_of_pos_left _ hm
  have expmod : q^e ≡ 1 [MOD d] := by
    simpa only [e,pow_mul,one_pow] using (Nat.ModEq.pow_totient cop).pow k
  have dvd : d ∣ q^e-1 := expmod.symm.dvd'
  refine ⟨m*(q^e-1),?_,cover _ ?_ (dvd_mul_of_dvd_right dvd m),powers_allowed (by omega) div⟩ <;>
    dsimp [k] at high <;> omega

/-- It suffices to visit the tail of the multiples of any single positive d.
The auxiliary modulus d*m+1 allows every target m to be reached in two applications. -/
theorem cover_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_oeis_a359256_R1.H2 ↔ ∃ T : ℕ, ∀ x : ℕ, T < x → d ∣ x → Seen x := by
  constructor
  · intro all
    exact ⟨0,fun x hx _ => all x hx⟩
  rintro ⟨T,cover⟩ m hm
  rcases eq_or_lt_of_le hm with eq | big
  · subst m
    exact ⟨1,by omega,a_one⟩
  let r := d*m+1
  have hr : 1 < r := by dsimp [r]; nlinarith
  have rcop : r.Coprime d := (Nat.coprime_mul_left_add_left 1 d m).2 (Nat.coprime_one_left _)
  have mcop : m.Coprime r := (Nat.coprime_mul_right_add_right m 1 d).2 (Nat.coprime_one_right _)
  have second : ∀ y : ℕ, 0 < y → r ∣ y → Seen y :=
    fun y hy hdiv => lift_multiple hd hy hr hdiv rcop cover
  exact lift_multiple (by omega : 0 < r) hm big (dvd_refl m) mcop second

end OMA.R_oeis_a359256_R1_H2_R2

namespace OMA.R_oeis_a359256_R1_H2_R2

/-- Increasing the exponent of the cardinality bound adds one fresh prime. -/
private theorem pack (k : ℕ) :
    ∃ D : ℕ, 1 < D ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ S : Finset ℕ, t ^ k ≤ S.card ∧
        ∀ u ∈ S, 1 < u ∧ u ≤ D ^ t ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∣ D := by
  induction k with
  | zero =>
    refine ⟨2, by decide, ?_⟩
    intro t ht
    refine ⟨{2}, by simp, ?_⟩
    intro u hu
    have hu2 : u = 2 := Finset.mem_singleton.mp hu
    subst u
    exact ⟨by decide, Nat.le_self_pow (by omega : t ≠ 0) 2, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨D, hD, hpack⟩ := ih
    obtain ⟨q, hqD, hq⟩ := Nat.exists_infinite_primes (D + 1)
    have hqND : ¬ q ∣ D := by
      intro hd
      have h := Nat.le_of_dvd (show 0 < D by omega) hd
      omega
    refine ⟨D * q, hD.trans_le (Nat.le_mul_of_pos_right D hq.pos), ?_⟩
    intro t ht
    obtain ⟨S, hcard, hS⟩ := hpack t ht
    let pairs := S ×ˢ Finset.range t
    let f : ℕ × ℕ → ℕ := fun x => x.1 * q ^ x.2
    have exponent (u i : ℕ) (hu : u ∈ S) : (u * q ^ i).factorization q = i := by
      obtain ⟨hu1, _, hdiv⟩ := hS u hu
      have hqNu : ¬ q ∣ u := fun h => hqND (hdiv q hq h)
      rw [Nat.factorization_mul (show u ≠ 0 by omega) (pow_ne_zero i hq.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqNu,
        Nat.factorization_pow_self hq, zero_add]
    have hinj : Set.InjOn f (↑pairs : Set (ℕ × ℕ)) := by
      rintro ⟨u, i⟩ hu ⟨v, j⟩ hv heq
      change (u, i) ∈ S ×ˢ Finset.range t at hu
      change (v, j) ∈ S ×ˢ Finset.range t at hv
      have huS : u ∈ S := (Finset.mem_product.mp hu).1
      have hvS : v ∈ S := (Finset.mem_product.mp hv).1
      change u * q ^ i = v * q ^ j at heq
      have hij : i = j := by
        calc
          i = (u * q ^ i).factorization q := (exponent u i huS).symm
          _ = (v * q ^ j).factorization q :=
            congrArg (fun z : ℕ => z.factorization q) heq
          _ = j := exponent v j hvS
      subst j
      have huv : u = v := mul_right_cancel₀ (pow_ne_zero i hq.ne_zero) heq
      subst v
      rfl
    refine ⟨pairs.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]
      change t ^ (k + 1) ≤ (S ×ˢ Finset.range t).card
      rw [Finset.card_product, Finset.card_range, pow_succ]
      exact Nat.mul_le_mul_right t hcard
    · intro z hz
      obtain ⟨⟨u, i⟩, hx, rfl⟩ := Finset.mem_image.mp hz
      change (u, i) ∈ S ×ˢ Finset.range t at hx
      obtain ⟨hu, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hu1, huD, hdiv⟩ := hS u hu
      have hit : i ≤ t := (Finset.mem_range.mp hi).le
      change 1 < u * q ^ i ∧ u * q ^ i ≤ (D * q) ^ t ∧
        ∀ p : ℕ, p.Prime → p ∣ u * q ^ i → p ∣ D * q
      refine ⟨hu1.trans_le (Nat.le_mul_of_pos_right u (Nat.pow_pos hq.pos)), ?_, ?_⟩
      · rw [mul_pow]
        exact Nat.mul_le_mul huD (Nat.pow_le_pow_right hq.pos hit)
      · intro p hp hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact dvd_trans (hdiv p hp hd) (Nat.dvd_mul_right D q)
        · exact dvd_trans (hp.dvd_of_dvd_pow hd) (Nat.dvd_mul_left q D)

end OMA.R_oeis_a359256_R1_H2_R2

namespace OMA.R_oeis_a359256_R1_H2_R2

open OMA.S_oeis_a359256

/-- At arbitrarily large scales in each integer base, the number of missing
positive multiples of one fixed d is polynomial in the exponent. The exceptional
values may vary with the scale. -/
def H1 : Prop :=
  ∃ d k : ℕ, 0 < d ∧ ∀ B : ℕ, 1 < B → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ^ k ∧
      ∀ x : ℕ, 0 < x → d ∣ x → x ≤ B ^ t → x ∉ E → ∃ n : ℕ, 1 ≤ n ∧ a n = x

private theorem large_image {k t m V : ℕ} (hm : 0 < m) (ht : V + 3 ≤ t)
    (S E : Finset ℕ) (hs : t ^ (k+1) ≤ S.card) (he : E.card ≤ t ^ k)
    (hpos : ∀ u ∈ S, 1 < u) :
    ∃ u ∈ S, V < m * (u - 1) ∧ m * (u - 1) ∉ E := by
  classical
  by_contra! h
  let f : ℕ → ℕ := fun u => m * (u - 1)
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro u hu v hv eq
    have hu' := hpos u hu
    have hv' := hpos v hv
    have heq : u - 1 = v - 1 := Nat.eq_of_mul_eq_mul_left hm eq
    omega
  have sub : S.image f ⊆ E ∪ Finset.range (V + 1) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    by_cases small : m * (u - 1) ≤ V
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))
    · exact Finset.mem_union.mpr (Or.inl (h u hu (by omega)))
  have hb := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hb
  have hp : 1 ≤ t ^ k := Nat.one_le_pow _ _ (by omega)
  have lower := Nat.mul_le_mul_right (t ^ k) ht
  have hv := Nat.mul_le_mul_left V hp
  rw [pow_succ, Nat.mul_comm (t ^ k) t] at hs
  rw [Nat.add_mul, Nat.mul_comm 3] at lower
  omega

theorem main : H1 → OMA.R_oeis_a359256_R1.H2 := by
  rintro ⟨d, k, hd, hk⟩
  obtain ⟨D, hD, hpack⟩ := pack (k+1)
  apply (cover_iff (d*D) (Nat.mul_pos hd (by omega))).mpr
  refine ⟨1, ?_⟩
  intro m hm hprod
  have hdm : d ∣ m := dvd_trans (Nat.dvd_mul_right d D) hprod
  have hDm : D ∣ m := dvd_trans (Nat.dvd_mul_left D d) hprod
  have hm0 : 0 < m := by omega
  apply forcing hm0
  intro V
  have hB : 1 < m * D := hD.trans_le (Nat.le_mul_of_pos_left D hm0)
  obtain ⟨t, ht, E, he, hcover⟩ := hk (m*D) hB (V+3)
  obtain ⟨S, hs, hS⟩ := hpack t (by omega)
  obtain ⟨u, hu, hv, hfree⟩ := large_image hm0 ht S E hs he (fun z hz => (hS z hz).1)
  obtain ⟨hu1, hbound, hfactor⟩ := hS u hu
  have hmp : m ≤ m ^ t := by
    have h := Nat.pow_le_pow_right hm0 (show 1 ≤ t by omega)
    simpa only [pow_one] using h
  have hx : m * (u - 1) ≤ (m * D) ^ t := by
    rw [mul_pow]
    exact Nat.mul_le_mul hmp (by omega)
  refine ⟨m * (u-1), hv, hcover _ (by omega) (dvd_mul_of_dvd_left hdm _) hx hfree, ?_⟩
  intro p hp hpd
  have hh : m * (u-1) + m = m * u := by
    rw [← Nat.mul_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
  rw [hh] at hpd
  rcases hp.dvd_mul.mp hpd with hd | hd
  · exact hd
  · exact dvd_trans (hfactor p hp hd) hDm

end OMA.R_oeis_a359256_R1_H2_R2
