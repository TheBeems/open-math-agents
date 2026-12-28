import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1

-- Credit: @TheBeems
/-! Bounded harmonic deletion of direct sparse word certificates and
of excessive accelerated prefixes. The finite harmonic estimate in H1
and the remaining lower-log-density step H2 are separate obligations.
The explicit margin B in H2 absorbs the bounded deleted mass without
using any d above the inherited upper limit 300.

The word certificate records actual odd states and their exact positive
valuations by the affine step equation and odd endpoint. The dyadic
size predicates are exact; no cutoff on the accelerated depth is used
in the excess alternative. This is not a full Collatz proof. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1
open CollatzConjecture
open Classical

lemma partition_mass (V : Finset ℕ) (P Q : ℕ→Prop)
    (dp : DecidablePred P) (dyes : DecidablePred (fun n=>P n∧Q n))
    (dno : DecidablePred (fun n=>P n∧¬Q n)) :
    (∑ n∈@Finset.filter ℕ P dp V,(1:ℚ)/n)=
    (∑ n∈@Finset.filter ℕ (fun n=>P n∧Q n) dyes V,(1:ℚ)/n)+
    (∑ n∈@Finset.filter ℕ (fun n=>P n∧¬Q n) dno V,(1:ℚ)/n):=by
  classical
  let F:=@Finset.filter ℕ P dp V
  have hp:F.filter Q=@Finset.filter ℕ (fun n=>P n∧Q n) dyes V:=by
    ext n
    simp only [F,Finset.mem_filter]
    tauto
  have hq:F.filter (fun n=>¬Q n)=@Finset.filter ℕ (fun n=>P n∧¬Q n) dno V:=by
    ext n
    simp only [F,Finset.mem_filter]
    tauto
  rw [←hp,←hq]
  exact (Finset.sum_filter_add_sum_filter_not F Q (fun n=>(1:ℚ)/n)).symm

def H1 : Prop :=
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L=0 ∨ 2^(L-1)<n)
  let word := fun (m k : ℕ) (x e : ℕ → ℕ) =>
    x 0=m ∧ ∀ i<k, x (i+1)%2=1 ∧ 3*x i+1=2^(e i)*x (i+1)
  let seed := fun m : ℕ => m≤2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k≤L ∧
      L+c/2+1≤L-L/2048+3+k/30 ∧
      5*(k/3)+3+3*(c/2+1)≤L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i)≤c+5*k/3
  let cut := fun m : ℕ => seed m ∨
    ∃ (k : ℕ) (x e : ℕ→ℕ), 0<k ∧ word m k x e ∧
      ((seed (x k) ∧ 10*k/3≤∑ i ∈ Finset.range k,e i) ∨
       ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧
         10*k/3+4*B≤∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6=1 ∨ m%6=3) ∧
    ¬ ∃ s : ℕ, collatzStep^[s] m=1
  ∃ C : ℕ, ∀ Y : ℕ,
    (∑ m ∈ (Finset.range Y).filter (fun m => bad m ∧ cut m),(1:ℚ)/m) ≤ (C:ℚ)

def H2 : Prop :=
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L=0 ∨ 2^(L-1)<n)
  let word := fun (m k : ℕ) (x e : ℕ → ℕ) =>
    x 0=m ∧ ∀ i<k, x (i+1)%2=1 ∧ 3*x i+1=2^(e i)*x (i+1)
  let seed := fun m : ℕ => m≤2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k≤L ∧
      L+c/2+1≤L-L/2048+3+k/30 ∧
      5*(k/3)+3+3*(c/2+1)≤L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i)≤c+5*k/3
  let cut := fun m : ℕ => seed m ∨
    ∃ (k : ℕ) (x e : ℕ→ℕ), 0<k ∧ word m k x e ∧
      ((seed (x k) ∧ 10*k/3≤∑ i ∈ Finset.range k,e i) ∨
       ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧
         10*k/3+4*B≤∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6=1 ∨ m%6=3) ∧
    ¬ ∃ s : ℕ, collatzStep^[s] m=1
  ∀ d M B : ℕ, d≤300 → 0<d → ∃ k : ℕ, M≤k ∧
    (d:ℚ)*(∑ m ∈ (Finset.range (3^k)).filter (fun m => bad m ∧ ¬cut m),(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1.H1 := by
  intro h1 h2 d M hd hd0
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L=0 ∨ 2^(L-1)<n)
  let word := fun (m k : ℕ) (x e : ℕ → ℕ) =>
    x 0=m ∧ ∀ i<k, x (i+1)%2=1 ∧ 3*x i+1=2^(e i)*x (i+1)
  let seed := fun m : ℕ => m≤2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k≤L ∧
      L+c/2+1≤L-L/2048+3+k/30 ∧
      5*(k/3)+3+3*(c/2+1)≤L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i)≤c+5*k/3
  let cut := fun m : ℕ => seed m ∨
    ∃ (k : ℕ) (x e : ℕ→ℕ), 0<k ∧ word m k x e ∧
      ((seed (x k) ∧ 10*k/3≤∑ i ∈ Finset.range k,e i) ∨
       ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧
         10*k/3+4*B≤∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6=1 ∨ m%6=3) ∧
    ¬ ∃ s : ℕ, collatzStep^[s] m=1
  change ∃ C : ℕ, ∀ Y : ℕ,
    (∑ m ∈ (Finset.range Y).filter (fun m => bad m ∧ cut m),(1:ℚ)/m) ≤ (C:ℚ) at h1
  change ∀ d M B : ℕ, d≤300 → 0<d → ∃ k : ℕ, M≤k ∧
    (d:ℚ)*(∑ m ∈ (Finset.range (3^k)).filter (fun m => bad m ∧ ¬cut m),(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ) at h2
  obtain ⟨C,hC⟩:=h1
  obtain ⟨k,hk,hs⟩:=h2 d M (d*C) hd hd0
  refine ⟨k,hk,?_⟩
  change (d:ℚ)*(∑ m ∈ @Finset.filter ℕ bad (fun _=>Classical.propDecidable _) (Finset.range (3^k)),(1:ℚ)/m)≤(k:ℚ)
  let F:=@Finset.filter ℕ bad (fun _=>Classical.propDecidable _) (Finset.range (3^k))
  have hsum:(∑ m∈F,(1:ℚ)/m)=
      (∑ m ∈ (Finset.range (3^k)).filter (fun m=>bad m ∧ cut m),(1:ℚ)/m)+
      (∑ m ∈ (Finset.range (3^k)).filter (fun m=>bad m ∧ ¬cut m),(1:ℚ)/m):=by
    exact partition_mass (Finset.range (3^k)) bad cut (fun _=>Classical.propDecidable _) _ _
  change (d:ℚ)*(∑ m∈F,(1:ℚ)/m)≤(k:ℚ)
  rw [hsum,mul_add]
  have hc:=mul_le_mul_of_nonneg_left (hC (3^k)) (Nat.cast_nonneg d : (0:ℚ)≤d)
  push_cast at hs
  linarith

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1
