import OMAReductions.R_arxiv_2509_13432_R2_H2_R1
import OMAReductions.R_arxiv_2509_13432_R3

/-! The stronger universal fixed-factorization hypothesis implies the earlier
one. A verified counterexample to the earlier version thus refutes the stronger
version as well. No claim about the existential root conjecture follows. -/
namespace FaberR199Transfer
open OMA.S_arxiv_2509_13432

theorem stronger_implies_older :
    OMA.R_arxiv_2509_13432_R3.H2 → OMA.R_arxiv_2509_13432_R2_H2_R1.H2 := by
  intro h n hn edge hloop hconn hvt hdeg F hF hlabels
  dsimp only
  intro hnoswap hnonfree
  have hne (v : Fin n) : F 0 v ≠ F 1 v := by
    intro hv
    obtain ⟨j, _, hu⟩ := hlabels v (F 0 v) (hF v 0)
    have h0 : (0 : Fin 2)=j := hu 0 rfl
    have h1 : (1 : Fin 2)=j := hu 1 hv.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)
  have hfix (i : Fin 2) (v : Fin n) : F i v ≠ v := by
    intro hv
    have hh := hF v i
    rw [hv] at hh
    exact hloop v hh
  have htrans : ∀ v u : Fin n, ∃ p ∈ Subgroup.closure (Set.range F), p v=u := by
    intro v u
    have hstep : ∀ a b : Fin n, Relation.ReflTransGen edge a b →
        ∃ p ∈ Subgroup.closure (Set.range F), p a=b := by
      intro a b hab
      induction hab with
      | refl => exact ⟨1,Subgroup.one_mem _,rfl⟩
      | tail hac hcb ih =>
        obtain ⟨p,hp,hpv⟩ := ih
        obtain ⟨i,hi,_⟩ := hlabels _ _ hcb
        refine ⟨F i * p,Subgroup.mul_mem (H := Subgroup.closure (Set.range F))
          (Subgroup.subset_closure ⟨i,rfl⟩) hp,?_⟩
        rw [Equiv.Perm.mul_apply,hpv,hi]
    exact hstep v u (hconn v u)
  have hex : ∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v=v := by
    classical
    by_contra hc
    apply hnonfree
    intro g x hg
    apply Subtype.ext
    by_contra hnot
    exact hc ⟨g.val,g.property,hnot,x,hg⟩
  exact h n hn F hne hfix htrans hex

theorem transferDisproof (hbad : ¬ OMA.R_arxiv_2509_13432_R2_H2_R1.H2) :
    ¬ OMA.R_arxiv_2509_13432_R3.H2 := fun h => hbad (stronger_implies_older h)

#print axioms stronger_implies_older
#print axioms transferDisproof
end FaberR199Transfer
