import OMAReductions.R_arxiv_2509_13432_R1_H2_R2
import Mathlib

-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R2
open OMA.S_arxiv_2509_13432
open Finset

/-- Genuine independent deck translations and exact quotient slots imply a pinned sharp family. -/
def H1 : Prop :=
  ∀ n:ℕ, ∀ F:Fin 2 → Equiv.Perm (Fin n), (∀ x, F 0 x ≠ x) → (∀ x, F 1 x ≠ x) → (∀ x, F 0 x ≠ F 1 x) → (∃ (y m:ℕ) (L D:Type) (g:Group L) (h:Group D) (a:Fintype L) (b:Fintype D) (c:DecidableEq L) (d:DecidableEq D), letI:=g; letI:=h; letI:=a; letI:=b; letI:=c; letI:=d; 1 < y ∧ 1 < Fintype.card D ∧ ∃ (e:Fin n ≃ L × Fin y) (q:L →* D) (R:Fin m → Equiv.Perm (Fin n)) (S:Fin m → Fin y → Fin y) (v:Fin m → Fin y → L) (p:Fin 3 ↪ Fin m), Function.Surjective q ∧ 1 < Nat.card q.ker ∧ (∀ r, R r ∈ Subgroup.closure (Set.range F)) ∧ (∀ r x, e (R r x) = ((e x).1 * v r (e x).2, S r (e x).2)) ∧ (∀ (i:Fin y) (s:Fin y × D), Fintype.card {r:Fin m // (S r i, q (v r i)) = s} = ((univ:Finset L).filter (fun a => q a = s.2)).card) ∧ (∀ k:Fin y → L, (∀ i, q (k i) = 1) → ∃ a:Equiv.Perm (Fin n), a ∈ Subgroup.closure (Set.range F) ∧ ∀ x, e (a x) = ((e x).1 * k (e x).2, (e x).2)) ∧ R (p 0) = 1 ∧ R (p 1) = F 0 ∧ R (p 2) = F 1) → ∃ W:Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧ ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

/-- The inherited oriented residual without an actual legal deck-chart factorization. -/
def H2 : Prop :=
  ∀ n:ℕ, 0 < n → ∀ E:Fin n → Fin n → Prop, (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) → (¬ ∃ (m k:ℕ), 2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2), ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧ ∀ i:ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∀ x y, E x y → ¬ E y x) → (Odd n → ∀ p k:ℕ, p.Prime → n ≠ p^k) → (∀ G:Subgroup (Equiv.Perm (Fin n)), (∀ g:G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) → (∀ x y, ∃ g:G, g.val x=y) → (∀ x y u v, E x y → E u v → ∃ g:G, g.val x = u ∧ g.val y = v) ∧ (Odd n → ¬ Group.IsSolvable G) ∧ (∀ H:Subgroup G, Odd (Nat.card H) → ¬ Nat.Coprime n H.index)) → (¬ ∃ F:Fin 2 → Equiv.Perm (Fin n), (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧ (∃ (y m:ℕ) (L D:Type) (g:Group L) (h:Group D) (a:Fintype L) (b:Fintype D) (c:DecidableEq L) (d:DecidableEq D), letI:=g; letI:=h; letI:=a; letI:=b; letI:=c; letI:=d; 1 < y ∧ 1 < Fintype.card D ∧ ∃ (e:Fin n ≃ L × Fin y) (q:L →* D) (R:Fin m → Equiv.Perm (Fin n)) (S:Fin m → Fin y → Fin y) (v:Fin m → Fin y → L) (p:Fin 3 ↪ Fin m), Function.Surjective q ∧ 1 < Nat.card q.ker ∧ (∀ r, R r ∈ Subgroup.closure (Set.range F)) ∧ (∀ r x, e (R r x) = ((e x).1 * v r (e x).2, S r (e x).2)) ∧ (∀ (i:Fin y) (s:Fin y × D), Fintype.card {r:Fin m // (S r i, q (v r i)) = s} = ((univ:Finset L).filter (fun a => q a = s.2)).card) ∧ (∀ k:Fin y → L, (∀ i, q (k i) = 1) → ∃ a:Equiv.Perm (Fin n), a ∈ Subgroup.closure (Set.range F) ∧ ∀ x, e (a x) = ((e x).1 * k (e x).2, (e x).2)) ∧ R (p 0) = 1 ∧ R (p 1) = F 0 ∧ R (p 2) = F 1)) → ∃ F:Fin 2 → Equiv.Perm (Fin n), (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧ ∃ W:Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧ ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R2.H2 := by
  classical
  intro h1 h2 n hn E hlo hconn hvt hdeg hshift hor hp hG
  by_cases hc : ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧ (∃ (y m:ℕ) (L D:Type) (g:Group L) (h:Group D) (a:Fintype L) (b:Fintype D) (c:DecidableEq L) (d:DecidableEq D), letI:=g; letI:=h; letI:=a; letI:=b; letI:=c; letI:=d; 1 < y ∧ 1 < Fintype.card D ∧ ∃ (e:Fin n ≃ L × Fin y) (q:L →* D) (R:Fin m → Equiv.Perm (Fin n)) (S:Fin m → Fin y → Fin y) (v:Fin m → Fin y → L) (p:Fin 3 ↪ Fin m), Function.Surjective q ∧ 1 < Nat.card q.ker ∧ (∀ r, R r ∈ Subgroup.closure (Set.range F)) ∧ (∀ r x, e (R r x) = ((e x).1 * v r (e x).2, S r (e x).2)) ∧ (∀ (i:Fin y) (s:Fin y × D), Fintype.card {r:Fin m // (S r i, q (v r i)) = s} = ((univ:Finset L).filter (fun a => q a = s.2)).card) ∧ (∀ k:Fin y → L, (∀ i, q (k i) = 1) → ∃ a:Equiv.Perm (Fin n), a ∈ Subgroup.closure (Set.range F) ∧ ∀ x, e (a x) = ((e x).1 * k (e x).2, (e x).2)) ∧ R (p 0) = 1 ∧ R (p 1) = F 0 ∧ R (p 2) = F 1)
  · obtain ⟨F,hF,hlabels,hchart⟩ := hc
    have hf0 (x : Fin n) : F 0 x ≠ x := by
      intro h
      exact hlo x (by simpa only [h] using hF x 0)
    have hf1 (x : Fin n) : F 1 x ≠ x := by
      intro h
      exact hlo x (by simpa only [h] using hF x 1)
    have hf01 (x : Fin n) : F 0 x ≠ F 1 x := by
      intro h
      obtain ⟨i,hi,hu⟩ := hlabels x (F 1 x) (hF x 1)
      exact (by decide : (0 : Fin 2) ≠ 1) ((hu 0 h).trans (hu 1 rfl).symm)
    exact ⟨F,hF,hlabels,h1 n F hf0 hf1 hf01 hchart⟩
  · exact h2 n hn E hlo hconn hvt hdeg hshift hor hp hG hc

end OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R2
