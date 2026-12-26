import OMAReductions.R_opg_adams_conjecture_R3_H2_R2

/-!
# Delete a vertex and compare endpoint classes

For a vertex v set A = N⁺(v), B = N⁻(v). Count nontrivial simple
paths in the vertex-deleted tournament by their two endpoint classes.

H1 is an exact first-difference identity. For the outgoing star at v,
each cycle through v is lost exactly once, on reversing its first arc
from v. Cutting at v gives an A-to-B path. A newly gained cycle uses
the reversed arc a → v and starts from v towards a different vertex
of A, so deleting v gives a path internal to A in its endpoints.
Summing over the incoming star changes the internal class to B.
The paths themselves may use both classes. This is related to the
individual gain identity of @zaileron in the original R3.

H2 is a purely path-counting question. Does some vertex have more
A-to-B paths than paths internal in at least one of the two classes?
This sufficient condition does not ask that every star have positive
gain. No claim of equivalence is needed.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R2_H2_R1

open OMA.S_opg_adams_conjecture (cycles reverse)
open Classical

def H1 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ∀ (v : Fin n) (out : Bool),
    let P := fun (v : Fin n) (R S : Fin n → Prop) =>
      {l : List (Fin n) | l.Nodup ∧ l.IsChain G ∧ v ∉ l ∧ 2 ≤ l.length ∧
        (∃ a, l.head? = some a ∧ R a) ∧ (∃ b, l.getLast? = some b ∧ S b)}.ncard

    let A := fun x => G v x
    let B := fun x => G x v
    let U := if out = true then A else B
    let E := Finset.univ.filter (fun e : Fin n × Fin n =>
      G e.1 e.2 ∧ (if out = true then e.1 = v else e.2 = v))
    (∑ e ∈ E, (cycles (reverse G e.1 e.2)).ncard) + P v A B =
      (∑ _e ∈ E, (cycles G).ncard) + P v U U

def H2 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∃ S : Finset (Fin n), 4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard
      < S.card * (n - S.card)) →
    ∃ (v : Fin n) (out : Bool),
    let P := fun (v : Fin n) (R S : Fin n → Prop) =>
      {l : List (Fin n) | l.Nodup ∧ l.IsChain G ∧ v ∉ l ∧ 2 ≤ l.length ∧
        (∃ a, l.head? = some a ∧ R a) ∧ (∃ b, l.getLast? = some b ∧ S b)}.ncard

    let A := fun x => G v x
    let B := fun x => G x v
    let U := if out = true then A else B
    P v U U < P v A B

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R2.H2 := by
  intro account findStar n G irr tour nt cut strong sparse
  obtain ⟨v, out, more⟩ := findStar n G irr tour nt cut strong sparse
  have eq := account n G irr tour v out
  let E := Finset.univ.filter (fun e : Fin n × Fin n =>
      G e.1 e.2 ∧ (if out = true then e.1 = v else e.2 = v))
  by_contra no
  have le : (∑ _e ∈ E, (cycles G).ncard) ≤
      ∑ e ∈ E, (cycles (reverse G e.1 e.2)).ncard := by
    apply Finset.sum_le_sum
    intro e he
    exact le_of_not_gt (fun h => no ⟨e.1, e.2, (Finset.mem_filter.mp he).2.1, h⟩)
  exact (ne_of_lt (add_lt_add_of_le_of_lt le more)) eq.symm

end OMA.R_opg_adams_conjecture_R3_H2_R2_H2_R1
