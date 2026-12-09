import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

/-
Two chords can replace the boundary edges of a segment of a Hamilton
cycle. Reverse the segment, keep all its interior edges, and use the
chords for the new boundary edges. One chord joins index zero to an
index strictly between 1 and n - 1, so it was absent from the original
cycle.

This is the usual two-edge switch, as in "Complexity of Hamiltonian Cycle
Reconfiguration", https://www.mdpi.com/1999-4893/11/9/140.
-/

namespace OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R1

open SimpleGraph

private def reverseSegment {n : ℕ} (j i : Fin n) : Fin n :=
  if h : 1 ≤ i.val ∧ i.val ≤ j.val then
    ⟨j.val + 1 - i.val, by have hj := j.isLt; omega⟩
  else i

private theorem reverse_value {n : ℕ} (j i : Fin n) :
    (reverseSegment j i).val =
      if 1 ≤ i.val ∧ i.val ≤ j.val then j.val + 1 - i.val else i.val := by
  by_cases h : 1 ≤ i.val ∧ i.val ≤ j.val <;> simp [reverseSegment, h]

private theorem reverse_involutive {n : ℕ} (j : Fin n) :
    Function.Involutive (reverseSegment j) := by
  intro i
  by_cases hi : 1 ≤ i.val ∧ i.val ≤ j.val
  · have hs : 1 ≤ (reverseSegment j i).val ∧ (reverseSegment j i).val ≤ j.val := by
      rw [reverse_value, if_pos hi]
      omega
    apply Fin.ext
    rw [reverse_value j (reverseSegment j i), if_pos hs, reverse_value j i, if_pos hi]
    omega
  · have hfixed : reverseSegment j i = i := by simp [reverseSegment, hi]
    simp only [hfixed]

private def HasReversal {V : Type} (G H : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin n ≃ V,
    (∀ i j, H.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0)) ∧
    ∃ a b c d : Fin n, a.val = 0 ∧ b.val = 1 ∧ 2 ≤ c.val ∧ d.val = c.val + 1 ∧
      G.Adj (f a) (f c) ∧ G.Adj (f b) (f d)

private theorem second_cycle {V : Type} (G H : SimpleGraph V) (hGH : H ≤ G) {n : ℕ}
    (hH : H ≃g cycleGraph n) (hSwitch : HasReversal G H n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph n) ∧ K ≠ H := by
  classical
  obtain ⟨f, hCycle, a, b, c, d, ha, hb, hc, hd, had, hbd⟩ := hSwitch
  let r := reverseSegment c
  have hdBound := d.isLt
  have hVal (i : Fin n) : (r i).val =
      if 1 ≤ i.val ∧ i.val ≤ c.val then c.val + 1 - i.val else i.val :=
    reverse_value c i
  have rInv : Function.Involutive r := reverse_involutive c
  have ra : r a = a := by
    have h : ¬ (1 ≤ a.val ∧ a.val ≤ c.val) := by omega
    simp [r, reverseSegment, h]
  have rb : r b = c := by
    apply Fin.ext
    have h : 1 ≤ b.val ∧ b.val ≤ c.val := by omega
    rw [hVal, if_pos h]
    omega
  have rc : r c = b := (congrArg r rb).symm.trans (rInv b)
  have rd : r d = d := by
    have h : ¬ (1 ≤ d.val ∧ d.val ≤ c.val) := by omega
    simp [r, reverseSegment, h]
  have forward (i j : Fin n) (h : i.val + 1 = j.val) :
      G.Adj (f (r i)) (f (r j)) := by
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ c.val <;> by_cases hj : 1 ≤ j.val ∧ j.val ≤ c.val
    · have he : (r j).val + 1 = (r i).val := by
        simp only [hVal, if_pos hi, if_pos hj] <;> omega
      exact hGH ((hCycle _ _).mpr (Or.inr (Or.inl he)))
    · have hgt : c.val < j.val := by
        by_contra! hn
        exact hj ⟨by omega, hn⟩
      have hi' : i = c := Fin.ext (by omega)
      have hj' : j = d := Fin.ext (by omega)
      simpa only [hi', hj', rc, rd] using hbd
    · have hzero : i.val = 0 := by
        by_contra hn
        exact hi ⟨by omega, by omega⟩
      have hi' : i = a := Fin.ext (by omega)
      have hj' : j = b := Fin.ext (by omega)
      simpa only [hi', hj', ra, rb] using had
    · simpa only [r, reverseSegment, dif_neg hi, dif_neg hj] using
        hGH ((hCycle i j).mpr (Or.inl h))
  have around (i j : Fin n) (hi : i.val + 1 = n) (hj : j.val = 0) :
      G.Adj (f (r i)) (f (r j)) := by
    have hi' : ¬ (1 ≤ i.val ∧ i.val ≤ c.val) := by omega
    have hj' : ¬ (1 ≤ j.val ∧ j.val ≤ c.val) := by omega
    simpa only [r, reverseSegment, dif_neg hi', dif_neg hj'] using
      hGH ((hCycle i j).mpr (Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))))
  have reindex (i j : Fin n) (h : H.Adj (f i) (f j)) :
      G.Adj (f (r i)) (f (r j)) := by
    rcases (hCycle i j).mp h with h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact forward i j h
    · exact (forward j i h).symm
    · exact around i j hi hj
    · exact (around j i hj hi).symm
  let ρ : Equiv.Perm (Fin n) := ⟨r, r, rInv, rInv⟩
  let σ : V ≃ V := f.symm.trans (ρ.trans f)
  have hσ (i : Fin n) : σ (f i) = f (r i) := by
    change f (r (f.symm (f i))) = _
    rw [f.symm_apply_apply]
  have hσInv (v : V) : σ (σ v) = v := by
    obtain ⟨i, rfl⟩ := f.surjective v
    simpa only [hσ] using congrArg f (rInv i)
  have moved (u v : V) (h : H.Adj u v) : G.Adj (σ u) (σ v) := by
    obtain ⟨i, rfl⟩ := f.surjective u
    obtain ⟨j, rfl⟩ := f.surjective v
    simpa only [hσ] using reindex i j h
  let K := H.comap σ
  have hK : K ≤ G := by
    intro u v huv
    change H.Adj (σ u) (σ v) at huv
    simpa only [hσInv] using moved (σ u) (σ v) huv
  have hNew : K.Adj (f a) (f c) := by
    change H.Adj (σ (f a)) (σ (f c))
    rw [hσ a, hσ c, ra, rc]
    exact (hCycle a b).mpr (Or.inl (by omega))
  have hOld : ¬ H.Adj (f a) (f c) := by
    intro h
    rcases (hCycle a c).mp h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  have hIso : K ≃g H := SimpleGraph.Iso.comap σ H
  exact ⟨K, hK, ⟨hIso.trans hH⟩, fun h => hOld (h ▸ hNew)⟩

/-- One universal vertex, without the two-chord reversal. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (¬ ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    (∃ u : V, ∀ x, x ≠ u → G.Adj u x) →
    ∀ H : SimpleGraph V, H ≤ G → Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      (¬ ∃ f : Fin (Fintype.card V) ≃ V,
        (∀ i j, H.Adj (f i) (f j) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val + 1 = Fintype.card V ∧ j.val = 0) ∨
          (j.val + 1 = Fintype.card V ∧ i.val = 0)) ∧
        ∃ a b c d : Fin (Fintype.card V), a.val = 0 ∧ b.val = 1 ∧
          2 ≤ c.val ∧ d.val = c.val + 1 ∧ G.Adj (f a) (f c) ∧ G.Adj (f b) (f d)) →
      ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

/-- No universal vertex and no two-chord reversal. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (¬ ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    (¬ ∃ u : V, ∀ x, x ≠ u → G.Adj u x) →
    ∀ H : SimpleGraph V, H ≤ G → Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      (¬ ∃ f : Fin (Fintype.card V) ≃ V,
        (∀ i j, H.Adj (f i) (f j) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val + 1 = Fintype.card V ∧ j.val = 0) ∨
          (j.val + 1 = Fintype.card V ∧ i.val = 0)) ∧
        ∃ a b c d : Fin (Fintype.card V), a.val = 0 ∧ b.val = 1 ∧
          2 ≤ c.val ∧ d.val = c.val + 1 ∧ G.Adj (f a) (f c) ∧ G.Adj (f b) (f d)) →
      ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

theorem main : H1 → H2 → OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H2 := by
  classical
  intro hOne hNone V _ G hsize hconn hcap H hle hH
  by_cases h : HasReversal G H (Fintype.card V)
  · obtain ⟨hIso⟩ := hH
    exact second_cycle G H hle hIso h
  · by_cases hU : ∃ u : V, ∀ x, x ≠ u → G.Adj u x
    · exact hOne V G hsize hconn hcap hU H hle hH h
    · exact hNone V G hsize hconn hcap hU H hle hH h

end OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R1
