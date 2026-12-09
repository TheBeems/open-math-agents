import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

/-!
The ambiguous cards of a two-degree graph force consecutive degrees and a
higher-degree neighbor at each vertex. If just two vertices have the higher
degree and share no lower-degree neighbor, every lower-degree vertex meets
exactly one of them. A low card has exactly one vertex still showing the
higher degree, so this condition passes to every reconstruction. In a high
card the remaining high vertex is joined to all other vertices of its card
degree and to no others. Such vertices are interchangeable before reattaching
the deletion. The degree comparisons use Kelly's identity from the parent
reductions by @pRizz. See https://doi.org/10.2140/pjm.1957.7.961.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1

open SimpleGraph ReconstructionConjecture
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2
open Classical

private theorem top_in_card {V : Type} [Fintype V] (K : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ v, K.degree v = d ∨ K.degree v = d + 1)
    (v : V) (x : ({v}ᶜ : Set V)) :
    (K.induce {v}ᶜ).degree x = d + 1 ↔ K.degree x = d + 1 ∧ ¬K.Adj x v := by
  have h := induce_degree K v x
  rcases hdeg x with hx | hx
  · by_cases he : K.Adj x v <;> simp [he, hx] at h ⊢ <;> omega
  · by_cases he : K.Adj x v <;> simp [he, hx] at h ⊢ <;> omega

private theorem low_card_unique_iff {V : Type} [Fintype V] (K : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ x, K.degree x = d ∨ K.degree x = d + 1) (a b v : V)
    (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hhigh : ∀ x, K.degree x = d + 1 ↔ x = a ∨ x = b) :
    (∃! x : ({v}ᶜ : Set V), (K.induce {v}ᶜ).degree x = d + 1) ↔
      (K.Adj v a ↔ ¬K.Adj v b) := by
  let aa : ({v}ᶜ : Set V) := ⟨a, hva.symm⟩
  let bb : ({v}ᶜ : Set V) := ⟨b, hvb.symm⟩
  have hne : aa ≠ bb := fun h => hab (congrArg Subtype.val h)
  have htop (x : ({v}ᶜ : Set V)) :
      (K.induce {v}ᶜ).degree x = d + 1 ↔
        (x = aa ∧ ¬K.Adj v a) ∨ (x = bb ∧ ¬K.Adj v b) := by
    rw [top_in_card K d hdeg v x, hhigh (x : V), K.adj_comm (x : V) v]
    constructor
    · rintro ⟨ha | hb, hn⟩
      · exact Or.inl ⟨Subtype.ext ha, ha ▸ hn⟩
      · exact Or.inr ⟨Subtype.ext hb, hb ▸ hn⟩
    · rintro (⟨rfl, hn⟩ | ⟨rfl, hn⟩)
      · exact ⟨Or.inl rfl, hn⟩
      · exact ⟨Or.inr rfl, hn⟩
  constructor
  · rintro ⟨x, hx, huniq⟩
    constructor
    · intro ha hb
      rcases (htop x).mp hx with ⟨_, h⟩ | ⟨_, h⟩
      · exact h ha
      · exact h hb
    · intro hb
      by_contra ha
      have h₁ := huniq aa ((htop aa).mpr (Or.inl ⟨rfl, ha⟩))
      have h₂ := huniq bb ((htop bb).mpr (Or.inr ⟨rfl, hb⟩))
      exact hne (h₁.trans h₂.symm)
  · intro hx
    by_cases ha : K.Adj v a
    · have hb := hx.mp ha
      refine ⟨bb, (htop bb).mpr (Or.inr ⟨rfl, hb⟩), fun x h => ?_⟩
      rcases (htop x).mp h with ⟨_, hna⟩ | ⟨heq, _⟩
      · exact (hna ha).elim
      · exact heq
    · have hb : K.Adj v b := by
        by_contra h
        exact ha (hx.mpr h)
      refine ⟨aa, (htop aa).mpr (Or.inl ⟨rfl, ha⟩), fun x h => ?_⟩
      rcases (htop x).mp h with ⟨heq, _⟩ | ⟨_, hnb⟩
      · exact heq
      · exact (hnb hb).elim

private theorem low_away_from_pair {V : Type} [Fintype V] (K : SimpleGraph V) (d : ℕ)
    (a b : V) (hdeg : ∀ v, K.degree v = d ∨ K.degree v = d + 1)
    (hhigh : ∀ v, K.degree v = d + 1 ↔ v = a ∨ v = b)
    {v : V} (ha : v ≠ a) (hb : v ≠ b) : K.degree v = d :=
  (hdeg v).resolve_right (fun h => ((hhigh v).mp h).elim ha hb)

private theorem high_card_pattern {V : Type} [Fintype V] (K : SimpleGraph V) (d : ℕ)
    (a : V) (b : ({a}ᶜ : Set V)) (hab : K.Adj b a)
    (hdeg : ∀ v, K.degree v = d ∨ K.degree v = d + 1)
    (hhigh : ∀ v, K.degree v = d + 1 ↔ v = a ∨ v = (b : V))
    (hxor : ∀ v, K.degree v = d → (K.Adj v a ↔ ¬K.Adj v b)) :
    (K.induce {a}ᶜ).degree b = d ∧
      ∀ x : ({a}ᶜ : Set V), (K.induce {a}ᶜ).Adj b x ↔
        x ≠ b ∧ (K.induce {a}ᶜ).degree x = d := by
  constructor
  · have h := induce_degree K a b
    rw [if_pos hab, (hhigh b).mpr (Or.inr rfl)] at h
    omega
  · intro x
    by_cases hxb : x = b
    · subst x
      simp
    have hne : (x : V) ≠ (b : V) := fun h => hxb (Subtype.ext h)
    have hlow := low_away_from_pair K d a (b : V) hdeg hhigh x.property hne
    have hadj : (K.induce {a}ᶜ).Adj b x ↔ ¬ K.Adj (x : V) a := by
      change K.Adj (b : V) (x : V) ↔ ¬ K.Adj (x : V) a
      rw [K.adj_comm (b : V) (x : V)]
      have h := hxor x hlow
      tauto
    rw [hadj]
    have h := induce_degree K a x
    by_cases he : K.Adj x a <;> simp [he, hlow, hxb] at h ⊢ <;> omega

private theorem swap_top_vertices {V : Type} [DecidableEq V] (K : SimpleGraph V)
    (P : V → Prop) (a b : V) (ha : P a) (hb : P b)
    (haAdj : ∀ x, K.Adj a x ↔ x ≠ a ∧ P x)
    (hbAdj : ∀ x, K.Adj b x ↔ x ≠ b ∧ P x) :
    ∃ e : K ≃g K, e a = b := by
  let s := Equiv.swap a b
  have sa : s a = b := Equiv.swap_apply_left a b
  have sb : s b = a := Equiv.swap_apply_right a b
  have hP (x : V) : P (s x) ↔ P x := by
    by_cases hxa : x = a
    · subst x
      rw [sa]
      exact iff_of_true hb ha
    by_cases hxb : x = b
    · subst x
      rw [sb]
      exact iff_of_true ha hb
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have left (x : V) : K.Adj (s a) (s x) ↔ K.Adj a x := by
    have heq : s x ≠ b ↔ x ≠ a := by
      rw [← sa]
      exact not_congr s.injective.eq_iff
    rw [sa, hbAdj, haAdj, heq, hP]
  have right (x : V) : K.Adj (s b) (s x) ↔ K.Adj b x := by
    have heq : s x ≠ a ↔ x ≠ b := by
      rw [← sb]
      exact not_congr s.injective.eq_iff
    rw [sb, haAdj, hbAdj, heq, hP]
  refine ⟨⟨s, ?_⟩, sa⟩
  intro x y
  change K.Adj (s x) (s y) ↔ K.Adj x y
  by_cases hxa : x = a
  · subst x
    exact left y
  by_cases hxb : x = b
  · subst x
    exact right y
  by_cases hya : y = a
  · subst y
    rw [K.adj_comm (s x) (s a), K.adj_comm x a]
    exact left x
  by_cases hyb : y = b
  · subst y
    rw [K.adj_comm (s x) (s b), K.adj_comm x b]
    exact right x
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]

private theorem reconstruct_two_high {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hdeck : Hypomorphic G H) (d : ℕ) (a b : V) (hab : a ≠ b) (hEdge : G.Adj b a)
    (hdeg : ∀ v, G.degree v = d ∨ G.degree v = d + 1)
    (hhigh : ∀ v, G.degree v = d + 1 ↔ v = a ∨ v = b)
    (hxor : ∀ v, G.degree v = d → (G.Adj v a ↔ ¬G.Adj v b)) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨σ, hc⟩ := hdeck
  have hdegH (z : W) : H.degree z = d ∨ H.degree z = d + 1 := by
    have he := deg_hyp hV G H σ hc (σ.symm z)
    rw [σ.apply_symm_apply] at he
    rw [he]
    exact hdeg _
  have hhighH (z : W) : H.degree z = d + 1 ↔ z = σ a ∨ z = σ b := by
    have he := deg_hyp hV G H σ hc (σ.symm z)
    rw [σ.apply_symm_apply] at he
    rw [he, hhigh (σ.symm z)]
    simp only [σ.symm_apply_eq]
  have hsab : σ a ≠ σ b := fun h => hab (σ.injective h)
  have hxorH (z : W) (hz : H.degree z = d) : H.Adj z (σ a) ↔ ¬ H.Adj z (σ b) := by
    let v := σ.symm z
    have hvz : σ v = z := σ.apply_symm_apply z
    have hv : G.degree v = d := by
      rw [← deg_hyp hV G H σ hc v, hvz]
      exact hz
    have hva : v ≠ a := by
      intro he
      have h := (hhigh v).mpr (Or.inl he)
      omega
    have hvb : v ≠ b := by
      intro he
      have h := (hhigh v).mpr (Or.inr he)
      omega
    obtain ⟨x, hx, huniq⟩ := (low_card_unique_iff G d hdeg a b v hab hva hvb hhigh).mpr (hxor v hv)
    obtain ⟨φ⟩ := hc v
    have huniqH : ∃! y : ({σ v}ᶜ : Set W), (H.induce {σ v}ᶜ).degree y = d + 1 := by
      refine ⟨φ x, (iso_degree φ x).trans hx, fun y hy => ?_⟩
      have hyx : (G.induce {v}ᶜ).degree (φ.symm y) = d + 1 :=
        (iso_degree φ.symm y).trans hy
      have h := congrArg (fun t => φ t) (huniq (φ.symm y) hyx)
      simpa only [RelIso.apply_symm_apply] using h
    have h := (low_card_unique_iff H d hdegH (σ a) (σ b) (σ v) hsab
      (fun he => hva (σ.injective he)) (fun he => hvb (σ.injective he)) hhighH).mp huniqH
    simpa only [hvz] using h
  let C := ({a}ᶜ : Set V)
  let D := ({σ a}ᶜ : Set W)
  let bg : C := ⟨b, hab.symm⟩
  let bh : D := ⟨σ b, hsab.symm⟩
  obtain ⟨φ⟩ := hc a
  have hEdgeH : H.Adj (σ b) (σ a) := by
    by_contra hno
    have hHtop := (top_in_card H d hdegH (σ a) bh).mpr
      ⟨(hhighH (σ b)).mpr (Or.inr rfl), hno⟩
    have hGtop := (iso_degree φ.symm bh).trans hHtop
    have h := (top_in_card G d hdeg a (φ.symm bh)).mp hGtop
    rcases (hhigh _).mp h.1 with he | he
    · exact (φ.symm bh).property he
    · exact h.2 (by simpa only [he] using hEdge)
  obtain ⟨hgb, hgp⟩ := high_card_pattern G d a bg hEdge hdeg hhigh hxor
  obtain ⟨hhb, hhp⟩ := high_card_pattern H d (σ a) bh hEdgeH hdegH hhighH hxorH
  have hφb : (H.induce {σ a}ᶜ).degree (φ bg) = d := (iso_degree φ bg).trans hgb
  have hφp (z : D) : (H.induce {σ a}ᶜ).Adj (φ bg) z ↔
      z ≠ φ bg ∧ (H.induce {σ a}ᶜ).degree z = d := by
    have hz : φ (φ.symm z) = z := RelIso.apply_symm_apply φ z
    rw [← hz, φ.map_rel_iff, hgp, iso_degree φ (φ.symm z)]
    simp only [ne_eq, φ.injective.eq_iff]
  obtain ⟨e, he⟩ := swap_top_vertices (H.induce {σ a}ᶜ)
    (fun z => (H.induce {σ a}ᶜ).degree z = d) (φ bg) bh hφb hhb hφp hhp
  let ψ := φ.trans e
  have hψb : ψ bg = bh := he
  have hreattach (x : C) : H.Adj (ψ x : W) (σ a) ↔ G.Adj (x : V) a := by
    by_cases hxb : x = bg
    · rw [hxb, hψb]
      exact iff_of_true hEdgeH hEdge
    have hHne : ψ x ≠ bh := fun h => hxb (ψ.injective (h.trans hψb.symm))
    have hxg := low_away_from_pair G d a b hdeg hhigh x.property
      (fun h => hxb (Subtype.ext h))
    have hxh := low_away_from_pair H d (σ a) (σ b) hdegH hhighH (ψ x).property
      (fun h => hHne (Subtype.ext h))
    have hg := induce_degree G a x
    have hh := induce_degree H (σ a) (ψ x)
    have hd := iso_degree ψ x
    by_cases hp : G.Adj (x : V) a <;> by_cases hq : H.Adj (ψ x : W) (σ a) <;>
      simp [hp, hq, hxg, hxh] at hg hh ⊢ <;> omega
  let cardEquiv : {x // x ≠ a} ≃ {x // x ≠ σ a} := ψ.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe a).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe (σ a)))
  have fa : f a = σ a := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fx (x : V) (hx : x ≠ a) : f x = (ψ ⟨x, hx⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hx]
    rfl
  refine ⟨⟨f, ?_⟩⟩
  intro x y
  by_cases hx : x = a <;> by_cases hy : y = a
  · rw [hx, hy, fa]
    exact iff_of_false H.irrefl G.irrefl
  · rw [hx, fa, fx y hy, H.adj_comm, G.adj_comm]
    exact hreattach ⟨y, hy⟩
  · rw [hy, fa, fx x hx]
    exact hreattach ⟨x, hx⟩
  · rw [fx x hx, fx y hy]
    exact ψ.map_rel_iff

-- Exactly two high-degree vertices, with a common low-degree neighbor.
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 →
      ∀ (d : ℕ) (a b : V), a ≠ b → G.Adj b a →
        (∀ v, G.degree v = d ∨ G.degree v = d + 1) →
        (∀ v, G.degree v = d + 1 ↔ v = a ∨ v = b) →
        (∃ z, G.degree z = d ∧ G.Adj z a ∧ G.Adj z b) → Nonempty (G ≃g H)

-- At least three high-degree vertices.
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 →
      ∀ d : ℕ, (∀ v, G.degree v = d ∨ G.degree v = d + 1) →
        (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          G.degree a = d + 1 ∧ G.degree b = d + 1 ∧ G.degree c = d + 1) → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H1 := by
  classical
  intro h₁ h₂ V W _ _ hV G H hnr hg hgc hdeck hmixed htwo
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨u, w, hueq, hu, hw⟩ := hmixed v
  let d := G.degree w
  let a := (u : V)
  have hDa : G.degree a = d + 1 := by
    have hU := induce_degree G v u
    have hW := induce_degree G v w
    rw [if_pos hu, hueq] at hU
    rw [if_neg hw, add_zero] at hW
    exact hU.symm.trans (congrArg (· + 1) hW)
  have hlevels (z : V) : G.degree z = d ∨ G.degree z = d + 1 := by
    by_contra! h
    have hsub : ({G.degree z, d, d + 1} : Finset ℕ) ⊆
        Finset.univ.image (fun x : V => G.degree x) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (w : V))
      · rw [← hDa]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hOuter : G.degree z ∉ ({d, d + 1} : Finset ℕ) := by simp [h.1, h.2]
    have hInner : d ∉ ({d + 1} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    have hcard := (Finset.card_le_card hsub).trans htwo
    rw [Finset.card_insert_of_notMem hOuter, Finset.card_insert_of_notMem hInner,
      Finset.card_singleton] at hcard
    omega
  have hneighbor (z : V) : ∃ x : V, x ≠ z ∧ G.Adj x z ∧ G.degree x = d + 1 := by
    obtain ⟨p, q, heq, hp, hnq⟩ := hmixed z
    have hpD := induce_degree G z p
    have hqD := induce_degree G z q
    rw [if_pos hp, heq] at hpD
    rw [if_neg hnq, add_zero] at hqD
    refine ⟨p, p.property, hp, ?_⟩
    rcases hlevels p with hpL | hpH <;> rcases hlevels q with hqL | hqH <;> omega
  obtain ⟨b, hba, hEdge, hb⟩ := hneighbor a
  by_cases hthree : ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.degree c = d + 1
  · obtain ⟨c, hca, hcb, hDc⟩ := hthree
    exact h₂ hV G H hnr hg hgc hdeck hmixed htwo d hlevels
      ⟨a, b, c, hba.symm, hca.symm, hcb.symm, hDa, hb, hDc⟩
  have hhigh (z : V) : G.degree z = d + 1 ↔ z = a ∨ z = b := by
    constructor
    · intro hz
      by_cases ha : z = a
      · exact Or.inl ha
      by_cases hb' : z = b
      · exact Or.inr hb'
      exact (hthree ⟨z, ha, hb', hz⟩).elim
    · rintro (rfl | rfl)
      · exact hDa
      · exact hb
  by_cases hcommon : ∃ z, G.degree z = d ∧ G.Adj z a ∧ G.Adj z b
  · exact h₁ hV G H hnr hg hgc hdeck hmixed htwo d a b hba.symm hEdge hlevels hhigh hcommon
  have hxor (z : V) (hz : G.degree z = d) : G.Adj z a ↔ ¬ G.Adj z b := by
    constructor
    · exact fun hza hzb => hcommon ⟨z, hz, hza, hzb⟩
    · intro hzb
      obtain ⟨x, _, hx, hDx⟩ := hneighbor z
      rcases (hhigh x).mp hDx with rfl | rfl
      · exact hx.symm
      · exact (hzb hx.symm).elim
  exact reconstruct_two_high hV G H hdeck d a b hba.symm hEdge hlevels hhigh hxor

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1
