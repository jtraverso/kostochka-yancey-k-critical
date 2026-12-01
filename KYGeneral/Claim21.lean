/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Twins

/-!
# Replacing a vertex by a twin copy; Claim 21

`replT G p u` is `G` in which the vertex `p` is replaced by a new vertex with the closed
neighbourhood of `u` (the graph `G - p + u'` of Claims 21 and 30; the copy `u'` lives on the
vertex `p`).
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-- `G - p + u'`, where `N[u'] = N[u]`; the vertex `p` plays the role of `u'`. -/
def replT (G : SimpleGraph V) (p u : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun s t =>
    (s ≠ p ∧ t ≠ p ∧ G.Adj s t) ∨ (s = p ∧ t ≠ p ∧ (t = u ∨ G.Adj u t))

section Repl

variable {G : SimpleGraph V} {p u : V}

lemma replT_adj_of_ne {s t : V} (hs : s ≠ p) (ht : t ≠ p) :
    (replT G p u).Adj s t ↔ G.Adj s t := by
  simp only [replT, SimpleGraph.fromRel_adj, hs, ht, false_and, or_false, ne_eq, not_false_eq_true,
    true_and]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨G.ne_of_adj h, Or.inl h⟩

lemma replT_adj_p {t : V} (ht : t ≠ p) : (replT G p u).Adj p t ↔ (t = u ∨ G.Adj u t) := by
  simp only [replT, SimpleGraph.fromRel_adj, ne_eq, not_true_eq_false, false_and, true_and,
    false_or, and_false, or_false, ht, not_false_eq_true]
  exact ⟨fun h => h.2, fun h => ⟨Ne.symm ht, h⟩⟩

lemma replT_filter_p [Fintype V] (hpu : G.Adj u p) :
    univ.filter ((replT G p u).Adj p) = (clN G u).erase p := by
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_erase, mem_clN]
  by_cases ht : t = p
  · subst ht; simp
  · rw [replT_adj_p ht]; tauto

lemma nb_replT_p [Fintype V] {k : ℕ} (hpu : G.Adj u p) (hu : nb G u univ = k - 1) :
    nb (replT G p u) p univ = k - 1 := by
  rw [nb_eq_card, replT_filter_p hpu, card_erase_of_mem (mem_clN.2 (Or.inr hpu)), card_clN, hu]
  simp

lemma dsum_replT [Fintype V] {k : ℕ} (hpu : G.Adj u p) (hu : nb G u univ = k - 1) :
    dsum (replT G p u) univ + 2 * nb G p univ = dsum G univ + 2 * (k - 1) := by
  have h1 := dsum_insert (replT G p u) (notMem_erase p univ)
  have h2 := dsum_insert G (notMem_erase p univ)
  rw [insert_erase (mem_univ p)] at h1 h2
  have h3 : dsum (replT G p u) (univ.erase p) = dsum G (univ.erase p) :=
    dsum_congr _ _ fun s hs t ht => replT_adj_of_ne (mem_erase.1 hs).1 (mem_erase.1 ht).1
  rw [nb_erase_self] at h1 h2
  rw [nb_replT_p hpu hu] at h1
  omega

end Repl

section Claims

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

/-- The potential argument common to Claims 21 and 30. -/
theorem MinCx.twin_replace (hG : MinCx k G) {p u : V} (hpu : G.Adj u p)
    (hu : nb G u univ = k - 1) (hmu : mu (replT G p u) < mu G)
    (hnc : ¬ ∃ φ : V → Fin (k - 1), PropCol (replT G p u) φ univ) :
    IsKc k G ((clN G u).erase p) := by
  have hk := hG.hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  set H := replT G p u with hH
  obtain ⟨S, hSpot, hScol, hSdeg⟩ := hG.small V H hmu (fun h => hnc ((colorable_iff H).1 h))
  have hpS : p ∈ S := by
    by_contra hp
    have hSu : S ≠ univ := fun he => hp (he ▸ mem_univ p)
    obtain ⟨φ, hφ⟩ := hG.propCol hSu
    apply hScol
    refine (colorable_induce_iff H hG.c_pos S).2 ⟨φ, fun s hs t ht hst => hφ s hs t ht ?_⟩
    exact (replT_adj_of_ne (fun h => hp (by rw [← h]; exact hs))
      (fun h => hp (by rw [← h]; exact ht))).1 hst
  have hnbu := nb_replT_p (k := k) hpu hu
  set S' := S.erase p
  have hnb1 : nb H p S' ≤ k - 1 := by
    rw [← hnbu, nb_erase_self]; exact nb_mono H p (subset_univ S)
  have hnb2 : k - 1 ≤ nb H p S' := by rw [nb_erase_self]; exact hSdeg p hpS
  have hcS' : 2 ≤ #S' := by
    have := nb_le_card H p S'
    omega
  have hS'u : S' ≠ univ := by
    intro he
    have : p ∈ S' := by rw [he]; exact mem_univ p
    exact notMem_erase p S this
  have hpc : pot k G S' = pot k H S' :=
    pot_congr G S' fun s hs t ht => (replT_adj_of_ne (mem_erase.1 hs).1 (mem_erase.1 ht).1).symm
  have hpe := pot_erase H (k := k) hpS
  have hnbeq : nb H p S' = k - 1 := le_antisymm hnb1 hnb2
  have hle : pot k G S' ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
    rw [hpc]
    have : ((nb H p S' : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [hnbeq]; push_cast [show 1 ≤ k by omega]; ring
    rw [this] at hpe
    unfold thr cA at *
    nlinarith
  obtain ⟨hc1, hc2⟩ := hG.claim17 hS'u hcS' hle
  -- the neighbourhood of `p` in `H` is `S'`
  have hN : (clN G u).erase p = S' := by
    have hsub : S'.filter (H.Adj p) ⊆ (clN G u).erase p := by
      rw [← replT_filter_p hpu]; exact filter_subset_filter _ (subset_univ _)
    have hc : #((clN G u).erase p) = k - 1 := by
      rw [← replT_filter_p hpu, ← nb_eq_card]; exact hnbu
    have heq := eq_of_subset_of_card_le hsub (by rw [hc, ← nb_eq_card, hnbeq])
    have hsub2 : (clN G u).erase p ⊆ S' := heq ▸ filter_subset _ _
    exact eq_of_subset_of_card_le hsub2 (by rw [hc, hc1])
  rw [hN]
  exact ⟨hc1, hc2⟩

/-- In `replT G y x`, twins of `G` avoiding `y` stay twins. -/
lemma isTwin_replT {x y s t : V} (hs : s ≠ y) (ht : t ≠ y) (h : IsTwin G s t) :
    IsTwin (replT G y x) s t := by
  refine ⟨h.1, fun w => ?_⟩
  by_cases hw : w = y
  · subst hw
    rw [(replT G w x).adj_comm s w, (replT G w x).adj_comm t w, replT_adj_p hs, replT_adj_p ht]
    have := h.2 x
    simp only [Ne.symm hs, Ne.symm ht, or_false]
    rw [G.adj_comm x s, G.adj_comm x t]
    constructor
    · rintro (h1 | h1)
      · rcases this.1 (Or.inr h1.symm) with h2 | h2
        · exact Or.inr h2
        · exact Or.inl h2.symm
      · rcases this.1 (Or.inl h1) with h2 | h2
        · exact Or.inr h2
        · exact Or.inl h2.symm
    · rintro (h1 | h1)
      · rcases this.2 (Or.inr h1.symm) with h2 | h2
        · exact Or.inr h2
        · exact Or.inl h2.symm
      · rcases this.2 (Or.inl h1) with h2 | h2
        · exact Or.inr h2
        · exact Or.inl h2.symm
  · rw [replT_adj_of_ne hs hw, replT_adj_of_ne ht hw]
    exact h.2 w

lemma isTwin_replT_new {x y t : V} (hns : ¬ SameN G x y) (ht : SameN G x t) :
    IsTwin (replT G y x) y t := by
  have hty : t ≠ y := by rintro rfl; exact hns ht
  refine ⟨Ne.symm hty, fun w => ?_⟩
  by_cases hw : w = y
  · subst hw
    simp only [or_true, true_iff]
    left
    rw [(replT G w x).adj_comm, replT_adj_p hty]
    by_cases htx : t = x
    · exact Or.inl htx
    · exact Or.inr (ht.adj (Ne.symm htx))
  · rw [replT_adj_p hw, replT_adj_of_ne hty hw]
    simp only [hw, or_false]
    have := ht w
    constructor
    · rintro (h1 | h1)
      · exact this.1 (Or.inr h1)
      · exact this.1 (Or.inl h1)
    · intro h1
      rcases this.2 h1 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2

/-- The twin count increases in Claim 21. -/
lemma twins_replT_gt {x y : V} (hns : ¬ SameN G x y) (hc : #(clu G y) ≤ #(clu G x)) :
    twins G < twins (replT G y x) := by
  set H := replT G y x
  set AG := univ.filter fun q : V × V => IsTwin G q.1 q.2
  set AH := univ.filter fun q : V × V => IsTwin H q.1 q.2
  set Q1 := AG.filter fun q => q.1 ≠ y ∧ q.2 ≠ y
  set Q2 := AG.filter fun q => ¬ (q.1 ≠ y ∧ q.2 ≠ y)
  have h12 : #Q1 + #Q2 = #AG := card_filter_add_card_filter_not _
  have hyx : y ∉ clu G x := fun h => hns (mem_clu.1 h)
  have hQ2 : Q2 ⊆ ((clu G y).erase y).image (fun t => (y, t)) ∪
      ((clu G y).erase y).image (fun t => (t, y)) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    have htw : IsTwin G q.1 q.2 := (mem_filter.1 hq1).2
    rw [not_and_or, not_not, not_not] at hq2
    rcases hq2 with h | h
    · refine mem_union_left _ (mem_image.2 ⟨q.2, mem_erase.2 ⟨?_, mem_clu.2 ?_⟩, ?_⟩)
      · intro h'; exact htw.1 (h.trans h'.symm)
      · rw [← h]; exact htw.2
      · rw [← h]
    · refine mem_union_right _ (mem_image.2 ⟨q.1, mem_erase.2 ⟨?_, mem_clu.2 ?_⟩, ?_⟩)
      · intro h'; exact htw.1 (h'.trans h.symm)
      · rw [← h]; exact SameN.symm htw.2
      · rw [← h]
  have hc2 : #Q2 ≤ 2 * (#(clu G y) - 1) := by
    have := card_le_card hQ2
    have h1 := card_union_le (((clu G y).erase y).image (fun t => (y, t)))
      (((clu G y).erase y).image (fun t => (t, y)))
    have h2 : #(((clu G y).erase y).image (fun t => (y, t))) ≤ #(clu G y) - 1 :=
      card_image_le.trans (card_erase_of_mem (self_mem_clu y)).le
    have h3 : #(((clu G y).erase y).image (fun t => (t, y))) ≤ #(clu G y) - 1 :=
      card_image_le.trans (card_erase_of_mem (self_mem_clu y)).le
    omega
  set Q3 := (clu G x).image (fun t => (y, t)) ∪ (clu G x).image (fun t => (t, y))
  have hQ3 : #Q3 = 2 * #(clu G x) := by
    rw [card_union_of_disjoint, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    · ring
    · rw [disjoint_left]
      intro q h1 h2
      obtain ⟨t, ht, rfl⟩ := mem_image.1 h1
      obtain ⟨t', ht', he⟩ := mem_image.1 h2
      have : t = y := ((Prod.mk.inj he).2).symm
      exact hyx (this ▸ ht)
  have hdisj : Disjoint Q1 Q3 := by
    rw [disjoint_left]
    intro q h1 h3
    have := (mem_filter.1 h1).2
    rcases mem_union.1 h3 with h | h <;> obtain ⟨t, -, rfl⟩ := mem_image.1 h
    · exact this.1 rfl
    · exact this.2 rfl
  have hsub : Q1 ∪ Q3 ⊆ AH := by
    intro q hq
    simp only [AH, mem_filter, mem_univ, true_and]
    rcases mem_union.1 hq with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      exact isTwin_replT h2.1 h2.2 (mem_filter.1 h1).2
    · rcases mem_union.1 h with h | h <;> obtain ⟨t, ht, rfl⟩ := mem_image.1 h
      · exact isTwin_replT_new hns (mem_clu.1 ht)
      · have := isTwin_replT_new hns (mem_clu.1 ht)
        exact ⟨this.1.symm, SameN.symm this.2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hQ3] at this
  have hpos := card_pos.2 ⟨y, self_mem_clu (G := G) y⟩
  change #AG < #AH
  omega

/-- **Claim 21.** If `x, y` are adjacent, of degree `k-1`, not twins, and the cluster of `x` is
at least as large as that of `y`, then `N[x] - y` is a `(k-1)`-clique. -/
theorem MinCx.claim21 (hG : MinCx k G) {x y : V} (hxy : G.Adj x y) (hx : nb G x univ = k - 1)
    (hy : nb G y univ = k - 1) (hns : ¬ SameN G x y) (hc : #(clu G y) ≤ #(clu G x)) :
    IsKc k G ((clN G x).erase y) := by
  have hk := hG.hk
  apply hG.twin_replace hxy hx
  · apply mu_lt_of_twins_lt
    · have := dsum_replT (k := k) hxy hx
      rw [hy] at this; omega
    · exact twins_replT_gt hns hc
  · rintro ⟨φ', hφ'⟩
    set H := replT G y x
    set T' := (univ.filter (G.Adj y)).erase x
    have hT' : #T' = k - 2 := by
      rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hxy.symm⟩), ← nb_eq_card, hy]; omega
    obtain ⟨cy, hcy⟩ := exists_free_color φ' T' (by omega)
    set cx := if φ' x ≠ cy then φ' x else φ' y
    have hyx' : x ≠ y := G.ne_of_adj hxy
    have hHyx : H.Adj y x := (replT_adj_p hyx').2 (Or.inl rfl)
    have hcxy : cx ≠ cy := by
      simp only [cx]
      split_ifs with h
      · exact h
      · push Not at h; rw [← h]; exact (hφ' y (mem_univ _) x (mem_univ _) hHyx)
    have key : ∀ w, w ≠ x → w ≠ y → G.Adj x w → cx ≠ φ' w := by
      intro w hwx hwy hxw
      have h1 : φ' x ≠ φ' w := hφ' x (mem_univ _) w (mem_univ _) ((replT_adj_of_ne hyx' hwy).2 hxw)
      have h2 : φ' y ≠ φ' w := hφ' y (mem_univ _) w (mem_univ _) ((replT_adj_p hwy).2 (Or.inr hxw))
      simp only [cx]; split_ifs <;> assumption
    have key2 : ∀ w, w ≠ x → w ≠ y → G.Adj y w → φ' w ≠ cy := by
      intro w hwx _ hyw
      exact hcy w (mem_erase.2 ⟨hwx, mem_filter.2 ⟨mem_univ _, hyw⟩⟩)
    set f : V → Fin (k - 1) := fun v => if v = y then cy else if v = x then cx else φ' v with hf
    have fy : f y = cy := by simp [hf]
    have fx : f x = cx := by simp [hf, hyx']
    have fo : ∀ w, w ≠ x → w ≠ y → f w = φ' w := by
      intro w h1 h2; simp [hf, h1, h2]
    apply hG.not_propCol f
    intro s _ t _ hst
    by_cases hsy : s = y
    · rw [hsy, fy]
      rw [hsy] at hst
      by_cases htx : t = x
      · rw [htx, fx]; exact hcxy.symm
      · have hty : t ≠ y := fun h => G.irrefl (h ▸ hst)
        rw [fo t htx hty]; exact (key2 t htx hty hst).symm
    by_cases hsx : s = x
    · rw [hsx, fx]
      rw [hsx] at hst
      by_cases hty : t = y
      · rw [hty, fy]; exact hcxy
      · have htx : t ≠ x := fun h => G.irrefl (h ▸ hst)
        rw [fo t htx hty]; exact key t htx hty hst
    rw [fo s hsx hsy]
    by_cases hty : t = y
    · rw [hty, fy]; rw [hty] at hst; exact key2 s hsx hsy hst.symm
    by_cases htx : t = x
    · rw [htx, fx]; rw [htx] at hst; exact (key s hsx hsy hst.symm).symm
    rw [fo t htx hty]
    exact hφ' s (mem_univ _) t (mem_univ _) ((replT_adj_of_ne hsy hty).2 hst)

/-- **Claim 21**, second part: the vertex with the smaller cluster has no twin. -/
theorem MinCx.claim21_card (hG : MinCx k G) {x y : V} (hxy : G.Adj x y)
    (hx : nb G x univ = k - 1) (hy : nb G y univ = k - 1) (hns : ¬ SameN G x y)
    (hc : #(clu G y) ≤ #(clu G x)) : #(clu G y) = 1 := by
  have hk := hG.hk
  have hX := hG.claim21 hxy hx hy hns hc
  by_contra hne
  have hpos := card_pos.2 ⟨y, self_mem_clu (G := G) y⟩
  obtain ⟨y', hy', hy'y⟩ : ∃ y' ∈ clu G y, y' ≠ y := by
    by_contra hcon
    push Not at hcon
    apply hne
    exact card_eq_one.2 ⟨y, eq_singleton_iff_unique_mem.2 ⟨self_mem_clu y, hcon⟩⟩
  have hs := mem_clu.1 hy'
  have hy'x : y' ≠ x := by rintro rfl; exact hns hs.symm
  have hxy' : G.Adj x y' := by
    have := (hs.adj_iff (G.ne_of_adj hxy) hy'x.symm).1 hxy.symm
    exact this.symm
  have hy'X : y' ∈ (clN G x).erase y := mem_erase.2 ⟨hy'y, mem_clN.2 (Or.inr hxy')⟩
  have hxX : x ∈ (clN G x).erase y := mem_erase.2 ⟨G.ne_of_adj hxy, mem_clN.2 (Or.inl rfl)⟩
  have hdeg' : nb G y' univ = k - 1 := by rw [← hs.nb_eq, hy]
  have := hG.claim18 hy'x.symm hx hdeg' hX hxX hy'X
  exact hns (this.trans hs.symm)

end Claims

end KYGeneral
