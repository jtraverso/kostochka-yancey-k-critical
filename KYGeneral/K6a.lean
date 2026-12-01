/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.K5

/-!
# Claims 30, 31 and 32 (the case `k ≥ 6`)

* `MinCx.claim30`: neighbours of a cluster `T` with `|T| = t ≥ 2` (outside `T`, and in the
  `(k-1)`-clique of `N[T]` if there is one) have degree at least `k - 1 + t`. The case of a
  neighbour of degree `k - 1`, not treated explicitly in the paper, follows from Claims 18 and 21.
* `MinCx.claim31`: if `v` is the only vertex of degree `k-1` in a `(k-1)`-clique `X` and
  `k ≥ 6`, then at least `(k-1)/2` vertices of `X` have degree at least `k+1`.
* `MinCx.claim32`: for `k = 6`, a cluster contained in a `5`-clique has one vertex.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type} [Fintype V] {k : ℕ} {G : SimpleGraph V}

lemma clu_subset_clique (hG : MinCx k G) {v : V} (hv : nb G v univ = k - 1) {X : Finset V}
    (hX : IsKc k G X) (hvX : v ∈ X) : clu G v ⊆ X := by
  have hk := hG.hk
  obtain ⟨u, huX, hu⟩ := nbhd_of_clique hX hvX hv (by omega)
  have hvu : G.Adj v u := (hu u).2 (Or.inr rfl)
  intro t ht
  have hs := mem_clu.1 ht
  by_cases htv : t = v
  · rw [htv]; exact hvX
  have hvt : G.Adj v t := hs.adj (Ne.symm htv)
  rcases (hu t).1 hvt with ⟨htX, -⟩ | rfl
  · exact htX
  · exfalso
    have hcl : G.IsClique ((insert t X : Finset V) : Set V) := by
      rw [coe_insert]
      refine hX.2.insert fun w hw htw => ?_
      by_cases hwv : w = v
      · rw [hwv]; exact hvu.symm
      · exact (hs.adj_iff hwv (Ne.symm htw)).1 (hX.2 hvX hw (Ne.symm hwv))
    have hp := pot_of_isClique G (k := k) hcl
    rw [card_insert_of_notMem huX, hX.1] at hp
    have := hG.pot_gt_thr (insert_nonempty t X)
    push_cast [show 1 ≤ k by omega] at hp
    unfold thr cA at *
    nlinarith

/-- A recolouring of one vertex. -/
lemma PropCol.recolor (G : SimpleGraph V) {c : ℕ} {φ : V → Fin c} {S : Finset V}
    (h : PropCol G φ S) {w : V} (hw : w ∈ S) (col : Fin c)
    (hcol : ∀ y ∈ S, G.Adj w y → φ y ≠ col) : PropCol G (Function.update φ w col) S := by
  have := (h.mono G (erase_subset w S)).insert G w col
    (fun y hy hwy => hcol y (mem_of_mem_erase hy) hwy)
  rwa [insert_erase hw] at this

/-- **Claim 30.** -/
theorem MinCx.claim30 (hG : MinCx k G) {v : V} (hv : nb G v univ = k - 1)
    (ht : 2 ≤ #(clu G v)) {w : V} (hw : w ∈ clN G v) (hwT : w ∉ clu G v)
    (hX : ∀ X, IsKc k G X → X ⊆ clN G v → w ∈ X) : k - 1 + #(clu G v) ≤ nb G w univ := by
  have hk := hG.hk
  set T := clu G v with hT
  have hwv : w ≠ v := fun h => hwT (h ▸ self_mem_clu v)
  have hvw : G.Adj v w := by
    rcases mem_clN.1 hw with h | h
    · exact absurd h hwv
    · exact h
  have hns : ¬ SameN G v w := fun h => hwT (mem_clu.2 h)
  -- `w` has degree at least `k`
  have hwk : k ≤ nb G w univ := by
    by_contra hlt
    have hw1 : nb G w univ = k - 1 := by have := hG.nb_ge w; omega
    rcases Nat.le_total #(clu G w) #T with hc | hc
    · have hK := hG.claim21 hvw hv hw1 hns hc
      have := hX _ hK (erase_subset _ _)
      exact notMem_erase w _ this
    · have := hG.claim21_card hvw.symm hw1 hv (fun h => hns h.symm) hc
      rw [← hT] at this
      omega
  by_contra hlt
  push Not at hlt
  -- `w` is adjacent to all of `T`
  have hTw : ∀ t ∈ T, G.Adj t w := by
    intro t htT
    have hs := mem_clu.1 htT
    have htw : t ≠ w := fun h => hwT (h ▸ htT)
    by_cases htv : t = v
    · rw [htv]; exact hvw
    · exact (hs.adj_iff hwv (Ne.symm htw)).1 hvw
  -- the clone construction
  set H := replT G w v with hH
  have hmu : mu H < mu G := by
    apply mu_lt_of_dsum_lt
    have := dsum_replT (k := k) hvw hv
    rw [← hH] at this
    omega
  have hnc : ¬ ∃ φ : V → Fin (k - 1), PropCol H φ univ := by
    rintro ⟨φ', hφ'⟩
    set Nw := (univ.filter (G.Adj w)) \ T
    have hNw : #Nw ≤ k - 2 := by
      have hsub : T ⊆ univ.filter (G.Adj w) := fun t htT =>
        mem_filter.2 ⟨mem_univ _, (hTw t htT).symm⟩
      rw [card_sdiff_of_subset hsub, ← nb_eq_card]
      omega
    obtain ⟨cw, hcw⟩ := exists_free_color φ' Nw (by omega)
    have hTT : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → H.Adj t t' := by
      intro t htT t' ht'T htt'
      have htw : t ≠ w := fun h => hwT (h ▸ htT)
      have ht'w : t' ≠ w := fun h => hwT (h ▸ ht'T)
      rw [replT_adj_of_ne htw ht'w]
      exact ((mem_clu.1 htT).symm.trans (mem_clu.1 ht'T)).adj htt'
    have hwT' : ∀ t ∈ T, H.Adj w t := by
      intro t htT
      have htw : t ≠ w := fun h => hwT (h ▸ htT)
      rw [replT_adj_p htw]
      by_cases htv : t = v
      · exact Or.inl htv
      · exact Or.inr ((mem_clu.1 htT).adj (Ne.symm htv))
    set σ : V → Fin (k - 1) := fun t => if φ' t = cw then φ' w else φ' t
    have hσne : ∀ t ∈ T, σ t ≠ cw := by
      intro t htT
      simp only [σ]
      split_ifs with h
      · intro h'; exact hφ' w (mem_univ _) t (mem_univ _) (hwT' t htT) (h'.trans h.symm)
      · exact h
    have hσinj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → σ t ≠ σ t' := by
      intro t htT t' ht'T htt'
      have h1 := hφ' t (mem_univ _) t' (mem_univ _) (hTT t htT t' ht'T htt')
      have h2 := hφ' w (mem_univ _) t (mem_univ _) (hwT' t htT)
      have h3 := hφ' w (mem_univ _) t' (mem_univ _) (hwT' t' ht'T)
      simp only [σ]
      split_ifs with e1 e2 e2
      · exact absurd (e1.trans e2.symm) h1
      · exact fun h => h3 h
      · exact fun h => h2 h.symm
      · exact h1
    have key : ∀ x y, x ≠ w → x ∉ T → y ∈ T → G.Adj x y → φ' x ≠ σ y := by
      intro x y hxw hxT hyT hxy
      have hxv : G.Adj v x := by
        have hs := mem_clu.1 hyT
        by_cases hyv : y = v
        · rw [← hyv]; exact hxy.symm
        · have hxv' : x ≠ v := fun h => hxT (h ▸ self_mem_clu v)
          exact (hs.adj_iff hxv' (fun h => hxT (by rw [h]; exact hyT))).2 hxy.symm
      have hyw : y ≠ w := fun h => hwT (h ▸ hyT)
      have h1 : φ' x ≠ φ' y := hφ' x (mem_univ _) y (mem_univ _) ((replT_adj_of_ne hxw hyw).2 hxy)
      have hxv' : x ≠ v := fun h => hxT (h ▸ self_mem_clu v)
      have h2 : φ' w ≠ φ' x := hφ' w (mem_univ _) x (mem_univ _) ((replT_adj_p hxw).2 (Or.inr hxv))
      simp only [σ]
      split_ifs
      · exact Ne.symm h2
      · exact h1
    have keyw : ∀ y, y ≠ w → y ∉ T → G.Adj w y → φ' y ≠ cw := by
      intro y hyw hyT hwy
      exact hcw y (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hwy⟩, hyT⟩)
    set f : V → Fin (k - 1) := fun x => if x = w then cw else if x ∈ T then σ x else φ' x with hf
    have fw : f w = cw := by simp [hf]
    have fT : ∀ x, x ∈ T → f x = σ x := by
      intro x hx; have : x ≠ w := fun h => hwT (h ▸ hx); simp [hf, this, hx]
    have fo : ∀ x, x ≠ w → x ∉ T → f x = φ' x := by
      intro x h1 h2; simp [hf, h1, h2]
    apply hG.not_propCol f
    intro x _ y _ hxy
    by_cases hx1 : x = w
    · rw [hx1, fw]; rw [hx1] at hxy
      have hy1 : y ≠ w := fun h => G.irrefl (h ▸ hxy)
      by_cases hyT : y ∈ T
      · rw [fT y hyT]; exact (hσne y hyT).symm
      · rw [fo y hy1 hyT]; exact (keyw y hy1 hyT hxy).symm
    by_cases hy1 : y = w
    · rw [hy1, fw]; rw [hy1] at hxy
      by_cases hxT : x ∈ T
      · rw [fT x hxT]; exact hσne x hxT
      · rw [fo x hx1 hxT]; exact keyw x hx1 hxT hxy.symm
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    · rw [fT x hxT, fT y hyT]; exact hσinj x hxT y hyT (G.ne_of_adj hxy)
    · rw [fT x hxT, fo y hy1 hyT]; exact (key y x hy1 hyT hxT hxy.symm).symm
    · rw [fo x hx1 hxT, fT y hyT]; exact key x y hx1 hxT hyT hxy
    · rw [fo x hx1 hxT, fo y hy1 hyT]
      exact hφ' x (mem_univ _) y (mem_univ _) ((replT_adj_of_ne hx1 hy1).2 hxy)
  have hK := hG.twin_replace hvw hv hmu hnc
  exact notMem_erase w _ (hX _ hK (erase_subset _ _))

/-- **Claim 31.** -/
theorem MinCx.claim31 (hG : MinCx k G) (hk6 : 6 ≤ k) {X : Finset V} (hX : IsKc k G X) {v : V}
    (hvX : v ∈ X) (hv : nb G v univ = k - 1) (huniq : ∀ y ∈ X, y ≠ v → k ≤ nb G y univ) :
    k - 1 ≤ 2 * #(X.filter fun y => k + 1 ≤ nb G y univ) := by
  have hk := hG.hk
  have hk' : (6 : ℤ) ≤ k := by exact_mod_cast hk6
  by_contra hcon
  push Not at hcon
  set Y := X.filter fun y => k + 1 ≤ nb G y univ
  obtain ⟨X0, hX0d⟩ : ∃ X0 : Finset V, X0 = (X.erase v).filter fun y => nb G y univ = k :=
    ⟨_, rfl⟩
  have hmemX0 : ∀ y, y ∈ X0 ↔ y ∈ X.erase v ∧ nb G y univ = k := by
    intro y; rw [hX0d, mem_filter]
  have hXe : #(X.erase v) = k - 2 := by rw [card_erase_of_mem hvX, hX.1]; omega
  have hX0 : k - 2 ≤ 2 * #X0 := by
    rw [hX0d]
    have hsplit := card_filter_add_card_filter_not (s := X.erase v)
      (fun y => nb G y univ = k)
    have hsub : (X.erase v).filter (fun y => ¬ nb G y univ = k) ⊆ Y := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      have := huniq y (mem_of_mem_erase hy1) (mem_erase.1 hy1).1
      exact mem_filter.2 ⟨mem_of_mem_erase hy1, by omega⟩
    have := card_le_card hsub
    omega
  obtain ⟨u, huX, hu⟩ := nbhd_of_clique hX hvX hv (by omega)
  have hvu : G.Adj v u := (hu u).2 (Or.inr rfl)
  -- `u` has at most `(k-1)/2` neighbours in `X`
  have hnbu : 2 * nb G u X ≤ k - 1 := by
    by_contra hc
    push Not at hc
    have hpot := pot_insert G (k := k) huX
    rw [pot_of_isClique G hX.2, hX.1] at hpot
    have hne : insert u X ≠ univ := by
      intro he
      have := hG.card_ge
      rw [← card_univ, ← he, card_insert_of_notMem huX, hX.1] at this; omega
    have h2 : 2 ≤ #(insert u X) := by rw [card_insert_of_notMem huX, hX.1]; omega
    have := hG.pot_ge_two hne h2
    have hc' : (k : ℤ) ≤ 2 * (nb G u X : ℤ) := by exact_mod_cast (by omega : k ≤ 2 * nb G u X)
    push_cast [show 1 ≤ k by omega] at hpot
    unfold cA at hpot
    nlinarith
  -- a vertex `w ∈ X` of degree `k` not adjacent to `u`
  obtain ⟨w, hwX0, huw⟩ : ∃ w ∈ X0, ¬ G.Adj u w := by
    by_contra hcon2
    push Not at hcon2
    have hsub : insert v X0 ⊆ X.filter (G.Adj u) := by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨hvX, hvu.symm⟩
      · exact mem_filter.2 ⟨mem_of_mem_erase ((hmemX0 y).1 hy).1, hcon2 y hy⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_erase.1 ((hmemX0 v).1 h).1).1 rfl), ← nb_eq_card]
      at this
    omega
  obtain ⟨hwXe, hwk⟩ := (hmemX0 w).1 hwX0
  have hwX : w ∈ X := mem_of_mem_erase hwXe
  have hwv : w ≠ v := (mem_erase.1 hwXe).1
  -- the two outside neighbours of `w`
  set Q := (univ.filter (G.Adj w)) \ X
  have hQ : #Q = 2 := by
    have hsub : X.erase w ⊆ univ.filter (G.Adj w) := fun y hy =>
      mem_filter.2 ⟨mem_univ _, hX.2 hwX (mem_of_mem_erase hy) (mem_erase.1 hy).1.symm⟩
    have : Q = (univ.filter (G.Adj w)) \ X.erase w := by
      ext y; simp only [Q, mem_sdiff, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨(G.ne_of_adj h1).symm, h⟩⟩
    rw [this, card_sdiff_of_subset hsub, ← nb_eq_card, hwk, card_erase_of_mem hwX, hX.1]
    omega
  obtain ⟨a, b, hab, hQab⟩ := card_eq_two.1 hQ
  have haQ : a ∈ Q := by rw [hQab]; simp
  have hbQ : b ∈ Q := by rw [hQab]; simp
  have hwa : G.Adj w a := (mem_filter.1 (mem_sdiff.1 haQ).1).2
  have hwb : G.Adj w b := (mem_filter.1 (mem_sdiff.1 hbQ).1).2
  have haX : a ∉ X := (mem_sdiff.1 haQ).2
  have hbX : b ∉ X := (mem_sdiff.1 hbQ).2
  have hNw : ∀ y, G.Adj w y → (y ∈ X ∧ y ≠ w) ∨ y = a ∨ y = b := by
    intro y hy
    by_cases hyX : y ∈ X
    · exact Or.inl ⟨hyX, (G.ne_of_adj hy).symm⟩
    · have : y ∈ Q := mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hy⟩, hyX⟩
      rw [hQab] at this
      simp only [mem_insert, mem_singleton] at this
      exact Or.inr this
  have hua : u ≠ a := fun h => huw (h ▸ hwa.symm)
  have hub : u ≠ b := fun h => huw (h ▸ hwb.symm)
  have hav : a ≠ v := fun h => haX (h ▸ hvX)
  have hbv : b ≠ v := fun h => hbX (h ▸ hvX)
  have huv : u ≠ v := (G.ne_of_adj hvu).symm
  set R := univ.erase v
  set H := addPairs G R [(u, a), (u, b)] with hH
  have hmu : mu H < mu G := by
    apply mu_lt_of_dsum_lt
    have h1 := dsum_addPairs_le (G := G) R univ [(u, a), (u, b)]
    rw [univ_inter] at h1
    have h2 : dsum G univ = dsum G R + 2 * (k - 1) := by
      have := dsum_insert G (notMem_erase v univ)
      rw [insert_erase (mem_univ v), nb_erase_self, hv] at this
      exact this
    rw [← hH] at h1
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hnc : ¬ H.Colorable (k - 1) := by
    intro hcol
    obtain ⟨φ, hφ⟩ := (colorable_iff H).1 hcol
    have hφR : PropCol G φ R := fun x hx y hy hxy => hφ x (mem_univ _) y (mem_univ _) (by
      simp only [hH, addPairs, SimpleGraph.fromRel_adj]
      exact ⟨G.ne_of_adj hxy, Or.inl ⟨hx, hy, Or.inl hxy⟩⟩)
    have hφua : φ u ≠ φ a := hφ u (mem_univ _) a (mem_univ _) (by
      simp only [hH, addPairs, SimpleGraph.fromRel_adj]
      exact ⟨hua, Or.inl ⟨mem_erase.2 ⟨huv, mem_univ _⟩, mem_erase.2 ⟨hav, mem_univ _⟩,
        Or.inr (by simp)⟩⟩)
    have hφub : φ u ≠ φ b := hφ u (mem_univ _) b (mem_univ _) (by
      simp only [hH, addPairs, SimpleGraph.fromRel_adj]
      exact ⟨hub, Or.inl ⟨mem_erase.2 ⟨huv, mem_univ _⟩, mem_erase.2 ⟨hbv, mem_univ _⟩,
        Or.inr (by simp)⟩⟩)
    -- a colouring of `G - v` in which the colour of `u` appears on `X - v`
    obtain ⟨φ2, hφ2, z, hzX, hz⟩ : ∃ φ2 : V → Fin (k - 1), PropCol G φ2 R ∧
        ∃ z ∈ X.erase v, φ2 z = φ2 u := by
      by_cases hin : ∃ z ∈ (X.erase w).erase v, φ z = φ u
      · obtain ⟨z, hz, hzu⟩ := hin
        exact ⟨φ, hφR, z, mem_erase.2 ⟨(mem_erase.1 hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩,
          hzu⟩
      · push Not at hin
        refine ⟨Function.update φ w (φ u), hφR.recolor G (mem_erase.2 ⟨hwv, mem_univ _⟩) (φ u)
          (fun y hy hwy => ?_), w, hwXe, ?_⟩
        · rcases hNw y hwy with ⟨hyX, hyw⟩ | rfl | rfl
          · exact hin y (mem_erase.2 ⟨(mem_erase.1 hy).1, mem_erase.2 ⟨hyw, hyX⟩⟩)
          · exact Ne.symm hφua
          · exact Ne.symm hφub
        · rw [Function.update_self, Function.update_of_ne (fun h : u = w => huX (h ▸ hwX))]
    obtain ⟨cv, hcv⟩ := exists_free_color φ2 (X.erase v) (by omega)
    have := hφ2.insert G v cv (fun y hy hvy => by
      rcases (hu y).1 hvy with ⟨hyX, hyv⟩ | rfl
      · exact hcv y (mem_erase.2 ⟨hyv, hyX⟩)
      · rw [← hz]; exact hcv z hzX)
    rw [insert_erase (mem_univ v)] at this
    exact hG.not_propCol _ this
  obtain ⟨S, hSpot, hScol, hSdeg⟩ := hG.small V H hmu hnc
  have hvS : v ∉ S := by
    intro hvS
    have := hSdeg v hvS
    have h0 : nb H v S = 0 := by
      unfold nb
      refine sum_eq_zero fun y _ => if_neg ?_
      simp [hH, addPairs, R]
    omega
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exfalso; apply hScol; rw [h]
      exact (colorable_induce_iff H (by omega) ∅).2 ⟨fun _ => ⟨0, by omega⟩,
        fun x hx => absurd hx (notMem_empty x)⟩
    · exact h
  obtain ⟨s, hs⟩ := hSne
  have h2 : 2 ≤ #S := by
    have := hSdeg s hs
    have := nb_le_card_sub_one H s hs
    omega
  have hSu : S ≠ univ := fun he => hvS (he ▸ mem_univ v)
  have hd := dsum_addPairs_le (G := G) R S [(u, a), (u, b)]
  have hSR : S ∩ R = S := inter_eq_left.2 fun x hx => mem_erase.2 ⟨fun h => hvS (h ▸ hx), mem_univ _⟩
  rw [hSR] at hd
  have hge := hG.pot_ge_two hSu h2
  have hd' : ((dsum H S : ℕ) : ℤ) ≤ dsum G S + 4 := by
    have : ((dsum H S : ℕ) : ℤ) ≤ (dsum G S : ℤ) + 2 * ((([(u, a), (u, b)] : List (V × V)).length : ℕ) : ℤ) := by
      exact_mod_cast hd
    simpa using this
  unfold pot at hSpot hge
  unfold thr at hSpot
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
  have := mul_le_mul_of_nonneg_left hd' hk1
  nlinarith

/-- **Claim 32.** For `k = 6`, a cluster contained in a `5`-clique has one vertex. -/
theorem MinCx.claim32 (hG : MinCx 6 G) {v : V} (hv : nb G v univ = 5) {X : Finset V}
    (hX : IsKc 6 G X) (hvX : v ∈ X) : #(clu G v) = 1 := by
  set C := clu G v with hCdef
  have h20 := hG.claim20 hv hX hvX
  rw [← hCdef] at h20
  have hCX : C ⊆ X := clu_subset_clique hG hv hX hvX
  have hvC : v ∈ C := self_mem_clu v
  by_contra hne
  have hC2 : #C = 2 := by have := card_pos.2 ⟨v, hvC⟩; omega
  obtain ⟨v2, hv2C, hv2v⟩ : ∃ v2 ∈ C, v2 ≠ v := by
    obtain ⟨p, q, hpq, hpqC⟩ := card_eq_two.1 hC2
    by_cases hp : p = v
    · exact ⟨q, by rw [hpqC]; simp, fun h => hpq (hp.trans h.symm)⟩
    · exact ⟨p, by rw [hpqC]; simp, hp⟩
  have hCeq : C = {v, v2} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl; exact hvC; exact hv2C
    · rw [hC2, card_pair (Ne.symm hv2v)]
  have hs2 : SameN G v v2 := mem_clu.1 hv2C
  have hv2 : nb G v2 univ = 5 := by rw [← hs2.nb_eq, hv]
  obtain ⟨y, hyX, hy⟩ := nbhd_of_clique hX hvX hv (by norm_num)
  have hvy : G.Adj v y := (hy y).2 (Or.inr rfl)
  have hv2X : v2 ∈ X := hCX hv2C
  have hyv2 : y ≠ v2 := fun h => hyX (h ▸ hv2X)
  have hyv : y ≠ v := fun h => hyX (h ▸ hvX)
  have hv2y : G.Adj v2 y := (hs2.adj_iff hyv hyv2).1 hvy
  have hcardV := hG.card_ge
  -- `y` has exactly two neighbours in `X`
  have hnby : nb G y X ≤ 2 := by
    have hpot := pot_insert G (k := 6) hyX
    rw [pot_of_isClique G hX.2, hX.1] at hpot
    have hne : insert y X ≠ univ := by
      intro he
      rw [← card_univ, ← he, card_insert_of_notMem hyX, hX.1] at hcardV; omega
    have h2 : 2 ≤ #(insert y X) := by rw [card_insert_of_notMem hyX, hX.1]; omega
    have := hG.pot_ge_two hne h2
    norm_num [cA] at hpot this
    have : (nb G y X : ℤ) ≤ 2 := by linarith
    exact_mod_cast this
  set R3 := X \ C with hR3
  have hR3c : #R3 = 3 := by rw [card_sdiff_of_subset hCX, hX.1, hC2]
  have hyR3 : ∀ z ∈ R3, ¬ G.Adj y z := by
    intro z hz hyz
    have hsub : ({v, v2, z} : Finset V) ⊆ X.filter (G.Adj y) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_filter.2 ⟨hvX, hvy.symm⟩
      · exact mem_filter.2 ⟨hv2X, hv2y.symm⟩
      · exact mem_filter.2 ⟨(mem_sdiff.1 hz).1, hyz⟩
    have hzC : z ∉ C := (mem_sdiff.1 hz).2
    have := card_le_card hsub
    have hvn : v ∉ ({v2, z} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hv2v, fun h => hzC (by rw [← h]; exact hvC)⟩
    have hv2z : v2 ≠ z := fun h => hzC (by rw [← h]; exact hv2C)
    rw [card_insert_of_notMem hvn, card_pair hv2z, ← nb_eq_card] at this
    omega
  obtain ⟨u, huR3⟩ : R3.Nonempty := card_pos.1 (by omega)
  have huX : u ∈ X := (mem_sdiff.1 huR3).1
  have huC : u ∉ C := (mem_sdiff.1 huR3).2
  have hyC : y ∉ C := fun h => hyX (hCX h)
  have huy : u ≠ y := fun h => hyX (h ▸ huX)
  have hnuy : ¬ G.Adj u y := fun h => hyR3 u huR3 h.symm
  -- the neighbourhoods of `v` and `v2`
  have hNv : ∀ w, G.Adj v w → w ∉ C → w ∈ R3 ∨ w = y := by
    intro w hvw hwC
    rcases (hy w).1 hvw with ⟨hwX, -⟩ | rfl
    · exact Or.inl (mem_sdiff.2 ⟨hwX, hwC⟩)
    · exact Or.inr rfl
  have hNv2 : ∀ w, G.Adj v2 w → w ∉ C → w ∈ R3 ∨ w = y := by
    intro w hvw hwC
    apply hNv w _ hwC
    exact (hs2.adj_iff (fun h : w = v => hwC (by rw [h]; exact hvC))
      (fun h : w = v2 => hwC (by rw [h]; exact hv2C))).2 hvw
  set H := glueG G C u y with hH
  have hmu : mu H < mu G := by
    apply mu_lt_of_dsum_lt
    have hiso : ∀ z ∈ univ \ (univ \ insert y C), nb H z univ = 0 := by
      intro z hz
      have : z ∈ C ∨ z = y := by
        simp only [mem_sdiff, mem_univ, true_and, not_not, mem_insert] at hz; tauto
      unfold nb; exact sum_eq_zero fun w _ => if_neg (glueG_iso this w)
    rw [dsum_eq_of_isolated H (subset_univ _) hiso]
    have h1 := dsum_glueG_le (D := C) hnuy (univ \ insert y C) (by simp)
    rw [← hH] at h1
    have h2 : insert y (univ \ insert y C) = univ \ C := by
      ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (rfl | h); exact hyC; exact fun h' => h (Or.inr h')
      · intro h; by_cases hzy : z = y; exact Or.inl hzy; exact Or.inr (by tauto)
    rw [h2] at h1
    have := dsum_lt_of_del (G := G) hvC hyC hvy
    omega
  have hnc : ¬ H.Colorable (6 - 1) := by
    intro hcol
    obtain ⟨φ, hφ⟩ := (colorable_iff H).1 hcol
    have hφ1 := propCol_of_glueG hφ huC huy hnuy
    set φ1 := Function.update φ y (φ u)
    have hφ1u : φ1 u = φ u := Function.update_of_ne huy _ _
    have hcover : ∀ w, w ∈ R3 ∨ w = y → ∃ w' ∈ R3, φ1 w' = φ1 w := by
      rintro w (hw | rfl)
      · exact ⟨w, hw, rfl⟩
      · exact ⟨u, huR3, by rw [hφ1u]; simp [φ1]⟩
    obtain ⟨c1, hc1⟩ := exists_free_color φ1 R3 (by omega)
    obtain ⟨c2, hc2x, hc2⟩ := exists_free_color' φ1 R3 {c1} (by simp [hR3c])
    have st1 := hφ1.insert G v c1 (fun w hw hvw => by
      obtain ⟨w', hw', he⟩ := hcover w (hNv w hvw (mem_sdiff.1 hw).2)
      rw [← he]; exact hc1 w' hw')
    have st2 := st1.insert G v2 c2 (fun w hw hvw => by
      rcases mem_insert.1 hw with rfl | hw
      · rw [Function.update_self]; intro h; exact hc2x (by simp [h])
      · have hwv : w ≠ v := fun h => (mem_sdiff.1 hw).2 (h ▸ hvC)
        rw [Function.update_of_ne hwv]
        obtain ⟨w', hw', he⟩ := hcover w (hNv2 w hvw (mem_sdiff.1 hw).2)
        rw [← he]; exact hc2 w' hw')
    have hall : insert v2 (insert v (univ \ C)) = univ := by
      ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and, hCeq, mem_singleton]; tauto
    rw [hall] at st2
    exact hG.not_propCol _ st2
  obtain ⟨S, hSpot, hScol, hSdeg⟩ := hG.small V H hmu hnc
  have hnotS : ∀ z, (z ∈ C ∨ z = y) → z ∉ S := by
    intro z hz hzS
    have := hSdeg z hzS
    have h0 : nb H z S = 0 := by
      unfold nb; exact sum_eq_zero fun w _ => if_neg (glueG_iso hz w)
    omega
  have hyS : y ∉ S := hnotS y (Or.inr rfl)
  have hSC : Disjoint S C := disjoint_left.2 fun z hz hzC => hnotS z (Or.inl hzC) hz
  have huS : u ∈ S := by
    by_contra huS
    have hSu : S ≠ univ := fun he => hnotS v (Or.inl hvC) (he ▸ mem_univ v)
    obtain ⟨φ, hφ⟩ := hG.propCol hSu
    apply hScol
    refine (colorable_induce_iff H (by norm_num) S).2 ⟨φ, fun s hs t ht hst => hφ s hs t ht ?_⟩
    exact (glueG_adj_of_ne (fun h => hnotS s (Or.inl h) hs) (fun h => hnotS t (Or.inl h) ht)
      (fun h => hyS (by rw [← h]; exact hs)) (fun h => hyS (by rw [← h]; exact ht))
      (fun h => huS (by rw [← h]; exact hs)) (fun h => huS (by rw [← h]; exact ht))).1 hst
  set W := insert y S with hW
  have hpW : pot 6 G W ≤ 18 + 28 := by
    have h1 := dsum_glueG_le (D := C) hnuy S hyS
    unfold pot at hSpot ⊢
    rw [card_insert_of_notMem hyS]
    unfold thr at hSpot
    norm_num [cA] at hSpot ⊢
    have : ((dsum H S : ℕ) : ℤ) ≤ dsum G W := by exact_mod_cast h1
    linarith
  have huW : u ∈ W := mem_insert_of_mem huS
  have hyW : y ∈ W := mem_insert_self y S
  have hWX : ∀ z ∈ X, z ∈ W → z = u ∨ (z ∈ R3 ∧ z ∈ S) := by
    intro z hzX hzW
    rcases mem_insert.1 hzW with rfl | hzS
    · exact absurd hzX hyX
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨mem_sdiff.2 ⟨hzX, fun h => hnotS z (Or.inl h) hzS⟩, hzS⟩
  have hcy : ∀ c ∈ C, G.Adj c y := by
    intro c hc
    rw [hCeq] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hvy
    · exact hv2y
  set M := (R3.erase u).filter (· ∈ S) with hM
  have hR3e : #(R3.erase u) = 2 := by rw [card_erase_of_mem huR3, hR3c]
  -- every vertex of `C` sees `u`, `y` and `M` inside `W`
  have hnbC : ∀ c ∈ C, 2 + #M ≤ nb G c W := by
    intro c hc
    have hcX := hCX hc
    have hsub : insert u (insert y M) ⊆ W.filter (G.Adj c) := by
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact mem_filter.2 ⟨huW, hX.2 hcX huX (fun h => huC (h ▸ hc))⟩
      · exact mem_filter.2 ⟨hyW, hcy c hc⟩
      · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        have hzR3 := mem_of_mem_erase hz1
        exact mem_filter.2 ⟨mem_insert_of_mem hz2, hX.2 hcX (mem_sdiff.1 hzR3).1
          (fun h => (mem_sdiff.1 hzR3).2 (h ▸ hc))⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem, card_insert_of_notMem, ← nb_eq_card] at this
    · omega
    · intro hyM; exact hyX (mem_sdiff.1 (mem_of_mem_erase (mem_filter.1 hyM).1)).1
    · simp only [mem_insert, not_or]
      exact ⟨huy, fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl⟩
  have hsumC : 2 * (2 + #M) ≤ ∑ c ∈ C, nb G c W := by
    calc 2 * (2 + #M) = ∑ _c ∈ C, (2 + #M) := by rw [sum_const, hC2, smul_eq_mul]
      _ ≤ ∑ c ∈ C, nb G c W := sum_le_sum hnbC
  have hpotC : pot 6 G C = 46 := by
    have hcl : G.IsClique (C : Set V) := hX.2.subset (coe_subset.2 hCX)
    rw [pot_of_isClique G hcl, hC2]; norm_num [cA]
  rcases Nat.eq_zero_or_pos #M with hm0 | hmpos
  · -- `M = ∅`: add the whole clique `X - u`
    have hM0 : M = ∅ := card_eq_zero.1 hm0
    have hdisj : Disjoint W (X.erase u) := by
      rw [disjoint_left]
      intro z hzW hzX
      rcases hWX z (mem_of_mem_erase hzX) hzW with h | ⟨h1, h2⟩
      · exact (mem_erase.1 hzX).1 h
      · have : z ∈ M := mem_filter.2 ⟨mem_erase.2 ⟨(mem_erase.1 hzX).1, h1⟩, h2⟩
        rw [hM0] at this; exact notMem_empty z this
    have hXe : X.erase u = C ∪ R3.erase u := by
      ext z; simp only [mem_erase, mem_union, hR3, mem_sdiff]
      constructor
      · rintro ⟨hzu, hzX⟩; by_cases hzC : z ∈ C; exact Or.inl hzC; exact Or.inr ⟨hzu, hzX, hzC⟩
      · rintro (hzC | ⟨hzu, hzX, -⟩)
        · exact ⟨fun h => huC (h ▸ hzC), hCX hzC⟩
        · exact ⟨hzu, hzX⟩
    have hdCR : Disjoint C (R3.erase u) := by
      rw [disjoint_left]; intro z hzC hz; exact (mem_sdiff.1 (mem_of_mem_erase hz)).2 hzC
    have hpotX : pot 6 G (X.erase u) = 52 := by
      have hcl : G.IsClique ((X.erase u : Finset V) : Set V) :=
        hX.2.subset (coe_subset.2 (erase_subset u X))
      rw [pot_of_isClique G hcl, card_erase_of_mem huX, hX.1]; norm_num [cA]
    have hcrossX : ∀ (r : ℕ), (∀ z ∈ R3.erase u, r ≤ nb G z W) →
        4 + 2 * r ≤ cross G W (X.erase u) := by
      intro r hr
      rw [cross_comm, hXe, cross_union_left G W hdCR]
      have h2 : 2 * r ≤ cross G (R3.erase u) W := by
        calc 2 * r = ∑ _z ∈ R3.erase u, r := by rw [sum_const, hR3e, smul_eq_mul]
          _ ≤ ∑ z ∈ R3.erase u, nb G z W := sum_le_sum hr
      have h1 : 4 ≤ cross G C W := by
        have := hsumC; unfold cross; omega
      omega
    have hr1 : ∀ z ∈ R3.erase u, 1 ≤ nb G z W := by
      intro z hz
      have hzX := (mem_sdiff.1 (mem_of_mem_erase hz)).1
      rw [nb_eq_card]
      exact card_pos.2 ⟨u, mem_filter.2 ⟨huW, hX.2 hzX huX (mem_erase.1 hz).1⟩⟩
    have hU := pot_union G (k := 6) hdisj
    by_cases hUu : W ∪ X.erase u = univ
    · have hr2 : ∀ z ∈ R3.erase u, 2 ≤ nb G z W := by
        intro z hz
        have hzX := (mem_sdiff.1 (mem_of_mem_erase hz)).1
        have hsplit := nb_univ_split (G := G) z X
        have hle := nb_le_card_sub_one G z hzX
        rw [hX.1] at hle
        have hdz := hG.nb_ge z
        have hsub : insert u Xᶜ ⊆ W := by
          intro w hw
          rcases mem_insert.1 hw with rfl | hw
          · exact huW
          · have : w ∈ W ∪ X.erase u := hUu ▸ mem_univ w
            rcases mem_union.1 this with h | h
            · exact h
            · exact absurd (mem_of_mem_erase h) (mem_compl.1 hw)
        have := nb_mono G z hsub
        rw [nb_insert _ _ _ (fun h => mem_compl.1 h huX),
          if_pos (hX.2 hzX huX (mem_erase.1 hz).1)] at this
        omega
      have hc := hcrossX 2 hr2
      have := hG.big
      rw [← hUu, hU, hpotX] at this
      norm_num [thr] at this
      have : (8 : ℤ) ≤ cross G W (X.erase u) := by exact_mod_cast hc
      linarith
    · have hc := hcrossX 1 hr1
      have h2 : 2 ≤ #(W ∪ X.erase u) := by
        have := card_le_card (subset_union_right : X.erase u ⊆ W ∪ X.erase u)
        rw [card_erase_of_mem huX, hX.1] at this; omega
      have := hG.pot_ge_two hUu h2
      rw [hU, hpotX] at this
      have : (6 : ℤ) ≤ cross G W (X.erase u) := by exact_mod_cast hc
      norm_num at *
      linarith
  · -- `M ≠ ∅`: add `C`
    have hdisj : Disjoint W C := by
      rw [disjoint_left]
      intro z hzW hzC
      rcases mem_insert.1 hzW with rfl | hzS
      · exact hyC hzC
      · exact disjoint_left.1 hSC hzS hzC
    have hU := pot_union G (k := 6) hdisj
    have hc : 2 * (2 + #M) ≤ cross G W C := by rw [cross_comm]; exact hsumC
    have hMle : #M ≤ 2 := (card_filter_le _ _).trans hR3e.le
    rcases Nat.lt_or_ge #M 2 with hm1 | hm2
    · have hm : #M = 1 := by omega
      obtain ⟨z, hz, hzS⟩ : ∃ z ∈ R3.erase u, z ∉ S := by
        by_contra hcon
        push Not at hcon
        have : M = R3.erase u := filter_true_of_mem hcon
        rw [this, hR3e] at hm; omega
      have hUu : W ∪ C ≠ univ := by
        intro he
        have : z ∈ W ∪ C := he ▸ mem_univ z
        rcases mem_union.1 this with h | h
        · rcases mem_insert.1 h with rfl | h
          · exact hyX (mem_sdiff.1 (mem_of_mem_erase hz)).1
          · exact hzS h
        · exact (mem_sdiff.1 (mem_of_mem_erase hz)).2 h
      have h2 : 2 ≤ #(W ∪ C) := by
        have := card_le_card (subset_union_right : C ⊆ W ∪ C); omega
      have := hG.pot_ge_two hUu h2
      rw [hU, hpotC] at this
      have : (6 : ℤ) ≤ cross G W C := by exact_mod_cast (show 6 ≤ cross G W C by omega)
      norm_num at *
      linarith
    · have := hG.pot_gt_thr (⟨y, mem_union_left _ hyW⟩ : (W ∪ C).Nonempty)
      rw [hU, hpotC] at this
      have : (8 : ℤ) ≤ cross G W C := by exact_mod_cast (show 8 ≤ cross G W C by omega)
      norm_num [thr] at *
      linarith

end KYGeneral
