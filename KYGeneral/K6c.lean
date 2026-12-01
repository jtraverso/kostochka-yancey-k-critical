/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.K6b

/-!
# The case `k ≥ 6`: Claim 36 and the end of the proof

`MinCx.fch_L1` is Claim 36 (vertices of degree `k-1` with a neighbour of degree `k-1` end with
charge at least `k - 2/(k-1)`), `MinCx.false6` the final count.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type} [Fintype V] {k : ℕ} {G : SimpleGraph V}

lemma clique_subset_clN {X : Finset V} (hX : G.IsClique (X : Set V)) {v : V} (hv : v ∈ X) :
    X ⊆ clN G v := by
  intro w hw
  rw [mem_clN]
  by_cases h : w = v
  · exact Or.inl h
  · exact Or.inr (hX hv hw (Ne.symm h))

lemma c0_le_one (hk : 3 ≤ k) : 2 / ((k : ℚ) - 1) ≤ 1 := by
  have : (3 : ℚ) ≤ k := by exact_mod_cast hk
  rw [div_le_one (by linarith)]; linarith

lemma c0_mul (hk : 2 ≤ k) : 2 / ((k : ℚ) - 1) * ((k : ℚ) - 1) = 2 := by
  have : (2 : ℚ) ≤ k := by exact_mod_cast hk
  exact div_mul_cancel₀ (2 : ℚ) (ne_of_gt (by linarith : (0 : ℚ) < (k : ℚ) - 1))

/-- The value of `tau1 w v` when the rule applies. -/
lemma tau1_eq {w v : V} (hw : k + 1 ≤ nb G w univ) (hv : nb G v univ = k - 1) (hwv : G.Adj w v) :
    tau1 k G w v = ((nb G w univ : ℚ) - k + 2 / ((k : ℚ) - 1)) / (nb G w (lowS k G) : ℚ) := by
  unfold tau1; rw [if_pos ⟨hw, hv, hwv⟩]

/-- `nb w lowS` is at most `deg w - |Z|` for a set `Z` of neighbours of `w` of degree `≠ k-1`. -/
lemma nb_low_le {w : V} (Z : Finset V) (hZ : ∀ z ∈ Z, G.Adj w z ∧ nb G z univ ≠ k - 1) :
    nb G w (lowS k G) + #Z ≤ nb G w univ := by
  have hsplit := nb_univ_split (G := G) w (lowS k G)
  have hsub : Z ⊆ (lowS k G)ᶜ.filter (G.Adj w) := by
    intro z hz
    exact mem_filter.2 ⟨mem_compl.2 (fun h => (hZ z hz).2 (mem_filter.1 h).2), (hZ z hz).1⟩
  have := card_le_card hsub
  rw [← nb_eq_card] at this
  omega

lemma nb_low_pos {w v : V} (hv : nb G v univ = k - 1) (hwv : G.Adj w v) :
    1 ≤ nb G w (lowS k G) := by
  rw [nb_eq_card]
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, hwv⟩⟩

/-- Outgoing charge of a vertex of degree `k-1` in no `(k-1)`-clique. -/
lemma out_zero_notInK {v : V} (hv : nb G v univ = k - 1) (hk : 2 ≤ k) (hK : ¬ InK k G v) :
    ∑ x, (tau1 k G v x + tau2 k G v x) = 0 :=
  out_zero v (by omega) (fun x h => hK h.2.1)

/-- **Claim 36.** -/
theorem MinCx.fch_L1 (hG : MinCx k G) (hk6 : 6 ≤ k) {v : V} (hv : nb G v univ = k - 1)
    (hlow : ∃ w, G.Adj v w ∧ nb G w univ = k - 1) :
    (k : ℚ) - 2 / ((k : ℚ) - 1) ≤ fch k G v := by
  have hk := hG.hk
  have hK6 : (6 : ℚ) ≤ k := by exact_mod_cast hk6
  have hK1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hc0 := c0_le_one (k := k) (by omega)
  have hc0m := c0_mul (k := k) (by omega)
  have hc0p : (0 : ℚ) < 2 / ((k : ℚ) - 1) := div_pos (by norm_num) hK1
  have hdeg : ∀ y, k - 1 ≤ nb G y univ := fun y => hG.nb_ge y
  set T := clu G v with hT
  have hvT : v ∈ T := self_mem_clu v
  have hTpos : 1 ≤ #T := card_pos.2 ⟨v, hvT⟩
  have hcard_clN : #(clN G v) = k := by rw [card_clN, hv]; omega
  unfold fch
  rw [hv]
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  rw [hcast]
  by_cases hInK : InK k G v
  · obtain ⟨X, hX, hvX⟩ := hInK
    have hXcl := clique_subset_clN hX.2 hvX
    obtain ⟨u, huX, hu⟩ := nbhd_of_clique hX hvX hv (by omega)
    -- outgoing charge only towards `u`
    have hout : ∑ x, (tau1 k G v x + tau2 k G v x) = tau2 k G v u := by
      rw [sum_eq_single u]
      · unfold tau1; rw [if_neg (fun h => by have := h.1; omega)]; ring
      · intro x _ hxu
        unfold tau1 tau2
        rw [if_neg (fun h => by have := h.1; omega), if_neg]
        · ring
        rintro ⟨-, -, -, hxK, hvx⟩
        rcases (hu x).1 hvx with ⟨hxX, -⟩ | rfl
        · exact hxK ⟨X, hX, hxX⟩
        · exact hxu rfl
      · intro h; exact absurd (mem_univ u) h
    rw [hout]
    have hTX : T ⊆ X := clu_subset_clique hG hv hX hvX
    rcases Nat.lt_or_ge #T 2 with ht1 | ht2
    · -- Case 3, `v` in a clique
      have hT1 : #T = 1 := by omega
      have huniq : ∀ y ∈ X, y ≠ v → k ≤ nb G y univ := by
        intro y hyX hyv
        by_contra hlt
        have hy1 : nb G y univ = k - 1 := by have := hdeg y; omega
        have hs := hG.claim18 (Ne.symm hyv) hv hy1 hX hvX hyX
        have : y ∈ T := mem_clu.2 hs
        have : 2 ≤ #T := by
          have hsub : ({v, y} : Finset V) ⊆ T := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl; exact hvT; exact this
          have := card_le_card hsub; rwa [card_pair (Ne.symm hyv)] at this
        omega
      have h31 := hG.claim31 hk6 hX hvX hv huniq
      set Y := X.filter fun y => k + 1 ≤ nb G y univ
      -- no outgoing charge
      have hzero : tau2 k G v u = 0 := by
        unfold tau2
        rw [if_neg]
        rintro ⟨-, -, hu1, huK, hvu⟩
        apply huK
        have hns : ¬ SameN G u v := by
          intro hs
          have : u ∈ T := mem_clu.2 hs.symm
          exact huX (hTX this)
        have hc : #(clu G v) ≤ #(clu G u) := by
          rw [← hT, hT1]; exact card_pos.2 ⟨u, self_mem_clu (G := G) u⟩
        exact ⟨_, hG.claim21 hvu.symm hu1 hv hns hc,
          mem_erase.2 ⟨G.ne_of_adj hvu.symm, mem_clN.2 (Or.inl rfl)⟩⟩
      rw [hzero]
      have hYbound : ∀ w ∈ Y, (1 + (2 / ((k : ℚ) - 1))) / 4 ≤ tau1 k G w v := by
        intro w hw
        obtain ⟨hwX, hwd⟩ := mem_filter.1 hw
        have hwv : w ≠ v := by intro h; rw [h, hv] at hwd; omega
        rw [tau1_eq hwd hv (hX.2 hwX hvX hwv)]
        have hZ : ∀ z ∈ (X.erase v).erase w, G.Adj w z ∧ nb G z univ ≠ k - 1 := by
          intro z hz
          obtain ⟨hzw, hzv, hzX⟩ := by simpa [and_assoc] using hz
          exact ⟨hX.2 hwX hzX (Ne.symm hzw), by have := huniq z hzX hzv; omega⟩
        have hlow := nb_low_le (k := k) _ hZ
        rw [card_erase_of_mem (mem_erase.2 ⟨hwv, hwX⟩), card_erase_of_mem hvX, hX.1] at hlow
        have hpos := nb_low_pos (k := k) hv (hX.2 hwX hvX hwv)
        have hd : ((k + 1 : ℕ) : ℚ) ≤ nb G w univ := by exact_mod_cast hwd
        push_cast at hd
        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 3 := by
          have h3 : nb G w (lowS k G) + k ≤ nb G w univ + 3 := by omega
          have : ((nb G w (lowS k G) + k : ℕ) : ℚ) ≤ ((nb G w univ + 3 : ℕ) : ℚ) := by
            exact_mod_cast h3
          push_cast at this
          linarith
        apply quot_ge (by exact_mod_cast hpos) hlowq (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (nb G w univ : ℚ) - k - 1)
          (by linarith : (0 : ℚ) ≤ 3 - 2 / ((k : ℚ) - 1))]
      have hin := inn_ge (k := k) (G := G) (by omega) v Y
      have hsumY : (#Y : ℚ) * ((1 + (2 / ((k : ℚ) - 1))) / 4) ≤ ∑ w ∈ Y, tau1 k G w v := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hYbound
      have hY2 : (k : ℚ) - 1 ≤ 2 * (#Y : ℚ) := by
        have : ((k - 1 : ℕ) : ℚ) ≤ ((2 * #Y : ℕ) : ℚ) := by exact_mod_cast h31
        push_cast [show 1 ≤ k by omega] at this; exact this
      -- `(k+1)/8 ≥ 1 - (2 / ((k : ℚ) - 1))`
      have hfin : (k : ℚ) - (2 / ((k : ℚ) - 1)) ≤ (k : ℚ) - 1 + ((k : ℚ) - 1) / 2 * ((1 + (2 / ((k : ℚ) - 1))) / 4) := by
        have : ((k : ℚ) - 1) / 2 * ((1 + (2 / ((k : ℚ) - 1))) / 4) = ((k : ℚ) + 1) / 8 := by
          field_simp; ring
        rw [this, ← sub_nonneg]
        have : (k : ℚ) - 1 + ((k : ℚ) + 1) / 8 - ((k : ℚ) - 2 / ((k : ℚ) - 1)) =
            (((k : ℚ) - 4) ^ 2 + 7) / (8 * ((k : ℚ) - 1)) := by field_simp; ring
        rw [this]; positivity
      have : ((k : ℚ) - 1) / 2 * ((1 + (2 / ((k : ℚ) - 1))) / 4) ≤ (#Y : ℚ) * ((1 + (2 / ((k : ℚ) - 1))) / 4) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · -- Case 1: `v` in a clique, cluster of size `t ≥ 2`
      have hk7 : 7 ≤ k := by
        by_contra h
        have hk6' : k = 6 := by omega
        subst hk6'
        have := hG.claim32 hv hX hvX
        rw [← hT] at this
        omega
      have h20 := hG.claim20 hv hX hvX
      rw [← hT] at h20
      set t := #T with htdef
      have hXT : ∀ w ∈ X \ T, k - 1 + t ≤ nb G w univ := by
        intro w hw
        obtain ⟨hwX, hwT⟩ := mem_sdiff.1 hw
        apply hG.claim30 hv ht2 (hXcl hwX) hwT
        intro Y hY hYsub
        have hXY := hG.unique_clique hX hY (by
          have := card_le_card (union_subset hXcl hYsub); omega)
        exact hXY ▸ hwX
      have hcXT : #(X \ T) = k - 1 - t := by rw [card_sdiff_of_subset hTX, hX.1]
      have hbound : ∀ w ∈ X \ T, ((t : ℚ) - 1 + (2 / ((k : ℚ) - 1))) / (2 * t + 1) ≤ tau1 k G w v := by
        intro w hw
        obtain ⟨hwX, hwT⟩ := mem_sdiff.1 hw
        have hwd := hXT w hw
        have hwv : w ≠ v := fun h => hwT (h ▸ hvT)
        have hwd' : k + 1 ≤ nb G w univ := by omega
        rw [tau1_eq hwd' hv (hX.2 hwX hvX hwv)]
        have hZ : ∀ z ∈ (X \ T).erase w, G.Adj w z ∧ nb G z univ ≠ k - 1 := by
          intro z hz
          have hzXT := mem_of_mem_erase hz
          exact ⟨hX.2 hwX (mem_sdiff.1 hzXT).1 (Ne.symm (mem_erase.1 hz).1),
            by have := hXT z hzXT; omega⟩
        have hlow := nb_low_le (k := k) _ hZ
        rw [card_erase_of_mem hw, hcXT] at hlow
        have hpos := nb_low_pos (k := k) hv (hX.2 hwX hvX hwv)
        have hdq : ((k - 1 + t : ℕ) : ℚ) ≤ nb G w univ := by exact_mod_cast hwd
        push_cast [show 1 ≤ k by omega] at hdq
        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 2 + t := by
          have h2t : 2 * t ≤ k - 1 := h20
          have h3 : nb G w (lowS k G) + k ≤ nb G w univ + 2 + t := by omega
          have : ((nb G w (lowS k G) + k : ℕ) : ℚ) ≤ ((nb G w univ + 2 + t : ℕ) : ℚ) := by
            exact_mod_cast h3
          push_cast at this
          linarith
        have ht2q : (2 : ℚ) ≤ t := by exact_mod_cast ht2
        apply quot_ge (by exact_mod_cast hpos) hlowq (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (nb G w univ : ℚ) - k - (t - 1))
          (by linarith : (0 : ℚ) ≤ (t : ℚ) + 2 - (2 / ((k : ℚ) - 1)))]
      have hin := inn_ge (k := k) (G := G) (by omega) v (X \ T)
      have hsum : ((k : ℚ) - 1 - t) * (((t : ℚ) - 1 + (2 / ((k : ℚ) - 1))) / (2 * t + 1)) ≤
          ∑ w ∈ X \ T, tau1 k G w v := by
        have : ((k - 1 - t : ℕ) : ℚ) = (k : ℚ) - 1 - t := by
          push_cast [show 1 ≤ k by omega, show t ≤ k - 1 by omega]; ring
        rw [← this, ← hcXT, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hbound
      have hout2 : tau2 k G v u ≤ ((k : ℚ) - 3) / (((k : ℚ) - 1) * t) := by
        unfold tau2
        split_ifs
        · exact le_refl _
        · apply div_nonneg (by linarith) (by positivity)
      have hg1 := arith_g1 k t hk7 ht2 h20
      linarith
  · -- `v` in no `(k-1)`-clique
    rw [out_zero_notInK hv (by omega) hInK]
    rcases Nat.lt_or_ge #T 2 with ht1 | ht2
    · -- Case 3, `v` in no clique: the cluster of the low neighbour gives `(k-3)/(k-1)`
      have hT1 : #T = 1 := by omega
      obtain ⟨w, hvw, hw⟩ := hlow
      have hns : ¬ SameN G v w := by
        intro hs
        have hwT : w ∈ T := mem_clu.2 hs
        have hsub : ({v, w} : Finset V) ⊆ T := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact hvT; exact hwT
        have := card_le_card hsub
        rw [card_pair (G.ne_of_adj hvw)] at this; omega
      have hcw : #(clu G v) ≤ #(clu G w) := by
        rw [← hT, hT1]; exact card_pos.2 ⟨w, self_mem_clu (G := G) w⟩
      have hXw := hG.claim21 hvw.symm hw hv (fun h => hns h.symm) hcw
      have hgive : ∀ z ∈ clu G w, tau2 k G z v = ((k : ℚ) - 3) / (((k : ℚ) - 1) * #(clu G w)) := by
        intro z hz
        have hs := mem_clu.1 hz
        have hzv : z ≠ v := by
          rintro rfl; exact hns hs.symm
        have hzd : nb G z univ = k - 1 := by rw [← hs.nb_eq, hw]
        have hzv' : G.Adj z v := by
          by_cases hzw : z = w
          · rw [hzw]; exact hvw.symm
          · exact (hs.adj_iff (G.ne_of_adj hvw) (Ne.symm hzv)).1 hvw.symm
        have hzK : InK k G z := ⟨_, hXw, mem_erase.2 ⟨hzv, clu_subset_clN w hz⟩⟩
        unfold tau2
        rw [if_pos ⟨hzd, hzK, hv, hInK, hzv'⟩, clu_eq_of_sameN hs.symm]
      have hin := inn_ge2 (k := k) (G := G) (by omega) v (clu G w)
      rw [sum_congr rfl hgive, sum_const, nsmul_eq_mul] at hin
      have hcwpos : (0 : ℚ) < #(clu G w) := by exact_mod_cast card_pos.2 ⟨w, self_mem_clu (G := G) w⟩
      have : (#(clu G w) : ℚ) * (((k : ℚ) - 3) / (((k : ℚ) - 1) * #(clu G w))) =
          ((k : ℚ) - 3) / ((k : ℚ) - 1) := by field_simp
      rw [this] at hin
      have : (k : ℚ) - (2 / ((k : ℚ) - 1)) = (k : ℚ) - 1 + ((k : ℚ) - 3) / ((k : ℚ) - 1) := by
        field_simp; ring
      linarith
    · -- Case 2: no clique, cluster of size `t ≥ 2`
      set t := #T with htdef
      -- `N[v]` contains no `(k-1)`-clique
      have hnoK : ∀ Y, IsKc k G Y → Y ⊆ clN G v → False := by
        intro Y hY hYsub
        have hvY : v ∉ Y := fun h => hInK ⟨Y, hY, h⟩
        have hYe : Y = (clN G v).erase v := by
          apply eq_of_subset_of_card_le
          · intro z hz; exact mem_erase.2 ⟨fun h => hvY (h ▸ hz), hYsub hz⟩
          · rw [card_erase_of_mem (mem_clN.2 (Or.inl rfl)), hcard_clN, hY.1]
        obtain ⟨v', hv'T, hv'v⟩ : ∃ v' ∈ T, v' ≠ v := by
          by_contra hcon
          push Not at hcon
          have : T ⊆ {v} := fun z hz => mem_singleton.2 (hcon z hz)
          have := card_le_card this; simp at this; omega
        have hv'Y : v' ∈ Y := by
          rw [hYe]; exact mem_erase.2 ⟨hv'v, clu_subset_clN v hv'T⟩
        apply hInK
        refine ⟨insert v (Y.erase v'), ⟨?_, ?_⟩, mem_insert_self _ _⟩
        · rw [card_insert_of_notMem (fun h => hvY (mem_of_mem_erase h)),
            card_erase_of_mem hv'Y, hY.1]; omega
        · rw [coe_insert]
          refine (hY.2.subset (coe_subset.2 (erase_subset _ _))).insert fun z hz hvz => ?_
          have hzY : z ∈ Y := mem_of_mem_erase hz
          rw [hYe] at hzY
          rcases mem_clN.1 (mem_of_mem_erase hzY) with h | h
          · exact absurd h (mem_erase.1 hzY).1
          · exact h
      -- `t ≤ k - 2`
      have htk : t + 2 ≤ k := by
        by_contra hc
        push Not at hc
        have hTk : k - 1 ≤ #T := by omega
        obtain ⟨Y, hvY, hYT, hYc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hvT)
          (by rw [card_singleton]; omega : #({v} : Finset V) ≤ k - 1) hTk
        apply hInK
        refine ⟨Y, ⟨hYc, ?_⟩, singleton_subset_iff.1 hvY⟩
        intro a ha b hb hab
        exact ((mem_clu.1 (hYT ha)).symm.trans (mem_clu.1 (hYT hb))).adj hab
      have hNT : ∀ w ∈ clN G v \ T, k - 1 + t ≤ nb G w univ := by
        intro w hw
        obtain ⟨hwN, hwT⟩ := mem_sdiff.1 hw
        exact hG.claim30 hv ht2 hwN hwT (fun Y hY hYsub => (hnoK Y hY hYsub).elim)
      have hcNT : #(clN G v \ T) = k - t := by
        have hTs : T ⊆ clN G v := clu_subset_clN v
        rw [card_sdiff_of_subset hTs, hcard_clN]
      have hbound : ∀ w ∈ clN G v \ T, ((t : ℚ) - 1 + (2 / ((k : ℚ) - 1))) / ((k : ℚ) - 1 + t) ≤ tau1 k G w v := by
        intro w hw
        obtain ⟨hwN, hwT⟩ := mem_sdiff.1 hw
        have hwd := hNT w hw
        have hwv : w ≠ v := fun h => hwT (h ▸ hvT)
        have hvw : G.Adj v w := by
          rcases mem_clN.1 hwN with h | h
          · exact absurd h hwv
          · exact h
        rw [tau1_eq (by omega) hv hvw.symm]
        have hpos := nb_low_pos (k := k) hv hvw.symm
        have hdq : ((k - 1 + t : ℕ) : ℚ) ≤ nb G w univ := by exact_mod_cast hwd
        push_cast [show 1 ≤ k by omega] at hdq
        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) := by
          exact_mod_cast nb_mono G w (subset_univ _)
        have ht2q : (2 : ℚ) ≤ t := by exact_mod_cast ht2
        apply quot_ge (by exact_mod_cast hpos) hlowq (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (nb G w univ : ℚ) - ((k : ℚ) - 1 + t))
          (by linarith : (0 : ℚ) ≤ (k : ℚ) - (2 / ((k : ℚ) - 1)))]
      have hin := inn_ge (k := k) (G := G) (by omega) v (clN G v \ T)
      have hsum : ((k : ℚ) - t) * (((t : ℚ) - 1 + (2 / ((k : ℚ) - 1))) / ((k : ℚ) - 1 + t)) ≤
          ∑ w ∈ clN G v \ T, tau1 k G w v := by
        have : ((k - t : ℕ) : ℚ) = (k : ℚ) - t := by push_cast [show t ≤ k by omega]; ring
        rw [← this, ← hcNT, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hbound
      have hg2 := arith_g2 k t (by omega) ht2 htk
      linarith

/-- **Section 4.3:** there is no minimal counterexample for `k ≥ 6`. -/
theorem MinCx.false6 (hG : MinCx k G) (hk6 : 6 ≤ k) : False := by
  have hk := hG.hk
  have hK6 : (6 : ℚ) ≤ k := by exact_mod_cast hk6
  have hK1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hdeg : ∀ y, k - 1 ≤ nb G y univ := fun y => hG.nb_ge y
  set H0 := univ.filter fun v => nb G v univ = k
  set L0 := univ.filter fun v => nb G v univ = k - 1 ∧ ∀ w, G.Adj v w → k ≤ nb G w univ
  have hHL : Disjoint L0 H0 := by
    rw [disjoint_left]; intro v h1 h2
    have := (mem_filter.1 h1).2.1; have := (mem_filter.1 h2).2; omega
  have hLind : ∀ u ∈ L0, ∀ v ∈ L0, ¬ G.Adj u v := by
    intro u hu v hv huv
    have := (mem_filter.1 hu).2.2 v huv
    have := (mem_filter.1 hv).2.1
    omega
  -- Claim 34
  have h34 : cross G L0 H0 ≤ 2 * (#L0 + #H0) := by
    rcases Nat.lt_or_ge (#L0 + #H0) 3 with hs | hs
    · have := cross_le G L0 H0
      have : #L0 * #H0 ≤ 2 * (#L0 + #H0) := by nlinarith
      omega
    · have := cor11_i (G := G) (k := k) (by omega) hG.crit _ L0 H0 rfl hHL hLind
        (fun a ha => (mem_filter.1 ha).2.1) (fun b hb => (mem_filter.1 hb).2) hs
      omega
  -- the per-vertex inequality
  have hv : ∀ v, (k : ℚ) - (2 / ((k : ℚ) - 1)) + ((if v ∈ H0 then (2 / ((k : ℚ) - 1)) else 0) +
      (if v ∈ L0 then (2 / ((k : ℚ) - 1)) - (nb G v H0 : ℚ) / ((k : ℚ) - 1) else 0)) ≤ fch k G v := by
    intro v
    by_cases hvH : v ∈ H0
    · have hvL : v ∉ L0 := disjoint_right.1 hHL hvH
      rw [if_pos hvH, if_neg hvL, fch_H0 (by omega) (mem_filter.1 hvH).2]
      ring_nf; exact le_refl _
    rw [if_neg hvH]
    by_cases hvL : v ∈ L0
    · rw [if_pos hvL]
      obtain ⟨hv1, hvn⟩ := (mem_filter.1 hvL).2
      unfold fch
      rw [out_zero v (by omega) (fun x h => by
        have := hvn x h.2.2.2.2; have := h.2.2.1; omega)]
      set H1n := (univ.filter (G.Adj v)).filter fun w => k + 1 ≤ nb G w univ
      have hb : ∀ w ∈ H1n, 1 / ((k : ℚ) - 1) ≤ tau1 k G w v := by
        intro w hw
        obtain ⟨hw1, hwd⟩ := mem_filter.1 hw
        have hvw : G.Adj v w := (mem_filter.1 hw1).2
        rw [tau1_eq hwd hv1 hvw.symm]
        have hpos := nb_low_pos (k := k) hv1 hvw.symm
        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) := by
          exact_mod_cast nb_mono G w (subset_univ _)
        have hdq : ((k + 1 : ℕ) : ℚ) ≤ nb G w univ := by exact_mod_cast hwd
        push_cast at hdq
        apply quot_ge (by exact_mod_cast hpos) hlowq (by
          have := div_pos (by norm_num : (0 : ℚ) < 2) hK1; linarith)
        rw [← sub_nonneg]
        have : (nb G w univ : ℚ) - k + 2 / ((k : ℚ) - 1) - 1 / ((k : ℚ) - 1) * nb G w univ =
            ((k : ℚ) - 2) * ((nb G w univ : ℚ) - k - 1) / ((k : ℚ) - 1) := by field_simp; ring
        rw [this]
        apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hK1.le
      have hin := inn_ge (k := k) (G := G) (by omega) v H1n
      have hsum : (#H1n : ℚ) * (1 / ((k : ℚ) - 1)) ≤ ∑ w ∈ H1n, tau1 k G w v := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hb
      have hcnt : #H1n + nb G v H0 = k - 1 := by
        have h1 : nb G v H0 = #((univ.filter (G.Adj v)).filter fun w => nb G w univ = k) := by
          rw [nb_eq_card]; refine congrArg Finset.card ?_; ext w; simp [H0, and_comm]
        have h2 := card_filter_add_card_filter_not (s := univ.filter (G.Adj v))
          (fun w => nb G w univ = k)
        have h3 : (univ.filter (G.Adj v)).filter (fun w => ¬ nb G w univ = k) = H1n := by
          ext w; simp only [H1n, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h, h'⟩; exact ⟨h, by have := hvn w h; omega⟩
          · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
        rw [h3, ← h1, ← nb_eq_card, nb_univ, ← nb_univ, hv1] at h2
        omega
      have hcq : (#H1n : ℚ) = (k : ℚ) - 1 - nb G v H0 := by
        have : ((#H1n + nb G v H0 : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) := by exact_mod_cast hcnt
        push_cast [show 1 ≤ k by omega] at this; linarith
      rw [hcq] at hsum
      rw [hv1]
      have hc : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
      rw [hc]
      have : ((k : ℚ) - 1 - nb G v H0) * (1 / ((k : ℚ) - 1)) =
          1 - (nb G v H0 : ℚ) / ((k : ℚ) - 1) := by field_simp
      rw [this] at hsum
      have : (k : ℚ) - (2 / ((k : ℚ) - 1)) + ((2 / ((k : ℚ) - 1)) - (nb G v H0 : ℚ) / ((k : ℚ) - 1)) =
          (k : ℚ) - 1 + (1 - (nb G v H0 : ℚ) / ((k : ℚ) - 1)) := by ring
      linarith
    · rw [if_neg hvL]
      simp only [add_zero]
      rcases Nat.lt_or_ge (nb G v univ) (k + 1) with hlt | hge
      · have hv1 : nb G v univ = k - 1 := by
          have := hdeg v
          by_contra hne
          exact hvH (mem_filter.2 ⟨mem_univ _, by omega⟩)
        have hlow : ∃ w, G.Adj v w ∧ nb G w univ = k - 1 := by
          by_contra hcon
          push Not at hcon
          exact hvL (mem_filter.2 ⟨mem_univ _, hv1, fun w hw => by
            have := hdeg w; have := hcon w hw; omega⟩)
        exact hG.fch_L1 hk6 hv1 hlow
      · exact fch_H1 (by omega) hge
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hv v
  rw [sum_fch] at hsum
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ v : V, (if v ∈ H0 then (2 / ((k : ℚ) - 1)) else 0) = #H0 * (2 / ((k : ℚ) - 1)) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have e2 : ∑ v : V, (if v ∈ L0 then (2 / ((k : ℚ) - 1)) - (nb G v H0 : ℚ) / ((k : ℚ) - 1) else 0) =
      #L0 * (2 / ((k : ℚ) - 1)) - (cross G L0 H0 : ℚ) / ((k : ℚ) - 1) := by
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    have hf : univ.filter (· ∈ L0) = L0 := by ext v; simp
    rw [hf]
    unfold cross
    push_cast
    ring
  rw [e1, e2] at hsum
  have hcr : (cross G L0 H0 : ℚ) ≤ 2 * (#L0 + #H0) := by exact_mod_cast h34
  have hcr' : (cross G L0 H0 : ℚ) / ((k : ℚ) - 1) ≤ (#L0 + #H0) * (2 / ((k : ℚ) - 1)) := by
    rw [div_le_iff₀ hK1, mul_assoc, div_mul_cancel₀ _ hK1.ne']; linarith
  have hds : ∑ v : V, (nb G v univ : ℚ) = (dsum G univ : ℚ) := by
    unfold dsum; push_cast; rfl
  rw [hds] at hsum
  have hbig := hG.big
  unfold pot at hbig
  rw [card_univ] at hbig
  have hq : ((Fintype.card V : ℚ)) * ((k : ℚ) - (2 / ((k : ℚ) - 1))) ≤ dsum G univ := by linarith
  have hq2 : ((Fintype.card V : ℚ)) * ((k : ℚ) - (2 / ((k : ℚ) - 1))) * ((k : ℚ) - 1) =
      ((k : ℚ) - 2) * ((k : ℚ) + 1) * Fintype.card V := by
    field_simp; ring
  have hq3 : ((k : ℚ) - 2) * ((k : ℚ) + 1) * Fintype.card V ≤ (dsum G univ : ℚ) * ((k : ℚ) - 1) := by
    rw [← hq2]; exact mul_le_mul_of_nonneg_right hq hK1.le
  have hz : ((k : ℤ) - 2) * ((k : ℤ) + 1) * (Fintype.card V : ℤ) ≤ (dsum G univ : ℤ) * ((k : ℤ) - 1) := by
    exact_mod_cast hq3
  unfold cA thr at hbig
  have : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 3) := by
    have : (6 : ℤ) ≤ k := by exact_mod_cast hk6
    nlinarith
  linarith

end KYGeneral
