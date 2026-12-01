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
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hv2v, fun h => hzC (h ▸ hvC)⟩),
      card_pair (fun h => hzC (h ▸ hv2C)), ← nb_eq_card] at this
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
    exact (hs2.adj_iff (fun h => hwC (h ▸ hvC)) (fun h => hwC (h ▸ hv2C))).2 hvw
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
      (fun h => hyS (h ▸ hs)) (fun h => hyS (h ▸ ht))
      (fun h => huS (h ▸ hs)) (fun h => huS (h ▸ ht))).1 hst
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
