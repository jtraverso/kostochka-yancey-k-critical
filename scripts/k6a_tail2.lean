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
