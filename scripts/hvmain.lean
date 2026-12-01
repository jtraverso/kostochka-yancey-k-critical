  -- the per-vertex inequality
  have hv : ∀ v, 27 + 3 * (if v ∈ H5 then 1 else 0) + (if v ∈ L5 then 1 else 0) + out v ≤
      6 * nb G v univ + inn v + (if v ∈ L5 then nb G v H5 else 0) := by
    intro v
    have ho1 := hout1 v
    by_cases hvH : v ∈ H5
    · have hvL : v ∉ L5 := disjoint_right.1 hHL hvH
      rw [if_pos hvH, if_neg hvL, if_neg hvL, hout0 v (Or.inl hvH)]
      have := (mem_filter.1 hvH).2.1
      omega
    by_cases hvL : v ∈ L5
    · rw [if_neg hvH, if_pos hvL, if_pos hvL]
      have hv4 := (mem_filter.1 hvL).2.1
      have hvK := (mem_filter.1 hvL).2.2
      have ho0 : out v = 0 := hout0 v (Or.inr (by omega))
      -- all neighbours have degree `≥ 5`
      have hS : ∀ u ∈ (univ.filter (G.Adj v)) \ H5, G.Adj u v ∧ u ∉ H5 ∧ 5 ≤ nb G u univ := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
        have huv : G.Adj v u := (mem_filter.1 hu1).2
        refine ⟨huv.symm, hu2, ?_⟩
        by_contra hlo
        exact hvK (hG.claim25b huv hv4 (by have := hdeg u; omega))
      have h1 := hin_ge v _ hS
      have h2 : #((univ.filter (G.Adj v)) \ H5) + nb G v H5 = 4 := by
        have : #((univ.filter (G.Adj v)) \ H5) = nb G v H5ᶜ := by
          rw [nb_eq_card]; congr 1; ext u; simp [and_comm]
        rw [this, add_comm, ← nb_univ_split, hv4]
      omega
    · rw [if_neg hvH, if_neg hvL, if_neg hvL]
      rcases Nat.lt_or_ge (nb G v univ) 6 with h6 | h6
      · rcases Nat.lt_or_ge (nb G v univ) 5 with h5 | h5
        · -- degree 4, in a `K₄`
          have hv4 : nb G v univ = 4 := by have := hdeg v; omega
          have hvK : InK 5 G v := by
            by_contra h; exact hvL (mem_filter.2 ⟨mem_univ _, hv4, h⟩)
          obtain ⟨X, hX, hvX⟩ := hvK
          have h1 := hin_ge v _ (hgive v X hX hvX)
          have h2 := (hclq v X hX hvX).2 hv4
          have := hout0 v (Or.inr h5)
          omega
        · -- degree 5, in a `K₄`
          have hv5 : nb G v univ = 5 := by omega
          have hvK : InK 5 G v := by
            by_contra h; exact hvH (mem_filter.2 ⟨mem_univ _, hv5, h⟩)
          obtain ⟨X, hX, hvX⟩ := hvK
          have h1 := hin_ge v _ (hgive v X hX hvX)
          have h2 := (hclq v X hX hvX).1
          omega
      · omega
