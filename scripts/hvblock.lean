  have hout1 : ∀ v, out v ≤ nb G v univ := by
    intro v
    simp only [out, τ]
    rw [← card_filter, nb_eq_card]
    apply card_le_card
    intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨mem_univ _, hw.2.1⟩
  have hout0 : ∀ v, (v ∈ H5 ∨ nb G v univ < 5) → out v = 0 := by
    intro v hv
    simp only [out, τ]
    refine sum_eq_zero fun w _ => if_neg ?_
    rintro ⟨-, h1, h2⟩
    rcases hv with hv | hv
    · exact h1 hv
    · omega
