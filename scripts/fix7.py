p = r'C:\lean\ky_general\KYGeneral\Claim15.lean'
s = open(p, encoding='utf-8').read()
# adjacency lemmas
s = s.replace("""/-- Number of pairs `(a, i) ∈ A × B`""", """lemma Y_adj_ll (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a b : V) :
    (Ygraph G R φ).Adj (.inl a) (.inl b) ↔ a ∉ R ∧ b ∉ R ∧ G.Adj a b := Iff.rfl

lemma Y_adj_rr (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (i j : Fin c) :
    (Ygraph G R φ).Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl

lemma Y_adj_lr (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a : V) (i : Fin c) :
    (Ygraph G R φ).Adj (.inl a) (.inr i) ↔ a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i := Iff.rfl

lemma Y_adj_rl (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a : V) (i : Fin c) :
    (Ygraph G R φ).Adj (.inr i) (.inl a) ↔ a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i := Iff.rfl

/-- Number of pairs `(a, i) ∈ A × B`""", 1)
s = s.replace("""    intro b hb
    simp only [Function.comp, Ygraph]
    exact ⟨fun h => h.2.2, fun h => ⟨ha, disjoint_left.1 hA hb, h⟩⟩
  · congr 1
    apply filter_congr
    intro i _
    simp only [Function.comp, Ygraph]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩""", """    intro b hb
    rw [Function.comp_apply, Y_adj_ll]
    exact ⟨fun h => h.2.2, fun h => ⟨ha, disjoint_left.1 hA hb, h⟩⟩
  · congr 1
    apply filter_congr
    intro i _
    rw [Function.comp_apply, Y_adj_lr]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩""")
s = s.replace("""    intro a ha
    simp only [Function.comp, Ygraph]
    exact ⟨fun h => h.2, fun h => ⟨disjoint_left.1 hA ha, h⟩⟩
  · congr 1
    ext j
    simp only [mem_filter, mem_erase, Function.comp, Ygraph]
    tauto""", """    intro a ha
    rw [Function.comp_apply, Y_adj_rl]
    exact ⟨fun h => h.2, fun h => ⟨disjoint_left.1 hA ha, h⟩⟩
  · congr 1
    ext j
    rw [mem_filter, mem_erase, Function.comp_apply, Y_adj_rr]
    exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩""")
s = s.replace("""  rw [pot, dsum_Y G R φ hA B, card_disjSum, pot, potK]
  push_cast [natCast_mul_pred]
  rw [natCast_mul_pred]
  ring""", """  have hB := natCast_mul_pred #B
  rw [pot, dsum_Y G R φ hA B, card_disjSum, pot, potK]
  push_cast at hB ⊢
  rw [hB]
  ring""")
s = s.replace("""    have hiso : ∀ x ∈ (univ : Finset (V ⊕ Fin (k - 1))) \ ((Rᶜ).disjSum univ),
        nb Y x univ = 0 := by
      intro x hx
      rcases x with a | i
      · have ha : a ∈ R := by simpa using hx
        unfold nb
        refine sum_eq_zero fun y _ => if_neg ?_
        rcases y with b | j <;> simp [Y, Ygraph, ha]
      · simp at hx
    rw [dsum_eq_of_isolated Y (subset_univ _) hiso, dsum_Y G R φ disjoint_compl_left]""",
"""    have hiso : dsum Y univ = dsum Y ((Rᶜ).disjSum univ) := by
      apply dsum_eq_of_isolated Y (subset_univ _)
      intro x hx
      rcases x with a | i
      · have ha : a ∈ R := by simpa using hx
        unfold nb
        refine sum_eq_zero fun y _ => if_neg ?_
        rcases y with b | j
        · rw [Y_adj_ll]; exact fun h => h.1 ha
        · rw [Y_adj_lr]; exact fun h => h.1 ha
      · simp at hx
    rw [hiso, dsum_Y G R φ disjoint_compl_left]""")
s = s.replace("""    have h3 := potK_ge_cA (k := k) (by omega) (j := #R0) (by exact_mod_cast (by omega : 1 ≤ #R0))
      (by have : (#R0 : ℤ) ≤ (k : ℤ) - 1 := by
            have : #R0 ≤ k - 1 := by omega
            exact_mod_cast (by omega : #R0 + 1 ≤ k)
          linarith)
""", "")
open(p, 'w', encoding='utf-8').write(s)
