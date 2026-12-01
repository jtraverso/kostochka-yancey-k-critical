/-- Hall's theorem with capacities `d_A(b) - 2`. -/
lemma exists_assign (A B : Finset V) (r : ℕ) (hr : 1 ≤ r) (hA : ∀ a ∈ A, r ≤ nb G a B)
    (hB : ∀ b ∈ B, nb G b A ≤ r * (nb G b A - 2)) :
    ∃ m : V → V, (∀ a ∈ A, m a ∈ B ∧ G.Adj a (m a)) ∧
      ∀ b ∈ B, #(A.filter (m · = b)) ≤ nb G b A - 2 := by
  set N := Fintype.card V
  let t : ↥A → Finset (V × ℕ) := fun a =>
    ((B.filter (G.Adj a.1)) ×ˢ range N).filter fun q => q.2 + 2 < nb G q.1 A
  have hcap : ∀ b, #((range N).filter fun j => j + 2 < nb G b A) = nb G b A - 2 := by
    intro b
    have : (range N).filter (fun j => j + 2 < nb G b A) = range (nb G b A - 2) := by
      ext j
      simp only [mem_filter, mem_range]
      have := (nb_le_card G b A).trans (card_le_univ A)
      omega
    rw [this, card_range]
  have hall : ∀ s : Finset ↥A, #s ≤ #(s.biUnion t) := by
    intro s
    set sA := s.map (Function.Embedding.subtype _)
    have hsA : sA ⊆ A := by
      intro a ha
      obtain ⟨a', -, rfl⟩ := mem_map.1 ha
      exact a'.2
    set NB := B.filter fun b => ∃ a ∈ sA, G.Adj a b
    have hsub : (NB ×ˢ range N).filter (fun q => q.2 + 2 < nb G q.1 A) ⊆ s.biUnion t := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
      obtain ⟨hb, hj⟩ := mem_product.1 hq1
      obtain ⟨hbB, a, ha, hab⟩ := mem_filter.1 hb
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      exact mem_biUnion.2 ⟨a', ha', mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨hbB, hab⟩, hj⟩, hq2⟩⟩
    have hcard : #((NB ×ˢ range N).filter (fun q => q.2 + 2 < nb G q.1 A)) =
        ∑ b ∈ NB, (nb G b A - 2) := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun b _ => by rw [← card_filter, hcap]
    have hnbNB : ∀ a ∈ sA, nb G a NB = nb G a B := by
      intro a ha
      rw [nb_eq_card, nb_eq_card]
      congr 1
      ext w
      simp only [NB, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, a, ha, h.2⟩, h.2⟩⟩
    have key : r * #s ≤ r * ∑ b ∈ NB, (nb G b A - 2) := by
      calc r * #s = r * #sA := by rw [card_map]
        _ = ∑ _a ∈ sA, r := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ sA, nb G a NB := sum_le_sum fun a ha => (hnbNB a ha).symm ▸ hA a (hsA ha)
        _ = cross G sA NB := rfl
        _ = cross G NB sA := cross_comm G _ _
        _ ≤ ∑ b ∈ NB, nb G b A := sum_le_sum fun b _ => nb_mono G b hsA
        _ ≤ ∑ b ∈ NB, r * (nb G b A - 2) :=
            sum_le_sum fun b hb => hB b (mem_filter.1 hb).1
        _ = r * ∑ b ∈ NB, (nb G b A - 2) := by rw [mul_sum]
    have := Nat.le_of_mul_le_mul_left key (by omega)
    rw [← hcard] at this
    exact this.trans (card_le_card hsub)
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfmem : ∀ (a : V) (ha : a ∈ A), (f ⟨a, ha⟩).1 ∈ B ∧ G.Adj a (f ⟨a, ha⟩).1 ∧
      (f ⟨a, ha⟩).2 + 2 < nb G (f ⟨a, ha⟩).1 A := by
    intro a ha
    have := hf ⟨a, ha⟩
    simp only [t, mem_filter, mem_product] at this
    exact ⟨this.1.1.1, this.1.1.2, this.2⟩
  refine ⟨fun v => if h : v ∈ A then (f ⟨v, h⟩).1 else v, ?_, ?_⟩
  · intro a ha
    simp only [ha, ↓reduceDIte]
    exact ⟨(hfmem a ha).1, (hfmem a ha).2.1⟩
  · intro b _
    have := card_le_card_of_injOn (s := A.filter fun a => (if h : a ∈ A then (f ⟨a, h⟩).1 else a) = b)
      (t := range (nb G b A - 2)) (fun a => if h : a ∈ A then (f ⟨a, h⟩).2 else 0)
      (by
        intro a ha
        obtain ⟨haA, hab⟩ := mem_filter.1 ha
        simp only [haA, ↓reduceDIte] at hab ⊢
        have := (hfmem a haA).2.2
        rw [hab] at this
        exact mem_range.2 (by omega))
      (by
        intro a1 h1 a2 h2 he
        obtain ⟨h1A, h1b⟩ := mem_filter.1 (mem_coe.1 h1)
        obtain ⟨h2A, h2b⟩ := mem_filter.1 (mem_coe.1 h2)
        simp only [h1A, h2A, ↓reduceDIte] at h1b h2b he
        have : f ⟨a1, h1A⟩ = f ⟨a2, h2A⟩ := Prod.ext (h1b.trans h2b.symm) he
        exact congrArg Subtype.val (hfinj this))
    rwa [card_range] at this

/-- **Lemma 10 (i)**, contrapositive form: some vertex of `G(A, B)` has degree at most `2`. -/
theorem lemma10_i (hk : 2 ≤ k) (hcrit : VCrit k G) {A B : Finset V} (hAB : Disjoint A B)
    (hne : (A ∪ B).Nonempty) (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hA : ∀ a ∈ A, nb G a univ = k - 1) (hB : ∀ b ∈ B, nb G b univ = k) :
    (∃ a ∈ A, nb G a B ≤ 2) ∨ (∃ b ∈ B, nb G b A ≤ 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨m, hm1, hm2⟩ := exists_assign (G := G) A B 3 (by norm_num) (fun a ha => h1 a ha)
    (fun b hb => by have := h2 b hb; omega)
  exact lemma10_core hk hcrit hAB hne hAind hA hB m hm1 fun b hb => by
    have := hm2 b hb; have := h2 b hb; omega

/-- **Lemma 10 (ii)**, contrapositive form. -/
theorem lemma10_ii (hk : 2 ≤ k) (hcrit : VCrit k G) {A B : Finset V} (hAB : Disjoint A B)
    (hne : (A ∪ B).Nonempty) (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hA : ∀ a ∈ A, nb G a univ = k - 1) (hB : ∀ b ∈ B, nb G b univ = k) :
    (∃ a ∈ A, nb G a B ≤ 1) ∨ (∃ b ∈ B, nb G b A ≤ 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨m, hm1, hm2⟩ := exists_assign (G := G) A B 2 (by norm_num) (fun a ha => h1 a ha)
    (fun b hb => by have := h2 b hb; omega)
  exact lemma10_core hk hcrit hAB hne hAind hA hB m hm1 fun b hb => by
    have := hm2 b hb; have := h2 b hb; omega

lemma cross_insert_left (a : V) {A : Finset V} (ha : a ∉ A) (B : Finset V) :
    cross G (insert a A) B = nb G a B + cross G A B := by
  unfold cross; rw [sum_insert ha]

/-- **Corollary 11 (i).** -/
theorem cor11_i (hk : 2 ≤ k) (hcrit : VCrit k G) : ∀ n, ∀ A B : Finset V, #A + #B = n →
    Disjoint A B → (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ a ∈ A, nb G a univ = k - 1) →
    (∀ b ∈ B, nb G b univ = k) → 3 ≤ n → cross G A B + 4 ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB hAind hA hB h3
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · have := cross_le G A B
    have : #A * #B ≤ 2 := by
      have hn3 : #A + #B = 3 := by omega
      rcases Nat.lt_or_ge #A 1 with h | h
      · rw [show #A = 0 by omega]; simp
      rcases Nat.lt_or_ge #A 2 with h' | h'
      · rw [show #A = 1 by omega, show #B = 2 by omega]
      rcases Nat.lt_or_ge #A 3 with h'' | h''
      · rw [show #A = 2 by omega, show #B = 1 by omega]
      · rw [show #B = 0 by omega]; simp
    omega
  have hne : (A ∪ B).Nonempty := by
    rw [← card_pos, card_union_of_disjoint hAB]; omega
  rcases lemma10_i hk hcrit hAB hne hAind hA hB with ⟨a, ha, hab⟩ | ⟨b, hb, hba⟩
  · have hA' := card_erase_of_mem ha
    have := ih (n - 1) (by omega) (A.erase a) B (by omega)
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB (by omega)
    have hc := cross_insert_left (G := G) a (notMem_erase a A) B
    rw [insert_erase ha] at hc
    omega
  · have hB' := card_erase_of_mem hb
    have := ih (n - 1) (by omega) A (B.erase b) (by omega)
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) (by omega)
    have hc := cross_insert_left (G := G) b (notMem_erase b B) A
    rw [insert_erase hb] at hc
    rw [cross_comm G A B, hc, cross_comm]
    omega

/-- **Corollary 11 (ii).** -/
theorem cor11_ii (hk : 2 ≤ k) (hcrit : VCrit k G) : ∀ n, ∀ A B : Finset V, #A + #B = n →
    Disjoint A B → (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ a ∈ A, nb G a univ = k - 1) →
    (∀ b ∈ B, nb G b univ = k) → 3 ≤ n → cross G A B + 3 ≤ #A + 3 * #B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB hAind hA hB h3
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · have := cross_le G A B
    have hn3 : #A + #B = 3 := by omega
    rcases Nat.lt_or_ge #A 1 with h | h
    · rw [show #A = 0 by omega] at this ⊢; simp at this; omega
    rcases Nat.lt_or_ge #A 2 with h' | h'
    · rw [show #A = 1 by omega, show #B = 2 by omega] at this ⊢; omega
    rcases Nat.lt_or_ge #A 3 with h'' | h''
    · rw [show #A = 2 by omega, show #B = 1 by omega] at this ⊢; omega
    · rw [show #B = 0 by omega] at this ⊢; simp at this; omega
  have hne : (A ∪ B).Nonempty := by
    rw [← card_pos, card_union_of_disjoint hAB]; omega
  rcases lemma10_ii hk hcrit hAB hne hAind hA hB with ⟨a, ha, hab⟩ | ⟨b, hb, hba⟩
  · have hA' := card_erase_of_mem ha
    have := ih (n - 1) (by omega) (A.erase a) B (by omega)
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB (by omega)
    have hc := cross_insert_left (G := G) a (notMem_erase a A) B
    rw [insert_erase ha] at hc
    omega
  · have hB' := card_erase_of_mem hb
    have := ih (n - 1) (by omega) A (B.erase b) (by omega)
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) (by omega)
    have hc := cross_insert_left (G := G) b (notMem_erase b B) A
    rw [insert_erase hb] at hc
    rw [cross_comm G A B, hc, cross_comm]
    omega

end L10

end KYGeneral
