/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Basic

/-!
# Foundations: colouring extensions, critical graphs and the induction

* free colours and one-vertex extensions of colourings;
* in a `k`-vertex-critical graph every degree is at least `k-1`, and every edge cut has at least
  `k-1` edges (via Hall's theorem: the colours of one side can be permuted);
* `small_of`: the minimality of the counterexample gives the hypothesis `Small`;
* `main_induction`: if no minimal counterexample exists, every `k`-vertex-critical graph has
  potential at most `k(k-3)`.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type*}

/-! ### Free colours -/

lemma exists_free_color {c : ℕ} (φ : V → Fin c) (T : Finset V) (h : #T < c) :
    ∃ col : Fin c, ∀ w ∈ T, φ w ≠ col := by
  have hcard : #(T.image φ) < #(univ : Finset (Fin c)) := by
    rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_image_le h
  obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨col, fun w hw he => hcol (mem_image.2 ⟨w, hw, he⟩)⟩

lemma exists_free_color' {c : ℕ} (φ : V → Fin c) (T : Finset V) (X : Finset (Fin c))
    (h : #T + #X < c) : ∃ col : Fin c, col ∉ X ∧ ∀ w ∈ T, φ w ≠ col := by
  have hcard : #(T.image φ ∪ X) < #(univ : Finset (Fin c)) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) h
  obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨col, fun hX => hcol (mem_union_right _ hX), fun w hw he => hcol ?_⟩
  exact mem_union_left _ (mem_image.2 ⟨w, hw, he⟩)

/-- Extending a proper colouring to one more vertex. -/
lemma PropCol.insert (G : SimpleGraph V) {c : ℕ} {φ : V → Fin c} {S : Finset V} (h : PropCol G φ S)
    (v : V) (col : Fin c) (hcol : ∀ w ∈ S, G.Adj v w → φ w ≠ col) :
    PropCol G (Function.update φ v col) (insert v S) := by
  intro a ha b hb hab
  rcases eq_or_ne a v with rfl | hav <;> rcases eq_or_ne b a with rfl | hba
  · exact absurd hab G.irrefl
  · have hb' : b ∈ S := by
      rcases mem_insert.1 hb with h' | h'
      · exact absurd h' hba
      · exact h'
    rw [Function.update_self, Function.update_of_ne hba]
    exact (hcol b hb' hab).symm
  · exact absurd hab G.irrefl
  · have ha' : a ∈ S := by
      rcases mem_insert.1 ha with h' | h'
      · exact absurd h' hav
      · exact h'
    rw [Function.update_of_ne hav]
    rcases eq_or_ne b v with rfl | hbv
    · rw [Function.update_self]; exact hcol a ha' hab.symm
    · have hb' : b ∈ S := by
        rcases mem_insert.1 hb with h' | h'
        · exact absurd h' hbv
        · exact h'
      rw [Function.update_of_ne hbv]
      exact h a ha' b hb' hab

/-! ### Degrees and edge cuts of vertex-critical graphs -/

section Crit

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

lemma VCrit.not_propCol (h : VCrit k G) (φ : V → Fin (k - 1)) : ¬ PropCol G φ univ :=
  fun hφ => h.1 ((colorable_iff G).2 ⟨φ, hφ⟩)

lemma VCrit.propCol (h : VCrit k G) (hk : 2 ≤ k) {S : Finset V} (hS : S ≠ univ) :
    ∃ φ : V → Fin (k - 1), PropCol G φ S :=
  (colorable_induce_iff G (by omega) S).1 (h.2 S hS)

lemma VCrit.nb_ge (h : VCrit k G) (hk : 2 ≤ k) (v : V) : k - 1 ≤ nb G v univ := by
  by_contra hlt
  push Not at hlt
  have hne : univ.erase v ≠ univ := fun he => by
    have := mem_univ v; rw [← he] at this; exact notMem_erase v _ this
  obtain ⟨φ, hφ⟩ := h.propCol hk hne
  obtain ⟨col, hcol⟩ := exists_free_color φ ((univ.erase v).filter (G.Adj v)) (by
    calc #((univ.erase v).filter (G.Adj v)) = nb G v (univ.erase v) := (nb_eq_card _ _ _).symm
      _ = nb G v univ := nb_erase_self _ _ _
      _ < k - 1 := hlt)
  apply h.not_propCol (Function.update φ v col)
  have := hφ.insert G v col (fun w hw hvw => hcol w (mem_filter.2 ⟨hw, hvw⟩))
  rwa [insert_erase (mem_univ v)] at this

lemma VCrit.degree_ge (h : VCrit k G) (hk : 2 ≤ k) (v : V) : k - 1 ≤ G.degree v := by
  rw [← nb_univ]; exact h.nb_ge hk v

/-- A `k`-vertex-critical graph with potential `> k(k-3)` has at least `k+1` vertices. -/
lemma VCrit.card_ge (h : VCrit k G) (hk : 4 ≤ k) (hpot : thr k < pot k G univ) :
    k + 1 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge (Fintype.card V) k with hc | hc
  · -- at most `k - 1` vertices: an injective colouring
    let e := Fintype.equivFin V
    apply h.not_propCol (fun v => Fin.castLE (by omega) (e v))
    intro u _ v _ huv he
    exact G.ne_of_adj huv (e.injective (Fin.castLE_injective _ he))
  · have hck : Fintype.card V = k := by omega
    -- not a clique, by the potential
    have hnc : ¬ G.IsClique ((univ : Finset V) : Set V) := by
      intro hcl
      rw [pot_of_isClique G hcl, card_univ, hck] at hpot
      unfold thr cA at hpot
      nlinarith
    obtain ⟨x, y, hxy, hadj⟩ : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hcon
      push Not at hcon
      exact hnc fun a _ b _ hab => hcon a b hab
    have hcard : #(univ.erase y) = k - 1 := by rw [card_erase_of_mem (mem_univ y)]; simp [hck]
    let e := (univ.erase y).equivFin
    let ψ : V → Fin (k - 1) := fun v =>
      if hv : v ∈ univ.erase y then Fin.cast hcard (e ⟨v, hv⟩)
      else Fin.cast hcard (e ⟨x, mem_erase.2 ⟨hxy, mem_univ x⟩⟩)
    have hψ : ∀ v (hv : v ≠ y), ψ v = Fin.cast hcard (e ⟨v, mem_erase.2 ⟨hv, mem_univ v⟩⟩) := by
      intro v hv
      simp only [ψ, mem_erase.2 ⟨hv, mem_univ v⟩, ↓reduceDIte]
    have hψy : ψ y = ψ x := by
      simp only [ψ, notMem_erase, ↓reduceDIte, mem_erase.2 ⟨hxy, mem_univ x⟩]
    apply h.not_propCol ψ
    intro u _ v _ huv he
    have key : ∀ a b, a ≠ y → b ≠ y → ψ a = ψ b → a = b := by
      intro a b ha hb hab
      rw [hψ a ha, hψ b hb] at hab
      have := e.injective (Fin.cast_injective _ hab)
      exact congrArg Subtype.val this
    rcases eq_or_ne u y with rfl | hu <;> rcases eq_or_ne v u with hvu | hvu
    · exact G.ne_of_adj huv hvu.symm
    · have hv : v ≠ u := hvu
      rw [hψy] at he
      have := key x v hxy hv he
      subst this; exact hadj huv.symm
    · exact G.ne_of_adj huv hvu.symm
    · rcases eq_or_ne v y with rfl | hv
      · rw [hψy] at he
        have := key u x hu hxy he
        subst this; exact hadj huv
      · exact G.ne_of_adj huv (key u v hu hv he)

/-- Elementary inequality used in the edge-cut lemma. -/
lemma hall_arith {s m c : ℕ} (h1 : 1 ≤ s) (hsc : s ≤ c) (h : s * m + 1 ≤ c) : m + s ≤ c := by
  by_contra hc
  push Not at hc
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have h2 : (0 : ℤ) ≤ ((s : ℤ) - 1) * ((m : ℤ) - 1) :=
    mul_nonneg (by have : (1 : ℤ) ≤ s := by exact_mod_cast h1
                   linarith) (by have : (1 : ℤ) ≤ m := by exact_mod_cast hm
                                 linarith)
  have h3 : (s : ℤ) * m + 1 ≤ c := by exact_mod_cast h
  have h4 : (c : ℤ) < m + s := by exact_mod_cast hc
  nlinarith

/-- **Edge cuts.** In a `k`-vertex-critical graph every edge cut has at least `k-1` edges. -/
lemma VCrit.cross_ge (h : VCrit k G) (hk : 2 ≤ k) {R : Finset V} (hR : R.Nonempty)
    (hR' : R ≠ univ) : k - 1 ≤ cross G R Rᶜ := by
  by_contra hlt
  push Not at hlt
  set c := k - 1 with hc
  obtain ⟨φ1, h1⟩ := h.propCol hk hR'
  have hRc : Rᶜ ≠ univ := by
    obtain ⟨r, hr⟩ := hR
    intro he; have := mem_univ r; rw [← he, mem_compl] at this; exact this hr
  obtain ⟨φ2, h2⟩ := h.propCol hk hRc
  -- pairs of the cut
  let P : Finset (V × V) := (R ×ˢ Rᶜ).filter fun p => G.Adj p.1 p.2
  have hP : #P = cross G R Rᶜ := by
    simp only [P, cross, nb, card_filter, sum_product]
  let F : Fin c → Finset (Fin c) := fun j => (P.filter fun p => φ2 p.2 = j).image fun p => φ1 p.1
  have hF : ∑ j, #(F j) ≤ c - 1 := by
    calc ∑ j, #(F j) ≤ ∑ j, #(P.filter fun p => φ2 p.2 = j) := sum_le_sum fun j _ => card_image_le
      _ = #P := (card_eq_sum_card_fiberwise (fun p _ => mem_univ (φ2 p.2))).symm
      _ ≤ c - 1 := by omega
  have hall : ∀ s : Finset (Fin c), #s ≤ #(s.biUnion fun j => univ \ F j) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j0, hj0, hmin⟩ := exists_min_image s (fun j => #(F j)) hs
    have hsub : univ \ s.biUnion (fun j => univ \ F j) ⊆ F j0 := by
      intro col hcol
      by_contra hn
      exact (mem_sdiff.1 hcol).2 (mem_biUnion.2 ⟨j0, hj0, mem_sdiff.2 ⟨mem_univ _, hn⟩⟩)
    have h3 := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h3
    have h4 : #s * #(F j0) ≤ c - 1 := by
      calc #s * #(F j0) = ∑ _j ∈ s, #(F j0) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ s, #(F j) := sum_le_sum fun j hj => hmin j hj
        _ ≤ ∑ j, #(F j) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ ≤ c - 1 := hF
    have hc1 : 1 ≤ c := by omega
    have hsc : #s ≤ c := by simpa using card_le_univ s
    have h5 := hall_arith (card_pos.2 hs) hsc (show #s * #(F j0) + 1 ≤ c by omega)
    have h6 : #(s.biUnion fun j => univ \ F j) ≤ c := by
      calc _ ≤ #(univ : Finset (Fin c)) := card_le_card (subset_univ _)
        _ = c := by simp
    omega
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  apply h.not_propCol (fun v => if v ∈ R then φ1 v else f (φ2 v))
  intro u _ v _ huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, ↓reduceIte]
  · exact h1 u hu v hv huv
  · intro he
    have := (mem_sdiff.1 (hf (φ2 v))).2
    apply this
    rw [← he]
    exact mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hu, mem_compl.2 hv⟩, huv⟩,
      rfl⟩, rfl⟩
  · intro he
    have := (mem_sdiff.1 (hf (φ2 u))).2
    apply this
    rw [he]
    exact mem_image.2 ⟨(v, u), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hv, mem_compl.2 hu⟩,
      huv.symm⟩, rfl⟩, rfl⟩
  · intro he
    exact h2 u (mem_compl.2 hu) v (mem_compl.2 hv) huv (hfinj he)

end Crit

/-! ### Passing to induced subgraphs -/

section Induce

variable {W : Type} [Fintype W]

lemma sum_subtype_coe (S : Finset W) (g : W → ℕ) :
    ∑ w : ↥(S : Set W), g w.1 = ∑ w ∈ S, g w :=
  (sum_subtype S (p := fun x => x ∈ (S : Set W)) (fun _ => Iff.rfl) g).symm

lemma nb_induce (H : SimpleGraph W) (S : Finset W) (v : ↥(S : Set W)) :
    nb (H.induce (S : Set W)) v univ = nb H v.1 S := by
  unfold nb
  rw [← sum_subtype_coe S (fun w => if H.Adj v.1 w then 1 else 0)]
  rfl

lemma dsum_induce (H : SimpleGraph W) (S : Finset W) :
    dsum (H.induce (S : Set W)) univ = dsum H S := by
  unfold dsum
  simp only [nb_induce]
  exact sum_subtype_coe S (fun w => nb H w S)

lemma card_univ_induce (S : Finset W) : #(univ : Finset ↥(S : Set W)) = #S := by
  have := sum_subtype_coe S (fun _ => 1)
  simpa using this

lemma pot_induce {k : ℕ} (H : SimpleGraph W) (S : Finset W) :
    pot k (H.induce (S : Set W)) univ = pot k H S := by
  rw [pot, pot, dsum_induce, card_univ_induce]

lemma twins_le_induce (H : SimpleGraph W) (S : Finset W) (h : dsum H univ ≤ dsum H S) :
    twins H ≤ twins (H.induce (S : Set W)) := by
  have hall : ∀ u v, H.Adj u v → u ∈ S ∧ v ∈ S := by
    intro u v huv
    have hsub : ((S ×ˢ S).filter fun p => H.Adj p.1 p.2) ⊆
        ((univ ×ˢ univ).filter fun p => H.Adj p.1 p.2) :=
      filter_subset_filter _ (product_subset_product (subset_univ _) (subset_univ _))
    have heq := eq_of_subset_of_card_le hsub (by rw [← dsum_eq_card_pairs, ← dsum_eq_card_pairs]
                                                 exact h)
    have hmem : (u, v) ∈ (univ ×ˢ univ).filter fun p : W × W => H.Adj p.1 p.2 := by simp [huv]
    rw [← heq] at hmem
    simp only [mem_filter, mem_product] at hmem
    exact hmem.1
  unfold twins
  calc #(univ.filter fun p : W × W => IsTwin H p.1 p.2)
      ≤ #((univ.filter fun q : ↥(S : Set W) × ↥(S : Set W) =>
            IsTwin (H.induce (S : Set W)) q.1 q.2).image fun q => (q.1.1, q.2.1)) := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        obtain ⟨hu, hv⟩ := hall _ _ hp.adj
        refine mem_image.2 ⟨(⟨p.1, hu⟩, ⟨p.2, hv⟩), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun he => hp.1 (congrArg Subtype.val he), fun w => ?_⟩
        simp only [SimpleGraph.comap_adj, SimpleGraph.induce_adj, Function.Embedding.subtype_apply,
          Subtype.ext_iff]
        exact hp.2 w.1
    _ ≤ _ := card_image_le

/-- **Minimality gives `Small`.** -/
theorem small_of {k N : ℕ} (hk : 2 ≤ k)
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), mu H < N → VCrit k H →
      pot k H univ ≤ thr k) : Small k N := by
  intro W _ H hmu hcol
  have hex : ∃ n, ∃ S : Finset W, #S = n ∧ ¬ (H.induce (S : Set W)).Colorable (k - 1) := by
    refine ⟨_, univ, rfl, fun hc => hcol ?_⟩
    obtain ⟨φ, hφ⟩ := (colorable_induce_iff H (by omega) univ).1 hc
    exact (colorable_iff H).2 ⟨φ, hφ⟩
  obtain ⟨S, hSn, hS⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset W, #T < #S → ∃ φ : W → Fin (k - 1), PropCol H φ T := by
    intro T hT
    by_contra hc
    exact Nat.find_min hex (hSn ▸ hT) ⟨T, rfl, fun hc' =>
      hc ((colorable_induce_iff H (by omega) T).1 hc')⟩
  have hcrit : VCrit k (H.induce (S : Set W)) := by
    refine ⟨hS, fun T hT => ?_⟩
    have hlt : #(T.map (Function.Embedding.subtype _)) < #S := by
      rw [card_map, ← card_univ_induce S]
      exact card_lt_card (ssubset_univ_iff.2 hT)
    obtain ⟨φ, hφ⟩ := hmin _ hlt
    refine (colorable_induce_iff _ (by omega) T).2 ⟨fun v => φ v.1, ?_⟩
    intro u hu v hv huv
    apply hφ u.1 (mem_map_of_mem _ hu) v.1 (mem_map_of_mem _ hv)
    simpa using huv
  have hmu' : mu (H.induce (S : Set W)) ≤ mu H := by
    apply mu_le
    rw [dsum_induce]
    rcases lt_or_eq_of_le (dsum_mono H (subset_univ S)) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, twins_le_induce H S heq.ge⟩
  have hpot := ih _ (H.induce (S : Set W)) (lt_of_le_of_lt hmu' hmu) hcrit
  rw [pot_induce] at hpot
  refine ⟨S, hpot, hS, fun v hv => ?_⟩
  have := hcrit.nb_ge hk ⟨v, hv⟩
  rwa [nb_induce] at this

end Induce

/-- **The induction.** If there is no minimal counterexample, every `k`-vertex-critical graph has
potential at most `k(k-3)`. -/
theorem main_induction {k : ℕ} (hk : 4 ≤ k)
    (step : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), MinCx k G → False) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), VCrit k G → pot k G univ ≤ thr k := by
  suffices h : ∀ N, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), mu G = N → VCrit k G →
      pot k G univ ≤ thr k from fun V _ G hG => h _ V G rfl hG
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ G hN hG
  by_contra hbig
  push Not at hbig
  exact step V G ⟨hk, hG, hbig,
    small_of (by omega) fun W _ H hH hcrit => ih _ (hN ▸ hH) W H rfl hcrit⟩

end KYGeneral
