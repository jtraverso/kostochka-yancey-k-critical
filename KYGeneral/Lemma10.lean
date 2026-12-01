/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Found

/-!
# Kernels, list colourings, Lemma 10 and Corollary 11

* `kernel_exists` (Lemma 9, for an independent set `I` and symmetric arcs inside `J`);
* `kernel_list_color` (Lemma 8): a kernel-perfect digraph is `L`-colourable when
  `|L(v)| ≥ 1 + d⁺(v)`;
* `lemma10_core`: in a `k`-vertex-critical graph, for disjoint `A` (independent, degrees `k-1`)
  and `B` (degrees `k`), there is no assignment `m : A → B` of neighbours with
  `|m⁻¹(b)| ≤ d_A(b) - 2`; Hall's theorem then gives Lemma 10 (i) and (ii);
* `cor11_i`, `cor11_ii` (Corollary 11).

We only need the case where `A` is the independent set.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-! ### Kernels -/

/-- `K` is a kernel of the digraph `D` restricted to `T`. -/
def IsKernel (D : V → V → Prop) (T K : Finset V) : Prop :=
  K ⊆ T ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D u v) ∧ ∀ v ∈ T, v ∉ K → ∃ u ∈ K, D v u

/-- **Lemma 9.** -/
lemma kernel_exists (I J : Finset V) (D : V → V → Prop) (hirr : ∀ u, ¬ D u u)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ D u v) (hJ : ∀ u ∈ J, ∀ v ∈ J, D u v → D v u) :
    ∀ T : Finset V, T ⊆ I ∪ J → ∃ K, IsKernel D T K := by
  suffices h : ∀ n, ∀ T : Finset V, #T = n → T ⊆ I ∪ J → ∃ K, IsKernel D T K from
    fun T hT => h _ T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT
  by_cases hall : ∀ b ∈ T, b ∉ I → ∃ a ∈ T.filter (· ∈ I), D b a
  · refine ⟨T.filter (· ∈ I), filter_subset _ _, ?_, ?_⟩
    · intro u hu v hv
      exact hI u (mem_filter.1 hu).2 v (mem_filter.1 hv).2
    · intro v hv hvK
      exact hall v hv (fun h => hvK (mem_filter.2 ⟨hv, h⟩))
  · push Not at hall
    obtain ⟨b, hbT, hbI, hb⟩ := hall
    have hbJ : b ∈ J := by
      rcases mem_union.1 (hT hbT) with h | h
      · exact absurd h hbI
      · exact h
    set T' := T.filter fun x => x ≠ b ∧ ¬ D x b
    have hlt : #T' < n := by
      rw [← hn]
      exact card_lt_card ((filter_ssubset).2 ⟨b, hbT, by simp⟩)
    obtain ⟨K', hK'1, hK'2, hK'3⟩ := ih _ hlt T' rfl ((filter_subset _ _).trans hT)
    refine ⟨insert b K', insert_subset hbT (hK'1.trans (filter_subset _ _)), ?_, ?_⟩
    · have hbx : ∀ x ∈ K', ¬ D b x := by
        intro x hx hbx
        have hxT' := hK'1 hx
        obtain ⟨hxT, hxb, hnx⟩ := mem_filter.1 hxT'
        rcases mem_union.1 (hT hxT) with hxI | hxJ
        · exact hb x (mem_filter.2 ⟨hxT, hxI⟩) hbx
        · exact hnx (hJ b hbJ x hxJ hbx)
      intro u hu v hv
      rcases mem_insert.1 hu with hub | hu' <;> rcases mem_insert.1 hv with hvb | hv'
      · rw [hub, hvb]; exact hirr _
      · rw [hub]; exact hbx v hv'
      · rw [hvb]; exact (mem_filter.1 (hK'1 hu')).2.2
      · exact hK'2 u hu' v hv'
    · intro v hv hvK
      have hvb : v ≠ b := fun h => hvK (h ▸ mem_insert_self b K')
      by_cases hvD : D v b
      · exact ⟨b, mem_insert_self b K', hvD⟩
      · have hvT' : v ∈ T' := mem_filter.2 ⟨hv, hvb, hvD⟩
        obtain ⟨u, hu, huv⟩ := hK'3 v hvT' (fun h => hvK (mem_insert_of_mem h))
        exact ⟨u, mem_insert_of_mem hu, huv⟩

/-- **Lemma 8.** -/
lemma kernel_list_color {c : ℕ} (hc : 0 < c) (D : V → V → Prop) :
    ∀ (S : Finset V), (∀ T ⊆ S, ∃ K, IsKernel D T K) → ∀ L : V → Finset (Fin c),
      (∀ v ∈ S, #(S.filter (D v)) + 1 ≤ #(L v)) →
      ∃ f : V → Fin c, (∀ v ∈ S, f v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, D u v → f u ≠ f v := by
  suffices h : ∀ n, ∀ (S : Finset V), #S = n → (∀ T ⊆ S, ∃ K, IsKernel D T K) →
      ∀ L : V → Finset (Fin c), (∀ v ∈ S, #(S.filter (D v)) + 1 ≤ #(L v)) →
      ∃ f : V → Fin c, (∀ v ∈ S, f v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, D u v → f u ≠ f v from
    fun S => h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hkp L hL
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨fun _ => ⟨0, hc⟩, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  obtain ⟨α, hα⟩ : (L v).Nonempty := card_pos.1 (by have := hL v hv; omega)
  set Sα := S.filter fun x => α ∈ L x
  obtain ⟨K, hK1, hK2, hK3⟩ := hkp Sα (filter_subset _ _)
  have hvSα : v ∈ Sα := mem_filter.2 ⟨hv, hα⟩
  have hKne : K.Nonempty := by
    by_cases hvK : v ∈ K
    · exact ⟨v, hvK⟩
    · obtain ⟨u, hu, -⟩ := hK3 v hvSα hvK; exact ⟨u, hu⟩
  have hKS : K ⊆ S := hK1.trans (filter_subset _ _)
  set S' := S \ K
  have hlt : #S' < n := by
    rw [← hn]; exact card_lt_card (sdiff_ssubset hKS hKne)
  set L' : V → Finset (Fin c) := fun y => (L y).erase α
  have hL' : ∀ y ∈ S', #(S'.filter (D y)) + 1 ≤ #(L' y) := by
    intro y hy
    obtain ⟨hyS, hyK⟩ := mem_sdiff.1 hy
    by_cases hαy : α ∈ L y
    · obtain ⟨u, huK, hyu⟩ := hK3 y (mem_filter.2 ⟨hyS, hαy⟩) hyK
      have hsub : S'.filter (D y) ⊆ (S.filter (D y)).erase u := by
        intro x hx
        obtain ⟨hxS', hxD⟩ := mem_filter.1 hx
        obtain ⟨hxS, hxK⟩ := mem_sdiff.1 hxS'
        exact mem_erase.2 ⟨fun h => hxK (h ▸ huK), mem_filter.2 ⟨hxS, hxD⟩⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.2 ⟨hKS huK, hyu⟩)] at h1
      have h2 := hL y hyS
      have h3 : #(L' y) = #(L y) - 1 := card_erase_of_mem hαy
      have h4 : 1 ≤ #(S.filter (D y)) := card_pos.2 ⟨u, mem_filter.2 ⟨hKS huK, hyu⟩⟩
      omega
    · have : L' y = L y := erase_eq_of_notMem hαy
      rw [this]
      have h5 : #(S'.filter (D y)) ≤ #(S.filter (D y)) :=
        card_le_card (filter_subset_filter (D y) sdiff_subset)
      have := hL y hyS
      omega
  obtain ⟨f', hf'1, hf'2⟩ := ih _ hlt S' rfl (fun T hT => hkp T (hT.trans sdiff_subset)) L' hL'
  refine ⟨fun y => if y ∈ K then α else f' y, ?_, ?_⟩
  · intro y hy
    by_cases hyK : y ∈ K
    · simp only [hyK, if_true]; exact (mem_filter.1 (hK1 hyK)).2
    · simp only [hyK, if_false]
      exact mem_of_mem_erase (hf'1 y (mem_sdiff.2 ⟨hy, hyK⟩))
  · intro u hu w hw huw
    by_cases huK : u ∈ K <;> by_cases hwK : w ∈ K <;> simp only [huK, hwK, if_true, if_false]
    · exact absurd huw (hK2 u huK w hwK)
    · intro h
      have := hf'1 w (mem_sdiff.2 ⟨hw, hwK⟩)
      rw [← h] at this; exact (notMem_erase α _) this
    · intro h
      have := hf'1 u (mem_sdiff.2 ⟨hu, huK⟩)
      rw [h] at this; exact (notMem_erase α _) this
    · exact hf'2 u (mem_sdiff.2 ⟨hu, huK⟩) w (mem_sdiff.2 ⟨hw, hwK⟩) huw

/-! ### Lemma 10 -/

section L10

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

lemma nb_univ_split (v : V) (S : Finset V) : nb G v univ = nb G v S + nb G v Sᶜ := by
  rw [← nb_union G v disjoint_compl_right, union_compl]

/-- The core of **Lemma 10**: no admissible assignment exists. -/
theorem lemma10_core (hk : 2 ≤ k) (hcrit : VCrit k G) {A B : Finset V} (hAB : Disjoint A B)
    (hne : (A ∪ B).Nonempty) (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hA : ∀ a ∈ A, nb G a univ = k - 1) (hB : ∀ b ∈ B, nb G b univ = k)
    (m : V → V) (hm1 : ∀ a ∈ A, m a ∈ B ∧ G.Adj a (m a))
    (hm2 : ∀ b ∈ B, #(A.filter (m · = b)) + 2 ≤ nb G b A) : False := by
  set S := A ∪ B with hS
  have hSc : Sᶜ ≠ univ := by
    obtain ⟨x, hx⟩ := hne
    intro he; have := mem_univ x; rw [← he, mem_compl] at this; exact this hx
  obtain ⟨f, hf⟩ := hcrit.propCol hk hSc
  set D : V → V → Prop := fun u v => (u ∈ B ∧ v ∈ B ∧ G.Adj u v) ∨
    (u ∈ A ∧ v ∈ B ∧ G.Adj u v ∧ m u ≠ v) ∨ (u ∈ B ∧ v ∈ A ∧ m v = u) with hD
  have hirr : ∀ u, ¬ D u u := by
    intro u h
    rcases h with h | h | h
    · exact G.irrefl h.2.2
    · exact G.irrefl h.2.2.1
    · exact disjoint_left.1 hAB h.2.1 h.1
  have hkp : ∀ T ⊆ S, ∃ K, IsKernel D T K := kernel_exists A B D hirr
    (fun u hu v hv h => by
      rcases h with h | h | h
      · exact disjoint_left.1 hAB hu h.1
      · exact disjoint_left.1 hAB hv h.2.1
      · exact disjoint_left.1 hAB hu h.1)
    (fun u hu v hv h => by
      rcases h with h | h | h
      · exact Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩
      · exact absurd hu (disjoint_left.1 hAB h.1)
      · exact absurd h.2.1 (disjoint_right.1 hAB hv))
  set L : V → Finset (Fin (k - 1)) := fun x =>
    univ.filter fun col => ∀ w ∈ Sᶜ, G.Adj x w → f w ≠ col
  have hLcard : ∀ x, k - 1 ≤ #(L x) + nb G x Sᶜ := by
    intro x
    have hsub : univ \ L x ⊆ (Sᶜ.filter (G.Adj x)).image f := by
      intro col hcol
      simp only [L, mem_sdiff, mem_univ, mem_filter, true_and] at hcol
      push Not at hcol
      obtain ⟨w, hw, hxw, hfw⟩ := hcol
      exact mem_image.2 ⟨w, mem_filter.2 ⟨hw, hxw⟩, hfw⟩
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 : #((Sᶜ.filter (G.Adj x)).image f) ≤ nb G x Sᶜ := by
      rw [nb_eq_card]; exact card_image_le
    omega
  have hLv : ∀ v ∈ S, #(S.filter (D v)) + 1 ≤ #(L v) := by
    intro v hv
    have hsplit := nb_univ_split (G := G) v S
    have hL := hLcard v
    rcases mem_union.1 hv with hvA | hvB
    · have hsub : S.filter (D v) ⊆ (S.filter (G.Adj v)).erase (m v) := by
        intro x hx
        obtain ⟨hxS, hxD⟩ := mem_filter.1 hx
        rcases hxD with h | h | h
        · exact absurd hvA (disjoint_right.1 hAB h.1)
        · exact mem_erase.2 ⟨Ne.symm h.2.2.2, mem_filter.2 ⟨hxS, h.2.2.1⟩⟩
        · exact absurd hvA (disjoint_right.1 hAB h.1)
      have hmv : m v ∈ S.filter (G.Adj v) :=
        mem_filter.2 ⟨mem_union_right _ (hm1 v hvA).1, (hm1 v hvA).2⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hmv, ← nb_eq_card] at h1
      have h2 : 1 ≤ nb G v S := by rw [nb_eq_card]; exact card_pos.2 ⟨_, hmv⟩
      have h3 := hA v hvA
      omega
    · have hsub : S.filter (D v) ⊆ B.filter (G.Adj v) ∪ A.filter (m · = v) := by
        intro x hx
        obtain ⟨hxS, hxD⟩ := mem_filter.1 hx
        rcases hxD with h | h | h
        · exact mem_union_left _ (mem_filter.2 ⟨h.2.1, h.2.2⟩)
        · exact absurd hvB (disjoint_left.1 hAB h.1)
        · exact mem_union_right _ (mem_filter.2 ⟨h.2.1, h.2.2⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [← nb_eq_card] at h1
      have h2 := hm2 v hvB
      have h3 := hB v hvB
      have h4 : nb G v S = nb G v A + nb G v B := nb_union G v hAB
      omega
  obtain ⟨g, hg1, hg2⟩ := kernel_list_color (by omega) D S hkp L (fun v hv => by convert hLv v hv)
  apply hcrit.not_propCol (fun x => if x ∈ S then g x else f x)
  intro u _ v _ huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, if_true, if_false]
  · have hDuv : D u v ∨ D v u := by
      rcases mem_union.1 hu with huA | huB <;> rcases mem_union.1 hv with hvA | hvB
      · exact absurd huv (hAind u huA v hvA)
      · by_cases hmu : m u = v
        · exact Or.inr (Or.inr (Or.inr ⟨hvB, huA, hmu⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨huA, hvB, huv, hmu⟩))
      · by_cases hmv : m v = u
        · exact Or.inl (Or.inr (Or.inr ⟨huB, hvA, hmv⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hvA, huB, huv.symm, hmv⟩))
      · exact Or.inl (Or.inl ⟨huB, hvB, huv⟩)
    rcases hDuv with h | h
    · exact hg2 u hu v hv h
    · exact (hg2 v hv u hu h).symm
  · have := hg1 u hu
    simp only [L, mem_filter, mem_univ, true_and] at this
    exact (this v (mem_compl.2 hv) huv).symm
  · have := hg1 v hv
    simp only [L, mem_filter, mem_univ, true_and] at this
    exact this u (mem_compl.2 hu) huv.symm
  · exact hf u (mem_compl.2 hu) v (mem_compl.2 hv) huv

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
    have hApos : 1 ≤ #A := card_pos.2 ⟨a, ha⟩
    have e1 : n - 1 < n := by omega
    have e2 : #(A.erase a) + #B = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 (A.erase a) B e2
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB e3
    have hc := cross_insert_left (G := G) a (notMem_erase a A) B
    rw [insert_erase ha] at hc
    omega
  · have hB' := card_erase_of_mem hb
    have hBpos : 1 ≤ #B := card_pos.2 ⟨b, hb⟩
    have e1 : n - 1 < n := by omega
    have e2 : #A + #(B.erase b) = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 A (B.erase b) e2
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) e3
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
    have hApos : 1 ≤ #A := card_pos.2 ⟨a, ha⟩
    have e1 : n - 1 < n := by omega
    have e2 : #(A.erase a) + #B = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 (A.erase a) B e2
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB e3
    have hc := cross_insert_left (G := G) a (notMem_erase a A) B
    rw [insert_erase ha] at hc
    omega
  · have hB' := card_erase_of_mem hb
    have hBpos : 1 ≤ #B := card_pos.2 ⟨b, hb⟩
    have e1 : n - 1 < n := by omega
    have e2 : #A + #(B.erase b) = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 A (B.erase b) e2
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) e3
    have hc := cross_insert_left (G := G) b (notMem_erase b B) A
    rw [insert_erase hb] at hc
    rw [cross_comm G A B, hc, cross_comm]
    omega

end L10

end KYGeneral
