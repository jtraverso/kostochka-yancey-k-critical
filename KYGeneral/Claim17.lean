/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Claim15

/-!
# Lemma 16 and Claim 17

**Lemma 16** (in the form used): given positive weights `w` on a finite set `U` with
`∑ w ≥ 2i`, there is a set of at most `i` pairs (edges) on `U` such that every set `M` containing
no pair and meeting `U` in at least two vertices has `∑_{U \ M} w ≥ i`. When no weight exceeds
`∑ w - i`, the pairs are chosen greedily (two largest weights at a time) with degrees bounded by
the weights; otherwise a star at the heaviest vertex works.

**Claim 17.** In a minimal counterexample every proper vertex set `R` with `|R| ≥ 2` and
`ρ(R) ≤ 2(k-2)(k-1)` spans a `K_{k-1}`.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-! ### Lemma 16 -/

/-- Degree of `u` in a list of pairs. -/
def pdeg (P : List (V × V)) (u : V) : ℕ :=
  (P.map fun p => (if p.1 = u then 1 else 0) + (if p.2 = u then 1 else 0)).sum

lemma pdeg_cons (p : V × V) (P : List (V × V)) (u : V) :
    pdeg (p :: P) u = (if p.1 = u then 1 else 0) + (if p.2 = u then 1 else 0) + pdeg P u := by
  simp [pdeg]

lemma pairs_greedy (U : Finset V) : ∀ (i : ℕ) (w : V → ℕ), 2 * i ≤ ∑ u ∈ U, w u →
    (∀ u ∈ U, w u + i ≤ ∑ u ∈ U, w u) →
    ∃ P : List (V × V), P.length = i ∧ (∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) ∧
      ∀ u, pdeg P u ≤ w u := by
  intro i
  induction i with
  | zero => intro w _ _; exact ⟨[], rfl, by simp, fun u => by simp [pdeg]⟩
  | succ i ih =>
  intro w hW hmax
  set W := ∑ u ∈ U, w u with hWdef
  have hUne : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h | h
    · rw [h] at hWdef; simp at hWdef; omega
    · exact h
  obtain ⟨u1, hu1, hmax1⟩ := exists_max_image U w hUne
  have hsum1 : ∑ u ∈ U.erase u1, w u + w u1 = W := sum_erase_add U w hu1
  have hE : (U.erase u1).Nonempty := by
    rcases (U.erase u1).eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hsum1; have := hmax u1 hu1; omega
    · exact h
  obtain ⟨u2, hu2, hmax2⟩ := exists_max_image (U.erase u1) w hE
  have hu21 : u2 ≠ u1 := (mem_erase.1 hu2).1
  have hu2U : u2 ∈ U := (mem_erase.1 hu2).2
  have hw2 : 1 ≤ w u2 := by
    by_contra h0
    push Not at h0
    have : ∑ u ∈ U.erase u1, w u = 0 :=
      sum_eq_zero fun u hu => by have := hmax2 u hu; omega
    have := hmax u1 hu1; omega
  have hw1 : 1 ≤ w u1 := le_trans hw2 (hmax1 u2 hu2U)
  set w' : V → ℕ := fun u => w u - (if u1 = u then 1 else 0) - (if u2 = u then 1 else 0)
    with hw'def
  have hpt : ∀ u, w' u + (if u1 = u then 1 else 0) + (if u2 = u then 1 else 0) = w u := by
    intro u
    simp only [hw'def]
    by_cases h1 : u1 = u <;> by_cases h2 : u2 = u
    · exact absurd (h2.trans h1.symm) hu21
    · subst h1; simp [h2]; omega
    · subst h2; simp [h1]; omega
    · simp [h1, h2]
  have hsum' : ∑ u ∈ U, w' u + 2 = W := by
    have := sum_congr rfl fun u (_ : u ∈ U) => hpt u
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos hu1, if_pos hu2U]
      at this
    have e : U.sum w = W := hWdef.symm
    omega
  have hW' : 2 * i ≤ ∑ u ∈ U, w' u := by omega
  have hmax' : ∀ u ∈ U, w' u + i ≤ ∑ u ∈ U, w' u := by
    intro x hx
    have hx' := hpt x
    by_cases h1 : u1 = x
    · subst h1; have := hmax u1 hu1; simp [hu21] at hx'; omega
    by_cases h2 : u2 = x
    · subst h2; have := hmax u2 hu2U; simp [h1] at hx'; omega
    simp only [h1, h2, if_false, add_zero] at hx'
    have hxle : w x ≤ w u2 := hmax2 x (mem_erase.2 ⟨Ne.symm h1, hx⟩)
    have h21 : w u2 ≤ w u1 := hmax1 u2 hu2U
    have htri : w u1 + w u2 + w x ≤ W := by
      have hsub : ({u1, u2, x} : Finset V) ⊆ U := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have := sum_le_sum_of_subset_of_nonneg hsub (f := w) fun _ _ _ => Nat.zero_le _
      rw [sum_insert (by simp [Ne.symm hu21, h1]), sum_insert (by simp [h2]), sum_singleton]
        at this
      omega
    omega
  obtain ⟨P, hlen, hP, hdeg⟩ := ih w' hW' hmax'
  refine ⟨(u1, u2) :: P, by simp [hlen], ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hu1, hu2U, Ne.symm hu21⟩
    · exact hP p hp
  · intro u
    rw [pdeg_cons]
    have := hdeg u
    have := hpt u
    simp only at *
    omega

lemma pdeg_sum_ge (U M : Finset V) : ∀ P : List (V × V), (∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U) →
    (∀ p ∈ P, ¬ (p.1 ∈ M ∧ p.2 ∈ M)) → P.length ≤ ∑ u ∈ U \ M, pdeg P u := by
  intro P
  induction P with
  | nil => intro _ _; simp
  | cons p P ih =>
  intro hU hM
  have h := ih (fun q hq => hU q (List.mem_cons_of_mem _ hq))
    (fun q hq => hM q (List.mem_cons_of_mem _ hq))
  simp only [pdeg_cons, sum_add_distrib, sum_ite_eq, List.length_cons]
  have h1 := hU p (List.mem_cons_self ..)
  have h2 := hM p (List.mem_cons_self ..)
  by_cases hp1 : p.1 ∈ M
  · have hp2 : p.2 ∉ M := fun h => h2 ⟨hp1, h⟩
    have : p.2 ∈ U \ M := mem_sdiff.2 ⟨h1.2, hp2⟩
    simp only [this, if_true]; omega
  · have : p.1 ∈ U \ M := mem_sdiff.2 ⟨h1.1, hp1⟩
    simp only [this, if_true]; omega

/-- **Lemma 16.** -/
theorem lemma16 (U : Finset V) (w : V → ℕ) (hw : ∀ u ∈ U, 1 ≤ w u) (i : ℕ)
    (hW : 2 * i ≤ ∑ u ∈ U, w u) :
    ∃ P : List (V × V), P.length ≤ i ∧ (∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) ∧
      ∀ M : Finset V, (∀ p ∈ P, ¬ (p.1 ∈ M ∧ p.2 ∈ M)) → 2 ≤ #(M ∩ U) →
        i ≤ ∑ u ∈ U \ M, w u := by
  by_cases hcase : ∀ u ∈ U, w u + i ≤ ∑ u ∈ U, w u
  · obtain ⟨P, hlen, hP, hdeg⟩ := pairs_greedy U i w hW hcase
    refine ⟨P, hlen.le, hP, fun M hM _ => ?_⟩
    have := pdeg_sum_ge U M P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hM
    rw [hlen] at this
    exact this.trans (sum_le_sum fun u _ => hdeg u)
  · push Not at hcase
    obtain ⟨u0, hu0, hbig⟩ := hcase
    refine ⟨(U.erase u0).toList.map fun v => (u0, v), ?_, ?_, ?_⟩
    · rw [List.length_map, length_toList]
      have h1 : #(U.erase u0) ≤ ∑ u ∈ U.erase u0, w u := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun u hu => hw u (mem_of_mem_erase hu)
      have h2 := sum_erase_add U w hu0
      omega
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      rw [mem_toList, mem_erase] at hv
      exact ⟨hu0, hv.2, Ne.symm hv.1⟩
    · intro M hM h2
      have hu0M : u0 ∉ M := by
        intro hu0M
        have : 1 < #(M ∩ U) := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 this
        obtain ⟨v, hv, hvne⟩ : ∃ v ∈ M ∩ U, v ≠ u0 := by
          by_cases hau : a = u0
          · exact ⟨b, hb, fun h => hab (hau.trans h.symm)⟩
          · exact ⟨a, ha, hau⟩
        apply hM (u0, v) (List.mem_map.2 ⟨v, mem_toList.2 (mem_erase.2 ⟨hvne,
          (mem_inter.1 hv).2⟩), rfl⟩)
        exact ⟨hu0M, (mem_inter.1 hv).1⟩
      have : w u0 ≤ ∑ u ∈ U \ M, w u :=
        single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_sdiff.2 ⟨hu0, hu0M⟩)
      omega

/-! ### Claim 17 -/

section Claim17

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

/-- The graph `G[R] ∪ E₀` of the proof of Claim 17 (vertices outside `R` isolated). -/
def addPairs (G : SimpleGraph V) (R : Finset V) (P : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => u ∈ R ∧ v ∈ R ∧ (G.Adj u v ∨ (u, v) ∈ P)

lemma dsum_addPairs_le (R U : Finset V) (P : List (V × V)) :
    dsum (addPairs G R P) U ≤ dsum G (U ∩ R) + 2 * P.length := by
  rw [dsum_eq_card_pairs, dsum_eq_card_pairs]
  have hsub : ((U ×ˢ U).filter fun p => (addPairs G R P).Adj p.1 p.2) ⊆
      (((U ∩ R) ×ˢ (U ∩ R)).filter fun p => G.Adj p.1 p.2) ∪ (P.toFinset ∪
        P.toFinset.image Prod.swap) := by
    intro p hp
    simp only [mem_filter, mem_product, addPairs, SimpleGraph.fromRel_adj] at hp
    obtain ⟨⟨hp1, hp2⟩, -, h | h⟩ := hp
    · rcases h.2.2 with hG | hP
      · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨mem_inter.2 ⟨hp1, h.1⟩,
          mem_inter.2 ⟨hp2, h.2.1⟩⟩, hG⟩)
      · exact mem_union_right _ (mem_union_left _ (List.mem_toFinset.2 hP))
    · rcases h.2.2 with hG | hP
      · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨mem_inter.2 ⟨hp1, h.2.1⟩,
          mem_inter.2 ⟨hp2, h.1⟩⟩, hG.symm⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(p.2, p.1),
          List.mem_toFinset.2 hP, rfl⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (((U ∩ R) ×ˢ (U ∩ R)).filter fun p => G.Adj p.1 p.2)
    (P.toFinset ∪ P.toFinset.image Prod.swap)
  have h3 := card_union_le P.toFinset (P.toFinset.image Prod.swap)
  have h4 : #(P.toFinset.image Prod.swap) ≤ P.length := card_image_le.trans (List.toFinset_card_le _)
  have h5 := List.toFinset_card_le P
  omega

lemma dsum_addPairs_small (R U : Finset V) (P : List (V × V)) (h : #(U ∩ R) ≤ 1) :
    dsum (addPairs G R P) U = 0 := by
  have hiso : ∀ x ∈ U \ (U ∩ R), nb (addPairs G R P) x U = 0 := by
    intro x hx
    have hxR : x ∉ R := fun hxR => (mem_sdiff.1 hx).2 (mem_inter.2 ⟨(mem_sdiff.1 hx).1, hxR⟩)
    unfold nb
    exact sum_eq_zero fun y _ => if_neg (by simp [addPairs, hxR])
  rw [dsum_eq_of_isolated _ inter_subset_left hiso]
  have := dsum_le (addPairs G R P) (U ∩ R)
  have : #(U ∩ R) * (#(U ∩ R) - 1) = 0 := by
    rcases Nat.lt_or_ge #(U ∩ R) 1 with h0 | h0
    · simp [show #(U ∩ R) = 0 by omega]
    · simp [show #(U ∩ R) = 1 by omega]
  omega

/-- Step 1 of Claim 17: a minimizer that is not a `(k-1)`-clique has at least `k` vertices. -/
lemma c17_card (hG : MinCx k G) {R : Finset V} (h2 : 2 ≤ #R)
    (hpot : pot k G R ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1))
    (hnot : ¬ (#R = k - 1 ∧ G.IsClique (R : Set V))) : k ≤ #R := by
  have hk := hG.hk
  by_contra hlt
  push Not at hlt
  have hcl := pot_ge_clique G (k := k) (by omega) R
  rcases Nat.lt_or_ge #R (k - 1) with hl | hl
  · have hj : (#R : ℤ) ≤ (k : ℤ) - 2 := by
      have : #R + 2 ≤ k := by omega
      have : ((#R + 2 : ℕ) : ℤ) ≤ k := by exact_mod_cast this
      push_cast at this; linarith
    have := potK_gt_two (k := k) hk (j := #R) (by exact_mod_cast h2) hj
    unfold potK at this; linarith
  · have hR1 : #R = k - 1 := by omega
    apply hnot ⟨hR1, isClique_of_pot_le G (k := k) (by omega) ?_⟩
    have hc : (#R : ℤ) = (k : ℤ) - 1 := by rw [hR1]; push_cast [show 1 ≤ k by omega]; ring
    rw [hc]
    have := potK_pred k
    unfold potK at this
    linarith

/-- The integer `i` of (15). -/
lemma c17_i {k : ℕ} (hk : 4 ≤ k) {p : ℤ} (h1 : cA k < p)
    (h2 : p ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1)) :
    ∃ i : ℕ, thr k + 1 + 2 * ((k : ℤ) - 1) * i ≤ p ∧ p ≤ thr k + 2 * ((k : ℤ) - 1) * (i + 1) ∧
      1 ≤ i ∧ 2 * i ≤ k - 2 := by
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  rw [cA_eq] at h1
  have hdpos : (0 : ℤ) < 2 * ((k : ℤ) - 1) := by linarith
  set x := p - thr k - 1 with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  set q := x / (2 * ((k : ℤ) - 1)) with hq
  have hq0 : 0 ≤ q := Int.ediv_nonneg hx0 hdpos.le
  have e1 : q * (2 * ((k : ℤ) - 1)) ≤ x := Int.ediv_mul_le x hdpos.ne'
  have e2 : x < (q + 1) * (2 * ((k : ℤ) - 1)) := Int.lt_ediv_add_one_mul_self x hdpos
  have hq1 : 1 ≤ q := by
    by_contra hc
    push Not at hc
    have : q = 0 := by omega
    rw [this] at e2
    linarith
  refine ⟨q.toNat, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hq0]; linarith
  · rw [Int.toNat_of_nonneg hq0]; linarith
  · omega
  · by_contra hc
    push Not at hc
    have hc' : (k : ℤ) - 1 ≤ 2 * q := by
      have : k - 1 ≤ 2 * q.toNat := by omega
      have : ((k - 1 : ℕ) : ℤ) ≤ ((2 * q.toNat : ℕ) : ℤ) := by exact_mod_cast this
      push_cast [show 1 ≤ k by omega, Int.toNat_of_nonneg hq0] at this
      linarith
    have : ((k : ℤ) - 1) * ((k : ℤ) - 1) ≤ q * (2 * ((k : ℤ) - 1)) := by nlinarith
    unfold thr at hx
    nlinarith

/-- Step 4 of Claim 17: colour `G[R]` plus the edges `P`. -/
lemma c17_color (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (hRne : R.Nonempty)
    (hmin : ∀ W : Finset V, W ≠ univ → 2 ≤ #W → pot k G R ≤ pot k G W) {i : ℕ}
    (hi1 : thr k + 1 + 2 * ((k : ℤ) - 1) * i ≤ pot k G R) (hi2 : 2 * i ≤ k - 2)
    (P : List (V × V)) (hPlen : P.length ≤ i)
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2) :
    ∃ φ : V → Fin (k - 1), PropCol G φ R ∧ ∀ p ∈ P, φ p.1 ≠ φ p.2 := by
  have hk := hG.hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hcut := hG.cross_ge hRne hR
  have hmuH : mu (addPairs G R P) < mu G := by
    apply mu_lt_of_dsum_lt
    have h1 := dsum_addPairs_le (G := G) R univ P
    rw [univ_inter] at h1
    have hGu : dsum G univ = dsum G R + dsum G Rᶜ + 2 * cross G R Rᶜ := by
      rw [← dsum_union G disjoint_compl_right, union_compl]
    omega
  have hpotH : ∀ S : Finset V, S.Nonempty → thr k < pot k (addPairs G R P) S := by
    intro S hS
    have hcA : thr k < cA k := by rw [cA_eq]; linarith
    have hS1 : (1 : ℤ) ≤ #S := by exact_mod_cast card_pos.2 hS
    have hcApos : 0 < cA k := lt_of_le_of_lt (thr_nonneg (by omega)) hcA
    rcases Nat.lt_or_ge #(S ∩ R) 2 with hs | hs
    · rw [pot, dsum_addPairs_small R S P (by omega)]
      push_cast
      have : cA k ≤ cA k * #S := le_mul_of_one_le_right hcApos.le hS1
      linarith
    · have h1 := dsum_addPairs_le (G := G) R S P
      have h3 : S ∩ R ≠ univ := fun he => hR (eq_univ_of_forall fun x =>
        (mem_inter.1 (he ▸ mem_univ x : x ∈ S ∩ R)).2)
      have h4 := hmin (S ∩ R) h3 hs
      have h5 : (#(S ∩ R) : ℤ) ≤ #S := by exact_mod_cast card_le_card inter_subset_left
      have h6 : ((dsum (addPairs G R P) S : ℕ) : ℤ) ≤ (dsum G (S ∩ R) : ℤ) + 2 * i := by
        have : (P.length : ℤ) ≤ i := by exact_mod_cast hPlen
        have h1' : ((dsum (addPairs G R P) S : ℕ) : ℤ) ≤ (dsum G (S ∩ R) : ℤ) +
            2 * (P.length : ℤ) := by exact_mod_cast h1
        linarith
      have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
      have m1 := mul_le_mul_of_nonneg_left h6 hk1
      have m2 := mul_le_mul_of_nonneg_left h5 hcApos.le
      unfold pot at h4 hi1 ⊢
      linarith
  obtain ⟨φ, hφH⟩ := hG.colorable_of _ hmuH hpotH
  refine ⟨φ, fun u hu v hv huv => hφH u (mem_univ _) v (mem_univ _) ?_, fun p hp => ?_⟩
  · simp only [addPairs, SimpleGraph.fromRel_adj]
    exact ⟨G.ne_of_adj huv, Or.inl ⟨hu, hv, Or.inl huv⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hPR p hp
    exact hφH _ (mem_univ _) _ (mem_univ _) (by
      simp only [addPairs, SimpleGraph.fromRel_adj]
      exact ⟨h3, Or.inl ⟨h1, h2, Or.inr hp⟩⟩)

/-- The final step of Claim 17 (the graph `Y`). -/
lemma c17_final (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (h2 : 2 ≤ #R)
    (hmin : ∀ W : Finset V, W ≠ univ → 2 ≤ #W → pot k G R ≤ pot k G W) (hcardk : k ≤ #R)
    (hpot : pot k G R ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1)) {i : ℕ}
    (hi2 : pot k G R ≤ thr k + 2 * ((k : ℤ) - 1) * (i + 1))
    (φ : V → Fin (k - 1)) (hφ : PropCol G φ R)
    (h16 : ∀ M : Finset V, (∀ u ∈ M, ∀ v ∈ M, φ u = φ v) →
      2 ≤ #(M ∩ R.filter fun u => 1 ≤ nb G u Rᶜ) →
      i ≤ ∑ u ∈ (R.filter fun u => 1 ≤ nb G u Rᶜ) \ M, nb G u Rᶜ) : False := by
  have hk := hG.hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hRne : R.Nonempty := card_pos.1 (by omega)
  have hdR : (k - 1) * (k - 2) < dsum G R := by
    have hc : (k : ℤ) ≤ #R := by exact_mod_cast hcardk
    have hpe : pot k G R = cA k * #R - ((k : ℤ) - 1) * dsum G R := rfl
    have h6 : ((k : ℤ) - 1) * ((k : ℤ) - 2) < dsum G R := by
      unfold cA at hpe
      have hpos : (0 : ℤ) < (k : ℤ) - 1 := by linarith
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hpos.le
      have := mul_le_mul_of_nonneg_left hc (by nlinarith : (0 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) + 1))
      nlinarith
    have : (((k - 1) * (k - 2) : ℕ) : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
      push_cast [show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
    exact_mod_cast (this ▸ h6 : (((k - 1) * (k - 2) : ℕ) : ℤ) < (dsum G R : ℤ))
  obtain ⟨A, B, hAR, hB, hineq⟩ := hG.ylemma hRne hR φ hφ hdR
  set RB := R.filter fun w => φ w ∈ B with hRB
  set RN := R.filter fun w => φ w ∉ B with hRN
  have hN : (Ncnt G R φ A B : ℤ) ≤ cross G A RB := by exact_mod_cast Ncnt_le G R φ A B
  have hsplit : cross G A R = cross G A RB + cross G A RN := by
    rw [← cross_union_right G A (disjoint_filter_filter_not R R _), filter_union_filter_not_eq]
  have hU := pot_union G (k := k) hAR
  have hBk : #B ≤ k - 1 := by
    calc #B ≤ #(univ : Finset (Fin (k - 1))) := card_le_card (subset_univ _)
      _ = k - 1 := by simp
  have hBk' : (#B : ℤ) ≤ (k : ℤ) - 1 := by
    have : ((#B : ℕ) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hBk
    push_cast [show 1 ≤ k by omega] at this; exact this
  have hk1 : (0 : ℤ) ≤ 2 * ((k : ℤ) - 1) := by linarith
  have hNd := mul_le_mul_of_nonneg_left hN hk1
  have hRN0 : (0 : ℤ) ≤ cross G A RN := by positivity
  rcases Nat.lt_or_ge #B 2 with hB1 | hB2
  · -- one colour
    obtain ⟨b, hb⟩ := card_eq_one.1 (show #B = 1 by have := card_pos.2 hB; omega)
    set M := RB.filter fun u => 1 ≤ nb G u Rᶜ with hMdef
    have hAc : A ⊆ Rᶜ := fun a ha => mem_compl.2 (disjoint_left.1 hAR ha)
    have hRBM : cross G A RB = cross G A M := by
      have hdisj : Disjoint M (RB.filter fun u => ¬ 1 ≤ nb G u Rᶜ) :=
        disjoint_filter_filter_not _ _ _
      rw [← filter_union_filter_not_eq (fun u => 1 ≤ nb G u Rᶜ) RB, cross_union_right G A hdisj]
      have : cross G A (RB.filter fun u => ¬ 1 ≤ nb G u Rᶜ) = 0 := by
        rw [cross_comm]
        unfold cross
        refine sum_eq_zero fun u hu => ?_
        have h0 : nb G u Rᶜ = 0 := by have := (mem_filter.1 hu).2; omega
        exact Nat.eq_zero_of_le_zero ((nb_mono G u hAc).trans h0.le)
      rw [this, add_zero]
    have hpotB : potK k #B = cA k := by rw [hb, card_singleton]; exact_mod_cast potK_one k
    rw [hpotB] at hineq
    rcases Nat.lt_or_ge #M 2 with hM1 | hM2
    · rcases M.eq_empty_or_nonempty with hM0 | hMne
      · have : cross G A M = 0 := by rw [hM0]; simp [cross, nb]
        have hA0 := hG.pot_nonneg A
        rw [hRBM, this] at hN
        have hcA : thr k < cA k := by rw [cA_eq]; linarith
        push_cast at hN
        nlinarith
      · obtain ⟨m, hm⟩ := card_eq_one.1 (show #M = 1 by have := card_pos.2 hMne; omega)
        have hmR : m ∈ R := by
          have : m ∈ M := by rw [hm]; exact mem_singleton_self m
          exact (mem_filter.1 (mem_filter.1 this).1).1
        have hmA : m ∉ A := fun h => disjoint_left.1 hAR h hmR
        have hcm : cross G A M = nb G m A := by rw [hm, cross_comm, cross_singleton_left]
        rw [hRBM, hcm] at hN
        have h1 := pot_insert G (k := k) hmA
        have h2 := hG.pot_gt_thr (insert_nonempty m A)
        have := mul_le_mul_of_nonneg_left hN hk1
        linarith
    · -- `M` is a colour class with at least two vertices with outside neighbours
      set U := R.filter fun u => 1 ≤ nb G u Rᶜ
      have hMU : M ⊆ U := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨(mem_filter.1 hu1).1, hu2⟩
      have hMcol : ∀ u ∈ M, ∀ v ∈ M, φ u = φ v := by
        intro u hu v hv
        have e1 := (mem_filter.1 (mem_filter.1 hu).1).2
        have e2 := (mem_filter.1 (mem_filter.1 hv).1).2
        rw [hb, mem_singleton] at e1 e2
        rw [e1, e2]
      have hi16 := h16 M hMcol (by rwa [inter_eq_left.2 hMU])
      have hUM : U \ M ⊆ RN := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
        obtain ⟨huR, huw⟩ := mem_filter.1 hu1
        exact mem_filter.2 ⟨huR, fun hB' => hu2 (mem_filter.2 ⟨mem_filter.2 ⟨huR, hB'⟩, huw⟩)⟩
      have hcrossN : i ≤ cross G RN Rᶜ :=
        hi16.trans ((sum_le_sum_of_subset_of_nonneg hUM fun _ _ _ => Nat.zero_le _).trans le_rfl)
      have hfin : pot k G (A ∪ R) ≤ pot k G R - 2 * ((k : ℤ) - 1) -
          2 * ((k : ℤ) - 1) * cross G A RN := by
        rw [cA_eq] at hineq
        rw [hU, hsplit]
        push_cast
        linarith
      by_cases hAU : A ∪ R = univ
      · have hA : A = Rᶜ := by
          ext x
          constructor
          · intro hx; exact mem_compl.2 (disjoint_left.1 hAR hx)
          · intro hx
            have := mem_univ x
            rw [← hAU] at this
            rcases mem_union.1 this with h | h
            · exact h
            · exact absurd h (mem_compl.1 hx)
        have hc2 : (i : ℤ) ≤ cross G A RN := by rw [hA, cross_comm]; exact_mod_cast hcrossN
        have hbig := hG.big
        rw [← hAU] at hbig
        have := mul_le_mul_of_nonneg_left hc2 hk1
        linarith
      · have := hmin (A ∪ R) hAU (h2.trans (card_le_card subset_union_right))
        have : (0 : ℤ) ≤ 2 * ((k : ℤ) - 1) * cross G A RN := mul_nonneg hk1 hRN0
        linarith
  · -- at least two colours
    have hKB := potK_ge_two (k := k) (by omega) (j := #B) (by exact_mod_cast hB2) hBk'
    have hfin : pot k G (A ∪ R) ≤ thr k := by
      rw [hU, hsplit]; push_cast
      have : (0 : ℤ) ≤ 2 * ((k : ℤ) - 1) * cross G A RN := mul_nonneg hk1 hRN0
      linarith
    have := hG.pot_gt_thr (hRne.mono (subset_union_right : R ⊆ A ∪ R))
    linarith

private lemma claim17_core (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (h2 : 2 ≤ #R)
    (hpot : pot k G R ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1))
    (hmin : ∀ W : Finset V, W ≠ univ → 2 ≤ #W → pot k G R ≤ pot k G W) :
    #R = k - 1 ∧ G.IsClique (R : Set V) := by
  have hk := hG.hk
  by_contra hnot
  have hcardk := c17_card hG h2 hpot hnot
  obtain ⟨i, hi1, hi2, -, hi4⟩ := c17_i hk (hG.pot_gt_cA hR h2) hpot
  have hRne : R.Nonempty := card_pos.1 (by omega)
  set U := R.filter fun u => 1 ≤ nb G u Rᶜ with hUdef
  have hsumU : ∑ u ∈ U, nb G u Rᶜ = cross G R Rᶜ := by
    rw [cross, hUdef, sum_filter]
    exact sum_congr rfl fun u _ => by split_ifs with h <;> omega
  have hcut := hG.cross_ge hRne hR
  obtain ⟨P, hPlen, hPU, hP16⟩ := lemma16 U (fun u => nb G u Rᶜ) (fun u hu => (mem_filter.1 hu).2)
    i (by omega)
  have hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 := fun p hp =>
    ⟨(mem_filter.1 (hPU p hp).1).1, (mem_filter.1 (hPU p hp).2.1).1, (hPU p hp).2.2⟩
  obtain ⟨φ, hφ, hφP⟩ := c17_color hG hR hRne hmin hi1 hi4 P hPlen hPR
  refine c17_final hG hR h2 hmin hcardk hpot hi2 φ hφ fun M hM hM2 => hP16 M ?_ hM2
  intro p hp ⟨h1, h2⟩
  exact hφP p hp (hM _ h1 _ h2)

/-- **Claim 17.** -/
theorem MinCx.claim17 (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (h2 : 2 ≤ #R)
    (hpot : pot k G R ≤ 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1)) :
    #R = k - 1 ∧ G.IsClique (R : Set V) := by
  have hk := hG.hk
  let 𝓕 := univ.filter fun W : Finset V => W ≠ univ ∧ 2 ≤ #W
  have hne : 𝓕.Nonempty := ⟨R, mem_filter.2 ⟨mem_univ _, hR, h2⟩⟩
  obtain ⟨R0, hR0, hmin⟩ := exists_min_image 𝓕 (pot k G) hne
  obtain ⟨-, hR0u, hR02⟩ := mem_filter.1 hR0
  have hmin' : ∀ W : Finset V, W ≠ univ → 2 ≤ #W → pot k G R0 ≤ pot k G W :=
    fun W h1 h2 => hmin W (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  have hle := hmin' R hR h2
  obtain ⟨hc1, hc2⟩ := claim17_core hG hR0u hR02 (hle.trans hpot) hmin'
  have hp0 : pot k G R0 = 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
    rw [pot_of_isClique G hc2, hc1]
    have := potK_pred k
    unfold potK at this
    push_cast [show 1 ≤ k by omega]
    linarith
  exact claim17_core hG hR h2 hpot fun W h1 h2 => by
    have := hmin' W h1 h2; linarith

/-- Every proper vertex set with at least two vertices has potential `≥ 2(k-2)(k-1)`. -/
theorem MinCx.pot_ge_two (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (h2 : 2 ≤ #R) :
    2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) ≤ pot k G R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hc1, hc2⟩ := hG.claim17 hR h2 hlt.le
  rw [pot_of_isClique G hc2, hc1] at hlt
  have := potK_pred k
  unfold potK at this
  have hk := hG.hk
  push_cast [show 1 ≤ k by omega] at hlt
  linarith

end Claim17

end KYGeneral
