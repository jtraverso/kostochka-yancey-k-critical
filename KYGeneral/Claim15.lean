/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Found

/-!
# The graph `Y(G, R, φ)` and Claim 15

Definition 13 of the paper: `Y(G, R, φ)` replaces `R` by a clique `X = {x_1, …, x_{k-1}}`, where
`x_i` is joined to the outside neighbours of the colour class `φ⁻¹(i) ∩ R`. Here the vertex type
is `V ⊕ Fin (k-1)` and the vertices of `R` stay as isolated vertices.

* `Ygraph_not_colorable` (Claim 14);
* `MinCx.ylemma`: the potential computation shared by Claims 15 and 17;
* `MinCx.pot_gt_cA` (Claim 15) and `MinCx.pot_gt_thr`.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-- The potential of a clique with `j` vertices. -/
def potK (k : ℕ) (j : ℤ) : ℤ := cA k * j - ((k : ℤ) - 1) * (j * (j - 1))

lemma potK_one (k : ℕ) : potK k 1 = cA k := by simp [potK]

lemma potK_ge_cA {k : ℕ} (hk : 3 ≤ k) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ (k : ℤ) - 1) :
    cA k ≤ potK k j := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  unfold potK cA
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma potK_ge_two {k : ℕ} (hk : 3 ≤ k) {j : ℤ} (h1 : 2 ≤ j) (h2 : j ≤ (k : ℤ) - 1) :
    2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) ≤ potK k j := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  unfold potK cA
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma potK_gt_two {k : ℕ} (hk : 4 ≤ k) {j : ℤ} (h1 : 2 ≤ j) (h2 : j ≤ (k : ℤ) - 2) :
    2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) < potK k j := by
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  unfold potK cA
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma potK_pred (k : ℕ) : potK k ((k : ℤ) - 1) = 2 * ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
  unfold potK cA; ring

lemma cA_eq (k : ℕ) : cA k = thr k + 2 * ((k : ℤ) - 1) := by unfold cA thr; ring

lemma thr_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ thr k := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  unfold thr; nlinarith

/-! ### The graph `Y` -/

/-- The graph `Y(G, R, φ)` on `V ⊕ Fin c` (the vertices of `R` are isolated). -/
def Ygraph (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) :
    SimpleGraph (V ⊕ Fin c) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ∉ R ∧ b ∉ R ∧ G.Adj a b
    | .inr i, .inr j => i ≠ j
    | .inl a, .inr i => a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i
    | .inr i, .inl a => a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp_all [G.adj_comm, eq_comm]⟩
  loopless := ⟨fun x h => by
    cases x <;> simp_all⟩

lemma Y_adj_ll (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a b : V) :
    (Ygraph G R φ).Adj (.inl a) (.inl b) ↔ a ∉ R ∧ b ∉ R ∧ G.Adj a b := Iff.rfl

lemma Y_adj_rr (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (i j : Fin c) :
    (Ygraph G R φ).Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl

lemma Y_adj_lr (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a : V) (i : Fin c) :
    (Ygraph G R φ).Adj (.inl a) (.inr i) ↔ a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i := Iff.rfl

lemma Y_adj_rl (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (a : V) (i : Fin c) :
    (Ygraph G R φ).Adj (.inr i) (.inl a) ↔ a ∉ R ∧ ∃ w ∈ R, G.Adj a w ∧ φ w = i := Iff.rfl

/-- Number of pairs `(a, i) ∈ A × B` with `a` adjacent to the colour class `i` of `R`. -/
def Ncnt (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (A : Finset V)
    (B : Finset (Fin c)) : ℕ :=
  ∑ a ∈ A, #(B.filter fun i => ∃ w ∈ R, G.Adj a w ∧ φ w = i)

lemma Ncnt_le (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c) (A : Finset V)
    (B : Finset (Fin c)) : Ncnt G R φ A B ≤ cross G A (R.filter fun w => φ w ∈ B) := by
  unfold Ncnt cross
  refine sum_le_sum fun a _ => ?_
  rw [nb_eq_card]
  calc #(B.filter fun i => ∃ w ∈ R, G.Adj a w ∧ φ w = i)
      ≤ #(((R.filter fun w => φ w ∈ B).filter (G.Adj a)).image φ) := by
        apply card_le_card
        intro i hi
        obtain ⟨hiB, w, hw, haw, hwi⟩ := mem_filter.1 hi
        exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_filter.2 ⟨hw, hwi ▸ hiB⟩, haw⟩, hwi⟩
    _ ≤ _ := card_image_le

section Y

variable (G : SimpleGraph V) (R : Finset V) {c : ℕ} (φ : V → Fin c)

lemma card_filter_disjSum {α β : Type*} (A : Finset α) (B : Finset β) (p : α ⊕ β → Prop) :
    #((A.disjSum B).filter p) = #(A.filter (p ∘ Sum.inl)) + #(B.filter (p ∘ Sum.inr)) := by
  rw [card_filter, card_filter, card_filter, sum_disjSum]; rfl

lemma nb_Y_inl {a : V} (ha : a ∉ R) {A : Finset V} (hA : Disjoint A R) (B : Finset (Fin c)) :
    nb (Ygraph G R φ) (.inl a) (A.disjSum B) =
      nb G a A + #(B.filter fun i => ∃ w ∈ R, G.Adj a w ∧ φ w = i) := by
  rw [nb_eq_card, card_filter_disjSum, nb_eq_card]
  congr 1
  · congr 1
    apply filter_congr
    intro b hb
    rw [Function.comp_apply, Y_adj_ll]
    exact ⟨fun h => h.2.2, fun h => ⟨ha, disjoint_left.1 hA hb, h⟩⟩
  · congr 1
    apply filter_congr
    intro i _
    rw [Function.comp_apply, Y_adj_lr]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

lemma nb_Y_inr (i : Fin c) {A : Finset V} (hA : Disjoint A R) (B : Finset (Fin c)) :
    nb (Ygraph G R φ) (.inr i) (A.disjSum B) =
      #(A.filter fun a => ∃ w ∈ R, G.Adj a w ∧ φ w = i) + #(B.erase i) := by
  rw [nb_eq_card, card_filter_disjSum]
  congr 1
  · congr 1
    apply filter_congr
    intro a ha
    rw [Function.comp_apply, Y_adj_rl]
    exact ⟨fun h => h.2, fun h => ⟨disjoint_left.1 hA ha, h⟩⟩
  · congr 1
    ext j
    rw [mem_filter, mem_erase, Function.comp_apply, Y_adj_rr]
    exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩

lemma dsum_Y {A : Finset V} (hA : Disjoint A R) (B : Finset (Fin c)) :
    dsum (Ygraph G R φ) (A.disjSum B) =
      dsum G A + 2 * Ncnt G R φ A B + #B * (#B - 1) := by
  unfold dsum
  rw [sum_disjSum]
  have h1 : ∑ a ∈ A, nb (Ygraph G R φ) (.inl a) (A.disjSum B) =
      ∑ a ∈ A, nb G a A + Ncnt G R φ A B := by
    rw [Ncnt, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => nb_Y_inl G R φ (disjoint_left.1 hA ha) hA B
  have h2 : ∑ i ∈ B, nb (Ygraph G R φ) (.inr i) (A.disjSum B) =
      Ncnt G R φ A B + #B * (#B - 1) := by
    rw [sum_congr rfl fun i _ => nb_Y_inr G R φ i hA B, sum_add_distrib]
    congr 1
    · unfold Ncnt
      simp only [card_filter]
      rw [sum_comm]
    · rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => card_erase_of_mem hi
  rw [h1, h2]; ring

lemma pot_Y {k : ℕ} {A : Finset V} (hA : Disjoint A R) (B : Finset (Fin c)) :
    pot k (Ygraph G R φ) (A.disjSum B) =
      pot k G A + potK k #B - 2 * ((k : ℤ) - 1) * Ncnt G R φ A B := by
  have hB := natCast_mul_pred #B
  rw [pot, dsum_Y G R φ hA B, card_disjSum, pot, potK]
  push_cast at hB ⊢
  rw [hB]
  ring

/-- Claim 14: `Y(G, R, φ)` is not `c`-colourable when `G` is not. -/
lemma Ygraph_not_colorable [Fintype V] (hG : ¬ G.Colorable c) (hφ : PropCol G φ R) :
    ¬ (Ygraph G R φ).Colorable c := by
  rintro ⟨χ⟩
  have hσ : Function.Injective fun i => χ (.inr i) := by
    intro i j h
    by_contra hij
    exact χ.valid (show (Ygraph G R φ).Adj (.inr i) (.inr j) from hij) h
  apply hG
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if v ∈ R then χ (.inr (φ v)) else χ (.inl v)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, ↓reduceIte]
  · exact fun h => hφ u hu v hv huv (hσ h)
  · exact fun h => χ.valid (show (Ygraph G R φ).Adj (.inr (φ u)) (.inl v) from
      ⟨hv, u, hu, huv.symm, rfl⟩) h
  · exact fun h => χ.valid (show (Ygraph G R φ).Adj (.inl u) (.inr (φ v)) from
      ⟨hu, v, hv, huv, rfl⟩) h
  · exact χ.valid (show (Ygraph G R φ).Adj (.inl u) (.inl v) from ⟨hu, hv, huv⟩)

end Y

/-! ### Consequences of minimality -/

section MinCx

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

lemma MinCx.c_pos (hG : MinCx k G) : 0 < k - 1 := by have := hG.hk; omega

lemma MinCx.not_propCol (hG : MinCx k G) (φ : V → Fin (k - 1)) : ¬ PropCol G φ univ :=
  hG.crit.not_propCol φ

lemma MinCx.propCol (hG : MinCx k G) {S : Finset V} (hS : S ≠ univ) :
    ∃ φ : V → Fin (k - 1), PropCol G φ S :=
  hG.crit.propCol (by have := hG.hk; omega) hS

lemma MinCx.nb_ge (hG : MinCx k G) (v : V) : k - 1 ≤ nb G v univ :=
  hG.crit.nb_ge (by have := hG.hk; omega) v

lemma MinCx.card_ge (hG : MinCx k G) : k + 1 ≤ Fintype.card V :=
  hG.crit.card_ge hG.hk hG.big

lemma MinCx.cross_ge (hG : MinCx k G) {R : Finset V} (hR : R.Nonempty) (hR' : R ≠ univ) :
    k - 1 ≤ cross G R Rᶜ := hG.crit.cross_ge (by have := hG.hk; omega) hR hR'

/-- Colourability of graphs smaller than `G` with all potentials large. -/
lemma MinCx.colorable_of (hG : MinCx k G) {W : Type} [Fintype W] (H : SimpleGraph W)
    (hmu : mu H < mu G) (hpot : ∀ S : Finset W, S.Nonempty → thr k < pot k H S) :
    ∃ φ : W → Fin (k - 1), PropCol H φ univ := by
  by_contra hc
  obtain ⟨S, hS, hcol, hdeg⟩ := hG.small W H hmu (fun h => hc ((colorable_iff H).1 h))
  rcases S.eq_empty_or_nonempty with rfl | hne
  · apply hcol
    exact (colorable_induce_iff H hG.c_pos ∅).2 ⟨fun _ => ⟨0, hG.c_pos⟩, fun u hu => absurd hu
      (notMem_empty u)⟩
  · exact absurd (hpot S hne) (not_lt.2 hS)

lemma dsum_eq_of_isolated {W : Type*} (H : SimpleGraph W) {T S : Finset W} (hTS : T ⊆ S)
    (hiso : ∀ x ∈ S \ T, nb H x S = 0) : dsum H S = dsum H T := by
  have hS : S = T ∪ (S \ T) := (union_sdiff_of_subset hTS).symm
  have hd : Disjoint T (S \ T) := disjoint_sdiff
  have h1 : dsum H (S \ T) = 0 := by
    have := dsum_mono_graph H (S \ T) (H := H) (fun _ _ _ _ h => h)
    unfold dsum
    exact sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero
      ((nb_mono H x sdiff_subset).trans (hiso x hx).le)
  have h2 : cross H T (S \ T) = 0 := by
    rw [cross_comm]; unfold cross
    exact sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero
      ((nb_mono H x subset_union_left).trans (hS ▸ (hiso x hx).le))
  conv_lhs => rw [hS]
  rw [dsum_union H hd, h1, h2]; ring

/-- **The `Y`-lemma** (the computation of Claims 15 and 17). -/
theorem MinCx.ylemma (hG : MinCx k G) {R : Finset V} (hR : R.Nonempty) (hRu : R ≠ univ)
    (φ : V → Fin (k - 1)) (hφ : PropCol G φ R) (hd : (k - 1) * (k - 2) < dsum G R) :
    ∃ (A : Finset V) (B : Finset (Fin (k - 1))), Disjoint A R ∧ B.Nonempty ∧
      pot k G A + potK k #B ≤ thr k + 2 * ((k : ℤ) - 1) * Ncnt G R φ A B := by
  set Y := Ygraph G R φ with hY
  have hk := hG.hk
  -- `Y` is smaller than `G`
  have hmu : mu Y < mu G := by
    apply mu_lt_of_dsum_lt
    have hiso : dsum Y univ = dsum Y ((Rᶜ).disjSum univ) := by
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
    rw [hiso, dsum_Y G R φ disjoint_compl_left]
    have hN := Ncnt_le G R φ (Rᶜ) univ
    have hcr := cross_mono G (subset_refl Rᶜ) (filter_subset (fun w => φ w ∈ univ) R)
    have hG1 : dsum G univ = dsum G (Rᶜ) + dsum G R + 2 * cross G (Rᶜ) R := by
      rw [← dsum_union G disjoint_compl_left, union_comm, union_compl]
    have hB : #(univ : Finset (Fin (k - 1))) = k - 1 := by simp
    rw [hB]
    have : (k - 1) * (k - 1 - 1) = (k - 1) * (k - 2) := by congr 1
    omega
  have hYnc : ¬ Y.Colorable (k - 1) := Ygraph_not_colorable G R φ hG.crit.1 hφ
  obtain ⟨S, hSpot, hScol, hSdeg⟩ := hG.small _ Y hmu hYnc
  set A := S.toLeft
  set B := S.toRight
  have hSAB : S = A.disjSum B := toLeft_disjSum_toRight.symm
  have hAR : Disjoint A R := by
    rw [disjoint_left]
    intro a ha haR
    have h1 := hSdeg (.inl a) (mem_toLeft.1 ha)
    have h2 : nb Y (.inl a) S = 0 := by
      unfold nb
      refine sum_eq_zero fun y _ => if_neg ?_
      rcases y with b | j <;> simp [Y, Ygraph, haR]
    omega
  refine ⟨A, B, hAR, ?_, ?_⟩
  · rcases B.eq_empty_or_nonempty with hB | hB
    · exfalso
      apply hScol
      have hAu : A ≠ univ := by
        obtain ⟨r, hr⟩ := hR
        intro he
        exact disjoint_left.1 hAR (he ▸ mem_univ r) hr
      obtain ⟨ψ, hψ⟩ := hG.propCol hAu
      refine (colorable_induce_iff Y hG.c_pos S).2 ⟨fun x => Sum.elim ψ (fun _ => ⟨0, hG.c_pos⟩) x, ?_⟩
      intro x hx y hy hxy
      rw [hSAB, hB] at hx hy
      rcases x with a | i
      · rcases y with b | j
        · exact hψ a (by simpa using hx) b (by simpa using hy) hxy.2.2
        · simp at hy
      · simp at hx
    · exact hB
  · have := pot_Y G R φ (k := k) hAR B
    rw [← hSAB] at this
    linarith

/-- **Claim 15.** No proper subset with at least two vertices has potential `≤ (k-2)(k+1)`. -/
theorem MinCx.pot_gt_cA (hG : MinCx k G) {R : Finset V} (hR : R ≠ univ) (h2 : 2 ≤ #R) :
    cA k < pot k G R := by
  have hk := hG.hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  by_contra hcon
  push Not at hcon
  -- a minimizer
  let 𝓕 := univ.filter fun W : Finset V => W ≠ univ ∧ 2 ≤ #W
  have hne : 𝓕.Nonempty := ⟨R, mem_filter.2 ⟨mem_univ _, hR, h2⟩⟩
  obtain ⟨R0, hR0, hmin⟩ := exists_min_image 𝓕 (pot k G) hne
  obtain ⟨-, hR0u, hR02⟩ := mem_filter.1 hR0
  have hm : pot k G R0 ≤ cA k := (hmin R (mem_filter.2 ⟨mem_univ _, hR, h2⟩)).trans hcon
  -- `|R0| ≥ k`
  have hcardk : k ≤ #R0 := by
    by_contra hlt
    push Not at hlt
    have h1 := pot_ge_clique G (k := k) (by omega) R0
    have h4 : cA k < potK k #R0 := by
      unfold potK cA
      have hj : (2 : ℤ) ≤ #R0 := by exact_mod_cast hR02
      have hj2 : (#R0 : ℤ) ≤ (k : ℤ) - 1 := by
        have : #R0 + 1 ≤ k := by omega
        have : ((#R0 + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hj) (sub_nonneg.2 hj2)]
    unfold potK at h4
    linarith
  obtain ⟨φ, hφ⟩ := hG.propCol hR0u
  have hd : (k - 1) * (k - 2) < dsum G R0 := by
    have hpot : pot k G R0 = cA k * #R0 - ((k : ℤ) - 1) * dsum G R0 := rfl
    have hc : (k : ℤ) ≤ #R0 := by exact_mod_cast hcardk
    have : ((k - 1) * (k - 2) : ℕ) = ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
      push_cast [show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
    have h5 : ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 2) < ((k : ℤ) - 1) * dsum G R0 := by
      unfold cA at hm hpot
      nlinarith
    have h6 : ((k : ℤ) - 1) * ((k : ℤ) - 2) < dsum G R0 := by
      have hpos : (0 : ℤ) < (k : ℤ) - 1 := by linarith
      nlinarith
    exact_mod_cast (this ▸ h6 : (((k - 1) * (k - 2) : ℕ) : ℤ) < (dsum G R0 : ℤ))
  have hR0ne : R0.Nonempty := card_pos.1 (by omega)
  obtain ⟨A, B, hAR, hB, hineq⟩ := hG.ylemma hR0ne hR0u φ hφ hd
  have hN := Ncnt_le G R φ A B
  have hcr := cross_mono G (subset_refl A) (filter_subset (fun w => φ w ∈ B) R0)
  have hBk : #B ≤ k - 1 := by
    calc #B ≤ #(univ : Finset (Fin (k - 1))) := card_le_card (subset_univ _)
      _ = k - 1 := by simp
  have hKB := potK_ge_cA (k := k) (by omega) (j := #B) (by exact_mod_cast card_pos.2 hB)
    (by have : ((#B : ℕ) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hBk
        push_cast [show 1 ≤ k by omega] at this; exact this)
  have hU := pot_union G (k := k) hAR
  have hN' : (Ncnt G R0 φ A B : ℤ) ≤ cross G A R0 := by
    have := Ncnt_le G R0 φ A B
    have h2 := cross_mono G (subset_refl A) (filter_subset (fun w => φ w ∈ B) R0)
    exact_mod_cast this.trans h2
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
  have hfin : pot k G (A ∪ R0) ≤ pot k G R0 - 2 * ((k : ℤ) - 1) := by
    have := mul_le_mul_of_nonneg_left hN' (by linarith : (0 : ℤ) ≤ 2 * ((k : ℤ) - 1))
    rw [cA_eq] at hKB
    linarith
  by_cases hAU : A ∪ R0 = univ
  · have := hG.big
    rw [← hAU] at this
    rw [cA_eq] at hm
    linarith
  · have h2' : 2 ≤ #(A ∪ R0) := hR02.trans (card_le_card subset_union_right)
    have := hmin (A ∪ R0) (mem_filter.2 ⟨mem_univ _, hAU, h2'⟩)
    linarith

/-- Every nonempty vertex set has potential `> k(k-3)`. -/
theorem MinCx.pot_gt_thr (hG : MinCx k G) {R : Finset V} (hR : R.Nonempty) :
    thr k < pot k G R := by
  have hk := hG.hk
  by_cases hu : R = univ
  · rw [hu]; exact hG.big
  rcases Nat.lt_or_ge #R 2 with h1 | h2
  · obtain ⟨v, hv⟩ := hR
    have : R = {v} := by
      apply eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩
      by_contra hwv
      have : #({v, w} : Finset V) ≤ #R := card_le_card (by
        intro x hx; rcases mem_insert.1 hx with rfl | hx
        · exact hv
        · rw [mem_singleton.1 hx]; exact hw)
      rw [card_pair (Ne.symm hwv)] at this
      omega
    rw [this, pot_singleton, cA_eq]
    have : (0 : ℤ) < (k : ℤ) - 1 := by have : (4 : ℤ) ≤ k := by exact_mod_cast hk
                                       linarith
    linarith
  · have := hG.pot_gt_cA hu h2
    rw [cA_eq] at this
    have : (0 : ℤ) < (k : ℤ) - 1 := by have : (4 : ℤ) ≤ k := by exact_mod_cast hk
                                       linarith
    linarith

lemma MinCx.pot_nonneg (hG : MinCx k G) (R : Finset V) : 0 ≤ pot k G R := by
  rcases R.eq_empty_or_nonempty with rfl | h
  · rw [pot_empty]
  · exact (thr_nonneg (by have := hG.hk; omega)).trans (hG.pot_gt_thr h).le

end MinCx

end KYGeneral
