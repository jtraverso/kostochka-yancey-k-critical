/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Potentials, colourings and the minimal counterexample

Basic notions for the proof of the Kostochka–Yancey theorem (*Ore's conjecture is almost true*,
J. Combin. Theory Ser. B 109 (2014)).

* `nb G v R`: number of neighbours of `v` in `R`; `dsum G R = ∑_{v ∈ R} nb G v R = 2 e(G[R])`.
* `pot k G R = (k-2)(k+1)|R| - (k-1) dsum G R = ρ_{k,G}(R)` (Definition 4 of the paper).
* `VCrit k G`: `G` is not `(k-1)`-colourable but every proper induced subgraph is.
* `mu G`: a natural number measure realizing the order "smaller" of the paper (fewer edges, or the
  same number of edges and more pairs of vertices with equal closed neighbourhoods).
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type*}

/-- Number of neighbours of `v` in `R`. -/
def nb (G : SimpleGraph V) (v : V) (R : Finset V) : ℕ := ∑ w ∈ R, if G.Adj v w then 1 else 0

/-- Twice the number of edges of `G[R]`. -/
def dsum (G : SimpleGraph V) (R : Finset V) : ℕ := ∑ v ∈ R, nb G v R

/-- The constant `(k-2)(k+1)`, potential of a single vertex. -/
def cA (k : ℕ) : ℤ := ((k : ℤ) - 2) * ((k : ℤ) + 1)

/-- The `k`-potential `ρ_{k,G}(R) = (k-2)(k+1)|R| - 2(k-1) e(G[R])`. -/
def pot (k : ℕ) (G : SimpleGraph V) (R : Finset V) : ℤ :=
  cA k * (#R : ℤ) - ((k : ℤ) - 1) * (dsum G R : ℤ)

/-- The threshold `k(k-3)`. -/
def thr (k : ℕ) : ℤ := (k : ℤ) * ((k : ℤ) - 3)

section Counting

variable (G : SimpleGraph V)

lemma nb_eq_card (v : V) (R : Finset V) : nb G v R = #(R.filter (G.Adj v)) := by
  rw [nb, card_filter]

lemma nb_le_card (v : V) (R : Finset V) : nb G v R ≤ #R := by
  rw [nb_eq_card]; exact card_filter_le _ _

lemma nb_empty (v : V) : nb G v ∅ = 0 := by simp [nb]

lemma nb_union (v : V) {S T : Finset V} (h : Disjoint S T) :
    nb G v (S ∪ T) = nb G v S + nb G v T := by
  rw [nb, sum_union h]; rfl

lemma nb_insert (v w : V) {R : Finset V} (h : w ∉ R) :
    nb G v (insert w R) = nb G v R + if G.Adj v w then 1 else 0 := by
  rw [nb, sum_insert h, add_comm]; rfl

lemma nb_singleton (v w : V) : nb G v {w} = if G.Adj v w then 1 else 0 := by
  rw [nb, sum_singleton]

lemma nb_mono (v : V) {S T : Finset V} (h : S ⊆ T) : nb G v S ≤ nb G v T := by
  unfold nb
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma nb_erase_self (v : V) (R : Finset V) : nb G v (R.erase v) = nb G v R := by
  by_cases hv : v ∈ R
  · conv_rhs => rw [← insert_erase hv]
    rw [nb_insert _ _ _ (notMem_erase v R)]
    simp
  · rw [erase_eq_of_notMem hv]

lemma nb_le_card_sub_one (v : V) {R : Finset V} (hv : v ∈ R) : nb G v R ≤ #R - 1 := by
  rw [← nb_erase_self, ← card_erase_of_mem hv]; exact nb_le_card _ _ _

lemma nb_congr {H : SimpleGraph V} (v : V) (R : Finset V)
    (h : ∀ w ∈ R, G.Adj v w ↔ H.Adj v w) : nb G v R = nb H v R := by
  unfold nb; exact sum_congr rfl fun w hw => by rw [if_congr (h w hw) rfl rfl]

lemma nb_mono_graph {H : SimpleGraph V} (v : V) (R : Finset V)
    (h : ∀ w ∈ R, H.Adj v w → G.Adj v w) : nb H v R ≤ nb G v R := by
  unfold nb
  exact sum_le_sum fun w hw => by
    by_cases hH : H.Adj v w
    · simp [hH, h w hw hH]
    · simp [hH]

/-- Ordered count of adjacent pairs `(u, w)` with `u ∈ S`, `w ∈ T`. -/
def cross (S T : Finset V) : ℕ := ∑ u ∈ S, nb G u T

lemma cross_comm (S T : Finset V) : cross G S T = cross G T S := by
  unfold cross nb
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [G.adj_comm]

lemma cross_union_left {S S' : Finset V} (T : Finset V) (h : Disjoint S S') :
    cross G (S ∪ S') T = cross G S T + cross G S' T := by
  unfold cross; rw [sum_union h]

lemma cross_union_right (S : Finset V) {T T' : Finset V} (h : Disjoint T T') :
    cross G S (T ∪ T') = cross G S T + cross G S T' := by
  unfold cross; rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => nb_union G u h

lemma cross_singleton_left (v : V) (T : Finset V) : cross G {v} T = nb G v T := by
  simp [cross]

lemma cross_le (S T : Finset V) : cross G S T ≤ #S * #T := by
  unfold cross
  calc ∑ u ∈ S, nb G u T ≤ ∑ _u ∈ S, #T := sum_le_sum fun u _ => nb_le_card G u T
    _ = #S * #T := by rw [sum_const, smul_eq_mul]

lemma cross_mono {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    cross G S T ≤ cross G S' T' := by
  unfold cross
  calc ∑ u ∈ S, nb G u T ≤ ∑ u ∈ S, nb G u T' := sum_le_sum fun u _ => nb_mono G u hT
    _ ≤ ∑ u ∈ S', nb G u T' := sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity

lemma dsum_eq_cross (R : Finset V) : dsum G R = cross G R R := rfl

lemma dsum_empty : dsum G ∅ = 0 := by simp [dsum]

lemma dsum_union {S T : Finset V} (h : Disjoint S T) :
    dsum G (S ∪ T) = dsum G S + dsum G T + 2 * cross G S T := by
  rw [dsum_eq_cross, cross_union_left _ _ h, cross_union_right _ _ h, cross_union_right _ _ h,
    cross_comm G T S, dsum_eq_cross, dsum_eq_cross]
  ring

lemma dsum_singleton (v : V) : dsum G {v} = 0 := by simp [dsum, nb]

lemma dsum_insert {v : V} {R : Finset V} (h : v ∉ R) :
    dsum G (insert v R) = dsum G R + 2 * nb G v R := by
  rw [insert_eq, dsum_union _ (disjoint_singleton_left.2 h), dsum_singleton,
    cross_singleton_left]
  ring

lemma dsum_mono {S T : Finset V} (h : S ⊆ T) : dsum G S ≤ dsum G T := by
  rw [dsum_eq_cross, dsum_eq_cross]; exact cross_mono G h h

lemma dsum_le (R : Finset V) : dsum G R ≤ #R * (#R - 1) := by
  unfold dsum
  calc ∑ v ∈ R, nb G v R ≤ ∑ _v ∈ R, (#R - 1) :=
        sum_le_sum fun v hv => nb_le_card_sub_one G v hv
    _ = #R * (#R - 1) := by rw [sum_const, smul_eq_mul]

lemma dsum_congr {H : SimpleGraph V} (R : Finset V)
    (h : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w ↔ H.Adj u w) : dsum G R = dsum H R := by
  unfold dsum; exact sum_congr rfl fun u hu => nb_congr G u R (h u hu)

lemma dsum_mono_graph {H : SimpleGraph V} (R : Finset V)
    (h : ∀ u ∈ R, ∀ w ∈ R, H.Adj u w → G.Adj u w) : dsum H R ≤ dsum G R := by
  unfold dsum; exact sum_le_sum fun u hu => nb_mono_graph G u R (h u hu)

lemma dsum_eq_card_pairs (R : Finset V) :
    dsum G R = #((R ×ˢ R).filter fun p => G.Adj p.1 p.2) := by
  rw [card_filter, sum_product]; rfl

/-- If `dsum` attains the clique bound, `R` is a clique. -/
lemma isClique_of_dsum {R : Finset V} (h : #R * (#R - 1) ≤ dsum G R) :
    G.IsClique (R : Set V) := by
  intro u hu w hw huw
  by_contra hadj
  have hw' : w ∈ R.erase u := mem_erase.2 ⟨Ne.symm huw, hw⟩
  have hlt : nb G u R < #R - 1 := by
    have h1 : nb G u (R.erase u) = nb G u ((R.erase u).erase w) := by
      conv_lhs => rw [← insert_erase hw']
      rw [nb_insert _ _ _ (notMem_erase w _)]
      simp [hadj]
    have h2 := nb_le_card G u ((R.erase u).erase w)
    rw [card_erase_of_mem hw', card_erase_of_mem hu] at h2
    rw [← nb_erase_self]
    have : 2 ≤ #R := by
      have h3 := card_erase_of_mem hw'
      have h4 := card_erase_of_mem hu
      have h5 : 0 < #(R.erase u) := card_pos.2 ⟨w, hw'⟩
      omega
    omega
  have hsum : dsum G R < #R * (#R - 1) := by
    unfold dsum
    calc ∑ v ∈ R, nb G v R < ∑ _v ∈ R, (#R - 1) :=
          sum_lt_sum (fun v hv => nb_le_card_sub_one G v hv) ⟨u, hu, hlt⟩
      _ = #R * (#R - 1) := by rw [sum_const, smul_eq_mul]
  omega

lemma dsum_of_isClique {R : Finset V} (h : G.IsClique (R : Set V)) :
    dsum G R = #R * (#R - 1) := by
  unfold dsum
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  rw [← nb_erase_self, ← card_erase_of_mem hv, nb]
  rw [sum_congr rfl fun w hw => if_pos (h hv (mem_coe.2 (mem_erase.1 hw).2) (mem_erase.1 hw).1.symm)]
  simp

variable [Fintype V]

lemma nb_univ (v : V) : nb G v univ = G.degree v := by
  rw [nb_eq_card, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

lemma dsum_univ : dsum G univ = 2 * #G.edgeFinset := by
  rw [dsum, ← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun v _ => nb_univ G v

end Counting

/-! ### Potential -/

section Potential

variable {k : ℕ} (G : SimpleGraph V)

lemma pot_empty : pot k G ∅ = 0 := by simp [pot, dsum_empty]

lemma pot_singleton (v : V) : pot k G {v} = cA k := by
  simp [pot, dsum_singleton]

lemma pot_insert {v : V} {R : Finset V} (h : v ∉ R) :
    pot k G (insert v R) = pot k G R + cA k - 2 * ((k : ℤ) - 1) * nb G v R := by
  rw [pot, pot, dsum_insert G h, card_insert_of_notMem h]; push_cast; ring

lemma pot_erase {v : V} {R : Finset V} (h : v ∈ R) :
    pot k G R = pot k G (R.erase v) + cA k - 2 * ((k : ℤ) - 1) * nb G v (R.erase v) := by
  conv_lhs => rw [← insert_erase h]
  exact pot_insert G (notMem_erase v R)

lemma pot_union {S T : Finset V} (h : Disjoint S T) :
    pot k G (S ∪ T) = pot k G S + pot k G T - 2 * ((k : ℤ) - 1) * cross G S T := by
  rw [pot, pot, pot, dsum_union G h, card_union_of_disjoint h]; push_cast; ring

lemma pot_congr {H : SimpleGraph V} (R : Finset V)
    (h : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w ↔ H.Adj u w) : pot k G R = pot k H R := by
  rw [pot, pot, dsum_congr G R h]

lemma pot_mono_graph {H : SimpleGraph V} (hk : 1 ≤ k) (R : Finset V)
    (h : ∀ u ∈ R, ∀ w ∈ R, H.Adj u w → G.Adj u w) : pot k G R ≤ pot k H R := by
  have h1 := dsum_mono_graph G R h
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : ((k : ℤ) - 1) * (dsum H R : ℤ) ≤ ((k : ℤ) - 1) * (dsum G R : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by linarith)
  unfold pot
  linarith

lemma natCast_mul_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · push_cast [Nat.one_le_iff_ne_zero.2 h0.ne']; ring

/-- Potential of a set is at least the potential of a clique of the same size. -/
lemma pot_ge_clique (hk : 1 ≤ k) (R : Finset V) :
    cA k * (#R : ℤ) - ((k : ℤ) - 1) * ((#R : ℤ) * ((#R : ℤ) - 1)) ≤ pot k G R := by
  have h := dsum_le G R
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : (dsum G R : ℤ) ≤ (#R : ℤ) * ((#R : ℤ) - 1) := by
    rw [← natCast_mul_pred]; exact_mod_cast h
  have h3 : ((k : ℤ) - 1) * (dsum G R : ℤ) ≤ ((k : ℤ) - 1) * ((#R : ℤ) * ((#R : ℤ) - 1)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  unfold pot
  linarith

lemma pot_of_isClique {R : Finset V} (h : G.IsClique (R : Set V)) :
    pot k G R = cA k * (#R : ℤ) - ((k : ℤ) - 1) * ((#R : ℤ) * ((#R : ℤ) - 1)) := by
  rw [pot, dsum_of_isClique G h, natCast_mul_pred]

/-- If the potential is at most the potential of a clique of the same size, `R` is a clique. -/
lemma isClique_of_pot_le (hk : 2 ≤ k) {R : Finset V}
    (h : pot k G R ≤ cA k * (#R : ℤ) - ((k : ℤ) - 1) * ((#R : ℤ) * ((#R : ℤ) - 1))) :
    G.IsClique (R : Set V) := by
  apply isClique_of_dsum
  have hk' : (0 : ℤ) < (k : ℤ) - 1 := by
    have : (2 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  unfold pot at h
  have h1 : (#R : ℤ) * ((#R : ℤ) - 1) ≤ (dsum G R : ℤ) := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hk'
    linarith
  rw [← natCast_mul_pred] at h1
  exact_mod_cast h1

end Potential

/-! ### Colourings -/

section Colouring

variable (G : SimpleGraph V)

/-- `φ` is a proper colouring of `G[S]`. -/
def PropCol {c : ℕ} (φ : V → Fin c) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v

lemma colorable_induce_iff {c : ℕ} (hc : 0 < c) (S : Finset V) :
    (G.induce (S : Set V)).Colorable c ↔ ∃ φ : V → Fin c, PropCol G φ S := by
  constructor
  · rintro ⟨col⟩
    refine ⟨fun v => if h : v ∈ S then col ⟨v, h⟩ else ⟨0, hc⟩, ?_⟩
    intro u hu v hv huv
    simp only [hu, hv, ↓reduceDIte]
    exact col.valid (by simpa using huv)
  · rintro ⟨φ, hφ⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => φ v.1)
      (fun {a b} h => hφ a.1 a.2 b.1 b.2 (by simpa using h))⟩

lemma colorable_iff [Fintype V] {c : ℕ} :
    G.Colorable c ↔ ∃ φ : V → Fin c, PropCol G φ univ := by
  constructor
  · rintro ⟨col⟩
    exact ⟨fun v => col v, fun u _ v _ h => col.valid h⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨SimpleGraph.Coloring.mk φ (fun {a b} h => hφ a (mem_univ _) b (mem_univ _) h)⟩

lemma PropCol.mono {c : ℕ} {φ : V → Fin c} {S T : Finset V} (h : PropCol G φ T) (hST : S ⊆ T) :
    PropCol G φ S := fun u hu v hv huv => h u (hST hu) v (hST hv) huv

end Colouring

/-! ### Criticality, twins and the measure -/

section Measure

variable [Fintype V]

/-- `G` is `k`-vertex-critical: not `(k-1)`-colourable, every proper induced subgraph is. -/
def VCrit (k : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable (k - 1) ∧ ∀ S : Finset V, S ≠ univ → (G.induce (S : Set V)).Colorable (k - 1)

/-- `u` and `v` are distinct with the same closed neighbourhood. -/
def IsTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w, (G.Adj u w ∨ w = u) ↔ (G.Adj v w ∨ w = v)

/-- Number of ordered pairs of twins. -/
def twins (G : SimpleGraph V) : ℕ := #(univ.filter fun p : V × V => IsTwin G p.1 p.2)

/-- The measure: `G'` is "smaller" than `G` (fewer edges, or as many edges and more twins)
iff `mu G' < mu G`. -/
def mu (G : SimpleGraph V) : ℕ := (dsum G univ + 1) ^ 2 - twins G

lemma IsTwin.adj {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) : G.Adj u v := by
  have := (h.2 v).2 (Or.inr rfl)
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1.symm h.1

lemma twins_le (G : SimpleGraph V) : twins G ≤ dsum G univ := by
  rw [dsum_eq_card_pairs, twins, univ_product_univ]
  exact card_le_card fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp.adj

lemma mu_lt_of_dsum_lt {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : dsum H univ < dsum G univ) : mu H < mu G := by
  unfold mu
  have h1 := twins_le G
  have h2 : (dsum H univ + 1) ^ 2 ≤ dsum G univ ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : (dsum G univ + 1) ^ 2 = dsum G univ ^ 2 + 2 * dsum G univ + 1 := by ring
  omega

lemma mu_lt_of_twins_lt {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : dsum H univ = dsum G univ) (ht : twins G < twins H) : mu H < mu G := by
  unfold mu
  have h1 := twins_le H
  rw [h] at h1 ⊢
  have h3 : (dsum G univ + 1) ^ 2 = dsum G univ ^ 2 + 2 * dsum G univ + 1 := by ring
  omega

lemma mu_le {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : dsum H univ < dsum G univ ∨ (dsum H univ = dsum G univ ∧ twins G ≤ twins H)) :
    mu H ≤ mu G := by
  rcases h with h | ⟨h, ht⟩
  · exact (mu_lt_of_dsum_lt h).le
  · unfold mu; rw [h]; omega

/-- Hypothesis (13) of the paper (strong form): every graph smaller than the counterexample that
is not `(k-1)`-colourable has a vertex set of potential at most `k(k-3)` inducing a subgraph that
is not `(k-1)`-colourable and has minimum degree at least `k-1`. -/
def Small (k N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), mu H < N → ¬ H.Colorable (k - 1) →
    ∃ S : Finset W, pot k H S ≤ thr k ∧ ¬ (H.induce (S : Set W)).Colorable (k - 1) ∧
      ∀ v ∈ S, k - 1 ≤ nb H v S

/-- A minimal counterexample. -/
structure MinCx (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) : Prop where
  hk : 4 ≤ k
  crit : VCrit k G
  big : thr k < pot k G univ
  small : Small k (mu G)

end Measure

end KYGeneral
