/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.K6c
public import Grotzsch.Ore

/-!
# The Kostochka–Yancey theorem for all `k ≥ 4`

For `k ≥ 5` the theorem is obtained from the minimal counterexample (Sections 3 and 4.2–4.3 of
the paper). For `k = 4` we use the registered formalization of Kostochka–Yancey's
*Ore's conjecture for `k = 4`* (`Grotzsch.five_mul_card_le`, PALOMAR-2026-10-13-000005), applied
to an edge-minimal spanning non-`3`-colourable subgraph.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type} [Fintype V]

theorem pot_le_of_vcrit_ge5 {k : ℕ} (hk : 5 ≤ k) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), VCrit k G → pot k G univ ≤ thr k :=
  main_induction (by omega) fun V _ G hG => by
    rcases Nat.lt_or_ge k 6 with h | h
    · have : k = 5 := by omega
      subst this; exact hG.false5
    · exact hG.false6 h

lemma card_edgeFinset_eq_ncard (G : SimpleGraph V) [Fintype G.edgeSet] :
    #G.edgeFinset = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- The case `k = 4`, from the registered entry. -/
theorem edges_four {G : SimpleGraph V} (hG : VCrit 4 G) :
    5 * Fintype.card V ≤ 3 * G.edgeSet.ncard + 2 := by
  have hex : ∃ n, ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.Colorable 3 ∧ H.edgeSet.ncard = n :=
    ⟨_, G, le_rfl, hG.1, rfl⟩
  obtain ⟨H, hHG, hHc, hHn⟩ := Nat.find_spec hex
  have hmin : ∀ H' : SimpleGraph V, H' ≤ G → H'.edgeSet.ncard < H.edgeSet.ncard →
      H'.Colorable 3 := by
    intro H' h1 h2
    by_contra hc
    exact Nat.find_min hex (hHn ▸ h2) ⟨H', h1, hc, rfl⟩
  have hcrit : Grotzsch.IsCritical4 H := by
    refine ⟨hHc, fun v => ?_, fun e he => ?_⟩
    · have hne : univ.erase v ≠ univ := by
        intro h
        have := mem_univ v
        rw [← h] at this
        exact notMem_erase v univ this
      obtain ⟨φ, hφ⟩ := (colorable_induce_iff G (by norm_num) _).1 (hG.2 _ hne)
      have hset : ({w | w ≠ v} : Set V) = ((univ.erase v : Finset V) : Set V) := by
        ext w; simp
      rw [hset]
      exact (colorable_induce_iff H (by norm_num) _).2 ⟨φ, fun a ha b hb hab =>
        hφ a ha b hb (hHG hab)⟩
    · apply hmin _ (le_trans (SimpleGraph.deleteEdges_le (G := H) {e}) hHG)
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.sdiff_singleton_ssubset.2 he
  have h := Grotzsch.five_mul_card_le H hcrit
  rw [card_edgeFinset_eq_ncard] at h
  have : H.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hHG) (Set.toFinite _)
  omega

/-- **Theorem 3**, potential form, for vertex-critical graphs. -/
theorem pot_le_of_vcrit {k : ℕ} (hk : 4 ≤ k) {G : SimpleGraph V} (hG : VCrit k G) :
    pot k G univ ≤ thr k := by
  rcases Nat.lt_or_ge k 5 with h4 | h5
  · have : k = 4 := by omega
    subst this
    have h := edges_four hG
    rw [pot, dsum_univ, card_edgeFinset_eq_ncard, card_univ]
    unfold cA thr
    have : (5 : ℤ) * Fintype.card V ≤ 3 * G.edgeSet.ncard + 2 := by exact_mod_cast h
    push_cast
    linarith
  · exact pot_le_of_vcrit_ge5 h5 V G hG

/-- Every graph that is not `(k-1)`-colourable has a vertex set of potential at most `k(k-3)`. -/
theorem exists_dense {k : ℕ} (hk : 4 ≤ k) {G : SimpleGraph V} (hc : ¬ G.Colorable (k - 1)) :
    ∃ S : Finset V, S.Nonempty ∧ pot k G S ≤ thr k := by
  have hs : Small k (mu G + 1) := small_of (by omega) fun W _ H _ hH => pot_le_of_vcrit hk hH
  obtain ⟨S, hS, hScol, -⟩ := hs V G (Nat.lt_succ_self _) hc
  refine ⟨S, ?_, hS⟩
  rcases S.eq_empty_or_nonempty with rfl | h
  · exfalso; apply hScol
    exact (colorable_induce_iff G (by omega) ∅).2 ⟨fun _ => ⟨0, by omega⟩,
      fun x hx => absurd hx (notMem_empty x)⟩
  · exact h

lemma dsum_eq_two_ncard_induce (G : SimpleGraph V) (S : Finset V) :
    dsum G S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  rw [← dsum_induce, dsum_univ, card_edgeFinset_eq_ncard]

end KYGeneral
