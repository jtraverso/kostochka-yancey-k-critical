/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import KYGeneral.Main

/-!
# Kostochka–Yancey: Ore's conjecture is almost true (solution)

Restates the definitions and theorems of `KYGeneralChallenge` and proves them from the library
`KYGeneral`.
-/

@[expose] public section

namespace KYGeneralThm

/-- `G` is `k`-critical: it is not `(k-1)`-colourable, but every proper subgraph is. -/
def IsCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ G.Colorable (k - 1) ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

open Classical Finset KYGeneral

lemma vcrit_of_isCritical {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsCritical G k) : VCrit k G := by
  refine ⟨hG.1, fun S hS => ?_⟩
  set H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V) with hH
  have hne : H ≠ ⊤ := by
    intro he
    apply hS
    have : H.verts = (⊤ : G.Subgraph).verts := by rw [he]
    simp only [hH, SimpleGraph.Subgraph.induce_verts, SimpleGraph.Subgraph.verts_top] at this
    exact eq_univ_of_forall fun x => by
      have : x ∈ (S : Set V) := this ▸ Set.mem_univ x
      exact mem_coe.1 this
  obtain ⟨c⟩ := hG.2 H hne
  exact ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v.1, by simp [hH]⟩)
    (fun {a b} hab => c.valid (by simpa [hH] using hab))⟩

lemma natCard_edgeSet {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq _

/-- **Kostochka–Yancey, Theorem 3** (integer form). -/
theorem kostochka_yancey_int {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (hG : IsCritical G k) :
    ((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) ≤
      2 * ((k : ℤ) - 1) * (Nat.card G.edgeSet : ℤ) := by
  have h := pot_le_of_vcrit hk (vcrit_of_isCritical hG)
  rw [pot, dsum_univ, card_edgeFinset_eq_ncard, card_univ] at h
  rw [natCard_edgeSet]
  unfold cA thr at h
  push_cast at h
  linarith

/-- **Kostochka–Yancey, Theorem 3**. -/
theorem kostochka_yancey {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (hG : IsCritical G k) :
    ⌈((((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) : ℤ) : ℚ) /
      (2 * ((k : ℚ) - 1))⌉ ≤ (Nat.card G.edgeSet : ℤ) := by
  have h := kostochka_yancey_int G k hk hG
  rw [Int.ceil_le]
  have hk1 : (0 : ℚ) < 2 * ((k : ℚ) - 1) := by
    have : (4 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  rw [div_le_iff₀ hk1]
  have : ((((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) : ℤ) : ℚ)
      ≤ ((2 * ((k : ℤ) - 1) * (Nat.card G.edgeSet : ℤ) : ℤ) : ℚ) := by exact_mod_cast h
  push_cast at this ⊢
  linarith

/-- **Kostochka–Yancey, Theorem 5** (existence of the colouring). -/
theorem colorable_of_sparse {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (h : ∀ W : Finset V, W.Nonempty →
      (k : ℤ) * ((k : ℤ) - 3) < ((k : ℤ) - 2) * ((k : ℤ) + 1) * (W.card : ℤ) -
        2 * ((k : ℤ) - 1) * (Nat.card (G.induce (W : Set V)).edgeSet : ℤ)) :
    G.Colorable (k - 1) := by
  by_contra hc
  obtain ⟨S, hS, hpot⟩ := exists_dense hk hc
  have := h S hS
  rw [pot, dsum_eq_two_ncard_induce] at hpot
  rw [natCard_edgeSet] at this
  unfold cA thr at hpot
  push_cast at hpot
  have hX : ((k : ℤ) - 2) * ((k : ℤ) + 1) * (#S : ℤ) - ((k : ℤ) - 1) *
      (2 * (((G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℤ)) ≤ (k : ℤ) * ((k : ℤ) - 3) := hpot
  have hY : (k : ℤ) * ((k : ℤ) - 3) < ((k : ℤ) - 2) * ((k : ℤ) + 1) * (#S : ℤ) -
      2 * ((k : ℤ) - 1) * (((G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℤ) := this
  linarith

/-- The complete graph `K_k` is `k`-critical (for `k ≥ 1`). -/
theorem isCritical_top (k : ℕ) (hk : 1 ≤ k) : IsCritical (⊤ : SimpleGraph (Fin k)) k := by
  refine ⟨?_, fun H hH => ?_⟩
  · rintro ⟨c⟩
    have hinj : Function.Injective c := by
      intro a b hab
      by_contra hne
      exact c.valid (show (⊤ : SimpleGraph (Fin k)).Adj a b from hne) hab
    have := Fintype.card_le_of_injective c hinj
    simp at this
    omega
  · by_cases hv : H.verts = Set.univ
    · -- a missing edge
      obtain ⟨a, b, hab, hnab⟩ : ∃ a b, a ≠ b ∧ ¬ H.Adj a b := by
        by_contra hcon
        push Not at hcon
        apply hH
        ext x y
        · simp [hv]
        · simp only [SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj]
          exact ⟨fun h => H.adj_sub h |>.ne, fun h => hcon x y h⟩
      have hcard : #(univ.erase b) = k - 1 := by
        rw [card_erase_of_mem (mem_univ b)]; simp
      let e := (univ.erase b).equivFin
      let ψ : Fin k → Fin (k - 1) := fun x =>
        if hx : x = b then Fin.cast hcard (e ⟨a, mem_erase.2 ⟨hab, mem_univ a⟩⟩)
        else Fin.cast hcard (e ⟨x, mem_erase.2 ⟨hx, mem_univ x⟩⟩)
      have key : ∀ x y, x ≠ b → y ≠ b → ψ x = ψ y → x = y := by
        intro x y hx hy he
        simp only [ψ, hx, hy, ↓reduceDIte] at he
        have := e.injective (Fin.cast_injective _ he)
        exact congrArg Subtype.val this
      have hψb : ψ b = ψ a := by
        simp only [ψ, ↓reduceDIte, hab]
      refine ⟨SimpleGraph.Coloring.mk (fun x => ψ x.1) ?_⟩
      intro x y hxy
      have hxy' : H.Adj x.1 y.1 := hxy
      have hne : x.1 ≠ y.1 := H.adj_sub hxy' |>.ne
      intro he
      by_cases hx : x.1 = b <;> by_cases hy : y.1 = b
      · exact hne (hx.trans hy.symm)
      · rw [hx, hψb] at he
        have := key a y.1 hab hy he
        rw [hx, ← this] at hxy'
        exact hnab hxy'.symm
      · rw [hy, hψb] at he
        have := key x.1 a hx hab he
        rw [hy, this] at hxy'
        exact hnab hxy'
      · exact hne (key x.1 y.1 hx hy he)
    · -- a missing vertex
      obtain ⟨v, hvH⟩ : ∃ v, v ∉ H.verts := by
        by_contra hcon
        push Not at hcon
        exact hv (Set.eq_univ_of_forall hcon)
      have hlt : Fintype.card H.verts < Fintype.card (Fin k) :=
        Fintype.card_subtype_lt hvH
      have hle : Fintype.card H.verts ≤ Fintype.card (Fin (k - 1)) := by
        simp at hlt ⊢; omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
      exact ⟨SimpleGraph.Coloring.mk f (fun {x y} hxy he => (H.coe.ne_of_adj hxy) (f.injective he))⟩

/-- `K_k` attains the bound of Theorem 3. -/
theorem top_attains (k : ℕ) :
    2 * ((k : ℤ) - 1) * (Nat.card (⊤ : SimpleGraph (Fin k)).edgeSet : ℤ) =
      ((k : ℤ) + 1) * ((k : ℤ) - 2) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 3) := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp
  · have h2' : (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have : ((2 * k.choose 2 : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by rw [h2]
      push_cast [Nat.one_le_iff_ne_zero.2 hpos.ne'] at this
      exact this
    linear_combination ((k : ℤ) - 1) * h2'

end KYGeneralThm
