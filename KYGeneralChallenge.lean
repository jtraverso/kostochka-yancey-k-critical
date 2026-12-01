/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Kostochka–Yancey: Ore's conjecture is almost true

A. V. Kostochka and M. Yancey, *Ore's conjecture is almost true*, J. Combin. Theory Ser. B 109
(2014) 73–101, arXiv:1209.1050.

A graph `G` is `k`-critical if it is not `(k-1)`-colourable but every proper subgraph of `G` is
`(k-1)`-colourable (a proper subgraph may lose vertices or edges; here `G.Subgraph` with
`H ≠ ⊤`).

**Theorem 3.** If `k ≥ 4` and `G` is `k`-critical on `n` vertices, then
`|E(G)| ≥ ⌈((k+1)(k-2) n - k(k-3)) / (2(k-1))⌉` (`KYGeneralThm.kostochka_yancey`; the
integer form `kostochka_yancey_int`).

**Theorem 5** (existence part): if every nonempty vertex set `W` satisfies
`(k-2)(k+1)|W| - 2(k-1) e(G[W]) > k(k-3)`, then `G` is `(k-1)`-colourable
(`KYGeneralThm.colorable_of_sparse`).

**Sharpness for `n = k`:** `K_k` is `k`-critical and attains the bound
(`KYGeneralThm.isCritical_top`, `KYGeneralThm.top_attains`).
-/

@[expose] public section

namespace KYGeneralThm

/-- `G` is `k`-critical: it is not `(k-1)`-colourable, but every proper subgraph is. -/
def IsCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ G.Colorable (k - 1) ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

/-- **Kostochka–Yancey, Theorem 3** (integer form): every `k`-critical graph with `k ≥ 4` on `n`
vertices satisfies `2(k-1)|E| ≥ (k+1)(k-2)n - k(k-3)`. -/
theorem kostochka_yancey_int {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (hG : IsCritical G k) :
    ((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) ≤
      2 * ((k : ℤ) - 1) * (Nat.card G.edgeSet : ℤ) := by
  sorry

/-- **Kostochka–Yancey, Theorem 3**: every `k`-critical graph with `k ≥ 4` on `n` vertices has at
least `⌈((k+1)(k-2)n - k(k-3)) / (2(k-1))⌉` edges. -/
theorem kostochka_yancey {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (hG : IsCritical G k) :
    ⌈((((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) : ℤ) : ℚ) /
      (2 * ((k : ℚ) - 1))⌉ ≤ (Nat.card G.edgeSet : ℤ) := by
  sorry

/-- **Kostochka–Yancey, Theorem 5** (existence of the colouring): if every nonempty vertex set
`W` has `(k-2)(k+1)|W| - 2(k-1) e(G[W]) > k(k-3)`, then `G` is `(k-1)`-colourable. -/
theorem colorable_of_sparse {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (h : ∀ W : Finset V, W.Nonempty →
      (k : ℤ) * ((k : ℤ) - 3) < ((k : ℤ) - 2) * ((k : ℤ) + 1) * (W.card : ℤ) -
        2 * ((k : ℤ) - 1) * (Nat.card (G.induce (W : Set V)).edgeSet : ℤ)) :
    G.Colorable (k - 1) := by
  sorry

/-- The complete graph `K_k` is `k`-critical (for `k ≥ 1`). -/
theorem isCritical_top (k : ℕ) (hk : 1 ≤ k) : IsCritical (⊤ : SimpleGraph (Fin k)) k := by
  sorry

/-- `K_k` attains the bound of Theorem 3: `2(k-1)|E(K_k)| = (k+1)(k-2)k - k(k-3)`. -/
theorem top_attains (k : ℕ) :
    2 * ((k : ℤ) - 1) * (Nat.card (⊤ : SimpleGraph (Fin k)).edgeSet : ℤ) =
      ((k : ℤ) + 1) * ((k : ℤ) - 2) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 3) := by
  sorry

end KYGeneralThm
