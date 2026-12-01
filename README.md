# Kostochka–Yancey: Ore's conjecture is almost true, in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of the main theorem of

> A. V. Kostochka and M. Yancey, *Ore's conjecture is almost true*, J. Combin. Theory Ser. B 109
> (2014) 73–101, arXiv:1209.1050.

**Theorem 3.** If `k ≥ 4` and `G` is a `k`-critical graph on `n` vertices, then
`|E(G)| ≥ ⌈((k+1)(k-2)n - k(k-3)) / (2(k-1))⌉`.

## Statements (`KYGeneralChallenge.lean`, namespace `KYGeneralThm`)

```lean
def IsCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ G.Colorable (k - 1) ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

theorem kostochka_yancey {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 4 ≤ k)
    (hG : IsCritical G k) :
    ⌈((((k : ℤ) + 1) * ((k : ℤ) - 2) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) - 3) : ℤ) : ℚ) /
      (2 * ((k : ℚ) - 1))⌉ ≤ (Nat.card G.edgeSet : ℤ)
```

together with the integer form `kostochka_yancey_int`
(`2(k-1)|E| ≥ (k+1)(k-2)n - k(k-3)`), the existence part of **Theorem 5**
(`colorable_of_sparse`: if every nonempty `W ⊆ V` has `(k-2)(k+1)|W| - 2(k-1)e(G[W]) > k(k-3)`, then
`G` is `(k-1)`-colourable), and the sharpness for `n = k` (`isCritical_top`: `K_k` is `k`-critical;
`top_attains`: it attains the bound).

`IsCritical` is the paper's definition: a proper subgraph may lose vertices or edges.

## Proof (`KYGeneral/`)

The proof follows the potential method of the paper, with the potential
`ρ_k(R) = (k-2)(k+1)|R| - 2(k-1)e(G[R])` and a minimal counterexample in the order "fewer edges,
or as many edges and more pairs of vertices with equal closed neighbourhoods"
(`Basic.lean`, `Found.lean`).

* `Found.lean`: degrees `≥ k-1`, edge cuts of size `≥ k-1` (via Hall's theorem), and the
  induction.
* `Claim15.lean`: the graph `Y(G, R, φ)` (Definition 13, Claim 14) and Claim 15.
* `Claim17.lean`: Lemma 16 and Claim 17.
* `Twins.lean`, `Claim21.lean`: Claims 18, 20, 21 and the replacement of a vertex by a twin copy.
* `Lemma10.lean`: kernel-perfect orientations (Lemmas 8, 9), Lemma 10 and Corollary 11.
* `Glue.lean`, `K5.lean`: the case `k = 5` (Claims 24–29).
* `K6a.lean`, `K6b.lean`, `K6c.lean`: the case `k ≥ 6` (Claims 30–36 and the discharging).
* `Main.lean`: assembly. The case `k = 4` is imported from the registered formalization of
  Kostochka–Yancey's *Ore's conjecture for k = 4* (`Grotzsch.five_mul_card_le`,
  PALOMAR-2026-10-13-000005, jtraverso/grotzsch-ore @ ff6d512, pinned lake dependency, no code
  copied).

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
