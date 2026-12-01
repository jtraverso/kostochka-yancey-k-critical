/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Claim21

/-!
# Deleting a set of vertices and gluing two non-adjacent vertices

`glueG G D a b` deletes the vertices of `D` and identifies `b` with `a` (the vertices of `D` and
`b` become isolated). Used in Claims 24 and 32.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-- Delete `D` and glue `b` onto `a`. -/
def glueG (G : SimpleGraph V) (D : Finset V) (a b : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun s t => s ∉ D ∧ t ∉ D ∧ s ≠ b ∧ t ≠ b ∧ (G.Adj s t ∨ (s = a ∧ G.Adj b t))

section Glue

variable {G : SimpleGraph V} {D : Finset V} {a b : V}

lemma glueG_adj_of_ne {s t : V} (hs : s ∉ D) (ht : t ∉ D) (hsb : s ≠ b) (htb : t ≠ b)
    (hsa : s ≠ a) (hta : t ≠ a) : (glueG G D a b).Adj s t ↔ G.Adj s t := by
  simp only [glueG, SimpleGraph.fromRel_adj, hs, ht, hsb, htb, hsa, hta, not_false_eq_true,
    true_and, false_and, or_false]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨G.ne_of_adj h, Or.inl h⟩

lemma glueG_adj_imp {s t : V} (h : (glueG G D a b).Adj s t) :
    s ∉ D ∧ t ∉ D ∧ s ≠ b ∧ t ≠ b ∧ s ≠ t ∧
      (G.Adj s t ∨ (s = a ∧ G.Adj b t) ∨ (t = a ∧ G.Adj b s)) := by
  simp only [glueG, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h | h⟩ := h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hne, by
      rcases h.2.2.2.2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')⟩
  · exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, hne, by
      rcases h.2.2.2.2 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (Or.inr h')⟩

lemma glueG_iso {x : V} (hx : x ∈ D ∨ x = b) (t : V) : ¬ (glueG G D a b).Adj x t := by
  intro h
  obtain ⟨h1, -, h3, -⟩ := glueG_adj_imp h
  rcases hx with hx | hx
  · exact h1 hx
  · exact h3 hx

lemma glueG_adj_of_G {s t : V} (hs : s ∉ D) (ht : t ∉ D) (hsb : s ≠ b) (htb : t ≠ b)
    (h : G.Adj s t) : (glueG G D a b).Adj s t := by
  simp only [glueG, SimpleGraph.fromRel_adj]
  exact ⟨G.ne_of_adj h, Or.inl ⟨hs, ht, hsb, htb, Or.inl h⟩⟩

lemma glueG_adj_a {t : V} (ha : a ∉ D) (ht : t ∉ D) (hab : a ≠ b) (htb : t ≠ b) (hta : t ≠ a)
    (h : G.Adj b t) : (glueG G D a b).Adj a t := by
  simp only [glueG, SimpleGraph.fromRel_adj]
  exact ⟨Ne.symm hta, Or.inl ⟨ha, ht, hab, htb, Or.inr ⟨rfl, h⟩⟩⟩

/-- A colouring of the glued graph gives a colouring of `G - D`. -/
lemma propCol_of_glueG [Fintype V] {c : ℕ} {φ : V → Fin c} (hφ : PropCol (glueG G D a b) φ univ)
    (ha : a ∉ D) (hab : a ≠ b) (hnab : ¬ G.Adj a b) :
    PropCol G (Function.update φ b (φ a)) (univ \ D) := by
  intro s hs t ht hst
  have hs' := (mem_sdiff.1 hs).2
  have ht' := (mem_sdiff.1 ht).2
  by_cases hsb : s = b
  · subst hsb
    have htb : t ≠ s := (G.ne_of_adj hst).symm
    have hta : t ≠ a := by rintro rfl; exact hnab hst.symm
    rw [Function.update_self, Function.update_of_ne htb]
    exact hφ a (mem_univ _) t (mem_univ _) (glueG_adj_a ha ht' hab htb hta hst)
  by_cases htb : t = b
  · subst htb
    have hsa : s ≠ a := by rintro rfl; exact hnab hst
    rw [Function.update_self, Function.update_of_ne hsb]
    exact (hφ a (mem_univ _) s (mem_univ _) (glueG_adj_a ha hs' hab hsb hsa hst.symm)).symm
  rw [Function.update_of_ne hsb, Function.update_of_ne htb]
  exact hφ s (mem_univ _) t (mem_univ _) (glueG_adj_of_G hs' ht' hsb htb hst)

/-- Gluing does not increase the number of edges. -/
lemma dsum_glueG_le (hnab : ¬ G.Adj a b) (S : Finset V) (hbS : b ∉ S) :
    dsum (glueG G D a b) S ≤ dsum G (insert b S) := by
  rw [dsum_eq_card_pairs, dsum_eq_card_pairs]
  refine card_le_card_of_injOn (fun q => if G.Adj q.1 q.2 then q else if q.1 = a then (b, q.2)
    else (q.1, b)) ?_ ?_
  · intro q hq
    have hq' := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq'.1
    obtain ⟨-, -, -, -, hne, h⟩ := glueG_adj_imp hq'.2
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_insert]
    split_ifs with h1 h2
    · exact ⟨⟨Or.inr hq1, Or.inr hq2⟩, h1⟩
    · rcases h with h | h | h
      · exact absurd h h1
      · exact ⟨⟨Or.inl rfl, Or.inr hq2⟩, h.2⟩
      · exact absurd (h.1.trans h2.symm) hne.symm
    · rcases h with h | h | h
      · exact absurd h h1
      · exact absurd h.1 h2
      · exact ⟨⟨Or.inr hq1, Or.inl rfl⟩, h.2.symm⟩
  · have hinv : ∀ q ∈ ((S ×ˢ S).filter fun p => (glueG G D a b).Adj p.1 p.2),
        (fun p : V × V => if p.1 = b then (a, p.2) else if p.2 = b then (p.1, a) else p)
          (if G.Adj q.1 q.2 then q else if q.1 = a then (b, q.2) else (q.1, b)) = q := by
      intro q hq
      obtain ⟨-, -, hs, ht, hne, h⟩ := glueG_adj_imp (mem_filter.1 hq).2
      obtain ⟨s, t⟩ := q
      simp only at hs ht hne h ⊢
      by_cases h1 : G.Adj s t
      · simp [h1, hs, ht]
      · by_cases h2 : s = a
        · subst h2; simp [h1]
        · have h3 : t = a := by
            rcases h with h | h | h
            · exact absurd h h1
            · exact absurd h.1 h2
            · exact h.1
          subst h3; simp [h1, h2, hs]
    intro q1 hq1 q2 hq2 he
    rw [← hinv q1 (mem_coe.1 hq1), ← hinv q2 (mem_coe.1 hq2)]
    simp only at he ⊢
    rw [he]

end Glue

end KYGeneral
