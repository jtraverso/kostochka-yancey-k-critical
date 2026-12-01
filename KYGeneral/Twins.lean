/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Claim17

/-!
# Cliques, twins and clusters: Claims 18, 20 and 21

* `MinCx.unique_clique`: two `(k-1)`-cliques inside a `k`-set coincide (from Claim 15);
* `MinCx.claim18`: two vertices of degree `k-1` in a common `(k-1)`-clique are twins;
* `MinCx.claim20`: a cluster contained in a `(k-1)`-clique has at most `(k-1)/2` vertices;
* `MinCx.twin_replace`: the potential argument for replacing a vertex by a twin copy of a vertex
  of degree `k-1` (used in Claims 21 and 30);
* `MinCx.claim21`: of two adjacent non-twin vertices of degree `k-1`, the one with the larger
  cluster lies in a `(k-1)`-clique, and the other one has no twin.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-! ### Closed neighbourhoods and twins -/

/-- The closed neighbourhood `N[u]`. -/
def clN (G : SimpleGraph V) [Fintype V] (u : V) : Finset V := insert u (univ.filter (G.Adj u))

/-- `u` and `v` have the same closed neighbourhood. -/
def SameN (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w, (G.Adj u w ∨ w = u) ↔ (G.Adj v w ∨ w = v)

/-- The cluster (class of vertices with the same closed neighbourhood) of `v`. -/
def clu (G : SimpleGraph V) [Fintype V] (v : V) : Finset V := univ.filter (SameN G v)

/-- `X` is a `(k-1)`-clique. -/
def IsKc (k : ℕ) (G : SimpleGraph V) (X : Finset V) : Prop := #X = k - 1 ∧ G.IsClique (X : Set V)

section Basic

variable {G : SimpleGraph V}

lemma SameN.refl (u : V) : SameN G u u := fun _ => Iff.rfl

lemma SameN.symm {u v : V} (h : SameN G u v) : SameN G v u := fun w => (h w).symm

lemma SameN.trans {u v w : V} (h1 : SameN G u v) (h2 : SameN G v w) : SameN G u w :=
  fun x => (h1 x).trans (h2 x)

lemma SameN.adj {u v : V} (h : SameN G u v) (hne : u ≠ v) : G.Adj u v := by
  rcases (h v).2 (Or.inr rfl) with h1 | h1
  · exact h1
  · exact absurd h1.symm hne

lemma SameN.adj_iff {u v : V} (h : SameN G u v) {w : V} (hu : w ≠ u) (hv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w := by
  have := h w
  constructor
  · intro h1; rcases this.1 (Or.inl h1) with h2 | h2
    · exact h2
    · exact absurd h2 hv
  · intro h1; rcases this.2 (Or.inl h1) with h2 | h2
    · exact h2
    · exact absurd h2 hu

lemma isTwin_iff {u v : V} : IsTwin G u v ↔ u ≠ v ∧ SameN G u v := Iff.rfl

variable [Fintype V]

lemma mem_clN {u w : V} : w ∈ clN G u ↔ w = u ∨ G.Adj u w := by simp [clN]

lemma card_clN (u : V) : #(clN G u) = nb G u univ + 1 := by
  rw [clN, card_insert_of_notMem (by simp), nb_eq_card]

lemma clN_eq_of_sameN {u v : V} (h : SameN G u v) : clN G u = clN G v := by
  ext w; rw [mem_clN, mem_clN]
  have := h w
  constructor
  · rintro (rfl | h1)
    · rcases this.1 (Or.inr rfl) with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2
    · rcases this.1 (Or.inl h1) with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2
  · rintro (rfl | h1)
    · rcases this.2 (Or.inr rfl) with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2
    · rcases this.2 (Or.inl h1) with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2

lemma SameN.nb_eq {u v : V} (h : SameN G u v) : nb G u univ = nb G v univ := by
  have := congrArg card (clN_eq_of_sameN h)
  rw [card_clN, card_clN] at this; omega

lemma mem_clu {v u : V} : u ∈ clu G v ↔ SameN G v u := by simp [clu]

lemma self_mem_clu (v : V) : v ∈ clu G v := mem_clu.2 (SameN.refl v)

lemma clu_subset_clN (v : V) : clu G v ⊆ clN G v := by
  intro u hu
  rw [mem_clN]
  by_cases h : u = v
  · exact Or.inl h
  · exact Or.inr ((mem_clu.1 hu).adj (Ne.symm h))

lemma clu_eq_of_sameN {u v : V} (h : SameN G u v) : clu G u = clu G v := by
  ext w; rw [mem_clu, mem_clu]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- Neighbourhood of a vertex of degree `k-1` in a `(k-1)`-clique: `N(x) = X - x + a`. -/
lemma nbhd_of_clique {k : ℕ} {x : V} {X : Finset V} (hX : IsKc k G X) (hx : x ∈ X)
    (hdeg : nb G x univ = k - 1) (hk : 2 ≤ k) :
    ∃ a, a ∉ X ∧ ∀ w, G.Adj x w ↔ (w ∈ X ∧ w ≠ x) ∨ w = a := by
  set N := univ.filter (G.Adj x) with hN
  have hsub : X.erase x ⊆ N := by
    intro w hw
    obtain ⟨hwx, hwX⟩ := mem_erase.1 hw
    exact mem_filter.2 ⟨mem_univ _, hX.2 hx hwX (Ne.symm hwx)⟩
  have hcN : #N = k - 1 := by rw [hN, ← nb_eq_card]; exact hdeg
  have hcd : #(N \ X.erase x) = 1 := by
    rw [card_sdiff_of_subset hsub, hcN, card_erase_of_mem hx, hX.1]; omega
  obtain ⟨a, ha⟩ := card_eq_one.1 hcd
  have haN : a ∈ N \ X.erase x := by rw [ha]; exact mem_singleton_self a
  obtain ⟨haN1, haN2⟩ := mem_sdiff.1 haN
  have hxa : G.Adj x a := (mem_filter.1 haN1).2
  refine ⟨a, fun haX => haN2 (mem_erase.2 ⟨(G.ne_of_adj hxa).symm, haX⟩), fun w => ?_⟩
  constructor
  · intro hw
    by_cases hwX : w ∈ X.erase x
    · exact Or.inl ⟨(mem_erase.1 hwX).2, (mem_erase.1 hwX).1⟩
    · right
      have : w ∈ N \ X.erase x := mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hw⟩, hwX⟩
      rw [ha] at this; exact mem_singleton.1 this
  · rintro (⟨hwX, hwx⟩ | rfl)
    · exact hX.2 hx hwX (Ne.symm hwx)
    · exact hxa

end Basic

/-! ### Claims 18 and 20 -/

section Claims

variable [Fintype V] {k : ℕ} {G : SimpleGraph V}

/-- Two distinct `(k-1)`-cliques cannot lie in a set of `k` vertices. -/
theorem MinCx.unique_clique (hG : MinCx k G) {X Y : Finset V} (hX : IsKc k G X) (hY : IsKc k G Y)
    (hXY : #(X ∪ Y) ≤ k) : X = Y := by
  have hk := hG.hk
  by_contra hne
  have hYX : (Y \ X).Nonempty := by
    rw [sdiff_nonempty]
    intro hsub
    exact hne (eq_of_subset_of_card_le hsub (by rw [hX.1, hY.1])).symm
  have hcU : #(X ∪ Y) = #X + #(Y \ X) := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  have hX1 := hX.1
  have h1 : #(Y \ X) = 1 := by have := card_pos.2 hYX; omega
  obtain ⟨y0, hy0⟩ := card_eq_one.1 h1
  have hy0Y : y0 ∈ Y := (mem_sdiff.1 (hy0 ▸ mem_singleton_self y0 : y0 ∈ Y \ X)).1
  have hy0X : y0 ∉ X := (mem_sdiff.1 (hy0 ▸ mem_singleton_self y0 : y0 ∈ Y \ X)).2
  have hUnion : X ∪ Y = insert y0 X := by
    rw [← union_sdiff_self_eq_union, hy0, union_comm, ← insert_eq]
  have hXY2 : #(X ∩ Y) = k - 2 := by
    have := card_union_add_card_inter X Y
    rw [hcU, h1, hX.1, hY.1] at this; omega
  have hnb : k - 2 ≤ nb G y0 X := by
    rw [nb_eq_card, ← hXY2]
    apply card_le_card
    intro w hw
    obtain ⟨hwX, hwY⟩ := mem_inter.1 hw
    exact mem_filter.2 ⟨hwX, hY.2 hy0Y hwY (fun h => hy0X (h ▸ hwX))⟩
  have hpot := pot_insert G (k := k) hy0X
  rw [pot_of_isClique G hX.2, hX.1, ← hUnion] at hpot
  have hne' : X ∪ Y ≠ univ := by
    intro he
    have := hG.card_ge
    rw [← card_univ, ← he] at this; omega
  have h2 : 2 ≤ #(X ∪ Y) := by rw [hcU, h1, hX.1]; omega
  have := hG.pot_gt_cA hne' h2
  have hnb' : ((k - 2 : ℕ) : ℤ) ≤ nb G y0 X := by exact_mod_cast hnb
  push_cast [show 2 ≤ k by omega, show 1 ≤ k by omega] at hpot hnb'
  unfold cA at this hpot
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma two_sdr {c : ℕ} (F : Finset (Fin c)) (hF : 2 ≤ #F) {α β : Fin c} (hab : α ≠ β) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ x ≠ α ∧ y ≠ β := by
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by omega : 1 < #F)
  by_cases h1 : p ≠ α ∧ q ≠ β
  · exact ⟨p, hp, q, hq, hpq, h1.1, h1.2⟩
  by_cases h2 : q ≠ α ∧ p ≠ β
  · exact ⟨q, hq, p, hp, Ne.symm hpq, h2.1, h2.2⟩
  exfalso
  rw [not_and_or, not_not, not_not] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hpq (h1.trans h2.symm)
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)
  · exact hpq (h2.trans h1.symm)

/-- **Claim 18.** -/
theorem MinCx.claim18 (hG : MinCx k G) {x y : V} (hxy : x ≠ y) (hx : nb G x univ = k - 1)
    (hy : nb G y univ = k - 1) {X : Finset V} (hX : IsKc k G X) (hxX : x ∈ X) (hyX : y ∈ X) :
    SameN G x y := by
  have hk := hG.hk
  by_contra hns
  obtain ⟨a, haX, ha⟩ := nbhd_of_clique hX hxX hx (by omega)
  obtain ⟨b, hbX, hb⟩ := nbhd_of_clique hX hyX hy (by omega)
  have hab : a ≠ b := by
    rintro rfl
    apply hns
    intro w
    by_cases hwx : w = x
    · subst hwx
      simp only [or_true, true_iff]
      left; rw [hb]; exact Or.inl ⟨hxX, hxy⟩
    by_cases hwy : w = y
    · subst hwy
      simp only [or_true, iff_true]
      left; rw [ha]; exact Or.inl ⟨hyX, Ne.symm hxy⟩
    simp only [hwx, hwy, or_false]
    rw [ha, hb]
    tauto
  set T := (univ.erase x).erase y with hT
  have hmemT : ∀ v, v ∈ T ↔ v ≠ x ∧ v ≠ y := by intro v; simp [hT, and_comm]
  have hxa : G.Adj x a := (ha a).2 (Or.inr rfl)
  have hyb : G.Adj y b := (hb b).2 (Or.inr rfl)
  have haT : a ∈ T := (hmemT a).2 ⟨(G.ne_of_adj hxa).symm, fun h => haX (h ▸ hyX)⟩
  have hbT : b ∈ T := (hmemT b).2 ⟨fun h => hbX (h ▸ hxX), (G.ne_of_adj hyb).symm⟩
  set H := addPairs G T [(a, b)] with hH
  have hTu : T ≠ univ := fun he => ((hmemT x).1 (he ▸ mem_univ x)).1 rfl
  -- `H` is smaller
  have hmu : mu H < mu G := by
    apply mu_lt_of_dsum_lt
    have h1 := dsum_addPairs_le (G := G) T univ [(a, b)]
    rw [univ_inter] at h1
    have hS : Disjoint T {x, y} := by
      rw [disjoint_right]; intro v hv h
      rcases mem_insert.1 hv with rfl | hv
      · exact ((hmemT _).1 h).1 rfl
      · exact ((hmemT _).1 h).2 (mem_singleton.1 hv)
    have hTS : T ∪ {x, y} = univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true, hmemT]; tauto
    have h2 := dsum_union G hS
    rw [hTS] at h2
    have h3 : 2 ≤ cross G T {x, y} := by
      rw [cross_comm]
      unfold cross
      rw [sum_pair hxy]
      have e1 : 1 ≤ nb G x T := by
        rw [nb_eq_card]; exact card_pos.2 ⟨a, mem_filter.2 ⟨haT, hxa⟩⟩
      have e2 : 1 ≤ nb G y T := by
        rw [nb_eq_card]; exact card_pos.2 ⟨b, mem_filter.2 ⟨hbT, hyb⟩⟩
      omega
    rw [← hH] at h1
    simp only [List.length_singleton] at h1
    omega
  have hpotH : ∀ S : Finset V, S.Nonempty → thr k < pot k H S := by
    intro S hS
    have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hcA : thr k < cA k := by rw [cA_eq]; linarith
    have hS1 : (1 : ℤ) ≤ #S := by exact_mod_cast card_pos.2 hS
    have hcApos : 0 < cA k := lt_of_le_of_lt (thr_nonneg (by omega)) hcA
    rcases Nat.lt_or_ge #(S ∩ T) 2 with hs | hs
    · rw [pot, dsum_addPairs_small T S _ (by omega)]
      push_cast; nlinarith
    · have h1 := dsum_addPairs_le (G := G) T S [(a, b)]
      have h3 : S ∩ T ≠ univ := fun he => hTu (eq_univ_of_forall fun v =>
        (mem_inter.1 (he ▸ mem_univ v : v ∈ S ∩ T)).2)
      have h4 := hG.pot_ge_two h3 hs
      have h5 : (#(S ∩ T) : ℤ) ≤ #S := by exact_mod_cast card_le_card inter_subset_left
      have h6 : ((dsum H S : ℕ) : ℤ) ≤ (dsum G (S ∩ T) : ℤ) + 2 := by
        have : ((dsum H S : ℕ) : ℤ) ≤ (dsum G (S ∩ T) : ℤ) + 2 * (([(a, b)] : List (V × V)).length : ℤ) := by
          exact_mod_cast h1
        simpa using this
      unfold pot at h4 ⊢
      have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
      have := mul_le_mul_of_nonneg_left h6 hk1
      have := mul_le_mul_of_nonneg_left h5 hcApos.le
      unfold thr
      nlinarith
  obtain ⟨φ, hφ⟩ := hG.colorable_of H hmu hpotH
  have hφT : PropCol G φ T := fun u hu v hv huv => hφ u (mem_univ _) v (mem_univ _) (by
    simp only [hH, addPairs, SimpleGraph.fromRel_adj]
    exact ⟨G.ne_of_adj huv, Or.inl ⟨hu, hv, Or.inl huv⟩⟩)
  have hφab : φ a ≠ φ b := hφ a (mem_univ _) b (mem_univ _) (by
    simp only [hH, addPairs, SimpleGraph.fromRel_adj]
    exact ⟨hab, Or.inl ⟨haT, hbT, Or.inr (by simp)⟩⟩)
  -- extend to `x` and `y`
  set X' := (X.erase x).erase y
  have hX' : #X' = k - 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hyX⟩), card_erase_of_mem hxX, hX.1]; omega
  set F := univ \ X'.image φ
  have hF : 2 ≤ #F := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_image_le (s := X') (f := φ)
    omega
  obtain ⟨cx, hcx, cy, hcy, hcxy, hcxa, hcyb⟩ := two_sdr F hF hφab
  have hfree : ∀ c ∈ F, ∀ w ∈ X', φ w ≠ c := by
    intro c hc w hw he
    exact (mem_sdiff.1 hc).2 (mem_image.2 ⟨w, hw, he⟩)
  have hX'mem : ∀ w, w ∈ X' ↔ w ∈ X ∧ w ≠ x ∧ w ≠ y := by
    intro w; simp only [X', mem_erase]; tauto
  have step1 := hφT.insert G x cx (fun w hw hxw => by
    rcases (ha w).1 hxw with ⟨hwX, hwx⟩ | rfl
    · exact hfree cx hcx w ((hX'mem w).2 ⟨hwX, hwx, ((hmemT w).1 hw).2⟩)
    · exact Ne.symm hcxa)
  have step2 := step1.insert G y cy (fun w hw hyw => by
    rcases mem_insert.1 hw with rfl | hw
    · rw [Function.update_self]; exact hcxy
    · rw [Function.update_of_ne ((hmemT w).1 hw).1]
      rcases (hb w).1 hyw with ⟨hwX, hwy⟩ | rfl
      · exact hfree cy hcy w ((hX'mem w).2 ⟨hwX, ((hmemT w).1 hw).1, hwy⟩)
      · exact Ne.symm hcyb)
  have hall : insert y (insert x T) = univ := by
    ext v; simp only [mem_insert, mem_univ, iff_true, hmemT]; tauto
  rw [hall] at step2
  exact hG.not_propCol _ step2

/-- **Claim 20** (second part): a cluster inside a `(k-1)`-clique has at most `(k-1)/2`
vertices. -/
theorem MinCx.claim20 (hG : MinCx k G) {v : V} (hv : nb G v univ = k - 1) {X : Finset V}
    (hX : IsKc k G X) (hvX : v ∈ X) : 2 * #(clu G v) ≤ k - 1 := by
  have hk := hG.hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  obtain ⟨u, huX, hu⟩ := nbhd_of_clique hX hvX hv (by omega)
  have hvu : G.Adj v u := (hu u).2 (Or.inr rfl)
  -- every vertex of the cluster is in `X` and adjacent to `u`
  have hT : ∀ t ∈ clu G v, t ∈ X ∧ G.Adj u t := by
    intro t ht
    have hs := mem_clu.1 ht
    by_cases htv : t = v
    · subst htv; exact ⟨hvX, hvu.symm⟩
    have htu : t ≠ u := by
      rintro rfl
      -- then `X + u` is a `k`-clique
      have hcl : G.IsClique ((insert t X : Finset V) : Set V) := by
        rw [coe_insert]
        refine hX.2.insert fun w hw htw => ?_
        by_cases hwv : w = v
        · rw [hwv]; exact hvu.symm
        · exact (hs.adj_iff hwv (Ne.symm htw)).1 (hX.2 hvX hw (Ne.symm hwv))
      have hp := pot_of_isClique G (k := k) hcl
      rw [card_insert_of_notMem huX, hX.1] at hp
      have := hG.pot_gt_thr (insert_nonempty t X)
      push_cast [show 1 ≤ k by omega] at hp
      unfold thr cA at *
      nlinarith
    have hvt : G.Adj v t := hs.adj (Ne.symm htv)
    rcases (hu t).1 hvt with ⟨htX, -⟩ | rfl
    · exact ⟨htX, ((hs.adj_iff (G.ne_of_adj hvu).symm (Ne.symm htu)).1 hvu).symm⟩
    · exact absurd rfl htu
  by_contra hcon
  push Not at hcon
  have hnb : #(clu G v) ≤ nb G u X := by
    rw [nb_eq_card]
    exact card_le_card fun t ht => mem_filter.2 ⟨(hT t ht).1, (hT t ht).2⟩
  have hpot := pot_insert G (k := k) huX
  rw [pot_of_isClique G hX.2, hX.1] at hpot
  have hne : insert u X ≠ univ := by
    intro he
    have := hG.card_ge
    rw [← card_univ, ← he, card_insert_of_notMem huX, hX.1] at this; omega
  have h2 : 2 ≤ #(insert u X) := by rw [card_insert_of_notMem huX, hX.1]; omega
  have := hG.pot_ge_two hne h2
  have hc : (k : ℤ) ≤ 2 * (#(clu G v) : ℤ) := by
    have : k ≤ 2 * #(clu G v) := by omega
    exact_mod_cast this
  have hnb' : ((#(clu G v) : ℕ) : ℤ) ≤ nb G u X := by exact_mod_cast hnb
  push_cast [show 1 ≤ k by omega] at hpot
  unfold cA at hpot
  nlinarith

end Claims

end KYGeneral
