/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.Glue
public import KYGeneral.Lemma10

/-!
# The case `k = 5` (Section 4.2 of the paper)

Claims 24, 25 and 27 and the discharging argument (Claims 28, 29): a minimal counterexample for
`k = 5` cannot exist.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-- `v` lies in a `(k-1)`-clique. -/
def InK (k : ℕ) (G : SimpleGraph V) (v : V) : Prop := ∃ X : Finset V, IsKc k G X ∧ v ∈ X

section K5

variable [Fintype V] {G : SimpleGraph V}

lemma dsum_lt_of_del {D : Finset V} {x a : V} (hx : x ∈ D) (ha : a ∉ D) (hxa : G.Adj x a) :
    dsum G (univ \ D) < dsum G univ := by
  have h := dsum_union G (disjoint_sdiff_self_left : Disjoint (univ \ D) D)
  rw [sdiff_union_of_subset (subset_univ D)] at h
  have : 1 ≤ cross G (univ \ D) D := by
    rw [cross_comm]
    unfold cross
    calc 1 ≤ nb G x (univ \ D) := by
          rw [nb_eq_card]; exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, ha⟩, hxa⟩⟩
      _ ≤ ∑ u ∈ D, nb G u (univ \ D) := single_le_sum (fun _ _ => Nat.zero_le _) hx
  omega

/-- **Claim 24.** For `k = 5`, a vertex of degree `4` has no twin. -/
theorem MinCx.claim24 (hG : MinCx 5 G) {x y : V} (hxy : x ≠ y) (hs : SameN G x y)
    (hx : nb G x univ = 4) : False := by
  have hy : nb G y univ = 4 := by rw [← hs.nb_eq, hx]
  set C := clN G x with hC
  have hCy : clN G y = C := (clN_eq_of_sameN hs).symm
  have hcardC : #C = 5 := by rw [hC, card_clN, hx]
  have hxadj : ∀ w ∈ C, w ≠ x → G.Adj x w := fun w hw hwx => by
    rcases mem_clN.1 hw with h | h
    · exact absurd h hwx
    · exact h
  have hyadj : ∀ w ∈ C, w ≠ y → G.Adj y w := fun w hw hwy => by
    rw [← hCy] at hw
    rcases mem_clN.1 hw with h | h
    · exact absurd h hwy
    · exact h
  have hyC : y ∈ C := mem_clN.2 (Or.inr (hs.adj hxy))
  have hxC : x ∈ C := mem_clN.2 (Or.inl rfl)
  -- `N[x]` is not a clique
  obtain ⟨a, haC, b, hbC, hab, hnab⟩ : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hcon
    push Not at hcon
    have hcl : G.IsClique (C : Set V) := fun u hu w hw huw => hcon u hu w hw huw
    have := hG.pot_gt_thr ⟨x, hxC⟩
    rw [pot_of_isClique G hcl, hcardC] at this
    norm_num [cA, thr] at this
  have hne : ∀ w ∈ C, ∀ w' ∈ C, w ≠ w' → ¬ G.Adj w w' → w ≠ x ∧ w ≠ y := by
    intro w hw w' hw' hww' hn
    refine ⟨fun h => hn ?_, fun h => hn ?_⟩
    · rw [h]; exact hxadj w' hw' (fun h' => hww' (h.trans h'.symm))
    · rw [h]; exact hyadj w' hw' (fun h' => hww' (h.trans h'.symm))
  obtain ⟨hax, hay⟩ := hne a haC b hbC hab hnab
  obtain ⟨hbx, hby⟩ := hne b hbC a haC (Ne.symm hab) (fun h => hnab h.symm)
  set D : Finset V := {x, y} with hD
  have haD : a ∉ D := by simp [hD, hax, hay]
  have hbD : b ∉ D := by simp [hD, hbx, hby]
  set H := glueG G D a b with hH
  -- `H` is smaller
  have hmu : mu H < mu G := by
    apply mu_lt_of_dsum_lt
    have hiso : ∀ z ∈ univ \ (univ \ insert b D), nb H z univ = 0 := by
      intro z hz
      have : z ∈ D ∨ z = b := by
        simp only [mem_sdiff, mem_univ, true_and, not_not, mem_insert] at hz; tauto
      unfold nb; exact sum_eq_zero fun w _ => if_neg (glueG_iso this w)
    rw [dsum_eq_of_isolated H (subset_univ _) hiso]
    have h1 := dsum_glueG_le (D := D) hnab (univ \ insert b D) (by simp)
    rw [← hH] at h1
    have h2 : insert b (univ \ insert b D) = univ \ D := by
      ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (rfl | h); exact hbD; exact fun h' => h (Or.inr h')
      · intro h; by_cases hzb : z = b; exact Or.inl hzb; exact Or.inr (by tauto)
    rw [h2] at h1
    have := dsum_lt_of_del (G := G) (mem_insert_self x {y}) haD (hxadj a haC hax)
    omega
  -- `H` is not 4-colourable
  have hnc : ¬ H.Colorable (5 - 1) := by
    intro hcol
    obtain ⟨φ, hφ⟩ := (colorable_iff H).1 hcol
    have hφ1 := propCol_of_glueG hφ haD hab hnab
    set φ1 := Function.update φ b (φ a)
    set T0 := ((C.erase x).erase y).erase b
    have hT0 : #T0 = 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hby, mem_erase.2 ⟨hbx, hbC⟩⟩),
        card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hyC⟩), card_erase_of_mem hxC, hcardC]
    have hφ1a : φ1 a = φ a := Function.update_of_ne hab _ _
    have haT0 : a ∈ T0 := mem_erase.2 ⟨hab, mem_erase.2 ⟨hay, mem_erase.2 ⟨hax, haC⟩⟩⟩
    have hcover : ∀ w ∈ C, w ≠ x → w ≠ y → ∃ w' ∈ T0, φ1 w' = φ1 w := by
      intro w hw hwx hwy
      by_cases hwb : w = b
      · refine ⟨a, haT0, ?_⟩
        rw [hwb, hφ1a]; simp [φ1]
      · exact ⟨w, mem_erase.2 ⟨hwb, mem_erase.2 ⟨hwy, mem_erase.2 ⟨hwx, hw⟩⟩⟩, rfl⟩
    obtain ⟨cx, hcx⟩ := exists_free_color φ1 T0 (by omega)
    obtain ⟨cy, hcyx, hcy⟩ := exists_free_color' φ1 T0 {cx} (by simp [hT0])
    have st1 := hφ1.insert G x cx (fun w hw hxw => by
      obtain ⟨w', hw', he⟩ := hcover w (mem_clN.2 (Or.inr hxw)) (G.ne_of_adj hxw).symm
        (fun h => (mem_sdiff.1 hw).2 (by simp [hD, h]))
      rw [← he]; exact hcx w' hw')
    have st2 := st1.insert G y cy (fun w hw hyw => by
      rcases mem_insert.1 hw with rfl | hw
      · rw [Function.update_self]; intro h; exact hcyx (by simp [h])
      · have hwx : w ≠ x := fun h => (mem_sdiff.1 hw).2 (by simp [hD, h])
        rw [Function.update_of_ne hwx]
        obtain ⟨w', hw', he⟩ := hcover w (by rw [← hCy]; exact mem_clN.2 (Or.inr hyw)) hwx
          (G.ne_of_adj hyw).symm
        rw [← he]; exact hcy w' hw')
    have hall : insert y (insert x (univ \ D)) = univ := by
      ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and, hD, mem_singleton]; tauto
    rw [hall] at st2
    exact hG.not_propCol _ st2
  obtain ⟨S, hSpot, hScol, hSdeg⟩ := hG.small V H hmu hnc
  have hnotS : ∀ z, (z ∈ D ∨ z = b) → z ∉ S := by
    intro z hz hzS
    have := hSdeg z hzS
    have h0 : nb H z S = 0 := by
      unfold nb; exact sum_eq_zero fun w _ => if_neg (glueG_iso hz w)
    omega
  have hbS : b ∉ S := hnotS b (Or.inr rfl)
  have hxS : x ∉ S := hnotS x (Or.inl (by simp [hD]))
  have hyS : y ∉ S := hnotS y (Or.inl (by simp [hD]))
  have haS : a ∈ S := by
    by_contra haS
    have hSu : S ≠ univ := fun he => hxS (he ▸ mem_univ x)
    obtain ⟨φ, hφ⟩ := hG.propCol hSu
    apply hScol
    refine (colorable_induce_iff H (by norm_num) S).2 ⟨φ, fun s hs t ht hst => hφ s hs t ht ?_⟩
    have hsD : s ∉ D := fun h => hnotS s (Or.inl h) hs
    have htD : t ∉ D := fun h => hnotS t (Or.inl h) ht
    exact (glueG_adj_of_ne hsD htD (fun h => hbS (h ▸ hs)) (fun h => hbS (h ▸ ht))
      (fun h => haS (h ▸ hs)) (fun h => haS (h ▸ ht))).1 hst
  set W := insert b S with hW
  have hpW : pot 5 G W ≤ thr 5 + cA 5 := by
    have h1 := dsum_glueG_le (D := D) hnab S hbS
    unfold pot at hSpot ⊢
    rw [card_insert_of_notMem hbS]
    push_cast
    have : ((dsum H S : ℕ) : ℤ) ≤ dsum G W := by exact_mod_cast h1
    nlinarith
  have hyW : y ∉ W := by simp [hW, hyS, hby.symm]
  have hxW : x ∉ insert y W := by simp [hW, hxS, hbx.symm, hxy]
  have hWsub : W ⊆ univ \ D := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_sdiff.2 ⟨mem_univ _, hbD⟩
    · exact mem_sdiff.2 ⟨mem_univ _, fun h => hnotS z (Or.inl h) hz⟩
  have hp1 := pot_insert G (k := 5) hyW
  have hp2 := pot_insert G (k := 5) hxW
  by_cases hWD : W = univ \ D
  · -- `W ∪ {x, y}` is everything
    have hnby : nb G y W = 3 := by
      have := nb_univ_split (G := G) y D
      have hDc : Dᶜ = W := by rw [hWD, compl_eq_univ_sdiff]
      rw [hDc, hy] at this
      have h2 : nb G y D = 1 := by
        rw [hD, nb_insert _ _ _ (by simp [hxy]), nb_singleton]
        simp [(hs.adj hxy).symm]
      omega
    have hnbx : nb G x (insert y W) = 4 := by
      have hIW : insert y W = univ.erase x := by
        ext z; simp only [mem_insert, mem_erase, mem_univ, and_true, hWD, mem_sdiff, true_and,
          hD, mem_singleton]; constructor
        · rintro (rfl | h); exact Ne.symm hxy; tauto
        · intro h; by_cases hzy : z = y; exact Or.inl hzy; exact Or.inr (by tauto)
      rw [hIW, nb_erase_self, hx]
    have hU : insert x (insert y W) = univ := by
      ext z; simp only [mem_insert, mem_univ, iff_true, hWD, mem_sdiff, true_and, hD,
        mem_singleton]; tauto
    have := hG.big
    rw [← hU, hp2, hp1, hnby, hnbx] at this
    norm_num [cA, thr] at hpW this
    linarith
  · set U := insert x (insert y W)
    have hUu : U ≠ univ := by
      intro he
      apply hWD
      apply subset_antisymm hWsub
      intro z hz
      have hzU : z ∈ U := he ▸ mem_univ z
      simp only [U, mem_insert] at hzU
      have hzD : z ∉ D := (mem_sdiff.1 hz).2
      rcases hzU with rfl | rfl | h
      · exact absurd (by simp [hD]) hzD
      · exact absurd (by simp [hD]) hzD
      · exact h
    have hnby : 2 ≤ nb G y W := by
      rw [nb_eq_card]
      have : ({a, b} : Finset V) ⊆ W.filter (G.Adj y) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨mem_insert_of_mem haS, hyadj z haC hay.symm⟩
        · exact mem_filter.2 ⟨mem_insert_self _ _, hyadj z hbC hby.symm⟩
      have := card_le_card this
      rwa [card_pair hab] at this
    have hnbx : 3 ≤ nb G x (insert y W) := by
      rw [nb_eq_card]
      have : ({y, a, b} : Finset V) ⊆ (insert y W).filter (G.Adj x) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.2 ⟨mem_insert_self _ _, hs.adj hxy⟩
        · exact mem_filter.2 ⟨mem_insert_of_mem (mem_insert_of_mem haS), hxadj z haC hax.symm⟩
        · exact mem_filter.2 ⟨mem_insert_of_mem (mem_insert_self _ _), hxadj z hbC hbx.symm⟩
      have := card_le_card this
      rwa [card_insert_of_notMem (by simp [hay.symm, hby.symm]), card_pair hab] at this
    have hpU : pot 5 G U ≤ 2 * ((5 : ℕ) - 2 : ℤ) * ((5 : ℕ) - 1 : ℤ) := by
      have e1 : (2 : ℤ) ≤ nb G y W := by exact_mod_cast hnby
      have e2 : (3 : ℤ) ≤ nb G x (insert y W) := by exact_mod_cast hnbx
      simp only [U]
      rw [hp2, hp1]
      norm_num [cA, thr] at hpW ⊢
      linarith
    have h2 : 2 ≤ #U := by
      have : ({x, y} : Finset V) ⊆ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
      have := card_le_card this
      rwa [card_pair hxy] at this
    obtain ⟨-, hcl⟩ := hG.claim17 hUu h2 hpU
    exact hnab (hcl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haS)))
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hab)

lemma MinCx.clu_eq_one5 (hG : MinCx 5 G) {x : V} (hx : nb G x univ = 4) : #(clu G x) = 1 := by
  rw [card_eq_one]
  refine ⟨x, eq_singleton_iff_unique_mem.2 ⟨self_mem_clu x, fun t ht => ?_⟩⟩
  by_contra htx
  exact hG.claim24 (Ne.symm htx) (mem_clu.1 ht) hx

/-- **Claim 25 (a).** -/
theorem MinCx.claim25a (hG : MinCx 5 G) {X : Finset V} (hX : IsKc 5 G X) {x y : V} (hxX : x ∈ X)
    (hyX : y ∈ X) (hxy : x ≠ y) (hx : nb G x univ = 4) (hy : nb G y univ = 4) : False :=
  hG.claim24 hxy (hG.claim18 hxy hx hy hX hxX hyX) hx

/-- **Claim 25 (b).** -/
theorem MinCx.claim25b (hG : MinCx 5 G) {x y : V} (hxy : G.Adj x y) (hx : nb G x univ = 4)
    (hy : nb G y univ = 4) : InK 5 G x := by
  have hns : ¬ SameN G x y := fun h => hG.claim24 (G.ne_of_adj hxy) h hx
  have hX := hG.claim21 hxy hx hy hns (by rw [hG.clu_eq_one5 hx, hG.clu_eq_one5 hy])
  exact ⟨_, hX, mem_erase.2 ⟨G.ne_of_adj hxy, mem_clN.2 (Or.inl rfl)⟩⟩

/-- **Section 4.2:** there is no minimal counterexample for `k = 5`. -/
theorem MinCx.false5 (hG : MinCx 5 G) : False := by
  have hdeg : ∀ v, 4 ≤ nb G v univ := fun v => hG.nb_ge v
  set H5 := univ.filter fun v => nb G v univ = 5 ∧ ¬ InK 5 G v
  set L5 := univ.filter fun v => nb G v univ = 4 ∧ ¬ InK 5 G v
  have hHL : Disjoint L5 H5 := by
    rw [disjoint_left]; intro v h1 h2
    have := (mem_filter.1 h1).2.1; have := (mem_filter.1 h2).2.1; omega
  have hLind : ∀ u ∈ L5, ∀ v ∈ L5, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact (mem_filter.1 hu).2.2 (hG.claim25b huv (mem_filter.1 hu).2.1 (mem_filter.1 hv).2.1)
  -- Claim 27
  have h27 : cross G L5 H5 ≤ 3 * #H5 + #L5 := by
    rcases Nat.lt_or_ge (#L5 + #H5) 3 with hs | hs
    · have := cross_le G L5 H5
      have : #L5 * #H5 ≤ 3 * #H5 + #L5 := by
        rcases Nat.lt_or_ge #L5 2 with h | h
        · nlinarith
        · have : #H5 = 0 := by omega
          rw [this]; simp
      omega
    · have := cor11_ii (G := G) (k := 5) (by norm_num) hG.crit _ L5 H5 rfl hHL hLind
        (fun a ha => (mem_filter.1 ha).2.1) (fun b hb => (mem_filter.1 hb).2.1) hs
      omega
  -- discharging
  set τ : V → V → ℕ := fun u v => if G.Adj u v ∧ u ∉ H5 ∧ 5 ≤ nb G u univ then 1 else 0
  set out : V → ℕ := fun v => ∑ w, τ v w
  set inn : V → ℕ := fun v => ∑ u, τ u v
  have hio : ∑ v, out v = ∑ v, inn v := sum_comm
  have hout_le : ∀ v, out v ≤ (if v ∉ H5 ∧ 5 ≤ nb G v univ then nb G v univ else 0) := by
    intro v
    simp only [out, τ]
    split_ifs with h
    · rw [nb_univ, ← G.card_neighborFinset_eq_degree, ← card_filter]
      exact card_le_card fun w hw => by simp at hw ⊢; exact hw.1
    · refine le_of_eq (sum_eq_zero fun w _ => if_neg ?_)
      rintro ⟨-, h1, h2⟩; exact h ⟨h1, h2⟩
  have hin_ge : ∀ v (S : Finset V), (∀ u ∈ S, G.Adj u v ∧ u ∉ H5 ∧ 5 ≤ nb G u univ) →
      #S ≤ inn v := by
    intro v S hS
    simp only [inn, τ]
    rw [← card_filter]
    exact card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, hS u hu⟩
  -- clique-mates of a vertex in a `K₄` have large degree, except at most one
  have hclq : ∀ v (X : Finset V), IsKc 5 G X → v ∈ X →
      2 ≤ #((X.erase v).filter fun u => 5 ≤ nb G u univ) ∧
      (nb G v univ = 4 → #((X.erase v).filter fun u => 5 ≤ nb G u univ) = 3) := by
    intro v X hX hvX
    have hXe : #(X.erase v) = 3 := by rw [card_erase_of_mem hvX, hX.1]
    have hlow : #((X.erase v).filter fun u => ¬ 5 ≤ nb G u univ) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      by_contra hab
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      exact hG.claim25a hX (mem_of_mem_erase ha1) (mem_of_mem_erase hb1) hab
        (by have := hdeg a; omega) (by have := hdeg b; omega)
    have hsplit := card_filter_add_card_filter_not (s := X.erase v)
      (fun u => 5 ≤ nb G u univ)
    refine ⟨by omega, fun hv4 => ?_⟩
    have : #((X.erase v).filter fun u => ¬ 5 ≤ nb G u univ) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro u hu hlo
      exact hG.claim25a hX hvX (mem_of_mem_erase hu) (Ne.symm (mem_erase.1 hu).1) hv4
        (by have := hdeg u; omega)
    omega
  have hgive : ∀ v (X : Finset V), IsKc 5 G X → v ∈ X →
      ∀ u ∈ (X.erase v).filter (fun u => 5 ≤ nb G u univ), G.Adj u v ∧ u ∉ H5 ∧ 5 ≤ nb G u univ := by
    intro v X hX hvX u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    refine ⟨hX.2 (mem_of_mem_erase hu1) hvX (mem_erase.1 hu1).1, fun h => ?_, hu2⟩
    exact (mem_filter.1 h).2.2 ⟨X, hX, mem_of_mem_erase hu1⟩
  -- the per-vertex inequality
  have hv : ∀ v, 27 + 3 * (if v ∈ H5 then 1 else 0) + (if v ∈ L5 then 1 else 0) + out v ≤
      6 * nb G v univ + inn v + (if v ∈ L5 then nb G v H5 else 0) := by
    intro v
    have ho := hout_le v
    by_cases hvH : v ∈ H5
    · have hvL : v ∉ L5 := disjoint_right.1 hHL hvH
      simp only [hvH, hvL, if_true, if_false, not_true_eq_false, false_and] at ho ⊢
      have := (mem_filter.1 hvH).2.1
      omega
    by_cases hvL : v ∈ L5
    · simp only [hvH, hvL, if_true, if_false] at ho ⊢
      have hv4 := (mem_filter.1 hvL).2.1
      have hvK := (mem_filter.1 hvL).2.2
      have ho0 : out v = 0 := by
        have : ¬ (v ∉ H5 ∧ 5 ≤ nb G v univ) := by omega
        simp only [this, if_false] at ho; omega
      -- all neighbours have degree `≥ 5`
      have hS : ∀ u ∈ (univ.filter (G.Adj v)) \ H5, G.Adj u v ∧ u ∉ H5 ∧ 5 ≤ nb G u univ := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
        have huv : G.Adj v u := (mem_filter.1 hu1).2
        refine ⟨huv.symm, hu2, ?_⟩
        by_contra hlo
        exact hvK (hG.claim25b huv hv4 (by have := hdeg u; omega))
      have h1 := hin_ge v _ hS
      have h2 : #((univ.filter (G.Adj v)) \ H5) + nb G v H5 = 4 := by
        have : #((univ.filter (G.Adj v)) \ H5) = nb G v H5ᶜ := by
          rw [nb_eq_card]; congr 1; ext u; simp [and_comm]
        rw [this, add_comm, ← nb_univ_split, hv4]
      omega
    · simp only [hvH, hvL, if_false, not_false_eq_true, true_and] at ho ⊢
      rcases Nat.lt_or_ge (nb G v univ) 6 with h6 | h6
      · rcases Nat.lt_or_ge (nb G v univ) 5 with h5 | h5
        · -- degree 4, in a `K₄`
          have hv4 : nb G v univ = 4 := by have := hdeg v; omega
          have hvK : InK 5 G v := by
            by_contra h; exact hvL (mem_filter.2 ⟨mem_univ _, hv4, h⟩)
          obtain ⟨X, hX, hvX⟩ := hvK
          have h1 := hin_ge v _ (hgive v X hX hvX)
          have h2 := (hclq v X hX hvX).2 hv4
          have : out v = 0 := by
            have : ¬ 5 ≤ nb G v univ := by omega
            simp only [this, if_false] at ho; omega
          omega
        · -- degree 5, in a `K₄`
          have hv5 : nb G v univ = 5 := by omega
          have hvK : InK 5 G v := by
            by_contra h; exact hvH (mem_filter.2 ⟨mem_univ _, hv5, h⟩)
          obtain ⟨X, hX, hvX⟩ := hvK
          have h1 := hin_ge v _ (hgive v X hX hvX)
          have h2 := (hclq v X hX hvX).1
          simp only [h5, if_true] at ho
          omega
      · have : out v ≤ nb G v univ := by split_ifs at ho <;> omega
        omega
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hv v
  simp only [sum_add_distrib] at hsum
  rw [hio] at hsum
  have e1 : ∑ v : V, (if v ∈ H5 then 1 else 0) = #H5 := by
    rw [sum_boole]; congr 1; ext v; simp
  have e2 : ∑ v : V, (if v ∈ L5 then 1 else 0) = #L5 := by
    rw [sum_boole]; congr 1; ext v; simp
  have e3 : ∑ v : V, (if v ∈ L5 then nb G v H5 else 0) = cross G L5 H5 := by
    rw [← sum_filter]; unfold cross; congr 1; ext v; simp
  have e4 : ∑ v : V, 6 * nb G v univ = 6 * dsum G univ := by rw [← mul_sum]; rfl
  rw [← mul_sum, e1, e2, e3, e4] at hsum
  simp only [sum_const, card_univ, smul_eq_mul] at hsum
  have hbig := hG.big
  unfold pot at hbig
  rw [card_univ] at hbig
  norm_num [cA, thr] at hbig
  have : (27 : ℤ) * Fintype.card V ≤ 6 * dsum G univ := by exact_mod_cast (by omega :
    27 * Fintype.card V ≤ 6 * dsum G univ)
  linarith

end K5

end KYGeneral
