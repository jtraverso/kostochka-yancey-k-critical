/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KYGeneral.K6a

/-!
# The case `k ≥ 6`: discharging (Claims 34, 35, 36)

Charges are rational. Rule R1 (`tau1`): a vertex `u` of degree `≥ k+1` keeps `k - 2/(k-1)` and
splits the rest equally among its neighbours of degree `k-1`. Rule R2 (`tau2`): a vertex `z` of
degree `k-1` in a `(k-1)`-clique gives `(k-3)/((k-1) t)` (`t` the size of its cluster) to each
neighbour of degree `k-1` lying in no `(k-1)`-clique.
-/

@[expose] public section

noncomputable section

open Classical Finset

namespace KYGeneral

variable {V : Type}

/-! ### Arithmetic -/

lemma g1_int (k t : ℤ) (hk : 7 ≤ k) (ht : 2 ≤ t) (htk : 2 * t ≤ k - 1) :
    (2 * t + 1) * (k - 3) * (t + 1) ≤ t * (k - 1 - t) * ((t - 1) * (k - 1) + 2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 ≤ s ∧ k = 2 * t + 1 + s := ⟨k - 1 - 2 * t, by omega, by ring⟩
  have key : t * (2 * t + 1 + s - 1 - t) * ((t - 1) * (2 * t + 1 + s - 1) + 2) -
      (2 * t + 1) * (2 * t + 1 + s - 3) * (t + 1) =
      2 * t ^ 4 - 6 * t ^ 3 + 4 * t + 2 + s * (3 * t ^ 3 - 5 * t ^ 2 - t - 1) +
        s ^ 2 * (t ^ 2 - t) := by ring
  rcases eq_or_lt_of_le ht with h2 | h3
  · subst h2
    have : 2 ≤ s := by omega
    nlinarith
  · have h3' : 3 ≤ t := by omega
    have a1 : 0 ≤ 2 * t ^ 3 * (t - 3) := by positivity
    have a2 : 0 ≤ s * (3 * t ^ 3 - 5 * t ^ 2 - t - 1) := by
      apply mul_nonneg hs
      nlinarith
    have a3 : 0 ≤ s ^ 2 * (t ^ 2 - t) := by
      apply mul_nonneg (sq_nonneg s); nlinarith
    nlinarith

/-- The inequality `g₁ ≥ 0` of Claim 36, Case 1. -/
lemma arith_g1 (k t : ℕ) (hk : 7 ≤ k) (ht : 2 ≤ t) (htk : 2 * t ≤ k - 1) :
    1 - 2 / ((k : ℚ) - 1) ≤ ((k : ℚ) - 1 - t) * (((t : ℚ) - 1 + 2 / ((k : ℚ) - 1)) / (2 * t + 1)) -
      ((k : ℚ) - 3) / (((k : ℚ) - 1) * t) := by
  have hi := g1_int k t (by exact_mod_cast hk) (by exact_mod_cast ht)
    (by have : ((2 * t : ℕ) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast htk
        push_cast [show 1 ≤ k by omega] at this; linarith)
  have hq : ((2 * (t : ℤ) + 1) * ((k : ℤ) - 3) * ((t : ℤ) + 1) : ℚ) ≤
      ((t : ℤ) * ((k : ℤ) - 1 - t) * (((t : ℤ) - 1) * ((k : ℤ) - 1) + 2) : ℚ) := by
    exact_mod_cast hi
  push_cast at hq
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (7 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have ht0 : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have h2t : (0 : ℚ) < 2 * t + 1 := by linarith
  rw [← sub_nonneg]
  have : ((k : ℚ) - 1 - t) * (((t : ℚ) - 1 + 2 / ((k : ℚ) - 1)) / (2 * t + 1)) -
      ((k : ℚ) - 3) / (((k : ℚ) - 1) * t) - (1 - 2 / ((k : ℚ) - 1)) =
      ((t : ℚ) * ((k : ℚ) - 1 - t) * (((t : ℚ) - 1) * ((k : ℚ) - 1) + 2) -
        (2 * t + 1) * ((k : ℚ) - 3) * (t + 1)) / (((k : ℚ) - 1) * (2 * t + 1) * t) := by
    field_simp
    ring
  rw [this]
  apply div_nonneg (by linarith) (by positivity)

/-- The inequality `g₂ ≥ 0` of Claim 36, Case 2. -/
lemma arith_g2 (k t : ℕ) (hk : 4 ≤ k) (ht : 2 ≤ t) (htk : t + 2 ≤ k) :
    1 - 2 / ((k : ℚ) - 1) ≤ ((k : ℚ) - t) * (((t : ℚ) - 1 + 2 / ((k : ℚ) - 1)) / ((k : ℚ) - 1 + t)) := by
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (4 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have htk' : (t : ℚ) + 2 ≤ k := by exact_mod_cast htk
  have hd : (0 : ℚ) < (k : ℚ) - 1 + t := by linarith
  rw [← sub_nonneg]
  have : ((k : ℚ) - t) * (((t : ℚ) - 1 + 2 / ((k : ℚ) - 1)) / ((k : ℚ) - 1 + t)) -
      (1 - 2 / ((k : ℚ) - 1)) =
      ((k : ℚ) + 1 + ((k : ℚ) - 1) * ((t : ℚ) - 2) * ((k : ℚ) - 2 - t)) /
        (((k : ℚ) - 1) * ((k : ℚ) - 1 + t)) := by
    field_simp
    ring
  rw [this]
  apply div_nonneg _ (by positivity)
  have : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((t : ℚ) - 2) * ((k : ℚ) - 2 - t) := by
    apply mul_nonneg (mul_nonneg hk1.le (by linarith)) (by linarith)
  linarith

/-- A lower bound for a quotient `num / lc` with `1 ≤ lc ≤ cap`. -/
lemma quot_ge {num lc cap tgt : ℚ} (hlc : 1 ≤ lc) (hcap : lc ≤ cap) (hnum : 0 ≤ num)
    (htgt : tgt * cap ≤ num) : tgt ≤ num / lc := by
  have hcap0 : 0 < cap := by linarith
  calc tgt ≤ num / cap := by rw [le_div_iff₀ hcap0]; exact htgt
    _ ≤ num / lc := div_le_div_of_nonneg_left hnum (by linarith) hcap

/-! ### The charges -/

variable [Fintype V]

/-- Vertices of degree `k-1`. -/
def lowS (k : ℕ) (G : SimpleGraph V) : Finset V := univ.filter fun v => nb G v univ = k - 1

/-- Rule R1. -/
def tau1 (k : ℕ) (G : SimpleGraph V) (u x : V) : ℚ :=
  if k + 1 ≤ nb G u univ ∧ nb G x univ = k - 1 ∧ G.Adj u x then
    ((nb G u univ : ℚ) - k + 2 / ((k : ℚ) - 1)) / (nb G u (lowS k G) : ℚ) else 0

/-- Rule R2. -/
def tau2 (k : ℕ) (G : SimpleGraph V) (z x : V) : ℚ :=
  if nb G z univ = k - 1 ∧ InK k G z ∧ nb G x univ = k - 1 ∧ ¬ InK k G x ∧ G.Adj z x then
    ((k : ℚ) - 3) / (((k : ℚ) - 1) * (#(clu G z) : ℚ)) else 0

/-- Final charge. -/
def fch (k : ℕ) (G : SimpleGraph V) (v : V) : ℚ :=
  (nb G v univ : ℚ) - ∑ x, (tau1 k G v x + tau2 k G v x) + ∑ u, (tau1 k G u v + tau2 k G u v)

variable {k : ℕ} {G : SimpleGraph V}

lemma tau1_nonneg (hk : 2 ≤ k) (u x : V) : 0 ≤ tau1 k G u x := by
  unfold tau1
  split_ifs with h
  · apply div_nonneg _ (by positivity)
    have : ((k + 1 : ℕ) : ℚ) ≤ nb G u univ := by exact_mod_cast h.1
    have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    push_cast at this
    have := div_pos (by norm_num : (0 : ℚ) < 2) hk1
    linarith
  · exact le_refl 0

lemma tau2_nonneg (hk : 3 ≤ k) (z x : V) : 0 ≤ tau2 k G z x := by
  unfold tau2
  split_ifs
  · apply div_nonneg
    · have : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    · apply mul_nonneg _ (by positivity)
      have : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
  · exact le_refl 0

lemma sum_fch (G : SimpleGraph V) (k : ℕ) : ∑ v, fch k G v = ∑ v, (nb G v univ : ℚ) := by
  unfold fch
  rw [sum_add_distrib, sum_sub_distrib, sum_comm (f := fun v x => tau1 k G v x + tau2 k G v x)]
  ring

lemma inn_ge (hk : 3 ≤ k) (v : V) (S : Finset V) :
    ∑ w ∈ S, tau1 k G w v ≤ ∑ u, (tau1 k G u v + tau2 k G u v) := by
  calc ∑ w ∈ S, tau1 k G w v ≤ ∑ u, tau1 k G u v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun u _ _ => tau1_nonneg (by omega) u v
    _ ≤ ∑ u, (tau1 k G u v + tau2 k G u v) :=
        sum_le_sum fun u _ => le_add_of_nonneg_right (tau2_nonneg hk u v)

lemma inn_ge2 (hk : 3 ≤ k) (v : V) (S : Finset V) :
    ∑ w ∈ S, tau2 k G w v ≤ ∑ u, (tau1 k G u v + tau2 k G u v) := by
  calc ∑ w ∈ S, tau2 k G w v ≤ ∑ u, tau2 k G u v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun u _ _ => tau2_nonneg hk u v
    _ ≤ ∑ u, (tau1 k G u v + tau2 k G u v) :=
        sum_le_sum fun u _ => le_add_of_nonneg_left (tau1_nonneg (by omega) u v)

lemma inn_zero (v : V) (hv : nb G v univ ≠ k - 1) :
    ∑ u, (tau1 k G u v + tau2 k G u v) = 0 := by
  refine sum_eq_zero fun u _ => ?_
  unfold tau1 tau2
  rw [if_neg (fun h => hv h.2.1), if_neg (fun h => hv h.2.2.1)]
  ring

lemma out_zero (v : V) (h1 : ¬ k + 1 ≤ nb G v univ) (h2 : ∀ x, ¬ (nb G v univ = k - 1 ∧
    InK k G v ∧ nb G x univ = k - 1 ∧ ¬ InK k G x ∧ G.Adj v x)) :
    ∑ x, (tau1 k G v x + tau2 k G v x) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold tau1 tau2
  rw [if_neg (fun h => h1 h.1), if_neg (h2 x)]
  ring

/-- Vertices of degree `≥ k+1` end with charge `≥ k - 2/(k-1)`. -/
lemma fch_H1 (hk : 3 ≤ k) {v : V} (hv : k + 1 ≤ nb G v univ) :
    (k : ℚ) - 2 / ((k : ℚ) - 1) ≤ fch k G v := by
  have hin := inn_zero (G := G) (k := k) v (by omega)
  have hout2 : ∑ x, tau2 k G v x = 0 := sum_eq_zero fun x _ => by
    unfold tau2; rw [if_neg (fun h => by have := h.1; omega)]
  have hcnt : #(univ.filter fun x => k + 1 ≤ nb G v univ ∧ nb G x univ = k - 1 ∧ G.Adj v x) =
      nb G v (lowS k G) := by
    rw [nb_eq_card G v (lowS k G)]; refine congrArg Finset.card ?_; ext x; simp [lowS, hv]
  have hout1 : ∑ x, tau1 k G v x = (nb G v (lowS k G) : ℚ) *
      (((nb G v univ : ℚ) - k + 2 / ((k : ℚ) - 1)) / (nb G v (lowS k G) : ℚ)) := by
    unfold tau1
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcnt]
  unfold fch
  rw [hin, sum_add_distrib, hout1, hout2]
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (3 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hd : ((k + 1 : ℕ) : ℚ) ≤ nb G v univ := by exact_mod_cast hv
  push_cast at hd
  have hc0 : 0 < 2 / ((k : ℚ) - 1) := div_pos (by norm_num) hk1
  rcases Nat.eq_zero_or_pos (nb G v (lowS k G)) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul, zero_add, add_zero, sub_zero]
    linarith
  · have hlc : (nb G v (lowS k G) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have e : (nb G v (lowS k G) : ℚ) * (((nb G v univ : ℚ) - k + 2 / ((k : ℚ) - 1)) /
        (nb G v (lowS k G) : ℚ)) = (nb G v univ : ℚ) - k + 2 / ((k : ℚ) - 1) := by
      field_simp
    rw [e]
    linarith

lemma fch_H0 {v : V} (hk : 2 ≤ k) (hv : nb G v univ = k) : fch k G v = k := by
  unfold fch
  rw [inn_zero v (by omega), out_zero v (by omega) (fun x h => by have := h.1; omega), hv]
  ring

end KYGeneral
