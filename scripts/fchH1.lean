lemma fch_H1 (hk : 3 ≤ k) {v : V} (hv : k + 1 ≤ nb G v univ) :
    (k : ℚ) - 2 / ((k : ℚ) - 1) ≤ fch k G v := by
  have hin := inn_zero (G := G) (k := k) v (by omega)
  have hout2 : ∑ x, tau2 k G v x = 0 := sum_eq_zero fun x _ => by
    unfold tau2; rw [if_neg (fun h => by omega)]
  have hcnt : #(univ.filter fun x => k + 1 ≤ nb G v univ ∧ nb G x univ = k - 1 ∧ G.Adj v x) =
      nb G v (lowS k G) := by
    rw [nb_eq_card]; congr 1; ext x; simp [lowS, hv]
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

