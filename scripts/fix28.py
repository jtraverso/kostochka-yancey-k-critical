p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
a1 = """        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 3 := by
          have : nb G w (lowS k G) + 3 ≤ nb G w univ + k - k := by omega
          have : ((nb G w (lowS k G) + (k - 1 - 1 - 1) : ℕ) : ℚ) ≤ nb G w univ := by
            exact_mod_cast hlow
          push_cast [show 3 ≤ k by omega] at this
          linarith
        apply quot_ge (by exact_mod_cast hpos) hlowq (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        nlinarith"""
b1 = """        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 3 := by
          have h3 : nb G w (lowS k G) + k ≤ nb G w univ + 3 := by omega
          have : ((nb G w (lowS k G) + k : ℕ) : ℚ) ≤ ((nb G w univ + 3 : ℕ) : ℚ) := by
            exact_mod_cast h3
          push_cast at this
          linarith
        apply quot_ge (by exact_mod_cast hpos) hlowq (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (nb G w univ : ℚ) - k - 1)
          (by linarith : (0 : ℚ) ≤ 3 - 2 / ((k : ℚ) - 1))]"""
a2 = """        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 2 + t := by
          have : ((nb G w (lowS k G) + (k - 1 - t - 1) : ℕ) : ℚ) ≤ nb G w univ := by
            exact_mod_cast hlow
          have h2t : 2 * t ≤ k - 1 := h20
          push_cast [show 1 ≤ k by omega, show t + 1 ≤ k - 1 by omega, show t ≤ k - 1 by omega]
            at this
          linarith"""
b2 = """        have hlowq : ((nb G w (lowS k G) : ℕ) : ℚ) ≤ (nb G w univ : ℚ) - k + 2 + t := by
          have h2t : 2 * t ≤ k - 1 := h20
          have h3 : nb G w (lowS k G) + k ≤ nb G w univ + 2 + t := by omega
          have : ((nb G w (lowS k G) + k : ℕ) : ℚ) ≤ ((nb G w univ + 2 + t : ℕ) : ℚ) := by
            exact_mod_cast h3
          push_cast at this
          linarith"""
for a, b in [(a1, b1), (a2, b2)]:
    assert a in s, a[:80]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
