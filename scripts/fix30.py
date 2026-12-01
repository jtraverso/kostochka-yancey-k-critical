p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
a = """lemma c0_mul (hk : 2 ≤ k) : 2 / ((k : ℚ) - 1) * ((k : ℚ) - 1) = 2 := by
  have : (2 : ℚ) ≤ k := by exact_mod_cast hk
  field_simp"""
b = """lemma c0_mul (hk : 2 ≤ k) : 2 / ((k : ℚ) - 1) * ((k : ℚ) - 1) = 2 := by
  have : (2 : ℚ) ≤ k := by exact_mod_cast hk
  exact div_mul_cancel₀ (2 : ℚ) (ne_of_gt (by linarith : (0 : ℚ) < (k : ℚ) - 1))"""
assert a in s
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
