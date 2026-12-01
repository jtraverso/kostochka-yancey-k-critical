p = r'C:\lean\ky_general\KYGeneral\Claim17.lean'
s = open(p, encoding='utf-8').read()
old = """    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos hu1, if_pos hu2U]
      at this
    rw [← this]"""
new = """    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos hu1, if_pos hu2U]
      at this
    have e : U.sum w = W := hWdef.symm
    omega"""
assert old in s
s = s.replace(old, new)
old2 = "      apply hnot ⟨hR1, isClique_of_pot_le G (by omega) ?_⟩"
assert old2 in s
s = s.replace(old2, "      apply hnot ⟨hR1, isClique_of_pot_le G (k := k) (by omega) ?_⟩")
old3 = """    exact sum_congr rfl fun u _ => by
      by_cases h : 1 ≤ w u
      · simp [h, hwdef]
      · simp only [h, if_false]; simp [hwdef] at h ⊢; omega"""
assert old3 in s
s = s.replace(old3, """    exact sum_congr rfl fun u _ => by
      split_ifs with h <;> simp only [hwdef] at h ⊢ <;> omega""")
open(p, 'w', encoding='utf-8').write(s)
