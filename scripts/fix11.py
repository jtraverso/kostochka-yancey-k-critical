import re
for p in [r'C:\lean\ky_general\KYGeneral\Twins.lean', r'C:\lean\ky_general\KYGeneral\K6a.lean']:
    s = open(p, encoding='utf-8').read()
    s = s.replace("exact (hs.adj_iff (Ne.symm htw) hwv).1 (hX.2 hvX hw (Ne.symm hwv))",
                  "exact (hs.adj_iff hwv (Ne.symm htw)).1 (hX.2 hvX hw (Ne.symm hwv))")
    open(p, 'w', encoding='utf-8').write(s)
p = r'C:\lean\ky_general\KYGeneral\Twins.lean'
s = open(p, encoding='utf-8').read()
old = "  have h1 : #(Y \ X) = 1 := by have := card_pos.2 hYX; omega"
assert old in s
s = s.replace(old, "  have hX1 := hX.1\n  have h1 : #(Y \ X) = 1 := by have := card_pos.2 hYX; omega")
old = "    · exact ⟨htX, (hs.adj_iff (G.ne_of_adj hvu).symm htu).1 hvu |>.symm⟩"
assert old in s
s = s.replace(old, "    · exact ⟨htX, ((hs.adj_iff (G.ne_of_adj hvu).symm (Ne.symm htu)).1 hvu).symm⟩")
old = "two_sdr F hF hab"
assert old in s
s = s.replace(old, "two_sdr F hF hφab")
old = """    simp at h1 ⊢
    omega"""
assert old in s
s = s.replace(old, """    rw [← hH] at h1
    simp only [List.length_singleton] at h1
    omega""")
open(p, 'w', encoding='utf-8').write(s)
