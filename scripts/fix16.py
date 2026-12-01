p = r'C:\lean\ky_general\KYGeneral\Lemma10.lean'
s = open(p, encoding='utf-8').read()
a = """      simp only [L, mem_sdiff, mem_univ, mem_filter, true_and, not_forall] at hcol
      obtain ⟨w, hw, hxw, hfw⟩ := hcol
      exact mem_image.2 ⟨w, mem_filter.2 ⟨hw, hxw⟩, not_not.1 hfw⟩"""
b = """      simp only [L, mem_sdiff, mem_univ, mem_filter, true_and] at hcol
      push Not at hcol
      obtain ⟨w, hw, hxw, hfw⟩ := hcol
      exact mem_image.2 ⟨w, mem_filter.2 ⟨hw, hxw⟩, hfw⟩"""
assert a in s
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
