p = r'C:\lean\ky_general\KYGeneral\K5.lean'
s = open(p, encoding='utf-8').read()
old = "    refine ⟨fun h => hn (h ▸ hxadj w' hw' (h ▸ hww').symm), fun h => hn (h ▸ hyadj w' hw' (h ▸ hww').symm)⟩"
assert old in s
new = """    refine ⟨fun h => hn ?_, fun h => hn ?_⟩
    · rw [h]; exact hxadj w' hw' (fun h' => hww' (h.trans h'.symm))
    · rw [h]; exact hyadj w' hw' (fun h' => hww' (h.trans h'.symm))"""
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
