p = r'C:\lean\ky_general\KYGeneral\K5.lean'
s = open(p, encoding='utf-8').read()
old = "    have h1 := dsum_glueG_le (D := D) hnab (univ \ insert b D) (by simp)\n"
assert old in s
s = s.replace(old, old + "    rw [← hH] at h1\n")
open(p, 'w', encoding='utf-8').write(s)
p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
old = "    have := dsum_replT (k := k) hvw hv\n"
assert old in s
s = s.replace(old, old + "    rw [← hH] at this\n")
old = "    simp at h1\n    omega"
assert old in s
s = s.replace(old, "    rw [← hH] at h1\n    simp only [List.length_cons, List.length_nil] at h1\n    omega")
old = "    have h1 := dsum_glueG_le (D := C) hnuy (univ \ insert y C) (by simp)\n"
assert old in s
s = s.replace(old, old + "    rw [← hH] at h1\n")
open(p, 'w', encoding='utf-8').write(s)
