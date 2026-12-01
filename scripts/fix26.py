p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
a = "    exact (hs2.adj_iff (fun h => hwC (h ▸ hvC)) (fun h => hwC (h ▸ hv2C))).2 hvw"
b = "    exact (hs2.adj_iff (fun h : w = v => hwC (by rw [h]; exact hvC))\n      (fun h : w = v2 => hwC (by rw [h]; exact hv2C))).2 hvw"
assert a in s
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
