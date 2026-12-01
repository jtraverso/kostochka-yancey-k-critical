p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
rep = [
("          · exact (hs.adj_iff (G.ne_of_adj hvw).symm (Ne.symm hzv)).1 hvw.symm",
 "          · exact (hs.adj_iff (G.ne_of_adj hvw) (Ne.symm hzv)).1 hvw.symm"),
("      rw [out_zero v (by omega) (fun x h => by have := hvn x h.2.2.2.2; omega)]",
 "      rw [out_zero v (by omega) (fun x h => by\n        have := hvn x h.2.2.2.2; have := h.2.2.1; omega)]"),
]
for a, b in rep:
    assert a in s, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
