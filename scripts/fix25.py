p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
rep = [
("        have := hG.claim32 hv hX hvX\n", "        have := hG.claim32 hv hX hvX\n        rw [← hT] at this\n"),
("      have h20 := hG.claim20 hv hX hvX\n", "      have h20 := hG.claim20 hv hX hvX\n      rw [← hT] at h20\n"),
("        rw [card_sdiff_of_subset (clu_subset_clN v), hcard_clN]",
 "        have hTs : T ⊆ clN G v := clu_subset_clN v\n        rw [card_sdiff_of_subset hTs, hcard_clN]"),
]
for a, b in rep:
    assert a in s, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
