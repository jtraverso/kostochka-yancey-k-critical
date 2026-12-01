p = r'C:\lean\ky_general\KYGeneral\K6b.lean'
s = open(p, encoding='utf-8').read()
i = s.index("lemma fch_H1")
i = s.rindex("/--", 0, i)
j = s.index("lemma fch_H0")
s = s[:i] + "/-- Vertices of degree `≥ k+1` end with charge `≥ k - 2/(k-1)`. -/\n" + open(r'C:\lean\ky_general\scripts\fchH1.lean', encoding='utf-8').read() + s[j:]
open(p, 'w', encoding='utf-8').write(s)
