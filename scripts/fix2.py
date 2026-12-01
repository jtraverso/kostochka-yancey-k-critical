p = r'C:\lean\ky_general\KYGeneral\Lemma10.lean'
s = open(p, encoding='utf-8').read()
i = s.index("/-- Hall's theorem with capacities")
s = s[:i] + open(r'C:\lean\ky_general\scripts\l10tail.lean', encoding='utf-8').read()
open(p, 'w', encoding='utf-8').write(s)
