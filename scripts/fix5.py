p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
i = s.index("        · rw [Function.update_self, Function.update_of_ne (Ne.symm")
s = s[:i] + open(r'C:\lean\ky_general\scripts\k6a_tail.lean', encoding='utf-8').read()
open(p, 'w', encoding='utf-8').write(s)
