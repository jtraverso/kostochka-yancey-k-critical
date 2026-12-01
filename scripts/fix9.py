p = r'C:\lean\ky_general\KYGeneral\Claim17.lean'
s = open(p, encoding='utf-8').read()
i = s.index("private lemma claim17_core")
j = s.index("/-- **Claim 17.** -/")
s = s[:i] + open(r'C:\lean\ky_general\scripts\c17core.lean', encoding='utf-8').read() + s[j:]
open(p, 'w', encoding='utf-8').write(s)
