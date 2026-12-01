p = r'C:\lean\ky_general\scripts\k6a_tail.lean'
s = open(p, encoding='utf-8').read()
i = s.index("  -- every vertex of `C` sees")
s = s[:i] + open(r'C:\lean\ky_general\scripts\k6a_tail2.lean', encoding='utf-8').read()
open(p, 'w', encoding='utf-8').write(s)
