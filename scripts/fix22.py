import re
p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
lines = s.split('\n')
out = []
for ln in lines:
    if 'set c0 : ℚ := 2 / ((k : ℚ) - 1) with hc0def' in ln:
        continue
    if re.match(r'^\s*rw \[← hc0def\] at hg[12]\s*$', ln):
        continue
    out.append(ln)
s = '\n'.join(out)
s = s.replace('rw [hc0def]; ', '')
s = s.replace('rw [this, hc0def, ← sub_nonneg]', 'rw [this, ← sub_nonneg]')
s = s.replace("rw [div_le_iff₀ hK1, hc0def, mul_assoc, div_mul_cancel₀ _ hK1.ne']", "rw [div_le_iff₀ hK1, mul_assoc, div_mul_cancel₀ _ hK1.ne']")
s = re.sub(r'\bc0\b', '(2 / ((k : ℚ) - 1))', s)
assert 'hc0def' not in s, [l for l in s.split('\n') if 'hc0def' in l]
open(p, 'w', encoding='utf-8').write(s)
