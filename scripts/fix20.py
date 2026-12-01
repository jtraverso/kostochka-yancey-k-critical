p = r'C:\lean\ky_general\KYGeneral\K5.lean'
s = open(p, encoding='utf-8').read()
i = s.index("  have hout_le : ∀ v,")
j = s.index("  have hin_ge : ∀ v (S : Finset V)")
s = s[:i] + open(r'C:\lean\ky_general\scripts\hvblock.lean', encoding='utf-8').read() + s[j:]
i = s.index("  -- the per-vertex inequality")
j = s.index("  have hsum := sum_le_sum fun v")
s = s[:i] + open(r'C:\lean\ky_general\scripts\hvmain.lean', encoding='utf-8').read() + s[j:]
for a, b in [("hyadj z haC hay.symm", "hyadj z haC hay"), ("hyadj z hbC hby.symm", "hyadj z hbC hby"),
             ("hxadj z haC hax.symm", "hxadj z haC hax"), ("hxadj z hbC hbx.symm", "hxadj z hbC hbx"),
             ("    rw [sum_boole]; congr 1; ext v; simp\n", "    rw [← card_filter]; congr 1; ext v; simp\n")]:
    assert a in s, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
