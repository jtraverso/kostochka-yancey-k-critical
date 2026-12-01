p = r'C:\lean\ky_general\KYGeneralSolution.lean'
s = open(p, encoding='utf-8').read()
rep = [
("    Nat.card G.edgeSet = G.edgeSet.ncard := Set.Nat.card_coe_set_eq _",
 "    Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq _"),
("""  unfold cA thr at hpot
  push_cast at hpot
  linarith

/-- The complete graph""", """  unfold cA thr at hpot
  push_cast at hpot
  nlinarith

/-- The complete graph"""),
("""      intro he
      simp only at he
      by_cases hx : x.1 = b""", """      intro he
      by_cases hx : x.1 = b"""),
]
for a, b in rep:
    assert a in s, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
