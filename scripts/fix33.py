p = r'C:\lean\ky_general\KYGeneralSolution.lean'
s = open(p, encoding='utf-8').read()
a = """  unfold cA thr at hpot
  push_cast at hpot
  nlinarith

/-- The complete graph"""
b = """  unfold cA thr at hpot
  push_cast at hpot
  have e : ((k : ℤ) - 1) * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℤ)) =
      2 * ((k : ℤ) - 1) * ((G.induce (S : Set V)).edgeSet.ncard : ℤ) := by ring
  rw [e] at hpot
  exact absurd this (not_lt.2 hpot)

/-- The complete graph"""
assert a in s
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
