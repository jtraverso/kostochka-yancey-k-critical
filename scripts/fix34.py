p = r'C:\lean\ky_general\KYGeneralSolution.lean'
s = open(p, encoding='utf-8').read()
a = """  have e : ((k : ℤ) - 1) * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℤ)) =
      2 * ((k : ℤ) - 1) * ((G.induce (S : Set V)).edgeSet.ncard : ℤ) := by ring
  rw [e] at hpot
  exact absurd this (not_lt.2 hpot)"""
b = """  have hX : ((k : ℤ) - 2) * ((k : ℤ) + 1) * (#S : ℤ) - ((k : ℤ) - 1) *
      (2 * (((G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℤ)) ≤ (k : ℤ) * ((k : ℤ) - 3) := hpot
  have hY : (k : ℤ) * ((k : ℤ) - 3) < ((k : ℤ) - 2) * ((k : ℤ) + 1) * (#S : ℤ) -
      2 * ((k : ℤ) - 1) * (((G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℤ) := this
  linarith"""
assert a in s
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
