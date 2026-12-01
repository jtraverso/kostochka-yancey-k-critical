p = r'C:\lean\ky_general\KYGeneral\K5.lean'
s = open(p, encoding='utf-8').read()
rep = [
("      _ ≤ ∑ u ∈ D, nb G u (univ \ D) := single_le_sum (fun _ _ => Nat.zero_le _) hx",
 "      _ ≤ ∑ u ∈ D, nb G u (univ \ D) :=\n          single_le_sum (f := fun u => nb G u (univ \ D)) (fun _ _ => Nat.zero_le _) hx"),
("    have := dsum_lt_of_del (G := G) (mem_insert_self x {y}) haD (hxadj a haC hax)",
 "    have := dsum_lt_of_del (G := G) (D := D) (by rw [hD]; exact mem_insert_self x {y}) haD\n      (hxadj a haC hax)"),
("""    exact (glueG_adj_of_ne hsD htD (fun h => hbS (h ▸ hs)) (fun h => hbS (h ▸ ht))
      (fun h => haS (h ▸ hs)) (fun h => haS (h ▸ ht))).1 hst""",
"""    exact (glueG_adj_of_ne hsD htD (fun h => hbS (by rw [← h]; exact hs))
      (fun h => hbS (by rw [← h]; exact ht))
      (fun h => haS (by rw [← h]; exact hs)) (fun h => haS (by rw [← h]; exact ht))).1 hst"""),
("""    push_cast
    have : ((dsum H S : ℕ) : ℤ) ≤ dsum G W := by exact_mod_cast h1
    nlinarith""",
"""    have : ((dsum H S : ℕ) : ℤ) ≤ dsum G W := by exact_mod_cast h1
    push_cast at hSpot ⊢
    linarith"""),
]
for a, b in rep:
    assert a in s, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
a = """      (fun h => hyS (h ▸ hs)) (fun h => hyS (h ▸ ht))
      (fun h => huS (h ▸ hs)) (fun h => huS (h ▸ ht))).1 hst"""
assert a in s
s = s.replace(a, """      (fun h => hyS (by rw [← h]; exact hs)) (fun h => hyS (by rw [← h]; exact ht))
      (fun h => huS (by rw [← h]; exact hs)) (fun h => huS (by rw [← h]; exact ht))).1 hst""")
open(p, 'w', encoding='utf-8').write(s)
