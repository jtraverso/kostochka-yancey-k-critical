p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
rep = [
("""    · have := hG.claim21_card hvw.symm hw1 hv (fun h => hns h.symm) hc
      omega""",
"""    · have := hG.claim21_card hvw.symm hw1 hv (fun h => hns h.symm) hc
      rw [← hT] at this
      omega"""),
("(hs.adj_iff (Ne.symm hwv) (Ne.symm htw)).1 hvw",
 "(hs.adj_iff hwv (Ne.symm htw)).1 hvw"),
("          exact (hs.adj_iff (Ne.symm hxv') (fun h => hxT (h ▸ hyT))).2 hxy.symm",
 "          exact (hs.adj_iff hxv' (fun h => hxT (by rw [h]; exact hyT))).2 hxy.symm"),
("  set X0 := (X.erase v).filter fun y => nb G y univ = k\n",
 """  obtain ⟨X0, hX0d⟩ : ∃ X0 : Finset V, X0 = (X.erase v).filter fun y => nb G y univ = k :=
    ⟨_, rfl⟩
  have hmemX0 : ∀ y, y ∈ X0 ↔ y ∈ X.erase v ∧ nb G y univ = k := by
    intro y; rw [hX0d, mem_filter]
"""),
("      · exact mem_filter.2 ⟨mem_of_mem_erase (mem_filter.1 hy).1, hcon2 y hy⟩",
 "      · exact mem_filter.2 ⟨mem_of_mem_erase ((hmemX0 y).1 hy).1, hcon2 y hy⟩"),
("    rw [card_insert_of_notMem (fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl), ← nb_eq_card]",
 "    rw [card_insert_of_notMem (fun h => (mem_erase.1 ((hmemX0 v).1 h).1).1 rfl), ← nb_eq_card]"),
("  obtain ⟨hwXe, hwk⟩ := mem_filter.1 hwX0", "  obtain ⟨hwXe, hwk⟩ := (hmemX0 w).1 hwX0"),
("""    have h2 := dsum_insert G (notMem_erase v univ)
    rw [insert_erase (mem_univ v), nb_erase_self, hv] at h2
    rw [← hH] at h1""",
"""    have h2 : dsum G univ = dsum G R + 2 * (k - 1) := by
      have := dsum_insert G (notMem_erase v univ)
      rw [insert_erase (mem_univ v), nb_erase_self, hv] at this
      exact this
    rw [← hH] at h1"""),
]
for a, b in rep:
    assert a in s, a[:60]
    s = s.replace(a, b)
i = s.index("  have hX0 : k - 2 ≤ 2 * #X0 := by\n")
s = s[:i] + "  have hX0 : k - 2 ≤ 2 * #X0 := by\n    rw [hX0d]\n" + s[i + len("  have hX0 : k - 2 ≤ 2 * #X0 := by\n"):]
open(p, 'w', encoding='utf-8').write(s)
