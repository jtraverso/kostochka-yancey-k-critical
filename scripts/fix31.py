p = r'C:\lean\ky_general\KYGeneral\Main.lean'
s = open(p, encoding='utf-8').read()
rep = [
("    · have hne : univ.erase v ≠ univ := fun h => notMem_erase v univ (h ▸ mem_univ v)",
 "    · have hne : univ.erase v ≠ univ := by\n        intro h\n        have := mem_univ v\n        rw [← h] at this\n        exact notMem_erase v univ this"),
("    · apply hmin _ ((SimpleGraph.deleteEdges_le _ _).trans hHG)",
 "    · apply hmin _ (le_trans (SimpleGraph.deleteEdges_le (G := H) {e}) hHG)"),
]
for a, b in rep:
    assert a in s, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
