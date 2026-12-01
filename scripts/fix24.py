p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
rep = [
("""  have h20 := hG.claim20 hv hX hvX
  have hCX : C ⊆ X := clu_subset_clique hG hv hX hvX""",
"""  have h20 := hG.claim20 hv hX hvX
  rw [← hCdef] at h20
  have hCX : C ⊆ X := clu_subset_clique hG hv hX hvX"""),
("""    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hv2v, fun h => hzC (h ▸ hvC)⟩),
      card_pair (fun h => hzC (h ▸ hv2C)), ← nb_eq_card] at this""",
"""    have hvn : v ∉ ({v2, z} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hv2v, fun h => hzC (by rw [← h]; exact hvC)⟩
    have hv2z : v2 ≠ z := fun h => hzC (by rw [← h]; exact hv2C)
    rw [card_insert_of_notMem hvn, card_pair hv2z, ← nb_eq_card] at this"""),
]
for a, b in rep:
    assert a in s, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
