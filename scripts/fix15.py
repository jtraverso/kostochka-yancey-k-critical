p = r'C:\lean\ky_general\KYGeneral\Claim21.lean'
s = open(p, encoding='utf-8').read()
rep = [
("    exact (replT_adj_of_ne (fun h => hp (h ▸ hs)) (fun h => hp (h ▸ ht))).1 hst",
 "    exact (replT_adj_of_ne (fun h => hp (by rw [← h]; exact hs))\n      (fun h => hp (by rw [← h]; exact ht))).1 hst"),
("  have hS'u : S' ≠ univ := fun he => notMem_erase p S (he ▸ mem_univ p)",
 "  have hS'u : S' ≠ univ := by\n    intro he\n    have : p ∈ S' := by rw [he]; exact mem_univ p\n    exact notMem_erase p S this"),
("    simp only [hs, ht, or_false]\n", "    simp only [Ne.symm hs, Ne.symm ht, or_false]\n"),
("      have : t = y := (Prod.mk.inj he).2\n", "      have : t = y := ((Prod.mk.inj he).2).symm\n"),
("  have hpos := card_pos.2 ⟨y, self_mem_clu y⟩\n  change #AG < #AH",
 "  have hpos := card_pos.2 ⟨y, self_mem_clu (G := G) y⟩\n  change #AG < #AH"),
("  have hpos := card_pos.2 ⟨y, self_mem_clu y⟩\n  obtain ⟨y', hy', hy'y⟩",
 "  have hpos := card_pos.2 ⟨y, self_mem_clu (G := G) y⟩\n  obtain ⟨y', hy', hy'y⟩"),
]
for a, b in rep:
    assert a in s, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
