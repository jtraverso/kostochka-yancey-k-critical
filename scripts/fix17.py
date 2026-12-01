p = r'C:\lean\ky_general\KYGeneral\Lemma10.lean'
s = open(p, encoding='utf-8').read()
rep = [
("""      rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
      · exact hirr _
      · exact hbx v hv
      · exact (mem_filter.1 (hK'1 hu)).2.2
      · exact hK'2 u hu v hv""",
"""      rcases mem_insert.1 hu with hub | hu' <;> rcases mem_insert.1 hv with hvb | hv'
      · rw [hub, hvb]; exact hirr _
      · rw [hub]; exact hbx v hv'
      · rw [hvb]; exact (mem_filter.1 (hK'1 hu')).2.2
      · exact hK'2 u hu' v hv'"""),
("""      have := card_le_card (filter_subset_filter (D y) (sdiff_subset : S' ⊆ S))
      have := hL y hyS
      omega""",
"""      have h5 : #(S'.filter (D y)) ≤ #(S.filter (D y)) :=
        card_le_card (filter_subset_filter (D y) sdiff_subset)
      have := hL y hyS
      omega"""),
("      · exact absurd hv (disjoint_right.1 hAB h.2.1))",
 "      · exact absurd h.2.1 (disjoint_right.1 hAB hv))"),
("  obtain ⟨g, hg1, hg2⟩ := kernel_list_color (by omega) D S hkp L hLv",
 "  obtain ⟨g, hg1, hg2⟩ := kernel_list_color (by omega) D S hkp L (fun v hv => by convert hLv v hv)"),
]
for a, b in rep:
    assert a in s, a[:60]
    s = s.replace(a, b)
# restructure ih calls
a1 = """  · have hA' := card_erase_of_mem ha
    have := ih (n - 1) (by omega) (A.erase a) B (by omega)
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB (by omega)"""
b1 = """  · have hA' := card_erase_of_mem ha
    have hApos : 1 ≤ #A := card_pos.2 ⟨a, ha⟩
    have e1 : n - 1 < n := by omega
    have e2 : #(A.erase a) + #B = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 (A.erase a) B e2
      (disjoint_of_subset_left (erase_subset a A) hAB)
      (fun u hu v hv => hAind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun x hx => hA x (mem_of_mem_erase hx)) hB e3"""
a2 = """  · have hB' := card_erase_of_mem hb
    have := ih (n - 1) (by omega) A (B.erase b) (by omega)
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) (by omega)"""
b2 = """  · have hB' := card_erase_of_mem hb
    have hBpos : 1 ≤ #B := card_pos.2 ⟨b, hb⟩
    have e1 : n - 1 < n := by omega
    have e2 : #A + #(B.erase b) = n - 1 := by omega
    have e3 : 3 ≤ n - 1 := by omega
    have := ih (n - 1) e1 A (B.erase b) e2
      (disjoint_of_subset_right (erase_subset b B) hAB) hAind hA
      (fun x hx => hB x (mem_of_mem_erase hx)) e3"""
assert s.count(a1) == 2 and s.count(a2) == 2
s = s.replace(a1, b1).replace(a2, b2)
open(p, 'w', encoding='utf-8').write(s)
