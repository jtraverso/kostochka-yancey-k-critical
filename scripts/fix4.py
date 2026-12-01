p = r'C:\lean\ky_general\KYGeneral\Found.lean'
s = open(p, encoding='utf-8').read()
s = s.replace("lemma hall_arith {s m c : ℕ} (h1 : 1 ≤ s) (h : s * m + 1 ≤ c) : m + s ≤ c := by",
              "lemma hall_arith {s m c : ℕ} (h1 : 1 ≤ s) (hsc : s ≤ c) (h : s * m + 1 ≤ c) : m + s ≤ c := by")
s = s.replace("    have h5 := hall_arith (card_pos.2 hs) (show #s * #(F j0) + 1 ≤ c by omega)",
              "    have hsc : #s ≤ c := by simpa using card_le_univ s\n    have h5 := hall_arith (card_pos.2 hs) hsc (show #s * #(F j0) + 1 ≤ c by omega)")
open(p, 'w', encoding='utf-8').write(s)
