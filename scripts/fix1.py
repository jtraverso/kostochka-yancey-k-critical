import re
p = r'C:\lean\ky_general\KYGeneral\Found.lean'
s = open(p, encoding='utf-8').read()
s = s.replace("exact lt_of_le_of_lt ((card_union_le _ _).trans (add_le_add_right card_image_le _)) h",
              "exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) h")
s = s.replace("""    have hψ : ∀ v, v ≠ y → ψ v = Fin.cast hcard (e ⟨v, mem_erase.2 ⟨‹_›, mem_univ v⟩⟩) := by
      intro v hv""", """    have hψ : ∀ v (hv : v ≠ y), ψ v = Fin.cast hcard (e ⟨v, mem_erase.2 ⟨hv, mem_univ v⟩⟩) := by
      intro v hv""")
old_start = s.index("lemma hall_arith")
old_end = s.index("/-- **Edge cuts.**")
s = s[:old_start] + """lemma hall_arith {s m c : ℕ} (h1 : 1 ≤ s) (h : s * m + 1 ≤ c) : m + s ≤ c := by
  by_contra hc
  push Not at hc
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have h2 : (0 : ℤ) ≤ ((s : ℤ) - 1) * ((m : ℤ) - 1) :=
    mul_nonneg (by have : (1 : ℤ) ≤ s := by exact_mod_cast h1
                   linarith) (by have : (1 : ℤ) ≤ m := by exact_mod_cast hm
                                 linarith)
  have h3 : (s : ℤ) * m + 1 ≤ c := by exact_mod_cast h
  have h4 : (c : ℤ) < m + s := by exact_mod_cast hc
  nlinarith

""" + s[old_end:]
open(p, 'w', encoding='utf-8').write(s)
