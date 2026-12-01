p = r'C:\lean\ky_general\KYGeneral\Glue.lean'
s = open(p, encoding='utf-8').read()
i = s.index("lemma glueG_adj_of_ne")
j = s.index("lemma glueG_adj_imp")
old_ne = s[i:j]
s = s[:i] + s[j:]
new_ne = """lemma glueG_adj_of_ne {s t : V} (hs : s ∉ D) (ht : t ∉ D) (hsb : s ≠ b) (htb : t ≠ b)
    (hsa : s ≠ a) (hta : t ≠ a) : (glueG G D a b).Adj s t ↔ G.Adj s t := by
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, h | h | h⟩ := glueG_adj_imp h
    · exact h
    · exact absurd h.1 hsa
    · exact absurd h.1 hta
  · exact glueG_adj_of_G hs ht hsb htb

"""
k = s.index("lemma glueG_adj_a")
s = s[:k] + new_ne + s[k:]
old = """  simp only [glueG, SimpleGraph.fromRel_adj]
  exact ⟨Ne.symm hta, Or.inl ⟨ha, ht, hab, htb, Or.inr ⟨rfl, h⟩⟩⟩"""
assert old in s
s = s.replace(old, """  unfold glueG
  rw [SimpleGraph.fromRel_adj]
  exact ⟨Ne.symm hta, Or.inl ⟨ha, ht, hab, htb, Or.inr ⟨rfl, h⟩⟩⟩""")
open(p, 'w', encoding='utf-8').write(s)
