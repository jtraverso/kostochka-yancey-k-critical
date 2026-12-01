p = r'C:\lean\ky_general\KYGeneral\Glue.lean'
s = open(p, encoding='utf-8').read()
i = s.index("  · intro q1 hq1 q2 hq2 he")
j = s.index("end Glue")
new = """  · have hinv : ∀ q ∈ ((S ×ˢ S).filter fun p => (glueG G D a b).Adj p.1 p.2),
        (fun p : V × V => if p.1 = b then (a, p.2) else if p.2 = b then (p.1, a) else p)
          (if G.Adj q.1 q.2 then q else if q.1 = a then (b, q.2) else (q.1, b)) = q := by
      intro q hq
      obtain ⟨-, -, hs, ht, hne, h⟩ := glueG_adj_imp (mem_filter.1 hq).2
      obtain ⟨s, t⟩ := q
      simp only at hs ht hne h ⊢
      by_cases h1 : G.Adj s t
      · simp [h1, hs, ht]
      · by_cases h2 : s = a
        · subst h2; simp [h1]
        · have h3 : t = a := by
            rcases h with h | h | h
            · exact absurd h h1
            · exact absurd h.1 h2
            · exact h.1
          subst h3; simp [h1, h2, hs]
    intro q1 hq1 q2 hq2 he
    rw [← hinv q1 (mem_coe.1 hq1), ← hinv q2 (mem_coe.1 hq2)]
    simp only at he ⊢
    rw [he]

"""
s = s[:i] + new + s[j:]
open(p, 'w', encoding='utf-8').write(s)
