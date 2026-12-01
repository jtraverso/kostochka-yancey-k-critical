p = r'C:\lean\ky_general\KYGeneral\Claim21.lean'
s = open(p, encoding='utf-8').read()
i = s.index("    apply hG.not_propCol (fun v => if v = y then cy")
j = s.index("((replT_adj_of_ne hs1 ht1).2 hst)") + len("((replT_adj_of_ne hs1 ht1).2 hst)")
new = """    have key : ∀ w, w ≠ x → w ≠ y → G.Adj x w → cx ≠ φ' w := by
      intro w hwx hwy hxw
      have h1 : φ' x ≠ φ' w := hφ' x (mem_univ _) w (mem_univ _) ((replT_adj_of_ne hyx' hwy).2 hxw)
      have h2 : φ' y ≠ φ' w := hφ' y (mem_univ _) w (mem_univ _) ((replT_adj_p hwy).2 (Or.inr hxw))
      simp only [cx]; split_ifs <;> assumption
    have key2 : ∀ w, w ≠ x → w ≠ y → G.Adj y w → φ' w ≠ cy := by
      intro w hwx _ hyw
      exact hcy w (mem_erase.2 ⟨hwx, mem_filter.2 ⟨mem_univ _, hyw⟩⟩)
    set f : V → Fin (k - 1) := fun v => if v = y then cy else if v = x then cx else φ' v with hf
    have fy : f y = cy := by simp [hf]
    have fx : f x = cx := by simp [hf, hyx']
    have fo : ∀ w, w ≠ x → w ≠ y → f w = φ' w := by
      intro w h1 h2; simp [hf, h1, h2]
    apply hG.not_propCol f
    intro s _ t _ hst
    by_cases hsy : s = y
    · rw [hsy, fy]
      rw [hsy] at hst
      by_cases htx : t = x
      · rw [htx, fx]; exact hcxy.symm
      · have hty : t ≠ y := fun h => G.irrefl (h ▸ hst)
        rw [fo t htx hty]; exact (key2 t htx hty hst).symm
    by_cases hsx : s = x
    · rw [hsx, fx]
      rw [hsx] at hst
      by_cases hty : t = y
      · rw [hty, fy]; exact hcxy
      · have htx : t ≠ x := fun h => G.irrefl (h ▸ hst)
        rw [fo t htx hty]; exact key t htx hty hst
    rw [fo s hsx hsy]
    by_cases hty : t = y
    · rw [hty, fy]; rw [hty] at hst; exact key2 s hsx hsy hst.symm
    by_cases htx : t = x
    · rw [htx, fx]; rw [htx] at hst; exact (key s hsx hsy hst.symm).symm
    rw [fo t htx hty]
    exact hφ' s (mem_univ _) t (mem_univ _) ((replT_adj_of_ne hsy hty).2 hst)"""
s = s[:i] + new + s[j:]
open(p, 'w', encoding='utf-8').write(s)

p = r'C:\lean\ky_general\KYGeneral\K6a.lean'
s = open(p, encoding='utf-8').read()
i = s.index("    apply hG.not_propCol (fun x => if x = w then cw")
j = s.index("((replT_adj_of_ne hx1 hy1).2 hxy)") + len("((replT_adj_of_ne hx1 hy1).2 hxy)")
blk = s[i:j]
# keep key and keyw definitions, replace the rest
k1 = blk.index("    have key : ")
k2 = blk.index("    by_cases hx1 : x = w")
keys = blk[k1:k2]
new = keys + """    set f : V → Fin (k - 1) := fun x => if x = w then cw else if x ∈ T then σ x else φ' x with hf
    have fw : f w = cw := by simp [hf]
    have fT : ∀ x, x ∈ T → f x = σ x := by
      intro x hx; have : x ≠ w := fun h => hwT (h ▸ hx); simp [hf, this, hx]
    have fo : ∀ x, x ≠ w → x ∉ T → f x = φ' x := by
      intro x h1 h2; simp [hf, h1, h2]
    apply hG.not_propCol f
    intro x _ y _ hxy
    by_cases hx1 : x = w
    · rw [hx1, fw]; rw [hx1] at hxy
      have hy1 : y ≠ w := fun h => G.irrefl (h ▸ hxy)
      by_cases hyT : y ∈ T
      · rw [fT y hyT]; exact (hσne y hyT).symm
      · rw [fo y hy1 hyT]; exact (keyw y hy1 hyT hxy).symm
    by_cases hy1 : y = w
    · rw [hy1, fw]; rw [hy1] at hxy
      by_cases hxT : x ∈ T
      · rw [fT x hxT]; exact hσne x hxT
      · rw [fo x hx1 hxT]; exact keyw x hx1 hxT hxy.symm
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    · rw [fT x hxT, fT y hyT]; exact hσinj x hxT y hyT (G.ne_of_adj hxy)
    · rw [fT x hxT, fo y hy1 hyT]; exact (key y x hy1 hyT hxT hxy.symm).symm
    · rw [fo x hx1 hxT, fT y hyT]; exact key x y hx1 hxT hyT hxy
    · rw [fo x hx1 hxT, fo y hy1 hyT]
      exact hφ' x (mem_univ _) y (mem_univ _) ((replT_adj_of_ne hx1 hy1).2 hxy)"""
s = s[:i] + new + s[j:]
open(p, 'w', encoding='utf-8').write(s)
