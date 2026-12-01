p = r'C:\lean\ky_general\KYGeneral\Twins.lean'
s = open(p, encoding='utf-8').read()
old = """    have h3 : 1 ≤ cross G T {x, y} := by
      rw [cross_comm]
      unfold cross
      calc 1 ≤ nb G x T := by
            rw [nb_eq_card]; exact card_pos.2 ⟨a, mem_filter.2 ⟨haT, hxa⟩⟩
        _ ≤ ∑ u ∈ {x, y}, nb G u T := single_le_sum (fun _ _ => Nat.zero_le _) (by simp)"""
assert old in s
new = """    have h3 : 2 ≤ cross G T {x, y} := by
      rw [cross_comm]
      unfold cross
      rw [sum_pair hxy]
      have e1 : 1 ≤ nb G x T := by
        rw [nb_eq_card]; exact card_pos.2 ⟨a, mem_filter.2 ⟨haT, hxa⟩⟩
      have e2 : 1 ≤ nb G y T := by
        rw [nb_eq_card]; exact card_pos.2 ⟨b, mem_filter.2 ⟨hbT, hyb⟩⟩
      omega"""
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
