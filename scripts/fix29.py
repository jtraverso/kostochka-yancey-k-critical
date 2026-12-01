p = r'C:\lean\ky_general\KYGeneral\K6c.lean'
s = open(p, encoding='utf-8').read()
a = "    rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 2; ext v; simp"
assert a in s
s = s.replace(a, "    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]")
open(p, 'w', encoding='utf-8').write(s)
