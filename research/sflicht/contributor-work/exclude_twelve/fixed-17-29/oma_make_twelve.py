from pathlib import Path
q=13055969845249
fs=[2,3,11,761,63463]
base=13
assert 2**13*3*11*761*63463==q-1 and pow(29,4096,q)==q-1 and (q+1)%25==0
template=Path('/tmp/oma_ten.lean').read_text()
prefix=template.split('set_option')[0].replace('Fixed1729Ten','Fixed1729Twelve')
lines=[prefix+f"""set_option maxHeartbeats 4000000 in
theorem prime_large_seed : Nat.Prime {q} := by
  refine lucas_primality {q} ({base} : ZMod {q}) ?_ (fun p hp hd => ?_)
  · rw [show {q} - 1 = {q-1} from by norm_num]
    reduce_mod_char
  · have e : {q} - 1 = [2^13, 3^1, 11^1, 761^1, 63463^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl"""]
for p in fs:
 exp=(q-1)//p; val=pow(base,exp,q)
 assert val!=1
 lines.append(f"""    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show ({q} - 1) / {p} = {exp} from by norm_num]
      have eval : ({base} : ZMod {q}) ^ {exp} = (({val} : ℕ) : ZMod {q}) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)""")
lines.append(template[template.index('private theorem simple_factor'):template.index('theorem phase_ten_impossible')])
s=template[template.index('theorem phase_ten_impossible'):template.index('  have hdsmall')]
s=s.replace('phase_ten_impossible','phase_twelve_impossible').replace('(unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)','(five : n.factorization 5 = 1)').replace('≠ 10','≠ 12').replace('powcrit 10','powcrit 12').replace('powcrit 11','powcrit 13').replace('1024','4096').replace('2048','8192').replace('227947254219534337',str(q)).replace(' := by decide\n  have hdlarge',' := by\n    decide\n  have hdlarge')
lines.append('set_option maxRecDepth 20000 in\n'+s+f"""  have hd25 : 25 ∣ 1 + {q} ^ n.factorization {q} := by
    rw [hlarge, pow_one]
    decide
  have hn25 : 25 ∣ n := dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn memlarge hd25)
  have h5 : 2 ≤ n.factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp hn25
  omega

end OMA.Fixed1729Twelve""")
Path('/tmp/oma_twelve.lean').write_text('\n'.join(lines)+'\n')
