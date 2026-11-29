from pathlib import Path
h=Path('/tmp/oma_family_squarefree_orders.lean').read_text()
b=h.split('set_option maxHeartbeats 1400000 in\nprivate theorem family_data')[0]
old=h.split('theorem family_squarefree_orders')[1].split('#print axioms')[0]
gen=old.replace('(off : ¬17 ∣ padicValNat 2 n)', '(off : ¬17 ∣ d)').replace('  obtain ⟨dn, sn⟩ := family_data hn rep ha off', '''  have af : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have apos : 0<a := by omega
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have dvd2 := dvd_two_mul_of_src hn m2 (dvd_refl (1+2^n.factorization 2))
  rw [af,Nat.add_comm 1] at dvd2
  have bin2 : 2 ∣ 2^a := dvd_pow_self _ apos.ne'
  have oddN : ¬2 ∣ 2^a+1 := by omega
  have copN : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr oddN).symm
  have dn := copN.dvd_of_dvd_mul_left dvd2
  have sn : Squarefree (16^d+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp power
    have qdn : q*q ∣ n := (power.trans mult).trans dn
    have qd := (dvd_mul_right q q).trans power
    have q2 : q ≠ 2 := by rintro rfl; exact oddN (qd.trans mult)
    have qr := (rep q).mpr ⟨qp,q2,by simpa only [pow_two] using qdn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at qr
    have ex : 16^d = 2^(4*d) := by rw [pow_mul]; rfl
    rw [ex] at power qd
    rcases qr with rfl | rfl
    · change 289 ∣ 2^(4*d)+1 at power
      have r := period (4*d) 136 289 (by decide)
      change 2^(4*d)%289 = 2^(4*d%136)%289 at r
      have check : ∀ k < 136, 2^k%289=288 → k=68 := by decide
      have : 4*d%136=68 := check _ (Nat.mod_lt _ (by decide)) (by omega)
      omega
    · change 29 ∣ 2^(4*d)+1 at qd
      have r := period (4*d) 28 29 (by decide)
      change 2^(4*d)%29 = 2^(4*d%28)%29 at r
      have check : ∀ k < 28, 2^k%29=28 → k=14 := by decide
      have : 4*d%28=14 := check _ (Nat.mod_lt _ (by decide)) (by omega)
      omega''').replace('(sn.squarefree_of_dvd mult)', 'sn')
c=Path('/tmp/oma_root_count_part.lean').read_text().split('/-- Every squarefree divisor')[0].replace('{n a : ℕ}', '{n a u : ℕ}').replace('a / 4 ≠ 0','u ≠ 0').replace('d ∣ a/4','d ∣ u').replace('((a / 4).primeFactors.card)','u.primeFactors.card').replace('  let u := a/4\n','')
part=Path('/tmp/oma_away_count_body.lean').read_text() if Path('/tmp/oma_away_count_body.lean').is_file() else ''
Path('/tmp/oma_family_away.lean').write_text(b+'set_option maxHeartbeats 3000000 in\ntheorem family_squarefree_order_away'+gen+'\n#print axioms family_squarefree_order_away\n'+c+part+'\nend OMA.BinaryWitness\n')
