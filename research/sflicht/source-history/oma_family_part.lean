private theorem binary_shape {d p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ∣ 16^d+1) : p%16=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let w : ZMod p := (2 : ZMod p)^d
  have root : (16 : ZMod p)^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (16^d+1) p).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hw : w^4 = -1 := by
    dsimp [w]
    rw [←pow_mul, Nat.mul_comm, pow_mul, show (2:ZMod p)^4=16 by norm_num]
    exact root
  let z := w-w^3
  have hsq : z^2=2 := by
    dsimp [z]
    calc
      _ = w^2-2*(w^4) + w^2*(w^4) := by ring
      _ = 2 := by rw [hw]; ring
  have h8 : (z^d)^(2^3) = -1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    have : z^(2^3) = 16 := by
      rw [show 2^3=2*4 by decide, pow_mul, hsq]; norm_num
    rw [this,root]
  have hd16 : 16 ∣ p-1 := dyadic_order h2 h8
  have := hp.two_le
  omega

set_option maxHeartbeats 1400000 in
private theorem family_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) (off : ¬17 ∣ padicValNat 2 n) :
    2^(padicValNat 2 n)+1 ∣ n ∧ Squarefree (2^(padicValNat 2 n)+1) := by
  let a := padicValNat 2 n
  have af : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have apos : 0<a := by dsimp [a]; omega
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have dvd2 := dvd_two_mul_of_src hn m2 (dvd_refl (1+2^n.factorization 2))
  rw [af,Nat.add_comm 1] at dvd2
  have bin2 : 2 ∣ 2^a := dvd_pow_self _ apos.ne'
  have oddN : ¬2 ∣ 2^a+1 := by omega
  have copN : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr oddN).symm
  have dn := copN.dvd_of_dvd_mul_left dvd2
  refine ⟨dn, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro q qp power
  change q*q ∣ 2^a+1 at power
  have qdn : q*q ∣ n := power.trans dn
  have qd := (dvd_mul_right q q).trans power
  have q2 : q ≠ 2 := by rintro rfl; exact oddN qd
  have qrep := (rep q).mpr ⟨qp,q2,by simpa only [pow_two] using qdn⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at qrep
  rcases qrep with rfl|rfl
  · change 289 ∣ 2^a+1 at power
    have r := period a 136 289 (by decide)
    change 2^a%289 = 2^(a%136)%289 at r
    have check : ∀ k < 136, 2^k%289=288 → k=68 := by decide
    have : a%136=68 := check _ (Nat.mod_lt _ (by decide)) (by omega)
    change ¬17∣a at off
    omega
  · change 29 ∣ 2^a+1 at qd
    have r := period a 28 29 (by decide)
    change 2^a%29 = 2^(a%28)%29 at r
    have check : ∀ k < 28, 2^k%29=28 → k=14 := by decide
    have : a%28=14 := check _ (Nat.mod_lt _ (by decide)) (by omega)
    change a%8=4 at ha
    omega

theorem family_squarefree_orders {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) (off : ¬17 ∣ padicValNat 2 n)
    (sf : Squarefree d) (dd : d ∣ (padicValNat 2 n)/4) :
    ∃ p ∈ n.primeFactors, p % 32 = 17 ∧ orderOf (-16 : ZMod p) = d ∧ p ∣ 2^(padicValNat 2 n)+1 := by
  let a := padicValNat 2 n
  let u := a/4
  have phase : a%8=4 := ha
  have hu : Odd u := ⟨a/8, by dsimp [u]; omega⟩
  have ea : a=4*u := by dsimp [u]; omega
  obtain ⟨v,hv⟩ := dd
  change u = d*v at hv
  have ho : Odd (d*v) := hv ▸ hu
  obtain ⟨od,ov⟩ := Nat.odd_mul.mp ho
  have dp : 0<d := by obtain ⟨t,ht⟩ := od; omega
  have mult : 16^d+1 ∣ 2^a+1 := by
    have h := ov.nat_add_dvd_pow_add_pow (16^d) 1
    rw [ea, pow_mul, hv, pow_mul]
    simpa using h
  obtain ⟨dn, sn⟩ := family_data hn rep ha off
  have evenD : 2 ∣ 16^d := (show 2 ∣ 16 by decide).trans (dvd_pow_self 16 dp.ne')
  have shape (p : ℕ) (hp : p ∈ (16^d+1).primeFactors) : p%16 = 1 := by
    have pd := Nat.dvd_of_mem_primeFactors hp
    apply binary_shape (Nat.prime_of_mem_primeFactors hp) _ pd
    rintro rfl
    omega
  obtain ⟨p,hp,pr,order⟩ := every_squarefree_order sf od (sn.squarefree_of_dvd mult) shape
  have pd := (Nat.dvd_of_mem_primeFactors hp).trans mult
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,pd.trans dn,hn.2.ne'⟩,pr,order,pd⟩

#print axioms family_squarefree_orders
end OMA.BinaryWitness
