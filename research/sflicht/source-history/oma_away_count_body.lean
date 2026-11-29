/-- In both branches, all squarefree divisors of the odd binary parameter
whose prime factors exclude 17 give distinct binary primes; at most one is repeated. -/
theorem family_binary_root_count_away {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) :
    let a := padicValNat 2 n
    2^(((a / 4).primeFactors.erase 17).card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)).card ∧
    2^(((a / 4).primeFactors.erase 17).card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)).card + 1 := by
  classical
  let a := padicValNat 2 n
  let u := a/4
  let S := u.primeFactors.erase 17
  let v := ∏ p ∈ S, p
  have sub : S ⊆ u.primeFactors := Finset.erase_subset _ _
  have primes (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (sub hp)
  have vf : v.primeFactors = S := Nat.primeFactors_prod primes
  have vp : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
  have dvdU : v ∣ u :=
    (Finset.prod_dvd_prod_of_subset S u.primeFactors (fun p => p) sub).trans u.prod_primeFactors_dvd
  have off : ¬17 ∣ v := by
    intro h
    have hm : 17 ∈ S := vf ▸ (Nat.mem_primeFactors.mpr ⟨by decide,h,vp⟩)
    exact Finset.notMem_erase 17 _ hm
  have result := binary_root_count (a:=a) vp rep (fun d sd dd =>
    family_squarefree_order_away hn rep ha (fun div => off (div.trans dd)) sd (dd.trans dvdU))
  simpa only [vf] using result

#print axioms family_binary_root_count_away
