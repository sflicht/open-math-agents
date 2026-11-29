import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.Fixed1729

theorem exclude_odd_multiple {n t m : ℕ}
    (hn : True ∧ 0 < n)
    (exists_prime_mod3 : ∀ m : ℕ, m % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2)
    (one_add_pow_dvd_of_odd_mul : ∀ {z e0 e : ℕ}, e % (2*e0) = e0 → 1+z^e0 ∣ 1+z^e)
    (fact_pos : ∀ {p n : ℕ}, p ∈ n.primeFactors → 1 ≤ n.factorization p)
    (cop2 : ∀ {c : ℕ}, c.Prime → c ≠ 2 → Nat.Coprime c 2)
    (dvd_of_dvd_two_mul : ∀ {n c : ℕ}, Nat.Coprime c 2 → c ∣ 2*n → c ∣ n)
    (dvd_two_mul_of_src : ∀ {q c : ℕ}, True ∧ 0 < n → q ∈ n.primeFactors →
      c ∣ 1+q^n.factorization q → c ∣ 2*n)
    (rep : ∀ p, p ∈ ({17,29} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (hm3 : m % 3 = 2) (hc : Nat.Coprime m (2*5*17*29))
    (hm : m ∣ 1 + 29 ^ (2 ^ t)) :
    n.factorization 29 % (2 * 2 ^ t) ≠ 2 ^ t := by
  intro phase
  obtain ⟨q, hq, hqm, hq3⟩ := exists_prime_mod3 m hm3
  have avoid : ¬ q ∣ 2*5*17*29 := by
    intro h
    have bad := Nat.dvd_gcd hqm h
    rw [hc.gcd_eq_one] at bad
    exact hq.not_dvd_one bad
  have off2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have off17 : q ≠ 17 := by rintro rfl; exact avoid (by decide)
  have off29 : q ≠ 29 := by rintro rfl; exact avoid (by decide)
  have h29 := (rep 29).mp (by simp)
  have e29 : 2 ≤ n.factorization 29 :=
    (h29.1.pow_dvd_iff_le_factorization hn.2.ne').mp h29.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h29.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have src := hqm.trans (hm.trans (one_add_pow_dvd_of_odd_mul phase))
  have memq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq off2) (dvd_two_mul_of_src hn mem29 src), hn.2.ne'⟩
  have simple : n.factorization q = 1 := by
    have pos := fact_pos memq
    by_contra hne
    have inRep := (rep q).mpr
      ⟨hq, off2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simpa [off17, off29] using inRep
  have eqFive := unique q memq hq3 (by simp [simple])
  apply avoid
  rw [eqFive]
  decide

end OMA.Fixed1729
