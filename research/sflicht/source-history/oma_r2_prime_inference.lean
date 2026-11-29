import Mathlib.Tactic.NormNum.Prime

example {p : ℕ} (hp : p.Prime) (hpx : p ∣ 761^1) : p = 761 := by
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
  exact eq

example {p : ℕ} (hp : p.Prime) (hpx : p ∣ 63463^1) : p = 63463 := by
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
  subst eq
  rfl
