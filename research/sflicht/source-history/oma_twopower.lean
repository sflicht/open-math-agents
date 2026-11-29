import Init

theorem dyadic_residue (t m : Nat) :
    29^(2^t) % m = Nat.rec (29 % m) (fun _ x => x*x % m) t := by
  induction t with
  | zero => simp only [Nat.pow_zero, Nat.pow_one]; rfl
  | succ t ih =>
    rw [Nat.pow_succ 2, Nat.pow_mul, Nat.pow_two, Nat.mul_mod, ih]

theorem dyadic_divisor {t m : Nat} (h : Nat.rec (29 % m) (fun _ x => x*x % m) t + 1 = m) :
    m ∣ 1 + 29^(2^t) := by
  have e := dyadic_residue t m
  have hm : 1 + 29^(2^t) % m = m := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_add_mod, hm, Nat.mod_self]

theorem dyadic_factor_23 : 77153651654657 ∣ 1 + 29^(2^23) := dyadic_divisor (by decide)
theorem dyadic_factor_30 : 857275472281601 ∣ 1 + 29^(2^30) := dyadic_divisor (by decide)
theorem dyadic_factor_32 : 54339926228993 ∣ 1 + 29^(2^32) := dyadic_divisor (by decide)
theorem dyadic_factor_34 : 649156475402321921 ∣ 1 + 29^(2^34) := dyadic_divisor (by decide)
theorem dyadic_factor_48 : 7594194871653498881 ∣ 1 + 29^(2^48) := dyadic_divisor (by decide)
#print axioms dyadic_factor_48
