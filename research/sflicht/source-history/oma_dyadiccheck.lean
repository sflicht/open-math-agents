import Lean

example {p t : Nat} (hodd : p % 2 = 1) (hd : 2 ^ (t+1) ∣ p / 2) :
    2 ^ (t + 2) ∣ p - 1 := by
  rw [show p - 1 = (p / 2) * 2 by omega, Nat.pow_succ]
  exact Nat.mul_dvd_mul_right hd 2
