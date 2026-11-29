import Mathlib.Data.Nat.Prime.Basic
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_certificates :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 29 ∧ Nat.Prime 149 ∧ Nat.Prime 60397 ∧ Nat.Prime 71081 ∧
    Nat.Prime 389 ∧ Nat.Prime 8441857 ∧ Nat.Prime 47 ∧ Nat.Prime 147457 ∧ Nat.Prime 4337 := by decide
