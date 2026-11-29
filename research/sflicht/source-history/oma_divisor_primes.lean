import Mathlib.Data.Nat.Prime.Basic
set_option maxRecDepth 30000 in
theorem fprime : Nat.Prime 60397 ∧ Nat.Prime 71081 := by decide
theorem testprime : Nat.Prime 60397 := by decide
theorem testprime2 : Nat.Prime 71081 := by decide
