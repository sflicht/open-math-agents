import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime
namespace OMA.BinaryPhase31
set_option exponentiation.threshold 500 in
set_option maxRecDepth 10000 in
theorem primeFactors_binary_496 (hp0 : Nat.Prime 5953) (hp1 : Nat.Prime 65537) (hp2 : Nat.Prime 251969) (hp3 : Nat.Prime 19301855478655894221313) (hp4 : Nat.Prime 32206359010364528536290817) (hp5 : Nat.Prime 15624307475317816130204755452289007981717441) (hp6 : Nat.Prime 214272694389796220531917097586652873821573313) :
    ((2:ℕ)^496+1).primeFactors = ({5953, 65537, 251969, 19301855478655894221313, 32206359010364528536290817, 15624307475317816130204755452289007981717441, 214272694389796220531917097586652873821573313} : Finset ℕ) := by
  have factorization : (2:ℕ)^496+1=5953*65537*251969*19301855478655894221313*32206359010364528536290817*15624307475317816130204755452289007981717441*214272694389796220531917097586652873821573313 := by decide +kernel
  rw [factorization]
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  rw [Nat.Prime.primeFactors hp0, Nat.Prime.primeFactors hp1, Nat.Prime.primeFactors hp2, Nat.Prime.primeFactors hp3, Nat.Prime.primeFactors hp4, Nat.Prime.primeFactors hp5, Nat.Prime.primeFactors hp6]
  decide
end OMA.BinaryPhase31
