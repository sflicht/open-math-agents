set_option exponentiation.threshold 500 in
set_option maxRecDepth 10000 in
theorem primeFactors_binary_496 :
    ((2:ℕ)^496+1).primeFactors = ({5953, 65537, 251969, 19301855478655894221313, 32206359010364528536290817, 15624307475317816130204755452289007981717441, 214272694389796220531917097586652873821573313} : Finset ℕ) := by
  have factorization : (2:ℕ)^496+1=5953*65537*251969*19301855478655894221313*32206359010364528536290817*15624307475317816130204755452289007981717441*214272694389796220531917097586652873821573313 := by decide +kernel
  rw [factorization]
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 5953), Nat.Prime.primeFactors (by norm_num : Nat.Prime 65537), Nat.Prime.primeFactors PrimeCertificates.prime_251969, Nat.Prime.primeFactors PrimeCertificates.prime_19301855478655894221313, Nat.Prime.primeFactors PrimeCertificates.prime_32206359010364528536290817, Nat.Prime.primeFactors PrimeCertificates.prime_15624307475317816130204755452289007981717441, Nat.Prime.primeFactors prime_214272694389796220531917097586652873821573313]
  decide
