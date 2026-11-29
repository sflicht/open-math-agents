import Init

namespace OMA.Fixed1729

def squareResidue (b m : Nat) : Nat → Nat
  | 0 => b % m
  | t+1 => (squareResidue b m t)^2 % m

theorem squareResidue_eq (b m t : Nat) :
    squareResidue b m t = b ^ (2^t) % m := by
  induction t with
  | zero => simp [squareResidue]
  | succ t ih =>
    rw [squareResidue, ih, Nat.pow_succ 2 t, Nat.pow_mul]
    rw [Nat.pow_succ _ 1, Nat.pow_one, Nat.pow_succ _ 1, Nat.pow_one, ← Nat.mul_mod]

set_option maxRecDepth 10000 in
theorem excluded_seeds :
    (29 ^ (2^55) + 1) % 4179340454199820289 = 0 ∧
    (29 ^ (2^58) + 1) % 40928713413543067649 = 0 ∧
    (29 ^ (2^84) + 1) % 193428131138340667952988161 = 0 := by
  constructor
  · rw [Nat.add_mod, ← squareResidue_eq]
    decide
  constructor
  · rw [Nat.add_mod, ← squareResidue_eq]
    decide
  · rw [Nat.add_mod, ← squareResidue_eq]
    decide

end OMA.Fixed1729
#print axioms OMA.Fixed1729.excluded_seeds
