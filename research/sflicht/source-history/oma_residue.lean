import Init

theorem seventeen_residues (j : Nat) :
    (17^j % 64 = 1 ∧ 17^j % 29 = 1) ∨
    (17^j % 64 = 17 ∧ 17^j % 29 = 17) ∨
    (17^j % 64 = 33 ∧ 17^j % 29 = 28) ∨
    (17^j % 64 = 49 ∧ 17^j % 29 = 12) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod _ _ 64, Nat.mul_mod _ _ 29]
    rcases ih with h | h | h | h <;> rw [h.1, h.2] <;> decide

theorem nonterminal {r : Nat} (hi : r%128 = 1) (h29 : r%29 ≠ 1) (j : Nat) :
    r+1 ≠ 2*17^j := by
  have h := seventeen_residues j
  omega
#print axioms nonterminal
