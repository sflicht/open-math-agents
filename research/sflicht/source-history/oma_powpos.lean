import Init
#check Nat.pow_pos
example (k:Nat) : 0<(2:Nat)^k := Nat.pow_pos (by decide)
