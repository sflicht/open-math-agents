import Init
example {r : Nat} (h128 : r%128 = 1) (h29 : r%29 ≠ 1) : True := by
  let m := (r+1)/2
  have heq : r+1 = 2*m := by dsimp [m]; omega
  have hm : m%64 = 1 := by omega
  have hmlt : m < r := by omega
  trivial
example {p t : Nat} (hp29 : 29 < p) (ht : 10 ≤ t) (h128 : 128 ∣ p - 1) : p%128 = 1 := by omega
