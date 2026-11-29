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


set_option maxRecDepth 10000 in
theorem dyadic_row_55 :
    4179340454199820289 % 3 = 2 ∧ Nat.gcd 4179340454199820289 (2*5*17*29) = 1 ∧ 4179340454199820289 ∣ 1 + 29^(2^55) := by
  exact ⟨by decide, by decide, dyadic_divisor (by decide)⟩
#print axioms dyadic_row_55

set_option maxRecDepth 10000 in
theorem dyadic_row_58 :
    40928713413543067649 % 3 = 2 ∧ Nat.gcd 40928713413543067649 (2*5*17*29) = 1 ∧ 40928713413543067649 ∣ 1 + 29^(2^58) := by
  exact ⟨by decide, by decide, dyadic_divisor (by decide)⟩
#print axioms dyadic_row_58

set_option maxRecDepth 10000 in
theorem dyadic_row_84 :
    193428131138340667952988161 % 3 = 2 ∧ Nat.gcd 193428131138340667952988161 (2*5*17*29) = 1 ∧ 193428131138340667952988161 ∣ 1 + 29^(2^84) := by
  exact ⟨by decide, by decide, dyadic_divisor (by decide)⟩
#print axioms dyadic_row_84

set_option maxRecDepth 10000 in
theorem dyadic_row_228 :
    100075322028463174917803960003016869060541080096470605049856601245089793 % 3 = 2 ∧ Nat.gcd 100075322028463174917803960003016869060541080096470605049856601245089793 (2*5*17*29) = 1 ∧ 100075322028463174917803960003016869060541080096470605049856601245089793 ∣ 1 + 29^(2^228) := by
  exact ⟨by decide, by decide, dyadic_divisor (by decide)⟩
#print axioms dyadic_row_228

set_option maxRecDepth 15000 in
theorem dyadic_row_431 :
    77634751435382816068195597156006343696220238110522864104773428257209396618557517445119283370915908186726953906919300011211276419073 % 3 = 2 ∧ Nat.gcd 77634751435382816068195597156006343696220238110522864104773428257209396618557517445119283370915908186726953906919300011211276419073 (2*5*17*29) = 1 ∧ 77634751435382816068195597156006343696220238110522864104773428257209396618557517445119283370915908186726953906919300011211276419073 ∣ 1 + 29^(2^431) := by
  exact ⟨by decide, by decide, dyadic_divisor (by decide)⟩
#print axioms dyadic_row_431
