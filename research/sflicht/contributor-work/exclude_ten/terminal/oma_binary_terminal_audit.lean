import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
namespace BinaryTerminal
private theorem period {b m : ℕ} (h : b^2 ≡ 1 [MOD m]) (j : ℕ) :
    b^j ≡ b^(j%2) [MOD m] := by
  calc
    _ = b^(j%2)*(b^2)^(j/2) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b^(j%2)*1^(j/2) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

theorem exponents_even {p j k : ℕ} (hp32 : p%32 = 17) (hp3 : p%3 = 1)
    (h : p+1 = 2*(17^j * 29^k)) : j%2 = 0 ∧ k%2 = 0 := by
  have h8 : (17^j * 29^k)%8 = 1 := by omega
  have h3 : (17^j * 29^k)%3 = 1 := by omega
  have hperiod (b m : ℕ) (per : b^2 ≡ 1 [MOD m]) (x : ℕ) : b^x%m=b^(x%2)%m := period per x
  rw [Nat.mul_mod, hperiod 17 8 (by decide), hperiod 29 8 (by decide)] at h8
  rw [Nat.mul_mod, hperiod 17 3 (by decide), hperiod 29 3 (by decide)] at h3
  have table : ∀ u<2, ∀ v<2, (17^u%8*(29^v%8))%8=1 → (17^u%3*(29^v%3))%3=1 → u=0 ∧ v=0 := by
    decide
  exact table _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h8 h3

private theorem reciprocal_square_pow {c p l : ℕ} [Fact c.Prime] [Fact p.Prime]
    (hc : c%4 = 1) (hp : p ≠ 2) (donor : l ≠ 0 → c ∣ p+1) :
    IsSquare ((c : ZMod p)^l) := by
  by_cases hl : l = 0
  · simp [hl]
  apply IsSquare.pow
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=c) (q:=p) hc hp).mp
  have hz := (ZMod.natCast_eq_zero_iff (p+1) c).mpr (donor hl)
  have hminus : (p : ZMod c) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using hz
  rw [hminus]
  apply ZMod.exists_sq_eq_neg_one_iff.mpr
  omega

theorem impossible {p a j k : ℕ} (prime : p.Prime) (hp32 : p%32 = 17)
    (hp3 : p%3 = 1) (ha : a%8 = 4) (binary : (2:ZMod p)^a = -1) :
    p+1 ≠ 2 * 17^j * 29^k := by
  intro eqn
  have split : p+1 = 2*(17^j*29^k) := by simpa [Nat.mul_assoc] using eqn
  obtain ⟨evenj,evenk⟩ := exponents_even hp32 hp3 split
  let J := j/2
  let K := k/2
  have hj : j = J*2 := by dsimp [J]; omega
  have hk : k = K*2 := by dsimp [K]; omega
  letI : Fact p.Prime := ⟨prime⟩
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h17 := reciprocal_square_pow (p:=p) (c:=17) (l:=J) (by decide) (by omega) (by
    intro h
    rw [split]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 17 (by omega)) _) 2)
  have h29 := reciprocal_square_pow (p:=p) (c:=29) (l:=K) (by decide) (by omega) (by
    intro h
    rw [split]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _) 2)
  obtain ⟨w,hw⟩ := h17.mul h29
  push_cast at hw
  have castEq := congrArg (fun x : ℕ => (x : ZMod p)) split
  push_cast at castEq
  simp only [ZMod.natCast_self, zero_add] at castEq
  have hprod : (2 : ZMod p)*w^4=1 := by
    calc
      _ = 2*((w*w)^2) := by ring
      _ = 2*(((17:ZMod p)^J * 29^K)^2) := by rw [hw]
      _ = 1 := by rw [mul_pow, ←pow_mul, ←pow_mul, ←hj, ←hk]; exact castEq.symm
  have wnz : w ≠ 0 := by rintro rfl; simp at hprod
  let v := (p-1)/16
  let u := a/4
  have ha4 : a = 4*u := by dsimp [u]; omega
  have hp16 : 4*(4*v) = p-1 := by dsimp [v]; omega
  have hv : Odd v := ⟨v/2, by dsimp [v]; omega⟩
  have h2pow := congrArg (fun x : ZMod p => x^(4*v)) hprod
  change ((2:ZMod p)*w^4)^(4*v)=(1:ZMod p)^(4*v) at h2pow
  rw [mul_pow, ←pow_mul, hp16, ZMod.pow_card_sub_one_eq_one wnz, mul_one, one_pow] at h2pow
  have hexp : ((2:ZMod p)^a)^v = ((2:ZMod p)^(4*v))^u := by
    rw [←pow_mul, ←pow_mul, ha4]
    congr 1
    ring
  have bad : (-1:ZMod p) = 1 := by simpa only [binary, h2pow, hv.neg_one_pow, one_pow] using hexp
  have twozero : (2:ZMod p) = 0 := by
    calc
      (2:ZMod p) = 1+1 := by ring
      _ = -1+1 := by rw [bad]
      _ = 0 := neg_add_cancel 1
  have divides : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using twozero)
  have := Nat.le_of_dvd (by decide : 0 < 2) divides
  omega
end BinaryTerminal

#print axioms BinaryTerminal.impossible
