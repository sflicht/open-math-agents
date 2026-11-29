import Mathlib.Algebra.Field.ZMod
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
    (recip : c%4=1 → p≠2 → (IsSquare (p:ZMod c) ↔ IsSquare (c:ZMod p)))
    (neg_symbol : IsSquare (-1:ZMod c) ↔ c%4≠3)
    (hc : c%4 = 1) (hp : p ≠ 2) (donor : l ≠ 0 → c ∣ p+1) :
    IsSquare ((c : ZMod p)^l) := by
  by_cases hl : l = 0
  · simp [hl]
  apply IsSquare.pow
  apply (recip hc hp).mp
  have hz := (ZMod.natCast_eq_zero_iff (p+1) c).mpr (donor hl)
  have hminus : (p : ZMod c) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using hz
  rw [hminus]
  apply neg_symbol.mpr
  omega

end BinaryTerminal
