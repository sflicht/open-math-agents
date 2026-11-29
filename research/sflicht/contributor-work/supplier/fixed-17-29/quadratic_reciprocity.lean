import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Defs

namespace OMA.Fixed1729

instance primeTwentyNine : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem witness_symbol_ne_one {p t : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hord : orderOf (29 : ZMod p) = 2 ^ (t + 1))
    (hval : padicValNat 2 (p - 1) = t + 1) :
    legendreSym 29 (p : ℤ) ≠ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hs
  have hsym : legendreSym p 29 = 1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four
      (p := 29) (q := p) (by decide) hp2).trans hs
  have heuler := legendreSym.eq_pow p 29
  rw [hsym] at heuler
  have hone : (29 : ZMod p) ^ (p / 2) = 1 := by simpa using heuler.symm
  have hd := orderOf_dvd_of_pow_eq_one hone
  rw [hord] at hd
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hdouble : 2 ^ (t + 2) ∣ p - 1 := by
    rw [show p - 1 = (p / 2) * 2 by omega, pow_succ]
    exact Nat.mul_dvd_mul_right hd 2
  have hpos := hp.two_le
  have hle := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (by omega : p - 1 ≠ 0)).mp hdouble
  omega

theorem witness_cannot_supply_29 {p t : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hord : orderOf (29 : ZMod p) = 2 ^ (t + 1))
    (hval : padicValNat 2 (p - 1) = t + 1) :
    ¬ 29 ∣ p + 1 := by
  intro sends
  have hz := (ZMod.natCast_eq_zero_iff (p + 1) 29).mpr sends
  rw [Nat.cast_add, Nat.cast_one] at hz
  have hm : (p : ZMod 29) = -1 := calc
    (p : ZMod 29) = ((p : ZMod 29) + 1) - 1 := by simp
    _ = -1 := by rw [hz, zero_sub]
  apply witness_symbol_ne_one hp hp2 hord hval
  calc
    legendreSym 29 (p : ℤ) = legendreSym 29 (-1) := by
      simp only [legendreSym, Int.cast_natCast, Int.cast_neg, Int.cast_one, hm]
    _ = 1 := (legendreSym.at_neg_one (by decide : 29 ≠ 2)).trans
      (ZMod.χ₄_nat_one_mod_four (by decide : 29 % 4 = 1))

theorem witness_not_one_mod_29 {p t : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hord : orderOf (29 : ZMod p) = 2 ^ (t + 1))
    (hval : padicValNat 2 (p - 1) = t + 1) :
    p % 29 ≠ 1 := by
  intro hone
  have hz : (p : ZMod 29) = 1 := by
    rw [← ZMod.natCast_mod p 29, hone, Nat.cast_one]
  apply witness_symbol_ne_one hp hp2 hord hval
  calc
    legendreSym 29 (p : ℤ) = legendreSym 29 1 := by
      simp only [legendreSym, Int.cast_natCast, Int.cast_one, hz]
    _ = 1 := legendreSym.at_one 29

end OMA.Fixed1729
