import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.ByContra

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2

def H1 : Prop :=
  ∀ r t : ℕ, r.Prime → 29 < r → 10 ≤ t →
    orderOf (29 : ZMod r) = 2^(t+1) → padicValNat 2 (r-1) = t+1 →
    ¬29 ∣ r+1 ∧ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ r+1 ∧ q < r

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2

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



private theorem residue_period {m : ℕ} (h : 17^4 ≡ 1 [MOD m]) (j : ℕ) :
    17^j ≡ 17^(j%4) [MOD m] := by
  calc
    _ = 17^(j%4)*(17^4)^(j/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 17^(j%4)*1^(j/4) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

theorem witness_forces_smaller_prime {r : ℕ} (h128 : r%128 = 1)
    (h29 : r%29 ≠ 1) (off29 : ¬29 ∣ r+1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ r+1 ∧ q < r := by
  let m := (r+1)/2
  have heq : r+1 = 2*m := by dsimp [m]; omega
  have hm : m%64 = 1 := by omega
  have hmlt : m < r := by omega
  by_contra! reject
  have only17 : ∀ {q : ℕ}, q.Prime → q ∣ m → q = 17 := by
    intro q hq hd
    by_contra h17
    have hqr : q ∣ r+1 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hd 2
    have h2 : q ≠ 2 := by rintro rfl; omega
    have hq29 : q ≠ 29 := by rintro rfl; exact off29 hqr
    exact (Nat.not_le_of_gt ((Nat.le_of_dvd (by omega) hd).trans_lt hmlt))
      (reject q hq h2 h17 hq29 hqr)
  obtain hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m ≠ 0) only17
  let j := m.primeFactorsList.length
  change m = 17^j at hpow
  have hmod := residue_period (m := 64) (by decide) j
  change 17^j%64 = 17^(j%4)%64 at hmod
  have table : ∀ k < 4, 17^k%64 = 1 → k = 0 := by decide
  have hj : j%4 = 0 := table _ (Nat.mod_lt _ (by decide)) (hmod.symm.trans (hpow ▸ hm))
  have hmod' := residue_period (m := 29) (by decide) j
  change 17^j%29 = 17^(j%4)%29 at hmod'
  rw [hj] at hmod'
  have hm29 : m%29 = 1 := by rw [hpow]; exact hmod'
  omega


theorem structure_witness {p t : ℕ} (hp : Nat.Prime p) (hp29 : 29 < p) (ht : 10 ≤ t)
    (hord : orderOf (29 : ZMod p) = 2 ^ (t + 1))
    (hval : padicValNat 2 (p - 1) = t + 1) :
    ¬29 ∣ p+1 ∧ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ p+1 ∧ q < p := by
  have hp2 : p ≠ 2 := by omega
  have h29 := witness_cannot_supply_29 hp hp2 hord hval
  have h1 := witness_not_one_mod_29 hp hp2 hord hval
  have h128 : 128 ∣ p-1 := (Nat.pow_dvd_iff_le_padicValNat (k := 7)
    (by decide : 2 ≠ 1) (by omega : p - 1 ≠ 0)).mpr (by omega)
  exact ⟨h29, witness_forces_smaller_prime (by omega) h1 h29⟩

end OMA.Fixed1729

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro r t hr large ht hord hval
  exact OMA.Fixed1729.structure_witness hr large ht hord hval

#print axioms OMA.solution
