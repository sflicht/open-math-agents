import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.ByContra

namespace OMA.Fixed1729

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
    (hord : True)
    (witness_cannot_supply_29 : p.Prime → p ≠ 2 → True → padicValNat 2 (p - 1) = t + 1 → ¬29 ∣ p+1)
    (witness_not_one_mod_29 : p.Prime → p ≠ 2 → True → padicValNat 2 (p - 1) = t + 1 → p%29 ≠ 1)
    (hval : padicValNat 2 (p - 1) = t + 1) :
    ¬29 ∣ p+1 ∧ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ p+1 ∧ q < p := by
  have hp2 : p ≠ 2 := by omega
  have h29 := witness_cannot_supply_29 hp hp2 hord hval
  have h1 := witness_not_one_mod_29 hp hp2 hord hval
  have h128 : 128 ∣ p-1 := (Nat.pow_dvd_iff_le_padicValNat (k := 7)
    (by decide : 2 ≠ 1) (by omega : p - 1 ≠ 0)).mpr (by omega)
  exact ⟨h29, witness_forces_smaller_prime (by omega) h1 h29⟩

end OMA.Fixed1729
#print axioms OMA.Fixed1729.structure_witness
