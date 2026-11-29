import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

namespace OMA.BinaryWitness

open Polynomial

theorem cyclotomic_layer_mod32 (d : ℕ) (ho : Odd d) (hs : Squarefree d) :
    eval (16 : ZMod 32) (cyclotomic (2*d) (ZMod 32)) = 17 := by
  induction d using induction_on_primes with
  | zero => simp at ho
  | one =>
    rw [mul_one, cyclotomic_two, eval_add, eval_X, eval_one]
    decide
  | prime_mul p d hp ih =>
    obtain ⟨hop, hod⟩ := Nat.odd_mul.mp ho
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hop; omega
    have hcop := Nat.coprime_of_squarefree_mul hs
    have hpd : ¬p ∣ 2*d := by
      intro h
      rcases hp.dvd_mul.mp h with h2 | hd
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hp.coprime_iff_not_dvd.mp hcop hd
    have hzero : (16 : ZMod 32)^p = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [hk, pow_add, show (16 : ZMod 32)^2 = 0 by decide, zero_mul]
    have dpos : 0 < d := by obtain ⟨k, hk⟩ := hod; omega
    have ident := congrArg (eval (16 : ZMod 32))
      (cyclotomic_expand_eq_cyclotomic_mul hp hpd (ZMod 32))
    rw [expand_eval, hzero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega),
      eval_mul, ih hod hs.of_mul_right] at ident
    rw [show 2*(p*d) = 2*d*p by ac_rfl]
    calc
      _ = eval (16 : ZMod 32) (cyclotomic (2*d*p) (ZMod 32)) * (17*17) := by
        rw [show (17 : ZMod 32)*17 = 1 by decide, mul_one]
      _ = 17 := by rw [← mul_assoc, ← ident, one_mul]

#print axioms cyclotomic_layer_mod32
end OMA.BinaryWitness
