import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

namespace OMA.BinaryWitness

theorem layer_recurrence_mod32 (C : ℕ → ZMod 32 → ZMod 32)
    (at_two : C 2 16 = 17) (at_zero : ∀ n, 1 < n → C n 0 = 1)
    (expand : ∀ p n : ℕ, p.Prime → ¬p ∣ n → C n (16^p) = C (n*p) 16 * C n 16)
    (d : ℕ) (ho : Odd d) (hs : ∀ q : ℕ, q.Prime → ¬q*q ∣ d) : C (2*d) 16 = 17 := by
  induction d using induction_on_primes with
  | zero => simp at ho
  | one => simpa only [mul_one] using at_two
  | prime_mul p d hp ih =>
    obtain ⟨hop, hod⟩ := Nat.odd_mul.mp ho
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hop; omega
    have hpd : ¬p ∣ 2*d := by
      intro h
      rcases hp.dvd_mul.mp h with h2 | hd
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hs p hp (Nat.mul_dvd_mul_left p hd)
    have hsf : ∀ q : ℕ, q.Prime → ¬q*q ∣ d := fun q hq hd =>
      hs q hq (hd.trans (dvd_mul_left d p))
    have hzero : (16 : ZMod 32)^p = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [hk, pow_add, show (16 : ZMod 32)^2 = 0 by decide, zero_mul]
    have dpos : 0 < d := by obtain ⟨k, hk⟩ := hod; omega
    have ident := expand p (2*d) hp hpd
    rw [hzero, at_zero _ (by omega), ih hod hsf] at ident
    rw [show 2*(p*d) = 2*d*p by ac_rfl]
    calc
      _ = C (2*d*p) 16 * (17*17) := by rw [show (17:ZMod 32)*17=1 by decide, mul_one]
      _ = 17 := by rw [← mul_assoc, ← ident, one_mul]

#print axioms layer_recurrence_mod32
end OMA.BinaryWitness
