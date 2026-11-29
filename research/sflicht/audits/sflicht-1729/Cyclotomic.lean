import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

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

open Polynomial

theorem squarefree_layer_value (C : ℕ → Polynomial (ZMod 32))
    (two : C 2 = X+1)
    (zeroCoeff : ∀ n, 1 < n → (C n).coeff 0 = 1)
    (expandFresh : ∀ {p n : ℕ}, p.Prime → ¬p ∣ n →
      expand (ZMod 32) p (C n) = C (n*p) * C n)
    {d : ℕ} (ho : Odd d) (hs : ∀ q : ℕ, q.Prime → ¬q*q ∣ d) :
    eval 16 (C (2*d)) = 17 := by
  refine layer_recurrence_mod32 (fun n x => eval x (C n)) ?_ ?_ ?_ d ho hs
  · simpa only [two, eval_add, eval_X, eval_one] using (show (16 : ZMod 32)+1 = 17 by decide)
  · intro n hn
    rw [← coeff_zero_eq_eval_zero, zeroCoeff n hn]
  · intro p n hp hpn
    rw [← expand_eval, expandFresh hp hpn, eval_mul]

theorem value_at_binary (C : ℕ → Polynomial (ZMod 32))
    (expandRepeat : ∀ {p n : ℕ}, p.Prime → p ∣ n → expand (ZMod 32) p (C n) = C (n*p))
    (d : ℕ) : eval (2 : ZMod 32) (C (8*d)) = eval 16 (C (2*d)) := by
  have step (u : ℕ) (hu : 2 ∣ u) (x : ZMod 32) : eval x (C (u*2)) = eval (x^2) (C u) := by
    rw [← expandRepeat Nat.prime_two hu, expand_eval]
  rw [show 8*d = ((2*d)*2)*2 by omega, step _ (dvd_mul_left 2 _) 2,
      step _ (dvd_mul_right 2 _) ((2 : ZMod 32)^2),
      show ((2 : ZMod 32)^2)^2 = 16 by decide]

theorem repeated_layer_value (C : ℕ → Polynomial (ZMod 32))
    (zeroCoeff : ∀ n, 1 < n → (C n).coeff 0 = 1)
    (expandRepeat : ∀ {p n : ℕ}, p.Prime → p ∣ n → expand (ZMod 32) p (C n) = C (n*p))
    {d : ℕ} (ho : Odd d) {p : ℕ} (hp : p.Prime) (hsq : p*p ∣ d) :
    eval 16 (C (2*d)) = 1 := by
  obtain ⟨k, hk⟩ := hsq
  have hzero : (16 : ZMod 32)^p = 0 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hp.two_le
    rw [hv, pow_add, show (16 : ZMod 32)^2 = 0 by decide, zero_mul]
  have hkp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    simp [hk] at ho
  have hm : 1 < 2 * (p*k) := by
    have pp := Nat.mul_pos hp.pos hkp
    omega
  rw [show 2*d = (2*(p*k))*p by rw [hk]; ac_rfl,
      ← expandRepeat hp ((dvd_mul_right p k).trans (dvd_mul_left _ 2)),
      expand_eval, hzero, ← coeff_zero_eq_eval_zero, zeroCoeff _ hm]


theorem cyclotomic_layer_mod32 {d : ℕ} (ho : Odd d) (hs : Squarefree d) :
    eval (16 : ZMod 32) (cyclotomic (2*d) (ZMod 32)) = 17 :=
  squarefree_layer_value (fun n => cyclotomic n (ZMod 32)) (cyclotomic_two _)
    (fun _ hn => cyclotomic_coeff_zero _ hn)
    (fun hp hpn => cyclotomic_expand_eq_cyclotomic_mul hp hpn _) ho
    (Nat.squarefree_iff_prime_squarefree.mp hs)

theorem cyclotomic_binary_mod32 {d : ℕ} (ho : Odd d) (hs : Squarefree d) :
    eval (2 : ZMod 32) (cyclotomic (8*d) (ZMod 32)) = 17 :=
  (value_at_binary (fun n => cyclotomic n (ZMod 32))
    (fun hp hpn => cyclotomic_expand_eq_cyclotomic hp hpn _) d).trans
    (cyclotomic_layer_mod32 ho hs)

theorem cyclotomic_nonsquarefree_mod32 {d : ℕ} (ho : Odd d) (hs : ¬Squarefree d) :
    eval (16 : ZMod 32) (cyclotomic (2*d) (ZMod 32)) = 1 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push_neg at hs
  obtain ⟨p,hp,hd⟩ := hs
  exact repeated_layer_value (fun n => cyclotomic n (ZMod 32))
    (fun _ hn => cyclotomic_coeff_zero _ hn)
    (fun hp hpn => cyclotomic_expand_eq_cyclotomic hp hpn _) ho hp hd

#print axioms cyclotomic_binary_mod32
#print axioms cyclotomic_nonsquarefree_mod32
end OMA.BinaryWitness
