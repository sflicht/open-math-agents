import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
namespace FinitePrime
def block (n : Nat) : Nat → Nat → Bool
  | 0, a => n%a != 0
  | k+1, a => block n k a && block n k (a+2^k)
theorem excludes {n k a : Nat} (h : block n k a = true) {d : Nat} (lo : a ≤ d)
    (hi : d < a+2^k) : ¬ d ∣ n := by
  induction k generalizing a with
  | zero =>
    have ha : a = d := by simp at hi; omega
    subst a
    simpa [block, Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    simp only [block, Bool.and_eq_true] at h
    by_cases hmid : d < a + 2^k
    · exact ih h.1 lo hmid
    · apply ih h.2 (by omega)
      rw [Nat.pow_succ] at hi
      omega
theorem certified {n k : Nat} (h : block n k 2 = true) (h2 : 2 ≤ n) (hr : n < (2+2^k)^2) :
    n.Prime := Nat.prime_def_le_sqrt.mpr ⟨h2, fun _ lo hi => excludes h lo (Nat.lt_of_le_of_lt hi (Nat.sqrt_lt'.mpr hr))⟩
end FinitePrime
theorem pr_2 : Nat.Prime 2 := by decide
theorem pr_3 : Nat.Prime 3 := by decide
theorem pr_29 : Nat.Prime 29 := FinitePrime.certified (k := 3) (by decide) (by decide) (by decide)
theorem pr_149 : Nat.Prime 149 := FinitePrime.certified (k := 4) (by decide) (by decide) (by decide)
theorem pr_60397 : Nat.Prime 60397 := FinitePrime.certified (k := 8) (by decide) (by decide) (by decide)
theorem pr_71081 : Nat.Prime 71081 := FinitePrime.certified (k := 9) (by decide) (by decide) (by decide)
theorem pr_389 : Nat.Prime 389 := FinitePrime.certified (k := 5) (by decide) (by decide) (by decide)
theorem pr_8441857 : Nat.Prime 8441857 := FinitePrime.certified (k := 12) (by decide) (by decide) (by decide)
theorem pr_47 : Nat.Prime 47 := FinitePrime.certified (k := 3) (by decide) (by decide) (by decide)
theorem pr_147457 : Nat.Prime 147457 := FinitePrime.certified (k := 9) (by decide) (by decide) (by decide)
theorem pr_4337 : Nat.Prime 4337 := FinitePrime.certified (k := 7) (by decide) (by decide) (by decide)

theorem complete_factor_list {p : Nat} (hp : p.Prime) (hd : p ∣ 227947254219534337-1) :
    p ∈ [2,3,29,149,60397,71081] := by
  have e : 227947254219534337 - 1 = [2^12, 3^1, 29^1, 149^1, 60397^1, 71081^1].prod := by decide
  rw [e] at hd
  obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_2).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_3).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_29).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_149).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_60397).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hp pr_71081).mp (hp.dvd_of_dvd_pow hpx)
    subst eq
    decide

namespace DyadicCertificate

def powmod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1%m
  | f+1, b, e =>
    let a := powmod m f (b*b%m) (e/2)
    if e%2 = 0 then a else ((b%m)*a)%m

theorem powmod_ok (m f b e : Nat) (h : e < 2^f) : b^e%m = powmod m f b e := by
  induction f generalizing b e with
  | zero =>
    have : e = 0 := by simpa using h
    rw [this, Nat.pow_zero]
    rfl
  | succ f ih =>
    simp only [Nat.pow_succ] at h
    have hi := ih (b*b%m) (e/2) (by omega)
    have hcore : b^(e/2+e/2)%m = powmod m f (b*b%m) (e/2) := by
      calc
        _ = (b^2)^(e/2)%m := by rw [← Nat.pow_mul]; rw [Nat.two_mul]
        _ = (b*b%m)^(e/2)%m := by rw [Nat.pow_two, Nat.pow_mod (b*b)]
        _ = _ := hi
    by_cases par : e%2 = 0
    · simp only [powmod, if_pos par]
      exact (congrArg (fun k => b^k%m) (show e = e/2+e/2 by omega)).trans hcore
    · simp only [powmod, if_neg par]
      calc
        _ = b^((e/2+e/2)+1)%m := congrArg (fun k => b^k%m) (by omega)
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_mod, hcore]

end DyadicCertificate

theorem qr_1 : 5^227947254219534336%227947254219534337 = 1 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 227947254219534336 (by decide)]
  decide

theorem qr_2 : 5^113973627109767168%227947254219534337 = 227947254219534336 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 113973627109767168 (by decide)]
  decide

theorem qr_3 : 5^75982418073178112%227947254219534337 = 227878293239727042 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 75982418073178112 (by decide)]
  decide

theorem qr_29 : 5^7860250145501184%227947254219534337 = 116254055958704207 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 7860250145501184 (by decide)]
  decide

theorem qr_149 : 5^1529847343755264%227947254219534337 = 65279019339969074 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 1529847343755264 (by decide)]
  decide

theorem qr_60397 : 5^3774148620288%227947254219534337 = 142232620291015480 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 3774148620288 (by decide)]
  decide

theorem qr_71081 : 5^3206866169856%227947254219534337 = 55501115047669847 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 3206866169856 (by decide)]
  decide

theorem lucas_certificate :
    5^(227947254219534337-1)%227947254219534337 = 1 ∧
      ∀ q : Nat, q.Prime → q ∣ 227947254219534337-1 → 5^((227947254219534337-1)/q)%227947254219534337 ≠ 1 := by
  rw [show 227947254219534337 - 1 = 227947254219534336 by decide]
  refine ⟨qr_1, ?_⟩
  intro q hq hd
  have hx := complete_factor_list hq hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 227947254219534336 / 2 = 113973627109767168 by decide, qr_2]
    decide
  · rw [show 227947254219534336 / 3 = 75982418073178112 by decide, qr_3]
    decide
  · rw [show 227947254219534336 / 29 = 7860250145501184 by decide, qr_29]
    decide
  · rw [show 227947254219534336 / 149 = 1529847343755264 by decide, qr_149]
    decide
  · rw [show 227947254219534336 / 60397 = 3774148620288 by decide, qr_60397]
    decide
  · rw [show 227947254219534336 / 71081 = 3206866169856 by decide, qr_71081]
    decide

theorem cast_pow_test {e p b : ℕ} : (b:ZMod p)^e=1 ↔ b^e%p=1%p := by
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (b^e) 1 p

theorem zmod_complete_certificate :
    (5:ZMod 227947254219534337)^(227947254219534337-1)=1 ∧ ∀ q : Nat, q.Prime → q ∣ 227947254219534337 - 1 →
    (5:ZMod 227947254219534337)^((227947254219534337-1)/q) ≠ 1 := by
  obtain ⟨power,lower⟩ := lucas_certificate
  constructor
  · exact (cast_pow_test (b:=5)).mpr power
  · intro q hq hd hOne
    exact lower q hq hd ((cast_pow_test (b:=5)).mp hOne)

#print axioms zmod_complete_certificate

theorem large_prime_checked : Nat.Prime 227947254219534337 := lucas_primality _ 5 zmod_complete_certificate.1 zmod_complete_certificate.2
#print axioms large_prime_checked
