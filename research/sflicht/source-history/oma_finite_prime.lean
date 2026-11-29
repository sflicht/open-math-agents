import Mathlib.Data.Nat.Prime.Basic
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
