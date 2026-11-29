import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace OMA.Fixed1729Ten

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro hc
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using hc)

set_option maxHeartbeats 4000000 in
theorem prime_large_seed : Nat.Prime 227947254219534337 := by
  refine lucas_primality 227947254219534337 (5 : ZMod 227947254219534337) ?_ (fun q hq hd => ?_)
  · rw [show 227947254219534337 - 1 = 227947254219534336 from by norm_num]
    reduce_mod_char
  · have e : 227947254219534337 - 1 = [2^12, 3^1, 29^1, 149^1, 60397^1, 71081^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 2 = 113973627109767168 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 113973627109767168 = ((227947254219534336 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 3 = 75982418073178112 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 75982418073178112 = ((227878293239727042 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 29 = 7860250145501184 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 7860250145501184 = ((116254055958704207 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 149 = 1529847343755264 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 1529847343755264 = ((65279019339969074 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 60397)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 60397 = 3774148620288 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 3774148620288 = ((142232620291015480 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71081)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 71081 = 3206866169856 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 3206866169856 = ((55501115047669847 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)

end OMA.Fixed1729Ten
