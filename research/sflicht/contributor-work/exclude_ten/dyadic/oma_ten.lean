import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

namespace OMA.Fixed1729Ten

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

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

private theorem simple_factor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ c, c ∈ ({17,29}:Finset ℕ) ↔ c.Prime ∧ c ≠ 2 ∧ c^2 ∣ n)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h17 : p ≠ 17) (h29 : p ≠ 29) :
    n.factorization p = 1 := by
  have hpos := fact_pos hp
  have prime := Nat.prime_of_mem_primeFactors hp
  by_contra off
  have hs := (rep p).mpr ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  simpa [h17,h29] using hs

set_option maxRecDepth 10000 in
theorem phase_ten_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 10 := by
  intro ht
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k:=k)
    (by decide : 2 ≠ 1) (by omega : n.factorization 29 ≠ 0)
  have hlo : 1024 ∣ n.factorization 29 := (powcrit 10).mpr (by omega)
  have hhi : ¬2048 ∣ n.factorization 29 := fun h => by
    have := (powcrit 11).mp h
    omega
  have hres : n.factorization 29 % (2*1024) = 1024 := by omega
  have hdseed : 227947254219534337 ∣ 1 + 29^1024 := by decide
  have hdlarge := hdseed.trans (one_add_pow_dvd_of_odd_mul hres)
  have memlarge : 227947254219534337 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_large_seed, dvd_of_dvd_two_mul (cop2 prime_large_seed (by decide))
        (dvd_two_mul_of_src hn mem29 hdlarge), hn.2.ne'⟩
  have hlarge := simple_factor hn rep memlarge (by decide) (by decide) (by decide)
  have hdsmall : 389 ∣ 1 + 227947254219534337 ^ n.factorization 227947254219534337 := by
    rw [hlarge, pow_one]
    decide
  have p389 : Nat.Prime 389 := by norm_num
  have mem389 : 389 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨p389, dvd_of_dvd_two_mul (cop2 p389 (by decide)) (dvd_two_mul_of_src hn memlarge hdsmall), hn.2.ne'⟩
  have hsmall := simple_factor hn rep mem389 (by decide) (by decide) (by decide)
  have heq := unique 389 mem389 (by decide) (by simp [hsmall])
  omega

end OMA.Fixed1729Ten
