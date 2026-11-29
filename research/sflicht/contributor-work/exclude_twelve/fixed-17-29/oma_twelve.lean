import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

namespace OMA.Fixed1729Twelve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

set_option maxHeartbeats 4000000 in
theorem prime_large_seed : Nat.Prime 13055969845249 := by
  refine lucas_primality 13055969845249 (13 : ZMod 13055969845249) ?_ (fun p hp hd => ?_)
  · rw [show 13055969845249 - 1 = 13055969845248 from by norm_num]
    reduce_mod_char
  · have e : 13055969845249 - 1 = [2^13, 3^1, 11^1, 761^1, 63463^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 2 = 6527984922624 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 6527984922624 = ((13055969845248 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 3 = 4351989948416 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 4351989948416 = ((12579634893834 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 11 = 1186906349568 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 1186906349568 = ((4653458802804 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 761 = 17156333568 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 17156333568 = ((7257346329646 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 63463 = 205725696 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 205725696 = ((8466155053052 : ℕ) : ZMod 13055969845249) := by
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

set_option maxRecDepth 20000 in
theorem phase_twelve_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (five : n.factorization 5 = 1) :
    padicValNat 2 (n.factorization 29) ≠ 12 := by
  intro ht
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k:=k)
    (by decide : 2 ≠ 1) (by omega : n.factorization 29 ≠ 0)
  have hlo : 4096 ∣ n.factorization 29 := (powcrit 12).mpr (by omega)
  have hhi : ¬8192 ∣ n.factorization 29 := fun h => by
    have := (powcrit 13).mp h
    omega
  have hres : n.factorization 29 % (2*4096) = 4096 := by omega
  have hdseed : 13055969845249 ∣ 1 + 29^4096 := by
    decide
  have hdlarge := hdseed.trans (one_add_pow_dvd_of_odd_mul hres)
  have memlarge : 13055969845249 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_large_seed, dvd_of_dvd_two_mul (cop2 prime_large_seed (by decide))
        (dvd_two_mul_of_src hn mem29 hdlarge), hn.2.ne'⟩
  have hlarge := simple_factor hn rep memlarge (by decide) (by decide) (by decide)
  have hd25 : 25 ∣ 1 + 13055969845249 ^ n.factorization 13055969845249 := by
    rw [hlarge, pow_one]
    decide
  have hn25 : 25 ∣ n := dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn memlarge hd25)
  have h5 : 2 ≤ n.factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp hn25
  omega

end OMA.Fixed1729Twelve
