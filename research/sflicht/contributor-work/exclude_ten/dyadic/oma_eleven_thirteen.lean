import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

namespace OMA.Fixed1729Ten

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)


private theorem successor_obstruction {n d q c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (hq : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (q29 : q ≠ 29)
    (hc : c.Prime) (c2 : c ≠ 2) (c17 : c ≠ 17) (c29 : c ≠ 29)
    (to5 : c % 3 = 2) (off5 : c ≠ 5) (seed : q ∣ 1 + 29^d)
    (link : c ∣ 1 + q) (phase : n.factorization 29 % (2*d) = d) : False := by
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have m29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq q2)
      (dvd_two_mul_of_src hn m29 (seed.trans (one_add_pow_dvd_of_odd_mul phase))), hn.2.ne'⟩
  have eqone := simple_factor hn rep mq q2 q17 q29
  have mc : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hc, dvd_of_dvd_two_mul (cop2 hc c2)
      (dvd_two_mul_of_src hn mq (by simpa only [eqone, pow_one] using link)), hn.2.ne'⟩
  exact off5 (unique c mc to5 (by simp [simple_factor hn rep mc c2 c17 c29]))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem phase_eleven_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 11 := by
  intro ht
  have he : n.factorization 29 ≠ 0 := by
    intro zero
    simp [zero] at ht
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k := k) (by decide : 2 ≠ 1) he
  have hlo : 2048 ∣ n.factorization 29 := (powcrit 11).mpr (by omega)
  have hhi : ¬4096 ∣ n.factorization 29 := fun h => by
    have := (powcrit 12).mp h
    omega
  exact successor_obstruction (d := 2048) (q := 8441857) (c := 47)
    hn rep unique (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem phase_thirteen_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 13 := by
  intro ht
  have he : n.factorization 29 ≠ 0 := by
    intro zero
    simp [zero] at ht
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k := k) (by decide : 2 ≠ 1) he
  have hlo : 8192 ∣ n.factorization 29 := (powcrit 13).mpr (by omega)
  have hhi : ¬16384 ∣ n.factorization 29 := fun h => by
    have := (powcrit 14).mp h
    omega
  exact successor_obstruction (d := 8192) (q := 147457) (c := 4337)
    hn rep unique (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)

end OMA.Fixed1729Ten
