import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

-- The 2 mod 4 phase forces a chain of simple primes ending at 11.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1 (force_square)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1 (ufac layer)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S rep size weight _ _ _ _ _ _ _ _ _ low _ _ _ _ belongs _ _ phase
  have big := adm_ge_2100 (N := S) (fun p hp => ⟨((rep p).mp hp).1, size p hp⟩) weight
  have back {p q : ℕ} (hp : p.Prime) (odd : p ≠ 2) (small : p < 2100)
      (cop : Nat.Coprime q 2) (next : q ∣ 1 + p) (off : ¬ q ∣ n) : ¬ p ∣ n := by
    intro divides
    have sq := force_square hn hp divides cop next off
    exact (Nat.not_le_of_gt small) (big p ((rep p).mpr ⟨hp, odd, sq⟩))
  have no11 : ¬ 11 ∣ n := by
    intro divides
    exact (by decide : ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31))
      (low 11 (by decide) divides (by decide))
  have no307 : ¬ 307 ∣ n := back (by norm_num) (by decide) (by decide)
    (by decide : Nat.Coprime 11 2) (by decide) no11
  have no613 : ¬ 613 ∣ n := back (by norm_num) (by decide) (by decide)
    (by decide : Nat.Coprime 307 2) (by decide) no307
  have seed := (rep 14379237889).mp belongs
  have reaches : 613 ∣ 14379237889 ^ n.factorization 14379237889 + 1 :=
    (by decide : 613 ∣ 14379237889 ^ 2 + 1).trans (layer phase)
  exact False.elim (no613 ((by decide : Nat.Coprime 613 2).dvd_of_dvd_mul_left
    (reaches.trans (ufac hn seed.1 ((dvd_pow_self _ two_ne_zero).trans seed.2.2)))))
