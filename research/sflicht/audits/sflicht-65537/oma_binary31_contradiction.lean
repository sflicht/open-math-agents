import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

namespace OMA.BinaryPhase31

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1 (prime_of_cert component force_square lift_residue)

set_option maxRecDepth 20000 in
private theorem prime_12241 : Nat.Prime 12241 := by
  apply prime_of_cert 12241 7 [2, 2, 2, 2, 3, 3, 5, 17] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 20000 in
private theorem prime_24821 : Nat.Prime 24821 := by
  apply prime_of_cert 24821 2 [2, 2, 5, 17, 73] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 20000 in
private theorem prime_33023 : Nat.Prime 33023 := by
  apply prime_of_cert 33023 5 [2, 11, 19, 79] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 20000 in
private theorem prime_514123 : Nat.Prime 514123 := by
  apply prime_of_cert 514123 2 [2, 3, 7, 12241] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12241

set_option maxRecDepth 20000 in
private theorem prime_1191409 : Nat.Prime 1191409 := by
  apply prime_of_cert 1191409 13 [2, 2, 2, 2, 3, 24821] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24821

set_option maxRecDepth 20000 in
private theorem prime_63404161 : Nat.Prime 63404161 := by
  apply prime_of_cert 63404161 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 33023] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_33023

set_option maxRecDepth 20000 in
private theorem prime_141351913 : Nat.Prime 141351913 := by
  apply prime_of_cert 141351913 5 [2, 2, 2, 3, 3, 3, 13, 71, 709] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 20000 in
private theorem prime_1256731051 : Nat.Prime 1256731051 := by
  apply prime_of_cert 1256731051 11 [2, 3, 5, 5, 107, 78301] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 20000 in
private theorem prime_1394891543 : Nat.Prime 1394891543 := by
  apply prime_of_cert 1394891543 5 [2, 11, 63404161] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_63404161

set_option maxRecDepth 20000 in
private theorem prime_6807070729841 : Nat.Prime 6807070729841 := by
  apply prime_of_cert 6807070729841 3 [2, 2, 2, 2, 5, 61, 1394891543] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1394891543

set_option maxRecDepth 20000 in
private theorem prime_13254725840823774286340609 : Nat.Prime 13254725840823774286340609 := by
  apply prime_of_cert 13254725840823774286340609 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 23, 141351913, 1191409, 514123] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_141351913
  · exact prime_1191409
  · exact prime_514123

set_option maxRecDepth 20000 in
private theorem prime_214272694389796220531917097586652873821573313 : Nat.Prime 214272694389796220531917097586652873821573313 := by
  apply prime_of_cert 214272694389796220531917097586652873821573313 10 [2, 2, 2, 2, 2, 2, 3, 3, 7, 19, 31, 6807070729841, 13254725840823774286340609] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6807070729841
  · exact prime_13254725840823774286340609

set_option maxRecDepth 20000 in
theorem required_repeated_prime {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (phase : padicValNat 2 n % 32 = 16) (off17 : ¬17 ∣ n) (div31 : 31 ∣ padicValNat 2 n) :
    214272694389796220531917097586652873821573313 ∈ S ∨ 1256731051 ∈ S := by
  have ha : n.factorization 2 % (2*496) = 496 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have mem2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  have root : 214272694389796220531917097586652873821573313 ∣ 2^n.factorization 2+1 :=
    lift_residue (by decide : 214272694389796220531917097586652873821573313 ∣ 2^496+1) ha
  have mL := component hn Nat.prime_two mem2 (by decide : Nat.Coprime 214272694389796220531917097586652873821573313 2)
    (by simpa only [add_comm 1] using root)
  by_cases left : 214272694389796220531917097586652873821573313 ∈ S
  · exact Or.inl left
  · right
    have dmem : 1256731051 ∣ n := by
      by_contra absent
      exact left ((rep _).mpr ⟨prime_214272694389796220531917097586652873821573313, by decide,
        force_square hn prime_214272694389796220531917097586652873821573313 mL (by decide : Nat.Coprime 1256731051 2) (by decide) absent⟩)
    exact (rep _).mpr ⟨prime_1256731051, by decide,
      force_square hn prime_1256731051 dmem (by decide : Nat.Coprime 17 2) (by decide) off17⟩

end OMA.BinaryPhase31
