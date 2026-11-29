import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
-- Uses the previously merged DirectThirtyOne and DirectLucas certificates and the rational card_test.
namespace OMA.BinaryPhase31.PrimeCertificates

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1 (prime_of_cert)

set_option maxRecDepth 30000 in
theorem prime_87697 : Nat.Prime 87697 := by
  apply prime_of_cert 87697 17 [2,2,2,2,3,3,3,7,29] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_251969 : Nat.Prime 251969 := by
  apply prime_of_cert 251969 3 [2,2,2,2,2,2,31,127] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_375083 : Nat.Prime 375083 := by
  apply prime_of_cert 375083 2 [2,167,1123] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_1280183 : Nat.Prime 1280183 := by
  apply prime_of_cert 1280183 5 [2,19,59,571] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_3477431 : Nat.Prime 3477431 := by
  apply prime_of_cert 3477431 11 [2,5,11,101,313] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_25782919 : Nat.Prime 25782919 := by
  apply prime_of_cert 25782919 3 [2,3,7,7,87697] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_87697

set_option maxRecDepth 30000 in
theorem prime_80396681 : Nat.Prime 80396681 := by
  apply prime_of_cert 80396681 3 [2,2,2,5,7,13,13,1699] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_113741347 : Nat.Prime 113741347 := by
  apply prime_of_cert 113741347 2 [2,3,3137,6043] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
theorem prime_567125497 : Nat.Prime 567125497 := by
  apply prime_of_cert 567125497 5 [2,2,2,3,3,3,7,375083] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_375083

set_option maxRecDepth 30000 in
theorem prime_5056722851 : Nat.Prime 5056722851 := by
  apply prime_of_cert 5056722851 2 [2,5,5,79,1280183] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1280183

set_option maxRecDepth 30000 in
theorem prime_5459584657 : Nat.Prime 5459584657 := by
  apply prime_of_cert 5459584657 5 [2,2,2,2,3,113741347] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_113741347

set_option maxRecDepth 30000 in
theorem prime_24063822521 : Nat.Prime 24063822521 := by
  apply prime_of_cert 24063822521 3 [2,2,2,5,173,3477431] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3477431

set_option maxRecDepth 30000 in
theorem prime_5197785664537 : Nat.Prime 5197785664537 := by
  apply prime_of_cert 5197785664537 13 [2,2,2,3,3,3,24063822521] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24063822521

set_option maxRecDepth 30000 in
theorem prime_35967743720317 : Nat.Prime 35967743720317 := by
  apply prime_of_cert 35967743720317 2 [2,2,3,3,3,61,5459584657] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5459584657

set_option maxRecDepth 30000 in
theorem prime_2016740837840357 : Nat.Prime 2016740837840357 := by
  apply prime_of_cert 2016740837840357 2 [2,2,97,5197785664537] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5197785664537

set_option maxRecDepth 30000 in
theorem prime_1941652873379861968057 : Nat.Prime 1941652873379861968057 := by
  apply prime_of_cert 1941652873379861968057 10 [2,2,2,3,199,80396681,5056722851] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_80396681
  · exact prime_5056722851

set_option maxRecDepth 30000 in
theorem prime_19301855478655894221313 : Nat.Prime 19301855478655894221313 := by
  apply prime_of_cert 19301855478655894221313 5 [2,2,2,2,2,2,2,2,2,3,3,31,67,2016740837840357] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · norm_num
  · norm_num
  · exact prime_2016740837840357

set_option maxRecDepth 30000 in
theorem prime_32206359010364528536290817 : Nat.Prime 32206359010364528536290817 := by
  apply prime_of_cert 32206359010364528536290817 5 [2,2,2,2,2,2,2,2,2,3,3,17,31,907,25782919,567125497] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · norm_num
  · norm_num
  · norm_num
  · exact prime_25782919
  · exact prime_567125497

set_option maxRecDepth 30000 in
theorem prime_15624307475317816130204755452289007981717441 : Nat.Prime 15624307475317816130204755452289007981717441 := by
  apply prime_of_cert 15624307475317816130204755452289007981717441 3 [2,2,2,2,2,2,5,19,31,1187,35967743720317,1941652873379861968057] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_35967743720317
  · exact prime_1941652873379861968057

end OMA.BinaryPhase31.PrimeCertificates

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
namespace OMA.BinaryPhase31
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1 (component force_square lift_residue)

theorem card_test {S : Finset ℕ} {p k : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hp : p ∈ S) (hF : 65537 ∈ S) (hne : p ≠ 65537)
    (test : 2101 / 2097 < (((p : ℚ) + 1) / (p - 2 - (k : ℚ))) *
      (65538 / (65537 - 2 - (k : ℚ)))) : S.card < k := by
  by_contra! hk
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have hkQ : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (one_le_div₀ (denom z hz)).mpr <;> linarith
  have low (z : ℕ) (hz : z ∈ S) : ((z : ℚ) + 1) / (z - 2 - (k : ℚ)) ≤ f z :=
    div_le_div_of_nonneg_left (by positivity) (denom z hz) (by linarith)
  have subset : ({p, 65537} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hF]
  have mul := Finset.prod_le_prod_of_subset_of_one_le (f := f) subset
    (fun z hz => zero_le_one.trans (one z (subset hz))) (fun z hz _ => one z hz)
  simp [hne] at mul
  have lp := low p hp
  have lf := low 65537 hF
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at lf
  have dk : 0 < (65537 : ℚ) - 2 - k := by
    have h := denom 65537 hF
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have bound := mul_le_mul lp lf
    (by apply div_nonneg <;> linarith) (zero_le_one.trans (one p hp))
  exact test.not_ge (by convert (bound.trans mul).trans product using 1 <;> norm_num)



private theorem simple_of_outside {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hp : p.Prime)
    (p2 : p ≠ 2) (pn : p ∣ n) (out : p ∉ S) : n.factorization p=1 := by
  have lo := hp.factorization_pos_of_dvd hn.2.ne' pn
  by_contra fail
  exact out ((rep _).mpr ⟨hp,p2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem shares_three {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (floor : ∀ z∈S, 128≤z)
    (h5 : 5∣n) (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (pn : p∣n) (src : 3∣1+p) : p∈S := by
  by_contra out
  have e1 := simple_of_outside hn rep hp p2 pn out
  have off5 : 5∉S := fun h => by have := floor 5 h; omega
  have e5 := simple_of_outside hn rep (by decide : Nat.Prime 5) (by decide) h5 off5
  have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have mp := Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩
  have d : 3*3∣2*n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ mp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm p5,m5⟩)]
    rw [←mul_assoc]
    apply Dvd.dvd.mul_right
    rw [e1,e5,pow_one,pow_one]
    exact mul_dvd_mul src (by decide)
  have sq : 3^2∣n := (show Nat.Coprime (3*3) 2 by decide).dvd_of_dvd_mul_left d
  have m3 := (rep 3).mpr ⟨Nat.prime_three,by decide,sq⟩
  have := floor 3 m3
  omega

set_option maxRecDepth 30000 in
private theorem prime_251057 : Nat.Prime 251057 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.prime_of_cert 251057 3 [2, 2, 2, 2, 13, 17, 71] (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 30000 in
private theorem prime_634169983 : Nat.Prime 634169983 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.prime_of_cert 634169983 5 [2, 3, 421, 251057] (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_251057

set_option maxRecDepth 30000 in
private theorem prime_2271596879107 : Nat.Prime 2271596879107 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.prime_of_cert 2271596879107 3 [2, 3, 3, 199, 634169983] (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_634169983

set_option maxRecDepth 30000 in
private theorem prime_48448618237594097 : Nat.Prime 48448618237594097 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.prime_of_cert 48448618237594097 3 [2, 2, 2, 2, 31, 43, 2271596879107] (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2271596879107

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem exact_support_of_thirty_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (wt : ∏ z ∈ S, (((z : ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101 / 2097)
    (h5 : 5∣n) (phase : padicValNat 2 n%32=16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (fermat : 65537∈S) (d31 : 31∣padicValNat 2 n) :
    S = ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313} : Finset ℕ) := by
  have res : n.factorization 2%(2*496)=496 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have two : 2∣n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)
  have inj (p : ℕ) (cop : Nat.Coprime p 2) (seed : p∣2^496+1) : p∣n :=
    component hn Nat.prime_two two cop (by simpa only [add_comm 1] using lift_residue seed res)
  have absent (q:ℕ) (pr : q.Prime) (lt : q<152)
      (out : q∉([2,3,5,7,19,31]:List ℕ)) : ¬ q∣n := by
    intro d
    apply out
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using small q pr d lt
  have force (p q : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (cp : Nat.Coprime p 2)
      (seed : p∣2^496+1) (qp : q.Prime) (cq : Nat.Coprime q 2) (lt : q<152)
      (out : q∉([2,3,5,7,19,31]:List ℕ)) (link : q∣1+p) : p∈S :=
    (rep p).mpr ⟨pp,p2,force_square hn pp (inj p cp seed) cq link (absent q qp lt out)⟩
  have m1 := force 5953 13 (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m2 := force 251969 37 PrimeCertificates.prime_251969 (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m3 := force 19301855478655894221313 37 PrimeCertificates.prime_19301855478655894221313
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m4 := force 32206359010364528536290817 61 PrimeCertificates.prime_32206359010364528536290817
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m5 := shares_three hn rep (fun z hz => (adm z hz).1) h5
    PrimeCertificates.prime_15624307475317816130204755452289007981717441 (by decide) (by decide)
    (inj 15624307475317816130204755452289007981717441 (by decide) (by decide)) (by decide)
  have count := card_test (k:=8) (fun z hz => (adm z hz).2) wt m1 fermat (by decide) (by norm_num)
  have last : 214272694389796220531917097586652873821573313 ∈ S := by
    by_contra outside
    have dmem := (required_repeated_prime hn rep phase (absent 17 (by norm_num) (by decide) (by decide)) d31).resolve_left outside
    have root := inj 214272694389796220531917097586652873821573313 (by decide) (by decide)
    have simple := simple_of_outside hn rep prime_214272694389796220531917097586652873821573313 (by decide) root outside
    have child : 48448618237594097 ∣ n := by
      apply component hn prime_214272694389796220531917097586652873821573313 root (by decide : Nat.Coprime 48448618237594097 2)
      rw [simple,pow_one]
      decide
    have cmem := (rep 48448618237594097).mpr ⟨prime_48448618237594097, by decide,
      force_square hn prime_48448618237594097 child (by decide : Nat.Coprime 83 2) (by decide)
        (absent 83 (by norm_num) (by decide) (by decide))⟩
    let eight : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,1256731051,48448618237594097}
    have sub : eight ⊆ S := by
      intro z hz
      simp only [eight,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have c8 : eight.card=8 := by decide
    have lower := Finset.card_le_card sub
    rw [c8] at lower
    exact (Nat.not_lt_of_ge lower) count
  let seven : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313}
  have sub : seven ⊆ S := by
    intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have c7 : seven.card=7 := by decide
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [c7]
  exact Nat.le_of_lt_succ count

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem no_thirty_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (wt : ∏ z ∈ S, (((z : ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101 / 2097)
    (h5 : 5∣n) (phase : padicValNat 2 n%32=16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (fermat : 65537∈S) (big : 14379237889∈S) : ¬31∣padicValNat 2 n := by
  intro d31
  have eqS := exact_support_of_thirty_one hn rep adm wt h5 phase small fermat d31
  rw [eqS] at big
  exact (by decide : 14379237889 ∉ ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313} : Finset ℕ)) big

end OMA.BinaryPhase31
