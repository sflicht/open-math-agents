import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Padics.PadicVal.Defs

namespace OMA.BinaryPhase31.Helpers
open OMA.R_Erdos1052_erdos_1052_R1
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

theorem component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  apply hd.trans
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

theorem force_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1+p) (he : ¬q ∣ n) : p^2 ∣ n := by
  by_contra hs
  have he1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p^1 ∣ n by simpa using hpn)
  have he2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
  have h1 : n.factorization p = 1 := by omega
  exact he (component hn hp hpn hq (by simpa [h1] using hd))

theorem lift_residue {p b d e : ℕ} (seed : p ∣ b^d+1) (res : e % (2*d) = d) :
    p ∣ b^e+1 := by
  let t := e / (2*d)
  have decomp := Nat.mod_add_div e (2*d)
  rw [res] at decomp
  have det : e = d*(2*t+1) := by
    dsimp [t]
    nlinarith only [decomp]
  rw [det, pow_mul]
  have odd : Odd (2*t+1) := ⟨t, by ring⟩
  exact seed.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (b^d) 1)

end OMA.BinaryPhase31.Helpers

-- Uses the previously merged DirectThirtyOne and DirectLucas certificates and the rational card_test.
namespace OMA.BinaryPhase31.PrimeCertificates

open OMA.BinaryPhase31.Helpers (prime_of_cert)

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

open OMA.BinaryPhase31.Helpers (prime_of_cert component force_square lift_residue)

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
open OMA.BinaryPhase31.Helpers (component force_square lift_residue)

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
  apply OMA.BinaryPhase31.Helpers.prime_of_cert 251057 3 [2, 2, 2, 2, 13, 17, 71] (by decide +kernel)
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
  apply OMA.BinaryPhase31.Helpers.prime_of_cert 634169983 5 [2, 3, 421, 251057] (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_251057

set_option maxRecDepth 30000 in
private theorem prime_2271596879107 : Nat.Prime 2271596879107 := by
  apply OMA.BinaryPhase31.Helpers.prime_of_cert 2271596879107 3 [2, 3, 3, 199, 634169983] (by decide +kernel)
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
  apply OMA.BinaryPhase31.Helpers.prime_of_cert 48448618237594097 3 [2, 2, 2, 2, 31, 43, 2271596879107] (by decide +kernel)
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
    (d31 : 31∣padicValNat 2 n) :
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
  have fermat := shares_three hn rep (fun z hz => (adm z hz).1) h5
    (by norm_num : Nat.Prime 65537) (by decide) (by decide)
    (inj 65537 (by decide) (by decide)) (by decide)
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


end OMA.BinaryPhase31


namespace OMA.Forest31
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2

set_option maxRecDepth 10000 in
theorem sharpFiber {u : ℕ} (hu : 3 ≤ u) (hmod : u % 3 ≠ 0) (Q : Finset ℕ)
    (primes : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  by_cases h5953 : u = 5953
  · subst u
    rw [if_pos rfl]
    have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
      intro q hq q' hq' hlt
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * 5953 ≤ 2 ^ k * 5953 := Nat.mul_le_mul_right _ this
        omega
      by_cases h1 : k' = k + 1
      · subst h1
        rw [pow_succ] at he'
        have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
        omega
      · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (k + 2) * 5953 ≤ 2 ^ k' * 5953 := Nat.mul_le_mul_right _ this
        have e : 2 ^ (k + 2) * 5953 = 4 * (2 ^ k * 5953) := by ring
        omega

    have first : ∀ k < 7, 1 ≤ k → (2^k*5953)%3 = 2 →
        5 ∣ 2^k*5953-1 ∨ 2^k*5953-1 = 47623 := by decide
    have hge : ∀ q ∈ Q.erase 47623, 761984 ≤ q+1 := by
      intro q hq
      obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp hq
      obtain ⟨hmod3, k, hk, e⟩ := hQ q hmem
      by_cases small : k < 7
      · have hpr : (2^k*5953-1).Prime := by simpa [← e] using primes q hmem
        rcases first k small hk (e ▸ hmod3) with bad | heq
        · have hpos : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
          exact ((Nat.not_prime_of_dvd_of_lt bad (by decide) (by omega)) hpr).elim
        · omega
      · have hp : 2^7 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have tail := quad_tail (Q.erase 47623).card (Q.erase 47623) 761984 rfl (by decide)
      hge (fun q hq z hz hlt => hq4 q (Finset.mem_of_mem_erase hq) z (Finset.mem_of_mem_erase hz) hlt)
    by_cases includes : 47623 ∈ Q
    · rw [← Finset.mul_prod_erase Q _ includes]
      exact (mul_le_mul_of_nonneg_left tail (by norm_num)).trans (by norm_num)
    · rw [Finset.erase_eq_of_notMem includes] at tail
      exact tail.trans (by norm_num)
  · rw [if_neg h5953]
    exact fiber3 hu hmod Q hQ

theorem sharpNLeaf {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ) (primeL : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤
      (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod
    (g := fun u : ℕ => 1 + (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact sharpFiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => primeL q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U
    (fun u : ℕ => (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤
      ∏ u ∈ U, (1 + (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤
      1 - ∑ u ∈ U, (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem sharpMaster {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine sharpNLeaf (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node607_sharp {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 5953 then 46 / 1000000 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        60 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else
      if p = 607 then 608 / 607 * (19424 / 19422) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine sharpMaster hP hN hK hKr hNb (60 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b607]
      exact step_ge (t := 19423) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

end OMA.Forest31

namespace FixedThirtyOne
open Finset

theorem smooth_budget {N : Finset ℕ}
    (hN : N = {5953,65537,251969,19301855478655894221313,32206359010364528536290817,
      15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313})
    (primeN : ∀ z ∈ N, z.Prime) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, (if u=5953 then (46:ℚ)/1000000 else
      if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 60/1000000 := by
  let K : Finset ℕ := {1,5953,65537,251969}
  let V := U \ K
  let w : ℕ → ℚ := fun u => if u=5953 then 46/1000000 else
    if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  change ∑ u ∈ U, w u ≤ _
  have kg : ∀ k ∈ K, k ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∈ N := by
    intro k hk
    have hpos : k ≠ 0 := by
      have : (0:ℕ) ∉ K := by decide
      exact fun e => this (e ▸ hk)
    refine ⟨hpos, ?_⟩
    intro p hp hd
    by_cases one : k=1
    · exact (hp.not_dvd_one (one ▸ hd)).elim
    have mem : k ∈ N := by
      rw [hN]
      simp only [K, mem_insert, mem_singleton] at hk ⊢
      tauto
    exact ((Nat.prime_dvd_prime_iff_eq hp (primeN k mem)).mp hd).symm ▸ mem
  have reci := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7.smooth_recip N primeN (V ∪ K) (by
    intro u hu
    rcases mem_union.mp hu with hv | hk
    · have f := hU u (mem_sdiff.mp hv).1
      exact ⟨f.1,f.2.2⟩
    · exact kg u hk)
  rw [sum_union (show Disjoint V K from sdiff_disjoint), hN] at reci
  have kr : (∑ u ∈ K, (1:ℚ) / (u:ℚ)) = 1+1/5953+1/65537+1/251969 := by norm_num [K, Finset.sum_insert]
  rw [kr] at reci
  have eps : (∑ u ∈ V, (1:ℚ)/(u:ℚ)) ≤ 32/1000000000 := by
    have H : (∏ z ∈ ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,
       15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313}:Finset ℕ),
       ((z:ℚ)/((z:ℚ)-1))) ≤ 1+1/5953+1/65537+1/251969+32/1000000000 := by norm_num [Finset.prod_insert]
    linarith only [reci,H]
  have heavy : ∑ u ∈ V, w u ≤ 2*(32/1000000000) := by
    calc
      _ ≤ ∑ u ∈ V, 2*(1/(u:ℚ)) := by
        apply sum_le_sum
        intro u hu
        have f := hU u (mem_sdiff.mp hu).1
        have mem := f.2.2 _ (Nat.minFac_prime f.2.1) (Nat.minFac_dvd u)
        have low : 5953 ≤ u.minFac := by
          rw [hN] at mem
          simp only [mem_insert, mem_singleton] at mem
          omega
        have le := Nat.minFac_le (Nat.pos_of_ne_zero f.1)
        have ge : (5:ℚ) ≤ (u:ℚ) := by exact_mod_cast (show 5 ≤ u by omega)
        have off : u ≠ 5953 := by
          rintro rfl
          exact (mem_sdiff.mp hu).2 (by decide)
        dsimp [w]
        rw [if_neg off]
        split_ifs
        · rw [show 2*(1/(u:ℚ))=2/u by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        · rw [show 2*(1/(u:ℚ))=2/u by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ u ∈ V, 1/(u:ℚ) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left eps (by norm_num)
  let D : Finset ℕ := {5953,65537,251969}
  have sub : U ⊆ V ∪ D := by
    intro u hu
    by_cases hk : u ∈ K
    · apply mem_union_right
      have off := (hU u hu).2.1
      simp only [K, D, mem_insert, mem_singleton] at hk ⊢
      tauto
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hk⟩)
  have dis : Disjoint V D := Finset.disjoint_left.mpr (by
    intro u hv hd
    apply (mem_sdiff.mp hv).2
    exact mem_insert_of_mem hd)
  have nn : ∀ u ∈ V ∪ D, 0 ≤ w u := by
    intro u hu
    have lo : 5 ≤ u := by
      rcases mem_union.mp hu with hv | hd
      · have f := hU u (mem_sdiff.mp hv).1
        have mem := f.2.2 _ (Nat.minFac_prime f.2.1) (Nat.minFac_dvd u)
        rw [hN] at mem
        simp only [mem_insert, mem_singleton] at mem
        have le := Nat.minFac_le (Nat.pos_of_ne_zero f.1)
        omega
      · simp only [D, mem_insert, mem_singleton] at hd
        omega
    have ge : (5:ℚ) ≤ (u:ℚ) := by exact_mod_cast lo
    dsimp [w]
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have sumle := sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
  rw [sum_union dis] at sumle
  have small : (∑ u ∈ D, w u) ≤ 599/10000000 := by norm_num [D, w, Finset.sum_insert]
  linarith only [sumle,heavy,small]

end FixedThirtyOne

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 _ _ _ h31 low h607 h223 hn3967 hm48 _ _ _
    phase _ _ _ _ _ _ d31
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hd bound
    have small := low q hq hd (by omega)
    omega
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hsmall q hqp hqn hlt with e | e | e | e | e | e
    · exact absurd e hq2
    all_goals (subst e; norm_num)
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  have n3967P : 3967 ∉ P := fun hx => hn3967 ((hmem 3967).mp hx).2.2.1
  have support := OMA.BinaryPhase31.exact_support_of_thirty_one h hS hadm1 hadm2 h5 phase hsmall d31
  exact False.elim (OMA.Forest31.node607_sharp hP hNS hK hKr hKK1 hNb
    (FixedThirtyOne.smooth_budget support (fun z hz => (hNS z hz).1)) E hm20 T3 T5 hs m3 m5 m7 m19 m31 m223 m607 n3967P)
