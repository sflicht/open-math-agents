import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Ring

namespace OMA.BinaryWitness

-- Sixteen-divisibility lemma as in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R2.lean.
theorem sixteen_dvd_of_dvd_pow {M q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ 16^M+1) :
    16 ∣ q-1 := by
  have inst : Fact q.Prime := ⟨qp⟩
  have ds : q ∣ (2^M)^(2^2)+1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact qd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 ds
  have qpos := qp.two_le
  have q8 : q%8=1 := by omega
  obtain ⟨w,ew⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl q8)
  have eq : (w^M)^(2^3) = (16 : ZMod q)^M := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply congrArg (·^M)
    calc
      w^(2^3) = (w*w)^4 := by ring
      _ = 16 := by rw [← ew]; norm_num
  have t : q ∣ (w.val^M)^(2^3)+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_pow,ZMod.natCast_zmod_val,eq]
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr qd
  obtain ⟨z,hz⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 t
  exact ⟨z,by omega⟩


theorem all_binary_primes_one_mod_sixteen {a : ℕ} (ha : a%8=4) (q : ℕ)
    (hq : q.Prime) (hd : q ∣ 2^a+1) : q%16=1 := by
  have even : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  have q2 : q ≠ 2 := by rintro rfl; omega
  let M := a / 4
  have hm : a=4*M := by dsimp [M]; omega
  have form : 2^a = 16^M := by rw [hm, pow_mul]; rfl
  rw [form] at hd
  have sixteen := sixteen_dvd_of_dvd_pow hq q2 hd
  have := hq.two_le
  omega

end OMA.BinaryWitness
#print axioms OMA.BinaryWitness.all_binary_primes_one_mod_sixteen
