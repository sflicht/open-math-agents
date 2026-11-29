import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.ByContra

namespace OMA.BinaryWitness

private theorem residue_of_prod (xs : List ℕ) (h : ∀ p ∈ xs, p % 32 = 1) :
    xs.prod % 32 = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem period (e k m : ℕ) (h : 2^k ≡ 1 [MOD m]) :
    2^e ≡ 2^(e%k) [MOD m] := by
  calc
    _ = 2^(e%k)*(2^k)^(e/k) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(e%k)*1^(e/k) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

theorem binary_not_square_divisible {n a : ℕ} (ha : a % 8 = 4) (h17 : ¬17 ∣ a)
    (rep : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 17 ∨ p = 29)
    (src : 2^a+1 ∣ 2*n) (p : ℕ) (hp : p.Prime) : ¬ p^2 ∣ 2^a+1 := by
  intro square
  have dp : p ∣ 2^a+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans square
  have hd2 : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have p2 : p ≠ 2 := by rintro rfl; omega
  have cp := (Nat.coprime_primes hp Nat.prime_two).mpr p2
  have hn : p^2 ∣ n := (cp.pow_left 2).dvd_of_dvd_mul_left (square.trans src)
  rcases rep p hp p2 hn with rfl | rfl
  · have tab : ∀ k < 136, 2^k % 289 = 288 → k = 68 := by decide
    have r := period a 136 289 (by decide)
    change 2^a%289 = 2^(a%136)%289 at r
    change 289 ∣ 2^a+1 at square
    have h := tab (a%136) (Nat.mod_lt _ (by decide)) (by omega)
    omega
  · have tab : ∀ k < 28, 2^k % 29 = 28 → k = 14 := by decide
    have r := period a 28 29 (by decide)
    change 2^a%29 = 2^(a%28)%29 at r
    have h := tab (a%28) (Nat.mod_lt _ (by decide)) (by omega)
    omega

theorem binary_witness {a : ℕ} (ha : 4 < a) (h8 : a % 8 = 4) (h17 : ¬17 ∣ a)
    (sixteen : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p % 16 = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^a+1 ∧ p ≠ 17 ∧ p % 32 = 17 := by
  have r17 := period a 8 17 (by decide)
  change 2^a%17 = 2^(a%8)%17 at r17
  rw [h8] at r17
  have seed : 17 ∣ 2^a+1 := by omega
  have r289 := period a 136 289 (by decide)
  change 2^a%289 = 2^(a%136)%289 at r289
  have finiteCheck : ∀ k < 136, 2^k % 289 = 288 → k = 68 := by decide
  have once : ¬289 ∣ 2^a+1 := by
    intro h
    have : a%136 = 68 := finiteCheck _ (Nat.mod_lt _ (by decide)) (by omega)
    omega
  obtain ⟨m, hm⟩ := seed
  have h32 : 32 ∣ 2^a := (show (2 : ℕ)^5 ∣ 2^a from pow_dvd_pow _ ha)
  have m32 : m%32 = 17 := by omega
  by_contra! nope
  have prod := residue_of_prod m.primeFactorsList (by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactorsList hq
    have dq := Nat.dvd_of_mem_primeFactorsList hq
    have full : q ∣ 2^a+1 := hm ▸ dvd_mul_of_dvd_right dq 17
    have off : q ≠ 17 := by rintro rfl; omega
    have residue := sixteen q prime full
    have nq := nope q prime full off
    omega)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at prod
  omega

#print axioms binary_witness
end OMA.BinaryWitness
