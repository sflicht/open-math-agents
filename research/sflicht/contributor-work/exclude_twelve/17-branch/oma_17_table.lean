import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.SeventeenComponentFloor
open Finset
theorem partial_product_le {S Q : Finset ℕ} {h : ℕ}
    (hQ : Q ⊆ S) (hh : h ≤ S.card)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z) :
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
  have hc : (h : ℚ) ≤ S.card := by exact_mod_cast hh
  calc
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ))))
        ≤ ∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hQ (fun z hz => ?_) (fun z hz _ => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z hz
        rw [le_div_iff₀ (by linarith)]
        have : (0 : ℚ) ≤ S.card := by positivity
        linarith

def mandatory : Finset ℕ := {5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713,14379237889}
theorem outside_floor {S : Finset ℕ} (known : mandatory ⊆ S)
    (floor : ∀ z ∈ S, S.card+3≤z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    {q : ℕ} (hq : q∈S) (out : q∉mandatory) (prime : q.Prime) : 79537 ≤ q := by
  have hcard : 6 ≤ S.card := by
    have h := card_le_card (insert_subset hq known)
    rw [card_insert_of_notMem out] at h
    exact (show mandatory.card+1=6 by decide).ge.trans h
  have hQ : ({5441,65537,q}:Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨known (by decide),known (by decide),hq⟩
  have hb := (partial_product_le hQ hcard floor).trans fat
  have ne1 : q ≠ 5441 := by intro h; subst q; exact out (by decide)
  have ne2 : q ≠ 65537 := by intro h; subst q; exact out (by decide)
  norm_num [ne1,ne2,Ne.symm ne1,Ne.symm ne2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  have above : 79535 ≤ q := by
    by_contra! small
    have hi : (q:ℚ) ≤ 79534 := by exact_mod_cast (show q≤79534 by omega)
    rw [div_le_iff₀ (show (0:ℚ)<5433*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
    nlinarith
  have not35 : q ≠ 79535 := by intro eq; subst q; exact (by norm_num : ¬Nat.Prime 79535) prime
  have not36 : q ≠ 79536 := by intro eq; subst q; exact (by norm_num : ¬Nat.Prime 79536) prime
  omega
#print axioms outside_floor

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem dvd_odd_mul_16 {p q a : ℕ} (ha : a % 32 = 16) (hqodd : q % 2 = 1) (hqa : q ∣ a)
    (hp : p ∣ 2 ^ (16 * q) + 1) : p ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := by omega
  have hcop : Nat.Coprime 16 q := by
    have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
    simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2q.pow_left 4
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h16 hqa
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra he
    have hm2 : 2 ∣ m := by omega
    obtain ⟨t, rfl⟩ := hm2
    have : 32 ∣ a := ⟨q * t, by rw [hm]; ring⟩
    omega
  rw [hm]
  exact hp.trans (odd_mult hmodd)

theorem no_listed_index {a : ℕ} {S : Finset ℕ} (phase : a % 32 = 16)
    (known : mandatory ⊆ S) (floor : ∀ z ∈ S, S.card+3≤z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (intoKernel : ∀ p : ℕ, p.Prime → p ≠ 5 → p % 3 = 2 → p ∣ 2^a+1 → p ∈ S) :
    ∀ d ∈ ([131, 191, 307, 347, 401, 439, 463, 577, 709, 757, 997, 1009] : List ℕ), ¬ d ∣ a := by
  intro d inList divides
  have off (p : ℕ) (prime : p.Prime) (diff : p ≠ 5) (res : p % 3 = 2)
      (out : p ∉ mandatory) (small : p < 79537) (layer : p ∣ 2 ^ (16*d)+1)
      (odd : d%2=1) : False := by
    have hd := dvd_odd_mul_16 phase odd divides layer
    exact (Nat.not_le_of_gt small) (outside_floor known floor fat (intoKernel p prime diff res hd) out prime)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at inList
  rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact off 67073 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 61121 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 78593 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 44417 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 51329 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 28097 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 29633 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 36929 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 45377 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 48449 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 63809 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact off 64577 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
#print axioms no_listed_index
end OMA.SeventeenComponentFloor
