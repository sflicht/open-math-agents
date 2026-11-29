import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

-- Diagnostic only. The signed reduction body below is copied verbatim.
namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n


end Erdos1052

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs
theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩
theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
theorem fact_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  have := Finsupp.mem_support_iff.mp h
  omega

theorem cop2 {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) : Nat.Coprime c 2 :=
  (Nat.coprime_primes hc Nat.prime_two).mpr hc2

theorem dvd_of_dvd_two_mul {n c : ℕ} (hc : Nat.Coprime c 2) (h : c ∣ 2 * n) : c ∣ n :=
  hc.dvd_of_dvd_mul_left h

-- A divisor of one factor 1 + q^e(q) divides 2n.
theorem dvd_two_mul_of_src {n q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hc : c ∣ 1 + q ^ n.factorization q) : c ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact hc.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)

-- Two different sources of c give c * c dividing 2n.
theorem two_src {n q1 q2 c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq1 : q1 ∈ n.primeFactors)
    (hq2 : q2 ∈ n.primeFactors) (hne : q1 ≠ q2)
    (h1 : c ∣ 1 + q1 ^ n.factorization q1) (h2 : c ∣ 1 + q2 ^ n.factorization q2) :
    c * c ∣ 2 * n := by
  rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hq1,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hq2⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _

theorem le_fact_of_sq {n c : ℕ} (hn : n ≠ 0) (hc : c.Prime) (hc2 : c ≠ 2) (h : c * c ∣ 2 * n) :
    2 ≤ n.factorization c := by
  have hcop : Nat.Coprime (c * c) 2 := Nat.coprime_mul_iff_left.mpr ⟨cop2 hc hc2, cop2 hc hc2⟩
  have h' : c ^ 2 ∣ n := by rw [sq]; exact hcop.dvd_of_dvd_mul_left h
  exact (hc.pow_dvd_iff_le_factorization hn).mp h'
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace OMA.BinaryWitness
open Finset

theorem subset_sums_determine {α M : Type*} [DecidableEq α] [AddCancelCommMonoid M]
    (f g : Finset α → M) (s : Finset α)
    (agree : ∀ t ⊆ s, ∑ u ∈ t.powerset, f u = ∑ u ∈ t.powerset, g u) :
    f s = g s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hmem : s ∈ s.powerset := Finset.mem_powerset.mpr (Subset.rfl)
    have hequal : ∑ u ∈ s.powerset.erase s, f u = ∑ u ∈ s.powerset.erase s, g u := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
      have hus := Finset.mem_powerset.mp hmem
      exact ih u (ssubset_of_subset_of_ne hus hne) (fun t ht => agree t (ht.trans hus))
    have entire := agree s (Subset.rfl)
    rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem, hequal] at entire
    exact add_left_cancel entire

theorem odd_exact_classes {α : Type*} [DecidableEq α]
    (f : Finset α → ZMod 2) (s : Finset α)
    (parity : ∀ t ⊆ s, ∑ u ∈ t.powerset, f u = if t = ∅ then 1 else 0) :
    f s = 1 := by
  apply subset_sums_determine f (fun _ => 1) s
  intro t ht
  rw [parity t ht, Finset.sum_const, nsmul_one, Finset.card_powerset, Nat.cast_pow]
  by_cases h : t = ∅
  · simp [h]
  · have hcard : t.card ≠ 0 := fun e => h (Finset.card_eq_zero.mp e)
    simp [h, show (2 : ZMod 2) = 0 by decide, hcard]

/-- If the number of labels included in every nonempty subset is even,
and the empty subset contains an odd number, then every exact label occurs. -/
theorem every_exact_label {α P : Type*} [DecidableEq α]
    (s : Finset α) (primes : Finset P) (label : P → Finset α)
    (parity : ∀ t ⊆ s,
      ((primes.filter (fun p => label p ⊆ t)).card : ZMod 2) =
        if t = ∅ then 1 else 0) :
    ((primes.filter (fun p => label p = s)).card : ZMod 2) = 1 := by
  classical
  let F : Finset α → ZMod 2 := fun t => ∑ p ∈ primes, if label p = t then 1 else 0
  have sum_one (pred : P → Prop) [DecidablePred pred] :
      (∑ p ∈ primes, (if pred p then 1 else 0 : ZMod 2)) = (primes.filter pred).card := by
    rw [← Finset.sum_filter]
    simp
  have final : F s = 1 := by
    apply odd_exact_classes F s
    intro t ht
    calc
      ∑ u ∈ t.powerset, F u =
          ∑ p ∈ primes, ∑ u ∈ t.powerset, (if label p = u then 1 else 0 : ZMod 2) := by
        unfold F
        rw [Finset.sum_comm]
      _ = ∑ p ∈ primes, (if label p ⊆ t then 1 else 0 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp
      _ = _ := (sum_one (fun p => label p ⊆ t)).trans (parity t ht)
  exact (sum_one (fun p => label p = s)).symm.trans final

theorem choose_exact_label {α P : Type*} [DecidableEq α]
    (s : Finset α) (primes : Finset P) (label : P → Finset α)
    (parity : ∀ t ⊆ s,
      ((primes.filter (fun p => label p ⊆ t)).card : ZMod 2) =
        if t = ∅ then 1 else 0) : ∃ p ∈ primes, label p = s := by
  classical
  have h := every_exact_label s primes label parity
  by_contra! no
  have hempty : primes.filter (fun p => label p = s) = ∅ :=
    Finset.filter_eq_empty_iff.mpr no
  rw [hempty] at h
  simp at h


theorem count_from_residue (a : ℕ) (sq : Squarefree a)
    (shape : ∀ p ∈ a.primeFactors, p%16 = 1) :
    a % 32 = 1 + 16 * ((a.primeFactors.filter (fun p => p%32=17)).card%2) := by
  have product : ∀ (s : Finset ℕ), (∀ p ∈ s, p%16=1) →
      (∏ p ∈ s, p) % 32 = 1 + 16 * ((s.filter (fun p => p%32=17)).card%2) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hp ih =>
      intro hs
      have q := hs p (by simp)
      have k := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      rw [Finset.prod_insert hp, Nat.mul_mod, k]
      by_cases h : p%32=17
      · rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hp])]
        rw [h]
        omega
      · rw [Finset.filter_insert, if_neg h, show p%32=1 by omega]
        omega
  simpa only [Nat.prod_primeFactors_of_squarefree sq] using product a.primeFactors shape

theorem odd_order_iff (p k : ℕ) (odd : Odd k) :
    orderOf (-16 : ZMod p) ∣ k ↔ p ∣ 16^k+1 := by
  rw [orderOf_dvd_iff_pow_eq_one, odd.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

theorem every_squarefree_order {d : ℕ} (sf : Squarefree d) (odd : Odd d)
    (sfN : Squarefree (16^d+1)) (shape : ∀ p ∈ (16^d+1).primeFactors, p%16=1) :
    ∃ p ∈ (16^d+1).primeFactors, p%32=17 ∧ orderOf (-16 : ZMod p) = d := by
  classical
  let N := 16^d+1
  let P := N.primeFactors.filter (fun p => p%32=17)
  let label (p : ℕ) := (orderOf (-16 : ZMod p)).primeFactors
  have hprime {p : ℕ} (hp : p ∈ P) := (Finset.mem_filter.mp hp).1
  have order_dvd {p : ℕ} (hp : p ∈ P) : orderOf (-16 : ZMod p) ∣ d :=
    (odd_order_iff p d odd).mpr (Nat.dvd_of_mem_primeFactors (hprime hp))
  have parity : ∀ T ⊆ d.primeFactors,
      ((P.filter (fun p => label p ⊆ T)).card : ZMod 2) = if T = ∅ then 1 else 0 := by
    intro T hT
    let u := ∏ x ∈ T, x
    have uf : u.primeFactors = T :=
      Nat.primeFactors_prod fun x hx => Nat.prime_of_mem_primeFactors (hT hx)
    have ud : u ∣ d := by
      rw [← Nat.prod_primeFactors_of_squarefree sf]
      exact Finset.prod_dvd_prod_of_subset T _ _ hT
    obtain ⟨v, hv⟩ := ud
    have hodd : Odd (u*v) := hv ▸ odd
    obtain ⟨uodd, vodd⟩ := Nat.odd_mul.mp hodd
    have upos : 0 < u := by obtain ⟨w, hw⟩ := uodd; omega
    have subN : 16^u+1 ∣ N := by
      have h := vodd.nat_add_dvd_pow_add_pow (16^u) 1
      simpa [N, hv, pow_mul] using h
    have sub := Nat.primeFactors_mono subN sfN.ne_zero
    have hsame : P.filter (fun p => label p ⊆ T) =
        (16^u+1).primeFactors.filter (fun p => p%32=17) := by
      ext p
      constructor
      · intro hm
        obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hm
        have osf := sf.squarefree_of_dvd (order_dvd hp)
        have du := (Nat.prod_primeFactors_dvd_iff upos.ne').mpr (uf ▸ ht)
        rw [Nat.prod_primeFactors_of_squarefree osf] at du
        have inn := (odd_order_iff p u uodd).mp du
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (hprime hp), inn, Nat.succ_ne_zero _⟩,
          (Finset.mem_filter.mp hp).2⟩
      · intro hm
        obtain ⟨hp, hres⟩ := Finset.mem_filter.mp hm
        have hpP : p ∈ P := Finset.mem_filter.mpr ⟨sub hp, hres⟩
        have du := (odd_order_iff p u uodd).mpr (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨hpP, uf ▸ Nat.primeFactors_mono du upos.ne'⟩
    have cr := count_from_residue (16^u+1) (sfN.squarefree_of_dvd subN) (fun _ hp => shape _ (sub hp))
    rw [← hsame] at cr
    rw [← ZMod.natCast_mod (P.filter (fun p => label p ⊆ T)).card 2]
    by_cases e : T = ∅
    · have hu : u=1 := by simp [u,e]
      rw [hu] at cr
      have h : (P.filter (fun p => label p ⊆ T)).card%2 = 1 := by omega
      rw [h, if_pos e, Nat.cast_one]
    · have hu : u ≠ 1 := by intro hu; simp [hu] at uf; exact e uf.symm
      have hd : 32 ∣ 16^u :=
        (by decide : 32 ∣ 16^2).trans (pow_dvd_pow 16 (by omega : 2≤u))
      have h : (P.filter (fun p => label p ⊆ T)).card%2 = 0 := by omega
      rw [h, if_neg e, Nat.cast_zero]
  obtain ⟨p, hp, hl⟩ := choose_exact_label d.primeFactors P label parity
  refine ⟨p, hprime hp, (Finset.mem_filter.mp hp).2, ?_⟩
  calc
    orderOf (-16 : ZMod p) = ∏ q ∈ label p, q :=
      (Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd (order_dvd hp))).symm
    _ = d := by rw [hl, Nat.prod_primeFactors_of_squarefree sf]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)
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


private theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0


private theorem binary_shape {d p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ∣ 16^d+1) : p%16=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let w : ZMod p := (2 : ZMod p)^d
  have root : (16 : ZMod p)^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (16^d+1) p).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hw : w^4 = -1 := by
    dsimp [w]
    rw [←pow_mul, Nat.mul_comm, pow_mul, show (2:ZMod p)^4=16 by norm_num]
    exact root
  let z := w-w^3
  have hsq : z^2=2 := by
    dsimp [z]
    calc
      _ = w^2-2*(w^4) + w^2*(w^4) := by ring
      _ = 2 := by rw [hw]; ring
  have h8 : (z^d)^(2^3) = -1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    have : z^(2^3) = 16 := by
      rw [show 2^3=2*4 by decide, pow_mul, hsq]; norm_num
    rw [this,root]
  have hd16 : 16 ∣ p-1 := dyadic_order h2 h8
  have := hp.two_le
  omega

set_option maxHeartbeats 3000000 in
theorem family_squarefree_order_away {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) (off : ¬17 ∣ d)
    (sf : Squarefree d) (dd : d ∣ (padicValNat 2 n)/4) :
    ∃ p ∈ n.primeFactors, p % 32 = 17 ∧ orderOf (-16 : ZMod p) = d ∧ p ∣ 2^(padicValNat 2 n)+1 := by
  let a := padicValNat 2 n
  let u := a/4
  have phase : a%8=4 := ha
  have hu : Odd u := ⟨a/8, by dsimp [u]; omega⟩
  have ea : a=4*u := by dsimp [u]; omega
  obtain ⟨v,hv⟩ := dd
  change u = d*v at hv
  have ho : Odd (d*v) := hv ▸ hu
  obtain ⟨od,ov⟩ := Nat.odd_mul.mp ho
  have dp : 0<d := by obtain ⟨t,ht⟩ := od; omega
  have mult : 16^d+1 ∣ 2^a+1 := by
    have h := ov.nat_add_dvd_pow_add_pow (16^d) 1
    rw [ea, pow_mul, hv, pow_mul]
    simpa using h
  have af : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have apos : 0<a := by omega
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have dvd2 := dvd_two_mul_of_src hn m2 (dvd_refl (1+2^n.factorization 2))
  rw [af,Nat.add_comm 1] at dvd2
  have bin2 : 2 ∣ 2^a := dvd_pow_self _ apos.ne'
  have oddN : ¬2 ∣ 2^a+1 := by omega
  have copN : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr oddN).symm
  have dn := copN.dvd_of_dvd_mul_left dvd2
  have sn : Squarefree (16^d+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp power
    have qdn : q*q ∣ n := (power.trans mult).trans dn
    have qd := (dvd_mul_right q q).trans power
    have q2 : q ≠ 2 := by rintro rfl; exact oddN (qd.trans mult)
    have qr := (rep q).mpr ⟨qp,q2,by simpa only [pow_two] using qdn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at qr
    have ex : 16^d = 2^(4*d) := by rw [pow_mul]; rfl
    rw [ex] at power qd
    rcases qr with rfl | rfl
    · change 289 ∣ 2^(4*d)+1 at power
      have r := period (4*d) 136 289 (by decide)
      change 2^(4*d)%289 = 2^(4*d%136)%289 at r
      have check : ∀ k < 136, 2^k%289=288 → k=68 := by decide
      have : 4*d%136=68 := check _ (Nat.mod_lt _ (by decide)) (by omega)
      omega
    · change 29 ∣ 2^(4*d)+1 at qd
      have r := period (4*d) 28 29 (by decide)
      change 2^(4*d)%29 = 2^(4*d%28)%29 at r
      have check : ∀ k < 28, 2^k%29=28 → k=14 := by decide
      have : 4*d%28=14 := check _ (Nat.mod_lt _ (by decide)) (by omega)
      omega
  have evenD : 2 ∣ 16^d := (show 2 ∣ 16 by decide).trans (dvd_pow_self 16 dp.ne')
  have shape (p : ℕ) (hp : p ∈ (16^d+1).primeFactors) : p%16 = 1 := by
    have pd := Nat.dvd_of_mem_primeFactors hp
    apply binary_shape (Nat.prime_of_mem_primeFactors hp) _ pd
    rintro rfl
    omega
  obtain ⟨p,hp,pr,order⟩ := every_squarefree_order sf od sn shape
  have pd := (Nat.dvd_of_mem_primeFactors hp).trans mult
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,pd.trans dn,hn.2.ne'⟩,pr,order,pd⟩


#print axioms family_squarefree_order_away
private theorem binary_root_count {n a u : ℕ} (apos : u ≠ 0)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (roots : ∀ d, Squarefree d → d ∣ u →
      ∃ p ∈ n.primeFactors, p%32=17 ∧ orderOf (-16 : ZMod p)=d ∧ p ∣ 2^a+1) :
    2^u.primeFactors.card ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)).card ∧
    2^u.primeFactors.card ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)).card + 1 := by
  classical
  let D := u.divisors.filter (fun d => Squarefree d)
  let R := n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)
  let O := n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)
  have count : D.card = 2^u.primeFactors.card := by
    have h := congrArg Multiset.card (Nat.divisors_filter_squarefree (n:=u) apos)
    simpa only [D, Multiset.card_map, Finset.card_val, Finset.card_powerset,
      Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors] using h
  have image_sub : D ⊆ R.image (fun p => orderOf (-16 : ZMod p)) := by
    intro d hd
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨p,hp,pr,po,pd⟩ := roots d hs (Nat.dvd_of_mem_divisors hm)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,pr,pd⟩,po⟩
  have all : 2^u.primeFactors.card ≤ R.card :=
    count ▸ (Finset.card_le_card image_sub).trans Finset.card_image_le
  have small : R ⊆ insert 17 O := by
    intro p hp
    obtain ⟨hm,pr,pd⟩ := Finset.mem_filter.mp hp
    by_cases bad : p^2 ∣ n
    · have h := (rep p).mpr ⟨Nat.prime_of_mem_primeFactors hm,by omega,bad⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact Finset.mem_insert.mpr (Or.inl (by omega))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm,pr,pd,bad⟩)
  exact ⟨all, all.trans ((Finset.card_le_card small).trans (Finset.card_insert_le _ _))⟩

/-- In both branches, all squarefree divisors of the odd binary parameter
whose prime factors exclude 17 give distinct binary primes; at most one is repeated. -/
theorem family_binary_root_count_away {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : padicValNat 2 n % 8 = 4) :
    let a := padicValNat 2 n
    2^(((a / 4).primeFactors.erase 17).card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)).card ∧
    2^(((a / 4).primeFactors.erase 17).card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)).card + 1 := by
  classical
  let a := padicValNat 2 n
  let u := a/4
  let S := u.primeFactors.erase 17
  let v := ∏ p ∈ S, p
  have sub : S ⊆ u.primeFactors := Finset.erase_subset _ _
  have primes (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (sub hp)
  have vf : v.primeFactors = S := Nat.primeFactors_prod primes
  have vp : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
  have dvdU : v ∣ u :=
    (Finset.prod_dvd_prod_of_subset S u.primeFactors (fun p => p) sub).trans u.prod_primeFactors_dvd
  have off : ¬17 ∣ v := by
    intro h
    have hm : 17 ∈ S := vf ▸ (Nat.mem_primeFactors.mpr ⟨by decide,h,vp⟩)
    exact Finset.notMem_erase 17 _ hm
  have result := binary_root_count (a:=a) vp rep (fun d sd dd =>
    family_squarefree_order_away hn rep ha (fun div => off (div.trans dd)) sd (dd.trans dvdU))
  simpa only [vf] using result

#print axioms family_binary_root_count_away

end OMA.BinaryWitness
