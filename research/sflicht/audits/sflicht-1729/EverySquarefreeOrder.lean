import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

#print axioms every_squarefree_order
end OMA.BinaryWitness
