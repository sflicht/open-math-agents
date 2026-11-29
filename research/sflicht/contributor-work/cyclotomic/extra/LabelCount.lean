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
        simpa using Finset.sum_ite_eq (s := t.powerset) (label p) (fun _ => (1 : ZMod 2))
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

#print axioms choose_exact_label
end OMA.BinaryWitness
