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

#print axioms odd_exact_classes
end OMA.BinaryWitness
