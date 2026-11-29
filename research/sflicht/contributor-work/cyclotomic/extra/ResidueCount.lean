import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.BinaryWitness
open Finset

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
      · rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simpa [hp])]
        rw [h]
        omega
      · rw [Finset.filter_insert, if_neg h, show p%32=1 by omega]
        omega
  simpa only [Nat.prod_primeFactors_of_squarefree sq] using product a.primeFactors shape

#print axioms count_from_residue
end OMA.BinaryWitness
