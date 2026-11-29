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


namespace OMA.BinaryWitness
private theorem binary_root_count {n a : ℕ} (apos : a / 4 ≠ 0)
    (rep : ∀ q, q ∈ ({17,29}:Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (roots : ∀ d, Squarefree d → d ∣ a/4 →
      ∃ p ∈ n.primeFactors, p%32=17 ∧ orderOf (-16 : ZMod p)=d ∧ p ∣ 2^a+1) :
    2^((a / 4).primeFactors.card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)).card ∧
    2^((a / 4).primeFactors.card) ≤
      (n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)).card + 1 := by
  classical
  let u := a/4
  let D := u.divisors.filter (fun d => Squarefree d)
  let R := n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1)
  let O := n.primeFactors.filter (fun p => p%32=17 ∧ p ∣ 2^a+1 ∧ ¬p^2∣n)
  have count : D.card = 2^u.primeFactors.card := by
    have h := congrArg Multiset.card (Nat.divisors_filter_squarefree (n:=u) apos)
    simpa only [D, Multiset.card_map, Finset.card_val, Finset.card_powerset,
      ← Nat.factors_eq, Multiset.toFinset_coe, Nat.toFinset_factors] using h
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

#print axioms binary_root_count
end OMA.BinaryWitness
