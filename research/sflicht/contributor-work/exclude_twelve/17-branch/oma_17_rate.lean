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

namespace OMA.SevenFree17
open Finset
theorem one_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

-- prod (1 + c * a) is at most 1 + c * (prod (1 + a) - 1) for 0 ≤ c ≤ 1 and nonnegative a.

theorem prod_one_add_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ) (c : ℚ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + c * a i) ≤ 1 + c * (∏ i ∈ s, (1 + a i) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hQ := one_le_prod_one_add s a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h0 : 0 ≤ 1 + c * a b := by nlinarith
    calc (1 + c * a b) * ∏ i ∈ s, (1 + c * a i) ≤ (1 + c * a b) * (1 + c * (∏ i ∈ s, (1 + a i) - 1)) :=
          mul_le_mul_of_nonneg_left ih' h0
      _ ≤ 1 + c * ((1 + a b) * ∏ i ∈ s, (1 + a i) - 1) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc0 hab) (by linarith : (0 : ℚ) ≤ ∏ i ∈ s, (1 + a i) - 1))
            (by linarith : (0 : ℚ) ≤ 1 - c)]

lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have kpos : 0 < k := by linarith
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

def rate (S : Finset ℕ) : ℚ :=
  (4/3*(7866/7862))*((∏ z∈S, (z:ℚ)/((z:ℚ)-1))-1) -
    ∑ z∈S.filter (fun z => z%3=2), ((4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2))

theorem six_envelope {S : Finset ℕ} (hc : S.card=6)
    (floor : ∀z∈S, S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h5441 : 5441∈S) (h65537 : 65537∈S) : rate S < 164/1000000 := by
  have he := euler_bound floor fat
  rw [hc] at he
  norm_num at he
  have sub : ({5441,65537}:Finset ℕ) ⊆ S.filter (fun z => z%3=2) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h5441,h65537]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun z:ℕ =>
    (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2)) sub (by
      intro z hz _
      have h := floor z (mem_filter.mp hz).1
      rw [hc] at h
      have hx : (9:ℚ)≤z := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith)
  norm_num at hs
  norm_num [rate,prod_div_distrib,sum_sub_distrib]
  linarith

theorem bound_with_fixed_B {S : Finset ℕ}
    (hc : S.card ≤ 6) (hT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713,14379237889} : Finset ℕ) ⊆ S)
    (floor : ∀ z ∈ S, S.card+3≤z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097) :
    rate S < 164/1000000 := by
  by_cases six : S.card = 6
  · exact six_envelope six floor fat (hT (by decide)) (hT (by decide))
  · have cardT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713,14379237889}:Finset ℕ).card = 5 := by decide
    have eqS := Finset.eq_of_subset_of_card_le hT (by omega)
    rw [←eqS]
    decide +kernel
#print axioms bound_with_fixed_B
end OMA.SevenFree17
