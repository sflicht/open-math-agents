import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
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
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
namespace FixedThirtyOne
open Finset

theorem smooth_budget {N : Finset ℕ}
    (hN : N = {5953,65537,251969,19301855478655894221313,32206359010364528536290817,
      15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313})
    (primeN : ∀ z ∈ N, z.Prime) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, (if u=5953 then (46:ℚ)/1000000 else
      if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 60/1000000 := by
  let K : Finset ℕ := {1,5953,65537,251969}
  let V := U \ K
  let w : ℕ → ℚ := fun u => if u=5953 then 46/1000000 else
    if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  change ∑ u ∈ U, w u ≤ _
  have kg : ∀ k ∈ K, k ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∈ N := by
    intro k hk
    have hpos : k ≠ 0 := by
      have : (0:ℕ) ∉ K := by decide
      exact fun e => this (e ▸ hk)
    refine ⟨hpos, ?_⟩
    intro p hp hd
    by_cases one : k=1
    · exact (hp.not_dvd_one (one ▸ hd)).elim
    have mem : k ∈ N := by
      rw [hN]
      simp only [K, mem_insert, mem_singleton] at hk ⊢
      tauto
    exact ((Nat.prime_dvd_prime_iff_eq hp (primeN k mem)).mp hd).symm ▸ mem
  have reci := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.smooth_recip N primeN (V ∪ K) (by
    intro u hu
    rcases mem_union.mp hu with hv | hk
    · have f := hU u (mem_sdiff.mp hv).1
      exact ⟨f.1,f.2.2⟩
    · exact kg u hk)
  rw [sum_union (show Disjoint V K from sdiff_disjoint), hN] at reci
  have kr : (∑ u ∈ K, (1:ℚ) / (u:ℚ)) = 1+1/5953+1/65537+1/251969 := by norm_num [K, Finset.sum_insert]
  rw [kr] at reci
  have eps : (∑ u ∈ V, (1:ℚ)/(u:ℚ)) ≤ 32/1000000000 := by
    have H : (∏ z ∈ ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,
       15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313}:Finset ℕ),
       ((z:ℚ)/((z:ℚ)-1))) ≤ 1+1/5953+1/65537+1/251969+32/1000000000 := by norm_num [Finset.prod_insert]
    linarith only [reci,H]
  have heavy : ∑ u ∈ V, w u ≤ 2*(32/1000000000) := by
    calc
      _ ≤ ∑ u ∈ V, 2*(1/(u:ℚ)) := by
        apply sum_le_sum
        intro u hu
        have f := hU u (mem_sdiff.mp hu).1
        have mem := f.2.2 _ (Nat.minFac_prime f.2.1) (Nat.minFac_dvd u)
        have low : 5953 ≤ u.minFac := by
          rw [hN] at mem
          simp only [mem_insert, mem_singleton] at mem
          omega
        have le := Nat.minFac_le (Nat.pos_of_ne_zero f.1)
        have ge : (5:ℚ) ≤ (u:ℚ) := by exact_mod_cast (show 5 ≤ u by omega)
        have off : u ≠ 5953 := by
          rintro rfl
          exact (mem_sdiff.mp hu).2 (by decide)
        dsimp [w]
        rw [if_neg off]
        split_ifs
        · rw [show 2*(1/(u:ℚ))=2/u by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        · rw [show 2*(1/(u:ℚ))=2/u by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ u ∈ V, 1/(u:ℚ) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left eps (by norm_num)
  let D : Finset ℕ := {5953,65537,251969}
  have sub : U ⊆ V ∪ D := by
    intro u hu
    by_cases hk : u ∈ K
    · apply mem_union_right
      have off := (hU u hu).2.1
      simp only [K, D, mem_insert, mem_singleton] at hk ⊢
      tauto
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hk⟩)
  have dis : Disjoint V D := Finset.disjoint_left.mpr (by
    intro u hv hd
    apply (mem_sdiff.mp hv).2
    exact mem_insert_of_mem hd)
  have nn : ∀ u ∈ V ∪ D, 0 ≤ w u := by
    intro u hu
    have lo : 5 ≤ u := by
      rcases mem_union.mp hu with hv | hd
      · have f := hU u (mem_sdiff.mp hv).1
        have mem := f.2.2 _ (Nat.minFac_prime f.2.1) (Nat.minFac_dvd u)
        rw [hN] at mem
        simp only [mem_insert, mem_singleton] at mem
        have le := Nat.minFac_le (Nat.pos_of_ne_zero f.1)
        omega
      · simp only [D, mem_insert, mem_singleton] at hd
        omega
    have ge : (5:ℚ) ≤ (u:ℚ) := by exact_mod_cast lo
    dsimp [w]
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have sumle := sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
  rw [sum_union dis] at sumle
  have small : (∑ u ∈ D, w u) ≤ 599/10000000 := by norm_num [D, w, Finset.sum_insert]
  linarith only [sumle,heavy,small]

end FixedThirtyOne

#print axioms FixedThirtyOne.smooth_budget
