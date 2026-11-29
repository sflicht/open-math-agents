open Polynomial

theorem squarefree_layer_value (C : ℕ → Polynomial (ZMod 32))
    (two : C 2 = X+1)
    (zeroCoeff : ∀ n, 1 < n → (C n).coeff 0 = 1)
    (expandFresh : ∀ {p n : ℕ}, p.Prime → ¬p ∣ n →
      expand (ZMod 32) p (C n) = C (n*p) * C n)
    {d : ℕ} (ho : Odd d) (hs : ∀ q : ℕ, q.Prime → ¬q*q ∣ d) :
    eval 16 (C (2*d)) = 17 := by
  refine layer_recurrence_mod32 (fun n x => eval x (C n)) ?_ ?_ ?_ d ho hs
  · simpa only [two, eval_add, eval_X, eval_one] using (show (16 : ZMod 32)+1 = 17 by decide)
  · intro n hn
    rw [← coeff_zero_eq_eval_zero, zeroCoeff n hn]
  · intro p n hp hpn
    rw [← expand_eval, expandFresh hp hpn, eval_mul]

theorem value_at_binary (C : ℕ → Polynomial (ZMod 32))
    (expandRepeat : ∀ {p n : ℕ}, p.Prime → p ∣ n → expand (ZMod 32) p (C n) = C (n*p))
    (d : ℕ) : eval (2 : ZMod 32) (C (8*d)) = eval 16 (C (2*d)) := by
  have step (u : ℕ) (hu : 2 ∣ u) (x : ZMod 32) : eval x (C (u*2)) = eval (x^2) (C u) := by
    rw [← expandRepeat Nat.prime_two hu, expand_eval]
  rw [show 8*d = ((2*d)*2)*2 by omega, step _ (dvd_mul_left 2 _) 2,
      step _ (dvd_mul_right 2 _) ((2 : ZMod 32)^2),
      show ((2 : ZMod 32)^2)^2 = 16 by decide]

theorem repeated_layer_value (C : ℕ → Polynomial (ZMod 32))
    (zeroCoeff : ∀ n, 1 < n → (C n).coeff 0 = 1)
    (expandRepeat : ∀ {p n : ℕ}, p.Prime → p ∣ n → expand (ZMod 32) p (C n) = C (n*p))
    {d : ℕ} (ho : Odd d) {p : ℕ} (hp : p.Prime) (hsq : p*p ∣ d) :
    eval 16 (C (2*d)) = 1 := by
  obtain ⟨k, hk⟩ := hsq
  have hzero : (16 : ZMod 32)^p = 0 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hp.two_le
    rw [hv, pow_add, show (16 : ZMod 32)^2 = 0 by decide, zero_mul]
  have hkp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    simp [hk] at ho
  have hm : 1 < 2 * (p*k) := by
    have pp := Nat.mul_pos hp.pos hkp
    omega
  rw [show 2*d = (2*(p*k))*p by rw [hk]; ac_rfl,
      ← expandRepeat hp ((dvd_mul_right p k).trans (dvd_mul_left _ 2)),
      expand_eval, hzero, ← coeff_zero_eq_eval_zero, zeroCoeff _ hm]
