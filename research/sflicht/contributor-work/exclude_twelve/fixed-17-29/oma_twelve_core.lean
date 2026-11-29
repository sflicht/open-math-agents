import Init

theorem phase_residue {e : Nat} (hlo : 4096 ∣ e) (hhi : ¬8192 ∣ e) : e % (2*4096) = 4096 := by omega

set_option maxRecDepth 20000 in
theorem seed_divisor : 13055969845249 ∣ 1 + 29^4096 := by decide

theorem successor_divisor : 25 ∣ 1 + 13055969845249 := by decide
