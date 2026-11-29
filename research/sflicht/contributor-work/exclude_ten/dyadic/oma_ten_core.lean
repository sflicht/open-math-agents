import Init

theorem phase_residue {e : Nat} (hlo : 1024 ∣ e) (hhi : ¬2048 ∣ e) : e % (2*1024) = 1024 := by omega

set_option maxRecDepth 10000 in
theorem seed_divisor : 227947254219534337 ∣ 1 + 29^1024 := by decide

theorem successor_divisor : 389 ∣ 1 + 227947254219534337 := by decide
