import Init

namespace DyadicCertificate

def powmod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1%m
  | f+1, b, e =>
    let a := powmod m f (b*b%m) (e/2)
    if e%2 = 0 then a else ((b%m)*a)%m

theorem powmod_ok (m f b e : Nat) (h : e < 2^f) : b^e%m = powmod m f b e := by
  induction f generalizing b e with
  | zero =>
    have : e = 0 := by simpa using h
    rw [this, Nat.pow_zero]
    rfl
  | succ f ih =>
    simp only [Nat.pow_succ] at h
    have hi := ih (b*b%m) (e/2) (by omega)
    have hcore : b^(e/2+e/2)%m = powmod m f (b*b%m) (e/2) := by
      calc
        _ = (b^2)^(e/2)%m := by rw [← Nat.pow_mul]; rw [Nat.two_mul]
        _ = (b*b%m)^(e/2)%m := by rw [Nat.pow_two, Nat.pow_mod (b*b)]
        _ = _ := hi
    by_cases par : e%2 = 0
    · simp only [powmod, if_pos par]
      exact (congrArg (fun k => b^k%m) (show e = e/2+e/2 by omega)).trans hcore
    · simp only [powmod, if_neg par]
      calc
        _ = b^((e/2+e/2)+1)%m := congrArg (fun k => b^k%m) (by omega)
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_mod, hcore]

end DyadicCertificate

theorem qr_1 : 5^227947254219534336%227947254219534337 = 1 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 227947254219534336 (by decide)]
  decide

theorem qr_2 : 5^113973627109767168%227947254219534337 = 227947254219534336 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 113973627109767168 (by decide)]
  decide

theorem qr_3 : 5^75982418073178112%227947254219534337 = 227878293239727042 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 75982418073178112 (by decide)]
  decide

theorem qr_29 : 5^7860250145501184%227947254219534337 = 116254055958704207 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 7860250145501184 (by decide)]
  decide

theorem qr_149 : 5^1529847343755264%227947254219534337 = 65279019339969074 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 1529847343755264 (by decide)]
  decide

theorem qr_60397 : 5^3774148620288%227947254219534337 = 142232620291015480 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 3774148620288 (by decide)]
  decide

theorem qr_71081 : 5^3206866169856%227947254219534337 = 55501115047669847 := by
  rw [DyadicCertificate.powmod_ok 227947254219534337 60 5 3206866169856 (by decide)]
  decide

#print axioms qr_1
#print axioms qr_71081
