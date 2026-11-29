import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace DirectLucas

private theorem divisor {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hd : q ∣ (fs.map (fun t => t.1 ^ t.2)).prod) :
    ∃ t ∈ fs, q ∣ t.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp (show q ∣ t.1^t.2 * (ts.map (fun t => t.1^t.2)).prod by simpa using hd) with ht | hr
    · exact ⟨t,List.mem_cons_self,hq.dvd_of_dvd_pow ht⟩
    · obtain ⟨z,hz,d⟩ := ih hr
      exact ⟨z,List.mem_cons_of_mem _ hz,d⟩

theorem cert {p : ℕ} (a : ZMod p) (fs : List (ℕ × ℕ))
    (prod : p-1=(fs.map (fun t => t.1^t.2)).prod)
    (one : a^(p-1)=1)
    (parts : ∀ t ∈ fs, t.1.Prime ∧ a^((p-1)/t.1)≠1) : p.Prime := by
  apply lucas_primality p a one
  intro q hq hd
  obtain ⟨t,ht,d⟩ := divisor hq fs (prod ▸ hd)
  have pair := parts t ht
  exact (Nat.prime_dvd_prime_iff_eq hq pair.1).mp d ▸ pair.2

end DirectLucas

/- Every modular power in the Lucas test is computed by repeated squaring. -/
namespace DirectLucas

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1,e =>
    let b := residue p a k (e/2)
    (b*b*(if e%2=0 then 1 else a))%p

theorem residue_spec {p a : ℕ} (k e : ℕ) (bound : e<2^k) :
    (residue p a k e : ZMod p)=(a:ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have h : e=0 := by simpa using bound
    simp [residue,h]
  | succ k ih =>
    have b : e/2<2^k := by rw [pow_succ] at bound; omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, ih _ b]
    split_ifs with he
    · have eq : e/2+e/2=e := by omega
      simp [← pow_add,eq]
    · have eq : e/2+e/2+1=e := by omega
      simp [← pow_add, ← pow_succ,eq]

theorem certify {p : ℕ} (a bits : ℕ) (fs : List (ℕ × ℕ))
    (bound : p-1 < 2^bits) (prod : p-1=(fs.map (fun t => t.1^t.2)).prod)
    (one : (residue p a bits (p-1) : ZMod p)=1)
    (powers : fs.all (fun t => decide ((residue p a bits ((p-1)/t.1) : ZMod p)≠1))=true)
    (pr : ∀t∈fs,t.1.Prime) : p.Prime := by
  apply cert (a:ZMod p) fs prod (by rwa [residue_spec bits _ bound] at one)
  intro t ht
  have h := of_decide_eq_true (List.all_eq_true.mp powers t ht)
  rw [residue_spec bits _ ((Nat.div_le_self ..).trans_lt bound)] at h
  exact ⟨pr t ht,h⟩

end DirectLucas

/- A compact Lucas certificate records its witness and the factors of p-1. -/
namespace DirectLucas

def primeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | t :: ts => t.1.Prime ∧ primeFactors ts

private theorem prime_of_parts {fs : List (ℕ × ℕ)} (h : primeFactors fs) :
    ∀ t ∈ fs, t.1.Prime := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | rest
    · exact h.1
    · exact ih h.2 t rest

theorem checked {p : ℕ} (a bits : ℕ) (fs : List (ℕ × ℕ))
    (test : p-1 < 2^bits ∧ p-1=(fs.map (fun t => t.1^t.2)).prod ∧
      (residue p a bits (p-1) : ZMod p)=1 ∧
      fs.all (fun t => decide ((residue p a bits ((p-1)/t.1) : ZMod p)≠1))=true)
    (pr : primeFactors fs) : p.Prime :=
  certify a bits fs test.1 test.2.1 test.2.2.1 test.2.2.2 (prime_of_parts pr)

end DirectLucas

namespace DirectLucas

theorem prime_87697 : Nat.Prime 87697 :=
  checked 17 17 [(2,4), (3,3), (7,1), (29,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_251969 : Nat.Prime 251969 :=
  checked 3 18 [(2,6), (31,1), (127,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_375083 : Nat.Prime 375083 :=
  checked 2 19 [(2,1), (167,1), (1123,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1280183 : Nat.Prime 1280183 :=
  checked 5 21 [(2,1), (19,1), (59,1), (571,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3477431 : Nat.Prime 3477431 :=
  checked 11 22 [(2,1), (5,1), (11,1), (101,1), (313,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_25782919 : Nat.Prime 25782919 :=
  checked 3 25 [(2,1), (3,1), (7,2), (87697,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_87697, trivial⟩

theorem prime_80396681 : Nat.Prime 80396681 :=
  checked 3 27 [(2,3), (5,1), (7,1), (13,2), (1699,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_113741347 : Nat.Prime 113741347 :=
  checked 2 27 [(2,1), (3,1), (3137,1), (6043,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_567125497 : Nat.Prime 567125497 :=
  checked 5 30 [(2,3), (3,3), (7,1), (375083,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_375083, trivial⟩

theorem prime_5056722851 : Nat.Prime 5056722851 :=
  checked 2 33 [(2,1), (5,2), (79,1), (1280183,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1280183, trivial⟩

theorem prime_5459584657 : Nat.Prime 5459584657 :=
  checked 5 33 [(2,4), (3,1), (113741347,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_113741347, trivial⟩

theorem prime_24063822521 : Nat.Prime 24063822521 :=
  checked 3 35 [(2,3), (5,1), (173,1), (3477431,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_3477431, trivial⟩

theorem prime_5197785664537 : Nat.Prime 5197785664537 :=
  checked 13 43 [(2,3), (3,3), (24063822521,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_24063822521, trivial⟩

theorem prime_35967743720317 : Nat.Prime 35967743720317 :=
  checked 2 46 [(2,2), (3,3), (61,1), (5459584657,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_5459584657, trivial⟩

theorem prime_2016740837840357 : Nat.Prime 2016740837840357 :=
  checked 2 51 [(2,2), (97,1), (5197785664537,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_5197785664537, trivial⟩

theorem prime_1941652873379861968057 : Nat.Prime 1941652873379861968057 :=
  checked 10 71 [(2,3), (3,1), (199,1), (80396681,1), (5056722851,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_80396681, prime_5056722851, trivial⟩

theorem prime_19301855478655894221313 : Nat.Prime 19301855478655894221313 :=
  checked 5 75 [(2,9), (3,2), (31,1), (67,1), (2016740837840357,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2016740837840357, trivial⟩

theorem prime_32206359010364528536290817 : Nat.Prime 32206359010364528536290817 :=
  checked 5 85 [(2,9), (3,2), (17,1), (31,1), (907,1), (25782919,1), (567125497,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_25782919, prime_567125497, trivial⟩

theorem prime_15624307475317816130204755452289007981717441 : Nat.Prime 15624307475317816130204755452289007981717441 :=
  checked 3 144 [(2,6), (5,1), (19,1), (31,1), (1187,1), (35967743720317,1), (1941652873379861968057,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_35967743720317, prime_1941652873379861968057, trivial⟩

end DirectLucas
