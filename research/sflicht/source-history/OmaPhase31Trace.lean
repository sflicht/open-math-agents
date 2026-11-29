import OmaPhase31PortableBase
namespace OMA.BinaryPhase31
open Finset
open OMA.BinaryPhase31.Helpers (component force_square lift_residue)
open _private.OmaPhase31PortableBase.0.OMA.BinaryPhase31
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem exact_support_of_thirty_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (wt : ∏ z ∈ S, (((z : ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101 / 2097)
    (h5 : 5∣n) (phase : padicValNat 2 n%32=16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (d31 : 31∣padicValNat 2 n) :
    S = ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313} : Finset ℕ) := by
  have res : n.factorization 2%(2*496)=496 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have two : 2∣n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)
  have inj (p : ℕ) (cop : Nat.Coprime p 2) (seed : p∣2^496+1) : p∣n :=
    component hn Nat.prime_two two cop (by simpa only [add_comm 1] using lift_residue seed res)
  have absent (q:ℕ) (pr : q.Prime) (lt : q<152)
      (out : q∉([2,3,5,7,19,31]:List ℕ)) : ¬ q∣n := by
    intro d
    apply out
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using small q pr d lt
  have force (p q : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (cp : Nat.Coprime p 2)
      (seed : p∣2^496+1) (qp : q.Prime) (cq : Nat.Coprime q 2) (lt : q<152)
      (out : q∉([2,3,5,7,19,31]:List ℕ)) (link : q∣1+p) : p∈S :=
    (rep p).mpr ⟨pp,p2,force_square hn pp (inj p cp seed) cq link (absent q qp lt out)⟩
  run_tac do IO.eprintln "have m1 :="; (← IO.getStderr).flush
  have m1 := force 5953 13 (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m2 := force 251969 37 PrimeCertificates.prime_251969 (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m3 := force 19301855478655894221313 37 PrimeCertificates.prime_19301855478655894221313
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m4 := force 32206359010364528536290817 61 PrimeCertificates.prime_32206359010364528536290817
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  run_tac do IO.eprintln "have m5 :="; (← IO.getStderr).flush
  have m5 := shares_three hn rep (fun z hz => (adm z hz).1) h5
    PrimeCertificates.prime_15624307475317816130204755452289007981717441 (by decide) (by decide)
    (inj 15624307475317816130204755452289007981717441 (by decide) (by decide)) (by decide)
  run_tac do IO.eprintln "have fermat :="; (← IO.getStderr).flush
  have fermat := shares_three hn rep (fun z hz => (adm z hz).1) h5
    (by norm_num : Nat.Prime 65537) (by decide) (by decide)
    (inj 65537 (by decide) (by decide)) (by decide)
  run_tac do IO.eprintln "have count :="; (← IO.getStderr).flush
  have count := card_test (k:=8) (fun z hz => (adm z hz).2) wt m1 fermat (by decide) (by norm_num)
  run_tac do IO.eprintln "have last :"; (← IO.getStderr).flush
  have last : 214272694389796220531917097586652873821573313 ∈ S := by
    by_contra outside
    run_tac do IO.eprintln "have dmem :="; (← IO.getStderr).flush
    have dmem := (required_repeated_prime hn rep phase (absent 17 (by norm_num) (by decide) (by decide)) d31).resolve_left outside
    run_tac do IO.eprintln "have root :="; (← IO.getStderr).flush
    have root := inj 214272694389796220531917097586652873821573313 (by decide) (by decide)
    run_tac do IO.eprintln "have simple :="; (← IO.getStderr).flush
    have simple := simple_of_outside hn rep prime_214272694389796220531917097586652873821573313 (by decide) root outside
    run_tac do IO.eprintln "have child :"; (← IO.getStderr).flush
    have child : 48448618237594097 ∣ n := by
      apply component hn prime_214272694389796220531917097586652873821573313 root (by decide : Nat.Coprime 48448618237594097 2)
      rw [simple,pow_one]
      decide
    run_tac do IO.eprintln "have cmem :="; (← IO.getStderr).flush
    have cmem := (rep 48448618237594097).mpr ⟨prime_48448618237594097, by decide,
      force_square hn prime_48448618237594097 child (by decide : Nat.Coprime 83 2) (by decide)
        (absent 83 (by norm_num) (by decide) (by decide))⟩
    run_tac do IO.eprintln "let eight :"; (← IO.getStderr).flush
    let eight : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,1256731051,48448618237594097}
    have sub : eight ⊆ S := by
      intro z hz
      simp only [eight,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    run_tac do IO.eprintln "have c8 :"; (← IO.getStderr).flush
    have c8 : eight.card=8 := by decide
    run_tac do IO.eprintln "have lower :="; (← IO.getStderr).flush
    have lower := Finset.card_le_card sub
    rw [c8] at lower
    exact (Nat.not_lt_of_ge lower) count
  run_tac do IO.eprintln "let seven :"; (← IO.getStderr).flush
  let seven : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313}
  have sub : seven ⊆ S := by
    intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  run_tac do IO.eprintln "have c7 :"; (← IO.getStderr).flush
  have c7 : seven.card=7 := by decide
  run_tac do IO.eprintln "apply Eq.symm"; (← IO.getStderr).flush
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [c7]
  exact Nat.le_of_lt_succ count

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem no_thirty_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (wt : ∏ z ∈ S, (((z : ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101 / 2097)
    (h5 : 5∣n) (phase : padicValNat 2 n%32=16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (big : 14379237889∈S) : ¬31∣padicValNat 2 n := by
  intro d31
  have eqS := exact_support_of_thirty_one hn rep adm wt h5 phase small d31
  rw [eqS] at big
  exact (by decide : 14379237889 ∉ ({5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441,214272694389796220531917097586652873821573313} : Finset ℕ)) big

set_option exponentiation.threshold 500 in
set_option maxRecDepth 10000 in
theorem primeFactors_binary_496 :
    ((2:ℕ)^496+1).primeFactors = ({5953, 65537, 251969, 19301855478655894221313, 32206359010364528536290817, 15624307475317816130204755452289007981717441, 214272694389796220531917097586652873821573313} : Finset ℕ) := by
  have factorization : (2:ℕ)^496+1=5953*65537*251969*19301855478655894221313*32206359010364528536290817*15624307475317816130204755452289007981717441*214272694389796220531917097586652873821573313 := by decide +kernel
  rw [factorization]
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 5953), Nat.Prime.primeFactors (by norm_num : Nat.Prime 65537), Nat.Prime.primeFactors PrimeCertificates.prime_251969, Nat.Prime.primeFactors PrimeCertificates.prime_19301855478655894221313, Nat.Prime.primeFactors PrimeCertificates.prime_32206359010364528536290817, Nat.Prime.primeFactors PrimeCertificates.prime_15624307475317816130204755452289007981717441, Nat.Prime.primeFactors prime_214272694389796220531917097586652873821573313]
  decide

end OMA.BinaryPhase31

#print axioms OMA.BinaryPhase31.exact_support_of_thirty_one
#print axioms OMA.BinaryPhase31.no_thirty_one

#print axioms OMA.BinaryPhase31.primeFactors_binary_496
