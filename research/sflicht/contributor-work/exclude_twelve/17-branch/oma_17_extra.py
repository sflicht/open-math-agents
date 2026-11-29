from pathlib import Path
R=Path('/workspace/open-math-agents');K=Path('/tmp/oma_17_rate.lean').read_text(); S=K.split('namespace OMA')[0]+'namespace OMA.SeventeenComponentFloor\nopen Finset\n'
P=(R/'proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.lean').read_text()
def part(s,a,b):return s[s.index(a):s.index(b,s.index(a)+len(a))].strip()+'\n\n'
S+=part(P,'theorem partial_product_le ','theorem pair_card_le_three ')
T='{5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713,14379237889}'
S+=f'''def mandatory : Finset ℕ := {T}
theorem outside_floor {{S : Finset ℕ}} (known : mandatory ⊆ S)
    (floor : ∀ z ∈ S, S.card+3≤z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    {{q : ℕ}} (hq : q∈S) (out : q∉mandatory) (prime : q.Prime) : 79537 ≤ q := by
  have hcard : 6 ≤ S.card := by
    have h := card_le_card (insert_subset hq known)
    rw [card_insert_of_notMem out] at h
    exact (show mandatory.card+1=6 by decide).ge.trans h
  have hQ : ({{5441,65537,q}}:Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨known (by decide),known (by decide),hq⟩
  have hb := (partial_product_le hQ hcard floor).trans fat
  have ne1 : q ≠ 5441 := by intro h; subst q; exact out (by decide)
  have ne2 : q ≠ 65537 := by intro h; subst q; exact out (by decide)
  norm_num [ne1,ne2,Ne.symm ne1,Ne.symm ne2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  have above : 79535 ≤ q := by
    by_contra! small
    have hi : (q:ℚ) ≤ 79534 := by exact_mod_cast (show q≤79534 by omega)
    rw [div_le_iff₀ (show (0:ℚ)<5433*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
    nlinarith
  have not35 : q ≠ 79535 := by intro eq; subst q; exact (by norm_num : ¬Nat.Prime 79535) prime
  have not36 : q ≠ 79536 := by intro eq; subst q; exact (by norm_num : ¬Nat.Prime 79536) prime
  omega
#print axioms outside_floor
end OMA.SeventeenComponentFloor
'''
Path('/tmp/oma_17_extra.lean').write_text(S)
