from pathlib import Path
r=Path('/workspace/open-math-agents/reductions')
p=Path('/workspace/open-math-agents/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.lean').read_text()
def part(s,a,b):return s[s.index(a):s.index(b,s.index(a)+len(a))].strip()+'\n\n'
s=Path('/tmp/oma_r2_full_kernel.lean').read_text().split('-- Diagnostic')[0]+'import Mathlib.Algebra.Order.Field.Basic\nimport Mathlib.Algebra.Order.BigOperators.Group.Finset\n\nnamespace OMA.SevenFree17\nopen Finset\n'
base='Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1'
s+=part((r/(base+'.lean')).read_text(),'theorem one_le_prod_one_add ','theorem prod_one_add_mul_le ')
s+=part((r/(base+'.lean')).read_text(),'theorem prod_one_add_mul_le ','\n\n')
s+=part((r/(base+'.H3.R3.H1.R1.lean')).read_text(),'lemma euler_bound ','\n\n')
s=s.replace('  have ref :=','  have kpos : 0 < k := by linarith\n  have ref :=')
s+=part(p,'def rate (S : Finset ℕ)','def weight')
s+=part(p,'theorem six_envelope {S','theorem outside_floor').replace('KernelRestriction.euler_bound','euler_bound')
T='{5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713,14379237889}'
s+=f'''theorem bound_with_fixed_B {{S : Finset ℕ}}
    (hc : S.card ≤ 6) (hT : ({T} : Finset ℕ) ⊆ S)
    (floor : ∀ z ∈ S, S.card+3≤z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097) :
    rate S < 164/1000000 := by
  by_cases six : S.card = 6
  · exact six_envelope six floor fat (hT (by decide)) (hT (by decide))
  · have cardT : ({T}:Finset ℕ).card = 5 := by decide
    have eqS := Finset.eq_of_subset_of_card_le hT (by omega)
    rw [←eqS]
    decide +kernel
#print axioms bound_with_fixed_B
end OMA.SevenFree17
'''
Path('/tmp/oma_17_rate.lean').write_text(s)
