from pathlib import Path
r=Path('/workspace/open-math-agents/reductions')
f=Path('/tmp/oma_r2_full_kernel.lean').read_text().split('\nnamespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1\n')[0]
n=Path('/tmp/oma_all_squarefree_orders.lean').read_text().split('#print axioms')[0]
s=(r/'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.lean').read_text().split('theorem dyadic_order')[1].split('theorem extra_two')[0]
selector=Path('/tmp/oma_binary_selector.lean').read_text().split('private theorem period')[1].split('theorem binary_witness')[0]
out='import Mathlib.FieldTheory.Finite.Basic\n'+n.split('namespace OMA.BinaryWitness')[0]+f+'\nnamespace OMA.BinaryWitness'+n.split('namespace OMA.BinaryWitness')[1]+'\nopen OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)\nprivate theorem period'+selector+'\nprivate theorem dyadic_order'+s+'\n'+Path('/tmp/oma_family_part.lean').read_text()
Path('/tmp/oma_family_squarefree_orders.lean').write_text(out)
