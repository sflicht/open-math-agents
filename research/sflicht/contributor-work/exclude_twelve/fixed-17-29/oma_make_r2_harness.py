from pathlib import Path
import re,sys
repo=Path('/workspace/open-math-agents')
reds=repo/'reductions'
fc=repo/'.oma/formal-conjectures'
pid='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2'
imports=['Mathlib.Data.Nat.Factorization.Basic','Mathlib.GroupTheory.OrderOfElement','Mathlib.NumberTheory.LucasPrimality','Mathlib.NumberTheory.Padics.PadicVal.Defs','Mathlib.Order.Interval.Finset.Nat','Mathlib.Tactic.NormNum.Prime','Mathlib.Tactic.ReduceModChar']
s=(reds/f'{pid}.R2.lean').read_text()
core=(fc/'FormalConjectures/ErdosProblems/1052.lean').read_text()
harness=[*(f'import {x}' for x in imports),'','-- Diagnostic only. The signed reduction body below is copied verbatim.',core[core.index('namespace Erdos1052'):core.index('/--\nAre there only finitely')],'end Erdos1052','']
def namespace(pid): return 'OMA.R_'+re.sub('[^A-Za-z0-9]','_',pid)
for src,names in [('Erdos1052.erdos_1052.R1.H2.R1.H1.R1',['one_add_pow_dvd_of_odd_mul','zmod_ne_one','exists_prime_mod3']),('Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1',['fact_pos','cop2','dvd_of_dvd_two_mul','dvd_two_mul_of_src','le_fact_of_sq','two_src'])]:
 original=(reds/f'{src}.lean').read_text()
 ns=namespace(src);harness.append('namespace '+ns)
 assert ('namespace '+ns) in original
 for name in names:
  sig=re.search(r'^theorem '+name+r'\b.+? :=',original,re.M|re.S).group(0).replace('theorem','axiom',1).removesuffix(' :=')
  harness.append(sig)
 harness.extend(['end '+ns,''])
parent=pid.rsplit('.',1)[0]
original=(reds/f'{parent}.lean').read_text()
ns=namespace(parent)
body=original.split('def H2 : Prop :=',1)[1].split('\n\n',1)[0]
harness.extend(['namespace '+ns,'def H2 : Prop :='+body,'end '+ns,''])
pre='\n'.join(harness)+'\n'
Path('/tmp/oma_r2_signed_body.lean').write_text(s.split('\n',1)[1])
Path('/tmp/oma_r2_harness.lean').write_text(pre+s.split('\n',1)[1])
Path('/tmp/oma_r2_imports').write_text('\n'.join(imports)+'\n')
print('Harness generated.',len(pre.splitlines())-1,'offset vs reduction.')
