from pathlib import Path
import re
path=Path('/workspace/open-math-agents/reductions')
harness=Path('/tmp/oma_r2_harness.lean').read_text()
deps=['Mathlib.Data.Nat.Factorization.Basic','Mathlib.NumberTheory.Divisors','Mathlib.Algebra.Ring.GeomSum','Mathlib.Algebra.BigOperators.Ring.Finset','Mathlib.Tactic.Linarith']
harness='\n'.join('import '+d for d in deps if 'import '+d+'\n' not in harness)+'\n'+harness
def extract(src,start,stop):
 a=src.index(start);b=src.index(stop,a);return src[a:b].strip()
p1='Erdos1052.erdos_1052.R1.H2.R1.H1.R1'
p2=p1+'.H3.R1'
x=(path/f'{p1}.lean').read_text();y=(path/f'{p2}.lean').read_text()
pure=extract(x,'theorem mem_udiv {','theorem B_step {')+'\n'+extract(x,'theorem exists_prime_mod3 :','\n\ntheorem')+'\n'+extract(x,'theorem one_add_pow_dvd_of_odd_mul {','theorem odd_pow_add_one_int')+'\n'+extract(x,'theorem zmod_ne_one {','\n\ntheorem')
harness=harness[:harness.index('axiom one_add_pow')] + pure + '\n' + harness[harness.index('end OMA.'):]
ns1='OMA.R_'+p1.replace('.','_')
pure2='open '+ns1+' (prod_eq_two_mul)\n'+extract(y,'theorem fact_pos {','-- Section 2.')
harness=harness[:harness.index('axiom fact_pos')] +pure2+'\n'+harness[harness.index('end OMA.',harness.index('axiom fact_pos')):]
name=re.findall(r'^end (OMA.*)',harness,re.M)[-1]+'.main'
harness+='\n#print axioms '+name+'\n'
assert not re.search(r'^axiom|\bsorry\b',harness,re.M)
Path('/tmp/oma_r2_full_kernel.lean').write_text(harness)
preflight=harness.replace('import Mathlib.Tactic.ReduceModChar\n','')
preflight=re.sub(r'set_option maxHeartbeats 4000000 in\ntheorem (prime_(?:large|twelve)_seed : Nat.Prime \d+) := by.*?\n\n','axiom \\1\n\n',preflight,flags=re.S)
Path('/tmp/oma_r2_full_preflight.lean').write_text(preflight)
