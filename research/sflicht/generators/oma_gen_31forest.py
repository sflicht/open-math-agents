from pathlib import Path
r=Path('/workspace/open-math-agents')
name='Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2'
ns='OMA.R_'+name.replace('.','_')
globalns=ns+'.Erdos1052H3R1H2'
src=(r/'reductions'/(name+'.lean')).read_text().splitlines(True)
rng=lambda a,b: ''.join(src[a-1:b])
old='(if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))'
new='(if u = 5953 then 46 / 1000000 else '+old[1:]
shape='''set_option maxRecDepth 10000 in
theorem sharpFiber {u : ℕ} (hu : 3 ≤ u) (hmod : u % 3 ≠ 0) (Q : Finset ℕ)
    (primes : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + WEIGHT := by
  by_cases h5953 : u = 5953
  · subst u
    rw [if_pos rfl]
'''.replace('WEIGHT',new)
space=rng(201,218)
space=src[next(i for i,l in enumerate(src) if 'have hq4 : ∀ q ∈ Q' in l):next(i for i,l in enumerate(src[198:],198) if 'have huq' in l)]
import re
shape+=''.join('  '+re.sub(r'\bu\b', '5953', l) for l in space)
shape+='''
    have first : ∀ k < 7, 1 ≤ k → (2^k*5953)%3 = 2 →
        5 ∣ 2^k*5953-1 ∨ 2^k*5953-1 = 47623 := by decide
    have hge : ∀ q ∈ Q.erase 47623, 761984 ≤ q+1 := by
      intro q hq
      obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp hq
      obtain ⟨hmod3, k, hk, e⟩ := hQ q hmem
      by_cases small : k < 7
      · have hpr : (2^k*5953-1).Prime := by simpa [← e] using primes q hmem
        rcases first k small hk (e ▸ hmod3) with bad | heq
        · have hpos : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
          exact ((Nat.not_prime_of_dvd_of_lt bad (by decide) (by omega)) hpr).elim
        · omega
      · have hp : 2^7 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have tail := quad_tail (Q.erase 47623).card (Q.erase 47623) 761984 rfl (by decide)
      hge (fun q hq z hz hlt => hq4 q (Finset.mem_of_mem_erase hq) z (Finset.mem_of_mem_erase hz) hlt)
    by_cases includes : 47623 ∈ Q
    · rw [← Finset.mul_prod_erase Q _ includes]
      exact (mul_le_mul_of_nonneg_left tail (by norm_num)).trans (by norm_num)
    · rw [Finset.erase_eq_of_notMem includes] at tail
      exact tail.trans (by norm_num)
  · rw [if_neg h5953]
    exact fiber3 hu hmod Q hQ
'''
nleaf=rng(259,321).replace('theorem nleaf3','theorem sharpNLeaf').replace(old,new)
nleaf=nleaf.replace('(L : Finset ℕ)\n','(L : Finset ℕ) (primeL : ∀ q ∈ L, q.Prime)\n')
nleaf=nleaf.replace('    split_ifs\n','    split_ifs\n    · norm_num\n')
nleaf=nleaf.replace('exact fiber3 (h3 u hu\').1 (h3 u hu\').2.1 _ (fun q hq => by', 'exact sharpFiber (h3 u hu\').1 (h3 u hu\').2.1 _ (fun q hq => primeL q (Finset.mem_filter.mp hq).1) (fun q hq => by')
master=rng(428,570).replace(old,new).replace('theorem masterU','theorem sharpMaster')
master=master.replace('refine nleaf3 (', 'refine sharpNLeaf (').replace('D hD1 hD _ (fun q hq => ?_)','D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)')
node=rng(735,911).replace(old,new).replace('theorem node607_thin','theorem node607_sharp').replace('refine masterU','refine sharpMaster').replace('4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 5000))','60 / 1000000')
sbody=shape+'\n'+nleaf+'\n'+master+'\n'+node
Path('/tmp/oma_31forest.lean').write_text('import OMAReductions.'+ns.split('.')[1]+'\n\nnamespace OMA.Forest31\n'+rng(28,30)+'open '+globalns+'\n\n'+sbody+'\nend OMA.Forest31\n')
tactics=''.join(x for x in Path('/tmp/oma_r2_full_preflight.lean').read_text().splitlines(True) if x.startswith('import '))
stub=''.join((r/'reductions/Erdos1052.erdos_1052.R1.H2.R1.lean').read_text().splitlines(True))
idx=stub.index('theorem one_sub_sum_mul_prod_le') if 'theorem one_sub_sum_mul_prod_le' in stub else -1
if idx<0:
 for p in (r/'reductions').glob('Erdos1052.erdos_1052.R1.H2.R1.H2.R1*.lean'):
  raw=p.read_text()
  if 'theorem one_sub_sum_mul_prod_le' in raw:
   stub=raw;idx=raw.index('theorem one_sub_sum_mul_prod_le');break
sub=stub[idx:].split('\ntheorem ')[0] if idx>=0 else ''
if '\nend ' in sub:sub=sub.split('\nend ')[0]
Path('/tmp/oma_31fiber_test.lean').write_text(tactics+'import Mathlib.Data.Nat.Factorization.Induction\n'+'namespace OMA.Forest31\n'+rng(160,257)+sub+'\n'+shape+'\n'+nleaf+'\nend OMA.Forest31\n#print axioms OMA.Forest31.sharpNLeaf\n')
