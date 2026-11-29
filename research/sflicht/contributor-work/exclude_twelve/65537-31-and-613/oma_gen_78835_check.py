from pathlib import Path
def extract(src,start,stop):
 a=src.index(start);b=src.index(stop,a+len(start));return src[a:b].strip()
root=Path('/workspace/open-math-agents/reductions')
base='Erdos1052.erdos_1052.R1'
adm=base+'.H2.R1.H2.R1.H1.R1'
ff=adm+'.H1.R3.H1.R1';pr=ff+'.H2.R1'
src=Path('/tmp/oma_r2_full_kernel.lean').read_text()
s=src[:src.index('namespace OMA.')]+src[src.index('namespace OMA.'):src.index('theorem exists_prime_mod3 :')].replace('namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1','namespace OMA.R_Erdos1052_erdos_1052_R1')
s='import Mathlib.Data.Nat.Squarefree\nimport Mathlib.Algebra.Order.BigOperators.Group.Finset\n'+s+'\nend OMA.R_Erdos1052_erdos_1052_R1\n'
for pid,sections in [(adm,['adm_ge_2100']),(ff,['component','force_square']),(pr,['ufac','layer','def H1'])]:
 ns='OMA.R_'+pid.replace('.','_')
 inp=((root/(pid+'.lean')) if pid!=pr else Path('/tmp/oma_78835_reduction.lean')).read_text()
 s+='\nnamespace '+ns+'\nopen OMA.R_Erdos1052_erdos_1052_R1\n'
 for section in sections:
  start='theorem '+section if not section.startswith('def ') else section
  s+='\n'+extract(inp,start,'\n\n')+'\n'
 s+='end '+ns+'\n'
s+=Path('/tmp/oma_78835_H1.lean').read_text().split('\n',1)[1]+'\n#print axioms OMA.solution\n'
Path('/tmp/oma_78835_check.lean').write_text(s)
