from pathlib import Path
import re
r=Path('/workspace/open-math-agents/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.lean').read_text()
p=r[r.index('namespace DirectLucas'):re.search(r'^theorem prime_[0-9]',r,re.M).start()]
b={m[1]:m[0].strip() for m in re.finditer(r'theorem prime_(\d+) :.*?(?=\n\ntheorem|\n\nend)',r,re.S)}
seeds=['251969','19301855478655894221313','32206359010364528536290817','15624307475317816130204755452289007981717441']
all=set()
def add(k):
 if k in all:return
 all.add(k)
 for t in re.findall(r'prime_(\d+)',b[k])[1:]:add(t)
for k in seeds:add(k)
s='import Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Tactic.NormNum.Prime\n\n'+p
for k in sorted(all,key=int):s+=b[k]+'\n\n'
s+='end DirectLucas\n'
Path('/tmp/OmaS31Primes.lean').write_text(s);print(len(all),len(s))
