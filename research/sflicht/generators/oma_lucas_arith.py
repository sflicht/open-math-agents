from pathlib import Path
p=13055969845249
g=13
names=[]
lines=['import Init','namespace SeedCertificate','theorem sqstep (b m e r k v : Nat) (ek : k = e+e) (ev : (r*r)%m = v) (h : b^e%m = r) : b^k%m = v := by','  rw [ek, Nat.pow_add, Nat.mul_mod, h, ev]','theorem mulstep (b m e r k v : Nat) (ek : k = e+1) (ev : (r*(b%m))%m = v) (h : b^e%m = r) : b^k%m = v := by','  rw [ek, Nat.pow_succ, Nat.mul_mod, h, ev]','']
es=[p-1]+[(p-1)//q for q in [2,3,11,761,63463]]
needed={1}
for e in es:
 k=1
 for digit in bin(e)[3:]:
  k*=2;needed.add(k)
  if digit=="1": k+=1;needed.add(k)
 assert k==e
for k in sorted(needed):
 lines.append(f'private theorem r_{k} : {g}^{k}%{p} = {pow(g,k,p)} := by')
 if k==1: lines.append('  decide');continue
 a=k-1 if k%2 else k//2
 op='mulstep' if k%2 else 'sqstep'
 lines.append(f'  exact {op} {g} {p} {a} {pow(g,a,p)} {k} {pow(g,k,p)} (by decide) (by decide) r_{a}')
for e in es:lines.append(f'#print axioms r_{e}')
lines.append('end SeedCertificate')
Path('/tmp/oma_twelve_lucas_arith.lean').write_text('\n'.join(lines)+'\n')
