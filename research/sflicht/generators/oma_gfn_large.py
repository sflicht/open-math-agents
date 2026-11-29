from math import gcd
from sympy import primerange, factorint, isprime
sieve=list(primerange(3,1500))
old={10,11,13,15,16,17,20,35,36,40}
hits={}
for u in range(141,401):
 power=1<<u
 for j in range(1,180,2):
  p=j*power+1
  if any(p>q and p%q==0 for q in sieve):continue
  if not isprime(p):continue
  x=pow(29,power,p)
  if x!=1:continue
  for t in range(u-1,9,-1):
   v=pow(29,1<<t,p)
   if v==1:continue
   if v!=p-1: break
   if t not in old and t not in hits:
    if p%3==2: bad=0
    else:
     bad=next((q for q in sieve if q%3==2 and q not in (17,29) and (p+1)%q==0),None)
    if bad is not None:
     hits[t]=(p,u,j,bad)
     print(t,p,u,j,bad,flush=True)
   break
