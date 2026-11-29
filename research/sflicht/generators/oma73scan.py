from sympy import primerange,isprime,factorint
import json,functools
ps=[int(v) for v,_ in json.load(open('/tmp/lit4binary73.json'))['factors']]
S={*ps[:4],14379237889}
# Simple non-5 numbers cannot be 2 mod 3 (3 is simple and 5 already supplies it).
# 5 target is simple and already supplied by 19.
small={2,3,5,7,19,31}
@functools.lru_cache
def bad(q):
 if q in {2,*S}:return None
 if not isprime(q):return None
 if q<152 and q not in small:return (q,)
 if q%3==2 and q!=5:return(q,)
 if q in {5,19,31,7,3}:return None
 if q%5==4:return(q,5)
 if q%7==6:return(q,7) if q!=223 else None # 223+1=224, 7 simple entirely supplied by 223
 for t in factorint(q+1,limit=500):
  z=bad(int(t))
  if z:return(q,*z)
 return None
lim=10000000
out={z:{} for z in S}
for q0 in primerange(3,lim):
 q=int(q0); v=((q-1)&(1-q)).bit_length()-1
 for z in S:
  zz=z%q
  for t in range(v):
   if zz==q-1:
    if q!=2 and (q==5 or bad(q)):out[z].setdefault(t,[]).append((q,bad(q)))
    break
   if zz==1:break
   zz=zz*zz%q
for z,rows in sorted(out.items()):
 print(str(z)[:20],[(t,rows[t][:2]) for t in sorted(rows)])
open('/tmp/oma73phases.json','w').write(json.dumps(out))
