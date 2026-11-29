from pathlib import Path
from array import array
import sys
M=int(sys.argv[1])
fixed={3,5,7,19,31,223,607}
S={4673,65537}
spf=array('I',[0])*(M+2)
for p in range(3,int(M**.5)+2,2):
 if not spf[p]:
  for i in range(p*p,M+2,2*p):
   if not spf[i]:spf[i]=p
nodes={}
for p in range(3,M+1,2):
 if spf[p] or p in S:continue
 if p<2100 and p not in fixed:continue
 if p!=3 and p!=5 and p%3!=1:continue
 n=p+1;n//=n&-n
 ds=[]
 while n>1:
  q=spf[n] or n
  while q in S and n%q==0:n//=q
  if q in S:continue
  if q not in nodes or n%(q*q)==0 or q in (3,5,7,19) and p not in fixed:break
  ds.append(q);n//=q
 else:
  nodes[p]=ds
print('total',len(nodes),'list',list(nodes.items())[:90],flush=True)
import json
Path(f"candidates-{M}.json").write_text(json.dumps(nodes))
