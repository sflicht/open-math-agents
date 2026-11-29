import sys,math,json
from pathlib import Path
from fractions import Fraction
M=int(sys.argv[1]);nds={int(p):v for p,v in json.loads(Path(f'candidates-{M}.json').read_text()).items()}
P=list(nds);fixed={3,5,7,19,31,223,607};S=[4673,65537,14379237889,1137948235396559809,10**39]  # Conservative lower bound for the fifth prime.
labels={x:1<<i for i,x in enumerate(P)}
par=[sum(labels[x] for x in nds[p]) for p in P]
crit=math.log(2);logs=[math.log1p(1/p) for p in P]
rem=[0]*(len(P)+1)
for i in reversed(range(len(P))):rem[i]=logs[i]+rem[i+1]
ts=[1]
for s in S:
 if s>M:continue
 old=ts[:];r=s
 while r<=M:ts.extend(r*x for x in old if x*r<=M);r*=s
Q=math.prod(Fraction(p,p-1) for p in S)-sum(Fraction(1,n) for n in ts)
tail=2*(1+3/(M-1))*(2*len(ts)/(M-1)+float(Q))
sigma=1/(4673**2-1)+1/(65537**2-1)+1e-16
top=0;num=0;surv=0;patterns={};examples=[];nearest=1
def dfs(i,taken,blocked,v):
 global surv,top,num,nearest
 if v>crit+1e-12: return
 upper=v+rem[i]+tail+2*(len(P)-len(fixed)+3)/(M-1)+sigma
 if upper<crit-1e-12:return
 if i==len(P):
  num+=1
  live=(taken & ~blocked).bit_count()
  extra=tail+live*2/(M-1)+sigma
  if v+extra<crit-1e-12: return
  surv+=1
  bits=tuple(p for j,p in enumerate(P) if taken&(1<<j) and 2100<p<30000)
  patterns[bits]=patterns.get(bits,0)+1
  if len(examples)<3:examples.append((bits,live,1e6*(crit-v),1e6*extra))
  nearest=min(nearest,crit-v)
  return
 mask=1<<i;p=P[i];children=par[i]
 if children&blocked==0 and children&taken==children:dfs(i+1,taken|mask,blocked|children,v+logs[i])
 if p not in fixed:dfs(i+1,taken,blocked,v)
dfs(0,0,0,0.)
print('M',M,'nodes',len(P),'Q tails',len(ts),float(Q),tail,'cases',num,surv,'patterns',patterns,'examples',examples,flush=True)
