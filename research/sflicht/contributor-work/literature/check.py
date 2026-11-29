"""Replay modular witnesses, exact product bounds and Lucas certificates."""
import csv
import json
from fractions import Fraction as F
from math import gcd, isqrt, prod
from pathlib import Path

root = Path(__file__).resolve().parent

def factors(index):
    data = json.loads((root / f"factorization-{index}.json").read_text())
    values = [int(q) for q, e in data["factors"] for _ in range(e)]
    assert prod(values) == 2**index + 1
    return values

with (root / "base29-witnesses.tsv").open() as rows:
    for row in csv.DictReader(rows, delimiter="\t"):
        t, k, q = (int(row[key]) for key in ("t", "k", "q"))
        assert q == k * 2**(t+1) + 1 and q % 3 == 2
        assert gcd(q, 2*5*17*29) == 1 and pow(29, 2**t, q) == q-1

for t,q,bad in [(10,227947254219534337,389),(12,13055969845249,25)]:
    assert pow(29, 2**t, q) == q-1 and (q+1)%bad == 0

S31, S73 = factors(496), factors(1168)
L = S31[-1]
certs = json.loads((root / "last-prime-496-lucas.json").read_text())
def check_prime(p):
    if p <= 1000:
        return p >= 2 and all(p % j for j in range(2,isqrt(p)+1))
    a, factorization = certs[str(p)]
    assert prod(int(q)**e for q,e in factorization.items()) == p-1
    assert pow(a,p-1,p) == 1
    return all(check_prime(int(q)) and gcd(pow(a,(p-1)//int(q),p)-1,p) == 1
               for q in factorization)
assert check_prime(L)
C=48448618237594097
B=14379237889
assert (L+1)%C == 0 and C%3==2 and gcd(C,2*3*5*B*prod(S31[:-1]))==1
assert pow(2,28084449,B)==1

small=(1,5953,65537,251969)
tail=prod(F(z,z-1) for z in S31) - sum(F(1,z) for z in small)
f5953=F(2,8*5953-2) + F(2*128*5953,128*5953-2)*F(1,96*5953)
assert 11905%5==0 and 190495%5==0
D=f5953+F(2,3*65537-2)+F(2,3*251969-2)+2*tail
assert tail<F(32,10**9) and D<F(60,10**6)
print("Seven binary roots. Smooth-tail sum in ppm:",float(D*10**6))

anchors={17:5441,31:5953,41:7873,73:4673,109:6977}
def weight(required,s):
    return prod(F(z+1,z-2-s) for z in required)
for ell,z in anchors.items():
    assert pow(2,16*ell,z)==z-1
    choices=(65537,B,z)
    max_card=next(s-1 for s in range(3,128) if weight(choices,s)>F(2101,2097))
    print("Anchor-only upper bound",ell,z,max_card)
for p,z in anchors.items():
    for q,y in anchors.items():
        if q>p:
            assert weight([65537,B,z,y],4)>F(2101,2097)
print("Arithmetic checks passed")
