from pathlib import Path
import re
rows=[]
for f in Path('reductions').glob('Erdos1052*.lean'):
 text=f.read_text()
 for m in re.finditer(r'(?m)^def (H[1-4])\s*:\s*Prop\s*:=',text):
  src=text[m.end():];src=re.split(r'\n(?:/[-*]|--|def |theorem |lemma |private |set_option |open |namespace |end |@[\[])',src,1)[0];s=''.join(src.split())
  if '31' not in s or 'Erdos1052.IsUnitaryPerfect' not in s:continue
  rows.append((f.name,m.group(1),src,s))
def match(label,func,limit=25):
 t=[r for r in rows if func(r[3])]; print(label,len(t))
 for f,h,src,s in t[:limit]:
  print(f,h,' '.join(re.findall(r'.{0,37}(?<![0-9])31∣.{0,35}',s))[-110:],s[-82:])
if __name__=='__main__':
 match('31 div direct',lambda s: bool(re.search(r'(?<![0-9])31∣(?:padicValNat2n|n.factorization2|a(?:[→)∧∨]|$)|u(?:[→)∧∨]|$)|v(?:[→)∧∨]|$))',s)) and '65537' in s,70)
 match('31 and Fermat and B',lambda s:'14379237889' in s and '65537' in s and re.search('(?<![0-9])31∣',s),45)
