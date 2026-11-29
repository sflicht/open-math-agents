from pathlib import Path
import json,math
repo=Path('/workspace/open-math-agents')
x=json.load(open('/tmp/lit4lucas31.json'))
x[1256731051]=[11,{'2':1,'3':1,'5':2,'107':1,'78301':1}]
x={int(q):(g,{int(d):e for d,e in fs.items()}) for q,(g,fs) in x.items()}
base='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1'
root='OMA.R_Erdos1052_erdos_1052_R1'
L=214272694389796220531917097586652873821573313
d=1256731051
certs=[]
for q,(g,fs) in sorted(x.items()):
 assert math.prod(p**e for p,e in fs.items())==q-1 and pow(g,q-1,q)==1 and all(pow(g,(q-1)//p,q)!=1 for p in fs)
 ds=[p for p in fs for _ in range(fs[p])]
 certs.extend(['set_option maxRecDepth 20000 in',f'private theorem prime_{q} : Nat.Prime {q} := by',
 '  apply prime_of_cert '+str(q)+' '+str(g)+' '+str(ds)+' (by decide)',
 '  intro p hp','  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp',
 '  rcases hp with '+' | '.join('rfl' for p in ds)])
 for p in ds:certs.append(f'  · exact prime_{p}' if p in x else '  · norm_num')
 certs.append('')
theorem=f'''set_option maxRecDepth 20000 in
theorem required_repeated_prime {{n : ℕ}} {{S : Finset ℕ}} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (phase : padicValNat 2 n % 32 = 16) (off17 : ¬17 ∣ n) (div31 : 31 ∣ padicValNat 2 n) :
    {L} ∈ S ∨ {d} ∈ S := by
  have ha : n.factorization 2 % (2*496) = 496 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have mem2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  have root : {L} ∣ 2^n.factorization 2+1 :=
    lift_residue (by decide : {L} ∣ 2^496+1) ha
  have mL := component hn Nat.prime_two mem2 (by decide : Nat.Coprime {L} 2)
    (by simpa only [add_comm 1] using root)
  by_cases left : {L} ∈ S
  · exact Or.inl left
  · right
    have dmem : {d} ∣ n := by
      by_contra absent
      exact left ((rep _).mpr ⟨prime_{L}, by decide,
        force_square hn prime_{L} mL (by decide : Nat.Coprime {d} 2) (by decide) absent⟩)
    exact (rep _).mpr ⟨prime_{d}, by decide,
      force_square hn prime_{d} dmem (by decide : Nat.Coprime 17 2) (by decide) off17⟩
'''
f='\n'.join(certs)+'\n'+theorem
body=f'namespace OMA.BinaryPhase31\n\nopen {base} (prime_of_cert component force_square lift_residue)\n\n'+f+'\nend OMA.BinaryPhase31\n'
Path('/tmp/oma_binary31_contradiction.lean').write_text('import OMAReductions.'+base[4:]+'\n\n'+body)
s=Path('/tmp/OmaThreePrimeData.lean').read_text()
r=(repo/'reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.lean').read_text()
def portion(start,end): return r[r.index(start):r.index(end,r.index(start)+len(start))]
s=s[:s.index('namespace '+base+'\n')]+f'namespace {base}\nopen {root}\n'+portion('set_option maxRecDepth 12000 in\ntheorem prime_of_cert','set_option maxRecDepth 12000 in\ntheorem prime4365089')+portion('theorem component {','\n\ntheorem low_dvd')+'\n\n'+portion('theorem lift_residue {','\n\ndef H1')+f'\nend {base}\n'
# Import actual project helpers used by the candidate along with preserving their proven bodies.
Path('/tmp/oma_binary31_check.lean').write_text(s+body+'\n#print axioms OMA.BinaryPhase31.required_repeated_prime\n')
