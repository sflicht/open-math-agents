from pathlib import Path
from sympy import factorint, primitive_root
d=Path('/workspace/open-math-agents/.oma/scratch/phase31')
C=48448618237594097; D=1256731051; L=214272694389796220531917097586652873821573313
six="5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441"
old=(d/'phase31.lean').read_text(); core,rest=old.split('set_option maxRecDepth 20000 in\nset_option maxHeartbeats 3000000 in\ntheorem no_thirty_one',1)
orig='set_option maxRecDepth 20000 in\nset_option maxHeartbeats 3000000 in\ntheorem no_thirty_one'+rest
preamble,tail=orig.split('  intro d31\n')
certs=[]
cache={}
def primeproof(p):
 if p<1000 or p in cache:return
 factors=factorint(p-1)
 for q in factors:primeproof(q)
 ds=[q for q,e in factors.items() for i in range(e)]
 prog=['set_option maxRecDepth 30000 in',f'private theorem prime_{p} : Nat.Prime {p} := by',
  f'  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.prime_of_cert {p} {primitive_root(p)} {ds} (by decide +kernel)',
  '  intro x hx','  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx','  rcases hx with '+' | '.join(['rfl']*len(ds))]
 for q in ds:prog.append('  · '+(f'exact prime_{q}' if q in cache else 'norm_num'))
 certs.append('\n'.join(prog))
 cache[p]=True
primeproof(C)
head=preamble.replace('theorem no_thirty_one','theorem exact_support_of_thirty_one').replace('(big : 14379237889∈S) : ¬31∣padicValNat 2 n := by',f'(d31 : 31∣padicValNat 2 n) :\n    S = ({{{six},{L}}} : Finset ℕ) := by')
start=tail.split('  let set31')[0]
end=f'''  have last : {L} ∈ S := by
    by_contra outside
    have dmem := (required_repeated_prime hn rep phase (absent 17 (by norm_num) (by decide) (by decide)) d31).resolve_left outside
    have root := inj {L} (by decide) (by decide)
    have simple := simple_of_outside hn rep prime_{L} (by decide) root outside
    have child : {C} ∣ n := by
      apply component hn prime_{L} root (by decide : Nat.Coprime {C} 2)
      rw [simple,pow_one]
      decide
    have cmem := (rep {C}).mpr ⟨prime_{C}, by decide,
      force_square hn prime_{C} child (by decide : Nat.Coprime 83 2) (by decide)
        (absent 83 (by norm_num) (by decide) (by decide))⟩
    let eight : Finset ℕ := {{{six},{D},{C}}}
    have sub : eight ⊆ S := by
      intro z hz
      simp only [eight,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have c8 : eight.card=8 := by decide
    have lower := Finset.card_le_card sub
    omega
  let seven : Finset ℕ := {{{six},{L}}}
  have sub : seven ⊆ S := by
    intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have c7 : seven.card=7 := by decide
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
'''
corollary=preamble+f'''  intro d31
  have eqS := exact_support_of_thirty_one hn rep adm wt h5 phase small fermat d31
  rw [eqS] at big
  exact (by decide : 14379237889 ∉ ({{{six},{L}}} : Finset ℕ)) big

end OMA.BinaryPhase31
'''
new=core+'\n\n'.join(certs)+'\n\n'+head+start+end+'\n'+corollary
sdir=d.parent/'phase31-exact'
sdir.mkdir(exist_ok=True)
(sdir/'phase31.lean').write_text(new)
harness=(d/'kernel-replay.lean').read_text().split('-- Uses the previously merged')[0]
(sdir/'kernel-replay.lean').write_text(harness+new.split('\n',1)[1]+'\n#print axioms OMA.BinaryPhase31.exact_support_of_thirty_one\n#print axioms OMA.BinaryPhase31.no_thirty_one\n')
