from pathlib import Path
d=Path('/workspace/open-math-agents/.oma/scratch/phase31-exact'); source=(d/'phase31.lean').read_text()
base='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1'
rt='OMA.R_Erdos1052_erdos_1052_R1'
src=(d.parent/'phase31'/'kernel-replay.lean').read_text()
helpers=src.split('namespace '+base+'\n')[1].split('end '+base+'\n')[0]
header='import OMAReductions.R_Erdos1052_erdos_1052_R1\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Tactic.NormNum.Prime\nimport Mathlib.NumberTheory.Padics.PadicVal.Defs\n'
body='namespace OMA.BinaryPhase31.Helpers\n'+helpers+'end OMA.BinaryPhase31.Helpers\n\n'+source.split('\n',1)[1].replace(base,'OMA.BinaryPhase31.Helpers')
body=body.replace('(fermat : 65537∈S) (d31 : 31∣padicValNat 2 n) :','(d31 : 31∣padicValNat 2 n) :')
body=body.replace('  have count := card_test','''  have fermat := shares_three hn rep (fun z hz => (adm z hz).1) h5
    (by norm_num : Nat.Prime 65537) (by decide) (by decide)
    (inj 65537 (by decide) (by decide)) (by decide)
  have count := card_test''')
body=body.replace('(fermat : 65537∈S) (big : 14379237889∈S) :','(big : 14379237889∈S) :').replace('small fermat d31','small d31')
(d/'phase31-portable.lean').write_text(header+'\n'+body)
harness=src.split('end '+rt+'\n')[0]+'end '+rt+'\n'
(d/'kernel-replay-portable.lean').write_text(harness+body+'\n#print axioms OMA.BinaryPhase31.exact_support_of_thirty_one\n#print axioms OMA.BinaryPhase31.no_thirty_one\n')
