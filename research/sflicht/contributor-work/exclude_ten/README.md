# Proof inventory

The contents come from work on two Erdős 1052 assignments in the lefttosolve open-math-agents workspace. All repository-relative paths below start at the checkout root.

## Fixed repeated primes 17 and 29

- `dyadic/oma_ten.lean` and `dyadic/oma_eleven_thirteen.lean` are the original submission fragments for dyadic indices 10, 11 and 13 of the exponent of 29. Their forced primes are 227947254219534337, 8441857 and 147457. Their successors force 389, 47 and 4337, respectively. The root agent integrated these phases with other contributors’ results.
- `dyadic/oma_ten_balanced.lean` and its matching log give a Mathlib-only kernel replay of all three exclusions from the unitary-perfect product identity. All three proofs use only propext, Classical.choice and Quot.sound. The other files in this directory independently verify or isolate the numerical congruences and Lucas primality certificate. `oma_ten_lucas_check.log` records exit status 0 for the compact reduction-mod-characteristic proof.
- `.oma/scratch/sflicht-1729/ReductionAudit.lean` and its log already preserve the integrated reduction. The dyadic files here retain the original standalone arithmetic and replay.
- `terminal/oma_binary_terminal.lean` proves the fourth-power terminal obstruction by quadratic reciprocity. For prime p ≡ 17 mod 32 and p ≡ 1 mod 3 with 2^a = −1 mod p and a ≡ 4 mod 8, p+1 cannot equal 2·17^j·29^k. The matching full replay, `oma_binary_terminal_audit.lean`, and audit log record the three accepted axioms. The identically themed `.oma/scratch/sflicht-1729/Terminal.lean` proves a different lemma.
- `terminal/oma_binary_sixteen.lean` contains the independent wrapper proving that every prime dividing 2^a+1 is 1 modulo 16 when a ≡ 4 mod 8. Its underlying order lemma adapts an upstream reduction, identified in the source. The matching audit and log verify the wrapper using the same three accepted axioms.

## Binary exponent and 31

- `.oma/scratch/phase31-exact/phase31-portable.lean` is the authoritative general theorem. `exact_support_of_thirty_one` proves that 31 dividing the binary exponent forces the seven listed repeated odd primes. `primeFactors_binary_496` identifies them with the prime divisors of 2^496+1. Neither 65537 nor 14379237889 membership is required for the classification. `no_thirty_one` gives the contradiction when 14379237889 is repeated. The portable source uses only the shared top-level R1 product formula from the project. The matching `kernel-replay-portable.lean` and `kernel-audit-portable.log` passed all three axiom checks. Use the portable files in preference to the sibling-import intermediate files in this directory.
- `.oma/scratch/phase31/phase31.lean`, `kernel-replay.lean` and `kernel-audit.log` preserve the first separate 31 exclusion under both stated membership assumptions. `.oma/scratch/sflicht-65537/oma_binary31_contradiction.lean`, `oma_binary31_check.lean` and `oma_binary31_final.log` preserve the initial two-choice forcing lemma and its successful replay.
- `support31/` contains the extraction script and dependency-closed DirectLucas certificates reused from the earlier upstream proof, the generator and numerical input for the initial two-choice forcing lemma, and the local script used to search upstream hypotheses. Generator inputs use original workspace and /tmp paths. The portable Lean source is directly usable without regenerating certificates.

## Binary exponent and 73

- `search73/` contains the bounded SymPy search of primes below ten million, its numerical factorization input, console output, and result table. The 4673 row supplies candidate obstructions at dyadic indices 0 through 4. These imply 32 divides the exponent of 4673 conditional on the stated support and small-prime budget. The table is computational evidence and has no Lean certificate. The search script expects its input and output under /tmp.
