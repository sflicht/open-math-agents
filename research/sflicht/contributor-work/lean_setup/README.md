# Rechecking the Lean proofs

Use the project checkout at the submission revision or a later revision containing its prerequisite reductions. The catalog pins formal-conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean to `v4.33.1`, and Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. Use the committed formal-conjectures Lake manifest. These scripts require Bash, Python 3, Git, and Lake on PATH.

## Official checker

Run the repository’s normal `tools/oma.sh setup` in that checkout. It prepares `.oma/formal-conjectures` and downloads Mathlib. To use GitHub’s project checker, open a qualifying PR through the project workflow and wait for its verdict.

For local checking, pass each submitted file under its original checkout-relative name. This runs the project’s lint, builds the real module, verifies the exact target, and checks the theorem’s axioms. The output contains the checker verdict for each file.

```sh
R2_REDUCTION_PATH=reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R2.lean
H1_PROOF_PATH=proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H2.R1.H1.lean
H3_PROOF_PATH=proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H3.lean
./check_official.sh "$PROJECT" "$PROJECT/.oma/formal-conjectures" \
  "$R2_REDUCTION_PATH" "$H1_PROOF_PATH" "$H3_PROOF_PATH"
```

The three path variables stand for the corresponding files under `reductions/` and `proofs/`. This command assumes those files and their merged upstream dependencies have been placed in the project checkout.

## Local kernel replays

```sh
sha256sum -c checksums.sha256
./check_replay.sh "$PROJECT/.oma/formal-conjectures" \
  inputs/ReductionAudit.lean inputs/H1-kernel-audit.lean
```

The R2 and H1 files contain mathematical definitions, extracted upstream proofs, submitted proof bodies, and a final `#print axioms`. Each passed locally with only `propext`, `Classical.choice`, and `Quot.sound`. The script builds only their imported Mathlib targets, runs Lean, and checks its axiom report. Source builds work when the Mathlib binary cache is unavailable but can take hours on a CPU-limited machine.

For H3, use the sibling `cyclotomic/h3_harness.py` and its accompanying instructions. That harness compiles all eight pinned reduction ancestors with their proofs, then checks the candidate in the resulting environment. All eight ancestors compiled locally. The separate preliminary signature harness used temporary placeholders for ancestor proofs solely to find type errors. Its output cannot certify a submission and is omitted.

Upstream CI records acceptance independently of these local replay results.
