# H3 proof validation and cyclotomic work

The script `h3_harness.py` builds the eight named ancestors of the phase-31 H3 leaf from the `reductions/` files. It then compiles the candidate with the catalogue’s fully qualified target guard and audits `OMA.solution` for the three standard axioms. It compares the proof SHA-256 before and after the run. All generated Lean sources and logs remain under `--work`. Run in a pinned formal-conjectures checkout with Lean 4.33.1 and its Lake dependencies installed. Missing Mathlib modules are built before the ancestors.

```sh
repo=/absolute/path/to/open-math-agents
fc="$repo/.oma/formal-conjectures"
cd "$fc"
lake env python3 /absolute/path/to/h3_harness.py --repo "$repo" --work /tmp/oma-h3-validation
```

The checkout must match the commit in `data/catalog.json`, which was `9097e2f90e66d2f6244209cb1c07f7120d17ec53` at migration. Leaf H3 is the child of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1`. To compile just the ancestry, add `--ancestors-only`. The run stores the original ancestor source hashes. The hash manifest included here records the sources used before migration on `open-math-agents` commit `dd9c8ba19a3cc2d4577c483f8e74e01e1cb403a4`.

The harness takes the two arithmetic definitions from the pinned benchmark verbatim. It omits upstream benchmark stubs, the first reduction’s final benchmark-targeting `main`, and the full Mathlib umbrella import, which the checked H3 proof does not reference. It substitutes selective Mathlib imports. Remaining ancestor proof bodies, including the final H3 definition, are original. The standard project checker can also be used once the full upstream umbrella is built. This diagnostic never uses an assumed ancestor theorem.

The complete cyclotomic proofs and audits are in `.oma/scratch/sflicht-1729/` in the migrated research state. `FamilyRootCountAway.lean` gives the strongest verified result across both 17-adic branches. `FamilyRootCount.lean` gives the full squarefree-label count in the 17-free branch, and `Cyclotomic.lean` checks the polynomial residue identities. The `extra/` directory preserves two small algebraic components for standalone use.
