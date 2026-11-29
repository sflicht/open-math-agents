# Left to Solve proof handoff

The files use Lean 4.33.1 and the project's pinned Mathlib. Run standalone checks with `lake env lean <file>` from the corresponding Lean project.

## Fixed repeated primes 17 and 29

`fixed-17-29/child_solution.lean` is the proposed solution for H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R2`. It imports the official reduction module. At handoff the complete proof compiled against H1 copied verbatim from the staged reduction. The official-module check requires that reduction to be available in the project's Lean path.

`exact_target_check.lean` and its log preserve that verification. The standalone `structure_witness.lean` and `quadratic_reciprocity.lean` files give the full witness result and its reciprocity argument, each with a log. All three checks used the actual Mathlib quadratic reciprocity theorem. The axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`.

An exact-order prime witness for the 29-component cannot supply 29, and it has a smaller odd prime successor outside the pair 17 and 29. The proof uses the quadratic character of the witness modulo 29 and the residues of powers of 17 modulo 64 and 29.

## Dyadic exclusions

`dyadic-exclusions/certificates.lean` verifies rows for t = 55, 58, 84, 228, and 431 using repeated modular squaring in Lean's core library. Each row gives a divisor of 1 + 29^(2^t) that is 2 modulo 3 and coprime to 2·5·17·29. The log records the axiom audit for every row.

`exclusion_bridge.lean` connects such a row to the unitary-perfect-number hypotheses. Its proof body passed the separate `bridge_interface_check.lean` using explicit premises matching the required upstream signatures. The original project's complete reduction includes this argument and further rows.

`search.py` reproduces the discovery scan. The additional successor-factor cases require primality proofs for their large roots before they can be used in a Lean submission. A separate finite scan of r ≤ 10^10, r ≡ 1 (mod 3), with t = v₂(r−1)−1 ≥ 10 found only two values satisfying 29^(2^t) ≡ −1 (mod r), namely (r,t) = (147457,13) and (8441857,11). Both t were previously excluded. This scan was numerical and is not used in a proof.

## Forest bound for the 31 branch

`phase-31-forest/forest.lean` supplies `OMA.Forest31.node607_sharp` for integration into the direct H3 proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1`. It uses the 60-parts-per-million smooth-sum bound. For the exceptional odd part 5953, the candidate primes 11905 and 190495 are composite. Isolating 47623 and bounding the remaining geometric tail limits this contribution to 46 parts per million.

`leaf_check.lean` compiled with the upstream proof bodies and standard axioms, as recorded in `leaf_check.log`. The downstream forest and node arguments passed checks against the declared ancestor signatures. The complete target also uses the seven-prime support result and `FixedThirtyOne.smooth_budget`, supplied separately by other contributors to this handoff.
