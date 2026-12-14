<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `KuzykLimitsTarget.kuzyk_hyperpolarizability_limits_core`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, zero proof certificate matrices, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `KuzykLimitsTarget.kuzyk_hyperpolarizability_limits_core`, assembling all five pillars directly from the unconditional `KuzykLimits` library (including Riccati polynomial ODE uniqueness and Rayleigh–Schrödinger recurrence induction) with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 14-row index mapping the unified target theorem and its 13 supporting unconditional declarations to Definition 2.1, Theorems 3.1, 3.2, 4.1, 4.2, Lemma 5.1, Appendix B / Section 5.1, Theorem 7.1, Corollary 7.2, and Theorem 7.3 of *Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without the Three-Level Ansatz*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`KuzykLimits/`):**
   - `Core.lean` & `MagneticLocalization.lean` — Admissible gapped local magnetic Schrödinger form system, form-level TRK identities, centering, and exponential localization.
   - `GevreyStark.lean` & `RobinSharpness.lean` — Universal all-order Gevrey-1 Stark upper bound `(180 e)ⁿ n!` (Theorem 3.1) and matching half-line Robin factorial lower bound `(8 √2)^{-n} n!` with continuum ground state (Theorem 3.2).
   - `ZeroSDPBounds.lean` & `SingleCellCertificate.lean` — Zero-SDP finiteness and negative-`γ` limit gap closure `γ_int ≥ -0.24` (Theorems 4.1–4.2), weighted complex-disk outer secant relaxation (Lemma 5.1), and the in-kernel exact rational `LDLᵀ` 5-vector dual certificate proving `|β_int| < 0.772952 < 1` (Appendix B / Section 5.1).
   - `ParityHierarchy.lean` & `ContinuumEnclosure.lean` — A priori complex-disk radii, parity gap-defect identities, `768`-subcell dyadic tiling, and continuum observable error-propagation inequalities.
   - `BanachKelloggTensor.lean`, `SolutionPhaseAverage.lean`, `DispersionBounds.lean`, & `HarmonicWitness.lean` — Full Kellogg–Banach symmetric multilinear polarization on `ℝᵈ` (Theorem 7.1), 3D solution-phase averages (Corollary 7.2), off-resonant dispersion envelopes (Theorem 7.3), and the infinite-dimensional Fock-space harmonic oscillator non-vacuity witness.
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating the `768`-subcell numerical tightening of Theorem 5.3 and continuum enclosure of Section 6.1 outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
