<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Fundamental Hyperpolarizability Limits Without the Three-Level Ansatz (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the five unconditional mathematical pillars of *Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without the Three-Level Ansatz* ([Concept DOI `10.5281/zenodo.25174319`](https://doi.org/10.5281/zenodo.25174319)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build KuzykLimits RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 14 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh run
bash scripts/kernel_replay.sh verify
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `KuzykLimitsTarget.kuzyk_hyperpolarizability_limits_core` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `KuzykLimitsTarget.kuzyk_hyperpolarizability_limits_core` from `KuzykLimits`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `KuzykLimits/` — Unconditional pure-Mathlib library (`Core.lean` plus 12 proof modules covering TRK localization, Gevrey-1 Stark, Robin sharpness, zero-SDP bounds, in-kernel exact rational `LDLᵀ` dual certificate, parity hierarchy, continuum enclosure, Kellogg–Banach polarization, 3D solution-phase averages, off-resonant dispersion, and the Fock-space harmonic oscillator witness).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
