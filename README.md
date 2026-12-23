# Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without the Three-Level Ansatz

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/MUHRW.CFUCE  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550556  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25174319  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01912

## Abstract

For twenty-six years, Kuzyk's fundamental limits on electronic first and second hyperpolarizabilities ($\beta$ and $\gamma$) relied on the unproved three-level ansatz (TLA); dropping it under truncated Thomas–Reiche–Kuhn (TRK) sum rules causes bounds to diverge (the many-state catastrophe). Across all gapped local $N$-electron $d$-dimensional magnetic Schrödinger Hamiltonians $\mathcal{A}(d,N,E_{10})$ with arbitrary KLMN-admissible interactions, we resolve this problem without the TLA. Using a form-level magnetic localization identity, we prove universal Gevrey-$1$ all-order Stark bounds $|e_n| \le (180e)^n n!$ ($n \ge 2$) matched by a half-line Robin witness $|e_n| \ge (8\sqrt{2})^{-n} n!$, an elementary six-line proof of $\gamma_{\mathrm{int}} \ge -0.24 > -1/4$, and certified rational Resolvent–TRK semidefinite dual bounds paired with interval-certified continuum Dirichlet witnesses bracketing all three extrema: $0.7088996 < \sup_{\mathcal{A}}|\beta_{\mathrm{int}}| < 0.709247$, $0.5996681 < \sup_{\mathcal{A}}\gamma_{\mathrm{int}} < 0.618096$, and $-0.150516 < \inf_{\mathcal{A}}\gamma_{\mathrm{int}} < -0.14998195$ (closing $99.88\%$, $95.40\%$, and $99.47\%$ of the classical limit gaps). Zero-loss Banach–Kellogg off-diagonal tensor bounds, solution-phase limits, and off-resonant finite-frequency finiteness follow identically.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kuzyk-2000-hyperpolarizability-limits-without-tla/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (the bounds of Theorems 3.1, 4.1, 4.2, and 7.3 and of Appendix B for abstract gapped systems, the recursion bound behind Theorem 3.2, Lemma 5.1, the polarization step of Theorem 7.1, and the averaging step of Corollary 7.2) is proved from identity (4) on a common domain of the Hamiltonian, the dipole operator, and the resolvents, which this paper proves by hand in Theorem 2.4 and which only the bounds for abstract systems use, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Proposition 2.2, Lemmas 2.3 and 5.2, Theorems 2.4, 3.1, 3.2, 4.1, 4.2, 5.3, 6.1, 7.1, and 7.3, and Corollaries 6.2 and 7.2 are not formalized as stated.

## Files

- `kuzyk_hyperpolarizability_limits_v3.pdf` — preprint PDF (`v3`, 19 pages)
- `kuzyk_hyperpolarizability_limits_v3.tex` — LaTeX source (`v3`)
- `kuzyk-bootstrap-replay-v2.tar.gz` — Self-contained reproducibility archive containing exact rational Resolvent–TRK semidefinite dual certificates (`103` leaves across `117` parity records) and outward-rounded 180-bit Arb continuum Dirichlet witnesses
- `optical_bounds/` — Unpacked reproducibility suite (`verify_all.py`, `verify.py`, `continuum.py`, `identity.py`, `even.py`, `beta.json`, `parity/`, `generation/`, `SHA256SUMS`, and `README.md`)

## Reproducing the Certificates and Continuum Witnesses

```bash
cd optical_bounds
sha256sum -c SHA256SUMS
# Rational Resolvent-TRK dual certificates only (Python standard library):
python3 -B verify_all.py --rational-only
# Full verification including 180-bit Arb continuum Dirichlet witnesses:
python3 -m pip install python-flint==0.9.0
python3 -B verify_all.py --workers 4
```

See `optical_bounds/README.md` for full verification details, negative controls, and optional search history.

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:20:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
