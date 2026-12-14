# Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without the Three-Level Ansatz

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.02` (December 13, 2026)  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25174319  
**Hexagon:** https://hexagonmath.org/2612.01912

## Abstract

For twenty-six years, Kuzyk's fundamental limits on electronic first and second hyperpolarizabilities ($\beta$ and $\gamma$) relied on the unproved three-level ansatz (TLA); dropping it under truncated Thomas–Reiche–Kuhn (TRK) sum rules causes bounds to diverge (the many-state catastrophe). Across all gapped local $N$-electron $d$-dimensional magnetic Schrödinger Hamiltonians $\mathcal{A}(d,N,E_{10})$ with arbitrary KLMN-admissible interactions, we resolve this problem without the TLA. Using a form-level magnetic localization identity, we prove universal Gevrey-$1$ all-order Stark bounds $|e_n| \le (180e)^n n!$ ($n \ge 2$) matched by a half-line Robin witness $|e_n| \ge (8\sqrt{2})^{-n} n!$, an elementary six-line proof of $\gamma_{\mathrm{int}} \ge -0.24 > -1/4$, and certified rational Resolvent–TRK semidefinite dual bounds paired with interval-certified continuum Dirichlet witnesses bracketing all three extrema: $0.7088996 < \sup_{\mathcal{A}}|\beta_{\mathrm{int}}| < 0.709247$, $0.5996681 < \sup_{\mathcal{A}}\gamma_{\mathrm{int}} < 0.618096$, and $-0.150516 < \inf_{\mathcal{A}}\gamma_{\mathrm{int}} < -0.14998195$ (closing $99.88\%$, $95.40\%$, and $99.47\%$ of the classical limit gaps). Zero-loss Banach–Kellogg off-diagonal tensor bounds, solution-phase limits, and off-resonant finite-frequency finiteness follow identically.

## Files

- `kuzyk_limits_S019_v1.02_304e17eb.pdf` — Preprint PDF (`18` pages, `v1.02`)
- `kuzyk_limits_S019_v1.02.tex` — LaTeX source (`v1.02`)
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
