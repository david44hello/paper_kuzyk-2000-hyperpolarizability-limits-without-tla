/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Kuzyk's (2000) Fundamental Hyperpolarizability Limits Without the Three-Level Ansatz

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of the
principal theorems of *Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without
the Three-Level Ansatz* (Zenodo Concept DOI `10.5281/zenodo.25174319`):

1. **Universal Admissible-Class Bounds (Theorems 3.1, 4.1, 4.2, Appendix B / Section 5.1, and
   Theorem 7.3):** Across every gapped local magnetic Schrödinger form system `(H, X)` obeying the
   arbitrary-degree form-level TRK identity (Definition 2.1 / Eq. (2.3)):
   - Kuzyk's 26-year hyperpolarizability conjecture holds strictly without the three-level ansatz:
     `|β_raw| ≤ 271269601583 / 800000000000` and `|β_int| < 772952 / 1000000 < 1`;
   - Uniform zero-SDP bounds on the intrinsic second hyperpolarizability:
     `-24 / 100 ≤ γ_int ≤ ((1 + √3) / 2)²` (closing Kuzyk's negative-`γ` limit gap);
   - Universal all-order Gevrey-1 Stark upper bound `‖e_n‖ ≤ (180 e)^n n!` (`n ≥ 2`) with exact
     low-order identifications `e_1 = 0, e_2 = -t, e_3 = -β_raw, e_4 = -γ_int`;
   - Unconditional off-resonant dynamic polarizability `α(ω) ≤ 1 / (1 - ω²)` and Orr–Ward
     third- and fourth-order dispersion envelopes for all `|ω| < 1`.
2. **Infinite-Dimensional Non-Vacuity Witness (Section 2):** Concrete Fock-space quantum harmonic
   oscillator inhabiting the exact admissible-class axioms with `Infinite V`,
   `‖X g‖² = t = ‖y‖² = 1 / 2`, `β_int = 0`, `γ_int = 0`, and `α(ω) = 1 / (1 - ω²)`.
3. **Matching Factorial Lower Bound on the Gapped Half-Line Robin Hamiltonian (Theorem 3.2):**
   Continuum ground state `g(x) = √(2√2) e^{-√2 x}` on `(0, ∞)` and all-order Riccati polynomial
   ODE factorial lower bound `|e_n| ≥ (8 √2)^{-n} n!` (`n ≥ 2`) with `|e_2| = 1 / 16` and
   `|e_3| = 5 / (64 √2)`.
4. **Weighted Complex-Disk Outer Secant Relaxation (Lemma 5.1):** Valid for arbitrary magnetic
   fields `B ≠ 0`.
5. **Kellogg–Banach Polarization & 3D Solution-Phase Observables (Theorem 7.1 & Corollary 7.2):**
   Full symmetric `m`-multilinear polarization on `ℝ^d` (`d, m ≥ 1`) and 3D orientational averages
   `-Γ₋* ≤ γ̄ ≤ Γ₊*` and `‖β^{vec}‖₂ ≤ (5 / 2) B*`.

Scope boundary: the `768`-subcell numerical tightening of Theorem 5.3 and continuum witness
enclosure of §6.1 remain outside this standalone pure-Mathlib target.
-/

@[expose] public section

namespace KuzykLimitsTarget

open scoped InnerProductSpace BigOperators

theorem kuzyk_hyperpolarizability_limits_core :
    -- (1) Universal admissible-class bounds: Appendix B (|β_int| < 0.772952 < 1),
    --     Theorems 4.1 & 4.2 (γ_int ∈ [-0.24, ((1+√3)/2)²]), Theorem 3.1 (Gevrey-1 Stark),
    --     and Theorem 7.3 (off-resonant dynamic polarizability & Orr–Ward envelopes)
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (g : V) (qH : V → V → ℂ) (DomH : Submodule ℂ V) (H : DomH →ₗ[ℂ] V)
      (X : V →ₗ[ℂ] V) (res : ℝ → V →ₗ[ℂ] V) (hgDom : g ∈ DomH)
      (hresDom : ∀ (ω : ℝ), |ω| < 1 → ∀ v : V, res ω v ∈ DomH),
      ‖g‖ = 1 →
      (∀ φ ψ : V, starRingEnd ℂ (qH φ ψ) = qH ψ φ) →
      (∀ φ ψ₁ ψ₂ : V, qH φ (ψ₁ + ψ₂) = qH φ ψ₁ + qH φ ψ₂) →
      (∀ φ (c : ℂ) (ψ : V), qH φ (c • ψ) = c * qH φ ψ) →
      (∀ φ : V, ‖φ - ⟪g, φ⟫_ℂ • g‖ ^ 2 ≤ (qH φ φ).re) →
      H ⟨g, hgDom⟩ = 0 →
      (∀ (φ : V) (ψ : DomH), qH φ ψ.1 = ⟪φ, H ψ⟫_ℂ) →
      (∀ φ ψ : V, ⟪X φ, ψ⟫_ℂ = ⟪φ, X ψ⟫_ℂ) →
      ⟪g, X g⟫_ℂ = 0 →
      (∀ (ψ₁ ψ₂ : DomH) (p q : ℕ), 1 ≤ p + q →
        qH ((X ^ p) ψ₁.1) ((X ^ q) ψ₂.1) =
          ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪(X ^ (p + q)) ψ₁.1, H ψ₂⟫_ℂ +
          ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪H ψ₁, (X ^ (p + q)) ψ₂.1⟫_ℂ +
          (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) * ⟪(X ^ (p - 1)) ψ₁.1, (X ^ (q - 1)) ψ₂.1⟫_ℂ) →
      (∀ (ω : ℝ), |ω| < 1 → ∀ v : V, ⟪g, res ω v⟫_ℂ = 0) →
      (∀ (ω : ℝ) (hω : |ω| < 1) (v : V),
        H ⟨res ω v, hresDom ω hω v⟩ - (ω : ℂ) • res ω v = v - ⟪g, v⟫_ℂ • g) →
      (∀ (ω : ℝ), |ω| < 1 → ∀ u v : V, ⟪res ω u, v⟫_ℂ = ⟪u, res ω v⟫_ℂ) →
      let Q : V → V := fun v => v - ⟪g, v⟫_ℂ • g
      let R : V →ₗ[ℂ] V := res 0
      let x : V := X g
      let y : V := R x
      let u : V := Q (X y)
      let t : ℝ := (⟪x, y⟫_ℂ).re
      let βraw : ℝ := (⟪y, X y⟫_ℂ).re
      let βint : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4) * βraw
      let γint : ℝ := (⟪u, R u⟫_ℂ).re - t * ‖y‖ ^ 2
      (|βraw| ≤ 271269601583 / 800000000000 ∧
       |βint| < 772952 / 1000000 ∧
       -(24 / 100 : ℝ) ≤ γint ∧
       γint ≤ ((1 + Real.sqrt 3) / 2) ^ 2) ∧
      (∀ (uRS : ℕ → V) (eRS : ℕ → ℂ),
        uRS 0 = g →
        (∀ j : ℕ, eRS (j + 1) = -⟪x, uRS j⟫_ℂ) →
        (∀ j : ℕ, uRS (j + 1) =
          R (X (uRS j) + ∑ k : Fin (j + 1), eRS (k.1 + 1) • uRS (j - k.1))) →
        eRS 1 = 0 ∧ eRS 2 = -(t : ℂ) ∧ eRS 3 = -(βraw : ℂ) ∧ eRS 4 = -(γint : ℂ) ∧
        ∀ n : ℕ, 2 ≤ n → ‖eRS n‖ ≤ (180 * Real.exp 1) ^ n * (Nat.factorial n : ℝ)) ∧
      (let dispU : ℝ → ℝ := fun ω =>
         (1 + Real.sqrt (1 + (2 + max (-ω) 0) / (1 - ω))) / (2 * (1 - ω))
       (∀ ω : ℝ, |ω| < 1 →
         (⟪x, res ω x + res (-ω) x⟫_ℂ).re ≤ 1 / (1 - ω ^ 2) ∧
         ‖Q (X (res ω x))‖ ≤ dispU ω) ∧
       (∀ ω₁ ω₂ : ℝ, |ω₁| < 1 → |ω₂| < 1 →
         ‖⟪res ω₁ x, Q (X (res ω₂ x))⟫_ℂ‖ ≤ dispU ω₂ / (Real.sqrt 2 * (1 - ω₁))) ∧
       (∀ ω₁ ω₂ ω₃ : ℝ, |ω₁| < 1 → |ω₂| < 1 → |ω₃| < 1 →
         ‖⟪Q (X (res ω₁ x)), res ω₂ (Q (X (res ω₃ x)))⟫_ℂ‖ ≤
           dispU ω₁ * dispU ω₃ / (1 - ω₂)))) ∧
    -- (2) Non-vacuity: concrete infinite-dimensional Fock-space harmonic oscillator witness
    (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (g : V) (qH : V → V → ℂ) (DomH : Submodule ℂ V) (H : DomH →ₗ[ℂ] V)
      (X : V →ₗ[ℂ] V) (res : ℝ → V →ₗ[ℂ] V) (hgDom : g ∈ DomH)
      (hresDom : ∀ (ω : ℝ), |ω| < 1 → ∀ v : V, res ω v ∈ DomH),
      Infinite V ∧
      ‖g‖ = 1 ∧
      (∀ φ ψ : V, starRingEnd ℂ (qH φ ψ) = qH ψ φ) ∧
      (∀ φ ψ₁ ψ₂ : V, qH φ (ψ₁ + ψ₂) = qH φ ψ₁ + qH φ ψ₂) ∧
      (∀ φ (c : ℂ) (ψ : V), qH φ (c • ψ) = c * qH φ ψ) ∧
      (∀ φ : V, ‖φ - ⟪g, φ⟫_ℂ • g‖ ^ 2 ≤ (qH φ φ).re) ∧
      H ⟨g, hgDom⟩ = 0 ∧
      (∀ (φ : V) (ψ : DomH), qH φ ψ.1 = ⟪φ, H ψ⟫_ℂ) ∧
      (∀ φ ψ : V, ⟪X φ, ψ⟫_ℂ = ⟪φ, X ψ⟫_ℂ) ∧
      ⟪g, X g⟫_ℂ = 0 ∧
      (∀ (ψ₁ ψ₂ : DomH) (p q : ℕ), 1 ≤ p + q →
        qH ((X ^ p) ψ₁.1) ((X ^ q) ψ₂.1) =
          ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪(X ^ (p + q)) ψ₁.1, H ψ₂⟫_ℂ +
          ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪H ψ₁, (X ^ (p + q)) ψ₂.1⟫_ℂ +
          (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) * ⟪(X ^ (p - 1)) ψ₁.1, (X ^ (q - 1)) ψ₂.1⟫_ℂ) ∧
      (∀ (ω : ℝ), |ω| < 1 → ∀ v : V, ⟪g, res ω v⟫_ℂ = 0) ∧
      (∀ (ω : ℝ) (hω : |ω| < 1) (v : V),
        H ⟨res ω v, hresDom ω hω v⟩ - (ω : ℂ) • res ω v = v - ⟪g, v⟫_ℂ • g) ∧
      (∀ (ω : ℝ), |ω| < 1 → ∀ u v : V, ⟪res ω u, v⟫_ℂ = ⟪u, res ω v⟫_ℂ) ∧
      let x : V := X g
      let y : V := res 0 x
      let u : V := X y - ⟪g, X y⟫_ℂ • g
      ‖x‖ ^ 2 = 1 / 2 ∧
      (⟪x, y⟫_ℂ).re = 1 / 2 ∧
      ‖y‖ ^ 2 = 1 / 2 ∧
      (⟪y, X y⟫_ℂ).re = 0 ∧
      (⟪u, res 0 u⟫_ℂ).re - (⟪x, y⟫_ℂ).re * ‖y‖ ^ 2 = 0 ∧
      ∀ ω : ℝ, |ω| < 1 →
        (⟪x, res ω x + res (-ω) x⟫_ℂ).re = 1 / (1 - ω ^ 2)) ∧
    -- (3) Theorem 3.2: half-line Robin Hamiltonian continuum ground state & Riccati factorial lower bound
    (let κ : ℝ := Real.sqrt 2
     let g : ℝ → ℝ := fun x => Real.sqrt (2 * κ) * Real.exp (-κ * x)
     (∀ x : ℝ, HasDerivAt g (-κ * g x) x) ∧
     (∫ x in Set.Ioi (0 : ℝ), g x ^ 2) = 1 ∧
     (∫ x in Set.Ioi (0 : ℝ), x * g x ^ 2) = 1 / (2 * κ) ∧
     (∃ (b : ℕ → Polynomial ℝ) (e : ℕ → ℝ),
       b 1 = Polynomial.C (1 / κ) * Polynomial.X ∧
       (∀ n : ℕ, 2 ≤ n →
         (b n).eval 0 = 0 ∧
         Polynomial.derivative (b n) - Polynomial.C (2 * κ) * b n =
           -(∑ j : Fin (n - 1), b (j.1 + 1) * b (n - (j.1 + 1))) + Polynomial.C (2 * e n)) ∧
       (∀ n : ℕ, 2 ≤ n → (1 / (8 * Real.sqrt 2)) ^ n * (Nat.factorial n : ℝ) ≤ e n) ∧
       e 2 = 1 / 16 ∧ e 3 = 5 / (64 * Real.sqrt 2)) ∧
     (∀ (b : ℕ → Polynomial ℝ) (e : ℕ → ℝ),
       b 1 = Polynomial.C (1 / κ) * Polynomial.X →
       (∀ n : ℕ, 2 ≤ n →
         (b n).eval 0 = 0 ∧
         Polynomial.derivative (b n) - Polynomial.C (2 * κ) * b n =
           -(∑ j : Fin (n - 1), b (j.1 + 1) * b (n - (j.1 + 1))) + Polynomial.C (2 * e n)) →
       (∀ n : ℕ, 2 ≤ n → (1 / (8 * Real.sqrt 2)) ^ n * (Nat.factorial n : ℝ) ≤ e n) ∧
       e 2 = 1 / 16 ∧ e 3 = 5 / (64 * Real.sqrt 2))) ∧
    -- (4) Lemma 5.1: weighted complex-disk outer secant relaxation for arbitrary magnetic fields
    (∀ (n : ℕ) (S : Finset (Fin n)) (μ : Fin n → ℂ) (c ω r : Fin n → ℝ),
      (∀ a ∈ S, 0 < ω a ∧ ‖μ a - (c a : ℂ)‖ ≤ r a) →
      (∀ a : Fin n, a ∉ S → μ a = 0 ∧ c a = 0) →
      ∀ v : Fin n → ℝ,
        ‖∑ a : Fin n, (v a : ℂ) * μ a‖ ^ 2 ≤
          2 * (∑ a : Fin n, v a * c a) * (∑ a : Fin n, v a * (μ a).re) -
          (∑ a : Fin n, v a * c a) ^ 2 +
          (∑ a ∈ S, ω a) * (∑ a ∈ S, v a ^ 2 * r a ^ 2 / ω a)) ∧
    -- (5) Theorem 7.1 & Corollary 7.2: Kellogg–Banach symmetric multilinear polarization on ℝ^d
    --     and 3D solution-phase isotropic observables
    ((∀ (d m : ℕ), 1 ≤ d → 1 ≤ m →
       ∀ (T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ),
       (∀ (σ : Equiv.Perm (Fin m)) (u : Fin m → EuclideanSpace ℝ (Fin d)), T (u ∘ σ) = T u) →
       ∀ M : ℝ, (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → |T (fun _ => u)| ≤ M) →
       ∀ u : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖u i‖ = 1) → |T u| ≤ M) ∧
     (∀ (β : MultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ)
        (γ : MultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ)
        (Bstar Gminus Gplus : ℝ),
       (∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → EuclideanSpace ℝ (Fin 3)), β (u ∘ σ) = β u) →
       (∀ (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → EuclideanSpace ℝ (Fin 3)), γ (u ∘ σ) = γ u) →
       0 ≤ Bstar →
       (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → |β ![u, u, u]| ≤ Bstar) →
       (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
         -Gminus ≤ γ ![u, u, u, u] ∧ γ ![u, u, u, u] ≤ Gplus) →
       let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i (1 : ℝ)
       let isoγ : ℝ := (1 / 5 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, γ ![e i, e i, e j, e j]
       let efishβ : EuclideanSpace ℝ (Fin 3) :=
         WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, β ![e i, e j, e j]);
       (-Gminus) ≤ isoγ ∧ isoγ ≤ Gplus ∧ ‖efishβ‖ ≤ (5 / 2 : ℝ) * Bstar)) := by
  sorry

end KuzykLimitsTarget
