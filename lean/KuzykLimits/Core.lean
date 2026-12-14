/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions for `KuzykLimits`

Shared definitions for the Lean 4 formalization of
*Kuzyk's (2000) Fundamental Hyperpolarizability Limits Hold Strictly Without the Three-Level Ansatz*
(`v1.02`):

- `AdmissibleFormSystem`: gapped local magnetic Schrödinger form system (Definition 2.1 &
  Theorem 2.4 form-level TRK algebra);
- `rsState`, `rsCoeff`: formal Rayleigh--Schrödinger Stark perturbation recursion (Eq. (3.1));
- `robinPoly`, `robinCoeff`, `robinEnergy`: exact Riccati polynomial recursion for the gapped
  half-line Robin Hamiltonian (Theorem 3.2);
- `betaRawCap`, `certYG`, `certYD`, `certLambda`: explicit single-cell 5-vector rational dual
  certificate proving `|β_int| < 0.772952 < 1` (Appendix B);
- `dyadicSubcellCount`: adaptive 64-grid physical cell count (`768` subcells, Section 5.2);
- `IsSymmetricMultilinear`, `isoGamma`, `efishBetaVec`: symmetric static hyperpolarizability
  tensors and 3D solution-phase orientational averages (Section 7);
- `dispBoundU`: unconditional off-resonant finite-frequency envelope (Eq. (7.3)).
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

/-! ## 1. Form-Level Admissible Gapped Local Schrödinger Class (Section 2) -/

/-- An admissible gapped local magnetic Schrödinger form system `(H, X)` in scaled units
`ℏ = m_e = e = E_{10} = 1`, `E_0 = 0` (Definition 2.1 & Theorem 2.4).
The quadratic form `qH` is conjugate-linear in its first argument and linear in its second,
matching Mathlib's `⟪·, ·⟫_ℂ` and Definition 2.1 of the paper. No `X^p ψ ∈ DomH` assumption
is made: the exact form-level TRK identity holds on `DomH` at arbitrary polynomial degree. -/
structure AdmissibleFormSystem where
  V : Type
  [instNormed : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℂ V]
  /-- Normalized ground state `g = |0⟩` with `‖g‖ = 1`. -/
  g : V
  g_norm : ‖g‖ = 1
  /-- Closed Hermitian nonnegative quadratic form `q_H(φ, ψ)` (conjugate-linear in slot 1). -/
  qH : V → V → ℂ
  qH_conj_symm : ∀ φ ψ : V, starRingEnd ℂ (qH φ ψ) = qH ψ φ
  qH_add_right : ∀ φ ψ₁ ψ₂ : V, qH φ (ψ₁ + ψ₂) = qH φ ψ₁ + qH φ ψ₂
  qH_smul_right : ∀ φ (c : ℂ) (ψ : V), qH φ (c • ψ) = c * qH φ ψ
  /-- Spectral gap `E_{10} = 1`: `q_H(φ, φ) ≥ ‖Q φ‖²` where `Q φ = φ - ⟪g, φ⟫ g`. -/
  qH_gap : ∀ φ : V, ‖φ - ⟪g, φ⟫_ℂ • g‖ ^ 2 ≤ (qH φ φ).re
  /-- Operator domain `Dom(H) ⊆ Q(H)` and Hamiltonian `H : Dom(H) → V`. -/
  DomH : Submodule ℂ V
  H : DomH →ₗ[ℂ] V
  g_mem_DomH : g ∈ DomH
  H_g : H ⟨g, g_mem_DomH⟩ = 0
  /-- Kato's First Representation Theorem: `q_H(φ, ψ) = ⟪φ, H ψ⟫` for `φ ∈ Q(H), ψ ∈ Dom(H)`. -/
  qH_eq_inner_H : ∀ (φ : V) (ψ : DomH), qH φ ψ.1 = ⟪φ, H ψ⟫_ℂ
  /-- Centered self-adjoint dipole operator `X` on the Dalgarno--Lewis word space. -/
  X : V →ₗ[ℂ] V
  X_symm : ∀ φ ψ : V, ⟪X φ, ψ⟫_ℂ = ⟪φ, X ψ⟫_ℂ
  X_centered : ⟪g, X g⟫_ℂ = 0
  /-- Arbitrary-degree form-level magnetic TRK identity (Eq. (2.3)):
  for all `ψ₁, ψ₂ ∈ Dom(H)` and `p + q ≥ 1`,
  `q_H(X^p ψ₁, X^q ψ₂) = (p/(p+q)) ⟪X^{p+q} ψ₁, H ψ₂⟫ + (q/(p+q)) ⟪H ψ₁, X^{p+q} ψ₂⟫
    + (1/2) p q ⟪X^{p-1} ψ₁, X^{q-1} ψ₂⟫`. -/
  trk_form : ∀ (ψ₁ ψ₂ : DomH) (p q : ℕ), 1 ≤ p + q →
    qH ((X ^ p) ψ₁.1) ((X ^ q) ψ₂.1) =
      ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪(X ^ (p + q)) ψ₁.1, H ψ₂⟫_ℂ +
      ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪H ψ₁, (X ^ (p + q)) ψ₂.1⟫_ℂ +
      (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) * ⟪(X ^ (p - 1)) ψ₁.1, (X ^ (q - 1)) ψ₂.1⟫_ℂ
  /-- Sub-resonant reduced resolvent family `R(ω) = (H - ω)^{-1} Q` for `|ω| < 1`. -/
  res : ℝ → V →ₗ[ℂ] V
  res_mem_DomH : ∀ (ω : ℝ), |ω| < 1 → ∀ v : V, res ω v ∈ DomH
  res_ortho_g : ∀ (ω : ℝ), |ω| < 1 → ∀ v : V, ⟪g, res ω v⟫_ℂ = 0
  H_res : ∀ (ω : ℝ) (hω : |ω| < 1) (v : V),
    H ⟨res ω v, res_mem_DomH ω hω v⟩ - (ω : ℂ) • res ω v = v - ⟪g, v⟫_ℂ • g
  res_symm : ∀ (ω : ℝ), |ω| < 1 → ∀ u v : V, ⟪res ω u, v⟫_ℂ = ⟪u, res ω v⟫_ℂ

attribute [instance] AdmissibleFormSystem.instNormed AdmissibleFormSystem.instInner

namespace AdmissibleFormSystem

noncomputable section

/-- Orthogonal projection `Q = I - |g⟩⟨g|` onto the excited subspace `g^⊥`. -/
def Q (S : AdmissibleFormSystem) (v : S.V) : S.V :=
  v - ⟪S.g, v⟫_ℂ • S.g

/-- Static reduced resolvent `R = H^{-1} Q = res 0`. -/
def R (S : AdmissibleFormSystem) : S.V →ₗ[ℂ] S.V :=
  S.res 0

/-- Ground-state gap defect form `D(φ, ψ) = q_H(φ, ψ) - ⟪Q φ, Q ψ⟫ ≥ 0`. -/
def gapForm (S : AdmissibleFormSystem) (φ ψ : S.V) : ℂ :=
  S.qH φ ψ - ⟪S.Q φ, S.Q ψ⟫_ℂ

/-- First dipole state `x = X g`. -/
def x (S : AdmissibleFormSystem) : S.V := S.X S.g

/-- First Dalgarno--Lewis response state `y = R X g`. -/
def y (S : AdmissibleFormSystem) : S.V := S.R S.x

/-- Projected second-order source `u = Q X y`. -/
def u (S : AdmissibleFormSystem) : S.V := S.Q (S.X S.y)

/-- Projected second dipole state `v = Q X² g`. -/
def v (S : AdmissibleFormSystem) : S.V := S.Q (S.X S.x)

/-- Second-order Dalgarno--Lewis response state `z = R Q X y`. -/
def z (S : AdmissibleFormSystem) : S.V := S.R S.u

/-- Ground dipole variance `m = ‖X g‖²`. -/
def m (S : AdmissibleFormSystem) : ℝ := ‖S.x‖ ^ 2

/-- Half-polarizability `t = Re ⟪x, y⟫`. -/
def t (S : AdmissibleFormSystem) : ℝ := (⟪S.x, S.y⟫_ℂ).re

/-- Squared response norm `l = ‖y‖²`. -/
def l (S : AdmissibleFormSystem) : ℝ := ‖S.y‖ ^ 2

/-- Intrinsic static polarizability `α_int = 2 t`. -/
def alphaInt (S : AdmissibleFormSystem) : ℝ := 2 * S.t

/-- Raw static first hyperpolarizability `β_raw = Re ⟪y, X y⟫`. -/
def betaRaw (S : AdmissibleFormSystem) : ℝ := (⟪S.y, S.X S.y⟫_ℂ).re

/-- Intrinsic static first hyperpolarizability `β_int = 3^{3/4} β_raw`. -/
noncomputable def betaInt (S : AdmissibleFormSystem) : ℝ :=
  (3 : ℝ) ^ ((3 : ℝ) / 4) * S.betaRaw

/-- Intrinsic static second hyperpolarizability `γ_int = Re ⟪u, R u⟫ - t l`. -/
def gammaInt (S : AdmissibleFormSystem) : ℝ :=
  (⟪S.u, S.R S.u⟫_ℂ).re - S.t * S.l

/-- Dynamic response state `y_ω = R(ω) X g`. -/
def yOmega (S : AdmissibleFormSystem) (ω : ℝ) : S.V :=
  S.res ω S.x

/-- Projected dynamic dipole state `u_ω = Q X y_ω`. -/
def uOmega (S : AdmissibleFormSystem) (ω : ℝ) : S.V :=
  S.Q (S.X (S.yOmega ω))

/-- Dynamic half-polarizability `t_ω = Re ⟪x, y_ω⟫`. -/
def tOmega (S : AdmissibleFormSystem) (ω : ℝ) : ℝ :=
  (⟪S.x, S.yOmega ω⟫_ℂ).re

/-- Dynamic polarizability `α(ω) = Re ⟪x, (R(ω) + R(-ω)) x⟫`. -/
def alphaDyn (S : AdmissibleFormSystem) (ω : ℝ) : ℝ :=
  (⟪S.x, S.yOmega ω + S.yOmega (-ω)⟫_ℂ).re

end

end AdmissibleFormSystem

/-! ## 2. Formal Rayleigh--Schrödinger Stark Recursion (Section 3, Eq. (3.1)) -/

/-- Formal Rayleigh--Schrödinger perturbation states `u_j` (`u_0 = g`, `⟨g, u_j⟩ = δ_{j0}`). -/
noncomputable def rsState (S : AdmissibleFormSystem) : ℕ → S.V
  | 0 => S.g
  | j + 1 =>
    let uPrev := rsState S j
    S.R (S.X uPrev + ∑ k : Fin (j + 1),
      (-⟪S.x, rsState S k.1⟫_ℂ) • rsState S (j - k.1))

/-- Formal Rayleigh--Schrödinger Stark energy coefficients `e_j = -⟪X g, u_{j-1}⟫` (`j ≥ 1`). -/
noncomputable def rsCoeff (S : AdmissibleFormSystem) : ℕ → ℂ
  | 0 => 0
  | j + 1 => -⟪S.x, rsState S j⟫_ℂ

/-! ## 3. Gapped Half-Line Robin Riccati Recursion (Theorem 3.2) -/

/-- Robin boundary parameter `κ = √2`. -/
noncomputable def robinKappa : ℝ := Real.sqrt 2

/-- Polynomial Riccati solutions `b_n(x) = ∑_{q=1}^n B_{n,q} x^q` for the half-line Robin
Hamiltonian `H_raw = -1/2 d²/dx²` with `ψ'(0) = -√2 ψ(0)` (Theorem 3.2). -/
noncomputable def robinPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.C (1 / robinKappa) * Polynomial.X
  | n + 2 =>
    let m := n + 2
    let Sn : Polynomial ℝ :=
      ∑ j : Fin (n + 1), robinPoly (j.1 + 1) * robinPoly (m - (j.1 + 1))
    ∑ q ∈ Finset.Icc 1 m,
      Polynomial.C
        (∑ r ∈ Finset.range (m + 1 - q),
          ((Nat.factorial (q + r) : ℝ) /
            ((Nat.factorial q : ℝ) * (2 * robinKappa) ^ (r + 1))) *
          Sn.coeff (q + r)) *
      Polynomial.X ^ q

/-- Riccati coefficient `B_{n, q} = [x^q] b_n(x)`. -/
noncomputable def robinCoeff (n q : ℕ) : ℝ :=
  (robinPoly n).coeff q

/-- Magnitude `|e_n| = (-1)^{n+1} a_n = B_{n, 1} / 2` of the `n`-th Robin Stark energy coefficient. -/
noncomputable def robinEnergy (n : ℕ) : ℝ :=
  robinCoeff n 1 / 2

/-! ## 4. Appendix B Single-Cell 5-Vector Rational Dual Certificate -/

/-- Exact rational raw cap `271269601583 / 800000000000` (`3^{3/4} · cap < 0.772952 < 1`). -/
def betaRawCap : ℚ := 271269601583 / 800000000000

/-- Exact `5 × 5` symmetric rational dual matrix `Y_G` of Appendix B (paired with `G_0` on
`(g, X g, X² g, y, X y)`). -/
def certYG : Matrix (Fin 5) (Fin 5) ℚ :=
  !![  461124739 / 25000000000,   -13593903189 / 100000000000, -10030035691 / 400000000000,   492608127 / 2500000000,   -11935722441 / 400000000000;
     -13593903189 / 100000000000,  50121015193 / 50000000000,    7396114117 / 40000000000,  -72649547493 / 50000000000,   22003417507 / 100000000000;
     -10030035691 / 400000000000,   7396114117 / 40000000000,   10235117861 / 300000000000, -26801614487 / 100000000000,   8117384569 / 200000000000;
        492608127 / 2500000000,   -72649547493 / 50000000000,  -26801614487 / 100000000000, 421223272707 / 200000000000, -31893896077 / 100000000000;
     -11935722441 / 400000000000,  22003417507 / 100000000000,   8117384569 / 200000000000, -31893896077 / 100000000000,   4830882067 / 100000000000]

/-- Exact `4 × 4` symmetric rational dual matrix `Y_D` of Appendix B (paired with `M_sec` on
`(X g, X² g, y, X y)`). -/
def certYD : Matrix (Fin 4) (Fin 4) ℚ :=
  !![  63635587833 / 100000000000,  1311472313 / 5000000000,   -2029318747 / 6250000000,    11137491951 / 100000000000;
        1311472313 / 5000000000,   12043883711 / 100000000000,   135650937 / 6250000000,     3237066659 / 50000000000;
       -2029318747 / 6250000000,     135650937 / 6250000000,  213027077387 / 100000000000,  18106103923 / 100000000000;
       11137491951 / 100000000000,  3237066659 / 50000000000,  18106103923 / 100000000000,   4830882067 / 100000000000]

/-- Nonnegative rational scalar cut multipliers `λ = (λ₁, λ₂, λ₃, λ₄)` of Appendix B. -/
def certLambda : Fin 4 → ℚ :=
  ![500259 / 50000000000, 1000573 / 100000000000, 500629 / 50000000000, 1001 / 100000000]

/-- Number of physical dyadic subcells at resolution `G` covering `{0 ≤ m ≤ 1/2, 2 m² ≤ t ≤ m}`
(Section 5.2: `dyadicSubcellCount 64 = 768`). -/
def dyadicSubcellCount (G : ℕ) : ℕ :=
  ∑ i ∈ Finset.range G, (i + 1 - i ^ 2 / G)

/-! ## 5. Symmetric Multilinear Tensors and 3D Solution-Phase Averages (Section 7) -/

/-- Total symmetry of an `m`-multilinear real form on `ℝ^d`. -/
def IsSymmetricMultilinear {d m : ℕ}
    (T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (u : Fin m → EuclideanSpace ℝ (Fin d)), T (u ∘ σ) = T u

/-- Standard basis vector `e_i` of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBasisVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

/-- 3D orientational average `γ̄ = (1/5) ∑_{i,j=1}^3 γ_{iijj}` (Corollary 7.2). -/
noncomputable def isoGamma
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ) : ℝ :=
  (1 / 5 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    γ ![stdBasisVec i, stdBasisVec i, stdBasisVec j, stdBasisVec j]

/-- 3D EFISH vector hyperpolarizability `β_i^{vec} = ∑_{j=1}^3 β_{ijj}` (Corollary 7.2). -/
noncomputable def efishBetaVec
    (β : MultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    ∑ j : Fin 3, β ![stdBasisVec i, stdBasisVec j, stdBasisVec j])

/-! ## 6. Off-Resonant Finite-Frequency Envelope (Theorem 7.3, Eq. (7.3)) -/

/-- Explicit upper bound on `‖u_ω‖ = ‖Q X y_ω‖` at sub-resonant frequency `ω ∈ (-1, 1)`. -/
noncomputable def dispBoundU (ω : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + (2 + max (-ω) 0) / (1 - ω))) / (2 * (1 - ω))

end KuzykLimits
