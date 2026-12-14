/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
import KuzykLimits

/-!
# Solution Module for `KuzykLimitsTarget`

Complete proof of `KuzykLimitsTarget.kuzyk_hyperpolarizability_limits_core` from the unconditional
pure-Mathlib `KuzykLimits` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace KuzykLimitsTarget

open scoped InnerProductSpace BigOperators

private lemma riccati_poly_unique {κ : ℝ} (hκ : κ ≠ 0) (r : Polynomial ℝ) (d : ℝ)
    (hr0 : r.eval 0 = 0)
    (hode : Polynomial.derivative r - Polynomial.C (2 * κ) * r = Polynomial.C d) :
    r = 0 ∧ d = 0 := by
  have hr : r = 0 := by
    by_contra hne
    by_cases hdeg : r.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [hC, Polynomial.eval_C] at hr0
      exact hne (by rw [hC, hr0, map_zero])
    · have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff r.natDegree) hode
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C] at hcoeff
      have hderiv : (Polynomial.derivative r).coeff r.natDegree = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_derivative_lt hdeg)
      simp only [hdeg, ↓reduceIte, hderiv, zero_sub] at hcoeff
      have h2κ : (2 * κ) ≠ 0 := mul_ne_zero two_ne_zero hκ
      have hlc : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      exact mul_ne_zero h2κ hlc (neg_eq_zero.mp hcoeff)
  refine ⟨hr, ?_⟩
  rw [hr, map_zero, mul_zero, sub_zero] at hode
  exact Polynomial.C_injective (by simpa using hode.symm)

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
  refine ⟨?_, ?_, ?_, KuzykLimits.lem_5_1_weighted_complex_disk_secant, ?_⟩
  · intro V _ _ g qH DomH H X res hgDom hresDom hg hconj hadd hsmul hgap hHg hqH hXsym hXcent htrk
      hresO hHres hresS
    let S : KuzykLimits.AdmissibleFormSystem :=
      { V := V
        g := g
        g_norm := hg
        qH := qH
        qH_conj_symm := hconj
        qH_add_right := hadd
        qH_smul_right := hsmul
        qH_gap := hgap
        DomH := DomH
        H := H
        g_mem_DomH := hgDom
        H_g := hHg
        qH_eq_inner_H := hqH
        X := X
        X_symm := hXsym
        X_centered := hXcent
        trk_form := htrk
        res := res
        res_mem_DomH := hresDom
        res_ortho_g := hresO
        H_res := hHres
        res_symm := hresS }
    refine ⟨?_, ?_, ?_⟩
    · have hβ := KuzykLimits.app_b_single_cell_rational_beta_bound.2.2.2.2 S
      have hγlo := KuzykLimits.thm_4_2_six_line_negative_gamma_gap S
      have hγhi := (KuzykLimits.thm_4_1_zero_sdp_finiteness S).2.2.2.1
      refine ⟨?_, hβ.2, hγlo, hγhi⟩
      simpa [S, KuzykLimits.betaRawCap, KuzykLimits.AdmissibleFormSystem.betaRaw,
        KuzykLimits.AdmissibleFormSystem.y, KuzykLimits.AdmissibleFormSystem.x,
        KuzykLimits.AdmissibleFormSystem.R] using hβ.1
    · intro uRS eRS hu0 he hu
      have huEq : ∀ j : ℕ, uRS j = KuzykLimits.rsState S j := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          cases j with
          | zero =>
            rw [KuzykLimits.rsState]
            exact hu0
          | succ m =>
            rw [hu m, KuzykLimits.rsState.eq_2]
            have hprev : uRS m = KuzykLimits.rsState S m := ih m (Nat.lt_succ_self m)
            rw [hprev]
            show S.R (S.X (KuzykLimits.rsState S m) + ∑ k : Fin (m + 1), eRS (k.1 + 1) • uRS (m - k.1)) =
              S.R (S.X (KuzykLimits.rsState S m) +
                ∑ k : Fin (m + 1), (-⟪S.x, KuzykLimits.rsState S k.1⟫_ℂ) • KuzykLimits.rsState S (m - k.1))
            apply congrArg S.R
            apply congrArg (S.X (KuzykLimits.rsState S m) + ·)
            refine Finset.sum_congr rfl ?_
            intro k _
            have hk : k.1 < m + 1 := k.2
            have hmk : m - k.1 < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m k.1)
            rw [he k.1, ih k.1 hk, ih (m - k.1) hmk]
            rfl
      have heEq : ∀ j : ℕ, eRS (j + 1) = KuzykLimits.rsCoeff S (j + 1) := by
        intro j
        rw [he j, huEq j, KuzykLimits.rsCoeff]
        rfl
      have hGev := KuzykLimits.thm_3_1_all_order_gevrey1_stark_bounds S
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [heEq 0]; exact hGev.1
      · rw [heEq 1, hGev.2.1]
        have hα : S.alphaInt / 2 = S.t := by unfold KuzykLimits.AdmissibleFormSystem.alphaInt; ring
        rw [hα]; rfl
      · rw [heEq 2]; exact hGev.2.2.1
      · rw [heEq 3]; exact hGev.2.2.2.1
      · intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [heEq m]
        exact hGev.2.2.2.2 (m + 1) hn
    · have hD := KuzykLimits.thm_7_3_off_resonant_dispersion_bounds
      refine ⟨?_, ?_, ?_⟩
      · intro ω hω
        have h := hD.1 S ω hω
        exact ⟨h.1, h.2.2.2⟩
      · intro ω₁ ω₂ hω₁ hω₂
        exact hD.2.1 S ω₁ ω₂ hω₁ hω₂
      · intro ω₁ ω₂ ω₃ hω₁ hω₂ hω₃
        exact (hD.2.2.1 S ω₁ ω₂ ω₃ hω₁ hω₂ hω₃).1
  · obtain ⟨S, hInf, hm, ht, hl, hβint, hγint, hα⟩ :=
      KuzykLimits.nv_harmonic_oscillator_admissible_witness
    have hβraw : S.betaRaw = 0 := by
      unfold KuzykLimits.AdmissibleFormSystem.betaInt at hβint
      have hpos : (0 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      exact (mul_eq_zero.mp hβint).resolve_left (ne_of_gt hpos)
    exact ⟨S.V, S.instNormed, S.instInner, S.g, S.qH, S.DomH, S.H, S.X, S.res, S.g_mem_DomH,
      S.res_mem_DomH, hInf, S.g_norm, S.qH_conj_symm, S.qH_add_right, S.qH_smul_right, S.qH_gap,
      S.H_g, S.qH_eq_inner_H, S.X_symm, S.X_centered, S.trk_form, S.res_ortho_g, S.H_res,
      S.res_symm, hm, ht, hl, hβraw, hγint, hα⟩
  · have hR := KuzykLimits.thm_3_2_half_line_robin_factorial_lower_bound
    have hκne : KuzykLimits.robinKappa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hrob1 : KuzykLimits.robinPoly 1 = Polynomial.C (1 / Real.sqrt 2) * Polynomial.X := by
      rw [KuzykLimits.robinPoly.eq_2, KuzykLimits.robinKappa]
    refine ⟨hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
    · exact ⟨KuzykLimits.robinPoly, KuzykLimits.robinEnergy, hrob1, hR.1, hR.2.2.2.1, hR.2.2.2.2.1,
        hR.2.2.2.2.2.1⟩
    · intro b e hb1 hode
      have hEq : ∀ n : ℕ, 1 ≤ n →
          b n = KuzykLimits.robinPoly n ∧ (2 ≤ n → e n = KuzykLimits.robinEnergy n) := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro hn1
          by_cases h1 : n = 1
          · subst h1
            exact ⟨hb1.trans hrob1.symm, by omega⟩
          · have hn2 : 2 ≤ n := by omega
            have hsum :
                (∑ j : Fin (n - 1), b (j.1 + 1) * b (n - (j.1 + 1))) =
                (∑ j : Fin (n - 1),
                  KuzykLimits.robinPoly (j.1 + 1) * KuzykLimits.robinPoly (n - (j.1 + 1))) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              have hj1 : j.1 + 1 < n := by omega
              have hj2 : n - (j.1 + 1) < n := by omega
              rw [(ih (j.1 + 1) hj1 (by omega)).1, (ih (n - (j.1 + 1)) hj2 (by omega)).1]
            have h1' := (hode n hn2).1
            have h2' := (hode n hn2).2
            have hr1 := (hR.1 n hn2).1
            have hr2 := (hR.1 n hn2).2
            have hdiff0 : (b n - KuzykLimits.robinPoly n).eval 0 = 0 := by
              simp [Polynomial.eval_sub, h1', hr1]
            have hdiffOde :
                Polynomial.derivative (b n - KuzykLimits.robinPoly n) -
                  Polynomial.C (2 * KuzykLimits.robinKappa) * (b n - KuzykLimits.robinPoly n) =
                Polynomial.C (2 * (e n - KuzykLimits.robinEnergy n)) := by
              have := congrArg₂ (· - ·) h2' hr2
              rw [hsum] at this
              have hL :
                  Polynomial.derivative (b n - KuzykLimits.robinPoly n) -
                    Polynomial.C (2 * KuzykLimits.robinKappa) * (b n - KuzykLimits.robinPoly n) =
                  (Polynomial.derivative (b n) - Polynomial.C (2 * KuzykLimits.robinKappa) * b n) -
                    (Polynomial.derivative (KuzykLimits.robinPoly n) -
                      Polynomial.C (2 * KuzykLimits.robinKappa) * KuzykLimits.robinPoly n) := by
                rw [map_sub]; ring
              rw [hL]
              change (Polynomial.derivative (b n) - Polynomial.C (2 * Real.sqrt 2) * b n) -
                (Polynomial.derivative (KuzykLimits.robinPoly n) -
                  Polynomial.C (2 * KuzykLimits.robinKappa) * KuzykLimits.robinPoly n) = _
              rw [this]
              have hR' :
                  (-(∑ j : Fin (n - 1),
                      KuzykLimits.robinPoly (j.1 + 1) * KuzykLimits.robinPoly (n - (j.1 + 1))) +
                    Polynomial.C (2 * e n)) -
                  (-(∑ j : Fin (n - 1),
                      KuzykLimits.robinPoly (j.1 + 1) * KuzykLimits.robinPoly (n - (j.1 + 1))) +
                    Polynomial.C (2 * KuzykLimits.robinEnergy n)) =
                  Polynomial.C (2 * (e n - KuzykLimits.robinEnergy n)) := by
                have hcancel : ∀ x y z : Polynomial ℝ, (-x + y) - (-x + z) = y - z := fun _ _ _ => by ring
                rw [hcancel, ← map_sub]
                congr 1; ring
              exact hR'
            have ⟨hsub0, hed0⟩ := riccati_poly_unique hκne _ _ hdiff0 hdiffOde
            refine ⟨sub_eq_zero.mp hsub0, fun _ => ?_⟩
            linarith
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        rw [(hEq n (by omega)).2 hn]
        exact hR.2.2.2.1 n hn
      · rw [(hEq 2 (by omega)).2 (by omega)]
        exact hR.2.2.2.2.1
      · rw [(hEq 3 (by omega)).2 (by omega)]
        exact hR.2.2.2.2.2.1
  · refine ⟨KuzykLimits.thm_7_1_banach_kellogg_tensor_bounds.1, ?_⟩
    intro β γ Bstar Gminus Gplus hβsym hγsym hB hβ hγ
    have hC := KuzykLimits.cor_7_2_solution_phase_isotropic_bounds β γ Bstar Gminus Gplus
      hβsym hγsym hB hβ hγ
    exact ⟨hC.1.1, hC.1.2, hC.2⟩

end KuzykLimitsTarget
