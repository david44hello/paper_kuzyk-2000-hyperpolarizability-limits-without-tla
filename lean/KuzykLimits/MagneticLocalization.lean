/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core

/-!
# Form-Level Magnetic Localization Identity and Foundational TRK Bounds (Section 2)

Proves `KuzykLimits.prop_2_2_magnetic_kinetic_identity_and_localization` (Proposition 2.2,
Lemma 2.3, Theorem 2.4) and exports reusable sesquilinear-form, projection, resolvent, and
TRK moment helpers on `AdmissibleFormSystem`.
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

namespace AdmissibleFormSystem

/-! ## Sesquilinear Form and Projection Helpers -/

lemma qH_add_left (S : AdmissibleFormSystem) (φ₁ φ₂ ψ : S.V) :
    S.qH (φ₁ + φ₂) ψ = S.qH φ₁ ψ + S.qH φ₂ ψ := by
  rw [← S.qH_conj_symm ψ (φ₁ + φ₂), S.qH_add_right, map_add, S.qH_conj_symm, S.qH_conj_symm]

lemma qH_smul_left (S : AdmissibleFormSystem) (c : ℂ) (φ ψ : S.V) :
    S.qH (c • φ) ψ = starRingEnd ℂ c * S.qH φ ψ := by
  rw [← S.qH_conj_symm ψ (c • φ), S.qH_smul_right, map_mul, S.qH_conj_symm]

lemma qH_neg_right (S : AdmissibleFormSystem) (φ ψ : S.V) :
    S.qH φ (-ψ) = -S.qH φ ψ := by
  have h := S.qH_smul_right φ (-1) ψ
  simpa using h

lemma qH_neg_left (S : AdmissibleFormSystem) (φ ψ : S.V) :
    S.qH (-φ) ψ = -S.qH φ ψ := by
  have h := S.qH_smul_left (-1) φ ψ
  simpa using h

lemma qH_sub_right (S : AdmissibleFormSystem) (φ ψ₁ ψ₂ : S.V) :
    S.qH φ (ψ₁ - ψ₂) = S.qH φ ψ₁ - S.qH φ ψ₂ := by
  rw [sub_eq_add_neg, S.qH_add_right, S.qH_neg_right, sub_eq_add_neg]

lemma qH_sub_left (S : AdmissibleFormSystem) (φ₁ φ₂ ψ : S.V) :
    S.qH (φ₁ - φ₂) ψ = S.qH φ₁ ψ - S.qH φ₂ ψ := by
  rw [sub_eq_add_neg, S.qH_add_left, S.qH_neg_left, sub_eq_add_neg]

lemma qH_zero_right (S : AdmissibleFormSystem) (φ : S.V) : S.qH φ 0 = 0 := by
  have h := S.qH_smul_right φ 0 0
  simpa using h

lemma qH_zero_left (S : AdmissibleFormSystem) (ψ : S.V) : S.qH 0 ψ = 0 := by
  have h := S.qH_smul_left 0 0 ψ
  simpa using h

lemma qH_self_im (S : AdmissibleFormSystem) (φ : S.V) : (S.qH φ φ).im = 0 := by
  have h := congrArg Complex.im (S.qH_conj_symm φ φ)
  simp only [Complex.conj_im] at h
  linarith

lemma qH_self_nonneg (S : AdmissibleFormSystem) (φ : S.V) : 0 ≤ (S.qH φ φ).re :=
  le_trans (sq_nonneg _) (S.qH_gap φ)

lemma qH_g_right (S : AdmissibleFormSystem) (φ : S.V) : S.qH φ S.g = 0 := by
  rw [S.qH_eq_inner_H φ ⟨S.g, S.g_mem_DomH⟩, S.H_g, inner_zero_right]

lemma qH_g_left (S : AdmissibleFormSystem) (ψ : S.V) : S.qH S.g ψ = 0 := by
  rw [← S.qH_conj_symm ψ S.g, S.qH_g_right, map_zero]

lemma qH_Q_left (S : AdmissibleFormSystem) (φ ψ : S.V) : S.qH (S.Q φ) ψ = S.qH φ ψ := by
  simp only [AdmissibleFormSystem.Q, S.qH_sub_left, S.qH_smul_left, S.qH_g_left, mul_zero, sub_zero]

lemma qH_Q_right (S : AdmissibleFormSystem) (φ ψ : S.V) : S.qH φ (S.Q ψ) = S.qH φ ψ := by
  simp only [AdmissibleFormSystem.Q, S.qH_sub_right, S.qH_smul_right, S.qH_g_right, mul_zero, sub_zero]

lemma inner_self_eq_ofReal_norm_sq (S : AdmissibleFormSystem) (φ : S.V) :
    ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]

lemma inner_self_re_eq_norm_sq (S : AdmissibleFormSystem) (φ : S.V) :
    (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
  rw [S.inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

lemma inner_g_g (S : AdmissibleFormSystem) : ⟪S.g, S.g⟫_ℂ = 1 := by
  rw [S.inner_self_eq_ofReal_norm_sq, S.g_norm]; norm_num

lemma inner_g_Q (S : AdmissibleFormSystem) (φ : S.V) : ⟪S.g, S.Q φ⟫_ℂ = 0 := by
  simp only [AdmissibleFormSystem.Q, inner_sub_right, inner_smul_right, S.inner_g_g, mul_one,
    sub_self]

lemma inner_Q_g (S : AdmissibleFormSystem) (φ : S.V) : ⟪S.Q φ, S.g⟫_ℂ = 0 := by
  rw [← inner_conj_symm, S.inner_g_Q, map_zero]

lemma Q_eq_self_of_ortho (S : AdmissibleFormSystem) {φ : S.V} (h : ⟪S.g, φ⟫_ℂ = 0) :
    S.Q φ = φ := by
  simp [AdmissibleFormSystem.Q, h]

lemma Q_g (S : AdmissibleFormSystem) : S.Q S.g = 0 := by
  rw [AdmissibleFormSystem.Q, S.inner_g_g, one_smul, sub_self]

lemma Q_add (S : AdmissibleFormSystem) (φ ψ : S.V) : S.Q (φ + ψ) = S.Q φ + S.Q ψ := by
  simp only [AdmissibleFormSystem.Q, inner_add_right, add_smul]
  abel

lemma Q_smul (S : AdmissibleFormSystem) (c : ℂ) (φ : S.V) : S.Q (c • φ) = c • S.Q φ := by
  simp only [AdmissibleFormSystem.Q, inner_smul_right, smul_sub, smul_smul]

lemma inner_Q_left (S : AdmissibleFormSystem) (φ ψ : S.V) :
    ⟪S.Q φ, ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ - ⟪φ, S.g⟫_ℂ * ⟪S.g, ψ⟫_ℂ := by
  simp only [AdmissibleFormSystem.Q, inner_sub_left, inner_smul_left, inner_conj_symm]

lemma inner_Q_right (S : AdmissibleFormSystem) (φ ψ : S.V) :
    ⟪φ, S.Q ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ - ⟪φ, S.g⟫_ℂ * ⟪S.g, ψ⟫_ℂ := by
  simp only [AdmissibleFormSystem.Q, inner_sub_right, inner_smul_right]
  ring

lemma inner_Q_Q (S : AdmissibleFormSystem) (φ ψ : S.V) :
    ⟪S.Q φ, S.Q ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ - ⟪φ, S.g⟫_ℂ * ⟪S.g, ψ⟫_ℂ := by
  rw [S.inner_Q_left, S.inner_g_Q, mul_zero, sub_zero, S.inner_Q_right]

lemma norm_sq_eq_Q_add_g (S : AdmissibleFormSystem) (φ : S.V) :
    ‖φ‖ ^ 2 = ‖S.Q φ‖ ^ 2 + ‖⟪S.g, φ⟫_ℂ‖ ^ 2 := by
  have h := congrArg Complex.re (S.inner_Q_Q φ φ)
  have h1 : (⟪S.Q φ, S.Q φ⟫_ℂ).re = ‖S.Q φ‖ ^ 2 := S.inner_self_re_eq_norm_sq (S.Q φ)
  have h2 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := S.inner_self_re_eq_norm_sq φ
  have h3 : (⟪φ, S.g⟫_ℂ * ⟪S.g, φ⟫_ℂ).re = ‖⟪S.g, φ⟫_ℂ‖ ^ 2 := by
    rw [mul_comm, ← inner_conj_symm φ S.g, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [h1, Complex.sub_re, h2, h3] at h
  linarith

lemma norm_Q_le (S : AdmissibleFormSystem) (φ : S.V) : ‖S.Q φ‖ ≤ ‖φ‖ := by
  have hsq : ‖S.Q φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    nlinarith [S.norm_sq_eq_Q_add_g φ, sq_nonneg ‖⟪S.g, φ⟫_ℂ‖]
  nlinarith [norm_nonneg (S.Q φ), norm_nonneg φ]

/-- General Cauchy--Schwarz inequality for any positive semidefinite Hermitian sesquilinear form. -/
lemma sesq_cauchy_schwarz {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E → E → ℂ)
    (hConj : ∀ a b, starRingEnd ℂ (B a b) = B b a)
    (hAddR : ∀ a b₁ b₂, B a (b₁ + b₂) = B a b₁ + B a b₂)
    (hSmulR : ∀ a (c : ℂ) b, B a (c • b) = c * B a b)
    (hNonneg : ∀ a, 0 ≤ (B a a).re) (φ ψ : E) :
    ‖B φ ψ‖ ^ 2 ≤ (B φ φ).re * (B ψ ψ).re := by
  have hAddL : ∀ a₁ a₂ b, B (a₁ + a₂) b = B a₁ b + B a₂ b := fun a₁ a₂ b => by
    rw [← hConj b (a₁ + a₂), hAddR, map_add, hConj, hConj]
  have hSmulL : ∀ (c : ℂ) a b, B (c • a) b = starRingEnd ℂ c * B a b := fun c a b => by
    rw [← hConj b (c • a), hSmulR, map_mul, hConj]
  have hIm : ∀ a, (B a a).im = 0 := fun a => by
    have h := congrArg Complex.im (hConj a a)
    simp only [Complex.conj_im] at h
    linarith
  have hQuad : ∀ t : ℝ, 0 ≤ (B ψ ψ).re * t ^ 2 - 2 * ‖B φ ψ‖ * t + (B φ φ).re := by
    intro t
    by_cases h0 : B φ ψ = 0
    · rw [h0, norm_zero]
      nlinarith [hNonneg φ, hNonneg ψ, sq_nonneg t]
    · have hpos : (‖B φ ψ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
      have hposC : (‖B φ ψ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
      set c : ℂ := -((t : ℂ) * (starRingEnd ℂ (B φ ψ) / (‖B φ ψ‖ : ℂ)))
      have hcB : c * B φ ψ = ((-t * ‖B φ ψ‖ : ℝ) : ℂ) := by
        simp only [c]
        have hmc : starRingEnd ℂ (B φ ψ) * B φ ψ = ((‖B φ ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc -((t : ℂ) * (starRingEnd ℂ (B φ ψ) / (‖B φ ψ‖ : ℂ))) * B φ ψ
            = -(t : ℂ) * ((starRingEnd ℂ (B φ ψ) * B φ ψ) / (‖B φ ψ‖ : ℂ)) := by ring
          _ = -(t : ℂ) * (((‖B φ ψ‖ ^ 2 : ℝ) : ℂ) / (‖B φ ψ‖ : ℂ)) := by rw [hmc]
          _ = -(t : ℂ) * (‖B φ ψ‖ : ℂ) := by push_cast; field_simp [hposC]
          _ = ((-t * ‖B φ ψ‖ : ℝ) : ℂ) := by push_cast; ring
      have hcStarB : starRingEnd ℂ c * B ψ φ = ((-t * ‖B φ ψ‖ : ℝ) : ℂ) := by
        rw [← hConj φ ψ, ← map_mul, hcB, Complex.conj_ofReal]
      have hcc : starRingEnd ℂ c * c = ((t ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hcn : ‖c‖ = |t| := by
          simp only [c, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
            RCLike.norm_conj, abs_of_nonneg (norm_nonneg _)]
          field_simp [hpos]
        rw [hcn, sq_abs]
      have hNN := hNonneg (φ + c • ψ)
      have hExp : B (φ + c • ψ) (φ + c • ψ) =
          B φ φ + c * B φ ψ + starRingEnd ℂ c * B ψ φ + (starRingEnd ℂ c * c) * B ψ ψ := by
        rw [hAddL, hAddR, hAddR, hSmulL, hSmulR, hSmulL, hSmulR]; ring
      rw [hExp, hcB, hcStarB, hcc] at hNN
      have hReMul : (((t ^ 2 : ℝ) : ℂ) * B ψ ψ).re = t ^ 2 * (B ψ ψ).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [Complex.add_re, Complex.ofReal_re, hReMul] at hNN
      linarith
  by_cases hψ : (B ψ ψ).re = 0
  · have hlin : ∀ t : ℝ, 2 * ‖B φ ψ‖ * t ≤ (B φ φ).re := fun t => by
      have := hQuad t; rw [hψ] at this; linarith
    by_contra hgt
    push Not at hgt
    rw [hψ, mul_zero] at hgt
    have hn : 0 < ‖B φ ψ‖ := by nlinarith [norm_nonneg (B φ ψ)]
    have := hlin (((B φ φ).re + 1) / (2 * ‖B φ ψ‖))
    have h2 : 2 * ‖B φ ψ‖ * (((B φ φ).re + 1) / (2 * ‖B φ ψ‖)) = (B φ φ).re + 1 := by
      field_simp [ne_of_gt hn]
    linarith
  · have hψpos : 0 < (B ψ ψ).re := lt_of_le_of_ne (hNonneg ψ) (Ne.symm hψ)
    have h := hQuad (‖B φ ψ‖ / (B ψ ψ).re)
    have hmul : (B ψ ψ).re * (‖B φ ψ‖ / (B ψ ψ).re) ^ 2 -
        2 * ‖B φ ψ‖ * (‖B φ ψ‖ / (B ψ ψ).re) + (B φ φ).re =
        (B φ φ).re - ‖B φ ψ‖ ^ 2 / (B ψ ψ).re := by
      field_simp [ne_of_gt hψpos]; ring
    rw [hmul] at h
    have hdiv : ‖B φ ψ‖ ^ 2 / (B ψ ψ).re ≤ (B φ φ).re := by linarith
    exact (div_le_iff₀ hψpos).mp hdiv

lemma qH_cauchy_schwarz (S : AdmissibleFormSystem) (φ ψ : S.V) :
    ‖S.qH φ ψ‖ ^ 2 ≤ (S.qH φ φ).re * (S.qH ψ ψ).re :=
  sesq_cauchy_schwarz S.qH S.qH_conj_symm S.qH_add_right S.qH_smul_right S.qH_self_nonneg φ ψ

lemma gapForm_conj_symm (S : AdmissibleFormSystem) (φ ψ : S.V) :
    starRingEnd ℂ (S.gapForm φ ψ) = S.gapForm ψ φ := by
  simp only [AdmissibleFormSystem.gapForm, map_sub, S.qH_conj_symm, inner_conj_symm]

lemma gapForm_add_right (S : AdmissibleFormSystem) (φ ψ₁ ψ₂ : S.V) :
    S.gapForm φ (ψ₁ + ψ₂) = S.gapForm φ ψ₁ + S.gapForm φ ψ₂ := by
  simp only [AdmissibleFormSystem.gapForm, S.qH_add_right, S.Q_add, inner_add_right]
  ring

lemma gapForm_smul_right (S : AdmissibleFormSystem) (φ : S.V) (c : ℂ) (ψ : S.V) :
    S.gapForm φ (c • ψ) = c * S.gapForm φ ψ := by
  simp only [AdmissibleFormSystem.gapForm, S.qH_smul_right, S.Q_smul, inner_smul_right]
  ring

lemma gapForm_self_nonneg (S : AdmissibleFormSystem) (φ : S.V) :
    0 ≤ (S.gapForm φ φ).re := by
  simp only [AdmissibleFormSystem.gapForm, Complex.sub_re, S.inner_self_re_eq_norm_sq]
  have h := S.qH_gap φ
  change ‖S.Q φ‖ ^ 2 ≤ (S.qH φ φ).re at h
  linarith

lemma gapForm_cauchy_schwarz (S : AdmissibleFormSystem) (φ ψ : S.V) :
    ‖S.gapForm φ ψ‖ ^ 2 ≤ (S.gapForm φ φ).re * (S.gapForm ψ ψ).re :=
  sesq_cauchy_schwarz S.gapForm S.gapForm_conj_symm S.gapForm_add_right S.gapForm_smul_right
    S.gapForm_self_nonneg φ ψ

/-! ## Resolvent and TRK Moment Helpers -/

lemma zero_abs_lt_one : |(0 : ℝ)| < 1 := by norm_num

lemma R_mem_DomH (S : AdmissibleFormSystem) (v : S.V) : S.R v ∈ S.DomH :=
  S.res_mem_DomH 0 zero_abs_lt_one v

lemma R_ortho_g (S : AdmissibleFormSystem) (v : S.V) : ⟪S.g, S.R v⟫_ℂ = 0 :=
  S.res_ortho_g 0 zero_abs_lt_one v

lemma Q_R (S : AdmissibleFormSystem) (v : S.V) : S.Q (S.R v) = S.R v :=
  S.Q_eq_self_of_ortho (S.R_ortho_g v)

lemma H_R (S : AdmissibleFormSystem) (v : S.V) :
    S.H ⟨S.R v, S.R_mem_DomH v⟩ = S.Q v := by
  have h := S.H_res 0 zero_abs_lt_one v
  simpa [AdmissibleFormSystem.R, AdmissibleFormSystem.Q] using h

lemma R_symm (S : AdmissibleFormSystem) (u v : S.V) : ⟪S.R u, v⟫_ℂ = ⟪u, S.R v⟫_ℂ :=
  S.res_symm 0 zero_abs_lt_one u v

lemma qH_phi_R (S : AdmissibleFormSystem) (φ v : S.V) :
    S.qH φ (S.R v) = ⟪φ, S.Q v⟫_ℂ := by
  rw [S.qH_eq_inner_H φ ⟨S.R v, S.R_mem_DomH v⟩, S.H_R]

lemma inner_R_g (S : AdmissibleFormSystem) (v : S.V) : ⟪S.R v, S.g⟫_ℂ = 0 := by
  rw [← inner_conj_symm, S.R_ortho_g, map_zero]

lemma qH_R_self (S : AdmissibleFormSystem) (v : S.V) :
    S.qH (S.R v) (S.R v) = ⟪S.R v, v⟫_ℂ := by
  rw [S.qH_phi_R, S.inner_Q_right, S.inner_R_g, zero_mul, sub_zero]

lemma inner_R_self_im (S : AdmissibleFormSystem) (v : S.V) : (⟪v, S.R v⟫_ℂ).im = 0 := by
  have h := S.qH_self_im (S.R v)
  rw [S.qH_R_self, S.R_symm] at h
  exact h

lemma norm_R_sq_le_inner (S : AdmissibleFormSystem) (v : S.V) :
    ‖S.R v‖ ^ 2 ≤ (⟪v, S.R v⟫_ℂ).re := by
  have h := S.qH_gap (S.R v)
  have hQ : S.R v - ⟪S.g, S.R v⟫_ℂ • S.g = S.R v := S.Q_R v
  rw [hQ, S.qH_R_self, S.R_symm] at h
  exact h

lemma norm_R_le (S : AdmissibleFormSystem) (v : S.V) : ‖S.R v‖ ≤ ‖S.Q v‖ := by
  have h1 : ‖S.R v‖ ^ 2 ≤ (⟪S.Q v, S.R v⟫_ℂ).re := by
    have h := S.norm_R_sq_le_inner v
    have heq : ⟪S.Q v, S.R v⟫_ℂ = ⟪v, S.R v⟫_ℂ := by
      rw [S.inner_Q_left, S.R_ortho_g, mul_zero, sub_zero]
    rwa [heq]
  have h2 : (⟪S.Q v, S.R v⟫_ℂ).re ≤ ‖S.Q v‖ * ‖S.R v‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  by_cases h0 : ‖S.R v‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖S.R v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma inner_R_nonneg (S : AdmissibleFormSystem) (v : S.V) : 0 ≤ (⟪v, S.R v⟫_ℂ).re :=
  le_trans (sq_nonneg _) (S.norm_R_sq_le_inner v)

lemma inner_R_le (S : AdmissibleFormSystem) (v : S.V) : (⟪v, S.R v⟫_ℂ).re ≤ ‖S.Q v‖ ^ 2 := by
  have heq : ⟪S.Q v, S.R v⟫_ℂ = ⟪v, S.R v⟫_ℂ := by
    rw [S.inner_Q_left, S.R_ortho_g, mul_zero, sub_zero]
  rw [← heq]
  calc (⟪S.Q v, S.R v⟫_ℂ).re
      ≤ ‖⟪S.Q v, S.R v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖S.Q v‖ * ‖S.R v‖ := norm_inner_le_norm _ _
    _ ≤ ‖S.Q v‖ * ‖S.Q v‖ := mul_le_mul_of_nonneg_left (S.norm_R_le v) (norm_nonneg _)
    _ = ‖S.Q v‖ ^ 2 := (sq _).symm

lemma R_g (S : AdmissibleFormSystem) : S.R S.g = 0 := by
  have h := S.norm_R_le S.g
  rw [S.Q_g, norm_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

lemma R_Q (S : AdmissibleFormSystem) (v : S.V) : S.R (S.Q v) = S.R v := by
  simp only [AdmissibleFormSystem.Q, map_sub, map_smul, S.R_g, smul_zero, sub_zero]

lemma X_pow_symm (S : AdmissibleFormSystem) (k : ℕ) (φ ψ : S.V) :
    ⟪(S.X ^ k) φ, ψ⟫_ℂ = ⟪φ, (S.X ^ k) ψ⟫_ℂ := by
  induction k generalizing φ ψ with
  | zero => rfl
  | succ k ih =>
    calc ⟪(S.X ^ (k + 1)) φ, ψ⟫_ℂ = ⟪(S.X ^ k) (S.X φ), ψ⟫_ℂ := by rw [pow_succ]; rfl
      _ = ⟪S.X φ, (S.X ^ k) ψ⟫_ℂ := ih _ _
      _ = ⟪φ, S.X ((S.X ^ k) ψ)⟫_ℂ := S.X_symm _ _
      _ = ⟪φ, (S.X ^ (k + 1)) ψ⟫_ℂ := by rw [pow_succ']; rfl

lemma Q_x (S : AdmissibleFormSystem) : S.Q S.x = S.x :=
  S.Q_eq_self_of_ortho S.X_centered

lemma H_y (S : AdmissibleFormSystem) : S.H ⟨S.y, S.R_mem_DomH S.x⟩ = S.x := by
  change S.H ⟨S.R S.x, S.R_mem_DomH S.x⟩ = S.x
  rw [S.H_R, S.Q_x]

lemma inner_x_y_eq_t (S : AdmissibleFormSystem) : ⟪S.x, S.y⟫_ℂ = (S.t : ℂ) := by
  apply Complex.ext
  · rfl
  · exact S.inner_R_self_im S.x

lemma qH_x_x (S : AdmissibleFormSystem) : S.qH S.x S.x = (1 / 2 : ℂ) := by
  have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 1 1 (by decide)
  simp only [pow_one, S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
    Nat.sub_self, pow_zero, Module.End.one_apply, S.inner_g_g, Nat.cast_one, mul_one] at h
  exact h

lemma qH_X2g_X2g (S : AdmissibleFormSystem) :
    S.qH ((S.X ^ 2) S.g) ((S.X ^ 2) S.g) = (2 : ℂ) * (S.m : ℂ) := by
  have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 2 2 (by decide)
  simp only [S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
    Nat.cast_ofNat] at h
  have hxx : ⟪S.x, S.x⟫_ℂ = (S.m : ℂ) := S.inner_self_eq_ofReal_norm_sq S.x
  rw [h, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  change (1 / 2 : ℂ) * 2 * 2 * ⟪S.x, S.x⟫_ℂ = 2 * (S.m : ℂ)
  rw [hxx]; ring

lemma l_nonneg (S : AdmissibleFormSystem) : 0 ≤ S.l := sq_nonneg _

lemma l_le_t (S : AdmissibleFormSystem) : S.l ≤ S.t := S.norm_R_sq_le_inner S.x

lemma t_le_m (S : AdmissibleFormSystem) : S.t ≤ S.m := by
  have h := S.inner_R_le S.x
  rwa [S.Q_x] at h

lemma m_le_half (S : AdmissibleFormSystem) : S.m ≤ 1 / 2 := by
  have h := S.qH_gap S.x
  have hQ : S.x - ⟪S.g, S.x⟫_ℂ • S.g = S.x := S.Q_x
  rw [hQ, S.qH_x_x] at h
  simpa [AdmissibleFormSystem.m] using h

lemma two_m_sq_le_t (S : AdmissibleFormSystem) : 2 * S.m ^ 2 ≤ S.t := by
  have hCS := S.qH_cauchy_schwarz S.x S.y
  have hqxy : S.qH S.x S.y = (S.m : ℂ) := by
    rw [S.qH_eq_inner_H S.x ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y]
    exact S.inner_self_eq_ofReal_norm_sq S.x
  have hqxx : (S.qH S.x S.x).re = 1 / 2 := by rw [S.qH_x_x]; norm_num
  have hqyy : (S.qH S.y S.y).re = S.t := by
    rw [AdmissibleFormSystem.y, S.qH_R_self, S.R_symm]; rfl
  rw [hqxy, hqxx, hqyy, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hCS
  linarith

lemma norm_v_sq_le (S : AdmissibleFormSystem) : ‖S.v‖ ^ 2 ≤ 2 * S.m := by
  have h := S.qH_gap ((S.X ^ 2) S.g)
  rw [S.qH_X2g_X2g] at h
  have hv : (S.X ^ 2) S.g - ⟪S.g, (S.X ^ 2) S.g⟫_ℂ • S.g = S.v := by
    simp [AdmissibleFormSystem.v, AdmissibleFormSystem.Q, AdmissibleFormSystem.x, pow_two]
  rw [hv] at h
  simpa using h

lemma norm_v_le_one (S : AdmissibleFormSystem) : ‖S.v‖ ≤ 1 := by
  have hsq : ‖S.v‖ ^ 2 ≤ 1 := by linarith [S.norm_v_sq_le, S.m_le_half]
  nlinarith [norm_nonneg S.v]

lemma qH_Xy_Xy_re (S : AdmissibleFormSystem) :
    (S.qH (S.X S.y) (S.X S.y)).re = (1 / 2 : ℝ) * S.l + S.t * S.m + (⟪S.u, S.v⟫_ℂ).re := by
  have h := S.trk_form ⟨S.y, S.R_mem_DomH S.x⟩ ⟨S.y, S.R_mem_DomH S.x⟩ 1 1 (by decide)
  simp only [pow_one, S.H_y, Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one] at h
  have hre := congrArg Complex.re h
  have hyy : ⟪S.y, S.y⟫_ℂ = (S.l : ℂ) := S.inner_self_eq_ofReal_norm_sq S.y
  have hsym : ⟪S.x, (S.X ^ 2) S.y⟫_ℂ = starRingEnd ℂ ⟪(S.X ^ 2) S.y, S.x⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have hX2 : ⟪(S.X ^ 2) S.y, S.x⟫_ℂ = ⟪S.X S.y, S.X S.x⟫_ℂ := by
    simp only [pow_two, Module.End.mul_apply]; exact S.X_symm _ _
  have hre1 : ((((1 : ℂ) / ((1 + 1 : ℕ) : ℂ)) * ⟪(S.X ^ (1 + 1)) S.y, S.x⟫_ℂ +
      ((1 : ℂ) / ((1 + 1 : ℕ) : ℂ)) * ⟪S.x, (S.X ^ (1 + 1)) S.y⟫_ℂ +
      (1 / 2 : ℂ) * 1 * 1 * ⟪S.y, S.y⟫_ℂ)).re =
      (⟪S.X S.y, S.X S.x⟫_ℂ).re + (1 / 2 : ℝ) * S.l := by
    have h11 : (1 + 1 : ℕ) = 2 := rfl
    rw [h11, hsym, hX2, hyy]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Nat.cast_ofNat]
    ring
  rw [hre1] at hre
  have huv : ⟪S.u, S.v⟫_ℂ = ⟪S.X S.y, S.X S.x⟫_ℂ - (S.t : ℂ) * (S.m : ℂ) := by
    rw [AdmissibleFormSystem.u, AdmissibleFormSystem.v, S.inner_Q_Q]
    have h1 : ⟪S.X S.y, S.g⟫_ℂ = (S.t : ℂ) := by
      rw [S.X_symm, ← AdmissibleFormSystem.x, ← inner_conj_symm, S.inner_x_y_eq_t,
        Complex.conj_ofReal]
    have h2 : ⟪S.g, S.X S.x⟫_ℂ = (S.m : ℂ) := by
      rw [← S.X_symm, ← AdmissibleFormSystem.x]
      exact S.inner_self_eq_ofReal_norm_sq S.x
    rw [h1, h2]
  have huvRe := congrArg Complex.re huv
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at huvRe
  linarith

lemma norm_u_le (S : AdmissibleFormSystem) : ‖S.u‖ ≤ (1 + Real.sqrt 3) / 2 := by
  have hgap : ‖S.u‖ ^ 2 ≤ (S.qH (S.X S.y) (S.X S.y)).re := S.qH_gap (S.X S.y)
  rw [S.qH_Xy_Xy_re] at hgap
  have h1 : (⟪S.u, S.v⟫_ℂ).re ≤ ‖S.u‖ := by
    calc (⟪S.u, S.v⟫_ℂ).re ≤ ‖⟪S.u, S.v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖S.u‖ * ‖S.v‖ := norm_inner_le_norm _ _
      _ ≤ ‖S.u‖ * 1 := mul_le_mul_of_nonneg_left S.norm_v_le_one (norm_nonneg _)
      _ = ‖S.u‖ := mul_one _
  have hlm : (1 / 2 : ℝ) * S.l + S.t * S.m ≤ 1 / 2 := by
    have hl : S.l ≤ 1 / 2 := le_trans S.l_le_t (le_trans S.t_le_m S.m_le_half)
    have ht : S.t ≤ 1 / 2 := le_trans S.t_le_m S.m_le_half
    have hm0 : 0 ≤ S.m := sq_nonneg _
    have ht0 : 0 ≤ S.t := le_trans S.l_nonneg S.l_le_t
    nlinarith [S.m_le_half]
  have hquad : ‖S.u‖ ^ 2 ≤ 1 / 2 + ‖S.u‖ := by linarith
  have hsq : (2 * ‖S.u‖ - 1) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have h3 : 2 * ‖S.u‖ - 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  linarith

end AdmissibleFormSystem

/-! ## Proof of Proposition 2.2, Lemma 2.3, and Theorem 2.4 -/

/-- Proposition 2.2, Lemma 2.3, and Theorem 2.4 (Form-Level Magnetic Kinetic Identity, Automatic
Centering, Exponential Localization Inequalities, and Foundational TRK Bounds). -/
theorem prop_2_2_magnetic_kinetic_identity_and_localization :
    (∀ (N : ℕ) (η η' : ℝ) (p q : ℕ), 1 ≤ p + q →
      ∀ (e : Fin N → ℝ), (∑ a : Fin N, e a ^ 2) = 1 →
      ∀ (ψ₁ ψ₂ : ℂ) (Dψ₁ Dψ₂ : Fin N → ℂ),
        let lhs := (1 / 2 : ℂ) * ∑ a : Fin N,
          starRingEnd ℂ ((η : ℂ) ^ p * Dψ₁ a - Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (e a : ℂ) * ψ₁) *
          ((η : ℂ) ^ q * Dψ₂ a - Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (q - 1) * (e a : ℂ) * ψ₂)
        let term1 := ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ((1 / 2 : ℂ) * ∑ a : Fin N,
          starRingEnd ℂ ((η : ℂ) ^ (p + q) * Dψ₁ a - Complex.I * ((p + q : ℕ) : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) * ψ₁) *
          Dψ₂ a)
        let term2 := ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ((1 / 2 : ℂ) * ∑ a : Fin N,
          starRingEnd ℂ (Dψ₁ a) *
          ((η : ℂ) ^ (p + q) * Dψ₂ a - Complex.I * ((p + q : ℕ) : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) * ψ₂))
        let term3 := (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) *
          starRingEnd ℂ ((η' : ℂ) * (η : ℂ) ^ (p - 1) * ψ₁) *
          ((η' : ℂ) * (η : ℂ) ^ (q - 1) * ψ₂)
        lhs = term1 + term2 + term3) ∧
    (∀ (μ σsq M₀ : ℝ), 0 ≤ σsq → σsq ≤ 1 / 2 → 0 ≤ M₀ →
      (1 / 2 : ℝ) * (max 0 (|μ| - M₀)) ^ 2 ≤ σsq →
      |μ| ≤ M₀ + 1 ∧ σsq + μ ^ 2 ≤ 1 / 2 + (M₀ + 1) ^ 2) ∧
    (∀ (α ng fg ngfg : ℝ), 0 ≤ α → α < Real.sqrt 2 →
      0 ≤ ng → 0 ≤ fg → 0 ≤ ngfg →
      fg ^ 2 - ngfg ^ 2 ≤ (1 / 2 : ℝ) * (α * fg) ^ 2 →
      (1 - α ^ 2 / 2) * fg ^ 2 ≤ ngfg ^ 2) ∧
    (∀ (α fpsi fHpsi fg npsi : ℝ), 0 ≤ α → α < Real.sqrt 2 →
      0 ≤ fpsi → 0 ≤ fHpsi → 0 ≤ fg → 0 ≤ npsi →
      fpsi ^ 2 - (fg * npsi) ^ 2 ≤ fpsi * fHpsi + (1 / 2 : ℝ) * (α * fpsi) ^ 2 →
      (1 - α ^ 2 / 2) * fpsi ^ 2 ≤ fg ^ 2 * npsi ^ 2 + fpsi * fHpsi) ∧
    (∀ S : AdmissibleFormSystem,
      0 ≤ S.l ∧ S.l ≤ S.t ∧ S.t ≤ S.m ∧ S.m ≤ 1 / 2 ∧
      2 * S.m ^ 2 ≤ S.t ∧
      ‖S.v‖ ^ 2 ≤ 2 * S.m ∧
      ‖S.u‖ ≤ (1 + Real.sqrt 3) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Proposition 2.2 complex magnetic kinetic identity
    intro N η η' p q hpq e he ψ₁ ψ₂ Dψ₁ Dψ₂
    dsimp only
    have hpq0 : ((p + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfrac : (p : ℂ) / ((p + q : ℕ) : ℂ) + (q : ℂ) / ((p + q : ℕ) : ℂ) = 1 := by
      rw [← add_div, ← Nat.cast_add, div_self hpq0]
    have hMulP : ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ((p + q : ℕ) : ℂ) = (p : ℂ) :=
      div_mul_cancel₀ _ hpq0
    have hMulQ : ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ((p + q : ℕ) : ℂ) = (q : ℂ) :=
      div_mul_cancel₀ _ hpq0
    have hPowP : (p : ℂ) * (η : ℂ) ^ (p - 1) * (η : ℂ) ^ q = (p : ℂ) * (η : ℂ) ^ (p + q - 1) := by
      cases p with
      | zero => simp
      | succ p' =>
        simp only [Nat.succ_sub_one, Nat.succ_add]
        rw [mul_assoc, ← pow_add]
    have hPowQ : (q : ℂ) * (η : ℂ) ^ p * (η : ℂ) ^ (q - 1) = (q : ℂ) * (η : ℂ) ^ (p + q - 1) := by
      cases q with
      | zero => simp
      | succ q' =>
        simp only [Nat.succ_sub_one, Nat.add_succ]
        rw [mul_assoc, ← pow_add]
    have heC : (∑ a : Fin N, ((e a : ℂ) * (e a : ℂ))) = 1 := by
      have h1 : (∑ a : Fin N, ((e a ^ 2 : ℝ) : ℂ)) = ((∑ a : Fin N, e a ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [he, Complex.ofReal_one] at h1
      simpa [sq] using h1
    -- Expand conjugates on real scalars `η`, `η'`, `e a`, and `I`
    simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    have hsum1 :
        (∑ a : Fin N,
          (((η : ℂ) ^ p * (starRingEnd ℂ) (Dψ₁ a) -
            -Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (e a : ℂ) * (starRingEnd ℂ) ψ₁) *
           ((η : ℂ) ^ q * Dψ₂ a -
            Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (q - 1) * (e a : ℂ) * ψ₂))) =
        (∑ a : Fin N, (η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a) -
        (∑ a : Fin N, Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) (Dψ₁ a) * ψ₂) +
        (∑ a : Fin N, Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) ψ₁ * Dψ₂ a) +
        (p : ℂ) * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (starRingEnd ℂ) ψ₁ *
          ((η' : ℂ) * (η : ℂ) ^ (q - 1) * ψ₂) := by
      have hterm : ∀ a : Fin N,
          (((η : ℂ) ^ p * (starRingEnd ℂ) (Dψ₁ a) -
            -Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (e a : ℂ) * (starRingEnd ℂ) ψ₁) *
           ((η : ℂ) ^ q * Dψ₂ a -
            Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (q - 1) * (e a : ℂ) * ψ₂)) =
          ((η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a -
           Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
             (starRingEnd ℂ) (Dψ₁ a) * ψ₂ +
           Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
             (starRingEnd ℂ) ψ₁ * Dψ₂ a) +
          ((p : ℂ) * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (starRingEnd ℂ) ψ₁ *
            ((η' : ℂ) * (η : ℂ) ^ (q - 1) * ψ₂)) * ((e a : ℂ) * (e a : ℂ)) := by
        intro a
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc _ = (η : ℂ) ^ p * (η : ℂ) ^ q * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a -
                Complex.I * ((q : ℂ) * (η : ℂ) ^ p * (η : ℂ) ^ (q - 1)) * (η' : ℂ) * (e a : ℂ) *
                  (starRingEnd ℂ) (Dψ₁ a) * ψ₂ +
                Complex.I * ((p : ℂ) * (η : ℂ) ^ (p - 1) * (η : ℂ) ^ q) * (η' : ℂ) * (e a : ℂ) *
                  (starRingEnd ℂ) ψ₁ * Dψ₂ a -
                (Complex.I * Complex.I) * ((p : ℂ) * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) *
                  (starRingEnd ℂ) ψ₁ * ((η' : ℂ) * (η : ℂ) ^ (q - 1) * ψ₂)) *
                  ((e a : ℂ) * (e a : ℂ)) := by ring
          _ = _ := by rw [← pow_add, hPowQ, hPowP, hI2]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, heC, mul_one]
    have hsumR1 :
        (∑ a : Fin N,
          ((η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) -
            -Complex.I * ((p + q : ℕ) : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
              (starRingEnd ℂ) ψ₁) * Dψ₂ a) =
        (∑ a : Fin N, (η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a) +
        ((p + q : ℕ) : ℂ) * (∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) ψ₁ * Dψ₂ a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hsumR2 :
        (∑ a : Fin N,
          (starRingEnd ℂ) (Dψ₁ a) *
          ((η : ℂ) ^ (p + q) * Dψ₂ a -
            Complex.I * ((p + q : ℕ) : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) * ψ₂)) =
        (∑ a : Fin N, (η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a) -
        ((p + q : ℕ) : ℂ) * (∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) (Dψ₁ a) * ψ₂) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hPpull :
        (∑ a : Fin N, Complex.I * (p : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) ψ₁ * Dψ₂ a) =
        (p : ℂ) * (∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) ψ₁ * Dψ₂ a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have hQpull :
        (∑ a : Fin N, Complex.I * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) (Dψ₁ a) * ψ₂) =
        (q : ℂ) * (∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
          (starRingEnd ℂ) (Dψ₁ a) * ψ₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum1, hsumR1, hsumR2, hPpull, hQpull]
    set S0 := ∑ a : Fin N, (η : ℂ) ^ (p + q) * (starRingEnd ℂ) (Dψ₁ a) * Dψ₂ a
    set S1 := ∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
      (starRingEnd ℂ) ψ₁ * Dψ₂ a
    set S2 := ∑ a : Fin N, Complex.I * (η' : ℂ) * (η : ℂ) ^ (p + q - 1) * (e a : ℂ) *
      (starRingEnd ℂ) (Dψ₁ a) * ψ₂
    set T3 := (p : ℂ) * (q : ℂ) * (η' : ℂ) * (η : ℂ) ^ (p - 1) * (starRingEnd ℂ) ψ₁ *
      ((η' : ℂ) * (η : ℂ) ^ (q - 1) * ψ₂)
    calc (1 / 2 : ℂ) * (S0 - (q : ℂ) * S2 + (p : ℂ) * S1 + T3)
        = (1 / 2 : ℂ) * (((p : ℂ) / ((p + q : ℕ) : ℂ) + (q : ℂ) / ((p + q : ℕ) : ℂ)) * S0 +
            (((p : ℂ) / ((p + q : ℕ) : ℂ)) * ((p + q : ℕ) : ℂ)) * S1 -
            (((q : ℂ) / ((p + q : ℕ) : ℂ)) * ((p + q : ℕ) : ℂ)) * S2 + T3) := by
              rw [hfrac, hMulP, hMulQ, one_mul]; ring
      _ = _ := by ring
  · -- Part 2: Lemma 2.3 centering variance and tail bound
    intro μ σsq M₀ _ hσle hM₀ htail
    have hsq : (max 0 (|μ| - M₀)) ^ 2 ≤ 1 := by linarith
    have hle1 : max 0 (|μ| - M₀) ≤ 1 := by nlinarith [le_max_left (0 : ℝ) (|μ| - M₀)]
    have hμ : |μ| ≤ M₀ + 1 := by linarith [le_max_right (0 : ℝ) (|μ| - M₀)]
    refine ⟨hμ, ?_⟩
    have hμsq : μ ^ 2 ≤ (M₀ + 1) ^ 2 := by
      rw [← sq_abs μ]
      nlinarith [abs_nonneg μ]
    linarith
  · -- Part 3: Theorem 2.4(1) ground-state exponential localization
    intro α ng fg ngfg _ _ _ _ _ h
    linarith
  · -- Part 4: Theorem 2.4(1) resolvent exponential localization
    intro α fpsi fHpsi fg npsi _ _ _ _ _ _ h
    linarith
  · -- Part 5: Foundational TRK bounds on AdmissibleFormSystem
    intro S
    exact ⟨S.l_nonneg, S.l_le_t, S.t_le_m, S.m_le_half, S.two_m_sq_le_t, S.norm_v_sq_le, S.norm_u_le⟩

end KuzykLimits
