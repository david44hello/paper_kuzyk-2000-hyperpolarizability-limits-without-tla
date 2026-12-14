/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core
public import KuzykLimits.MagneticLocalization

/-!
# Elementary Zero-SDP Finiteness and Six-Line Closure of the Negative-`γ` Gap (Section 4)

Proves `KuzykLimits.thm_4_1_zero_sdp_finiteness` (Theorem 4.1) and
`KuzykLimits.thm_4_2_six_line_negative_gamma_gap` (Theorem 4.2) unconditionally for every
`AdmissibleFormSystem`.
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

/-- Theorem 4.1 (Four-Line Universal Zero-SDP Finiteness of `β_int` and `γ_int`). -/
theorem thm_4_1_zero_sdp_finiteness :
    ∀ S : AdmissibleFormSystem,
      |S.betaInt| ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ∧
      |S.betaInt| < 2202 / 1000 ∧
      -(1 / 4 : ℝ) ≤ S.gammaInt ∧
      S.gammaInt ≤ ((1 + Real.sqrt 3) / 2) ^ 2 ∧
      S.gammaInt < 1867 / 1000 := by
  intro S
  have hy : ‖S.y‖ ≤ 1 / Real.sqrt 2 := by
    have hl : ‖S.y‖ ^ 2 ≤ 1 / 2 := le_trans S.l_le_t (le_trans S.t_le_m S.m_le_half)
    have hsq : ‖S.y‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hl
    nlinarith [norm_nonneg S.y, Real.sqrt_nonneg 2, div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_nonneg 2)]
  have hbetaRaw : |S.betaRaw| ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
    have heq : ⟪S.y, S.X S.y⟫_ℂ = ⟪S.y, S.u⟫_ℂ := by
      rw [AdmissibleFormSystem.u, S.inner_Q_right]
      change ⟪S.y, S.X S.y⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ
      rw [S.inner_R_g, zero_mul, sub_zero]
    have h1 : |S.betaRaw| ≤ ‖S.y‖ * ‖S.u‖ := by
      rw [AdmissibleFormSystem.betaRaw, heq]
      exact le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)
    have h2 : ‖S.y‖ * ‖S.u‖ ≤ (1 / Real.sqrt 2) * ((1 + Real.sqrt 3) / 2) :=
      mul_le_mul hy S.norm_u_le (norm_nonneg _) (by positivity)
    have h3 : (1 / Real.sqrt 2) * ((1 + Real.sqrt 3) / 2) =
        (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by ring
    linarith
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hbetaInt : |S.betaInt| ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) := by
    rw [AdmissibleFormSystem.betaInt, abs_mul, abs_of_nonneg h3pos]
    exact mul_le_mul_of_nonneg_left hbetaRaw h3pos
  have hbetaNum : (3 : ℝ) ^ ((3 : ℝ) / 4) * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) < 2202 / 1000 := by
    have h34 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h3b : (3 : ℝ) ^ ((3 : ℝ) / 4) < 22796 / 10000 := by
      by_contra h
      push Not at h
      have h4 : (22796 / 10000 : ℝ) ^ 4 ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) h 4
      rw [h34] at h4
      norm_num at h4
    have hsq3 : Real.sqrt 3 < 173206 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2 : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hfrac : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < 96594 / 100000 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hfracNN : 0 ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by positivity
    nlinarith
  have hQu : S.Q S.u = S.u := S.Q_eq_self_of_ortho (S.inner_g_Q _)
  have huRuNN : 0 ≤ (⟪S.u, S.R S.u⟫_ℂ).re := S.inner_R_nonneg S.u
  have huRuLe : (⟪S.u, S.R S.u⟫_ℂ).re ≤ ‖S.u‖ ^ 2 := by
    have h := S.inner_R_le S.u; rwa [hQu] at h
  have htlNN : 0 ≤ S.t * S.l := mul_nonneg (le_trans S.l_nonneg S.l_le_t) S.l_nonneg
  have htlLe : S.t * S.l ≤ 1 / 4 := by
    have ht : S.t ≤ 1 / 2 := le_trans S.t_le_m S.m_le_half
    have hl : S.l ≤ 1 / 2 := le_trans S.l_le_t ht
    nlinarith [S.l_nonneg, S.l_le_t]
  have hgammaLo : -(1 / 4 : ℝ) ≤ S.gammaInt := by
    rw [AdmissibleFormSystem.gammaInt]; linarith
  have hgammaHi : S.gammaInt ≤ ((1 + Real.sqrt 3) / 2) ^ 2 := by
    rw [AdmissibleFormSystem.gammaInt]
    have hu2 : ‖S.u‖ ^ 2 ≤ ((1 + Real.sqrt 3) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) S.norm_u_le 2
    linarith
  have hgammaNum : ((1 + Real.sqrt 3) / 2) ^ 2 < 1867 / 1000 := by
    have hsq3 : Real.sqrt 3 < 17321 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact ⟨hbetaInt, lt_of_le_of_lt hbetaInt hbetaNum, hgammaLo, hgammaHi,
    lt_of_le_of_lt hgammaHi hgammaNum⟩

/-- Theorem 4.2 (Six-Line Zero-SDP Analytical Closure of Kuzyk's Negative-`γ` Limit Gap). -/
theorem thm_4_2_six_line_negative_gamma_gap :
    ∀ S : AdmissibleFormSystem, -(24 / 100 : ℝ) ≤ S.gammaInt := by
  intro S
  by_cases htl : S.t * S.l ≤ 24 / 100
  · rw [AdmissibleFormSystem.gammaInt]
    linarith [S.inner_R_nonneg S.u]
  · push Not at htl
    have hmLe : S.m ≤ 1 / 2 := S.m_le_half
    have htLe : S.t ≤ 1 / 2 := le_trans S.t_le_m hmLe
    have hlLe : S.l ≤ 1 / 2 := le_trans S.l_le_t htLe
    have hlGt : (48 / 100 : ℝ) < S.l := by nlinarith [S.l_nonneg, S.l_le_t]
    have htGt : (48 / 100 : ℝ) < S.t := lt_of_lt_of_le hlGt S.l_le_t
    have hmPos : 0 < S.m := lt_of_lt_of_le (by linarith) (le_trans S.l_le_t S.t_le_m)
    -- Define `M₄ = Re ⟪g, X⁴ g⟫` and `n₃ = Re ⟪y, X³ g⟫`
    set M4 : ℝ := (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re
    set n3 : ℝ := (⟪S.y, (S.X ^ 3) S.g⟫_ℂ).re
    set s : ℝ := S.t + S.l
    -- Helper TRK evaluations
    have hM4_eq : ⟪S.x, (S.X ^ 3) S.g⟫_ℂ = ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
      rw [AdmissibleFormSystem.x, S.X_symm]
      change ⟪S.g, (S.X * S.X ^ 3) S.g⟫_ℂ = ⟪S.g, (S.X ^ 4) S.g⟫_ℂ
      rw [← pow_succ']
    have hM4_nn : 0 ≤ M4 := by
      have heq : ⟪S.g, (S.X ^ 4) S.g⟫_ℂ = ⟪(S.X ^ 2) S.g, (S.X ^ 2) S.g⟫_ℂ := by
        rw [S.X_pow_symm 2, ← Module.End.mul_apply, ← pow_add]
      rw [show M4 = (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re from rfl, heq, S.inner_self_re_eq_norm_sq]
      exact sq_nonneg _
    -- 1. `Re D(x + y, X³ g) = (3/2) m - n₃`
    have hq_x_X3g : S.qH S.x ((S.X ^ 3) S.g) = (3 / 2 : ℂ) * (S.m : ℂ) := by
      have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 1 3 (by decide)
      simp only [pow_one, S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
        Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one, Nat.cast_ofNat] at h
      have h2 : ⟪S.g, (S.X ^ 2) S.g⟫_ℂ = (S.m : ℂ) := by
        rw [pow_two, Module.End.mul_apply, ← S.X_symm]
        exact S.inner_self_eq_ofReal_norm_sq S.x
      change S.qH (S.X S.g) ((S.X ^ 3) S.g) = (3 / 2 : ℂ) * (S.m : ℂ)
      rw [h, show (3 - 1 : ℕ) = 2 from rfl, h2]; ring
    have hq_y_X3g : S.qH S.y ((S.X ^ 3) S.g) = ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
      rw [← S.qH_conj_symm, S.qH_eq_inner_H _ ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y, inner_conj_symm,
        hM4_eq]
    have hD_xy_X3g : (S.gapForm (S.x + S.y) ((S.X ^ 3) S.g)).re = (3 / 2 : ℝ) * S.m - n3 := by
      rw [AdmissibleFormSystem.gapForm, S.qH_add_left, hq_x_X3g, hq_y_X3g,
        S.Q_add, inner_add_left, S.inner_Q_Q, S.inner_Q_Q]
      have h1 : ⟪S.x, S.g⟫_ℂ = 0 := by
        rw [← inner_conj_symm]; change starRingEnd ℂ ⟪S.g, S.X S.g⟫_ℂ = 0
        rw [S.X_centered, map_zero]
      have h2 : ⟪S.y, S.g⟫_ℂ = 0 := S.inner_R_g S.x
      rw [h1, h2, hM4_eq]
      simp only [zero_mul, sub_zero, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num; ring
    -- 2. `Re D(x + y, x + y) = 1/2 + m - s ≤ 1 - s`
    have hD_xy_xy : (S.gapForm (S.x + S.y) (S.x + S.y)).re ≤ 1 - s := by
      have hq_xy : S.qH S.x S.y = (S.m : ℂ) := by
        rw [S.qH_eq_inner_H S.x ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y]
        exact S.inner_self_eq_ofReal_norm_sq S.x
      have hq_yx : S.qH S.y S.x = (S.m : ℂ) := by
        rw [← S.qH_conj_symm, hq_xy, Complex.conj_ofReal]
      have hq_yy : (S.qH S.y S.y).re = S.t := by
        change (S.qH (S.R S.x) (S.R S.x)).re = S.t
        rw [S.qH_R_self, S.R_symm]; rfl
      have hQxy : S.Q (S.x + S.y) = S.x + S.y := by
        rw [S.Q_add, S.Q_x]; exact congrArg (S.x + ·) (S.Q_R S.x)
      rw [AdmissibleFormSystem.gapForm, hQxy, S.qH_add_left, S.qH_add_right, S.qH_add_right,
        S.qH_x_x, hq_xy, hq_yx, inner_add_left, inner_add_right, inner_add_right]
      have hxx : (⟪S.x, S.x⟫_ℂ).re = S.m := S.inner_self_re_eq_norm_sq S.x
      have hyy : (⟪S.y, S.y⟫_ℂ).re = S.l := S.inner_self_re_eq_norm_sq S.y
      have hyx : (⟪S.y, S.x⟫_ℂ).re = S.t := by rw [← inner_conj_symm, Complex.conj_re]; rfl
      have hxy : (⟪S.x, S.y⟫_ℂ).re = S.t := rfl
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hq_yy, hxx, hyy, hyx, hxy]
      have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [h12]
      linarith
    -- 3. `Re D(X³ g, X³ g) ≤ (81 / 16) m`
    have hD_X3g_X3g : (S.gapForm ((S.X ^ 3) S.g) ((S.X ^ 3) S.g)).re ≤ (81 / 16 : ℝ) * S.m := by
      have hq33 : S.qH ((S.X ^ 3) S.g) ((S.X ^ 3) S.g) = (9 / 2 : ℂ) * ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
        have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 3 3 (by decide)
        simp only [S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
          Nat.cast_ofNat] at h
        rw [h, show (3 - 1 : ℕ) = 2 from rfl, S.X_pow_symm 2]
        have h22 : (S.X ^ 2) ((S.X ^ 2) S.g) = (S.X ^ 4) S.g := by
          rw [← Module.End.mul_apply, ← pow_add]
        rw [h22]; ring
      have hNormQ : M4 ^ 2 / S.m ≤ ‖S.Q ((S.X ^ 3) S.g)‖ ^ 2 := by
        have hinner : ⟪S.x, S.Q ((S.X ^ 3) S.g)⟫_ℂ = ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
          rw [S.inner_Q_right, ← hM4_eq]
          have hx0 : ⟪S.x, S.g⟫_ℂ = 0 := by
            rw [← inner_conj_symm]; change starRingEnd ℂ ⟪S.g, S.X S.g⟫_ℂ = 0
            rw [S.X_centered, map_zero]
          rw [hx0, zero_mul, sub_zero]
        have hCS : M4 ^ 2 ≤ S.m * ‖S.Q ((S.X ^ 3) S.g)‖ ^ 2 := by
          have h1 : |M4| ≤ ‖S.x‖ * ‖S.Q ((S.X ^ 3) S.g)‖ := by
            rw [show M4 = (⟪S.x, S.Q ((S.X ^ 3) S.g)⟫_ℂ).re from by rw [hinner]]
            exact le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)
          have h2 : |M4| ^ 2 ≤ (‖S.x‖ * ‖S.Q ((S.X ^ 3) S.g)‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow] at h2
          exact h2
        exact (div_le_iff₀ hmPos).mpr (by linarith)
      have hq33Re : (S.qH ((S.X ^ 3) S.g) ((S.X ^ 3) S.g)).re = (9 / 2 : ℝ) * M4 := by
        rw [hq33]
        simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
        norm_num; rfl
      have hQQ : (⟪S.Q ((S.X ^ 3) S.g), S.Q ((S.X ^ 3) S.g)⟫_ℂ).re = ‖S.Q ((S.X ^ 3) S.g)‖ ^ 2 :=
        S.inner_self_re_eq_norm_sq _
      have hgap : (S.gapForm ((S.X ^ 3) S.g) ((S.X ^ 3) S.g)).re =
          (9 / 2 : ℝ) * M4 - ‖S.Q ((S.X ^ 3) S.g)‖ ^ 2 := by
        rw [AdmissibleFormSystem.gapForm, Complex.sub_re, hq33Re, hQQ]
      have hquad : (9 / 2 : ℝ) * M4 - M4 ^ 2 / S.m ≤ (81 / 16 : ℝ) * S.m := by
        have hsq : 0 ≤ (M4 - (9 / 4 : ℝ) * S.m) ^ 2 / S.m :=
          div_nonneg (sq_nonneg _) (le_of_lt hmPos)
        have hid : (81 / 16 : ℝ) * S.m - ((9 / 2 : ℝ) * M4 - M4 ^ 2 / S.m) =
            (M4 - (9 / 4 : ℝ) * S.m) ^ 2 / S.m := by
          field_simp [ne_of_gt hmPos]; ring
        linarith
      linarith
    -- 4. Cauchy--Schwarz on `gapForm` gives `((3/2) m - n₃)² ≤ (81/16) m (1 - s)`
    have hCS_gap : ((3 / 2 : ℝ) * S.m - n3) ^ 2 ≤ (81 / 16 : ℝ) * S.m * (1 - s) := by
      have h1 := S.gapForm_cauchy_schwarz (S.x + S.y) ((S.X ^ 3) S.g)
      have h2 : ((3 / 2 : ℝ) * S.m - n3) ^ 2 ≤ ‖S.gapForm (S.x + S.y) ((S.X ^ 3) S.g)‖ ^ 2 := by
        rw [← hD_xy_X3g, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have h3 : (S.gapForm (S.x + S.y) (S.x + S.y)).re *
          (S.gapForm ((S.X ^ 3) S.g) ((S.X ^ 3) S.g)).re ≤
          (1 - s) * ((81 / 16 : ℝ) * S.m) :=
        mul_le_mul hD_xy_xy hD_X3g_X3g (S.gapForm_self_nonneg _)
          (le_trans (S.gapForm_self_nonneg _) hD_xy_xy)
      linarith
    -- 5. Variational bound: `(n₃ - t m)² ≤ 2 m · Re ⟪u, R u⟫`
    have hVar : (n3 - S.t * S.m) ^ 2 ≤ 2 * S.m * (⟪S.u, S.R S.u⟫_ℂ).re := by
      have hCSq := S.qH_cauchy_schwarz S.z S.v
      have hqzv : S.qH S.z S.v = ⟪S.u, S.v⟫_ℂ := by
        rw [← S.qH_conj_symm, S.qH_eq_inner_H S.v ⟨S.z, S.R_mem_DomH S.u⟩]
        change starRingEnd ℂ ⟪S.v, S.H ⟨S.R S.u, S.R_mem_DomH S.u⟩⟫_ℂ = ⟪S.u, S.v⟫_ℂ
        have hQu : S.Q S.u = S.u := S.Q_eq_self_of_ortho (S.inner_g_Q _)
        rw [S.H_R, hQu, inner_conj_symm]
      have hqzz : (S.qH S.z S.z).re = (⟪S.u, S.R S.u⟫_ℂ).re := by
        change (S.qH (S.R S.u) (S.R S.u)).re = (⟪S.u, S.R S.u⟫_ℂ).re
        rw [S.qH_R_self, S.R_symm]
      have hqvv : (S.qH S.v S.v).re = 2 * S.m := by
        rw [AdmissibleFormSystem.v, S.qH_Q_left, S.qH_Q_right,
          show S.X S.x = (S.X ^ 2) S.g from by simp [AdmissibleFormSystem.x, pow_two],
          S.qH_X2g_X2g]
        simp
      have huvRe : (⟪S.u, S.v⟫_ℂ).re = n3 - S.t * S.m := by
        rw [AdmissibleFormSystem.u, AdmissibleFormSystem.v, S.inner_Q_Q]
        have h1 : ⟪S.X S.y, S.X S.x⟫_ℂ = ⟪S.y, (S.X ^ 3) S.g⟫_ℂ := by
          rw [S.X_symm]
          change ⟪S.y, (S.X * S.X ^ 2) S.g⟫_ℂ = ⟪S.y, (S.X ^ 3) S.g⟫_ℂ
          rw [← pow_succ']
        have h2 : ⟪S.X S.y, S.g⟫_ℂ = (S.t : ℂ) := by
          rw [S.X_symm, ← inner_conj_symm]
          change starRingEnd ℂ ⟪S.x, S.y⟫_ℂ = (S.t : ℂ)
          rw [S.inner_x_y_eq_t, Complex.conj_ofReal]
        have h3 : ⟪S.g, S.X S.x⟫_ℂ = (S.m : ℂ) := by
          rw [← S.X_symm]
          exact S.inner_self_eq_ofReal_norm_sq S.x
        rw [h1, h2, h3]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        rfl
      have hre : (n3 - S.t * S.m) ^ 2 ≤ ‖S.qH S.z S.v‖ ^ 2 := by
        rw [hqzv, ← huvRe, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      rw [hqzz, hqvv] at hCSq
      linarith
    -- 6. Numerical punchline: `s > 0.9797`, `n₃ - t m > 0.25`, `Re ⟪u, R u⟫ > 0.0625`, `γ_int > -0.24`
    have hsGt : (9797 / 10000 : ℝ) < s := by
      have hsq : (9797 / 10000 : ℝ) ^ 2 < 4 * (S.t * S.l) := by linarith
      have hs2 : 4 * (S.t * S.l) ≤ s ^ 2 := by
        change 4 * (S.t * S.l) ≤ (S.t + S.l) ^ 2
        nlinarith [sq_nonneg (S.t - S.l)]
      nlinarith [htGt, hlGt]
    have hdiff : |(3 / 2 : ℝ) * S.m - n3| < 23 / 100 := by
      have h1ms : 1 - s < 203 / 10000 := by linarith
      have hbd : ((3 / 2 : ℝ) * S.m - n3) ^ 2 < (23 / 100 : ℝ) ^ 2 := by
        have hprod : (81 / 16 : ℝ) * S.m * (1 - s) < (81 / 16 : ℝ) * (1 / 2) * (203 / 10000) := by
          nlinarith [hmPos, hmLe, h1ms]
        linarith [hCS_gap]
      rw [← sq_abs] at hbd
      nlinarith [abs_nonneg ((3 / 2 : ℝ) * S.m - n3)]
    have hn3tm : (25 / 100 : ℝ) < n3 - S.t * S.m := by
      have h1 : (3 / 2 : ℝ) * S.m - n3 < 23 / 100 := (abs_lt.mp hdiff).2
      have h2 : S.t * S.m ≤ (1 / 2 : ℝ) * S.m := mul_le_mul_of_nonneg_right htLe (le_of_lt hmPos)
      have hmGt : (48 / 100 : ℝ) < S.m := lt_of_lt_of_le htGt S.t_le_m
      linarith
    have huRuGt : (625 / 10000 : ℝ) < (⟪S.u, S.R S.u⟫_ℂ).re := by
      have h1 : (25 / 100 : ℝ) ^ 2 < (n3 - S.t * S.m) ^ 2 := by nlinarith
      have h2 : 2 * S.m * (⟪S.u, S.R S.u⟫_ℂ).re ≤ (⟪S.u, S.R S.u⟫_ℂ).re := by
        nlinarith [hmLe, S.inner_R_nonneg S.u]
      linarith [hVar]
    have htlLe : S.t * S.l ≤ 1 / 4 := by nlinarith [htLe, hlLe, htGt, hlGt]
    rw [AdmissibleFormSystem.gammaInt]
    linarith

end KuzykLimits
