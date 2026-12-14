/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import KuzykLimits.Core

/-!
# Off-Resonant Finite-Frequency Dispersion Bounds (Theorem 7.3)

Proves `KuzykLimits.thm_7_3_off_resonant_dispersion_bounds`, establishing unconditional
sub-resonant bounds across all admissible gapped local magnetic Schrödinger systems `𝒜`:
1. Dynamic polarizability `α(ω) ≤ 1 / (1 - ω²)` via a purely algebraic symmetric/antisymmetric
   decomposition `(y_ω ± y_{-ω}) / 2`;
2. Dynamic response bounds `t_ω ≤ 1 / (2 (1 - ω))`, `‖y_ω‖² ≤ 1 / (2 (1 - ω)²)`, and
   `‖u_ω‖ ≤ dispBoundU ω`;
3. Third- and fourth-order Orr--Ward connected and disconnected bounds;
4. Multi-photon resonance domains for Pockels, SHG, optical Kerr, and THG.
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace

section Helpers

private lemma inner_self_ofReal (S : AdmissibleFormSystem) (v : S.V) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma inner_re_comm (S : AdmissibleFormSystem) (u v : S.V) :
    (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
  have h := congrArg Complex.re (inner_conj_symm v u)
  rw [Complex.conj_re] at h
  exact h

private lemma qH_self_im (S : AdmissibleFormSystem) (φ : S.V) : (S.qH φ φ).im = 0 := by
  have h := congrArg Complex.im (S.qH_conj_symm φ φ)
  simp only [Complex.conj_im] at h
  linarith

private lemma qH_x_x_re (S : AdmissibleFormSystem) : (S.qH S.x S.x).re = 1 / 2 := by
  have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 1 1 (by omega)
  have h0 : (S.X ^ (1 - 1)) S.g = S.g := by simp
  have h1 : (S.X ^ 1) S.g = S.x := by simp [AdmissibleFormSystem.x]
  rw [h1, h0, S.H_g] at h
  simp only [inner_zero_right, inner_zero_left, mul_zero, zero_add, Nat.cast_one, mul_one] at h
  rw [inner_self_ofReal, S.g_norm, one_pow, Complex.ofReal_one, mul_one] at h
  have hre := congrArg Complex.re h
  simpa using hre

private lemma norm_x_sq_le (S : AdmissibleFormSystem) : ‖S.x‖ ^ 2 ≤ 1 / 2 := by
  have hgap := S.qH_gap S.x
  change ‖S.x - ⟪S.g, S.X S.g⟫_ℂ • S.g‖ ^ 2 ≤ (S.qH S.x S.x).re at hgap
  rw [S.X_centered, zero_smul, sub_zero] at hgap
  have hq := qH_x_x_re S
  linarith

private lemma norm_x_le (S : AdmissibleFormSystem) : ‖S.x‖ ≤ 1 / Real.sqrt 2 := by
  have hx := norm_x_sq_le S
  have hsq : ‖S.x‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hx
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg S.x]

private lemma norm_v_sq_le (S : AdmissibleFormSystem) : ‖S.v‖ ^ 2 ≤ 1 := by
  have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 2 2 (by omega)
  have hX2 : (S.X ^ 2) S.g = S.X S.x := rfl
  have hX1 : (S.X ^ (2 - 1)) S.g = S.x := by simp [AdmissibleFormSystem.x]
  rw [hX2, hX1, S.H_g] at h
  simp only [inner_zero_right, inner_zero_left, mul_zero, zero_add] at h
  rw [inner_self_ofReal] at h
  have hq : (S.qH (S.X S.x) (S.X S.x)).re = 2 * ‖S.x‖ ^ 2 := by
    have hre := congrArg Complex.re h
    have hmul : (1 / 2 : ℂ) * ((2 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) * ((‖S.x‖ ^ 2 : ℝ) : ℂ) =
        (((2 * ‖S.x‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hmul, Complex.ofReal_re] at hre
    exact hre
  have hgap : ‖S.v‖ ^ 2 ≤ (S.qH (S.X S.x) (S.X S.x)).re := S.qH_gap (S.X S.x)
  have hx := norm_x_sq_le S
  linarith

private lemma norm_v_le (S : AdmissibleFormSystem) : ‖S.v‖ ≤ 1 := by
  have hv := norm_v_sq_le S
  nlinarith [norm_nonneg S.v]

private lemma norm_res_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) (v : S.V) :
    ‖S.res ω v‖ ≤ ‖v‖ / (1 - ω) := by
  set w : S.V := S.res ω v
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have hwg : ⟪w, S.g⟫_ℂ = 0 := by
    rw [← inner_conj_symm, S.res_ortho_g ω hω v, map_zero]
  have hgap : ‖w‖ ^ 2 ≤ (S.qH w w).re := by
    have h := S.qH_gap w
    rwa [S.res_ortho_g ω hω v, zero_smul, sub_zero] at h
  have hHw : S.H ⟨w, S.res_mem_DomH ω hω v⟩ = v - ⟪S.g, v⟫_ℂ • S.g + (ω : ℂ) • w :=
    eq_add_of_sub_eq (S.H_res ω hω v)
  have hq : S.qH w w = ⟪w, v⟫_ℂ + ((ω * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.qH_eq_inner_H w ⟨w, S.res_mem_DomH ω hω v⟩, hHw]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hwg, mul_zero, sub_zero]
    rw [inner_self_ofReal, Complex.ofReal_mul]
  have hq_re : (S.qH w w).re = (⟪w, v⟫_ℂ).re + ω * ‖w‖ ^ 2 := by
    rw [hq, Complex.add_re, Complex.ofReal_re]
  have hcs : (⟪w, v⟫_ℂ).re ≤ ‖w‖ * ‖v‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) w v)
  have hstep : (1 - ω) * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by linarith
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]
    exact div_nonneg (norm_nonneg v) (le_of_lt h1ω)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    rw [le_div_iff₀ h1ω]
    nlinarith

private lemma H_yOmega (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    S.H ⟨S.yOmega ω, S.res_mem_DomH ω hω S.x⟩ = S.x + (ω : ℂ) • S.yOmega ω := by
  have h := S.H_res ω hω S.x
  rw [AdmissibleFormSystem.x, S.X_centered, zero_smul, sub_zero] at h
  exact eq_add_of_sub_eq h

private lemma inner_x_yOmega_im (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    (⟪S.x, S.yOmega ω⟫_ℂ).im = 0 := by
  set yw := S.yOmega ω
  have hHw := H_yOmega S ω hω
  have hq : S.qH yw yw = ⟪yw, S.x⟫_ℂ + ((ω * ‖yw‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.qH_eq_inner_H yw ⟨yw, S.res_mem_DomH ω hω S.x⟩, hHw, inner_add_right, inner_smul_right,
      inner_self_ofReal, Complex.ofReal_mul]
  have him : (S.qH yw yw).im = (⟪yw, S.x⟫_ℂ).im := by
    rw [hq, Complex.add_im, Complex.ofReal_im, add_zero]
  have h0 := qH_self_im S yw
  have hconj := congrArg Complex.im (inner_conj_symm yw S.x)
  rw [Complex.conj_im] at hconj
  linarith

private lemma tOmega_nonneg (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    0 ≤ S.tOmega ω := by
  set yw := S.yOmega ω
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have hgap : ‖yw‖ ^ 2 ≤ (S.qH yw yw).re := by
    have h := S.qH_gap yw
    have hortho : ⟪S.g, yw⟫_ℂ = 0 := S.res_ortho_g ω hω S.x
    rwa [hortho, zero_smul, sub_zero] at h
  have hHw := H_yOmega S ω hω
  have hq : S.qH yw yw = ⟪yw, S.x⟫_ℂ + ((ω * ‖yw‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.qH_eq_inner_H yw ⟨yw, S.res_mem_DomH ω hω S.x⟩, hHw, inner_add_right, inner_smul_right,
      inner_self_ofReal, Complex.ofReal_mul]
  have hq_re : (S.qH yw yw).re = S.tOmega ω + ω * ‖yw‖ ^ 2 := by
    rw [hq, Complex.add_re, Complex.ofReal_re, inner_re_comm S yw S.x]
    rfl
  nlinarith [sq_nonneg ‖yw‖]

private lemma norm_yOmega_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    ‖S.yOmega ω‖ ≤ 1 / (Real.sqrt 2 * (1 - ω)) := by
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have h1 := norm_res_le S ω hω S.x
  have h2 := norm_x_le S
  have h3 : ‖S.x‖ / (1 - ω) ≤ (1 / Real.sqrt 2) / (1 - ω) :=
    div_le_div_of_nonneg_right h2 (le_of_lt h1ω)
  rw [div_div] at h3
  exact le_trans h1 h3

private lemma norm_yOmega_sq_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    ‖S.yOmega ω‖ ^ 2 ≤ 1 / (2 * (1 - ω) ^ 2) := by
  have h := norm_yOmega_le S ω hω
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have hsq : ‖S.yOmega ω‖ ^ 2 ≤ (1 / (Real.sqrt 2 * (1 - ω))) ^ 2 := by
    nlinarith [norm_nonneg (S.yOmega ω)]
  have heq : (1 / (Real.sqrt 2 * (1 - ω))) ^ 2 = 1 / (2 * (1 - ω) ^ 2) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma tOmega_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    S.tOmega ω ≤ 1 / (2 * (1 - ω)) := by
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have hcs : S.tOmega ω ≤ ‖S.x‖ * ‖S.yOmega ω‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) S.x (S.yOmega ω))
  have hx := norm_x_le S
  have hy := norm_yOmega_le S ω hω
  have hprod : ‖S.x‖ * ‖S.yOmega ω‖ ≤ (1 / Real.sqrt 2) * (1 / (Real.sqrt 2 * (1 - ω))) := by
    have hpos1 : 0 ≤ 1 / Real.sqrt 2 := by positivity
    exact mul_le_mul hx hy (norm_nonneg _) hpos1
  have heq : (1 / Real.sqrt 2) * (1 / (Real.sqrt 2 * (1 - ω))) = 1 / (2 * (1 - ω)) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith
  linarith

private lemma alphaDyn_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    S.alphaDyn ω ≤ 1 / (1 - ω ^ 2) := by
  have hω_neg : |(-ω)| < 1 := by rwa [abs_neg]
  have h1ω2 : 0 < 1 - ω ^ 2 := by
    have h := abs_lt.mp hω
    nlinarith
  set yp := S.yOmega ω
  set ym := S.yOmega (-ω)
  set s : S.V := (1 / 2 : ℂ) • (yp + ym)
  set d : S.V := (1 / 2 : ℂ) • (yp - ym)
  have hs_dom : s ∈ S.DomH :=
    S.DomH.smul_mem _ (S.DomH.add_mem (S.res_mem_DomH ω hω S.x) (S.res_mem_DomH (-ω) hω_neg S.x))
  have hd_dom : d ∈ S.DomH :=
    S.DomH.smul_mem _ (S.DomH.sub_mem (S.res_mem_DomH ω hω S.x) (S.res_mem_DomH (-ω) hω_neg S.x))
  have hgyp : ⟪S.g, yp⟫_ℂ = 0 := S.res_ortho_g ω hω S.x
  have hgym : ⟪S.g, ym⟫_ℂ = 0 := S.res_ortho_g (-ω) hω_neg S.x
  have hgs : ⟪S.g, s⟫_ℂ = 0 := by
    simp only [s, inner_smul_right, inner_add_right, hgyp, hgym, add_zero, mul_zero]
  have hgd : ⟪S.g, d⟫_ℂ = 0 := by
    simp only [d, inner_smul_right, inner_sub_right, hgyp, hgym, sub_zero, mul_zero]
  have hHyp := H_yOmega S ω hω
  have hHym := H_yOmega S (-ω) hω_neg
  have hHs : S.H ⟨s, hs_dom⟩ = S.x + (ω : ℂ) • d := by
    have hlin : (⟨s, hs_dom⟩ : S.DomH) =
        (1 / 2 : ℂ) • (⟨yp, S.res_mem_DomH ω hω S.x⟩ + ⟨ym, S.res_mem_DomH (-ω) hω_neg S.x⟩) := rfl
    rw [hlin, map_smul, map_add, hHyp, hHym]
    simp only [d, Complex.ofReal_neg, neg_smul, smul_add, smul_sub, smul_smul]
    module
  have hHd : S.H ⟨d, hd_dom⟩ = (ω : ℂ) • s := by
    have hlin : (⟨d, hd_dom⟩ : S.DomH) =
        (1 / 2 : ℂ) • (⟨yp, S.res_mem_DomH ω hω S.x⟩ - ⟨ym, S.res_mem_DomH (-ω) hω_neg S.x⟩) := rfl
    rw [hlin, map_smul, map_sub, hHyp, hHym]
    simp only [s, Complex.ofReal_neg, neg_smul, smul_add, smul_sub, smul_smul]
    module
  have hqdd_re : (S.qH d d).re = ω * (⟪d, s⟫_ℂ).re := by
    rw [S.qH_eq_inner_H d ⟨d, hd_dom⟩, hHd, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hd_gap : ‖d‖ ^ 2 ≤ (S.qH d d).re := by
    have h := S.qH_gap d
    rwa [hgd, zero_smul, sub_zero] at h
  have hd_norm : ‖d‖ ≤ |ω| * ‖s‖ := by
    have hcs : ω * (⟪d, s⟫_ℂ).re ≤ |ω| * (‖d‖ * ‖s‖) := by
      have h1 : |(⟪d, s⟫_ℂ).re| ≤ ‖d‖ * ‖s‖ :=
        le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) d s)
      have h2 := le_abs_self (ω * (⟪d, s⟫_ℂ).re)
      rw [abs_mul] at h2
      have h3 : |ω| * |(⟪d, s⟫_ℂ).re| ≤ |ω| * (‖d‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg ω)
      linarith
    have hstep : ‖d‖ ^ 2 ≤ |ω| * ‖s‖ * ‖d‖ := by linarith
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; exact mul_nonneg (abs_nonneg ω) (norm_nonneg s)
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      nlinarith
  have hqdd_le : (S.qH d d).re ≤ ω ^ 2 * ‖s‖ ^ 2 := by
    have hcs : ω * (⟪d, s⟫_ℂ).re ≤ |ω| * (‖d‖ * ‖s‖) := by
      have h1 : |(⟪d, s⟫_ℂ).re| ≤ ‖d‖ * ‖s‖ :=
        le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) d s)
      have h2 := le_abs_self (ω * (⟪d, s⟫_ℂ).re)
      rw [abs_mul] at h2
      have h3 : |ω| * |(⟪d, s⟫_ℂ).re| ≤ |ω| * (‖d‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg ω)
      linarith
    have hprod : |ω| * (‖d‖ * ‖s‖) ≤ |ω| ^ 2 * ‖s‖ ^ 2 := by
      have hnn1 : 0 ≤ |ω| := abs_nonneg ω
      have hnn2 : 0 ≤ ‖s‖ := norm_nonneg s
      nlinarith
    rw [sq_abs] at hprod
    linarith
  have hs_gap : ‖s‖ ^ 2 ≤ (S.qH s s).re := by
    have h := S.qH_gap s
    rwa [hgs, zero_smul, sub_zero] at h
  have hqss_re : (S.qH s s).re = (⟪S.x, s⟫_ℂ).re + (S.qH d d).re := by
    rw [S.qH_eq_inner_H s ⟨s, hs_dom⟩, hHs, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_re_comm S s S.x, inner_re_comm S s d]
    linarith
  have hs_bound : (1 - ω ^ 2) * ‖s‖ ^ 2 ≤ (⟪S.x, s⟫_ℂ).re := by
    linarith
  have hxs_nn : 0 ≤ (⟪S.x, s⟫_ℂ).re := by
    nlinarith [sq_nonneg ‖s‖]
  have hxs_sq : (⟪S.x, s⟫_ℂ).re ^ 2 ≤ (1 / 2) * ‖s‖ ^ 2 := by
    have hcs : |(⟪S.x, s⟫_ℂ).re| ≤ ‖S.x‖ * ‖s‖ :=
      le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) S.x s)
    have h1 : (⟪S.x, s⟫_ℂ).re ^ 2 ≤ ‖S.x‖ ^ 2 * ‖s‖ ^ 2 := by
      have hsq : |(⟪S.x, s⟫_ℂ).re| ^ 2 ≤ (‖S.x‖ * ‖s‖) ^ 2 := by
        nlinarith [abs_nonneg (⟪S.x, s⟫_ℂ).re]
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    have hx := norm_x_sq_le S
    nlinarith [sq_nonneg ‖s‖]
  have h2xs : 2 * (⟪S.x, s⟫_ℂ).re ≤ 1 / (1 - ω ^ 2) := by
    rw [le_div_iff₀ h1ω2]
    have hmul : (1 - ω ^ 2) * (⟪S.x, s⟫_ℂ).re ^ 2 ≤ (1 / 2) * (⟪S.x, s⟫_ℂ).re := by
      nlinarith
    by_cases h0 : (⟪S.x, s⟫_ℂ).re = 0
    · rw [h0]; norm_num
    · have hpos : 0 < (⟪S.x, s⟫_ℂ).re := lt_of_le_of_ne hxs_nn (Ne.symm h0)
      nlinarith
  have halpha : S.alphaDyn ω = 2 * (⟪S.x, s⟫_ℂ).re := by
    have hsum : yp + ym = (2 : ℂ) • s := by
      simp only [s, smul_smul]
      norm_num
    change (⟪S.x, yp + ym⟫_ℂ).re = 2 * (⟪S.x, s⟫_ℂ).re
    rw [hsum, inner_smul_right, Complex.mul_re]
    norm_num
  linarith

private lemma norm_uOmega_le (S : AdmissibleFormSystem) (ω : ℝ) (hω : |ω| < 1) :
    ‖S.uOmega ω‖ ≤ dispBoundU ω := by
  set yw := S.yOmega ω
  set uw := S.uOmega ω
  set tw := S.tOmega ω
  have h1ω : 0 < 1 - ω := by linarith [(abs_lt.mp hω).2]
  have htrk := S.trk_form ⟨yw, S.res_mem_DomH ω hω S.x⟩ ⟨yw, S.res_mem_DomH ω hω S.x⟩ 1 1 (by omega)
  have hHw := H_yOmega S ω hω
  have hX2 : (S.X ^ 2) yw = S.X (S.X yw) := rfl
  have hX1 : (S.X ^ 1) yw = S.X yw := by simp
  have hX0 : (S.X ^ (1 - 1)) yw = yw := by simp
  rw [hX1, hX2, hX0, hHw] at htrk
  have hsym1 : ⟪S.X (S.X yw), S.x + (ω : ℂ) • yw⟫_ℂ =
      ⟪S.X yw, S.X S.x⟫_ℂ + ((ω * ‖S.X yw‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.X_symm (S.X yw) (S.x + (ω : ℂ) • yw), map_add, map_smul, inner_add_right,
      inner_smul_right, inner_self_ofReal, Complex.ofReal_mul]
  have hsym2 : ⟪S.x + (ω : ℂ) • yw, S.X (S.X yw)⟫_ℂ =
      starRingEnd ℂ (⟪S.X yw, S.X S.x⟫_ℂ + ((ω * ‖S.X yw‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hsym1, inner_conj_symm]
  have hq_re : (S.qH (S.X yw) (S.X yw)).re =
      (⟪S.X yw, S.X S.x⟫_ℂ).re + ω * ‖S.X yw‖ ^ 2 + (1 / 2) * ‖yw‖ ^ 2 := by
    have hre := congrArg Complex.re htrk
    rw [hsym1, hsym2, inner_self_ofReal] at hre
    have h12 : (((1 : ℕ) : ℂ) / ((1 + 1 : ℕ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hhalf : (1 / 2 : ℂ) * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [h12, hhalf] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    linarith
  have hg_Xyw : ⟪S.g, S.X yw⟫_ℂ = (tw : ℂ) := by
    rw [← S.X_symm S.g yw]
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact inner_x_yOmega_im S ω hω
  have hgg : ⟪S.g, S.g⟫_ℂ = 1 := by
    rw [inner_self_ofReal, S.g_norm, one_pow, Complex.ofReal_one]
  have hguw : ⟪S.g, uw⟫_ℂ = 0 := by
    change ⟪S.g, S.X yw - ⟪S.g, S.X yw⟫_ℂ • S.g⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hgg, mul_one, sub_self]
  have hgv : ⟪S.g, S.v⟫_ℂ = 0 := by
    change ⟪S.g, S.X S.x - ⟪S.g, S.X S.x⟫_ℂ • S.g⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hgg, mul_one, sub_self]
  have hg_Xx : ⟪S.g, S.X S.x⟫_ℂ = ((‖S.x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← S.X_symm S.g S.x]
    exact inner_self_ofReal S S.x
  have hXyw_decomp : S.X yw = (tw : ℂ) • S.g + uw := by
    change S.X yw = (tw : ℂ) • S.g + (S.X yw - ⟪S.g, S.X yw⟫_ℂ • S.g)
    rw [hg_Xyw]
    abel
  have hXx_decomp : S.X S.x = ((‖S.x‖ ^ 2 : ℝ) : ℂ) • S.g + S.v := by
    change S.X S.x = ((‖S.x‖ ^ 2 : ℝ) : ℂ) • S.g + (S.X S.x - ⟪S.g, S.X S.x⟫_ℂ • S.g)
    rw [hg_Xx]
    abel
  have hXyw_sq : ‖S.X yw‖ ^ 2 = tw ^ 2 + ‖uw‖ ^ 2 := by
    have h0 : ⟪(tw : ℂ) • S.g, uw⟫_ℂ = 0 := by
      rw [inner_smul_left, hguw, mul_zero]
    calc
      ‖S.X yw‖ ^ 2 = ‖(tw : ℂ) • S.g + uw‖ ^ 2 := by rw [hXyw_decomp]
      _ = ‖(tw : ℂ) • S.g‖ ^ 2 + 2 * (⟪(tw : ℂ) • S.g, uw⟫_ℂ).re + ‖uw‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) _ _
      _ = tw ^ 2 + ‖uw‖ ^ 2 := by
        rw [h0, Complex.zero_re, mul_zero, add_zero, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, S.g_norm, mul_one, sq_abs]
  have hinner_re : (⟪S.X yw, S.X S.x⟫_ℂ).re = tw * ‖S.x‖ ^ 2 + (⟪uw, S.v⟫_ℂ).re := by
    rw [hXyw_decomp, hXx_decomp]
    have huwg : ⟪uw, S.g⟫_ℂ = 0 := by rw [← inner_conj_symm, hguw, map_zero]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hgv, huwg, mul_zero, add_zero, zero_add, hgg, mul_one, Complex.conj_ofReal]
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hgap : ‖uw‖ ^ 2 ≤ (S.qH (S.X yw) (S.X yw)).re := S.qH_gap (S.X yw)
  have hcs_uv : (⟪uw, S.v⟫_ℂ).re ≤ ‖uw‖ := by
    have h1 : (⟪uw, S.v⟫_ℂ).re ≤ ‖uw‖ * ‖S.v‖ :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) uw S.v)
    have hv := norm_v_le S
    nlinarith [norm_nonneg uw]
  have hquad_raw : (1 - ω) * ‖uw‖ ^ 2 ≤
      ‖uw‖ + tw * ‖S.x‖ ^ 2 + (1 / 2) * ‖yw‖ ^ 2 + ω * tw ^ 2 := by
    nlinarith [hgap, hq_re, hXyw_sq, hinner_re, hcs_uv]
  have htw_nn : 0 ≤ tw := tOmega_nonneg S ω hω
  have htw_le : tw ≤ 1 / (2 * (1 - ω)) := tOmega_le S ω hω
  have hyw_sq : ‖yw‖ ^ 2 ≤ 1 / (2 * (1 - ω) ^ 2) := norm_yOmega_sq_le S ω hω
  have hx_sq : ‖S.x‖ ^ 2 ≤ 1 / 2 := norm_x_sq_le S
  have htw_sq : tw ^ 2 ≤ 1 / (4 * (1 - ω) ^ 2) := by
    have h1 : tw ^ 2 ≤ (1 / (2 * (1 - ω))) ^ 2 := by nlinarith
    have h2 : (1 / (2 * (1 - ω))) ^ 2 = 1 / (4 * (1 - ω) ^ 2) := by field_simp; ring
    linarith
  have hconst_bound :
      tw * ‖S.x‖ ^ 2 + (1 / 2) * ‖yw‖ ^ 2 + ω * tw ^ 2 ≤
      (2 + max (-ω) 0) / (4 * (1 - ω) ^ 2) := by
    have ht1 : tw * ‖S.x‖ ^ 2 ≤ (1 - ω) / (4 * (1 - ω) ^ 2) := by
      have h1 : tw * ‖S.x‖ ^ 2 ≤ (1 / (2 * (1 - ω))) * (1 / 2) :=
        mul_le_mul htw_le hx_sq (sq_nonneg _) (by positivity)
      have h2 : (1 / (2 * (1 - ω))) * (1 / 2) = (1 - ω) / (4 * (1 - ω) ^ 2) := by
        field_simp; ring
      linarith
    have ht2 : (1 / 2) * ‖yw‖ ^ 2 ≤ 1 / (4 * (1 - ω) ^ 2) := by
      have h1 : (1 / 2) * (1 / (2 * (1 - ω) ^ 2)) = 1 / (4 * (1 - ω) ^ 2) := by field_simp; ring
      linarith
    have ht3 : ω * tw ^ 2 ≤ max ω 0 / (4 * (1 - ω) ^ 2) := by
      by_cases hω0 : 0 ≤ ω
      · rw [max_eq_left hω0]
        have h1 : ω * tw ^ 2 ≤ ω * (1 / (4 * (1 - ω) ^ 2)) :=
          mul_le_mul_of_nonneg_left htw_sq hω0
        have h2 : ω * (1 / (4 * (1 - ω) ^ 2)) = ω / (4 * (1 - ω) ^ 2) := by ring
        linarith
      · push Not at hω0
        rw [max_eq_right (le_of_lt hω0), zero_div]
        nlinarith [sq_nonneg tw]
    have hmax_id : (1 - ω) + 1 + max ω 0 = 2 + max (-ω) 0 := by
      by_cases hω0 : 0 ≤ ω
      · rw [max_eq_left hω0, max_eq_right (by linarith)]; ring
      · push Not at hω0
        rw [max_eq_right (le_of_lt hω0), max_eq_left (by linarith)]; ring
    have hsum :
        (1 - ω) / (4 * (1 - ω) ^ 2) + 1 / (4 * (1 - ω) ^ 2) + max ω 0 / (4 * (1 - ω) ^ 2) =
        (2 + max (-ω) 0) / (4 * (1 - ω) ^ 2) := by
      rw [← add_div, ← add_div, hmax_id]
    linarith
  have hquad : (1 - ω) * ‖uw‖ ^ 2 ≤ ‖uw‖ + (2 + max (-ω) 0) / (4 * (1 - ω) ^ 2) := by
    linarith
  set D : ℝ := 1 + (2 + max (-ω) 0) / (1 - ω)
  have hD_nn : 0 ≤ D := by
    have hm_nn : 0 ≤ max (-ω) 0 := le_max_right _ _
    have hnum : 0 ≤ 2 + max (-ω) 0 := by linarith
    have hdiv : 0 ≤ (2 + max (-ω) 0) / (1 - ω) := div_nonneg hnum (le_of_lt h1ω)
    linarith
  have hsq : (2 * (1 - ω) * ‖uw‖ - 1) ^ 2 ≤ D := by
    have hmul : 4 * (1 - ω) * ((1 - ω) * ‖uw‖ ^ 2) ≤
        4 * (1 - ω) * (‖uw‖ + (2 + max (-ω) 0) / (4 * (1 - ω) ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad (by linarith)
    have hsimp : 4 * (1 - ω) * ((2 + max (-ω) 0) / (4 * (1 - ω) ^ 2)) =
        (2 + max (-ω) 0) / (1 - ω) := by
      field_simp
    have hexp : (2 * (1 - ω) * ‖uw‖ - 1) ^ 2 =
        4 * (1 - ω) * ((1 - ω) * ‖uw‖ ^ 2) - 4 * (1 - ω) * ‖uw‖ + 1 := by ring
    linarith
  have hlin : 2 * (1 - ω) * ‖uw‖ - 1 ≤ Real.sqrt D := by
    have h1 : (2 * (1 - ω) * ‖uw‖ - 1) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
      rwa [Real.sq_sqrt hD_nn]
    nlinarith [Real.sqrt_nonneg D]
  change ‖uw‖ ≤ (1 + Real.sqrt D) / (2 * (1 - ω))
  rw [le_div_iff₀ (by linarith)]
  linarith

end Helpers

/-- Theorem 7.3 (Unconditional Off-Resonant Finite-Frequency Dispersion Bounds Across `𝒜`):
For every `S : AdmissibleFormSystem` and sub-resonant frequencies `|ω|, |ω₁|, |ω₂|, |ω₃| < 1`:
(1) Dynamic polarizability `α(ω) ≤ 1 / (1 - ω²)`;
(2) `t_ω ≤ 1 / (2 (1 - ω))`, `‖y_ω‖² ≤ 1 / (2 (1 - ω)²)`, and `‖u_ω‖ ≤ dispBoundU ω`;
(3) Third-order Orr--Ward term `‖⟪y_{ω₁}, u_{ω₂}⟫‖ ≤ dispBoundU ω₂ / (√2 (1 - ω₁))`;
(4) Fourth-order connected term `‖⟪u_{ω₁}, R(ω₂) u_{ω₃}⟫‖ ≤ dispBoundU ω₁ · dispBoundU ω₃ / (1 - ω₂)`
    and disconnected product `|t_{ω₁}| · ‖⟪y_{ω₂}, y_{ω₃}⟫‖ ≤ 1 / (4 (1 - ω₁)(1 - ω₂)(1 - ω₃))`;
(5) All Orr--Ward resolvent frequencies for Pockels (`|ω| < 1`), SHG (`2|ω| < 1`), Optical Kerr
    (`2|ω| < 1`), and THG (`3|ω| < 1`) lie strictly in `(-1, 1)`. -/
theorem thm_7_3_off_resonant_dispersion_bounds :
    (∀ (S : AdmissibleFormSystem) (ω : ℝ), |ω| < 1 →
      S.alphaDyn ω ≤ 1 / (1 - ω ^ 2) ∧
      S.tOmega ω ≤ 1 / (2 * (1 - ω)) ∧
      ‖S.yOmega ω‖ ^ 2 ≤ 1 / (2 * (1 - ω) ^ 2) ∧
      ‖S.uOmega ω‖ ≤ dispBoundU ω) ∧
    (∀ (S : AdmissibleFormSystem) (ω₁ ω₂ : ℝ), |ω₁| < 1 → |ω₂| < 1 →
      ‖⟪S.yOmega ω₁, S.uOmega ω₂⟫_ℂ‖ ≤ dispBoundU ω₂ / (Real.sqrt 2 * (1 - ω₁))) ∧
    (∀ (S : AdmissibleFormSystem) (ω₁ ω₂ ω₃ : ℝ), |ω₁| < 1 → |ω₂| < 1 → |ω₃| < 1 →
      ‖⟪S.uOmega ω₁, S.res ω₂ (S.uOmega ω₃)⟫_ℂ‖ ≤
        dispBoundU ω₁ * dispBoundU ω₃ / (1 - ω₂) ∧
      |S.tOmega ω₁| * ‖⟪S.yOmega ω₂, S.yOmega ω₃⟫_ℂ‖ ≤
        1 / (4 * (1 - ω₁) * (1 - ω₂) * (1 - ω₃))) ∧
    (∀ ω : ℝ,
      (|ω| < 1 → |(-ω)| < 1 ∧ |(0 : ℝ)| < 1) ∧
      (2 * |ω| < 1 → |2 * ω| < 1 ∧ |(-2 * ω)| < 1 ∧ |ω| < 1 ∧ |(-ω)| < 1) ∧
      (3 * |ω| < 1 → |3 * ω| < 1 ∧ |(-3 * ω)| < 1 ∧ |2 * ω| < 1 ∧ |(-2 * ω)| < 1 ∧ |ω| < 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S ω hω
    exact ⟨alphaDyn_le S ω hω, tOmega_le S ω hω, norm_yOmega_sq_le S ω hω, norm_uOmega_le S ω hω⟩
  · intro S ω₁ ω₂ hω₁ hω₂
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.yOmega ω₁) (S.uOmega ω₂)
    have hy := norm_yOmega_le S ω₁ hω₁
    have hu := norm_uOmega_le S ω₂ hω₂
    have h1ω₁ : 0 < 1 - ω₁ := by linarith [(abs_lt.mp hω₁).2]
    have hpos : 0 ≤ 1 / (Real.sqrt 2 * (1 - ω₁)) := by positivity
    have hprod : ‖S.yOmega ω₁‖ * ‖S.uOmega ω₂‖ ≤
        (1 / (Real.sqrt 2 * (1 - ω₁))) * dispBoundU ω₂ :=
      mul_le_mul hy hu (norm_nonneg _) hpos
    have heq : (1 / (Real.sqrt 2 * (1 - ω₁))) * dispBoundU ω₂ =
        dispBoundU ω₂ / (Real.sqrt 2 * (1 - ω₁)) := by ring
    linarith
  · intro S ω₁ ω₂ ω₃ hω₁ hω₂ hω₃
    have h1ω₁ : 0 < 1 - ω₁ := by linarith [(abs_lt.mp hω₁).2]
    have h1ω₂ : 0 < 1 - ω₂ := by linarith [(abs_lt.mp hω₂).2]
    have h1ω₃ : 0 < 1 - ω₃ := by linarith [(abs_lt.mp hω₃).2]
    constructor
    · have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.uOmega ω₁) (S.res ω₂ (S.uOmega ω₃))
      have hres := norm_res_le S ω₂ hω₂ (S.uOmega ω₃)
      have hu₁ := norm_uOmega_le S ω₁ hω₁
      have hu₃ := norm_uOmega_le S ω₃ hω₃
      have hres2 : ‖S.res ω₂ (S.uOmega ω₃)‖ ≤ dispBoundU ω₃ / (1 - ω₂) :=
        le_trans hres (div_le_div_of_nonneg_right hu₃ (le_of_lt h1ω₂))
      have hnn1 : 0 ≤ dispBoundU ω₁ := le_trans (norm_nonneg _) hu₁
      have hprod : ‖S.uOmega ω₁‖ * ‖S.res ω₂ (S.uOmega ω₃)‖ ≤
          dispBoundU ω₁ * (dispBoundU ω₃ / (1 - ω₂)) :=
        mul_le_mul hu₁ hres2 (norm_nonneg _) hnn1
      have heq : dispBoundU ω₁ * (dispBoundU ω₃ / (1 - ω₂)) =
          dispBoundU ω₁ * dispBoundU ω₃ / (1 - ω₂) := by ring
      linarith
    · have ht_nn := tOmega_nonneg S ω₁ hω₁
      rw [abs_of_nonneg ht_nn]
      have ht := tOmega_le S ω₁ hω₁
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.yOmega ω₂) (S.yOmega ω₃)
      have hy₂ := norm_yOmega_le S ω₂ hω₂
      have hy₃ := norm_yOmega_le S ω₃ hω₃
      have hy23 : ‖S.yOmega ω₂‖ * ‖S.yOmega ω₃‖ ≤
          (1 / (Real.sqrt 2 * (1 - ω₂))) * (1 / (Real.sqrt 2 * (1 - ω₃))) := by
        have hpos2 : 0 ≤ 1 / (Real.sqrt 2 * (1 - ω₂)) := by positivity
        exact mul_le_mul hy₂ hy₃ (norm_nonneg _) hpos2
      have hprod : S.tOmega ω₁ * ‖⟪S.yOmega ω₂, S.yOmega ω₃⟫_ℂ‖ ≤
          (1 / (2 * (1 - ω₁))) *
          ((1 / (Real.sqrt 2 * (1 - ω₂))) * (1 / (Real.sqrt 2 * (1 - ω₃)))) := by
        have hpos1 : 0 ≤ 1 / (2 * (1 - ω₁)) := by positivity
        exact mul_le_mul ht (le_trans hcs hy23) (norm_nonneg _) hpos1
      have heq :
          (1 / (2 * (1 - ω₁))) *
          ((1 / (Real.sqrt 2 * (1 - ω₂))) * (1 / (Real.sqrt 2 * (1 - ω₃)))) =
          1 / (4 * (1 - ω₁) * (1 - ω₂) * (1 - ω₃)) := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp
        nlinarith
      linarith
  · intro ω
    refine ⟨?_, ?_, ?_⟩
    · intro h
      refine ⟨by rwa [abs_neg], by norm_num⟩
    · intro h
      have h1 : |ω| < 1 := by linarith [abs_nonneg ω]
      have h2 : |2 * ω| = 2 * |ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm2 : |-2 * ω| = 2 * |ω| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine ⟨by linarith, by linarith, h1, by rwa [abs_neg]⟩
    · intro h
      have h1 : |ω| < 1 := by linarith [abs_nonneg ω]
      have h2 : |2 * ω| = 2 * |ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm2 : |-2 * ω| = 2 * |ω| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : |3 * ω| = 3 * |ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hm3 : |-3 * ω| = 3 * |ω| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      refine ⟨by linarith, by linarith, by linarith [abs_nonneg ω], by linarith [abs_nonneg ω], h1⟩

end KuzykLimits
