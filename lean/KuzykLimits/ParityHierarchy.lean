/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core
public import KuzykLimits.MagneticLocalization
public import KuzykLimits.GevreyStark
public import KuzykLimits.SingleCellCertificate

/-!
# A Priori Complex-Disk Radii, Iterative Parity Gap-Defect Identities, and 768-Subcell Tiling

Proves `KuzykLimits.lem_5_2_apriori_radii_and_parity_hierarchy` (Lemma 5.2, Eq. (5.2),
Block 6 complex-field parity identities, adaptive 64-grid 768-subcell covering, rational
`LDL^T` duality soundness, and Theorem 5.3 Eq. (5.3) rational check).
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

/-- Section 5 (A Priori Complex-Disk Radii Lemma 5.2, Gap-Defect Parity Identities Eq. (5.2),
768-Subcell Dyadic Tiling, Rational `LDL^T` Duality Soundness, and Eq. (5.3) Check). -/
theorem lem_5_2_apriori_radii_and_parity_hierarchy :
    (∀ S : AdmissibleFormSystem,
      0 ≤ (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re ∧
      (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re ≤ 5 / 4 ∧
      ‖⟪S.g, (S.X ^ 3) S.g⟫_ℂ‖ ≤ 1 / Real.sqrt 2 ∧
      ‖⟪S.g, (S.X ^ 2) S.y⟫_ℂ‖ ≤ 1 / Real.sqrt 2 ∧
      ‖⟪S.g, (S.X ^ 3) S.y⟫_ℂ‖ ≤ 1 / 4 + (1 + Real.sqrt 3) / 2 ∧
      ‖⟪S.g, S.X S.z⟫_ℂ‖ ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ∧
      ‖⟪S.g, (S.X ^ 2) S.z⟫_ℂ‖ ≤ (1 + Real.sqrt 3) / 2 ∧
      (∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.g⟫_ℂ‖ ≤
        (Nat.factorial (p / 2) : ℝ) * (Nat.factorial ((p + 1) / 2) : ℝ)) ∧
      (∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.y⟫_ℂ‖ ≤ (1 / Real.sqrt 2) * (Nat.factorial p : ℝ)) ∧
      (∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.z⟫_ℂ‖ ≤ ((1 + Real.sqrt 3) / 2) * (Nat.factorial p : ℝ))) ∧
    (∀ S : AdmissibleFormSystem,
      (S.gapForm S.x S.x).re + (S.gapForm S.y S.y).re = 1 / 2 - S.t - ‖S.x - S.y‖ ^ 2 ∧
      ⟪S.g, (S.X ^ 3) S.g⟫_ℂ = -S.gapForm S.x ((S.X ^ 2) S.g) ∧
      ⟪S.g, (S.X ^ 2) S.y⟫_ℂ = -S.gapForm S.x ((1 / 2 : ℂ) • (S.X ^ 2) S.g + S.X S.y) ∧
      ⟪S.g, S.X S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ ∧
      ⟪S.g, S.X S.z⟫_ℂ =
        -S.gapForm S.x ((1 / 2 : ℂ) • (S.X ^ 2) S.g + S.X S.y) - S.gapForm S.y (S.X S.y)) ∧
    dyadicSubcellCount 64 = 768 ∧
    (∀ m t : ℝ, 0 ≤ m → m ≤ 1 / 2 → 2 * m ^ 2 ≤ t → t ≤ m →
      ∃ i j : ℕ, i < 64 ∧ i ^ 2 / 64 ≤ j ∧ j ≤ i ∧
        (i : ℝ) / 128 ≤ m ∧ m ≤ ((i + 1 : ℕ) : ℝ) / 128 ∧
        (j : ℝ) / 128 ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / 128) ∧
    (∀ (k : ℕ) (L M : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ),
      (∀ r : Fin k, 0 ≤ d r) →
      (∀ v : Fin k → ℝ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, v i * M i j * v j) →
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, (∑ r : Fin k, L i r * d r * L j r) * M i j) ∧
    ((27 : ℚ) * (86594664412307456194797979 / 278313880780800000000000000 : ℚ) ^ 4 <
      (709247 / 1000000 : ℚ) ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Lemma 5.2 explicit complex-disk radii on `Φ₅`
    intro S
    have hxLe : ‖S.x‖ ≤ 1 / Real.sqrt 2 := by
      have hm : ‖S.x‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact S.m_le_half
      nlinarith [norm_nonneg S.x, div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_nonneg 2)]
    have hyLe : ‖S.y‖ ≤ 1 / Real.sqrt 2 := by
      have hl : ‖S.y‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_trans S.l_le_t (le_trans S.t_le_m S.m_le_half)
      nlinarith [norm_nonneg S.y, div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_nonneg 2)]
    have hzLe : ‖S.z‖ ≤ (1 + Real.sqrt 3) / 2 :=
      le_trans (le_trans (S.norm_R_le S.u) (S.norm_Q_le S.u)) S.norm_u_le
    have hX2g_eq : ⟪S.g, (S.X ^ 2) S.g⟫_ℂ = (S.m : ℂ) := by
      rw [pow_two, Module.End.mul_apply, ← S.X_symm]
      exact S.inner_self_eq_ofReal_norm_sq S.x
    have hM4_norm : (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re = ‖(S.X ^ 2) S.g‖ ^ 2 := by
      have heq : ⟪S.g, (S.X ^ 4) S.g⟫_ℂ = ⟪(S.X ^ 2) S.g, (S.X ^ 2) S.g⟫_ℂ := by
        rw [S.X_pow_symm 2, ← Module.End.mul_apply, ← pow_add]
      rw [heq, S.inner_self_re_eq_norm_sq]
    have hM4_nn : 0 ≤ (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re := by rw [hM4_norm]; exact sq_nonneg _
    have hM4_le : (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re ≤ 5 / 4 := by
      rw [hM4_norm, S.norm_sq_eq_Q_add_g ((S.X ^ 2) S.g), hX2g_eq, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hv : S.Q ((S.X ^ 2) S.g) = S.v := by
        simp [AdmissibleFormSystem.v, AdmissibleFormSystem.x, pow_two]
      rw [hv]
      have hm0 : 0 ≤ S.m := sq_nonneg _
      have hm12 : S.m ≤ 1 / 2 := S.m_le_half
      have hv1 : ‖S.v‖ ^ 2 ≤ 1 := by linarith [S.norm_v_sq_le]
      nlinarith
    have hx_g0 : ⟪S.x, S.g⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      change starRingEnd ℂ ⟪S.g, S.X S.g⟫_ℂ = 0
      rw [S.X_centered, map_zero]
    have hm3_le : ‖⟪S.g, (S.X ^ 3) S.g⟫_ℂ‖ ≤ 1 / Real.sqrt 2 := by
      have heq : ⟪S.g, (S.X ^ 3) S.g⟫_ℂ = ⟪S.x, S.v⟫_ℂ := by
        rw [AdmissibleFormSystem.v, S.inner_Q_right, hx_g0, zero_mul, sub_zero,
          AdmissibleFormSystem.x, S.X_symm]
        change ⟪S.g, (S.X ^ 3) S.g⟫_ℂ = ⟪S.g, (S.X * S.X ^ 2) S.g⟫_ℂ
        rw [← pow_succ']
      rw [heq]
      calc ‖⟪S.x, S.v⟫_ℂ‖ ≤ ‖S.x‖ * ‖S.v‖ := norm_inner_le_norm _ _
        _ ≤ (1 / Real.sqrt 2) * 1 := mul_le_mul hxLe S.norm_v_le_one (norm_nonneg _) (by positivity)
        _ = 1 / Real.sqrt 2 := mul_one _
    have hN2_le : ‖⟪S.g, (S.X ^ 2) S.y⟫_ℂ‖ ≤ 1 / Real.sqrt 2 := by
      have heq : ⟪S.g, (S.X ^ 2) S.y⟫_ℂ = ⟪S.v, S.y⟫_ℂ := by
        rw [AdmissibleFormSystem.v, S.inner_Q_left]
        change ⟪S.g, (S.X ^ 2) S.y⟫_ℂ = ⟪S.X S.x, S.y⟫_ℂ - ⟪S.X S.x, S.g⟫_ℂ * ⟪S.g, S.R S.x⟫_ℂ
        rw [S.R_ortho_g, mul_zero, sub_zero,
          show S.X S.x = (S.X ^ 2) S.g from by simp [AdmissibleFormSystem.x, pow_two],
          S.X_pow_symm 2]
      rw [heq]
      calc ‖⟪S.v, S.y⟫_ℂ‖ ≤ ‖S.v‖ * ‖S.y‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (1 / Real.sqrt 2) := mul_le_mul S.norm_v_le_one hyLe (norm_nonneg _) (by norm_num)
        _ = 1 / Real.sqrt 2 := one_mul _
    have hN3_le : ‖⟪S.g, (S.X ^ 3) S.y⟫_ℂ‖ ≤ 1 / 4 + (1 + Real.sqrt 3) / 2 := by
      have heq : ⟪S.g, (S.X ^ 3) S.y⟫_ℂ = (S.m : ℂ) * (S.t : ℂ) + ⟪S.v, S.u⟫_ℂ := by
        have h1 : ⟪S.g, (S.X ^ 3) S.y⟫_ℂ = ⟪(S.X ^ 2) S.g, S.X S.y⟫_ℂ := by
          rw [S.X_pow_symm 2, ← Module.End.mul_apply, ← pow_succ]
        rw [h1, AdmissibleFormSystem.v, AdmissibleFormSystem.u, S.inner_Q_Q]
        have h2 : S.X S.x = (S.X ^ 2) S.g := by simp [AdmissibleFormSystem.x, pow_two]
        have h3 : ⟪(S.X ^ 2) S.g, S.g⟫_ℂ = (S.m : ℂ) := by
          rw [← inner_conj_symm, hX2g_eq, Complex.conj_ofReal]
        have h4 : ⟪S.g, S.X S.y⟫_ℂ = (S.t : ℂ) := by
          rw [← S.X_symm]; exact S.inner_x_y_eq_t
        rw [h2, h3, h4]; ring
      rw [heq]
      have hmt : ‖(S.m : ℂ) * (S.t : ℂ)‖ ≤ 1 / 4 := by
        have hm0 : 0 ≤ S.m := sq_nonneg _
        have ht0 : 0 ≤ S.t := le_trans S.l_nonneg S.l_le_t
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hm0 ht0)]
        have hm12 := S.m_le_half
        have ht12 := le_trans S.t_le_m hm12
        nlinarith
      have hvu : ‖⟪S.v, S.u⟫_ℂ‖ ≤ (1 + Real.sqrt 3) / 2 := by
        calc ‖⟪S.v, S.u⟫_ℂ‖ ≤ ‖S.v‖ * ‖S.u‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ((1 + Real.sqrt 3) / 2) := mul_le_mul S.norm_v_le_one S.norm_u_le (norm_nonneg _) (by norm_num)
          _ = (1 + Real.sqrt 3) / 2 := one_mul _
      exact le_trans (norm_add_le _ _) (add_le_add hmt hvu)
    have hK1_eq : ⟪S.g, S.X S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ := by
      rw [← S.X_symm]
      change ⟪S.x, S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ
      rw [← S.H_y, ← inner_conj_symm, ← S.qH_eq_inner_H S.z ⟨S.y, S.R_mem_DomH S.x⟩, S.qH_conj_symm]
      change S.qH S.y (S.R S.u) = ⟪S.y, S.X S.y⟫_ℂ
      have hQu : S.Q S.u = S.u := S.Q_eq_self_of_ortho (S.inner_g_Q _)
      rw [S.qH_phi_R, hQu, AdmissibleFormSystem.u, S.inner_Q_right]
      change ⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ
      rw [S.inner_R_g, zero_mul, sub_zero]
    have hK1_le : ‖⟪S.g, S.X S.z⟫_ℂ‖ ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
      rw [hK1_eq]
      have heq : ⟪S.y, S.X S.y⟫_ℂ = ⟪S.y, S.u⟫_ℂ := by
        rw [AdmissibleFormSystem.u, S.inner_Q_right]
        change ⟪S.y, S.X S.y⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ
        rw [S.inner_R_g, zero_mul, sub_zero]
      rw [heq]
      calc ‖⟪S.y, S.u⟫_ℂ‖ ≤ ‖S.y‖ * ‖S.u‖ := norm_inner_le_norm _ _
        _ ≤ (1 / Real.sqrt 2) * ((1 + Real.sqrt 3) / 2) :=
            mul_le_mul hyLe S.norm_u_le (norm_nonneg _) (by positivity)
        _ = (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by ring
    have hK2_le : ‖⟪S.g, (S.X ^ 2) S.z⟫_ℂ‖ ≤ (1 + Real.sqrt 3) / 2 := by
      have heq : ⟪S.g, (S.X ^ 2) S.z⟫_ℂ = ⟪S.v, S.z⟫_ℂ := by
        rw [AdmissibleFormSystem.v, S.inner_Q_left]
        change ⟪S.g, (S.X ^ 2) S.z⟫_ℂ = ⟪S.X S.x, S.z⟫_ℂ - ⟪S.X S.x, S.g⟫_ℂ * ⟪S.g, S.R S.u⟫_ℂ
        rw [S.R_ortho_g, mul_zero, sub_zero,
          show S.X S.x = (S.X ^ 2) S.g from by simp [AdmissibleFormSystem.x, pow_two],
          S.X_pow_symm 2]
      rw [heq]
      calc ‖⟪S.v, S.z⟫_ℂ‖ ≤ ‖S.v‖ * ‖S.z‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ((1 + Real.sqrt 3) / 2) := mul_le_mul S.norm_v_le_one hzLe (norm_nonneg _) (by norm_num)
        _ = (1 + Real.sqrt 3) / 2 := one_mul _
    have hGp : ∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.g⟫_ℂ‖ ≤
        (Nat.factorial (p / 2) : ℝ) * (Nat.factorial ((p + 1) / 2) : ℝ) := by
      intro p
      have hp : p / 2 + (p + 1) / 2 = p := by omega
      have heq : ⟪S.g, (S.X ^ p) S.g⟫_ℂ = ⟪(S.X ^ (p / 2)) S.g, (S.X ^ ((p + 1) / 2)) S.g⟫_ℂ := by
        rw [S.X_pow_symm (p / 2), ← Module.End.mul_apply, ← pow_add, hp]
      rw [heq]
      exact le_trans (norm_inner_le_norm _ _)
        (mul_le_mul (GevreyStark.norm_X_pow_g_le S _) (GevreyStark.norm_X_pow_g_le S _)
          (norm_nonneg _) (Nat.cast_nonneg _))
    have hNp : ∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.y⟫_ℂ‖ ≤ (1 / Real.sqrt 2) * (Nat.factorial p : ℝ) := by
      intro p
      rw [← S.X_pow_symm p]
      calc ‖⟪(S.X ^ p) S.g, S.y⟫_ℂ‖ ≤ ‖(S.X ^ p) S.g‖ * ‖S.y‖ := norm_inner_le_norm _ _
        _ ≤ (Nat.factorial p : ℝ) * (1 / Real.sqrt 2) :=
            mul_le_mul (GevreyStark.norm_X_pow_g_le S p) hyLe (norm_nonneg _) (Nat.cast_nonneg _)
        _ = (1 / Real.sqrt 2) * (Nat.factorial p : ℝ) := by ring
    have hKp : ∀ p : ℕ, ‖⟪S.g, (S.X ^ p) S.z⟫_ℂ‖ ≤ ((1 + Real.sqrt 3) / 2) * (Nat.factorial p : ℝ) := by
      intro p
      rw [← S.X_pow_symm p]
      calc ‖⟪(S.X ^ p) S.g, S.z⟫_ℂ‖ ≤ ‖(S.X ^ p) S.g‖ * ‖S.z‖ := norm_inner_le_norm _ _
        _ ≤ (Nat.factorial p : ℝ) * ((1 + Real.sqrt 3) / 2) :=
            mul_le_mul (GevreyStark.norm_X_pow_g_le S p) hzLe (norm_nonneg _) (Nat.cast_nonneg _)
        _ = ((1 + Real.sqrt 3) / 2) * (Nat.factorial p : ℝ) := by ring
    exact ⟨hM4_nn, hM4_le, hm3_le, hN2_le, hN3_le, hK1_le, hK2_le, hGp, hNp, hKp⟩
  · -- Part 2: Eq. (5.2) & Block 6 complex-field parity gap-defect identities
    intro S
    have hDxx : (S.gapForm S.x S.x).re = 1 / 2 - S.m := by
      rw [AdmissibleFormSystem.gapForm, S.qH_x_x, S.Q_x, Complex.sub_re, S.inner_self_re_eq_norm_sq]
      norm_num; rfl
    have hDyy : (S.gapForm S.y S.y).re = S.t - S.l := by
      rw [AdmissibleFormSystem.gapForm, AdmissibleFormSystem.y, S.qH_R_self, S.R_symm, S.Q_R,
        Complex.sub_re, S.inner_self_re_eq_norm_sq]
      rfl
    have hdiff : ‖S.x - S.y‖ ^ 2 = S.m - 2 * S.t + S.l := by
      rw [← S.inner_self_re_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      have hxx := S.inner_self_re_eq_norm_sq S.x
      have hyy := S.inner_self_re_eq_norm_sq S.y
      have hyx : (⟪S.y, S.x⟫_ℂ).re = S.t := by rw [← inner_conj_symm, Complex.conj_re]; rfl
      simp only [Complex.sub_re, hxx, hyy, hyx]
      change S.m - S.t - (S.t - S.l) = S.m - 2 * S.t + S.l
      ring
    have hEq52 : (S.gapForm S.x S.x).re + (S.gapForm S.y S.y).re = 1 / 2 - S.t - ‖S.x - S.y‖ ^ 2 := by
      linarith
    have hx_g0 : ⟪S.x, S.g⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      change starRingEnd ℂ ⟪S.g, S.X S.g⟫_ℂ = 0
      rw [S.X_centered, map_zero]
    have hq_x_X2g : S.qH S.x ((S.X ^ 2) S.g) = 0 := by
      have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 1 2 (by decide)
      simp only [pow_one, S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
        Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one, Nat.cast_ofNat] at h
      change S.qH (S.X S.g) ((S.X ^ 2) S.g) = 0
      rw [h, show (2 - 1 : ℕ) = 1 from rfl, pow_one, S.X_centered, mul_zero]
    have hq_x_Xy : S.qH S.x (S.X S.y) = (1 / 2 : ℂ) * ⟪S.g, (S.X ^ 3) S.g⟫_ℂ := by
      have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.y, S.R_mem_DomH S.x⟩ 1 1 (by decide)
      simp only [pow_one, S.H_g, S.H_y, inner_zero_left, mul_zero, add_zero,
        Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one] at h
      change S.qH (S.X S.g) (S.X S.y) = (1 / 2 : ℂ) * ⟪S.g, (S.X ^ 3) S.g⟫_ℂ
      rw [h, show (1 + 1 : ℕ) = 2 from rfl]
      have hX2 : ⟪(S.X ^ 2) S.g, S.x⟫_ℂ = ⟪S.g, (S.X ^ 3) S.g⟫_ℂ := by
        rw [S.X_pow_symm 2, AdmissibleFormSystem.x]
        change ⟪S.g, (S.X ^ 2 * S.X) S.g⟫_ℂ = ⟪S.g, (S.X ^ 3) S.g⟫_ℂ
        rw [← pow_succ]
      have hgy : ⟪S.g, S.y⟫_ℂ = 0 := S.R_ortho_g S.x
      rw [hX2, hgy]; norm_num
    have hq_y_Xy : S.qH S.y (S.X S.y) = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ := by
      rw [← S.qH_conj_symm, S.qH_eq_inner_H _ ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y, inner_conj_symm,
        AdmissibleFormSystem.x, S.X_symm]
      change ⟪S.g, (S.X * S.X) S.y⟫_ℂ = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ
      rw [← pow_two]
    have hB6_1 : ⟪S.g, (S.X ^ 3) S.g⟫_ℂ = -S.gapForm S.x ((S.X ^ 2) S.g) := by
      rw [AdmissibleFormSystem.gapForm, hq_x_X2g, S.inner_Q_Q, hx_g0, zero_mul, sub_zero,
        zero_sub, neg_neg, AdmissibleFormSystem.x, S.X_symm]
      change ⟪S.g, (S.X ^ 3) S.g⟫_ℂ = ⟪S.g, (S.X * S.X ^ 2) S.g⟫_ℂ
      rw [← pow_succ']
    have hB6_2 : ⟪S.g, (S.X ^ 2) S.y⟫_ℂ =
        -S.gapForm S.x ((1 / 2 : ℂ) • (S.X ^ 2) S.g + S.X S.y) := by
      rw [S.gapForm_add_right, S.gapForm_smul_right]
      have hD_x_Xy : S.gapForm S.x (S.X S.y) =
          (1 / 2 : ℂ) * ⟪S.g, (S.X ^ 3) S.g⟫_ℂ - ⟪S.g, (S.X ^ 2) S.y⟫_ℂ := by
        rw [AdmissibleFormSystem.gapForm, hq_x_Xy, S.inner_Q_Q, hx_g0, zero_mul, sub_zero,
          AdmissibleFormSystem.x, S.X_symm]
        change (1 / 2 : ℂ) * ⟪S.g, (S.X ^ 3) S.g⟫_ℂ - ⟪S.g, (S.X * S.X) S.y⟫_ℂ = _
        rw [← pow_two]
      have hD_x_X2g : S.gapForm S.x ((S.X ^ 2) S.g) = -⟪S.g, (S.X ^ 3) S.g⟫_ℂ := by
        rw [hB6_1, neg_neg]
      rw [hD_x_X2g, hD_x_Xy]; ring
    have hB6_3 : ⟪S.g, S.X S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ := by
      rw [← S.X_symm]
      change ⟪S.x, S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ
      rw [← S.H_y, ← inner_conj_symm, ← S.qH_eq_inner_H S.z ⟨S.y, S.R_mem_DomH S.x⟩, S.qH_conj_symm]
      change S.qH S.y (S.R S.u) = ⟪S.y, S.X S.y⟫_ℂ
      have hQu : S.Q S.u = S.u := S.Q_eq_self_of_ortho (S.inner_g_Q _)
      rw [S.qH_phi_R, hQu, AdmissibleFormSystem.u, S.inner_Q_right]
      change ⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ
      rw [S.inner_R_g, zero_mul, sub_zero]
    have hD_y_Xy : S.gapForm S.y (S.X S.y) = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ - ⟪S.y, S.X S.y⟫_ℂ := by
      rw [AdmissibleFormSystem.gapForm, hq_y_Xy, S.inner_Q_Q]
      change ⟪S.g, (S.X ^ 2) S.y⟫_ℂ - (⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ) = _
      rw [S.inner_R_g, zero_mul, sub_zero]
    have hB6_4 : ⟪S.g, S.X S.z⟫_ℂ =
        -S.gapForm S.x ((1 / 2 : ℂ) • (S.X ^ 2) S.g + S.X S.y) - S.gapForm S.y (S.X S.y) := by
      rw [← hB6_2, hD_y_Xy, hB6_3]; ring
    exact ⟨hEq52, hB6_1, hB6_2, hB6_3, hB6_4⟩
  · -- Part 3: `dyadicSubcellCount 64 = 768`
    decide
  · -- Part 4: Full covering of `{0 ≤ m ≤ 1/2, 2 m² ≤ t ≤ m}` by 64-grid cells
    intro m t hm0 hm12 hpar htm
    set i : ℕ := min 63 ⌊128 * m⌋₊
    set j : ℕ := min i ⌊128 * t⌋₊
    have hi64 : i < 64 := by omega
    have hji : j ≤ i := Nat.min_le_left _ _
    have hm_lo : (i : ℝ) / 128 ≤ m := by
      have h1 : (i : ℝ) ≤ (⌊128 * m⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
      have h2 : (⌊128 * m⌋₊ : ℝ) ≤ 128 * m := Nat.floor_le (by linarith)
      linarith
    have hm_hi : m ≤ ((i + 1 : ℕ) : ℝ) / 128 := by
      by_cases h63 : ⌊128 * m⌋₊ < 63
      · have hi_eq : i = ⌊128 * m⌋₊ := Nat.min_eq_right (by omega)
        rw [hi_eq]
        have hlt : 128 * m < ((⌊128 * m⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (128 * m)
        linarith
      · have hi_eq : i = 63 := Nat.min_eq_left (by omega)
        rw [hi_eq]; norm_num; linarith
    have ht_lo : (j : ℝ) / 128 ≤ t := by
      have h1 : (j : ℝ) ≤ (⌊128 * t⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
      have h2 : (⌊128 * t⌋₊ : ℝ) ≤ 128 * t := Nat.floor_le (by nlinarith)
      linarith
    have ht_hi : t ≤ ((j + 1 : ℕ) : ℝ) / 128 := by
      by_cases hlt : ⌊128 * t⌋₊ < i
      · have hj_eq : j = ⌊128 * t⌋₊ := Nat.min_eq_right (by omega)
        rw [hj_eq]
        have h1 : 128 * t < ((⌊128 * t⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (128 * t)
        linarith
      · have hj_eq : j = i := Nat.min_eq_left (by omega)
        rw [hj_eq]; linarith
    have hij_par : i ^ 2 / 64 ≤ j := by
      have h1 : (i : ℝ) ^ 2 / 64 ≤ 128 * t := by
        have hsq : ((i : ℝ) / 128) ^ 2 ≤ m ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm_lo 2
        nlinarith
      have hnat : i ^ 2 / 64 ≤ ⌊128 * t⌋₊ := by
        rw [Nat.le_floor_iff (by nlinarith)]
        have hdiv : ((i ^ 2 / 64 : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 / 64 := by
          have := Nat.cast_div_le (m := i ^ 2) (n := 64) (α := ℝ)
          simpa using this
        linarith
      have hi2 : i ^ 2 / 64 ≤ i := by
        have hmul : i ^ 2 ≤ 64 * i := by nlinarith
        exact Nat.div_le_of_le_mul (by omega)
      exact le_min hi2 hnat
    exact ⟨i, j, hi64, hij_par, hji, hm_lo, hm_hi, ht_lo, ht_hi⟩
  · -- Part 5: Rational / real `LDL^T` dual trace positivity
    intro k L M d hd hM
    exact ldlt_trace_nonneg_real L M d hd hM
  · -- Part 6: Exact rational arithmetic check of Theorem 5.3 Eq. (5.3)
    norm_num

end KuzykLimits
