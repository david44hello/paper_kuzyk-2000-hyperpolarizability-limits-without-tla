/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import KuzykLimits.Core

/-!
# Continuum Spectral and Resolvent Enclosure Error Propagation (Section 6.1)

Proves `KuzykLimits.sec_6_1_continuum_enclosure_propagation`, establishing the unconditional
real Hilbert-space error-propagation inequalities used to certify the continuum Dirichlet
witnesses of Section 6:
1. Two-sided ground-state norm guard `‖G - g‖ ≤ |‖G‖ - 1| + 2 D₀`;
2. Dipole-center error bound `|⟪g, W g⟫| ≤ |⟪G, W G⟫| + K (1 + ‖G‖) δ_g`;
3. Observable error propagation bounds `ε_t`, `ε_l`, `ε_{yy}`, `ε_{yz}` from
   `(δ_g, δ_m, δ_y, δ_z)`.
-/

@[expose] public section

namespace KuzykLimits

section Helpers

private lemma ground_state_norm_guard
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g G : E) (D₀ : ℝ)
    (hg : ‖g‖ = 1) (hGg : 0 ≤ inner ℝ G g) (hD₀ : 0 ≤ D₀)
    (hQG : ‖G - inner ℝ g G • g‖ ≤ D₀) (hDG : D₀ ≤ ‖G‖) :
    ‖G - g‖ ≤ |‖G‖ - 1| + 2 * D₀ := by
  set c : ℝ := inner ℝ g G
  set q : E := G - c • g
  have hc_nonneg : 0 ≤ c := by
    simpa [c, real_inner_comm] using hGg
  have hqg : inner ℝ q g = 0 := by
    simp [q, c, inner_sub_left, inner_smul_left, hg, real_inner_comm]
  have hG_eq : G = q + c • g := by
    simp [q]
  have hG_sq : ‖G‖ ^ 2 = ‖q‖ ^ 2 + c ^ 2 := by
    calc
      ‖G‖ ^ 2 = ‖q + c • g‖ ^ 2 := by rw [← hG_eq]
      _ = ‖q‖ ^ 2 + 2 * inner ℝ q (c • g) + ‖c • g‖ ^ 2 := norm_add_sq_real q (c • g)
      _ = ‖q‖ ^ 2 + c ^ 2 := by
        rw [inner_smul_right, hqg, norm_smul, hg, Real.norm_eq_abs, mul_one, sq_abs]
        ring
  have hGg_eq : G - g = q + (c - 1) • g := by
    simp only [q]
    module
  have hGg_sq : ‖G - g‖ ^ 2 = ‖q‖ ^ 2 + (c - 1) ^ 2 := by
    calc
      ‖G - g‖ ^ 2 = ‖q + (c - 1) • g‖ ^ 2 := by rw [hGg_eq]
      _ = ‖q‖ ^ 2 + 2 * inner ℝ q ((c - 1) • g) + ‖(c - 1) • g‖ ^ 2 :=
        norm_add_sq_real q ((c - 1) • g)
      _ = ‖q‖ ^ 2 + (c - 1) ^ 2 := by
        rw [inner_smul_right, hqg, norm_smul, hg, Real.norm_eq_abs, mul_one, sq_abs]
        ring
  have hGg_le : ‖G - g‖ ≤ ‖q‖ + |c - 1| := by
    have hsq : ‖G - g‖ ^ 2 ≤ (‖q‖ + |c - 1|) ^ 2 := by
      rw [hGg_sq]
      have h1 : 0 ≤ ‖q‖ := norm_nonneg q
      have h2 : 0 ≤ |c - 1| := abs_nonneg (c - 1)
      nlinarith [sq_abs (c - 1)]
    have hnonneg : 0 ≤ ‖q‖ + |c - 1| := add_nonneg (norm_nonneg q) (abs_nonneg (c - 1))
    nlinarith [norm_nonneg (G - g)]
  have hc_le_G : c ≤ ‖G‖ := by
    have hq_sq : 0 ≤ ‖q‖ ^ 2 := sq_nonneg ‖q‖
    have hG_nonneg : 0 ≤ ‖G‖ := norm_nonneg G
    nlinarith [hG_sq]
  have hG_sub_c : ‖G‖ - c ≤ D₀ := by
    have hq_sq : ‖q‖ ^ 2 ≤ D₀ ^ 2 := by
      have hq_nn : 0 ≤ ‖q‖ := norm_nonneg q
      nlinarith [hQG]
    have h1 : (‖G‖ - D₀) ^ 2 ≤ c ^ 2 := by
      nlinarith [hG_sq, hq_sq, hDG, hD₀]
    nlinarith [hDG, hc_nonneg]
  have habs_c : |c - 1| ≤ |‖G‖ - 1| + (‖G‖ - c) := by
    have htri : |c - 1| = |(c - ‖G‖) + (‖G‖ - 1)| := by ring_nf
    rw [htri]
    have h1 := abs_add_le (c - ‖G‖) (‖G‖ - 1)
    have h2 : |c - ‖G‖| = ‖G‖ - c := by
      rw [abs_of_nonpos (by linarith)]
      ring
    linarith
  linarith [hGg_le, hQG, habs_c, hG_sub_c]

private lemma dipole_center_error_bound
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E) (K : ℝ) (g G : E) (δ_g : ℝ)
    (hK : 0 ≤ K) (_hWsymm : ∀ u v, inner ℝ (W u) v = inner ℝ u (W v))
    (hWop : ∀ v, ‖W v‖ ≤ K * ‖v‖) (hg : ‖g‖ = 1) (hGg : ‖G - g‖ ≤ δ_g) :
    |inner ℝ g (W g)| ≤ |inner ℝ G (W G)| + K * (1 + ‖G‖) * δ_g := by
  have hdiff : inner ℝ g (W g) - inner ℝ G (W G) =
      inner ℝ (g - G) (W g) + inner ℝ G (W (g - G)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have hnorm_symm : ‖g - G‖ ≤ δ_g := by
    rwa [norm_sub_rev]
  have h1 : |inner ℝ (g - G) (W g)| ≤ K * δ_g := by
    have hcs := abs_real_inner_le_norm (g - G) (W g)
    have hWg : ‖W g‖ ≤ K := by simpa [hg] using hWop g
    have hnn : 0 ≤ ‖W g‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖g - G‖ := norm_nonneg _
    nlinarith
  have h2 : |inner ℝ G (W (g - G))| ≤ K * ‖G‖ * δ_g := by
    have hcs := abs_real_inner_le_norm G (W (g - G))
    have hWdg : ‖W (g - G)‖ ≤ K * δ_g := by
      have h := hWop (g - G)
      nlinarith
    have hnn : 0 ≤ ‖G‖ := norm_nonneg G
    nlinarith
  have h3 : |inner ℝ g (W g) - inner ℝ G (W G)| ≤ K * (1 + ‖G‖) * δ_g := by
    rw [hdiff]
    have htri := abs_add_le (inner ℝ (g - G) (W g)) (inner ℝ G (W (g - G)))
    linarith
  have h4 : |inner ℝ g (W g)| - |inner ℝ G (W G)| ≤ |inner ℝ g (W g) - inner ℝ G (W G)| :=
    abs_sub_abs_le_abs_sub _ _
  linarith

private lemma observable_error_propagation
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E) (K Δ : ℝ) (g G y Y z Z zStar : E) (δ_g δ_m δ_y δ_z : ℝ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (_hWsymm : ∀ u v, inner ℝ (W u) v = inner ℝ u (W v))
    (hWop : ∀ v, ‖W v‖ ≤ K * ‖v‖)
    (hg : ‖g‖ = 1) (hGg : ‖G - g‖ ≤ δ_g) (hδg : 0 ≤ δ_g)
    (hm : |inner ℝ g (W g)| ≤ δ_m) (hδm : 0 ≤ δ_m)
    (hyY : ‖y - Y‖ ≤ δ_y) (hδy : 0 ≤ δ_y)
    (hzZ : ‖z - Z‖ ≤ δ_z) (_hδz : 0 ≤ δ_z)
    (hzzStar : ‖z - zStar‖ ≤ δ_m * ‖y‖ / Δ) :
    let Wstar : E → E := fun v => W v - inner ℝ g (W g) • v
    let Yb : ℝ := ‖Y‖ + δ_y
    |inner ℝ g (W y) - inner ℝ G (W Y)| ≤ K * (δ_y + δ_g * ‖Y‖) ∧
    |‖y‖ ^ 2 - ‖Y‖ ^ 2| ≤ (Yb + ‖Y‖) * δ_y ∧
    |inner ℝ y (Wstar y) - inner ℝ Y (W Y)| ≤ K * (Yb + ‖Y‖) * δ_y + δ_m * Yb ^ 2 ∧
    |inner ℝ y (Wstar zStar) - inner ℝ Y (W Z)| ≤
      K * (Yb * δ_z + δ_y * ‖Z‖) + δ_m * Yb * (‖Z‖ + δ_z) +
      (K + δ_m) * Yb ^ 2 * δ_m / Δ := by
  intro Wstar Yb
  have hy_le : ‖y‖ ≤ Yb := by
    have htri : ‖y‖ = ‖Y + (y - Y)‖ := by abel_nf
    rw [htri]
    have h1 := norm_add_le Y (y - Y)
    linarith
  have hYb_nn : 0 ≤ Yb := add_nonneg (norm_nonneg Y) hδy
  have hz_le : ‖z‖ ≤ ‖Z‖ + δ_z := by
    have htri : ‖z‖ = ‖Z + (z - Z)‖ := by abel_nf
    rw [htri]
    have h1 := norm_add_le Z (z - Z)
    linarith
  have hWstar_op : ∀ v : E, ‖Wstar v‖ ≤ (K + δ_m) * ‖v‖ := by
    intro v
    have h1 : ‖Wstar v‖ ≤ ‖W v‖ + ‖inner ℝ g (W g) • v‖ := norm_sub_le _ _
    have h2 : ‖inner ℝ g (W g) • v‖ = |inner ℝ g (W g)| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h3 : ‖W v‖ ≤ K * ‖v‖ := hWop v
    have h4 : |inner ℝ g (W g)| * ‖v‖ ≤ δ_m * ‖v‖ :=
      mul_le_mul_of_nonneg_right hm (norm_nonneg v)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) ε_t bound
    have hdiff : inner ℝ g (W y) - inner ℝ G (W Y) =
        inner ℝ g (W (y - Y)) + inner ℝ (g - G) (W Y) := by
      rw [map_sub, inner_sub_right, inner_sub_left]
      ring
    rw [hdiff]
    have h1 : |inner ℝ g (W (y - Y))| ≤ K * δ_y := by
      have hcs := abs_real_inner_le_norm g (W (y - Y))
      rw [hg, one_mul] at hcs
      have hW := hWop (y - Y)
      nlinarith
    have h2 : |inner ℝ (g - G) (W Y)| ≤ K * (δ_g * ‖Y‖) := by
      have hcs := abs_real_inner_le_norm (g - G) (W Y)
      have hW := hWop Y
      have hsymm : ‖g - G‖ ≤ δ_g := by rwa [norm_sub_rev]
      have hnn1 : 0 ≤ ‖g - G‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖W Y‖ := norm_nonneg _
      nlinarith
    have htri := abs_add_le (inner ℝ g (W (y - Y))) (inner ℝ (g - G) (W Y))
    linarith
  · -- (2) ε_l bound
    have hfac : ‖y‖ ^ 2 - ‖Y‖ ^ 2 = (‖y‖ + ‖Y‖) * (‖y‖ - ‖Y‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg Y))]
    have h1 : |‖y‖ - ‖Y‖| ≤ ‖y - Y‖ := abs_norm_sub_norm_le y Y
    have h2 : |‖y‖ - ‖Y‖| ≤ δ_y := le_trans h1 hyY
    have h3 : ‖y‖ + ‖Y‖ ≤ Yb + ‖Y‖ := by linarith
    have hnn : 0 ≤ |‖y‖ - ‖Y‖| := abs_nonneg _
    nlinarith [norm_nonneg y, norm_nonneg Y]
  · -- (3) ε_{yy} bound
    have hdiff : inner ℝ y (Wstar y) - inner ℝ Y (W Y) =
        (inner ℝ (y - Y) (W y) + inner ℝ Y (W (y - Y))) - inner ℝ g (W g) * ‖y‖ ^ 2 := by
      simp only [Wstar, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        map_sub, inner_sub_left]
      ring
    rw [hdiff]
    have h1 : |inner ℝ (y - Y) (W y)| ≤ K * Yb * δ_y := by
      have hcs := abs_real_inner_le_norm (y - Y) (W y)
      have hW : ‖W y‖ ≤ K * Yb := le_trans (hWop y) (mul_le_mul_of_nonneg_left hy_le hK)
      have hmul : ‖y - Y‖ * ‖W y‖ ≤ δ_y * (K * Yb) :=
        mul_le_mul hyY hW (norm_nonneg _) hδy
      linarith
    have h2 : |inner ℝ Y (W (y - Y))| ≤ K * ‖Y‖ * δ_y := by
      have hcs := abs_real_inner_le_norm Y (W (y - Y))
      have hW : ‖W (y - Y)‖ ≤ K * δ_y := le_trans (hWop (y - Y)) (mul_le_mul_of_nonneg_left hyY hK)
      have hmul : ‖Y‖ * ‖W (y - Y)‖ ≤ ‖Y‖ * (K * δ_y) :=
        mul_le_mul_of_nonneg_left hW (norm_nonneg Y)
      linarith
    have h3 : |inner ℝ g (W g) * ‖y‖ ^ 2| ≤ δ_m * Yb ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
      have hsq : ‖y‖ ^ 2 ≤ Yb ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖y‖]
    have htri1 := abs_sub (inner ℝ (y - Y) (W y) + inner ℝ Y (W (y - Y)))
      (inner ℝ g (W g) * ‖y‖ ^ 2)
    have htri2 := abs_add_le (inner ℝ (y - Y) (W y)) (inner ℝ Y (W (y - Y)))
    linarith
  · -- (4) ε_{yz} bound
    have hWstar_sub : Wstar zStar - Wstar z = Wstar (zStar - z) := by
      simp only [Wstar, map_sub, smul_sub]
      abel
    have hdiff : inner ℝ y (Wstar zStar) - inner ℝ Y (W Z) =
        ((inner ℝ y (W (z - Z)) + inner ℝ (y - Y) (W Z)) - inner ℝ g (W g) * inner ℝ y z) +
        inner ℝ y (Wstar (zStar - z)) := by
      rw [← hWstar_sub, inner_sub_right]
      simp only [Wstar, inner_sub_right, inner_smul_right, map_sub, inner_sub_left]
      ring
    rw [hdiff]
    have h1 : |inner ℝ y (W (z - Z))| ≤ K * Yb * δ_z := by
      have hcs := abs_real_inner_le_norm y (W (z - Z))
      have hW : ‖W (z - Z)‖ ≤ K * δ_z := le_trans (hWop (z - Z)) (mul_le_mul_of_nonneg_left hzZ hK)
      have hmul : ‖y‖ * ‖W (z - Z)‖ ≤ Yb * (K * δ_z) :=
        mul_le_mul hy_le hW (norm_nonneg _) hYb_nn
      linarith
    have h2 : |inner ℝ (y - Y) (W Z)| ≤ K * δ_y * ‖Z‖ := by
      have hcs := abs_real_inner_le_norm (y - Y) (W Z)
      have hW := hWop Z
      have hnn1 : 0 ≤ ‖y - Y‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖W Z‖ := norm_nonneg _
      nlinarith [norm_nonneg Z]
    have h3 : |inner ℝ g (W g) * inner ℝ y z| ≤ δ_m * Yb * (‖Z‖ + δ_z) := by
      rw [abs_mul]
      have hcs := abs_real_inner_le_norm y z
      have hprod : ‖y‖ * ‖z‖ ≤ Yb * (‖Z‖ + δ_z) := by
        nlinarith [norm_nonneg y, norm_nonneg z, norm_nonneg Z]
      have hnn : 0 ≤ |inner ℝ y z| := abs_nonneg _
      nlinarith
    have h4 : |inner ℝ y (Wstar (zStar - z))| ≤ (K + δ_m) * Yb ^ 2 * δ_m / Δ := by
      have hcs := abs_real_inner_le_norm y (Wstar (zStar - z))
      have hWs := hWstar_op (zStar - z)
      have hsymm : ‖zStar - z‖ ≤ δ_m * ‖y‖ / Δ := by rwa [norm_sub_rev]
      have hKm_nn : 0 ≤ K + δ_m := add_nonneg hK hδm
      have hfrac_le : δ_m * ‖y‖ / Δ ≤ δ_m * Yb / Δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hδm) (le_of_lt hΔ)
      have hWs2 : ‖Wstar (zStar - z)‖ ≤ (K + δ_m) * (δ_m * Yb / Δ) :=
        le_trans hWs (mul_le_mul_of_nonneg_left (le_trans hsymm hfrac_le) hKm_nn)
      have hprod : ‖y‖ * ‖Wstar (zStar - z)‖ ≤ Yb * ((K + δ_m) * (δ_m * Yb / Δ)) := by
        have hnn : 0 ≤ ‖Wstar (zStar - z)‖ := norm_nonneg _
        nlinarith [norm_nonneg y]
      have hrew : Yb * ((K + δ_m) * (δ_m * Yb / Δ)) = (K + δ_m) * Yb ^ 2 * δ_m / Δ := by
        ring
      linarith
    have htri1 := abs_add_le
      ((inner ℝ y (W (z - Z)) + inner ℝ (y - Y) (W Z)) - inner ℝ g (W g) * inner ℝ y z)
      (inner ℝ y (Wstar (zStar - z)))
    have htri2 := abs_sub
      (inner ℝ y (W (z - Z)) + inner ℝ (y - Y) (W Z))
      (inner ℝ g (W g) * inner ℝ y z)
    have htri3 := abs_add_le (inner ℝ y (W (z - Z))) (inner ℝ (y - Y) (W Z))
    linarith

end Helpers

/-- Section 6.1 (Continuum Spectral and Resolvent Enclosure Error-Propagation Inequalities):
Unconditional Hilbert-space error propagation used to certify continuum Dirichlet witnesses:
(1) Two-sided ground-state norm guard: if `‖g‖ = 1`, `‖Q G‖ ≤ D₀ ≤ ‖G‖`, and `Re ⟪G, g⟫ ≥ 0`,
    then `‖G - g‖ ≤ |‖G‖ - 1| + 2 D₀`;
(2) Dipole-center error bound: if `‖W‖_op ≤ K` (`W` symmetric) and `‖G - g‖ ≤ δ_g`, then
    `|⟪g, W g⟫| ≤ |⟪G, W G⟫| + K (1 + ‖G‖) δ_g`;
(3) Observable error propagation bounds `ε_t`, `ε_l`, `ε_{yy}`, `ε_{yz}` from `(δ_g, δ_m, δ_y, δ_z)`. -/
theorem sec_6_1_continuum_enclosure_propagation :
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (g G : E) (D₀ : ℝ),
      ‖g‖ = 1 → 0 ≤ inner ℝ G g → 0 ≤ D₀ →
      ‖G - inner ℝ g G • g‖ ≤ D₀ → D₀ ≤ ‖G‖ →
      ‖G - g‖ ≤ |‖G‖ - 1| + 2 * D₀) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (W : E →ₗ[ℝ] E) (K : ℝ) (g G : E) (δ_g : ℝ),
      0 ≤ K → (∀ u v, inner ℝ (W u) v = inner ℝ u (W v)) →
      (∀ v, ‖W v‖ ≤ K * ‖v‖) → ‖g‖ = 1 → ‖G - g‖ ≤ δ_g →
      |inner ℝ g (W g)| ≤ |inner ℝ G (W G)| + K * (1 + ‖G‖) * δ_g) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (W : E →ₗ[ℝ] E) (K Δ : ℝ) (g G y Y z Z zStar : E) (δ_g δ_m δ_y δ_z : ℝ),
      0 ≤ K → 0 < Δ →
      (∀ u v, inner ℝ (W u) v = inner ℝ u (W v)) →
      (∀ v, ‖W v‖ ≤ K * ‖v‖) →
      ‖g‖ = 1 → ‖G - g‖ ≤ δ_g → 0 ≤ δ_g →
      |inner ℝ g (W g)| ≤ δ_m → 0 ≤ δ_m →
      ‖y - Y‖ ≤ δ_y → 0 ≤ δ_y →
      ‖z - Z‖ ≤ δ_z → 0 ≤ δ_z →
      ‖z - zStar‖ ≤ δ_m * ‖y‖ / Δ →
      let Wstar : E → E := fun v => W v - inner ℝ g (W g) • v
      let Yb : ℝ := ‖Y‖ + δ_y
      |inner ℝ g (W y) - inner ℝ G (W Y)| ≤ K * (δ_y + δ_g * ‖Y‖) ∧
      |‖y‖ ^ 2 - ‖Y‖ ^ 2| ≤ (Yb + ‖Y‖) * δ_y ∧
      |inner ℝ y (Wstar y) - inner ℝ Y (W Y)| ≤ K * (Yb + ‖Y‖) * δ_y + δ_m * Yb ^ 2 ∧
      |inner ℝ y (Wstar zStar) - inner ℝ Y (W Z)| ≤
        K * (Yb * δ_z + δ_y * ‖Z‖) + δ_m * Yb * (‖Z‖ + δ_z) +
        (K + δ_m) * Yb ^ 2 * δ_m / Δ) :=
  ⟨fun g G D₀ hg hGg hD₀ hQG hDG => ground_state_norm_guard g G D₀ hg hGg hD₀ hQG hDG,
   fun W K g G δ_g hK hWsymm hWop hg hGg =>
     dipole_center_error_bound W K g G δ_g hK hWsymm hWop hg hGg,
   fun W K Δ g G y Y z Z zStar δ_g δ_m δ_y δ_z hK hΔ hWsymm hWop hg hGg hδg hm hδm
     hyY hδy hzZ hδz hzzStar =>
     observable_error_propagation W K Δ g G y Y z Z zStar δ_g δ_m δ_y δ_z hK hΔ
       hWsymm hWop hg hGg hδg hm hδm hyY hδy hzZ hδz hzzStar⟩

end KuzykLimits
