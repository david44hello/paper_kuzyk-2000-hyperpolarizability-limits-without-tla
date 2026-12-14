/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core
public import KuzykLimits.MagneticLocalization

/-!
# Weighted Complex-Disk Secant Relaxation and Appendix B Single-Cell Rational Certificate

Proves:
- `KuzykLimits.lem_5_1_weighted_complex_disk_secant` (Lemma 5.1, arbitrary magnetic fields);
- `KuzykLimits.app_b_single_cell_rational_beta_bound` (Appendix B exact rational `LDL^T`
  5-vector dual certificate proving `|β_int| < 0.772952 < 1` across every `AdmissibleFormSystem`,
  strictly beating Kuzyk's TLA bound without the TLA right inside the Lean kernel).
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

/-! ## Lemma 5.1: Weighted Complex-Disk Outer Secant Relaxation -/

/-- Lemma 5.1 (Weighted Complex-Disk Outer Secant Relaxation for Arbitrary Magnetic Fields). -/
theorem lem_5_1_weighted_complex_disk_secant :
    ∀ (n : ℕ) (S : Finset (Fin n)) (μ : Fin n → ℂ) (c ω r : Fin n → ℝ),
      (∀ a ∈ S, 0 < ω a ∧ ‖μ a - (c a : ℂ)‖ ≤ r a) →
      (∀ a : Fin n, a ∉ S → μ a = 0 ∧ c a = 0) →
      ∀ v : Fin n → ℝ,
        ‖∑ a : Fin n, (v a : ℂ) * μ a‖ ^ 2 ≤
          2 * (∑ a : Fin n, v a * c a) * (∑ a : Fin n, v a * (μ a).re) -
          (∑ a : Fin n, v a * c a) ^ 2 +
          (∑ a ∈ S, ω a) * (∑ a ∈ S, v a ^ 2 * r a ^ 2 / ω a) := by
  intro n S μ c ω r hIn hOut v
  set z : ℂ := ∑ a : Fin n, (v a : ℂ) * μ a
  set C : ℝ := ∑ a : Fin n, v a * c a
  set δ : ℂ := ∑ a : Fin n, (v a : ℂ) * (μ a - (c a : ℂ))
  have hz_eq : z = (C : ℂ) + δ := by
    simp only [z, C, δ, Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hnorm_expand : ‖z‖ ^ 2 = 2 * C * z.re - C ^ 2 + ‖δ‖ ^ 2 := by
    have hre : z.re = C + δ.re := by rw [hz_eq]; simp
    have him : z.im = δ.im := by rw [hz_eq]; simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, hre, him]
    ring
  have hre_z : z.re = ∑ a : Fin n, v a * (μ a).re := by
    simp only [z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hnorm_expand, ← hre_z]
  have hδS : δ = ∑ a ∈ S, (v a : ℂ) * (μ a - (c a : ℂ)) := by
    simp only [δ]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
    obtain ⟨hμ0, hc0⟩ := hOut a ha
    simp [hμ0, hc0]
  have hδ_le : ‖δ‖ ≤ ∑ a ∈ S, |v a| * r a := by
    rw [hδS]
    calc ‖∑ a ∈ S, (v a : ℂ) * (μ a - (c a : ℂ))‖
        ≤ ∑ a ∈ S, ‖(v a : ℂ) * (μ a - (c a : ℂ))‖ := norm_sum_le _ _
      _ = ∑ a ∈ S, |v a| * ‖μ a - (c a : ℂ)‖ := by
            refine Finset.sum_congr rfl fun a _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ a ∈ S, |v a| * r a := by
            refine Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hIn a ha).2 (abs_nonneg _)
  have hCS : (∑ a ∈ S, |v a| * r a) ^ 2 ≤
      (∑ a ∈ S, ω a) * (∑ a ∈ S, v a ^ 2 * r a ^ 2 / ω a) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun a => Real.sqrt (ω a)) (fun a => |v a| * r a / Real.sqrt (ω a))
    have hL : (∑ a ∈ S, Real.sqrt (ω a) * (|v a| * r a / Real.sqrt (ω a))) =
        ∑ a ∈ S, |v a| * r a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpos : 0 < Real.sqrt (ω a) := Real.sqrt_pos.mpr (hIn a ha).1
      field_simp [ne_of_gt hpos]
    have hR1 : (∑ a ∈ S, (Real.sqrt (ω a)) ^ 2) = ∑ a ∈ S, ω a :=
      Finset.sum_congr rfl fun a ha => Real.sq_sqrt (le_of_lt (hIn a ha).1)
    have hR2 : (∑ a ∈ S, (|v a| * r a / Real.sqrt (ω a)) ^ 2) =
        ∑ a ∈ S, v a ^ 2 * r a ^ 2 / ω a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (le_of_lt (hIn a ha).1)]
    rw [hL, hR1, hR2] at h
    exact h
  have hδsq : ‖δ‖ ^ 2 ≤ (∑ a ∈ S, ω a) * (∑ a ∈ S, v a ^ 2 * r a ^ 2 / ω a) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) hδ_le 2) hCS
  linarith

/-! ## Appendix B: Exact Rational `LDL^T` Factors of `certYG` and `certYD` -/

private def certLG : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     -13593903189 / 1844498956, 1, 0, 0, 0;
     -10030035691 / 7377995824, 73913506964899921 / 408465929571629180, 1, 0, 0;
     4926081270 / 461124739, -145341467317154496 / 102116482392907295, -636288751529902914521244 / 2582122914909258997391351, 1, 0;
     -11935722441 / 7377995824, 88067126645726419 / 408465929571629180, 49200223453140515233824 / 2582122914909258997391351, -1606656988078098184839668861527 / 15497823523636203036579406214577, 1]

private def certDG : Fin 5 → ℚ :=
  ![461124739 / 25000000000,
    20423296478581459 / 36889979120000000000,
    2582122914909258997391351 / 245079557742977508000000000000,
    15497823523636203036579406214577 / 516424582981851799478270200000000000,
    128246084077585452105605670912877073593 / 12398258818908962429263524971661600000000000]

private def certLD : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     26229446260 / 63635587833, 1, 0, 0;
     -32469099952 / 63635587833, 989762146159028571856 / 78435768635550500663, 1, 0;
     3712497317 / 21211862611, 119855032800203666634 / 78435768635550500663, 1719448148392768350362788933 / 15148104923168506124985508445, 1]

private def certDD : Fin 4 → ℚ :=
  ![63635587833 / 100000000000,
    78435768635550500663 / 6363558783300000000000,
    3029620984633701224997101689 / 1568715372711010013260000000000,
    16078640798133064079990732834296167 / 1514810492316850612498550844500000000000]

private lemma certDG_nonneg (k : Fin 5) : 0 ≤ certDG k := by
  fin_cases k <;> norm_num [certDG]

private lemma certDD_nonneg (k : Fin 4) : 0 ≤ certDD k := by
  fin_cases k <;> norm_num [certDD]

private lemma certYG_eq_ldlt (i j : Fin 5) :
    certYG i j = ∑ k : Fin 5, certLG i k * certDG k * certLG j k := by
  fin_cases i <;> fin_cases j <;> norm_num [certYG, certLG, certDG, Fin.sum_univ_five]

private lemma certYD_eq_ldlt (i j : Fin 4) :
    certYD i j = ∑ k : Fin 4, certLD i k * certDD k * certLD j k := by
  fin_cases i <;> fin_cases j <;> norm_num [certYD, certLD, certDD, Fin.sum_univ_four]

private lemma certLambda_nonneg (k : Fin 4) : 0 ≤ certLambda k := by
  fin_cases k <;> norm_num [certLambda]

lemma ldlt_trace_nonneg_real {k : ℕ} (L M : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hd : ∀ r : Fin k, 0 ≤ d r)
    (hM : ∀ v : Fin k → ℝ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, v i * M i j * v j) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, (∑ r : Fin k, L i r * d r * L j r) * M i j := by
  have heq : (∑ i : Fin k, ∑ j : Fin k, (∑ r : Fin k, L i r * d r * L j r) * M i j) =
      ∑ r : Fin k, d r * (∑ i : Fin k, ∑ j : Fin k, L i r * M i j * L j r) := by
    calc (∑ i : Fin k, ∑ j : Fin k, (∑ r : Fin k, L i r * d r * L j r) * M i j)
        = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, d r * (L i r * M i j * L j r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, d r * (L i r * M i j * L j r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, d r * (L i r * M i j * L j r) :=
          Finset.sum_comm
      _ = ∑ r : Fin k, d r * (∑ i : Fin k, ∑ j : Fin k, L i r * M i j * L j r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hd r) (hM (fun i => L i r))

private lemma ldlt_trace_nonneg_rat {k : ℕ} (L : Matrix (Fin k) (Fin k) ℚ) (d : Fin k → ℚ)
    (M : Matrix (Fin k) (Fin k) ℝ)
    (hd : ∀ r : Fin k, 0 ≤ d r)
    (hM : ∀ v : Fin k → ℝ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, v i * M i j * v j) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      ((∑ r : Fin k, L i r * d r * L j r : ℚ) : ℝ) * M i j := by
  have h := ldlt_trace_nonneg_real (fun i j => (L i j : ℝ)) M (fun r => (d r : ℝ))
    (fun r => Rat.cast_nonneg.mpr (hd r)) hM
  simpa only [Rat.cast_sum, Rat.cast_mul] using h

private lemma ldlt_quad_nonneg_rat {k : ℕ} (L : Matrix (Fin k) (Fin k) ℚ) (d : Fin k → ℚ)
    (hd : ∀ r : Fin k, 0 ≤ d r) (v : Fin k → ℝ) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      v i * ((∑ r : Fin k, L i r * d r * L j r : ℚ) : ℝ) * v j := by
  have hM : ∀ w : Fin k → ℝ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, w i * (v i * v j) * w j := by
    intro w
    have hsq : (∑ i : Fin k, ∑ j : Fin k, w i * (v i * v j) * w j) =
        (∑ i : Fin k, w i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
    exact sq_nonneg _
  have h := ldlt_trace_nonneg_rat L d (fun i j => v i * v j) hd hM
  convert h using 2 with i
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ## Flipping `X ↦ -X` on an `AdmissibleFormSystem` -/

private lemma neg_lin_pow {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) (p : ℕ) :
    ((-T) ^ p) = ((-1 : ℂ) ^ p) • (T ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    ext v
    rw [pow_succ (-T) p, ih]
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_neg]
    rw [pow_succ (-1 : ℂ) p, mul_comm ((-1 : ℂ) ^ p) (-1), mul_smul, neg_one_smul, pow_succ T p]
    rfl

private def negXSystem (S : AdmissibleFormSystem) : AdmissibleFormSystem where
  V := S.V
  instNormed := S.instNormed
  instInner := S.instInner
  g := S.g
  g_norm := S.g_norm
  qH := S.qH
  qH_conj_symm := S.qH_conj_symm
  qH_add_right := S.qH_add_right
  qH_smul_right := S.qH_smul_right
  qH_gap := S.qH_gap
  DomH := S.DomH
  H := S.H
  g_mem_DomH := S.g_mem_DomH
  H_g := S.H_g
  qH_eq_inner_H := S.qH_eq_inner_H
  X := -S.X
  X_symm φ ψ := by simp [S.X_symm]
  X_centered := by simp [S.X_centered]
  trk_form ψ₁ ψ₂ p q hpq := by
    have h := S.trk_form ψ₁ ψ₂ p q hpq
    simp only [neg_lin_pow, LinearMap.smul_apply, S.qH_smul_left, S.qH_smul_right,
      inner_smul_left, inner_smul_right]
    have hconj : ∀ n : ℕ, starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := fun n => by
      rw [map_pow, map_neg, map_one]
    simp only [hconj]
    rw [h]
    have hsign : ((-1 : ℂ) ^ p) * ((-1 : ℂ) ^ q) = (-1 : ℂ) ^ (p + q) := (pow_add _ _ _).symm
    have hsignPQ : (p : ℂ) * (q : ℂ) * ((-1 : ℂ) ^ (p - 1) * (-1 : ℂ) ^ (q - 1)) =
        (p : ℂ) * (q : ℂ) * (-1 : ℂ) ^ (p + q) := by
      cases p with
      | zero => simp
      | succ p' =>
        cases q with
        | zero => simp
        | succ q' =>
          rw [Nat.succ_sub_one, Nat.succ_sub_one, ← pow_add]
          have h2 : p' + 1 + (q' + 1) = (p' + q') + 2 := by omega
          rw [h2, pow_add (-1 : ℂ) (p' + q') 2]
          have hm1 : (-1 : ℂ) ^ 2 = 1 := by norm_num
          rw [hm1, mul_one]
    calc (-1 : ℂ) ^ p * ((-1 : ℂ) ^ q *
            ((p : ℂ) / ((p + q : ℕ) : ℂ) * ⟪(S.X ^ (p + q)) ψ₁.1, S.H ψ₂⟫_ℂ +
             (q : ℂ) / ((p + q : ℕ) : ℂ) * ⟪S.H ψ₁, (S.X ^ (p + q)) ψ₂.1⟫_ℂ +
             1 / 2 * (p : ℂ) * (q : ℂ) * ⟪(S.X ^ (p - 1)) ψ₁.1, (S.X ^ (q - 1)) ψ₂.1⟫_ℂ))
        = (p : ℂ) / ((p + q : ℕ) : ℂ) * (((-1 : ℂ) ^ p * (-1 : ℂ) ^ q) * ⟪(S.X ^ (p + q)) ψ₁.1, S.H ψ₂⟫_ℂ) +
          (q : ℂ) / ((p + q : ℕ) : ℂ) * (((-1 : ℂ) ^ p * (-1 : ℂ) ^ q) * ⟪S.H ψ₁, (S.X ^ (p + q)) ψ₂.1⟫_ℂ) +
          1 / 2 * ((p : ℂ) * (q : ℂ) * ((-1 : ℂ) ^ p * (-1 : ℂ) ^ q)) *
            ⟪(S.X ^ (p - 1)) ψ₁.1, (S.X ^ (q - 1)) ψ₂.1⟫_ℂ := by ring
      _ = _ := by
          rw [hsign, ← hsignPQ]
          ring
  res := S.res
  res_mem_DomH := S.res_mem_DomH
  res_ortho_g := S.res_ortho_g
  H_res := S.H_res
  res_symm := S.res_symm

private lemma negXSystem_betaRaw (S : AdmissibleFormSystem) :
    (negXSystem S).betaRaw = -S.betaRaw := by
  change (⟪S.R (-S.X S.g), (-S.X) (S.R (-S.X S.g))⟫_ℂ).re = -(⟪S.y, S.X S.y⟫_ℂ).re
  simp only [map_neg, LinearMap.neg_apply, inner_neg_left, neg_neg,
    Complex.neg_re, AdmissibleFormSystem.y, AdmissibleFormSystem.x]

/-! ## Appendix B Upper Bound `S.betaRaw ≤ betaRawCap` -/

private lemma gram_psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k : ℕ} (φ : Fin k → E) (v : Fin k → ℝ) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, v i * (⟪φ i, φ j⟫_ℂ).re * v j := by
  have heq : (∑ i : Fin k, ∑ j : Fin k, v i * (⟪φ i, φ j⟫_ℂ).re * v j) =
      ‖∑ i : Fin k, (v i : ℂ) • φ i‖ ^ 2 := by
    have hnorm : (‖∑ i : Fin k, (v i : ℂ) • φ i‖ ^ 2 : ℝ) =
        (⟪∑ i : Fin k, (v i : ℂ) • φ i, ∑ j : Fin k, (v j : ℂ) • φ j⟫_ℂ).re := by
      have h : ⟪∑ i : Fin k, (v i : ℂ) • φ i, ∑ i : Fin k, (v i : ℂ) • φ i⟫_ℂ =
          ((‖∑ i : Fin k, (v i : ℂ) • φ i‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      exact (congrArg Complex.re h).symm
    rw [hnorm, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [heq]
  exact sq_nonneg _

private lemma betaRaw_le_cap (S : AdmissibleFormSystem) : S.betaRaw ≤ (betaRawCap : ℝ) := by
  -- Real moments on `Φ₂ = (g, X g, X² g, y, X y)`
  set m := S.m
  set t := S.t
  set l := S.l
  set m3 : ℝ := (⟪S.g, (S.X ^ 3) S.g⟫_ℂ).re
  set N2 : ℝ := (⟪S.g, (S.X ^ 2) S.y⟫_ℂ).re
  set beta := S.betaRaw
  set M4 : ℝ := (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re
  set n3 : ℝ := (⟪S.g, (S.X ^ 3) S.y⟫_ℂ).re
  set q2 : ℝ := ‖S.X S.y‖ ^ 2
  -- Basis `φ : Fin 5 → S.V` and `ψ : Fin 4 → S.V`
  let φ : Fin 5 → S.V := ![S.g, S.x, (S.X ^ 2) S.g, S.y, S.X S.y]
  let ψ : Fin 4 → S.V := ![S.x, (S.X ^ 2) S.g, S.y, S.X S.y]
  -- Useful inner-product identifications (Hankel symmetry from `X_symm`)
  have h_gg : (⟪S.g, S.g⟫_ℂ).re = 1 := by rw [S.inner_g_g]; norm_num
  have h_gx : ⟪S.g, S.x⟫_ℂ = 0 := S.X_centered
  have h_gy : ⟪S.g, S.y⟫_ℂ = 0 := S.R_ortho_g S.x
  have h_gX2g : ⟪S.g, (S.X ^ 2) S.g⟫_ℂ = (m : ℂ) := by
    rw [pow_two, Module.End.mul_apply, ← S.X_symm]
    exact S.inner_self_eq_ofReal_norm_sq S.x
  have h_gXy : ⟪S.g, S.X S.y⟫_ℂ = (t : ℂ) := by
    rw [← S.X_symm, ← AdmissibleFormSystem.x]; exact S.inner_x_y_eq_t
  have h_xx : (⟪S.x, S.x⟫_ℂ).re = m := S.inner_self_re_eq_norm_sq S.x
  have h_yy : (⟪S.y, S.y⟫_ℂ).re = l := S.inner_self_re_eq_norm_sq S.y
  have h_XyXy : (⟪S.X S.y, S.X S.y⟫_ℂ).re = q2 := S.inner_self_re_eq_norm_sq (S.X S.y)
  have h_xX2g : ⟪S.x, (S.X ^ 2) S.g⟫_ℂ = ⟪S.g, (S.X ^ 3) S.g⟫_ℂ := by
    rw [AdmissibleFormSystem.x, S.X_symm]
    change ⟪S.g, (S.X * S.X ^ 2) S.g⟫_ℂ = ⟪S.g, (S.X ^ 3) S.g⟫_ℂ
    rw [← pow_succ']
  have h_xXy : ⟪S.x, S.X S.y⟫_ℂ = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ := by
    rw [AdmissibleFormSystem.x, S.X_symm]
    change ⟪S.g, (S.X * S.X) S.y⟫_ℂ = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ
    rw [← pow_two]
  have h_X2gX2g : ⟪(S.X ^ 2) S.g, (S.X ^ 2) S.g⟫_ℂ = ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
    rw [S.X_pow_symm 2, ← Module.End.mul_apply, ← pow_add]
  have h_X2gy : ⟪(S.X ^ 2) S.g, S.y⟫_ℂ = ⟪S.g, (S.X ^ 2) S.y⟫_ℂ := S.X_pow_symm 2 _ _
  have h_X2gXy : ⟪(S.X ^ 2) S.g, S.X S.y⟫_ℂ = ⟪S.g, (S.X ^ 3) S.y⟫_ℂ := by
    rw [S.X_pow_symm 2, ← Module.End.mul_apply, ← pow_succ]
  -- Exact `5 × 5` real Gram matrix `G0` on `φ`
  let G0 : Matrix (Fin 5) (Fin 5) ℝ :=
    !![ 1,  0,  m,  0,  t;
        0,  m, m3,  t, N2;
        m, m3, M4, N2, n3;
        0,  t, N2,  l, beta;
        t, N2, n3, beta, q2]
  have hG0_eq : ∀ i j : Fin 5, G0 i j = (⟪φ i, φ j⟫_ℂ).re := by
    have hconjRe : ∀ a b : S.V, (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := fun a b => by
      rw [← inner_conj_symm, Complex.conj_re]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [G0, φ]
    all_goals first
      | exact h_gg.symm
      | (rw [h_gx]; simp)
      | (rw [h_gy]; simp)
      | (rw [h_gX2g]; simp)
      | (rw [h_gXy]; simp)
      | (rw [hconjRe _ S.g, h_gx]; simp)
      | (rw [hconjRe _ S.g, h_gy]; simp)
      | (rw [hconjRe _ S.g, h_gX2g]; simp)
      | (rw [hconjRe _ S.g, h_gXy]; simp)
      | exact h_xx.symm
      | exact h_yy.symm
      | exact h_XyXy.symm
      | rfl
      | (rw [hconjRe]; rfl)
      | (exact congrArg Complex.re h_xX2g.symm)
      | (rw [hconjRe]; exact congrArg Complex.re h_xX2g.symm)
      | (exact congrArg Complex.re h_xXy.symm)
      | (rw [hconjRe]; exact congrArg Complex.re h_xXy.symm)
      | (exact congrArg Complex.re h_X2gX2g.symm)
      | (exact congrArg Complex.re h_X2gy.symm)
      | (rw [hconjRe]; exact congrArg Complex.re h_X2gy.symm)
      | (exact congrArg Complex.re h_X2gXy.symm)
      | (rw [hconjRe]; exact congrArg Complex.re h_X2gXy.symm)
  have hG0_psd : ∀ v : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, v i * G0 i j * v j := by
    intro v
    have h := gram_psd φ v
    convert h using 2 with i
    refine Finset.sum_congr rfl fun j _ => by rw [hG0_eq i j]
  -- Exact TRK form evaluations `Re qH(ψ i, ψ j)` on `(X g, X² g, y, X y)`
  have hq_00 : (S.qH S.x S.x).re = 1 / 2 := by rw [S.qH_x_x]; norm_num
  have hq_01 : (S.qH S.x ((S.X ^ 2) S.g)).re = 0 := by
    have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ 1 2 (by decide)
    simp only [pow_one, S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add,
      Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one, Nat.cast_ofNat] at h
    change (S.qH (S.X S.g) ((S.X ^ 2) S.g)).re = 0
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, pow_one, S.X_centered, mul_zero]; simp
  have hq_02 : (S.qH S.x S.y).re = m := by
    rw [S.qH_eq_inner_H S.x ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y]; exact h_xx
  have hq_03 : (S.qH S.x (S.X S.y)).re = (1 / 2 : ℝ) * m3 := by
    have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.y, S.R_mem_DomH S.x⟩ 1 1 (by decide)
    simp only [pow_one, S.H_g, S.H_y, inner_zero_left, mul_zero, add_zero,
      Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one] at h
    change (S.qH (S.X S.g) (S.X S.y)).re = (1 / 2 : ℝ) * m3
    rw [h, show (1 + 1 : ℕ) = 2 from rfl]
    have hX2 : ⟪(S.X ^ 2) S.g, S.x⟫_ℂ = starRingEnd ℂ ⟪S.g, (S.X ^ 3) S.g⟫_ℂ := by
      rw [← h_xX2g, inner_conj_symm]
    rw [hX2, h_gy]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.zero_re,
      Complex.zero_im, Nat.cast_ofNat]
    norm_num; ring
  have hq_11 : (S.qH ((S.X ^ 2) S.g) ((S.X ^ 2) S.g)).re = 2 * m := by
    rw [S.qH_X2g_X2g]; simp; rfl
  have hq_12 : (S.qH ((S.X ^ 2) S.g) S.y).re = m3 := by
    rw [S.qH_eq_inner_H _ ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y, ← inner_conj_symm, h_xX2g, Complex.conj_re]
  have hq_13 : (S.qH ((S.X ^ 2) S.g) (S.X S.y)).re = (2 / 3 : ℝ) * M4 + t := by
    have h := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.y, S.R_mem_DomH S.x⟩ 2 1 (by decide)
    simp only [pow_one, S.H_g, S.H_y, inner_zero_left, mul_zero, add_zero, Nat.sub_self, pow_zero,
      Module.End.one_apply, Nat.cast_ofNat, Nat.cast_one] at h
    rw [h, show (2 + 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have hX3 : ⟪(S.X ^ 3) S.g, S.x⟫_ℂ = starRingEnd ℂ ⟪S.g, (S.X ^ 4) S.g⟫_ℂ := by
      rw [inner_conj_symm, AdmissibleFormSystem.x, ← S.X_symm]
      change ⟪(S.X * S.X ^ 3) S.g, S.g⟫_ℂ = ⟪(S.X ^ 4) S.g, S.g⟫_ℂ
      rw [← pow_succ']
    have hxy : ⟪S.x, S.y⟫_ℂ = (t : ℂ) := S.inner_x_y_eq_t
    rw [hX3, show S.X S.g = S.x from rfl, hxy]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat,
      Complex.one_re, Complex.one_im]
    norm_num; ring
  have hq_22 : (S.qH S.y S.y).re = t := by
    change (S.qH (S.R S.x) (S.R S.x)).re = t
    rw [S.qH_R_self, S.R_symm]; rfl
  have hq_23 : (S.qH S.y (S.X S.y)).re = N2 := by
    rw [← S.qH_conj_symm, S.qH_eq_inner_H _ ⟨S.y, S.R_mem_DomH S.x⟩, S.H_y, inner_conj_symm, h_xXy]
  have hq_33 : (S.qH (S.X S.y) (S.X S.y)).re = n3 + (1 / 2 : ℝ) * l := by
    have h := S.trk_form ⟨S.y, S.R_mem_DomH S.x⟩ ⟨S.y, S.R_mem_DomH S.x⟩ 1 1 (by decide)
    simp only [pow_one, S.H_y, Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one] at h
    rw [h, show (1 + 1 : ℕ) = 2 from rfl]
    have hX2 : ⟪(S.X ^ 2) S.y, S.x⟫_ℂ = starRingEnd ℂ ⟪S.g, (S.X ^ 3) S.y⟫_ℂ := by
      rw [inner_conj_symm, AdmissibleFormSystem.x, ← S.X_symm]
      change ⟪(S.X * S.X ^ 2) S.y, S.g⟫_ℂ = ⟪(S.X ^ 3) S.y, S.g⟫_ℂ
      rw [← pow_succ']
    have hX2' : ⟪S.x, (S.X ^ 2) S.y⟫_ℂ = ⟪S.g, (S.X ^ 3) S.y⟫_ℂ := by
      rw [AdmissibleFormSystem.x, S.X_symm]
      change ⟪S.g, (S.X * S.X ^ 2) S.y⟫_ℂ = ⟪S.g, (S.X ^ 3) S.y⟫_ℂ
      rw [← pow_succ']
    have hyy : ⟪S.y, S.y⟫_ℂ = (l : ℂ) := S.inner_self_eq_ofReal_norm_sq S.y
    rw [hX2, hX2', hyy]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Nat.cast_ofNat]
    norm_num; ring
  -- Exact `4 × 4` real secant gap matrix `Msec` of Appendix B
  let Msec : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ 1 / 2 - m, -m3, m - t, (1 / 2 : ℝ) * m3 - N2;
        -m3, (5 / 2 : ℝ) * m - M4 + 1 / 16, m3 - N2, (2 / 3 : ℝ) * M4 + (1 / 4 : ℝ) * m + (5 / 4 : ℝ) * t - n3 - 1 / 16;
        m - t, m3 - N2, t - l, N2 - beta;
        (1 / 2 : ℝ) * m3 - N2, (2 / 3 : ℝ) * M4 + (1 / 4 : ℝ) * m + (5 / 4 : ℝ) * t - n3 - 1 / 16, N2 - beta, n3 + (1 / 2 : ℝ) * l + (1 / 2 : ℝ) * t - q2 + 1 / 16]
  have hMsec_psd : ∀ v : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * Msec i j * v j := by
    intro v
    set w : S.V := ∑ i : Fin 4, (v i : ℂ) • ψ i
    have hD_nn : 0 ≤ (S.gapForm w w).re := S.gapForm_self_nonneg w
    -- Expand `(S.gapForm w w).re = ∑ v_i v_j Re(qH(ψ i, ψ j) - ⟪ψ i, ψ j⟫) + ‖∑ v_i ⟪ψ i, g⟫‖²`
    have hq_exp : (S.qH w w).re = ∑ i : Fin 4, ∑ j : Fin 4, v i * (S.qH (ψ i) (ψ j)).re * v j := by
      have hL : ∀ (s : Finset (Fin 4)) (u : S.V),
          S.qH (∑ i ∈ s, (v i : ℂ) • ψ i) u = ∑ i ∈ s, (v i : ℂ) * S.qH (ψ i) u := by
        intro s u
        induction s using Finset.cons_induction with
        | empty => simp [S.qH_zero_left]
        | cons a s ha ih =>
          rw [Finset.sum_cons, S.qH_add_left, S.qH_smul_left, Complex.conj_ofReal, ih,
            Finset.sum_cons]
      have hR : ∀ (a : S.V) (s : Finset (Fin 4)),
          S.qH a (∑ j ∈ s, (v j : ℂ) • ψ j) = ∑ j ∈ s, (v j : ℂ) * S.qH a (ψ j) := by
        intro a s
        induction s using Finset.cons_induction with
        | empty => simp [S.qH_zero_right]
        | cons b s hb ih =>
          rw [Finset.sum_cons, S.qH_add_right, S.qH_smul_right, ih, Finset.sum_cons]
      rw [show w = ∑ i : Fin 4, (v i : ℂ) • ψ i from rfl, hL, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hg_exp : ‖w‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, v i * (⟪ψ i, ψ j⟫_ℂ).re * v j := by
      have hnorm : ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := (S.inner_self_re_eq_norm_sq w).symm
      rw [hnorm, show w = ∑ i : Fin 4, (v i : ℂ) • ψ i from rfl, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hD_eq : (S.gapForm w w).re =
        (∑ i : Fin 4, ∑ j : Fin 4, v i * ((S.qH (ψ i) (ψ j)).re - (⟪ψ i, ψ j⟫_ℂ).re) * v j) +
        ‖∑ i : Fin 4, (v i : ℂ) * ⟪S.g, ψ i⟫_ℂ‖ ^ 2 := by
      have hQnorm : (⟪S.Q w, S.Q w⟫_ℂ).re = ‖w‖ ^ 2 - ‖⟪S.g, w⟫_ℂ‖ ^ 2 := by
        have h1 : (⟪S.Q w, S.Q w⟫_ℂ).re = ‖S.Q w‖ ^ 2 := S.inner_self_re_eq_norm_sq (S.Q w)
        linarith [S.norm_sq_eq_Q_add_g w]
      have hgw : ⟪S.g, w⟫_ℂ = ∑ i : Fin 4, (v i : ℂ) * ⟪S.g, ψ i⟫_ℂ := by
        rw [show w = ∑ i : Fin 4, (v i : ℂ) • ψ i from rfl, inner_sum]
        refine Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
      rw [AdmissibleFormSystem.gapForm, Complex.sub_re, hq_exp, hQnorm, hg_exp, hgw]
      have hsub : (∑ i : Fin 4, ∑ j : Fin 4, v i * (S.qH (ψ i) (ψ j)).re * v j) -
          (∑ i : Fin 4, ∑ j : Fin 4, v i * (⟪ψ i, ψ j⟫_ℂ).re * v j) =
          ∑ i : Fin 4, ∑ j : Fin 4, v i * ((S.qH (ψ i) (ψ j)).re - (⟪ψ i, ψ j⟫_ℂ).re) * v j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    -- Apply Lemma 5.1 with `S_act = {1, 3}`, `c = ![0, 1/4, 0, 1/4]`, `ω = ![1, 1, 1, 1]`, `r = ![0, 1/4, 0, 1/4]`
    have hm0 : 0 ≤ m := sq_nonneg _
    have hm12 : m ≤ 1 / 2 := S.m_le_half
    have ht0 : 0 ≤ t := le_trans S.l_nonneg S.l_le_t
    have ht12 : t ≤ 1 / 2 := le_trans S.t_le_m hm12
    have hsec := lem_5_1_weighted_complex_disk_secant 4 ({1, 3} : Finset (Fin 4))
      (fun a => ⟪S.g, ψ a⟫_ℂ) ![0, 1 / 4, 0, 1 / 4] ![1, 1, 1, 1] ![0, 1 / 4, 0, 1 / 4]
      (by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · refine ⟨by norm_num, ?_⟩
          change ‖⟪S.g, (S.X ^ 2) S.g⟫_ℂ - ((1 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4
          rw [h_gX2g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        · refine ⟨by norm_num, ?_⟩
          change ‖⟪S.g, S.X S.y⟫_ℂ - ((1 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4
          rw [h_gXy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith)
      (by
        intro a ha
        fin_cases a
        · exact ⟨h_gx, rfl⟩
        · exact absurd (by simp) ha
        · exact ⟨h_gy, rfl⟩
        · exact absurd (by simp) ha)
      v
    -- Compare expanded `4 × 4` quadratic form with `Msec`!
    have hconjQ : ∀ a b : S.V, (S.qH a b).re = (S.qH b a).re := fun a b => by
      rw [← S.qH_conj_symm, Complex.conj_re]
    have hconjI : ∀ a b : S.V, (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := fun a b => by
      rw [← inner_conj_symm, Complex.conj_re]
    have hEq_Msec : (∑ i : Fin 4, ∑ j : Fin 4, v i * Msec i j * v j) =
        (∑ i : Fin 4, ∑ j : Fin 4, v i * ((S.qH (ψ i) (ψ j)).re - (⟪ψ i, ψ j⟫_ℂ).re) * v j) +
        (2 * (∑ a : Fin 4, v a * (![0, 1 / 4, 0, 1 / 4] : Fin 4 → ℝ) a) *
             (∑ a : Fin 4, v a * (⟪S.g, ψ a⟫_ℂ).re) -
         (∑ a : Fin 4, v a * (![0, 1 / 4, 0, 1 / 4] : Fin 4 → ℝ) a) ^ 2 +
         (∑ a ∈ ({1, 3} : Finset (Fin 4)), (![1, 1, 1, 1] : Fin 4 → ℝ) a) *
         (∑ a ∈ ({1, 3} : Finset (Fin 4)),
           v a ^ 2 * ((![0, 1 / 4, 0, 1 / 4] : Fin 4 → ℝ) a) ^ 2 /
             (![1, 1, 1, 1] : Fin 4 → ℝ) a)) := by
      simp only [Fin.sum_univ_four, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
        Msec, ψ, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      rw [hq_00, hq_01, hq_02, hq_03, hq_11, hq_12, hq_13, hq_22, hq_23, hq_33,
        hconjQ ((S.X ^ 2) S.g) S.x, hq_01,
        hconjQ S.y S.x, hq_02,
        hconjQ (S.X S.y) S.x, hq_03,
        hconjQ S.y ((S.X ^ 2) S.g), hq_12,
        hconjQ (S.X S.y) ((S.X ^ 2) S.g), hq_13,
        hconjQ (S.X S.y) S.y, hq_23,
        h_xx, h_yy, h_XyXy, h_gx, h_gy, h_gX2g, h_gXy,
        h_xX2g, h_xXy, h_X2gX2g, h_X2gy, h_X2gXy,
        hconjI ((S.X ^ 2) S.g) S.x, h_xX2g,
        hconjI S.y S.x,
        hconjI (S.X S.y) S.x, h_xXy,
        hconjI S.y ((S.X ^ 2) S.g), h_X2gy,
        hconjI (S.X S.y) ((S.X ^ 2) S.g), h_X2gXy,
        hconjI (S.X S.y) S.y]
      have h_xy_re : (⟪S.x, S.y⟫_ℂ).re = t := rfl
      have h_beta_re : (⟪S.y, S.X S.y⟫_ℂ).re = beta := rfl
      have h_m3_re : (⟪S.g, (S.X ^ 3) S.g⟫_ℂ).re = m3 := rfl
      have h_N2_re : (⟪S.g, (S.X ^ 2) S.y⟫_ℂ).re = N2 := rfl
      have h_M4_re : (⟪S.g, (S.X ^ 4) S.g⟫_ℂ).re = M4 := rfl
      have h_n3_re : (⟪S.g, (S.X ^ 3) S.y⟫_ℂ).re = n3 := rfl
      rw [h_xy_re, h_beta_re, h_m3_re, h_N2_re, h_M4_re, h_n3_re]
      simp only [Complex.zero_re, Complex.ofReal_re]
      ring
    linarith
  -- Combine `Tr(Y_G G0) ≥ 0`, `Tr(Y_D Msec) ≥ 0`, and `λ · cuts ≥ 0`!
  have hTrG : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, (certYG i j : ℝ) * G0 i j := by
    have h := ldlt_trace_nonneg_rat certLG certDG G0 certDG_nonneg hG0_psd
    convert h using 2 with i
    refine Finset.sum_congr rfl fun j _ => by rw [certYG_eq_ldlt i j]
  have hTrD : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (certYD i j : ℝ) * Msec i j := by
    have h := ldlt_trace_nonneg_rat certLD certDD Msec certDD_nonneg hMsec_psd
    convert h using 2 with i
    refine Finset.sum_congr rfl fun j _ => by rw [certYD_eq_ldlt i j]
  have hCuts : 0 ≤ (certLambda 0 : ℝ) * m + (certLambda 1 : ℝ) * t +
      (certLambda 2 : ℝ) * (1 / 2 - m) + (certLambda 3 : ℝ) * (1 / 2 - t) := by
    have hl0 : (0 : ℝ) ≤ certLambda 0 := Rat.cast_nonneg.mpr (certLambda_nonneg 0)
    have hl1 : (0 : ℝ) ≤ certLambda 1 := Rat.cast_nonneg.mpr (certLambda_nonneg 1)
    have hl2 : (0 : ℝ) ≤ certLambda 2 := Rat.cast_nonneg.mpr (certLambda_nonneg 2)
    have hl3 : (0 : ℝ) ≤ certLambda 3 := Rat.cast_nonneg.mpr (certLambda_nonneg 3)
    have hm0 : 0 ≤ m := sq_nonneg _
    have hm12 : m ≤ 1 / 2 := S.m_le_half
    have ht0 : 0 ≤ t := le_trans S.l_nonneg S.l_le_t
    have ht12 : t ≤ 1 / 2 := le_trans S.t_le_m hm12
    nlinarith
  -- Exact rational cancellation identity!
  have hCancel : (betaRawCap : ℝ) - beta =
      (∑ i : Fin 5, ∑ j : Fin 5, (certYG i j : ℝ) * G0 i j) +
      (∑ i : Fin 4, ∑ j : Fin 4, (certYD i j : ℝ) * Msec i j) +
      ((certLambda 0 : ℝ) * m + (certLambda 1 : ℝ) * t +
       (certLambda 2 : ℝ) * (1 / 2 - m) + (certLambda 3 : ℝ) * (1 / 2 - t)) := by
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, certYG, certYD, certLambda, betaRawCap,
      G0, Msec, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    norm_num
    ring
  linarith

/-- Appendix B (Single-Cell 5-Vector Rational Dual Certificate Proving `|β_int| < 0.772952 < 1`). -/
theorem app_b_single_cell_rational_beta_bound :
    (∀ v : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, v i * (certYG i j : ℝ) * v j) ∧
    (∀ v : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * (certYD i j : ℝ) * v j) ∧
    (∀ k : Fin 4, 0 ≤ certLambda k) ∧
    (27 : ℚ) * betaRawCap ^ 4 < (772952 / 1000000 : ℚ) ^ 4 ∧
    ∀ S : AdmissibleFormSystem,
      |S.betaRaw| ≤ (betaRawCap : ℝ) ∧
      |S.betaInt| < 772952 / 1000000 := by
  have hYG : ∀ v : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, v i * (certYG i j : ℝ) * v j := by
    intro v
    have h := ldlt_quad_nonneg_rat certLG certDG certDG_nonneg v
    convert h using 2 with i
    refine Finset.sum_congr rfl fun j _ => by rw [certYG_eq_ldlt i j]
  have hYD : ∀ v : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * (certYD i j : ℝ) * v j := by
    intro v
    have h := ldlt_quad_nonneg_rat certLD certDD certDD_nonneg v
    convert h using 2 with i
    refine Finset.sum_congr rfl fun j _ => by rw [certYD_eq_ldlt i j]
  have hPow4 : (27 : ℚ) * betaRawCap ^ 4 < (772952 / 1000000 : ℚ) ^ 4 := by
    norm_num [betaRawCap]
  refine ⟨hYG, hYD, certLambda_nonneg, hPow4, ?_⟩
  intro S
  have hpos : S.betaRaw ≤ (betaRawCap : ℝ) := betaRaw_le_cap S
  have hneg : -S.betaRaw ≤ (betaRawCap : ℝ) := by
    rw [← negXSystem_betaRaw S]; exact betaRaw_le_cap (negXSystem S)
  have habs : |S.betaRaw| ≤ (betaRawCap : ℝ) := abs_le.mpr ⟨by linarith, hpos⟩
  refine ⟨habs, ?_⟩
  have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have h34 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hPow4R : (27 : ℝ) * (betaRawCap : ℝ) ^ 4 < (772952 / 1000000 : ℝ) ^ 4 := by
    norm_num [betaRawCap]
  have hInt4 : |S.betaInt| ^ 4 < (772952 / 1000000 : ℝ) ^ 4 := by
    rw [AdmissibleFormSystem.betaInt, abs_mul, abs_of_nonneg h3nn, mul_pow, h34]
    have h4 : |S.betaRaw| ^ 4 ≤ (betaRawCap : ℝ) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 4
    linarith
  by_contra hge
  push Not at hge
  have h4ge : (772952 / 1000000 : ℝ) ^ 4 ≤ |S.betaInt| ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hge 4
  linarith

end KuzykLimits
