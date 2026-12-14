/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core
public import KuzykLimits.MagneticLocalization

/-!
# All-Order Universal Gevrey-1 Stark Upper Bounds (Section 3, Theorem 3.1)

Proves `KuzykLimits.thm_3_1_all_order_gevrey1_stark_bounds`: for every `S : AdmissibleFormSystem`,
`e₁ = 0`, `e₂ = -α_int / 2`, `e₃ = -β_raw`, `e₄ = -γ_int`, and `‖e_n‖ ≤ (180 e)^n n!` for
every `n ≥ 2`.
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

namespace GevreyStark

/-- Moment bound `‖X^k g‖ ≤ k!` for every `k : ℕ` (Section 3 proof). -/
lemma norm_X_pow_g_le (S : AdmissibleFormSystem) (k : ℕ) :
    ‖(S.X ^ k) S.g‖ ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_apply, S.g_norm, Nat.factorial_zero, Nat.cast_one]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
      have hm : ‖S.x‖ ^ 2 ≤ 1 / 2 := S.m_le_half
      change ‖S.x‖ ≤ 1
      nlinarith [norm_nonneg S.x]
    | succ k =>
      set n := k + 2
      have htrk := S.trk_form ⟨S.g, S.g_mem_DomH⟩ ⟨S.g, S.g_mem_DomH⟩ n n (by omega)
      simp only [S.H_g, inner_zero_right, inner_zero_left, mul_zero, add_zero, zero_add] at htrk
      have hqRe : (S.qH ((S.X ^ n) S.g) ((S.X ^ n) S.g)).re =
          ((n : ℝ) ^ 2 / 2) * ‖(S.X ^ (n - 1)) S.g‖ ^ 2 := by
        rw [htrk, S.inner_self_eq_ofReal_norm_sq]
        simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hQle : ‖S.Q ((S.X ^ n) S.g)‖ ^ 2 ≤ ((n : ℝ) ^ 2 / 2) * ‖(S.X ^ (n - 1)) S.g‖ ^ 2 := by
        rw [← hqRe]; exact S.qH_gap ((S.X ^ n) S.g)
      have hgle : ‖⟪S.g, (S.X ^ n) S.g⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(S.X ^ (n - 1)) S.g‖ ^ 2 := by
        have hEq : ⟪S.g, (S.X ^ n) S.g⟫_ℂ = ⟪S.x, (S.X ^ (n - 1)) S.g⟫_ℂ := by
          rw [AdmissibleFormSystem.x, S.X_symm]
          congr 1
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1, pow_succ']
          rfl
        rw [hEq]
        have hCS := norm_inner_le_norm (𝕜 := ℂ) S.x ((S.X ^ (n - 1)) S.g)
        have hsq : ‖⟪S.x, (S.X ^ (n - 1)) S.g⟫_ℂ‖ ^ 2 ≤ ‖S.x‖ ^ 2 * ‖(S.X ^ (n - 1)) S.g‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hCS 2
          rwa [mul_pow] at this
        have hm : ‖S.x‖ ^ 2 ≤ 1 / 2 := S.m_le_half
        nlinarith [sq_nonneg ‖(S.X ^ (n - 1)) S.g‖]
      have htot : ‖(S.X ^ n) S.g‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖(S.X ^ (n - 1)) S.g‖ ^ 2 := by
        have h1 : (n : ℝ) ^ 2 / 2 + 1 / 2 ≤ (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          nlinarith
        have hsplit := S.norm_sq_eq_Q_add_g ((S.X ^ n) S.g)
        nlinarith [sq_nonneg ‖(S.X ^ (n - 1)) S.g‖]
      have hstep : ‖(S.X ^ n) S.g‖ ≤ (n : ℝ) * ‖(S.X ^ (n - 1)) S.g‖ := by
        have hnn : 0 ≤ (n : ℝ) * ‖(S.X ^ (n - 1)) S.g‖ := by positivity
        nlinarith [norm_nonneg ((S.X ^ n) S.g), sq_nonneg (‖(S.X ^ n) S.g‖ - (n : ℝ) * ‖(S.X ^ (n - 1)) S.g‖)]
      have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
        have : n = (k + 1) + 1 := rfl
        rw [this, Nat.factorial_succ, Nat.cast_mul]
        simp
      rw [hfac]
      exact le_trans hstep (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

/-- Resolvent moment recurrence:
`‖X^k (R v)‖ ≤ ‖X^k v‖ + 2 k! ‖v‖ + (k / √2) ‖X^{k-1} (R v)‖` for `k ≥ 1`. -/
lemma norm_X_pow_R_le (S : AdmissibleFormSystem) (v : S.V) (k : ℕ) (hk : 1 ≤ k) :
    ‖(S.X ^ k) (S.R v)‖ ≤
      ‖(S.X ^ k) v‖ + 2 * (Nat.factorial k : ℝ) * ‖v‖ +
      ((k : ℝ) / Real.sqrt 2) * ‖(S.X ^ (k - 1)) (S.R v)‖ := by
  set y := S.R v
  have hyDom : y ∈ S.DomH := S.R_mem_DomH v
  have hHy : S.H ⟨y, hyDom⟩ = S.Q v := S.H_R v
  have htrk := S.trk_form ⟨y, hyDom⟩ ⟨y, hyDom⟩ k k (by omega)
  rw [hHy] at htrk
  have hk0 : ((k + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfrac : (k : ℂ) / ((k + k : ℕ) : ℂ) = (1 / 2 : ℂ) := by
    rw [div_eq_div_iff hk0 (by norm_num : (2 : ℂ) ≠ 0)]
    push_cast; ring
  have hX2k : ⟪(S.X ^ (k + k)) y, S.Q v⟫_ℂ = ⟪(S.X ^ k) y, (S.X ^ k) (S.Q v)⟫_ℂ := by
    rw [pow_add, Module.End.mul_apply, S.X_pow_symm k]
  have hX2k' : ⟪S.Q v, (S.X ^ (k + k)) y⟫_ℂ = starRingEnd ℂ ⟪(S.X ^ k) y, (S.X ^ k) (S.Q v)⟫_ℂ := by
    rw [← inner_conj_symm, hX2k]
  have hqRe : (S.qH ((S.X ^ k) y) ((S.X ^ k) y)).re =
      (⟪(S.X ^ k) y, (S.X ^ k) (S.Q v)⟫_ℂ).re + ((k : ℝ) ^ 2 / 2) * ‖(S.X ^ (k - 1)) y‖ ^ 2 := by
    rw [htrk, hfrac, hX2k, hX2k', S.inner_self_eq_ofReal_norm_sq]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hQle : ‖S.Q ((S.X ^ k) y)‖ ^ 2 ≤
      ‖(S.X ^ k) y‖ * ‖(S.X ^ k) (S.Q v)‖ + ((k : ℝ) ^ 2 / 2) * ‖(S.X ^ (k - 1)) y‖ ^ 2 := by
    have h1 := S.qH_gap ((S.X ^ k) y)
    rw [hqRe] at h1
    change ‖S.Q ((S.X ^ k) y)‖ ^ 2 ≤ _ at h1
    have h2 : (⟪(S.X ^ k) y, (S.X ^ k) (S.Q v)⟫_ℂ).re ≤ ‖(S.X ^ k) y‖ * ‖(S.X ^ k) (S.Q v)‖ :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
    linarith
  have hXQv : ‖(S.X ^ k) (S.Q v)‖ ≤ ‖(S.X ^ k) v‖ + (Nat.factorial k : ℝ) * ‖v‖ := by
    rw [AdmissibleFormSystem.Q, map_sub, map_smul]
    calc ‖(S.X ^ k) v - ⟪S.g, v⟫_ℂ • (S.X ^ k) S.g‖
        ≤ ‖(S.X ^ k) v‖ + ‖⟪S.g, v⟫_ℂ • (S.X ^ k) S.g‖ := norm_sub_le _ _
      _ = ‖(S.X ^ k) v‖ + ‖⟪S.g, v⟫_ℂ‖ * ‖(S.X ^ k) S.g‖ := by rw [norm_smul]
      _ ≤ ‖(S.X ^ k) v‖ + ‖v‖ * (Nat.factorial k : ℝ) := by
          have hg1 : ‖⟪S.g, v⟫_ℂ‖ ≤ ‖v‖ := by
            have := norm_inner_le_norm (𝕜 := ℂ) S.g v; rwa [S.g_norm, one_mul] at this
          have := mul_le_mul hg1 (norm_X_pow_g_le S k) (norm_nonneg _) (norm_nonneg _)
          linarith
      _ = ‖(S.X ^ k) v‖ + (Nat.factorial k : ℝ) * ‖v‖ := by ring
  have hgy : ‖⟪S.g, (S.X ^ k) y⟫_ℂ‖ ≤ (Nat.factorial k : ℝ) * ‖v‖ := by
    rw [← S.X_pow_symm k]
    calc ‖⟪(S.X ^ k) S.g, y⟫_ℂ‖ ≤ ‖(S.X ^ k) S.g‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (Nat.factorial k : ℝ) * ‖v‖ :=
          mul_le_mul (norm_X_pow_g_le S k) (le_trans (S.norm_R_le v) (S.norm_Q_le v))
            (norm_nonneg _) (Nat.cast_nonneg _)
  set U := ‖(S.X ^ k) y‖
  set B := ‖(S.X ^ k) v‖ + (Nat.factorial k : ℝ) * ‖v‖
  set C := (Nat.factorial k : ℝ) * ‖v‖ + ((k : ℝ) / Real.sqrt 2) * ‖(S.X ^ (k - 1)) y‖
  have hU2 : U ^ 2 ≤ U * B + C ^ 2 := by
    have hsplit := S.norm_sq_eq_Q_add_g ((S.X ^ k) y)
    have hC2 : ((Nat.factorial k : ℝ) * ‖v‖) ^ 2 + ((k : ℝ) ^ 2 / 2) * ‖(S.X ^ (k - 1)) y‖ ^ 2 ≤ C ^ 2 := by
      have hsq2 : ((k : ℝ) / Real.sqrt 2) ^ 2 = (k : ℝ) ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcross : 0 ≤ 2 * ((Nat.factorial k : ℝ) * ‖v‖) *
          (((k : ℝ) / Real.sqrt 2) * ‖(S.X ^ (k - 1)) y‖) := by positivity
      have hCexp : C ^ 2 = ((Nat.factorial k : ℝ) * ‖v‖) ^ 2 +
          2 * ((Nat.factorial k : ℝ) * ‖v‖) * (((k : ℝ) / Real.sqrt 2) * ‖(S.X ^ (k - 1)) y‖) +
          ((k : ℝ) ^ 2 / 2) * ‖(S.X ^ (k - 1)) y‖ ^ 2 := by
        simp only [C]; ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      linarith
    have hgy2 : ‖⟪S.g, (S.X ^ k) y⟫_ℂ‖ ^ 2 ≤ ((Nat.factorial k : ℝ) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgy 2
    have hUB : U * ‖(S.X ^ k) (S.Q v)‖ ≤ U * B :=
      mul_le_mul_of_nonneg_left hXQv (norm_nonneg _)
    linarith
  have hBC : U ≤ B + C := by
    have hU0 : 0 ≤ U := norm_nonneg _
    have hB0 : 0 ≤ B := by positivity
    have hC0 : 0 ≤ C := by positivity
    nlinarith
  calc U ≤ B + C := hBC
    _ = ‖(S.X ^ k) v‖ + 2 * (Nat.factorial k : ℝ) * ‖v‖ +
        ((k : ℝ) / Real.sqrt 2) * ‖(S.X ^ (k - 1)) y‖ := by ring

/-- Finite-horizon Banach scale `A_L^{(K)}(v) = max_{0 ≤ k ≤ K} ‖X^k v‖ / (L^k k!)`. -/
noncomputable def banachScale (S : AdmissibleFormSystem) (L : ℝ) (K : ℕ) (v : S.V) : ℝ :=
  (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    (fun k => ‖(S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ)))

lemma banachScale_nonneg (S : AdmissibleFormSystem) {L : ℝ} (hL : 0 < L) (K : ℕ) (v : S.V) :
    0 ≤ banachScale S L K v := by
  have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
  have hle := Finset.le_sup' (f := fun k => ‖(S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ))) h0
  exact le_trans (by positivity) hle

lemma term_le_banachScale (S : AdmissibleFormSystem) (L : ℝ) (K : ℕ) (v : S.V)
    {k : ℕ} (hk : k ≤ K) :
    ‖(S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ)) ≤ banachScale S L K v :=
  Finset.le_sup' (f := fun k => ‖(S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

lemma norm_le_banachScale (S : AdmissibleFormSystem) (L : ℝ) (K : ℕ) (v : S.V) :
    ‖v‖ ≤ banachScale S L K v := by
  have h := term_le_banachScale S L K v (Nat.zero_le K)
  simpa using h

lemma banachScale_mono_K (S : AdmissibleFormSystem) (L : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (v : S.V) :
    banachScale S L K₁ v ≤ banachScale S L K₂ v := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact term_le_banachScale S L K₂ v (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hK)

lemma banachScale_mono_L (S : AdmissibleFormSystem) {L₁ L₂ : ℝ} (hL1 : 0 < L₁) (hL : L₁ ≤ L₂)
    (K : ℕ) (v : S.V) :
    banachScale S L₂ K v ≤ banachScale S L₁ K v := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : L₁ ^ k * (Nat.factorial k : ℝ) ≤ L₂ ^ k * (Nat.factorial k : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hL1) hL k) (Nat.cast_nonneg _)
  have hpos : 0 < L₁ ^ k * (Nat.factorial k : ℝ) := by positivity
  exact le_trans (div_le_div_of_nonneg_left (norm_nonneg _) hpos hpow)
    (term_le_banachScale S L₁ K v hk')

lemma banachScale_add_le (S : AdmissibleFormSystem) {L : ℝ} (hL : 0 < L) (K : ℕ) (u v : S.V) :
    banachScale S L K (u + v) ≤ banachScale S L K u + banachScale S L K v := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpos : 0 < L ^ k * (Nat.factorial k : ℝ) := by positivity
  rw [map_add]
  calc ‖(S.X ^ k) u + (S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ))
      ≤ (‖(S.X ^ k) u‖ + ‖(S.X ^ k) v‖) / (L ^ k * (Nat.factorial k : ℝ)) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (le_of_lt hpos)
    _ = ‖(S.X ^ k) u‖ / (L ^ k * (Nat.factorial k : ℝ)) +
        ‖(S.X ^ k) v‖ / (L ^ k * (Nat.factorial k : ℝ)) := add_div _ _ _
    _ ≤ banachScale S L K u + banachScale S L K v :=
        add_le_add (term_le_banachScale S L K u hk') (term_le_banachScale S L K v hk')

lemma banachScale_smul_le (S : AdmissibleFormSystem) (L : ℝ) (K : ℕ) (c : ℂ) (v : S.V) :
    banachScale S L K (c • v) ≤ ‖c‖ * banachScale S L K v := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_smul, norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (term_le_banachScale S L K v hk') (norm_nonneg _)

lemma banachScale_sum_le {ι : Type*} (S : AdmissibleFormSystem) {L : ℝ} (hL : 0 < L) (K : ℕ)
    (s : Finset ι) (f : ι → S.V) :
    banachScale S L K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, banachScale S L K (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine Finset.sup'_le _ _ fun k _ => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (banachScale_add_le S hL K _ _) (add_le_add le_rfl ih)

/-- Resolvent bound on Banach scale: `A_L^{(K)}(R v) ≤ 5 A_L^{(K)}(v)` for `L ≥ 2`. -/
lemma banachScale_R_le (S : AdmissibleFormSystem) {L : ℝ} (hL : 2 ≤ L) (K : ℕ) (v : S.V) :
    banachScale S L K (S.R v) ≤ 5 * banachScale S L K v := by
  have hLpos : 0 < L := by linarith
  set B := banachScale S L K v
  have hB0 : 0 ≤ B := banachScale_nonneg S hLpos K v
  have hInd : ∀ k : ℕ, k ≤ K →
      ‖(S.X ^ k) (S.R v)‖ / (L ^ k * (Nat.factorial k : ℝ)) ≤ 5 * B := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have h1 : ‖S.R v‖ ≤ ‖v‖ := le_trans (S.norm_R_le v) (S.norm_Q_le v)
      have h2 : ‖v‖ ≤ B := norm_le_banachScale S L K v
      linarith
    | succ k ih =>
      intro hk
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hrec := norm_X_pow_R_le S v (k + 1) hk1
      have hdenPos : 0 < L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by positivity
      have hprev : ‖(S.X ^ k) (S.R v)‖ / (L ^ k * (Nat.factorial k : ℝ)) ≤ 5 * B :=
        ih (Nat.le_of_succ_le hk)
      have hprevMul : ‖(S.X ^ k) (S.R v)‖ ≤ 5 * B * (L ^ k * (Nat.factorial k : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp hprev
      have htermV : ‖(S.X ^ (k + 1)) v‖ ≤ B * (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) :=
        (div_le_iff₀ hdenPos).mp (term_le_banachScale S L K v hk)
      have hvB : ‖v‖ ≤ B := norm_le_banachScale S L K v
      have hLpow : (1 : ℝ) ≤ L ^ (k + 1) := one_le_pow₀ (by linarith)
      have h2v : 2 * (Nat.factorial (k + 1) : ℝ) * ‖v‖ ≤
          2 * B * (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) := by
        have hB1 : ‖v‖ ≤ B * L ^ (k + 1) := by nlinarith
        have h1 : (Nat.factorial (k + 1) : ℝ) * ‖v‖ ≤
            (Nat.factorial (k + 1) : ℝ) * (B * L ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg _)
        linarith
      have hlast : (((k + 1 : ℕ) : ℝ) / Real.sqrt 2) * ‖(S.X ^ k) (S.R v)‖ ≤
          (5 / (2 * Real.sqrt 2)) * B * (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) := by
        have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hpow : L ^ (k + 1) = L * L ^ k := pow_succ' L k
        have hL2 : (1 : ℝ) / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
        have hmul := mul_le_mul_of_nonneg_left hprevMul
          (show 0 ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt 2 by positivity)
        have hrew : (((k + 1 : ℕ) : ℝ) / Real.sqrt 2) * (5 * B * (L ^ k * (Nat.factorial k : ℝ))) =
            (5 / (L * Real.sqrt 2)) * B * (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) := by
          rw [hpow, hfac]
          have hLne : L ≠ 0 := ne_of_gt hLpos
          field_simp [hLne, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [hrew] at hmul
        have hcoef : 5 / (L * Real.sqrt 2) ≤ 5 / (2 * Real.sqrt 2) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
        exact le_trans hmul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef hB0) (le_of_lt hdenPos))
      have hconst : (3 : ℝ) + 5 / (2 * Real.sqrt 2) ≤ 5 := by
        have hsq2 : (5 / 4 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hdiv : 5 / (2 * Real.sqrt 2) < 2 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [div_le_iff₀ hdenPos]
      have hsum : ‖(S.X ^ (k + 1)) (S.R v)‖ ≤
          (3 + 5 / (2 * Real.sqrt 2)) * B * (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) := by
        have hksub : k + 1 - 1 = k := rfl
        rw [hksub] at hrec
        linarith
      exact le_trans hsum (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst hB0) (le_of_lt hdenPos))
  exact Finset.sup'_le _ _ fun k hk => hInd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Operator `X` loss bound on Banach scale: `A_{L'}^{(K)}(X v) ≤ (L L' / (L' - L)) A_L^{(K+1)}(v)`. -/
lemma banachScale_X_le (S : AdmissibleFormSystem) {L L' : ℝ} (hL : 0 < L) (hLL' : L < L')
    (K : ℕ) (v : S.V) :
    banachScale S L' K (S.X v) ≤ (L * L' / (L' - L)) * banachScale S L (K + 1) v := by
  have hL' : 0 < L' := lt_trans hL hLL'
  have hdiff : 0 < L' - L := sub_pos.mpr hLL'
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hstep : ‖(S.X ^ (k + 1)) v‖ / (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) ≤
      banachScale S L (K + 1) v :=
    term_le_banachScale S L (K + 1) v (Nat.succ_le_succ hk')
  have hXeq : (S.X ^ k) (S.X v) = (S.X ^ (k + 1)) v := by
    rw [pow_succ]; rfl
  rw [hXeq]
  -- Elementary Bernoulli bound: `(k + 1) * (L / L')^k ≤ L' / (L' - L)`
  have hbern : ((k + 1 : ℕ) : ℝ) * (L / L') ^ k ≤ L' / (L' - L) := by
    have h1 : 1 + (k : ℝ) * ((L' - L) / L) ≤ (1 + (L' - L) / L) ^ k :=
      one_add_mul_le_pow (by linarith [div_nonneg (le_of_lt hdiff) (le_of_lt hL)]) k
    have h1eq : 1 + (L' - L) / L = L' / L := by field_simp [ne_of_gt hL]; ring
    rw [h1eq] at h1
    have h2 : ((k + 1 : ℕ) : ℝ) * (L' - L) ≤ L' * (L' / L) ^ k := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hL')
      have h3 : L' * (1 + (k : ℝ) * ((L' - L) / L)) = L' + (k : ℝ) * (L' / L) * (L' - L) := by
        field_simp [ne_of_gt hL]
      rw [h3] at hmul
      have h4 : (1 : ℝ) ≤ L' / L := (one_le_div hL).mpr (le_of_lt hLL')
      have h5 : (k : ℝ) * (L' - L) ≤ (k : ℝ) * (L' / L) * (L' - L) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h4' : (k : ℝ) * 1 ≤ (k : ℝ) * (L' / L) := mul_le_mul_of_nonneg_left h4 hk0
        nlinarith
      push_cast
      linarith
    have hinv : (L / L') ^ k = ((L' / L) ^ k)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, div_eq_mul_inv, mul_comm ((k + 1 : ℕ) : ℝ), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    have hrew : L' / (L' - L) * (L' * L⁻¹) ^ k = (L' * (L' / L) ^ k) / (L' - L) := by
      rw [← div_eq_mul_inv L' L]; ring
    rw [hrew, le_div_iff₀ hdiff]
    linarith
  have hiden : ‖(S.X ^ (k + 1)) v‖ / (L' ^ k * (Nat.factorial k : ℝ)) =
      (L * (((k + 1 : ℕ) : ℝ) * (L / L') ^ k)) *
        (‖(S.X ^ (k + 1)) v‖ / (L ^ (k + 1) * (Nat.factorial (k + 1) : ℝ))) := by
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ' L k, div_pow]
    have hLne : L ≠ 0 := ne_of_gt hL
    have hL'ne : L' ≠ 0 := ne_of_gt hL'
    have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hLne, hL'ne, hkne, hfne]
  rw [hiden]
  have hcoef : L * (((k + 1 : ℕ) : ℝ) * (L / L') ^ k) ≤ L * L' / (L' - L) := by
    calc L * (((k + 1 : ℕ) : ℝ) * (L / L') ^ k)
        ≤ L * (L' / (L' - L)) := mul_le_mul_of_nonneg_left hbern (le_of_lt hL)
      _ = L * L' / (L' - L) := by ring
  exact mul_le_mul hcoef hstep (by positivity) (by positivity)

private lemma catalan_le_four_pow (j : ℕ) : (catalan j : ℝ) ≤ 4 ^ j := by
  have hnat : catalan j ≤ 4 ^ j := by
    rw [catalan_eq_centralBinom_div]
    exact le_trans (Nat.div_le_self _ _) (Nat.centralBinom_le_four_pow j)
  exact_mod_cast hnat

private lemma pow_div_factorial_le_exp_pow (n : ℕ) :
    (n : ℝ) ^ n ≤ (Real.exp 1) ^ n * (Nat.factorial n : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) := by
    have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ (n : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      fun i _ => by positivity
    exact le_trans (Finset.single_le_sum hnn hmem) hsum
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hterm
  exact hterm

end GevreyStark

/-- Theorem 3.1 (Universal All-Order Gevrey-1 Stark Upper Bounds Across `𝒜`). -/
theorem thm_3_1_all_order_gevrey1_stark_bounds :
    ∀ S : AdmissibleFormSystem,
      rsCoeff S 1 = 0 ∧
      rsCoeff S 2 = -((S.alphaInt / 2 : ℝ) : ℂ) ∧
      rsCoeff S 3 = -(S.betaRaw : ℂ) ∧
      rsCoeff S 4 = -(S.gammaInt : ℂ) ∧
      ∀ n : ℕ, 2 ≤ n →
        ‖rsCoeff S n‖ ≤ (180 * Real.exp 1) ^ n * (Nat.factorial n : ℝ) := by
  intro S
  -- Low-order identifications `e₁, e₂, e₃, e₄`
  have hu0 : rsState S 0 = S.g := by rw [rsState]
  have hx_g : -⟪S.x, S.g⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    change -(starRingEnd ℂ ⟪S.g, S.X S.g⟫_ℂ) = 0
    rw [S.X_centered, map_zero, neg_zero]
  have he1 : rsCoeff S 1 = 0 := by
    rw [rsCoeff, hu0]; exact hx_g
  have hu1 : rsState S 1 = S.y := by
    rw [rsState, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, hu0, hx_g, zero_smul, add_zero]
    rfl
  have he2 : rsCoeff S 2 = -((S.alphaInt / 2 : ℝ) : ℂ) := by
    rw [rsCoeff, hu1, AdmissibleFormSystem.alphaInt,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), S.inner_x_y_eq_t]
  have hu2 : rsState S 2 = S.z := by
    rw [rsState, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, hu0, hu1, hx_g,
      zero_smul, zero_add, map_add, map_smul, S.R_g, smul_zero, add_zero]
    rw [← S.R_Q (S.X S.y)]
    rfl
  have hbeta_im : (⟪S.y, S.X S.y⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im (inner_conj_symm (S.X S.y) S.y)
    rw [S.X_symm] at h
    simp only [Complex.conj_im] at h
    linarith
  have he3 : rsCoeff S 3 = -(S.betaRaw : ℂ) := by
    rw [rsCoeff, hu2]
    have h1 : ⟪S.x, S.z⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ := by
      rw [← S.H_y, ← inner_conj_symm, ← S.qH_eq_inner_H S.z ⟨S.y, S.R_mem_DomH S.x⟩, S.qH_conj_symm]
      change S.qH S.y (S.R S.u) = ⟪S.y, S.X S.y⟫_ℂ
      have hQu : S.Q S.u = S.u := S.Q_eq_self_of_ortho (S.inner_g_Q _)
      rw [S.qH_phi_R, hQu, AdmissibleFormSystem.u, S.inner_Q_right]
      change ⟪S.y, S.X S.y⟫_ℂ - ⟪S.R S.x, S.g⟫_ℂ * ⟪S.g, S.X S.y⟫_ℂ = ⟪S.y, S.X S.y⟫_ℂ
      rw [S.inner_R_g, zero_mul, sub_zero]
    rw [h1]
    congr 1
    apply Complex.ext
    · rfl
    · exact hbeta_im
  have hu3 : rsState S 3 = S.R (S.X S.z + (-((S.t : ℝ) : ℂ)) • S.y) := by
    rw [rsState, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hu0, hu1, hu2, hx_g,
      zero_smul, zero_add, show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl,
      S.inner_x_y_eq_t, map_add, map_smul, S.R_g, smul_zero, add_zero]
  have he4 : rsCoeff S 4 = -(S.gammaInt : ℂ) := by
    rw [rsCoeff, hu3]
    have h1 : ⟪S.x, S.R (S.X S.z + (-((S.t : ℝ) : ℂ)) • S.y)⟫_ℂ =
        ⟪S.y, S.X S.z⟫_ℂ - (S.t : ℂ) * (S.l : ℂ) := by
      rw [← S.R_symm]
      change ⟪S.y, S.X S.z + (-((S.t : ℝ) : ℂ)) • S.y⟫_ℂ = _
      rw [inner_add_right, inner_smul_right, S.inner_self_eq_ofReal_norm_sq]
      change ⟪S.y, S.X S.z⟫_ℂ + -(S.t : ℂ) * (S.l : ℂ) = _
      ring
    have h2' : ⟪S.y, S.X S.z⟫_ℂ = ⟪S.u, S.R S.u⟫_ℂ := by
      rw [← S.X_symm]
      have hQ := S.inner_Q_left (S.X S.y) (S.R S.u)
      rw [S.R_ortho_g, mul_zero, sub_zero] at hQ
      exact hQ.symm
    rw [h1, h2']
    congr 1
    apply Complex.ext
    · simp [AdmissibleFormSystem.gammaInt]
    · simp [S.inner_R_self_im S.u]
  refine ⟨he1, he2, he3, he4, ?_⟩
  -- All-order Gevrey-1 bound for `n ≥ 2`
  intro n hn
  let L : ℕ → ℝ := fun j => 2 + (j : ℝ) / (n : ℝ)
  let U : ℕ → ℝ := fun j => GevreyStark.banachScale S (L j) (n - 1 - j) (rsState S j)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge2 : ∀ j : ℕ, 2 ≤ L j := fun j => by
    simp only [L]; linarith [div_nonneg (Nat.cast_nonneg j) (le_of_lt hnPos)]
  have hL_le3 : ∀ j : ℕ, j ≤ n → L j ≤ 3 := fun j hj => by
    simp only [L]
    have : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr (Nat.cast_le.mpr hj)
    linarith
  have hU0 : U 0 ≤ 1 := by
    change GevreyStark.banachScale S (L 0) (n - 1 - 0) (rsState S 0) ≤ 1
    rw [hu0]
    refine Finset.sup'_le _ _ fun k _ => ?_
    have h1 : ‖(S.X ^ k) S.g‖ ≤ (Nat.factorial k : ℝ) := GevreyStark.norm_X_pow_g_le S k
    have hL1 : (1 : ℝ) ≤ (L 0) ^ k := one_le_pow₀ (by linarith [hL_ge2 0])
    have hden : (Nat.factorial k : ℝ) ≤ (L 0) ^ k * (Nat.factorial k : ℝ) := by
      have : 0 ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (div_le_one (by positivity)).mpr (le_trans h1 hden)
  have hU_rec : ∀ j : ℕ, j < n → U j ≤ (45 * (n : ℝ)) ^ j * (catalan j : ℝ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjn
      cases j with
      | zero => simpa using hU0
      | succ j =>
        have hLstep : L j < L (j + 1) := by
          simp only [L]; rw [add_lt_add_iff_left]
          exact div_lt_div_of_pos_right (by push_cast; linarith) hnPos
        have hLdiff : L (j + 1) - L j = 1 / (n : ℝ) := by
          simp only [L]; push_cast; field_simp [ne_of_gt hnPos]; ring
        have hLprod : L j * L (j + 1) / (L (j + 1) - L j) ≤ 9 * (n : ℝ) := by
          rw [hLdiff, div_div_eq_mul_div, div_one]
          have h1 : L j ≤ 3 := hL_le3 j (by omega)
          have h2 : L (j + 1) ≤ 3 := hL_le3 (j + 1) (by omega)
          have h01 : 0 ≤ L j := by linarith [hL_ge2 j]
          have h02 : 0 ≤ L (j + 1) := by linarith [hL_ge2 (j + 1)]
          have h9 : L j * L (j + 1) ≤ 9 := by nlinarith
          exact mul_le_mul_of_nonneg_right h9 (le_of_lt hnPos)
        -- Bound `U (j + 1)` using `banachScale_R_le` + `banachScale_X_le`
        have hrs_step : rsState S (j + 1) = S.R (S.X (rsState S j) + ∑ k : Fin (j + 1),
            (-⟪S.x, rsState S k.1⟫_ℂ) • rsState S (j - k.1)) := by
          rw [rsState]
        have hStep1 : U (j + 1) ≤ 5 * GevreyStark.banachScale S (L (j + 1)) (n - 1 - (j + 1))
            (S.X (rsState S j) + ∑ k : Fin (j + 1),
              (-⟪S.x, rsState S k.1⟫_ℂ) • rsState S (j - k.1)) := by
          change GevreyStark.banachScale S (L (j + 1)) (n - 1 - (j + 1)) (rsState S (j + 1)) ≤ _
          rw [hrs_step]
          exact GevreyStark.banachScale_R_le S (hL_ge2 (j + 1)) _ _
        have hLpos : 0 < L (j + 1) := by linarith [hL_ge2 (j + 1)]
        have hAdd := GevreyStark.banachScale_add_le S hLpos (n - 1 - (j + 1))
          (S.X (rsState S j))
          (∑ k : Fin (j + 1), (-⟪S.x, rsState S k.1⟫_ℂ) • rsState S (j - k.1))
        have hXbd : GevreyStark.banachScale S (L (j + 1)) (n - 1 - (j + 1)) (S.X (rsState S j)) ≤
            9 * (n : ℝ) * U j := by
          have h1 := GevreyStark.banachScale_X_le S (by linarith [hL_ge2 j]) hLstep
            (n - 1 - (j + 1)) (rsState S j)
          have hKeq : n - 1 - (j + 1) + 1 = n - 1 - j := by omega
          rw [hKeq] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right hLprod
            (GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 j]) _ _))
        have hU0_ge1 : 1 ≤ U 0 := by
          change 1 ≤ GevreyStark.banachScale S (L 0) (n - 1 - 0) (rsState S 0)
          rw [hu0]
          have h := GevreyStark.norm_le_banachScale S (L 0) (n - 1 - 0) S.g
          rwa [S.g_norm] at h
        have hTerm0 : 45 * (n : ℝ) * U j + 5 * ∑ k : Fin (j + 1),
            (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) ≤
            45 * (n : ℝ) * ∑ k : Fin (j + 1), U k.1 * U (j - k.1) := by
          have hsplit : (∑ k : Fin (j + 1), U k.1 * U (j - k.1)) =
              U 0 * U j + ∑ k : Fin (j + 1), (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) := by
            have h0mem : (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) ∈ Finset.univ := Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ h0mem]
            simp only [Nat.sub_zero]
            congr 1
            rw [← Finset.add_sum_erase _ _ h0mem]
            simp only [ite_true, zero_add]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hk).1 (Fin.ext h0)
            simp [hne]
          rw [hsplit, mul_add]
          have h1 : 45 * (n : ℝ) * U j ≤ 45 * (n : ℝ) * (U 0 * U j) := by
            have hUj0 : 0 ≤ U j := GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 j]) _ _
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have h2 : 5 * ∑ k : Fin (j + 1), (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) ≤
              45 * (n : ℝ) * ∑ k : Fin (j + 1), (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) := by
            have hnn : 0 ≤ ∑ k : Fin (j + 1), (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) := by
              refine Finset.sum_nonneg fun k _ => ?_
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 k.1]) _ _)
                  (GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 (j - k.1)]) _ _)
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          linarith
        have hSumBd' : GevreyStark.banachScale S (L (j + 1)) (n - 1 - (j + 1))
            (∑ k : Fin (j + 1), (-⟪S.x, rsState S k.1⟫_ℂ) • rsState S (j - k.1)) ≤
            ∑ k : Fin (j + 1), (if k.1 = 0 then 0 else U k.1 * U (j - k.1)) := by
          refine le_trans (GevreyStark.banachScale_sum_le S hLpos _ _ _) (Finset.sum_le_sum fun k _ => ?_)
          by_cases hk0 : k.1 = 0
          · simp only [hk0, hu0, hx_g, zero_smul, ite_true]
            refine Finset.sup'_le _ _ fun m _ => by simp
          · simp only [hk0, ite_false]
            refine le_trans (GevreyStark.banachScale_smul_le S (L (j + 1)) _ _ _) ?_
            have hcoeff : ‖-⟪S.x, rsState S k.1⟫_ℂ‖ ≤ U k.1 := by
              rw [norm_neg]
              have hx1 : ‖S.x‖ ≤ 1 := by
                have hm : ‖S.x‖ ^ 2 ≤ 1 / 2 := S.m_le_half
                nlinarith [norm_nonneg S.x]
              calc ‖⟪S.x, rsState S k.1⟫_ℂ‖ ≤ ‖S.x‖ * ‖rsState S k.1‖ := norm_inner_le_norm _ _
                _ ≤ 1 * ‖rsState S k.1‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
                _ = ‖rsState S k.1‖ := one_mul _
                _ ≤ U k.1 := GevreyStark.norm_le_banachScale S (L k.1) (n - 1 - k.1) (rsState S k.1)
            have hst : GevreyStark.banachScale S (L (j + 1)) (n - 1 - (j + 1)) (rsState S (j - k.1)) ≤
                U (j - k.1) := by
              have hLle : L (j - k.1) ≤ L (j + 1) := by
                simp only [L]; rw [add_le_add_iff_left]
                exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hnPos)
              exact le_trans
                (GevreyStark.banachScale_mono_L S (by linarith [hL_ge2 (j - k.1)]) hLle _ _)
                (GevreyStark.banachScale_mono_K S (L (j - k.1)) (by omega) _)
            exact mul_le_mul hcoeff hst (GevreyStark.banachScale_nonneg S hLpos _ _)
              (GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 k.1]) _ _)
        have hU_step : U (j + 1) ≤ 45 * (n : ℝ) * ∑ k : Fin (j + 1), U k.1 * U (j - k.1) := by
          linarith
        have hIndSum : (∑ k : Fin (j + 1), U k.1 * U (j - k.1)) ≤
            (45 * (n : ℝ)) ^ j * (catalan (j + 1) : ℝ) := by
          have hcat : (catalan (j + 1) : ℝ) =
              ∑ k : Fin (j + 1), (catalan k.1 : ℝ) * (catalan (j - k.1) : ℝ) := by
            rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b),
              Finset.sum_range]
            push_cast
            rfl
          rw [hcat, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := ih k.1 (by omega) (by omega)
          have h2 := ih (j - k.1) (by omega) (by omega)
          have hprod := mul_le_mul h1 h2
            (GevreyStark.banachScale_nonneg S (by linarith [hL_ge2 (j - k.1)]) _ _)
            (by positivity)
          have hpow : (45 * (n : ℝ)) ^ k.1 * (45 * (n : ℝ)) ^ (j - k.1) = (45 * (n : ℝ)) ^ j := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)]
          calc U k.1 * U (j - k.1)
              ≤ ((45 * (n : ℝ)) ^ k.1 * (catalan k.1 : ℝ)) *
                ((45 * (n : ℝ)) ^ (j - k.1) * (catalan (j - k.1) : ℝ)) := hprod
            _ = ((45 * (n : ℝ)) ^ k.1 * (45 * (n : ℝ)) ^ (j - k.1)) *
                ((catalan k.1 : ℝ) * (catalan (j - k.1) : ℝ)) := by ring
            _ = (45 * (n : ℝ)) ^ j * ((catalan k.1 : ℝ) * (catalan (j - k.1) : ℝ)) := by rw [hpow]
        calc U (j + 1)
            ≤ 45 * (n : ℝ) * ∑ k : Fin (j + 1), U k.1 * U (j - k.1) := hU_step
          _ ≤ 45 * (n : ℝ) * ((45 * (n : ℝ)) ^ j * (catalan (j + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hIndSum (by positivity)
          _ = (45 * (n : ℝ)) ^ (j + 1) * (catalan (j + 1) : ℝ) := by rw [pow_succ']; ring
  -- Final step: `‖e_n‖ ≤ U (n - 1) ≤ (180 n)^(n - 1) ≤ (180 n)^n ≤ (180 e)^n n!`
  have hen : ‖rsCoeff S n‖ ≤ U (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1]
    change ‖-⟪S.x, rsState S (n - 1)⟫_ℂ‖ ≤ U (n - 1)
    rw [norm_neg]
    have hx1 : ‖S.x‖ ≤ 1 := by
      have hm : ‖S.x‖ ^ 2 ≤ 1 / 2 := S.m_le_half
      nlinarith [norm_nonneg S.x]
    calc ‖⟪S.x, rsState S (n - 1)⟫_ℂ‖ ≤ ‖S.x‖ * ‖rsState S (n - 1)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖rsState S (n - 1)‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ = ‖rsState S (n - 1)‖ := one_mul _
      _ ≤ U (n - 1) := GevreyStark.norm_le_banachScale S (L (n - 1)) _ _
  have hUn1 : U (n - 1) ≤ (180 * (n : ℝ)) ^ (n - 1) := by
    have h1 := hU_rec (n - 1) (by omega)
    have h2 := GevreyStark.catalan_le_four_pow (n - 1)
    calc U (n - 1) ≤ (45 * (n : ℝ)) ^ (n - 1) * (catalan (n - 1) : ℝ) := h1
      _ ≤ (45 * (n : ℝ)) ^ (n - 1) * 4 ^ (n - 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (180 * (n : ℝ)) ^ (n - 1) := by rw [← mul_pow]; ring
  have hpowLe : (180 * (n : ℝ)) ^ (n - 1) ≤ (180 * (n : ℝ)) ^ n := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1)
  have hexp : (180 * (n : ℝ)) ^ n ≤ (180 * Real.exp 1) ^ n * (Nat.factorial n : ℝ) := by
    rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (GevreyStark.pow_div_factorial_le_exp_pow n) (by positivity)
  exact le_trans hen (le_trans hUn1 (le_trans hpowLe hexp))

end KuzykLimits
