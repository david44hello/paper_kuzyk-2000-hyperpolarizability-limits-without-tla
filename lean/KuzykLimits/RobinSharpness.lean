/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import KuzykLimits.Core

/-!
# Matching Factorial Lower Bound on the Half-Line Robin Hamiltonian (Theorem 3.2)

Proves `KuzykLimits.thm_3_2_half_line_robin_factorial_lower_bound` for the gapped half-line
Robin Hamiltonian `H_raw = -1/2 d²/dx²` with boundary condition `ψ'(0) = -√2 ψ(0)` (`κ = √2`):
1. Exact polynomial Riccati ODE `b_n' - 2κ b_n = -S_n + 2 |e_n|` with `b_n(0) = 0` (`n ≥ 2`);
2. Nonnegativity `B_{n, q} ≥ 0`, leading bound `B_{n, n} ≥ κ^{-n} (2κ)^{-(n-1)}`, and
   universal factorial lower bound `|e_n| ≥ (8 √2)^{-n} n!` (`n ≥ 2`);
3. Exact low-order checks `|e_2| = 1/16` and `|e_3| = 5 / (64 √2)`;
4. Continuum ground-state ODE, boundary condition, normalization `∫_0^∞ g(x)² dx = 1`, and
   dipole moment `∫_0^∞ x g(x)² dx = 1 / (2κ)`.
-/

@[expose] public section

namespace KuzykLimits

open scoped BigOperators
open Filter MeasureTheory

section Helpers

private lemma robinKappa_pos : 0 < robinKappa :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma robinKappa_ne_zero : robinKappa ≠ 0 :=
  ne_of_gt robinKappa_pos

private lemma robinKappa_sq : robinKappa ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Riccati convolution polynomial `S_n = ∑_{j=1}^{n-1} b_j b_{n-j}`. -/
private noncomputable def robinS (n : ℕ) : Polynomial ℝ :=
  ∑ j : Fin (n - 1), robinPoly (j.1 + 1) * robinPoly (n - (j.1 + 1))

private lemma robinPoly_one_eq : robinPoly 1 = Polynomial.C (1 / robinKappa) * Polynomial.X := by
  simp [robinPoly]

private lemma robinPoly_succ_succ_eq (n : ℕ) :
    robinPoly (n + 2) =
      ∑ q ∈ Finset.Icc 1 (n + 2),
        Polynomial.C
          (∑ r ∈ Finset.range (n + 2 + 1 - q),
            ((Nat.factorial (q + r) : ℝ) /
              ((Nat.factorial q : ℝ) * (2 * robinKappa) ^ (r + 1))) *
            (robinS (n + 2)).coeff (q + r)) *
        Polynomial.X ^ q := by
  have hS : (∑ j : Fin (n + 1), robinPoly (j.1 + 1) * robinPoly (n + 2 - (j.1 + 1))) =
      robinS (n + 2) := by
    unfold robinS
    exact Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
  rw [← hS]
  simp only [robinPoly]

private lemma robinCoeff_succ_succ_eq (n q : ℕ) :
    robinCoeff (n + 2) q =
      if q ∈ Finset.Icc 1 (n + 2) then
        ∑ r ∈ Finset.range (n + 2 + 1 - q),
          ((Nat.factorial (q + r) : ℝ) /
            ((Nat.factorial q : ℝ) * (2 * robinKappa) ^ (r + 1))) *
          (robinS (n + 2)).coeff (q + r)
      else 0 := by
  unfold robinCoeff
  rw [robinPoly_succ_succ_eq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

private lemma robinCoeff_zero (n : ℕ) : robinCoeff n 0 = 0 := by
  match n with
  | 0 => simp [robinCoeff, robinPoly]
  | 1 => simp [robinCoeff, robinPoly]
  | n + 2 =>
    rw [robinCoeff_succ_succ_eq]
    simp

private lemma robinCoeff_eq_zero_of_gt (n q : ℕ) (hq : n < q) : robinCoeff n q = 0 := by
  match n with
  | 0 => simp [robinCoeff, robinPoly]
  | 1 =>
    simp only [robinCoeff, robinPoly, Polynomial.coeff_C_mul_X]
    split_ifs with h
    · omega
    · rfl
  | n + 2 =>
    rw [robinCoeff_succ_succ_eq]
    have hnot : q ∉ Finset.Icc 1 (n + 2) := by
      simp only [Finset.mem_Icc]
      omega
    simp [hnot]

private lemma robinPoly_natDegree_le (n : ℕ) : (robinPoly n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro q hq
  exact robinCoeff_eq_zero_of_gt n q hq

private lemma robinS_coeff_zero (n : ℕ) : (robinS n).coeff 0 = 0 := by
  unfold robinS
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.mul_coeff_zero]
  have h0 : (robinPoly (j.1 + 1)).coeff 0 = 0 := robinCoeff_zero (j.1 + 1)
  simp [h0]

private lemma robinS_coeff_eq_zero_of_gt (n q : ℕ) (hq : n < q) : (robinS n).coeff q = 0 := by
  unfold robinS
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 := robinPoly_natDegree_le (j.1 + 1)
  have h2 := robinPoly_natDegree_le (n - (j.1 + 1))
  have hdeg : (robinPoly (j.1 + 1) * robinPoly (n - (j.1 + 1))).natDegree ≤
      (robinPoly (j.1 + 1)).natDegree + (robinPoly (n - (j.1 + 1))).natDegree :=
    Polynomial.natDegree_mul_le
  omega

private lemma robinCoeff_recurrence (n q : ℕ) (hn : 2 ≤ n) (hq : 1 ≤ q) :
    2 * robinKappa * robinCoeff n q =
      (robinS n).coeff q + ((q + 1 : ℕ) : ℝ) * robinCoeff n (q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases hqn : m + 2 < q
  · rw [robinCoeff_eq_zero_of_gt (m + 2) q hqn,
      robinCoeff_eq_zero_of_gt (m + 2) (q + 1) (by omega),
      robinS_coeff_eq_zero_of_gt (m + 2) q hqn]
    ring
  · have hq_le : q ≤ m + 2 := by omega
    have hq_mem : q ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨hq, hq_le⟩
    rw [robinCoeff_succ_succ_eq m q, ite_eq_left_iff.mpr (fun h => (h hq_mem).elim)]
    have hlen : m + 2 + 1 - q = (m + 2 - q) + 1 := by omega
    rw [hlen, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have h0 :
        2 * robinKappa *
          (((Nat.factorial (q + 0) : ℝ) /
            ((Nat.factorial q : ℝ) * (2 * robinKappa) ^ (0 + 1))) *
            (robinS (m + 2)).coeff (q + 0)) =
        (robinS (m + 2)).coeff q := by
      have hfac : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have h2k : (2 * robinKappa : ℝ) ≠ 0 := mul_ne_zero two_ne_zero robinKappa_ne_zero
      simp only [add_zero, zero_add, pow_one]
      field_simp [hfac, h2k, robinKappa_ne_zero]
    have htail :
        (∑ k ∈ Finset.range (m + 2 - q),
          2 * robinKappa *
            (((Nat.factorial (q + (k + 1)) : ℝ) /
              ((Nat.factorial q : ℝ) * (2 * robinKappa) ^ (k + 1 + 1))) *
              (robinS (m + 2)).coeff (q + (k + 1)))) =
        ((q + 1 : ℕ) : ℝ) * robinCoeff (m + 2) (q + 1) := by
      by_cases hqm : q = m + 2
      · subst hqm
        simp [robinCoeff_eq_zero_of_gt (m + 2) (m + 2 + 1) (by omega)]
      · have hq1_le : q + 1 ≤ m + 2 := by omega
        have hq1_mem : q + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, hq1_le⟩
        rw [robinCoeff_succ_succ_eq m (q + 1), ite_eq_left_iff.mpr (fun h => (h hq1_mem).elim),
          Finset.mul_sum]
        have hrange : m + 2 + 1 - (q + 1) = m + 2 - q := by omega
        rw [hrange]
        apply Finset.sum_congr rfl
        intro k _
        have hidx : q + (k + 1) = (q + 1) + k := by omega
        rw [hidx]
        have hfac_q : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        have hfac_q1 : (Nat.factorial (q + 1) : ℝ) = ((q + 1 : ℕ) : ℝ) * (Nat.factorial q : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have h2k : (2 * robinKappa : ℝ) ≠ 0 := mul_ne_zero two_ne_zero robinKappa_ne_zero
        rw [hfac_q1, pow_succ (2 * robinKappa) (k + 1)]
        field_simp [hfac_q, h2k, robinKappa_ne_zero]
    linarith

private lemma robinPoly_eval_zero (n : ℕ) : (robinPoly n).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact robinCoeff_zero n

private lemma robinPoly_riccati_ode (n : ℕ) (hn : 2 ≤ n) :
    Polynomial.derivative (robinPoly n) - Polynomial.C (2 * robinKappa) * robinPoly n =
      -(∑ j : Fin (n - 1), robinPoly (j.1 + 1) * robinPoly (n - (j.1 + 1))) +
      Polynomial.C (2 * robinEnergy n) := by
  change Polynomial.derivative (robinPoly n) - Polynomial.C (2 * robinKappa) * robinPoly n =
    -robinS n + Polynomial.C (2 * robinEnergy n)
  apply Polynomial.ext
  intro q
  simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C]
  match q with
  | 0 =>
    simp only [zero_add, ite_true]
    have h0 : (robinPoly n).coeff 0 = 0 := robinCoeff_zero n
    have hS0 : (robinS n).coeff 0 = 0 := robinS_coeff_zero n
    rw [h0, hS0]
    unfold robinEnergy robinCoeff
    ring
  | q + 1 =>
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    have hrec := robinCoeff_recurrence n (q + 1) hn (by omega)
    unfold robinCoeff at hrec
    have hcast : ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hrec
    linarith

private lemma robinCoeff_nonneg : ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, 0 ≤ robinCoeff n q := by
  intro n
  have hk_pos : 0 < robinKappa := robinKappa_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn q
    match n with
    | 0 => omega
    | 1 =>
      simp only [robinCoeff, robinPoly, Polynomial.coeff_C_mul_X]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hk_pos)
      · exact le_refl 0
    | m + 2 =>
      rw [robinCoeff_succ_succ_eq]
      split_ifs
      · apply Finset.sum_nonneg
        intro r _
        apply mul_nonneg
        · positivity
        · unfold robinS
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_nonneg
          intro j _
          rw [Polynomial.coeff_mul]
          apply Finset.sum_nonneg
          intro a _
          exact mul_nonneg
            (ih (j.1 + 1) (by omega) (by omega) a.1)
            (ih (m + 2 - (j.1 + 1)) (by omega) (by omega) a.2)
      · exact le_refl 0

private lemma robinS_coeff_nonneg (n q : ℕ) : 0 ≤ (robinS n).coeff q := by
  unfold robinS
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro j _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg
    (robinCoeff_nonneg (j.1 + 1) (by omega) a.1)
    (robinCoeff_nonneg (n - (j.1 + 1)) (by omega) a.2)

private lemma robinCoeff_one_one : robinCoeff 1 1 = 1 / robinKappa := by
  simp [robinCoeff, robinPoly]

private lemma robinCoeff_leading_lower :
    ∀ n : ℕ, 1 ≤ n →
      robinKappa ^ (-(n : ℤ)) * (2 * robinKappa) ^ (-((n - 1 : ℕ) : ℤ)) ≤ robinCoeff n n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    match k with
    | 0 =>
      simp only [Nat.zero_add, Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
        Nat.cast_one, zpow_neg_one]
      rw [robinCoeff_one_one, one_div]
    | m + 1 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      have hrec := robinCoeff_recurrence (m + 2) (m + 2) (by omega) (by omega)
      rw [robinCoeff_eq_zero_of_gt (m + 2) (m + 2 + 1) (by omega), mul_zero, add_zero] at hrec
      have hS_ge : (1 / robinKappa) * robinCoeff (m + 1) (m + 1) ≤ (robinS (m + 2)).coeff (m + 2) := by
        unfold robinS
        rw [Polynomial.finsetSum_coeff]
        have hj0 : (⟨0, by omega⟩ : Fin (m + 2 - 1)) ∈ (Finset.univ : Finset (Fin (m + 2 - 1))) :=
          Finset.mem_univ _
        have hterm_le :
            (robinPoly 1 * robinPoly (m + 1)).coeff (m + 2) ≤
              ∑ j : Fin (m + 2 - 1), (robinPoly (j.1 + 1) * robinPoly (m + 2 - (j.1 + 1))).coeff (m + 2) := by
          have h := Finset.single_le_sum
            (f := fun j : Fin (m + 2 - 1) =>
              (robinPoly (j.1 + 1) * robinPoly (m + 2 - (j.1 + 1))).coeff (m + 2))
            (fun j _ => by
              rw [Polynomial.coeff_mul]
              apply Finset.sum_nonneg
              intro a _
              exact mul_nonneg (robinCoeff_nonneg _ (by omega) a.1)
                (robinCoeff_nonneg _ (by omega) a.2))
            hj0
          simpa using h
        have hmul_eq : (robinPoly 1 * robinPoly (m + 1)).coeff (m + 2) =
            (1 / robinKappa) * robinCoeff (m + 1) (m + 1) := by
          rw [robinPoly_one_eq, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rfl
        linarith
      have h2k_pos : 0 < 2 * robinKappa := by linarith [robinKappa_pos]
      have h2k_ne : (2 * robinKappa : ℝ) ≠ 0 := ne_of_gt h2k_pos
      have hk_ne : robinKappa ≠ 0 := robinKappa_ne_zero
      have hstep :
          robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 2 - 1 : ℕ) : ℤ)) =
          (2 * robinKappa)⁻¹ * ((1 / robinKappa) *
            (robinKappa ^ (-((m + 1 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 - 1 : ℕ) : ℤ)))) := by
        have h1 : (-(1 : ℤ)) + (-((m + 1 : ℕ) : ℤ)) = -((m + 2 : ℕ) : ℤ) := by omega
        have h2 : (-(1 : ℤ)) + (-((m + 1 - 1 : ℕ) : ℤ)) = -((m + 2 - 1 : ℕ) : ℤ) := by omega
        rw [one_div, ← zpow_neg_one robinKappa, ← zpow_neg_one (2 * robinKappa)]
        calc
          robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 2 - 1 : ℕ) : ℤ))
              = (robinKappa ^ (-(1 : ℤ)) * robinKappa ^ (-((m + 1 : ℕ) : ℤ))) *
                ((2 * robinKappa) ^ (-(1 : ℤ)) * (2 * robinKappa) ^ (-((m + 1 - 1 : ℕ) : ℤ))) := by
                rw [← zpow_add₀ hk_ne, ← zpow_add₀ h2k_ne, h1, h2]
          _ = (2 * robinKappa) ^ (-(1 : ℤ)) * (robinKappa ^ (-(1 : ℤ)) *
                (robinKappa ^ (-((m + 1 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 - 1 : ℕ) : ℤ)))) := by
                ring
      have hlead : robinCoeff (m + 2) (m + 2) = (2 * robinKappa)⁻¹ * (robinS (m + 2)).coeff (m + 2) := by
        field_simp [h2k_ne]
        linarith
      rw [hstep, hlead]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt h2k_pos))
      have hk_inv_nn : 0 ≤ 1 / robinKappa := div_nonneg zero_le_one (le_of_lt robinKappa_pos)
      exact le_trans (mul_le_mul_of_nonneg_left ih' hk_inv_nn) hS_ge

private lemma robinEnergy_factorial_lower (n : ℕ) (hn : 2 ≤ n) :
    (1 / (8 * Real.sqrt 2)) ^ n * (Nat.factorial n : ℝ) ≤ robinEnergy n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hk_pos : 0 < robinKappa := robinKappa_pos
  have h2k_pos : 0 < 2 * robinKappa := by linarith
  have h2k_ne : (2 * robinKappa : ℝ) ≠ 0 := ne_of_gt h2k_pos
  have hk_ne : robinKappa ≠ 0 := robinKappa_ne_zero
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have hB1_eq :
      robinCoeff (m + 2) 1 =
        ∑ r ∈ Finset.range (m + 2),
          ((Nat.factorial (1 + r) : ℝ) /
            ((Nat.factorial 1 : ℝ) * (2 * robinKappa) ^ (r + 1))) *
          (robinS (m + 2)).coeff (1 + r) := by
    have h := robinCoeff_succ_succ_eq m 1
    rw [ite_eq_left_iff.mpr (fun hc => (hc h1_mem).elim)] at h
    simpa using h
  have hterm :
      ((Nat.factorial (m + 2) : ℝ) / (2 * robinKappa) ^ (m + 2)) * (robinS (m + 2)).coeff (m + 2) ≤
      robinCoeff (m + 2) 1 := by
    rw [hB1_eq]
    have hmem : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun r : ℕ =>
        ((Nat.factorial (1 + r) : ℝ) /
          ((Nat.factorial 1 : ℝ) * (2 * robinKappa) ^ (r + 1))) *
        (robinS (m + 2)).coeff (1 + r))
      (fun r _ => mul_nonneg (by positivity) (robinS_coeff_nonneg (m + 2) (1 + r)))
      hmem
    have hidx1 : 1 + (m + 1) = m + 2 := by omega
    have hidx2 : m + 1 + 1 = m + 2 := by omega
    have hlhs :
        ((Nat.factorial (1 + (m + 1)) : ℝ) /
          ((Nat.factorial 1 : ℝ) * (2 * robinKappa) ^ (m + 1 + 1))) *
        (robinS (m + 2)).coeff (1 + (m + 1)) =
        ((Nat.factorial (m + 2) : ℝ) / (2 * robinKappa) ^ (m + 2)) *
        (robinS (m + 2)).coeff (m + 2) := by
      rw [hidx1, hidx2, Nat.factorial_one, Nat.cast_one, one_mul]
    rw [hlhs] at hle
    exact hle
  have hrec := robinCoeff_recurrence (m + 2) (m + 2) (by omega) (by omega)
  rw [robinCoeff_eq_zero_of_gt (m + 2) (m + 2 + 1) (by omega), mul_zero, add_zero] at hrec
  have hlead := robinCoeff_leading_lower (m + 2) (by omega)
  have hS_ge :
      (2 * robinKappa) *
        (robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 : ℕ) : ℤ))) ≤
      (robinS (m + 2)).coeff (m + 2) := by
    have h1 : (m + 2 - 1 : ℕ) = m + 1 := by omega
    rw [h1] at hlead
    rw [← hrec]
    exact mul_le_mul_of_nonneg_left hlead (le_of_lt h2k_pos)
  have hE_ge :
      (((Nat.factorial (m + 2) : ℝ) / (2 * robinKappa) ^ (m + 2)) *
        ((2 * robinKappa) *
          (robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 : ℕ) : ℤ))))) / 2 ≤
      robinEnergy (m + 2) := by
    unfold robinEnergy
    have hmul :
        ((Nat.factorial (m + 2) : ℝ) / (2 * robinKappa) ^ (m + 2)) *
          ((2 * robinKappa) *
            (robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 : ℕ) : ℤ)))) ≤
        robinCoeff (m + 2) 1 :=
      le_trans (mul_le_mul_of_nonneg_left hS_ge (by positivity)) hterm
    linarith
  have hden_eq :
      (((Nat.factorial (m + 2) : ℝ) / (2 * robinKappa) ^ (m + 2)) *
        ((2 * robinKappa) *
          (robinKappa ^ (-((m + 2 : ℕ) : ℤ)) * (2 * robinKappa) ^ (-((m + 1 : ℕ) : ℤ))))) / 2 =
      4 * ((1 / (8 * Real.sqrt 2)) ^ (m + 2) * (Nat.factorial (m + 2) : ℝ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2k_sq : (2 * robinKappa) ^ 2 = 8 := by
      have : (2 * robinKappa) ^ 2 = 4 * robinKappa ^ 2 := by ring
      rw [this, robinKappa_sq]; norm_num
    have hpow8 : ((2 * robinKappa) ^ (m + 1)) ^ 2 = (8 : ℝ) ^ (m + 1) := by
      calc
        ((2 * robinKappa) ^ (m + 1)) ^ 2 = (2 * robinKappa) ^ ((m + 1) * 2) := (pow_mul _ _ _).symm
        _ = (2 * robinKappa) ^ (2 * (m + 1)) := by rw [mul_comm (m + 1) 2]
        _ = ((2 * robinKappa) ^ 2) ^ (m + 1) := pow_mul _ _ _
        _ = (8 : ℝ) ^ (m + 1) := by rw [h2k_sq]
    have h8k : (8 * Real.sqrt 2) ^ (m + 2) = (8 : ℝ) ^ (m + 2) * robinKappa ^ (m + 2) := by
      rw [mul_pow]; rfl
    have h8split : (8 : ℝ) ^ (m + 2) = 8 * (8 : ℝ) ^ (m + 1) := by
      rw [pow_succ']
    have h2ksplit : (2 * robinKappa) ^ (m + 2) = (2 * robinKappa) * (2 * robinKappa) ^ (m + 1) := by
      rw [pow_succ']
    have h8_ne : (8 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [one_div, inv_pow, h8k, h8split, h2ksplit]
    field_simp [h2k_ne, hk_ne, h8_ne]
    nlinarith [hpow8]
  have hpos_lhs : 0 ≤ (1 / (8 * Real.sqrt 2)) ^ (m + 2) * (Nat.factorial (m + 2) : ℝ) := by
    positivity
  linarith

private lemma robinEnergy_two : robinEnergy 2 = 1 / 16 := by
  have hS2_2 : (robinS 2).coeff 2 = 1 / 2 := by
    unfold robinS
    rw [Polynomial.finsetSum_coeff]
    have hfin : (∑ j : Fin 1, (robinPoly (j.1 + 1) * robinPoly (2 - (j.1 + 1))).coeff 2) =
        (robinPoly 1 * robinPoly 1).coeff 2 := by simp
    rw [hfin, robinPoly_one_eq]
    have hmul : (Polynomial.C (1 / robinKappa) * Polynomial.X) *
        (Polynomial.C (1 / robinKappa) * Polynomial.X) =
        Polynomial.C ((1 / robinKappa) * (1 / robinKappa)) * Polynomial.X ^ 2 := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hsq : robinKappa ^ 2 = 2 := robinKappa_sq
    field_simp [robinKappa_ne_zero]
    linarith
  have hS2_1 : (robinS 2).coeff 1 = 0 := by
    unfold robinS
    rw [Polynomial.finsetSum_coeff]
    have hfin : (∑ j : Fin 1, (robinPoly (j.1 + 1) * robinPoly (2 - (j.1 + 1))).coeff 1) =
        (robinPoly 1 * robinPoly 1).coeff 1 := by simp
    rw [hfin, robinPoly_one_eq]
    have hmul : (Polynomial.C (1 / robinKappa) * Polynomial.X) *
        (Polynomial.C (1 / robinKappa) * Polynomial.X) =
        Polynomial.C ((1 / robinKappa) * (1 / robinKappa)) * Polynomial.X ^ 2 := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    simp
  have h22 := robinCoeff_recurrence 2 2 (by omega) (by omega)
  rw [robinCoeff_eq_zero_of_gt 2 3 (by omega), hS2_2] at h22
  have h21 := robinCoeff_recurrence 2 1 (by omega) (by omega)
  rw [hS2_1] at h21
  have hsq : robinKappa ^ 2 = 2 := robinKappa_sq
  have hk_ne : robinKappa ≠ 0 := robinKappa_ne_zero
  have hb22 : robinCoeff 2 2 = 1 / (4 * robinKappa) := by
    field_simp [hk_ne]; linarith
  have hb21 : robinCoeff 2 1 = 1 / 8 := by
    rw [hb22] at h21
    norm_num at h21
    have h21' : 2 * robinKappa * robinCoeff 2 1 = 1 / (2 * robinKappa) := by
      field_simp [hk_ne] at h21 ⊢; linarith
    have hmul : 4 * robinKappa ^ 2 * robinCoeff 2 1 = 1 := by
      have := congrArg (fun z => z * (2 * robinKappa)) h21'
      field_simp [hk_ne] at this ⊢
      linarith
    rw [hsq] at hmul
    linarith
  unfold robinEnergy
  rw [hb21]
  norm_num

private lemma robinPoly_two_eq :
    robinPoly 2 = Polynomial.C (1 / 8) * Polynomial.X +
      Polynomial.C (1 / (4 * robinKappa)) * Polynomial.X ^ 2 := by
  have hb21 : robinCoeff 2 1 = 1 / 8 := by
    have h := robinEnergy_two
    unfold robinEnergy at h
    linarith
  have hS2_2 : (robinS 2).coeff 2 = 1 / 2 := by
    unfold robinS
    rw [Polynomial.finsetSum_coeff]
    have hfin : (∑ j : Fin 1, (robinPoly (j.1 + 1) * robinPoly (2 - (j.1 + 1))).coeff 2) =
        (robinPoly 1 * robinPoly 1).coeff 2 := by simp
    rw [hfin, robinPoly_one_eq]
    have hmul : (Polynomial.C (1 / robinKappa) * Polynomial.X) *
        (Polynomial.C (1 / robinKappa) * Polynomial.X) =
        Polynomial.C ((1 / robinKappa) * (1 / robinKappa)) * Polynomial.X ^ 2 := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hsq : robinKappa ^ 2 = 2 := robinKappa_sq
    field_simp [robinKappa_ne_zero]; linarith
  have hb22 : robinCoeff 2 2 = 1 / (4 * robinKappa) := by
    have h22 := robinCoeff_recurrence 2 2 (by omega) (by omega)
    rw [robinCoeff_eq_zero_of_gt 2 3 (by omega), hS2_2] at h22
    field_simp [robinKappa_ne_zero]; linarith
  apply Polynomial.ext
  intro q
  match q with
  | 0 =>
    have h0 := robinCoeff_zero 2
    unfold robinCoeff at h0
    rw [h0, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp
  | 1 =>
    unfold robinCoeff at hb21
    rw [hb21, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp
  | 2 =>
    unfold robinCoeff at hb22
    rw [hb22, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp
  | q + 3 =>
    have hgt := robinCoeff_eq_zero_of_gt 2 (q + 3) (by omega)
    unfold robinCoeff at hgt
    rw [hgt, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp

private lemma robinEnergy_three : robinEnergy 3 = 5 / (64 * Real.sqrt 2) := by
  have hS3 : robinS 3 =
      Polynomial.C (1 / (4 * robinKappa)) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 4) * Polynomial.X ^ 3 := by
    unfold robinS
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceSub, Nat.reduceAdd]
    rw [robinPoly_two_eq, robinPoly_one_eq]
    have hsq : robinKappa ^ 2 = 2 := robinKappa_sq
    have hk_ne : robinKappa ≠ 0 := robinKappa_ne_zero
    have h1 : (1 / robinKappa) * (1 / 8) + (1 / 8) * (1 / robinKappa) = 1 / (4 * robinKappa) := by
      field_simp [hk_ne]; ring
    have h2 : (1 / robinKappa) * (1 / (4 * robinKappa)) +
        (1 / (4 * robinKappa)) * (1 / robinKappa) = 1 / 4 := by
      field_simp [hk_ne]; nlinarith
    have hexp :
        Polynomial.C (1 / robinKappa) * Polynomial.X *
          (Polynomial.C (1 / 8) * Polynomial.X +
            Polynomial.C (1 / (4 * robinKappa)) * Polynomial.X ^ 2) +
        (Polynomial.C (1 / 8) * Polynomial.X +
            Polynomial.C (1 / (4 * robinKappa)) * Polynomial.X ^ 2) *
          (Polynomial.C (1 / robinKappa) * Polynomial.X) =
        Polynomial.C ((1 / robinKappa) * (1 / 8) + (1 / 8) * (1 / robinKappa)) * Polynomial.X ^ 2 +
        Polynomial.C ((1 / robinKappa) * (1 / (4 * robinKappa)) +
            (1 / (4 * robinKappa)) * (1 / robinKappa)) * Polynomial.X ^ 3 := by
      simp only [map_add, map_mul]; ring
    rw [hexp, h1, h2]
  have hS3_3 : (robinS 3).coeff 3 = 1 / 4 := by
    rw [hS3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    simp
  have hS3_2 : (robinS 3).coeff 2 = 1 / (4 * robinKappa) := by
    rw [hS3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    simp
  have hS3_1 : (robinS 3).coeff 1 = 0 := by
    rw [hS3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    simp
  have h33 := robinCoeff_recurrence 3 3 (by omega) (by omega)
  rw [robinCoeff_eq_zero_of_gt 3 4 (by omega), hS3_3] at h33
  have h32 := robinCoeff_recurrence 3 2 (by omega) (by omega)
  rw [hS3_2] at h32
  have h31 := robinCoeff_recurrence 3 1 (by omega) (by omega)
  rw [hS3_1] at h31
  have hsq : robinKappa ^ 2 = 2 := robinKappa_sq
  have hk_ne : robinKappa ≠ 0 := robinKappa_ne_zero
  have hb33 : robinCoeff 3 3 = 1 / (8 * robinKappa) := by
    field_simp [hk_ne]; linarith
  have hb32 : robinCoeff 3 2 = 5 / 32 := by
    rw [hb33] at h32
    norm_num at h32
    have hmul : 2 * robinKappa * robinCoeff 3 2 = 5 / (8 * robinKappa) := by
      field_simp [hk_ne] at h32 ⊢; linarith
    have hmul2 : 16 * robinKappa ^ 2 * robinCoeff 3 2 = 5 := by
      have := congrArg (fun z => z * (8 * robinKappa)) hmul
      field_simp [hk_ne] at this ⊢; linarith
    rw [hsq] at hmul2
    linarith
  have hb31 : robinCoeff 3 1 = 5 / (32 * robinKappa) := by
    rw [hb32] at h31
    norm_num at h31
    field_simp [hk_ne]
    linarith
  unfold robinEnergy
  rw [hb31]
  change 5 / (32 * Real.sqrt 2) / 2 = 5 / (64 * Real.sqrt 2)
  ring

private lemma robin_ground_state_continuum :
    let g : ℝ → ℝ := fun x => Real.sqrt (2 * robinKappa) * Real.exp (-robinKappa * x)
    (∀ x : ℝ, HasDerivAt g (-robinKappa * g x) x) ∧
    (∀ x : ℝ, -(1 / 2 : ℝ) * (robinKappa ^ 2 * g x) + g x = 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), g x ^ 2) = 1 ∧
    (∫ x in Set.Ioi (0 : ℝ), x * g x ^ 2) = 1 / (2 * robinKappa) := by
  intro g
  have hk_pos : 0 < robinKappa := robinKappa_pos
  have h2k_pos : 0 < 2 * robinKappa := by linarith
  have h2k_ne : (2 * robinKappa : ℝ) ≠ 0 := ne_of_gt h2k_pos
  have hg_sq : ∀ x : ℝ, g x ^ 2 = (2 * robinKappa) * Real.exp (-(2 * robinKappa) * x) := by
    intro x
    simp only [g, mul_pow, Real.sq_sqrt (le_of_lt h2k_pos), ← Real.exp_nat_mul]
    congr 2
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : HasDerivAt (fun t : ℝ => -robinKappa * t) (-robinKappa) x := by
      simpa using (hasDerivAt_id x).const_mul (-robinKappa)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-robinKappa * t))
        (Real.exp (-robinKappa * x) * (-robinKappa)) x :=
      h1.exp
    have h3 := h2.const_mul (Real.sqrt (2 * robinKappa))
    convert h3 using 1
    simp only [g]
    ring
  · intro x
    rw [robinKappa_sq]
    ring
  · have hrew : (fun x => g x ^ 2) = fun x => (2 * robinKappa) * Real.exp (-(2 * robinKappa) * x) :=
      funext hg_sq
    rw [hrew]
    let F : ℝ → ℝ := fun x => -Real.exp (-(2 * robinKappa) * x)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt F ((2 * robinKappa) * Real.exp (-(2 * robinKappa) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(2 * robinKappa) * t) (-(2 * robinKappa)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(2 * robinKappa))
      have h2 := h1.exp.neg
      convert h2 using 1
      ring
    have htend : Tendsto F atTop (nhds 0) := by
      have hlin : Tendsto (fun x : ℝ => -(2 * robinKappa) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hexp : Tendsto (fun x : ℝ => Real.exp (-(2 * robinKappa) * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa [F] using hexp.neg
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (2 * robinKappa) * Real.exp (-(2 * robinKappa) * x) := by
      intro x _
      positivity
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa [F] using hint
  · have hrew : (fun x => x * g x ^ 2) =
        fun x => x * ((2 * robinKappa) * Real.exp (-(2 * robinKappa) * x)) :=
      funext (fun x => by rw [hg_sq])
    rw [hrew]
    let G : ℝ → ℝ := fun x => -(x + 1 / (2 * robinKappa)) * Real.exp (-(2 * robinKappa) * x)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt G (x * ((2 * robinKappa) * Real.exp (-(2 * robinKappa) * x))) x := by
      intro x _
      have hA : HasDerivAt (fun t : ℝ => -(t + 1 / (2 * robinKappa))) (-1) x := by
        have h0 : HasDerivAt (fun t : ℝ => t + 1 / (2 * robinKappa)) 1 x :=
          (hasDerivAt_id x).add_const (1 / (2 * robinKappa))
        exact h0.neg
      have hB : HasDerivAt (fun t : ℝ => Real.exp (-(2 * robinKappa) * t))
          (Real.exp (-(2 * robinKappa) * x) * (-(2 * robinKappa))) x := by
        have h1 : HasDerivAt (fun t : ℝ => -(2 * robinKappa) * t) (-(2 * robinKappa)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(2 * robinKappa))
        exact h1.exp
      have hmul := hA.mul hB
      convert hmul using 1
      field_simp [h2k_ne]
      ring
    have htend : Tendsto G atTop (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hscale : Tendsto (fun x : ℝ => (2 * robinKappa) * x) atTop atTop :=
        Tendsto.const_mul_atTop h2k_pos tendsto_id
      have hxexp : Tendsto (fun x : ℝ => ((2 * robinKappa) * x) * Real.exp (-((2 * robinKappa) * x)))
          atTop (nhds 0) := by
        refine (h1.comp hscale).congr (fun x => ?_)
        simp only [Function.comp_apply, pow_one]
      have hterm1 : Tendsto (fun x : ℝ => x * Real.exp (-(2 * robinKappa) * x)) atTop (nhds 0) := by
        have h := hxexp.const_mul (1 / (2 * robinKappa))
        simp only [mul_zero] at h
        refine h.congr (fun x => ?_)
        have hneg : -((2 * robinKappa) * x) = -(2 * robinKappa) * x := by ring
        rw [hneg]
        field_simp [h2k_ne]
      have hlin : Tendsto (fun x : ℝ => -(2 * robinKappa) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hterm2 : Tendsto (fun x : ℝ => (1 / (2 * robinKappa)) * Real.exp (-(2 * robinKappa) * x))
          atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (1 / (2 * robinKappa))
      have hsum : Tendsto (fun x : ℝ =>
          -(x * Real.exp (-(2 * robinKappa) * x) +
            (1 / (2 * robinKappa)) * Real.exp (-(2 * robinKappa) * x))) atTop (nhds 0) := by
        simpa using (hterm1.add hterm2).neg
      refine hsum.congr (fun x => ?_)
      simp only [G]
      ring
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ),
        0 ≤ x * ((2 * robinKappa) * Real.exp (-(2 * robinKappa) * x)) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt hx
      positivity
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa [G] using hint

end Helpers

/-- Theorem 3.2 (Matching Factorial Lower Bound on the Gapped Half-Line Robin Hamiltonian):
For the half-line Robin Hamiltonian `H_raw = -1/2 d²/dx²` with `ψ'(0) = -√2 ψ(0)` (`κ = √2`):
(1) Exact polynomial Riccati differential equation `b_n' - 2κ b_n = -S_n + 2 |e_n|` (`b_n(0) = 0`)
    for every `n ≥ 2`;
(2) Nonnegativity `B_{n, q} ≥ 0`, leading bound `B_{n, n} ≥ κ^{-n} (2κ)^{-(n-1)}`, and
    factorial lower bound `|e_n| ≥ (8 √2)^{-n} n!` for every `n ≥ 2`;
(3) Exact low-order checks `|e_2| = 1/16` and `|e_3| = 5 / (64 √2)`;
(4) Continuum ground-state verification: `g(x) = √(2κ) e^{-κ x}` satisfies
    `-1/2 g''(x) + g(x) = 0`, `g'(0) = -κ g(0)`, `∫_0^∞ g(x)² dx = 1`, and
    `∫_0^∞ x g(x)² dx = 1 / (2κ)`. -/
theorem thm_3_2_half_line_robin_factorial_lower_bound :
    (∀ n : ℕ, 2 ≤ n →
      (robinPoly n).eval 0 = 0 ∧
      Polynomial.derivative (robinPoly n) - Polynomial.C (2 * robinKappa) * robinPoly n =
        -(∑ j : Fin (n - 1), robinPoly (j.1 + 1) * robinPoly (n - (j.1 + 1))) +
        Polynomial.C (2 * robinEnergy n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, 0 ≤ robinCoeff n q) ∧
    (∀ n : ℕ, 1 ≤ n →
      robinKappa ^ (-(n : ℤ)) * (2 * robinKappa) ^ (-((n - 1 : ℕ) : ℤ)) ≤ robinCoeff n n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (1 / (8 * Real.sqrt 2)) ^ n * (Nat.factorial n : ℝ) ≤ robinEnergy n) ∧
    robinEnergy 2 = 1 / 16 ∧
    robinEnergy 3 = 5 / (64 * Real.sqrt 2) ∧
    (let g : ℝ → ℝ := fun x => Real.sqrt (2 * robinKappa) * Real.exp (-robinKappa * x)
     (∀ x : ℝ, HasDerivAt g (-robinKappa * g x) x) ∧
     (∀ x : ℝ, -(1 / 2 : ℝ) * (robinKappa ^ 2 * g x) + g x = 0) ∧
     (∫ x in Set.Ioi (0 : ℝ), g x ^ 2) = 1 ∧
     (∫ x in Set.Ioi (0 : ℝ), x * g x ^ 2) = 1 / (2 * robinKappa)) :=
  ⟨fun n hn => ⟨robinPoly_eval_zero n, robinPoly_riccati_ode n hn⟩,
   robinCoeff_nonneg,
   robinCoeff_leading_lower,
   robinEnergy_factorial_lower,
   robinEnergy_two,
   robinEnergy_three,
   robin_ground_state_continuum⟩

end KuzykLimits
