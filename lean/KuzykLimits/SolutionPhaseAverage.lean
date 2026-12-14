/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import KuzykLimits.Core

/-!
# 3D Solution-Phase Isotropic Observables (Corollary 7.2)

Proves `KuzykLimits.cor_7_2_solution_phase_isotropic_bounds`:
1. Orientational average `γ̄ = isoGamma γ` satisfies `-Γ₋* ≤ γ̄ ≤ Γ₊*`, proved via an exact
   7-point positive-weight spherical 4-design on `S²` (3 coordinate axes with weight `2/15`
   each and 4 cube diagonals with weight `3/20` each);
2. EFISH vector hyperpolarizability `‖β^{vec}‖₂ ≤ (5/2) B*`, proved via orthonormal frame
   invariance of the partial trace `∑_j β(w, e_j, e_j)` and an exact 5-point rational
   Pythagorean-triple (`3/5, 4/5`) latitude-circle cubature with total `ℓ¹` weight
   `5/8 + 125/72 = 85/36 ≤ 5/2`.
-/

@[expose] public section

namespace KuzykLimits

open scoped BigOperators

section Helpers

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma r3_norm_sq (v : R3) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma r3_norm_eq_one_iff (v : R3) :
    ‖v‖ = 1 ↔ v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 = 1 := by
  constructor
  · intro h
    have hsq := r3_norm_sq v
    rw [h, one_pow] at hsq
    exact hsq.symm
  · intro h
    have hsq := r3_norm_sq v
    rw [h] at hsq
    nlinarith [norm_nonneg v]

private lemma r3_expand (v : R3) :
    v = ∑ i : Fin 3, (v.ofLp i) • stdBasisVec i := by
  ext k
  simp [stdBasisVec, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]

private lemma r3_gamma_expand
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => R3) ℝ) (u : R3) :
    γ ![u, u, u, u] =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l) *
          γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l] := by
  have hvec : (![u, u, u, u] : Fin 4 → R3) =
      fun _ : Fin 4 => ∑ a : Fin 3, (u.ofLp a) • stdBasisVec a := by
    funext p
    fin_cases p <;> exact r3_expand u
  rw [hvec, γ.map_sum_finset, Fintype.piFinset_univ]
  have h1 :
      (∑ f : Fin 4 → Fin 3, γ (fun p => (u.ofLp (f p)) • stdBasisVec (f p))) =
      ∑ f : Fin 4 → Fin 3,
        (u.ofLp (f 0) * u.ofLp (f 1) * u.ofLp (f 2) * u.ofLp (f 3)) *
          γ ![stdBasisVec (f 0), stdBasisVec (f 1), stdBasisVec (f 2), stdBasisVec (f 3)] := by
    apply Finset.sum_congr rfl
    intro f _
    rw [γ.map_smul_univ]
    have hf : (fun p : Fin 4 => stdBasisVec (f p)) =
        ![stdBasisVec (f 0), stdBasisVec (f 1), stdBasisVec (f 2), stdBasisVec (f 3)] := by
      funext p; fin_cases p <;> rfl
    rw [hf, Fin.prod_univ_four]
    simp [smul_eq_mul, mul_assoc]
  rw [h1]
  let e : (Fin 4 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun f => by funext p; fin_cases p <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  calc
    (∑ f : Fin 4 → Fin 3,
      (u.ofLp (f 0) * u.ofLp (f 1) * u.ofLp (f 2) * u.ofLp (f 3)) *
        γ ![stdBasisVec (f 0), stdBasisVec (f 1), stdBasisVec (f 2), stdBasisVec (f 3)])
        = ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
            (u.ofLp t.1 * u.ofLp t.2.1 * u.ofLp t.2.2.1 * u.ofLp t.2.2.2) *
              γ ![stdBasisVec t.1, stdBasisVec t.2.1, stdBasisVec t.2.2.1, stdBasisVec t.2.2.2] :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l) *
            γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l] := by
          simp only [Fintype.sum_prod_type]

private lemma gamma_symm_perm
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => R3) ℝ) (hγ : IsSymmetricMultilinear γ)
    (a b c d : R3) :
    γ ![a, b, c, d] = γ ![b, a, c, d] ∧
    γ ![a, b, c, d] = γ ![a, c, b, d] ∧
    γ ![a, b, c, d] = γ ![a, b, d, c] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hγ (Equiv.swap (0 : Fin 4) 1) ![a, b, c, d]
    have hc : (![a, b, c, d] : Fin 4 → R3) ∘ Equiv.swap (0 : Fin 4) 1 = ![b, a, c, d] := by
      funext p; fin_cases p <;> rfl
    rw [hc] at h; exact h.symm
  · have h := hγ (Equiv.swap (1 : Fin 4) 2) ![a, b, c, d]
    have hc : (![a, b, c, d] : Fin 4 → R3) ∘ Equiv.swap (1 : Fin 4) 2 = ![a, c, b, d] := by
      funext p; fin_cases p <;> rfl
    rw [hc] at h; exact h.symm
  · have h := hγ (Equiv.swap (2 : Fin 4) 3) ![a, b, c, d]
    have hc : (![a, b, c, d] : Fin 4 → R3) ∘ Equiv.swap (2 : Fin 4) 3 = ![a, b, d, c] := by
      funext p; fin_cases p <;> rfl
    rw [hc] at h; exact h.symm

private lemma gamma_symm_pairs
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => R3) ℝ) (hγ : IsSymmetricMultilinear γ)
    (a b : R3) :
    γ ![a, b, a, b] = γ ![a, a, b, b] ∧
    γ ![a, b, b, a] = γ ![a, a, b, b] ∧
    γ ![b, a, a, b] = γ ![a, a, b, b] ∧
    γ ![b, a, b, a] = γ ![a, a, b, b] ∧
    γ ![b, b, a, a] = γ ![a, a, b, b] := by
  have h1 := (gamma_symm_perm γ hγ a b a b).2.1
  have h2 := (gamma_symm_perm γ hγ a b b a).2.2
  have h3 := (gamma_symm_perm γ hγ b a a b).1
  have h4 := (gamma_symm_perm γ hγ b a b a).1
  have h5a := (gamma_symm_perm γ hγ b b a a).2.1
  have h5b := (gamma_symm_perm γ hγ b a b a).2.2
  have h5c := (gamma_symm_perm γ hγ b a a b).1
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · exact h2.trans h1
  · exact h3.trans h1
  · exact h4.trans (h2.trans h1)
  · exact h5a.trans (h5b.trans (h5c.trans h1))

/-- Exact 7-point spherical 4-design identity expressing `isoGamma γ` as a convex combination
of `γ(u, u, u, u)` at 3 axis vectors and 4 cube diagonals on `S²`. -/
private lemma isoGamma_eq_seven_point_design
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => R3) ℝ) (hγ : IsSymmetricMultilinear γ) :
    let s : ℝ := 1 / Real.sqrt 3
    let u0 : R3 := WithLp.toLp 2 ![1, 0, 0]
    let u1 : R3 := WithLp.toLp 2 ![0, 1, 0]
    let u2 : R3 := WithLp.toLp 2 ![0, 0, 1]
    let d0 : R3 := WithLp.toLp 2 ![s, s, s]
    let d1 : R3 := WithLp.toLp 2 ![s, s, -s]
    let d2 : R3 := WithLp.toLp 2 ![s, -s, s]
    let d3 : R3 := WithLp.toLp 2 ![s, -s, -s]
    isoGamma γ =
      (2 / 15 : ℝ) * (γ ![u0, u0, u0, u0] + γ ![u1, u1, u1, u1] + γ ![u2, u2, u2, u2]) +
      (3 / 20 : ℝ) * (γ ![d0, d0, d0, d0] + γ ![d1, d1, d1, d1] +
                      γ ![d2, d2, d2, d2] + γ ![d3, d3, d3, d3]) := by
  intro s u0 u1 u2 d0 d1 d2 d3
  have hs2 : s ^ 2 = 1 / 3 := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs4 : s * s * s * s = 1 / 9 := by
    have : s * s * s * s = (s ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  have hdeg4 : ∀ i j k l : Fin 3,
      (2 / 15 : ℝ) *
          (u0.ofLp i * u0.ofLp j * u0.ofLp k * u0.ofLp l +
           u1.ofLp i * u1.ofLp j * u1.ofLp k * u1.ofLp l +
           u2.ofLp i * u2.ofLp j * u2.ofLp k * u2.ofLp l) +
      (3 / 20 : ℝ) *
          (d0.ofLp i * d0.ofLp j * d0.ofLp k * d0.ofLp l +
           d1.ofLp i * d1.ofLp j * d1.ofLp k * d1.ofLp l +
           d2.ofLp i * d2.ofLp j * d2.ofLp k * d2.ofLp l +
           d3.ofLp i * d3.ofLp j * d3.ofLp k * d3.ofLp l) =
      if i = j ∧ j = k ∧ k = l then (1 / 5 : ℝ)
      else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 15 : ℝ)
      else 0 := by
    let a0 : Fin 3 → ℤ := ![1, 0, 0]
    let a1 : Fin 3 → ℤ := ![0, 1, 0]
    let a2 : Fin 3 → ℤ := ![0, 0, 1]
    let q0 : Fin 3 → ℤ := ![1, 1, 1]
    let q1 : Fin 3 → ℤ := ![1, 1, -1]
    let q2 : Fin 3 → ℤ := ![1, -1, 1]
    let q3 : Fin 3 → ℤ := ![1, -1, -1]
    have hz_id : ∀ i j k l : Fin 3,
        (8 : ℤ) * (a0 i * a0 j * a0 k * a0 l + a1 i * a1 j * a1 k * a1 l +
          a2 i * a2 j * a2 k * a2 l) +
        (q0 i * q0 j * q0 k * q0 l + q1 i * q1 j * q1 k * q1 l +
          q2 i * q2 j * q2 k * q2 l + q3 i * q3 j * q3 k * q3 l) =
        if i = j ∧ j = k ∧ k = l then (12 : ℤ)
        else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (4 : ℤ)
        else 0 := by decide
    have hu0_eq : ∀ p : Fin 3, u0.ofLp p = (a0 p : ℝ) := fun p => by fin_cases p <;> simp [u0, a0]
    have hu1_eq : ∀ p : Fin 3, u1.ofLp p = (a1 p : ℝ) := fun p => by fin_cases p <;> simp [u1, a1]
    have hu2_eq : ∀ p : Fin 3, u2.ofLp p = (a2 p : ℝ) := fun p => by fin_cases p <;> simp [u2, a2]
    have hd0_eq : ∀ p : Fin 3, d0.ofLp p = s * (q0 p : ℝ) := fun p => by fin_cases p <;> simp [d0, q0]
    have hd1_eq : ∀ p : Fin 3, d1.ofLp p = s * (q1 p : ℝ) := fun p => by fin_cases p <;> simp [d1, q1]
    have hd2_eq : ∀ p : Fin 3, d2.ofLp p = s * (q2 p : ℝ) := fun p => by fin_cases p <;> simp [d2, q2]
    have hd3_eq : ∀ p : Fin 3, d3.ofLp p = s * (q3 p : ℝ) := fun p => by fin_cases p <;> simp [d3, q3]
    intro i j k l
    rw [hu0_eq, hu0_eq, hu0_eq, hu0_eq, hu1_eq, hu1_eq, hu1_eq, hu1_eq,
      hu2_eq, hu2_eq, hu2_eq, hu2_eq,
      hd0_eq, hd0_eq, hd0_eq, hd0_eq, hd1_eq, hd1_eq, hd1_eq, hd1_eq,
      hd2_eq, hd2_eq, hd2_eq, hd2_eq, hd3_eq, hd3_eq, hd3_eq, hd3_eq]
    have hfac :
        (3 / 20 : ℝ) *
          (s * (q0 i : ℝ) * (s * (q0 j : ℝ)) * (s * (q0 k : ℝ)) * (s * (q0 l : ℝ)) +
           s * (q1 i : ℝ) * (s * (q1 j : ℝ)) * (s * (q1 k : ℝ)) * (s * (q1 l : ℝ)) +
           s * (q2 i : ℝ) * (s * (q2 j : ℝ)) * (s * (q2 k : ℝ)) * (s * (q2 l : ℝ)) +
           s * (q3 i : ℝ) * (s * (q3 j : ℝ)) * (s * (q3 k : ℝ)) * (s * (q3 l : ℝ))) =
        (1 / 60 : ℝ) *
          ((q0 i : ℝ) * (q0 j : ℝ) * (q0 k : ℝ) * (q0 l : ℝ) +
           (q1 i : ℝ) * (q1 j : ℝ) * (q1 k : ℝ) * (q1 l : ℝ) +
           (q2 i : ℝ) * (q2 j : ℝ) * (q2 k : ℝ) * (q2 l : ℝ) +
           (q3 i : ℝ) * (q3 j : ℝ) * (q3 k : ℝ) * (q3 l : ℝ)) := by
      have hfactor :
          s * (q0 i : ℝ) * (s * (q0 j : ℝ)) * (s * (q0 k : ℝ)) * (s * (q0 l : ℝ)) +
          s * (q1 i : ℝ) * (s * (q1 j : ℝ)) * (s * (q1 k : ℝ)) * (s * (q1 l : ℝ)) +
          s * (q2 i : ℝ) * (s * (q2 j : ℝ)) * (s * (q2 k : ℝ)) * (s * (q2 l : ℝ)) +
          s * (q3 i : ℝ) * (s * (q3 j : ℝ)) * (s * (q3 k : ℝ)) * (s * (q3 l : ℝ)) =
          (s * s * s * s) *
            ((q0 i : ℝ) * (q0 j : ℝ) * (q0 k : ℝ) * (q0 l : ℝ) +
             (q1 i : ℝ) * (q1 j : ℝ) * (q1 k : ℝ) * (q1 l : ℝ) +
             (q2 i : ℝ) * (q2 j : ℝ) * (q2 k : ℝ) * (q2 l : ℝ) +
             (q3 i : ℝ) * (q3 j : ℝ) * (q3 k : ℝ) * (q3 l : ℝ)) := by ring
      rw [hfactor, hs4]
      ring
    rw [hfac]
    have hcast := congrArg (fun z : ℤ => ((z : ℝ) / 60)) (hz_id i j k l)
    have hdiv :
        (2 / 15 : ℝ) *
            ((a0 i : ℝ) * (a0 j : ℝ) * (a0 k : ℝ) * (a0 l : ℝ) +
             (a1 i : ℝ) * (a1 j : ℝ) * (a1 k : ℝ) * (a1 l : ℝ) +
             (a2 i : ℝ) * (a2 j : ℝ) * (a2 k : ℝ) * (a2 l : ℝ)) +
        (1 / 60 : ℝ) *
            ((q0 i : ℝ) * (q0 j : ℝ) * (q0 k : ℝ) * (q0 l : ℝ) +
             (q1 i : ℝ) * (q1 j : ℝ) * (q1 k : ℝ) * (q1 l : ℝ) +
             (q2 i : ℝ) * (q2 j : ℝ) * (q2 k : ℝ) * (q2 l : ℝ) +
             (q3 i : ℝ) * (q3 j : ℝ) * (q3 k : ℝ) * (q3 l : ℝ)) =
        (((8 : ℤ) * (a0 i * a0 j * a0 k * a0 l + a1 i * a1 j * a1 k * a1 l +
            a2 i * a2 j * a2 k * a2 l) +
          (q0 i * q0 j * q0 k * q0 l + q1 i * q1 j * q1 k * q1 l +
            q2 i * q2 j * q2 k * q2 l + q3 i * q3 j * q3 k * q3 l) : ℤ) : ℝ) / 60 := by
      push_cast; ring
    rw [hdiv, hcast]
    split_ifs <;> norm_num
  rw [r3_gamma_expand γ u0, r3_gamma_expand γ u1, r3_gamma_expand γ u2,
    r3_gamma_expand γ d0, r3_gamma_expand γ d1, r3_gamma_expand γ d2, r3_gamma_expand γ d3]
  have hrhs :
      (2 / 15 : ℝ) *
        ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (u0.ofLp i * u0.ofLp j * u0.ofLp k * u0.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l]) +
         (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (u1.ofLp i * u1.ofLp j * u1.ofLp k * u1.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l]) +
         (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (u2.ofLp i * u2.ofLp j * u2.ofLp k * u2.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l])) +
      (3 / 20 : ℝ) *
        ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (d0.ofLp i * d0.ofLp j * d0.ofLp k * d0.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l]) +
         (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (d1.ofLp i * d1.ofLp j * d1.ofLp k * d1.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l]) +
         (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (d2.ofLp i * d2.ofLp j * d2.ofLp k * d2.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l]) +
         (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (d3.ofLp i * d3.ofLp j * d3.ofLp k * d3.ofLp l) *
              γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l])) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (if i = j ∧ j = k ∧ k = l then (1 / 5 : ℝ)
         else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 15 : ℝ)
         else 0) * γ ![stdBasisVec i, stdBasisVec j, stdBasisVec k, stdBasisVec l] := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [← hdeg4 i j k l]
    ring
  rw [hrhs]
  unfold isoGamma
  simp only [Fin.sum_univ_three]
  norm_num
  have h01 := gamma_symm_pairs γ hγ (stdBasisVec 0) (stdBasisVec 1)
  have h02 := gamma_symm_pairs γ hγ (stdBasisVec 0) (stdBasisVec 2)
  have h12 := gamma_symm_pairs γ hγ (stdBasisVec 1) (stdBasisVec 2)
  linarith [h01.1, h01.2.1, h01.2.2.1, h01.2.2.2.1, h01.2.2.2.2,
    h02.1, h02.2.1, h02.2.2.1, h02.2.2.2.1, h02.2.2.2.2,
    h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2]

private lemma isoGamma_bounds
    (γ : MultilinearMap ℝ (fun _ : Fin 4 => R3) ℝ)
    (Gminus Gplus : ℝ) (hγ : IsSymmetricMultilinear γ)
    (hγ_diag : ∀ u : R3, ‖u‖ = 1 → -Gminus ≤ γ ![u, u, u, u] ∧ γ ![u, u, u, u] ≤ Gplus) :
    -Gminus ≤ isoGamma γ ∧ isoGamma γ ≤ Gplus := by
  let s : ℝ := 1 / Real.sqrt 3
  let u0 : R3 := WithLp.toLp 2 ![1, 0, 0]
  let u1 : R3 := WithLp.toLp 2 ![0, 1, 0]
  let u2 : R3 := WithLp.toLp 2 ![0, 0, 1]
  let d0 : R3 := WithLp.toLp 2 ![s, s, s]
  let d1 : R3 := WithLp.toLp 2 ![s, s, -s]
  let d2 : R3 := WithLp.toLp 2 ![s, -s, s]
  let d3 : R3 := WithLp.toLp 2 ![s, -s, -s]
  have hs2 : s ^ 2 = 1 / 3 := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hu0 : ‖u0‖ = 1 := (r3_norm_eq_one_iff u0).mpr (by simp [u0])
  have hu1 : ‖u1‖ = 1 := (r3_norm_eq_one_iff u1).mpr (by simp [u1])
  have hu2 : ‖u2‖ = 1 := (r3_norm_eq_one_iff u2).mpr (by simp [u2])
  have hd0 : ‖d0‖ = 1 := (r3_norm_eq_one_iff d0).mpr (by simp [d0]; linarith [hs2])
  have hd1 : ‖d1‖ = 1 := (r3_norm_eq_one_iff d1).mpr (by simp [d1]; linarith [hs2])
  have hd2 : ‖d2‖ = 1 := (r3_norm_eq_one_iff d2).mpr (by simp [d2]; linarith [hs2])
  have hd3 : ‖d3‖ = 1 := (r3_norm_eq_one_iff d3).mpr (by simp [d3]; linarith [hs2])
  have hdesign := isoGamma_eq_seven_point_design γ hγ
  have b0 := hγ_diag u0 hu0
  have b1 := hγ_diag u1 hu1
  have b2 := hγ_diag u2 hu2
  have b3 := hγ_diag d0 hd0
  have b4 := hγ_diag d1 hd1
  have b5 := hγ_diag d2 hd2
  have b6 := hγ_diag d3 hd3
  constructor <;> linarith

/-- Complete any unit vector `w ∈ ℝ³` to an orthonormal frame `(e₁, e₂, w)` satisfying
`‖e₁‖ = ‖e₂‖ = 1`, `⟪e₁, w⟫ = ⟪e₂, w⟫ = 0`, and completeness
`e₁_i e₁_j + e₂_i e₂_j + w_i w_j = δ_{ij}`. -/
private lemma exists_orthonormal_completion (w : R3) (hw : ‖w‖ = 1) :
    ∃ e₁ e₂ : R3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ w = 0 ∧ inner ℝ e₂ w = 0 ∧
      ∀ i j : Fin 3,
        e₁.ofLp i * e₁.ofLp j + e₂.ofLp i * e₂.ofLp j + w.ofLp i * w.ofLp j =
          if i = j then 1 else 0 := by
  have hwsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2 = 1 := (r3_norm_eq_one_iff w).mp hw
  by_cases h01 : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 0
  · have hw0 : w.ofLp 0 = 0 := by nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
    have hw1 : w.ofLp 1 = 0 := by nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
    have hw2sq : w.ofLp 2 ^ 2 = 1 := by linarith
    refine ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · exact (r3_norm_eq_one_iff _).mpr (by norm_num)
    · exact (r3_norm_eq_one_iff _).mpr (by norm_num)
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [hw0]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [hw1]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hw0, hw1]
      nlinarith [hw2sq]
  · have hr2_pos : 0 < w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h01)
    set r : ℝ := Real.sqrt (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
    let e₁ : R3 := WithLp.toLp 2 ![-w.ofLp 1 / r, w.ofLp 0 / r, 0]
    let e₂ : R3 := WithLp.toLp 2 ![-w.ofLp 0 * w.ofLp 2 / r, -w.ofLp 1 * w.ofLp 2 / r, r]
    refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_⟩
    · apply (r3_norm_eq_one_iff e₁).mpr
      simp only [e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr_ne]
      nlinarith [hr_sq]
    · apply (r3_norm_eq_one_iff e₂).mpr
      simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr_ne]
      nlinarith [hr_sq, hwsq]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [e₁, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr_ne]
      ring
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [e₂, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr_ne]
      rw [hr_sq]
      ring
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [e₁, e₂] <;> field_simp [hr_ne]
      · rw [hr_sq]; linear_combination (w.ofLp 0 ^ 2) * hwsq
      · rw [hr_sq]; linear_combination (w.ofLp 0 * w.ofLp 1) * hwsq
      · ring
      · rw [hr_sq]; linear_combination (w.ofLp 0 * w.ofLp 1) * hwsq
      · rw [hr_sq]; linear_combination (w.ofLp 1 ^ 2) * hwsq
      · ring
      · ring
      · ring
      · rw [hr_sq]; linear_combination hwsq

private lemma beta_symm_three
    (β : MultilinearMap ℝ (fun _ : Fin 3 => R3) ℝ) (hβ : IsSymmetricMultilinear β)
    (a b c : R3) :
    β ![a, b, c] = β ![b, a, c] ∧ β ![a, b, c] = β ![a, c, b] := by
  constructor
  · have h := hβ (Equiv.swap (0 : Fin 3) 1) ![a, b, c]
    have hc : (![a, b, c] : Fin 3 → R3) ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
      funext p; fin_cases p <;> rfl
    rw [hc] at h; exact h.symm
  · have h := hβ (Equiv.swap (1 : Fin 3) 2) ![a, b, c]
    have hc : (![a, b, c] : Fin 3 → R3) ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
      funext p; fin_cases p <;> rfl
    rw [hc] at h; exact h.symm

private lemma beta_cube_avg
    (β : MultilinearMap ℝ (fun _ : Fin 3 => R3) ℝ) (hβ : IsSymmetricMultilinear β)
    (e w : R3) (r z : ℝ) :
    β ![r • e + z • w, r • e + z • w, r • e + z • w] +
      β ![(-r) • e + z • w, (-r) • e + z • w, (-r) • e + z • w] =
    2 * z ^ 3 * β ![w, w, w] + 6 * z * r ^ 2 * β ![w, e, e] := by
  have hexpand : ∀ a b : R3,
      β ![a + b, a + b, a + b] =
        β ![a, a, a] + 3 * β ![a, a, b] + 3 * β ![b, a, a] - 3 * β ![b, a, a] +
        3 * β ![b, b, a] + β ![b, b, b] := by
    intro a b
    have h0 : (![a + b, a + b, a + b] : Fin 3 → R3) =
        Function.update ![a + b, a + b, a + b] 0 (a + b) := by
      funext p; fin_cases p <;> rfl
    have hstep1 : ∀ x y : R3, β ![a + b, x, y] = β ![a, x, y] + β ![b, x, y] := by
      intro x y
      have := β.map_update_add ![a + b, x, y] 0 a b
      have hL : Function.update (![a + b, x, y] : Fin 3 → R3) 0 (a + b) = ![a + b, x, y] := by
        funext p; fin_cases p <;> rfl
      have h1 : Function.update (![a + b, x, y] : Fin 3 → R3) 0 a = ![a, x, y] := by
        funext p; fin_cases p <;> rfl
      have h2 : Function.update (![a + b, x, y] : Fin 3 → R3) 0 b = ![b, x, y] := by
        funext p; fin_cases p <;> rfl
      rw [hL, h1, h2] at this; exact this
    have hstep2 : ∀ x y : R3, β ![x, a + b, y] = β ![x, a, y] + β ![x, b, y] := by
      intro x y
      rw [(beta_symm_three β hβ x (a + b) y).1, hstep1,
        (beta_symm_three β hβ a x y).1, (beta_symm_three β hβ b x y).1]
    have hstep3 : ∀ x y : R3, β ![x, y, a + b] = β ![x, y, a] + β ![x, y, b] := by
      intro x y
      rw [(beta_symm_three β hβ x y (a + b)).2, hstep2,
        (beta_symm_three β hβ x a y).2, (beta_symm_three β hβ x b y).2]
    rw [hstep1, hstep2, hstep2, hstep3, hstep3, hstep3, hstep3]
    have s1 : β ![a, b, a] = β ![a, a, b] := (beta_symm_three β hβ a b a).2
    have s2 : β ![b, a, a] = β ![a, a, b] := by
      rw [(beta_symm_three β hβ b a a).1, (beta_symm_three β hβ a b a).2]
    have s3 : β ![a, b, b] = β ![b, b, a] := by
      rw [(beta_symm_three β hβ a b b).1, (beta_symm_three β hβ b a b).2]
    have s4 : β ![b, a, b] = β ![b, b, a] := (beta_symm_three β hβ b a b).2
    linarith
  have hsmul : ∀ (c₁ c₂ c₃ : ℝ) (v₁ v₂ v₃ : R3),
      β ![c₁ • v₁, c₂ • v₂, c₃ • v₃] = c₁ * c₂ * c₃ * β ![v₁, v₂, v₃] := by
    intro c₁ c₂ c₃ v₁ v₂ v₃
    have h1 : β ![c₁ • v₁, c₂ • v₂, c₃ • v₃] = c₁ * β ![v₁, c₂ • v₂, c₃ • v₃] := by
      have h := β.map_update_smul ![v₁, c₂ • v₂, c₃ • v₃] 0 c₁ v₁
      have hL : Function.update (![v₁, c₂ • v₂, c₃ • v₃] : Fin 3 → R3) 0 (c₁ • v₁) =
          ![c₁ • v₁, c₂ • v₂, c₃ • v₃] := by funext p; fin_cases p <;> rfl
      have hR : Function.update (![v₁, c₂ • v₂, c₃ • v₃] : Fin 3 → R3) 0 v₁ =
          ![v₁, c₂ • v₂, c₃ • v₃] := by funext p; fin_cases p <;> rfl
      rw [hL, hR] at h; simpa [smul_eq_mul] using h
    have h2 : β ![v₁, c₂ • v₂, c₃ • v₃] = c₂ * β ![v₁, v₂, c₃ • v₃] := by
      have h := β.map_update_smul ![v₁, v₂, c₃ • v₃] 1 c₂ v₂
      have hL : Function.update (![v₁, v₂, c₃ • v₃] : Fin 3 → R3) 1 (c₂ • v₂) =
          ![v₁, c₂ • v₂, c₃ • v₃] := by funext p; fin_cases p <;> rfl
      have hR : Function.update (![v₁, v₂, c₃ • v₃] : Fin 3 → R3) 1 v₂ =
          ![v₁, v₂, c₃ • v₃] := by funext p; fin_cases p <;> rfl
      rw [hL, hR] at h; simpa [smul_eq_mul] using h
    have h3 : β ![v₁, v₂, c₃ • v₃] = c₃ * β ![v₁, v₂, v₃] := by
      have h := β.map_update_smul ![v₁, v₂, v₃] 2 c₃ v₃
      have hL : Function.update (![v₁, v₂, v₃] : Fin 3 → R3) 2 (c₃ • v₃) =
          ![v₁, v₂, c₃ • v₃] := by funext p; fin_cases p <;> rfl
      have hR : Function.update (![v₁, v₂, v₃] : Fin 3 → R3) 2 v₃ =
          ![v₁, v₂, v₃] := by funext p; fin_cases p <;> rfl
      rw [hL, hR] at h; simpa [smul_eq_mul] using h
    rw [h1, h2, h3]; ring
  rw [hexpand (r • e) (z • w), hexpand ((-r) • e) (z • w)]
  rw [hsmul r r r e e e, hsmul r r z e e w, hsmul z z r w w e, hsmul z z z w w w,
    hsmul (-r) (-r) (-r) e e e, hsmul (-r) (-r) z e e w, hsmul z z (-r) w w e]
  have hwee : β ![e, e, w] = β ![w, e, e] := by
    rw [(beta_symm_three β hβ e e w).2, (beta_symm_three β hβ e w e).1]
  rw [hwee]
  ring

private lemma efish_inner_eq_frame_trace
    (β : MultilinearMap ℝ (fun _ : Fin 3 => R3) ℝ) (w e₁ e₂ : R3)
    (hcompl : ∀ i j : Fin 3,
      e₁.ofLp i * e₁.ofLp j + e₂.ofLp i * e₂.ofLp j + w.ofLp i * w.ofLp j =
        if i = j then 1 else 0) :
    inner ℝ w (efishBetaVec β) = β ![w, e₁, e₁] + β ![w, e₂, e₂] + β ![w, w, w] := by
  have hpair : ∀ v : R3,
      β ![w, v, v] =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (v.ofLp i * v.ofLp j) * β ![w, stdBasisVec i, stdBasisVec j] := by
    intro v
    have hstep1 : ∀ u : R3,
        β ![w, ∑ i : Fin 3, (v.ofLp i) • stdBasisVec i, u] =
        ∑ i : Fin 3, (v.ofLp i) * β ![w, stdBasisVec i, u] := by
      intro u
      rw [Fin.sum_univ_three]
      have hadd : ∀ x y : R3, β ![w, x + y, u] = β ![w, x, u] + β ![w, y, u] := by
        intro x y
        have hu := β.map_update_add ![w, x + y, u] 1 x y
        have hL : Function.update (![w, x + y, u] : Fin 3 → R3) 1 (x + y) = ![w, x + y, u] := by
          funext p; fin_cases p <;> rfl
        have h1 : Function.update (![w, x + y, u] : Fin 3 → R3) 1 x = ![w, x, u] := by
          funext p; fin_cases p <;> rfl
        have h2 : Function.update (![w, x + y, u] : Fin 3 → R3) 1 y = ![w, y, u] := by
          funext p; fin_cases p <;> rfl
        rw [hL, h1, h2] at hu; exact hu
      have hsm : ∀ (c : ℝ) (x : R3), β ![w, c • x, u] = c * β ![w, x, u] := by
        intro c x
        have hu := β.map_update_smul ![w, x, u] 1 c x
        have hL : Function.update (![w, x, u] : Fin 3 → R3) 1 (c • x) = ![w, c • x, u] := by
          funext p; fin_cases p <;> rfl
        have hR : Function.update (![w, x, u] : Fin 3 → R3) 1 x = ![w, x, u] := by
          funext p; fin_cases p <;> rfl
        rw [hL, hR] at hu; simpa [smul_eq_mul] using hu
      rw [hadd, hadd, hsm, hsm, hsm, Fin.sum_univ_three]
    have hstep2 : ∀ u : R3,
        β ![w, u, ∑ j : Fin 3, (v.ofLp j) • stdBasisVec j] =
        ∑ j : Fin 3, (v.ofLp j) * β ![w, u, stdBasisVec j] := by
      intro u
      rw [Fin.sum_univ_three]
      have hadd : ∀ x y : R3, β ![w, u, x + y] = β ![w, u, x] + β ![w, u, y] := by
        intro x y
        have hu := β.map_update_add ![w, u, x + y] 2 x y
        have hL : Function.update (![w, u, x + y] : Fin 3 → R3) 2 (x + y) = ![w, u, x + y] := by
          funext p; fin_cases p <;> rfl
        have h1 : Function.update (![w, u, x + y] : Fin 3 → R3) 2 x = ![w, u, x] := by
          funext p; fin_cases p <;> rfl
        have h2 : Function.update (![w, u, x + y] : Fin 3 → R3) 2 y = ![w, u, y] := by
          funext p; fin_cases p <;> rfl
        rw [hL, h1, h2] at hu; exact hu
      have hsm : ∀ (c : ℝ) (x : R3), β ![w, u, c • x] = c * β ![w, u, x] := by
        intro c x
        have hu := β.map_update_smul ![w, u, x] 2 c x
        have hL : Function.update (![w, u, x] : Fin 3 → R3) 2 (c • x) = ![w, u, c • x] := by
          funext p; fin_cases p <;> rfl
        have hR : Function.update (![w, u, x] : Fin 3 → R3) 2 x = ![w, u, x] := by
          funext p; fin_cases p <;> rfl
        rw [hL, hR] at hu; simpa [smul_eq_mul] using hu
      rw [hadd, hadd, hsm, hsm, hsm, Fin.sum_univ_three]
    conv_lhs => rw [r3_expand v]
    rw [hstep1]
    apply Finset.sum_congr rfl
    intro i _
    rw [hstep2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htrace : β ![w, e₁, e₁] + β ![w, e₂, e₂] + β ![w, w, w] =
      ∑ j : Fin 3, β ![w, stdBasisVec j, stdBasisVec j] := by
    rw [hpair e₁, hpair e₂, hpair w]
    simp only [← Finset.sum_add_distrib]
    have hsimp :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((e₁.ofLp i * e₁.ofLp j) * β ![w, stdBasisVec i, stdBasisVec j] +
           (e₂.ofLp i * e₂.ofLp j) * β ![w, stdBasisVec i, stdBasisVec j] +
           (w.ofLp i * w.ofLp j) * β ![w, stdBasisVec i, stdBasisVec j])) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (1 : ℝ) else 0) * β ![w, stdBasisVec i, stdBasisVec j] := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [← hcompl i j]; ring
    rw [hsimp]
    simp
  rw [htrace]
  -- Expand slot 0 of β ![w, stdBasisVec j, stdBasisVec j] along w = ∑ i, w_i stdBasisVec i
  have hslot0 : ∀ u : R3,
      β ![w, u, u] = ∑ i : Fin 3, (w.ofLp i) * β ![stdBasisVec i, u, u] := by
    intro u
    conv_lhs => rw [r3_expand w]
    rw [Fin.sum_univ_three]
    have hadd : ∀ x y : R3, β ![x + y, u, u] = β ![x, u, u] + β ![y, u, u] := by
      intro x y
      have hu := β.map_update_add ![x + y, u, u] 0 x y
      have hL : Function.update (![x + y, u, u] : Fin 3 → R3) 0 (x + y) = ![x + y, u, u] := by
        funext p; fin_cases p <;> rfl
      have h1 : Function.update (![x + y, u, u] : Fin 3 → R3) 0 x = ![x, u, u] := by
        funext p; fin_cases p <;> rfl
      have h2 : Function.update (![x + y, u, u] : Fin 3 → R3) 0 y = ![y, u, u] := by
        funext p; fin_cases p <;> rfl
      rw [hL, h1, h2] at hu; exact hu
    have hsm : ∀ (c : ℝ) (x : R3), β ![c • x, u, u] = c * β ![x, u, u] := by
      intro c x
      have hu := β.map_update_smul ![x, u, u] 0 c x
      have hL : Function.update (![x, u, u] : Fin 3 → R3) 0 (c • x) = ![c • x, u, u] := by
        funext p; fin_cases p <;> rfl
      have hR : Function.update (![x, u, u] : Fin 3 → R3) 0 x = ![x, u, u] := by
        funext p; fin_cases p <;> rfl
      rw [hL, hR] at hu; simpa [smul_eq_mul] using hu
    rw [hadd, hadd, hsm, hsm, hsm, Fin.sum_univ_three]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [efishBetaVec, WithLp.ofLp_toLp, star_trivial]
  calc
    ∑ i : Fin 3, (∑ j : Fin 3, β ![stdBasisVec i, stdBasisVec j, stdBasisVec j]) * w.ofLp i
        = ∑ i : Fin 3, ∑ j : Fin 3, (w.ofLp i) * β ![stdBasisVec i, stdBasisVec j, stdBasisVec j] := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j : Fin 3, ∑ i : Fin 3, (w.ofLp i) * β ![stdBasisVec i, stdBasisVec j, stdBasisVec j] :=
          Finset.sum_comm
    _ = ∑ j : Fin 3, β ![w, stdBasisVec j, stdBasisVec j] := by
          apply Finset.sum_congr rfl; intro j _
          exact (hslot0 (stdBasisVec j)).symm

private lemma efishBetaVec_norm_bound
    (β : MultilinearMap ℝ (fun _ : Fin 3 => R3) ℝ) (Bstar : ℝ)
    (hβ : IsSymmetricMultilinear β) (hB : 0 ≤ Bstar)
    (hβ_diag : ∀ u : R3, ‖u‖ = 1 → |β ![u, u, u]| ≤ Bstar) :
    ‖efishBetaVec β‖ ≤ (5 / 2 : ℝ) * Bstar := by
  have hunit_bound : ∀ w : R3, ‖w‖ = 1 → |inner ℝ w (efishBetaVec β)| ≤ (5 / 2 : ℝ) * Bstar := by
    intro w hw
    obtain ⟨e₁, e₂, he₁, he₂, h1w, h2w, hcompl⟩ := exists_orthonormal_completion w hw
    rw [efish_inner_eq_frame_trace β w e₁ e₂ hcompl]
    let r : ℝ := 4 / 5
    let z : ℝ := 3 / 5
    have hnorm_lat : ∀ (e : R3) (s : ℝ), ‖e‖ = 1 → inner ℝ e w = 0 → s ^ 2 + z ^ 2 = 1 →
        ‖s • e + z • w‖ = 1 := by
      intro e s he hew hsz
      have hsq : ‖s • e + z • w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hew, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, he, hw]
        simp only [mul_one, mul_zero, sq_abs]
        linarith
      nlinarith [norm_nonneg (s • e + z • w)]
    have hrz : r ^ 2 + z ^ 2 = 1 := by norm_num [r, z]
    have hmrz : (-r) ^ 2 + z ^ 2 = 1 := by norm_num [r, z]
    have hu1 : ‖r • e₁ + z • w‖ = 1 := hnorm_lat e₁ r he₁ h1w hrz
    have hu2 : ‖(-r) • e₁ + z • w‖ = 1 := hnorm_lat e₁ (-r) he₁ h1w hmrz
    have hu3 : ‖r • e₂ + z • w‖ = 1 := hnorm_lat e₂ r he₂ h2w hrz
    have hu4 : ‖(-r) • e₂ + z • w‖ = 1 := hnorm_lat e₂ (-r) he₂ h2w hmrz
    set F : ℝ := (1 / 4 : ℝ) *
      (β ![r • e₁ + z • w, r • e₁ + z • w, r • e₁ + z • w] +
       β ![(-r) • e₁ + z • w, (-r) • e₁ + z • w, (-r) • e₁ + z • w] +
       β ![r • e₂ + z • w, r • e₂ + z • w, r • e₂ + z • w] +
       β ![(-r) • e₂ + z • w, (-r) • e₂ + z • w, (-r) • e₂ + z • w])
    have hF_eq : F = (27 / 125 : ℝ) * β ![w, w, w] +
        (72 / 125 : ℝ) * (β ![w, e₁, e₁] + β ![w, e₂, e₂]) := by
      have h1 := beta_cube_avg β hβ e₁ w r z
      have h2 := beta_cube_avg β hβ e₂ w r z
      simp only [F, r, z] at *
      linarith
    have hF_abs : |F| ≤ Bstar := by
      have b1 := hβ_diag (r • e₁ + z • w) hu1
      have b2 := hβ_diag ((-r) • e₁ + z • w) hu2
      have b3 := hβ_diag (r • e₂ + z • w) hu3
      have b4 := hβ_diag ((-r) • e₂ + z • w) hu4
      have h1 := abs_le.mp b1
      have h2 := abs_le.mp b2
      have h3 := abs_le.mp b3
      have h4 := abs_le.mp b4
      exact abs_le.mpr ⟨by simp only [F]; linarith, by simp only [F]; linarith⟩
    have htrace_eq :
        β ![w, e₁, e₁] + β ![w, e₂, e₂] + β ![w, w, w] =
        (5 / 8 : ℝ) * β ![w, w, w] + (125 / 72 : ℝ) * F := by
      linarith [hF_eq]
    rw [htrace_eq]
    have hbw := hβ_diag w hw
    have htri := abs_add_le ((5 / 8 : ℝ) * β ![w, w, w]) ((125 / 72 : ℝ) * F)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8),
      abs_of_pos (by norm_num : (0 : ℝ) < 125 / 72)] at htri
    linarith
  by_cases h0 : efishBetaVec β = 0
  · rw [h0, norm_zero]
    linarith
  · have hpos : 0 < ‖efishBetaVec β‖ := norm_pos_iff.mpr h0
    let w : R3 := (‖efishBetaVec β‖⁻¹) • efishBetaVec β
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hinner : inner ℝ w (efishBetaVec β) = ‖efishBetaVec β‖ := by
      simp only [w, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      field_simp [ne_of_gt hpos]
    have h := hunit_bound w hw
    rw [hinner, abs_of_pos hpos] at h
    exact h

end Helpers

/-- Corollary 7.2 (3D Solution-Phase Isotropic Observables):
For any symmetric static hyperpolarizability tensors `β, γ` on `ℝ³` obeying the directional
diagonal bounds `|β(u, u, u)| ≤ B*` and `-Γ₋* ≤ γ(u, u, u, u) ≤ Γ₊*` on `S²`:
`-Γ₋* ≤ γ̄ ≤ Γ₊*` and `‖β^{vec}‖₂ ≤ (5/2) B*`. -/
theorem cor_7_2_solution_phase_isotropic_bounds :
    ∀ (β : MultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ)
      (γ : MultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ)
      (Bstar Gminus Gplus : ℝ),
      IsSymmetricMultilinear β → IsSymmetricMultilinear γ →
      0 ≤ Bstar →
      (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → |β ![u, u, u]| ≤ Bstar) →
      (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
        -Gminus ≤ γ ![u, u, u, u] ∧ γ ![u, u, u, u] ≤ Gplus) →
      (-Gminus ≤ isoGamma γ ∧ isoGamma γ ≤ Gplus) ∧
      ‖efishBetaVec β‖ ≤ (5 / 2 : ℝ) * Bstar :=
  fun β γ Bstar Gminus Gplus hβ hγ hB hβ_diag hγ_diag =>
    ⟨isoGamma_bounds γ Gminus Gplus hγ hγ_diag,
     efishBetaVec_norm_bound β Bstar hβ hB hβ_diag⟩

end KuzykLimits
