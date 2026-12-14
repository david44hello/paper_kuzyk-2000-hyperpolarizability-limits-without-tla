/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import KuzykLimits.Core

/-!
# Concrete Infinite-Dimensional Harmonic Oscillator Non-Vacuity Witness (Section 2)

Constructs the Fock-space quantum harmonic oscillator (`H |n⟩ = n |n⟩`, `X = (a + a†) / √2`,
`R(ω) |n⟩ = (n - ω)^{-1} |n⟩` for `n ≥ 1`) on `ℕ →₀ ℂ` and proves unconditionally
`KuzykLimits.nv_harmonic_oscillator_admissible_witness`: `AdmissibleFormSystem` is inhabited by
an infinite-dimensional physical Hamiltonian saturating `m = t = l = 1/2` and
`α(ω) = 1 / (1 - ω²)`.
-/

@[expose] public section

namespace KuzykLimits

open scoped InnerProductSpace BigOperators

namespace HarmonicWitness

/-- Fock-space core: finitely supported complex sequences `∑ c_n |n⟩`. -/
abbrev Fock := ℕ →₀ ℂ

/-- Standard `ℓ²` Hermitian inner product on `Fock` (conjugate-linear in slot 1). -/
def fockInner (u v : Fock) : ℂ :=
  u.sum fun n a => starRingEnd ℂ a * v n

lemma fockInner_eq_sum_union (u v : Fock) {s : Finset ℕ} (hu : u.support ⊆ s) :
    fockInner u v = ∑ n ∈ s, starRingEnd ℂ (u n) * v n := by
  unfold fockInner
  rw [Finsupp.sum]
  refine Finset.sum_subset hu fun n _ hns => ?_
  rw [Finsupp.notMem_support_iff.mp hns, map_zero, zero_mul]

lemma fockInner_conj_symm (u v : Fock) :
    starRingEnd ℂ (fockInner u v) = fockInner v u := by
  rw [fockInner_eq_sum_union u v Finset.subset_union_left,
    fockInner_eq_sum_union v u Finset.subset_union_right, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

lemma fockInner_add_left (u₁ u₂ v : Fock) :
    fockInner (u₁ + u₂) v = fockInner u₁ v + fockInner u₂ v := by
  set s := u₁.support ∪ u₂.support
  have h12 : (u₁ + u₂).support ⊆ s := Finsupp.support_add
  rw [fockInner_eq_sum_union (u₁ + u₂) v h12,
    fockInner_eq_sum_union u₁ v Finset.subset_union_left,
    fockInner_eq_sum_union u₂ v Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by simp [map_add, add_mul]

lemma fockInner_smul_left (c : ℂ) (u v : Fock) :
    fockInner (c • u) v = starRingEnd ℂ c * fockInner u v := by
  rw [fockInner_eq_sum_union (c • u) v Finsupp.support_smul,
    fockInner_eq_sum_union u v Finset.Subset.rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by simp [map_mul, mul_assoc]

lemma fockInner_self_re_nonneg (u : Fock) : 0 ≤ (fockInner u u).re := by
  rw [fockInner_eq_sum_union u u Finset.Subset.rfl, Complex.re_sum]
  refine Finset.sum_nonneg fun n _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

lemma fockInner_self_eq_zero (u : Fock) (h : fockInner u u = 0) : u = 0 := by
  have hre := congrArg Complex.re h
  rw [fockInner_eq_sum_union u u Finset.Subset.rfl, Complex.re_sum, Complex.zero_re] at hre
  have hterm : ∀ n ∈ u.support, (starRingEnd ℂ (u n) * u n).re = 0 := by
    have hnn : ∀ n ∈ u.support, 0 ≤ (starRingEnd ℂ (u n) * u n).re := fun n _ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]; exact sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
  ext n
  by_cases hn : n ∈ u.support
  · have h0 := hterm n hn
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h0
    have hn0 : ‖u n‖ = 0 := by nlinarith [norm_nonneg (u n)]
    exact norm_eq_zero.mp hn0
  · exact Finsupp.notMem_support_iff.mp hn

@[instance_reducible]
def fockCore : InnerProductSpace.Core ℂ Fock where
  inner := fockInner
  conj_inner_symm u v := fockInner_conj_symm v u
  re_inner_nonneg := fockInner_self_re_nonneg
  definite := fockInner_self_eq_zero
  add_left := fockInner_add_left
  smul_left u v c := fockInner_smul_left c u v

noncomputable local instance instFockNormed : NormedAddCommGroup Fock :=
  fockCore.toNormedAddCommGroup
noncomputable local instance instFockInner : InnerProductSpace ℂ Fock :=
  InnerProductSpace.ofCore fockCore.toCore

noncomputable def ket (n : ℕ) : Fock := Finsupp.single n (1 : ℂ)

lemma inner_ket_left (n : ℕ) (v : Fock) : ⟪ket n, v⟫_ℂ = v n := by
  change fockInner (Finsupp.single n 1) v = v n
  unfold fockInner
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma inner_ket_right (u : Fock) (n : ℕ) : ⟪u, ket n⟫_ℂ = starRingEnd ℂ (u n) := by
  rw [← inner_conj_symm, inner_ket_left]

lemma inner_ket_ket (m n : ℕ) : ⟪ket m, ket n⟫_ℂ = if m = n then 1 else 0 := by
  rw [inner_ket_left]
  simp [ket, Finsupp.single_apply, eq_comm]

lemma norm_ket (n : ℕ) : ‖ket n‖ = 1 := by
  have h : ‖ket n‖ ^ 2 = 1 := by
    have h1 : (⟪ket n, ket n⟫_ℂ).re = ‖ket n‖ ^ 2 := by
      have hs : ⟪ket n, ket n⟫_ℂ = ((‖ket n‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      exact congrArg Complex.re hs
    rw [← h1, inner_ket_ket]; simp
  nlinarith [norm_nonneg (ket n)]

/-- Number operator `H |n⟩ = n |n⟩`. -/
noncomputable def fockH : Fock →ₗ[ℂ] Fock :=
  Finsupp.lsum ℂ fun n => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight ((n : ℂ) • ket n)

lemma fockH_ket (n : ℕ) : fockH (ket n) = (n : ℂ) • ket n := by
  unfold fockH
  conv_lhs => rw [ket]
  rw [Finsupp.lsum_single]
  simp

lemma fockH_apply (v : Fock) (n : ℕ) : (fockH v) n = (n : ℂ) * v n := by
  rw [← inner_ket_left]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single m c =>
    have h1 : Finsupp.single m c = c • ket m := by simp [ket]
    rw [h1, map_smul, fockH_ket, inner_smul_right, inner_smul_right, inner_ket_ket]
    simp only [Finsupp.smul_apply, ket, Finsupp.single_apply, smul_eq_mul]
    by_cases h : n = m
    · subst h; simp [mul_comm]
    · have h' : m ≠ n := Ne.symm h
      simp [h, h']

/-- Position operator `X |n⟩ = √((n+1)/2) |n+1⟩ + √(n/2) |n-1⟩`. -/
noncomputable def fockX : Fock →ₗ[ℂ] Fock :=
  Finsupp.lsum ℂ fun n =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (((Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • ket (n + 1) +
        if n = 0 then 0 else ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) • ket (n - 1))

lemma fockX_ket (n : ℕ) :
    fockX (ket n) =
      ((Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • ket (n + 1) +
      (if n = 0 then 0 else ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) • ket (n - 1)) := by
  unfold fockX
  conv_lhs => rw [ket]
  rw [Finsupp.lsum_single]
  simp

/-- Dynamic reduced resolvent `R(ω) |0⟩ = 0`, `R(ω) |n⟩ = (n - ω)^{-1} |n⟩` (`n ≥ 1`). -/
noncomputable def fockRes (ω : ℝ) : Fock →ₗ[ℂ] Fock :=
  Finsupp.lsum ℂ fun n =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (if n = 0 then 0 else (((1 / ((n : ℝ) - ω) : ℝ) : ℂ) • ket n))

lemma fockRes_ket (ω : ℝ) (n : ℕ) :
    fockRes ω (ket n) = if n = 0 then 0 else (((1 / ((n : ℝ) - ω) : ℝ) : ℂ) • ket n) := by
  unfold fockRes
  conv_lhs => rw [ket]
  rw [Finsupp.lsum_single]
  simp

private lemma fockX_symm_ket (m n : ℕ) : ⟪fockX (ket m), ket n⟫_ℂ = ⟪ket m, fockX (ket n)⟫_ℂ := by
  rw [fockX_ket, fockX_ket, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_ket_ket, inner_ket_ket]
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, inner_zero_left, add_zero,
        inner_smul_right, inner_ket_ket]
      by_cases hn : n' = 0
      · subst hn; simp
      · have h3 : ¬ (0 = n') := by omega
        simp [hn, h3]
  | succ m' =>
    cases n with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, inner_zero_right, add_zero,
        inner_smul_left, Complex.conj_ofReal, inner_ket_ket]
      by_cases hm : m' = 0
      · subst hm; simp
      · simp [hm]
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_ket_ket]
      by_cases h1 : m' + 1 = n'
      · subst h1
        have ha : ¬ (m' = m' + 2) := by omega
        simp [ha]
      · by_cases h2 : m' = n' + 1
        · subst h2
          have hc : ¬ (n' + 2 = n') := by omega
          simp [hc]
        · have hb : ¬ (m' = n' + 1) := h2
          have hd : ¬ (m' + 1 = n') := h1
          simp [hb, hd]

lemma fockX_symm (u v : Fock) : ⟪fockX u, v⟫_ℂ = ⟪u, fockX v⟫_ℂ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single m c =>
    have hm : Finsupp.single m c = c • ket m := by simp [ket]
    rw [hm, map_smul, inner_smul_left, inner_smul_left]
    congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [map_add, inner_add_right, h₁, h₂]
    | single n d =>
      have hn : Finsupp.single n d = d • ket n := by simp [ket]
      rw [hn, map_smul, inner_smul_right, inner_smul_right, fockX_symm_ket]

lemma fockH_symm (u v : Fock) : ⟪fockH u, v⟫_ℂ = ⟪u, fockH v⟫_ℂ := by
  change fockInner (fockH u) v = fockInner u (fockH v)
  set s := (fockH u).support ∪ u.support
  rw [fockInner_eq_sum_union (fockH u) v Finset.subset_union_left,
    fockInner_eq_sum_union u (fockH v) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fockH_apply, fockH_apply, map_mul, map_natCast]; ring

/-- Double-commutator identity `[[H, X], X] = -I` on Fock space (`C X - X C = -1`). -/
private lemma fock_comm_eq_neg_one :
    let C : Fock →ₗ[ℂ] Fock := fockH * fockX - fockX * fockH
    C * fockX - fockX * C = -(1 : Fock →ₗ[ℂ] Fock) := by
  intro C
  have hC_ket : ∀ n : ℕ,
      C (ket n) =
        ((Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • ket (n + 1) -
        (if n = 0 then 0 else ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) • ket (n - 1)) := by
    intro n
    change fockH (fockX (ket n)) - fockX (fockH (ket n)) = _
    rw [fockX_ket, fockH_ket, map_add, map_smul, map_smul, fockH_ket, fockX_ket]
    cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, map_smul, fockH_ket, smul_add,
        smul_smul]
      push_cast
      module
  have hbasis : ∀ n : ℕ, (C * fockX - fockX * C) (ket n) = -ket n := by
    intro n
    change C (fockX (ket n)) - fockX (C (ket n)) = -ket n
    rw [fockX_ket, hC_ket, map_add, map_sub, map_smul, map_smul, hC_ket (n + 1), fockX_ket (n + 1)]
    have hsq : ∀ k : ℕ, ((Real.sqrt ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt ((k : ℝ) / 2) : ℝ) : ℂ) = ((k : ℂ) / 2) := fun k => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    cases n with
    | zero =>
      simp only [↓reduceIte, map_zero, add_zero, sub_zero, Nat.succ_ne_zero, Nat.succ_sub_one,
        smul_sub, smul_add, smul_smul, Nat.zero_add, Nat.cast_one]
      have h1 := hsq 1
      simp only [Nat.cast_one] at h1
      rw [h1]
      module
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, map_smul, hC_ket n', fockX_ket n',
        smul_sub, smul_add, smul_smul]
      have h1 := hsq (n' + 2)
      have h2 := hsq (n' + 1)
      push_cast at h1 h2
      have hcoeff : -(((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ)) -
            (((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ)) +
            (((Real.sqrt (((n' : ℝ) + 1) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (((n' : ℝ) + 1) / 2) : ℝ) : ℂ)) +
            (((Real.sqrt (((n' : ℝ) + 1) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (((n' : ℝ) + 1) / 2) : ℝ) : ℂ)) = (-1 : ℂ) := by
        have h1' : ((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (((n' : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) = ((n' : ℂ) + 2) / 2 := by
          simpa [add_assoc, one_add_one_eq_two] using h1
        rw [h1', h2]; ring
      cases n' with
      | zero =>
        simp only [↓reduceIte, smul_zero, sub_zero, add_zero, Nat.cast_zero, zero_add] at hcoeff ⊢
        calc _ = (-(((Real.sqrt ((1 + 1) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 + 1) / 2) : ℝ) : ℂ)) -
                  (((Real.sqrt ((1 + 1) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 + 1) / 2) : ℝ) : ℂ)) +
                  (((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ)) +
                  (((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ))) • ket 1 := by
                    module
          _ = (-1 : ℂ) • ket 1 := by rw [hcoeff]
          _ = -ket 1 := by simp
      | succ n'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, smul_smul]
        calc _ = (-(((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1 + 1) / 2)) : ℝ) : ℂ) *
                    ((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1 + 1) / 2)) : ℝ) : ℂ)) -
                  (((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1 + 1) / 2)) : ℝ) : ℂ) *
                    ((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1 + 1) / 2)) : ℝ) : ℂ)) +
                  (((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ) *
                    ((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ)) +
                  (((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ) *
                    ((Real.sqrt (((((n'' + 1 : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ))) • ket (n'' + 2) := by
                    module
          _ = (-1 : ℂ) • ket (n'' + 2) := by rw [hcoeff]
          _ = -ket (n'' + 2) := by simp
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single n c =>
    have hn : Finsupp.single n c = c • ket n := by simp [ket]
    rw [hn, map_smul, map_smul, hbasis n]; simp

/-- Algebraic operator TRK identity from `[[H, X], X] = -I`:
`X^p H X^q = (p/(p+q)) X^{p+q} H + (q/(p+q)) H X^{p+q} + (1/2) p q X^{p+q-2}`. -/
lemma alg_trk_identity (p q : ℕ) (hpq : 1 ≤ p + q) :
    (fockX ^ p) * fockH * (fockX ^ q) =
      ((p : ℂ) / ((p + q : ℕ) : ℂ)) • ((fockX ^ (p + q)) * fockH) +
      ((q : ℂ) / ((p + q : ℕ) : ℂ)) • (fockH * (fockX ^ (p + q))) +
      ((1 / 2 : ℂ) * (p : ℂ) * (q : ℂ)) • ((fockX ^ (p - 1)) * (fockX ^ (q - 1))) := by
  set C : Fock →ₗ[ℂ] Fock := fockH * fockX - fockX * fockH
  have hCX : C * fockX = fockX * C - 1 := by
    have h : C * fockX - fockX * C = -1 := fock_comm_eq_neg_one
    have h' : C * fockX = -1 + fockX * C := sub_eq_iff_eq_add.mp h
    rw [h']; abel
  have hHX : fockH * fockX = fockX * fockH + C := by simp [C]
  have hPow : ∀ k : ℕ,
      fockH * (fockX ^ k) =
        (fockX ^ k) * fockH +
        (k : ℂ) • ((fockX ^ (k - 1)) * C) -
        (((k : ℂ) * ((k : ℂ) - 1) / 2)) • (fockX ^ (k - 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, sub_mul, add_mul, mul_assoc, hHX, mul_add, ← mul_assoc,
        ← pow_succ]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_sub_one, smul_mul_assoc, mul_assoc, hCX, mul_sub, mul_one, smul_sub]
        have hX1 : fockX ^ k' * (fockX * C) = fockX ^ (k' + 1) * C := by
          rw [← mul_assoc, ← pow_succ]
        have hsub : k' + 1 + 1 - 2 = k' := by omega
        rw [hsub, hX1]
        cases k' with
        | zero =>
          simp only [Nat.zero_add, pow_zero, pow_one, Nat.cast_one, sub_self,
            zero_div, zero_smul, sub_zero, mul_one]
          push_cast
          module
        | succ k'' =>
          have hX2 : fockX ^ (k'' + 1 + 1 - 2) * fockX = fockX ^ (k'' + 1) := by
            rw [show k'' + 1 + 1 - 2 = k'' by omega, ← pow_succ]
          rw [hX2]
          push_cast
          module
  have hpq0 : ((p + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := hPow q
  have h2 := hPow (p + q)
  have hLHS : (fockX ^ p) * fockH * (fockX ^ q) =
      (fockX ^ (p + q)) * fockH +
      (q : ℂ) • ((fockX ^ (p + q - 1)) * C) -
      ((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ (p + q - 2)) := by
    rw [mul_assoc, h1, mul_sub, mul_add, ← mul_assoc, ← pow_add, mul_smul_comm, mul_smul_comm,
      ← mul_assoc]
    have hq1 : (q : ℂ) • ((fockX ^ p * fockX ^ (q - 1)) * C) =
        (q : ℂ) • (fockX ^ (p + q - 1) * C) := by
      cases q with
      | zero => simp
      | succ q' =>
        rw [Nat.succ_sub_one, ← pow_add]
        have hidx : p + q' = p + (q' + 1) - 1 := by omega
        rw [hidx]
    have hq2 : ((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ p * fockX ^ (q - 2)) =
        ((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ (p + q - 2)) := by
      cases q with
      | zero => simp
      | succ q' =>
        cases q' with
        | zero => simp
        | succ q'' =>
          rw [← pow_add]
          have hidx : p + (q'' + 1 + 1 - 2) = p + (q'' + 1 + 1) - 2 := by omega
          rw [hidx]
    rw [hq1, hq2]
  have hPQ : ((1 / 2 : ℂ) * (p : ℂ) * (q : ℂ)) • ((fockX ^ (p - 1)) * (fockX ^ (q - 1))) =
      ((1 / 2 : ℂ) * (p : ℂ) * (q : ℂ)) • (fockX ^ (p + q - 2)) := by
    cases p with
    | zero => simp
    | succ p' =>
      cases q with
      | zero => simp
      | succ q' =>
        rw [← pow_add]
        have hidx : p' + 1 - 1 + (q' + 1 - 1) = p' + 1 + (q' + 1) - 2 := by omega
        rw [hidx]
  rw [hLHS, h2, hPQ]
  have hfrac : (p : ℂ) / ((p + q : ℕ) : ℂ) + (q : ℂ) / ((p + q : ℕ) : ℂ) = 1 := by
    rw [← add_div, ← Nat.cast_add, div_self hpq0]
  have hqmul : ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ((p + q : ℕ) : ℂ) = (q : ℂ) :=
    div_mul_cancel₀ _ hpq0
  have hq2mul : ((q : ℂ) / ((p + q : ℕ) : ℂ)) * (((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) - 1) / 2) -
      (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) = (q : ℂ) * ((q : ℂ) - 1) / 2 := by
    field_simp [hpq0]; push_cast; ring
  simp only [smul_add, smul_sub, smul_smul]
  rw [hqmul]
  have hA : ((p : ℂ) / ((p + q : ℕ) : ℂ)) • ((fockX ^ (p + q) * fockH)) +
      ((q : ℂ) / ((p + q : ℕ) : ℂ)) • ((fockX ^ (p + q) * fockH)) =
      (fockX ^ (p + q) * fockH) := by
    rw [← add_smul, hfrac, one_smul]
  have hB : -(((q : ℂ) / ((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) - 1) / 2)) •
      (fockX ^ (p + q - 2))) +
      ((1 / 2 : ℂ) * (p : ℂ) * (q : ℂ)) • (fockX ^ (p + q - 2)) =
      -(((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ (p + q - 2))) := by
    rw [← hq2mul]; module
  calc (fockX ^ (p + q) * fockH) + (q : ℂ) • (fockX ^ (p + q - 1) * C) -
        ((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ (p + q - 2))
      = (fockX ^ (p + q) * fockH) + (q : ℂ) • (fockX ^ (p + q - 1) * C) +
        -(((q : ℂ) * ((q : ℂ) - 1) / 2) • (fockX ^ (p + q - 2))) := by abel
    _ = ((p : ℂ) / ((p + q : ℕ) : ℂ)) • (fockX ^ (p + q) * fockH) +
        ((q : ℂ) / ((p + q : ℕ) : ℂ)) • (fockX ^ (p + q) * fockH) +
        (q : ℂ) • (fockX ^ (p + q - 1) * C) +
        (-(((q : ℂ) / ((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) - 1) / 2)) •
          (fockX ^ (p + q - 2))) +
         ((1 / 2 : ℂ) * (p : ℂ) * (q : ℂ)) • (fockX ^ (p + q - 2))) := by
        rw [hA, hB]
    _ = _ := by abel

/-- Concrete infinite-dimensional harmonic oscillator inhabiting `AdmissibleFormSystem`. -/
noncomputable def harmonicSystem : AdmissibleFormSystem where
  V := Fock
  instNormed := instFockNormed
  instInner := instFockInner
  g := ket 0
  g_norm := norm_ket 0
  qH φ ψ := ⟪φ, fockH ψ⟫_ℂ
  qH_conj_symm φ ψ := by rw [inner_conj_symm, fockH_symm]
  qH_add_right φ ψ₁ ψ₂ := by rw [map_add, inner_add_right]
  qH_smul_right φ c ψ := by rw [map_smul, inner_smul_right]
  qH_gap φ := by
    have hQ : φ - ⟪ket 0, φ⟫_ℂ • ket 0 = φ - (φ 0) • ket 0 := by rw [inner_ket_left]
    rw [hQ]
    set s := φ.support ∪ {0}
    have hnormQ : ‖φ - (φ 0) • ket 0‖ ^ 2 =
        ∑ n ∈ s, (if n = 0 then 0 else ‖φ n‖ ^ 2) := by
      have hre : ‖φ - (φ 0) • ket 0‖ ^ 2 = (⟪φ - (φ 0) • ket 0, φ - (φ 0) • ket 0⟫_ℂ).re := by
        have hs : ⟪φ - (φ 0) • ket 0, φ - (φ 0) • ket 0⟫_ℂ =
            ((‖φ - (φ 0) • ket 0‖ ^ 2 : ℝ) : ℂ) := by
          simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        exact (congrArg Complex.re hs).symm
      rw [hre]
      change (fockInner (φ - (φ 0) • ket 0) (φ - (φ 0) • ket 0)).re = _
      have hsupp : (φ - (φ 0) • ket 0).support ⊆ s := by
        intro n hn
        simp only [s, Finset.mem_union, Finset.mem_singleton]
        by_cases h0 : n = 0
        · exact Or.inr h0
        · left
          rw [Finsupp.mem_support_iff] at hn ⊢
          simpa [ket, Finsupp.single_apply, h0] using hn
      rw [fockInner_eq_sum_union _ _ hsupp, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h0 : n = 0
      · subst h0; simp [ket]
      · have h0' : 0 ≠ n := Ne.symm h0
        simp only [h0, h0', ↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, ket,
          Finsupp.single_apply, smul_eq_mul, mul_zero, sub_zero]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hqH : (⟪φ, fockH φ⟫_ℂ).re = ∑ n ∈ s, (n : ℝ) * ‖φ n‖ ^ 2 := by
      change (fockInner φ (fockH φ)).re = _
      rw [fockInner_eq_sum_union φ (fockH φ) Finset.subset_union_left, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fockH_apply]
      have hmul : starRingEnd ℂ (φ n) * ((n : ℂ) * φ n) = (n : ℂ) * (φ n * starRingEnd ℂ (φ n)) := by ring
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hnormQ, hqH]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
      nlinarith [sq_nonneg ‖φ n‖]
  DomH := ⊤
  H := fockH.comp (Submodule.subtype (⊤ : Submodule ℂ Fock))
  g_mem_DomH := trivial
  H_g := by change fockH (ket 0) = 0; rw [fockH_ket]; simp
  qH_eq_inner_H _ _ := by simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  X := fockX
  X_symm := fockX_symm
  X_centered := by rw [fockX_ket, inner_ket_left]; simp [ket]
  trk_form ψ₁ ψ₂ p q hpq := by
    change ⟪(fockX ^ p) ψ₁.1, fockH ((fockX ^ q) ψ₂.1)⟫_ℂ =
      ((p : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪(fockX ^ (p + q)) ψ₁.1, fockH ψ₂.1⟫_ℂ +
      ((q : ℂ) / ((p + q : ℕ) : ℂ)) * ⟪fockH ψ₁.1, (fockX ^ (p + q)) ψ₂.1⟫_ℂ +
      (1 / 2 : ℂ) * (p : ℂ) * (q : ℂ) * ⟪(fockX ^ (p - 1)) ψ₁.1, (fockX ^ (q - 1)) ψ₂.1⟫_ℂ
    have hsym : ∀ k (a b : Fock), ⟪(fockX ^ k) a, b⟫_ℂ = ⟪a, (fockX ^ k) b⟫_ℂ := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro a b
        calc ⟪(fockX ^ (k + 1)) a, b⟫_ℂ = ⟪(fockX ^ k) (fockX a), b⟫_ℂ := by rw [pow_succ]; rfl
          _ = ⟪fockX a, (fockX ^ k) b⟫_ℂ := ih _ _
          _ = ⟪a, fockX ((fockX ^ k) b)⟫_ℂ := fockX_symm _ _
          _ = ⟪a, (fockX ^ (k + 1)) b⟫_ℂ := by rw [pow_succ']; rfl
    have hL : ⟪(fockX ^ p) ψ₁.1, fockH ((fockX ^ q) ψ₂.1)⟫_ℂ =
        ⟪ψ₁.1, ((fockX ^ p) * fockH * (fockX ^ q)) ψ₂.1⟫_ℂ := by
      rw [hsym p]; rfl
    rw [hL, alg_trk_identity p q hpq]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      inner_add_right, inner_smul_right]
    rw [hsym (p + q) ψ₁.1 (fockH ψ₂.1), fockH_symm ψ₁.1 ((fockX ^ (p + q)) ψ₂.1),
      hsym (p - 1) ψ₁.1 ((fockX ^ (q - 1)) ψ₂.1)]
  res := fockRes
  res_mem_DomH _ _ _ := trivial
  res_ortho_g ω _ v := by
    rw [inner_ket_left]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single n c =>
      have hn : Finsupp.single n c = c • ket n := by simp [ket]
      rw [hn, map_smul, fockRes_ket]
      cases n with
      | zero => simp
      | succ n' => simp [ket]
  H_res ω hω v := by
    change fockH (fockRes ω v) - (ω : ℂ) • fockRes ω v = v - ⟪ket 0, v⟫_ℂ • ket 0
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, smul_add, inner_add_right, add_smul]
      calc (fockH (fockRes ω a) + fockH (fockRes ω b)) -
            ((ω : ℂ) • fockRes ω a + (ω : ℂ) • fockRes ω b)
          = (fockH (fockRes ω a) - (ω : ℂ) • fockRes ω a) +
            (fockH (fockRes ω b) - (ω : ℂ) • fockRes ω b) := by abel
        _ = (a - ⟪ket 0, a⟫_ℂ • ket 0) + (b - ⟪ket 0, b⟫_ℂ • ket 0) := by rw [ha, hb]
        _ = a + b - (⟪ket 0, a⟫_ℂ • ket 0 + ⟪ket 0, b⟫_ℂ • ket 0) := by abel
    | single n c =>
      have hn : Finsupp.single n c = c • ket n := by simp [ket]
      rw [hn, map_smul, map_smul, fockRes_ket, inner_smul_right, inner_ket_ket]
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, map_smul, fockH_ket, smul_smul, zero_smul,
          mul_zero, sub_zero, Nat.zero_ne_add_one]
        have hne : ((n' + 1 : ℕ) : ℝ) - ω ≠ 0 := by
          have h1 : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n')
          linarith [(abs_lt.mp hω).2]
        have hneC : (((n' + 1 : ℕ) : ℂ) - (ω : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr hne
        rw [← sub_smul]
        congr 1
        have hrew : ((1 / (((n' + 1 : ℕ) : ℝ) - ω) : ℝ) : ℂ) =
            1 / (((n' + 1 : ℕ) : ℂ) - (ω : ℂ)) := by
          push_cast; rfl
        rw [hrew]
        field_simp [hneC]
  res_symm ω _ u v := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single m c =>
      have hm : Finsupp.single m c = c • ket m := by simp [ket]
      rw [hm, map_smul, inner_smul_left, inner_smul_left]
      congr 1
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, inner_add_right, ha, hb]
      | single n d =>
        have hn : Finsupp.single n d = d • ket n := by simp [ket]
        rw [hn, map_smul, inner_smul_right, inner_smul_right, fockRes_ket, fockRes_ket]
        cases m with
        | zero =>
          cases n with
          | zero => simp
          | succ n' => simp [inner_smul_right, inner_ket_ket]
        | succ m' =>
          cases n with
          | zero => simp [inner_smul_left, inner_ket_ket]
          | succ n' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, inner_smul_left, inner_smul_right,
              Complex.conj_ofReal, inner_ket_ket]
            split_ifs with h
            · have hmn : m' = n' := by omega
              subst hmn; rfl
            · simp

lemma harmonicSystem_witness :
    Infinite harmonicSystem.V ∧
    harmonicSystem.m = 1 / 2 ∧
    harmonicSystem.t = 1 / 2 ∧
    harmonicSystem.l = 1 / 2 ∧
    harmonicSystem.betaInt = 0 ∧
    harmonicSystem.gammaInt = 0 ∧
    ∀ ω : ℝ, |ω| < 1 → harmonicSystem.alphaDyn ω = 1 / (1 - ω ^ 2) := by
  have hx : (harmonicSystem.x : Fock) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1 := by
    change fockX (ket 0) = _
    rw [fockX_ket]; simp
  have hyOmega : ∀ ω : ℝ, (harmonicSystem.yOmega ω : Fock) =
      (((1 / (1 - ω) : ℝ) * Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1 := by
    intro ω
    change fockRes ω (harmonicSystem.x : Fock) = _
    rw [hx, map_smul, fockRes_ket]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, smul_smul]
    push_cast; ring_nf
  have hy : (harmonicSystem.y : Fock) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1 := by
    change (harmonicSystem.yOmega 0 : Fock) = _
    rw [hyOmega 0]
    congr 1; norm_num
  have hXket1 : fockX (ket 1) =
      ((Real.sqrt 1 : ℝ) : ℂ) • ket 2 + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 0 := by
    rw [fockX_ket]; norm_num
  have hu : (harmonicSystem.u : Fock) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 2 := by
    change fockX (harmonicSystem.y : Fock) - ⟪ket 0, fockX (harmonicSystem.y : Fock)⟫_ℂ • ket 0 = _
    rw [hy, map_smul, hXket1, Real.sqrt_one, smul_add, smul_smul, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_ket_ket, inner_ket_ket]
    simp [smul_smul]
  have hRu : (harmonicSystem.R harmonicSystem.u : Fock) =
      (((1 / 2 : ℝ) * Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 2 := by
    change fockRes 0 (harmonicSystem.u : Fock) = _
    rw [hu, map_smul, fockRes_ket]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, sub_zero, smul_smul]
    push_cast; ring_nf
  have hm : harmonicSystem.m = 1 / 2 := by
    rw [AdmissibleFormSystem.m, hx]
    change ‖((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1‖ ^ 2 = 1 / 2
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_ket, mul_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hl : harmonicSystem.l = 1 / 2 := by
    rw [AdmissibleFormSystem.l, hy]
    change ‖((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1‖ ^ 2 = 1 / 2
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_ket, mul_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have ht : harmonicSystem.t = 1 / 2 := by
    rw [AdmissibleFormSystem.t, hx, hy]
    change (⟪((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1, ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1⟫_ℂ).re = 1 / 2
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_ket_ket]
    simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbeta : harmonicSystem.betaInt = 0 := by
    have hraw : harmonicSystem.betaRaw = 0 := by
      rw [AdmissibleFormSystem.betaRaw, hy]
      change (⟪((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1,
        fockX (((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1)⟫_ℂ).re = 0
      rw [map_smul, hXket1, smul_add, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_right,
        inner_ket_ket, inner_ket_ket]
      simp
    rw [AdmissibleFormSystem.betaInt, hraw, mul_zero]
  have hgamma : harmonicSystem.gammaInt = 0 := by
    rw [AdmissibleFormSystem.gammaInt, hRu, hu, ht, hl]
    change (⟪((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 2,
      (((1 / 2 : ℝ) * Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 2⟫_ℂ).re - (1 / 2) * (1 / 2) = 0
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_ket_ket]
    simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq : Real.sqrt (1 / 2) * (1 / 2 * Real.sqrt (1 / 2)) = 1 / 4 := by
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
    rw [hsq]; norm_num
  have hinf : Infinite harmonicSystem.V :=
    Infinite.of_injective (ket : ℕ → Fock) fun m n h => by
      have := congrArg (fun f : Fock => f m) h
      simp only [ket, Finsupp.single_apply, ↓reduceIte] at this
      by_contra hne
      have hne' : n ≠ m := Ne.symm hne
      simp only [hne', ↓reduceIte] at this
      exact one_ne_zero this
  refine ⟨hinf, hm, ht, hl, hbeta, hgamma, ?_⟩
  intro ω hω
  rw [AdmissibleFormSystem.alphaDyn, hx, hyOmega ω, hyOmega (-ω)]
  change (⟪((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1,
    (((1 / (1 - ω) : ℝ) * Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1 +
    (((1 / (1 - -ω) : ℝ) * Real.sqrt (1 / 2) : ℝ) : ℂ) • ket 1⟫_ℂ).re = 1 / (1 - ω ^ 2)
  rw [inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_ket_ket]
  simp only [↓reduceIte, mul_one, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hne1 : 1 - ω ≠ 0 := by linarith [(abs_lt.mp hω).2]
  have hne2 : 1 + ω ≠ 0 := by linarith [(abs_lt.mp hω).1]
  have hrew1 : Real.sqrt (1 / 2) * (1 / (1 - ω) * Real.sqrt (1 / 2)) = (1 / 2) / (1 - ω) := by
    calc _ = (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) / (1 - ω) := by ring
      _ = (1 / 2) / (1 - ω) := by rw [hsq]
  have hrew2 : Real.sqrt (1 / 2) * (1 / (1 - -ω) * Real.sqrt (1 / 2)) = (1 / 2) / (1 + ω) := by
    calc _ = (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) / (1 + ω) := by ring
      _ = (1 / 2) / (1 + ω) := by rw [hsq]
  have hne3 : 1 - ω ^ 2 ≠ 0 := by
    have : 1 - ω ^ 2 = (1 - ω) * (1 + ω) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  rw [hrew1, hrew2]
  field_simp [hne1, hne2, hne3]
  ring

end HarmonicWitness

/-- Non-Vacuity Witness (Infinite-Dimensional Quantum Harmonic Oscillator in `𝒜`). -/
theorem nv_harmonic_oscillator_admissible_witness :
    ∃ S : AdmissibleFormSystem,
      Infinite S.V ∧
      S.m = 1 / 2 ∧
      S.t = 1 / 2 ∧
      S.l = 1 / 2 ∧
      S.betaInt = 0 ∧
      S.gammaInt = 0 ∧
      ∀ ω : ℝ, |ω| < 1 → S.alphaDyn ω = 1 / (1 - ω ^ 2) :=
  ⟨HarmonicWitness.harmonicSystem, HarmonicWitness.harmonicSystem_witness⟩

end KuzykLimits
