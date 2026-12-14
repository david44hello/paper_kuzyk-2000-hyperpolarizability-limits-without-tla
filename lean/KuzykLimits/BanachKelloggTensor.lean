/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import KuzykLimits.Core

/-!
# Zero-Loss Kellogg--Banach Off-Diagonal Static Tensor Bounds (Theorem 7.1)

Proves `KuzykLimits.thm_7_1_banach_kellogg_tensor_bounds`:
1. Full Kellogg--Banach polarization theorem on `EuclideanSpace ℝ (Fin d)` for all `d ≥ 1`,
   `m ≥ 1`: the multilinear operator norm of any symmetric `m`-linear form `T` on the product
   of unit spheres `(S^{d-1})^m` equals its diagonal supremum `sup_{‖u‖=1} |T(u, …, u)|`;
2. Zero-loss off-diagonal static hyperpolarizability bounds for `β` (`m = 3`) and `γ` (`m = 4`).
-/

@[expose] public section

namespace KuzykLimits

open scoped BigOperators

section Helpers

private lemma multilinear_continuous_euclidean {d m : ℕ}
    (T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ) :
    Continuous T := by
  have hexpand : ∀ u : Fin m → EuclideanSpace ℝ (Fin d),
      T u = ∑ f : Fin m → Fin d,
        (∏ i : Fin m, (u i).ofLp (f i)) * T (fun i => stdBasisVec (f i)) := by
    intro u
    have hu : ∀ i : Fin m, u i = ∑ k : Fin d, ((u i).ofLp k) • stdBasisVec k := by
      intro i
      ext k
      simp [stdBasisVec, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
    have hfun : u = fun i => ∑ k : Fin d, ((u i).ofLp k) • stdBasisVec k := funext hu
    conv_lhs => rw [hfun]
    rw [T.map_sum_finset]
    apply Finset.sum_congr rfl
    intro f _
    rw [T.map_smul_univ]
    simp [smul_eq_mul]
  have heq : (T : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun u => ∑ f : Fin m → Fin d,
        (∏ i : Fin m, (u i).ofLp (f i)) * T (fun i => stdBasisVec (f i)) :=
    funext hexpand
  rw [heq]
  apply continuous_finsetSum
  intro f _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro i _
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp (f i)) :=
    (EuclideanSpace.proj (f i)).continuous
  exact hcoord.comp (continuous_apply i)

private lemma kellogg_banach_polarization (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ)
    (hT : IsSymmetricMultilinear T)
    (M : ℝ) (hdiag : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → |T (fun _ => u)| ≤ M)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1) :
    |T u| ≤ M := by
  let E := EuclideanSpace ℝ (Fin d)
  let S_unit : Set (Fin m → E) := Set.pi Set.univ (fun _ => Metric.sphere (0 : E) 1)
  have hmem_iff : ∀ v : Fin m → E, v ∈ S_unit ↔ ∀ i, ‖v i‖ = 1 := by
    intro v
    simp [S_unit, Set.mem_pi, Metric.mem_sphere, dist_zero_right]
  have hS_compact : IsCompact S_unit :=
    isCompact_univ_pi (fun _ => isCompact_sphere (0 : E) 1)
  have hS_nonempty : S_unit.Nonempty := by
    let e0 : E := stdBasisVec ⟨0, by omega⟩
    refine ⟨fun _ => e0, (hmem_iff _).mpr (fun _ => ?_)⟩
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e0, stdBasisVec, EuclideanSpace.single, PiLp.single_apply]
    nlinarith [norm_nonneg e0]
  have hcont_absT : Continuous (fun v : Fin m → E => |T v|) :=
    continuous_abs.comp (multilinear_continuous_euclidean T)
  obtain ⟨u0, hu0_mem, hu0_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont_absT.continuousOn
  set M_max : ℝ := |T u0|
  let K : Set (Fin m → E) := {v ∈ S_unit | |T v| = M_max}
  have hK_closed : IsClosed {v : Fin m → E | |T v| = M_max} :=
    isClosed_eq hcont_absT continuous_const
  have hK_compact : IsCompact K := hS_compact.inter_right hK_closed
  have hK_nonempty : K.Nonempty := ⟨u0, hu0_mem, rfl⟩
  let Φ : (Fin m → E) → ℝ := fun v => ‖∑ i : Fin m, v i‖ ^ 2
  have hcont_Φ : Continuous Φ := by
    have hsum : Continuous (fun v : Fin m → E => ∑ i : Fin m, v i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (continuous_norm.comp hsum).pow 2
  obtain ⟨ustar, hustar_mem, hustar_max⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty hcont_Φ.continuousOn
  have hustar_unit : ∀ i, ‖ustar i‖ = 1 := (hmem_iff ustar).mp hustar_mem.1
  have hustar_val : |T ustar| = M_max := hustar_mem.2
  have hall_eq : ∀ a b : Fin m, ustar a = ustar b := by
    intro a b
    by_contra hne
    have hab : a ≠ b := fun h => hne (by rw [h])
    let upd2 : E → E → (Fin m → E) := fun x y => Function.update (Function.update ustar a x) b y
    let B : E → E → ℝ := fun x y => T (upd2 x y)
    have hupd_eq : upd2 (ustar a) (ustar b) = ustar := by
      funext c
      simp only [upd2]
      by_cases hcb : c = b
      · subst hcb; simp
      · rw [Function.update_of_ne hcb]
        by_cases hca : c = a
        · subst hca; simp
        · rw [Function.update_of_ne hca]
    have hB_symm : ∀ x y : E, B x y = B y x := by
      intro x y
      have hcomp : upd2 x y ∘ Equiv.swap a b = upd2 y x := by
        funext c
        simp only [Function.comp_apply, upd2]
        by_cases hcb : c = b
        · subst hcb
          rw [Equiv.swap_apply_right, Function.update_of_ne hab, Function.update_self,
            Function.update_self]
        · by_cases hca : c = a
          · subst hca
            rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hab,
              Function.update_self]
          · rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Function.update_of_ne hcb,
              Function.update_of_ne hca, Function.update_of_ne hcb, Function.update_of_ne hca]
      have h := hT (Equiv.swap a b) (upd2 x y)
      rw [hcomp] at h
      exact h.symm
    have hB_add_right : ∀ x y₁ y₂ : E, B x (y₁ + y₂) = B x y₁ + B x y₂ := by
      intro x y₁ y₂
      exact T.map_update_add (Function.update ustar a x) b y₁ y₂
    have hB_smul_right : ∀ (x : E) (r : ℝ) (y : E), B x (r • y) = r * B x y := by
      intro x r y
      exact T.map_update_smul (Function.update ustar a x) b r y
    have hB_add_left : ∀ x₁ x₂ y : E, B (x₁ + x₂) y = B x₁ y + B x₂ y := by
      intro x₁ x₂ y
      rw [hB_symm, hB_add_right, hB_symm y x₁, hB_symm y x₂]
    have hB_smul_left : ∀ (r : ℝ) (x y : E), B (r • x) y = r * B x y := by
      intro r x y
      rw [hB_symm, hB_smul_right, hB_symm y x]
    have hB_sub_right : ∀ x y₁ y₂ : E, B x (y₁ - y₂) = B x y₁ - B x y₂ := by
      intro x y₁ y₂
      rw [sub_eq_add_neg, hB_add_right, ← neg_one_smul ℝ y₂, hB_smul_right]
      ring
    have hupd_mem : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → upd2 x y ∈ S_unit := by
      intro x y hx hy
      rw [hmem_iff]
      intro c
      simp only [upd2]
      by_cases hcb : c = b
      · subst hcb; simp [hy]
      · rw [Function.update_of_ne hcb]
        by_cases hca : c = a
        · subst hca; simp [hx]
        · rw [Function.update_of_ne hca]; exact hustar_unit c
    have hB_le : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → |B x y| ≤ M_max := by
      intro x y hx hy
      exact hu0_max (hupd_mem x y hx hy)
    let S_rest : E := ∑ c ∈ (Finset.univ.erase b).erase a, ustar c
    have hsum_upd : ∀ x y : E, (∑ c : Fin m, upd2 x y c) = S_rest + x + y := by
      intro x y
      have hb_mem : b ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ b
      have ha_mem : a ∈ (Finset.univ : Finset (Fin m)).erase b :=
        Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ ha_mem]
      have hcb : upd2 x y b = y := by simp [upd2]
      have hca : upd2 x y a = x := by simp [upd2, hab]
      have hrest : ∑ c ∈ (Finset.univ.erase b).erase a, upd2 x y c = S_rest := by
        apply Finset.sum_congr rfl
        intro c hc
        have hca' : c ≠ a := (Finset.mem_erase.mp hc).1
        have hcb' : c ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [upd2, hca', hcb']
      rw [hcb, hca, hrest]
      abel
    have hΦ_ustar : Φ ustar = ‖S_rest + (ustar a + ustar b)‖ ^ 2 := by
      have h := hsum_upd (ustar a) (ustar b)
      rw [hupd_eq] at h
      simp only [Φ, h, add_assoc]
    have hB_ustar : |B (ustar a) (ustar b)| = M_max := by
      change |T (upd2 (ustar a) (ustar b))| = M_max
      rw [hupd_eq]
      exact hustar_val
    by_cases hsum0 : ustar a + ustar b = 0
    · -- Case 1: ustar b = -ustar a
      have hub : ustar b = -ustar a := eq_neg_of_add_eq_zero_right hsum0
      let ε : ℝ := if 0 ≤ inner ℝ S_rest (ustar a) then 1 else -1
      have hε_sq : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
      have hε_abs : |ε| = 1 := by simp only [ε]; split_ifs <;> norm_num
      let v : E := ε • ustar a
      have hv_norm : ‖v‖ = 1 := by
        simp [v, norm_smul, Real.norm_eq_abs, hε_abs, hustar_unit a]
      have hinner_nn : 0 ≤ inner ℝ S_rest v := by
        simp only [v, inner_smul_right, ε]
        split_ifs with h
        · linarith
        · linarith
      have hBvv : |B v v| = M_max := by
        have h1 : B v v = ε * (ε * B (ustar a) (ustar a)) := by
          simp only [v, hB_smul_left, hB_smul_right]
        have h2 : B (ustar a) (ustar b) = -B (ustar a) (ustar a) := by
          rw [hub, ← neg_one_smul ℝ (ustar a), hB_smul_right]
          ring
        have h3 : B v v = -B (ustar a) (ustar b) := by
          have : ε * (ε * B (ustar a) (ustar a)) = ε ^ 2 * B (ustar a) (ustar a) := by ring
          rw [h1, this, hε_sq, one_mul, h2, neg_neg]
        rw [h3, abs_neg, hB_ustar]
      have hv_memK : upd2 v v ∈ K := ⟨hupd_mem v v hv_norm hv_norm, hBvv⟩
      have hΦ_le : Φ (upd2 v v) ≤ Φ ustar := hustar_max hv_memK
      have hΦ_vv : Φ (upd2 v v) = ‖S_rest‖ ^ 2 + 4 * inner ℝ S_rest v + 4 := by
        have hsum : S_rest + v + v = S_rest + (2 : ℝ) • v := by module
        simp only [Φ, hsum_upd v v, hsum]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv_norm]
        norm_num
        ring
      rw [hΦ_ustar, hsum0, add_zero, hΦ_vv] at hΦ_le
      linarith
    · -- Case 2: ustar a + ustar b ≠ 0
      set c : ℝ := ‖ustar a + ustar b‖ / 2
      set s : ℝ := ‖ustar a - ustar b‖ / 2
      have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hsum0) two_pos
      have hs_pos : 0 < s := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) two_pos
      have hpara : ‖ustar a + ustar b‖ ^ 2 + ‖ustar a - ustar b‖ ^ 2 = 4 := by
        have h1 := norm_add_sq_real (ustar a) (ustar b)
        have h2 := norm_sub_sq_real (ustar a) (ustar b)
        rw [hustar_unit a, hustar_unit b] at h1 h2
        linarith
      have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
        have h : c ^ 2 + s ^ 2 = (‖ustar a + ustar b‖ ^ 2 + ‖ustar a - ustar b‖ ^ 2) / 4 := by
          simp only [c, s]; ring
        rw [h, hpara]
        norm_num
      have hc_lt_one : c < 1 := by nlinarith
      let v : E := (2 * c)⁻¹ • (ustar a + ustar b)
      let w : E := (2 * s)⁻¹ • (ustar a - ustar b)
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        have h2c : 2 * c = ‖ustar a + ustar b‖ := by simp only [c]; ring
        rw [h2c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsum0)]
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        have h2s : 2 * s = ‖ustar a - ustar b‖ := by simp only [s]; ring
        rw [h2s, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
      have hua_eq : ustar a = c • v + s • w := by
        have hc0 : (2 * c : ℝ) ≠ 0 := by linarith
        have hs0 : (2 * s : ℝ) ≠ 0 := by linarith
        have h1 : c • v = (1 / 2 : ℝ) • (ustar a + ustar b) := by
          simp only [v, smul_smul]
          congr 1; field_simp
        have h2 : s • w = (1 / 2 : ℝ) • (ustar a - ustar b) := by
          simp only [w, smul_smul]
          congr 1; field_simp
        rw [h1, h2]
        module
      have hub_eq : ustar b = c • v - s • w := by
        have hc0 : (2 * c : ℝ) ≠ 0 := by linarith
        have hs0 : (2 * s : ℝ) ≠ 0 := by linarith
        have h1 : c • v = (1 / 2 : ℝ) • (ustar a + ustar b) := by
          simp only [v, smul_smul]
          congr 1; field_simp
        have h2 : s • w = (1 / 2 : ℝ) • (ustar a - ustar b) := by
          simp only [w, smul_smul]
          congr 1; field_simp
        rw [h1, h2]
        module
      have hB_pol : B (ustar a) (ustar b) = c ^ 2 * B v v - s ^ 2 * B w w := by
        have hgen : ∀ x₁ x₂ : E, B (c • x₁ + s • x₂) (c • x₁ - s • x₂) =
            c ^ 2 * B x₁ x₁ - s ^ 2 * B x₂ x₂ := by
          intro x₁ x₂
          rw [hB_add_left, hB_sub_right, hB_sub_right,
            hB_smul_left, hB_smul_left, hB_smul_left, hB_smul_left,
            hB_smul_right, hB_smul_right, hB_smul_right, hB_smul_right, hB_symm x₂ x₁]
          ring
        rw [hua_eq, hub_eq]
        exact hgen v w
      have hBvv_le : |B v v| ≤ M_max := hB_le v v hv_norm hv_norm
      have hBww_le : |B w w| ≤ M_max := hB_le w w hw_norm hw_norm
      have hBvv_eq : |B v v| = M_max := by
        have htri : M_max ≤ c ^ 2 * |B v v| + s ^ 2 * |B w w| := by
          rw [← hB_ustar, hB_pol]
          have h1 := abs_sub (c ^ 2 * B v v) (s ^ 2 * B w w)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sq_nonneg s)] at h1
          exact h1
        have hs_le : s ^ 2 * |B w w| ≤ s ^ 2 * M_max :=
          mul_le_mul_of_nonneg_left hBww_le (sq_nonneg s)
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
        have hM : c ^ 2 * M_max + s ^ 2 * M_max = M_max := by
          calc
            c ^ 2 * M_max + s ^ 2 * M_max = (c ^ 2 + s ^ 2) * M_max := by ring
            _ = M_max := by rw [hcs_sq, one_mul]
        have hdiff : c ^ 2 * (M_max - |B v v|) ≤ 0 := by linarith
        have hge : M_max ≤ |B v v| := by nlinarith
        linarith
      have hBnegv_eq : |B (-v) (-v)| = M_max := by
        have h1 : B (-v) (-v) = B v v := by
          rw [← neg_one_smul ℝ v, hB_smul_left, hB_smul_right]; ring
        rw [h1, hBvv_eq]
      have hnegv_norm : ‖-v‖ = 1 := by rwa [norm_neg]
      have hv_memK : upd2 v v ∈ K := ⟨hupd_mem v v hv_norm hv_norm, hBvv_eq⟩
      have hnegv_memK : upd2 (-v) (-v) ∈ K := ⟨hupd_mem (-v) (-v) hnegv_norm hnegv_norm, hBnegv_eq⟩
      have hΦ_pos : Φ (upd2 v v) ≤ Φ ustar := hustar_max hv_memK
      have hΦ_neg : Φ (upd2 (-v) (-v)) ≤ Φ ustar := hustar_max hnegv_memK
      have hΦ_p_eq : Φ (upd2 v v) = ‖S_rest‖ ^ 2 + 4 * inner ℝ S_rest v + 4 := by
        have hsum : S_rest + v + v = S_rest + (2 : ℝ) • v := by module
        simp only [Φ, hsum_upd v v, hsum]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv_norm]
        norm_num
        ring
      have hΦ_n_eq : Φ (upd2 (-v) (-v)) = ‖S_rest‖ ^ 2 - 4 * inner ℝ S_rest v + 4 := by
        have hsum : S_rest + (-v) + (-v) = S_rest - (2 : ℝ) • v := by module
        simp only [Φ, hsum_upd (-v) (-v), hsum]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv_norm]
        norm_num
        ring
      have hΦ_u_eq : Φ ustar = ‖S_rest‖ ^ 2 + 4 * c * inner ℝ S_rest v + 4 * c ^ 2 := by
        have hsum : ustar a + ustar b = (2 * c) • v := by
          rw [hua_eq, hub_eq]; module
        rw [hΦ_ustar, hsum, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), hv_norm]
        ring
      have hcomb :
          ((1 + c) / 2) * Φ (upd2 v v) + ((1 - c) / 2) * Φ (upd2 (-v) (-v)) - Φ ustar =
          4 * (1 - c ^ 2) := by
        rw [hΦ_p_eq, hΦ_n_eq, hΦ_u_eq]
        ring
      have hle_comb :
          ((1 + c) / 2) * Φ (upd2 v v) + ((1 - c) / 2) * Φ (upd2 (-v) (-v)) ≤ Φ ustar := by
        nlinarith
      nlinarith
  let w0 : E := ustar ⟨0, by omega⟩
  have hustar_const : ustar = fun _ => w0 := funext (fun i => hall_eq i ⟨0, by omega⟩)
  have hMmax_le : M_max ≤ M := by
    rw [← hustar_val, hustar_const]
    exact hdiag w0 (hustar_unit ⟨0, by omega⟩)
  have hu_le : |T u| ≤ M_max := hu0_max ((hmem_iff u).mpr hu)
  exact le_trans hu_le hMmax_le

end Helpers

/-- Theorem 7.1 (Zero-Loss Kellogg--Banach Off-Diagonal Static Tensor Bounds):
(1) General Kellogg--Banach polarization theorem: for every `d ≥ 1`, `m ≥ 1`, and symmetric
    `m`-multilinear form `T` on `ℝ^d`, if `|T(u, …, u)| ≤ M` for all unit `u ∈ S^{d-1}`,
    then `|T(u₁, …, u_m)| ≤ M` for all unit tuples `(u₁, …, u_m) ∈ (S^{d-1})^m`;
(2) Zero-loss off-diagonal hyperpolarizability bounds: if `|β(u, u, u)| ≤ B*` and
    `-Γ₋* ≤ γ(u, u, u, u) ≤ Γ₊*` (`0 ≤ Γ₋* ≤ Γ₊*`) along every unit direction `u ∈ S^{d-1}`,
    then `|β(u₁, u₂, u₃)| ≤ B*` and `|γ(u₁, u₂, u₃, u₄)| ≤ Γ₊*` for all unit tuples. -/
theorem thm_7_1_banach_kellogg_tensor_bounds :
    (∀ (d m : ℕ), 1 ≤ d → 1 ≤ m →
      ∀ (T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ),
      IsSymmetricMultilinear T →
      ∀ M : ℝ, (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → |T (fun _ => u)| ≤ M) →
      ∀ u : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖u i‖ = 1) → |T u| ≤ M) ∧
    (∀ (d : ℕ), 1 ≤ d →
      ∀ (β : MultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin d)) ℝ)
        (γ : MultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin d)) ℝ)
        (Bstar Gminus Gplus : ℝ),
      IsSymmetricMultilinear β → IsSymmetricMultilinear γ →
      0 ≤ Gminus → Gminus ≤ Gplus →
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → |β ![u, u, u]| ≤ Bstar) →
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        -Gminus ≤ γ ![u, u, u, u] ∧ γ ![u, u, u, u] ≤ Gplus) →
      (∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin d),
        ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖u₃‖ = 1 → |β ![u₁, u₂, u₃]| ≤ Bstar) ∧
      (∀ u₁ u₂ u₃ u₄ : EuclideanSpace ℝ (Fin d),
        ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖u₃‖ = 1 → ‖u₄‖ = 1 → |γ ![u₁, u₂, u₃, u₄]| ≤ Gplus)) := by
  refine ⟨kellogg_banach_polarization, ?_⟩
  intro d hd β γ Bstar Gminus Gplus hβ hγ hGm hGmp hβ_diag hγ_diag
  constructor
  · intro u₁ u₂ u₃ h₁ h₂ h₃
    apply kellogg_banach_polarization d 3 hd (by omega) β hβ Bstar
    · intro u hu
      have hvec : (fun _ : Fin 3 => u) = ![u, u, u] := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
      exact hβ_diag u hu
    · intro i
      fin_cases i
      · exact h₁
      · exact h₂
      · exact h₃
  · intro u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄
    apply kellogg_banach_polarization d 4 hd (by omega) γ hγ Gplus
    · intro u hu
      have hvec : (fun _ : Fin 4 => u) = ![u, u, u, u] := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
      have ⟨hlo, hhi⟩ := hγ_diag u hu
      exact abs_le.mpr ⟨by linarith, hhi⟩
    · intro i
      fin_cases i
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄

end KuzykLimits
