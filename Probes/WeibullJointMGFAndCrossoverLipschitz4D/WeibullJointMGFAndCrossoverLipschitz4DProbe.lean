/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

set_option autoImplicit false

namespace Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

private lemma measurable_plaquetteHolonomy4D_su2 (p : Plaquette4D (cube4 2)) :
    Measurable (fun U : Link4D (cube4 2) → SU2Group ↦ plaquetteHolonomy4D U p) :=
  (((measurable_pi_apply (p.1, p.2.1.1)).mul
      (measurable_pi_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (measurable_pi_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (measurable_pi_apply (p.1, p.2.1.2)).inv

/-- Positive probe 1 (`WJMC1` concrete zero-open-hypothesis instantiation on `SU2Group` plaquette
    holonomies under `linkHaar4D SU2Group (cube4 2)`). -/
theorem probe_wjmc1_su2_linkHaar4D_plaquette_product_moment
    {k : ℕ} (p : Fin k → Plaquette4D (cube4 2)) :
    let X : Fin k → (Link4D (cube4 2) → SU2Group) → ℝ :=
      fun i U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (p i))
    let K_prod : ℝ :=
      ∏ _i : Fin k, ((2 : ℝ) * Real.exp 1 * ((2 : ℕ) : ℝ) ^ (2 : ℕ)) * ((1 : ℝ)⁻¹) ^ (4 * 2)
    (∫ U, (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        (fun U ↦ ∏ i : Fin k, |X i U|) U ∂linkHaar4D SU2Group (cube4 2) ≤ K_prod) ∧
    (∫ U, (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        (fun U ↦ ∏ i : Fin k, |X i U|) U ∂linkHaar4D SU2Group (cube4 2) ≤
      K_prod * (Nat.factorial k : ℝ) ^ 2) := by
  intro X K_prod
  have hX_meas : ∀ i : Fin k, Measurable (X i) := fun i ↦
    (continuous_charPlaq SU2Group su2FundRep).measurable.comp
      (measurable_plaquetteHolonomy4D_su2 (p i))
  have hmaj : ∀ (i : Fin k) (U : Link4D (cube4 2) → SU2Group), U ∈ Set.univ →
      |X i U| ≤ (2 : ℝ) * (((1 : ℕ) : ℝ)⁻¹) ^ (4 * 2) * (1 : ℝ) ^ (2 : ℕ) := by
    intro i U _
    have hdim := abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy4D U (p i))
    norm_num at hdim ⊢
    exact hdim
  have hexp_int : Integrable
      (fun U : Link4D (cube4 2) → SU2Group ↦
        (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
          (fun _ ↦ Real.exp (∑ _i : Fin k, (1 : ℝ))) U)
      (linkHaar4D SU2Group (cube4 2)) := by
    simp only [Set.indicator_univ]
    exact integrable_const _
  have hexp_le :
      (∫ U : Link4D (cube4 2) → SU2Group,
        (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
          (fun _ ↦ Real.exp (∑ _i : Fin k, (1 : ℝ))) U
        ∂linkHaar4D SU2Group (cube4 2)) ≤ (Real.exp 1) ^ k := by
    simp only [Set.indicator_univ, integral_const, probReal_univ, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_nat_mul]
    exact le_rfl
  have hres := joint_weibull_mgf_product_moment_le
    (linkHaar4D SU2Group (cube4 2)) Set.univ MeasurableSet.univ (k := k) (R := 1)
    (fun _ ↦ 2) (fun _ ↦ (2 : ℝ)) (fun _ ↦ by norm_num) (M_mgf := Real.exp 1)
    (Real.exp_pos 1).le X (fun _ _ ↦ (1 : ℝ)) hX_meas (fun _ _ _ ↦ zero_le_one)
    hmaj hexp_int hexp_le
  rw [Nat.cast_one] at hres
  exact hres

/-- Positive probe 2 (`WJMC2` super-Gaussian divergence at `L = 2`). -/
theorem probe_wjmc2_higherPower_L2
    {lam c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀) (M : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      M < lam * (c₀ * (R : ℝ)) ^ (2 * 2) - (c₀ * (R : ℝ)) ^ 2 / 2 :=
  higherPower_linearMGF_exponent_unbounded (L := 2) (by decide) hlam hc₀ M

/-- Positive probe 3 (`WJMC3` Stein-BEL Cauchy–Schwarz and `DCHB` UV stiffness drop). -/
theorem probe_wjmc3_stein_bel_and_dchb
    {κ E_U Var_J E_num E_Q β L c_af C_1L C_curv κ_actual U_1L E_uHS : ℝ}
    (hbel : κ ≤ E_U - Var_J) (hQ_pos : 0 < E_Q) (hcs : E_num ^ 2 ≤ Var_J * E_Q)
    (hβ_pos : 0 < β) (hL_ge2 : (2 : ℝ) ≤ L) (hc_af : 0 < c_af) (hC_curv : 0 ≤ C_curv)
    (hbel2 : κ_actual ≤ E_uHS) (h1L : U_1L ≤ β / 4 - c_af * Real.log L + C_1L)
    (hcurv : |E_uHS - U_1L| ≤ C_curv / Real.sqrt β)
    (hL_large : C_1L + 1 ≤ (c_af / 2) * Real.log L)
    (hβ_uv : (2 * C_curv / ((c_af / 2) * Real.log L)) ^ 2 ≤ β) :
    κ ≤ E_U - E_num ^ 2 / E_Q ∧ κ_actual ≤ β / 4 - ((c_af / 4) * Real.log L + 1) :=
  ⟨stein_bel_cauchySchwarz_stiffness_upper hbel hQ_pos hcs,
    dchb_uv_stiffness_drop_of_gd2_quadDeficit_and_chebBound hβ_pos hL_ge2 hc_af hC_curv
      hbel2 h1L hcurv hL_large hβ_uv⟩

/-- Positive probe 4 (`WJMC4` uniform step drop and finite-step Lipschitz crossover crossing). -/
theorem probe_wjmc4_uniform_and_crossing
    {β_gkpd β_UV δ_uv δ_win L_fib η_grid : ℝ} {n : ℕ} (pts : Fin n → ℝ)
    (β_next : ℝ → ℝ)
    (hδ_uv : 0 < δ_uv) (hδ_win : 0 < δ_win) (hL_nn : 0 ≤ L_fib)
    (huv_drop : ∀ ⦃β : ℝ⦄, β_UV ≤ β → β_next β ≤ β - δ_uv)
    (hlip : ∀ ⦃b₁ b₂ : ℝ⦄, b₁ ∈ Set.Icc β_gkpd β_UV → b₂ ∈ Set.Icc β_gkpd β_UV →
      |β_next b₁ - β_next b₂| ≤ L_fib * |b₁ - b₂|)
    (hcov : ∀ β ∈ Set.Icc β_gkpd β_UV, ∃ i : Fin n, |β - pts i| ≤ η_grid)
    (hpts_mem : ∀ i : Fin n, pts i ∈ Set.Icc β_gkpd β_UV)
    (hpts_drop : ∀ i : Fin n, β_next (pts i) ≤ pts i - δ_win)
    (hgrid_fine : (1 + L_fib) * η_grid ≤ δ_win / 2)
    (β_bare : ℝ) :
    (0 < min δ_uv (δ_win / 2) ∧ ∀ ⦃β : ℝ⦄, β_gkpd ≤ β → β_next β ≤ β - min δ_uv (δ_win / 2)) ∧
    ∃ k : ℕ, (β_next^[k] β_bare) < β_gkpd :=
  ⟨uniform_step_drop_of_uv_and_lipschitzGrid pts β_next hδ_uv hδ_win hL_nn
      huv_drop hlip hcov hpts_mem hpts_drop hgrid_fine,
    unboundedCold_crossing_of_uvStep_and_lipschitzGrid pts β_next hδ_uv hδ_win hL_nn
      huv_drop hlip hcov hpts_mem hpts_drop hgrid_fine β_bare⟩

end Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D
