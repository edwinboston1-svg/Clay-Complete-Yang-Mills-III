/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellAffineLSISubGamma4D

/-!
# Positive Probe for `Aperanton.CurvedShellAffineLSISubGamma4D`

Exercises every exported theorem (`CSALS1a`–`CSALS5b`) at full polymorphic and concrete
instantiations.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4DProbe

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CurvedShellAffineLSISubGamma4D

noncomputable section

/-- Exercises `CSALS1a`, `CSALS1b`, and `CSALS1c`. -/
theorem p1_signed_tilt_cov
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (u b₁ s : ℝ) :
    u ≤ u * Real.exp u ∧
    0 ≤ s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) ∧
    b₁ * s ^ 2 * (∫ x, X x * Real.exp (s * X x) ∂μ_f) ≤
      |b₁| * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f) :=
  ⟨mul_le_mul_exp_self u,
    mgf_tilt_cov_mul_nonneg μ_f hX_m hX_b hmean s,
    signed_linear_tilt_le_abs_mul μ_f hX_m hX_b hmean b₁ s⟩

/-- Exercises `CSALS2` (`affine_carre_du_champ_lsi_subgamma_mgf_le`). -/
theorem p2_affine_lsi_subgamma
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X κ_lsi σ₀_sq b₁ : ℝ} (hκ : 0 < κ_lsi)
    (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_aff : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      (s ^ 2 / (2 * κ_lsi)) * ∫ x, (σ₀_sq + b₁ * X x) * Real.exp (s * X x) ∂μ_f)
    {t : ℝ} (hθt : (|b₁| / (2 * κ_lsi)) * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤
      Real.exp (((σ₀_sq / (2 * κ_lsi)) * t ^ 2) / (1 - (|b₁| / (2 * κ_lsi)) * |t|)) :=
  affine_carre_du_champ_lsi_subgamma_mgf_le μ_f hX_m hκ hX_b hX_mean hlsi_aff hθt
where
  hX_mean := hmean

/-- Exercises `CSALS3a` and `CSALS3b`. -/
theorem p3_deficit_bounds_and_increment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_abs : ∀ u : G, |s u| ≤ s 1) (hs1_pos : 0 < s 1)
    (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ) (z : Site4D (cube4 M))
    (U W : Link4D (cube4 M) → G) :
    (0 ≤ 1 - plaqCubeCellField s z U ∧ 1 - plaqCubeCellField s z U ≤ 2) ∧
    (ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U =
      1 - ballCondExpect G s β M r z (plaqCubeCellField s z) U ∧
      0 ≤ ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U ∧
      ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U ≤ 2) ∧
    (ballCondExpect G s β M r z (plaqCubeCellField s z) U -
      ballCondExpect G s β M (r + 1) z (plaqCubeCellField s z) W =
        ballCondExpect G s β M (r + 1) z (fun U' ↦ 1 - plaqCubeCellField s z U') W -
          ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U) :=
  ballCondExpect_plaqCubeCellField_deficit_bounds_and_increment G hs hs_abs hs1_pos β r z U W

/-- Exercises `CSALS4a`, `CSALS5a`, and `CSALS5b`. -/
theorem p4_curved_fibre_and_fourD_telescoping
    {R : ℕ} (hR : 1 ≤ R) (N_shells : ℕ) :
    (R : ℝ) ^ 8 * ∑ k ∈ Finset.range N_shells, (1 / ((R + k : ℝ)) ^ 9) ≤ 9 / 8 ∧
    ∃ β_pv : ℝ, 1 ≤ β_pv := by
  obtain ⟨β_pv, hβ1, _⟩ :=
    fourD_shell_bernstein_pole_and_cumulant_sum_le
      (C_pole := 1) (C_var := 1) (c_mgf := 1) zero_le_one zero_le_one zero_le_one
  exact ⟨fourD_shell_inv_pow_nine_sum_le_nine_eighths hR N_shells, β_pv, hβ1⟩

end

end Aperanton.CurvedShellAffineLSISubGamma4DProbe
