/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Known-Answer Probe for `Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D` (`UNCS1`–`UNCS5`)
-/

set_option autoImplicit false

namespace UVNonAbelianCumulantSeparationAndLogWeld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVOctaveScales4D Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

/-- `K1`: Free-Gaussian 1D linear field has `gaussFullCumulant4 = 0` and any `|κ₄| ≥ 1` law
    is separated from all multidimensional Gaussian linear fields (`UNCS1`). -/
theorem k1_free_gauss_linear_cumulant4_and_separation
    {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    gaussFullCumulant4 Q (fun r v ↦ dotProduct (ℓ r) v) = 0 ∧
    ¬ ((0 : ℝ) = gaussFullExpect Q (fun v ↦ ∏ r : Fin 4, dotProduct (ℓ r) v) ∧
      ∀ i j : Fin 4,
        (1 : ℝ) = gaussFullExpect Q (fun v ↦ dotProduct (ℓ i) v * dotProduct (ℓ j) v)) := by
  classical
  refine ⟨multidim_gauss_linear_cumulant4_eq_zero Q hQ hc hcoerc ℓ, ?_⟩
  exact nonGaussian_separation_of_abs_cumulant4_pos (m₄ := 0) (m₂ := fun _ _ ↦ 1) (δ := 1)
    zero_lt_one (by norm_num) Q hQ hc hcoerc ℓ

/-- `K2`: Unconditional O'Neill curvature lower bound `K_M ≥ (3 / 64) ‖v‖_F²` and `‖M_FP‖ ≤ 16`
    on `SU2Group` (`UNCS2`). -/
theorem k2_su2_oneill_laplacian_and_curvature_lower_bound
    (U : Link4D (cube4 2) → SU2Group)
    (v ζ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hlap : oneillCovLap4D su2FundRep U ζ = v) :
    (∑ x : Site4D (cube4 2), frobInner (ζ x) (oneillCovLap4D su2FundRep U ζ x)) ≤
      16 * ∑ x : Site4D (cube4 2), frobNorm (ζ x) ^ 2 ∧
    (3 / 64 : ℝ) * (∑ x : Site4D (cube4 2), frobNorm (v x) ^ 2) ≤ oneillCurvForm4D v ζ :=
  ⟨(oneillCovLap4D_quadForm_eq_and_le_sixteen su2FundRep U ζ ζ).2.2.2,
    oneillCurvForm4D_ge_three_div_64_of_lap_eq su2FundRep U v ζ hlap⟩

/-- `K3`: Contractible axial comb preserves `plaqCubeCellField` and bounds interior link
    Frobenius squares on `SU2Group` (`UNCS3`). -/
theorem k3_su2_contractible_axial_gauge_smallField_ball
    (M R_b : ℕ) [NeZero M] (hRM : R_b + 1 < M)
    (U : Link4D (cube4 M) → SU2Group) (z₀ x : Site4D (cube4 M))
    (hx : ∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_b) (μ : Fin 4)
    {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (hplaq : ∀ p ∈ boxPlaqs4D M R_b z₀,
      ((2 : ℝ) - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ≤ ε_p) :
    plaqCubeCellField su2GaugeCarrier.wilsonPlaq x (boxAxialGauge4D U z₀) =
      plaqCubeCellField su2GaugeCarrier.wilsonPlaq x U ∧
    frobNorm (su2FundRep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
      36 * (R_b : ℝ) * ((R_b : ℝ) + 1) ^ 4 * ε_p :=
  ⟨(plaqCubeCellField_boxAxialGauge4D_eq_and_frob_le hRM su2FundRep
      su2GaugeCarrier.wilsonPlaq_conj 1 U z₀).1 x,
    boxAxialGauge4D_smallField_frob_ball_of_plaq_bound hRM su2FundRep U z₀ hε hplaq x μ hx⟩

/-- `K4`: Logarithmic-rate `α = 7 / 11` Weyl exponent decay and `hrot` bridge (`UNCS4`). -/
theorem k4_weyl_seven_elevenths_log_spacing_decay
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-(7 / 11 : ℝ)))
      atTop (𝓝 0) :=
  tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow hℓ (M₀ := M₀) (α := 7 / 11) (by norm_num)

/-- `K5`: Two-sided `SU(2)` vs `U(1)` and free-Gaussian controls + home exports (`UNCS5`). -/
theorem k5_foils_and_home_exports :
    gaussFullCumulant4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ v ↦ dotProduct (fun _ ↦ 1) v) = 0 ∧
    matCommC su2PauliI3 su2PauliI3 = 0 ∧
    matCommC su2PauliI1 su2PauliI2 ≠ 0 ∧
    (∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ), matCommC A B = A * B - B * A) := by
  have hf := nonAbelian_vs_abelian_and_gaussian_cumulant_separation_foils
  exact ⟨hf.1, hf.2.2.2.1, hf.2.2.2.2.2,
    stage5_nonAbelian_cumulant_separation_home_exports.{0}.1⟩

end

#print axioms k1_free_gauss_linear_cumulant4_and_separation
#print axioms k2_su2_oneill_laplacian_and_curvature_lower_bound
#print axioms k3_su2_contractible_axial_gauge_smallField_ball
#print axioms k4_weyl_seven_elevenths_log_spacing_decay
#print axioms k5_foils_and_home_exports

end UVNonAbelianCumulantSeparationAndLogWeld4DProbe
