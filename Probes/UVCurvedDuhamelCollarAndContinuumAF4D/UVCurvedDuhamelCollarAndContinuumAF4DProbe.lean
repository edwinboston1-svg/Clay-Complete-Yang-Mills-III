/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

noncomputable section

/-- `k1`: Concrete `SU(2)` collar surface-area bound `(collarBoundaryPlaqs 8 1 0).card ≤ 20736`
    (`= 768 * 3³`) and exact bulk-collar-exterior Boltzmann factorization on `cube4 8`. -/
theorem k1_su2_collar_card_and_boltzmann_split
    (u_in : Subtype (ballLinkPred 8 1 0) → SU2Group)
    (W : Link4D (cube4 8) → SU2Group) :
    (collarBoundaryPlaqs 8 1 0).card ≤ 20736 ∧
    wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1
        (patchBallLinks 8 1 0 u_in W) =
      Real.exp (intBulkWilsonAction SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0 u_in +
          collarBoundaryWilsonAction SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0 W u_in) *
        extWilsonBoltzmann SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          1 8 1 0 W := by
  have hc := (collarBoundaryPlaqs_shell_and_card_cubic_le 8 1 0).2
  have hnum : 768 * (1 + 2) ^ 3 = 20736 := by decide
  rw [hnum] at hc
  exact ⟨hc, (wilsonBoltzmann4D_patchBallLinks_split SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0 u_in W).2.2.2⟩

/-- `k2`: Concrete `SU(2)` Duhamel collar covariance FTC identity on `ballCondExpect` (`M = 8`,
    `r = 1`, `plaqCubeCellField`). -/
theorem k2_su2_ballCondExpect_duhamel_ftc
    (W₀ W₁ : Link4D (cube4 8) → SU2Group) :
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) W₁ -
      ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) W₀ =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs 8 1 0,
        duhamelSinglePlaqCollarCov SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 8 1 0
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)
          W₀ W₁ p t :=
  (ballCondExpect_sub_eq_intervalIntegral_collarCov SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 1 8 1 le_rfl 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0)
    (fun U₁ U₂ h ↦ plaqCubeCellField_local
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 U₁ U₂ h) W₀ W₁).2.2

/-- `k3`: Concrete `HasDerivAt` and FTC on `probHaar SU2Group` with zero coupling (`A_base = 0`,
    `ΔS = 0`, `Ψ = const 5`). -/
theorem k3_duhamelGibbs_su2_haar_const :
    0 < duhamelGibbsPartition (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) 0 ∧
    HasDerivAt (duhamelGibbsExpect (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 5))
      0 0 ∧
    duhamelGibbsExpect (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 5) 0 = 5 := by
  have hd := hasDerivAt_duhamelGibbsExpect_eq_cov (probHaar SU2Group)
    (A_base := fun _ ↦ 0) (ΔS := fun _ ↦ 0) (Ψ := fun _ ↦ 5)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (B_A := 0) (B_Δ := 0) (B_Ψ := 5)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by norm_num)
  have hf := (duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils.1
    (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) 5 0 (hd.1 0).ne')
  have hderiv := hd.2.1 0
  rw [hf.2] at hderiv
  exact ⟨hd.1 0, hderiv, hf.1⟩

/-- `k4`: Concrete two-sided variance/shift pins (`1 / 4` and `0 < exp 1 / (1 + exp 1) - 1 / 2`). -/
theorem k4_foils_two_point_pins :
    ((((0 : ℝ) - 1 / 2) * (0 - 1 / 2) + (1 - 1 / 2) * (1 - 1 / 2)) / 2 = 1 / 4 ∧
      (0 : ℝ) < (Real.exp 1 / (1 + Real.exp 1)) - 1 / 2) :=
  duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils.{0}.2

end

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DProbe
