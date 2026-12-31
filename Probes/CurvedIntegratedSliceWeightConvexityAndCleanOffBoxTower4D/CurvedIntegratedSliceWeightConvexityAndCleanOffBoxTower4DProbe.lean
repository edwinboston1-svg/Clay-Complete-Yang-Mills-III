/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D

/-
Positive KATs and Axiom Probe for
CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
-/

set_option autoImplicit false

namespace Aperanton.CurvedIntegratedSliceWeightProbe

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D

/-- `K1`: Across `r = 2` (`ScaleTower4D SU2Group Nc 3`), top-step collapse of the constant
    observable `9` evaluates identically to `9`, and `SU(2)` tilt radius at `a_ker = 1 / 10 ^ 19`
    is strictly positive. -/
theorem kat1_topStep_const_and_su2_tiltRadius_pos
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (aSeq : ℕ → ℝ) (β₀ : ℝ) :
    let L := su2IsCompactConnectedSimpleLieGroup;
    iterTowerExpect4D SU2Group L.carrier.wilsonPlaq aSeq β₀ Nc (2 + 1)
        (fun tr ↦ (Set.univ : Set (ScaleTower4D SU2Group (scaleBox4D 2 Nc) 1)).indicator
          (fun _ ↦ (9 : ℝ)) (topStepPairOfTower 2 tr)) = 9 ∧
    0 < tiltRadius4D L (1 / 10 ^ 19) := by
  intro L
  have hs := L.carrier.continuous_wilsonPlaq
  have hcol := iterTowerExpect4D_topStep_indicator_eq SU2Group hs aSeq β₀ Nc 2
    MeasurableSet.univ (F := fun _ ↦ (9 : ℝ)) continuous_const
  refine ⟨?_, tiltRadius4D_pos L (by norm_num)⟩
  rw [hcol]
  have h1 : (Set.univ : Set (ScaleTower4D SU2Group (scaleBox4D 2 Nc) 1)).indicator
      (fun _ ↦ (9 : ℝ)) = fun tr ↦
      (Set.univ : Set (Link4D (scaleBox4D 1 (scaleBox4D 2 Nc)) → SU2Group)).indicator
        (fun _ ↦ (9 : ℝ)) (towerTopConfig 1 tr) := by
    funext tr; simp only [Set.indicator_univ]
  rw [h1, iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D SU2Group hs (fun _ ↦ aSeq 2) β₀
    (scaleBox4D 2 Nc) 1 MeasurableSet.univ continuous_const]
  simp only [Set.indicator_univ]
  exact ymExpect4D_const hs β₀ 9

/-- `K2`: Degenerate zero-tilt check (`δw = 0`, `η = 0`) and partition-of-unity sum
    `regChartBoxWeight + regOffChartRatio = 1` on `SU(2)`. -/
theorem kat2_chartBox_plus_offChart_and_zero_tilt
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (Vc : Link4D Nc → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf <
      haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
    (x_Λ : Fin (regBlockFibreDim su2IsCompactConnectedSimpleLieGroup hNf Λ) → ℝ) :
    let L := su2IsCompactConnectedSimpleLieGroup;
    regChartBoxWeight L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out +
      regOffChartRatio L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out = 1 ∧
    regPlaqTiltPickup L hNf Λ 2 (fun _ ↦ 0) W_bg_Λ W_out x_Λ = 0 ∧
    regTiltedStapledChartNegLogDensity L hNf Λ 1 2 (fun _ ↦ 0) W_bg_Λ W_out Vc x_Λ =
      regStapledChartNegLogDensity L hNf Λ 1 2 W_bg_Λ W_out Vc x_Λ := by
  intro L
  refine ⟨(regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ 1 2 W_bg_Λ hr_pos hr_lt
      Vc W_out).2.2, ?_, ?_⟩
  · unfold regPlaqTiltPickup; simp
  · unfold regTiltedStapledChartNegLogDensity regPlaqTiltPickup; simp

#print axioms kat1_topStep_const_and_su2_tiltRadius_pos
#print axioms kat2_chartBox_plus_offChart_and_zero_tilt

end Aperanton.CurvedIntegratedSliceWeightProbe
