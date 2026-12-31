/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

/-!
# Positive KATs & Axiom Audit for `SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D`
-/

set_option autoImplicit false

namespace Aperanton.SingleBlockStepChartConditionalLawProbe

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

/-- `K1`: Concrete `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`) instantiation across all
    dyadic torus block steps `Nc = cube4 N, Nf = cube4 (2 * N)` and all `a β : ℝ`: exact one-step
    conditional chart factorization of `ymExpect4D` on `nonTreeChartEvent4D` into
    `coarseGibbsMean4D` over `V` of `P_fluct(G_chart | V) * boxProbExpect ...`. -/
theorem kat1_su2_ymExpect4D_chartEvent_eq_coarseGibbsMean_boxProbExpect
    (N : ℕ) [NeZero N] [NeZero (2 * N)] (a β r_sf : ℝ)
    (W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf <
      haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
    let D := blockFibreDim L (cube4 N) (cube4 (2 * N))
    ymExpect4D SU2Group L.carrier.wilsonPlaq β (cube4 (2 * N))
        (G_chart.indicator fun _ ↦ (1 : ℝ)) =
      coarseGibbsMean4D SU2Group (Nf := cube4 (2 * N)) (Nc := cube4 N) L.carrier.wilsonPlaq a β
        (fun V ↦
          condFluctExpect SU2Group (Nf := cube4 (2 * N)) (Nc := cube4 N) L.carrier.wilsonPlaq a β
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
            boxProbExpect D (-r_sf) r_sf
              (stapledChartNegLogDensity L (cube4 N) (cube4 (2 * N)) a β W_bg V)
              (fun _ ↦ (1 : ℝ))) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  exact ((condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf a β W_bg
    hr_pos hr_lt).2.2.2 (F_H := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl)).2.1

/-- `K2`: Concrete `SU2Group` sharpness-zero (`a = 0`, Root 819 / Root 827 `CTOB1` bed) check:
    `stapledChartNegLogDensity` at `a = 0` equals Root 841's `curvedBlockFibreNegLogDensity` at
    `a = 0` for every coarse configuration `V`, and `ymExpect4D` on `nonTreeChartEvent4D` decouples
    into `P(G_chart) * curvedBlockFibreExpect`. -/
theorem kat2_su2_zero_sharpness_coincidence_and_decoupling
    (N : ℕ) [NeZero N] [NeZero (2 * N)] (β r_sf : ℝ)
    (W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group)
    (V : Link4D (cube4 N) → SU2Group)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf <
      haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
    let V_bg := nonTreeBgToGroupField L W_bg
    stapledChartNegLogDensity L (cube4 N) (cube4 (2 * N)) 0 β W_bg V =
      curvedBlockFibreNegLogDensity L (cube4 N) (cube4 (2 * N)) 0 β V_bg (fun _ ↦ 0) ∧
    ymExpect4D SU2Group L.carrier.wilsonPlaq β (cube4 (2 * N))
        (G_chart.indicator fun _ ↦ (1 : ℝ)) =
      ymExpect4D SU2Group L.carrier.wilsonPlaq β (cube4 (2 * N))
          (G_chart.indicator fun _ ↦ (1 : ℝ)) *
        curvedBlockFibreExpect L (cube4 N) (cube4 (2 * N)) 0 β r_sf V_bg (fun _ ↦ 0)
          (fun _ ↦ (1 : ℝ)) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  refine ⟨stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity L
    (cube4 N) (cube4 (2 * N)) β W_bg V, ?_⟩
  exact (ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect L hNf β W_bg
    hr_pos hr_lt).2 (F_H := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl)

/-- `K3`: Concrete `SU2Group` `β = 0` unconditional `ymExpect4D` sub-Gaussian plaquette-dipole MGF
    bound on `nonTreeChartEvent4D` around **any** non-tree background `W_bg`. -/
theorem kat3_su2_zero_beta_ymExpect4D_chartEvent_dipole_mgf
    (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 44 ∧
      ∀ {r_sf : ℝ} (W_bg : NonTreeLink4D (cube4 N) (cube4 (2 * N)) → SU2Group)
        (W_p : Plaquette4D (cube4 (2 * N)) → ℝ),
        0 < r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let V_bg := nonTreeBgToGroupField L W_bg
        let E_chart := curvedBlockFibreExpect L (cube4 N) (cube4 (2 * N)) 0 0 r_sf V_bg
          (fun _ ↦ 0)
          (curvedBlockFibrePlaqDipole L (cube4 N) (cube4 (2 * N)) V_bg W_p (fun _ _ ↦ 0))
        ∀ t : ℝ,
          ymExpect4D SU2Group L.carrier.wilsonPlaq 0 (cube4 (2 * N))
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p (fun _ _ ↦ 0) U - E_chart))) ≤
            Real.exp ((18432 * (∑ p : Plaquette4D (cube4 (2 * N)), (W_p p) ^ 2) /
              killingRatio L) * t ^ 2) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hNf : ∀ μ : Fin 4, cube4 (2 * N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  obtain ⟨r_0, hr_pos, _, hr_44, hthm⟩ :=
    ymExpect4D_zero_beta_chartEvent_plaqDipole_subgaussian_mgf L
  refine ⟨r_0, hr_pos, hr_44, fun {r_sf} W_bg W_p hrsf hrm ↦ ?_⟩
  have hlip0 : ∀ (_p : Plaquette4D (cube4 (2 * N))) (u v : carrierRange L),
      |(0 : ℝ) - 0| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    rw [sub_self, abs_zero]; exact frobNorm_nonneg _
  exact (hthm hNf W_bg W_p (fun _ _ ↦ 0) hrsf hrm (fun _ _ _ ↦ rfl) hlip0).2


end Aperanton.SingleBlockStepChartConditionalLawProbe
