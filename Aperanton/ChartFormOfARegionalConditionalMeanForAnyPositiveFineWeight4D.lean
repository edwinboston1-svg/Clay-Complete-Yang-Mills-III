/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

/-!
# The chart form of a conditional mean over a region for any positive fine weight

Namespace `Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The stapled kernel `stapledBlockKer` of one block step at a coarse field `Vc`, Wilson's weight
`wilsonBoltzmann4D` at a coupling `β`, the non-tree links of the blocks of a region `Λ`
(`NonTreeIn4D`, with the links outside fixed at `W_out`), the chart set `regInChartSet4D` of the
region round a background `W_bg_Λ`, the chart potential `regStapledChartNegLogDensity` of the
region and the box mean `boxProbExpect` (the identity of root 903 for the integral over the
chart set of a region); a continuous positive function `W_H` of the fine field as a further
weight.

## What it proves

1. `boxProbExpect_mul_eq_mul_boxProbExpect_sub_log`: THE TILT OF A BOX MEAN BY A POSITIVE
   WEIGHT. For continuous `P`, `w`, with `w > 0`: the box mean of `w f` under `P` is the box
   mean of `w` under `P` times the box mean of `f` under the potential `P - log w`.
2. `nonTreeIn_regInChartSet_weighted_integral_eq`: THE CHART FORM WITH A FURTHER WEIGHT. For a
   continuous positive `W_H` and a continuous `F_H` of the fine field: the integral over the
   chart set of the region of kernel times Wilson's weight times `W_H F_H` is the integral of
   kernel times Wilson's weight times `W_H` times the box mean of `F_H` at the chart field
   under the potential `regStapledChartNegLogDensity - log (W_H at the chart field)`.
3. `nonTreeIn_regInChartSet_weighted_ratio_eq`: THE CONDITIONAL MEAN ON THE CHART SET. The
   quotient of the two integrals of statement 2 is that box mean.

## The row

Root 903 turns the integral of a function over the chart set of a region, against the kernel
and WILSON's weight, into a box mean under the chart potential of the region. The weight of a
block level is not Wilson's: it is a continuous positive function of the field of the level,
and the one-step conditional law of the field of a level in a region, given the coarser field
and the links outside, is the kernel times that weight. Root 845 has the chart form for any
positive weight on the set of ALL non-tree links; no statement held it for a region. Here it
follows from root 903 at any coupling (the coupling zero leaves the kernel alone) and the tilt
of a box mean: the weight
enters the potential as `- log W_H` at the chart field. With it a two-sided ratio for flat
potentials with exponentially decaying couplings of the layers reads the one-step
conditional means of every level, once the potential `regStapledChartNegLogDensity - log W_H`
of the level, in the coordinates of the shells of an annulus, has a modulus of convexity,
couplings and force constants of that form.

## The constants at the values the hypotheses force

The three statements are identities; no constant enters. The radius `r_sf` of the chart is
below the Haar chart radius over `sqrt (blockFibreLieDim L)`, as in root 903.

## The controls

With `W_H = 1` statement 2 is root 903 (the box mean of the constant one is one and
`log 1 = 0`). With `F_H = 1` the two sides of statement 2 are equal term by term. With `β = 0`
Wilson's weight is one and the weight of the level is `W_H` alone.

## The field it works towards

The clause of the screens of the class of a level (the two-sided ratio of the one-step means of
a nonnegative function at two exteriors for the weight of every level) and through it the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end
theorems in the form of root 2374. The modulus, the couplings and the force constants of the
chart potential of a level are not supplied here.

## The names it supplies

`boxProbExpect_mul_eq_mul_boxProbExpect_sub_log`;
`nonTreeIn_regInChartSet_weighted_integral_eq`; `nonTreeIn_regInChartSet_weighted_ratio_eq`.

## The domain of the statements

Every compact connected simple Lie group in the frame of the library, every pair of boxes with
`Nf = 2 Nc`, every region, every background, every exterior and every coarse field.
-/

set_option autoImplicit false

namespace Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D

noncomputable section

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-! ## Section 1. The tilt of a box mean by a positive weight -/

/-- **(1) `boxProbExpect_mul_eq_mul_boxProbExpect_sub_log`.** THE TILT OF A BOX MEAN BY A
    POSITIVE WEIGHT. For continuous `P` and `w` with `w > 0`: the box mean of `w f` under `P` is
    the box mean of `w` under `P` times the box mean of `f` under `P - log w`. -/
theorem boxProbExpect_mul_eq_mul_boxProbExpect_sub_log {D : ℕ} {a b : ℝ} (hlt : a < b)
    {P w f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hw : Continuous w) (hw0 : ∀ x, 0 < w x) :
    boxProbExpect D a b P (fun x ↦ w x * f x) =
      boxProbExpect D a b P w * boxProbExpect D a b (fun x ↦ P x - Real.log (w x)) f := by
  have hQ : Continuous (fun x : Fin D → ℝ ↦ P x - Real.log (w x)) :=
    hP.sub (hw.log fun x ↦ (hw0 x).ne')
  have hZQ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-(P x - Real.log (w x)))) :=
    boxPartition_pos hlt hQ
  have e1 : (fun x : Fin D → ℝ ↦ Real.exp (-(P x - Real.log (w x)))) =
      fun x ↦ w x * Real.exp (-P x) := by
    funext x
    have e : -(P x - Real.log (w x)) = Real.log (w x) + -P x := by ring
    rw [e, Real.exp_add, Real.exp_log (hw0 x)]
  have e2 : (fun x : Fin D → ℝ ↦ f x * Real.exp (-(P x - Real.log (w x)))) =
      fun x ↦ w x * f x * Real.exp (-P x) := by
    funext x
    have e : -(P x - Real.log (w x)) = Real.log (w x) + -P x := by ring
    rw [e, Real.exp_add, Real.exp_log (hw0 x)]
    ring
  have hA : boxIterIntegral D a b (fun x ↦ f x * Real.exp (-(P x - Real.log (w x)))) =
      boxIterIntegral D a b (fun x ↦ w x * f x * Real.exp (-P x)) :=
    congrArg (boxIterIntegral D a b) e2
  have hB : boxIterIntegral D a b (fun x ↦ Real.exp (-(P x - Real.log (w x)))) =
      boxIterIntegral D a b (fun x ↦ w x * Real.exp (-P x)) :=
    congrArg (boxIterIntegral D a b) e1
  rw [hB] at hZQ
  unfold boxProbExpect
  rw [hA, hB, div_mul_div_comm,
    mul_comm (boxIterIntegral D a b (fun x ↦ w x * Real.exp (-P x))),
    mul_div_mul_right _ _ hZQ.ne']

/-! ## Section 2. The chart form of the integral over a region with a further weight -/

/-- **(2) `nonTreeIn_regInChartSet_weighted_integral_eq`.** THE CHART FORM OF THE INTEGRAL OVER
    THE CHART SET OF A REGION WITH A FURTHER POSITIVE WEIGHT. For a continuous positive `W_H`
    and a continuous `F_H` of the fine field: the integral of kernel times Wilson's weight times
    `W_H F_H` is the integral of kernel times Wilson's weight times `W_H`, times the box mean of
    `F_H` at the chart field under the chart potential of the region less `log W_H` at the
    chart field. -/
theorem nonTreeIn_regInChartSet_weighted_integral_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H) :
    (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) *
            F_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) *
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
            Real.log (W_H (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ))))
          (fun x_Λ ↦ F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))) := by
  obtain ⟨-, -, hPc, hint⟩ :=
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect
      L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have hgc : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ)) :=
    (continuous_blockFibreGroupField_chart
      L Nc Nf _).comp
      (embedRegChartVec_laws
        L hNf Λ).1
  have hwc : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      W_H (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ))) := hW.comp hgc
  have h1 := hint (Ψ_H := fun U ↦ W_H U * F_H U) (hW.mul hF)
  have h2 := hint (Ψ_H := W_H) hW
  refine h1.trans ?_
  rw [h2, mul_assoc]
  refine congrArg (fun t ↦ regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out * t) ?_
  exact boxProbExpect_mul_eq_mul_boxProbExpect_sub_log (by linarith)
    (w := fun x_Λ ↦ W_H (blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
      (embedRegChartVec L hNf Λ x_Λ)))
    (f := fun x_Λ ↦ F_H (blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
      (embedRegChartVec L hNf Λ x_Λ)))
    hPc hwc (fun x ↦ hW0 _)

/-! ## Section 3. The conditional mean on the chart set -/

/-- **(3) `nonTreeIn_regInChartSet_weighted_ratio_eq`.** THE CONDITIONAL MEAN ON THE CHART SET
    OF A REGION FOR ANY POSITIVE FINE WEIGHT. The quotient of the integral of kernel times
    Wilson's weight times `W_H F_H` by the integral of kernel times Wilson's weight times `W_H`,
    over the chart set of the region, is the box mean of `F_H` at the chart field under the
    chart potential of the region less `log W_H` at the chart field. -/
theorem nonTreeIn_regInChartSet_weighted_ratio_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H) :
    (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) *
            F_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) /
      (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
          Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))))
        (fun x_Λ ↦ F_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ))) := by
  obtain ⟨-, hZ, hPc, hint⟩ :=
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect
      L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have hgc : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ)) :=
    (continuous_blockFibreGroupField_chart
      L Nc Nf _).comp
      (embedRegChartVec_laws
        L hNf Λ).1
  have h2 := hint (Ψ_H := W_H) hW
  have hpos : 0 < boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
      (fun x_Λ ↦ W_H (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ))) :=
    boxProbExpect_pos
      (by linarith) hPc (hW.comp hgc) (fun x _ ↦ hW0 _)
  have hden : (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ≠ 0 := by
    rw [h2]
    exact (mul_pos hZ hpos).ne'
  rw [nonTreeIn_regInChartSet_weighted_integral_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW
    hW0 hF]
  exact mul_div_cancel_left₀ _ hden

end

end Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
