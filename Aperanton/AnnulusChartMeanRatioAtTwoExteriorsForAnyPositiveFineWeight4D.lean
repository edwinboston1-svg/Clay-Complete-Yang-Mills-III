/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
import Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
import Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D

/-!
# The ratio of the chart means of an annulus at two exteriors for any positive fine weight

Namespace `Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The annulus `concentricBlockAnnulus4D z₀ r_in M` of blocks round a block `z₀`, the dimensions
`annulusShellDim4D` of its shells (the shell `0` the outermost, the shell `M` the innermost) and
the relabelling `annulusChartEquivFlatDim` of the chart coordinates of the annulus by shells
(root 886); the box mean `boxProbExpect` on the chart box of the annulus; the chart potential
`regStapledChartNegLogDensity` of the annulus at an exterior and a continuous positive function
`W_H` of the fine field (root 2528); the two-sided ratio for layers with exponentially decaying
couplings (root 2520).

## What it proves

Write `M = m + 1 + r` with `m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ`, `1 ≤ k`, `D` for the
shell dimensions and `e` for the relabelling.

1. `annulusBox_nonnegPickup_ratio_of_flat`: THE RATIO ON THE CHART BOX OF AN ANNULUS. For two
   continuous potentials `P₀`, `P₁` on the chart box of the annulus whose forms in the shell
   coordinates, `y ↦ P i (fun i ↦ y (e i))`, have the modulus `κ` of midpoint convexity and the
   couplings `(ℓ₀, γ)`, with a difference of force constants `(Λ₀, γ)`: for every continuous
   `G_in` of the innermost shell, nonnegative on the box, the box mean under `P₁` of `G_in` at
   the innermost shell is at most `exp (2 blockRatioOsc)` times its box mean under `P₀`.
2. `annulus_weighted_chartMean_ratio_two_exteriors`: THE SAME FOR THE CONDITIONAL MEANS ON THE
   CHART SET FOR ANY POSITIVE FINE WEIGHT. For two exteriors `W_out₀`, `W_out₁` of the annulus,
   a continuous positive `W_H` and a continuous `F_H` of the fine field that reads the chart
   field as `G_in` of the innermost shell at both exteriors: the quotient of the integrals over
   the chart set of kernel times Wilson's weight times `W_H F_H` by kernel times Wilson's weight
   times `W_H`, at the exterior `W_out₁`, is at most `exp (2 blockRatioOsc)` times the same
   quotient at `W_out₀`. The potentials are `regStapledChartNegLogDensity - log W_H` at the
   chart field of each exterior.

## The row

Root 897 (`concentricBlockAnnulus_boxProbExpect_fading_and_ratio`) proves the ratio for the
chart potential of the kernel with WILSON's weight, whose shells couple to their neighbours
only. Here the fine weight is any continuous positive function: the weight of a block level.
The hypotheses are the three properties of the chart potential of the level in the shell
coordinates (the modulus, the couplings of the shells that decay with their distance, the force
constants of a change of the exterior); they are what the chart modulus of the weight of a
level is to supply. The statement is the clause of the screens of the class of a level on the
chart set of an annulus.

## The constants at the values the hypotheses force

`blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r` is `Λ₀ (1/2)^k` times
`sqrt (dimension of the inner r + 1 shells) * 2 r_sf` over `sqrt (1 - γ^2)`: `k` is the number
of macro steps of root 925 that fit in the outer `m + 1` shells, so the exponent of the ratio
halves each time the annulus is widened by `expLayerMacroStep (ℓ₀ / κ) γ` shells.

## The controls

With `W_H = 1` and the potentials of root 897 statement 2 is the ratio of that root with the
constant of root 925 in the place of `chainSlopeConst`. With `Λ₀ = 0` the ratio is one.

## The field it works towards

The clause of the screens of the class of a level, read by the bound of the pairings of the
cell field with the functions of the outside (root 2511), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end theorems in the form
of root 2374. The three properties of the chart potential of a level are hypotheses.

## The names it supplies

`annulusBox_nonnegPickup_ratio_of_flat`; `annulus_weighted_chartMean_ratio_two_exteriors`.

## The domain of the statements

Every compact connected simple Lie group in the frame of the library, every pair of boxes with
`Nf = 2 Nc`, every annulus of `m + 1 + r` shells with `m + 1` a multiple of the macro step.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D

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

open Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D

open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-! ## Section 1. The ratio on the chart box of an annulus -/

/-- **(1) `annulusBox_nonnegPickup_ratio_of_flat`.** THE RATIO OF THE BOX MEANS OF A NONNEGATIVE
    PICKUP OF THE INNERMOST SHELL AT TWO POTENTIALS ON THE CHART BOX OF AN ANNULUS. If the two
    potentials, in the coordinates of the shells, have the modulus `κ`, the couplings
    `(ℓ₀, γ)` and a difference with the force constants `(Λ₀, γ)`, the box mean under `P₁` is at
    most `exp (2 blockRatioOsc)` times the box mean under `P₀`. -/
theorem annulusBox_nonnegPickup_ratio_of_flat
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf κ ℓ₀ Λ₀ γ : ℝ} (hr_pos : 0 < r_sf) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {P₀ P₁ : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ}
    (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (hsc₀ : MidConvexOn (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r))
      (-r_sf) r_sf
      (fun y ↦ P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) κ)
    (hsc₁ : MidConvexOn (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r))
      (-r_sf) r_sf
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) κ)
    (hX₀ : ExpLayerCrossLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf ℓ₀ γ
      (m + 1 + r)
      (fun y ↦ P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    (hX₁ : ExpLayerCrossLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf ℓ₀ γ
      (m + 1 + r)
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    (hF : ExpLayerForceLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf Λ₀ γ
      (m + 1 + r)
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) -
        P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    {G_in : (Fin (annulusShellDim4D L hNf z₀ r_in (m + 1 + r) (m + 1 + r)) → ℝ) → ℝ}
    (hG : Continuous G_in)
    (hG0 : ∀ x : Fin (annulusShellDim4D L hNf z₀ r_in (m + 1 + r) (m + 1 + r)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in x) :
    boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
        (-r_sf) r_sf P₁
        (fun x ↦ G_in (flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r)
          (fun j ↦ x ((annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)).symm j)))) ≤
      Real.exp (2 * blockRatioOsc (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf
          Λ₀ γ k m r) *
        boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
          (-r_sf) r_sf P₀
          (fun x ↦ G_in (flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r)
            (fun j ↦ x ((annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)).symm j)))) := by
  have hlt : -r_sf < r_sf := by linarith
  have hre : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦ fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) :=
    continuous_pi fun i ↦ continuous_apply _
  have hQ₀ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hP₀.comp hre
  have hQ₁ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hP₁.comp hre
  have hφ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦ G_in (flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r) y)) := hG.comp (continuous_flatHead _ _)
  have hback : ∀ (P : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ),
      (fun x : Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ ↦
        P (fun i ↦ x ((annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)).symm
          (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)))) = P := by
    intro P
    funext x
    exact congrArg P (funext fun i ↦ congrArg x (Equiv.symm_apply_apply _ i))
  have h1 := boxProbExpect_reindex hlt.le (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r))
    hQ₁ hφ
  have h0 := boxProbExpect_reindex hlt.le (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r))
    hQ₀ hφ
  rw [hback P₁] at h1
  rw [hback P₀] at h0
  rw [h1, h0]
  exact expCoupledFlatBox_twoExteriors_nonnegPickup_ratio hlt hκ hℓ hΛ hγ0 hγ1 hk1 m r hmk
    hQ₀ hQ₁ hsc₀ hsc₁ hX₀ hX₁ hF hG hG0

/-! ## Section 2. The conditional means on the chart set for any positive fine weight -/

/-- **(2) `annulus_weighted_chartMean_ratio_two_exteriors`.** THE RATIO OF THE CONDITIONAL MEANS
    ON THE CHART SET OF AN ANNULUS AT TWO EXTERIORS FOR ANY POSITIVE FINE WEIGHT. For a
    continuous positive `W_H` and a continuous `F_H` that reads the chart field as `G_in` of the
    innermost shell at both exteriors: if the potentials
    `regStapledChartNegLogDensity - log W_H` at the chart fields of the two exteriors have, in
    the coordinates of the shells, the modulus `κ`, the couplings `(ℓ₀, γ)` and a difference
    with the force constants `(Λ₀, γ)`, the conditional mean of `F_H` on the chart set at the
    exterior `W_out₁` is at most `exp (2 blockRatioOsc)` times that at `W_out₀`. -/
theorem annulus_weighted_chartMean_ratio_two_exteriors
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf κ ℓ₀ Λ₀ γ : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (W_out₀ W_out₁ :
      NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc : Link4D Nc → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hFc : Continuous F_H) :
    let Λ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let g : (NonTreeOut4D Nc Nf hNf Λ → G) → (Fin (regBlockFibreDim L hNf Λ) → ℝ) →
        Link4D Nf → carrierRange L := fun W_out x ↦
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (embedRegChartVec L hNf Λ x)
    let P : (NonTreeOut4D Nc Nf hNf Λ → G) → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
      fun W_out x ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out Vc x -
        Real.log (W_H (g W_out x))
    let cm : (NonTreeOut4D Nc Nf hNf Λ → G) → ℝ := fun W_out ↦
      (∫ W_in in regInChartSet4D L hNf Λ W_bg r_sf,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            (W_H (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l)) *
              F_H (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) /
        (∫ W_in in regInChartSet4D L hNf Λ W_bg r_sf,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            W_H (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ))
    ∀ {G_in : (Fin (D (m + 1 + r)) → ℝ) → ℝ}, Continuous G_in →
      (∀ x : Fin (D (m + 1 + r)) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in x) →
      (∀ x, F_H (g W_out₀ x) = G_in (flatHead D (m + 1 + r) (fun j ↦ x (e.symm j)))) →
      (∀ x, F_H (g W_out₁ x) = G_in (flatHead D (m + 1 + r) (fun j ↦ x (e.symm j)))) →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf
        (fun y ↦ P W_out₀ (fun i ↦ y (e i))) κ →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf
        (fun y ↦ P W_out₁ (fun i ↦ y (e i))) κ →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₀ (fun i ↦ y (e i))) →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₁ (fun i ↦ y (e i))) →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₁ (fun i ↦ y (e i)) - P W_out₀ (fun i ↦ y (e i))) →
      cm W_out₁ ≤ Real.exp (2 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r) * cm W_out₀ := by
  intro Λ D e g P cm G_in hG hG0 hpick₀ hpick₁ hsc₀ hsc₁ hX₀ hX₁ hF
  have hgc : ∀ W_out : NonTreeOut4D Nc Nf hNf Λ → G, Continuous (g W_out) := fun W_out ↦
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Λ).1
  have hPc : ∀ W_out : NonTreeOut4D Nc Nf hNf Λ → G, Continuous (P W_out) := by
    intro W_out
    obtain ⟨-, -, hc, -⟩ := nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β
      W_bg hr_pos hr_lt Vc W_out
    exact hc.sub ((hW.comp (hgc W_out)).log fun x ↦ (hW0 _).ne')
  have e1 : cm W_out₁ = boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf (P W_out₁)
      (fun x ↦ F_H (g W_out₁ x)) :=
    nonTreeIn_regInChartSet_weighted_ratio_eq L hNf Λ a β W_bg hr_pos hr_lt Vc W_out₁ hW hW0 hFc
  have e0 : cm W_out₀ = boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf (P W_out₀)
      (fun x ↦ F_H (g W_out₀ x)) :=
    nonTreeIn_regInChartSet_weighted_ratio_eq L hNf Λ a β W_bg hr_pos hr_lt Vc W_out₀ hW hW0 hFc
  have ef1 : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ F_H (g W_out₁ x)) =
      fun x ↦ G_in (flatHead D (m + 1 + r) (fun j ↦ x (e.symm j))) := funext hpick₁
  have ef0 : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ F_H (g W_out₀ x)) =
      fun x ↦ G_in (flatHead D (m + 1 + r) (fun j ↦ x (e.symm j))) := funext hpick₀
  rw [e1, e0, ef1, ef0]
  exact annulusBox_nonnegPickup_ratio_of_flat L hNf z₀ r_in hr_pos hκ hℓ hΛ hγ0 hγ1 hk1 m r hmk
    (hPc W_out₀) (hPc W_out₁) hsc₀ hsc₁ hX₀ hX₁ hF hG hG0

end

end Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
