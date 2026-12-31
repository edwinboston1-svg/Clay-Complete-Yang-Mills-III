/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D

/-!
# The two-sided ratio of the mean over a set of links across a clean annulus at any fine weight

Namespace `Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The one-rung integral `stepSetIntegral` (root 902) and the regional integral in the tree gauge
`regTreeGaugeIntegral` with the glued exterior data `regGlueOut` (root 904); the mean over a
set of links at a general fine weight `stepSetCondExpectW`, the regional chart potential
`stepChartPot` of a step at a fine weight and the clean collar `CollarClean` (root 2591); the
chart event `regNonTreeChartEvent4D` of a region (root 852); the hole, the two collar cutoffs
and their lifts of an annulus (root 913); the shell coordinates of an annulus (root 886); the
three flat properties `MidConvexOn`, `ExpLayerCrossLipOn`, `ExpLayerForceLipOn` and the bound
`blockRatioOsc` (roots 876, 925, 2520); the inner block `flatInnerBlock` (root 2583).

## What it proves

1. `stepSetIntegral_fourPoint_of_mixed_cutoff`: FROM THE MIXED INEQUALITY OF A CUTOFF TO THE
   RATIO OVER EVERY LARGER SET. For two disjoint regions `Λ_m`, `Λ_i`, a class function `s`,
   every `a`, `β`: if a bounded measurable `χ`, invariant under the gauge turns inside the
   blocks, has the mixed four-point inequality over `Λ_m` with the constant `C`, then for every
   bounded measurable `F ≥ 0`, invariant under those turns, whose tree-gauge value reads
   `Λ_i` only, and every set `S` of links that holds the links off the tree of `Λ_m ∪ Λ_i`:
   `I_S (F χ; U₁) I_S (χ; U₀) ≤ C I_S (F χ; U₀) I_S (χ; U₁)` at every two configurations.
2. `stepSetCondExpectW_two_sided_of_mixed_cutoff`: THE SAME FOR THE MEAN AT A GENERAL FINE
   WEIGHT. If `Wf χ` has the mixed inequality at the coupling zero, then with
   `μ₀ = I_S (Wf F χ; U₀) / I_S (Wf χ; U₀)` at a reference configuration: at every
   configuration `E^W_S [F χ] ≤ C μ₀ E^W_S [χ]` and `μ₀ E^W_S [χ] ≤ C E^W_S [F χ]`, for
   `E^W_S = stepSetCondExpectW`.
3. `annulus_weighted_chartEvent_fourPoint_mixed`: THE MIXED INEQUALITY OF THE WEIGHTED CHART
   INDICATOR OF AN ANNULUS. For a continuous positive fine weight `W_H` and four exteriors
   `W₁₁`, `W₁₀`, `W₀₁`, `W₀₀` of an annulus of `m + 1 + r` shells: if the chart potentials
   `stepChartPot` at `W₀₁` and `W₀₀` have in the shell coordinates the modulus `κ` and the
   couplings `(ℓ₀, γ)`, their difference the force constants `(Λ₀, γ)`, and the two responses
   `stepChartPot (W₁₁) - stepChartPot (W₀₁)`, `stepChartPot (W₁₀) - stepChartPot (W₀₀)` are
   within `ε` of one continuous function `d` of the inner block of `r + 1` shells, then with
   `T (W)` the integral of kernel times `W_H` over the chart set of the annulus at the exterior
   `W`: `T (W₁₁) T (W₀₀) ≤ exp (4 blockRatioOsc + 4 ε) T (W₁₀) T (W₀₁)`.
4. `annulus_stepSetCondExpectW_two_sided`: THE TWO-SIDED RATIO ACROSS A CLEAN ANNULUS AT A
   GENERAL FINE WEIGHT. With `χ` the chart indicator of the annulus times the two collar
   cutoffs of root 913: if at every clean exterior glued from a hole value and an outside the
   chart potential of the weight has the modulus and the couplings, at every two clean
   exteriors with one hole value the force constants, and at every four clean exteriors glued
   from two hole values and two outsides the two responses to the change of the hole are
   within `ε` of one function of the inner block, then for every bounded measurable `F ≥ 0`,
   invariant under the gauge turns inside the blocks, whose tree-gauge value reads the hole
   only, and every set `S` of links that holds the links off the tree of the annulus and its
   hole: the statement of 2 with `C = exp (4 blockRatioOsc + 4 ε)`.

## From which hypotheses

Statements 1 and 2: every compact group with its Haar measure; the mixed inequality of the
cutoff is a hypothesis. Statement 3: the three flat properties of the two chart potentials and
the bound `ε` of the two responses are hypotheses. Statement 4: the same, asked at the clean
exteriors; no hypothesis is asked at an exterior whose collar is not clean.

## The row in the library

Root 913 holds statement 4 for Wilson's weight
(`concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided`): its proof passes through the
mixed inequality of the chart indicator (`concentricBlockAnnulus_chartEvent_fourPoint_mixed`),
where the response to the change of the hole is a function of the innermost shell plus a
constant with mixed difference zero (`annulusInnerPot_congr_hole`,
`annulusExtConst_fourPoint_add_eq`): the hypothesis of statement 3 with `ε = 0` and `r = 0`.
For a weight that reads links at every distance that response reads every shell; statement 3
takes it within `ε` of a function of the inner block. Roots 902, 904 and 913 hold the steps of
statement 1 (`regTreeGaugeIntegral_fourPoint_innerSide_of_measurable`,
`stepSetIntegral_fourPoint_regNonTree_of_treeGauge`,
`stepSetIntegral_fourPoint_of_subset_measurable`, `stepSetIntegral_two_sided_of_fourPoint`) for
every bounded measurable integrand; root 2586 holds the quotient of two box means of pickups at
two potentials (`annulusBox_blockPickup_quotient_of_flat`), which is statement 3 on the box.

## The constants at the values the hypotheses force

`blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r = Λ₀ (1/2)^k / sqrt (1 - γ^2)` times
`sqrt (dim of the inner block) (2 r_sf)`, with `m + 1 = k expLayerMacroStep (ℓ₀ / κ) γ` shells
outside the inner block. The constant `exp (4 blockRatioOsc + 4 ε)` is at most `exp δ` once
`k ≥ log₂ (8 Λ₀ sqrt (dim) (2 r_sf) / (δ sqrt (1 - γ^2)))` and `ε ≤ δ / 8`: for a force
constant of the order of the coupling of the level the number of macro steps is of the order
of the logarithm of the coupling and of the radius of the hole.

## The controls

For `F = 1` the reference quotient is one and both inequalities read `E [χ] ≤ C E [χ]`, true
since `C ≥ 1` and the mean of the cutoff is nonnegative. For Wilson's weight
(`stepChartPot_wilson`) the hypotheses of statement 4 hold with `ε = 0`, `r = 0` by root 913
and root 897, and the statement is root 913's with `exp (4 blockRatioOsc)` in the place of
`exp (2 Ω_n)`.

## The field it works towards

The pin of a mean over a set of links by selected annuli at the weight of a level (the step of
`selected_pin` of root 1696 at a weight that is not Wilson's), for the covariances `levelCov`
of the levels below the top (root 2589) and through them the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371).

## Domain of the theorems

Statements 1, 2: every compact group, every doubled lattice. Statements 3, 4: every compact
connected simple Lie group in the frame of the library, every doubled lattice, every centre,
inner radius and numbers `m`, `r` of shells, every sharpness `a`, every continuous positive
fine weight of the fields with values in the carrier.
-/

set_option autoImplicit false

namespace Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D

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
open Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
open Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D

open Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral
  stepSetIntegral_two_sided_of_fourPoint)
open Aperanton.RegionalFourPointInnerSideStep4D (regTreeGaugeIntegral regGlueOut
  regGlueOut_of_mem regGlueOut_of_notMem stepSetIntegral_fourPoint_regNonTree_of_treeGauge)
open Aperanton.RegionalChartIntegralAtFixedExterior4D (regTreeGauge_chartEvent_numerator_eq)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D (wOnGroup
  stepSetCondExpectW stepSetCondExpectW_eq_div stepChartPot stepChartPot_eq CollarClean)

/-! ## Section 1. From the mixed inequality of a cutoff to the ratio over every larger set -/

/-- **(1) `stepSetIntegral_fourPoint_of_mixed_cutoff`.** FROM THE MIXED INEQUALITY OF A CUTOFF
    OVER `Λ_m` TO THE FOUR-POINT RATIO INEQUALITY OF `(F χ, χ)` OVER EVERY SET OF LINKS THAT
    HOLDS THE LINKS OFF THE TREE OF `Λ_m ∪ Λ_i`, for every bounded measurable `F ≥ 0` that reads
    the inner side `Λ_i` only. -/
theorem stepSetIntegral_fourPoint_of_mixed_cutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {F χ : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) (hχ_m : Measurable χ)
    {BF Bχ : ℝ} (hF_b : ∀ U, |F U| ≤ BF) (hχ_b : ∀ U, |χ U| ≤ Bχ)
    (hF0 : ∀ U : Link4D Nf → G, 0 ≤ F U)
    (hF_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, F (gaugeTransform4D γ U) = F U)
    (hχ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, χ (gaugeTransform4D γ U) = χ U)
    (hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Λ_m W_m' (regGlueOut hNf Λ_m Λ_i W_i W_o'))))
    (Vc : Link4D Nc → G) (C : ℝ)
    (hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o)))
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (Λ_m ∪ Λ_i) e → S e)
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun U ↦ F U * χ U) Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S χ Vc U₀ ≤
      C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun U ↦ F U * χ U) Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S χ Vc U₁) := by
  have hfour_tg := regTreeGaugeIntegral_fourPoint_innerSide_of_measurable G hNf Λ_m Λ_i hdisj
    hs a β hF_m hχ_m hF_b hχ_b hF0 hF_loc Vc C hmix
  have hf_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U' : Link4D Nf → G,
        F (gaugeTransform4D γ U') * χ (gaugeTransform4D γ U') = F U' * χ U' :=
    fun γ hγ U' ↦ by rw [hF_inv γ hγ U', hχ_inv γ hγ U']
  have hf_m : Measurable (fun U : Link4D Nf → G ↦ F U * χ U) := hF_m.mul hχ_m
  have hf_b : ∀ U' : Link4D Nf → G, |F U' * χ U'| ≤ |BF| * |Bχ| := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hF_b U').trans (le_abs_self BF)) ((hχ_b U').trans (le_abs_self Bχ))
      (abs_nonneg _) (abs_nonneg _)
  exact stepSetIntegral_fourPoint_of_subset_measurable G hs a β
    (regNonTreeLinkSet hNf (Λ_m ∪ Λ_i)) S hS hf_m hχ_m hf_b hχ_b Vc C
    (fun V₁ V₂ ↦ stepSetIntegral_fourPoint_regNonTree_of_treeGauge G hNf (Λ_m ∪ Λ_i)
      hs hs_conj a β (f := fun U ↦ F U * χ U) hf_inv hχ_inv Vc C hfour_tg V₁ V₂) U₁ U₀

/-- **(2) `stepSetCondExpectW_two_sided_of_mixed_cutoff`.** THE TWO-SIDED RATIO OF THE MEAN
    OVER A SET OF LINKS AT A GENERAL FINE WEIGHT, FROM THE MIXED INEQUALITY OF `Wf χ` AT THE
    COUPLING ZERO: with `μ₀` the quotient of the one-rung integrals of `Wf F χ` and `Wf χ` at a
    reference configuration, `E^W [F χ] ≤ C μ₀ E^W [χ]` and `μ₀ E^W [χ] ≤ C E^W [F χ]` at
    every configuration. -/
theorem stepSetCondExpectW_two_sided_of_mixed_cutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {Wf F χ : (Link4D Nf → G) → ℝ}
    (hW_m : Measurable Wf) (hF_m : Measurable F) (hχ_m : Measurable χ)
    {BW BF Bχ : ℝ} (hW_b : ∀ U, |Wf U| ≤ BW) (hF_b : ∀ U, |F U| ≤ BF)
    (hχ_b : ∀ U, |χ U| ≤ Bχ)
    (hW0 : ∀ U : Link4D Nf → G, 0 ≤ Wf U) (hF0 : ∀ U : Link4D Nf → G, 0 ≤ F U)
    (hW_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, Wf (gaugeTransform4D γ U) = Wf U)
    (hF_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, F (gaugeTransform4D γ U) = F U)
    (hχ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, χ (gaugeTransform4D γ U) = χ U)
    (hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Λ_m W_m' (regGlueOut hNf Λ_m Λ_i W_i W_o'))))
    (Vc : Link4D Nc → G) (C : ℝ)
    (hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Λ_m s a 0 (fun U ↦ Wf U * χ U) Vc
            (regGlueOut hNf Λ_m Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Λ_m s a 0 (fun U ↦ Wf U * χ U) Vc
            (regGlueOut hNf Λ_m Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Λ_m s a 0 (fun U ↦ Wf U * χ U) Vc
            (regGlueOut hNf Λ_m Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Λ_m s a 0 (fun U ↦ Wf U * χ U) Vc
            (regGlueOut hNf Λ_m Λ_i W_i' W_o)))
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (Λ_m ∪ Λ_i) e → S e)
    (U₀ : Link4D Nf → G)
    (hpos : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * χ U') Vc U₀)
    (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
              (fun U' ↦ Wf U' * (F U' * χ U')) Vc U₀ /
            stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * χ U') Vc U₀) *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U ∧
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
              (fun U' ↦ Wf U' * (F U' * χ U')) Vc U₀ /
            stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * χ U') Vc U₀ *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S χ Vc U ≤
        C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S (fun U' ↦ F U' * χ U') Vc U := by
  have hχW_m : Measurable (fun U : Link4D Nf → G ↦ Wf U * χ U) := hW_m.mul hχ_m
  have hχW_b : ∀ U' : Link4D Nf → G, |Wf U' * χ U'| ≤ |BW| * |Bχ| := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hW_b U').trans (le_abs_self BW)) ((hχ_b U').trans (le_abs_self Bχ))
      (abs_nonneg _) (abs_nonneg _)
  have hχW_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U' : Link4D Nf → G,
        Wf (gaugeTransform4D γ U') * χ (gaugeTransform4D γ U') = Wf U' * χ U' :=
    fun γ hγ U' ↦ by rw [hW_inv γ hγ U', hχ_inv γ hγ U']
  have e : (fun U' : Link4D Nf → G ↦ F U' * (Wf U' * χ U')) =
      fun U' ↦ Wf U' * (F U' * χ U') := funext fun U' ↦ by ring
  have eI : ∀ U₁ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
          (fun U' ↦ F U' * (Wf U' * χ U')) Vc U₁ =
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
          (fun U' ↦ Wf U' * (F U' * χ U')) Vc U₁ := fun U₁ ↦ congrArg
      (fun f : (Link4D Nf → G) → ℝ ↦ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S f Vc U₁) e
  have hfour : ∀ U₁ U₂ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
            (fun U' ↦ Wf U' * (F U' * χ U')) Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * χ U') Vc U₂ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S
            (fun U' ↦ Wf U' * (F U' * χ U')) Vc U₂ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * χ U') Vc U₁) := by
    intro U₁ U₂
    have h := stepSetIntegral_fourPoint_of_mixed_cutoff G hNf Λ_m Λ_i hdisj hs hs_conj a 0
      (F := F) (χ := fun U' ↦ Wf U' * χ U') hF_m hχW_m hF_b hχW_b hF0 hF_inv hχW_inv hF_loc
      Vc C hmix S hS U₁ U₂
    rw [← eI U₁, ← eI U₂]
    exact h
  obtain ⟨h1, h2⟩ := stepSetIntegral_two_sided_of_fourPoint G s a 0 S
    (fun U' ↦ Wf U' * (F U' * χ U')) (fun U' ↦ Wf U' * χ U') Vc C hfour U₀ hpos U
  have hD : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U := by
    unfold stepSetIntegral
    exact integral_nonneg fun u ↦ mul_nonneg
      (mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos s 0 _).le)
      (hW0 _)
  rw [stepSetCondExpectW_eq_div G hs, stepSetCondExpectW_eq_div G hs]
  constructor
  · exact le_of_le_of_eq (div_le_div_of_nonneg_right h1 hD) (mul_div_assoc _ _ _)
  · exact le_of_eq_of_le (mul_div_assoc _ _ _).symm
      (le_of_le_of_eq (div_le_div_of_nonneg_right h2 hD) (mul_div_assoc _ _ _))

/-! ## Section 2. The mixed inequality of the weighted chart indicator of an annulus -/

/-- **(3) `annulus_weighted_chartEvent_fourPoint_mixed`.** THE MIXED FOUR-POINT INEQUALITY OF
    THE WEIGHTED CHART INDICATOR OF AN ANNULUS: if the chart potentials of the step at the fine
    weight at the exteriors `W₀₁`, `W₀₀` have the modulus `κ` and the couplings `(ℓ₀, γ)`, their
    difference the force constants `(Λ₀, γ)`, and the two responses to the change of the hole
    are within `ε` of one continuous function of the inner block, then the integrals `T` of
    kernel times the fine weight over the chart set satisfy
    `T (W₁₁) T (W₀₀) ≤ exp (4 blockRatioOsc + 4 ε) T (W₁₀) T (W₀₁)`. -/
theorem annulus_weighted_chartEvent_fourPoint_mixed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf κ ℓ₀ Λ₀ γ ε : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ) (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (W₁₁ W₁₀ W₀₁ W₀₀ :
      NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc : Link4D Nc → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) :
    let Γ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let P : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ stepChartPot L hNf Γ a W_H W_bg W Vc (fun i ↦ y (e i))
    let T : (NonTreeOut4D Nc Nf hNf Γ → G) → ℝ := fun W ↦
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
        (fun U ↦ wOnGroup L W_H U *
          (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U) Vc W
    ∀ {d : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ}, Continuous d →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf (P W₀₀) κ →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf (P W₀₁) κ →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r) (P W₀₀) →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r) (P W₀₁) →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r) (fun y ↦ P W₀₁ y - P W₀₀ y) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |P W₁₁ z - P W₀₁ z - d (flatInnerBlock D m r z)| ≤ ε) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |P W₁₀ z - P W₀₀ z - d (flatInnerBlock D m r z)| ≤ ε) →
      T W₁₁ * T W₀₀ ≤
        Real.exp (4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε) * (T W₁₀ * T W₀₁) := by
  intro Γ D e P T d hd hsc₀₀ hsc₀₁ hX₀₀ hX₀₁ hF hs1 hs2
  have hlt : -r_sf < r_sf := by linarith
  -- the continuity of the chart potentials of the step
  have hgc : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G,
      Continuous (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
          (embedRegChartVec L hNf Γ x)) := fun W ↦
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Γ).1
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ a 0 W_bg hr_pos hr_lt
  let pot : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (regBlockFibreDim L hNf Γ) → ℝ) → ℝ :=
    fun W x ↦ stepChartPot L hNf Γ a W_H W_bg W Vc x
  have hpot_c : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G, Continuous (pot W) := fun W ↦ by
    have heq : pot W = fun x ↦ regStapledChartNegLogDensity L hNf Γ a 0 W_bg W Vc x -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
          (embedRegChartVec L hNf Γ x))) :=
      funext fun x ↦ stepChartPot_eq L hNf Γ a W_H W_bg W Vc x
    rw [heq]
    exact (hZbox_props W Vc).2.sub ((hW.comp (hgc W)).log fun x ↦ (hW0 _).ne')
  -- the box integral of the weighted density and the chart form of `T`
  let Z : (NonTreeOut4D Nc Nf hNf Γ → G) → ℝ := fun W ↦
    boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (fun x ↦ Real.exp (-pot W x))
  have hZ_pos : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G, 0 < Z W := fun W ↦
    boxPartition_pos hlt (hpot_c W)
  let c_haar : ℝ := (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
    Fintype.card (NonTreeIn4D Nc Nf hNf Γ)
  have hc_pos : 0 < c_haar :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  have hT : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G, T W = c_haar * Z W := fun W ↦ by
    have h := regTreeGauge_chartEvent_numerator_eq L hNf Γ a 0 W_bg hr_pos hr_lt W Vc
      (Ψ := W_H) hW
    have hfun : (fun x_Γ : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
          W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
            (embedRegChartVec L hNf Γ x_Γ)) *
          Real.exp (-regStapledChartNegLogDensity L hNf Γ a 0 W_bg W Vc x_Γ)) =
        fun x_Γ ↦ Real.exp (-pot W x_Γ) := by
      funext x_Γ
      dsimp only [pot]
      rw [stepChartPot_eq, neg_sub, Real.exp_sub, Real.exp_log (hW0 _), Real.exp_neg,
        div_eq_mul_inv]
    rw [hfun] at h
    have hind : (fun U : Link4D Nf → G ↦ wOnGroup L W_H U *
          (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U) =
        fun U ↦ (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
          (fun U ↦ W_H (fun ℓ ↦ carrierOnto L (U ℓ))) U := by
      funext U
      by_cases hm : U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
      · have h1 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
            (fun _ ↦ (1 : ℝ)) U = 1 := Set.indicator_of_mem hm _
        have h2 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
            (fun U ↦ W_H (fun ℓ ↦ carrierOnto L (U ℓ))) U =
              W_H (fun ℓ ↦ carrierOnto L (U ℓ)) := Set.indicator_of_mem hm _
        rw [h1, h2, mul_one]
        rfl
      · have h1 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
            (fun _ ↦ (1 : ℝ)) U = 0 := Set.indicator_of_notMem hm _
        have h2 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
            (fun U ↦ W_H (fun ℓ ↦ carrierOnto L (U ℓ))) U = 0 :=
          Set.indicator_of_notMem hm _
        rw [h1, h2, mul_zero]
    dsimp only [T]
    rw [hind]
    exact h
  -- the two responses to the change of the hole, as pickups
  let A₁ : (Fin (regBlockFibreDim L hNf Γ) → ℝ) → ℝ := fun x ↦
    Real.exp (-(pot W₁₁ x - pot W₀₁ x))
  let A₀ : (Fin (regBlockFibreDim L hNf Γ) → ℝ) → ℝ := fun x ↦
    Real.exp (-(pot W₁₀ x - pot W₀₀ x))
  have hA₁c : Continuous A₁ := Real.continuous_exp.comp ((hpot_c W₁₁).sub (hpot_c W₀₁)).neg
  have hA₀c : Continuous A₀ := Real.continuous_exp.comp ((hpot_c W₁₀).sub (hpot_c W₀₀)).neg
  have hE₁ : boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₁) A₁ =
      Z W₁₁ / Z W₀₁ := by
    have hf : (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦ A₁ x * Real.exp (-pot W₀₁ x)) =
        fun x ↦ Real.exp (-pot W₁₁ x) := by
      funext x
      dsimp only [A₁]
      rw [← Real.exp_add]
      congr 1
      ring
    exact congrArg (fun v : ℝ ↦ v / boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
        (fun x ↦ Real.exp (-pot W₀₁ x)))
      (congrArg (boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf) hf)
  have hE₀ : boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₀) A₀ =
      Z W₁₀ / Z W₀₀ := by
    have hf : (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦ A₀ x * Real.exp (-pot W₀₀ x)) =
        fun x ↦ Real.exp (-pot W₁₀ x) := by
      funext x
      dsimp only [A₀]
      rw [← Real.exp_add]
      congr 1
      ring
    exact congrArg (fun v : ℝ ↦ v / boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
        (fun x ↦ Real.exp (-pot W₀₀ x)))
      (congrArg (boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf) hf)
  have h1₁ : boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₁)
      (fun _ ↦ (1 : ℝ)) = 1 := boxProbExpect_const hlt (hpot_c W₀₁) 1
  have h1₀ : boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₀)
      (fun _ ↦ (1 : ℝ)) = 1 := boxProbExpect_const hlt (hpot_c W₀₀) 1
  -- the two comparisons of the responses with a function of the inner block
  have hA₁hi : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      A₁ (fun i ↦ z (e i)) ≤
        Real.exp ε * Real.exp (-d (flatInnerBlock D m r z)) := fun z hz ↦ by
    have h := (abs_le.mp (hs1 z hz)).1
    dsimp only [P] at h
    dsimp only [A₁, pot]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hA₀lo : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      Real.exp (-ε) * Real.exp (-d (flatInnerBlock D m r z)) ≤
        A₀ (fun i ↦ z (e i)) := fun z hz ↦ by
    have h := (abs_le.mp (hs2 z hz)).2
    dsimp only [P] at h
    dsimp only [A₀, pot]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hB₀hi : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      (1 : ℝ) ≤ Real.exp ε * 1 := fun _ _ ↦ by
    rw [mul_one]
    exact Real.one_le_exp hε
  have hB₁lo : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      Real.exp (-ε) * 1 ≤ (1 : ℝ) := fun _ _ ↦ by
    rw [mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hq := annulusBox_blockPickup_quotient_of_flat L hNf z₀ r_in hr_pos hκ hℓ hΛ hγ0 hγ1 hk1
    m r hmk (P₀ := pot W₀₀) (P₁ := pot W₀₁) (hpot_c W₀₀) (hpot_c W₀₁) hsc₀₀ hsc₀₁ hX₀₀ hX₀₁ hF
    (g₁ := fun y ↦ Real.exp (-d y)) (g₂ := fun _ ↦ (1 : ℝ))
    (Real.continuous_exp.comp hd.neg) continuous_const
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ one_pos)
    (A₀ := A₀) (A₁ := A₁) (B₀ := fun _ ↦ (1 : ℝ)) (B₁ := fun _ ↦ (1 : ℝ))
    hA₀c hA₁c continuous_const continuous_const hA₁hi hA₀lo hB₀hi hB₁lo
    (fun _ _ ↦ one_pos)
  let Cc : ℝ := Real.exp (4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε)
  have hq' : Z W₁₁ / Z W₀₁ ≤ Cc * (Z W₁₀ / Z W₀₀) :=
    calc Z W₁₁ / Z W₀₁
        = boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₁) A₁ /
            boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₁)
              (fun _ ↦ (1 : ℝ)) := by rw [hE₁, h1₁, div_one]
      _ ≤ Cc * (boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₀) A₀ /
            boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf (pot W₀₀)
              (fun _ ↦ (1 : ℝ))) := hq
      _ = Cc * (Z W₁₀ / Z W₀₀) := by rw [hE₀, h1₀, div_one]
  have hZ₀₁ := hZ_pos W₀₁
  have hZ₀₀ := hZ_pos W₀₀
  have hq2 : Z W₁₁ * Z W₀₀ ≤ Cc * (Z W₁₀ * Z W₀₁) := by
    have h' : Z W₁₁ ≤ Cc * (Z W₁₀ / Z W₀₀) * Z W₀₁ := (div_le_iff₀ hZ₀₁).mp hq'
    calc Z W₁₁ * Z W₀₀ ≤ Cc * (Z W₁₀ / Z W₀₀) * Z W₀₁ * Z W₀₀ :=
          mul_le_mul_of_nonneg_right h' hZ₀₀.le
      _ = Cc * (Z W₁₀ * Z W₀₁) * (Z W₀₀ / Z W₀₀) := by ring
      _ = Cc * (Z W₁₀ * Z W₀₁) := by rw [div_self hZ₀₀.ne', mul_one]
  rw [hT W₁₁, hT W₀₀, hT W₁₀, hT W₀₁]
  calc c_haar * Z W₁₁ * (c_haar * Z W₀₀) = c_haar * c_haar * (Z W₁₁ * Z W₀₀) := by ring
    _ ≤ c_haar * c_haar * (Cc * (Z W₁₀ * Z W₀₁)) :=
        mul_le_mul_of_nonneg_left hq2 (mul_nonneg hc_pos.le hc_pos.le)
    _ = Cc * (c_haar * Z W₁₀ * (c_haar * Z W₀₁)) := by ring

/-! ## Section 3. The two-sided ratio across a clean annulus at a general fine weight -/

/-- **(4) `annulus_stepSetCondExpectW_two_sided`.** THE TWO-SIDED RATIO OF THE MEAN OVER A SET
    OF LINKS ACROSS A CLEAN ANNULUS AT A GENERAL FINE WEIGHT: with `χ` the chart indicator of
    the annulus times its two collar cutoffs, and the three flat properties of the chart
    potential of the weight and the bound `ε` of the responses to the change of the hole asked
    at the clean exteriors, `E^W [F χ] ≤ C μ₀ E^W [χ]` and `μ₀ E^W [χ] ≤ C E^W [F χ]` at every
    configuration, `C = exp (4 blockRatioOsc + 4 ε)`, for every bounded measurable `F ≥ 0` that
    reads the hole only. -/
theorem annulus_stepSetCondExpectW_two_sided
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf r_plaq r_align κ ℓ₀ Λ₀ γ ε BF : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ) (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc : Link4D Nc → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (F : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (hF_m : Measurable F) (hF_b : ∀ U' : Link4D Nf → G, |F U'| ≤ BF)
    (hF0 : ∀ U' : Link4D Nf → G, 0 ≤ F U')
    (hF_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, F (gaugeTransform4D g U') = F U')
    (hF_loc : ∀ (W_m W_m' :
        NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
      (W_i : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf
        (concentricBlockAnnulus4D z₀ r_in (m + 1 + r) ∪ annulusHoleBlocks4D z₀ r_in) → G),
      F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) W_m
        (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))
          (annulusHoleBlocks4D z₀ r_in) W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) W_m'
          (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))
            (annulusHoleBlocks4D z₀ r_in) W_i W_o'))))
    (hS : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf
        (concentricBlockAnnulus4D z₀ r_in (m + 1 + r) ∪ annulusHoleBlocks4D z₀ r_in) e →
      S e) :
    let Γ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let Λ_i := annulusHoleBlocks4D z₀ r_in
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let P : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ stepChartPot L hNf Γ a W_H W_bg W Vc (fun i ↦ y (e i))
    let χ_Γ : (Link4D Nf → G) → ℝ := fun U' ↦
      (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U' *
        annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U'
    let C := Real.exp (4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε)
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf (P (regGlueOut hNf Γ Λ_i W_i W_o)) κ ∧
        ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
          (P (regGlueOut hNf Γ Λ_i W_i W_o))) →
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc r_plaq r_align →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r)
        (fun y ↦ P (regGlueOut hNf Γ Λ_i W_i W_o) y -
          P (regGlueOut hNf Γ Λ_i W_i W_o') y)) →
    (∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o') Vc r_plaq r_align →
      ∃ d : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ, Continuous d ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o) z - P (regGlueOut hNf Γ Λ_i W_i' W_o) z -
            d (flatInnerBlock D m r z)| ≤ ε) ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o') z - P (regGlueOut hNf Γ Λ_i W_i' W_o') z -
            d (flatInnerBlock D m r z)| ≤ ε)) →
    ∀ (U₀ : Link4D Nf → G),
      0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 S
        (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc U₀ →
      ∀ (U : Link4D Nf → G),
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H) S
              (fun U' ↦ F U' * χ_Γ U') Vc U ≤
            C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 S
                  (fun U' ↦ wOnGroup L W_H U' * (F U' * χ_Γ U')) Vc U₀ /
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 S
                  (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc U₀) *
              stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
                (wOnGroup L W_H) S χ_Γ Vc U ∧
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 S
                  (fun U' ↦ wOnGroup L W_H U' * (F U' * χ_Γ U')) Vc U₀ /
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 S
                  (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc U₀ *
              stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
                (wOnGroup L W_H) S χ_Γ Vc U ≤
            C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (wOnGroup L W_H) S (fun U' ↦ F U' * χ_Γ U') Vc U := by
  intro Γ Λ_i D e P χ_Γ C hflat hforce hsand U₀ hpos U
  have : OpensMeasurableSpace (Link4D Nf → G) := inferInstance
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  obtain ⟨hdisj_Γi, hdisj_uo⟩ := disjoint_annulus_hole_outerBuffer4D z₀ r_in (m + 1 + r)
  let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in (m + 1 + r)
  let ind_Γ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator fun _ ↦ (1 : ℝ)
  have h1Γ_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ a 0 W_bg
      hr_pos hr_lt).1
  have hindΓ_m : Measurable ind_Γ := measurable_const.indicator h1Γ_m
  have hindΓ_b : ∀ U', |ind_Γ U'| ≤ 1 := fun U' ↦ by
    dsimp only [ind_Γ]
    by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  obtain ⟨hκin_m, hκout_m, hκin_b, hκout_b, hκin_nn, hκout_nn,
    hκ_inv, hκ_gl, _, hκ_clean⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
  let κ_in := annulusInnerCollarCutoff4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
  let κ_out := annulusOuterCollarCutoff4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
  have hχΓ_m : Measurable χ_Γ := (hindΓ_m.mul hκin_m).mul hκout_m
  have hχΓ_b : ∀ U', |χ_Γ U'| ≤ 1 := fun U' ↦ by
    dsimp only [χ_Γ]; rw [abs_mul, abs_mul]
    have h12 : |ind_Γ U'| *
        |annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U'| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (hκin_b U')).trans (hindΓ_b U')
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hκout_b U')).trans h12
  have hχΓ_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U', χ_Γ (gaugeTransform4D g U') = χ_Γ U' := fun g hg U' ↦ by
    have hiff : gaugeTransform4D g U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf ↔
        U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf := by
      have htg : treeGaugeFixedNonTree hNf (gaugeTransform4D g U') =
          treeGaugeFixedNonTree hNf U' := (treeGaugeFixedNonTree_props G hNf).2.1 g hg U'
      unfold regNonTreeChartEvent4D
      change (∀ u : NonTreeIn4D Nc Nf hNf Γ, _) ↔ ∀ u : NonTreeIn4D Nc Nf hNf Γ, _
      simp only [htg]
    have hind : ind_Γ (gaugeTransform4D g U') = ind_Γ U' := by
      dsimp only [ind_Γ]
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (fun hm ↦ h (hiff.mp hm)), Set.indicator_of_notMem h]
    change ind_Γ (gaugeTransform4D g U') *
        annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
          (gaugeTransform4D g U') *
        annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
          (gaugeTransform4D g U') =
      ind_Γ U' * annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U' *
        annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U'
    rw [hind, (hκ_inv g hg U').1, (hκ_inv g hg U').2]
  -- the splitting of an exterior of the annulus and its hole at the outer buffer
  let bOf : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → (NonTreeIn4D Nc Nf hNf Γ_bo → G) :=
    fun W_o u ↦ W_o ⟨u.1, Finset.disjoint_right.mp hdisj_uo u.2⟩
  let farOf : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) →
      (NonTreeOut4D Nc Nf hNf ((Γ ∪ Λ_i) ∪ Γ_bo) → G) :=
    fun W_o v ↦ W_o ⟨v.1, fun h ↦ v.2 (Finset.mem_union_left _ h)⟩
  have hWo_split : ∀ W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G,
      W_o = regGlueOut hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) := fun W_o ↦ by
    funext x
    by_cases hx : fineBlock4D hNf x.1.1.1 ∈ Γ_bo
    · rw [regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) x hx]
    · rw [regGlueOut_of_notMem hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) x hx]
  -- the weight read on the group
  have hWg_c : Continuous (wOnGroup L W_H (N := Nf)) :=
    hW.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hWg_m : Measurable (wOnGroup L W_H (N := Nf)) := hWg_c.measurable
  obtain ⟨BW, hBW⟩ := isCompact_univ.exists_bound_of_continuousOn hWg_c.continuousOn
  have hWg_b : ∀ U' : Link4D Nf → G, |wOnGroup L W_H U'| ≤ BW := fun U' ↦ by
    have h := hBW U' (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h
  have hWg0 : ∀ U' : Link4D Nf → G, 0 ≤ wOnGroup L W_H U' := fun U' ↦ (hW0 _).le
  -- the integral of kernel times the weight over the chart set of the annulus
  let T : (NonTreeOut4D Nc Nf hNf Γ → G) → ℝ := fun W ↦
    regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
      (fun U' ↦ wOnGroup L W_H U' * ind_Γ U') Vc W
  have hT_χ : ∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
          (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc (regGlueOut hNf Γ Λ_i W_i W_o) =
        (κ_in W_i * κ_out (bOf W_o)) * T (regGlueOut hNf Γ Λ_i W_i W_o) := fun W_i W_o ↦ by
    dsimp only [T]
    unfold regTreeGaugeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_Γ ↦ ?_)
    have hgl_w := hκ_gl W_Γ W_i (bOf W_o) (farOf W_o)
    dsimp only at hgl_w
    rw [← hWo_split W_o] at hgl_w
    change _ * _ * (wOnGroup L W_H _ * (ind_Γ _ *
      annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align _ *
      annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align _)) =
      (κ_in W_i * κ_out (bOf W_o)) * (_ * _ * (wOnGroup L W_H _ * ind_Γ _))
    rw [hgl_w.1, hgl_w.2]
    ring
  have hclean_pair : ∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      0 < κ_in W_i → 0 < κ_out (bOf W_o) →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align :=
    fun W_i W_o hi ho ↦ by
      have hc := hκ_clean W_i (bOf W_o) (farOf W_o) hi ho
      dsimp only at hc
      rw [← hWo_split W_o] at hc
      exact ⟨hc.1, hc.2⟩
  have hmix_χ : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc (regGlueOut hNf Γ Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc (regGlueOut hNf Γ Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc (regGlueOut hNf Γ Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc (regGlueOut hNf Γ Λ_i W_i' W_o)) :=
    fun W_i W_i' W_o W_o' ↦ by
    rw [hT_χ W_i W_o, hT_χ W_i' W_o', hT_χ W_i W_o', hT_χ W_i' W_o]
    dsimp only [κ_in, κ_out]
    rcases (hκin_nn W_i).eq_or_lt with hi | hi
    · rw [← hi]; simp
    · rcases (hκin_nn W_i').eq_or_lt with hi' | hi'
      · rw [← hi']; simp
      · rcases (hκout_nn (bOf W_o)).eq_or_lt with ho | ho
        · rw [← ho]; simp
        · rcases (hκout_nn (bOf W_o')).eq_or_lt with ho' | ho'
          · rw [← ho']; simp
          · have c₁₁ := hclean_pair W_i W_o hi ho
            have c₁₀ := hclean_pair W_i W_o' hi ho'
            have c₀₁ := hclean_pair W_i' W_o hi' ho
            have c₀₀ := hclean_pair W_i' W_o' hi' ho'
            obtain ⟨d, hd, hs1, hs2⟩ := hsand W_i W_i' W_o W_o' c₁₁ c₁₀ c₀₁ c₀₀
            have h4 : T (regGlueOut hNf Γ Λ_i W_i W_o) * T (regGlueOut hNf Γ Λ_i W_i' W_o') ≤
                C * (T (regGlueOut hNf Γ Λ_i W_i W_o') * T (regGlueOut hNf Γ Λ_i W_i' W_o)) :=
              annulus_weighted_chartEvent_fourPoint_mixed L hNf z₀ r_in hr_pos hr_lt hκ hℓ hΛ
                hγ0 hγ1 hε hk1 m r hmk a W_bg
                (regGlueOut hNf Γ Λ_i W_i W_o) (regGlueOut hNf Γ Λ_i W_i W_o')
                (regGlueOut hNf Γ Λ_i W_i' W_o) (regGlueOut hNf Γ Λ_i W_i' W_o') Vc hW hW0 hd
                (hflat W_i' W_o' c₀₀).1 (hflat W_i' W_o c₀₁).1
                (hflat W_i' W_o' c₀₀).2 (hflat W_i' W_o c₀₁).2
                (hforce W_i' W_o W_o' c₀₁ c₀₀) hs1 hs2
            have hpref : 0 ≤ κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o') :=
              mul_nonneg (mul_nonneg (mul_nonneg hi.le hi'.le) ho.le) ho'.le
            have hm := mul_le_mul_of_nonneg_left h4 hpref
            calc (κ_in W_i * κ_out (bOf W_o)) * T (regGlueOut hNf Γ Λ_i W_i W_o) *
                  ((κ_in W_i' * κ_out (bOf W_o')) * T (regGlueOut hNf Γ Λ_i W_i' W_o'))
                = (κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o')) *
                    (T (regGlueOut hNf Γ Λ_i W_i W_o) *
                      T (regGlueOut hNf Γ Λ_i W_i' W_o')) := by ring
              _ ≤ (κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o')) *
                    (C * (T (regGlueOut hNf Γ Λ_i W_i W_o') *
                      T (regGlueOut hNf Γ Λ_i W_i' W_o))) := hm
              _ = C * (((κ_in W_i * κ_out (bOf W_o')) * T (regGlueOut hNf Γ Λ_i W_i W_o')) *
                    ((κ_in W_i' * κ_out (bOf W_o)) *
                      T (regGlueOut hNf Γ Λ_i W_i' W_o))) := by ring
  exact stepSetCondExpectW_two_sided_of_mixed_cutoff G hNf Γ Λ_i hdisj_Γi hs hs_conj a
    hWg_m hF_m hχΓ_m hWg_b hF_b hχΓ_b hWg0 hF0 hW_inv hF_inv hχΓ_inv hF_loc Vc C hmix_χ
    S hS U₀ hpos U

end

end Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D
