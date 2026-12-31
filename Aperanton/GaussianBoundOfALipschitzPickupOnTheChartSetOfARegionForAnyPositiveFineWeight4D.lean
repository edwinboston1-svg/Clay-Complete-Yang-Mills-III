/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
import Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D

/-!
# The Gaussian bounds of a Lipschitz pickup on the chart set of a region for any positive fine
# weight

Namespace
`Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D`.

## What it binds

The box mean `boxProbExpect` and the bounds of the moments of a Lipschitz function under a
potential with a modulus of midpoint convexity (`MidConvexOn`, root 868;
`maurey_box_strong_midpoint_convex_subgaussian_mgf`, root 639;
`boxProbExpect_variance_le_of_midpoint_convex`, root 865; `boxProbExpect_exp_centered_sq_le`,
root 889); the chart form of the conditional mean on the chart set `regInChartSet4D` of a region
for a continuous positive fine weight `W_H` (`nonTreeIn_regInChartSet_weighted_ratio_eq`, root
2528), with the chart potential `regStapledChartNegLogDensity` of the region (root 852); the
Lipschitz bound of a weighted sum of functions of the plaquettes in the chart coordinates
(`curvedBlockFibrePlaqDipole_lipschitz_l2`, root 841) and the embedding of the chart coordinates
of a region (`embedRegChartVec_laws`, root 852); the modulus of the chart potential of one step
from Wilson's weight (`regStapledChartNegLogDensity_collar_midpoint_strong_convex`, root 852);
the weight `towerLevelWeight` of a level of a ladder of block steps (root 845); the regional chart
potential `stepChartPot` of a step at a fine weight with its written-out form `stepChartPot_eq`
(root 2591).

## What it proves

Write `Num F` for the integral over the chart set of the region of kernel times Wilson's weight
times `W_H F` (`regChartNumW`), `Den` for the integral of kernel times Wilson's weight times
`W_H` (`regChartDenW`), `E F = Num F / Den` for the conditional mean on the chart set, `P_H` for
the potential `regStapledChartNegLogDensity - log W_H` at the chart field, and call a continuous
`F_H` of the fine field a pickup with the constant `Lip` when its value at the chart field is
`Lip`-Lipschitz in the chart coordinates of the region on the chart box.

1. ON A BOX (`boxMean_exp_centred_le`, `boxMean_exp_mul_exp_neg_le`, `boxMean_cosh_centred_le`,
   `boxMean_centred_sq_le`). For a continuous potential `P` with the modulus `κ > 0` on the box
   `[a, b]^D`, `a < b`, and a continuous `f` that is `Lip`-Lipschitz on the box: the box mean of
   `exp (t (f - mean f))` is at most `exp (Lip² t² / κ)`; the product of the box means of
   `exp (t f)` and `exp (-t f)` is at most the same; the box mean of `cosh (t (f - mean f))` is
   at most the same; the box mean of `(f - mean f)²` is at most `Lip² / κ`.
2. THE TWO INTEGRALS AND THE CHART FORM (`regChartNumW`, `regChartDenW`,
   `regChartNumW_div_regChartDenW_eq_boxProbExpect`, `regChart_continuity`,
   `regChart_centred_transfer`). `E F_H` is the box mean of `F_H` at the chart field under `P_H`
   (root 2528 in these letters); `P_H` and `F_H` at the chart field are continuous in the chart
   coordinates; for a continuous `Φ` of a real number, `E (Φ (F_H - E F_H))` is the box mean
   under `P_H` of `Φ` of the chart form of `F_H` less its box mean.
3. THE GAUSSIAN BOUNDS OF A PICKUP ON THE CHART SET, FOR ANY POSITIVE FINE WEIGHT
   (`regChart_exp_centred_le`, `regChart_exp_mul_exp_neg_le`, `regChart_cosh_centred_le`,
   `regChart_centred_sq_le`, `regChart_exp_centred_sq_le`). If `P_H` has the modulus `κ > 0` on
   the chart box and `F_H` is a pickup with the constant `Lip ≥ 0`, then for every `t`:
   `E (exp (t (F_H - E F_H))) ≤ exp (Lip² t² / κ)`,
   `E (exp (t F_H)) E (exp (-t F_H)) ≤ exp (Lip² t² / κ)`,
   `E (cosh (t (F_H - E F_H))) ≤ exp (Lip² t² / κ)`, `E ((F_H - E F_H)²) ≤ Lip² / κ`, and for
   `u ≥ 0` with `8 Lip² u ≤ κ`: `E (exp (u (F_H - E F_H)²)) ≤ exp (2 u Lip² / κ)`.
4. A WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES (`regChart_plaqDipole_lipschitz`,
   `regChart_plaqDipole_pickup_lipschitz`, `regChart_plaqDipole_exp_centred_le`,
   `regChart_plaqDipole_cosh_centred_le`, `regChart_plaqDipole_exp_centred_sq_le`). For weights
   `W_p` of the plaquettes and functions `φ p` of the carrier that are `1`-Lipschitz in the
   Frobenius norm, with `sqrt (blockFibreLieDim L) r_sf ≤ 1/44`: the sum over the plaquettes of
   `W_p p` times `φ p` of the plaquette holonomy of the chart field of a region is Lipschitz in
   the chart coordinates of the region with the constant `sqrt (384 ∑ W_p²)`; hence, for `F_H`
   that sum and `P_H` with the modulus `κ`, the first, the third and the fifth bound of 3 hold
   with `384 ∑ W_p²` in the place of `Lip²`.
5. THE BASE (`wilson_regChartPot_midConvexOn`, `wilson_regChart_plaqDipole_cosh_centred_le`).
   For Wilson's weight alone (`W_H = 1`) and the sharpness `a_ker β` of the step, under the
   collar conditions of root 852 (the background within `2 r_plaq` of the unit on the plaquettes
   of the collar of the region; the coarse field within `2 r_align` of the stapled paths of the
   background on the active coarse links;
   `2 sqrt (blockFibreLieDim L) r_sf + r_plaq + r_align ≤
   sharpNonTreeCoercivityConst a_ker / (10^12 d)`; `0 < a_ker ≤ 1 / (10^17 d²)`; `β ≥ 0`;
   `sqrt (blockFibreLieDim L) r_sf ≤ r_0`): `P_H` has the modulus `kappaStapledChart L a_ker β`,
   and the conditional mean on the chart set of `cosh (t (F_H - E F_H))`, `F_H` the weighted sum
   of 4, is at most `exp (384 ∑ W_p² t² / kappaStapledChart L a_ker β)`.
6. IN THE LETTERS OF THE CLASS OF A LEVEL (`midConvexOn_of_stepChartPot`,
   `stepChartPot_plaqDipole_cosh_centred_le`, `ladderLevel_regChart_plaqDipole_cosh_centred_le`).
   A modulus `κ` of the regional chart potential `stepChartPot` of a step at a fine weight `W_H`
   (root 2591) is the modulus of `P_H` at the coupling zero in Wilson's factor. With such a
   modulus `κ > 0`, for `F_H` the weighted sum of 4 and the coupling zero in Wilson's factor, the
   conditional mean on the chart set of `cosh (t (F_H - E F_H))` is at most
   `exp (384 ∑ W_p² t² / κ)`; the same holds for the weight
   `towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1)` of the level `k + 1`
   of a ladder as `W_H`, with the boxes of the levels `k` and `k + 1`.

## The row

Root 639 bounds the exponential moments of a Lipschitz function on a box under a modulus of
midpoint convexity. Root 2528 writes the conditional mean on the chart set of a region, for any
continuous positive fine weight, as a box mean under the chart potential of the region less the
logarithm of the weight; roots 2536 and 2586 compare such means at two exteriors. Root 852
bounds the exponential moment of the weighted sum of invariant functions of the plaquettes for
Wilson's weight (`condFluctExpect_regChartEvent_plaqDipole_subgaussian_mgf`), and root 845
composes bounds of the conditional moments of the levels of a ladder into a bound under
Wilson's mean (`iterTowerExpect4D_adapted_subgaussian_mgf_composition`, with its hypothesis
`hstep_mgf` on the conditional moments of each level). Statements 3, 4 and 6 are bounds of the
conditional moments on the chart set for the weight of every level: their hypothesis is the
modulus of the chart potential of the level on the chart box; statement 5 is that hypothesis at
Wilson's weight. Root 1713 bounds the exponential moments of the transported currents under
Wilson's mean by the reflection of Wilson's weight in a plane of links (`wilson_cosh`);
statements 3 and 4 have the same shape for the weight of a level in the conditional form,
centred at the conditional mean given the links outside the region and the coarse field, with
the modulus in the place of the coupling.

## The constants at the values the hypotheses force

In 3 the exponent is `Lip² t² / κ`: a pickup that moves by at most `Lip` per unit of the chart
coordinates has, given the outside, a conditional variance at most `Lip² / κ`. In 4
`Lip² = 384 ∑ W_p²`: a current of root 1713 at a fixed direction `x`, half of the character at
`x h⁻¹` less the character at `x⁻¹ h⁻¹`, is `sqrt d`-Lipschitz in the Frobenius norm, so that
weights `w` of the links give `384 d ∑ w²` over the modulus, against `d ∑ w²` over the coupling
in `wilson_cosh`. In 5 `kappaStapledChart L a_ker β` is
`(β / 8) sharpNonTreeCoercivityConst a_ker + killingRatio L / 48`, with
`sharpNonTreeCoercivityConst a_ker ≤ a_ker / 64`; at the admitted sharpness
`a_ker ≤ 1 / (10^17 d²)` its first term is at most `β / (5.12 · 10^19 d²)`. For one plaquette
function of size `d` (`384 ∑ W_p² = 384 d`) the variance bound `384 d / κ` is below the square
`d²` of its size when `κ > 384 / d`; by the first term alone that asks `β` above `1.9 · 10^22 d`.

## The controls

With `t = 0` the three exponential statements of 3 read `1 ≤ 1`. For a pickup that is constant
on the chart box (`Lip = 0`) they read: the centred exponential moment is at most one, and the
variance is at most zero. With `W_H = 1` and the modulus of 5, the third statement of 4 has the
constant `384 ∑ W_p² / kappaStapledChart L a_ker β` of root 852, on the chart set at one
exterior and one coarse field, for functions `φ p` that need not be invariant under
conjugation. For `k ≥ r` the weight of 6 is Wilson's weight at `β₀`
(`towerLevelWeight_top`).

## The field it works towards

The Gaussian bound of the currents under the law of a level: the sixth of the readings of
Wilson's weight in the laws at the scale of the lattice (the pair of two cubes, root 1800; the
triple, root 2272; the stress cube, root 2451), for the laws of the pair of two stress cubes and
of the third cumulant under the weight of a level, and through them the four-point conjunct of
the second premise of the end theorems (`StressExcessAtLargeRungs`, root 2489). Statements 3, 4
and 6 hold under a modulus of the chart potential of the level; statement 5 holds at Wilson's
weight under the collar conditions of root 852.

## The names it supplies

`boxMean_exp_centred_le`; `boxMean_exp_mul_exp_neg_le`; `boxMean_cosh_centred_le`;
`boxMean_centred_sq_le`; `regChartNumW`; `regChartDenW`;
`regChartNumW_div_regChartDenW_eq_boxProbExpect`; `regChart_continuity`;
`regChart_centred_transfer`; `regChart_exp_centred_le`; `regChart_exp_mul_exp_neg_le`;
`regChart_cosh_centred_le`; `regChart_centred_sq_le`; `regChart_exp_centred_sq_le`;
`regChart_plaqDipole_lipschitz`; `regChart_plaqDipole_pickup_lipschitz`;
`regChart_plaqDipole_exp_centred_le`; `regChart_plaqDipole_cosh_centred_le`;
`regChart_plaqDipole_exp_centred_sq_le`; `wilson_regChartPot_midConvexOn`;
`wilson_regChart_plaqDipole_cosh_centred_le`; `midConvexOn_of_stepChartPot`;
`stepChartPot_plaqDipole_cosh_centred_le`; `ladderLevel_regChart_plaqDipole_cosh_centred_le`.

## The domain of the statements

Statement 1: every box `[a, b]^D` with `a < b`, every continuous potential and function.
Statements 2 to 4: every compact connected simple Lie group in the frame of the library, every
pair of boxes with `Nf = 2 Nc`, every region, every background, every exterior, every coarse
field, every sharpness and coupling, every continuous positive fine weight. Statement 5:
Wilson's weight of such a group under the collar conditions of root 852. Statement 6: every
continuous positive fine weight at the coupling zero in Wilson's factor, and every level of
every ladder of block steps of such a group.
-/

set_option autoImplicit false

namespace Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D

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
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D

/-! ## Section 1. A box: the Gaussian bounds of a Lipschitz function under a midpoint modulus -/

/-- **(1) `boxMean_exp_centred_le`.** THE CENTRED EXPONENTIAL MOMENT ON A BOX. For a continuous
    potential `P` with the modulus `κ > 0` on `[a, b]^D` and a continuous `f` that is
    `Lip`-Lipschitz on the box: the box mean of `exp (t (f - mean f))` is at most
    `exp (Lip² t² / κ)`. -/
theorem boxMean_exp_centred_le {D : ℕ} {a b κ Lip : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLip : 0 ≤ Lip) {P f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hf : Continuous f)
    (hmid : MidConvexOn D a b P κ)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ Lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) (t : ℝ) :
    boxProbExpect D a b P (fun x ↦ Real.exp (t * (f x - boxProbExpect D a b P f))) ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) :=
  (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hLip hP hf hmid hlip t).2

/-- **(1) `boxMean_exp_mul_exp_neg_le`.** THE PRODUCT OF THE TWO EXPONENTIAL MOMENTS ON A BOX:
    under the hypotheses of `boxMean_exp_centred_le`, the product of the box means of
    `exp (t f)` and of `exp (-t f)` is at most `exp (Lip² t² / κ)`. -/
theorem boxMean_exp_mul_exp_neg_le {D : ℕ} {a b κ Lip : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLip : 0 ≤ Lip) {P f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hf : Continuous f)
    (hmid : MidConvexOn D a b P κ)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ Lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) (t : ℝ) :
    boxProbExpect D a b P (fun x ↦ Real.exp (t * f x)) *
        boxProbExpect D a b P (fun x ↦ Real.exp (-(t * f x))) ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) :=
  (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hLip hP hf hmid hlip t).1

/-- **(1) `boxMean_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE ON A BOX: under the
    hypotheses of `boxMean_exp_centred_le`, the box mean of `cosh (t (f - mean f))` is at most
    `exp (Lip² t² / κ)`. -/
theorem boxMean_cosh_centred_le {D : ℕ} {a b κ Lip : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLip : 0 ≤ Lip) {P f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hf : Continuous f)
    (hmid : MidConvexOn D a b P κ)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ Lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) (t : ℝ) :
    boxProbExpect D a b P (fun x ↦ Real.cosh (t * (f x - boxProbExpect D a b P f))) ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P f := ⟨_, rfl⟩
  have h1 := boxMean_exp_centred_le hlt hκ hLip hP hf hmid hlip t
  have h2 := boxMean_exp_centred_le hlt hκ hLip hP hf hmid hlip (-t)
  rw [← hm] at h1 h2 ⊢
  have hsq : Lip ^ 2 * (-t) ^ 2 / κ = Lip ^ 2 * t ^ 2 / κ := by ring
  rw [hsq] at h2
  have c1 : Continuous (fun x : Fin D → ℝ ↦ Real.exp (t * (f x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))
  have c2 : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-t * (f x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))
  have d1 : Continuous (fun x : Fin D → ℝ ↦ (1 / 2 : ℝ) * Real.exp (t * (f x - m))) :=
    continuous_const.mul c1
  have d2 : Continuous (fun x : Fin D → ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t * (f x - m))) :=
    continuous_const.mul c2
  have e : (fun x : Fin D → ℝ ↦ Real.cosh (t * (f x - m))) =
      fun x ↦ (1 / 2 : ℝ) * Real.exp (t * (f x - m)) +
        (1 / 2 : ℝ) * Real.exp (-t * (f x - m)) := by
    funext x
    rw [Real.cosh_eq, ← neg_mul]
    ring
  rw [e, boxProbExpect_add hP d1 d2, boxProbExpect_const_mul hP c1 (1 / 2),
    boxProbExpect_const_mul hP c2 (1 / 2)]
  linarith

/-- **(1) `boxMean_centred_sq_le`.** THE VARIANCE ON A BOX: under the hypotheses of
    `boxMean_exp_centred_le`, the box mean of `(f - mean f)²` is at most `Lip² / κ`. -/
theorem boxMean_centred_sq_le {D : ℕ} {a b κ Lip : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLip : 0 ≤ Lip) {P f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hf : Continuous f)
    (hmid : MidConvexOn D a b P κ)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ Lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    boxProbExpect D a b P (fun x ↦ (f x - boxProbExpect D a b P f) ^ 2) ≤
      Lip ^ 2 / κ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P f := ⟨_, rfl⟩
  rw [← hm, boxProbExpect_centered_sq hlt hP hf m hm, hm]
  exact boxProbExpect_variance_le_of_midpoint_convex hlt hκ hLip hP hf hmid hlip

/-! ## Section 2. The two integrals over the chart set of a region and their chart form -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(2) `regChartNumW`.** The integral over the chart set of a region of kernel times
    Wilson's weight times a fine weight `W_H` times a function `F_H` of the fine field. -/
abbrev regChartNumW (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (W_H F_H : (Link4D Nf → carrierRange L) → ℝ) : ℝ :=
  ∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        (W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) *
          F_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)))
    ∂(nonTreeInHaar4D G Nc Nf hNf Λ)

/-- **(2) `regChartDenW`.** The integral over the chart set of a region of kernel times
    Wilson's weight times a fine weight `W_H`. -/
abbrev regChartDenW (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (W_H : (Link4D Nf → carrierRange L) → ℝ) : ℝ :=
  ∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        W_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
    ∂(nonTreeInHaar4D G Nc Nf hNf Λ)

/-- **(2) `regChartNumW_div_regChartDenW_eq_boxProbExpect`.** THE CONDITIONAL MEAN ON THE CHART
    SET IS A BOX MEAN (root 2528 in the letters of this module): the quotient of the two
    integrals is the box mean of `F_H` at the chart field under the chart potential of the
    region less `log W_H` at the chart field. -/
theorem regChartNumW_div_regChartDenW_eq_boxProbExpect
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
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H =
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
          Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))))
        (fun x_Λ ↦ F_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ))) :=
  nonTreeIn_regInChartSet_weighted_ratio_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF

/-- **(2) `regChart_continuity`.** The chart potential of the region less `log W_H` at the
    chart field, and `F_H` at the chart field, are continuous in the chart coordinates. -/
theorem regChart_continuity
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
    Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
          Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ)))) ∧
      Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        F_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ))) := by
  obtain ⟨-, -, hPc, -⟩ :=
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have hgc : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ)) :=
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Λ).1
  exact ⟨hPc.sub ((hW.comp hgc).log fun x ↦ (hW0 _).ne'), hF.comp hgc⟩

/-- **(2) `regChart_centred_transfer`.** THE TRANSFER OF A CENTRED FUNCTION. For a continuous
    `Φ` of a real number: the conditional mean on the chart set of `Φ (F_H - E F_H)` is the box
    mean, under the chart potential of the region less `log W_H`, of `Φ` of the chart form of
    `F_H` less its box mean. -/
theorem regChart_centred_transfer
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Φ (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H)) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H =
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
          Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))))
        (fun x_Λ ↦ Φ (F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ)) -
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
              Real.log (W_H (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
                (embedRegChartVec L hNf Λ x_Λ))))
            (fun x_Λ ↦ F_H (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ))))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
      regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H := ⟨_, rfl⟩
  have hmb := hm.trans (regChartNumW_div_regChartDenW_eq_boxProbExpect L hNf Λ a β W_bg_Λ
    hr_pos hr_lt Vc W_out hW hW0 hF)
  have hΨ : Continuous (fun U : Link4D Nf → carrierRange L ↦ Φ (F_H U - m)) :=
    hΦ.comp (hF.sub continuous_const)
  rw [← hm, ← hmb]
  exact regChartNumW_div_regChartDenW_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc
    W_out hW hW0 hΨ

/-! ## Section 3. The Gaussian bounds of a pickup on the chart set, for any positive fine
    weight -/

/-- **(3) `regChart_exp_centred_le`.** THE CENTRED EXPONENTIAL MOMENT ON THE CHART SET. If the
    chart potential of the region less `log W_H` has the modulus `κ > 0` on the chart box and
    the chart form of `F_H` is `Lip`-Lipschitz on the box, the conditional mean on the chart
    set of `exp (t (F_H - E F_H))` is at most `exp (Lip² t² / κ)`. -/
theorem regChart_exp_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ Lip : ℝ} (hκ : 0 < κ) (hLip : 0 ≤ Lip)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (hlip : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Lip * Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2))
    (t : ℝ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.exp (t * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H))) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) := by
  obtain ⟨hPc, hfc⟩ := regChart_continuity L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
  have hΦ : Continuous (fun z : ℝ ↦ Real.exp (t * z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (regChart_centred_transfer L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
    hΦ).trans_le (boxMean_exp_centred_le (by linarith) hκ hLip hPc hfc hmid hlip t)

/-- **(3) `regChart_exp_mul_exp_neg_le`.** THE PRODUCT OF THE TWO EXPONENTIAL MOMENTS ON THE
    CHART SET: under the hypotheses of `regChart_exp_centred_le`, the product of the conditional
    means of `exp (t F_H)` and of `exp (-t F_H)` is at most `exp (Lip² t² / κ)`. -/
theorem regChart_exp_mul_exp_neg_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ Lip : ℝ} (hκ : 0 < κ) (hLip : 0 ≤ Lip)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (hlip : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Lip * Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2))
    (t : ℝ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H (fun U ↦ Real.exp (t * F_H U)) /
          regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H *
        (regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
            (fun U ↦ Real.exp (-(t * F_H U))) /
          regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H) ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) := by
  obtain ⟨hPc, hfc⟩ := regChart_continuity L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
  have h1 : Continuous (fun U : Link4D Nf → carrierRange L ↦ Real.exp (t * F_H U)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have h2 : Continuous (fun U : Link4D Nf → carrierRange L ↦ Real.exp (-(t * F_H U))) :=
    Real.continuous_exp.comp (continuous_const.mul hF).neg
  rw [regChartNumW_div_regChartDenW_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
      hW hW0 h1,
    regChartNumW_div_regChartDenW_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
      hW hW0 h2]
  exact boxMean_exp_mul_exp_neg_le (by linarith) hκ hLip hPc hfc hmid hlip t

/-- **(3) `regChart_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE ON THE CHART SET: under
    the hypotheses of `regChart_exp_centred_le`, the conditional mean on the chart set of
    `cosh (t (F_H - E F_H))` is at most `exp (Lip² t² / κ)`. -/
theorem regChart_cosh_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ Lip : ℝ} (hκ : 0 < κ) (hLip : 0 ≤ Lip)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (hlip : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Lip * Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2))
    (t : ℝ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.cosh (t * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H))) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (Lip ^ 2 * t ^ 2 / κ) := by
  obtain ⟨hPc, hfc⟩ := regChart_continuity L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
  have hΦ : Continuous (fun z : ℝ ↦ Real.cosh (t * z)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  exact (regChart_centred_transfer L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
    hΦ).trans_le (boxMean_cosh_centred_le (by linarith) hκ hLip hPc hfc hmid hlip t)

/-- **(3) `regChart_centred_sq_le`.** THE CONDITIONAL VARIANCE ON THE CHART SET: under the
    hypotheses of `regChart_exp_centred_le`, the conditional mean on the chart set of
    `(F_H - E F_H)²` is at most `Lip² / κ`. -/
theorem regChart_centred_sq_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ Lip : ℝ} (hκ : 0 < κ) (hLip : 0 ≤ Lip)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (hlip : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Lip * Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2)) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H) ^ 2) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Lip ^ 2 / κ := by
  obtain ⟨hPc, hfc⟩ := regChart_continuity L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
  have hΦ : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  exact (regChart_centred_transfer L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
    hΦ).trans_le (boxMean_centred_sq_le (by linarith) hκ hLip hPc hfc hmid hlip)

/-- **(3) `regChart_exp_centred_sq_le`.** THE EXPONENTIAL MOMENT OF THE CENTRED SQUARE ON THE
    CHART SET: under the hypotheses of `regChart_exp_centred_le`, for `u ≥ 0` with
    `8 Lip² u ≤ κ`, the conditional mean on the chart set of `exp (u (F_H - E F_H)²)` is at
    most `exp (2 u Lip² / κ)`. -/
theorem regChart_exp_centred_sq_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ Lip : ℝ} (hκ : 0 < κ) (hLip : 0 ≤ Lip)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (hlip : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Lip * Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2))
    {u : ℝ} (hu : 0 ≤ u) (huκ : 8 * Lip ^ 2 * u ≤ κ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.exp (u * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H) ^ 2)) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (2 * u * (Lip ^ 2 / κ)) := by
  obtain ⟨hPc, hfc⟩ := regChart_continuity L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
  have hΦ : Continuous (fun z : ℝ ↦ Real.exp (u * z ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  exact (regChart_centred_transfer L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF
    hΦ).trans_le
    (boxProbExpect_exp_centered_sq_le (by linarith) hκ hLip hPc hfc hmid hlip hu huκ)

/-! ## Section 4. A weighted sum of functions of the plaquettes -/

/-- **(4) `regChart_plaqDipole_lipschitz`.** THE LIPSCHITZ CONSTANT OF A WEIGHTED SUM OF
    FUNCTIONS OF THE PLAQUETTES IN THE CHART COORDINATES OF A REGION. For functions `φ p` of the
    carrier that are `1`-Lipschitz in the Frobenius norm and
    `sqrt (blockFibreLieDim L) r_sf ≤ 1/44`: on the chart box of a region the sum of `W_p p`
    times `φ p` of the plaquette holonomy of the chart field moves by at most
    `sqrt (384 ∑ W_p²)` times the Euclidean distance of the chart coordinates of the region. -/
theorem regChart_plaqDipole_lipschitz
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf) :
    |(∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)) p)) -
        ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)) p)| ≤
      Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
        Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2) := by
  obtain ⟨-, hadd, hsmul, hbox, hnorm, -⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨-, hl⟩ := curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf hr44
  have h : |(∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)) p)) -
        ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)) p)| ≤
      Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
        Real.sqrt (∑ i : Fin (blockFibreDim L Nc Nf),
          (embedRegChartVec L hNf Λ x i - embedRegChartVec L hNf Λ y i) ^ 2) :=
    hl _ _ (hbox hrsf x hx) (hbox hrsf y hy)
  have hsq : (∑ i : Fin (blockFibreDim L Nc Nf),
        (embedRegChartVec L hNf Λ x i - embedRegChartVec L hNf Λ y i) ^ 2) =
      ∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2 := by
    have h1 : (∑ i : Fin (blockFibreDim L Nc Nf),
          (embedRegChartVec L hNf Λ x i - embedRegChartVec L hNf Λ y i) ^ 2) =
        ∑ i : Fin (blockFibreDim L Nc Nf),
          (embedRegChartVec L hNf Λ (x + (-1 : ℝ) • y) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hadd, hsmul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hnorm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq] at h
  exact h

/-- **(4) `regChart_plaqDipole_pickup_lipschitz`.** A pickup that is the weighted sum of
    functions of the plaquettes has the constant `sqrt (384 ∑ W_p²)`: the Lipschitz bound of
    `regChart_plaqDipole_lipschitz` at the chart field of a region with its background and
    exterior, for a function `F_H` of the fine field that is that sum. -/
theorem regChart_plaqDipole_pickup_lipschitz
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    {F_H : (Link4D Nf → carrierRange L) → ℝ}
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p)) :
    ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x)) -
          F_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ y))| ≤
        Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
          Real.sqrt (∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2) := by
  intro x y hx hy
  rw [hFH, hFH]
  exact regChart_plaqDipole_lipschitz L hNf Λ _ W_p φ hφ_lip hrsf hr44 x y hx hy

/-- **(4) `regChart_plaqDipole_exp_centred_le`.** THE CENTRED EXPONENTIAL MOMENT OF A WEIGHTED
    SUM OF FUNCTIONS OF THE PLAQUETTES ON THE CHART SET, FOR ANY POSITIVE FINE WEIGHT. If the
    chart potential of the region less `log W_H` has the modulus `κ > 0` on the chart box,
    `sqrt (blockFibreLieDim L) r_sf ≤ 1/44`, the functions `φ p` are `1`-Lipschitz in the
    Frobenius norm and `F_H` is the sum of `W_p p` times `φ p` of the plaquette holonomies: the
    conditional mean on the chart set of `exp (t (F_H - E F_H))` is at most
    `exp (384 ∑ W_p² t² / κ)`. -/
theorem regChart_plaqDipole_exp_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p))
    (t : ℝ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.exp (t * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H))) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * t ^ 2 / κ) := by
  have hnn : (0 : ℝ) ≤ 384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  have hlip := regChart_plaqDipole_pickup_lipschitz L hNf Λ W_bg_Λ W_out W_p φ hφ_lip
    hr_pos.le hr44 hFH
  have h := regChart_exp_centred_le L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF hκ
    (Real.sqrt_nonneg _) hmid hlip t
  rwa [Real.sq_sqrt hnn] at h

/-- **(4) `regChart_plaqDipole_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE OF A WEIGHTED
    SUM OF FUNCTIONS OF THE PLAQUETTES ON THE CHART SET, FOR ANY POSITIVE FINE WEIGHT: under the
    hypotheses of `regChart_plaqDipole_exp_centred_le`, the conditional mean on the chart set of
    `cosh (t (F_H - E F_H))` is at most `exp (384 ∑ W_p² t² / κ)`. -/
theorem regChart_plaqDipole_cosh_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p))
    (t : ℝ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.cosh (t * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H))) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * t ^ 2 / κ) := by
  have hnn : (0 : ℝ) ≤ 384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  have hlip := regChart_plaqDipole_pickup_lipschitz L hNf Λ W_bg_Λ W_out W_p φ hφ_lip
    hr_pos.le hr44 hFH
  have h := regChart_cosh_centred_le L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF hκ
    (Real.sqrt_nonneg _) hmid hlip t
  rwa [Real.sq_sqrt hnn] at h

/-- **(4) `regChart_plaqDipole_exp_centred_sq_le`.** THE EXPONENTIAL MOMENT OF THE CENTRED
    SQUARE OF A WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES ON THE CHART SET: under the
    hypotheses of `regChart_plaqDipole_exp_centred_le`, for `u ≥ 0` with
    `8 (384 ∑ W_p²) u ≤ κ`, the conditional mean on the chart set of `exp (u (F_H - E F_H)²)`
    is at most `exp (2 u 384 ∑ W_p² / κ)`. -/
theorem regChart_plaqDipole_exp_centred_sq_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p))
    {u : ℝ} (hu : 0 ≤ u)
    (huκ : 8 * (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) * u ≤ κ) :
    regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.exp (u * (F_H U -
          regChartNumW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H) ^ 2)) /
        regChartDenW L hNf Λ a β W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (2 * u * (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) / κ)) := by
  have hnn : (0 : ℝ) ≤ 384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  have hlip := regChart_plaqDipole_pickup_lipschitz L hNf Λ W_bg_Λ W_out W_p φ hφ_lip
    hr_pos.le hr44 hFH
  have huκ' : 8 * Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) ^ 2 * u ≤ κ := by
    rw [Real.sq_sqrt hnn]
    exact huκ
  have h := regChart_exp_centred_sq_le L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF hκ
    (Real.sqrt_nonneg _) hmid hlip hu huκ'
  rwa [Real.sq_sqrt hnn] at h

/-! ## Section 5. The base: Wilson's weight -/

/-- **(5) `wilson_regChartPot_midConvexOn`.** THE MODULUS AT WILSON'S WEIGHT. For Wilson's
    weight alone (`W_H = 1`) and the sharpness `a_ker β`, under the collar conditions of root
    852, the chart potential of the region less `log 1` has the modulus
    `kappaStapledChart L a_ker β > 0` on the chart box: the hypothesis `hmid` of the statements
    of Sections 3 and 4 at `W_H = 1`. -/
theorem wilson_regChartPot_midConvexOn (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        0 < kappaStapledChart L a_ker β ∧
        MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ -
            Real.log 1) (kappaStapledChart L a_ker β) := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, h852⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ W_out V ha ha' hβ hr hrp hra hrm
    hplaq halign hcap
  obtain ⟨hκ, -, hmidW⟩ :=
    h852 hNf Λ W_bg_Λ W_out V ha ha' hβ hr hrp hra hrm hplaq halign hcap
  refine ⟨hκ, ?_⟩
  intro x y hx hy
  simp only [Real.log_one, sub_zero]
  exact hmidW x y hx hy

/-- **(5) `wilson_regChart_plaqDipole_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE OF A
    WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES AT WILSON'S WEIGHT. Under the collar conditions
    of root 852, for functions `φ p` that are `1`-Lipschitz in the Frobenius norm and `F_H` the
    sum of `W_p p` times `φ p` of the plaquette holonomies: the conditional mean on the chart
    set, for Wilson's weight alone, of `cosh (t (F_H - E F_H))` is at most
    `exp (384 ∑ W_p² t² / kappaStapledChart L a_ker β)`. -/
theorem wilson_regChart_plaqDipole_cosh_centred_le (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G)
        (W_p : Plaquette4D Nf → ℝ)
        (φ : Plaquette4D Nf → carrierRange L → ℝ)
        {F_H : (Link4D Nf → carrierRange L) → ℝ},
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        Continuous F_H →
        (∀ U : Link4D Nf → carrierRange L,
          F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p)) →
        ∀ t : ℝ,
          regChartNumW L hNf Λ (a_ker * β) β W_bg_Λ r_sf V W_out (fun _ ↦ 1)
              (fun U ↦ Real.cosh (t * (F_H U -
                regChartNumW L hNf Λ (a_ker * β) β W_bg_Λ r_sf V W_out (fun _ ↦ 1) F_H /
                  regChartDenW L hNf Λ (a_ker * β) β W_bg_Λ r_sf V W_out (fun _ ↦ 1)))) /
            regChartDenW L hNf Λ (a_ker * β) β W_bg_Λ r_sf V W_out (fun _ ↦ 1) ≤
          Real.exp (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * t ^ 2 /
            kappaStapledChart L a_ker β) := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hbase⟩ := wilson_regChartPot_midConvexOn L
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ W_out V W_p φ F_H ha ha' hβ hr hrp
    hra hrm hplaq halign hcap hφ_lip hF hFH t
  obtain ⟨hκ, hmid⟩ :=
    hbase hNf Λ W_bg_Λ W_out V ha ha' hβ hr.le hrp hra hrm hplaq halign hcap
  exact regChart_plaqDipole_cosh_centred_le L hNf Λ (a_ker * β) β W_bg_Λ hr
    (lt_of_le_of_lt hrm hr0lt) V W_out (W_H := fun _ ↦ 1) continuous_const
    (fun _ ↦ one_pos) hF hκ hmid W_p φ hφ_lip
    (hrm.trans (hr0100.trans (by norm_num))) hFH t

/-! ## Section 6. In the letters of the class of a level: the regional chart potential of a step
    and the weight of a level of a ladder -/

/-- **(6) `midConvexOn_of_stepChartPot`.** A MODULUS OF THE REGIONAL CHART POTENTIAL OF A STEP
    IS THE MODULUS THE STATEMENTS OF SECTIONS 3 AND 4 READ AT THE COUPLING ZERO: if
    `stepChartPot` of root 2591 at a fine weight `W_H` has the modulus `κ` on the chart box, so
    has the chart potential of the region at the coupling zero less `log W_H` at the chart
    field. -/
theorem midConvexOn_of_stepChartPot
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ}
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} {κ : ℝ}
    (h : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ) :
    MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out Vc x_Λ -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))) κ := by
  intro x y hx hy
  have h' := h x y hx hy
  simp only [stepChartPot_eq] at h'
  exact h'

/-- **(6) `stepChartPot_plaqDipole_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE OF A
    WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES UNDER A MODULUS OF THE REGIONAL CHART POTENTIAL
    OF A STEP. For a continuous positive fine weight `W_H` and the coupling zero in Wilson's
    factor: if `stepChartPot` at `W_H` has the modulus `κ > 0` on the chart box,
    `sqrt (blockFibreLieDim L) r_sf ≤ 1/44`, the functions `φ p` are `1`-Lipschitz in the
    Frobenius norm and `F_H` is the sum of `W_p p` times `φ p` of the plaquette holonomies, the
    conditional mean on the chart set of `cosh (t (F_H - E F_H))` is at most
    `exp (384 ∑ W_p² t² / κ)`. -/
theorem stepChartPot_plaqDipole_cosh_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H)
    {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p))
    (t : ℝ) :
    regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out W_H
        (fun U ↦ Real.cosh (t * (F_H U -
          regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out W_H F_H /
            regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out W_H))) /
        regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out W_H ≤
      Real.exp (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * t ^ 2 / κ) :=
  regChart_plaqDipole_cosh_centred_le L hNf Λ a 0 W_bg_Λ hr_pos hr_lt Vc W_out hW hW0 hF hκ
    (midConvexOn_of_stepChartPot L hNf Λ a W_bg_Λ Vc W_out hmid) W_p φ hφ_lip hr44 hFH t

/-- **(6) `ladderLevel_regChart_plaqDipole_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE OF
    A WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES UNDER THE WEIGHT OF A LEVEL OF A LADDER. For
    the weight of the level `k + 1` of a ladder of block steps, read on the carrier, as the fine
    weight, the boxes of the levels `k` and `k + 1`, and the coupling zero in Wilson's factor:
    if the regional chart potential `stepChartPot` of the step at that weight has the modulus
    `κ > 0` on the chart box, `sqrt (blockFibreLieDim L) r_sf ≤ 1/44`, the functions `φ p` are
    `1`-Lipschitz in the Frobenius norm and `F_H` is the sum of `W_p p` times `φ p` of the
    plaquette holonomies, then the conditional mean on the chart set of
    `cosh (t (F_H - E F_H))` is at most `exp (384 ∑ W_p² t² / κ)`. -/
theorem ladderLevel_regChart_plaqDipole_cosh_centred_le
    (L : IsCompactConnectedSimpleLieGroup G) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    (hNf : ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
    (Λ : Finset (Site4D (scaleBox4D k Nc))) (a : ℝ)
    (W_bg_Λ : NonTreeIn4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D (scaleBox4D k Nc) → G)
    (W_out : NonTreeOut4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hNf Λ → G)
    {F_H : (Link4D (scaleBox4D (k + 1) Nc) → carrierRange L) → ℝ} (hF : Continuous F_H)
    {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a
        (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1))
        W_bg_Λ W_out Vc) κ)
    (W_p : Plaquette4D (scaleBox4D (k + 1) Nc) → ℝ)
    (φ : Plaquette4D (scaleBox4D (k + 1) Nc) → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D (scaleBox4D (k + 1) Nc)) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D (scaleBox4D (k + 1) Nc) → carrierRange L,
      F_H U = ∑ p : Plaquette4D (scaleBox4D (k + 1) Nc),
        W_p p * φ p (plaquetteHolonomy4D U p))
    (t : ℝ) :
    regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
        (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1))
        (fun U ↦ Real.cosh (t * (F_H U -
          regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
              (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1)) F_H /
            regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
              (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1))))) /
        regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
          (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1)) ≤
      Real.exp (384 * (∑ p : Plaquette4D (scaleBox4D (k + 1) Nc), (W_p p) ^ 2) * t ^ 2 /
        κ) := by
  obtain ⟨hWc, hW0, -⟩ := towerLevelWeight_props (carrierRange L) (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) aSeq β₀ Nc r (k + 1)
  exact stepChartPot_plaqDipole_cosh_centred_le L hNf Λ a W_bg_Λ hr_pos hr_lt Vc W_out hWc hW0
    hF hκ hmid W_p φ hφ_lip hr44 hFH t

end

end Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
