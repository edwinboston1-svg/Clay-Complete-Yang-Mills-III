/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
import Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
import Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
import Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
import Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
import Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

/-!
# Couplings of the plaquettes in the chart modulus of a step and in the third number of a rung

Namespace
`Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D`.

## What it binds

Wilson's action with a coupling on every plaquette and the coupling of a sum of the cell field
(`couplingAction`, `couplingAction_add_mul`, `cellCoupling`, `abs_cellCoupling_le`, `faceEquiv`,
`torusTiltMean_eq_expMean`, root 2307); the regional chart potential of a block step at any
positive fine weight (`stepChartPot`, root 2591), midpoint convexity with a modulus
(`MidConvexOn`, root 868), the modulus at Wilson's weight and the centred exponential moments
from a modulus (`wilson_regChartPot_midConvexOn`, `stepChartPot_plaqDipole_cosh_centred_le`, root
2593); bounds of second differences by a form (`SecondDiffLe`, root 2022; roots 2028, 2035;
`sum_norm_sq_blockFibreEuclField`, root 2171); the mean over a set of links and the relative
mixing of a step at any fine weight (`stepSetCondExpectW`, root 2591; `RelativeW`, root 2624);
the component `T₀₀` of the stress field in the faces of a cube and the three numbers of a rung
(`stress00_eq_faces`, `rungStress`, `rungStressThird`, `hasDerivAt_dialCov_reflected_pair`, root
2451); the covariance under an exponential weight (`expCov`, root 817).

## What it holds

1. `abs_midpoint_sub_le_of_secondDiffLe`, `midConvexOn_of_secondDiffLe`: if the second
   differences of `g` on a box are at most a form `q` with `q v ≤ c ∑ v_i²`, then at every
   pair of the box `|g (midpoint) - (g x + g y) / 2| ≤ (c / 8) ∑ (x_i - y_i)²`; `g` and `-g`
   have the modulus `-c` on the box.
2. `stepChartPot_mul_exp_eq`, `stepChartPot_mul_exp_midConvexOn`: the regional chart potential
   of a step at the fine weight `W exp Ψ` is the potential at `W` less `Ψ` at the chart field;
   from a modulus `κ` at `W` and a bound `q v ≤ c ∑ v_i²` of the second differences of `Ψ`
   along the chart: the modulus `κ - c` at `W exp Ψ`.
3. `secondDiffLe_plaquette_regChart`, `secondDiffLe_couplingAction_regChart`,
   `sum_abs_weight_plaqLinkSq_regChart_le`: along the chart of a region of the half side `r`,
   `sqrt m r ≤ 1/16`, the second differences of `couplingAction w` are at most a form that is at
   most `15 sqrt d Λw ∑ v_i²`, `Λw` a bound of the sums of `|w p|` over the plaquettes through a
   link.
4. `stepChartPot_couplings_midConvexOn`, `stepChartPot_couplings_midConvexOn_of_abs_le`,
   `stepChartPot_couplings_plaqDipole_cosh_centred_le` (with `continuous_couplingAction`): THE
   CHART MODULUS AND THE MOMENTS OF A STEP UNDER A CHANGE OF THE COUPLINGS OF THE PLAQUETTES. If
   the potential at a positive fine weight `W_H` has the modulus `κ` on the chart box, the
   potential at `W_H exp (couplingAction w)` has the modulus `κ - 15 sqrt d Λw`, and
   `κ - 90 sqrt d M` for `|w p| ≤ M`; for `180 sqrt d M ≤ κ` the centred exponential moments of
   every weighted sum of `1`-Lipschitz functions of the plaquettes on the chart set are at most
   `exp (384 ∑ W_p² t² / (κ / 2))`, one bound for all couplings of the window.
5. `wilsonBoltzmann4D_mul_exp_couplingAction`, `couplingWeight_stepChartPot_midConvexOn`: AT
   WILSON'S WEIGHT WITH COUPLINGS `b` OF THE PLAQUETTES, `|b p - β| ≤ M`, under the collar
   conditions of root 852, the regional chart potential of the step at the sharpness `a_ker β`
   has the modulus `kappaStapledChart L a_ker β - 90 sqrt d M` on the chart box.
6. `stepSetCondExpectW_mul_of_constant`, `relativeW_mul_iff`, `couplingAction_patchLinks_of_off`,
   `relativeW_couplings_iff`: THE MIXING OFF THE CHANGE. The mean over a set of links does not
   read a factor of the weight that is constant along the set; if no plaquette with `w p ≠ 0`
   has a link in `T`, the step at the fine weight `W exp (couplingAction w)` has the relative
   mixing along `T` with the number `δ` if and only if the step at `W` has it, for couplings
   `w` of any size.
7. `faceSum_eq_couplingAction`, `stressCoupling`, `abs_stressCoupling_le`,
   `stressSum_eq_couplingAction`: A SUM OF THE COMPONENT `T₀₀` OF THE STRESS FIELD IS A WILSON
   ACTION with couplings of the plaquettes, of the size at most `C / (2 s 1)` for coefficients
   of the size at most `C`. `abs_cellCoeffR_le_of_support`: the coefficient of one cell of the
   side `a` is at most `a⁴` times the supremum of the test function. `rungStressCoupling`,
   `rungStress_eq_couplingAction`, `abs_rungStressCoupling_le`: THE SMEARED STRESS FIELD OF A
   RUNG is `couplingAction` with couplings of the size at most `c_R⁻¹ S / (2 s 1)`, `S` the bound
   of the symbol: a number that holds no rung.
8. `hasDerivAt_expCov_rungStressThird`: THE THIRD NUMBER OF A RUNG IS THE DERIVATIVE OF A PAIR
   NUMBER IN THE COUPLINGS: at every rung and for every three symbols, `rungStressThird` is the
   derivative at `lam = 0` of the covariance of the two reflected smeared cube fields under
   Wilson's law with the couplings `β + lam rungStressCoupling p` of the plaquettes.

## From which hypotheses

(1): a bound of second differences on the box. (2): a positive fine weight, a modulus at that
weight, the bound along the chart. (3): `0 ≤ r`, `sqrt m r ≤ 1/16`. (4): the modulus `κ` at the
weight `W_H`, a hypothesis on the weight that is changed; the moments ask a continuous `W_H` and
the half side of root 2593. (5): the hypotheses of `wilson_regChartPot_midConvexOn` on the
sharpness, the radii and the collar; no hypothesis names a modulus. (6): a continuous plaquette
function; the factor without zeros and constant along the set. (7): a class function `s` with
`s (u⁻¹) = s u`; for the bounds `0 < s 1` and, at a rung, a symbol supported in a ball that the
torus of the rung holds. (8): none beyond a faithful carrier and the schedule.

## The constants at the values the hypotheses force

`kappaStapledChart L a_ker β = (β / 8) min (1 / 364) (a_ker / 64) + killingRatio L / 48` (root
844): at `a_ker ≤ 1 / (10¹⁷ d²)` it is `β a_ker / 512 + killingRatio L / 48`. The loss of
statement 5 is at most half of `β a_ker / 512` for `M ≤ β a_ker / (92160 sqrt d)`: the window of
the couplings is a fixed fraction of `β`. With statement 7 the couplings of statement 8 lie in
that window for `|lam| ≤ β a_ker s 1 / (46080 sqrt d c_R⁻¹ S)`, at every rung.

## The controls

`w = 0`: the weight is `W_H exp 0` and the modulus is `κ`. `b p = β + w` at every plaquette:
the weight is Wilson's at the coupling `β + w`, where root 2593 holds the modulus
`kappaStapledChart L a_ker (β + w)`; it differs from the one at `β` by at most `|w| / 2912`,
inside the loss `90 sqrt d |w|`. `g x = x²` in one dimension: `q v = 2 v²`, `c = 2`, and the
defect at the midpoint is `(x - y)² / 4 = (c / 8) (x - y)²`: the constant of statement 1 is
attained. `c x = 1` at every site in statement 7: the sum of `T₀₀` over the torus puts
`1 / (2 s 1)` on the planes through the axis `0` and `-1 / (2 s 1)` on the others
(`cellCoupling_one`, root 2307): the bound of the size is attained.

## The row

Root 2307 writes a sum of the scalar cell field as an action with couplings, and bounds them;
statement 7 is that row for the component `T₀₀`. Root 2035 holds the second differences of
Wilson's action with one coupling. Root 1987 (`midConvexOn_neg_mul_of_bounds`) reads the two
moduli `-c` of a term that statement 1 gives. Root 2451 holds the third number as the derivative
of a covariance tilted by the stress field. Searched on 2026-12-25 over 356371 statements
(`hand_20261210b/tools/allsearch/sg.mjs`): no statement holds a modulus of `stepChartPot` under a
changed fine weight, none equates two means `stepSetCondExpectW` at two weights, and one bounds
the coefficients of a test function (their absolute sum, `sum_abs_cellCoeffR_le`).

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489). By statement 8 the third number
of a rung is read from a pair number under Wilson's law with couplings in a window around `β`; at
a level of a ladder the same tilt by the stress cube of the level keeps the chart modulus and the
moments of the step by statement 4, and its mixing along every screen off the cube by
statement 6. A law of a pair that holds at the weights of the window with constants of the
window gives the third number through the dial.

## The names it supplies

`abs_midpoint_sub_le_of_secondDiffLe`; `midConvexOn_of_secondDiffLe`;
`stepChartPot_mul_exp_eq`; `stepChartPot_mul_exp_midConvexOn`;
`secondDiffLe_plaquette_regChart`; `secondDiffLe_couplingAction_regChart`;
`sum_abs_weight_plaqLinkSq_regChart_le`; `stepChartPot_couplings_midConvexOn`;
`stepChartPot_couplings_midConvexOn_of_abs_le`; `continuous_couplingAction`;
`stepChartPot_couplings_plaqDipole_cosh_centred_le`;
`wilsonBoltzmann4D_mul_exp_couplingAction`; `couplingWeight_stepChartPot_midConvexOn`;
`stepSetCondExpectW_mul_of_constant`; `relativeW_mul_iff`; `couplingAction_patchLinks_of_off`;
`relativeW_couplings_iff`; `faceSum_eq_couplingAction`; `stressCoupling`;
`abs_stressCoupling_le`; `stressSum_eq_couplingAction`; `abs_cellCoeffR_le_of_support`;
`rungStressCoupling`; `rungStress_eq_couplingAction`; `abs_rungStressCoupling_le`;
`hasDerivAt_expCov_rungStressThird`.

## The domain of the statement

Statements 1 to 5: every compact connected simple Lie group in the frame of the library, every
lattice with the lattice of doubled sides, every region of blocks. Statement 6: every compact
group. Statements 7 and 8: every compact group with a faithful carrier, every side of the torus,
every rung of the two-loop schedule.
-/

set_option autoImplicit false

namespace Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D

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
open Aperanton.BoxIterIntegralProductMeasureBridge4D (boxSet)
open Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
  (sum_norm_sq_blockFibreEuclField)
open Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
  (wilson_regChartPot_midConvexOn regChartNumW regChartDenW
  stepChartPot_plaqDipole_cosh_centred_le)
open Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
  (couplingAction couplingAction_add_mul cellCoupling abs_cellCoupling_le faceBase faceEquiv
  faceBase_cubeShiftSite torusTiltMean_eq_expMean)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
  (plaquetteHolonomy4D_congr_links)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D (plaqFourLinks4D)
open Aperanton.ContinuumO4Restoration4D (CubeFace4D cubeShiftSite)
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.ClayMillenniumSpec4D (euclidNormSq4)
open Aperanton.ClaySpecCellReflection4D (cellSite cellSite_apply cellInd cellInd_of_eq
  cellInd_of_ne cellCoeff cellCoeff_ne_zero_exists)
open Aperanton.ClaySpecSmearedField4D (smeared cellCoeffR)
open Aperanton.ClaySpecFieldAlgebra4D (Sym)
open Aperanton.ContinuumRungBridge4D (reflLinkConfig0)
open Aperanton.TwoLoopRescaledSchedule4D (twoLoopTorusSide twoLoopSpacing dyadicConfBase
  twoLoopSpacing_properties)
open Aperanton.RescaledScheduleGroundedBridge4D (canonicalCubeScale)
open Aperanton.RescaledUrsell4LowerBound4D (ymExpect4D_faithfulRescaledCubeField_eq_zero)
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
  (rungSmeared continuous_faithfulRescaledCubeField)
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
  (expect_smeared_eq_zero)
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
  (dialMean dialCov)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 abs_sg0 stress00_eq_faces rungStress rungStressThird hasDerivAt_dialCov_reflected_pair)
open Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
  (continuous_rungSmeared continuous_rungStress)
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expMean)
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D (expCov)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. A bound of second differences on a box as a bound of the midpoint defect -/

/-- **(1) `abs_midpoint_sub_le_of_secondDiffLe`.** THE MIDPOINT DEFECT FROM A BOUND OF SECOND
    DIFFERENCES: if the second differences of `g` on the box `[a, b]^D` are at most a form `q`
    and `q v ≤ c ∑ v_i²`, then at every pair of the box `g` at the midpoint is within
    `(c / 8) ∑ (x_i - y_i)²` of the mean of its two values. -/
theorem abs_midpoint_sub_le_of_secondDiffLe {D : ℕ} {a b c : ℝ} {g q : (Fin D → ℝ) → ℝ}
    (hg : SecondDiffLe (boxSet D a b) g q)
    (hq : ∀ v : Fin D → ℝ, q v ≤ c * ∑ i : Fin D, v i ^ 2)
    (x y : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) :
    |g (fun i ↦ (x i + y i) / 2) - (g x + g y) / 2| ≤
      c / 8 * ∑ i : Fin D, (x i - y i) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin D → ℝ, m = fun i ↦ (x i + y i) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin D → ℝ, h = fun i ↦ (x i - y i) / 2 := ⟨_, rfl⟩
  have hxm : m + h = x := by
    rw [hm, hh]
    funext i
    simp only [Pi.add_apply]
    ring
  have hym : m - h = y := by
    rw [hm, hh]
    funext i
    simp only [Pi.sub_apply]
    ring
  have hxS : m + h ∈ boxSet D a b := by
    rw [hxm]
    exact fun i _ ↦ hx i
  have hyS : m - h ∈ boxSet D a b := by
    rw [hym]
    exact fun i _ ↦ hy i
  have h2 := hg m h hxS hyS
  rw [hxm, hym] at h2
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin D, (x i - y i) ^ 2 := ⟨_, rfl⟩
  have e4 : ∑ i : Fin D, h i ^ 2 = S / 4 := by
    rw [hS, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : h i = (x i - y i) / 2 := congrFun hh i
    rw [hi]
    ring
  have h3 : q h ≤ c * (S / 4) := by
    rw [← e4]
    exact hq h
  rw [← hm, ← hS]
  have h4 := h2.trans h3
  have e5 : g m - (g x + g y) / 2 = -(1 / 2 : ℝ) * (g x + g y - 2 * g m) := by ring
  have e6 : c / 8 * S = 1 / 2 * (c * (S / 4)) := by ring
  rw [e5, e6, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left h4 (by norm_num)

/-- **(1) `midConvexOn_of_secondDiffLe`.** A function with second differences at most `q` on
    a box, `q v ≤ c ∑ v_i²`, and its negative have the modulus `-c` on the box: the two
    hypotheses on a term that `midConvexOn_neg_mul_of_bounds` of root 1987 reads. -/
theorem midConvexOn_of_secondDiffLe {D : ℕ} {a b c : ℝ} {g q : (Fin D → ℝ) → ℝ}
    (hg : SecondDiffLe (boxSet D a b) g q)
    (hq : ∀ v : Fin D → ℝ, q v ≤ c * ∑ i : Fin D, v i ^ 2) :
    MidConvexOn D a b g (-c) ∧ MidConvexOn D a b (fun x ↦ -g x) (-c) := by
  constructor
  · intro x y hx hy
    have h := (abs_le.mp (abs_midpoint_sub_le_of_secondDiffLe hg hq x y hx hy)).2
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin D, (x i - y i) ^ 2 := ⟨_, rfl⟩
    rw [← hS] at h ⊢
    have e : -c / 8 * S = -(c / 8 * S) := by ring
    rw [e]
    linarith [h]
  · intro x y hx hy
    have h := (abs_le.mp (abs_midpoint_sub_le_of_secondDiffLe hg hq x y hx hy)).1
    beta_reduce
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin D, (x i - y i) ^ 2 := ⟨_, rfl⟩
    rw [← hS] at h ⊢
    have e : -c / 8 * S = -(c / 8 * S) := by ring
    rw [e]
    linarith [h]

/-! ## Section 2. The chart potential of a step at a fine weight times an exponential -/

/-- **(2) `stepChartPot_mul_exp_eq`.** THE CHART POTENTIAL AT A FINE WEIGHT TIMES AN
    EXPONENTIAL: for a positive fine weight `W` and a function `Ψ` of the fine field, the
    regional chart potential of the step at the weight `W exp Ψ` is the potential at `W` less
    `Ψ` at the chart field. -/
theorem stepChartPot_mul_exp_eq
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    {W : (Link4D Nf → carrierRange L) → ℝ} (hW0 : ∀ U, 0 < W U)
    (Ψ : (Link4D Nf → carrierRange L) → ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    stepChartPot L hNf Λ a (fun U ↦ W U * Real.exp (Ψ U)) W_bg_Λ W_out V x_Λ =
      stepChartPot L hNf Λ a W W_bg_Λ W_out V x_Λ -
        Ψ (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)) := by
  simp only [stepChartPot_eq]
  rw [Real.log_mul (hW0 _).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **(2) `stepChartPot_mul_exp_midConvexOn`.** THE MODULUS UNDER A FACTOR `exp Ψ` OF THE
    FINE WEIGHT: if the regional chart potential of a step at a positive fine weight `W_H` has
    the modulus `κ` on the chart box, and along the chart of the region the second differences
    of `Ψ` at the chart field are at most a form `q` with `q v ≤ c ∑ v_i²`, then the potential
    at the weight `W_H exp Ψ` has the modulus `κ - c` on the chart box. -/
theorem stepChartPot_mul_exp_midConvexOn
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ}
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW0 : ∀ U, 0 < W_H U) {κ : ℝ}
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ)
    (Ψ : (Link4D Nf → carrierRange L) → ℝ)
    {q : (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ} {c : ℝ}
    (hΨ : SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r_sf) r_sf)
      (fun x ↦ Ψ (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x))) q)
    (hq : ∀ v : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      q v ≤ c * ∑ i : Fin (regBlockFibreDim L hNf Λ), v i ^ 2) :
    MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a (fun U ↦ W_H U * Real.exp (Ψ U)) W_bg_Λ W_out Vc)
      (κ - c) := by
  intro x y hx hy
  have h1 := hmid x y hx hy
  have h2 := (abs_le.mp (abs_midpoint_sub_le_of_secondDiffLe hΨ hq x y hx hy)).1
  simp only [stepChartPot_mul_exp_eq L hNf Λ a hW0 Ψ W_bg_Λ W_out Vc]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2 := ⟨_, rfl⟩
  rw [← hS] at h1 h2 ⊢
  have e : (κ - c) / 8 * S = κ / 8 * S - c / 8 * S := by ring
  rw [e]
  linarith [h1, h2]

/-! ## Section 3. The couplings of the plaquettes along the chart of a region -/

/-- **(3) `secondDiffLe_plaquette_regChart`.** The second differences of one plaquette term at
    one background, on the box of the chart of a region. -/
theorem secondDiffLe_plaquette_regChart
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r) r)
      (fun x ↦ matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)) p))
      (fun v ↦ 15 * Real.sqrt (L.repDim : ℝ) *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) := by
  obtain ⟨_, hadd, _, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  exact secondDiffLe_mono_set
    (secondDiffLe_comp_additive (embedRegChartVec L hNf Λ) hadd (embedRegChartVec_sub L hNf Λ)
      (secondDiffLe_plaquette_chart L Nc Nf V_bg p hr0 hr))
    fun _ hx ↦ embedRegChartVec_mem_boxSet L hNf Λ hr0 hx

/-- **(3) `secondDiffLe_couplingAction_regChart`.** The second differences of Wilson's action with
    the coupling `w p` on the plaquette `p`, at one background, on the box of the chart of a
    region: at most the sum over the plaquettes of `|w p|` times `15 sqrt d` times the form of
    the plaquette. -/
theorem secondDiffLe_couplingAction_regChart
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (w : Plaquette4D Nf → ℝ) :
    SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r) r)
      (fun x ↦ couplingAction (matrixPlaq L) w
        (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)))
      (fun v ↦ ∑ p : Plaquette4D Nf, |w p| * (15 * Real.sqrt (L.repDim : ℝ) *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p)) :=
  secondDiffLe_sum Finset.univ fun p _ ↦
    secondDiffLe_const_mul (secondDiffLe_plaquette_regChart L hNf Λ V_bg p hr0 hr) (w p)

/-- **(3) `sum_abs_weight_plaqLinkSq_regChart_le`.** THE FORM OF A WEIGHTED SUM OF PLAQUETTE
    TERMS, LINK BY LINK: if the weight of every link (the sum of `|W_p p|` over the plaquettes
    through it, `plaqLinkWeight`) is at most `Λw`, the form of the weighted sum at a chart
    vector `v` of the region is at most `15 sqrt d Λw ∑ v_i²`. -/
theorem sum_abs_weight_plaqLinkSq_regChart_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_p : Plaquette4D Nf → ℝ) {Λw : ℝ}
    (hΛ : ∀ e : Link4D Nf, plaqLinkWeight (fun p ↦ |W_p p|) e ≤ Λw)
    (v : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    ∑ p : Plaquette4D Nf, |W_p p| * (15 * Real.sqrt (L.repDim : ℝ) *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) ≤
      15 * Real.sqrt (L.repDim : ℝ) * Λw *
        ∑ i : Fin (regBlockFibreDim L hNf Λ), v i ^ 2 := by
  obtain ⟨-, -, -, -, hnorm, -⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨w, hw⟩ : ∃ w : Fin (blockFibreDim L Nc Nf) → ℝ, w = embedRegChartVec L hNf Λ v :=
    ⟨_, rfl⟩
  have hE : ∑ e : Link4D Nf, ‖blockFibreEuclField L Nc Nf w e‖ ^ 2 =
      ∑ i : Fin (regBlockFibreDim L hNf Λ), v i ^ 2 := by
    rw [sum_norm_sq_blockFibreEuclField L Nc Nf w, hw]
    exact hnorm v
  rw [← hw]
  have e1 : ∑ p : Plaquette4D Nf, |W_p p| * (15 * Real.sqrt (L.repDim : ℝ) *
        plaqLinkSq L Nc Nf w p) =
      15 * Real.sqrt (L.repDim : ℝ) *
        ∑ p : Plaquette4D Nf, |W_p p| * plaqLinkSq L Nc Nf w p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have e2 : ∑ p : Plaquette4D Nf, |W_p p| * plaqLinkSq L Nc Nf w p =
      ∑ e : Link4D Nf, plaqLinkWeight (fun p ↦ |W_p p|) e *
        ‖blockFibreEuclField L Nc Nf w e‖ ^ 2 :=
    sum_weight_plaqLinkSq L Nc Nf (fun p ↦ |W_p p|) w
  have h2 : ∑ e : Link4D Nf, plaqLinkWeight (fun p ↦ |W_p p|) e *
        ‖blockFibreEuclField L Nc Nf w e‖ ^ 2 ≤
      Λw * ∑ i : Fin (regBlockFibreDim L hNf Λ), v i ^ 2 := by
    rw [← hE, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hΛ e) (sq_nonneg _)
  have h3 : (0 : ℝ) ≤ 15 * Real.sqrt (L.repDim : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [e1, e2]
  exact (mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq (by ring))

/-! ## Section 4. The chart modulus and the moments of a step under a change of the couplings of
    the plaquettes -/

/-- **(4) `stepChartPot_couplings_midConvexOn`.** THE CHART MODULUS OF A STEP UNDER A CHANGE OF
    THE COUPLINGS OF THE PLAQUETTES. If the regional chart potential of a step at a positive fine
    weight `W_H` has the modulus `κ` on the chart box of the half side `r_sf`, with
    `sqrt m r_sf ≤ 1/16`, and the weight of every link under `|w|` is at most `Λw`, then the
    potential at the weight `W_H exp (couplingAction w)` has the modulus `κ - 15 sqrt d Λw` on
    the same box. -/
theorem stepChartPot_couplings_midConvexOn
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ} (hr0 : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW0 : ∀ U, 0 < W_H U) {κ : ℝ}
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ)
    (w : Plaquette4D Nf → ℝ) {Λw : ℝ}
    (hΛ : ∀ e : Link4D Nf, plaqLinkWeight (fun p ↦ |w p|) e ≤ Λw) :
    MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a
        (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U)) W_bg_Λ W_out Vc)
      (κ - 15 * Real.sqrt (L.repDim : ℝ) * Λw) :=
  stepChartPot_mul_exp_midConvexOn L hNf Λ a W_bg_Λ Vc W_out hW0 hmid
    (couplingAction (matrixPlaq L) w)
    (secondDiffLe_couplingAction_regChart L hNf Λ
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) hr0 hr w)
    (sum_abs_weight_plaqLinkSq_regChart_le L hNf Λ w hΛ)

/-- **(4) `stepChartPot_couplings_midConvexOn_of_abs_le`.** The same with a bound of the
    couplings: if `|w p| ≤ M` at every plaquette, the modulus is `κ - 90 sqrt d M`: six
    plaquettes go through a link. -/
theorem stepChartPot_couplings_midConvexOn_of_abs_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ} (hr0 : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW0 : ∀ U, 0 < W_H U) {κ : ℝ}
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ)
    (w : Plaquette4D Nf → ℝ) {M : ℝ} (hM : ∀ p : Plaquette4D Nf, |w p| ≤ M) :
    MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a
        (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U)) W_bg_Λ W_out Vc)
      (κ - 90 * Real.sqrt (L.repDim : ℝ) * M) := by
  have h := stepChartPot_couplings_midConvexOn L hNf Λ a W_bg_Λ hr0 hr Vc W_out hW0 hmid w
    (Λw := 6 * M) (fun e ↦ plaqLinkWeight_le (c := fun p ↦ |w p|) hM e)
  have e : κ - 15 * Real.sqrt (L.repDim : ℝ) * (6 * M) =
      κ - 90 * Real.sqrt (L.repDim : ℝ) * M := by ring
  rw [e] at h
  exact h

/-- **(4) `continuous_couplingAction`.** Wilson's action with a coupling on every plaquette is a
    continuous function of the field, for a continuous plaquette function. -/
theorem continuous_couplingAction {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : H → ℝ}
    (hs : Continuous s) (w : Plaquette4D N → ℝ) :
    Continuous (couplingAction s w : (Link4D N → H) → ℝ) := by
  unfold couplingAction
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D H p))

/-- **(4) `stepChartPot_couplings_plaqDipole_cosh_centred_le`.** THE MOMENTS OF A STEP, UNIFORM
    IN THE WINDOW OF THE COUPLINGS. For a continuous positive fine weight `W_H` whose regional
    chart potential has the modulus `κ > 0` on the chart box, couplings `w` with `|w p| ≤ M` and
    `180 sqrt d M ≤ κ`, functions `φ p` that are `1`-Lipschitz in the Frobenius norm and `F_H`
    the sum of `W_p p` times `φ p` of the plaquette holonomies: the conditional mean on the chart
    set of `cosh (t (F_H - E F_H))` at the fine weight `W_H exp (couplingAction w)` is at most
    `exp (384 ∑ W_p² t² / (κ / 2))`. -/
theorem stepChartPot_couplings_plaqDipole_cosh_centred_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {W_H F_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF : Continuous F_H) {κ : ℝ} (hκ : 0 < κ)
    (hmid : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ a W_H W_bg_Λ W_out Vc) κ)
    (w : Plaquette4D Nf → ℝ) {M : ℝ} (hM : ∀ p : Plaquette4D Nf, |w p| ≤ M)
    (hMκ : 180 * Real.sqrt (L.repDim : ℝ) * M ≤ κ)
    (W_p : Plaquette4D Nf → ℝ) (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    (hr44 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 44)
    (hFH : ∀ U : Link4D Nf → carrierRange L,
      F_H U = ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U p))
    (t : ℝ) :
    regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
        (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U))
        (fun U ↦ Real.cosh (t * (F_H U -
          regChartNumW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
              (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U)) F_H /
            regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
              (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U))))) /
        regChartDenW L hNf Λ a 0 W_bg_Λ r_sf Vc W_out
          (fun U ↦ W_H U * Real.exp (couplingAction (matrixPlaq L) w U)) ≤
      Real.exp (384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * t ^ 2 / (κ / 2)) := by
  have h1 := stepChartPot_couplings_midConvexOn_of_abs_le L hNf Λ a W_bg_Λ hr_pos.le
    (hr44.trans (by norm_num)) Vc W_out hW0 hmid w hM
  have h2 : κ / 2 ≤ κ - 90 * Real.sqrt (L.repDim : ℝ) * M := by linarith [hMκ]
  exact stepChartPot_plaqDipole_cosh_centred_le L hNf Λ a W_bg_Λ hr_pos hr_lt Vc W_out
    (hW.mul (Real.continuous_exp.comp
      (continuous_couplingAction (continuous_matrixPlaq L) w)))
    (fun U ↦ mul_pos (hW0 U) (Real.exp_pos _)) hF (by linarith) (h1.mono h2) W_p φ hφ_lip hr44
    hFH t

/-! ## Section 5. Wilson's weight with couplings of the plaquettes -/

/-- **(5) `wilsonBoltzmann4D_mul_exp_couplingAction`.** Wilson's weight at the coupling `β` times
    the exponential of the action with the couplings `b p - β` is Wilson's weight with the
    couplings `b p` of the plaquettes. -/
theorem wilsonBoltzmann4D_mul_exp_couplingAction {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {H : Type*} [Group H] (s : H → ℝ) (β : ℝ) (b : Plaquette4D N → ℝ) (U : Link4D N → H) :
    wilsonBoltzmann4D s β U * Real.exp (couplingAction s (fun p ↦ b p - β) U) =
      Real.exp (couplingAction s b U) := by
  have h := couplingAction_add_mul s β 1 (fun p ↦ b p - β) U
  have e : (fun p : Plaquette4D N ↦ β + 1 * (b p - β)) = b := funext fun p ↦ by ring
  rw [e, one_mul] at h
  unfold wilsonBoltzmann4D
  rw [← Real.exp_add, h]

/-- **(5) `couplingWeight_stepChartPot_midConvexOn`.** THE CHART MODULUS AT WILSON'S WEIGHT WITH
    COUPLINGS OF THE PLAQUETTES. Under the collar conditions of root 852 (the hypotheses of
    `wilson_regChartPot_midConvexOn`, root 2593), for couplings `b` with `|b p - β| ≤ M` at every
    plaquette: the regional chart potential of the step at the sharpness `a_ker β` and the fine
    weight `exp (couplingAction b)` has the modulus `kappaStapledChart L a_ker β - 90 sqrt d M`
    on the chart box, and `0 < kappaStapledChart L a_ker β`. No hypothesis names a modulus. -/
theorem couplingWeight_stepChartPot_midConvexOn (L : IsCompactConnectedSimpleLieGroup G) :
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
        {b : Plaquette4D Nf → ℝ} {M : ℝ},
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
        (∀ p : Plaquette4D Nf, |b p - β| ≤ M) →
        0 < kappaStapledChart L a_ker β ∧
        MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (stepChartPot L hNf Λ (a_ker * β)
            (fun U ↦ Real.exp (couplingAction (matrixPlaq L) b U)) W_bg_Λ W_out V)
          (kappaStapledChart L a_ker β - 90 * Real.sqrt (L.repDim : ℝ) * M) := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hbase⟩ := wilson_regChartPot_midConvexOn L
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ W_out V b M ha ha' hβ hr hrp
    hra hrm hplaq halign hcap hb
  obtain ⟨hκ, hmid⟩ :=
    hbase hNf Λ W_bg_Λ W_out V ha ha' hβ hr hrp hra hrm hplaq halign hcap
  have hmid' : MidConvexOn (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (stepChartPot L hNf Λ (a_ker * β) (wilsonBoltzmann4D (matrixPlaq L) β) W_bg_Λ W_out V)
      (kappaStapledChart L a_ker β) := by
    intro x y hx hy
    have h := hmid x y hx hy
    simp only [Real.log_one, sub_zero] at h
    simp only [stepChartPot_wilson]
    exact h
  have h := stepChartPot_couplings_midConvexOn_of_abs_le L hNf Λ (a_ker * β) W_bg_Λ hr
    (hrm.trans (hr0100.trans (by norm_num))) V W_out
    (W_H := wilsonBoltzmann4D (matrixPlaq L) β) (fun _ ↦ Real.exp_pos _) hmid'
    (fun p ↦ b p - β) hb
  simp only [wilsonBoltzmann4D_mul_exp_couplingAction] at h
  exact ⟨hκ, h⟩

/-! ## Section 6. The mean over a set of links under a factor of the weight that is constant along
    the set -/

/-- **(6) `stepSetCondExpectW_mul_of_constant`.** THE MEAN OVER A SET OF LINKS DOES NOT READ A
    FACTOR OF THE WEIGHT THAT IS CONSTANT ALONG THE SET: for a function `D` of the fine field with
    no zero, constant along the links of `S`, the mean over the links of `S` at the fine weight
    `W D` is the mean at the fine weight `W`. -/
theorem stepSetCondExpectW_mul_of_constant (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    {D : (Link4D Nf → G) → ℝ} (S : Link4D Nf → Prop) [DecidablePred S]
    (hD0 : ∀ U, D U ≠ 0)
    (hD : ∀ (u : Subtype S → G) (U : Link4D Nf → G), D (patchLinks S u U) = D U)
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a (fun U' ↦ W U' * D U') S F Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U := by
  have key : ∀ K K' : (Link4D Nf → G) → ℝ, (∀ U', K U' = D U' * K' U') →
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S K Vc U =
        D U * stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S K' Vc U := by
    intro K K' hK
    unfold stepSetIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    beta_reduce
    rw [hK, hD]
    ring
  rw [stepSetCondExpectW_eq_div G hs, stepSetCondExpectW_eq_div G hs,
    key (fun U' ↦ W U' * D U' * F U') (fun U' ↦ W U' * F U') (fun U' ↦ by ring),
    key (fun U' ↦ W U' * D U') W (fun U' ↦ by ring)]
  exact mul_div_mul_left _ _ (hD0 U)

/-- **(6) `relativeW_mul_iff`.** THE RELATIVE MIXING OF A STEP DOES NOT READ A FACTOR OF THE
    WEIGHT THAT IS CONSTANT ALONG THE SET. -/
theorem relativeW_mul_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (W : (Link4D Nf → G) → ℝ) {D : (Link4D Nf → G) → ℝ} (Λ_F : Finset (Site4D Nc))
    (T : Link4D Nf → Prop) [DecidablePred T] (hD0 : ∀ U, D U ≠ 0)
    (hD : ∀ (u : Subtype T → G) (U : Link4D Nf → G), D (patchLinks T u U) = D U)
    (δ : ℝ) (V : Link4D Nc → G) :
    RelativeW G hNf s a (fun U ↦ W U * D U) Λ_F T δ V ↔ RelativeW G hNf s a W Λ_F T δ V := by
  unfold RelativeW
  simp only [stepSetCondExpectW_mul_of_constant G hs a W T hD0 hD]

/-- **(6) `couplingAction_patchLinks_of_off`.** Wilson's action with couplings of the plaquettes
    is constant along a set of links that no plaquette with a coupling different from zero
    touches. -/
theorem couplingAction_patchLinks_of_off {H : Type*} [Group H] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : H → ℝ) {w : Plaquette4D N → ℝ} (T : Link4D N → Prop)
    [DecidablePred T] (hw : ∀ p, w p ≠ 0 → ∀ k : Fin 4, ¬ T (plaqFourLinks4D p k))
    (u : Subtype T → H) (U : Link4D N → H) :
    couplingAction s w (patchLinks T u U) = couplingAction s w U := by
  unfold couplingAction
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : w p = 0
  · rw [hp, zero_mul, zero_mul]
  · have h := hw p hp
    rw [plaquetteHolonomy4D_congr_links p (patchLinks_of_neg T u U (h 0))
      (patchLinks_of_neg T u U (h 1)) (patchLinks_of_neg T u U (h 2))
      (patchLinks_of_neg T u U (h 3))]

/-- **(6) `relativeW_couplings_iff`.** THE RELATIVE MIXING UNDER A CHANGE OF THE COUPLINGS OFF THE
    SET, WITH THE SAME CONSTANT AND NO BOUND OF THE CHANGE: for couplings `w` such that no
    plaquette with `w p ≠ 0` has a link in `T`, the step at the fine weight
    `W exp (couplingAction w)` has the relative mixing along `T` with the number `δ` if and only
    if the step at the fine weight `W` has it. -/
theorem relativeW_couplings_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (W : (Link4D Nf → G) → ℝ) {w : Plaquette4D Nf → ℝ} (Λ_F : Finset (Site4D Nc))
    (T : Link4D Nf → Prop) [DecidablePred T]
    (hw : ∀ p, w p ≠ 0 → ∀ k : Fin 4, ¬ T (plaqFourLinks4D p k))
    (δ : ℝ) (V : Link4D Nc → G) :
    RelativeW G hNf s a (fun U ↦ W U * Real.exp (couplingAction s w U)) Λ_F T δ V ↔
      RelativeW G hNf s a W Λ_F T δ V :=
  relativeW_mul_iff hNf hs a W (D := fun U ↦ Real.exp (couplingAction s w U)) Λ_F T
    (fun _ ↦ (Real.exp_pos _).ne')
    (fun u U ↦ congrArg Real.exp (couplingAction_patchLinks_of_off s T hw u U)) δ V

/-! ## Section 7. The stress field as an action with couplings of the plaquettes -/

/-- **(7) `faceSum_eq_couplingAction`.** A SUM OVER THE CELLS OF A SUM OVER THEIR FACES WITH A
    WEIGHT OF EVERY PLANE IS A WILSON ACTION with couplings of the plaquettes: the coupling of a
    plaquette is the weight of its plane times the coupling of root 2307. -/
theorem faceSum_eq_couplingAction {H : Type*} [Group H] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : H → ℝ)
    (ω : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) (c : Site4D N → ℝ) (U : Link4D N → H) :
    ∑ x : Site4D N, c x * ((∑ f : CubeFace4D, ω f.1.2 *
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1)) =
      couplingAction s (fun p ↦ ω p.2 * cellCoupling s c p) U := by
  have hface : ∀ f : CubeFace4D,
      ∑ x : Site4D N, c x * (ω f.1.2 *
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) =
        ∑ y : Site4D N, c (faceBase f y) *
          (ω f.1.2 * s (plaquetteHolonomy4D U (y, f.1.2))) := by
    intro f
    rw [← Equiv.sum_comp (faceEquiv f)
      fun y : Site4D N ↦ c (faceBase f y) * (ω f.1.2 * s (plaquetteHolonomy4D U (y, f.1.2)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = c (faceBase f (cubeShiftSite x f.1.1)) *
      (ω f.1.2 * s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))
    rw [faceBase_cubeShiftSite]
  have hplane : ∀ (y : Site4D N) (q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      ω q * cellCoupling s c (y, q) * s (plaquetteHolonomy4D U (y, q)) =
        (∑ f : CubeFace4D, if f.1.2 = q then
          c (faceBase f y) * (ω q * s (plaquetteHolonomy4D U (y, q))) else 0) / (24 * s 1) := by
    intro y q
    have e : (∑ f : CubeFace4D, if f.1.2 = q then
          c (faceBase f y) * (ω q * s (plaquetteHolonomy4D U (y, q))) else 0) =
        (∑ f : CubeFace4D, if f.1.2 = q then c (faceBase f y) else 0) *
          (ω q * s (plaquetteHolonomy4D U (y, q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [ite_mul, zero_mul]
    rw [e, cellCoupling]
    ring
  calc ∑ x : Site4D N, c x * ((∑ f : CubeFace4D, ω f.1.2 *
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1))
      = (∑ x : Site4D N, ∑ f : CubeFace4D, c x * (ω f.1.2 *
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) / (24 * s 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_div_assoc, Finset.mul_sum]
    _ = (∑ y : Site4D N, ∑ f : CubeFace4D, c (faceBase f y) *
          (ω f.1.2 * s (plaquetteHolonomy4D U (y, f.1.2)))) / (24 * s 1) := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun f _ ↦ hface f, Finset.sum_comm]
    _ = couplingAction s (fun p ↦ ω p.2 * cellCoupling s c p) U := by
        rw [couplingAction, Fintype.sum_prod_type, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have h1 : ∑ q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            ω q * cellCoupling s c (y, q) * s (plaquetteHolonomy4D U (y, q)) =
            (∑ f : CubeFace4D, c (faceBase f y) *
              (ω f.1.2 * s (plaquetteHolonomy4D U (y, f.1.2)))) / (24 * s 1) := by
          rw [Finset.sum_congr rfl fun q _ ↦ hplane y q, ← Finset.sum_div, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        exact h1.symm

/-- The coupling that the sum of `c x` times the component `T₀₀` of the stress field at `x` puts
    on a plaquette: three times the coupling of the cell field (root 2307), with the sign `1` on
    the planes through the axis `0` and `-1` on the others. -/
def stressCoupling {H : Type*} [Group H] {N : Fin 4 → ℕ} (s : H → ℝ) (c : Site4D N → ℝ)
    (p : Plaquette4D N) : ℝ :=
  3 * sg0 p.2 * cellCoupling s c p

/-- **(7) `abs_stressCoupling_le`.** For coefficients of the size at most `C` the coupling of
    every plaquette has the size at most `C / (2 s 1)`. -/
theorem abs_stressCoupling_le {H : Type*} [Group H] {N : Fin 4 → ℕ} {s : H → ℝ}
    (hs1 : 0 < s 1) {c : Site4D N → ℝ} {C : ℝ} (hc : ∀ x, |c x| ≤ C) (p : Plaquette4D N) :
    |stressCoupling s c p| ≤ C / (2 * s 1) := by
  have h := abs_cellCoupling_le hs1 hc p
  unfold stressCoupling
  rw [abs_mul, abs_mul, abs_sg0, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have e : C / (2 * s 1) = 3 * (C / (6 * s 1)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **(7) `stressSum_eq_couplingAction`.** A SUM OF THE COMPONENT `T₀₀` OF THE STRESS FIELD IS A
    WILSON ACTION with couplings of the plaquettes. -/
theorem stressSum_eq_couplingAction {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : H → ℝ)
    (hs_conj : ∀ g u : H, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : H, s u⁻¹ = s u)
    (c : Site4D N → ℝ) (U : Link4D N → H) :
    ∑ x : Site4D N, c x * plaqStressTensorField s 0 0 x U =
      couplingAction s (stressCoupling s c) U := by
  have h := faceSum_eq_couplingAction s (fun q ↦ 3 * sg0 q) c U
  have e : ∀ x : Site4D N, plaqStressTensorField s 0 0 x U =
      (∑ f : CubeFace4D, 3 * sg0 f.1.2 *
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1) := by
    intro x
    rw [stress00_eq_faces s hs_conj hs_inv x U]
    have e1 : ∑ f : CubeFace4D, 3 * sg0 f.1.2 *
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) =
        3 * ∑ f : CubeFace4D, sg0 f.1.2 *
          s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ mul_assoc _ _ _
    rw [e1]
    ring
  simp only [e]
  exact h

/-- **(7) `abs_cellCoeffR_le_of_support`.** THE COEFFICIENT OF ONE CELL: for a test function
    supported in the ball of a radius `R` and bounded by `S`, on a torus with
    `2 R + a < N μ a` in every direction, the coefficient of every cell of the side `a` has the
    size at most `S a⁴`. -/
theorem abs_cellCoeffR_le_of_support {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    {f : SchwartzMap Spacetime4 ℂ} {R S : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hS : ∀ v : Spacetime4, ‖f v‖ ≤ S)
    (hN : ∀ μ, 2 * R + a < (N μ : ℝ) * a) (σ : Site4D N) :
    |cellCoeffR N a f σ| ≤ S * a ^ 4 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  by_cases h0 : cellCoeff N a f σ = 0
  · unfold cellCoeffR
    rw [h0, Complex.zero_re, abs_zero]
    exact mul_nonneg hS0 (pow_nonneg ha.le 4)
  obtain ⟨v₀, hv₀, hσ⟩ := cellCoeff_ne_zero_exists h0
  -- the coordinates of a point of the support
  have hcoord : ∀ v : Spacetime4, f v ≠ 0 → ∀ μ, |v μ| ≤ R := fun v hv μ ↦ by
    have h1 := hbdd v hv
    have h2 : v μ ^ 2 ≤ euclidNormSq4 v :=
      Finset.single_le_sum (f := fun ν ↦ v ν ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    exact abs_le.mpr (abs_le_of_sq_le_sq' (h2.trans h1) hR)
  -- the points of the support in the cell of `σ` lie in one box
  have hfl : ∀ v : Spacetime4, f v ≠ 0 → cellSite N a v = σ →
      ∀ μ, ⌊v μ / a⌋ = ⌊v₀ μ / a⌋ := by
    intro v hv hvσ μ
    have e : ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = ((⌊v₀ μ / a⌋ : ℤ) : ZMod (N μ)) := by
      have h1 := congrFun (hvσ.trans hσ.symm) μ
      rwa [cellSite_apply, cellSite_apply] at h1
    have hd : (N μ : ℤ) ∣ ⌊v₀ μ / a⌋ - ⌊v μ / a⌋ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
    have hx := abs_le.mp (hcoord v hv μ)
    have hx₀ := abs_le.mp (hcoord v₀ hv₀ μ)
    have h1 : ((⌊v μ / a⌋ : ℤ) : ℝ) ≤ v μ / a := Int.floor_le _
    have h2 : v μ / a < ((⌊v μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((⌊v₀ μ / a⌋ : ℤ) : ℝ) ≤ v₀ μ / a := Int.floor_le _
    have h4 : v₀ μ / a < ((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h5 : v μ / a ≤ R / a := div_le_div_of_nonneg_right hx.2 ha.le
    have h6 : -(R / a) ≤ v μ / a := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hx.1 ha.le
    have h7 : v₀ μ / a ≤ R / a := div_le_div_of_nonneg_right hx₀.2 ha.le
    have h8 : -(R / a) ≤ v₀ μ / a := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hx₀.1 ha.le
    have h9 : 2 * (R / a) + 1 < (N μ : ℝ) := by
      have h10 := (div_lt_iff₀ ha).mpr (hN μ)
      have e2 : (2 * R + a) / a = 2 * (R / a) + 1 := by
        rw [add_div, div_self ha.ne', mul_div_assoc]
      rwa [e2] at h10
    have h11 : |((⌊v₀ μ / a⌋ - ⌊v μ / a⌋ : ℤ) : ℝ)| < ((N μ : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_natCast, abs_lt]
      constructor <;> linarith
    have hlt : |⌊v₀ μ / a⌋ - ⌊v μ / a⌋| < (N μ : ℤ) := by
      exact_mod_cast h11
    have h12 := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  -- the box
  obtain ⟨B, hB⟩ : ∃ B : Set Spacetime4, B = Set.univ.pi fun μ : Fin 4 ↦
      Set.Ico (a * ((⌊v₀ μ / a⌋ : ℤ) : ℝ)) (a * (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1)) := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hBv : (volume : Measure Spacetime4) B = ENNReal.ofReal (a ^ 4) := by
    rw [hB, Real.volume_pi_Ico]
    have e : ∀ μ : Fin 4, a * (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1) - a * ((⌊v₀ μ / a⌋ : ℤ) : ℝ) = a :=
      fun μ ↦ by ring
    simp only [e]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ha.le]
  have hbox : ∀ v : Spacetime4, ‖f v * cellInd N a σ v‖ ≤ B.indicator (fun _ ↦ S) v := by
    intro v
    by_cases hz : f v = 0
    · rw [hz, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hS0) v
    · by_cases hc : cellSite N a v = σ
      · have hm : v ∈ B := by
          rw [hB]
          intro μ _
          have h1 := hfl v hz hc μ
          have h2 : ((⌊v μ / a⌋ : ℤ) : ℝ) ≤ v μ / a := Int.floor_le _
          have h3 : v μ / a < ((⌊v μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
          rw [h1] at h2 h3
          have h4 := (le_div_iff₀ ha).mp h2
          have h5 := (div_lt_iff₀ ha).mp h3
          exact ⟨by linarith [mul_comm a ((⌊v₀ μ / a⌋ : ℤ) : ℝ)],
            by linarith [mul_comm a (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1)]⟩
        rw [Set.indicator_of_mem hm, cellInd_of_eq hc, mul_one]
        exact hS v
      · rw [cellInd_of_ne hc, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hS0) v
  have hBi : Integrable (B.indicator fun _ ↦ S) (volume : Measure Spacetime4) :=
    (integrableOn_const (hs := by rw [hBv]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      hBm
  have hint := norm_integral_le_of_norm_le hBi (Filter.Eventually.of_forall hbox)
  rw [integral_indicator_const S hBm, measureReal_def, hBv,
    ENNReal.toReal_ofReal (pow_nonneg ha.le 4), smul_eq_mul] at hint
  calc |cellCoeffR N a f σ| ≤ ‖cellCoeff N a f σ‖ := Complex.abs_re_le_norm _
    _ ≤ a ^ 4 * S := hint
    _ = S * a ^ 4 := mul_comm _ _

section Rung

variable {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- The couplings that the smeared stress field of a symbol at the rung `m` puts on the
    plaquettes of the torus of the rung. -/
def rungStressCoupling (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym) :
    Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)) → ℝ :=
  stressCoupling F.wilsonPlaq fun σ ↦
    cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 σ *
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m

/-- **(7) `rungStress_eq_couplingAction`.** THE SMEARED STRESS FIELD OF A RUNG IS A WILSON
    ACTION with the couplings `rungStressCoupling`. -/
theorem rungStress_eq_couplingAction (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
    (x : Sym) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungStress F ℓ_conf M₁ K m x U =
      couplingAction F.wilsonPlaq (rungStressCoupling F ℓ_conf M₁ K m x) U := by
  unfold rungStressCoupling
  rw [← stressSum_eq_couplingAction F.wilsonPlaq (fun g u ↦ charPlaq_conj G F.rep g u)
    (fun u ↦ charPlaq_inv G F.rep u)]
  unfold rungStress smeared
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  beta_reduce
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **(7) `abs_rungStressCoupling_le`.** THE COUPLINGS OF THE STRESS FIELD OF A RUNG HOLD NO RUNG:
    for a symbol supported in the ball of a radius `R` and bounded by `S`, at every rung whose
    torus holds that ball, the coupling of every plaquette has the size at most
    `c_R⁻¹ S / (2 s 1)`. -/
theorem abs_rungStressCoupling_le {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (m : ℕ) (x : Sym) {R S : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hS : ∀ v : Spacetime4, ‖x.1 v‖ ≤ S)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    (p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))) :
    |rungStressCoupling F ℓ_conf M₁ K m x p| ≤ F.c_R⁻¹ * S / (2 * F.wilsonPlaq 1) := by
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m :=
    (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 m
  have hs1 : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hcR : 0 < F.c_R⁻¹ := inv_pos.mpr F.hc_R_pos
  refine abs_stressCoupling_le hs1 (C := F.c_R⁻¹ * S) (fun σ ↦ ?_) p
  have hN : ∀ μ, 2 * R + twoLoopSpacing ℓ_conf M₁ m <
      ((cube4 (twoLoopTorusSide M₁ K m) μ : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    intro μ
    have e : ((cube4 (twoLoopTorusSide M₁ K m) μ : ℕ) : ℝ) =
        2 * ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) := by
      change ((2 * (2 ^ K m * dyadicConfBase M₁ m) : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [e]
    linarith
  have h := abs_cellCoeffR_le_of_support ha hR hbdd hS hN σ
  have hZ : 0 ≤ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m :=
    mul_nonneg hcR.le (pow_nonneg (inv_nonneg.mpr ha.le) 4)
  rw [abs_mul, abs_of_nonneg hZ]
  refine (mul_le_mul_of_nonneg_right h hZ).trans (le_of_eq ?_)
  unfold canonicalCubeScale
  have e : twoLoopSpacing ℓ_conf M₁ m ^ 4 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  calc S * twoLoopSpacing ℓ_conf M₁ m ^ 4 * (F.c_R⁻¹ * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
      = F.c_R⁻¹ * S *
          (twoLoopSpacing ℓ_conf M₁ m ^ 4 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4) := by ring
    _ = F.c_R⁻¹ * S := by rw [e, mul_one]

/-! ## Section 8. The third number of a rung as the derivative of a pair number in the couplings -/

/-- **(8) `hasDerivAt_expCov_rungStressThird`.** THE THIRD NUMBER OF A RUNG IS THE DERIVATIVE OF A
    PAIR NUMBER IN THE COUPLINGS OF THE PLAQUETTES: at every rung and for every three symbols, the
    third cumulant `rungStressThird` of the reflected smeared cube fields of the first two symbols
    with the smeared stress field of the third is the derivative at `lam = 0` of the covariance of
    the two reflected fields under Wilson's law with the couplings
    `β + lam rungStressCoupling p` of the plaquettes. -/
theorem hasDerivAt_expCov_rungStressThird (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (m : ℕ) (x₀ x₁ x₂ : Sym) :
    HasDerivAt (fun lam : ℝ ↦ expCov G
        (couplingAction F.wilsonPlaq fun p ↦
          β_sc m + lam * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)))
      (rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m) 0 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  have h0 : ∀ x : Sym, ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x) = 0 := fun x ↦
    expect_smeared_eq_zero hs (β_sc m) _ _ _
      (fun y ↦ continuous_faithfulRescaledCubeField F _ _ _ y)
      (fun y ↦ ymExpect4D_faithfulRescaledCubeField_eq_zero F _ _ _ y) x.1
  have h := hasDerivAt_dialCov_reflected_pair hs hs_conj hs_inv (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m)) (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₀)
    (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₁) (continuous_rungStress F ℓ_conf M₁ K m x₂)
    (h0 x₀) (h0 x₁)
  have e : ∀ (lam : ℝ) (Φ : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
      dialMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (rungStress F ℓ_conf M₁ K m x₂) lam Φ =
        expMean G (couplingAction F.wilsonPlaq fun p ↦
          β_sc m + lam * rungStressCoupling F ℓ_conf M₁ K m x₂ p) Φ := fun lam Φ ↦
    torusTiltMean_eq_expMean hs (β_sc m) lam
      (fun U ↦ by
        rw [rungStress_eq_couplingAction F ℓ_conf M₁ K m x₂ U]
        exact (couplingAction_add_mul F.wilsonPlaq (β_sc m) lam _ U).symm) Φ
  have e2 : (fun lam : ℝ ↦ dialCov F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungStress F ℓ_conf M₁ K m x₂) lam
      (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
      (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))) =
      fun lam : ℝ ↦ expCov G
        (couplingAction F.wilsonPlaq fun p ↦
          β_sc m + lam * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) := by
    funext lam
    unfold dialCov expCov
    rw [e, e, e]
  rw [e2] at h
  exact h

end Rung

end

end Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D
