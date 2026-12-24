/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
import Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
/-!
# The midpoint convexity of the chart potential of the first block level alone on a region

Namespace
`Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regTreeGaugePartition` (root 898), the partition integral of the fine field of a region at
one outside; `regOffChartRatio` (root 911); `regStapledChartNegLogDensity` (root 852) at the
coupling zero on the lattices `N1 = 2 N2`; the fields `regChartField` of a regional chart;
`RegChartCoarseDefect` (root 2377) through
`regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple` (the set 1222mq);
`RegChartKernelDefect` (the set 1222ms).

## What it proves

1. `exp_mul_cosh_sub_one_le`: for `0 ≤ x`, `0 ≤ K₁`, `x + 2 K₁ ≤ 1/2`:
   `exp x cosh (x + 2 K₁) - 1 ≤ 6 x + 32 K₁²`.
2. `level_alone_arith`: the arithmetic of the level alone.
3. `firstBlockLevel_chart_midpoint`: THE CHART POTENTIAL OF THE FIRST BLOCK LEVEL ALONE. With
   `F1 V = -log (regTreeGaugePartition … Λ1 … a1 β V W_out)` the free energy of the fine field
   of the region `Λ1` at the reference outside `W_out` (the fine level integrated in the
   region), and `D2` the chart potential of the region `Λ2` of the second block lattice at the
   sharpness `a2` and the coupling zero: for three first-block fields `V1p`, `V1m`, `V10`
   whose carrier values are the chart fields of `Λ2` at `y`, `y'` and at the midpoint, and a
   bound `p0` of the share of the chart complement of `Λ1` at `V10` and `W_out`:
   `F1 V10 + D2 ((y + y') / 2) ≤ (F1 V1p + F1 V1m + D2 y + D2 y') / 2 - (κ / 8) Σ (y - y')²`,
   under the hypotheses of `RegChartCoarseDefect` at the first level, those of
   `RegChartKernelDefect` at the second, `r2 ≤ r1`, the error `E'` of the mass kind of the
   first level between `0` and `6 |a1| ‖1‖`, a bound `n` of the number of the first-block
   links of the blocks of `Λ2`, the smallness
   `(6 |a1| ‖1‖ + a1 / 408) n r² + 4 |a1| ‖1‖ n r ≤ 1/2` (`r = 2 √m r2`), and for a number
   `e1 ≥ 0` with
   `E' + kernelMassErr + κ / 2 + p0 (36 |a1| ‖1‖ + 128 a1² ‖1‖² n) ≤ e1`:
   `65900 e1 + 186640 a2 ≤ (1 - 6 p0) a1 / 9792` and `256 e1 ≤ (a2 / 17) σ2`.

## The row

The joint statement of the two levels (the set 1222ms) holds the fine and the first-block
coordinates in one chart. The chain of the screened contraction above the second level
takes the law of ONE level given the next, the levels below integrated in the region at a
reference outside. Here that law at the first block level has a convex chart potential on
the box of the first-block coordinates: the second difference of the free energy of the fine
field from below (the set 1222mq: the coarse curl form at `a1 / 9792` less the errors of the
mass kind and the loss of the chart complement) pays the ribbons of the second kernel and,
with the wire of the second kernel, the squared norm.

## The constants at the values the hypotheses force

The first inequality asks `186640 a2 ≤ a1 / 9792`, that is `a2 ≤ a1 / 1.8276e9` (the
setting `a2 = a1 / 4.7e8` of the joint statement of the set 1222ms is outside it:
`186640 a2 = 3.97e-4 a1` against `a1 / 9792 = 1.0212e-4 a1`). At `a2 = a1 / 4e9`,
`p0 ≤ 1/100`, `σ2 = 99/100`: `186640 a2 = 4.666e-5 a1` against
`(1 - 6 p0) a1 / 9792 = 9.6e-5 a1`; the second inequality gives
`e1 ≤ a2 σ2 / 4352 = 5.7e-14 a1`, and `65900 e1` is then at most `3.7e-9 a1`: the two
inequalities hold with `e1 = 5e-14 a1 = 2e-4 a2`. The loss of the chart complement enters
`e1` as `p0 (36 |a1| ‖1‖ + 128 a1² ‖1‖² n)`: with `a1 = a_ker β` it asks `p0 a1 n` of the
order `1e-14`, a share of the chart complement exponentially small in the coupling against
the number of links of the region (script, floating point).

## The controls

`p0 = 0`: no term of the chart complement, and the statement is the sum of the defect of the
first level and of the kernel part with the coercivity of the pair. `y = y'`: both sides are
equal. Without the kernel part (`a2`, `kernelMassErr` at zero) the inequalities read
`65900 e1 ≤ (1 - 6 p0) a1 / 9792` and `e1 ≤ 0`: the first-block field of a region has no
modulus of its own without the next kernel (its squared norm off the tree is not bounded by
its curl form alone).

## The field it works towards

The field `hrung` of root 2215 at the rung below the top: the law of the first block field
given the second block field is the law of the potential of this statement (the kernel of
the second rung times the weight of the first block field, the fine field integrated); and
the hypothesis of the screened contraction at the levels above the second (the convexity of
the chart potential of one level alone on a region at a reference outside), on the way to
the moment bounds of `CoverAnnulusOrdersLayer2AHyp` (root 2371; the second premise of the
end theorem of root 2374).

## The names it supplies

`exp_mul_cosh_sub_one_le`; `level_alone_arith`; `firstBlockLevel_chart_midpoint`.

## The proofs

(1) `exp x ≤ 1 / (1 - x) ≤ 1 + 2 x` and `cosh u ≤ (1 / (1 - u) + 1 / (1 + u)) / 2 ≤ 1 + 2 u²`
on `[0, 1/2]`. (2) Products of the hypotheses with the nonnegative numbers. (3) The statement
of the set 1222mq at the three first-block fields, whose chart values are those of the three
fields of the chart of `Λ2`, with `c` the coarse curl form less the error of the mass kind;
the loss by (1), with the sums of the displacement over the links of the blocks of `Λ2`
(Cauchy's inequality, and the norms at most `2 √m r2`); the kernel part of the set 1222ms;
the bound of the squared norm by the curl form and the wire (root 2377); (2).
-/

set_option autoImplicit false

namespace Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
open Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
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
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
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
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open private NormMidTuple_lbrc normMidTuple_mul_lbrc normMidTuple_weaken_lbrc
  MidpointBounded_lbrc link_normMidTuple_fwd_inv_lbrc lassoPlaq_midpointBounded_lbrc
  stapledRibbon_midpointBounded_lbrc twoCellPlaqRms_lbrc twoCellLinkRms_lbrc
  twoCellRms_sum_sq_eq_lbrc wire1Curl_lbrc covPlaqCurl_lbrc
  fwdTransPath_one_of_tree_one_lbrc stapledPathHolonomy_congr_twoCells_lbrc
  wilsonAction4D_collar_midpoint_lbrc stapledLinkAct_active_midpoint_lbrc
  nonTree_covPlaq_wire1_coercive_lbrc blockFibreFields_basic_lbrc
  extendTreeOne_mem_tree_lbrc frobNorm_smul_real_lbrc shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The exponential times the hyperbolic cosine near zero -/

/-- For `0 ≤ x`, `0 ≤ K₁` and `x + 2 K₁ ≤ 1/2`:
    `exp x cosh (x + 2 K₁) - 1 ≤ 6 x + 32 K₁²`. -/
theorem exp_mul_cosh_sub_one_le {x K₁ : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K₁)
    (h : x + 2 * K₁ ≤ 1 / 2) :
    Real.exp x * Real.cosh (x + 2 * K₁) - 1 ≤ 6 * x + 32 * K₁ ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x + 2 * K₁ := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by
    rw [hu]
    linarith only [hx, hK]
  have hu1 : u ≤ 1 / 2 := by
    rw [hu]
    exact h
  have hx1 : x ≤ 1 / 2 := by linarith only [h, hK]
  have he : Real.exp x ≤ 1 + 2 * x := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hx (by linarith only [hx1] : x < 1)
    have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ (by linarith only [hx1] : (0 : ℝ) < 1 - x)]
      nlinarith only [mul_nonneg hx (by linarith only [hx1] : (0 : ℝ) ≤ 1 - 2 * x)]
    exact h1.trans h2
  have hc : Real.cosh u ≤ 1 + 2 * u ^ 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith only [hu1] : u < 1)
    have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
      have h3 := Real.add_one_le_exp u
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith only [hu0]) (by linarith only [h3])
    have h4 : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hu1] : (0 : ℝ) < 1 - u)]
      nlinarith only [mul_nonneg (mul_nonneg hu0 hu0)
        (by linarith only [hu1] : (0 : ℝ) ≤ 1 - 2 * u)]
    have h5 : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hu0] : (0 : ℝ) < 1 + u)]
      nlinarith only [mul_nonneg (mul_nonneg hu0 hu0) hu0]
    rw [Real.cosh_eq]
    linarith only [h1, h2, h4, h5, sq_nonneg u]
  have h1 : Real.exp x * Real.cosh u ≤ (1 + 2 * x) * (1 + 2 * u ^ 2) :=
    mul_le_mul he hc (Real.cosh_pos u).le (by linarith only [hx])
  have hu2 : u ^ 2 ≤ 2 * x ^ 2 + 8 * K₁ ^ 2 := by
    rw [hu]
    nlinarith only [sq_nonneg (x - 2 * K₁)]
  have hxx : x ^ 2 ≤ x / 2 := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]
  nlinarith only [h1, hu2, hxx,
    mul_nonneg (by linarith only [hx1] : (0 : ℝ) ≤ 1 - 2 * x) (sq_nonneg u)]

/-! ## Section 2. The arithmetic of the level alone -/

/-- The arithmetic of the chart potential of a level alone: from the second difference of the
    free energy of the level below with its loss `2 p Gv`, the kernel form of the level, the
    bound of the squared norm by the curl form and the wire, and the bound of the loss, the
    middle value is at most the mean of the outer values less `κ / 8` times the squared
    distance of the points. -/
theorem level_alone_arith
    {A1 B2 R2 E' E2 κ e1 p p0 k6 k2 n q1 W2 S2 S1 Gv F0 Fp Fm D0 Dy Dy' Sy : ℝ}
    (hq1 : 0 ≤ q1) (hW2 : 0 ≤ W2) (hS2 : 0 ≤ S2) (hA1 : 0 ≤ A1) (hE' : 0 ≤ E')
    (hk6 : 0 ≤ k6) (hp : 0 ≤ p) (hpp : p ≤ p0)
    (hS1 : S1 ^ 2 ≤ n * S2)
    (he1 : E' + E2 + κ / 2 + p0 * (6 * k6 + 32 * k2 ^ 2 * n) ≤ e1) (hc1 : 0 ≤ e1)
    (hq : 65900 * e1 + R2 ≤ (1 - 6 * p0) * A1) (hW : 256 * e1 ≤ B2)
    (hco : S2 ≤ 65900 * q1 + 256 * W2)
    (hG : Gv ≤ 6 * (k6 * S2 + (A1 * q1 - E' * S2)) + 32 * (k2 * S1) ^ 2)
    (hfree : 2 * (A1 * q1 - E' * S2) - 2 * p * Gv ≤ Fp + Fm - 2 * F0)
    (hker : D0 + (B2 * W2 - R2 * q1 - E2 * S2) ≤ (Dy + Dy') / 2)
    (hy : Sy = 4 * S2) :
    F0 + D0 ≤ (Fp + Fm + Dy + Dy') / 2 - κ / 8 * Sy := by
  rw [hy]
  have hnS : 0 ≤ n * S2 := (sq_nonneg S1).trans hS1
  have t1 := mul_le_mul_of_nonneg_left hG hp
  have a1 := mul_nonneg (sub_nonneg.mpr hpp) (mul_nonneg hk6 hS2)
  have a2 := mul_nonneg (sub_nonneg.mpr hpp) (mul_nonneg hA1 hq1)
  have a3 := mul_nonneg hp (mul_nonneg hE' hS2)
  have a4 := mul_nonneg hp (mul_nonneg (sq_nonneg k2) (sub_nonneg.mpr hS1))
  have a5 := mul_nonneg (sub_nonneg.mpr hpp) (mul_nonneg (sq_nonneg k2) hnS)
  have b1 := mul_le_mul_of_nonneg_left hco hc1
  have b2 := mul_le_mul_of_nonneg_right he1 hS2
  have b3 := mul_le_mul_of_nonneg_right hq hq1
  have b4 := mul_le_mul_of_nonneg_right hW hW2
  linarith only [t1, a1, a2, a3, a4, a5, b1, b2, b3, b4, hfree, hker]

/-! ## Section 3. The chart potential of the first block level alone -/

set_option maxHeartbeats 3200000 in
-- Two regional statements are instantiated at the three fields of a regional chart; the
-- elaboration exceeds the default limit as the welds of those statements do.
/-- **THE MIDPOINT CONVEXITY OF THE CHART POTENTIAL OF THE FIRST BLOCK LEVEL ALONE.** For three
    lattices `Nf = 2 N1`, `N1 = 2 N2`, a region `Λ2` of the second block lattice and a region
    `Λ1` of the first block lattice that holds every site whose block is in `Λ2`: let
    `F1 V = -log (regTreeGaugePartition … Λ1 … a1 β V W_out)` be the free energy of the fine
    field of `Λ1` at the reference outside `W_out`, and `D2` the chart potential of `Λ2` at
    the sharpness `a2` and the coupling zero. For three first-block fields `V1p`, `V1m`,
    `V10` that are the fields of the chart of `Λ2` at `y`, `y'` and at their midpoint, with
    the share of the chart complement of `Λ1` at `V10` at most `p0`:
    `F1 V10 + D2 ((y + y') / 2) ≤ (F1 V1p + F1 V1m + D2 y + D2 y') / 2 - (κ / 8) Σ (y - y')²`,
    under the hypotheses of the coarse defect at the first level, those of the kernel part at
    the second level, and the inequalities of the constants. -/
theorem firstBlockLevel_chart_midpoint (L : IsCompactConnectedSimpleLieGroup G)
    (hS : RegChartCoarseDefect L) (hK : RegChartKernelDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
        [∀ μ, NeZero (Nf μ)]
        (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
        (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
        {a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2 σ2 ω2 κ e1 p0 n : ℝ}
        (W_bg_Λ : NonTreeIn4D N1 Nf hNf Λ1 → G) (W_out : NonTreeOut4D N1 Nf hNf Λ1 → G)
        (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
        (V1p V1m V10 : Link4D N1 → G) (V2 : Link4D N2 → G)
        (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ),
        (∀ z : Site4D N1, fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a1 → 373280 * a1 ≤ β → 0 < r1 → 0 ≤ rp1 → 0 ≤ ra1 → 0 ≤ ϑ1 → ϑ1 ≤ 1 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ r_0 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1 ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ϑ1 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1) ^ 2 ≤
          ϑ1 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) ^ 2 ≤ ϑ1 / 10 ^ 13 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks N1 1 Λ1 →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ1 W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * rp1) →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V1p →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V1m →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V10 →
        (∀ ℓ : Link4D N1, ℓ ∉ regActiveCoarseLinks N1 Λ1 → V1p ℓ = V10 ℓ ∧ V1m ℓ = V10 ℓ) →
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks N1 2 Λ1 → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ1 W_bg_Λ W_out) e).1.1 - 1) ≤ ρ1) →
        (∀ ℓ ∈ regActiveCoarseLinks N1 Λ1, frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤
            ρc1) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ) →
        (∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
          regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ) →
        fineMassErr a1 β ρ1
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
            (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 ≤ a1 / 17408 →
        0 ≤ 128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 →
        128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 ≤
          6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) →
        4 ≤ a2 → 0 ≤ σ2 → σ2 < 1 → 0 ≤ ω2 → σ2 * (1 + ω2) ≤ ω2 →
        0 ≤ r2 → r2 ≤ r1 → 0 ≤ rp2 → 0 ≤ ra2 → 0 ≤ ϑ2 → ϑ2 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2 ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ ϑ2 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2) ^ 2 ≤
          ϑ2 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) ^ 2 ≤ ϑ2 / 10 ^ 13 →
        (∀ p : Plaquette4D N1,
          fineBlock4D hN1 p.1 ∈ regCollarBlocks N2 1 Λ2 →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) p).1.1 - 1) ≤
            2 * rp2) →
        AlignedOnActive L hN1 Λ2 W1_bg_Λ W1_out ra2 V2 →
        (∀ e : Link4D N1, fineBlock4D hN1 e.1 ∈ regCollarBlocks N2 2 Λ2 → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) e).1.1 - 1) ≤
            ρ2) →
        (∀ ℓ ∈ regActiveCoarseLinks N2 Λ2,
          frobNorm ((carrierOnto L (V2 ℓ)).1.1 - 1) ≤ ρc2) →
        regOffChartRatio L hNf Λ1 a1 β W_bg_Λ r1 V10 W_out ≤ p0 →
        (((Finset.univ.filter fun ℓ : Link4D N1 ↦ fineBlock4D hN1 ℓ.1 ∈ Λ2).card : ℝ) ≤ n) →
        (6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + a1 / 408) *
            (n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ^ 2) +
          4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) ≤ 1 / 2 →
        128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 +
            kernelMassErr a2 ρ2
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
              ϑ2 ω2 + κ / 2 +
            p0 * (6 * (6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) +
              32 * (2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ^ 2 *
                n) ≤ e1 →
        0 ≤ e1 →
        65900 * e1 + 186640 * a2 ≤ (1 - 6 * p0) * (a1 / 9792) →
        256 * e1 ≤ a2 / 17 * σ2 →
        (∀ j, y j ∈ Set.Icc (-r2) r2) → (∀ j, y' j ∈ Set.Icc (-r2) r2) →
        -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10 W_out) +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
              (fun j ↦ (y j + y' j) / 2) ≤
          (-Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p W_out) +
              -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1m W_out) +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 -
            κ / 8 * ∑ j, (y j - y' j) ^ 2 := by
  obtain ⟨rQ, hrQ_pos, hrQ_lt, hrQ_100, hQmain⟩ :=
    regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple L hS
  obtain ⟨rK, hrK_pos, -, -, hKmain⟩ := hK
  refine ⟨min rQ rK, lt_min hrQ_pos hrK_pos, lt_of_le_of_lt (min_le_left _ _) hrQ_lt,
    (min_le_left _ _).trans hrQ_100, ?_⟩
  intro N2 N1 Nf _ _ _ hN1 hNf Λ1 Λ2 a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2
    σ2 ω2 κ e1 p0 n W_bg_Λ W_out W1_bg_Λ W1_out V1p V1m V10 V2 y y'
    hΛ ha1 hβa hr1 hrp1 hra1 hϑ0 hϑ1 hrm1 hρ8 hεn8 hεϑ hρϑ hsϑ
    hplaq1 hal_p hal_m hal_0 heq hbg1 hcbg1 hV1p hV1m hV10 hEh hE0 hE6
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 hp0 hn hsmall he1 hc1 hq hW hy hy'
  obtain ⟨M1, hM1_norm, -, hY_val, hY'_val, hY0_val, hH1_out, hH1_pars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  have ha10 : 0 ≤ a1 := by linarith only [ha1]
  have hrr : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1 :=
    mul_le_mul_of_nonneg_left hr21 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hrad0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr2
  -- the displacement of the first block field
  obtain ⟨Yc, hYc⟩ : ∃ Yc : Link4D N1 → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      Yc = extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y') := ⟨_, rfl⟩
  have hYmat : ∀ ℓ : Link4D N1, regChartHalfDiff L hN1 Λ2 y y' ℓ = lieMat L (Yc ℓ) :=
    fun ℓ ↦ by
      rw [hYc]
      exact regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ
  have hYr : ∀ ℓ : Link4D N1, ‖Yc ℓ‖ ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 :=
    fun ℓ ↦ by
      have h := hM1_norm ℓ
      rw [hYmat ℓ, frobNorm_lieMat] at h
      linarith only [h, frobNorm_nonneg (M1 ℓ)]
  have hYout : ∀ ℓ : Link4D N1, fineBlock4D hN1 ℓ.1 ∉ Λ2 → Yc ℓ = 0 := fun ℓ hz ↦ by
    have h0 := hH1_out ℓ hz
    rw [hYmat ℓ] at h0
    have hn0 : ‖Yc ℓ‖ = 0 := by
      rw [← frobNorm_lieMat L (Yc ℓ), h0, frobNorm_zero]
    exact norm_eq_zero.mp hn0
  -- the sums of the displacement
  obtain ⟨s, hs⟩ : ∃ s : Finset (Link4D N1),
      s = Finset.univ.filter fun ℓ : Link4D N1 ↦ fineBlock4D hN1 ℓ.1 ∈ Λ2 := ⟨_, rfl⟩
  have hsupp : ∀ ℓ : Link4D N1, ℓ ∉ s → Yc ℓ = 0 := fun ℓ hℓ ↦
    hYout ℓ fun hz ↦ hℓ (by
      rw [hs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have eS1 : (∑ ℓ : Link4D N1, ‖Yc ℓ‖) = ∑ ℓ ∈ s, ‖Yc ℓ‖ :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, norm_zero]).symm
  have eS2 : (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) = ∑ ℓ ∈ s, ‖Yc ℓ‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, norm_zero, zero_pow two_ne_zero]).symm
  have hcard : ((s.card : ℝ)) ≤ n := by
    rw [hs]
    exact hn
  have hS2n : 0 ≤ ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS1n : 0 ≤ ∑ ℓ : Link4D N1, ‖Yc ℓ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS1sq : (∑ ℓ : Link4D N1, ‖Yc ℓ‖) ^ 2 ≤ n * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    rw [eS1, eS2]
    have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun ℓ ↦ ‖Yc ℓ‖)
    have h2 := mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun ℓ (_ : ℓ ∈ s) ↦ sq_nonneg ‖Yc ℓ‖)
    exact h.trans h2
  have hS1r : (∑ ℓ : Link4D N1, ‖Yc ℓ‖) ≤
      n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) := by
    rw [eS1]
    have h := Finset.sum_le_card_nsmul s (fun ℓ ↦ ‖Yc ℓ‖)
      (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) fun ℓ _ ↦ hYr ℓ
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard hrad0)
  have hS2r : (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) ≤
      n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ^ 2 := by
    rw [eS2]
    have h := Finset.sum_le_card_nsmul s (fun ℓ ↦ ‖Yc ℓ‖ ^ 2)
      ((2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ^ 2) fun ℓ _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hYr ℓ) 2
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  -- the curl form of the displacement against its squared norm
  have hq1n : 0 ≤ ∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq24 : (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) ≤
      24 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    have hpt : ∀ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2 ≤
        4 * (‖Yc (P.1, P.2.1.1)‖ ^ 2 + ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ ^ 2 + ‖Yc (P.1, P.2.1.2)‖ ^ 2) := by
      intro P
      have h1 : ‖linPlaqCurl Yc P‖ ≤ ‖Yc (P.1, P.2.1.1)‖ +
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ + ‖Yc (P.1, P.2.1.2)‖ := by
        unfold linPlaqCurl
        dsimp only
        have t1 := norm_sub_le (Yc (P.1, P.2.1.1) + Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
          Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)) (Yc (P.1, P.2.1.2))
        have t2 := norm_sub_le (Yc (P.1, P.2.1.1) + Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2))
          (Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1))
        have t3 := norm_add_le (Yc (P.1, P.2.1.1)) (Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2))
        linarith only [t1, t2, t3]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith only [h2, sq_nonneg (‖Yc (P.1, P.2.1.1)‖ -
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (P.1, P.2.1.1)‖ - ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖),
        sq_nonneg (‖Yc (P.1, P.2.1.1)‖ - ‖Yc (P.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ -
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ - ‖Yc (P.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ - ‖Yc (P.1, P.2.1.2)‖)]
    have h6 : (∑ P : Plaquette4D N1, (‖Yc (P.1, P.2.1.1)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ ^ 2 + ‖Yc (P.1, P.2.1.2)‖ ^ 2)) =
        6 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 :=
      sum_plaq_four_links_eq (fun ℓ ↦ ‖Yc ℓ‖ ^ 2)
    have hsum := Finset.sum_le_sum
      fun P (_ : P ∈ (Finset.univ : Finset (Plaquette4D N1))) ↦ hpt P
    rw [← Finset.mul_sum, h6] at hsum
    linarith only [hsum]
  -- the numbers of the first level
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ, E' = 128 * fineMassErr a1 β ρ1
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
        (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
      coarseMassErr a1
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
        ϑ1 := ⟨_, rfl⟩
  rw [← hE'] at hE0 hE6 he1
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ,
      k1 = |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := ⟨_, rfl⟩
  have hk10 : 0 ≤ k1 := by
    rw [hk1]
    exact mul_nonneg (abs_nonneg a1) (frobNorm_nonneg _)
  have e6 : 6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 6 * k1 := by
    rw [hk1]
    ring
  have e2 : 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 2 * k1 := by
    rw [hk1]
    ring
  have e4 : 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 4 * k1 := by
    rw [hk1]
    ring
  rw [e6] at hE6 hsmall he1
  rw [e2] at he1
  rw [e4] at hsmall
  have hA1 : 0 ≤ a1 / 9792 := by linarith only [ha10]
  -- the second difference of the free energy of the first level
  have hcK : -(a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
        E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) ≤
      6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hE6 hS2n
    have h2 := mul_nonneg hA1 hq1n
    linarith only [h1, h2]
  have hfree := hQmain hN1 hNf Λ1
    (c := a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
      E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2))
    W_bg_Λ W_out V1p V1m V10
    (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) M1 Yc
    ha1 hβa hr1.le hrp1 hra1 hϑ0 hϑ1
    (hrm1.trans (min_le_left _ _)) hρ8 hεn8 hεϑ hρϑ hsϑ hplaq1 hal_p hal_m hal_0 heq
    hbg1 hcbg1
    (fun ℓ ↦ by
      have h := hM1_norm ℓ
      rw [hYmat ℓ, frobNorm_lieMat] at h
      linarith only [h, hrr])
    (fun ℓ ↦ by
      rw [hV1p ℓ, ← hYmat ℓ]
      exact hY_val ℓ)
    (fun ℓ ↦ by
      rw [hV1m ℓ, ← hYmat ℓ]
      exact hY'_val ℓ)
    (fun ℓ ↦ by
      rw [hV10 ℓ]
      exact hY0_val ℓ)
    (fun ℓ hℓ ↦ hYout ℓ fun h ↦
      hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hΛ ℓ.1 h)⟩))
    hEh hr1
    (by rw [hE'])
    (by
      rw [e6]
      exact hcK)
  rw [e6, e2] at hfree
  unfold regFreeSecondDiff at hfree
  -- the kernel form of the second level
  have hK2 := hKmain hN1 Λ2 W1_bg_Λ W1_out V2 ha2 hσ0' hσ1' hω0' hσω' hr2 hrp2 hra2
    hϑ0' hϑ1'
    ((mul_le_mul_of_nonneg_left hr21 (Real.sqrt_nonneg _)).trans
      (hrm1.trans (min_le_right _ _)))
    hρ8' hεn8' hεϑ' hρϑ' hsϑ' hplaq2 hal_2 hbg2 hcbg2 y y' hy hy'
  rw [← hYc] at hK2
  -- the squared norm from the curl form and the wire
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : Link4D N2 → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ∀ ℓ, Y0 ℓ = 0 := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  have hF3 := fine_norm_le_curl_add_wire_add_coarse hN1
    (regChartHalfDiffEucl L hN1 Λ2 y y') Y0
  rw [← hYc] at hF3
  have eW : (∑ ℓ : Link4D N2,
        ‖Y0 ℓ - linLongTwoStep Yc (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ ℓ : Link4D N2, ‖linLongTwoStep Yc (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hY0 ℓ, zero_sub, norm_neg]
  have eK : (∑ ℓ : Link4D N2, ‖Y0 ℓ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [hY0 ℓ, norm_zero, zero_pow two_ne_zero]
  rw [eW, eK] at hF3
  have eS1' : (∑ w : NonTreeLink4D N2 N1, ‖regChartHalfDiffEucl L hN1 Λ2 y y' w‖ ^ 2) =
      ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    rw [hYc]
    exact (sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y')).symm
  rw [eS1'] at hK2
  -- the squared distance of the points
  have hy4 : (∑ j, (y j - y' j) ^ 2) = 4 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    have hE : (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) =
        ∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hYmat ℓ, frobNorm_lieMat]
    rw [hE, hH1_pars]
    ring
  -- the loss of the chart complement
  have hpn := (regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ1 a1 β W_bg_Λ hr1
    (lt_of_le_of_lt (hrm1.trans (min_le_left _ _)) hrQ_lt) V10 W_out).2.1
  have hx0 : 0 ≤ 6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) +
      (a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
        E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) := by linarith only [hcK]
  have hK10 : 0 ≤ 2 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖) :=
    mul_nonneg (by linarith only [hk10]) hS1n
  have hsm : 6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) +
        (a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
          E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) +
        2 * (2 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hq24 hA1
    have h2 := mul_nonneg hE0 hS2n
    have h3 := mul_le_mul_of_nonneg_left hS2r
      (by linarith only [hk10, hA1] : (0 : ℝ) ≤ 6 * k1 + a1 / 408)
    have h4 := mul_le_mul_of_nonneg_left hS1r (by linarith only [hk10] : (0 : ℝ) ≤ 4 * k1)
    linarith only [h1, h2, h3, h4, hsmall]
  have hG := exp_mul_cosh_sub_one_le hx0 hK10 hsm
  exact level_alone_arith (A1 := a1 / 9792) (B2 := a2 / 17 * σ2) (R2 := 186640 * a2)
    (κ := κ) (e1 := e1) (p0 := p0) (k6 := 6 * k1) (k2 := 2 * k1) (n := n)
    hq1n (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS2n hA1 hE0
    (by linarith only [hk10]) hpn hp0 hS1sq he1 hc1 hq hW (by linarith only [hF3])
    (by linarith only [hG]) hfree hK2 hy4

end

end Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
