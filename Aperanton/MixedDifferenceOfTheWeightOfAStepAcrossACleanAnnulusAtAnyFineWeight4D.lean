/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
import Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

/-!
# The mixed difference of the weight of a step across a clean annulus at any fine weight

Namespace `Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D`.

## What it proves

`Z V = stepStapledWeight G s a W V` is the weight of a block step at the coarse field `V`, for
a continuous positive weight `W` of the fine field. `E_S` is the mean over the links of a set
`S` at that weight (`stepSetCondExpectW`, root 2591), given the coarse field and the fine links
off `S`.

1. `stepSetCondExpectW_weighted_enclosure`, `stepSetCondExpectW_larger_enclosure`: AN INTERVAL
   OF A MEAN OVER A SET PASSES TO EVERY LARGER SET. If `l ≤ E_S F ≤ r` at every configuration
   and `S ⊆ T`, then `l ≤ E_T F ≤ r` at every configuration, and for every bounded measurable
   `H ≥ 0` that is constant along the links of `S`: `l E_T H ≤ E_T (F H) ≤ r E_T H`.
2. `stepSetCondExpectW_cutoff_removal`: A CUTOFF COMES OFF A MEAN AT THE PRICE OF ITS OWN
   FAILURE. For a cutoff `0 ≤ χ ≤ 1` with `1 - q ≤ E_S χ` at every configuration, `S ⊆ T`, and
   every bounded measurable `F ≥ 0` that is constant along the links of `S`:
   `(1 - q) E_T F ≤ E_T (F χ) ≤ E_T F` and `1 - q ≤ E_T χ ≤ 1`. The price is `q` for every such
   `F`, whatever its supremum.
3. `stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost`: THE TWO-SIDED RATIO WITH NO
   CUTOFF. With 2, a number `μ₀ ≥ 0`, `C ≤ exp c` and `exp (-η) ≤ 1 - q`: from
   `E_T (F χ) ≤ C μ₀ E_T χ` and `μ₀ E_T χ ≤ C E_T (F χ)` at a configuration,
   `exp (-(c + η)) μ₀ ≤ E_T F ≤ exp (c + η) μ₀` there.
4. `kerQuot_readsTreeGaugeOn`: THE QUOTIENT OF THE KERNEL AT TWO COARSE FIELDS READS THE TREE
   GAUGE ON EVERY REGION THAT HOLDS THE TWO BLOCKS OF EACH COARSE LINK WHERE THE FIELDS DIFFER.
5. `readsTreeGaugeOn_patchLinks_regNonTree`: a function that reads the tree gauge on a region
   is constant along the non-tree links of every disjoint region.
6. `annulus_stepSetCondExpectW_two_sided_no_cutoff`: THE TWO-SIDED RATIO OF A MEAN ACROSS A
   CLEAN ANNULUS, WITH NO CUTOFF, AT EVERY CONFIGURATION. For an annulus `Γ` of blocks with its
   hole, the cutoff `χ_Γ` of root 2599 (the chart indicator of `Γ` times its two collar
   cutoffs), a region `Λ₁` with `1 - q ≤ E_{Λ₁} χ_Γ` at every configuration, a set `T` of links
   that holds the non-tree links of `Γ`, of the hole and of `Λ₁`, and every bounded measurable
   `F ≥ 0` that reads the tree gauge on a region `Λ_F` of the hole disjoint from `Λ₁`: there is
   `μ₀ ≥ 0` with `exp (-(c + η)) μ₀ ≤ E_T F ≤ exp (c + η) μ₀` at every configuration, where
   `c = 4 blockRatioOsc + 4 ε` and `exp (-η) ≤ 1 - q`.
7. `annulus_abs_log_stepStapledWeight_fourPoint_le`: THE MIXED DIFFERENCE OF THE LOGARITHM OF
   THE WEIGHT OF A STEP ACROSS A CLEAN ANNULUS. For four coarse fields that exchange their
   values link by link, with `V10` different from `V00` only at coarse links whose two blocks
   lie in `Λ_F`, and `V01` different from `V00` only at coarse links whose two blocks lie in a
   region disjoint from a region `Λ_T` that holds `Γ`, the hole and `Λ₁`:

       |log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 (4 blockRatioOsc + 4 ε + η).

## The hypotheses of statements 6 and 7

At the coarse field of the mean (`V00` in statement 7): the flat form of the chart potential
`stepChartPot` of the annulus at its clean exteriors, in the three properties of root 2599 (the
midpoint modulus with the couplings of its layers; the force constants of its response to a
change of the outside; the bound `ε` of its responses to a change of the hole), and the mean
`1 - q` of the cutoff over the non-tree links of `Λ₁` at every configuration.

## The row in the library

For Wilson's weight, root 1704 passes the cutoff of a selected annulus through the mean over
the links of its collar (`first_comparison`, with the factor 4), and root 1845 holds the mixed
difference of the logarithm of the first effective weight of SU(2) (`individual`). Root 2606
holds the ratio with no cutoff for a pickup between two positive bounds `lo ≤ F ≤ hi`, with the
factor `hi / lo` on the cost. Statement 2 holds it for every bounded measurable `F ≥ 0` with the
cost alone; the quotient of the kernel at two coarse fields that differ in the hole by any
amount is such a pickup (statement 4). Root 2604 holds the passage from the two-sided ratio of
the quotient of a set to the four weights of a step (`abs_log_stepStapledWeight_fourPoint_le`),
and root 2607 reads a mixed difference of the logarithm of a fine weight as the hypothesis of
root 2599 on the responses to a change of the hole. Statement 7 is that mixed difference for the
weight `stepStapledWeight a W` of the next level, from the three flat properties and the cost at
the level of `W`.

## The constants at the values the hypotheses force

For `q ≤ 1/2` the number `η = 2 q` is admitted, since `1 - q ≥ exp (-2 q)` there. The bound of
statement 7 is then `8 blockRatioOsc + 8 ε + 4 q`: the loss of one turn of the induction over
the levels, with the cost of the cutoff entering once and with the factor four.

## The controls

`V10 = V00`: the exchange gives `V11 = V01` and statement 7 reads `0 ≤ 2 (c + η)`. `χ = 1`:
`q = 0` is admitted and statement 2 reads `E_T F ≤ E_T F`. `F = 1`, `μ₀ = 1`, `C = 1`, `c = 0`
in statement 3: `exp (-η) ≤ 1 ≤ exp η`.

## The field it works towards

One turn of the induction over the levels for the pin of a mean over a set of links: the
hypothesis of root 2599 on the responses of the chart potential to a change of the hole, at the
level below, from the three flat properties and the cost of the cutoff at the level above
(through root 2607); with it the covariances `levelCov` of the levels below the top (root 2589)
and the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371).

## Domain of the theorems

Statements 1 to 5: every compact group, every doubled lattice, every continuous positive fine
weight. Statements 6, 7: every compact connected simple Lie group in the frame of the library,
every centre, inner radius and numbers `m`, `r` of shells, every sharpness, every continuous
positive fine weight of the fields with values in the carrier that is invariant under the gauge
changes inside blocks.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D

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

open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral stepSetPartition_pos
  stepSetCondExpect_eq_div)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.RegionalFourPointInnerSideStep4D (regGlueOut regGlueOut_of_mem)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D (wOnGroup
  stepSetCondExpectW stepSetCondExpectW_eq_div stepChartPot CollarClean)
open Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D
  (annulus_stepSetCondExpectW_two_sided)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_pull_out_off_set stepSetCondExpect_zero_weight_pos
  stepSetCondExpectW_nonneg stepSetCondExpectW_mono stepSetCondExpectW_const
  stepSetCondExpectW_const_mul abs_stepSetCondExpectW_le measurable_stepSetCondExpectW
  stepSetCondExpectW_tower stapledBlockKer_mul_eq_of_exchange
  abs_log_stepStapledWeight_fourPoint_le)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
  (treeGaugeFixedNonTree_patchLinks_of_notMem patchNonTree_apply_notMem)
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
  (treeGaugeConfig treeGaugeConfig_eq_one_of_mem_treeLinkFinset stapledLinkAct_treeGaugeConfig)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)

/-! ## Section 1. An interval of a mean over a set passes to every larger set -/

/-- **(1) `stepSetCondExpectW_weighted_enclosure`.** AN INTERVAL OF A MEAN OVER A SET PASSES TO
    EVERY LARGER SET, WITH A FACTOR: if `l ≤ E_S F ≤ r` at every configuration, `S ⊆ T` and
    `H ≥ 0` is constant along the links of `S`, then `l E_T H ≤ E_T (F H) ≤ r E_T H`. -/
theorem stepSetCondExpectW_weighted_enclosure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e : Link4D Nf, S e → T e)
    {F H : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {X : ℝ} (hF_b : ∀ U, |F U| ≤ X)
    (hH_m : Measurable H) {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y) (hH0 : ∀ U, 0 ≤ H U)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype S → G), H (patchLinks S u U) = H U)
    (Vc : Link4D Nc → G) {l r : ℝ}
    (he : ∀ U : Link4D Nf → G,
      l ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ≤ r)
    (U : Link4D Nf → G) :
    l * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T H Vc U ≤
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * H U') Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * H U') Vc U ≤
        r * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T H Vc U := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hH_b U)
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hF_b U)
  have hFH_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * H U') := hF_m.mul hH_m
  have hFH_b : ∀ U' : Link4D Nf → G, |F U' * H U'| ≤ X * Y := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hF_b U') (hH_b U') (abs_nonneg _) hX0
  have hE_m := measurable_stepSetCondExpectW G (Nf := Nf) (Nc := Nc) hs a hW S hF_m Vc
  have hE_b := abs_stepSetCondExpectW_le G (Nf := Nf) (Nc := Nc) hs a hW hWpos S hF_m hF_b Vc
  -- the factor comes out of the mean over `S`
  have hinner : (fun U' : Link4D Nf → G ↦
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (fun U'' ↦ F U'' * H U'') Vc U') =
      fun U' ↦ H U' * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U' :=
    funext fun U' ↦
      stepSetCondExpectW_pull_out_off_set G s a W S F H Vc U' (fun u ↦ hH_off U' u)
  have hq : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * H U') Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T
        (fun U' ↦ H U' * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U') Vc U := by
    have ht := stepSetCondExpectW_tower G (Nf := Nf) (Nc := Nc) hs a hW hWpos S T hst hFH_m
      hFH_b Vc U
    rw [hinner] at ht
    exact ht.symm
  have hb' : ∀ U' : Link4D Nf → G,
      |H U' * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U'| ≤ Y * X :=
    fun U' ↦ by
      rw [abs_mul]
      exact mul_le_mul (hH_b U') (hE_b U') (abs_nonneg _) hY0
  have hc : ∀ (c : ℝ) (U' : Link4D Nf → G), |c * H U'| ≤ |c| * Y := fun c U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH_b U') (abs_nonneg _)
  rw [hq, ← stepSetCondExpectW_const_mul G s a W T l H Vc U,
    ← stepSetCondExpectW_const_mul G s a W T r H Vc U]
  exact ⟨stepSetCondExpectW_mono G hs a hW hWpos T (hH_m.const_mul l) (hH_m.mul hE_m)
      (hc l) hb' (fun U' ↦ (mul_comm l (H U')).le.trans
        (mul_le_mul_of_nonneg_left (he U').1 (hH0 U'))) Vc U,
    stepSetCondExpectW_mono G hs a hW hWpos T (hH_m.mul hE_m) (hH_m.const_mul r)
      hb' (hc r) (fun U' ↦ (mul_le_mul_of_nonneg_left (he U').2 (hH0 U')).trans
        (mul_comm (H U') r).le) Vc U⟩

/-- **(1) `stepSetCondExpectW_larger_enclosure`.** If `l ≤ E_S F ≤ r` at every configuration
    and `S ⊆ T`, then `l ≤ E_T F ≤ r` at every configuration. -/
theorem stepSetCondExpectW_larger_enclosure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e : Link4D Nf, S e → T e)
    {F : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {X : ℝ} (hF_b : ∀ U, |F U| ≤ X)
    (Vc : Link4D Nc → G) {l r : ℝ}
    (he : ∀ U : Link4D Nf → G,
      l ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ≤ r)
    (U : Link4D Nf → G) :
    l ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ≤ r := by
  have hE_m := measurable_stepSetCondExpectW G (Nf := Nf) (Nc := Nc) hs a hW S hF_m Vc
  have hE_b := abs_stepSetCondExpectW_le G (Nf := Nf) (Nc := Nc) hs a hW hWpos S hF_m hF_b Vc
  have ht := stepSetCondExpectW_tower G (Nf := Nf) (Nc := Nc) hs a hW hWpos S T hst hF_m hF_b
    Vc U
  have hcabs : ∀ c : ℝ, ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ c) U'| ≤ |c| :=
    fun _ _ ↦ le_rfl
  have hlo := stepSetCondExpectW_mono G hs a hW hWpos T measurable_const hE_m (hcabs l) hE_b
    (fun U' ↦ (he U').1) Vc U
  have hhi := stepSetCondExpectW_mono G hs a hW hWpos T hE_m measurable_const hE_b (hcabs r)
    (fun U' ↦ (he U').2) Vc U
  rw [stepSetCondExpectW_const G hs a hW hWpos T l Vc U, ht] at hlo
  rw [stepSetCondExpectW_const G hs a hW hWpos T r Vc U, ht] at hhi
  exact ⟨hlo, hhi⟩

/-! ## Section 2. A cutoff comes off a mean at the price of its own failure -/

/-- **(2) `stepSetCondExpectW_cutoff_removal`.** A CUTOFF COMES OFF A MEAN AT THE PRICE OF ITS
    OWN FAILURE: for a cutoff `0 ≤ χ ≤ 1` with `1 - q ≤ E_S χ` at every configuration, `S ⊆ T`
    and a bounded measurable `F ≥ 0` constant along the links of `S`,
    `(1 - q) E_T F ≤ E_T (F χ) ≤ E_T F` and `1 - q ≤ E_T χ ≤ 1`. -/
theorem stepSetCondExpectW_cutoff_removal (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e : Link4D Nf, S e → T e)
    {F χ : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {X : ℝ} (hF_b : ∀ U, |F U| ≤ X)
    (hF0 : ∀ U, 0 ≤ F U)
    (hF_off : ∀ (U : Link4D Nf → G) (u : Subtype S → G), F (patchLinks S u U) = F U)
    (hχ_m : Measurable χ) (hχ : ∀ U, 0 ≤ χ U ∧ χ U ≤ 1)
    (Vc : Link4D Nc → G) {q : ℝ}
    (hcost : ∀ U : Link4D Nf → G,
      1 - q ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S χ Vc U)
    (U : Link4D Nf → G) :
    (1 - q) * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ≤
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * χ U') Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * χ U') Vc U ≤
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ∧
      1 - q ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T χ Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T χ Vc U ≤ 1 := by
  have hχb : ∀ U' : Link4D Nf → G, |χ U'| ≤ 1 := fun U' ↦
    abs_le.mpr ⟨by linarith [(hχ U').1], (hχ U').2⟩
  have he : ∀ U' : Link4D Nf → G,
      1 - q ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S χ Vc U' ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S χ Vc U' ≤ 1 := fun U' ↦
    ⟨hcost U', (le_abs_self _).trans
      (abs_stepSetCondExpectW_le G hs a hW hWpos S hχ_m hχb Vc U')⟩
  have hcomm : (fun U' : Link4D Nf → G ↦ χ U' * F U') = fun U' ↦ F U' * χ U' :=
    funext fun U' ↦ mul_comm _ _
  have h1 := stepSetCondExpectW_weighted_enclosure G hs a hW hWpos S T hst hχ_m hχb
    hF_m hF_b hF0 hF_off Vc he U
  rw [hcomm, one_mul] at h1
  have h2 := stepSetCondExpectW_larger_enclosure G hs a hW hWpos S T hst hχ_m hχb Vc he U
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The arithmetic of the ratio with no cutoff. -/
private lemma two_sided_arith {EF EFχ Eχ C μ₀ c η q : ℝ} (hμ : 0 ≤ μ₀)
    (hC : C ≤ Real.exp c) (hη : Real.exp (-η) ≤ 1 - q) (hFχ0 : 0 ≤ EFχ)
    (ha : (1 - q) * EF ≤ EFχ) (hb : EFχ ≤ EF) (hc1 : 1 - q ≤ Eχ) (hc2 : Eχ ≤ 1)
    (h1 : EFχ ≤ C * μ₀ * Eχ) (h2 : μ₀ * Eχ ≤ C * EFχ) :
    Real.exp (-(c + η)) * μ₀ ≤ EF ∧ EF ≤ Real.exp (c + η) * μ₀ := by
  have hec : 0 < Real.exp c := Real.exp_pos c
  have hg : 0 < Real.exp (-η) := Real.exp_pos _
  have hEF0 : 0 ≤ EF := hFχ0.trans hb
  have hEχ0 : 0 ≤ Eχ := hg.le.trans (hη.trans hc1)
  have e1 : Real.exp (-(c + η)) = Real.exp (-c) * Real.exp (-η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (c + η) = Real.exp η * Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e4 : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the upper chain: `exp (-η) EF ≤ exp c μ₀`
  have u1 : Real.exp (-η) * EF ≤ (1 - q) * EF := mul_le_mul_of_nonneg_right hη hEF0
  have u2 : C * (μ₀ * Eχ) ≤ Real.exp c * (μ₀ * Eχ) :=
    mul_le_mul_of_nonneg_right hC (mul_nonneg hμ hEχ0)
  have u3 : Real.exp c * μ₀ * Eχ ≤ Real.exp c * μ₀ * 1 :=
    mul_le_mul_of_nonneg_left hc2 (mul_nonneg hec.le hμ)
  have u4 : Real.exp (-η) * EF ≤ Real.exp c * μ₀ := by
    have e5 : C * μ₀ * Eχ = C * (μ₀ * Eχ) := mul_assoc _ _ _
    have e6 : Real.exp c * μ₀ * Eχ = Real.exp c * (μ₀ * Eχ) := mul_assoc _ _ _
    linarith
  -- the lower chain: `exp (-η) μ₀ ≤ exp c EF`
  have l1 : Real.exp (-η) * μ₀ ≤ (1 - q) * μ₀ := mul_le_mul_of_nonneg_right hη hμ
  have l2 : μ₀ * (1 - q) ≤ μ₀ * Eχ := mul_le_mul_of_nonneg_left hc1 hμ
  have l3 : C * EFχ ≤ Real.exp c * EFχ := mul_le_mul_of_nonneg_right hC hFχ0
  have l4 : Real.exp c * EFχ ≤ Real.exp c * EF := mul_le_mul_of_nonneg_left hb hec.le
  have l5 : Real.exp (-η) * μ₀ ≤ Real.exp c * EF := by
    have e7 : (1 - q) * μ₀ = μ₀ * (1 - q) := mul_comm _ _
    linarith
  constructor
  · rw [e1]
    have h := mul_le_mul_of_nonneg_left l5 (Real.exp_pos (-c)).le
    have e8 : Real.exp (-c) * (Real.exp c * EF) = EF := by
      rw [← mul_assoc, e4, one_mul]
    have e9 : Real.exp (-c) * Real.exp (-η) * μ₀ = Real.exp (-c) * (Real.exp (-η) * μ₀) :=
      mul_assoc _ _ _
    linarith
  · rw [e2]
    have h := mul_le_mul_of_nonneg_left u4 (Real.exp_pos η).le
    have e8 : Real.exp η * (Real.exp (-η) * EF) = EF := by
      rw [← mul_assoc, e3, one_mul]
    have e9 : Real.exp η * Real.exp c * μ₀ = Real.exp η * (Real.exp c * μ₀) :=
      mul_assoc _ _ _
    linarith

/-- **(3) `stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost`.** THE TWO-SIDED RATIO
    WITH NO CUTOFF: under the hypotheses of (2), with `μ₀ ≥ 0`, `C ≤ exp c` and
    `exp (-η) ≤ 1 - q`, from `E_T (F χ) ≤ C μ₀ E_T χ` and `μ₀ E_T χ ≤ C E_T (F χ)` at a
    configuration: `exp (-(c + η)) μ₀ ≤ E_T F ≤ exp (c + η) μ₀` there. -/
theorem stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e : Link4D Nf, S e → T e)
    {F χ : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {X : ℝ} (hF_b : ∀ U, |F U| ≤ X)
    (hF0 : ∀ U, 0 ≤ F U)
    (hF_off : ∀ (U : Link4D Nf → G) (u : Subtype S → G), F (patchLinks S u U) = F U)
    (hχ_m : Measurable χ) (hχ : ∀ U, 0 ≤ χ U ∧ χ U ≤ 1)
    (Vc : Link4D Nc → G) {q : ℝ}
    (hcost : ∀ U : Link4D Nf → G,
      1 - q ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S χ Vc U)
    {C μ₀ c η : ℝ} (hμ : 0 ≤ μ₀) (hC : C ≤ Real.exp c) (hη : Real.exp (-η) ≤ 1 - q)
    (U : Link4D Nf → G)
    (h1 : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * χ U') Vc U ≤
      C * μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T χ Vc U)
    (h2 : μ₀ * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T χ Vc U ≤
      C * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * χ U') Vc U) :
    Real.exp (-(c + η)) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U ≤
        Real.exp (c + η) * μ₀ := by
  obtain ⟨ha, hb, hc1, hc2⟩ := stepSetCondExpectW_cutoff_removal G hs a hW hWpos S T hst
    hF_m hF_b hF0 hF_off hχ_m hχ Vc hcost U
  have hFχ_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * χ U') := hF_m.mul hχ_m
  have hFχ_b : ∀ U' : Link4D Nf → G, |F U' * χ U'| ≤ X * 1 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hF_b U') (abs_le.mpr ⟨by linarith [(hχ U').1], (hχ U').2⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (hF_b U'))
  have hFχ0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos T hFχ_m hFχ_b
    (fun U' ↦ mul_nonneg (hF0 U') (hχ U').1) Vc U
  exact two_sided_arith hμ hC hη hFχ0 ha hb hc1 hc2 h1 h2

/-! ## Section 3. The quotient of the kernel at two coarse fields -/

/-- The quotient of the kernels at two coarse fields is a measurable, bounded, nonnegative
    function of the fine field. -/
private lemma kerQuot_props_md (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V V0 : Link4D Nc → G) :
    ∃ Mq : ℝ,
      Measurable (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) ∧
      (∀ U' : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0| ≤ Mq) ∧
      ∀ U' : Link4D Nf → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 := by
  have hc : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).div
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0)
      fun U' ↦ (stapledBlockKer_pos G hs a U' V0).ne'
  obtain ⟨Mq, hMq⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Mq, hc.measurable, fun U' ↦ ?_, fun U' ↦
    (div_pos (stapledBlockKer_pos G hs a U' V) (stapledBlockKer_pos G hs a U' V0)).le⟩
  have h := hMq U' (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h

/-- **(4) `kerQuot_readsTreeGaugeOn`.** THE QUOTIENT OF THE KERNEL AT TWO COARSE FIELDS READS THE
    TREE GAUGE ON EVERY REGION THAT HOLDS THE TWO BLOCKS OF EACH COARSE LINK WHERE THE FIELDS
    DIFFER. -/
theorem kerQuot_readsTreeGaugeOn {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {V V' : Link4D Nc → G} (Λ : Finset (Site4D Nc))
    (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) :
    ReadsTreeGaugeOn hNf Λ (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
  intro U₁ U₂ hu
  change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U₁ V' /
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U₁ V =
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U₂ V' /
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U₂ V
  unfold stapledBlockKer
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : V' ℓ = V ℓ
  · rw [hℓ, div_self (stapledLinkKer_pos G hs _ _ _ _).ne',
      div_self (stapledLinkKer_pos G hs _ _ _ _).ne']
  obtain ⟨hb1, hb2⟩ := hV ℓ hℓ
  have hag (f : Link4D Nf)
      (hf : fineBlock4D hNf f.1 = ℓ.1 ∨ fineBlock4D hNf f.1 = shiftSite4D ℓ.1 ℓ.2) :
      treeGaugeConfig hNf U₁ f = treeGaugeConfig hNf U₂ f := by
    by_cases ht : f ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [treeGaugeConfig_eq_one_of_mem_treeLinkFinset hNf U₁ f ht,
        treeGaugeConfig_eq_one_of_mem_treeLinkFinset hNf U₂ f ht]
    refine hu ⟨f, ht⟩ ?_
    change fineBlock4D hNf f.1 ∈ Λ
    rcases hf with h₁ | h₁
    · rw [h₁]
      exact hb1
    · rw [h₁]
      exact hb2
  have hi (v : G) : stapledLinkAct s a U₁ ℓ v = stapledLinkAct s a U₂ ℓ v := by
    rw [← stapledLinkAct_treeGaugeConfig hNf s a U₁, ← stapledLinkAct_treeGaugeConfig hNf s a U₂]
    exact stapledLinkAct_congr_of_twoBlocks hNf s a ℓ hag v
  have hnorm : stapledLinkNorm G s a U₁ ℓ = stapledLinkNorm G s a U₂ ℓ := by
    unfold stapledLinkNorm
    simp_rw [hi]
  unfold stapledLinkKer
  rw [hi, hi, hnorm]

/-- **(5) `readsTreeGaugeOn_patchLinks_regNonTree`.** A function that reads the tree gauge on a
    region is constant along the non-tree links of every disjoint region. -/
theorem readsTreeGaugeOn_patchLinks_regNonTree {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Λ Λ₁ : Finset (Site4D Nc)} (hdisj : Disjoint Λ Λ₁)
    {F : (Link4D Nf → G) → ℝ} (hF : ReadsTreeGaugeOn hNf Λ F)
    (U : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf Λ₁) → G) :
    F (patchLinks (regNonTreeLinkSet hNf Λ₁) u U) = F U :=
  hF _ _ fun _ hw ↦ treeGaugeFixedNonTree_patchLinks_of_notMem G hNf Λ₁ u U
    (Finset.disjoint_left.mp hdisj hw)

/-! ## Section 4. The two-sided ratio with no cutoff and the mixed difference across an annulus -/

/-- The integral of a continuous positive weight over the links of a set is positive. -/
private lemma stepSetIntegral_weight_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  have h := stepSetCondExpect_zero_weight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos S Vc U
  rw [stepSetCondExpect_eq_div] at h
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a 0 S Vc U
  have e1 : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U /
          stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U *
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U :=
    (div_mul_cancel₀ _ hZ.ne').symm
  rw [e1]
  exact mul_pos h hZ

/-- The integral of the weight times a function is the mean of the function times the integral
    of the weight. -/
private lemma stepSetIntegral_weight_mul_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (f : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  rw [stepSetCondExpectW_eq_div G hs a W S f Vc U,
    div_mul_cancel₀ _ (stepSetIntegral_weight_pos G hs a hW hWpos S Vc U).ne']

/-- **(6) `annulus_stepSetCondExpectW_two_sided_no_cutoff`.** THE TWO-SIDED RATIO OF A MEAN
    ACROSS A CLEAN ANNULUS, WITH NO CUTOFF, AT EVERY CONFIGURATION: under the three flat
    properties of the chart potential at the clean exteriors and the mean `1 - q` of the cutoff
    of the annulus over the non-tree links of `Λ₁`, for every bounded measurable `F ≥ 0` that
    reads the tree gauge on a region of the hole disjoint from `Λ₁` there is `μ₀ ≥ 0` with
    `exp (-(c + η)) μ₀ ≤ E_T F ≤ exp (c + η) μ₀` at every configuration,
    `c = 4 blockRatioOsc + 4 ε`, `exp (-η) ≤ 1 - q`. -/
theorem annulus_stepSetCondExpectW_two_sided_no_cutoff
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
    (F : (Link4D Nf → G) → ℝ) (Λ_F Λ₁ : Finset (Site4D Nc))
    (T : Link4D Nf → Prop) [DecidablePred T]
    (hF_m : Measurable F) (hF_b : ∀ U' : Link4D Nf → G, |F U'| ≤ BF)
    (hF0 : ∀ U' : Link4D Nf → G, 0 ≤ F U')
    (hF_reads : ReadsTreeGaugeOn hNf Λ_F F)
    (hΛF : Λ_F ⊆ annulusHoleBlocks4D z₀ r_in) (hdisj : Disjoint Λ_F Λ₁)
    (hT : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf
        (concentricBlockAnnulus4D z₀ r_in (m + 1 + r) ∪ annulusHoleBlocks4D z₀ r_in) e →
      T e)
    (hT₁ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf Λ₁ e → T e)
    {q η : ℝ} (hη : Real.exp (-η) ≤ 1 - q) :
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
    let c := 4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε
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
      ∃ d : (Fin (flatDim (fun j ↦ D (m + 1 + j)) r) → ℝ) → ℝ, Continuous d ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o) z - P (regGlueOut hNf Γ Λ_i W_i' W_o) z -
            d (flatInnerBlock D m r z)| ≤ ε) ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o') z - P (regGlueOut hNf Γ Λ_i W_i' W_o') z -
            d (flatInnerBlock D m r z)| ≤ ε)) →
    (∀ U : Link4D Nf → G, 1 - q ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H)
        (regNonTreeLinkSet hNf Λ₁) χ_Γ Vc U) →
    ∃ μ₀ : ℝ, 0 ≤ μ₀ ∧ ∀ U : Link4D Nf → G,
      Real.exp (-(c + η)) * μ₀ ≤
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H) T
            F Vc U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H) T
            F Vc U ≤ Real.exp (c + η) * μ₀ := by
  intro Γ Λ_i D e P χ_Γ c hflat hforce hsand hcost
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨hdisj_Γi, _⟩ := disjoint_annulus_hole_outerBuffer4D z₀ r_in (m + 1 + r)
  have hWg_c : Continuous (wOnGroup L W_H (N := Nf)) :=
    hW.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hWg_pos : ∀ U' : Link4D Nf → G, 0 < wOnGroup L W_H U' := fun U' ↦ hW0 _
  -- the cutoff is measurable with values between zero and one
  have h1Γ_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ a 0 W_bg
      hr_pos hr_lt).1
  obtain ⟨hκin_m, hκout_m, hκin_b, hκout_b, hκin_nn, hκout_nn, _, _, _, _⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align
  have hχ_m : Measurable χ_Γ :=
    ((measurable_const.indicator h1Γ_m).mul hκin_m).mul hκout_m
  have hχ : ∀ U' : Link4D Nf → G, 0 ≤ χ_Γ U' ∧ χ_Γ U' ≤ 1 := fun U' ↦ by
    dsimp only [χ_Γ]
    have h1_nn : 0 ≤ (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
        (fun _ ↦ (1 : ℝ)) U' := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U'
    have h1_le : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator
        (fun _ ↦ (1 : ℝ)) U' ≤ 1 := by
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        exact zero_le_one
    have h2_nn : 0 ≤ annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq
        r_align U' := hκin_nn _
    have h2_le : annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq
        r_align U' ≤ 1 := (le_abs_self _).trans (hκin_b U')
    have h3_nn : 0 ≤ annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq
        r_align U' := hκout_nn _
    have h3_le : annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq
        r_align U' ≤ 1 := (le_abs_self _).trans (hκout_b U')
    refine ⟨mul_nonneg (mul_nonneg h1_nn h2_nn) h3_nn, ?_⟩
    have h12 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U' ≤ 1 :=
      (mul_le_of_le_one_right h1_nn h2_le).trans h1_le
    exact (mul_le_of_le_one_right (mul_nonneg h1_nn h2_nn) h3_le).trans h12
  have hχ_b : ∀ U' : Link4D Nf → G, |χ_Γ U'| ≤ 1 := fun U' ↦
    abs_le.mpr ⟨by linarith [(hχ U').1], (hχ U').2⟩
  -- the pickup: gauge invariant inside blocks, a function of the hole, constant along `Λ₁`
  have hF_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, F (gaugeTransform4D g U') = F U' := fun g hg U' ↦
    hF_reads _ _ fun w _ ↦ by rw [(treeGaugeFixedNonTree_props G hNf).2.1 g hg U']
  have hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Γ → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Γ W_m (regGlueOut hNf Γ Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Γ W_m' (regGlueOut hNf Γ Λ_i W_i W_o'))) :=
    fun W_m W_m' W_i W_o W_o' ↦ hF_reads _ _ fun w hw ↦ by
      have hi : fineBlock4D hNf w.1.1 ∈ Λ_i := hΛF hw
      have hnot_Γ : fineBlock4D hNf w.1.1 ∉ Γ := Finset.disjoint_right.mp hdisj_Γi hi
      rw [congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w,
        congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w,
        patchNonTree_apply_notMem hNf Γ W_m _ hnot_Γ,
        patchNonTree_apply_notMem hNf Γ W_m' _ hnot_Γ,
        regGlueOut_of_mem hNf Γ Λ_i W_i W_o ⟨w, hnot_Γ⟩ hi,
        regGlueOut_of_mem hNf Γ Λ_i W_i W_o' ⟨w, hnot_Γ⟩ hi]
  have hF_off : ∀ (U' : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf Λ₁) → G),
      F (patchLinks (regNonTreeLinkSet hNf Λ₁) u U') = F U' := fun U' u ↦
    readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hF_reads U' u
  -- the mean of the cutoff over `T` and the positivity of its integral
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have hq1 : 0 < 1 - q := lt_of_lt_of_le (Real.exp_pos _) hη
  have hEχ := stepSetCondExpectW_cutoff_removal G hs a hWg_c hWg_pos
    (regNonTreeLinkSet hNf Λ₁) T hT₁ hF_m hF_b hF0 hF_off hχ_m hχ Vc hcost U₀
  have hIW := stepSetIntegral_weight_pos G (Nf := Nf) (Nc := Nc) hs a hWg_c hWg_pos T Vc U₀
  have hpos : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
      (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc U₀ := by
    rw [stepSetIntegral_weight_mul_eq G hs a hWg_c hWg_pos T χ_Γ Vc U₀]
    exact mul_pos (lt_of_lt_of_le hq1 hEχ.2.2.1) hIW
  have hFχ_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * χ_Γ U') := hF_m.mul hχ_m
  have hFχ_b : ∀ U' : Link4D Nf → G, |F U' * χ_Γ U'| ≤ BF * 1 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hF_b U') (hχ_b U') (abs_nonneg _) ((abs_nonneg _).trans (hF_b U'))
  have hFχ0 : ∀ U' : Link4D Nf → G, 0 ≤ F U' * χ_Γ U' := fun U' ↦
    mul_nonneg (hF0 U') (hχ U').1
  have e1 : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
        (fun U' ↦ wOnGroup L W_H U' * (F U' * χ_Γ U')) Vc U₀ =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H) T
          (fun U' ↦ F U' * χ_Γ U') Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
          (wOnGroup L W_H) Vc U₀ :=
    stepSetIntegral_weight_mul_eq G hs a hWg_c hWg_pos T (fun U' ↦ F U' * χ_Γ U') Vc U₀
  have hμ₀ : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
        (fun U' ↦ wOnGroup L W_H U' * (F U' * χ_Γ U')) Vc U₀ /
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
        (fun U' ↦ wOnGroup L W_H U' * χ_Γ U') Vc U₀ := by
    refine div_nonneg ?_ hpos.le
    rw [e1]
    exact mul_nonneg
      (stepSetCondExpectW_nonneg G hs a hWg_c hWg_pos T hFχ_m hFχ_b hFχ0 Vc U₀) hIW.le
  refine ⟨_, hμ₀, fun U ↦ ?_⟩
  have h2s := annulus_stepSetCondExpectW_two_sided L hNf z₀ r_in hr_pos hr_lt hκ hℓ hΛ hγ0 hγ1
    hε hk1 m r hmk a W_bg Vc hW hW0 hW_inv F T hF_m hF_b hF0 hF_inv hF_loc hT hflat hforce
    hsand U₀ hpos U
  exact stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost G hs a hWg_c hWg_pos
    (regNonTreeLinkSet hNf Λ₁) T hT₁ hF_m hF_b hF0 hF_off hχ_m hχ Vc hcost hμ₀ le_rfl hη U
    h2s.1 h2s.2

/-- **(7) `annulus_abs_log_stepStapledWeight_fourPoint_le`.** THE MIXED DIFFERENCE OF THE
    LOGARITHM OF THE WEIGHT OF A STEP ACROSS A CLEAN ANNULUS: for four coarse fields that
    exchange their values link by link, `V10` different from `V00` only at coarse links whose two
    blocks lie in a region `Λ_F` of the hole, `V01` different from `V00` only at coarse links
    whose two blocks lie in a region disjoint from `Λ_T ⊇ Γ ∪ hole ∪ Λ₁`, under the three flat
    properties of the chart potential and the mean `1 - q` of the cutoff at `V00`:
    `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 (4 blockRatioOsc + 4 ε + η)`. -/
theorem annulus_abs_log_stepStapledWeight_fourPoint_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf r_plaq r_align κ ℓ₀ Λ₀ γ ε : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ) (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (V00 V10 V01 V11 : Link4D Nc → G) (Λ_F Λ₁ Λ_T Λ_o : Finset (Site4D Nc))
    (hΛF : Λ_F ⊆ annulusHoleBlocks4D z₀ r_in) (hdisj : Disjoint Λ_F Λ₁)
    (hΓT : concentricBlockAnnulus4D z₀ r_in (m + 1 + r) ∪ annulusHoleBlocks4D z₀ r_in ⊆ Λ_T)
    (h₁T : Λ₁ ⊆ Λ_T) (hdisj_o : Disjoint Λ_o Λ_T)
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ))
    {q η : ℝ} (hη : Real.exp (-η) ≤ 1 - q) :
    let Γ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let Λ_i := annulusHoleBlocks4D z₀ r_in
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let P : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ stepChartPot L hNf Γ a W_H W_bg W V00 (fun i ↦ y (e i))
    let χ_Γ : (Link4D Nf → G) → ℝ := fun U' ↦
      (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg V00 r_plaq r_align U' *
        annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg V00 r_plaq r_align U'
    let c := 4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) V00 r_plaq r_align →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf (P (regGlueOut hNf Γ Λ_i W_i W_o)) κ ∧
        ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
          (P (regGlueOut hNf Γ Λ_i W_i W_o))) →
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) V00 r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') V00 r_plaq r_align →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r)
        (fun y ↦ P (regGlueOut hNf Γ Λ_i W_i W_o) y -
          P (regGlueOut hNf Γ Λ_i W_i W_o') y)) →
    (∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) V00 r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') V00 r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o) V00 r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o') V00 r_plaq r_align →
      ∃ d : (Fin (flatDim (fun j ↦ D (m + 1 + j)) r) → ℝ) → ℝ, Continuous d ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o) z - P (regGlueOut hNf Γ Λ_i W_i' W_o) z -
            d (flatInnerBlock D m r z)| ≤ ε) ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o') z - P (regGlueOut hNf Γ Λ_i W_i' W_o') z -
            d (flatInnerBlock D m r z)| ≤ ε)) →
    (∀ U : Link4D Nf → G, 1 - q ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H)
        (regNonTreeLinkSet hNf Λ₁) χ_Γ V00 U) →
    |Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wOnGroup L W_H) V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wOnGroup L W_H) V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wOnGroup L W_H) V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wOnGroup L W_H) V00)| ≤ 2 * (c + η) := by
  intro Γ Λ_i D e P χ_Γ c hflat hforce hsand hcost
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hWg_c : Continuous (wOnGroup L W_H (N := Nf)) :=
    hW.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hWg_pos : ∀ U' : Link4D Nf → G, 0 < wOnGroup L W_H U' := fun U' ↦ hW0 _
  -- the quotient of the kernel at `V10` and `V00`: a pickup of the hole
  obtain ⟨Mq, hq_m, hq_b, hq0⟩ := kerQuot_props_md G (Nf := Nf) hs a V10 V00
  have hq_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_F hV10
  obtain ⟨μ₀, _, hrat⟩ := annulus_stepSetCondExpectW_two_sided_no_cutoff L hNf z₀ r_in hr_pos
    hr_lt hκ hℓ hΛ hγ0 hγ1 hε hk1 m r hmk a W_bg V00 hW hW0 hW_inv
    (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
      U' V10 / stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V00)
    Λ_F Λ₁ (regNonTreeLinkSet hNf Λ_T) hq_m hq_b hq0 hq_reads hΛF hdisj
    (fun e he ↦ ⟨he.1, hΓT he.2⟩) (fun e he ↦ ⟨he.1, h₁T he.2⟩) hη hflat hforce hsand hcost
  -- the quotient of the kernel at `V01` and `V00` is constant along the links of `Λ_T`
  have hq01_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_o hV01
  have hoff : ∀ (U : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf Λ_T) → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (patchLinks (regNonTreeLinkSet hNf Λ_T) u U) V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (patchLinks (regNonTreeLinkSet hNf Λ_T) u U) V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V00 :=
    fun U u ↦ readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj_o hq01_reads U u
  exact abs_log_stepStapledWeight_fourPoint_le G hs a hWg_c hWg_pos
    (regNonTreeLinkSet hNf Λ_T) V00 V10 V01 V11
    (fun U ↦ stapledBlockKer_mul_eq_of_exchange G L.carrier.wilsonPlaq a U V00 V10 V01 V11 hex)
    hoff (fun U ↦ (hrat U).1) (fun U ↦ (hrat U).2)

end

end Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
