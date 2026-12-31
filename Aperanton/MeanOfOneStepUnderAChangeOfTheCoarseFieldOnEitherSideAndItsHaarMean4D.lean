/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
import Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
import Aperanton.RegionConditionalExpectation4D

/-!
# The mean of one step under a change of the coarse field on either side, and its Haar mean

Namespace `Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D`.

## What it proves

`m_V f = weightCondFluctExpect G s a W f V` is the mean of one block step of a function `f` of
the fine field at a continuous positive fine weight `W`, a function of the coarse field `V`.
`RelativeW … Λ_F T δ V` (root 2624) is the relative mixing of the step at `V` between the tree
gauge of a region `Λ_F` and the outside of a set `T` of fine links, with the number `δ`.
`regionCondExpect G s 0 S Φ V` (root 661 at the coupling zero) is the Haar mean of a function `Φ`
of the coarse field over its links of a set `S`, the other links held.

1. `regionCondExpect_zero_eq`, `regionCondExpect_zero_two_sided`,
   `abs_regionCondExpect_zero_sub_le`: at the coupling zero the conditional mean over the links
   of a set is the Haar mean over them; it lies between two bounds that hold at every field
   equal to the given one off the set, and within `ε` of a number `c` when `Φ` is.
2. `continuous_weightCondFluctExpect`, `weightCondFluctExpect_gaugeTransform`: the mean of one
   step of a continuous function is continuous in the coarse field; THE MEAN OF ONE STEP OF A
   GAUGE-INVARIANT FUNCTION AT A GAUGE-INVARIANT FINE WEIGHT IS GAUGE-INVARIANT IN THE COARSE
   FIELD.
3. THE CHANGE OF THE COARSE FIELD ON EITHER SIDE. Let the step have `RelativeW` at `V` with
   `0 ≤ δ`, and let `V'` be a second coarse field.
   `abs_weightCondFluctExpect_sub_le_of_inside_change`: for a bounded measurable `K` constant
   along the links of `T`, and `V'` different from `V` only at coarse links whose two sites lie
   in `Λ_F`: `|m_V' K - m_V K| ≤ (exp (2 δ) - 1) m_V |K|`.
   `abs_weightCondFluctExpect_sub_le_of_far_change`: for `T` the non-tree links of a region
   `Λ_T`, a bounded measurable `P` that reads the tree gauge on `Λ_F`, and `V'` different from
   `V` only at coarse links whose two sites lie in a set `Λ_o` disjoint from `Λ_T`:
   `|m_V' P - m_V P| ≤ (exp (2 δ) - 1) m_V |P|`.
   Both functions are signed; the bound is relative to the mean of the absolute value.
4. THE HAAR MEAN OVER THE CHANGED LINKS. For a set `S` of coarse links whose two sites lie in
   `Λ_F` and a continuous `K` as above (`abs_insideMean_weightCondFluctExpect_sub_le`), and for
   a set `S` of coarse links whose two sites lie in `Λ_o` and a continuous `P` as above
   (`abs_farMean_weightCondFluctExpect_sub_le`):
   `|regionCondExpect G s 0 S (m_· f) V - m_V f| ≤ (exp (2 δ) - 1) m_V |f|`.
5. WHAT THE HAAR MEANS READ. `regionCondExpect_patchLinks_of_subset`: the conditional mean over
   the links of `S` is constant along the links of every set inside `S`.
   `regionCondExpect_gauge_inv`: of a continuous gauge-invariant function it is gauge-invariant.
   `regionCondExpect_readsTreeGaugeOn`: on a doubled lattice, of a continuous gauge-invariant
   function it reads the tree gauge on every set of blocks that holds the blocks of the links
   off `S`.

## The row in the library

For Wilson's weight and SU(2): root 1704 holds the change of every retained link of the inner
ball (`Relative.replace`, the factor `8 (1/2)^J`) and its mean square under the retained law
with the fields of one exceptional set apart (`integrated_change`, `wilson_erase`); root 1837
holds the change of the exterior (`local_predictor`), both changes in turn (`after_both`) and
many balls (`many_replacements`); root 1823 carries functions of raw links by an average over
the gauge changes that fix every block origin. For any continuous positive fine weight root
2621 holds the far change of a nonnegative function within a factor of a local one as a
two-sided ratio, and root 2624 the covariance of a signed function of the region with a signed
function off the set. Statement 3 is that covariance at the quotient of the kernels at the two
coarse fields, which is a function of the region where the fields differ (root 2616); statement
4 puts the Haar mean over the changed links in the place of the change, and statement 5 makes
it a function off a set, resp. a function of a region, for the step one level down.

## The constants at the values the hypotheses force

For `δ ≤ 1/2`: `exp (2 δ) - 1 ≤ 4 δ`. With `δ = 4 blockRatioOsc + 4 ε + η` of root 2616 the
change of the mean of one step and its distance to the Haar mean are at most
`(16 blockRatioOsc + 16 ε + 4 η) m_V |f|`. With the number of root 1704 for Wilson's weight in
the place of `exp (2 δ) - 1` the bound reads `8 (1/2)^J m_V |f|`.

## The controls

`δ = 0`: the mean of one step is unchanged by the change of the coarse field and equals its Haar
mean. `S` empty: the Haar mean over no link of `Φ` is `Φ` (statement 1 at `lo = hi = Φ V`). A
constant `f = c`: both sides of statement 3 read `0 ≤ (exp (2 δ) - 1) |c|`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). Root 2629 bounds the covariance of a
level by the relative mixing of its step, the weight of an exceptional set, and the distances
in mean of the two blocks of the level to a function of a region and to a function off the set.
A block of a level is the mean of one step of the block of the level above (`towerBlock_step`,
root 2589). Statement 4 bounds, at every coarse field where the step has the relative mixing,
the distance of that mean to its Haar mean over the changed links by `exp (2 δ) - 1` times the
mean of the absolute value, and statement 5 gives the two readings root 2629 asks of the Haar
means.

## Domain of the theorems

Statements 1, 5: every compact group, every lattice (`regionCondExpect_readsTreeGaugeOn`: every
doubled lattice), every continuous class function. Statements 2 to 4: every compact group, every
doubled lattice, every continuous positive fine weight, every sharpness.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D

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

open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D
  (weightCondFluctExpect_change)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (kerQuot_readsTreeGaugeOn readsTreeGaugeOn_patchLinks_regNonTree)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight stepStapledWeight_pos
  stepStapledWeight_gauge_inv continuous_stepStapledWeight)
open Aperanton.RegionConditionalExpectation4D (patchLinks_of_not_mem
  continuous_patchLinks_left regionHaar regionCondExpect regionCondPartition
  regionCondExpect_congr_exterior regionCondExpect_gaugeTransform4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (readsTreeGaugeOn_of_gaugeInv_of_local)

/-! ## Section 1. The mean over the links of a set at the coupling zero -/

/-- **(1) `regionCondExpect_zero_eq`.** At the coupling zero the conditional mean over the links
    of a set is the Haar mean over them. -/
theorem regionCondExpect_zero_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (S : Link4D N → Prop) [DecidablePred S]
    (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    regionCondExpect G s 0 S Φ W =
      ∫ u : Subtype S → G, Φ (RegionConditionalExpectation4D.patchLinks S u W)
        ∂(regionHaar G N S) := by
  unfold regionCondExpect regionCondPartition
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  rw [integral_const, probReal_univ, one_smul, div_one]

/-- **(1) `regionCondExpect_zero_two_sided`.** At the coupling zero the conditional mean over
    the links of a set of a continuous function lies between two bounds that hold at every field
    equal to the given one off the set. -/
theorem regionCondExpect_zero_two_sided (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (S : Link4D N → Prop) [DecidablePred S]
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D N → G) {lo hi : ℝ}
    (h : ∀ W' : Link4D N → G, (∀ e, ¬ S e → W' e = W e) → lo ≤ Φ W' ∧ Φ W' ≤ hi) :
    lo ≤ regionCondExpect G s 0 S Φ W ∧ regionCondExpect G s 0 S Φ W ≤ hi := by
  rw [regionCondExpect_zero_eq G s S Φ W]
  have hc : Continuous (fun u : Subtype S → G ↦
      Φ (RegionConditionalExpectation4D.patchLinks S u W)) :=
    hΦ.comp (continuous_patchLinks_left S W)
  have hint : Integrable (fun u : Subtype S → G ↦
      Φ (RegionConditionalExpectation4D.patchLinks S u W)) (regionHaar G N S) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : ∀ u : Subtype S → G,
      lo ≤ Φ (RegionConditionalExpectation4D.patchLinks S u W) ∧
        Φ (RegionConditionalExpectation4D.patchLinks S u W) ≤ hi := fun u ↦
    h _ fun _ he ↦ patchLinks_of_not_mem S u W he
  have hlo : ∀ u : Subtype S → G,
      lo ≤ Φ (RegionConditionalExpectation4D.patchLinks S u W) := fun u ↦ (hb u).1
  have hhi : ∀ u : Subtype S → G,
      Φ (RegionConditionalExpectation4D.patchLinks S u W) ≤ hi := fun u ↦ (hb u).2
  have h1 : ∫ _u : Subtype S → G, lo ∂(regionHaar G N S) ≤
      ∫ u : Subtype S → G, Φ (RegionConditionalExpectation4D.patchLinks S u W)
        ∂(regionHaar G N S) :=
    integral_mono (integrable_const lo) hint hlo
  have h2 : ∫ u : Subtype S → G, Φ (RegionConditionalExpectation4D.patchLinks S u W)
        ∂(regionHaar G N S) ≤
      ∫ _u : Subtype S → G, hi ∂(regionHaar G N S) :=
    integral_mono hint (integrable_const hi) hhi
  rw [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- **(1) `abs_regionCondExpect_zero_sub_le`.** At the coupling zero the conditional mean over
    the links of a set of a continuous function is within `ε` of a number `c` when the function
    is, at every field equal to the given one off the set. -/
theorem abs_regionCondExpect_zero_sub_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (S : Link4D N → Prop) [DecidablePred S]
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D N → G) {c ε : ℝ}
    (h : ∀ W' : Link4D N → G, (∀ e, ¬ S e → W' e = W e) → |Φ W' - c| ≤ ε) :
    |regionCondExpect G s 0 S Φ W - c| ≤ ε := by
  have h2 := regionCondExpect_zero_two_sided G s S hΦ W (lo := c - ε) (hi := c + ε)
    fun W' hW' ↦ by
      have h1 := abs_le.mp (h W' hW')
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [abs_le]
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-! ## Section 2. The mean of one step as a function of the coarse field -/

/-- **(2) `continuous_weightCondFluctExpect`.** The mean of one block step of a continuous
    function at a continuous positive fine weight is continuous in the coarse field. -/
theorem continuous_weightCondFluctExpect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {P : (Link4D Nf → G) → ℝ} (hP : Continuous P) :
    Continuous (fun V : Link4D Nc → G ↦
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V) := by
  unfold weightCondFluctExpect
  exact (continuous_stepStapledWeight G (Nf := Nf) (Nc := Nc) hs a (hW.mul hP)).div
    (continuous_stepStapledWeight G (Nf := Nf) (Nc := Nc) hs a hW)
    (fun V ↦ (stepStapledWeight_pos G hs a hW hWpos V).ne')

/-- **(2) `weightCondFluctExpect_gaugeTransform`.** THE MEAN OF ONE BLOCK STEP OF A
    GAUGE-INVARIANT FUNCTION AT A GAUGE-INVARIANT FINE WEIGHT IS GAUGE-INVARIANT IN THE COARSE
    FIELD. -/
theorem weightCondFluctExpect_gaugeTransform (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ}
    (hW_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    {P : (Link4D Nf → G) → ℝ}
    (hP_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), P (gaugeTransform4D g U) = P U)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P (gaugeTransform4D g_c V) =
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V := by
  have hWP_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W (gaugeTransform4D g U) * P (gaugeTransform4D g U) = W U * P U := fun g U ↦ by
    rw [hW_inv, hP_inv]
  unfold weightCondFluctExpect
  rw [stepStapledWeight_gauge_inv G hNf hs hs_conj a (W := fun U ↦ W U * P U) hWP_inv g_c V,
    stepStapledWeight_gauge_inv G hNf hs hs_conj a hW_inv g_c V]

/-! ## Section 3. The change of the coarse field on either side -/

/-- The quotient of the kernels at two coarse fields is a measurable, bounded, nonnegative
    function of the fine field. -/
private lemma kerQuot_props_yh (G : Type*) [Group G] [TopologicalSpace G]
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

/-- The mean of one step at `V` of the quotient of the kernels at `V'` and at `V` is the quotient
    of the weights of the step at `V'` and at `V`. -/
private lemma weightCondFluctExpect_kerQuot (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (V V' : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V' /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  have halg : ∀ k0 kV wU : ℝ, k0 ≠ 0 → k0 * (wU * (kV / k0)) = kV * wU :=
    fun k0 kV wU hk0 ↦ by
      have e : k0 * (wU * (kV / k0)) = k0 * (kV / k0) * wU := by ring
      rw [e, mul_div_cancel₀ _ hk0]
  unfold weightCondFluctExpect
  congr 1
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact halg _ _ _ (stapledBlockKer_pos G hs a U V).ne'

/-- From `|x ρ - ρ y| ≤ c (ρ M)` and `0 < ρ`: `|x - y| ≤ c M`. -/
private lemma change_bound_left {x y ρ c M : ℝ} (hρ : 0 < ρ)
    (h : |x * ρ - ρ * y| ≤ c * (ρ * M)) : |x - y| ≤ c * M := by
  have e : x * ρ - ρ * y = ρ * (x - y) := by ring
  have e' : c * (ρ * M) = ρ * (c * M) := by ring
  rw [e, abs_mul, abs_of_pos hρ, e'] at h
  exact le_of_mul_le_mul_left h hρ

/-- From `|x ρ - y ρ| ≤ c (M ρ)` and `0 < ρ`: `|x - y| ≤ c M`. -/
private lemma change_bound_right {x y ρ c M : ℝ} (hρ : 0 < ρ)
    (h : |x * ρ - y * ρ| ≤ c * (M * ρ)) : |x - y| ≤ c * M := by
  have e : x * ρ - y * ρ = ρ * (x - y) := by ring
  have e' : c * (M * ρ) = ρ * (c * M) := by ring
  rw [e, abs_mul, abs_of_pos hρ, e'] at h
  exact le_of_mul_le_mul_left h hρ

/-- **(3) `abs_weightCondFluctExpect_sub_le_of_inside_change`.** THE CHANGE OF THE COARSE FIELD
    INSIDE: where the step has the relative mixing at `V` for a region `Λ_F` and a set `T` of
    fine links with the number `δ ≥ 0`, for a bounded measurable `K` constant along the links
    of `T` and a coarse field `V'` different from `V` only at links whose two sites lie in
    `Λ_F`: `|m_V' K - m_V K| ≤ (exp (2 δ) - 1) m_V |K|`. -/
theorem abs_weightCondFluctExpect_sub_le_of_inside_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {K : (Link4D Nf → G) → ℝ} (hK_m : Measurable K) {Y : ℝ} (hK_b : ∀ U, |K U| ≤ Y)
    (hK_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), K (patchLinks T u U) = K U)
    {V V' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F)
    (hr : RelativeW G hNf s a W Λ_F T δ V) :
    |weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W K V' -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W K V| ≤
      (Real.exp (2 * δ) - 1) *
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |K U|) V := by
  obtain ⟨Mq, hq_m, hq_b, hq0⟩ := kerQuot_props_yh G (Nf := Nf) (Nc := Nc) hs a V' V
  have hq_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_F hV
  have h := hr.abs_cov_step_le hs hW hWpos hδ hq_m hq_b hq_reads hK_m hK_b hK_off
  have hρ : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V' /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V :=
    div_pos (stepStapledWeight_pos G hs a hW hWpos V') (stepStapledWeight_pos G hs a hW hWpos V)
  have e1 := weightCondFluctExpect_change G hs a hW hWpos K V V'
  have e2 := weightCondFluctExpect_kerQuot G (Nf := Nf) (Nc := Nc) hs a W V V'
  have eabs : (fun U : Link4D Nf → G ↦ |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V|) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    funext fun U ↦ abs_of_nonneg (hq0 U)
  rw [eabs, e1, e2] at h
  exact change_bound_left hρ h

/-- **(3) `abs_weightCondFluctExpect_sub_le_of_far_change`.** THE CHANGE OF THE COARSE FIELD
    FAR AWAY: where the step has the relative mixing at `V` for a region `Λ_F` and the non-tree
    links of a region `Λ_T` with the number `δ ≥ 0`, for a bounded measurable `P` that reads the
    tree gauge on `Λ_F` and a coarse field `V'` different from `V` only at links whose two
    sites lie in a set `Λ_o` disjoint from `Λ_T`: `|m_V' P - m_V P| ≤ (exp (2 δ) - 1) m_V |P|`. -/
theorem abs_weightCondFluctExpect_sub_le_of_far_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F Λ_T Λ_o : Finset (Site4D Nc)} (hdisj : Disjoint Λ_o Λ_T)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {P : (Link4D Nf → G) → ℝ} (hP_m : Measurable P) {X : ℝ} (hP_b : ∀ U, |P U| ≤ X)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    {V V' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    (hr : RelativeW G hNf s a W Λ_F (regNonTreeLinkSet hNf Λ_T) δ V) :
    |weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V| ≤
      (Real.exp (2 * δ) - 1) *
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |P U|) V := by
  obtain ⟨Mq, hq_m, hq_b, hq0⟩ := kerQuot_props_yh G (Nf := Nf) (Nc := Nc) hs a V' V
  have hq_reads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_o hV
  have h := hr.abs_cov_step_le hs hW hWpos hδ hP_m hP_b hP_reads hq_m hq_b
    (fun U u ↦ readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hq_reads U u)
  have hρ : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V' /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V :=
    div_pos (stepStapledWeight_pos G hs a hW hWpos V') (stepStapledWeight_pos G hs a hW hWpos V)
  have e1 := weightCondFluctExpect_change G hs a hW hWpos P V V'
  have e2 := weightCondFluctExpect_kerQuot G (Nf := Nf) (Nc := Nc) hs a W V V'
  have ecomm : (fun U : Link4D Nf → G ↦ P U *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * P U :=
    funext fun U ↦ mul_comm _ _
  have eabs : (fun U : Link4D Nf → G ↦ |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V|) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    funext fun U ↦ abs_of_nonneg (hq0 U)
  rw [ecomm, eabs, e1, e2] at h
  exact change_bound_right hρ h

/-! ## Section 4. The Haar mean over the changed links -/

/-- **(4) `abs_insideMean_weightCondFluctExpect_sub_le`.** Under the hypotheses of the change
    inside, for a continuous `K` and a set `S` of coarse links whose two sites lie in `Λ_F`:
    the Haar mean over the links of `S` of the mean of one step of `K` is within
    `(exp (2 δ) - 1) m_V |K|` of the mean of one step at `V`. -/
theorem abs_insideMean_weightCondFluctExpect_sub_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {K : (Link4D Nf → G) → ℝ} (hK : Continuous K) {Y : ℝ} (hK_b : ∀ U, |K U| ≤ Y)
    (hK_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), K (patchLinks T u U) = K U)
    (S : Link4D Nc → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D Nc, S ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F)
    (V : Link4D Nc → G) (hr : RelativeW G hNf s a W Λ_F T δ V) :
    |regionCondExpect G s 0 S
          (fun V' ↦ weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W K V') V -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W K V| ≤
      (Real.exp (2 * δ) - 1) *
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |K U|) V := by
  refine abs_regionCondExpect_zero_sub_le G s S
    (continuous_weightCondFluctExpect G hs a hW hWpos hK) V fun V' hV' ↦ ?_
  have hch : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F :=
    fun ℓ hne ↦ by
      by_contra hfar
      exact hne (hV' ℓ fun hSℓ ↦ hfar (hS ℓ hSℓ))
  exact abs_weightCondFluctExpect_sub_le_of_inside_change hNf hs a hW hWpos hδ hK.measurable
    hK_b hK_off hch hr

/-- **(4) `abs_farMean_weightCondFluctExpect_sub_le`.** Under the hypotheses of the change far
    away, for a continuous `P` and a set `S` of coarse links whose two sites lie in `Λ_o`: the
    Haar mean over the links of `S` of the mean of one step of `P` is within
    `(exp (2 δ) - 1) m_V |P|` of the mean of one step at `V`. -/
theorem abs_farMean_weightCondFluctExpect_sub_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F Λ_T Λ_o : Finset (Site4D Nc)} (hdisj : Disjoint Λ_o Λ_T)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {P : (Link4D Nf → G) → ℝ} (hP : Continuous P) {X : ℝ} (hP_b : ∀ U, |P U| ≤ X)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (S : Link4D Nc → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D Nc, S ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    (V : Link4D Nc → G)
    (hr : RelativeW G hNf s a W Λ_F (regNonTreeLinkSet hNf Λ_T) δ V) :
    |regionCondExpect G s 0 S
          (fun V' ↦ weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V') V -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V| ≤
      (Real.exp (2 * δ) - 1) *
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |P U|) V := by
  refine abs_regionCondExpect_zero_sub_le G s S
    (continuous_weightCondFluctExpect G hs a hW hWpos hP) V fun V' hV' ↦ ?_
  have hch : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o :=
    fun ℓ hne ↦ by
      by_contra hfar
      exact hne (hV' ℓ fun hSℓ ↦ hfar (hS ℓ hSℓ))
  exact abs_weightCondFluctExpect_sub_le_of_far_change hNf hs a hW hWpos hdisj hδ hP.measurable
    hP_b hP_reads hch hr

/-! ## Section 5. What the mean over the links of a set reads -/

/-- **(5) `regionCondExpect_patchLinks_of_subset`.** The conditional mean over the links of a
    set `S` is constant along the links of every set inside `S`. -/
theorem regionCondExpect_patchLinks_of_subset (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (S T : Link4D N → Prop) [DecidablePred S] [DecidablePred T] (hTS : ∀ e, T e → S e)
    (f : (Link4D N → G) → ℝ) (U : Link4D N → G) (u : Subtype T → G) :
    regionCondExpect G s β S f (patchLinks T u U) = regionCondExpect G s β S f U :=
  regionCondExpect_congr_exterior G s β S f fun e he ↦
    patchLinks_of_neg T u U fun hT ↦ he (hTS e hT)

/-- **(5) `regionCondExpect_gauge_inv`.** The conditional mean over the links of a set of a
    continuous gauge-invariant function is gauge-invariant. -/
theorem regionCondExpect_gauge_inv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (S : Link4D N → Prop) [DecidablePred S] {f : (Link4D N → G) → ℝ} (hf : Continuous f)
    (hinv : ∀ (γ : Site4D N → G) (U : Link4D N → G), f (gaugeTransform4D γ U) = f U)
    (γ : Site4D N → G) (W : Link4D N → G) :
    regionCondExpect G s β S f (gaugeTransform4D γ W) = regionCondExpect G s β S f W := by
  have e : (fun U ↦ f (gaugeTransform4D γ U)) = f := funext fun U ↦ hinv γ U
  rw [regionCondExpect_gaugeTransform4D G hs hs_conj β S hf γ W, e]

/-- **(5) `regionCondExpect_readsTreeGaugeOn`.** For a lattice that is the double of another,
    the conditional mean over the links of a set `S` of a continuous gauge-invariant function
    reads the tree gauge on every set of blocks that holds the blocks of the links off `S`. -/
theorem regionCondExpect_readsTreeGaugeOn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] {f : (Link4D Nf → G) → ℝ} (hf : Continuous f)
    (hinv : ∀ (γ : Site4D Nf → G) (U : Link4D Nf → G), f (gaugeTransform4D γ U) = f U)
    (Λ : Finset (Site4D Nc))
    (hB : ∀ e : Link4D Nf, ¬ S e → fineBlock4D hNf e.1 ∈ Λ) :
    ReadsTreeGaugeOn hNf Λ (regionCondExpect G s β S f) :=
  readsTreeGaugeOn_of_gaugeInv_of_local hNf Λ
    (fun γ U ↦ regionCondExpect_gauge_inv G hs hs_conj β S hf hinv γ U)
    (B := fun e ↦ ¬ S e)
    (fun _ _ h ↦ regionCondExpect_congr_exterior G s β S f h) hB

end

end Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D
