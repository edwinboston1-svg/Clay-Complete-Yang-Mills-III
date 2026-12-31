/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D

/-!
# The mean of one step under a change of the coarse field beyond a clean annulus at any fine weight

Namespace
`Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D`.

## What it proves

`m_V P = weightCondFluctExpect G s a W P V` is the mean of one block step of a function `P` of the
fine field at the coarse field `V`, for a continuous positive weight `W` of the fine field, and
`E_T` is the mean over the links of a set `T` at that weight (`stepSetCondExpectW`, root 2591).
THE HYPOTHESIS OF EVERY STATEMENT is the two-sided ratio of a function `P_loc` over
the set `T` at the coarse field `V`, at every configuration:
`exp (-δ) μ₀ ≤ E_T P_loc ≤ exp δ μ₀` (root 2616 holds it across a clean annulus, with
`δ = 4 blockRatioOsc + 4 ε + η`, for every `P_loc` that reads a region of the hole).

1. `stepSetCondExpectW_product_two_sided`: THE PRODUCT WITH A FUNCTION OFF THE SET. For every
   bounded measurable `H ≥ 0` constant along the links of `T` and every set `T'` that holds `T`:
   `exp (-2 δ) E_T' P_loc E_T' H ≤ E_T' (P_loc H) ≤ exp (2 δ) E_T' P_loc E_T' H`.
2. `weightCondFluctExpect_mul_two_sided`: THE MEAN OF ONE STEP OF A PRODUCT OF TWO FUNCTIONS, EACH
   WITHIN A FACTOR OF A LOCAL ONE. For `P_loc ≥ 0`, `P` between `exp (-ε_P) P_loc` and
   `exp ε_P P_loc`, and `Q`
   between `exp (-ε_Q) Q_loc` and `exp ε_Q Q_loc` with `Q_loc ≥ 0` constant along the links of
   `T`: `m_V (P Q)` lies between `exp (-(2 δ + 2 ε_P + 2 ε_Q)) m_V P m_V Q` and
   `exp (2 δ + 2 ε_P + 2 ε_Q) m_V P m_V Q`.
3. `weightCondFluctExpect_kerQuot_mul`: THE CHANGE OF THE COARSE FIELD AS A FACTOR. The mean at
   `V` of `ker (·, V') / ker (·, V)` times `P` is the integral of `W P` under the kernel at `V'`
   over the weight of the step at `V`; `weightCondFluctExpect_change` : it is `m_V' P` times the
   quotient of the two weights of the step.
4. `weightCondFluctExpect_two_sided_of_set_two_sided`: THE MEAN OF ONE STEP UNDER A CHANGE OF
   THE COARSE FIELD. If the quotient `ker (·, V') / ker (·, V)` is constant along the links of
   `T`, then for `P` between `exp (-ε) P_loc` and `exp ε P_loc`:
   `exp (-(2 δ + 2 ε)) m_V P ≤ m_V' P ≤ exp (2 δ + 2 ε) m_V P`. The hypotheses are asked at `V`
   alone.
5. `weightCondFluctExpect_two_sided_far_change`: statement 4 for `T` the non-tree links of a
   region `Λ_T` and `V'` different from `V` only at coarse links whose two blocks lie in a region
   disjoint from `Λ_T`.
6. `weightCondFluctExpect_mul_two_sided_of_reads`: statement 2 for `T` the non-tree links of a
   region `Λ_T` and `Q_loc` a function that reads the tree gauge on a region disjoint from `Λ_T`.

## The row in the library

For Wilson's weight root 1704 holds the product of an inside function and a function off the
set relative to both means (`Relative.product_bound`, `Relative.tilt`) and the change of a mean
under a change of the coarse field inside a ball (`Relative.replace`); root 1837 holds the
product for an inside and an outside function (`local_relative`) and the change under a change
of the coarse field beyond a ball (`local_predictor`, `after_both`). Statements 1, 2 and 4 hold
them at every continuous positive fine weight from the two-sided ratio of root 2616, and for
functions within a factor of local ones: the block of a function at a level below the top
(`towerBlock` of root 2589) is such a function once its own dependence on the far field of its
level is within a factor.

## The constants at the values the hypotheses force

With `δ = 4 blockRatioOsc + 4 ε₀ + η` of root 2616: the mean of one step of a function within
`exp (± ε)` of a function of the hole changes by at most the factor
`exp (8 blockRatioOsc + 8 ε₀ + 2 η + 2 ε)` under any change of the coarse field off `Λ_T`. Along
the levels the exponent of the block of a function obeys `ε (k) = 2 δ (k) + 2 ε (k + 1)`, and
`ε = 0` at the top, where the block is the function.

## The controls

`V' = V`: the quotient of the kernel is one and statement 4 reads `exp (-(2 δ + 2 ε)) m ≤ m ≤
exp (2 δ + 2 ε) m`, true for `m ≥ 0`, `δ ≥ 0`, `ε ≥ 0`. `Q = Q_loc = 1`: statement 2 reads
`exp (-(2 δ + 2 ε_P)) m_V P ≤ m_V P ≤ exp (2 δ + 2 ε_P) m_V P`. `P_loc` constant: `δ = 0` is
admitted and statement 1 reads `E (c H) = c E H`.

## The field it works towards

The covariances `levelCov` of the levels below the top (root 2589) for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371): the block of a nonnegative function of a ball and the
block of a nonnegative function of the outside of a larger ball are, at each level, within a
factor of functions of the two regions (statement 4, level by level), and the mean of one step
of their product is then within a factor of the product of their means (statement 2).

## Domain of the theorems

Every compact group, every doubled lattice, every continuous positive fine weight, every
sharpness, every set of fine links; statements 5 and 6 for the non-tree links of a region.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D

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

open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_nonneg stepSetCondExpectW_mono stepSetCondExpectW_const_mul
  stepSetCondExpectW_true_eq)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_weighted_enclosure stepSetCondExpectW_larger_enclosure
  kerQuot_readsTreeGaugeOn readsTreeGaugeOn_patchLinks_regNonTree)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight stepStapledWeight_pos)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect)

/-! ## Section 1. The product with a function off the set -/

/-- The arithmetic of the product. -/
private lemma product_arith {EF EH EFH μ₀ δ : ℝ} (hEH : 0 ≤ EH)
    (h1 : Real.exp (-δ) * μ₀ * EH ≤ EFH) (h2 : EFH ≤ Real.exp δ * μ₀ * EH)
    (h3 : Real.exp (-δ) * μ₀ ≤ EF) (h4 : EF ≤ Real.exp δ * μ₀) :
    Real.exp (-(2 * δ)) * (EF * EH) ≤ EFH ∧ EFH ≤ Real.exp (2 * δ) * (EF * EH) := by
  have ed : 0 < Real.exp δ := Real.exp_pos δ
  have em : 0 < Real.exp (-δ) := Real.exp_pos _
  have e1 : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (-(2 * δ)) = Real.exp (-δ) * Real.exp (-δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hμ_le : μ₀ ≤ Real.exp δ * EF := by
    have h := mul_le_mul_of_nonneg_left h3 ed.le
    have e : Real.exp δ * (Real.exp (-δ) * μ₀) = μ₀ := by
      rw [← mul_assoc, e1, one_mul]
    linarith
  have hμ_ge : Real.exp (-δ) * EF ≤ μ₀ := by
    have h := mul_le_mul_of_nonneg_left h4 em.le
    have e : Real.exp (-δ) * (Real.exp δ * μ₀) = μ₀ := by
      rw [← mul_assoc, mul_comm (Real.exp (-δ)) (Real.exp δ), e1, one_mul]
    linarith
  constructor
  · rw [e3]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_ge hEH) em.le
    have ea : Real.exp (-δ) * Real.exp (-δ) * (EF * EH) =
        Real.exp (-δ) * (Real.exp (-δ) * EF * EH) := by ring
    have eb : Real.exp (-δ) * μ₀ * EH = Real.exp (-δ) * (μ₀ * EH) := mul_assoc _ _ _
    linarith
  · rw [e2]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_le hEH) ed.le
    have ea : Real.exp δ * Real.exp δ * (EF * EH) =
        Real.exp δ * (Real.exp δ * EF * EH) := by ring
    have eb : Real.exp δ * μ₀ * EH = Real.exp δ * (μ₀ * EH) := mul_assoc _ _ _
    linarith

/-- **(1) `stepSetCondExpectW_product_two_sided`.** THE PRODUCT WITH A FUNCTION OFF THE SET: from
    `exp (-δ) μ₀ ≤ E_S F ≤ exp δ μ₀` at every configuration, for `S ⊆ T` and a bounded
    measurable `H ≥ 0` constant along the links of `S`:
    `exp (-2 δ) E_T F E_T H ≤ E_T (F H) ≤ exp (2 δ) E_T F E_T H`. -/
theorem stepSetCondExpectW_product_two_sided (G : Type*) [Group G] [TopologicalSpace G]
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
    (Vc : Link4D Nc → G) {μ₀ δ : ℝ}
    (he : ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S F Vc U ≤ Real.exp δ * μ₀)
    (U : Link4D Nf → G) :
    Real.exp (-(2 * δ)) * (stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T H Vc U) ≤
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * H U') Vc U ∧
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T (fun U' ↦ F U' * H U') Vc U ≤
        Real.exp (2 * δ) * (stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F Vc U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T H Vc U) := by
  obtain ⟨h1, h2⟩ := stepSetCondExpectW_weighted_enclosure G hs a hW hWpos S T hst hF_m hF_b
    hH_m hH_b hH0 hH_off Vc he U
  obtain ⟨h3, h4⟩ := stepSetCondExpectW_larger_enclosure G hs a hW hWpos S T hst hF_m hF_b Vc
    he U
  have hEH0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos T hH_m hH_b hH0
    Vc U
  exact product_arith hEH0 h1 h2 h3 h4

/-! ## Section 2. The mean of one step of a product of two functions near local ones -/

/-- The arithmetic of the product of two functions within a factor of local ones. -/
private lemma mul_two_sided_arith {Pm Qm L M LM PQ δ εP εQ : ℝ}
    (hprod_lo : Real.exp (-(2 * δ)) * (L * M) ≤ LM)
    (hprod_hi : LM ≤ Real.exp (2 * δ) * (L * M))
    (h1 : PQ ≤ Real.exp (εP + εQ) * LM) (h2 : Real.exp (-(εP + εQ)) * LM ≤ PQ)
    (h3 : L ≤ Real.exp εP * Pm) (h4 : Real.exp (-εP) * Pm ≤ L)
    (h5 : M ≤ Real.exp εQ * Qm) (h6 : Real.exp (-εQ) * Qm ≤ M)
    (hP0 : 0 ≤ Pm) (hQ0 : 0 ≤ Qm) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) :
    Real.exp (-(2 * δ + 2 * εP + 2 * εQ)) * (Pm * Qm) ≤ PQ ∧
      PQ ≤ Real.exp (2 * δ + 2 * εP + 2 * εQ) * (Pm * Qm) := by
  have e1 : Real.exp (2 * δ + 2 * εP + 2 * εQ) =
      Real.exp (εP + εQ) * (Real.exp (2 * δ) * (Real.exp εP * Real.exp εQ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(2 * δ + 2 * εP + 2 * εQ)) =
      Real.exp (-(εP + εQ)) * (Real.exp (-(2 * δ)) * (Real.exp (-εP) * Real.exp (-εQ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hA : 0 < Real.exp (εP + εQ) := Real.exp_pos _
  have hAm : 0 < Real.exp (-(εP + εQ)) := Real.exp_pos _
  have hD : 0 < Real.exp (2 * δ) := Real.exp_pos _
  have hDm : 0 < Real.exp (-(2 * δ)) := Real.exp_pos _
  have hEP : 0 < Real.exp εP := Real.exp_pos _
  have hEQm : 0 < Real.exp (-εQ) := Real.exp_pos _
  constructor
  · -- the lower bound
    have a1 : Real.exp (-εP) * Pm * (Real.exp (-εQ) * Qm) ≤ L * M :=
      mul_le_mul h4 h6 (mul_nonneg hEQm.le hQ0) hL0
    have a2 := mul_le_mul_of_nonneg_left a1 hDm.le
    have a3 := mul_le_mul_of_nonneg_left (a2.trans hprod_lo) hAm.le
    rw [e2]
    have e : Real.exp (-(εP + εQ)) * (Real.exp (-(2 * δ)) * (Real.exp (-εP) * Real.exp (-εQ))) *
          (Pm * Qm) =
        Real.exp (-(εP + εQ)) * (Real.exp (-(2 * δ)) *
          (Real.exp (-εP) * Pm * (Real.exp (-εQ) * Qm))) := by ring
    rw [e]
    exact a3.trans h2
  · -- the upper bound
    have a1 : L * M ≤ Real.exp εP * Pm * (Real.exp εQ * Qm) :=
      mul_le_mul h3 h5 hM0 (mul_nonneg hEP.le hP0)
    have a2 := mul_le_mul_of_nonneg_left a1 hD.le
    have a3 := mul_le_mul_of_nonneg_left (hprod_hi.trans a2) hA.le
    rw [e1]
    have e : Real.exp (εP + εQ) * (Real.exp (2 * δ) * (Real.exp εP * Real.exp εQ)) *
          (Pm * Qm) =
        Real.exp (εP + εQ) * (Real.exp (2 * δ) *
          (Real.exp εP * Pm * (Real.exp εQ * Qm))) := by ring
    rw [e]
    exact h1.trans a3

/-- **(2) `weightCondFluctExpect_mul_two_sided`.** THE MEAN OF ONE STEP OF A PRODUCT OF TWO
    FUNCTIONS, EACH WITHIN A FACTOR OF A LOCAL ONE: from the two-sided ratio `exp (± δ) μ₀` of
    `P_loc ≥ 0` over a set `T` at every configuration, for `P` within `exp (± ε_P)` of `P_loc`
    and `Q` within `exp (± ε_Q)` of a `Q_loc ≥ 0` constant along the links of `T`: the mean of
    one step of `P Q` is within `exp (± (2 δ + 2 ε_P + 2 ε_Q))` of the product of the means. -/
theorem weightCondFluctExpect_mul_two_sided (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (T : Link4D Nf → Prop) [DecidablePred T]
    {P Ploc Q Qloc : (Link4D Nf → G) → ℝ}
    (hP_m : Measurable P) {XP : ℝ} (hP_b : ∀ U, |P U| ≤ XP)
    (hL_m : Measurable Ploc) {XL : ℝ} (hL_b : ∀ U, |Ploc U| ≤ XL) (hL0 : ∀ U, 0 ≤ Ploc U)
    (hQ_m : Measurable Q) {YQ : ℝ} (hQ_b : ∀ U, |Q U| ≤ YQ)
    (hM_m : Measurable Qloc) {YM : ℝ} (hM_b : ∀ U, |Qloc U| ≤ YM) (hM0 : ∀ U, 0 ≤ Qloc U)
    (hM_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), Qloc (patchLinks T u U) = Qloc U)
    {εP εQ : ℝ}
    (hPlo : ∀ U, Real.exp (-εP) * Ploc U ≤ P U) (hPhi : ∀ U, P U ≤ Real.exp εP * Ploc U)
    (hQlo : ∀ U, Real.exp (-εQ) * Qloc U ≤ Q U) (hQhi : ∀ U, Q U ≤ Real.exp εQ * Qloc U)
    (V : Link4D Nc → G) {μ₀ δ : ℝ}
    (he : ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T Ploc V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T Ploc V U ≤ Real.exp δ * μ₀) :
    Real.exp (-(2 * δ + 2 * εP + 2 * εQ)) *
          (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V) ≤
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V ∧
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V ≤
        Real.exp (2 * δ + 2 * εP + 2 * εQ) *
          (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V) := by
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have hEP : 0 < Real.exp εP := Real.exp_pos _
  have hEPm : 0 < Real.exp (-εP) := Real.exp_pos _
  have hEQ : 0 < Real.exp εQ := Real.exp_pos _
  have hEQm : 0 < Real.exp (-εQ) := Real.exp_pos _
  have hP0 : ∀ U : Link4D Nf → G, 0 ≤ P U := fun U ↦
    (mul_nonneg hEPm.le (hL0 U)).trans (hPlo U)
  have hQ0 : ∀ U : Link4D Nf → G, 0 ≤ Q U := fun U ↦
    (mul_nonneg hEQm.le (hM0 U)).trans (hQlo U)
  have hXP0 : 0 ≤ XP := (abs_nonneg _).trans (hP_b U₀)
  have hXL0 : 0 ≤ XL := (abs_nonneg _).trans (hL_b U₀)
  -- the product of the two local functions, over all the links
  have hprod := stepSetCondExpectW_product_two_sided G hs a hW hWpos T
    (fun _ : Link4D Nf ↦ True) (fun _ _ ↦ trivial) hL_m hL_b hM_m hM_b hM0 hM_off V he U₀
  -- measurability and bounds of the functions under the mean
  have hPQ_m : Measurable (fun U : Link4D Nf → G ↦ P U * Q U) := hP_m.mul hQ_m
  have hLM_m : Measurable (fun U : Link4D Nf → G ↦ Ploc U * Qloc U) := hL_m.mul hM_m
  have hPQ_b : ∀ U : Link4D Nf → G, |P U * Q U| ≤ XP * YQ := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hP_b U) (hQ_b U) (abs_nonneg _) hXP0
  have hLM_b : ∀ U : Link4D Nf → G, |Ploc U * Qloc U| ≤ XL * YM := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hL_b U) (hM_b U) (abs_nonneg _) hXL0
  have hcb : ∀ (c B : ℝ) (f : (Link4D Nf → G) → ℝ), (∀ U, |f U| ≤ B) →
      ∀ U : Link4D Nf → G, |c * f U| ≤ |c| * B := fun c B f hf U ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf U) (abs_nonneg _)
  -- the six comparisons of the means over all the links
  have h1 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hPQ_m
    (hLM_m.const_mul (Real.exp (εP + εQ))) hPQ_b (hcb _ _ _ hLM_b)
    (fun U ↦ by
      have h := mul_le_mul (hPhi U) (hQhi U) (hQ0 U) (mul_nonneg hEP.le (hL0 U))
      have e : Real.exp εP * Ploc U * (Real.exp εQ * Qloc U) =
          Real.exp (εP + εQ) * (Ploc U * Qloc U) := by
        rw [Real.exp_add]
        ring
      rw [e] at h
      exact h) V U₀
  have h2 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
    (hLM_m.const_mul (Real.exp (-(εP + εQ)))) hPQ_m (hcb _ _ _ hLM_b) hPQ_b
    (fun U ↦ by
      have h := mul_le_mul (hPlo U) (hQlo U) (mul_nonneg hEQm.le (hM0 U)) (hP0 U)
      have e : Real.exp (-εP) * Ploc U * (Real.exp (-εQ) * Qloc U) =
          Real.exp (-(εP + εQ)) * (Ploc U * Qloc U) := by
        rw [neg_add, Real.exp_add]
        ring
      rw [e] at h
      exact h) V U₀
  have h3 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hL_m
    (hP_m.const_mul (Real.exp εP)) hL_b (hcb _ _ _ hP_b)
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hPlo U) hEP.le
      have e : Real.exp εP * (Real.exp (-εP) * Ploc U) = Ploc U := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  have h4 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
    (hP_m.const_mul (Real.exp (-εP))) hL_m (hcb _ _ _ hP_b) hL_b
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hPhi U) hEPm.le
      have e : Real.exp (-εP) * (Real.exp εP * Ploc U) = Ploc U := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  have h5 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hM_m
    (hQ_m.const_mul (Real.exp εQ)) hM_b (hcb _ _ _ hQ_b)
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hQlo U) hEQ.le
      have e : Real.exp εQ * (Real.exp (-εQ) * Qloc U) = Qloc U := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  have h6 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
    (hQ_m.const_mul (Real.exp (-εQ))) hM_m (hcb _ _ _ hQ_b) hM_b
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hQhi U) hEQm.le
      have e : Real.exp (-εQ) * (Real.exp εQ * Qloc U) = Qloc U := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  rw [stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) _ _ V U₀] at h1 h2 h3
  rw [stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) _ _ V U₀] at h4 h5 h6
  have hmP0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos
    (fun _ : Link4D Nf ↦ True) hP_m hP_b hP0 V U₀
  have hmQ0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos
    (fun _ : Link4D Nf ↦ True) hQ_m hQ_b hQ0 V U₀
  have hmL0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos
    (fun _ : Link4D Nf ↦ True) hL_m hL_b hL0 V U₀
  have hmM0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos
    (fun _ : Link4D Nf ↦ True) hM_m hM_b hM0 V U₀
  have hfin := mul_two_sided_arith hprod.1 hprod.2 h1 h2 h3 h4 h5 h6 hmP0 hmQ0 hmL0 hmM0
  rw [stepSetCondExpectW_true_eq G hs a W P V U₀, stepSetCondExpectW_true_eq G hs a W Q V U₀,
    stepSetCondExpectW_true_eq G hs a W (fun U ↦ P U * Q U) V U₀] at hfin
  exact hfin

/-! ## Section 3. The change of the coarse field as a factor -/

/-- The quotient of the kernels at two coarse fields is a measurable, bounded, positive function
    of the fine field. -/
private lemma kerQuot_props_ye (G : Type*) [Group G] [TopologicalSpace G]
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

/-- **(3) `weightCondFluctExpect_kerQuot_mul`.** THE CHANGE OF THE COARSE FIELD AS A FACTOR: the
    mean of one step at `V` of `ker (·, V') / ker (·, V)` times `P` is the integral of `W P`
    under the kernel at `V'` over the weight of the step at `V`. -/
theorem weightCondFluctExpect_kerQuot_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W P : (Link4D Nf → G) → ℝ)
    (V V' : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * P U) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (fun U ↦ W U * P U) V' /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  have halg : ∀ k0 kV wU pU : ℝ, k0 ≠ 0 → k0 * (wU * (kV / k0 * pU)) = kV * (wU * pU) :=
    fun k0 kV wU pU hk0 ↦ by
      have e : k0 * (wU * (kV / k0 * pU)) = k0 * (kV / k0) * (wU * pU) := by ring
      rw [e, mul_div_cancel₀ _ hk0]
  unfold weightCondFluctExpect
  congr 1
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact halg _ _ _ _ (stapledBlockKer_pos G hs a U V).ne'

/-- **(3) `weightCondFluctExpect_change`.** The mean of one step at `V` of
    `ker (·, V') / ker (·, V)` times `P` is the mean of one step of `P` at `V'` times the
    quotient of the weights of the step at `V'` and at `V`. -/
theorem weightCondFluctExpect_change (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (P : (Link4D Nf → G) → ℝ) (V V' : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * P U) V =
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' *
        (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V' /
          stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V) := by
  have hZ' := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V'
  rw [weightCondFluctExpect_kerQuot_mul G hs a W P V V']
  unfold weightCondFluctExpect
  rw [div_mul_div_comm, mul_comm (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V')
    (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V), mul_div_mul_right _ _ hZ'.ne']

/-! ## Section 4. The mean of one step under a change of the coarse field -/

/-- The arithmetic of the change of the coarse field. -/
private lemma change_arith {mP mL mq mLq mPq mP' δ ε : ℝ} (hq : 0 < mq)
    (hprod_lo : Real.exp (-(2 * δ)) * (mL * mq) ≤ mLq)
    (hprod_hi : mLq ≤ Real.exp (2 * δ) * (mL * mq))
    (h1 : mPq ≤ Real.exp ε * mLq) (h2 : Real.exp (-ε) * mLq ≤ mPq)
    (h3 : mL ≤ Real.exp ε * mP) (h4 : Real.exp (-ε) * mP ≤ mL)
    (hch : mPq = mP' * mq) :
    Real.exp (-(2 * δ + 2 * ε)) * mP ≤ mP' ∧ mP' ≤ Real.exp (2 * δ + 2 * ε) * mP := by
  have e1 : Real.exp (2 * δ + 2 * ε) = Real.exp ε * (Real.exp (2 * δ) * Real.exp ε) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(2 * δ + 2 * ε)) =
      Real.exp (-ε) * (Real.exp (-(2 * δ)) * Real.exp (-ε)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp ε := Real.exp_pos _
  have hEm : 0 < Real.exp (-ε) := Real.exp_pos _
  have hD : 0 < Real.exp (2 * δ) := Real.exp_pos _
  have hDm : 0 < Real.exp (-(2 * δ)) := Real.exp_pos _
  constructor
  · have a1 : Real.exp (-(2 * δ)) * (Real.exp (-ε) * mP * mq) ≤
        Real.exp (-(2 * δ)) * (mL * mq) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hq.le) hDm.le
    have a2 := mul_le_mul_of_nonneg_left (a1.trans hprod_lo) hEm.le
    have a3 : Real.exp (-(2 * δ + 2 * ε)) * mP * mq ≤ mP' * mq := by
      rw [e2, ← hch]
      have e : Real.exp (-ε) * (Real.exp (-(2 * δ)) * Real.exp (-ε)) * mP * mq =
          Real.exp (-ε) * (Real.exp (-(2 * δ)) * (Real.exp (-ε) * mP * mq)) := by ring
      rw [e]
      exact a2.trans h2
    exact le_of_mul_le_mul_right a3 hq
  · have a1 : Real.exp (2 * δ) * (mL * mq) ≤ Real.exp (2 * δ) * (Real.exp ε * mP * mq) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hq.le) hD.le
    have a2 := mul_le_mul_of_nonneg_left (hprod_hi.trans a1) hE.le
    have a3 : mP' * mq ≤ Real.exp (2 * δ + 2 * ε) * mP * mq := by
      rw [e1, ← hch]
      have e : Real.exp ε * (Real.exp (2 * δ) * Real.exp ε) * mP * mq =
          Real.exp ε * (Real.exp (2 * δ) * (Real.exp ε * mP * mq)) := by ring
      rw [e]
      exact h1.trans a2
    exact le_of_mul_le_mul_right a3 hq

/-- **(4) `weightCondFluctExpect_two_sided_of_set_two_sided`.** THE MEAN OF ONE STEP UNDER A
    CHANGE OF THE COARSE FIELD: from the two-sided ratio `exp (± δ) μ₀` of `P_loc` over a
    set `T` at the coarse field `V`, at every configuration, and the quotient
    `ker (·, V') / ker (·, V)` constant along the links of `T`: for `P` within `exp (± ε)` of
    `P_loc`, the mean of one step of `P` at `V'` is within `exp (± (2 δ + 2 ε))` of its mean at
    `V`. -/
theorem weightCondFluctExpect_two_sided_of_set_two_sided (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (T : Link4D Nf → Prop) [DecidablePred T]
    {P Ploc : (Link4D Nf → G) → ℝ}
    (hP_m : Measurable P) {XP : ℝ} (hP_b : ∀ U, |P U| ≤ XP)
    (hL_m : Measurable Ploc) {XL : ℝ} (hL_b : ∀ U, |Ploc U| ≤ XL)
    {ε : ℝ}
    (hPlo : ∀ U, Real.exp (-ε) * Ploc U ≤ P U) (hPhi : ∀ U, P U ≤ Real.exp ε * Ploc U)
    (V V' : Link4D Nc → G)
    (hoff : ∀ (U : Link4D Nf → G) (u : Subtype T → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks T u U) V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks T u U) V =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
    {μ₀ δ : ℝ}
    (he : ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T Ploc V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T Ploc V U ≤ Real.exp δ * μ₀) :
    Real.exp (-(2 * δ + 2 * ε)) * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V ≤
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' ∧
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' ≤
        Real.exp (2 * δ + 2 * ε) * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V := by
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  obtain ⟨Mq, hq_m, hq_b, hq0⟩ := kerQuot_props_ye G (Nf := Nf) hs a V' V
  have hE : 0 < Real.exp ε := Real.exp_pos _
  have hEm : 0 < Real.exp (-ε) := Real.exp_pos _
  have hXP0 : 0 ≤ XP := (abs_nonneg _).trans (hP_b U₀)
  have hXL0 : 0 ≤ XL := (abs_nonneg _).trans (hL_b U₀)
  -- the product of the local function and the quotient of the kernel, over all the links
  have hprod := stepSetCondExpectW_product_two_sided G hs a hW hWpos T
    (fun _ : Link4D Nf ↦ True) (fun _ _ ↦ trivial) hL_m hL_b hq_m hq_b hq0 hoff V he U₀
  have hPq_m : Measurable (fun U : Link4D Nf → G ↦ P U *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) := hP_m.mul hq_m
  have hLq_m : Measurable (fun U : Link4D Nf → G ↦ Ploc U *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) := hL_m.mul hq_m
  have hPq_b : ∀ U : Link4D Nf → G, |P U *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)| ≤ XP * Mq := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hP_b U) (hq_b U) (abs_nonneg _) hXP0
  have hLq_b : ∀ U : Link4D Nf → G, |Ploc U *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)| ≤ XL * Mq := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hL_b U) (hq_b U) (abs_nonneg _) hXL0
  have hcb : ∀ (c B : ℝ) (f : (Link4D Nf → G) → ℝ), (∀ U, |f U| ≤ B) →
      ∀ U : Link4D Nf → G, |c * f U| ≤ |c| * B := fun c B f hf U ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf U) (abs_nonneg _)
  have h1 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hPq_m
    (hLq_m.const_mul (Real.exp ε)) hPq_b (hcb _ _ _ hLq_b)
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_right (hPhi U) (hq0 U)
      rw [mul_assoc] at h
      exact h) V U₀
  have h2 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
    (hLq_m.const_mul (Real.exp (-ε))) hPq_m (hcb _ _ _ hLq_b) hPq_b
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_right (hPlo U) (hq0 U)
      rw [mul_assoc] at h
      exact h) V U₀
  have h3 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hL_m
    (hP_m.const_mul (Real.exp ε)) hL_b (hcb _ _ _ hP_b)
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hPlo U) hE.le
      have e : Real.exp ε * (Real.exp (-ε) * Ploc U) = Ploc U := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  have h4 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
    (hP_m.const_mul (Real.exp (-ε))) hL_m (hcb _ _ _ hP_b) hL_b
    (fun U ↦ by
      have h := mul_le_mul_of_nonneg_left (hPhi U) hEm.le
      have e : Real.exp (-ε) * (Real.exp ε * Ploc U) = Ploc U := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [e] at h
      exact h) V U₀
  rw [stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) _ _ V U₀] at h1 h2 h3 h4
  -- the means over all the links are the means of one step
  rw [stepSetCondExpectW_true_eq G hs a W _ V U₀] at h1 h2 h3 h4
  rw [stepSetCondExpectW_true_eq G hs a W _ V U₀] at h1 h2 h3 h4
  have hp1 := hprod.1
  have hp2 := hprod.2
  rw [stepSetCondExpectW_true_eq G hs a W _ V U₀, stepSetCondExpectW_true_eq G hs a W _ V U₀,
    stepSetCondExpectW_true_eq G hs a W _ V U₀] at hp1 hp2
  -- the change of the coarse field as a factor
  have hcomm : (fun U : Link4D Nf → G ↦ P U *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * P U :=
    funext fun U ↦ mul_comm _ _
  have hch : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U ↦ P U * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) V =
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' *
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) V := by
    have hone := weightCondFluctExpect_change G hs a hW hWpos (fun _ ↦ (1 : ℝ)) V V'
    have hw1 : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun _ ↦ (1 : ℝ)) V' = 1 := by
      unfold weightCondFluctExpect
      simp only [mul_one]
      exact div_self (stepStapledWeight_pos G hs a hW hWpos V').ne'
    simp only [mul_one] at hone
    rw [hw1, one_mul] at hone
    rw [hcomm, weightCondFluctExpect_change G hs a hW hWpos P V V', hone]
  have hmq : 0 < weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) V := by
    have hone := weightCondFluctExpect_change G hs a hW hWpos (fun _ ↦ (1 : ℝ)) V V'
    have hw1 : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun _ ↦ (1 : ℝ)) V' = 1 := by
      unfold weightCondFluctExpect
      simp only [mul_one]
      exact div_self (stepStapledWeight_pos G hs a hW hWpos V').ne'
    simp only [mul_one] at hone
    rw [hw1, one_mul] at hone
    rw [hone]
    exact div_pos (stepStapledWeight_pos G hs a hW hWpos V')
      (stepStapledWeight_pos G hs a hW hWpos V)
  exact change_arith hmq hp1 hp2 h1 h2 h3 h4 hch

/-! ## Section 5. For the non-tree links of a region -/

/-- **(5) `weightCondFluctExpect_two_sided_far_change`.** Statement (4) for the non-tree links of
    a region `Λ_T` and a coarse field `V'` different from `V` only at coarse links whose two
    blocks lie in a region disjoint from `Λ_T`. -/
theorem weightCondFluctExpect_two_sided_far_change {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Λ_T Λ_o : Finset (Site4D Nc)) (hdisj : Disjoint Λ_o Λ_T)
    {P Ploc : (Link4D Nf → G) → ℝ}
    (hP_m : Measurable P) {XP : ℝ} (hP_b : ∀ U, |P U| ≤ XP)
    (hL_m : Measurable Ploc) {XL : ℝ} (hL_b : ∀ U, |Ploc U| ≤ XL)
    {ε : ℝ}
    (hPlo : ∀ U, Real.exp (-ε) * Ploc U ≤ P U) (hPhi : ∀ U, P U ≤ Real.exp ε * Ploc U)
    (V V' : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    {μ₀ δ : ℝ}
    (he : ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W
          (regNonTreeLinkSet hNf Λ_T) Ploc V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf Λ_T) Ploc V U ≤
          Real.exp δ * μ₀) :
    Real.exp (-(2 * δ + 2 * ε)) * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V ≤
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' ∧
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V' ≤
        Real.exp (2 * δ + 2 * ε) * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V := by
  have hreads := kerQuot_readsTreeGaugeOn (Nf := Nf) hNf hs a Λ_o hV
  exact weightCondFluctExpect_two_sided_of_set_two_sided G hs a hW hWpos
    (regNonTreeLinkSet hNf Λ_T) hP_m hP_b hL_m hL_b hPlo hPhi V V'
    (fun U u ↦ readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hreads U u) he

/-- **(6) `weightCondFluctExpect_mul_two_sided_of_reads`.** Statement (2) for the non-tree links
    of a region `Λ_T` and a function `Q_loc` that reads the tree gauge on a region disjoint from
    `Λ_T`. -/
theorem weightCondFluctExpect_mul_two_sided_of_reads {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Λ_T Λ_o : Finset (Site4D Nc)) (hdisj : Disjoint Λ_o Λ_T)
    {P Ploc Q Qloc : (Link4D Nf → G) → ℝ}
    (hP_m : Measurable P) {XP : ℝ} (hP_b : ∀ U, |P U| ≤ XP)
    (hL_m : Measurable Ploc) {XL : ℝ} (hL_b : ∀ U, |Ploc U| ≤ XL) (hL0 : ∀ U, 0 ≤ Ploc U)
    (hQ_m : Measurable Q) {YQ : ℝ} (hQ_b : ∀ U, |Q U| ≤ YQ)
    (hM_m : Measurable Qloc) {YM : ℝ} (hM_b : ∀ U, |Qloc U| ≤ YM) (hM0 : ∀ U, 0 ≤ Qloc U)
    (hM_reads : ReadsTreeGaugeOn hNf Λ_o Qloc)
    {εP εQ : ℝ}
    (hPlo : ∀ U, Real.exp (-εP) * Ploc U ≤ P U) (hPhi : ∀ U, P U ≤ Real.exp εP * Ploc U)
    (hQlo : ∀ U, Real.exp (-εQ) * Qloc U ≤ Q U) (hQhi : ∀ U, Q U ≤ Real.exp εQ * Qloc U)
    (V : Link4D Nc → G) {μ₀ δ : ℝ}
    (he : ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W
          (regNonTreeLinkSet hNf Λ_T) Ploc V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (regNonTreeLinkSet hNf Λ_T) Ploc V U ≤
          Real.exp δ * μ₀) :
    Real.exp (-(2 * δ + 2 * εP + 2 * εQ)) *
          (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V) ≤
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V ∧
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V ≤
        Real.exp (2 * δ + 2 * εP + 2 * εQ) *
          (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V) :=
  weightCondFluctExpect_mul_two_sided G hs a hW hWpos (regNonTreeLinkSet hNf Λ_T)
    hP_m hP_b hL_m hL_b hL0 hQ_m hQ_b hM_m hM_b hM0
    (fun U u ↦ readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hM_reads U u)
    hPlo hPhi hQlo hQhi V he

end

end Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D
