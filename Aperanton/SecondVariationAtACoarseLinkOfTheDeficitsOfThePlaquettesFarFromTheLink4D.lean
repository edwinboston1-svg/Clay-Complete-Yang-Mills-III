/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D
import Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
import Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
/-!
# The second variation at a coarse link of the deficits of the plaquettes far from the link

Namespace
`Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D`.

## What it binds

The second variation at a coarse link of the mean of the plaquette deficits of a finite set of
fine plaquettes on the clean ball (root 2013), the count of the fine sites of a region of
blocks (`card_fineSites_of_region_le`) and the distance of the blocks of two neighbouring fine
sites (`fineBlock4D_shiftSite4D_siteInfDist_le_one`).

## What it proves

1. `card_ball_siteInfDist_le`: at most `(2 R + 1) ^ 4` coarse sites lie within the distance `R`
   of a coarse site, on a periodic lattice of any sides.
2. `card_fineSites_blockDist_le`, `card_plaquettes_blockDist_le`: at most `16 (2 R + 1) ^ 4`
   fine sites, and at most `96 (2 R + 1) ^ 4` fine plaquettes by their base sites, lie in
   blocks within the distance `R` of a coarse site.
3. `corner_blockDist_near`: the blocks of the three corner sites that carry the links of a fine
   plaquette are within one step, in the distance from a coarse site, of the block of its base
   site.
4. `farPlaquettes`, `mem_farPlaquettes`, `card_farPlaquettes_shell_le`: the set of the fine
   plaquettes whose base site lies in a block at a distance between `4` and `M - 1` from `z₀`;
   at most `629856 (k + 1) ^ 4` of them have their base block at the distance `k + 4`.
5. `concentricBall_second_variation_of_farPlaquettes_le`: on the chart of the clean ball of a
   radius `M` around a coarse site `z₀`, along a curve of coarse fields that moves the link
   `(z₀, μ)` alone with the link matrix `v₀ exp (s X)`, `t ‖X‖ <= 1/2`: the second difference
   of the box mean of the sum of the deficits `d - Re tr U_p` over ALL fine plaquettes whose
   base block is at a distance between `4` and `M - 1` from `z₀` is at most
   `(60 |a| ‖X‖² + 240 d² |a|² ‖X‖²) l_c (l_c / kappa) / kappa * (6 sqrt d) / kappa * 629856 *
   shellConst 4 theta * t ^ 2`, `a = a_ker beta`,
   `theta = sqrt (l_c ^ 2 / (l_c ^ 2 + kappa ^ 2))`. The bound holds no radius of the ball; the
   set of plaquettes carries no hypothesis.

## The field it works towards

The response of the stiffness of a coarse link to a dial of the fine weight in a region is the
second variation in that link of the mean of the sum of the deficits of the region. The
statement bounds, with one constant of the rung, the part of the response that comes from all
plaquettes of the ball beyond the third shell, whatever the size of the ball. It works towards
the dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and,
through them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Statements 1 to 4 hold on the four-dimensional periodic lattices of any sides, the fine sides
twice the coarse sides. Statement 5 holds for every compact connected simple Lie group under
the hypotheses of root 2009 on the clean ball.
-/

set_option autoImplicit false

namespace Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
open Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D

noncomputable section

/-! ## Section 1. The counts of sites and plaquettes by the distance of their blocks -/

/-- At most `(2 R + 1) ^ 4` coarse sites lie within the distance `R` of a coarse site, on a
    periodic lattice of any sides. -/
theorem card_ball_siteInfDist_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) :
    (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R).card ≤ (2 * R + 1) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 1)) → Site4D Nc :=
    fun f μ ↦ z₀ μ + ((f μ).1 : ZMod (Nc μ)) - (R : ZMod (Nc μ))
  have hsub : (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R) ⊆
      Finset.univ.image emb := fun w hw ↦ by
    have hdist : siteInfDist z₀ w ≤ R := (Finset.mem_filter.mp hw).2
    have hcoord : ∀ μ : Fin 4, ∃ k : Fin (2 * R + 1),
        w μ = z₀ μ + (k.1 : ZMod (Nc μ)) - (R : ZMod (Nc μ)) := fun μ ↦ by
      have hμ : torusCoordDist (Nc μ) (z₀ μ) (w μ) ≤ R :=
        (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (Nc ρ) (z₀ ρ) (w ρ))
          (Finset.mem_univ μ)).trans hdist
      unfold torusCoordDist at hμ
      rcases min_cases (z₀ μ - w μ).val (w μ - z₀ μ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hμ
        refine ⟨⟨R - (z₀ μ - w μ).val, by omega⟩, ?_⟩
        have hcast : ((R - (z₀ μ - w μ).val : ℕ) : ZMod (Nc μ)) =
            (R : ZMod (Nc μ)) - ((z₀ μ - w μ).val : ZMod (Nc μ)) := by
          rw [Nat.cast_sub hμ]
        rw [hcast, ZMod.natCast_zmod_val]; ring
      · rw [hmin] at hμ
        refine ⟨⟨R + (w μ - z₀ μ).val, by omega⟩, ?_⟩
        push_cast
        have hv : ((w μ - z₀ μ).val : ZMod (Nc μ)) = w μ - z₀ μ := ZMod.natCast_zmod_val _
        rw [hv]; ring
    choose f hf using hcoord
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    funext μ; exact (hf μ).symm
  calc (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 → Fin (2 * R + 1))).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 4 := by simp

/-- At most `16 (2 R + 1) ^ 4` fine sites lie in blocks within the distance `R` of a coarse
    site. -/
theorem card_fineSites_blockDist_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (R : ℕ) :
    (Finset.univ.filter fun y : Site4D Nf ↦
      siteInfDist z₀ (fineBlock4D hNf y) ≤ R).card ≤ 16 * (2 * R + 1) ^ 4 := by
  have h1 := card_fineSites_of_region_le hNf
    (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R)
  have h2 : (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈
      Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R) =
      Finset.univ.filter fun y : Site4D Nf ↦ siteInfDist z₀ (fineBlock4D hNf y) ≤ R := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_left 16 (card_ball_siteInfDist_le z₀ R))

/-- At most `96 (2 R + 1) ^ 4` fine plaquettes have their base site in a block within the
    distance `R` of a coarse site. -/
theorem card_plaquettes_blockDist_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (R : ℕ) :
    (Finset.univ.filter fun p : Plaquette4D Nf ↦
      siteInfDist z₀ (fineBlock4D hNf p.1) ≤ R).card ≤ 96 * (2 * R + 1) ^ 4 := by
  have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  have hprod : (Finset.univ.filter fun p : Plaquette4D Nf ↦
      siteInfDist z₀ (fineBlock4D hNf p.1) ≤ R) =
      (Finset.univ.filter fun y : Site4D Nf ↦ siteInfDist z₀ (fineBlock4D hNf y) ≤ R) ×ˢ
        (Finset.univ : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  rw [hprod, Finset.card_product, Finset.card_univ, h6]
  have h := card_fineSites_blockDist_le hNf z₀ R
  linarith

/-- The blocks of the three corner sites that carry the links of a fine plaquette are within
    one step, in the distance from a coarse site, of the block of its base site. -/
theorem corner_blockDist_near {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (p : Plaquette4D Nf)
    (s : Site4D Nf)
    (hs : s = p.1 ∨ s = shiftSite4D p.1 p.2.1.1 ∨ s = shiftSite4D p.1 p.2.1.2) :
    siteInfDist z₀ (fineBlock4D hNf p.1) ≤ siteInfDist z₀ (fineBlock4D hNf s) + 1 ∧
      siteInfDist z₀ (fineBlock4D hNf s) ≤ siteInfDist z₀ (fineBlock4D hNf p.1) + 1 := by
  have key : ∀ ρ : Fin 4,
      siteInfDist z₀ (fineBlock4D hNf p.1) ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 ρ)) + 1 ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 ρ)) ≤
          siteInfDist z₀ (fineBlock4D hNf p.1) + 1 := fun ρ ↦ by
    have h1 := (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf p.1 ρ).2
    have h2 := siteInfDist_triangle z₀ (fineBlock4D hNf p.1)
      (fineBlock4D hNf (shiftSite4D p.1 ρ))
    have h3 := siteInfDist_triangle z₀ (fineBlock4D hNf (shiftSite4D p.1 ρ))
      (fineBlock4D hNf p.1)
    rw [siteInfDist_symm (fineBlock4D hNf (shiftSite4D p.1 ρ)) (fineBlock4D hNf p.1)] at h3
    constructor <;> omega
  rcases hs with rfl | rfl | rfl
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · exact key _
  · exact key _

/-! ## Section 2. The plaquettes far from the link -/

/-- The fine plaquettes whose base site lies in a block at a distance between `4` and `M - 1`
    from the coarse site `z₀`. -/
def farPlaquettes {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M : ℕ) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p ↦
    4 ≤ siteInfDist z₀ (fineBlock4D hNf p.1) ∧ siteInfDist z₀ (fineBlock4D hNf p.1) + 1 ≤ M

theorem mem_farPlaquettes {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z₀ : Site4D Nc} {M : ℕ} {p : Plaquette4D Nf} :
    p ∈ farPlaquettes hNf z₀ M ↔
      4 ≤ siteInfDist z₀ (fineBlock4D hNf p.1) ∧
        siteInfDist z₀ (fineBlock4D hNf p.1) + 1 ≤ M := by
  unfold farPlaquettes
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- At most `629856 (k + 1) ^ 4` of the far plaquettes have their base block at the distance
    `k + 4`. -/
theorem card_farPlaquettes_shell_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M k : ℕ) :
    (((farPlaquettes hNf z₀ M).filter fun p ↦
      siteInfDist z₀ (fineBlock4D hNf p.1) - 4 = k).card : ℝ) ≤
      629856 * ((k : ℝ) + 1) ^ 4 := by
  have hsub : ((farPlaquettes hNf z₀ M).filter fun p ↦
      siteInfDist z₀ (fineBlock4D hNf p.1) - 4 = k) ⊆
      Finset.univ.filter fun p : Plaquette4D Nf ↦
        siteInfDist z₀ (fineBlock4D hNf p.1) ≤ k + 4 := fun p hp ↦ by
    obtain ⟨hfar, hk⟩ := Finset.mem_filter.mp hp
    have h4 := (mem_farPlaquettes.mp hfar).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩
  have h1 := (Finset.card_le_card hsub).trans (card_plaquettes_blockDist_le hNf z₀ (k + 4))
  have h3 : (2 * (k + 4) + 1) ^ 4 ≤ (9 * (k + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at h3
  have h9 : (9 : ℕ) ^ 4 = 6561 := by norm_num
  rw [h9] at h3
  have h2 : 96 * (2 * (k + 4) + 1) ^ 4 ≤ 629856 * (k + 1) ^ 4 := by linarith
  exact_mod_cast h1.trans h2

/-! ## Section 3. The second variation of the deficits of the far plaquettes -/

/-- **The second variation at a coarse link of the deficits of the plaquettes far from the
    link.** For the set of all fine plaquettes whose base block is at a distance between `4`
    and `M - 1` from the link: the bound holds no radius of the ball, and the set carries no
    hypothesis. -/
theorem concentricBall_second_variation_of_farPlaquettes_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (M : ℕ)
        {a_ker β r_sf r_plaq r_align t : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G) (v₀ : carrierRange L) (X : rangeTangent L),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 M) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 M),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ (s : ℝ) (ℓ : Link4D Nc), ℓ ≠ ((z₀, μ) : Link4D Nc) → Vc s ℓ = Vc 0 ℓ) →
        (∀ s : ℝ, carrierOnto L (Vc s ((z₀, μ) : Link4D Nc)) = v₀ * oneParam L X s) →
        t * frobNorm X.1 ≤ 1 / 2 →
        0 ≤ t →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ ∑ p ∈ farPlaquettes hNf z₀ M,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ ∑ p ∈ farPlaquettes hNf z₀ M,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ ∑ p ∈ farPlaquettes hNf z₀ M,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p)))| ≤
          (((15 * |a_ker * β| * (4 * frobNorm X.1 ^ 2) +
                4 * (|a_ker * β| * ((L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1))) *
                  (15 * |a_ker * β| * (2 * frobNorm X.1))) *
              ℓ_c * (ℓ_c / κ) / κ * (6 * Real.sqrt (L.repDim : ℝ)) / κ) * 629856 *
            shellConst 4 (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hreg⟩ :=
    concentricBall_second_variation_of_plaquetteDeficits_le L
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t
    W_bg_Λ W_out Vc v₀ X
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht
  exact hreg hNf z₀ μ M (Nn := 629856) (q := 4) W_bg_Λ W_out Vc v₀ X
    (farPlaquettes hNf z₀ M)
    (fun p ↦ M + 1 - siteInfDist z₀ (fineBlock4D hNf p.1))
    (fun p ↦ siteInfDist z₀ (fineBlock4D hNf p.1) - 4)
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht
    (fun p hp ↦ by
      obtain ⟨h4, hM⟩ := mem_farPlaquettes.mp hp
      omega)
    (fun p hp s hs ↦ by
      obtain ⟨h4, hM⟩ := mem_farPlaquettes.mp hp
      obtain ⟨hd1, hd2⟩ := corner_blockDist_near hNf z₀ p s hs
      constructor <;> omega)
    (by norm_num)
    (fun k ↦ card_farPlaquettes_shell_le hNf z₀ M k)

end

end Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
