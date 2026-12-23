/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
import Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
import Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
import Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
import Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The exact frame of the classical chain at the background moved to its point of minimum

Namespace `Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D`.

## What it binds

`classicalChain`, `RadiusNormaliserLaw`, `puncturedChart_centred_chains_approx` of root 2115;
`classicalChart`, `regChartField` of root 2113; `movedBg`, `isLocalMin_movedChart` of root
2118; `movedBg_plaquette_le`, `movedBg_aligned_le` of root 2121; `growth_of_isLocalMin` of
root 2120; `puncturedChart_flatChainConvex` of root 1988; `midConvexOn_of_dial_limit` of root
2107.

## What it proves

For every compact connected simple Lie group in its carrier:

1. `classicalField`: the classical part as a function of the fine field alone (minus Wilson's
   action at the coupling one, minus the link actions of the active coarse links at `a_ker`,
   plus `2 a_ker` times the radii of their paths). `classicalChart_radiusTerm`,
   `classicalChain_eq_classicalField`, `classicalChain_zero`: the classical part of the
   regional chart potential and of the chain are `classicalField` at the fine field of the
   chart.
2. `midConvexOn_classicalChain`: under the law of the radius and the hypotheses of root 1988
   on the background and one coarse field aligned with it, the centred classical part of the
   chain is midpoint convex on the box, with the modulus
   `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`.
3. `isLocalMin_classicalChain_movedBg`: a point of the box, with coordinates of size at most
   `r' < r`, at which the classical chain is least on the box of the radius `r`, is a local
   point of minimum at the zero of the classical chain of the background moved to it.
4. `exactFrame_of_classical_minimum`: THE EXACT FRAME. At the background moved to such a
   point, on every box of a radius `r_s` that the hypotheses of root 1988 admit with the radii
   `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`: the classical chain is
   midpoint convex with the modulus `κ₀`, has a local point of minimum at zero, and grows
   from zero like `κ₀ / 4` times the square of the distance.

## The fields it works towards

The growth hypotheses `hgx`, `hgy` of `layerDist_le_of_dial_approx` (root 2107) and `hminy`
of `layer_displacement_weighted` (root 2091) at the zero of the moved chart; the hypothesis
`hloc` of `re_fderiv_eq_zero_of_isLocalMin` (root 2120), which takes the term of the first
degree out of `famDefect_regPotentialFam` (root 2116) at the frame.

## Domain of the theorems

Every compact connected simple Lie group in its carrier with the law of the radius (SU(2):
`su2_radiusNormaliserLaw`, root 2115); punctured ring groups of `n + 2` shells.
-/

set_option autoImplicit false

namespace Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D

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
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The classical part as a function of the fine field -/

/-- **THE CLASSICAL PART AS A FUNCTION OF THE FINE FIELD.** Minus Wilson's action of a fine
    field at the coupling one, minus the link actions of the active coarse links of a region at
    the sharpness `a_ker`, plus `2 a_ker` times the radii of their paths. It reads no
    background and no chart. -/
def classicalField (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (Λ : Finset (Site4D Nc)) (a_ker : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → carrierRange L) : ℝ :=
  -wilsonAction4D (matrixPlaq L) 1 U -
    ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (stapledLinkAct (matrixPlaq L) a_ker U ℓ (carrierOnto L (V ℓ)) -
        2 * a_ker * rangePathRadius L U ℓ)

/-- The classical part of the regional chart potential with the radius term is the classical
    part of the fine field of the chart. -/
theorem classicalChart_radiusTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    classicalChart L hNf Λ a_ker (radiusTerm L hNf Λ a_ker W_bg W_out) W_bg W_out V x =
      classicalField L Λ a_ker V (regChartField L hNf Λ W_bg W_out x) :=
  rfl

/-- The centred classical part of the chain is the classical part of the fine field of the
    chart, less its value at the background. -/
theorem classicalChain_eq_classicalField (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z =
      classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) -
        classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out 0) :=
  rfl

/-- The centred classical part of the chain is zero at zero. -/
theorem classicalChain_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) :
    classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V 0 = 0 := by
  change classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
      (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out 0) -
    classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
      (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out 0) = 0
  exact sub_self _

/-! ## Section 2. The classical chain of a clean ring group is midpoint convex -/

/-- **THE CENTRED CLASSICAL PART OF THE CHAIN OF A CLEAN RING GROUP IS MIDPOINT CONVEX.** Under
    the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the hypotheses
    of root 1988 on the background and one coarse field aligned with it, the centred classical
    part of the chain is midpoint convex on the box of the radius `r_sf`, with the modulus
    `sharpNonTreeCoercivityConst a_ker / 8`. -/
theorem midConvexOn_classicalChain (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
          (-r_sf) r_sf (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
          (sharpNonTreeCoercivityConst a_ker / 8) := by
  obtain ⟨r_b, hrb_pos, hrb_lt, -, hchain⟩ := puncturedChart_flatChainConvex L
  refine ⟨min r_b (1 / 4032), lt_min hrb_pos (by norm_num),
    (min_le_left _ _).trans_lt hrb_lt, min_le_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤ 1 / 2016 := by
    have h := hrm_le.trans (min_le_right _ _)
    linarith
  have hral4 : r_align ≤ 1 / 4 := by
    have hsh : sharpNonTreeCoercivityConst a_ker ≤ 1 / 364 := by
      unfold sharpNonTreeCoercivityConst
      exact min_le_left _ _
    have h1 : sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hrsf_pos.le
    linarith
  have hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ := by
    intro ℓ hℓ
    have h := pathPairMean_ge_of_aligned L
      (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ
      (carrierOnto L (V ℓ)) (halign ℓ hℓ)
    have hr2 : r_align ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg hralign (sub_nonneg.mpr hral4)]
    linarith
  have happ := puncturedChart_centred_chains_approx L hlaw hNf z₀ r_in n H W_bg W_out V V
    ha_pos hrsf_pos.le hbox hbg (fun _ _ ↦ rfl)
  refine midConvexOn_of_dial_limit
    (F := fun β z ↦
      (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
          (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z) +
        flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 z) -
      (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
          (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) (fun _ ↦ 0)) +
        flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 (fun _ ↦ 0))) ?_
  intro η hη
  obtain ⟨β, hβ, hF, -⟩ := happ η hη
  obtain ⟨-, -, -, -, -, hflat, -⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_max hβ.le hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap
    hcollar_cap hplaq_col halign
  have hk := killingRatio_pos L
  have hle : sharpNonTreeCoercivityConst a_ker / 8 * β ≤ kappaStapledChart L a_ker β := by
    rw [kappaStapledChart_eq_linear]
    linarith
  have hmc : MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
      (-r_sf) r_sf
      (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
          (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z) +
        flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 z) (kappaStapledChart L a_ker β) := hflat
  exact ⟨β, hβ, midConvexOn_sub_const (hmc.mono hle) _, hF⟩

/-! ## Section 3. The zero of the chart of the moved background -/

/-- **A POINT OF MINIMUM OF THE CLASSICAL CHAIN INSIDE THE BOX IS A LOCAL POINT OF MINIMUM AT
    THE ZERO OF THE CHAIN OF THE BACKGROUND MOVED TO IT.** -/
theorem isLocalMin_classicalChain_movedBg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) {r r' : ℝ} (hr'0 : 0 ≤ r') (hr : r' < r)
    (hrad : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hxs : ∀ i, |xs i| ≤ r')
    (hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r) r) →
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V xs ≤
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z) :
    IsLocalMin (classicalChain L hNf z₀ r_in n H a_ker
      (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
        (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V) 0 := by
  have hminx : ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) →
      classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) ≤
        classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out x) := by
    intro x hx
    have h := hmin (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j))
      (fun j ↦ hx _)
    have h1 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
          (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j)) =
        classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
            (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out x) -
          classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
            (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out 0) := by
      rw [classicalChain_eq_classicalField]
      simp only [Equiv.symm_apply_apply]
    have h2 := classicalChain_eq_classicalField L hNf z₀ r_in n H a_ker W_bg W_out V xs
    rw [h1, h2] at h
    linarith
  have hloc := isLocalMin_movedChart L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
    (classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V) hr'0 hr hrad
    (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) (fun i ↦ hxs _) hminx
  have hloc' : ∀ᶠ y in 𝓝 (0 : Fin (regBlockFibreDim L hNf
        (puncturedAnnulus4D z₀ r_in n H)) → ℝ),
      classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H)
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out 0) ≤
        classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V
          (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H)
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out y) := hloc
  have hc : Continuous fun z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ ↦
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) :
        Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ) :=
    continuous_pi fun i ↦ continuous_apply _
  have ht : Tendsto (fun z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ ↦
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) :
        Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ))
      (𝓝 0) (𝓝 0) := hc.tendsto 0
  have hev := ht.eventually hloc'
  change ∀ᶠ z in 𝓝 (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ),
    classicalChain L hNf z₀ r_in n H a_ker
        (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
          (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V 0 ≤
      classicalChain L hNf z₀ r_in n H a_ker
        (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
          (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V z
  filter_upwards [hev] with z hz
  rw [classicalChain_zero, classicalChain_eq_classicalField]
  linarith

/-! ## Section 4. The exact frame -/

/-- **THE EXACT FRAME.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`,
    such that: for a punctured ring group with a clean collar at a background `W_bg` with the
    radii `r_plaq`, `r_align` and a coarse field `V` aligned with it, and a point `xs` with
    coordinates of size at most `r' < r_sf` at which the centred classical part of the chain
    is least on the box of the radius `r_sf`: at the background moved to `xs`, on every box of
    a radius `r_s` that the hypotheses of root 1988 admit with the radii
    `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`, the centred classical part of
    the chain is midpoint convex with the modulus `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`,
    has a local point of minimum at zero, and grows from zero like `κ₀ / 4` times the square
    of the distance. -/
theorem exactFrame_of_classical_minimum (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G)
        (xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ i, |xs i| ≤ r') →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (-r_s) r_s
            (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            (sharpNonTreeCoercivityConst a_ker / 8) ∧
          IsLocalMin (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            0 ∧
          ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V 0 +
              sharpNonTreeCoercivityConst a_ker / 8 / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
              W_out V z := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hmc⟩ := midConvexOn_classicalChain L hlaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V xs
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign hxs hmin
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_le_mul_of_nonneg_left hr'lt.le hsq0
    linarith
  have hxbox : ∀ i, (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hxs _)
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hκ₀ : 0 ≤ sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
  have hW := hmc hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) hrm_s hr_cap hcollar_cap
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V ℓ)) (halign ℓ hℓ η hη σ))
  have hloc := isLocalMin_classicalChain_movedBg L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V
    hr'0 hr'lt (hrm_sf.trans hr0_lt.le) xs hxs hmin
  exact ⟨hW, hloc, fun z hz ↦
    growth_of_isLocalMin hW hκ₀ (by linarith) hrs_pos.le hloc hz⟩

end Carrier

end

end Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
