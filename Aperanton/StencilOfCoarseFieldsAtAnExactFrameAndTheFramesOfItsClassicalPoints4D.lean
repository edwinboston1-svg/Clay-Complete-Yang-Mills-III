/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
import Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
import Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# A stencil of coarse fields at an exact frame, and the frames of its classical points

Namespace
`Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D`.

## What it binds

`ClassicalMinimiserDisplacement` and `classicalChain` of root 2115;
`exactFrame_of_classical_minimum` of root 2123; `layerDist` of root 2085, `flatLay` of root
2098, `innerCoarseCrossConst` of root 2099.

## What it proves

1. `growth_point_unique`: two points of a box from each of which a function grows like
   `κ / 4` times the square of the distance, `κ > 0`, are equal.
   `abs_sub_le_layerDist`: a coordinate of the difference of two vectors is at most their
   distance on its layer.
2. `stencil_point_at_exactFrame`: THE CLASSICAL POINT OF A SECOND COARSE FIELD AT AN EXACT
   FRAME. Under the law of the radius, for a punctured ring group with a clean collar and two
   coarse fields `V`, `V'`, both aligned with the background, that agree off the innermost
   shell distance, where zero is the point of growth of the classical chain at `V`: the
   classical chain at `V'` has a point `x` of growth with
   `layerDist (n + 1 - m) x 0 ≤ innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
   on the `m`-th shell from the inside, and every coordinate of `x` at most
   `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹))` in size.
3. `stencil_exactFrame`: for a radius `r'` between that bound and `r_sf`, at the background
   moved to `x` the classical chain at `V'` is midpoint convex with the modulus `κ₀`, has a
   local point of minimum at zero and grows from zero like `κ₀ / 4` times the square of the
   distance, on every box that the hypotheses of root 1988 admit with the radii
   `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`.

## The fields it works towards

The hypotheses `hxs` and `hmin` of `exactFrame_of_classical_minimum` (root 2123) at the
second and third coarse fields of a stencil, with a bound that holds no number of the shells:
the first differences of the three frames of a stencil, which the forms of roots 2028, 2042
and 2046 take as their fields `h1`.

## Domain of the theorems

(1): every dimension and every finite index type. (2), (3): groups with the law of the radius
(SU(2): `su2_radiusNormaliserLaw`, root 2115); punctured ring groups of `n + 2` shells;
`r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2`.
-/

set_option autoImplicit false

namespace Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D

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
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D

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
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

/-! ## Section 1. A point with growth is one point; a coordinate against its layer -/

/-- **A POINT FROM WHICH A FUNCTION GROWS LIKE THE SQUARE OF THE DISTANCE IS ONE POINT.** Two
    points of a box from each of which `W` grows like `κ / 4` times the square of the distance,
    `κ > 0`, are equal. -/
theorem growth_point_unique {D : ℕ} {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ} (hκ : 0 < κ)
    {x y : Fin D → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hgx : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ W z)
    (hgy : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ W z) :
    x = y := by
  have h1 := hgx y hy
  have h2 := hgy x hx
  have e : ∑ i, (x i - y i) ^ 2 = ∑ i, (y i - x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _
  rw [e] at h2
  have hS0 : 0 ≤ ∑ i, (y i - x i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS : ∑ i, (y i - x i) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∑ i, (y i - x i) ^ 2 := lt_of_le_of_ne hS0 (Ne.symm hne)
    have hprod := mul_pos hκ hpos
    linarith
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (y j - x j)).mp hS i
    (Finset.mem_univ i)
  have h0 : y i - x i = 0 := (pow_eq_zero_iff (two_ne_zero)).mp hi
  linarith

/-- A coordinate of the difference of two vectors is at most their distance on its layer. -/
theorem abs_sub_le_layerDist {ι : Type*} [Fintype ι] (lay : ι → ℕ) (u v : ι → ℝ) (i : ι) :
    |u i - v i| ≤ layerDist lay (lay i) u v := by
  unfold layerDist layerSq
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum
    (f := fun j ↦ if lay j = lay i then (u j - v j) ^ 2 else 0)
    (fun j _ ↦ by
      change 0 ≤ (if lay j = lay i then (u j - v j) ^ 2 else 0)
      by_cases hj : lay j = lay i
      · rw [ite_eq_left hj]
        exact sq_nonneg _
      · rw [ite_eq_right hj]) (Finset.mem_univ i)
  have e : (if lay i = lay i then (u i - v i) ^ 2 else 0) = (u i - v i) ^ 2 :=
    ite_eq_left rfl
  rw [e] at h
  exact h

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The classical point of a second coarse field at an exact frame -/

/-- **THE CLASSICAL POINT OF A SECOND COARSE FIELD AT AN EXACT FRAME.** Under the law of the
    radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured ring group with a
    clean collar and two coarse fields `V`, `V'`, both aligned with the background, that agree
    off the innermost shell distance, where zero is a point from which the centred classical
    part of the chain at `V` grows like `κ₀ / 4` times the square of the distance (an exact
    frame of `V`): for every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2` the classical part at `V'`
    has a point `x` of the box with that growth, with
    `layerDist (n + 1 - m) x 0 ≤ innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
    on the `m`-th shell from the inside, and every coordinate of `x` at most
    `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹))` in size. No number of the
    shells and no size of the ring group is in the bound. -/
theorem stencil_point_at_exactFrame (L : IsCompactConnectedSimpleLieGroup G)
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
        (V V' : Link4D Nc → G),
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
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              sharpNonTreeCoercivityConst a_ker / 8 / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            sharpNonTreeCoercivityConst a_ker / 8 / 2 →
          ∃ x : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
                  sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - x i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) ∧
            (∀ m ≤ n + 1,
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                  (n + 1 - m) x 0 ≤
                innerCoarseCrossConst L z₀ r_in a_ker V V' /
                  ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
                    annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
            ∀ i, |x i| ≤ innerCoarseCrossConst L z₀ r_in a_ker V V' /
              (sharpNonTreeCoercivityConst a_ker / 8 / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hdisp⟩ :=
    classicalMinimiserDisplacement_of_radiusLaw L hlaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV hzero r hr hδ
  have hκ₀ : 0 < sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
  obtain ⟨x, y, hx, hy, hgx, hgy, hlay⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV r hr hδ
  have h0box : ∀ i, (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
      (n + 1)) → ℝ) i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦
    ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; linarith⟩
  have hy0 : y = 0 := growth_point_unique hκ₀ hy h0box hgy hzero
  subst hy0
  have hgap : 0 < sharpNonTreeCoercivityConst a_ker / 8 / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  refine ⟨x, hx, hgx, hlay, fun i ↦ ?_⟩
  have hk := flatLay_le (D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i
  have hm := hlay (n + 1 - flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i)
    (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at hm
  have h1 := abs_sub_le_layerDist
    (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) x 0 i
  rw [Pi.zero_apply, sub_zero] at h1
  refine (h1.trans hm).trans ?_
  have hC := innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V'
  have hrm : (1 : ℝ) ≤ r ^ (n + 1 -
      flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i) := one_le_pow₀ hr
  exact div_le_div_of_nonneg_left hC hgap (le_mul_of_one_le_right hgap.le hrm)

/-! ## Section 3. The exact frame of the second coarse field -/

/-- **THE EXACT FRAME OF A SECOND COARSE FIELD OF A STENCIL.** Under the hypotheses of
    `stencil_point_at_exactFrame`, a radius `r'` with
    `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹)) ≤ r' < r_sf` and a box of a
    radius `r_s` that the hypotheses of root 1988 admit with the radii
    `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`: there is a point `x` with
    coordinates of size at most `r'`, with the layer bounds of that statement, such that at
    the background moved to `x` the centred classical part of the chain at `V'` is midpoint
    convex with the modulus `κ₀`, has a local point of minimum at zero, and grows from zero
    like `κ₀ / 4` times the square of the distance. -/
theorem stencil_exactFrame (L : IsCompactConnectedSimpleLieGroup G)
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
        (V V' : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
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
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              sharpNonTreeCoercivityConst a_ker / 8 / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            sharpNonTreeCoercivityConst a_ker / 8 / 2 →
          innerCoarseCrossConst L z₀ r_in a_ker V V' /
            (sharpNonTreeCoercivityConst a_ker / 8 / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          r' < r_sf →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
              (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
              (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
            sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
          2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
              15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
          ∃ x : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, |x i| ≤ r') ∧
            (∀ m ≤ n + 1,
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                  (n + 1 - m) x 0 ≤
                innerCoarseCrossConst L z₀ r_in a_ker V V' /
                  ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
                    annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
            MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (-r_s) r_s
              (classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V')
              (sharpNonTreeCoercivityConst a_ker / 8) ∧
            IsLocalMin (classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V') 0 ∧
            ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
              classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V' 0 +
                sharpNonTreeCoercivityConst a_ker / 8 / 4 *
                  ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                    (n + 1)) → ℝ) i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V' z := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame L hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum L hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign halign' hV hzero r hr hδ hr'ge hr'lt hr_cap' hcollar_cap'
  have hκ₀ : 0 < sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
  have hgap : 0 < sharpNonTreeCoercivityConst a_ker / 8 / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  have hr'0 : 0 ≤ r' :=
    (div_nonneg (innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V') hgap.le).trans hr'ge
  obtain ⟨x, -, hgrow, hlay, hxs⟩ := hpoint hNf z₀ r_in n H W_bg W_out V V' ha_pos ha_max
    hrsf_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _)) hr_cap hcollar_cap hplaq_col
    halign halign' hV hzero r hr hδ
  have hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z := by
    intro z hz
    have h := hgrow z hz
    have h0 : 0 ≤ sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - x i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  exact ⟨x, fun i ↦ (hxs i).trans hr'ge, hlay,
    hframe hNf z₀ r_in n H W_bg W_out V' x ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hr_cap' hcollar_cap'
      hplaq_col halign' (fun i ↦ (hxs i).trans hr'ge) hmin⟩

end Carrier

end

end Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
