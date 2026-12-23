/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
import Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
import Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The force of a background on the classical chain, and the classical point inside the box

Namespace
`Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D`.

## What it binds

`classicalField`, `classicalChain_eq_classicalField`, `midConvexOn_classicalChain`,
`exactFrame_of_classical_minimum` of root 2123; `abs_le_of_growth_and_force` of root 2120;
`frobNorm_plaquetteHolonomy4D_sub_le` of root 2121; `classicalMinimiserDisplacement_of_radiusLaw`
of root 2115; `plaquetteHolonomy4D_congr_off_region` of the library; the plaquette function of
the carrier, `2 (d - s g) = |g - 1|²`.

## What it proves

For every compact connected simple Lie group in its carrier:

1. `abs_sqrt_sub_sqrt_le`, `abs_sum_sub_sum_le`, `abs_sum2_sub_le`, `abs_sum4_sub_le`,
   `card_perm_fin_four`: numbers and finite sums.
2. `abs_matrixPlaq_sub_le`: `|s g - s h| ≤ |h - 1| |g - h| + |g - h|² / 2` in the Frobenius
   norm: the change of the plaquette function of the first order carries the distance of the
   base element from the unit.
3. At two fields with links within `δ`: one plaquette, one stapled path against an element,
   one pair of paths (`abs_matrixPlaq_plaquette_sub_le`, `abs_matrixPlaq_aligned_path_sub_le`,
   `abs_matrixPlaq_pair_sub_le`), the link action, the mean over the pairs of the paths, the
   radius of the paths (`abs_stapledLinkAct_sub_le_aligned`, `abs_pathPairMean_sub_le_aligned`,
   `abs_rangePathRadius_sub_le`), and Wilson's action of two fields that agree off a region
   (`abs_wilsonAction4D_sub_le_collar`, with `collarPlaqCount`).
4. `abs_classicalField_chart_sub_le`: THE FORCE OF A BACKGROUND. With the plaquettes of the
   collar within `2 r_plaq` of the unit and the stapled paths of the active coarse links
   aligned with the coarse field within `2 r_align`: the classical part of the fine field of
   the chart is within `G |x| + C |x|²` of its value at the background, `G = forceConst` of the
   first degree in `r_plaq` and `r_align`, `C = forceQuad`, `|x|` the root of the sum of the
   squares of the chart coordinates.
5. `classicalChain_zero_sub_le`, `classical_minimum_near_zero`: under the law of the radius
   and the hypotheses of root 1988, the classical chain has a point of the box from which it
   grows like `κ₀ / 4` times the square of the distance, and every coordinate of that point
   is at most `4 G / κ₀` in size.
6. `exists_exactFrame`: EVERY COARSE FIELD ALIGNED WITH A CLEAN BACKGROUND HAS AN EXACT FRAME
   NEAR IT: for `4 G / κ₀ ≤ r' < r_sf` there is a point with coordinates of size at most `r'`
   at which the statement of the exact frame of root 2123 holds.

## The fields it works towards

The hypotheses `hxs` (the point lies inside the box) and `hmin` (it is a point of minimum) of
`exactFrame_of_classical_minimum` (root 2123), which (5) proves and (6) applies.

## Domain of the theorems

(1) to (4): every compact connected simple Lie group in its carrier, every region;
(5), (6): groups with the law of the radius (SU(2): `su2_radiusNormaliserLaw`, root 2115),
punctured ring groups of `n + 2` shells. `G` and `C` hold the number of the plaquettes of the
collar and of the active coarse links of the ring group, and no size of the box.
-/

set_option autoImplicit false

namespace Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D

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
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

/-! ## Section 1. Numbers and finite sums -/

/-- The root is Lipschitz with the constant two at a point at least one half:
    `|sqrt a - sqrt b| ≤ 2 |a - b|` for `b ≥ 1 / 2` and every real `a`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (hb : 1 / 2 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ 2 * |a - b| := by
  have hsb : 1 / 2 ≤ Real.sqrt b := by
    have h : Real.sqrt (1 / 4) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
    have e : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hbb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg b), abs_of_nonpos (by linarith : a - b ≤ 0)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hsb)]
  · have haa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hfac : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      linear_combination hbb - haa
    have habs : |a - b| =
        |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
      rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt b)]
    have h0 := abs_nonneg (Real.sqrt a - Real.sqrt b)
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : (1 / 2 : ℝ) ≤ Real.sqrt a + Real.sqrt b) h0
    linarith

/-- The difference of two sums over a finite set whose terms are within `B`. -/
theorem abs_sum_sub_sum_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {B : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ B) :
    |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ (s.card : ℝ) * B := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The same for a double sum. -/
theorem abs_sum2_sub_le {α β : Type*} (s : Finset α) (t : Finset β) (f g : α → β → ℝ)
    {B : ℝ} (h : ∀ a ∈ s, ∀ b ∈ t, |f a b - g a b| ≤ B) :
    |∑ a ∈ s, ∑ b ∈ t, f a b - ∑ a ∈ s, ∑ b ∈ t, g a b| ≤
      (s.card : ℝ) * ((t.card : ℝ) * B) :=
  abs_sum_sub_sum_le s _ _ fun a ha ↦ abs_sum_sub_sum_le t _ _ fun b hb ↦ h a ha b hb

/-- The same for a fourfold sum over two sets, each taken twice. -/
theorem abs_sum4_sub_le {α β : Type*} (s : Finset α) (t : Finset β)
    (f g : α → β → α → β → ℝ) {B : ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ t, ∀ a' ∈ s, ∀ b' ∈ t, |f a b a' b' - g a b a' b'| ≤ B) :
    |∑ a ∈ s, ∑ b ∈ t, ∑ a' ∈ s, ∑ b' ∈ t, f a b a' b' -
        ∑ a ∈ s, ∑ b ∈ t, ∑ a' ∈ s, ∑ b' ∈ t, g a b a' b'| ≤
      (s.card : ℝ) * ((t.card : ℝ) * ((s.card : ℝ) * ((t.card : ℝ) * B))) :=
  abs_sum_sub_sum_le s _ _ fun a ha ↦ abs_sum_sub_sum_le t _ _ fun b hb ↦
    abs_sum_sub_sum_le s _ _ fun a' ha' ↦ abs_sum_sub_sum_le t _ _ fun b' hb' ↦
      h a ha b hb a' ha' b' hb'

/-- The permutations of four letters are twenty-four. -/
theorem card_perm_fin_four : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact (by decide : Nat.factorial 4 = 24)

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The plaquette function at two elements near the unit -/

/-- **THE PLAQUETTE FUNCTION AT TWO ELEMENTS.** `|s g - s h| ≤ |h - 1| |g - h| + |g - h|² / 2`,
    with the Frobenius norm: the change of the plaquette function of the first order carries
    the distance of the base element from the unit. -/
theorem abs_matrixPlaq_sub_le (L : IsCompactConnectedSimpleLieGroup G) (g h : carrierRange L) :
    |matrixPlaq L g - matrixPlaq L h| ≤
      frobNorm (h.1.1 - 1) * frobNorm (g.1.1 - h.1.1) + frobNorm (g.1.1 - h.1.1) ^ 2 / 2 := by
  have hg := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L g
  have hh := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L h
  have hu0 := frobNorm_nonneg (g.1.1 - 1)
  have hw0 := frobNorm_nonneg (h.1.1 - 1)
  have ht0 := frobNorm_nonneg (g.1.1 - h.1.1)
  have h1 : frobNorm (g.1.1 - 1) ≤ frobNorm (g.1.1 - h.1.1) + frobNorm (h.1.1 - 1) := by
    have e : (g.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 =
        (g.1.1 - h.1.1) + (h.1.1 - 1) := by abel
    rw [e]
    exact frobNorm_add_le _ _
  have h2 : frobNorm (h.1.1 - 1) ≤ frobNorm (g.1.1 - 1) + frobNorm (g.1.1 - h.1.1) := by
    have e : (h.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 =
        (g.1.1 - 1) - (g.1.1 - h.1.1) := by abel
    rw [e]
    exact frobNorm_sub_le _ _
  generalize frobNorm (g.1.1 - 1) = u at hg hu0 h1 h2
  generalize frobNorm (h.1.1 - 1) = w at hh hw0 h1 h2 ⊢
  generalize frobNorm (g.1.1 - h.1.1) = t at ht0 h1 h2 ⊢
  have hA : (w - u) * (w + u) ≤ t * (w + u) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hB : (u - w) * (w + u) ≤ t * (w + u) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hC : t * u ≤ t * (t + w) := mul_le_mul_of_nonneg_left h1 ht0
  rw [abs_le]
  constructor <;> nlinarith

/-- The same with bounds of the two distances. -/
theorem abs_matrixPlaq_sub_le_of_le (L : IsCompactConnectedSimpleLieGroup G)
    (g h : carrierRange L) {ρ τ : ℝ} (hρ : frobNorm (h.1.1 - 1) ≤ ρ)
    (hτ : frobNorm (g.1.1 - h.1.1) ≤ τ) :
    |matrixPlaq L g - matrixPlaq L h| ≤ ρ * τ + τ ^ 2 / 2 := by
  have hb := abs_matrixPlaq_sub_le L g h
  have hw0 := frobNorm_nonneg (h.1.1 - 1)
  have ht0 := frobNorm_nonneg (g.1.1 - h.1.1)
  have h1 : frobNorm (h.1.1 - 1) * frobNorm (g.1.1 - h.1.1) ≤ ρ * τ :=
    mul_le_mul hρ hτ ht0 (hw0.trans hρ)
  have h2 : frobNorm (g.1.1 - h.1.1) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht0 hτ 2
  linarith

/-! ## Section 3. One plaquette, one path, one pair of paths, at two fields -/

/-- A plaquette of two fields whose links are within `δ`, the plaquette of the second within
    `ρ` of the unit. -/
theorem abs_matrixPlaq_plaquette_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (U U' : Link4D N → carrierRange L) {δ ρ : ℝ}
    (hδ : ∀ e : Link4D N, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (p : Plaquette4D N)
    (hρ : frobNorm ((plaquetteHolonomy4D U' p).1.1 - 1) ≤ ρ) :
    |matrixPlaq L (plaquetteHolonomy4D U p) - matrixPlaq L (plaquetteHolonomy4D U' p)| ≤
      ρ * (4 * δ) + (4 * δ) ^ 2 / 2 :=
  abs_matrixPlaq_sub_le_of_le L _ _ hρ (frobNorm_plaquetteHolonomy4D_sub_le L U U' hδ p)

/-- A stapled path of two fields against one element `v`, the path of the second aligned with
    `v` within `ρ`. -/
theorem abs_matrixPlaq_aligned_path_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ ρ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L)
    (hρ : frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹ * v).1.1 - 1) ≤ ρ) :
    |matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
        matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)| ≤
      ρ * (10 * δ) + (10 * δ) ^ 2 / 2 := by
  refine abs_matrixPlaq_sub_le_of_le L _ _ hρ ?_
  have h1 := frobNorm_range_mul_sub_le L (stapledPathHolonomy U ℓ η σ)⁻¹
    (stapledPathHolonomy U' ℓ η σ)⁻¹ v v
  rw [frobNorm_range_inv_sub_inv, sub_self, frobNorm_zero, add_zero] at h1
  exact h1.trans (frobNorm_stapledPathHolonomy_sub_le L U U' hδ0 hδ ℓ η σ)

/-- A pair of stapled paths of two fields, the pair of the second within `ρ` of the unit. -/
theorem abs_matrixPlaq_pair_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ ρ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool)
    (σ' : Equiv.Perm (Fin 4))
    (hρ : frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹ *
      stapledPathHolonomy U' ℓ η' σ').1.1 - 1) ≤ ρ) :
    |matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ') -
        matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * stapledPathHolonomy U' ℓ η' σ')| ≤
      ρ * (20 * δ) + (20 * δ) ^ 2 / 2 := by
  refine abs_matrixPlaq_sub_le_of_le L _ _ hρ ?_
  have h1 := frobNorm_range_mul_sub_le L (stapledPathHolonomy U ℓ η σ)⁻¹
    (stapledPathHolonomy U' ℓ η σ)⁻¹ (stapledPathHolonomy U ℓ η' σ')
    (stapledPathHolonomy U' ℓ η' σ')
  rw [frobNorm_range_inv_sub_inv] at h1
  have h2 := frobNorm_stapledPathHolonomy_sub_le L U U' hδ0 hδ ℓ η σ
  have h3 := frobNorm_stapledPathHolonomy_sub_le L U U' hδ0 hδ ℓ η' σ'
  linarith

/-! ## Section 4. The link action, the mean over the pairs and the radius at two fields -/

/-- **THE LINK ACTION AT TWO FIELDS.** Links within `δ`, the paths of the second field aligned
    with `v` within `ρ`: the link actions at the sharpness `a ≥ 0` are within
    `a (ρ (10 δ) + (10 δ)² / 2)`. -/
theorem abs_stapledLinkAct_sub_le_aligned (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {a δ ρ : ℝ} (ha : 0 ≤ a)
    (hδ0 : 0 ≤ δ) (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (ℓ : Link4D Nc) (v : carrierRange L)
    (hρ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹ * v).1.1 - 1) ≤ ρ) :
    |stapledLinkAct (matrixPlaq L) a U ℓ v - stapledLinkAct (matrixPlaq L) a U' ℓ v| ≤
      a * (ρ * (10 * δ) + (10 * δ) ^ 2 / 2) := by
  have h := abs_sum2_sub_le (faceOffsets4D ℓ.2) (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun η σ ↦ matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
    (fun η σ ↦ matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v))
    (fun η hη σ _ ↦ abs_matrixPlaq_aligned_path_sub_le L U U' hδ0 hδ ℓ η σ v (hρ η hη σ))
  rw [card_faceOffsets4D, card_perm_fin_four] at h
  push_cast at h
  rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 192))]
  have h2 := mul_le_mul_of_nonneg_left h (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 192))
  refine h2.trans_eq ?_
  ring

/-- **THE MEAN OVER THE PAIRS OF THE PATHS AT TWO FIELDS.** Links within `δ`, every pair of
    paths of the second field within `ρ` of the unit: the means are within
    `ρ (20 δ) + (20 δ)² / 2`. -/
theorem abs_pathPairMean_sub_le_aligned (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ ρ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (ℓ : Link4D Nc)
    (hρ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4), ∀ η' ∈ faceOffsets4D ℓ.2,
      ∀ σ' : Equiv.Perm (Fin 4),
        frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹ *
          stapledPathHolonomy U' ℓ η' σ').1.1 - 1) ≤ ρ) :
    |pathPairMean (matrixPlaq L) U ℓ - pathPairMean (matrixPlaq L) U' ℓ| ≤
      ρ * (20 * δ) + (20 * δ) ^ 2 / 2 := by
  have h := abs_sum4_sub_le (faceOffsets4D ℓ.2) (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun η σ η' σ' ↦ matrixPlaq L
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ'))
    (fun η σ η' σ' ↦ matrixPlaq L
      ((stapledPathHolonomy U' ℓ η σ)⁻¹ * stapledPathHolonomy U' ℓ η' σ'))
    (fun η hη σ _ η' hη' σ' _ ↦
      abs_matrixPlaq_pair_sub_le L U U' hδ0 hδ ℓ η σ η' σ' (hρ η hη σ η' hη' σ'))
  rw [card_faceOffsets4D, card_perm_fin_four] at h
  push_cast at h
  unfold pathPairMean
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192 ^ 2)]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 192 ^ 2)
  refine h2.trans_eq ?_
  ring

/-- **THE RADIUS OF THE PATHS AT TWO FIELDS.** Under the hypotheses of the mean over the pairs
    and a mean of the second field at least `1`: the radii are within
    `ρ (20 δ) + (20 δ)² / 2`. -/
theorem abs_rangePathRadius_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ ρ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (ℓ : Link4D Nc)
    (hρ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4), ∀ η' ∈ faceOffsets4D ℓ.2,
      ∀ σ' : Equiv.Perm (Fin 4),
        frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹ *
          stapledPathHolonomy U' ℓ η' σ').1.1 - 1) ≤ ρ)
    (hM : 1 ≤ pathPairMean (matrixPlaq L) U' ℓ) :
    |rangePathRadius L U ℓ - rangePathRadius L U' ℓ| ≤ ρ * (20 * δ) + (20 * δ) ^ 2 / 2 := by
  unfold rangePathRadius
  have h := abs_sqrt_sub_sqrt_le (a := pathPairMean (matrixPlaq L) U ℓ / 2)
    (b := pathPairMean (matrixPlaq L) U' ℓ / 2) (by linarith)
  have hM' := abs_pathPairMean_sub_le_aligned L U U' hδ0 hδ ℓ hρ
  have e : |pathPairMean (matrixPlaq L) U ℓ / 2 - pathPairMean (matrixPlaq L) U' ℓ / 2| =
      |pathPairMean (matrixPlaq L) U ℓ - pathPairMean (matrixPlaq L) U' ℓ| / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [e] at h
  linarith

/-! ## Section 5. Wilson's action at two fields that agree off a region -/

/-- The number of the plaquettes of the collar of a region. -/
def collarPlaqCount {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) : ℕ :=
  (Finset.univ.filter fun p : Plaquette4D Nf ↦
    fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ).card

/-- **WILSON'S ACTION AT TWO FIELDS THAT AGREE OFF A REGION.** Links within `δ`, the plaquettes
    of the collar of the second field within `ρ` of the unit: Wilson's actions at the coupling
    one are within the number of the plaquettes of the collar times
    `ρ (4 δ) + (4 δ)² / 2`. -/
theorem abs_wilsonAction4D_sub_le_collar (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U U' : Link4D Nf → carrierRange L) {δ ρ : ℝ}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U e = U' e)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (hρ : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D U' p).1.1 - 1) ≤ ρ) :
    |wilsonAction4D (matrixPlaq L) 1 U - wilsonAction4D (matrixPlaq L) 1 U'| ≤
      (collarPlaqCount hNf Λ : ℝ) * (ρ * (4 * δ) + (4 * δ) ^ 2 / 2) := by
  unfold wilsonAction4D collarPlaqCount
  rw [one_mul, one_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p : Plaquette4D Nf,
      |matrixPlaq L (plaquetteHolonomy4D U p) - matrixPlaq L (plaquetteHolonomy4D U' p)| ≤
        if fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ then
          ρ * (4 * δ) + (4 * δ) ^ 2 / 2 else 0 := by
    intro p
    by_cases hp : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ
    · rw [ite_eq_left hp]
      exact abs_matrixPlaq_plaquette_sub_le L U U' hδ p (hρ p hp)
    · rw [ite_eq_right hp, plaquetteHolonomy4D_congr_off_region hNf Λ hU hp, sub_self, abs_zero]
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
  refine (Finset.sum_filter
    (fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ)
    (fun _ ↦ ρ * (4 * δ) + (4 * δ) ^ 2 / 2)).symm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 6. The force of a background -/

/-- The constant of the first order of the force of a background on the classical part. -/
def forceConst (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker r_plaq r_align : ℝ) : ℝ :=
  3 / 2 * Real.sqrt (blockFibreLieDim L : ℝ) *
    (8 * (collarPlaqCount hNf Λ : ℝ) * r_plaq +
      180 * a_ker * ((regActiveCoarseLinks Nc Λ).card : ℝ) * r_align)

/-- The constant of the second order. -/
def forceQuad (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ) : ℝ :=
  9 / 4 * (blockFibreLieDim L : ℝ) *
    (8 * (collarPlaqCount hNf Λ : ℝ) + 450 * a_ker * ((regActiveCoarseLinks Nc Λ).card : ℝ))

theorem forceConst_nonneg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {a_ker r_plaq r_align : ℝ} (ha : 0 ≤ a_ker) (hp : 0 ≤ r_plaq) (hal : 0 ≤ r_align) :
    0 ≤ forceConst L hNf Λ a_ker r_plaq r_align := by
  unfold forceConst
  have h1 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have h2 : (0 : ℝ) ≤ (collarPlaqCount hNf Λ : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((regActiveCoarseLinks Nc Λ).card : ℝ) := Nat.cast_nonneg _
  positivity

theorem forceQuad_nonneg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {a_ker : ℝ} (ha : 0 ≤ a_ker) : 0 ≤ forceQuad L hNf Λ a_ker := by
  unfold forceQuad
  have h1 : (0 : ℝ) ≤ (blockFibreLieDim L : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (collarPlaqCount hNf Λ : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((regActiveCoarseLinks Nc Λ).card : ℝ) := Nat.cast_nonneg _
  positivity

/-- **THE LINKS OF THE CHART FIELD AGAINST THE BACKGROUND, BY THE ROOT OF THE SUM OF THE
    SQUARES.** On the box of the radius `r` with `sqrt m r ≤ 1 / 10` every link of the fine
    field of the regional chart is within `3 / 2 (sqrt m |x|)` of the link of the background,
    `|x|` the root of the sum of the squares of the chart coordinates. -/
theorem frobNorm_regChartField_sub_le_sqrt (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (e : Link4D Nf) :
    frobNorm ((regChartField L hNf Λ W_bg W_out x e).1.1 -
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1) ≤
      3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * Real.sqrt (∑ i, (x i) ^ 2)) := by
  have hxe : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦
    abs_le.mpr ((embedRegChartVec_laws L hNf Λ).2.2.2.1 hr0 x hx j)
  have hξ := norm_blockFibreEuclField_le L Nc Nf (embedRegChartVec L hNf Λ x) hr0 hxe e
  have hN0 : 0 ≤ Real.sqrt (∑ i, (x i) ^ 2) := Real.sqrt_nonneg _
  have hxN : ∀ i, x i ∈ Set.Icc (-Real.sqrt (∑ i, (x i) ^ 2))
      (Real.sqrt (∑ i, (x i) ^ 2)) := fun i ↦
    abs_le.mp (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i ↦ (x i) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)))
  have hxeN : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ Real.sqrt (∑ i, (x i) ^ 2) := fun j ↦
    abs_le.mpr ((embedRegChartVec_laws L hNf Λ).2.2.2.1 hN0 x hxN j)
  have hξN := norm_blockFibreEuclField_le L Nc Nf (embedRegChartVec L hNf Λ x) hN0 hxeN e
  have hmat : ((regChartField L hNf Λ W_bg W_out x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 *
        ((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e)).1.1 - 1) := by
    change (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 *
        (expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e)).1.1 -
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 = _
    rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hmat, frobNorm_unitary_mul L.repDim
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1]
  have h1 := expEucl_sub_one_le (carrierRange L) (isClosed_carrierRange L) (hξ.trans hr)
  linarith

/-- **THE FORCE OF A BACKGROUND ON THE CLASSICAL PART.** A region, a background whose
    plaquettes of the collar are within `2 r_plaq` of the unit, a coarse field whose active
    links have their stapled paths aligned within `2 r_align ≤ 1 / 2`, a sharpness
    `a_ker ≥ 0`, the box of the radius `r` with `sqrt m r ≤ 1 / 10`: the classical part of the
    fine field of the chart is within `G |x| + C |x|²` of its value at the background, with
    `G = forceConst` (of the first degree in `r_plaq`, `r_align`), `C = forceQuad` and `|x|`
    the root of the sum of the squares of the chart coordinates. -/
theorem abs_classicalField_chart_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {a_ker r r_plaq r_align : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (ha : 0 ≤ a_ker) (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (hralign : 0 ≤ r_align) (hral4 : r_align ≤ 1 / 4)
    (hplaq : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * r_plaq)
    (halign : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |classicalField L Λ a_ker V (regChartField L hNf Λ W_bg W_out x) -
        classicalField L Λ a_ker V (regChartField L hNf Λ W_bg W_out 0)| ≤
      forceConst L hNf Λ a_ker r_plaq r_align * Real.sqrt (∑ i, (x i) ^ 2) +
        forceQuad L hNf Λ a_ker * ∑ i, (x i) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hm0 : (0 : ℝ) ≤ (blockFibreLieDim L : ℝ) := Nat.cast_nonneg _
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hsqsq : Real.sqrt (blockFibreLieDim L : ℝ) ^ 2 = (blockFibreLieDim L : ℝ) :=
    Real.sq_sqrt hm0
  have hN0 : 0 ≤ Real.sqrt (∑ i, (x i) ^ 2) := Real.sqrt_nonneg _
  have hNN : Real.sqrt (∑ i, (x i) ^ 2) ^ 2 = ∑ i, (x i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [regChartField_zero]
  have hδ : ∀ e : Link4D Nf,
      frobNorm ((regChartField L hNf Λ W_bg W_out x e).1.1 -
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1) ≤
      3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * Real.sqrt (∑ i, (x i) ^ 2)) :=
    fun e ↦ frobNorm_regChartField_sub_le_sqrt L hNf Λ W_bg W_out hr0 hr x hx e
  have hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      regChartField L hNf Λ W_bg W_out x e =
        nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e := fun e he ↦
    ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) x e he).2
  have hδ0 : 0 ≤ 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
      Real.sqrt (∑ i, (x i) ^ 2)) := by positivity
  have hpair : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4), ∀ η' ∈ faceOffsets4D ℓ.2, ∀ σ' : Equiv.Perm (Fin 4),
        frobNorm (((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
          stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η' σ').1.1 - 1) ≤
          4 * r_align := by
    intro ℓ hℓ η hη σ η' hη' σ'
    have hg : (stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η' σ' =
        ((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
            carrierOnto L (V ℓ)) *
          ((stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η' σ')⁻¹ *
              carrierOnto L (V ℓ))⁻¹ := by
      group
    rw [hg]
    have h := frobNorm_mul_inv_sub_one_le L
      ((stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ))
      ((stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η' σ')⁻¹ *
          carrierOnto L (V ℓ))
    linarith [halign ℓ hℓ η hη σ, halign ℓ hℓ η' hη' σ']
  have hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ := by
    intro ℓ hℓ
    have h := pathPairMean_ge_of_aligned L
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
      (carrierOnto L (V ℓ)) (halign ℓ hℓ)
    have hr2 : r_align ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg hralign (sub_nonneg.mpr hral4)]
    linarith
  have hW := abs_wilsonAction4D_sub_le_collar L hNf Λ (regChartField L hNf Λ W_bg W_out x)
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) hU hδ hplaq
  have hlink : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      |(stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
            (carrierOnto L (V ℓ)) -
          2 * a_ker * rangePathRadius L (regChartField L hNf Λ W_bg W_out x) ℓ) -
        (stapledLinkAct (matrixPlaq L) a_ker
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
            (carrierOnto L (V ℓ)) -
          2 * a_ker * rangePathRadius L
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ)| ≤
        a_ker * (2 * r_align * (10 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) +
            (10 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) ^ 2 / 2) +
          2 * a_ker * (4 * r_align * (20 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) +
            (20 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) ^ 2 / 2) := by
    intro ℓ hℓ
    have hA := abs_stapledLinkAct_sub_le_aligned L (regChartField L hNf Λ W_bg W_out x)
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ha hδ0 hδ ℓ
      (carrierOnto L (V ℓ)) (halign ℓ hℓ)
    have hR := abs_rangePathRadius_sub_le L (regChartField L hNf Λ W_bg W_out x)
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) hδ0 hδ ℓ (hpair ℓ hℓ)
      (hbg ℓ hℓ)
    have hR2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ 2 * a_ker)
    have hA' := abs_le.mp hA
    have hRabs : |2 * a_ker * rangePathRadius L (regChartField L hNf Λ W_bg W_out x) ℓ -
        2 * a_ker * rangePathRadius L
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ| ≤
        2 * a_ker * (4 * r_align * (20 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) +
            (20 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) *
              Real.sqrt (∑ i, (x i) ^ 2)))) ^ 2 / 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a_ker)]
      exact hR2
    have hR' := abs_le.mp hRabs
    rw [abs_le]
    constructor <;> linarith [hA'.1, hA'.2, hR'.1, hR'.2]
  have hsum := abs_sum_sub_sum_le (regActiveCoarseLinks Nc Λ)
    (fun ℓ ↦ stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
        (carrierOnto L (V ℓ)) -
      2 * a_ker * rangePathRadius L (regChartField L hNf Λ W_bg W_out x) ℓ)
    (fun ℓ ↦ stapledLinkAct (matrixPlaq L) a_ker
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
        (carrierOnto L (V ℓ)) -
      2 * a_ker * rangePathRadius L
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ) hlink
  unfold classicalField forceConst forceQuad
  have hW' := abs_le.mp hW
  have hsum' := abs_le.mp hsum
  have hc1 : (0 : ℝ) ≤ (collarPlaqCount hNf Λ : ℝ) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ ((regActiveCoarseLinks Nc Λ).card : ℝ) := Nat.cast_nonneg _
  generalize Real.sqrt (∑ i, (x i) ^ 2) = N at hN0 hNN hδ0 hW' hsum' ⊢
  generalize Real.sqrt (blockFibreLieDim L : ℝ) = q at hsq0 hsqsq hδ0 hW' hsum' ⊢
  rw [← hNN, ← hsqsq]
  rw [abs_le]
  constructor <;> linarith [hW'.1, hW'.2, hsum'.1, hsum'.2]

/-! ## Section 7. The classical point of minimum is near zero -/

/-- **THE FORCE OF A BACKGROUND ON THE CLASSICAL CHAIN.** Under the hypotheses of
    `abs_classicalField_chart_sub_le` at the region of a punctured ring group:
    `w 0 - w z ≤ G |z| + C |z|²` on the box, `w` the centred classical part of the chain. -/
theorem classicalChain_zero_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) {a_ker r r_plaq r_align : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) (ha : 0 ≤ a_ker) (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (hralign : 0 ≤ r_align) (hral4 : r_align ≤ 1 / 4)
    (hplaq : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in n H) →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf
          (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) p).1.1 - 1) ≤ 2 * r_plaq)
    (halign : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (-r) r) :
    classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V 0 -
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z ≤
      forceConst L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker r_plaq r_align *
          Real.sqrt (∑ i, (z i) ^ 2) +
        forceQuad L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker * ∑ i, (z i) ^ 2 := by
  have h := abs_classicalField_chart_sub_le L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
    V ha hr0 hr hralign hral4 hplaq halign
    (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) (fun i ↦ hz _)
  have hsum : ∑ i, (z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) ^ 2 =
      ∑ j, (z j) ^ 2 :=
    Equiv.sum_comp (puncturedChartEquivFlatDim L hNf z₀ r_in n H) (fun j ↦ (z j) ^ 2)
  rw [hsum] at h
  rw [classicalChain_zero, classicalChain_eq_classicalField]
  have h' := abs_le.mp h
  linarith [h'.1, h'.2]

/-- **THE CLASSICAL POINT OF MINIMUM IS WITHIN `4 G / κ₀` OF ZERO.** Under the law of the
    radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the hypotheses of root 1988 on
    the background and one coarse field aligned with it, the centred classical part of the
    chain has a point of the box from which it grows like `κ₀ / 4` times the square of the
    distance, `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`, and every coordinate of that point
    is at most `4 G / κ₀` in size, `G = forceConst` at the radii of the collar and of the
    alignment. -/
theorem classical_minimum_near_zero (L : IsCompactConnectedSimpleLieGroup G)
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
        ∃ xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, xs i ∈ Set.Icc (-r_sf) r_sf) ∧
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs +
                sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - xs i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) ∧
          ∀ i, |xs i| ≤
            4 * forceConst L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
              (sharpNonTreeCoercivityConst a_ker / 8) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hdisp⟩ :=
    classicalMinimiserDisplacement_of_radiusLaw L hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmc⟩ := midConvexOn_classicalChain L hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hκ₀ : 0 < sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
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
  have hr10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 := by
    have h := hrm_le.trans ((min_le_left _ _).trans hra_le)
    linarith
  have hgap : annulusCleanCrossConst L a_ker 1 * ((1 : ℝ) - (1 : ℝ)⁻¹) <
      sharpNonTreeCoercivityConst a_ker / 8 / 2 := by
    rw [inv_one, sub_self, mul_zero]
    linarith
  obtain ⟨-, y, -, hy, -, hgy, -⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V
    ha_pos ha_max hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap hcollar_cap
    hplaq_col halign halign (fun _ _ ↦ rfl) 1 le_rfl hgap
  have hW := hmc hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hrsf_pos hrplaq hralign
    (hrm_le.trans (min_le_right _ _)) hr_cap hcollar_cap hplaq_col halign
  refine ⟨y, hy, hgy, fun i ↦ ?_⟩
  exact abs_le_of_growth_and_force hW hκ₀ (by linarith) hrsf_pos.le
    (forceConst_nonneg L hNf _ ha_pos.le hrplaq hralign)
    (forceQuad_nonneg L hNf _ ha_pos.le) hy hgy
    (fun z hz ↦ classicalChain_zero_sub_le L hNf z₀ r_in (n + 1) H W_bg W_out V ha_pos.le
      hrsf_pos.le hr10 hralign hral4 hplaq_col halign z hz) i

/-! ## Section 8. Every coarse field aligned with a clean background has an exact frame -/

/-- **EVERY COARSE FIELD ALIGNED WITH A CLEAN BACKGROUND HAS AN EXACT FRAME NEAR IT.** Under the
    law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured ring
    group with a clean collar at a background `W_bg` with the radii `r_plaq`, `r_align` on the
    box of the radius `r_sf`, a coarse field `V` aligned with it, and a radius `r'` with
    `4 G / κ₀ ≤ r' < r_sf` (`G = forceConst` at `r_plaq`, `r_align`,
    `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`): there is a point `xs` with coordinates of
    size at most `r'` such that at the background moved to `xs`, on every box of a radius
    `r_s` that the hypotheses of root 1988 admit with the radii `r_plaq + 3 (sqrt m r')` and
    `r_align + 15 / 2 (sqrt m r')`, the centred classical part of the chain is midpoint convex
    with the modulus `κ₀`, has a local point of minimum at zero, and grows from zero like
    `κ₀ / 4` times the square of the distance. -/
theorem exists_exactFrame (L : IsCompactConnectedSimpleLieGroup G)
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
        (V : Link4D Nc → G),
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
        4 * forceConst L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
          (sharpNonTreeCoercivityConst a_ker / 8) ≤ r' →
        r' < r_sf →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        ∃ xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |xs i| ≤ r') ∧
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
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hnear⟩ := classical_minimum_near_zero L hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum L hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign hr'ge hr'lt hr_cap' hcollar_cap'
  have hκ₀ : 0 < sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
  have hr'0 : 0 ≤ r' :=
    (div_nonneg (mul_nonneg (by norm_num)
      (forceConst_nonneg L hNf _ ha_pos.le hrplaq hralign)) hκ₀.le).trans hr'ge
  obtain ⟨xs, -, hgrow, hxs⟩ := hnear hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hrsf_pos
    hrplaq hralign (hrm_sf.trans (min_le_left _ _)) hr_cap hcollar_cap hplaq_col halign
  have hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z := by
    intro z hz
    have h := hgrow z hz
    have h0 : 0 ≤ sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - xs i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  exact ⟨xs, fun i ↦ (hxs i).trans hr'ge,
    hframe hNf z₀ r_in n H W_bg W_out V xs ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hr_cap' hcollar_cap'
      hplaq_col halign (fun i ↦ (hxs i).trans hr'ge) hmin⟩

end Carrier

end

end Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
