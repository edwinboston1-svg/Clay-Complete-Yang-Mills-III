/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
import Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
/-!
# The supremum of the defect at a frame of the classical chain, and three families of a stencil

Namespace
`Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`famDefect` and the hypotheses `hsup`, `hΦm`, `hΦ₀`, `hΦp` of the law in the dial (root 2066);
`regPotentialFam` (root 2116); `abs_famDefect_regPotentialFam_le_on_dial_box`, `dialSupConst`,
`isLocalMin_classicalChart_of_classicalChain` (root 2141); `classicalChain` (root 2115);
`pathPairMean_ge_of_aligned` (root 2113); the continuity of the chart potential at every
sharpness and coupling (`nonTreeIn_regInChartSet_integral_eq_boxProbExpect`, root 903).

## What it proves

1. `isLocalMin_zero_of_growth_on_box`: a function that grows from zero on a box like `c ≥ 0`
   times the square of the distance has a local point of minimum at zero (the form in which
   roots 2127 and 2150 hold the frame of the first coarse field of a stencil).
2. `hsup_of_three`: three bounds of the centred dilation defects of three families on the boxes
   of the dials, with constants `Km`, `K0`, `Kp`, give the hypothesis `hsup` of root 2066 with
   the constant `max Km (max K0 Kp)`.
3. `continuous_regPotentialFam`: the regional chart potential in the dial is continuous at
   every dial, for every group, region, background and coarse field.
4. `one_le_pathPairMean_of_aligned`: a background aligned within `2 r`, `0 ≤ r ≤ 1 / 4`, with
   the coarse value of a link has the mean over the pairs of the paths of the link at least one.
5. `dialSupConst_nonneg`, `abs_famDefect_le_on_dial_box_of_chain_frame`: for a group with the
   law of the bracket and a punctured ring group, a background aligned within `2 r_al`,
   `r_al ≤ 1 / 4`, at which the centred classical part of the chain has a local point of
   minimum at zero, has `|famDefect (regPotentialFam ..) κ μ x| ≤ (μ - 1) dialSupConst` on the
   boxes of every dial `κ ≥ κ₀`.

## The fields it works towards

The hypothesis `hsup` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` and its two variants
(root 2066) for the three families of a stencil of coarse fields at their exact frames:
statement 5 at each frame (the local points of minimum of `stencil_exactFrame_sharp`, root
2150, and statement 1 at the first frame; the alignment of a moved background by
`movedBg_aligned_le`, root 2121), then statement 2. Statement 3 gives the three hypotheses of
continuity of the same theorems.

## Domain of the theorems

Statements 1, 2: every dimension. Statements 3, 4: every compact connected simple Lie group in
its carrier. Statement 5: groups with `DialBracketLaw` (SU(2): `su2_dialBracketLaw`), punctured
ring groups, `a_ker ≥ 0`, `a_ker κ₀ ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D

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
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D

/-! ## Section 1. A local point of minimum from the growth on a box, and a family of three -/

/-- A function that grows from zero on the box `[-r, r] ^ D`, `r > 0`, like `c ≥ 0` times the
    square of the distance has a local point of minimum at zero. -/
theorem isLocalMin_zero_of_growth_on_box {D : ℕ} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {W : (Fin D → ℝ) → ℝ}
    (h : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc (-r) r) →
      W 0 + c * ∑ i, (z i - (0 : Fin D → ℝ) i) ^ 2 ≤ W z) :
    IsLocalMin W 0 := by
  have hpi : Set.pi Set.univ (fun _ : Fin D ↦ Set.Icc (-r) r) ∈ 𝓝 (0 : Fin D → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦
      Icc_mem_nhds (by rw [Pi.zero_apply]; linarith only [hr]) (by rw [Pi.zero_apply]; exact hr)
  change ∀ᶠ z in 𝓝 (0 : Fin D → ℝ), W 0 ≤ W z
  filter_upwards [hpi] with z hz
  have h1 := h z fun i ↦ hz i (Set.mem_univ i)
  have h0 : 0 ≤ c * ∑ i, (z i - (0 : Fin D → ℝ) i) ^ 2 :=
    mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith only [h1, h0]

/-- **THE HYPOTHESIS `hsup` OF THE LAW IN THE DIAL FOR THREE FAMILIES, FROM ONE BOUND FOR EACH.**
    Three bounds of the centred dilation defects on the boxes of the dials, with three
    constants, give the three bounds with the greatest of the constants: the hypothesis `hsup`
    of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). -/
theorem hsup_of_three {D : ℕ} {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} {κ₀ μ₀ R Km K0 Kp : ℝ}
    (hm : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * Km)
    (h0 : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φ₀ κ μ x| ≤ (μ - 1) * K0)
    (hp : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φp κ μ x| ≤ (μ - 1) * Kp) (κ₁ : ℝ) :
    ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * max Km (max K0 Kp) ∧
          |famDefect Φ₀ κ μ x| ≤ (μ - 1) * max Km (max K0 Kp) ∧
          |famDefect Φp κ μ x| ≤ (μ - 1) * max Km (max K0 Kp) := by
  intro κ μ hκ hμ hμ' _ x hx
  have hμ1 : 0 ≤ μ - 1 := by linarith only [hμ]
  exact ⟨(hm κ μ hκ hμ hμ' x hx).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ1),
    (h0 κ μ hκ hμ hμ' x hx).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hμ1),
    (hp κ μ hκ hμ hμ' x hx).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hμ1)⟩

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The family is continuous; the pair means of an aligned background -/

/-- **THE REGIONAL CHART POTENTIAL IN THE DIAL IS CONTINUOUS AT EVERY DIAL**: the hypotheses
    `hΦm`, `hΦ₀`, `hΦp` of the law in the dial of root 2066 for `regPotentialFam`. -/
theorem continuous_regPotentialFam (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (k : ℝ) :
    Continuous (regPotentialFam L hNf Λ a_ker W_bg W_out V k) := by
  have hρ : 0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    haarChartRadius_pos (carrierRange L) (isClosed_carrierRange L)
  have hs : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hden : 0 < 2 * (Real.sqrt (blockFibreLieDim L : ℝ) + 1) := by linarith only [hs]
  have hr : 0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) /
      (2 * (Real.sqrt (blockFibreLieDim L : ℝ) + 1)) := div_pos hρ hden
  have hlt : Real.sqrt (blockFibreLieDim L : ℝ) *
      (haarChartRadius (carrierRange L) (isClosed_carrierRange L) /
        (2 * (Real.sqrt (blockFibreLieDim L : ℝ) + 1))) <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    have h1 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) *
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) := mul_nonneg hs hρ.le
    linarith only [h1, hρ]
  obtain ⟨-, -, hc, -⟩ := nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ
    (a_ker * k) k W_bg hr hlt V W_out
  exact hc

/-- A background aligned within `2 r` with the coarse value of a link, `0 ≤ r ≤ 1 / 4`, has the
    mean over the pairs of the paths of that link at least one. -/
theorem one_le_pathPairMean_of_aligned (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1) ≤ 2 * r) :
    1 ≤ pathPairMean (matrixPlaq L) U ℓ := by
  have h1 := pathPairMean_ge_of_aligned L U ℓ v h
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hr2 : r ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  linarith only [h1, hd2, hr2]

/-! ## Section 3. The supremum of the defect at a frame of the classical chain -/

/-- The constant of the supremum is not negative. -/
theorem dialSupConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) {a_ker Cb κ₀ T c₀ : ℝ}
    (ha : 0 ≤ a_ker) (hCb : 0 ≤ Cb) (hT : 0 ≤ T) (hc₀ : 0 < c₀) :
    0 ≤ dialSupConst L Nc Nf V_bg S VH a_ker Cb κ₀ T c₀ := by
  have h1 := plaqWordSum_nonneg L Nc Nf V_bg
  have h2 := linkWordSum_nonneg L Nc Nf V_bg S VH a_ker
  have h3 := jacFormConst_nonneg (carrierRange L) (isClosed_carrierRange L)
  have hq : 0 ≤ T / Real.sqrt κ₀ := div_nonneg hT (Real.sqrt_nonneg _)
  have hA : 0 ≤ plaqWordSum L Nc Nf V_bg + linkWordSum L Nc Nf V_bg S VH a_ker +
      2 * a_ker * ((S.card : ℝ) * (2 * Real.sqrt (3 * (L.repDim : ℝ)))) :=
    add_nonneg (add_nonneg h1 h2) (mul_nonneg (mul_nonneg zero_le_two ha)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))
  unfold dialSupConst
  refine add_nonneg (add_nonneg (mul_nonneg hA ?_) ?_) ?_
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg T)) hq) (pow_pos hc₀ 3).le
  · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCb) hq) hc₀.le
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) (mul_nonneg zero_le_two (sq_nonneg _))

/-- **THE SUPREMUM OF THE DEFECT AT A FRAME OF THE CLASSICAL CHAIN.** For a group with the law
    of the bracket and a punctured ring group: a background aligned within `2 r_al`,
    `r_al ≤ 1 / 4`, with the coarse field at every active coarse link, at which the centred
    classical part of the chain has a local point of minimum at zero (the conclusion of the
    frames of roots 2123, 2124, 2127 and of root 2150), has the bound of
    `abs_famDefect_regPotentialFam_le_on_dial_box` on the boxes of every dial `κ ≥ κ₀`. -/
theorem abs_famDefect_le_on_dial_box_of_chain_frame (L : IsCompactConnectedSimpleLieGroup G)
    {Cb : ℝ} (hlaw : DialBracketLaw L Cb) (hCb : 0 ≤ Cb)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) {a_ker κ₀ μ₀ R_b c₀ r_al : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (ha : 0 ≤ a_ker) (hκ₀ : 0 < κ₀) (haκ₀ : 1 ≤ a_ker * κ₀) (hμ₀2 : μ₀ ≤ 2) (hRb : 0 < R_b)
    (hc₀ : 0 < c₀) (hc1 : c₀ ≤ 1 / 2016) (hc2 : c₀ ≤ radBall L.repDim)
    (hbox : 8 * (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) ≤ c₀ * Real.sqrt κ₀)
    (hral0 : 0 ≤ r_al) (hral : r_al ≤ 1 / 4)
    (halign : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_al)
    (hloc : IsLocalMin (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V) 0) :
    ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H))
          (-(R_b / Real.sqrt (μ ^ 2 * κ))) (R_b / Real.sqrt (μ ^ 2 * κ)),
        |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out V)
            κ μ x| ≤
          (μ - 1) * dialSupConst L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H)
              W_bg W_out))
            (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
            (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker Cb κ₀
            (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) c₀ :=
  abs_famDefect_regPotentialFam_le_on_dial_box L hlaw hCb hNf (puncturedAnnulus4D z₀ r_in n H)
    W_bg W_out V ha hκ₀ haκ₀ hμ₀2 hRb hc₀ hc1 hc2 hbox
    (fun ℓ hℓ ↦ one_le_pathPairMean_of_aligned L _ ℓ (carrierOnto L (V ℓ)) hral0 hral
      (halign ℓ hℓ))
    (isLocalMin_classicalChart_of_classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V hloc)

end Carrier

end

end Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
