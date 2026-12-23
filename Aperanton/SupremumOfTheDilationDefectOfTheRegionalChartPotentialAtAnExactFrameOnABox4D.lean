/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
import Aperanton.NormaliserOfSU2InTheDialAndThePartOfPeakOfTheOrderOfTheInverseSharpness4D
import Aperanton.LinkActionOfTheKernelOnTheChartFieldAsTracesOfWordsOnTheComplexifiedChart4D
import Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
import Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The supremum of the dilation defect of the regional chart potential at an exact frame

Namespace
`Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`famDefect` of root 2066 and `regPotentialFam`, `famDefect_regPotentialFam`,
`haarJacobianChartSum_smul_sub` of root 2116; the plaquette term and the link action of the
kernel as traces of words with their dilation defects (roots 2090, 2104); the radius of the
paths as a term of the complexified chart, `radHol`, `realDefect`, `chartPathRadius` (root
2111); the normaliser of SU(2) in the dial (root 2114); the Jacobian term `jacDefect` (root
2105); `classicalChart`, `radiusTerm`, `classicalChain` (roots 2113, 2115);
`re_fderiv_eq_zero_of_isLocalMin` (root 2120).

## What it proves

1. `DialBracketLaw L Cb`, a statement on a group: at a background whose pair mean at a coarse
   link is at least one, the centred difference of the logarithms of the normaliser at the
   sharpnesses `a` and `μ ^ 2 a` is within `(μ - 1) Cb / R` of `2 a` times the dilation
   defect of the radius of the paths less its linear part. `su2_dialBracketLaw`: SU(2) has it
   with `su2BracketConst = 21 + 6 (3 peakLip + 5 peakMix)`.
2. `chartPotential_defect_eq_local_terms`, `famDefect_regPotentialFam_eq_local_terms`: AT A
   FRAME (the linear parts of the plaquette terms, of the link actions and of `2 a_ker` times
   the radii sum to zero at the chart vector) the centred dilation defect of the chart
   potential is minus `κ` times the sum of the defects of the plaquettes, plus the sum over the
   active coarse links of the bracket of the normaliser less `κ` times the defect of the link
   action plus `2 a_ker κ μ (μ - 1)` times the linear part of the radius, minus the change of
   the Jacobian sum: a sum of local terms, with no term of the first degree that carries `κ`.
3. `abs_chartPotential_defect_le`, `abs_famDefect_regPotentialFam_le`: on the box of the radius
   `r`, with `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `R (sqrt m r) ≤ min (1 / 2016) radBall`,
   `μ₀ (sqrt m r) ≤ 1 / 10` and `a_ker κ ≥ 1`, that defect is at most `(μ - 1)` times
   `κ (Bp + Bl + 2 a_ker Brd) + card Cb / R + Bj`: `Bp`, `Bl`, `Brd` the sums of the bounds of
   roots 2090, 2104, 2111, of the order `μ₀ ^ 2 / R ^ 3`, and `Bj` the bound of the Jacobians.
4. `frame_of_isLocalMin_ray`, `frame_regional_of_isLocalMin`: THE FRAME FROM A LOCAL POINT OF
   MINIMUM. If the classical part of the regional chart potential with the radius term has a
   local point of minimum at the centre of the chart, and the pair means of the background at
   the active coarse links are at least one, the linear parts sum to zero at every chart
   vector. `isLocalMin_classicalChart_of_classicalChain`: the local point of minimum of the
   chain coordinates (the conclusion of roots 2123 and 2127) gives it.
5. `abs_famDefect_regPotentialFam_le_on_dial_box`: THE SUPREMUM ON THE BOXES OF A DIAL. With
   `μ₀ ≤ 2`, `R_b > 0`, `0 < c₀ ≤ min (1 / 2016) radBall`, `a_ker κ₀ ≥ 1` and
   `8 sqrt m R_b ≤ c₀ sqrt κ₀`: for every `κ ≥ κ₀` and `1 ≤ μ ≤ μ₀`, on the box of the radius
   `R_b / sqrt (μ ^ 2 κ)`, `|famDefect (regPotentialFam ..) κ μ x| ≤ (μ - 1) dialSupConst`,
   and `dialSupConst` holds no `κ` and no `μ`. `su2_dialSup_group_hypotheses`: SU(2) meets
   the hypotheses on the group with `c₀ = 1 / 2016`.

## The constant at the values its hypotheses force

With `T = sqrt m R_b` and `u₀ = T / sqrt κ₀`,
`dialSupConst = (Sp + Sl + 4 a_ker card sqrt (3 d)) (4 T ^ 2 u₀ / c₀ ^ 3) + card Cb u₀ / c₀ +
2 links jacFormConst u₀ ^ 2`, `Sp` and `Sl` the sums of the constants of the words of the
plaquettes and of the paths. The hypothesis `8 T ≤ c₀ sqrt κ₀` is `u₀ ≤ c₀ / 8`; at
`u₀ = c₀ / 8` the first part is `(Sp + Sl + ..) κ₀ / 128`. For SU(2), `c₀ = 1 / 2016`,
`m = 3`: `R_b ≤ sqrt κ₀ / 27934`. The constant is of the order of the number of the plaquettes
of the lattice times `κ₀`; root 2066 takes a constant of any size in its hypothesis `hsup`
(`(μ₀ - 1) K ≤ 1 / 8` with `μ₀` free).

## The fields it works towards

The hypothesis `hsup` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` and its two variants
(root 2066) for the family `regPotentialFam` at an exact frame: statement 5 is that hypothesis
for one family. Statement 2 is the form of the defects which the hypothesis `hchart` of the same
theorems takes under the box means.

## Domain of the theorems

Compact connected simple Lie groups in their carrier with `DialBracketLaw` (SU(2):
`su2_dialBracketLaw`); every region and every background whose pair means at the active coarse
links are at least one; `a_ker ≥ 0`, `a_ker κ ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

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

/-! ## Section 1. A sum of combinations, and the law of the bracket of a normaliser -/

/-- The absolute value of a combination of four sums is at most the sum of the bounds of the
    combinations of their terms. -/
theorem abs_comb_sum_le {ι : Type*} (s : Finset ι) (a b c l e : ι → ℝ) (m1 m2 m3 t : ℝ)
    (h : ∀ i ∈ s, |a i - m1 * b i + m2 * c i + m3 * l i| ≤ t * e i) :
    |(∑ i ∈ s, a i) - m1 * (∑ i ∈ s, b i) + m2 * (∑ i ∈ s, c i) + m3 * (∑ i ∈ s, l i)| ≤
      t * ∑ i ∈ s, e i := by
  have e1 : (∑ i ∈ s, a i) - m1 * (∑ i ∈ s, b i) + m2 * (∑ i ∈ s, c i) +
      m3 * (∑ i ∈ s, l i) = ∑ i ∈ s, (a i - m1 * b i + m2 * c i + m3 * l i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e1, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LAW OF THE BRACKET OF A NORMALISER IN THE DIAL.** A statement on a group: at a
    background whose pair mean is at least one, a real chart point `x` of the box of the radius
    `r`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `R (sqrt m r) ≤ 1 / 2016` and a sharpness `a ≥ 1`, the
    centred difference of the logarithms of the normaliser of a coarse link at the sharpness
    `a` and the point `μ x` and at the sharpness `μ ^ 2 a` and the point `x` is within
    `(μ - 1) Cb / R` of `2 a` times the dilation defect of the radius of the paths less its
    linear part. -/
def DialBracketLaw (L : IsCompactConnectedSimpleLieGroup G) (Cb : ℝ) : Prop :=
  ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc),
    1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ →
    ∀ {μ μ₀ R r : ℝ}, 1 ≤ μ → μ ≤ μ₀ → 4 * μ₀ ≤ R → 0 ≤ r →
      R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2016 →
      ∀ x : Fin (blockFibreDim L Nc Nf) → ℝ, (∀ j, |x j| ≤ r) → ∀ {a : ℝ}, 1 ≤ a →
        |(Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ) -
              Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
                (blockFibreGroupField L Nc Nf V_bg x) ℓ) -
              (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
                  (blockFibreGroupField L Nc Nf V_bg 0) ℓ) -
                Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
                  (blockFibreGroupField L Nc Nf V_bg 0) ℓ))) -
            2 * a * (realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ x -
              μ * (μ - 1) * (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (x i : ℂ))).re)| ≤
          (μ - 1) * (Cb / R)

/-- The constant of the law of the bracket for SU(2). -/
def su2BracketConst : ℝ := 21 + 6 * (3 * peakLip + 5 * peakMix)

theorem su2BracketConst_nonneg : 0 ≤ su2BracketConst := by
  unfold su2BracketConst
  linarith only [peakLip_nonneg, peakMix_nonneg]

/-- The arithmetic of the bracket: from the identity of the bracket and the bounds of its two
    parts of the lower order. -/
theorem bracket_arith {X Y Ld PD a μ R pL pM s : ℝ} (ha : 1 ≤ a) (hμ : 1 ≤ μ) (hR : 4 ≤ R)
    (hpL : 0 ≤ pL) (hpM : 0 ≤ pM) (hs0 : 0 ≤ s) (hs6 : s ≤ 6 / R) (hs2 : s ≤ 3 / 2)
    (h : X = 2 * a * Y - 3 / 2 * Ld - a⁻¹ * PD)
    (b1 : |Ld| ≤ (μ - 1) * (14 / R))
    (b2 : |PD| ≤ (μ - 1) * s * (3 * pL + 2 * pM + 2 * pM * s)) :
    |X - 2 * a * Y| ≤ (μ - 1) * ((21 + 6 * (3 * pL + 5 * pM)) / R) := by
  have hR0 : 0 < R := by linarith only [hR]
  have hμ0 : 0 ≤ μ - 1 := by linarith only [hμ]
  have ha0 : 0 < a := by linarith only [ha]
  have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hinv0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hT : 3 * pL + 2 * pM + 2 * pM * s ≤ 3 * pL + 5 * pM := by
    have h1 := mul_le_mul_of_nonneg_left hs2 (by linarith only [hpM] : (0 : ℝ) ≤ 2 * pM)
    linarith only [h1]
  have hT0 : 0 ≤ 3 * pL + 2 * pM + 2 * pM * s := by
    have h1 : 0 ≤ 2 * pM * s := mul_nonneg (by linarith only [hpM]) hs0
    linarith only [h1, hpL, hpM]
  have h6 : 0 ≤ 6 / R := div_nonneg (by norm_num) hR0.le
  have hsT : s * (3 * pL + 2 * pM + 2 * pM * s) ≤ 6 / R * (3 * pL + 5 * pM) :=
    mul_le_mul hs6 hT hT0 h6
  have b2' : |PD| ≤ (μ - 1) * (6 / R * (3 * pL + 5 * pM)) := by
    have h1 := mul_le_mul_of_nonneg_left hsT hμ0
    have e : (μ - 1) * s * (3 * pL + 2 * pM + 2 * pM * s) =
        (μ - 1) * (s * (3 * pL + 2 * pM + 2 * pM * s)) := by ring
    linarith only [b2, h1, e]
  have hp : |a⁻¹ * PD| ≤ |PD| := by
    rw [abs_mul, abs_of_nonneg hinv0]
    exact mul_le_of_le_one_left (abs_nonneg _) hinv
  have e : X - 2 * a * Y = -(3 / 2 * Ld) - a⁻¹ * PD := by linarith only [h]
  have e2 : (μ - 1) * ((21 + 6 * (3 * pL + 5 * pM)) / R) =
      3 / 2 * ((μ - 1) * (14 / R)) + (μ - 1) * (6 / R * (3 * pL + 5 * pM)) := by
    field_simp
    ring
  rw [e, e2]
  have t1 := abs_le.mp b1
  have t2 := abs_le.mp (hp.trans b2')
  exact abs_le.mpr ⟨by linarith only [t1.1, t1.2, t2.1, t2.2],
    by linarith only [t1.1, t1.2, t2.1, t2.2]⟩

/-- **SU(2).** The law of the bracket holds for SU(2) with the constant
    `21 + 6 (3 peakLip + 5 peakMix)`: the identity of root 2114 and the bounds of the
    logarithm of the radius along a ray and of the part of the peak. -/
theorem su2_dialBracketLaw :
    DialBracketLaw su2IsCompactConnectedSimpleLieGroup su2BracketConst := by
  intro Nc Nf _ _ V_bg ℓ hbg μ μ₀ R r hμ hμ₀ hR hr0 hbox x hx a ha
  have hd : ((su2IsCompactConnectedSimpleLieGroup.repDim : ℕ) : ℝ) = 2 := by
    change ((2 : ℕ) : ℝ) = 2
    norm_num
  have hR4 : 4 ≤ R := by linarith only [hμ, hμ₀, hR]
  have hR0 : 0 < R := by linarith only [hR4]
  have hbox' : R * (Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r) ≤
      radBall su2IsCompactConnectedSimpleLieGroup.repDim := by
    rw [radBall_su2]
    exact hbox
  have h := su2_dial_log_stapledLinkNorm_chartField_realDefect Nc Nf V_bg ℓ hbg hμ hμ₀ hR hr0
    hbox x hx (lt_of_lt_of_le one_pos ha)
  have b1 := abs_logChartPathRadius_ray_le su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ hbg
    hμ hμ₀ hR hr0 hbox' x hx
  have b2 := abs_su2_peakDial_centred_le Nc Nf V_bg ℓ hbg hμ hμ₀ hR hr0 hbox x hx ha
  have b1' : |Real.log (chartPathRadius su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ
        (μ • x)) -
      Real.log (chartPathRadius su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ x)| ≤
      (μ - 1) * (14 / R) := by
    refine b1.trans_eq ?_
    rw [hd]
    ring
  have hs0 : 0 ≤ 2 * Real.sqrt 6 / R :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hR0.le
  have hs6 : 2 * Real.sqrt 6 / R ≤ 6 / R :=
    div_le_div_of_nonneg_right (by linarith only [sqrt_six_le_three]) hR0.le
  have hs2 : 2 * Real.sqrt 6 / R ≤ 3 / 2 := by
    rw [div_le_iff₀ hR0]
    linarith only [sqrt_six_le_three, hR4]
  unfold su2BracketConst
  exact bracket_arith ha hμ hR4 peakLip_nonneg peakMix_nonneg hs0 hs6 hs2 h b1' b2

/-! ## Section 2. The terms of the chart potential at one background and their bounds -/

/-- The part of the chart potential that the words of the chart field carry at the coupling
    one, at a background of the fine lattice, a set of coarse links and a chart vector of the
    whole lattice: minus Wilson's action, minus the link actions of the links of the set. -/
def fullWords (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (z : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  -wilsonAction4D (matrixPlaq L) 1 (blockFibreGroupField L Nc Nf V_bg z) -
    ∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg z) ℓ (VH ℓ)

/-- The centred difference of the logarithms of the normaliser of a coarse link at the
    sharpness `a` and the point `μ x` and at the sharpness `μ ^ 2 a` and the point `x`. -/
def normBracket (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L) (a μ : ℝ)
    (ℓ : Link4D Nc) (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ) -
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
        (blockFibreGroupField L Nc Nf V_bg x) ℓ) -
      (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg 0) ℓ) -
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
          (blockFibreGroupField L Nc Nf V_bg 0) ℓ))

/-- The sum of the bounds of the dilation defects of the plaquette terms. -/
def plaqDefectBound (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (μ₀ R : ℝ) : ℝ :=
  ∑ p : Plaquette4D Nf, 2 * (traceNorm L.repDim *
    (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
      chartWordBound (plaqLetters L Nc Nf V_bg p))) * μ₀ ^ 2 / R ^ 3

/-- The sum of the bounds of the dilation defects of the link actions of a set of coarse
    links. -/
def linkDefectBound (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker μ₀ R : ℝ) : ℝ :=
  ∑ ℓ ∈ S, (|a_ker| / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    2 * (traceNorm L.repDim * (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
      chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)))) * μ₀ ^ 2 / R ^ 3)

/-- The arithmetic of the defect of the chart potential: the defects of the plaquettes, of the
    link actions and of the radii, the brackets, the Jacobians, and the linear parts, which
    sum to zero at a frame. -/
theorem defect_arith {κ a μ Wμ Wy W0 LinP Aμ Ay A0 LinL SB SE SRD SRL dJ Bp Bl Brd Be Bj : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hP : |Wμ - μ ^ 2 * Wy + (μ ^ 2 - 1) * W0 + μ * (μ - 1) * LinP| ≤ (μ - 1) * Bp)
    (hL : |Aμ - μ ^ 2 * Ay + (μ ^ 2 - 1) * A0 + μ * (μ - 1) * LinL| ≤ (μ - 1) * Bl)
    (hRD : |SRD| ≤ (μ - 1) * Brd) (hE : |SE| ≤ (μ - 1) * Be)
    (hB : SB = SE + 2 * (a * κ) * SRD - 2 * (a * κ) * (μ * (μ - 1)) * SRL)
    (hJ : |dJ| ≤ (μ - 1) * Bj) (hfr : LinP + LinL - 2 * a * SRL = 0) :
    |κ * ((-Wμ - Aμ) - μ ^ 2 * (-Wy - Ay) - (1 - μ ^ 2) * (-W0 - A0)) + SB - dJ| ≤
      (μ - 1) * (κ * (Bp + Bl + 2 * a * Brd) + Be + Bj) := by
  have e : κ * ((-Wμ - Aμ) - μ ^ 2 * (-Wy - Ay) - (1 - μ ^ 2) * (-W0 - A0)) + SB - dJ =
      -(κ * (Wμ - μ ^ 2 * Wy + (μ ^ 2 - 1) * W0 + μ * (μ - 1) * LinP)) -
        κ * (Aμ - μ ^ 2 * Ay + (μ ^ 2 - 1) * A0 + μ * (μ - 1) * LinL) + SE +
        2 * (a * κ) * SRD - dJ := by
    rw [hB]
    linear_combination (κ * μ * (μ - 1)) * hfr
  have hak : 0 ≤ 2 * (a * κ) := by positivity
  have h1 : |κ * (Wμ - μ ^ 2 * Wy + (μ ^ 2 - 1) * W0 + μ * (μ - 1) * LinP)| ≤
      κ * ((μ - 1) * Bp) := by
    rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hP hκ
  have h2 : |κ * (Aμ - μ ^ 2 * Ay + (μ ^ 2 - 1) * A0 + μ * (μ - 1) * LinL)| ≤
      κ * ((μ - 1) * Bl) := by
    rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hL hκ
  have h3 : |2 * (a * κ) * SRD| ≤ 2 * (a * κ) * ((μ - 1) * Brd) := by
    rw [abs_mul, abs_of_nonneg hak]
    exact mul_le_mul_of_nonneg_left hRD hak
  rw [e]
  have t1 := abs_le.mp h1
  have t2 := abs_le.mp h2
  have t3 := abs_le.mp h3
  have t4 := abs_le.mp hE
  have t5 := abs_le.mp hJ
  exact abs_le.mpr
    ⟨by linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2],
      by linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]⟩

/-- **THE CHANGE OF THE JACOBIAN SUM ALONG A RAY.** For a chart vector of the box of the radius
    `r` with `μ₀ (sqrt m r) ≤ 1 / 10` and `1 ≤ μ ≤ μ₀`: at most `(μ - 1)` times the number of
    the links times `jacFormConst (μ₀ (sqrt m r)) (sqrt m r)`. -/
theorem abs_haarJacobianChartSum_smul_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {μ μ₀ r : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hr0 : 0 ≤ r)
    (hjac : μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) (hy : ∀ j, |y j| ≤ r) :
    |haarJacobianChartSum L Nc Nf (μ • y) - haarJacobianChartSum L Nc Nf y| ≤
      (μ - 1) * ((Fintype.card (NonTreeLink4D Nc Nf) : ℝ) *
        (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
          (μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) *
          (Real.sqrt (blockFibreLieDim L : ℝ) * r))) := by
  have hs0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := mul_nonneg (Real.sqrt_nonneg _) hr0
  have hμ0 : 0 ≤ μ := by linarith only [hμ]
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hsl : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      ‖(WithLp.toLp 2 (coordBlockSlice y k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r := fun k ↦ norm_toLp_slice_le y hr0 hy k
  have hsl1 : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      ‖(WithLp.toLp 2 (coordBlockSlice y k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤
        μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := fun k ↦
    (hsl k).trans (le_mul_of_one_le_left hs0 hμ₀1)
  have hslμ : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      ‖μ • (WithLp.toLp 2 (coordBlockSlice y k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤
        μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    exact mul_le_mul hμ₀ (hsl k) (norm_nonneg _) (by linarith only [hμ₀1])
  have hJ := haarJacobianChartSum_smul_sub L Nc Nf μ y (fun k ↦ (hsl1 k).trans hjac)
    (fun k ↦ (hslμ k).trans hjac)
  have hc0 := jacFormConst_nonneg (carrierRange L) (isClosed_carrierRange L)
  have hρ0 : 0 ≤ μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) :=
    mul_nonneg (by linarith only [hμ₀1]) hs0
  have hk : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      |jacDefect (carrierRange L) (isClosed_carrierRange L) 0 μ
        (WithLp.toLp 2 (coordBlockSlice y k))| ≤
        (μ - 1) * (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
          (μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) *
          (Real.sqrt (blockFibreLieDim L : ℝ) * r)) := fun k ↦ by
    have h1 := abs_jacDefect_le (carrierRange L) (isClosed_carrierRange L) hμ hjac
      (c := 0) (x := WithLp.toLp 2 (coordBlockSlice y k))
      (by rw [zero_add]; exact hslμ k) (by rw [zero_add]; exact hsl1 k)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hμ]))
    exact mul_le_mul_of_nonneg_left (hsl k) (mul_nonneg hc0 hρ0)
  rw [hJ, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Section 3. The centred dilation defect of the chart potential at a frame -/

set_option maxHeartbeats 800000 in
-- The statement welds the bounds of five families of terms (plaquettes, link actions, radii,
-- brackets of the normalisers, Jacobians); its elaboration exceeds the default limit.
/-- **THE DILATION DEFECT OF THE CHART POTENTIAL AT ONE BACKGROUND.** For a group with the law
    of the bracket, a background whose pair means at the links of a set `S` are at least one,
    a chart vector `y` of the box of the radius `r`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` with
    `R (sqrt m r)` at most `1 / 20`, `1 / 2016` and `radBall`, `μ₀ (sqrt m r) ≤ 1 / 10`,
    `a_ker κ ≥ 1`: if the linear parts of the plaquette terms, of the link actions and of
    `2 a_ker` times the radii at the centre of the chart sum to zero at `y` (a frame), then
    `κ` times the centred dilation defect of the words, plus the brackets of the normalisers
    of `S` at the sharpness `a_ker κ`, minus the change of the Jacobian sum along the ray, is at
    most `(μ - 1)` times `κ` times the bounds of the words and the radii (of the order
    `μ₀ ^ 2 / R ^ 3`), plus `Cb / R` for each link of `S`, plus the bound of the Jacobians. -/
theorem abs_chartPotential_defect_le (L : IsCompactConnectedSimpleLieGroup G) {Cb : ℝ}
    (hlaw : DialBracketLaw L Cb) (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L) (S : Finset (Link4D Nc))
    (VH : Link4D Nc → carrierRange L) {a_ker κ μ μ₀ R r : ℝ}
    (ha : 0 ≤ a_ker) (hκ : 0 ≤ κ) (haκ : 1 ≤ a_ker * κ)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2)
    (hRb : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2016)
    (hRrad : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ radBall L.repDim)
    (hjac : μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10)
    (hbg : ∀ ℓ ∈ S, 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) (hy : ∀ j, |y j| ≤ r)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V_bg p y) +
        (∑ ℓ ∈ S, linkActLinear L Nc Nf V_bg a_ker ℓ (VH ℓ) y) -
        2 * a_ker * (∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) = 0) :
    |κ * (fullWords L Nc Nf V_bg S VH a_ker (μ • y) -
          μ ^ 2 * fullWords L Nc Nf V_bg S VH a_ker y -
          (1 - μ ^ 2) * fullWords L Nc Nf V_bg S VH a_ker 0) +
        (∑ ℓ ∈ S, normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y) -
        (haarJacobianChartSum L Nc Nf (μ • y) - haarJacobianChartSum L Nc Nf y)| ≤
      (μ - 1) * (κ * (plaqDefectBound L Nc Nf V_bg μ₀ R +
          linkDefectBound L Nc Nf V_bg S VH a_ker μ₀ R +
          2 * a_ker * (∑ _ℓ ∈ S, 2 * Real.sqrt (3 * (L.repDim : ℝ)) * μ₀ ^ 2 / R ^ 3)) +
        (∑ _ℓ ∈ S, Cb / R) +
        (Fintype.card (NonTreeLink4D Nc Nf) : ℝ) *
          (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
            (μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) *
            (Real.sqrt (blockFibreLieDim L : ℝ) * r))) := by
  have hR0 : 0 < R := by linarith only [hμ, hμ₀, hR]
  have hs0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := mul_nonneg (Real.sqrt_nonneg _) hr0
  have hRr4 : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hs0]) hR0.le).trans hRr
  -- the plaquettes
  have hP := abs_comb_sum_le (Finset.univ : Finset (Plaquette4D Nf))
    (fun p ↦ matrixPlaq L
      (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (μ • y)) p))
    (fun p ↦ matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg y) p))
    (fun p ↦ matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p))
    (fun p ↦ plaqLinear L Nc Nf V_bg p y)
    (fun p ↦ 2 * (traceNorm L.repDim *
      (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
        chartWordBound (plaqLetters L Nc Nf V_bg p))) * μ₀ ^ 2 / R ^ 3)
    (μ ^ 2) (μ ^ 2 - 1) (μ * (μ - 1)) (μ - 1)
    (fun p _ ↦ abs_plaquette_dilationDefect_le L Nc Nf V_bg p hμ hμ₀ hR hr0 hRr4 y hy)
  -- the link actions
  have hL := abs_comb_sum_le S
    (fun ℓ ↦ stapledLinkAct (matrixPlaq L) a_ker
      (blockFibreGroupField L Nc Nf V_bg (μ • y)) ℓ (VH ℓ))
    (fun ℓ ↦ stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg y) ℓ (VH ℓ))
    (fun ℓ ↦ stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg 0) ℓ (VH ℓ))
    (fun ℓ ↦ linkActLinear L Nc Nf V_bg a_ker ℓ (VH ℓ) y)
    (fun ℓ ↦ |a_ker| / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      2 * (traceNorm L.repDim * (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
        chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)))) * μ₀ ^ 2 / R ^ 3)
    (μ ^ 2) (μ ^ 2 - 1) (μ * (μ - 1)) (μ - 1)
    (fun ℓ _ ↦ by
      have h := abs_stapledLinkAct_dilationDefect_le L Nc Nf V_bg a_ker ℓ (VH ℓ) hμ hμ₀ hR
        hr0 hRr y hy
      unfold linkActDefect at h
      exact h)
  -- the radii
  have hRD : |∑ ℓ ∈ S,
      realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ y| ≤
      (μ - 1) * ∑ _ℓ ∈ S, 2 * Real.sqrt (3 * (L.repDim : ℝ)) * μ₀ ^ 2 / R ^ 3 := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦
      abs_chartPathRadius_dilationDefect_le L Nc Nf V_bg ℓ (hbg ℓ hℓ) hμ hμ₀ hR hr0 hRrad y
        hy)
  -- the brackets of the normalisers
  have hE : |∑ ℓ ∈ S, (normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y -
        2 * (a_ker * κ) *
          (realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ y -
            μ * (μ - 1) * (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re))| ≤
      (μ - 1) * ∑ _ℓ ∈ S, Cb / R := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦
      hlaw Nc Nf V_bg ℓ (hbg ℓ hℓ) hμ hμ₀ hR hr0 hRb y hy haκ)
  have hB : (∑ ℓ ∈ S, normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y) =
      (∑ ℓ ∈ S, (normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y -
        2 * (a_ker * κ) *
          (realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ y -
            μ * (μ - 1) * (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re))) +
        2 * (a_ker * κ) * (∑ ℓ ∈ S,
          realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ y) -
        2 * (a_ker * κ) * (μ * (μ - 1)) * (∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hJ := abs_haarJacobianChartSum_smul_sub_le L Nc Nf hμ hμ₀ hr0 hjac y hy
  have hw : ∀ z : Fin (blockFibreDim L Nc Nf) → ℝ,
      wilsonAction4D (matrixPlaq L) 1 (blockFibreGroupField L Nc Nf V_bg z) =
        ∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg z) p) :=
    fun z ↦ by
      unfold wilsonAction4D
      rw [one_mul]
  unfold fullWords plaqDefectBound linkDefectBound
  rw [hw (μ • y), hw y, hw 0]
  exact defect_arith hκ ha hP hL hRD hE hB hJ hframe

/-- The dilation defect of a plaquette term of the chart field, with its linear part. -/
def plaqDefectTerm (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (μ : ℝ) (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (μ • x)) p) -
    μ ^ 2 * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) +
    (μ ^ 2 - 1) * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p) +
    μ * (μ - 1) * plaqLinear L Nc Nf V_bg p x

/-- **THE DEFECT OF THE CHART POTENTIAL AT A FRAME IS A SUM OF LOCAL TERMS.** If the linear parts
    of the plaquette terms, of the link actions and of `2 a_ker` times the radii sum to zero at
    `y`: `κ` times the centred dilation defect of the words, plus the brackets of the
    normalisers, minus the change of the Jacobian sum, is minus `κ` times the sum over the
    plaquettes of their defects, plus the sum over the links of the set of the bracket of the
    normaliser less `κ` times the defect of the link action plus `2 a_ker κ μ (μ - 1)` times
    the linear part of the radius, minus the change of the Jacobian sum. No term of the first
    degree in the chart vector with the factor `κ` is left. -/
theorem chartPotential_defect_eq_local_terms (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (S : Finset (Link4D Nc))
    (VH : Link4D Nc → carrierRange L) (a_ker κ μ : ℝ)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V_bg p y) +
        (∑ ℓ ∈ S, linkActLinear L Nc Nf V_bg a_ker ℓ (VH ℓ) y) -
        2 * a_ker * (∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) = 0) :
    κ * (fullWords L Nc Nf V_bg S VH a_ker (μ • y) -
          μ ^ 2 * fullWords L Nc Nf V_bg S VH a_ker y -
          (1 - μ ^ 2) * fullWords L Nc Nf V_bg S VH a_ker 0) +
        (∑ ℓ ∈ S, normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y) -
        (haarJacobianChartSum L Nc Nf (μ • y) - haarJacobianChartSum L Nc Nf y) =
      -(κ * ∑ p : Plaquette4D Nf, plaqDefectTerm L Nc Nf V_bg p μ y) +
        (∑ ℓ ∈ S, (normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y -
          κ * linkActDefect L Nc Nf V_bg a_ker ℓ (VH ℓ) μ y +
          2 * (a_ker * κ) * (μ * (μ - 1)) *
            (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re)) -
        (haarJacobianChartSum L Nc Nf (μ • y) - haarJacobianChartSum L Nc Nf y) := by
  have hw : ∀ z : Fin (blockFibreDim L Nc Nf) → ℝ,
      wilsonAction4D (matrixPlaq L) 1 (blockFibreGroupField L Nc Nf V_bg z) =
        ∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg z) p) :=
    fun z ↦ by
      unfold wilsonAction4D
      rw [one_mul]
  have eP : ∑ p : Plaquette4D Nf, plaqDefectTerm L Nc Nf V_bg p μ y =
      (∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (μ • y)) p)) -
        μ ^ 2 * (∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg y) p)) +
        (μ ^ 2 - 1) * (∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p)) +
        μ * (μ - 1) * (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V_bg p y) := by
    unfold plaqDefectTerm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have eL1 : ∑ ℓ ∈ S, linkActDefect L Nc Nf V_bg a_ker ℓ (VH ℓ) μ y =
      (∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker
          (blockFibreGroupField L Nc Nf V_bg (μ • y)) ℓ (VH ℓ)) -
        μ ^ 2 * (∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker
          (blockFibreGroupField L Nc Nf V_bg y) ℓ (VH ℓ)) +
        (μ ^ 2 - 1) * (∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker
          (blockFibreGroupField L Nc Nf V_bg 0) ℓ (VH ℓ)) +
        μ * (μ - 1) * (∑ ℓ ∈ S, linkActLinear L Nc Nf V_bg a_ker ℓ (VH ℓ) y) := by
    unfold linkActDefect
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have eL : ∑ ℓ ∈ S, (normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y -
        κ * linkActDefect L Nc Nf V_bg a_ker ℓ (VH ℓ) μ y +
        2 * (a_ker * κ) * (μ * (μ - 1)) *
          (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) =
      (∑ ℓ ∈ S, normBracket L Nc Nf V_bg (a_ker * κ) μ ℓ y) -
        κ * (∑ ℓ ∈ S, linkActDefect L Nc Nf V_bg a_ker ℓ (VH ℓ) μ y) +
        2 * (a_ker * κ) * (μ * (μ - 1)) *
          (∑ ℓ ∈ S, (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold fullWords
  rw [hw (μ • y), hw y, hw 0, eP, eL, eL1]
  linear_combination (κ * μ * (μ - 1)) * hframe

/-- **THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL ON THE WHOLE CHART.** It is the
    expression of the two theorems before at the background of the regional chart, the active
    coarse links, the coarse values of the carrier and the embedded chart vector. -/
theorem famDefect_regPotentialFam_eq_full (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker κ μ : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    famDefect (regPotentialFam L hNf Λ a_ker W_bg W_out V) κ μ x =
      κ * (fullWords L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
              (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker
              (μ • embedRegChartVec L hNf Λ x) -
            μ ^ 2 * fullWords L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
              (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker
              (embedRegChartVec L hNf Λ x) -
            (1 - μ ^ 2) *
              fullWords L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
                (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker 0) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, normBracket L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) (a_ker * κ) μ ℓ
          (embedRegChartVec L hNf Λ x)) -
        (haarJacobianChartSum L Nc Nf (μ • embedRegChartVec L hNf Λ x) -
          haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x)) := by
  obtain ⟨-, -, hsmul, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hes : embedRegChartVec L hNf Λ (μ • x) = μ • embedRegChartVec L hNf Λ x := hsmul μ x
  have he0 : embedRegChartVec L hNf Λ (0 : Fin (regBlockFibreDim L hNf Λ) → ℝ) = 0 := by
    have h := hsmul 0 x
    rwa [zero_smul, zero_smul] at h
  have e2 : a_ker * (μ ^ 2 * κ) = μ ^ 2 * (a_ker * κ) := by ring
  have f1 : regChartField L hNf Λ W_bg W_out (μ • x) =
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (μ • embedRegChartVec L hNf Λ x) := by
    change blockFibreGroupField L Nc Nf _ (embedRegChartVec L hNf Λ (μ • x)) = _
    rw [hes]
  have f3 : regChartField L hNf Λ W_bg W_out 0 =
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        0 := by
    change blockFibreGroupField L Nc Nf _ (embedRegChartVec L hNf Λ 0) = _
    rw [he0]
  rw [famDefect_regPotentialFam]
  unfold wordsChart
  rw [f1, f3, hes, e2]
  rfl

set_option maxHeartbeats 800000 in
-- The statement of the theorem before, read on the regional chart; the unfolding of the
-- regional potential exceeds the default limit.
/-- **THE SUPREMUM OF THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL AT A FRAME.**
    For a group with the law of the bracket, a region, a background whose pair means at the
    active coarse links are at least one, and a regional chart vector `x` of the box of the
    radius `r` at which the linear parts of the classical part sum to zero: the centred
    dilation defect `famDefect` of the family `regPotentialFam` at the dials `κ` and
    `μ ^ 2 κ` is at most `(μ - 1)` times the bound of the theorem before. -/
theorem abs_famDefect_regPotentialFam_le (L : IsCompactConnectedSimpleLieGroup G) {Cb : ℝ}
    (hlaw : DialBracketLaw L Cb)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a_ker κ μ μ₀ R r : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (ha : 0 ≤ a_ker) (hκ : 0 ≤ κ) (haκ : 1 ≤ a_ker * κ)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2)
    (hRb : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2016)
    (hRrad : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ radBall L.repDim)
    (hjac : μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, 1 ≤ pathPairMean (matrixPlaq L)
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, |x i| ≤ r)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p
          (embedRegChartVec L hNf Λ x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) a_ker ℓ
          (carrierOnto L (V ℓ)) (embedRegChartVec L hNf Λ x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            ℓ) 0 (fun i ↦ ((embedRegChartVec L hNf Λ x i : ℝ) : ℂ))).re) = 0) :
    |famDefect (regPotentialFam L hNf Λ a_ker W_bg W_out V) κ μ x| ≤
      (μ - 1) * (κ * (plaqDefectBound L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) μ₀ R +
          linkDefectBound L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker μ₀ R +
          2 * a_ker * (∑ _ℓ ∈ regActiveCoarseLinks Nc Λ,
            2 * Real.sqrt (3 * (L.repDim : ℝ)) * μ₀ ^ 2 / R ^ 3)) +
        (∑ _ℓ ∈ regActiveCoarseLinks Nc Λ, Cb / R) +
        (Fintype.card (NonTreeLink4D Nc Nf) : ℝ) *
          (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
            (μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) *
            (Real.sqrt (blockFibreLieDim L : ℝ) * r))) := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hy : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦
    abs_le.mpr (hbox hr0 x (fun i ↦ abs_le.mp (hx i)) j)
  have hb0 : blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) 0 =
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) :=
    blockFibreGroupField_zero L hNf _
  rw [famDefect_regPotentialFam_eq_full]
  exact abs_chartPotential_defect_le L hlaw Nc Nf
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) (regActiveCoarseLinks Nc Λ)
    (fun ℓ ↦ carrierOnto L (V ℓ)) ha hκ haκ hμ hμ₀ hR hr0 hRr hRb hRrad hjac
    (fun ℓ hℓ ↦ by rw [hb0]; exact hbg ℓ hℓ) (embedRegChartVec L hNf Λ x) hy hframe

/-- **THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL AT A FRAME IS A SUM OF LOCAL
    TERMS**: the identity `chartPotential_defect_eq_local_terms` read on the regional chart. -/
theorem famDefect_regPotentialFam_eq_local_terms (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker κ μ : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p
          (embedRegChartVec L hNf Λ x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) a_ker ℓ
          (carrierOnto L (V ℓ)) (embedRegChartVec L hNf Λ x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            ℓ) 0 (fun i ↦ ((embedRegChartVec L hNf Λ x i : ℝ) : ℂ))).re) = 0) :
    famDefect (regPotentialFam L hNf Λ a_ker W_bg W_out V) κ μ x =
      -(κ * ∑ p : Plaquette4D Nf, plaqDefectTerm L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p μ
          (embedRegChartVec L hNf Λ x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (normBracket L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
              (a_ker * κ) μ ℓ (embedRegChartVec L hNf Λ x) -
            κ * linkActDefect L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
              a_ker ℓ (carrierOnto L (V ℓ)) μ (embedRegChartVec L hNf Λ x) +
            2 * (a_ker * κ) * (μ * (μ - 1)) *
              (fderiv ℂ (radHol L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ) 0
                (fun i ↦ ((embedRegChartVec L hNf Λ x i : ℝ) : ℂ))).re)) -
        (haarJacobianChartSum L Nc Nf (μ • embedRegChartVec L hNf Λ x) -
          haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x)) := by
  rw [famDefect_regPotentialFam_eq_full]
  exact chartPotential_defect_eq_local_terms L Nc Nf
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) (regActiveCoarseLinks Nc Λ)
    (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker κ μ (embedRegChartVec L hNf Λ x) hframe

/-! ## Section 4. The frame from a local point of minimum of the classical part -/

/-- The term of the complexified chart whose real part at real chart vectors is the classical
    part: minus the traces of the words of the plaquettes, minus the traces of the words of the
    paths of the links of a set with the weight `a_ker / 192`, plus `2 a_ker` times the
    radii of their paths. -/
def classicalHol (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  -(∑ p : Plaquette4D Nf, chartWordTrace (plaqLetters L Nc Nf V_bg p) w) -
    (∑ ℓ ∈ S, ((a_ker / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)) w) +
    ((2 * a_ker : ℝ) : ℂ) * ∑ ℓ ∈ S, radHol L Nc Nf V_bg ℓ w

/-- The classical part at one background on the whole chart: the part of the words plus
    `2 a_ker` times the radii of the paths of the links of the set. -/
def fullClassical (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (z : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  fullWords L Nc Nf V_bg S VH a_ker z +
    2 * a_ker * ∑ ℓ ∈ S, chartPathRadius L Nc Nf V_bg ℓ z

/-- At a real chart vector of the gauge ball the real part of `classicalHol` is the classical
    part. -/
theorem classicalHol_re_of_real (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (hbg : ∀ ℓ ∈ S, 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (z : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hz : linkGauge L Nc Nf (fun i ↦ (z i : ℂ)) ≤ radBall L.repDim) :
    (classicalHol L Nc Nf V_bg S VH a_ker (fun i ↦ (z i : ℂ))).re =
      fullClassical L Nc Nf V_bg S VH a_ker z := by
  have e1 : ∑ p : Plaquette4D Nf,
      (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (z i : ℂ))).re =
      ∑ p : Plaquette4D Nf,
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg z) p) :=
    Finset.sum_congr rfl fun p _ ↦
      (matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg z p).symm
  have e2 : ∑ ℓ ∈ S, a_ker / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)) (fun i ↦ (z i : ℂ))).re =
      ∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg z) ℓ
        (VH ℓ) :=
    Finset.sum_congr rfl fun ℓ _ ↦
      (stapledLinkAct_chartField_eq L Nc Nf V_bg a_ker ℓ (VH ℓ) z).symm
  have e3 : ∑ ℓ ∈ S, (radHol L Nc Nf V_bg ℓ (fun i ↦ (z i : ℂ))).re =
      ∑ ℓ ∈ S, chartPathRadius L Nc Nf V_bg ℓ z :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [radHol_real L Nc Nf V_bg ℓ (hbg ℓ hℓ) z hz, Complex.ofReal_re]
  unfold classicalHol fullClassical fullWords wilsonAction4D
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_sum,
    Complex.re_ofReal_mul, one_mul]
  rw [e1, e2, e3]

/-- **THE DERIVATIVE OF `classicalHol` AT THE CENTRE OF THE CHART.** For a background whose
    pair means at the links of the set are at least one. -/
theorem hasFDerivAt_classicalHol_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (S : Finset (Link4D Nc))
    (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (hbg : ∀ ℓ ∈ S, 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ) :
    HasFDerivAt (classicalHol L Nc Nf V_bg S VH a_ker)
      (-(∑ p : Plaquette4D Nf, fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0) -
        (∑ ℓ ∈ S, ((a_ker / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ))) 0) +
        ((2 * a_ker : ℝ) : ℂ) • ∑ ℓ ∈ S, fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0) 0 := by
  have h0 : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) ≤ radBall L.repDim := by
    have h := linkGauge_smul L Nc Nf (0 : ℂ) (0 : Fin (blockFibreDim L Nc Nf) → ℂ)
    rw [zero_smul, norm_zero, zero_mul] at h
    rw [h]
    exact (radBall_pos L.hrepDim).le
  have hP : ∀ p ∈ (Finset.univ : Finset (Plaquette4D Nf)),
      HasFDerivAt (chartWordTrace (plaqLetters L Nc Nf V_bg p))
        (fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0) 0 := fun p _ ↦
    (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).hasFDerivAt
  have hW : ∀ ℓ ∈ S, HasFDerivAt (fun w : Fin (blockFibreDim L Nc Nf) → ℂ ↦
        ((a_ker / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)) w)
      (((a_ker / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ))) 0) 0 := fun ℓ _ ↦
    (HasFDerivAt.fun_sum fun η _ ↦ HasFDerivAt.fun_sum fun σ _ ↦
      (differentiable_chartWordTrace
        (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)) 0).hasFDerivAt).const_mul _
  have hR : ∀ ℓ ∈ S, HasFDerivAt (radHol L Nc Nf V_bg ℓ)
      (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0) 0 := fun ℓ hℓ ↦
    (differentiableAt_radHol L Nc Nf V_bg ℓ (hbg ℓ hℓ) 0 h0).hasFDerivAt
  have key : HasFDerivAt (fun w : Fin (blockFibreDim L Nc Nf) → ℂ ↦
        -(∑ p : Plaquette4D Nf, chartWordTrace (plaqLetters L Nc Nf V_bg p) w) -
          (∑ ℓ ∈ S, ((a_ker / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2,
            ∑ σ : Equiv.Perm (Fin 4),
              chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)) w) +
          ((2 * a_ker : ℝ) : ℂ) * ∑ ℓ ∈ S, radHol L Nc Nf V_bg ℓ w)
      (-(∑ p : Plaquette4D Nf, fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0) -
        (∑ ℓ ∈ S, ((a_ker / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ))) 0) +
        ((2 * a_ker : ℝ) : ℂ) • ∑ ℓ ∈ S, fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0) 0 :=
    (((HasFDerivAt.fun_sum hP).fun_neg).fun_sub (HasFDerivAt.fun_sum hW)).fun_add
      ((HasFDerivAt.fun_sum hR).const_mul _)
  exact key

/-- **THE FRAME FROM A LOCAL POINT OF MINIMUM ALONG A RAY.** If the classical part at a
    background whose pair means at the links of the set are at least one has, along the real
    ray of a chart vector `y`, a local point of minimum at the centre of the chart, then the
    linear parts of the plaquette terms, of the link actions and of `2 a_ker` times the radii
    sum to zero at `y`. -/
theorem frame_of_isLocalMin_ray (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (hbg : ∀ ℓ ∈ S, 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hloc : IsLocalMin (fun t : ℝ ↦ fullClassical L Nc Nf V_bg S VH a_ker (t • y)) 0) :
    (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V_bg p y) +
        (∑ ℓ ∈ S, linkActLinear L Nc Nf V_bg a_ker ℓ (VH ℓ) y) -
        2 * a_ker * (∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) = 0 := by
  have hd := hasFDerivAt_classicalHol_zero L Nc Nf V_bg S VH a_ker hbg
  have hrb : 0 < radBall L.repDim := radBall_pos L.hrepDim
  have hg0 : 0 ≤ linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) := linkGauge_nonneg L Nc Nf _
  have hcast : ∀ t : ℝ, ((t : ℂ) • (fun i ↦ (y i : ℂ)) : Fin (blockFibreDim L Nc Nf) → ℂ) =
      fun i ↦ (((t • y) i : ℝ) : ℂ) := fun t ↦ by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have heq : (fun t : ℝ ↦ fullClassical L Nc Nf V_bg S VH a_ker (t • y)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (classicalHol L Nc Nf V_bg S VH a_ker
        ((t : ℂ) • (fun i ↦ (y i : ℂ)))).re := by
    have hδ : 0 < radBall L.repDim / (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) :=
      div_pos hrb (by linarith only [hg0])
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < radBall L.repDim / (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) := by
      have h := Metric.mem_ball.mp ht
      rwa [Real.dist_eq, sub_zero] at h
    have hgt : linkGauge L Nc Nf (fun i ↦ (((t • y) i : ℝ) : ℂ)) ≤ radBall L.repDim := by
      rw [← hcast t, linkGauge_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t| * (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) < radBall L.repDim :=
        (lt_div_iff₀ (by linarith only [hg0])).mp ht'
      have h2 : |t| * linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) ≤
          |t| * (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (abs_nonneg t)
      exact h2.trans h1.le
    rw [hcast t]
    exact (classicalHol_re_of_real L Nc Nf V_bg S VH a_ker hbg (t • y) hgt).symm
  have hloc' : IsLocalMin (fun t : ℝ ↦ (classicalHol L Nc Nf V_bg S VH a_ker
      ((t : ℂ) • (fun i ↦ (y i : ℂ)))).re) 0 :=
    IsMinFilter.congr hloc heq heq.eq_of_nhds
  have hz := re_fderiv_eq_zero_of_isLocalMin hd.differentiableAt (fun i ↦ (y i : ℂ)) hloc'
  rw [hd.fderiv] at hz
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_sum,
    Complex.re_ofReal_mul] at hz
  unfold plaqLinear linkActLinear pathLinear
  linarith only [hz]

/-- The classical part of the regional chart potential with the radius term, along a ray of
    the regional chart, is `fullClassical` at the background of the chart along the ray of the
    embedded chart vector. -/
theorem fullClassical_embed_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (t : ℝ) :
    fullClassical L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker
        (t • embedRegChartVec L hNf Λ x) =
      classicalChart L hNf Λ a_ker (radiusTerm L hNf Λ a_ker W_bg W_out) W_bg W_out V
        (t • x) := by
  obtain ⟨-, -, hsmul, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have f1 : regChartField L hNf Λ W_bg W_out (t • x) =
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (t • embedRegChartVec L hNf Λ x) := by
    change blockFibreGroupField L Nc Nf _ (embedRegChartVec L hNf Λ (t • x)) = _
    rw [hsmul t x]
  unfold fullClassical fullWords classicalChart radiusTerm chartPathRadius
  rw [f1, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- **THE FRAME OF A REGIONAL CHART FROM A LOCAL POINT OF MINIMUM OF ITS CLASSICAL PART.** If
    the classical part of the regional chart potential with the radius term has a local point
    of minimum at the centre of the chart, and the pair means of the background at the active
    coarse links are at least one, then at every regional chart vector the linear parts of the
    plaquette terms, of the link actions and of `2 a_ker` times the radii sum to zero. -/
theorem frame_regional_of_isLocalMin (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, 1 ≤ pathPairMean (matrixPlaq L)
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ)
    (hloc : IsLocalMin (classicalChart L hNf Λ a_ker (radiusTerm L hNf Λ a_ker W_bg W_out)
      W_bg W_out V) 0)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p
          (embedRegChartVec L hNf Λ x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) a_ker ℓ
          (carrierOnto L (V ℓ)) (embedRegChartVec L hNf Λ x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            ℓ) 0 (fun i ↦ ((embedRegChartVec L hNf Λ x i : ℝ) : ℂ))).re) = 0 := by
  have hb0 : blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) 0 =
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) :=
    blockFibreGroupField_zero L hNf _
  have hcont : ContinuousAt (fun t : ℝ ↦ t • x) 0 :=
    ((continuous_id (X := ℝ)).smul (continuous_const (y := x))).continuousAt
  have h0' : IsLocalMin (classicalChart L hNf Λ a_ker
      (radiusTerm L hNf Λ a_ker W_bg W_out) W_bg W_out V) ((fun t : ℝ ↦ t • x) 0) := by
    change IsLocalMin _ ((0 : ℝ) • x)
    rw [zero_smul]
    exact hloc
  have hray : IsLocalMin (fun t : ℝ ↦ classicalChart L hNf Λ a_ker
      (radiusTerm L hNf Λ a_ker W_bg W_out) W_bg W_out V (t • x)) 0 :=
    IsLocalMin.comp_continuous (g := fun t : ℝ ↦ t • x) (b := 0) h0' hcont
  have hfun : (fun t : ℝ ↦ fullClassical L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker
        (t • embedRegChartVec L hNf Λ x)) =
      fun t : ℝ ↦ classicalChart L hNf Λ a_ker (radiusTerm L hNf Λ a_ker W_bg W_out)
        W_bg W_out V (t • x) :=
    funext fun t ↦ fullClassical_embed_eq L hNf Λ a_ker W_bg W_out V x t
  refine frame_of_isLocalMin_ray L Nc Nf _ (regActiveCoarseLinks Nc Λ)
    (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker (fun ℓ hℓ ↦ by rw [hb0]; exact hbg ℓ hℓ)
    (embedRegChartVec L hNf Λ x) ?_
  rw [hfun]
  exact hray

/-- A local point of minimum at zero of the centred classical part in the coordinates of the
    chain of a punctured ring group is a local point of minimum at the centre of the regional
    chart of its classical part with the radius term. -/
theorem isLocalMin_classicalChart_of_classicalChain (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (h : IsLocalMin (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V) 0) :
    IsLocalMin (classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V) 0 := by
  have hc : Continuous fun x : Fin (regBlockFibreDim L hNf
        (puncturedAnnulus4D z₀ r_in n H)) → ℝ ↦
      (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j) :
        Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :=
    continuous_pi fun j ↦ continuous_apply _
  have ht : Tendsto (fun x : Fin (regBlockFibreDim L hNf
        (puncturedAnnulus4D z₀ r_in n H)) → ℝ ↦
      (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j) :
        Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ))
      (𝓝 0) (𝓝 0) := hc.tendsto 0
  have h' : ∀ᶠ z in 𝓝 (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ),
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V 0 ≤
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z := h
  have hev := ht.eventually h'
  change ∀ᶠ x in 𝓝 (0 : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ),
    classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
        (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V 0 ≤
      classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
        (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V x
  filter_upwards [hev] with x hx
  have hx2 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V 0 ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
        (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j)) := hx
  have e1 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V 0 =
      classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V 0 -
        classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V
          0 := rfl
  have e2 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
        (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j)) =
      classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V x -
        classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V
          0 := by
    unfold classicalChain
    simp only [Equiv.symm_apply_apply]
  linarith only [hx2, e1, e2]

/-! ## Section 5. The supremum of the defect on the boxes of a dial -/

/-- The sum over the plaquettes of the constants of their words. -/
def plaqWordSum (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L) : ℝ :=
  ∑ p : Plaquette4D Nf, 2 * (traceNorm L.repDim *
    (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
      chartWordBound (plaqLetters L Nc Nf V_bg p)))

/-- The sum over the links of a set of the constants of the words of their paths. -/
def linkWordSum (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ) : ℝ :=
  ∑ ℓ ∈ S, (|a_ker| / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    2 * (traceNorm L.repDim * (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
      chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ (VH ℓ)))))

theorem plaqWordSum_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L) :
    0 ≤ plaqWordSum L Nc Nf V_bg :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_two
    (mul_nonneg (traceNorm_nonneg _) (mul_nonneg (norm_nonneg _) (chartWordBound_nonneg _)))

theorem linkWordSum_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ) :
    0 ≤ linkWordSum L Nc Nf V_bg S VH a_ker :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_two
      (mul_nonneg (traceNorm_nonneg _)
        (mul_nonneg (norm_nonneg _) (chartWordBound_nonneg _))))

theorem plaqDefectBound_eq (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (μ₀ R : ℝ) :
    plaqDefectBound L Nc Nf V_bg μ₀ R = plaqWordSum L Nc Nf V_bg * (μ₀ ^ 2 / R ^ 3) := by
  unfold plaqDefectBound plaqWordSum
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

theorem linkDefectBound_eq (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker μ₀ R : ℝ) :
    linkDefectBound L Nc Nf V_bg S VH a_ker μ₀ R =
      linkWordSum L Nc Nf V_bg S VH a_ker * (μ₀ ^ 2 / R ^ 3) := by
  unfold linkDefectBound linkWordSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun η _ ↦ ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- The arithmetic of the supremum: with the radius of the terms `c₀ / u`, `u` the gauge
    radius of the box, `κ u ^ 2 ≤ T ^ 2` and `u ≤ u₀`. -/
theorem sup_arith {κ μ₀ T u u₀ c₀ A E J : ℝ} (hμ2 : μ₀ ≤ 2) (hμ0 : 0 ≤ μ₀)
    (hu : 0 < u) (hu₀ : u ≤ u₀) (hc₀ : 0 < c₀) (hκu : κ * u ^ 2 ≤ T ^ 2) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) :
    κ * (A * (μ₀ ^ 2 / (c₀ / u) ^ 3)) + E / (c₀ / u) + J * (μ₀ * u) * u ≤
      A * (4 * T ^ 2 * u₀ / c₀ ^ 3) + E * u₀ / c₀ + J * (2 * u₀ ^ 2) := by
  have hu0 : 0 ≤ u₀ := hu.le.trans hu₀
  have e1 : κ * (A * (μ₀ ^ 2 / (c₀ / u) ^ 3)) = A * (κ * u ^ 2 * μ₀ ^ 2 * u) / c₀ ^ 3 := by
    field_simp
  have e2 : E / (c₀ / u) = E * u / c₀ := by
    field_simp
  have hμsq : μ₀ ^ 2 ≤ 4 := by
    have h := mul_le_mul hμ2 hμ2 hμ0 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h, pow_two μ₀]
  have h1 : κ * u ^ 2 * μ₀ ^ 2 ≤ T ^ 2 * 4 :=
    mul_le_mul hκu hμsq (sq_nonneg _) (sq_nonneg _)
  have h2 : κ * u ^ 2 * μ₀ ^ 2 * u ≤ T ^ 2 * 4 * u₀ :=
    mul_le_mul h1 hu₀ hu.le (mul_nonneg (sq_nonneg _) (by norm_num))
  have t1 : A * (κ * u ^ 2 * μ₀ ^ 2 * u) / c₀ ^ 3 ≤ A * (T ^ 2 * 4 * u₀) / c₀ ^ 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA) (pow_pos hc₀ 3).le
  have t2 : E * u / c₀ ≤ E * u₀ / c₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀ hE) hc₀.le
  have h3 : μ₀ * u * u ≤ 2 * u₀ * u₀ :=
    mul_le_mul (mul_le_mul hμ2 hu₀ hu.le (by norm_num)) hu₀ hu.le
      (mul_nonneg (by norm_num) hu0)
  have t3 : J * (μ₀ * u * u) ≤ J * (2 * u₀ * u₀) := mul_le_mul_of_nonneg_left h3 hJ
  have e3 : A * (T ^ 2 * 4 * u₀) / c₀ ^ 3 = A * (4 * T ^ 2 * u₀ / c₀ ^ 3) := by ring
  rw [e1, e2]
  linarith only [t1, t2, t3, e3]

/-- The constant of the supremum of the defect on the boxes of a dial. -/
def dialSupConst (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker Cb κ₀ T c₀ : ℝ) : ℝ :=
  (plaqWordSum L Nc Nf V_bg + linkWordSum L Nc Nf V_bg S VH a_ker +
        2 * a_ker * ((S.card : ℝ) * (2 * Real.sqrt (3 * (L.repDim : ℝ))))) *
      (4 * T ^ 2 * (T / Real.sqrt κ₀) / c₀ ^ 3) +
    (S.card : ℝ) * Cb * (T / Real.sqrt κ₀) / c₀ +
    (Fintype.card (NonTreeLink4D Nc Nf) : ℝ) *
      jacFormConst (carrierRange L) (isClosed_carrierRange L) * (2 * (T / Real.sqrt κ₀) ^ 2)

set_option maxHeartbeats 800000 in
-- The statement of the theorem of Section 3 on the boxes of a dial, with the radius of the
-- terms tied to the radius of the box; the elaboration exceeds the default limit.
/-- **THE SUPREMUM OF THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL ON THE BOXES
    OF A DIAL, AT AN EXACT FRAME.** For a group with the law of the bracket with a constant
    `Cb ≥ 0`, a region, `a_ker ≥ 0`, `κ₀ > 0` with `a_ker κ₀ ≥ 1`, `μ₀ ≤ 2`, a radius
    `R_b > 0` and `0 < c₀ ≤ min (1 / 2016) radBall` with `8 sqrt m R_b ≤ c₀ sqrt κ₀`; a
    background whose pair means at the active coarse links are at least one and whose
    classical part with the radius term has a local point of minimum at the centre of the
    chart: for every `κ ≥ κ₀` and `1 ≤ μ ≤ μ₀`, on the box of the radius
    `R_b / sqrt (μ ^ 2 κ)`, the centred dilation defect of `regPotentialFam` is at most
    `(μ - 1)` times `dialSupConst`, which holds no `κ` and no `μ`. -/
theorem abs_famDefect_regPotentialFam_le_on_dial_box
    (L : IsCompactConnectedSimpleLieGroup G) {Cb : ℝ}
    (hlaw : DialBracketLaw L Cb) (hCb : 0 ≤ Cb)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a_ker κ₀ μ₀ R_b c₀ : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (ha : 0 ≤ a_ker) (hκ₀ : 0 < κ₀) (haκ₀ : 1 ≤ a_ker * κ₀) (hμ₀2 : μ₀ ≤ 2) (hRb : 0 < R_b)
    (hc₀ : 0 < c₀) (hc1 : c₀ ≤ 1 / 2016) (hc2 : c₀ ≤ radBall L.repDim)
    (hbox : 8 * (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) ≤ c₀ * Real.sqrt κ₀)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, 1 ≤ pathPairMean (matrixPlaq L)
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ)
    (hloc : IsLocalMin (classicalChart L hNf Λ a_ker (radiusTerm L hNf Λ a_ker W_bg W_out)
      W_bg W_out V) 0) :
    ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet (regBlockFibreDim L hNf Λ) (-(R_b / Real.sqrt (μ ^ 2 * κ)))
          (R_b / Real.sqrt (μ ^ 2 * κ)),
        |famDefect (regPotentialFam L hNf Λ a_ker W_bg W_out V) κ μ x| ≤
          (μ - 1) * dialSupConst L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker Cb κ₀
            (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) c₀ := by
  intro κ μ hκ hμ hμ₀ x hx
  have hm_pos : (0 : ℝ) < (blockFibreLieDim L : ℝ) := by
    have h3 : 0 < blockFibreLieDim L :=
      lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
    exact_mod_cast h3
  have hsm : 0 < Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hT : 0 < Real.sqrt (blockFibreLieDim L : ℝ) * R_b := mul_pos hsm hRb
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hμsq1 : 1 ≤ μ ^ 2 := by
    have h := mul_le_mul hμ hμ (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hμ])
    linarith only [h, pow_two μ]
  have hκμ : κ ≤ μ ^ 2 * κ := le_mul_of_one_le_left hκ0.le hμsq1
  have hq2pos : 0 < μ ^ 2 * κ := lt_of_lt_of_le hκ0 hκμ
  have hq : 0 < Real.sqrt (μ ^ 2 * κ) := Real.sqrt_pos.mpr hq2pos
  have hqsq : Real.sqrt (μ ^ 2 * κ) ^ 2 = μ ^ 2 * κ := Real.sq_sqrt hq2pos.le
  have hs : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀
  have hsq : Real.sqrt κ₀ ≤ Real.sqrt (μ ^ 2 * κ) := Real.sqrt_le_sqrt (hκ.trans hκμ)
  -- the gauge radius of the box
  have hu_eq : Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ)) =
      Real.sqrt (blockFibreLieDim L : ℝ) * R_b / Real.sqrt (μ ^ 2 * κ) := (mul_div_assoc _ _ _).symm
  have hu : 0 < Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ)) := by
    rw [hu_eq]
    exact div_pos hT hq
  have hu₀ : Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ)) ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * R_b / Real.sqrt κ₀ := by
    rw [hu_eq]
    exact div_le_div_of_nonneg_left hT.le hs hsq
  have h8 : 8 * (Real.sqrt (blockFibreLieDim L : ℝ) * R_b / Real.sqrt κ₀) ≤ c₀ := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hs).mpr hbox
  have hκu : κ * (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) ^ 2 ≤
      (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) ^ 2 := by
    have hmul : Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ)) *
        Real.sqrt (μ ^ 2 * κ) = Real.sqrt (blockFibreLieDim L : ℝ) * R_b := by
      rw [hu_eq]
      exact div_mul_cancel₀ _ hq.ne'
    have hsq2 : (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) ^ 2 *
        Real.sqrt (μ ^ 2 * κ) ^ 2 = (Real.sqrt (blockFibreLieDim L : ℝ) * R_b) ^ 2 := by
      rw [← hmul]
      ring
    rw [hqsq] at hsq2
    have hnn : 0 ≤ κ * (Real.sqrt (blockFibreLieDim L : ℝ) *
        (R_b / Real.sqrt (μ ^ 2 * κ))) ^ 2 := mul_nonneg hκ0.le (sq_nonneg _)
    have hle := le_mul_of_one_le_left hnn hμsq1
    linarith only [hle, hsq2]
  -- the radius of the terms
  have hRu : c₀ / (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) *
      (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) = c₀ :=
    div_mul_cancel₀ _ hu.ne'
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hR4 : 4 * μ₀ ≤
      c₀ / (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) := by
    rw [le_div_iff₀ hu]
    have h1 : 4 * μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) ≤
        4 * 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * R_b / Real.sqrt κ₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hμ₀2 (by norm_num)) hu₀ hu.le (by norm_num)
    linarith only [h1, h8]
  have hRr : c₀ / (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) *
      (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ)))) ≤ 1 / 2 := by
    rw [mul_left_comm, hRu]
    linarith only [hc1]
  have hjac : μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) ≤
      1 / 10 := by
    have h1 : μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * (R_b / Real.sqrt (μ ^ 2 * κ))) ≤
        2 * (Real.sqrt (blockFibreLieDim L : ℝ) * R_b / Real.sqrt κ₀) :=
      mul_le_mul hμ₀2 hu₀ hu.le (by norm_num)
    linarith only [h1, h8, hc1]
  have hr0 : 0 ≤ R_b / Real.sqrt (μ ^ 2 * κ) := (div_pos hRb hq).le
  have hxabs : ∀ i, |x i| ≤ R_b / Real.sqrt (μ ^ 2 * κ) := fun i ↦
    abs_le.mpr (hx i (Set.mem_univ i))
  have haκ : 1 ≤ a_ker * κ := haκ₀.trans (mul_le_mul_of_nonneg_left hκ ha)
  have hframe := frame_regional_of_isLocalMin L hNf Λ a_ker W_bg W_out V hbg hloc x
  have key := abs_famDefect_regPotentialFam_le L hlaw hNf Λ W_bg W_out V ha hκ0.le haκ hμ hμ₀
    hR4 hr0 hRr (hRu.le.trans hc1) (hRu.le.trans hc2) hjac hbg x hxabs hframe
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hμ]))
  have hA : 0 ≤ plaqWordSum L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) +
      linkWordSum L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (regActiveCoarseLinks Nc Λ) (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker +
      2 * a_ker * (((regActiveCoarseLinks Nc Λ).card : ℝ) *
        (2 * Real.sqrt (3 * (L.repDim : ℝ)))) :=
    add_nonneg (add_nonneg (plaqWordSum_nonneg L Nc Nf _) (linkWordSum_nonneg L Nc Nf _ _ _ _))
      (mul_nonneg (mul_nonneg zero_le_two ha)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))
  have hE : 0 ≤ ((regActiveCoarseLinks Nc Λ).card : ℝ) * Cb :=
    mul_nonneg (Nat.cast_nonneg _) hCb
  have hJ : 0 ≤ (Fintype.card (NonTreeLink4D Nc Nf) : ℝ) *
      jacFormConst (carrierRange L) (isClosed_carrierRange L) :=
    mul_nonneg (Nat.cast_nonneg _) (jacFormConst_nonneg _ _)
  have hsup := sup_arith hμ₀2 (by linarith only [hμ₀1]) hu hu₀ hc₀ hκu hA hE hJ
  rw [plaqDefectBound_eq, linkDefectBound_eq, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  unfold dialSupConst
  refine le_of_eq_of_le ?_ (hsup.trans_eq ?_)
  · ring
  · ring

/-- **SU(2): THE HYPOTHESES OF THE SUPREMUM ON THE GROUP.** The law of the bracket holds with
    the constant `su2BracketConst`, which is not negative, and `1 / 2016` is at most `radBall`
    of the dimension of the carrier: `c₀ = 1 / 2016` may be taken. -/
theorem su2_dialSup_group_hypotheses :
    DialBracketLaw su2IsCompactConnectedSimpleLieGroup su2BracketConst ∧
      0 ≤ su2BracketConst ∧
      (1 / 2016 : ℝ) ≤ radBall su2IsCompactConnectedSimpleLieGroup.repDim :=
  ⟨su2_dialBracketLaw, su2BracketConst_nonneg, radBall_su2.ge⟩

end

end Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
