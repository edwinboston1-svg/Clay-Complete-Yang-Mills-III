/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
import Aperanton.LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D
/-!
# The half difference of the means of the paths of a coarse link against its linear form

Namespace
`Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stapledPathHolonomy`, `condStepHol`, `fwdTransPath`, `longTwoStep` (root 469), the 192 paths
of a coarse link; their linear forms `linCondStep`, `linStapledPath`, `linStapledAvg` (root
485); `pathMean`, `pathMeanMat` (root 2132), the mean of the path matrices; `fineBlock4D`
(root 852); the triples of a product of unitary matrices with their linear part and their
middle value, `ULinS`, `ULinWord`, `ulinS_of_word` (root 2413), over the second differences of
the matrix exponential (root 2025).

## What it proves

1. `ulinS_link`, `ulinS_link_inv`: for a link with the matrices `W exp (A + V)`, `W exp A`,
   `W exp (A - V)`, `|W - 1| ≤ ρ`, `|A| + |V| ≤ r`, `132 (ρ + 2 r) ≤ 1`: the outer difference
   is `V + V` within `2 (ρ + 2 r) |V|`, the second difference is at most `3 |V|²`, and the
   middle matrix is within `ρ + 2 r` of the unit; the same for the inverses, with `-V`.
   `ulinS_condStep`, `ulinS_condStep_inv`: the same for a conditional step of a transverse
   path, with `linCondStep`.
2. `fineBlock4D_stepSites`: the four sites at which a transverse path of a block steps lie in
   the block. `linStapledPath_eq_steps`: the linear form of a path as the sum of the linear
   forms of its ten steps.
3. `inv_staple_mul_eq`, `path_matrix_eq`: the matrix of the inverse of a path times a coarse
   value is a product of eleven letters. `ulinS_of_word_small`: a word of at most eleven
   letters with the letter constants `2 q`, `q` and `132 q ≤ 1` has the outer difference its
   linear part within `73 q B` and the middle value within `11 q` of the unit.
4. `ulinS_path`: A PATH AT THREE FINE FIELDS AND THREE COARSE VALUES. For the fine fields
   `V_bg exp (M ± H)`, `V_bg exp M` and the coarse values `Vc exp (Mc ± Hc)`, `Vc exp Mc`, with
   the backgrounds within `ρ` of the unit on the two blocks of the link, `|M| + |H| ≤ r`,
   `|H| ≤ R` there: the outer difference of the path matrices is twice
   `Hc - linStapledPath H ℓ η σ` within `73 (ρ + 2 r) (|Hc| + 10 R)`.
5. `frobNorm_half_pathMean_sub_le`: THE HALF DIFFERENCE OF THE PATH MEANS. Half the difference
   of the means of the 192 path matrices at the two outer pairs is `Hc - linStapledAvg H ℓ`
   within `(73 / 2) (ρ + 2 r) (|Hc| + 10 R)`.
   `four_sq_linStapledAvg_sub_le_sq_pathMean_sub`: so
   `4 |Hc - linStapledAvg H ℓ|² - 4 |Hc - linStapledAvg H ℓ| · 73 (ρ + 2 r) (|Hc| + 10 R)` is at
   most the squared distance of the two path means.

## The row

On file at the unit background, with an error of the second order in the whole field: the
first order of a path (`stapledPathHolonomy_bch_linear_approx`, root 530, `144 M₀²`;
`stapledPathHolonomy_lin`, root 1558, `49 m²`) and the kernel as a squared distance of the
coarse value from the stapled average (`stapledLinkKer_bch_quadratic_wire_weld`, root 530).
On file at three fields: the norm bounds of the same products (root 852, in its own private
calculus), and the reading through the reference wire with a term in the plaquette curls
(roots 2320, 2377: `216 K + 4536 ρ H`), which the joint midpoint inequality in the form of
the wire (root 2368) carries as a share `93320 a` of the curl form. Here the path means
themselves are read at three fields, and the error is proportional to the displacement: it
holds a factor `ρ + 2 r` and no term in the curls.

## The constants at the values the hypotheses force

`132 (ρ + 2 r) ≤ 1` is the one condition. At `ρ = r = 10⁻³` the error of statement 5 is
`0.1095 (|Hc| + 10 R)`. The factor `10 R` stands for the ten fine links of a path, each
bounded by the supremum `R` of the displacement on the two blocks.

## The controls

At `H = 0` and `Hc = 0` the three pairs agree, both sides of statement 5 are zero and the
bound is `0 ≤ 0`. For a fine displacement that is the lattice gradient of a site function
constant on the blocks the linear form of every path is the coarse gradient of the function.
With that coarse gradient as `Hc` the difference `Hc - linStapledAvg H` is zero, and the
statement bounds the half difference of the path means by the error alone. The bound is not
of the second order in the field: at a background at the distance `ρ` from the unit the
first-order term of a path is turned by the background, which is the factor `ρ + 2 r`.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
kernel part of the joint midpoint inequality of the regional chart potential (root 2358) is a
squared distance of two path means, and with statement 5 it is `a / 8` times the squared
distance of the coarse displacement from the stapled average of the fine displacement, with
errors of the kind of a mass alone; the sharpness of a level then need not fall against the
sharpness of the level below.

## The names it supplies

`mem_unitaryGroup_of_val_eq`; `mem_unitaryGroup_of_val_eq_right`; `ulinS_link`;
`ulinS_link_inv`; `ulinS_size_nonneg`; `ulinS_congr_lin`; `ulinS_condStep`;
`ulinS_condStep_inv`; `linCondStep_le`; `stepSite1`; `stepSite2`; `stepSite3`;
`fineBlock4D_stepSites`; `linStapledPath_eq_steps`; `inv_staple_mul_eq`; `path_matrix_eq`;
`ulinS_of_word_small`; `ulinS_path`; `frobNorm_le_twoCellLinkRms`; `twoCellLinkRms_nonneg`;
`frobNorm_half_pathMean_sub_le`; `frobNorm_path_sub_one_le`;
`four_sq_sub_le_sq_of_half_sub_le`; `four_sq_linStapledAvg_sub_le_sq_pathMean_sub`.

## The proofs

(1) The letter of an exponential of root 2413 and the product rule of the triples, with the
background as a fixed unitary factor. (2) By the cases of the offset of the path. (3) A group
identity, and the word rule of root 2413 at eleven letters. (4) (3) with the letters of (1)
at the ten links of the path and the coarse value. (5) The mean over the 192 paths of (4),
and `|2 X|² ≥ 4 |D|² - 4 |D| E` for `|X - D| ≤ E / 2`.
-/

set_option autoImplicit false

namespace Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D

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
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
open Aperanton.LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D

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
open private condStepSite_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The letters of a chart link -/

/-- A matrix `X` with `U = W X` for two elements `U`, `W` of the matrix range is unitary. -/
theorem mem_unitaryGroup_of_val_eq (L : IsCompactConnectedSimpleLieGroup G)
    (W U : carrierRange L) {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (h : U.1.1 = W.1.1 * X) : X ∈ Matrix.unitaryGroup (Fin L.repDim) ℂ := by
  have hinv : (W⁻¹).1.1 * W.1.1 = 1 := by
    have h0 : W⁻¹ * W = 1 := inv_mul_cancel W
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h0
    exact h'
  have e1 : (W⁻¹ * U).1.1 = X := by
    change (W⁻¹).1.1 * U.1.1 = X
    rw [h, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  exact e1 ▸ (W⁻¹ * U).1.2

/-- A matrix `X` with `U = X W` for two elements `U`, `W` of the matrix range is unitary. -/
theorem mem_unitaryGroup_of_val_eq_right (L : IsCompactConnectedSimpleLieGroup G)
    (W U : carrierRange L) {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (h : U.1.1 = X * W.1.1) : X ∈ Matrix.unitaryGroup (Fin L.repDim) ℂ := by
  have hinv : W.1.1 * (W⁻¹).1.1 = 1 := by
    have h0 : W * W⁻¹ = 1 := mul_inv_cancel W
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h0
    exact h'
  have e1 : (U * W⁻¹).1.1 = X := by
    change U.1.1 * (W⁻¹).1.1 = X
    rw [h, Matrix.mul_assoc, hinv, Matrix.mul_one]
  exact e1 ▸ (U * W⁻¹).1.2

/-- **THE LETTER OF A CHART LINK.** For three elements `W exp (A + V)`, `W exp A`,
    `W exp (A - V)` of the matrix range with `W` within `ρ` of the unit,
    `frobNorm A + frobNorm V ≤ r` and `132 (ρ + 2 r) ≤ 1`: the plain linear part is `V + V`,
    within `2 (ρ + 2 r) frobNorm V` of the outer difference, and the middle matrix is within
    `ρ + 2 r` of the unit. -/
theorem ulinS_link (L : IsCompactConnectedSimpleLieGroup G)
    {W Up U0 Um : carrierRange L} {A V : Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {ρ r : ℝ}
    (hp : Up.1.1 = W.1.1 * NormedSpace.exp (A + V))
    (h0 : U0.1.1 = W.1.1 * NormedSpace.exp A)
    (hm : Um.1.1 = W.1.1 * NormedSpace.exp (A - V))
    (hWρ : frobNorm (W.1.1 - 1) ≤ ρ) (hr : frobNorm A + frobNorm V ≤ r)
    (hρr : 132 * (ρ + 2 * r) ≤ 1) :
    ULinS Up.1.1 U0.1.1 Um.1.1 (2 * frobNorm V) (3 * frobNorm V ^ 2) (V + V)
      (2 * (ρ + 2 * r) * frobNorm V) (ρ + 2 * r) := by
  have hv0 := frobNorm_nonneg V
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans hWρ
  have hAV : 2 * frobNorm A + frobNorm V ≤ 1 / 2 := by linarith
  have key := ulinS_exp_letter (W := W.1.1) (A := A) (V := V) (ρ := ρ) W.1.2 hWρ
    (mem_unitaryGroup_of_val_eq L W Up hp) (mem_unitaryGroup_of_val_eq L W U0 h0)
    (mem_unitaryGroup_of_val_eq L W Um hm) hAV
  rw [← hp, ← h0, ← hm] at key
  have hprod := mul_nonneg (sub_nonneg.mpr hr) hv0
  refine ulinS_mono key le_rfl le_rfl ?_ ?_
  · nlinarith [hprod]
  · linarith

/-- **THE LETTER OF THE INVERSE OF A CHART LINK.** For the inverses
    `exp (-(A + V)) W⁻¹`, `exp (-A) W⁻¹`, `exp (-(A - V)) W⁻¹` under the hypotheses of
    `ulinS_link`: the plain linear part is `-V + -V`, with the same bounds. -/
theorem ulinS_link_inv (L : IsCompactConnectedSimpleLieGroup G)
    {W Up U0 Um : carrierRange L} {A V : Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {ρ r : ℝ}
    (hp : (Up⁻¹).1.1 = NormedSpace.exp (-(A + V)) * (W⁻¹).1.1)
    (h0 : (U0⁻¹).1.1 = NormedSpace.exp (-A) * (W⁻¹).1.1)
    (hm : (Um⁻¹).1.1 = NormedSpace.exp (-(A - V)) * (W⁻¹).1.1)
    (hWρ : frobNorm (W.1.1 - 1) ≤ ρ) (hr : frobNorm A + frobNorm V ≤ r)
    (hρr : 132 * (ρ + 2 * r) ≤ 1) :
    ULinS (Up⁻¹).1.1 (U0⁻¹).1.1 (Um⁻¹).1.1 (2 * frobNorm V) (3 * frobNorm V ^ 2)
      (-V + -V) (2 * (ρ + 2 * r) * frobNorm V) (ρ + 2 * r) := by
  have hv0 := frobNorm_nonneg V
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans hWρ
  have hWi : frobNorm ((W⁻¹).1.1 - 1) ≤ ρ :=
    (frobNorm_unitary_inv_sub_one W.1).le.trans hWρ
  have eP : -(A + V) = -A + -V := by abel
  have eM : -(A - V) = -A - -V := by abel
  rw [eP] at hp
  rw [eM] at hm
  have hAV : 2 * frobNorm (-A) + frobNorm (-V) ≤ 1 / 2 := by
    rw [frobNorm_neg, frobNorm_neg]
    linarith
  have key := ulinS_exp_letter_right (W := (W⁻¹).1.1) (A := -A) (V := -V) (ρ := ρ)
    (W⁻¹).1.2 hWi
    (mem_unitaryGroup_of_val_eq_right L (W⁻¹) (Up⁻¹) hp)
    (mem_unitaryGroup_of_val_eq_right L (W⁻¹) (U0⁻¹) h0)
    (mem_unitaryGroup_of_val_eq_right L (W⁻¹) (Um⁻¹) hm) hAV
  rw [← hp, ← h0, ← hm, frobNorm_neg, frobNorm_neg] at key
  have hprod := mul_nonneg (sub_nonneg.mpr hr) hv0
  refine ulinS_mono key le_rfl le_rfl ?_ ?_
  · nlinarith [hprod]
  · linarith

/-- The size of a letter is not negative. -/
theorem ulinS_size_nonneg {d : ℕ} {P Z M S : Matrix (Fin d) (Fin d) ℂ} {h f g ζ : ℝ}
    (l : ULinS P Z M (2 * h) f S g ζ) : 0 ≤ h := by
  have h1 := utriple_first_nonneg l.lin.triple
  linarith

/-- The plain linear part of a triple may be replaced by an equal matrix. -/
theorem ulinS_congr_lin {d : ℕ} {P Z M S S' : Matrix (Fin d) (Fin d) ℂ} {e f g ζ : ℝ}
    (h : ULinS P Z M e f S g ζ) (hS : S = S') : ULinS P Z M e f S' g ζ := by
  subst hS
  exact h

/-- **THE LETTER OF A CONDITIONAL STEP.** The step along a link that is taken or not: the
    letter of the link, or the unit letter. -/
theorem ulinS_condStep (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    {Up U0 Um : Link4D Nf → carrierRange L}
    {Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {κ ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool)
    (hl : ULinS (Up (y, ν)).1.1 (U0 (y, ν)).1.1 (Um (y, ν)).1.1 (2 * frobNorm (Hf (y, ν)))
      (3 * frobNorm (Hf (y, ν)) ^ 2) (Hf (y, ν) + Hf (y, ν)) (κ * frobNorm (Hf (y, ν))) ζ₀) :
    ULinS (condStepHol Up y ν b).1.1 (condStepHol U0 y ν b).1.1 (condStepHol Um y ν b).1.1
      (2 * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b)
      (3 * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b ^ 2)
      (linCondStep Hf y ν b + linCondStep Hf y ν b)
      (κ * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b) ζ₀ := by
  cases b
  · change ULinS (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) 1 1 (2 * 0) (3 * 0 ^ 2)
      (0 + 0) (κ * 0) ζ₀
    rw [add_zero]
    exact ulinS_mono ulinS_one (by simp) (by simp) (by simp) hζ0
  · exact hl

/-- **THE LETTER OF THE INVERSE OF A CONDITIONAL STEP.** -/
theorem ulinS_condStep_inv (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    {Up U0 Um : Link4D Nf → carrierRange L}
    {Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {κ ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool)
    (hl : ULinS ((Up (y, ν))⁻¹).1.1 ((U0 (y, ν))⁻¹).1.1 ((Um (y, ν))⁻¹).1.1
      (2 * frobNorm (Hf (y, ν))) (3 * frobNorm (Hf (y, ν)) ^ 2) (-Hf (y, ν) + -Hf (y, ν))
      (κ * frobNorm (Hf (y, ν))) ζ₀) :
    ULinS ((condStepHol Up y ν b)⁻¹).1.1 ((condStepHol U0 y ν b)⁻¹).1.1
      ((condStepHol Um y ν b)⁻¹).1.1
      (2 * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b)
      (3 * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b ^ 2)
      (-linCondStep Hf y ν b + -linCondStep Hf y ν b)
      (κ * linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b) ζ₀ := by
  cases b
  · change ULinS ((1 : carrierRange L)⁻¹).1.1 ((1 : carrierRange L)⁻¹).1.1
      ((1 : carrierRange L)⁻¹).1.1 (2 * 0) (3 * 0 ^ 2) (-0 + -0) (κ * 0) ζ₀
    rw [inv_one, neg_zero, add_zero]
    exact ulinS_mono ulinS_one (by simp) (by simp) (by simp) hζ0
  · exact hl

/-- The size of a conditional step is at most a bound of the size of its link. -/
theorem linCondStep_le {Nf : Fin 4 → ℕ} (f : Link4D Nf → ℝ) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) {R : ℝ} (hR : 0 ≤ R) (h : f (y, ν) ≤ R) : linCondStep f y ν b ≤ R := by
  cases b
  · exact hR
  · exact h

/-! ## Section 2. The sites of the transverse path of a block -/

/-- The site of the transverse path of the block `w` after its first step. -/
def stepSite1 {Nc Nf : Fin 4 → ℕ} (w : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Site4D Nf :=
  condStepSite (dblSite4D (Nf := Nf) w) (σ 0) (η (σ 0))

/-- The site of the transverse path of the block `w` after its second step. -/
def stepSite2 {Nc Nf : Fin 4 → ℕ} (w : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Site4D Nf :=
  condStepSite (stepSite1 (Nf := Nf) w η σ) (σ 1) (η (σ 1))

/-- The site of the transverse path of the block `w` after its third step. -/
def stepSite3 {Nc Nf : Fin 4 → ℕ} (w : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Site4D Nf :=
  condStepSite (stepSite2 (Nf := Nf) w η σ) (σ 2) (η (σ 2))

/-- The four sites at which the transverse path of a block takes its steps lie in the
    block. -/
theorem fineBlock4D_stepSites {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    fineBlock4D hNf (dblSite4D (Nf := Nf) w) = w ∧
      fineBlock4D hNf (stepSite1 (Nf := Nf) w η σ) = w ∧
      fineBlock4D hNf (stepSite2 (Nf := Nf) w η σ) = w ∧
      fineBlock4D hNf (stepSite3 (Nf := Nf) w η σ) = w := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
    (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
  have hs1 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
    (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
  have hs2 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
    (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy0]
    exact fineBlock4D_blockSite4D hNf w ζ0
  · unfold stepSite1
    rw [hy0, hs0]
    exact fineBlock4D_blockSite4D hNf w _
  · unfold stepSite2 stepSite1
    rw [hy0, hs0, hs1]
    exact fineBlock4D_blockSite4D hNf w _
  · unfold stepSite3 stepSite2 stepSite1
    rw [hy0, hs0, hs1, hs2]
    exact fineBlock4D_blockSite4D hNf w _

/-- The linear form of a stapled path of a field of matrices as the sums over its steps. -/
theorem linStapledPath_eq_steps {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath A ℓ η σ =
      (linCondStep A (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)) +
          linCondStep A (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)) +
          linCondStep A (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)) +
          linCondStep A (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3))) +
        (A (blockSite4D ℓ.1 η, ℓ.2) + A (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)) -
        (linCondStep A (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)) +
          linCondStep A (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1)) +
          linCondStep A (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2)) +
          linCondStep A (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3))) :=
  rfl

/-! ## Section 3. The word of a path of a coarse link -/

/-- The inverse of a stapled path times an element, as a product of eleven factors. -/
theorem inv_staple_mul_eq {H : Type*} [Group H] (c0 c1 c2 c3 u1 u2 d0 d1 d2 d3 v : H) :
    (c0 * c1 * c2 * c3 * (u1 * u2) * (d0 * d1 * d2 * d3)⁻¹)⁻¹ * v =
      d0 * (d1 * (d2 * (d3 * (u2⁻¹ * (u1⁻¹ * (c3⁻¹ * (c2⁻¹ * (c1⁻¹ *
        (c0⁻¹ * (v * 1)))))))))) := by
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_one]

/-- **THE MATRIX OF A PATH AS A WORD.** The matrix of the inverse of a path of a coarse link
    times an element of the matrix range is the product of the matrices of four conditional
    steps at the far block, of the inverses of the two links of the wire, of the inverses of
    the four conditional steps at the near block, and of the element. -/
theorem path_matrix_eq (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    ((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 =
      (condStepHol U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0))).1.1 *
      ((condStepHol U (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1))).1.1 *
      ((condStepHol U (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2))).1.1 *
      ((condStepHol U (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3))).1.1 *
      (((U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))⁻¹).1.1 *
      (((U (blockSite4D ℓ.1 η, ℓ.2))⁻¹).1.1 *
      (((condStepHol U (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)))⁻¹).1.1 *
      (((condStepHol U (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)))⁻¹).1.1 *
      (((condStepHol U (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)))⁻¹).1.1 *
      (((condStepHol U (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)))⁻¹).1.1 *
      (v.1.1 * 1)))))))))) := by
  have h : (stapledPathHolonomy U ℓ η σ)⁻¹ * v =
      condStepHol U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)) *
      (condStepHol U (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1)) *
      (condStepHol U (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2)) *
      (condStepHol U (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3)) *
      ((U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))⁻¹ *
      ((U (blockSite4D ℓ.1 η, ℓ.2))⁻¹ *
      ((condStepHol U (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)))⁻¹ *
      ((condStepHol U (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)))⁻¹ *
      ((condStepHol U (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)))⁻¹ *
      ((condStepHol U (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)))⁻¹ *
      (v * 1)))))))))) :=
    inv_staple_mul_eq
      (condStepHol U (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)))
      (condStepHol U (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)))
      (condStepHol U (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)))
      (condStepHol U (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)))
      (U (blockSite4D ℓ.1 η, ℓ.2)) (U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
      (condStepHol U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)))
      (condStepHol U (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1)))
      (condStepHol U (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2)))
      (condStepHol U (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3))) v
  have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h
  exact h'

/-- **A WORD OF AT MOST ELEVEN SMALL LETTERS.** For a word of `k ≤ 11` letters with the
    constants `κ = 2 q`, `ζ₀ = q`, `132 q ≤ 1`, the sum `T` of the sizes at most `11 r` with
    `2 r ≤ q`, and `T ≤ B`: the three products are a triple with the bounds
    `(2 B, 4 B²)`, the sum of the plain linear parts of the letters is within `73 q B` of
    the outer difference, and the middle product is within `11 q` of the unit. -/
theorem ulinS_of_word_small {d : ℕ} {P Z M S : Matrix (Fin d) (Fin d) ℂ} {q r T B : ℝ}
    {k : ℕ} (w : ULinWord (2 * q) q P Z M S T k) (hq0 : 0 ≤ q) (hq : 132 * q ≤ 1)
    (hk : (k : ℝ) ≤ 11) (hr0 : 0 ≤ r) (h2r : 2 * r ≤ q) (hTr : T ≤ 11 * r) (hTB : T ≤ B) :
    ULinS P Z M (2 * B) (4 * B ^ 2) S (73 * q * B) (11 * q) := by
  have hT0 : 0 ≤ T := ulinWord_total_nonneg w
  have hr264 : r ≤ 1 / 264 := by linarith
  have hT2 : T ^ 2 ≤ (11 * r) ^ 2 := pow_le_pow_left₀ hT0 hTr 2
  have hrr : r * r ≤ r * (1 / 264) := mul_le_mul_of_nonneg_left hr264 hr0
  have h20 : 20 * T ^ 2 ≤ 5 * q := by nlinarith [hT2, hrr]
  have hkq : (k : ℝ) * q ≤ 11 * q := mul_le_mul_of_nonneg_right hk hq0
  have hw := ulinS_of_word (by linarith) hq0 w (by linarith) (by linarith)
  have hqT : 0 ≤ q * T := mul_nonneg hq0 hT0
  have h3 : 20 * T ^ 2 * T ≤ 5 * q * T := mul_le_mul_of_nonneg_right h20 hT0
  have hkqT : (k : ℝ) * (q * T) ≤ 11 * (q * T) := mul_le_mul_of_nonneg_right hk hqT
  have hqTB : q * T ≤ q * B := mul_le_mul_of_nonneg_left hTB hq0
  have hTB2 : T ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hT0 hTB 2
  refine ulinS_mono hw ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · nlinarith [h3, hkqT, hqTB]
  · linarith

/-! ## Section 4. A path of a coarse link at three fine fields and three coarse values -/

set_option maxHeartbeats 1600000 in
-- The statement assembles the eleven letters of a path into one word and reads the word
-- through the matrix of the path and the linear form of the path; the elaboration exceeds
-- the default limit.
/-- **A PATH OF A COARSE LINK AS A TRIPLE NEAR THE UNIT.** For three fine fields
    `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse values `Vc exp (Mc ± Hc)`,
    `Vc exp Mc`, with the backgrounds within `ρ` of the unit on the links of the two blocks
    of the coarse link and at the coarse link, the norms of the chart at most `r`,
    `132 (ρ + 2 r) ≤ 1`, and `R` a bound of the norms of `Hf` on the links of the two
    blocks: the matrices of the inverse of a path times the coarse value at the three pairs
    are a triple with the bounds `2 (frobNorm Hc + 10 R)` and `4 (frobNorm Hc + 10 R)²`;
    twice `Hc - linStapledPath Hf ℓ η σ` is within
    `73 (ρ + 2 r) (frobNorm Hc + 10 R)` of the outer difference; and the middle matrix is
    within `11 (ρ + 2 r)` of the unit. -/
theorem ulinS_path
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {ρ r R : ℝ} (hR0 : 0 ≤ R) (hρr : 132 * (ρ + 2 * r) ≤ 1)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    (hbg : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hHR : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm (Hf e) ≤ R)
    (Vc vp vm v0 : carrierRange L) (Mc Hc : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hcbg : frobNorm (Vc.1.1 - 1) ≤ ρ) (hMHc : frobNorm Mc + frobNorm Hc ≤ r)
    (hvp : vp.1.1 = Vc.1.1 * NormedSpace.exp (Mc + Hc))
    (hv0 : v0.1.1 = Vc.1.1 * NormedSpace.exp Mc)
    (hvm : vm.1.1 = Vc.1.1 * NormedSpace.exp (Mc - Hc))
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    ULinS (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1)
      (2 * (frobNorm Hc + 10 * R)) (4 * (frobNorm Hc + 10 * R) ^ 2)
      ((Hc - linStapledPath Hf ℓ η σ) + (Hc - linStapledPath Hf ℓ η σ))
      (73 * (ρ + 2 * r) * (frobNorm Hc + 10 * R)) (11 * (ρ + 2 * r)) := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans hcbg
  have hr0 : 0 ≤ r := (add_nonneg (frobNorm_nonneg Mc) (frobNorm_nonneg Hc)).trans hMHc
  have hq0 : 0 ≤ ρ + 2 * r := by linarith
  have hHr : ∀ e, frobNorm (Hf e) ≤ r := fun e ↦ by
    have h1 := hMH_norm e
    have h2 := frobNorm_nonneg (Mf e)
    linarith
  have hHcr : frobNorm Hc ≤ r := by
    have h2 := frobNorm_nonneg Mc
    linarith
  -- the letters of the links of the two blocks
  have hfw : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      ULinS (Up e).1.1 (U0 e).1.1 (Um e).1.1 (2 * frobNorm (Hf e))
        (3 * frobNorm (Hf e) ^ 2) (Hf e + Hf e) (2 * (ρ + 2 * r) * frobNorm (Hf e))
        (ρ + 2 * r) := fun e he ↦
    ulinS_link L (hUp_val e).1 (hU0_val e).1 (hUm_val e).1 (hbg e he) (hMH_norm e) hρr
  have hin : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      ULinS ((Up e)⁻¹).1.1 ((U0 e)⁻¹).1.1 ((Um e)⁻¹).1.1 (2 * frobNorm (Hf e))
        (3 * frobNorm (Hf e) ^ 2) (-Hf e + -Hf e) (2 * (ρ + 2 * r) * frobNorm (Hf e))
        (ρ + 2 * r) := fun e he ↦
    ulinS_link_inv L (hUp_val e).2 (hU0_val e).2 (hUm_val e).2 (hbg e he) (hMH_norm e) hρr
  -- the sites of the path lie in the two blocks
  obtain ⟨n0, n1, n2, n3⟩ := fineBlock4D_stepSites hNf ℓ.1 η σ
  obtain ⟨f0, f1, f2, f3⟩ := fineBlock4D_stepSites hNf (shiftSite4D ℓ.1 ℓ.2) η σ
  have hz1 : fineBlock4D hNf (blockSite4D (Nf := Nf) ℓ.1 η) = ℓ.1 :=
    fineBlock4D_blockSite4D hNf ℓ.1 η
  have hz2 : fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) = ℓ.1 := by
    rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
    exact fineBlock4D_blockSite4D hNf ℓ.1 _
  -- the sizes of the conditional steps
  have hcr : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b ≤ r := fun y ν b ↦
    linCondStep_le _ y ν b hr0 (hHr (y, ν))
  have hcR : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      (fineBlock4D hNf y = ℓ.1 ∨ fineBlock4D hNf y = shiftSite4D ℓ.1 ℓ.2) →
      linCondStep (fun e : Link4D Nf ↦ frobNorm (Hf e)) y ν b ≤ R := fun y ν b hy ↦
    linCondStep_le _ y ν b hR0 (hHR (y, ν) hy)
  -- the eleven letters
  have a1 := ulinS_condStep L (Hf := Hf) hq0 (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
    (σ 0) (η (σ 0)) (hfw (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2), σ 0) (Or.inr f0))
  have a2 := ulinS_condStep L (Hf := Hf) hq0 (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ)
    (σ 1) (η (σ 1)) (hfw (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 1) (Or.inr f1))
  have a3 := ulinS_condStep L (Hf := Hf) hq0 (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ)
    (σ 2) (η (σ 2)) (hfw (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 2) (Or.inr f2))
  have a4 := ulinS_condStep L (Hf := Hf) hq0 (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ)
    (σ 3) (η (σ 3)) (hfw (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 3) (Or.inr f3))
  have a5 := hin (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) (Or.inl hz2)
  have a6 := hin (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) (Or.inl hz1)
  have a7 := ulinS_condStep_inv L (Hf := Hf) hq0 (stepSite3 (Nf := Nf) ℓ.1 η σ)
    (σ 3) (η (σ 3)) (hin (stepSite3 (Nf := Nf) ℓ.1 η σ, σ 3) (Or.inl n3))
  have a8 := ulinS_condStep_inv L (Hf := Hf) hq0 (stepSite2 (Nf := Nf) ℓ.1 η σ)
    (σ 2) (η (σ 2)) (hin (stepSite2 (Nf := Nf) ℓ.1 η σ, σ 2) (Or.inl n2))
  have a9 := ulinS_condStep_inv L (Hf := Hf) hq0 (stepSite1 (Nf := Nf) ℓ.1 η σ)
    (σ 1) (η (σ 1)) (hin (stepSite1 (Nf := Nf) ℓ.1 η σ, σ 1) (Or.inl n1))
  have a10 := ulinS_condStep_inv L (Hf := Hf) hq0 (dblSite4D (Nf := Nf) ℓ.1)
    (σ 0) (η (σ 0)) (hin (dblSite4D (Nf := Nf) ℓ.1, σ 0) (Or.inl n0))
  have a11 := ulinS_link L hvp hv0 hvm hcbg hMHc hρr
  -- the word
  have w := ULinWord.cons (ulinS_size_nonneg a1) a1
    (ULinWord.cons (ulinS_size_nonneg a2) a2
    (ULinWord.cons (ulinS_size_nonneg a3) a3
    (ULinWord.cons (ulinS_size_nonneg a4) a4
    (ULinWord.cons (ulinS_size_nonneg a5) a5
    (ULinWord.cons (ulinS_size_nonneg a6) a6
    (ULinWord.cons (ulinS_size_nonneg a7) a7
    (ULinWord.cons (ulinS_size_nonneg a8) a8
    (ULinWord.cons (ulinS_size_nonneg a9) a9
    (ULinWord.cons (ulinS_size_nonneg a10) a10
    (ULinWord.cons (ulinS_size_nonneg a11) a11
    (ULinWord.nil)))))))))))
  have hres := ulinS_of_word_small (B := frobNorm Hc + 10 * R) w hq0 hρr (by norm_num) hr0
    (by linarith)
    (by
      linarith [
      hcr (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)),
      hcr (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1)),
      hcr (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2)),
      hcr (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3)),
      hHr (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2),
      hHr (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2),
      hcr (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)),
      hcr (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)),
      hcr (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)),
      hcr (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)),
      hHcr])
    (by
      linarith [
      hcR (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)) (Or.inr f0),
      hcR (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1)) (Or.inr f1),
      hcR (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2)) (Or.inr f2),
      hcR (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3)) (Or.inr f3),
      hHR (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) (Or.inl hz2),
      hHR (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) (Or.inl hz1),
      hcR (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)) (Or.inl n3),
      hcR (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)) (Or.inl n2),
      hcR (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)) (Or.inl n1),
      hcR (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)) (Or.inl n0)])
  rw [path_matrix_eq L Up ℓ η σ vp, path_matrix_eq L U0 ℓ η σ v0,
    path_matrix_eq L Um ℓ η σ vm]
  refine ulinS_congr_lin hres ?_
  rw [linStapledPath_eq_steps]
  abel

/-! ## Section 5. The mean over the paths -/

/-- The norm of a link of the two blocks of a coarse link is at most the two-cell norm. -/
theorem frobNorm_le_twoCellLinkRms {d : ℕ} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) (e : Link4D Nf)
    (he : fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) :
    frobNorm (Hf e) ≤ twoCellLinkRms_lbrc hNf Hf ℓ := by
  unfold twoCellLinkRms_lbrc
  have hA : 0 ≤ ∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : frobNorm (Hf e) ^ 2 ≤ (∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
      ∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2 := by
    rcases he with he | he
    · have hmem : e ∈ blockLinkFinset hNf ℓ.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have h1 : frobNorm (Hf e) ^ 2 ≤ ∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2 :=
        Finset.single_le_sum (f := fun e ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      linarith
    · have hmem : e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have h1 : frobNorm (Hf e) ^ 2 ≤
          ∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2 :=
        Finset.single_le_sum (f := fun e ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- The two-cell norm is not negative. -/
theorem twoCellLinkRms_nonneg {d : ℕ} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) :
    0 ≤ twoCellLinkRms_lbrc hNf Hf ℓ := by
  unfold twoCellLinkRms_lbrc
  exact Real.sqrt_nonneg _

set_option maxHeartbeats 800000 in
-- The statement reads the mean over the 192 paths through five rules of the mean; the
-- elaboration exceeds the default limit.
/-- **THE HALF DIFFERENCE OF THE MEANS OF THE PATHS AGAINST ITS LINEAR FORM.** Under the
    hypotheses of `ulinS_path`: half the difference of the means of the paths of a coarse
    link at the two outer pairs is within `73/2 (ρ + 2 r) (frobNorm Hc + 10 R)` of
    `Hc - linStapledAvg Hf ℓ`. -/
theorem frobNorm_half_pathMean_sub_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {ρ r R : ℝ} (hR0 : 0 ≤ R) (hρr : 132 * (ρ + 2 * r) ≤ 1)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    (hbg : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hHR : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm (Hf e) ≤ R)
    (Vc vp vm v0 : carrierRange L) (Mc Hc : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hcbg : frobNorm (Vc.1.1 - 1) ≤ ρ) (hMHc : frobNorm Mc + frobNorm Hc ≤ r)
    (hvp : vp.1.1 = Vc.1.1 * NormedSpace.exp (Mc + Hc))
    (hv0 : v0.1.1 = Vc.1.1 * NormedSpace.exp Mc)
    (hvm : vm.1.1 = Vc.1.1 * NormedSpace.exp (Mc - Hc)) :
    frobNorm ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ vp - pathMeanMat L Um ℓ vm) -
        (Hc - linStapledAvg Hf ℓ)) ≤
      73 / 2 * (ρ + 2 * r) * (frobNorm Hc + 10 * R) := by
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((1 / 2 : ℝ) • ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
          ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1) -
        ((Hc - linStapledPath Hf ℓ η σ) + (Hc - linStapledPath Hf ℓ η σ)))) ≤
        73 / 2 * (ρ + 2 * r) * (frobNorm Hc + 10 * R) := fun η hη σ ↦ by
    have h := (ulinS_path L hNf V_bg Up Um U0 Mf Hf hR0 hρr hMH_norm
      hUp_val hUm_val hU0_val ℓ hbg hHR Vc vp vm v0 Mc Hc hcbg hMHc hvp hv0 hvm hη σ).lin.lin
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have key := frobNorm_pathMean_le ℓ.2 _ hpath
  rw [pathMean_smul, pathMean_sub, pathMean_sub, pathMean_add, pathMean_sub,
    pathMean_const] at key
  have e : ∀ A B C : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (1 / 2 : ℝ) • (A - B - (C + C)) = (1 / 2 : ℝ) • (A - B) - C := fun A B C ↦ by
    rw [smul_sub (1 / 2 : ℝ) (A - B) (C + C), ← two_smul ℝ C, smul_smul]
    norm_num
  rw [e] at key
  exact key

/-- **THE THREE PATHS NEAR THE UNIT.** Under the hypotheses of `ulinS_path`: the matrix of
    a path at the middle pair is within `11 (ρ + 2 r)` of the unit, and at each outer pair
    within `11 (ρ + 2 r) + 2 (frobNorm Hc + 10 R)`. -/
theorem frobNorm_path_sub_one_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {ρ r R : ℝ} (hR0 : 0 ≤ R) (hρr : 132 * (ρ + 2 * r) ≤ 1)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    (hbg : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hHR : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm (Hf e) ≤ R)
    (Vc vp vm v0 : carrierRange L) (Mc Hc : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hcbg : frobNorm (Vc.1.1 - 1) ≤ ρ) (hMHc : frobNorm Mc + frobNorm Hc ≤ r)
    (hvp : vp.1.1 = Vc.1.1 * NormedSpace.exp (Mc + Hc))
    (hv0 : v0.1.1 = Vc.1.1 * NormedSpace.exp Mc)
    (hvm : vm.1.1 = Vc.1.1 * NormedSpace.exp (Mc - Hc))
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1 - 1) ≤ 11 * (ρ + 2 * r) ∧
      frobNorm (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 - 1) ≤
        11 * (ρ + 2 * r) + 2 * (frobNorm Hc + 10 * R) ∧
      frobNorm (((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1 - 1) ≤
        11 * (ρ + 2 * r) + 2 * (frobNorm Hc + 10 * R) := by
  have h := ulinS_path L hNf V_bg Up Um U0 Mf Hf hR0 hρr hMH_norm
      hUp_val hUm_val hU0_val ℓ hbg hHR Vc vp vm v0 Mc Hc hcbg hMHc hvp hv0 hvm hη σ
  have h0 := h.mid
  have hp := h.lin.triple.firstP
  have hm := h.lin.triple.firstM
  refine ⟨h0, ?_, ?_⟩
  · have e1 : ((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 - 1 =
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
          ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1) +
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1 - 1) := by abel
    rw [e1]
    have t := frobNorm_add_le
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
        ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1 - 1)
    linarith
  · have e1 : ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1 - 1 =
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1 -
          ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1) +
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1 - 1) := by abel
    rw [e1]
    have t := frobNorm_add_le
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1 -
        ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1 - 1)
    linarith

/-- **THE SQUARE OF A DIFFERENCE FROM BELOW BY ITS LINEAR FORM.** If half of `X` is within
    `E / 2` of `D`, then `4 frobNorm D ² - 4 frobNorm D E ≤ frobNorm X ²`. -/
theorem four_sq_sub_le_sq_of_half_sub_le {d : ℕ} {X D : Matrix (Fin d) (Fin d) ℂ} {E : ℝ}
    (h : frobNorm ((1 / 2 : ℝ) • X - D) ≤ E / 2) :
    4 * frobNorm D ^ 2 - 4 * frobNorm D * E ≤ frobNorm X ^ 2 := by
  have hD0 := frobNorm_nonneg D
  have e1 : D = (1 / 2 : ℝ) • X - ((1 / 2 : ℝ) • X - D) := by abel
  have h1 := frobNorm_sub_le ((1 / 2 : ℝ) • X) ((1 / 2 : ℝ) • X - D)
  rw [← e1, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have hx : 2 * frobNorm D - E ≤ frobNorm X := by linarith
  by_cases hc : E ≤ 2 * frobNorm D
  · have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hc) hx 2
    nlinarith [h2, sq_nonneg E]
  · have hc' : 2 * frobNorm D < E := not_le.mp hc
    have h3 : 0 ≤ frobNorm D * (E - 2 * frobNorm D) := mul_nonneg hD0 (by linarith)
    nlinarith [h3, sq_nonneg (frobNorm X), sq_nonneg (frobNorm D)]

/-- **THE SQUARE OF THE DIFFERENCE OF THE MEANS OF THE PATHS FROM BELOW.** Under the
    hypotheses of `ulinS_path`, with `D = Hc - linStapledAvg Hf ℓ` and
    `E = 73 (ρ + 2 r) (frobNorm Hc + 10 R)`:
    `4 frobNorm D ² - 4 frobNorm D E` is at most the square of the norm of the difference
    of the means of the paths at the two outer pairs. -/
theorem four_sq_linStapledAvg_sub_le_sq_pathMean_sub
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {ρ r R : ℝ} (hR0 : 0 ≤ R) (hρr : 132 * (ρ + 2 * r) ≤ 1)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    (hbg : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hHR : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm (Hf e) ≤ R)
    (Vc vp vm v0 : carrierRange L) (Mc Hc : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hcbg : frobNorm (Vc.1.1 - 1) ≤ ρ) (hMHc : frobNorm Mc + frobNorm Hc ≤ r)
    (hvp : vp.1.1 = Vc.1.1 * NormedSpace.exp (Mc + Hc))
    (hv0 : v0.1.1 = Vc.1.1 * NormedSpace.exp Mc)
    (hvm : vm.1.1 = Vc.1.1 * NormedSpace.exp (Mc - Hc)) :
    4 * frobNorm (Hc - linStapledAvg Hf ℓ) ^ 2 -
        4 * frobNorm (Hc - linStapledAvg Hf ℓ) *
          (73 * (ρ + 2 * r) * (frobNorm Hc + 10 * R)) ≤
      frobNorm (pathMeanMat L Up ℓ vp - pathMeanMat L Um ℓ vm) ^ 2 := by
  have h := frobNorm_half_pathMean_sub_le L hNf V_bg Up Um U0 Mf Hf hR0 hρr hMH_norm
      hUp_val hUm_val hU0_val ℓ hbg hHR Vc vp vm v0 Mc Hc hcbg hMHc hvp hv0 hvm
  exact four_sq_sub_le_sq_of_half_sub_le (by linarith)

end

end Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
