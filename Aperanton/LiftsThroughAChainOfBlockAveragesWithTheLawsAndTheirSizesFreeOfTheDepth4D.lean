/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
import Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D

/-!
# The lifts through a chain of block averages with the one-step laws

Namespace
`Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D`.

## What it binds

`StepLaws`, `NearWeights`, `pullOf`, `cornerLin`, `mixLin`, `stepLaws_mixLin` (root 2827): the laws
of one linear block average `S`, a weight of the coarse sites and one of the fine sites near each
other, the pull of a current through `S`, and the averages between the mean of the stapled averages
over the reflections (share 0) and the stapled average (share 1); `gaugedPot` (root 2668): the
potential of a level in the gauge of the lifts; `SlopedWeights`, `distWeight` (root 2771): the
exponentials of the distance at the levels of a box; `TailedLift` (root 2780): the sizes and the
tail of the lift of one coarse link that the third derivative of a level reads.

## What it proves

1. ONE AVERAGE WITH THE LAWS. It reads a field without curl as the stapled average does
   (`eq_stapAvg_of_closed`); it differs from the stapled average and from the average over the
   sixteen offsets by curls (`sub_stapAvg_le`, `sub_allOffsetsAvg_le`); the pull of a current with
   zero pairing on the fields without curl is again one (`closedNull_pullOf`); a weight passes
   through it up to its steps (`abs_wPair_avg_sub_le`).
2. A CHAIN (`AvgChain N S J a h u`): `J` block averages, one for each step, with the sharpnesses
   `a j`; the current `h` of a level is the pull of the one before, the potential `u` of a level is
   the average of the next one plus `(a j)⁻¹ h j`, and at the finest level the current is the one of
   the curl form at the potential.
3. THE SIZES AT EVERY LEVEL, FOR ANY AVERAGES WITH THE LAWS. The curl form of the potential of every
   level from the finest one and the currents (`AvgChain.wCurlSq_level_le`); the energy with a
   weight at every level (`AvgChain.energy_le`); the Maxwell current of the coarsest potential is at
   most `curlCost amin` times the coarsest current (`AvgChain.maxwellCur_le`);
   `AvgChain.weighted_bounds`: with weights of a slope up to `avgSlope amin amax`, at every level
   the curl form of the potential, `4⁻ⁱ` times its squared norm in the gauge of the lifts and `4ⁱ`
   times the squared norm of the current are at most `avgConst amin amax` times the squared norm of
   the coarsest potential.
4. THE LIFT OF ONE COARSE LINK (`AvgChain.link_decay`, `AvgChain.tailedLift`): currents and
   potentials fall exponentially in the distance, at a rate of the sharpnesses alone, and the
   potential of the level `m` is a `TailedLift` with numbers of the sharpnesses alone.
5. EXISTENCE AND THE FORM. Every coarse field is the coarsest potential of a chain that is linear in
   it (`exists_linear_avgChain`); the pairing of the current with the coarse field is symmetric
   (`AvgChain.pairing_symm`) and is the least energy of the fields of the levels above the coarse
   field (`AvgChain.pairing_le`): the quadratic form of `J` block steps through the averages.
6. THE AVERAGES BETWEEN THE TWO (`exists_tailedLifts_mixLin`): with one share in `[0, 1]` for each
   step the lifts of every coarse link exist with these sizes and this tail.

## The proof

Every step that the chain of the stapled averages reads (roots 2771, 2773, 2775, 2780) is a law of
`StepLaws`: an average with the laws is the stapled average up to curls, so the potentials of a
chain are the average over the sixteen offsets of the next one up to curls and currents, and those
average with a factor below one modulo gradients. The energy is one telescoping sum, in which the
steps of the weights stand against the slope. The shifts of the coarsest box act on a chain, and the
sum over the shifted chains is the Maxwell current. The tail is the weighted bound at the weight
`exp (γ 2⁻ⁱ distance)`. The least energy is convexity of the square.

## The row

Roots 2771, 2773, 2775 and 2780 have these statements for the stapled average at every step; here
they hold for any averages with the laws, a different one at every step, and the numbers do not see
which.

## The constants at the values the hypotheses force

At `amin = amax = 1`: `endConst = 4 10¹⁹`, `avgConst = 8 10²⁰`, `avgSlope = 1.25 10⁻²⁴`,
`curlCost = 2901700`. They are divided by nothing: the statements ask that they are free of the
depth, of the box and of the averages, and a step of `m` block averages reads them at one fixed `m`.

## The controls

With the stapled average at every step the chain is the one of roots 2771, 2773 and 2775. For the
averages that vanish the relation of two levels gives `h j = a j u j`, the sharpness times the
potential. The forged claim states the least energy against fields that do not start at the coarse
field: at the fields zero its right side is zero, while the pairing of a current with its coarse
field is positive.

## The field it works towards

The model of a chain of block steps with the averages between the two ends: the exact lifts of the
joint potential, the second and the third derivative of a level at every share, and from them the
second invariant `margAniso` (root 2782) of the member `form` of `LevelBounds` (root 2727); through
`su2_chartModulusOfLevelWeights` (root 2727) for the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371),
the second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`weightNear_of_near`; `wNormSq_sub_comm`; `wNormSq_add_le_two`; `wNormSq_add_le_five`;
`eq_corner_of_closed`; `eq_stapAvg_of_closed`; `closedNull_pullOf`; `closedNull_of_pullOf`;
`sub_allOffsetsAvg_le`; `sub_stapAvg_le`; `abs_weight_step_le`; `abs_wPair_avg_sub_le`;
`wLongSq_le`; `wNormSq_le_pullSize`; `AvgChain`; `AvgChain.null`; `AvgChain.pullSize_level_le`;
`AvgChain.exists_split`; `AvgChain.wCurlSq_level_le`; `wPair_add_smul`; `AvgChain.energy_le`;
`AvgChain.energy_one`; `curlCost`; `curlCost_pos`; `AvgChain.curl_le_energy`; `pullOf_shiftField`;
`pullOf_sub`; `shiftSeq`; `curlPair_shift_sub`; `AvgChain.shift_sub`; `AvgChain.maxwellCur_le`;
`AvgChain.drop`; `nearWeights_distWeight`; `prod_exp_half_le`; `endConst`; `endConst_ge`;
`avgSlope`; `avgConst`; `avgSlope_pos`; `avgConst_pos`; `avgSlope_mul`; `avgSlope_le`;
`AvgChain.gauged`; `stepFactor`; `stepFactor_pow_le`; `prod_stepFactor_pow_le`;
`prod_stepFactor_le`; `AvgChain.current_le`; `AvgChain.levels_le`; `close_energy`;
`AvgChain.energy_close`; `AvgChain.weighted_bounds`; `AvgChain.three_sizes`;
`AvgChain.link_decay`; `avgAmp`; `avgRate`; `avgRate_pos`; `avgRate_le`; `avgAmp_pos`;
`AvgChain.tailedLift`; `exists_linear_chain_of`; `exists_linear_avgChain`; `linkPair_add_smul`;
`AvgChain.pairing`; `AvgChain.pairing_symm`; `AvgChain.pairing_le`; `exists_tailedLifts`;
`exists_tailedLifts_mixLin`.

## The domain of the statements

Every box, every depth, every sequence of sharpnesses in a compact interval of positive numbers,
every sequence of linear averages with the laws, the averages between the mean over the reflections
and the stapled average among them.
-/

set_option autoImplicit false

namespace Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm siteInfDist_triangle siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm allOffsetsAvg)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg)
open Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D
  (crossLift stapAvg_crossLift coarseCurlForm_crossLift)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
  (backDiff backDiff_apply)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq wLongSq wNormSq_one)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
  (wPair wPair_self wPair_one wCurlSq wCurlSq_one curlFaceTerm curlFaceTerm_const
    wPair_eq_wCurlSq_add)
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
  (wNormSq_eq_sum_links abs_curlFaceTerm_le)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
  (gaugeSeq gaugeSeq_dbl gaugedPot gaugedPot_zero wCurlSq_gaugedPot curlPair_gaugedPot)
open Aperanton.SixteenOffsetAverageInWeightedNorms4D
  (WeightNear sum_weight_allOffsetsAvg_sub_corner_sq_le wCurlSq_allOffsetsAvg_le
    wCurlSq_le_wNormSq wNormSq_add_le_par wCurlSq_add_le)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair curlPair_self ClosedNull closedNull_of_isPull linkPair_sub_right curlMapLin)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (linkPair_comm)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (linPlaqCurl_sub_fields)
open Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
  (shiftField linPlaqCurl_shiftField)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (two_linkPair_le linkPair_latticeGrad_of_closedNull)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
  (linkDiv linkLap linkLap_eq diffField linkPair_shift_right linkPair_sub_first linkPair_linkLap
    sum_coarseCurlForm_diffField maxwellCur_sub_latticeGrad)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
  (SlopedWeights slopedWeights_one cornerSeq distWeight siteInfDist_block_both
    slopedWeights_distWeight exp_le_of_mul_one_sub half_pow_le_one exp_slope_le wNormSq_smul_eq
    wCurlSq_add_latticeGrad wNormSq_gaugedPot_level_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (exp_le_double_step sloped_step_abs wPair_le_young)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum curlPair_eq_sum eq_of_sum_mul_eq exists_linear_adjoint
    exists_linear_minimiser curlPair_of_closed wNormSq_single distWeight_zero_self
    weight_mul_sq_le_wNormSq abs_le_of_exp_mul_sq_le linkPair_single_one)
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D (FieldSizes)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (TailedLift linkNormSq_single_one)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (siteInfDist_dbl_dbl_le)
open Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D

noncomputable section

open scoped BigOperators

/-! ## Section 1. One average with the laws: closed fields, currents, and a weight that passes -/

section OneStep

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {p : ℕ} {ω : Site4D Nc → ℝ} {ω' : Site4D Nf → ℝ}
  {Λ : ℝ}

/-- Near weights are near on the block of a coarse site and up to two steps from it. -/
theorem weightNear_of_near (hNf : ∀ μ, Nf μ = 2 * Nc μ) (hw : NearWeights ω ω' Λ) :
    WeightNear ω ω' Λ := by
  intro x ξ
  have h0 : siteInfDist (blockSite4D (Nf := Nf) x ξ) (dblSite4D (Nf := Nf) x) ≤ 1 := by
    have h := siteInfDist_dbl_block_le hNf (blockSite4D (Nf := Nf) x ξ)
    rwa [fineBlock4D_blockSite4D hNf] at h
  have hs : ∀ (y : Site4D Nf) (μ : Fin 4), siteInfDist (shiftSite4D y μ) (dblSite4D (Nf := Nf) x) ≤
      siteInfDist y (dblSite4D (Nf := Nf) x) + 1 := by
    intro y μ
    have h1 := siteInfDist_triangle (shiftSite4D y μ) y (dblSite4D (Nf := Nf) x)
    have h2 := siteInfDist_shiftSite4D_le_one y μ
    rw [siteInfDist_symm] at h2
    omega
  refine ⟨(hw.near x _ (h0.trans (by norm_num))).1, fun μ ↦ ?_⟩
  have h1 := hs (blockSite4D (Nf := Nf) x ξ) μ
  refine ⟨(hw.near x _ (h1.trans (by omega))).1, fun ν ↦ ?_⟩
  have h2 := hs (shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ) ν
  exact (hw.near x _ (h2.trans (by omega))).1

omit [∀ μ, NeZero (Nf μ)] in
theorem wNormSq_sub_comm (X Y : Link4D Nc → ℝ) : wNormSq ω (X - Y) = wNormSq ω (Y - X) := by
  unfold wNormSq
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change (X (x, μ) - Y (x, μ)) ^ 2 = (Y (x, μ) - X (x, μ)) ^ 2
  ring

omit [∀ μ, NeZero (Nf μ)] in
/-- The weighted squared norm of a sum against twice the two. -/
theorem wNormSq_add_le_two (hω : ∀ x, 0 ≤ ω x) (X Y : Link4D Nc → ℝ) :
    wNormSq ω (X + Y) ≤ 2 * wNormSq ω X + 2 * wNormSq ω Y := by
  have h := wNormSq_add_le_par ω hω X Y (θ := 1) one_pos
  have e1 : (1 : ℝ) + 1 = 2 := by norm_num
  have e2 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
  rwa [e1, e2] at h

omit [∀ μ, NeZero (Nf μ)] in
/-- The weighted squared norm of a sum against five quarters of the one and five times the
    other. -/
theorem wNormSq_add_le_five (hω : ∀ x, 0 ≤ ω x) (X Y : Link4D Nc → ℝ) :
    wNormSq ω (X + Y) ≤ 5 / 4 * wNormSq ω X + 5 * wNormSq ω Y := by
  have h := wNormSq_add_le_par ω hω X Y (θ := 1 / 4) (by norm_num)
  have e1 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
  have e2 : (1 : ℝ) + 1 / (1 / 4) = 5 := by norm_num
  rwa [e1, e2] at h

/-- **On a closed field every average with the laws reads the two links at the corners.** -/
theorem eq_corner_of_closed (h : StepLaws S p) {Y : Link4D Nf → ℝ} (hY : coarseCurlForm Y = 0) :
    S Y = cornerLin Y := by
  have h1 := h.at_one.1 Y
  rw [hY, mul_zero] at h1
  have h2 : linkNormSq (S Y - cornerLin Y) = 0 :=
    le_antisymm h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  funext ℓ
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h2 ℓ
    (Finset.mem_univ ℓ)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3))

/-- On a closed field every average with the laws is the stapled average. -/
theorem eq_stapAvg_of_closed (hNf : ∀ μ, Nf μ = 2 * Nc μ) (h : StepLaws S p) {Y : Link4D Nf → ℝ}
    (hY : coarseCurlForm Y = 0) : S Y = stapAvg (Nc := Nc) Y :=
  (eq_corner_of_closed h hY).trans (eq_corner_of_closed (stepLaws_stapLin hNf) hY).symm

/-- **The pull of a current that annihilates the closed fields annihilates them.** -/
theorem closedNull_pullOf (hNf : ∀ μ, Nf μ = 2 * Nc μ) (h : StepLaws S p) {k : Link4D Nc → ℝ}
    (hk : ClosedNull k) : ClosedNull (pullOf S k) := by
  intro Y hY
  have h1 := closedNull_of_isPull hNf hk (isPull_pullOf (Nf := Nf) k) Y hY
  rw [linkPair_pullOf] at h1
  rw [linkPair_pullOf, eq_stapAvg_of_closed hNf h hY]
  exact h1

/-- A current whose pull annihilates the closed fields annihilates them. -/
theorem closedNull_of_pullOf (hNf : ∀ μ, Nf μ = 2 * Nc μ) (h : StepLaws S p) {k : Link4D Nc → ℝ}
    (hk : ClosedNull (pullOf S k)) : ClosedNull k := by
  intro Y hY
  have e1 : coarseCurlForm (crossLift (Nc := Nc) (Nf := Nf) hNf Y) = 0 :=
    (coarseCurlForm_crossLift hNf Y).trans (by rw [hY, mul_zero])
  have e2 : stapAvg (Nc := Nc) (crossLift (Nc := Nc) (Nf := Nf) hNf Y) = Y :=
    stapAvg_crossLift hNf Y
  have h1 := hk _ e1
  rw [linkPair_pullOf, eq_stapAvg_of_closed hNf h e1, e2] at h1
  exact h1

/-- An average with the laws against the average over all sixteen offsets: the curls. -/
theorem sub_allOffsetsAvg_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) (h : StepLaws S p) (hp : 1 ≤ p)
    (hw : NearWeights ω ω' Λ) (A : Link4D Nf → ℝ) :
    wNormSq ω (S A - allOffsetsAvg (Nc := Nc) A) ≤ 1024 * Λ ^ p * wCurlSq ω' A := by
  have hω : ∀ x, 0 ≤ ω x := fun x ↦ (hw.pos x).le
  have hc := wCurlSq_nn (fun y ↦ (hw.pos' y).le) A
  have h1 := h.near ω ω' Λ hw A
  have h2 : wNormSq ω (allOffsetsAvg (Nc := Nc) A - cornerLin A) ≤ 256 * Λ * wCurlSq ω' A :=
    sum_weight_allOffsetsAvg_sub_corner_sq_le hNf ω ω' hω (fun y ↦ (hw.pos' y).le) hw.nonneg
      (weightNear_of_near hNf hw) A
  have h3 : Λ * wCurlSq ω' A ≤ Λ ^ p * wCurlSq ω' A :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hw.one_le (by omega)) hc
  have h4 := wNormSq_add_le_two hω (S A - cornerLin A) (cornerLin A - allOffsetsAvg (Nc := Nc) A)
  rw [sub_add_sub_cancel, wNormSq_sub_comm (cornerLin A)] at h4
  linarith

/-- An average with the laws against the stapled average: the curls. -/
theorem sub_stapAvg_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) (h : StepLaws S p) (hp : 3 ≤ p)
    (hw : NearWeights ω ω' Λ) (A : Link4D Nf → ℝ) :
    wNormSq ω (S A - stapAvg (Nc := Nc) A) ≤ 1024 * Λ ^ p * wCurlSq ω' A := by
  have hω : ∀ x, 0 ≤ ω x := fun x ↦ (hw.pos x).le
  have h1 := h.near ω ω' Λ hw A
  have h2 := ((stepLaws_stapLin hNf).mono hp).near ω ω' Λ hw A
  rw [stapLin_apply] at h2
  have h4 := wNormSq_add_le_two hω (S A - cornerLin A) (cornerLin A - stapAvg (Nc := Nc) A)
  rw [sub_add_sub_cancel, wNormSq_sub_comm (cornerLin A)] at h4
  linarith

/-- The step of a weight against the squares of two numbers, each with its own weight. -/
theorem abs_weight_step_le {a b x y η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ Λ * b)
    (h2 : b ≤ Λ * a) (hΛ : 1 ≤ Λ) (hη : 0 < η) :
    |(a - b) * (x * y)| ≤ (Λ - 1) * (η / 2 * (a * x ^ 2) + (2 * η)⁻¹ * (b * y ^ 2)) := by
  have hη0 : η ≠ 0 := hη.ne'
  have h3 : |x * y| ≤ η / 2 * x ^ 2 + (2 * η)⁻¹ * y ^ 2 := by
    have e : η / 2 * x ^ 2 + (2 * η)⁻¹ * y ^ 2 - |x * y| =
        (2 * η)⁻¹ * (η * |x| - |y|) ^ 2 := by
      rw [abs_mul, ← sq_abs x, ← sq_abs y]
      field_simp
      ring
    have h5 : 0 ≤ (2 * η)⁻¹ * (η * |x| - |y|) ^ 2 := by positivity
    linarith
  have h6 : ∃ m, 0 ≤ m ∧ m ≤ a ∧ m ≤ b ∧ |a - b| ≤ (Λ - 1) * m := by
    rcases le_total a b with h | h
    · refine ⟨a, ha, le_rfl, h, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · refine ⟨b, hb, h, le_rfl, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  obtain ⟨m, m0, ma, mb, hm⟩ := h6
  have hL : 0 ≤ Λ - 1 := sub_nonneg.mpr hΛ
  rw [abs_mul]
  calc |a - b| * |x * y| ≤ (Λ - 1) * m * (η / 2 * x ^ 2 + (2 * η)⁻¹ * y ^ 2) :=
        mul_le_mul hm h3 (abs_nonneg _) (mul_nonneg hL m0)
    _ = (Λ - 1) * (η / 2 * (m * x ^ 2) + (2 * η)⁻¹ * (m * y ^ 2)) := by ring
    _ ≤ (Λ - 1) * (η / 2 * (a * x ^ 2) + (2 * η)⁻¹ * (b * y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ma (sq_nonneg x))
            (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mb (sq_nonneg y))
            (by positivity)

/-- **A WEIGHT PASSES THROUGH AN AVERAGE UP TO ITS STEPS**: the pairing of a current with the
    average of a fine field, with the weight of the coarse sites, against the pairing of the pull
    with the field, with the weight of the fine sites. -/
theorem abs_wPair_avg_sub_le (h : StepLaws S p) (hw : NearWeights ω ω' Λ) (k : Link4D Nc → ℝ)
    (Y : Link4D Nf → ℝ) {η : ℝ} (hη : 0 < η) :
    |wPair ω k (S Y) - wPair ω' (pullOf S k) Y| ≤
      (Λ - 1) * (5 * η * wNormSq ω k + 40 * η⁻¹ * wNormSq ω' Y) := by
  have hL : 0 ≤ Λ - 1 := sub_nonneg.mpr hw.one_le
  have e1 : wPair ω k (S Y) = ∑ ℓ, ∑ e, ω ℓ.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) := by
    unfold wPair
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [avg_eq_sum, Finset.mul_sum, Finset.mul_sum]
  have e2 : wPair ω' (pullOf S k) Y = ∑ ℓ, ∑ e, ω' e.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) := by
    unfold wPair
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : pullOf S k e = ∑ ℓ, k ℓ * avgCoeff S ℓ e := linkPair_eq_sum _ _
    rw [h1, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have h2 : ∀ (ℓ : Link4D Nc) (e : Link4D Nf),
      |ω ℓ.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) - ω' e.1 * (k ℓ * (avgCoeff S ℓ e * Y e))| ≤
        (Λ - 1) * (η / 2 * (ω ℓ.1 * k ℓ ^ 2) * |avgCoeff S ℓ e| +
          (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * |avgCoeff S ℓ e|) := by
    intro ℓ e
    by_cases hc : avgCoeff S ℓ e = 0
    · rw [hc]
      simp
    · obtain ⟨n1, n2⟩ := hw.near ℓ.1 e.1 (h.range ℓ e hc)
      have h3 := abs_weight_step_le (x := k ℓ) (y := Y e) (hw.pos ℓ.1).le (hw.pos' e.1).le n1 n2
        hw.one_le hη
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (avgCoeff S ℓ e))
      rw [← abs_mul] at h4
      have e5 : ω ℓ.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) -
          ω' e.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) =
            (ω ℓ.1 - ω' e.1) * (k ℓ * Y e) * avgCoeff S ℓ e := by ring
      rw [e5]
      exact h4.trans (le_of_eq (by ring))
  have hk : ∀ ℓ : Link4D Nc, 0 ≤ ω ℓ.1 * k ℓ ^ 2 := fun ℓ ↦
    mul_nonneg (hw.pos _).le (sq_nonneg _)
  have hy : ∀ e : Link4D Nf, 0 ≤ ω' e.1 * Y e ^ 2 := fun e ↦
    mul_nonneg (hw.pos' _).le (sq_nonneg _)
  have h6 : ∑ ℓ : Link4D Nc, ∑ e : Link4D Nf, η / 2 * (ω ℓ.1 * k ℓ ^ 2) * |avgCoeff S ℓ e| ≤
      5 * η * wNormSq ω k := by
    rw [wNormSq_eq_sum_links, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [← Finset.mul_sum]
    calc η / 2 * (ω ℓ.1 * k ℓ ^ 2) * ∑ e, |avgCoeff S ℓ e|
        ≤ η / 2 * (ω ℓ.1 * k ℓ ^ 2) * 10 :=
          mul_le_mul_of_nonneg_left (h.row ℓ) (mul_nonneg (by positivity) (hk ℓ))
      _ = 5 * η * (ω ℓ.1 * k ℓ ^ 2) := by ring
  have h7 : ∑ ℓ : Link4D Nc, ∑ e : Link4D Nf,
      (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * |avgCoeff S ℓ e| ≤ 40 * η⁻¹ * wNormSq ω' Y := by
    rw [wNormSq_eq_sum_links, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← Finset.mul_sum]
    calc (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * ∑ ℓ, |avgCoeff S ℓ e|
        ≤ (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * 80 :=
          mul_le_mul_of_nonneg_left (h.col e) (mul_nonneg (by positivity) (hy e))
      _ = 40 * η⁻¹ * (ω' e.1 * Y e ^ 2) := by
          rw [mul_inv]
          ring
  rw [e1, e2, ← Finset.sum_sub_distrib]
  calc |∑ ℓ : Link4D Nc, (∑ e, ω ℓ.1 * (k ℓ * (avgCoeff S ℓ e * Y e)) -
        ∑ e, ω' e.1 * (k ℓ * (avgCoeff S ℓ e * Y e)))|
      ≤ ∑ ℓ : Link4D Nc, ∑ e : Link4D Nf,
          (Λ - 1) * (η / 2 * (ω ℓ.1 * k ℓ ^ 2) * |avgCoeff S ℓ e| +
            (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * |avgCoeff S ℓ e|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ h2 ℓ e)
    _ = (Λ - 1) * (∑ ℓ : Link4D Nc, ∑ e : Link4D Nf,
          η / 2 * (ω ℓ.1 * k ℓ ^ 2) * |avgCoeff S ℓ e| +
            ∑ ℓ : Link4D Nc, ∑ e : Link4D Nf,
              (2 * η)⁻¹ * (ω' e.1 * Y e ^ 2) * |avgCoeff S ℓ e|) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (Λ - 1) * (5 * η * wNormSq ω k + 40 * η⁻¹ * wNormSq ω' Y) :=
        mul_le_mul_of_nonneg_left (add_le_add h6 h7) hL

omit [∀ μ, NeZero (Nf μ)] in
/-- The squared differences along the axes against the squared norm. -/
theorem wLongSq_le {c : ℝ} (hω : ∀ x, 0 ≤ ω x) (h : ∀ x μ, ω (stepEquiv μ x) ≤ c * ω x)
    (g : Link4D Nc → ℝ) : wLongSq ω g ≤ (2 + 2 * c) * wNormSq ω g := by
  have h1 : ∀ μ, ∑ x, ω x * g ((stepEquiv μ).symm x, μ) ^ 2 ≤
      c * ∑ x, ω x * g (x, μ) ^ 2 := by
    intro μ
    rw [← Equiv.sum_comp (stepEquiv μ), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Equiv.symm_apply_apply, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x μ) (sq_nonneg _)
  have h2 : ∀ μ, ∑ x, ω x * backDiff g x μ ^ 2 ≤ (2 + 2 * c) * ∑ x, ω x * g (x, μ) ^ 2 := by
    intro μ
    have h3 : ∀ x, ω x * backDiff g x μ ^ 2 ≤ 2 * (ω x * g (x, μ) ^ 2) +
        2 * (ω x * g ((stepEquiv μ).symm x, μ) ^ 2) := fun x ↦ by
      rw [backDiff_apply]
      nlinarith [mul_nonneg (hω x) (sq_nonneg (g (x, μ) + g ((stepEquiv μ).symm x, μ)))]
    calc ∑ x, ω x * backDiff g x μ ^ 2
        ≤ ∑ x, (2 * (ω x * g (x, μ) ^ 2) + 2 * (ω x * g ((stepEquiv μ).symm x, μ) ^ 2)) :=
          Finset.sum_le_sum fun x _ ↦ h3 x
      _ = 2 * ∑ x, ω x * g (x, μ) ^ 2 + 2 * ∑ x, ω x * g ((stepEquiv μ).symm x, μ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 + 2 * c) * ∑ x, ω x * g (x, μ) ^ 2 := by linarith [h1 μ]
  have e1 : wLongSq ω g = ∑ μ, ∑ x, ω x * backDiff g x μ ^ 2 := by
    unfold wLongSq
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have e2 : wNormSq ω g = ∑ μ, ∑ x, ω x * g (x, μ) ^ 2 := by
    unfold wNormSq
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ h2 μ

omit [∀ μ, NeZero (Nf μ)] in
theorem wNormSq_le_pullSize (hω : ∀ x, 0 ≤ ω x) (g : Link4D Nc → ℝ) :
    wNormSq ω g ≤ pullSize ω g := by
  have h : 0 ≤ wLongSq ω g :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hω x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold pullSize
  linarith

end OneStep

/-! ## Section 2. Chains of currents and potentials through any averages with the laws -/

section Chain

variable (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]

/-- **A CHAIN OF CURRENTS AND POTENTIALS THROUGH `J` BLOCK AVERAGES**, the level `0` the coarsest
    one: the current of a level is the pull of the one before through the average of the step,
    the potential of a level is the average of the next one plus the compliance `(a j)⁻¹` times
    the current, and at the finest level the current is the one of the curl form at the
    potential. -/
structure AvgChain (S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ)) (J : ℕ)
    (a : ℕ → ℝ) (h u : ∀ j, Link4D (N j) → ℝ) : Prop where
  pull : ∀ j, j < J → h (j + 1) = pullOf (S j) (h j)
  rel : ∀ j, j < J → u j = S j (u (j + 1)) + (a j)⁻¹ • h j
  top : ∀ Y : Link4D (N J) → ℝ, linkPair (h J) Y = curlPair (u J) Y

variable {N} {S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ)} {J : ℕ} {a : ℕ → ℝ}
  {h u : ∀ j, Link4D (N j) → ℝ} {p : ℕ}

/-- The currents of a chain annihilate the closed fields at every level. -/
theorem AvgChain.null (hc : AvgChain N S J a h u) (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (hS : ∀ j, StepLaws (S j) p) : ∀ k j, j + k = J → ClosedNull (h j) := by
  intro k
  induction k with
  | zero =>
    intro j hj Y hY
    obtain rfl : j = J := by simpa using hj
    rw [hc.top Y]
    exact curlPair_of_closed _ hY
  | succ k ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    rw [hc.pull j (by omega)] at h1
    exact closedNull_of_pullOf (hN j) (hS j) h1

variable {ω : ∀ j, Site4D (N j) → ℝ} {Λ : ℕ → ℝ}

/-- **THE CURRENTS OF A CHAIN IN NEAR WEIGHTS**: their size falls by four at each step, up to the
    factors of the weights. -/
theorem AvgChain.pullSize_level_le (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hS : ∀ j, StepLaws (S j) p)
    (hw : ∀ j, j < J → NearWeights (ω j) (ω (j + 1)) (Λ j)) :
    ∀ j, j ≤ J → (4 : ℝ) ^ j * pullSize (ω j) (h j) ≤
      (∏ k ∈ Finset.range j, Λ k ^ p) * pullSize (ω 0) (h 0)
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := AvgChain.pullSize_level_le hc hN hS hw j (Nat.le_of_succ_le hj)
    have hj' : j < J := hj
    have h1 := (hS j).pull (h j) (hc.null hN hS (J - j) j (by omega)) (ω j) (ω (j + 1)) (Λ j)
      (hw j hj')
    rw [← hc.pull j hj'] at h1
    have h2 : 0 ≤ Λ j ^ p := pow_nonneg (hw j hj').nonneg p
    have h4 : (0 : ℝ) ≤ 4 ^ j * 4 := by positivity
    rw [Finset.prod_range_succ, pow_succ]
    calc (4 : ℝ) ^ j * 4 * pullSize (ω (j + 1)) (h (j + 1))
        ≤ 4 ^ j * 4 * (Λ j ^ p / 4 * pullSize (ω j) (h j)) := mul_le_mul_of_nonneg_left h1 h4
      _ = Λ j ^ p * (4 ^ j * pullSize (ω j) (h j)) := by ring
      _ ≤ Λ j ^ p * ((∏ k ∈ Finset.range j, Λ k ^ p) * pullSize (ω 0) (h 0)) :=
          mul_le_mul_of_nonneg_left ih h2
      _ = (∏ k ∈ Finset.range j, Λ k ^ p) * Λ j ^ p * pullSize (ω 0) (h 0) := by ring

/-- **THE POTENTIALS OF A CHAIN AGAINST THE SIXTEEN-OFFSET AVERAGES OF THE FINEST ONE, MODULO
    GRADIENTS**, at every level and for any averages with the laws. -/
theorem AvgChain.exists_split (hc : AvgChain N S J a h u) (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p) (hpos : ∀ j x, 0 < ω j x)
    (hw : ∀ j, j < J → NearWeights (ω j) (ω (j + 1)) (Λ j))
    (hΛ : ∀ j, j < J → Λ j ^ p ≤ 18 / 17)
    (hE : ∀ j, j ≤ J → ∏ k ∈ Finset.Ico j J, Λ k ≤ 3 / 2) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ j, j < J → (a j)⁻¹ ^ 2 * wNormSq (ω j) (h j) ≤ W) :
    ∀ k j, j + k = J → ∃ (A : Link4D (N j) → ℝ) (ψ : Site4D (N j) → ℝ),
      wCurlSq (ω j) A ≤ (∏ i ∈ Finset.Ico j J, Λ i) * wCurlSq (ω J) (u J) ∧
        wNormSq (ω j) (u j - A - latticeGrad4D ψ) ≤
          30 * (1700 * wCurlSq (ω J) (u J) + W) := by
  have hB0 : 0 ≤ wCurlSq (ω J) (u J) := wCurlSq_nn (fun x ↦ (hpos J x).le) _
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = J := by simpa using hj
    refine ⟨u j, fun _ ↦ 0, ?_, ?_⟩
    · rw [Finset.Ico_self, Finset.prod_empty, one_mul]
    · have e : u j - u j - latticeGrad4D (fun _ : Site4D (N j) ↦ (0 : ℝ)) = (0 : ℝ) • u j := by
        funext ℓ
        change u j ℓ - u j ℓ - ((0 : ℝ) - 0) = 0 * u j ℓ
        ring
      rw [e, wNormSq_smul_eq]
      nlinarith
  | succ k ih =>
    intro j hj
    have hjJ : j < J := by omega
    obtain ⟨A, ψ, hA, hM⟩ := ih (j + 1) (by omega)
    generalize wCurlSq (ω J) (u J) = B at hB0 hA hM ⊢
    have hnw := hw j hjJ
    have hω : ∀ x, 0 ≤ ω j x := fun x ↦ (hpos j x).le
    have hω' : ∀ x, 0 ≤ ω (j + 1) x := fun x ↦ (hpos (j + 1) x).le
    obtain ⟨χ, -, hχ⟩ := (hS j).contract (u (j + 1) - A - latticeGrad4D ψ)
    have hprod : ∏ i ∈ Finset.Ico j J, Λ i = Λ j * ∏ i ∈ Finset.Ico (j + 1) J, Λ i :=
      Finset.prod_eq_prod_Ico_succ_bot hjJ Λ
    have hE1 := hE (j + 1) hjJ
    have hT1 : wNormSq (ω j) (S j (u (j + 1) - A - latticeGrad4D ψ) + latticeGrad4D χ) ≤
        1 / 2 * (30 * (1700 * B + W)) := by
      refine (hχ (ω j) (ω (j + 1)) (Λ j) hnw).trans (mul_le_mul ?_ hM (wNormSq_nn hω' _)
        (by norm_num))
      linarith [hΛ j hjJ]
    have hA2 : wCurlSq (ω (j + 1)) A ≤ 3 / 2 * B :=
      hA.trans (mul_le_mul_of_nonneg_right hE1 hB0)
    have hT2 : wNormSq (ω j) (S j A - allOffsetsAvg (Nc := N j) A) ≤ 1700 * B := by
      have h1 := sub_allOffsetsAvg_le (hN j) (hS j) hp hnw A
      have h2 : 1024 * Λ j ^ p * wCurlSq (ω (j + 1)) A ≤ 1024 * (18 / 17) * (3 / 2 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hΛ j hjJ) (by norm_num)) hA2
          (wCurlSq_nn hω' _) (by norm_num)
      linarith
    have hT3 : wNormSq (ω j) ((a j)⁻¹ • h j) ≤ W := by
      rw [wNormSq_smul_eq]
      exact hW j hjJ
    refine ⟨allOffsetsAvg (Nc := N j) A, fun x ↦ ψ (dblSite4D (Nf := N (j + 1)) x) - χ x, ?_, ?_⟩
    · rw [hprod, mul_assoc]
      exact (wCurlSq_allOffsetsAvg_le (hN j) (ω j) (ω (j + 1)) hω
        (weightNear_of_near (hN j) hnw) A).trans (mul_le_mul_of_nonneg_left hA hnw.nonneg)
    · have hid : u j - allOffsetsAvg (Nc := N j) A -
          latticeGrad4D (fun x : Site4D (N j) ↦ ψ (dblSite4D (Nf := N (j + 1)) x) - χ x) =
          (S j (u (j + 1) - A - latticeGrad4D ψ) + latticeGrad4D χ) +
          ((S j A - allOffsetsAvg (Nc := N j) A) + (a j)⁻¹ • h j) := by
        rw [map_sub, map_sub, (hS j).grad ψ, hc.rel j hjJ]
        funext ℓ
        simp only [Pi.sub_apply, Pi.add_apply, latticeGrad4D]
        ring
      rw [hid]
      have h4 := wNormSq_add_le_five hω
        (S j (u (j + 1) - A - latticeGrad4D ψ) + latticeGrad4D χ)
        ((S j A - allOffsetsAvg (Nc := N j) A) + (a j)⁻¹ • h j)
      have h5 := wNormSq_add_le_two hω (S j A - allOffsetsAvg (Nc := N j) A) ((a j)⁻¹ • h j)
      linarith

/-- **THE WEIGHTED CURL FORM OF THE POTENTIAL OF EVERY LEVEL** from the one of the finest level and
    the currents, with constants free of the depth and of the averages. -/
theorem AvgChain.wCurlSq_level_le (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p)
    (hpos : ∀ j x, 0 < ω j x) (hlam : ∀ j x μ, ω j x ≤ 8 / 7 * ω j (shiftSite4D x μ))
    (hw : ∀ j, j < J → NearWeights (ω j) (ω (j + 1)) (Λ j))
    (hΛ : ∀ j, j < J → Λ j ^ p ≤ 18 / 17)
    (hE : ∀ j, j ≤ J → ∏ k ∈ Finset.Ico j J, Λ k ≤ 3 / 2) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ j, j < J → (a j)⁻¹ ^ 2 * wNormSq (ω j) (h j) ≤ W) :
    ∀ j, j ≤ J → wCurlSq (ω j) (u j) ≤ 2900000 * wCurlSq (ω J) (u J) + 1700 * W := by
  intro j hj
  have hB0 : 0 ≤ wCurlSq (ω J) (u J) := wCurlSq_nn (fun x ↦ (hpos J x).le) _
  obtain ⟨A, ψ, hA, hM⟩ := hc.exists_split hN hp hS hpos hw hΛ hE hW0 hW (J - j) j (by omega)
  have hω : ∀ x, 0 ≤ ω j x := fun x ↦ (hpos j x).le
  have e : u j = (A + (u j - A - latticeGrad4D ψ)) + latticeGrad4D ψ := by abel
  have h1 : wCurlSq (ω j) (u j) = wCurlSq (ω j) (A + (u j - A - latticeGrad4D ψ)) :=
    (congrArg (wCurlSq (ω j)) e).trans (wCurlSq_add_latticeGrad (ω j) _ ψ)
  have h2 := wCurlSq_add_le (ω j) hω A (u j - A - latticeGrad4D ψ)
  have h3 := wCurlSq_le_wNormSq (ω j) hω (lam := 8 / 7) (by norm_num) (hlam j)
    (u j - A - latticeGrad4D ψ)
  have h4 := hA.trans (mul_le_mul_of_nonneg_right (hE j hj) hB0)
  rw [h1]
  linarith

/-! ## Section 3. The energy of a chain with a weight at every level -/

omit [∀ j μ, NeZero (N j μ)] in
theorem wPair_add_smul {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ)
    (k X : Link4D M → ℝ) (c : ℝ) : wPair w k (X + c • k) = wPair w k X + c * wNormSq w k := by
  rw [← wPair_self]
  unfold wPair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change w ℓ.1 * (k ℓ * (X ℓ + c * k ℓ)) = _
  ring

/-- **THE ENERGY OF THE FIRST LEVELS OF A CHAIN**: the compliances times the weighted squared norms
    of the currents, and the weighted pairing at the level `j`, against the pairing at the
    coarsest level and the steps of the weights. -/
theorem AvgChain.energy_le (hc : AvgChain N S J a h u) (hS : ∀ j, StepLaws (S j) p)
    (hw : ∀ j, j < J → NearWeights (ω j) (ω (j + 1)) (Λ j)) {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) :
    ∀ j, j ≤ J → ∑ i ∈ Finset.range j, (a i)⁻¹ * wNormSq (ω i) (h i) +
        wPair (ω j) (h j) (u j) ≤ wPair (ω 0) (h 0) (u 0) +
      ∑ i ∈ Finset.range j, (Λ i - 1) * (5 * η i * wNormSq (ω i) (h i) +
        40 * (η i)⁻¹ * wNormSq (ω (i + 1)) (u (i + 1)))
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := AvgChain.energy_le hc hS hw hη j (Nat.le_of_succ_le hj)
    have hj' : j < J := hj
    have h1 := abs_wPair_avg_sub_le (hS j) (hw j hj') (h j) (u (j + 1)) (hη j)
    rw [← hc.pull j hj'] at h1
    have h2 : wPair (ω j) (h j) (u j) =
        wPair (ω j) (h j) (S j (u (j + 1))) + (a j)⁻¹ * wNormSq (ω j) (h j) := by
      rw [← wPair_add_smul]
      exact congrArg _ (hc.rel j hj')
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h3 := (abs_le.mp h1).1
    linarith

/-- **THE ENERGY OF A CHAIN AT THE WEIGHT ONE.** -/
theorem AvgChain.energy_one (hc : AvgChain N S J a h u) (hS : ∀ j, StepLaws (S j) p) :
    ∑ i ∈ Finset.range J, (a i)⁻¹ * linkNormSq (h i) + coarseCurlForm (u J) ≤
      linkPair (h 0) (u 0) := by
  have h1 := hc.energy_le (ω := fun j (_ : Site4D (N j)) ↦ (1 : ℝ)) (Λ := fun _ ↦ 1) hS
    (fun j _ ↦ nearWeights_one) (η := fun _ ↦ 1) (fun _ ↦ one_pos) J le_rfl
  simp only [wPair_one, wNormSq_one, sub_self, zero_mul, Finset.sum_const_zero, add_zero] at h1
  rwa [hc.top (u J), curlPair_self] at h1

/-! ## Section 4. The Maxwell current of the coarsest potential -/

/-- The constant of the curl form of the coarsest potential against the energy. -/
def curlCost (amin : ℝ) : ℝ := 2900000 + 1700 * amin⁻¹

theorem curlCost_pos {amin : ℝ} (ha0 : 0 < amin) : 0 < curlCost amin := by
  unfold curlCost
  positivity

/-- **THE CURL FORM OF THE COARSEST POTENTIAL IS AT MOST A NUMBER TIMES THE PAIRING WITH ITS
    CURRENT**, at every depth and for any averages with the laws. -/
theorem AvgChain.curl_le_energy (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p) {amin : ℝ}
    (ha0 : 0 < amin) (ha : ∀ j, j < J → amin ≤ a j) :
    coarseCurlForm (u 0) ≤ curlCost amin * linkPair (h 0) (u 0) := by
  have hE := hc.energy_one hS
  have hn : ∀ j, 0 ≤ linkNormSq (h j) := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcurl : 0 ≤ coarseCurlForm (u J) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm : ∀ i ∈ Finset.range J, 0 ≤ (a i)⁻¹ * linkNormSq (h i) := fun i hi ↦
    mul_nonneg (inv_nonneg.mpr (ha0.le.trans (ha i (Finset.mem_range.mp hi)))) (hn i)
  have hsum := Finset.sum_nonneg hterm
  have hE0 : 0 ≤ linkPair (h 0) (u 0) := by linarith
  have hW : ∀ j, j < J → (a j)⁻¹ ^ 2 * wNormSq (fun _ : Site4D (N j) ↦ (1 : ℝ)) (h j) ≤
      amin⁻¹ * linkPair (h 0) (u 0) := by
    intro j hj
    rw [wNormSq_one]
    have h1 := Finset.single_le_sum hterm (Finset.mem_range.mpr hj)
    have h2 : (a j)⁻¹ ≤ amin⁻¹ := inv_anti₀ ha0 (ha j hj)
    have h3 := hterm j (Finset.mem_range.mpr hj)
    calc (a j)⁻¹ ^ 2 * linkNormSq (h j) = (a j)⁻¹ * ((a j)⁻¹ * linkNormSq (h j)) := by ring
      _ ≤ amin⁻¹ * ((a j)⁻¹ * linkNormSq (h j)) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ amin⁻¹ * linkPair (h 0) (u 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr ha0).le
  have h1 := hc.wCurlSq_level_le (ω := fun j (_ : Site4D (N j)) ↦ (1 : ℝ)) (Λ := fun _ ↦ 1) hN hp
    hS (fun _ _ ↦ one_pos) (fun _ _ _ ↦ by norm_num) (fun j _ ↦ nearWeights_one)
    (fun _ _ ↦ by rw [one_pow]; norm_num) (fun _ _ ↦ by rw [Finset.prod_const_one]; norm_num)
    (mul_nonneg (inv_pos.mpr ha0).le hE0) hW 0 (Nat.zero_le J)
  rw [wCurlSq_one, wCurlSq_one] at h1
  unfold curlCost
  linarith

/-- The pull through an average with the laws turns with the shifts. -/
theorem pullOf_shiftField {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ, Nf μ = 2 * Nc μ) {T : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)}
    (hT : StepLaws T p) (v : Site4D Nc) (k : Link4D Nc → ℝ) :
    pullOf T (shiftField v k) = shiftField (dblSite4D v) (pullOf T k) := by
  refine eq_of_sum_mul_eq fun A ↦ ?_
  rw [← linkPair_eq_sum, ← linkPair_eq_sum, linkPair_pullOf]
  have e : dblSite4D (Nf := Nf) (-v) = -dblSite4D (Nf := Nf) v := by
    rw [← zero_sub, dbl_sub hNf, dbl_zero hNf, zero_sub]
  have h1 := linkPair_shift_right (-v) k (T A)
  have h2 := linkPair_shift_right (-dblSite4D (Nf := Nf) v) (pullOf T k) A
  rw [neg_neg] at h1 h2
  rw [← h1, ← h2, linkPair_pullOf, ← e, hT.shift]

theorem pullOf_sub {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (T : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (k k' : Link4D Nc → ℝ) :
    pullOf T (k - k') = pullOf T k - pullOf T k' :=
  funext fun _ ↦ linkPair_sub_first _ _ _

variable (N) in
/-- The corners above a site of the coarsest box. -/
def shiftSeq (w : Site4D (N 0)) : ∀ j, Site4D (N j)
  | 0 => w
  | j + 1 => dblSite4D (shiftSeq w j)

theorem curlPair_shift_sub {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (v : Site4D M)
    (X Y : Link4D M → ℝ) :
    curlPair (shiftField v X - X) Y = curlPair X (shiftField (-v) Y) - curlPair X Y := by
  have h1 : curlPair (shiftField v X) Y = curlPair X (shiftField (-v) Y) := by
    rw [curlPair_eq_sum, curlPair_eq_sum,
      ← Equiv.sum_comp ((Equiv.addRight v).prodCongr (Equiv.refl _))
        fun P : Plaquette4D M ↦ linPlaqCurl X P * linPlaqCurl (shiftField (-v) Y) P]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    change linPlaqCurl (shiftField v X) (P.1, P.2) * linPlaqCurl Y (P.1, P.2) =
      linPlaqCurl X (P.1 + v, P.2) * linPlaqCurl (shiftField (-v) Y) (P.1 + v, P.2)
    rw [linPlaqCurl_shiftField, linPlaqCurl_shiftField, add_neg_cancel_right]
  rw [← h1, curlPair_eq_sum, curlPair_eq_sum, curlPair_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_sub_fields, sub_mul]

/-- **THE DIFFERENCE OF A SHIFTED CHAIN AND THE CHAIN IS A CHAIN.** -/
theorem AvgChain.shift_sub (hc : AvgChain N S J a h u) (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (hS : ∀ j, StepLaws (S j) p) (w : Site4D (N 0)) :
    AvgChain N S J a (fun j ↦ shiftField (shiftSeq N w j) (h j) - h j)
      fun j ↦ shiftField (shiftSeq N w j) (u j) - u j where
  pull j hj := by
    rw [pullOf_sub, pullOf_shiftField (hN j) (hS j), ← hc.pull j hj]
    rfl
  rel j hj := by
    have h1 : S j (shiftField (shiftSeq N w (j + 1)) (u (j + 1)) - u (j + 1)) =
        shiftField (shiftSeq N w j) (S j (u (j + 1))) - S j (u (j + 1)) := by
      rw [map_sub]
      congr 1
      exact (hS j).shift (shiftSeq N w j) (u (j + 1))
    rw [h1]
    have h2 := hc.rel j hj
    generalize S j (u (j + 1)) = X at h2 ⊢
    rw [h2]
    funext ℓ
    change X (ℓ.1 + shiftSeq N w j, ℓ.2) + (a j)⁻¹ * h j (ℓ.1 + shiftSeq N w j, ℓ.2) -
        (X ℓ + (a j)⁻¹ * h j ℓ) = X (ℓ.1 + shiftSeq N w j, ℓ.2) - X ℓ +
          (a j)⁻¹ * (h j (ℓ.1 + shiftSeq N w j, ℓ.2) - h j ℓ)
    ring
  top Y := by
    have h1 := linkPair_shift_right (-shiftSeq N w J) (h J) Y
    rw [neg_neg] at h1
    rw [linkPair_sub_first, ← h1, hc.top, hc.top, curlPair_shift_sub]

/-- **THE MAXWELL CURRENT OF THE COARSEST POTENTIAL IS AT MOST A NUMBER TIMES THE CURRENT**, at
    every depth and for any averages with the laws. -/
theorem AvgChain.maxwellCur_le (hc : AvgChain N S J a h u)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hp : 1 ≤ p) (hS : ∀ j, StepLaws (S j) p) {amin : ℝ}
    (ha0 : 0 < amin) (ha : ∀ j, j < J → amin ≤ a j) :
    linkNormSq (maxwellCur (u 0)) ≤ curlCost amin ^ 2 * linkNormSq (h 0) := by
  have hK := curlCost_pos ha0
  have hnull := hc.null hN hS J 0 (Nat.zero_add J)
  have h1 : ∀ k : Fin 4, coarseCurlForm (diffField k (u 0)) ≤
      curlCost amin * linkPair (diffField k (h 0)) (diffField k (u 0)) := fun k ↦
    (hc.shift_sub hN hS (unitSite k)).curl_le_energy hN hp hS ha0 ha
  have h2 : ∑ k : Fin 4, linkPair (diffField k (h 0)) (diffField k (u 0)) =
      linkPair (h 0) (maxwellCur (u 0)) := by
    have h3 := linkPair_linkLap (u 0) (h 0)
    rw [linkLap_eq, linkPair_comm, linkPair_sub_right,
      linkPair_latticeGrad_of_closedNull hnull, sub_zero] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun k _ ↦ linkPair_comm _ _
  have h4 : linkNormSq (maxwellCur (u 0)) ≤
      curlCost amin * linkPair (h 0) (maxwellCur (u 0)) := by
    rw [← sum_coarseCurlForm_diffField, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ h1 k
  have h5 := two_linkPair_le hK (h 0) (maxwellCur (u 0))
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 : curlCost amin * (linkNormSq (maxwellCur (u 0)) / curlCost amin) =
      linkNormSq (maxwellCur (u 0)) :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hK.ne')
  rw [mul_add, h7] at h6
  linarith

/-- The levels of a chain from the level `m` on are a chain. -/
theorem AvgChain.drop {m r : ℕ} (hc : AvgChain N S (m + r) a h u) :
    AvgChain (fun k ↦ N (m + k)) (fun k ↦ S (m + k)) r (fun k ↦ a (m + k)) (fun k ↦ h (m + k))
      fun k ↦ u (m + k) where
  pull k hk := hc.pull (m + k) (by omega)
  rel k hk := hc.rel (m + k) (by omega)
  top := hc.top

end Chain

/-! ## Section 5. The weights of the distance, and the constants -/

section Weights

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **THE EXPONENTIALS OF THE DISTANCE AT TWO CONSECUTIVE LEVELS ARE NEAR WEIGHTS**, with a factor
    whose exponent halves at each level. -/
theorem nearWeights_distWeight {γ : ℝ} (hγ : 0 ≤ γ) (q : Site4D Nc) (i : ℕ) :
    NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (distWeight Nc γ q i)
      (distWeight Nc γ q (i + 1)) (Real.exp (2 * (γ * (1 / 2) ^ i))) where
  pos _ := Real.exp_pos _
  pos' _ := Real.exp_pos _
  one_le := Real.one_le_exp (by positivity)
  near x y hxy := by
    have hblk : ∀ z : Site4D (scaleBox4D i Nc), fineBlock4D (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (dblSite4D z) = z := fun z ↦
      fineBlock4D_dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) z
    have hg : 0 ≤ γ * (1 / 2 : ℝ) ^ (i + 1) := by positivity
    have e : γ * (1 / 2 : ℝ) ^ i = γ * (1 / 2) ^ (i + 1) * 2 := by rw [pow_succ]; ring
    have hc : cornerSeq Nc q (i + 1) = dblSite4D (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (cornerSeq Nc q i) := rfl
    unfold distWeight
    rw [← Real.exp_add, ← Real.exp_add]
    constructor
    · refine Real.exp_le_exp.mpr ?_
      have h1 := (siteInfDist_block_both Nc i (dblSite4D x) (cornerSeq Nc q (i + 1))).2
      rw [hc, hblk, hblk] at h1
      have h2 := siteInfDist_triangle (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) y
        (dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (cornerSeq Nc q i))
      rw [siteInfDist_symm] at hxy
      have h3 : 2 * (siteInfDist x (cornerSeq Nc q i) : ℝ) ≤
          4 + siteInfDist y (cornerSeq Nc q (i + 1)) := by
        rw [hc]
        exact_mod_cast h1.trans (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hg
      rw [e]
      linarith
    · refine Real.exp_le_exp.mpr ?_
      have h1 := siteInfDist_dbl_dbl_le (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) x (cornerSeq Nc q i)
      have h2 := siteInfDist_triangle y (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x)
        (dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (cornerSeq Nc q i))
      have h3 : (siteInfDist y (cornerSeq Nc q (i + 1)) : ℝ) ≤
          4 + 2 * siteInfDist x (cornerSeq Nc q i) := by
        rw [hc]
        exact_mod_cast h2.trans (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hg
      rw [e]
      linarith

/-- A product of exponentials whose exponents halve. -/
theorem prod_exp_half_le {c : ℝ} (hc : 0 ≤ c) {s : Finset ℕ} {J : ℕ} (hs : s ⊆ Finset.range J) :
    ∏ k ∈ s, Real.exp (c * (1 / 2) ^ k) ≤ Real.exp (2 * c) := by
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ k ∈ s, (1 / 2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦ by positivity
  have h2 := h1.trans (sum_geometric_two_le J)
  exact (mul_le_mul_of_nonneg_left h2 hc).trans (le_of_eq (mul_comm c 2))

/-- The constant of the levels against the two ends of a chain, for sharpnesses at least
    `amin`. -/
def endConst (amin : ℝ) : ℝ := 20000000000000000000 * (1 + amin⁻¹ ^ 2)

theorem endConst_ge (amin : ℝ) : 20000000000000000000 ≤ endConst amin := by
  unfold endConst
  have h : 0 ≤ amin⁻¹ ^ 2 := by positivity
  linarith

/-- **THE LARGEST SLOPE** of the weights at sharpnesses in `[amin, amax]`. -/
def avgSlope (amin amax : ℝ) : ℝ := (10000 * endConst amin * (1 + amax))⁻¹

/-- **THE CONSTANT OF A CHAIN** at sharpnesses in `[amin, amax]`. -/
def avgConst (amin amax : ℝ) : ℝ := 5 * endConst amin * (1 + amax) ^ 2

theorem avgSlope_pos {amin amax : ℝ} (hA : 0 < amax) : 0 < avgSlope amin amax := by
  have h1 := endConst_ge amin
  unfold avgSlope
  have h2 : 0 < endConst amin := by linarith
  positivity

theorem avgConst_pos {amin amax : ℝ} (hA : 0 < amax) : 0 < avgConst amin amax := by
  have h1 := endConst_ge amin
  unfold avgConst
  have h2 : 0 < endConst amin := by linarith
  positivity

theorem avgSlope_mul {amin amax : ℝ} (hA : 0 < amax) :
    avgSlope amin amax * (10000 * endConst amin * (1 + amax)) = 1 := by
  have h1 := endConst_ge amin
  unfold avgSlope
  refine inv_mul_cancel₀ (ne_of_gt ?_)
  have h2 : 0 < endConst amin := by linarith
  positivity

theorem avgSlope_le {amin amax : ℝ} (hA : 0 < amax) : avgSlope amin amax ≤ 1 / 1000 := by
  have h1 := endConst_ge amin
  have h2 := avgSlope_mul (amin := amin) hA
  have h3 := (avgSlope_pos (amin := amin) hA).le
  have h4 : 1000 ≤ 10000 * endConst amin * (1 + amax) := by
    nlinarith [mul_nonneg (show 0 ≤ endConst amin by linarith) hA.le]
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  linarith

end Weights

/-! ## Section 6. The levels of a chain from its two ends, and the close of the energy -/

section Close

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ} {h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ}

/-- In the gauge of the lifts a chain is a chain. -/
theorem AvgChain.gauged (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hS : ∀ i, StepLaws (S i) 7) :
    AvgChain (fun i ↦ scaleBox4D i Nc) S J a h (gaugedPot Nc u) where
  pull := hc.pull
  rel i hi := by
    have h1 : S i (gaugedPot Nc u (i + 1)) =
        S i (u (i + 1)) + latticeGrad4D (gaugeSeq Nc u i) := by
      unfold gaugedPot
      rw [map_add, (hS i).grad]
      congr 2
      exact funext fun x ↦ gaugeSeq_dbl Nc u i x
    rw [h1]
    have h2 := hc.rel i hi
    unfold gaugedPot
    generalize S i (u (i + 1)) = X at h2 ⊢
    rw [h2]
    abel
  top Y := by
    rw [hc.top Y]
    exact (curlPair_gaugedPot Nc u J Y).symm

variable {γ : ℝ} {ω : ∀ i, Site4D (scaleBox4D i Nc) → ℝ}

/-- The factor of the weights of two consecutive levels. -/
def stepFactor (γ : ℝ) (i : ℕ) : ℝ := Real.exp (2 * (γ * (1 / 2) ^ i))

theorem stepFactor_pow_le (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (i : ℕ) :
    stepFactor γ i ^ 7 ≤ 18 / 17 := by
  have h1 := mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ
  have e : stepFactor γ i ^ 7 = Real.exp (14 * (γ * (1 / 2) ^ i)) := by
    unfold stepFactor
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact exp_le_of_mul_one_sub (by linarith) (by linarith)

theorem prod_stepFactor_pow_le (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (j : ℕ) :
    ∏ k ∈ Finset.range j, stepFactor γ k ^ 7 ≤ 9 / 8 := by
  have e : ∀ k, stepFactor γ k ^ 7 = Real.exp (14 * γ * (1 / 2) ^ k) := fun k ↦ by
    unfold stepFactor
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [e]
  refine (prod_exp_half_le (by positivity) (Finset.Subset.refl _)).trans ?_
  exact exp_le_of_mul_one_sub (by linarith) (by linarith)

theorem prod_stepFactor_le (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (j J : ℕ) :
    ∏ k ∈ Finset.Ico j J, stepFactor γ k ≤ 3 / 2 := by
  have e : ∀ k, stepFactor γ k = Real.exp (2 * γ * (1 / 2) ^ k) := fun k ↦ by
    unfold stepFactor
    rw [mul_assoc]
  simp only [e]
  refine (prod_exp_half_le (J := J) (by positivity) fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2).trans ?_
  exact exp_le_of_mul_one_sub (by linarith) (by linarith)

/-- THE CURRENTS OF A CHAIN IN THE WEIGHTS OF THE LEVELS: `4 ^ i |h i|² ≤ 24 |h 0|²`. -/
theorem AvgChain.current_le (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hS : ∀ i, StepLaws (S i) 7) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    ∀ i, i ≤ J → (4 : ℝ) ^ i * wNormSq (ω i) (h i) ≤ 24 * wNormSq (ω 0) (h 0) := by
  intro i hi
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have h1 := hc.pullSize_level_le (ω := ω) (Λ := stepFactor γ) (fun _ _ ↦ rfl) hS
    (fun i _ ↦ hw i) i hi
  have h2 : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      ω 0 (stepEquiv μ x) ≤ 8 / 7 * ω 0 x := fun x μ ↦
    (hω.fwd 0 x μ).trans (mul_le_mul_of_nonneg_right
      (exp_slope_le hγ (hγ1.trans (by norm_num)) 0).2 (hp 0 x))
  have h3 := wLongSq_le (hp 0) h2 (h 0)
  have h4 := wNormSq_le_pullSize (hp i) (h i)
  have h5 := prod_stepFactor_pow_le hγ hγ1 i
  have hn := wNormSq_nn (hp 0) (h 0)
  have h6 : pullSize (ω 0) (h 0) ≤ 21 * wNormSq (ω 0) (h 0) := by
    unfold pullSize
    linarith
  have h7 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 4 ^ i by positivity)
  have h8 := mul_le_mul_of_nonneg_right h5 (pullSize_nn (hp 0) (h 0))
  linarith

/-- **THE CURL FORM AND THE NORM OF THE POTENTIAL OF EVERY LEVEL** from the two ends of the chain:
    the weighted norms of the coarsest potential and current, and the weighted curl form of the
    finest potential. -/
theorem AvgChain.levels_le (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hS : ∀ i, StepLaws (S i) 7) {amin : ℝ} (ha0 : 0 < amin) (ha : ∀ i, i < J → amin ≤ a i)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1000) (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) +
          wNormSq (ω 0) (h 0)) ∧
        wNormSq (ω i) (gaugedPot Nc u i) ≤ 4 ^ i * (endConst amin * (wNormSq (ω 0) (u 0) +
          wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0))) := by
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hγ8 : γ ≤ 1 / 8 := hγ1.trans (by norm_num)
  have hN0 := wNormSq_nn (hp 0) (u 0)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have hx : 0 ≤ amin⁻¹ ^ 2 := by positivity
  have hW : ∀ i, i < J → (a i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤
      amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) := by
    intro i hi
    have h1 := hc.current_le hS hγ hγ1 hω hw i hi.le
    have h2 := wNormSq_nn (hp i) (h i)
    have h3 : wNormSq (ω i) (h i) ≤ 24 * wNormSq (ω 0) (h 0) := by
      refine le_trans ?_ h1
      have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left h2 h4
    have h5 : (a i)⁻¹ ^ 2 ≤ amin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (ha0.le.trans (ha i hi))) (inv_anti₀ ha0 (ha i hi)) 2
    exact mul_le_mul h5 h3 h2 hx
  have hWnn : 0 ≤ amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) :=
    mul_nonneg hx (mul_nonneg (by norm_num) hW0)
  have hlam : ∀ i x μ, ω i x ≤ 8 / 7 * ω i (shiftSite4D x μ) := fun i x μ ↦
    (hω.back i x μ).trans (mul_le_mul_of_nonneg_right (exp_slope_le hγ hγ8 i).2 (hp i _))
  have hD := hc.wCurlSq_level_le (ω := ω) (Λ := stepFactor γ) (fun _ _ ↦ rfl) (by norm_num) hS
    hω.pos hlam (fun i _ ↦ hw i) (fun i _ ↦ stepFactor_pow_le hγ hγ1 i)
    (fun i _ ↦ prod_stepFactor_le hγ hγ1 i J) hWnn hW
  set W := amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) with hWd
  set D := 2900000 * wCurlSq (ω J) (u J) + 1700 * W with hDd
  have hD0 : 0 ≤ D := by
    rw [hDd]
    exact add_nonneg (mul_nonneg (by norm_num) hB0) (mul_nonneg (by norm_num) hWnn)
  -- the potentials against the stapled averages of the next level
  have hr : ∀ i, i < J → ((1 : ℝ)⁻¹) ^ 2 * wNormSq (ω i)
      (u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) ≤ 2200 * D + 2 * W := by
    intro i hi
    have e : u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) =
        (S i (u (i + 1)) - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) + (a i)⁻¹ • h i := by
      have h1 := hc.rel i hi
      generalize S i (u (i + 1)) = X at h1 ⊢
      rw [h1]
      abel
    have h1 := sub_stapAvg_le (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (hS i) (by norm_num) (hw i) (u (i + 1))
    have h2 : 1024 * stepFactor γ i ^ 7 * wCurlSq (ω (i + 1)) (u (i + 1)) ≤
        1024 * (18 / 17) * D :=
      mul_le_mul (mul_le_mul_of_nonneg_left (stepFactor_pow_le hγ hγ1 i) (by norm_num))
        (hD (i + 1) hi) (wCurlSq_nn (hp (i + 1)) _) (by norm_num)
    have h3 := wNormSq_add_le_two (hp i)
      (S i (u (i + 1)) - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) ((a i)⁻¹ • h i)
    rw [wNormSq_smul_eq] at h3
    have h4 := hW i hi
    rw [inv_one, one_pow, one_mul, e]
    linarith
  have hn := wNormSq_gaugedPot_level_le Nc (aSeq := fun _ ↦ (1 : ℝ))
    (h := fun i ↦ u i - stapAvg (Nc := scaleBox4D i Nc) (u (i + 1))) hγ hγ8 hω
    (fun i _ ↦ by
      rw [inv_one, one_smul]
      abel) (W := 2200 * D + 2 * W) (by linarith) hr hD
  intro i hi
  have k1 := hD i hi
  have k2 := hn i hi
  have hKe : endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) =
      20000000000000000000 * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) +
        20000000000000000000 * (amin⁻¹ ^ 2 * wNormSq (ω 0) (u 0) +
          amin⁻¹ ^ 2 * wCurlSq (ω J) (u J) + amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0)) := by
    unfold endConst
    ring
  have hxN : 0 ≤ amin⁻¹ ^ 2 * wNormSq (ω 0) (u 0) := mul_nonneg hx hN0
  have hxB : 0 ≤ amin⁻¹ ^ 2 * wCurlSq (ω J) (u J) := mul_nonneg hx hB0
  have hxW : 0 ≤ amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0) := mul_nonneg hx hW0
  have hWe : W = 24 * (amin⁻¹ ^ 2 * wNormSq (ω 0) (h 0)) := by
    rw [hWd]
    ring
  constructor
  · refine k1.trans ?_
    rw [hKe, hDd, hWe]
    linarith
  · refine k2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hKe, hDd, hWe]
    linarith

/-- The algebra of the close: `E` the sum of the energies of the currents, `B` the finest curl
    form, `X` the norm of the coarsest potential, `H` the one of the coarsest current. -/
theorem close_energy {E B X H n g A K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hX : 0 ≤ X) (hA : 0 < A)
    (hK : 1 ≤ K) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hH : H ≤ A * E) (hn0 : 0 ≤ n)
    (h1 : E + 3 / 4 * B ≤ (8 * A)⁻¹ * H + 2 * A * X + (960 * g * H + 1280 * g * n) +
      96 * g ^ 2 * n) (hn : n ≤ K * (X + B + H)) (hgK : g * (10000 * K * (1 + A)) ≤ 1) :
    E + B ≤ (4 * A + 2) * X := by
  have a1 : (8 * A)⁻¹ * H ≤ 1 / 8 * E := by
    have h2 := mul_le_mul_of_nonneg_left hH (show 0 ≤ (8 * A)⁻¹ by positivity)
    have e : (8 * A)⁻¹ * (A * E) = 1 / 8 * E := by
      rw [mul_inv]
      calc (8 : ℝ)⁻¹ * A⁻¹ * (A * E) = 1 / 8 * (A⁻¹ * A) * E := by ring
        _ = 1 / 8 * E := by rw [inv_mul_cancel₀ hA.ne', mul_one]
    linarith
  have hT : 0 ≤ X + B + E := by linarith
  have a2 : X + B + H ≤ (1 + A) * (X + B + E) := by
    nlinarith [mul_nonneg hA.le hX, mul_nonneg hA.le hB]
  have a3 : n ≤ K * ((1 + A) * (X + B + E)) :=
    hn.trans (mul_le_mul_of_nonneg_left a2 (by linarith))
  have a4 : g ^ 2 * n ≤ g * n := by
    have h2 : g ^ 2 ≤ g := by nlinarith [mul_nonneg hg (sub_nonneg.mpr hg1)]
    exact mul_le_mul_of_nonneg_right h2 hn0
  have a5 : g * n ≤ 1 / 10000 * (X + B + E) := by
    have h2 := mul_le_mul_of_nonneg_left a3 hg
    have h3 := mul_le_mul_of_nonneg_right hgK hT
    have e : g * (K * ((1 + A) * (X + B + E))) =
        1 / 10000 * (g * (10000 * K * (1 + A)) * (X + B + E)) := by ring
    rw [e] at h2
    linarith
  have a6 : g * H ≤ 1 / 10000 * (X + B + E) := by
    have h2 : H ≤ K * ((1 + A) * (X + B + E)) := by
      have h3 : H ≤ (1 + A) * (X + B + E) := by linarith
      have h4 : 0 ≤ (1 + A) * (X + B + E) := mul_nonneg (by linarith) hT
      exact h3.trans (le_mul_of_one_le_left h4 hK)
    have h3 := mul_le_mul_of_nonneg_left h2 hg
    have h4 := mul_le_mul_of_nonneg_right hgK hT
    have e : g * (K * ((1 + A) * (X + B + E))) =
        1 / 10000 * (g * (10000 * K * (1 + A)) * (X + B + E)) := by ring
    rw [e] at h3
    linarith
  nlinarith [mul_nonneg hA.le hX]

/-- **THE WEIGHTED ENERGY OF A CHAIN IS AT MOST THE WEIGHTED NORM OF ITS COARSEST POTENTIAL**, at
    every depth and for any averages with the laws. -/
theorem AvgChain.energy_close (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ a i ∧ a i ≤ amax) (hγ : 0 ≤ γ) (hγ1 : γ ≤ avgSlope amin amax)
    (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    wNormSq (ω 0) (h 0) ≤ amax * ((4 * amax + 2) * wNormSq (ω 0) (u 0)) ∧
      wCurlSq (ω J) (u J) ≤ (4 * amax + 2) * wNormSq (ω 0) (u 0) := by
  have hA : 0 < amax := ha0.trans_le ((ha 0 hJ).1.trans (ha 0 hJ).2)
  have hγ3 : γ ≤ 1 / 1000 := hγ1.trans (avgSlope_le hA)
  have hγ8 : γ ≤ 1 / 8 := hγ3.trans (by norm_num)
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hN0 := wNormSq_nn (hp 0) (u 0)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have hends := hc.levels_le hS ha0 (fun i hi ↦ (ha i hi).1) hγ hγ3 hω hw
  have hK1 : 1 ≤ endConst amin := le_trans (by norm_num) (endConst_ge amin)
  set n := endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0))
    with hnd
  have hn0 : 0 ≤ n := by
    rw [hnd]
    exact mul_nonneg (by linarith) (by linarith)
  have hai : ∀ i, i < J → 0 < a i := fun i hi ↦ ha0.trans_le (ha i hi).1
  have hterm : ∀ i ∈ Finset.range J, 0 ≤ (a i)⁻¹ * wNormSq (ω i) (h i) := fun i hi ↦
    mul_nonneg (inv_nonneg.mpr (hai i (Finset.mem_range.mp hi)).le) (wNormSq_nn (hp i) _)
  set E := ∑ i ∈ Finset.range J, (a i)⁻¹ * wNormSq (ω i) (h i) with hEd
  have hE0 : 0 ≤ E := Finset.sum_nonneg hterm
  have hHE : wNormSq (ω 0) (h 0) ≤ amax * E := by
    have h1 : (a 0)⁻¹ * wNormSq (ω 0) (h 0) ≤ E :=
      Finset.single_le_sum hterm (Finset.mem_range.mpr hJ)
    have h2 := mul_le_mul_of_nonneg_left h1 (hai 0 hJ).le
    rw [← mul_assoc, mul_inv_cancel₀ (hai 0 hJ).ne', one_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (ha 0 hJ).2 hE0)
  -- the energy with the steps of the weights
  have hg := hc.gauged hS
  have h1 := hg.energy_le (ω := ω) (Λ := stepFactor γ) hS (fun i _ ↦ hw i)
    (η := fun i ↦ (4 : ℝ) ^ i) (fun i ↦ by positivity) J le_rfl
  rw [gaugedPot_zero, ← hEd] at h1
  have h2 : ∑ i ∈ Finset.range J, (stepFactor γ i - 1) * (5 * 4 ^ i * wNormSq (ω i) (h i) +
      40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1))) ≤
      960 * γ * wNormSq (ω 0) (h 0) + 1280 * γ * n := by
    have h3 : ∀ i ∈ Finset.range J, (stepFactor γ i - 1) * (5 * 4 ^ i * wNormSq (ω i) (h i) +
        40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1))) ≤
        4 * γ * (1 / 2) ^ i * (120 * wNormSq (ω 0) (h 0) + 160 * n) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have k1 := hc.current_le hS hγ hγ3 hω hw i hi'.le
      have k2 := (hends (i + 1) hi').2
      have h4p : (0 : ℝ) < 4 ^ i := by positivity
      have k3 : 40 * ((4 : ℝ) ^ i)⁻¹ * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1)) ≤ 160 * n := by
        have k4 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 40 * ((4 : ℝ) ^ i)⁻¹ by positivity)
        have e : 40 * ((4 : ℝ) ^ i)⁻¹ * (4 ^ (i + 1) * n) = 160 * n := by
          rw [pow_succ]
          field_simp
          ring
        rwa [e] at k4
      have k5 : stepFactor γ i - 1 ≤ 4 * γ * (1 / 2) ^ i := by
        have k6 := mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ
        have k7 := exp_le_double_step (x := 2 * (γ * (1 / 2) ^ i)) (by positivity) (by linarith)
        unfold stepFactor
        linarith
      refine mul_le_mul k5 (by linarith) ?_ (by positivity)
      exact add_nonneg (mul_nonneg (by positivity) (wNormSq_nn (hp i) _))
        (mul_nonneg (by positivity) (wNormSq_nn (hp (i + 1)) _))
    refine (Finset.sum_le_sum h3).trans ?_
    have e : ∑ i ∈ Finset.range J, 4 * γ * (1 / 2) ^ i *
        (120 * wNormSq (ω 0) (h 0) + 160 * n) =
        4 * γ * (120 * wNormSq (ω 0) (h 0) + 160 * n) *
          ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
      (show 0 ≤ 4 * γ * (120 * wNormSq (ω 0) (h 0) + 160 * n) from
        mul_nonneg (by linarith) (by linarith))
    linarith
  -- the pairing at the coarsest level
  have hη : 0 < (8 * amax)⁻¹ := by positivity
  have hP := wPair_le_young (ω 0) (hp 0) (h 0) (u 0) hη
  have eP : (4 * (8 * amax)⁻¹)⁻¹ = 2 * amax := by
    rw [mul_inv, inv_inv]
    ring
  rw [eP] at hP
  -- the finest level
  have h4J : ((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J = 1 := by
    rw [← pow_mul, mul_comm J 2, pow_mul, ← mul_pow]
    norm_num
  have hC := abs_curlFaceTerm_le (ω J) (κ := 2 * γ * (1 / 2) ^ J) (by positivity) (hp J)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).1)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).2) (gaugedPot Nc u J) (t := 1 / 4)
    (by norm_num)
  rw [wCurlSq_gaugedPot] at hC
  have hC' : |curlFaceTerm (ω J) (gaugedPot Nc u J)| ≤
      1 / 4 * wCurlSq (ω J) (u J) + 96 * γ ^ 2 * n := by
    refine hC.trans (add_le_add le_rfl ?_)
    have h5 := mul_le_mul_of_nonneg_left (hends J le_rfl).2
      (show 0 ≤ 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 4 : ℝ)⁻¹ by positivity)
    refine h5.trans (le_of_eq ?_)
    calc 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 4 : ℝ)⁻¹ * (4 ^ J * n)
        = 96 * γ ^ 2 * n * (((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J) := by ring
      _ = 96 * γ ^ 2 * n := by rw [h4J, mul_one]
  have hT : wPair (ω J) (h J) (gaugedPot Nc u J) =
      wCurlSq (ω J) (u J) + curlFaceTerm (ω J) (gaugedPot Nc u J) := by
    rw [wPair_eq_wCurlSq_add hg.top, wCurlSq_gaugedPot]
  have hC2 := (abs_le.mp hC').1
  have hclose := close_energy (g := γ) (K := endConst amin) hE0 hB0 hN0 hA hK1 hγ
    (hγ3.trans (by norm_num)) hHE hn0 (by linarith) (le_of_eq hnd) (by
      have h5 := mul_le_mul_of_nonneg_right hγ1
        (show 0 ≤ 10000 * endConst amin * (1 + amax) by positivity)
      rwa [avgSlope_mul hA] at h5)
  constructor
  · refine hHE.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    linarith
  · linarith

/-- **A CHAIN OF BLOCK AVERAGES IN WEIGHTED NORMS, AT EVERY DEPTH.** For any averages with the laws,
    sharpnesses in `[amin, amax]`, every depth `J ≥ 1` and weights with a slope up to
    `avgSlope amin amax`: at every level the weighted curl form of the potential, `4 ^ (-i)` times
    the weighted squared norm of the potential in the gauge of the lifts and `4 ^ i` times the
    weighted squared norm of the current are at most `avgConst amin amax` times the weighted
    squared norm of the coarsest potential. -/
theorem AvgChain.weighted_bounds (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u)
    (hJ : 1 ≤ J) (hS : ∀ i, StepLaws (S i) 7) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ a i ∧ a i ≤ amax) (hγ : 0 ≤ γ) (hγ1 : γ ≤ avgSlope amin amax)
    (hω : SlopedWeights Nc γ ω)
    (hw : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (ω i)
      (ω (i + 1)) (stepFactor γ i)) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ avgConst amin amax * wNormSq (ω 0) (u 0) ∧
      wNormSq (ω i) (gaugedPot Nc u i) ≤ 4 ^ i * (avgConst amin amax * wNormSq (ω 0) (u 0)) ∧
      4 ^ i * wNormSq (ω i) (h i) ≤ avgConst amin amax * wNormSq (ω 0) (u 0) := by
  have hA : 0 < amax := ha0.trans_le ((ha 0 hJ).1.trans (ha 0 hJ).2)
  have hγ3 : γ ≤ 1 / 1000 := hγ1.trans (avgSlope_le hA)
  have hp : ∀ i x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hN0 := wNormSq_nn (hp 0) (u 0)
  obtain ⟨hW, hB⟩ := hc.energy_close hJ hS ha0 ha hγ hγ1 hω hw
  have hends := hc.levels_le hS ha0 (fun i hi ↦ (ha i hi).1) hγ hγ3 hω hw
  have hK := endConst_ge amin
  have hsum : wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0) ≤
      5 * (1 + amax) ^ 2 * wNormSq (ω 0) (u 0) := by
    nlinarith [mul_nonneg hA.le hN0, mul_nonneg (mul_nonneg hA.le hA.le) hN0]
  have hC : endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0)) ≤
      avgConst amin amax * wNormSq (ω 0) (u 0) := by
    refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans (le_of_eq ?_)
    unfold avgConst
    ring
  intro i hi
  obtain ⟨k1, k2⟩ := hends i hi
  refine ⟨k1.trans hC, k2.trans (mul_le_mul_of_nonneg_left hC (by positivity)), ?_⟩
  refine (hc.current_le hS hγ hγ3 hω hw i hi).trans (le_trans ?_ hC)
  have hB0 := wCurlSq_nn (hp J) (u J)
  have hW0 := wNormSq_nn (hp 0) (h 0)
  have h1 : 24 * wNormSq (ω 0) (h 0) ≤ endConst amin * wNormSq (ω 0) (h 0) :=
    mul_le_mul_of_nonneg_right (by linarith) hW0
  have h2 : 0 ≤ endConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J)) :=
    mul_nonneg (by linarith) (add_nonneg hN0 hB0)
  linarith

end Close

/-! ## Section 7. The lifts of one coarse link: their sizes and their tail -/

section Lifts

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {J : ℕ}
  {a : ℕ → ℝ} {h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ} {amin amax : ℝ}

/-- **THE THREE SIZES OF THE LIFT OF A COARSE FIELD THROUGH `m` BLOCK AVERAGES**, at every depth of
    the chain below and for any averages with the laws: the curl form, the squared norm and the
    squared norm of the Maxwell current of the potential of the level `m` in the gauge of the
    lifts. -/
theorem AvgChain.three_sizes (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ a i ∧ a i ≤ amax) {m : ℕ} (hm : m ≤ J) :
    coarseCurlForm (gaugedPot Nc u m) ≤ avgConst amin amax * linkNormSq (u 0) ∧
      linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * (avgConst amin amax * linkNormSq (u 0)) ∧
      4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m)) ≤
        curlCost amin ^ 2 * (avgConst amin amax * linkNormSq (u 0)) := by
  have hA : 0 < amax := ha0.trans_le ((ha 0 hJ).1.trans (ha 0 hJ).2)
  have hw1 : ∀ i, NearWeights (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (stepFactor 0 i) := fun i ↦ by
    have h1 : stepFactor 0 i = 1 := by
      unfold stepFactor
      rw [zero_mul, mul_zero, Real.exp_zero]
    rw [h1]
    exact nearWeights_one
  obtain ⟨k1, k2, k3⟩ := hc.weighted_bounds hJ hS ha0 ha le_rfl (avgSlope_pos hA).le
    (slopedWeights_one Nc) hw1 m hm
  rw [← wCurlSq_gaugedPot Nc u m, wCurlSq_one, wNormSq_one] at k1
  rw [wNormSq_one, wNormSq_one] at k2 k3
  refine ⟨k1, k2, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : linkNormSq (maxwellCur (u m)) ≤ curlCost amin ^ 2 * linkNormSq (h m) :=
    hc.drop.maxwellCur_le (fun _ _ ↦ rfl) (by norm_num) (fun k ↦ hS (m + k)) ha0
      fun k hk ↦ (ha (m + k) (by omega)).1
  have e : maxwellCur (gaugedPot Nc u m) = maxwellCur (u m) := by
    have e1 : gaugedPot Nc u m - latticeGrad4D (gaugeSeq Nc u m) = u m := by
      unfold gaugedPot
      abel
    rw [← maxwellCur_sub_latticeGrad (gaugedPot Nc u m) (gaugeSeq Nc u m), e1]
  rw [e]
  calc (4 : ℝ) ^ m * linkNormSq (maxwellCur (u m))
      ≤ 4 ^ m * (curlCost amin ^ 2 * linkNormSq (h m)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = curlCost amin ^ 2 * (4 ^ m * linkNormSq (h m)) := by ring
    _ ≤ curlCost amin ^ 2 * (avgConst amin amax * linkNormSq (u 0)) :=
        mul_le_mul_of_nonneg_left k3 (sq_nonneg _)

/-- **THE CURRENTS AND THE LIFTS OF ONE COARSE LINK FALL IN THE DISTANCE AT A RATE FREE OF THE DEPTH
    AND OF THE AVERAGES.** For the chain above the field equal to one at the link `e₀` and zero at
    the others. -/
theorem AvgChain.link_decay (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ a i ∧ a i ≤ amax) (e₀ : Link4D Nc)
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) {i : ℕ} (hi : i ≤ J) (e : Link4D (scaleBox4D i Nc)) :
    |h i e| ≤ (1 / 2) ^ i * (√(avgConst amin amax) * Real.exp (-(avgSlope amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) ∧
      |gaugedPot Nc u i e| ≤ 2 ^ i * (√(avgConst amin amax) * Real.exp (-(avgSlope amin amax *
        (1 / 2) ^ i * (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ) / 2))) := by
  have hA : 0 < amax := ha0.trans_le ((ha 0 hJ).1.trans (ha 0 hJ).2)
  have hγ := (avgSlope_pos (amin := amin) hA).le
  have hω := slopedWeights_distWeight Nc hγ e₀.1
  obtain ⟨-, k2, k3⟩ := hc.weighted_bounds hJ hS ha0 ha hγ le_rfl hω
    (fun i ↦ nearWeights_distWeight hγ e₀.1 i) i hi
  have hX : wNormSq (distWeight Nc (avgSlope amin amax) e₀.1 0) (u 0) = 1 := by
    rw [hu0]
    exact (wNormSq_single (N := Nc) (distWeight Nc (avgSlope amin amax) e₀.1 0) e₀).trans
      (distWeight_zero_self Nc (avgSlope amin amax) e₀.1)
  rw [hX, mul_one] at k2 k3
  have hpos : ∀ x, 0 ≤ distWeight Nc (avgSlope amin amax) e₀.1 i x := fun x ↦ (hω.pos i x).le
  have j2 := (weight_mul_sq_le_wNormSq _ hpos (gaugedPot Nc u i) e).trans k2
  have j3 := (mul_le_mul_of_nonneg_left (weight_mul_sq_le_wNormSq _ hpos (h i) e)
    (show (0 : ℝ) ≤ 4 ^ i by positivity)).trans k3
  have e4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
  have h2p : (0 : ℝ) < 2 ^ i := by positivity
  have hhp : (0 : ℝ) < (1 / 2) ^ i := by positivity
  constructor
  · have m1 : Real.exp (avgSlope amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * (2 ^ i * h i e) ^ 2 ≤
        avgConst amin amax := by
      refine le_trans (le_of_eq ?_) j3
      unfold distWeight
      rw [e4]
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) hhp.le
    rw [abs_mul, abs_of_pos h2p, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ i), e2, one_mul] at m2
    exact m2
  · have m1 : Real.exp (avgSlope amin amax * (1 / 2) ^ i *
        (siteInfDist e.1 (cornerSeq Nc e₀.1 i) : ℝ)) * ((1 / 2) ^ i * gaugedPot Nc u i e) ^ 2 ≤
        avgConst amin amax := by
      have m3 := mul_le_mul_of_nonneg_left j2 (show (0 : ℝ) ≤ (1 / 2) ^ i * (1 / 2) ^ i by
        positivity)
      have m4 : (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (4 ^ i * avgConst amin amax) =
          avgConst amin amax := by
        rw [e4]
        calc (1 / 2 : ℝ) ^ i * (1 / 2) ^ i * (2 ^ i * 2 ^ i * avgConst amin amax)
            = (2 ^ i * (1 / 2) ^ i) * (2 ^ i * (1 / 2) ^ i) * avgConst amin amax := by ring
          _ = avgConst amin amax := by rw [e2]; ring
      rw [m4] at m3
      refine le_trans (le_of_eq ?_) m3
      unfold distWeight
      ring
    have m2 := mul_le_mul_of_nonneg_left (abs_le_of_exp_mul_sq_le m1) h2p.le
    rw [abs_mul, abs_of_pos hhp, ← mul_assoc, e2, one_mul] at m2
    exact m2

/-- The size of the lift of one coarse link through a chain of averages with the laws. -/
def avgAmp (amin amax : ℝ) : ℝ := √(avgConst amin amax) * (1 + curlCost amin)

/-- A quarter of the rate of the tail of the lift, in the unit of the coarsest box. -/
def avgRate (amin amax : ℝ) : ℝ := avgSlope amin amax / 8

theorem avgRate_pos (hA : 0 < amax) : 0 < avgRate amin amax := by
  have h := avgSlope_pos (amin := amin) hA
  unfold avgRate
  positivity

theorem avgRate_le (hA : 0 < amax) : avgRate amin amax ≤ 1 / 64 := by
  have h := avgSlope_le (amin := amin) hA
  unfold avgRate
  linarith

theorem avgAmp_pos (ha0 : 0 < amin) (hA : 0 < amax) : 0 < avgAmp amin amax := by
  have h1 := Real.sqrt_pos.mpr (avgConst_pos (amin := amin) hA)
  have h2 := curlCost_pos ha0
  unfold avgAmp
  positivity

/-- **THE LIFT OF ONE COARSE LINK THROUGH `m` BLOCK AVERAGES HAS ITS SIZES AND ITS TAIL**, with
    numbers of the sharpnesses alone: free of the depth of the chain and of the averages. -/
theorem AvgChain.tailedLift (hc : AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u) (hJ : 1 ≤ J)
    (hS : ∀ i, StepLaws (S i) 7) (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ a i ∧ a i ≤ amax) {m : ℕ} (hm : m ≤ J) {e₀ : Link4D Nc}
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) :
    TailedLift Nc m (avgAmp amin amax) √(avgConst amin amax) (avgRate amin amax) e₀
      (gaugedPot Nc u m) := by
  have hAm : 0 < amax := ha0.trans_le ((ha 0 hJ).1.trans (ha 0 hJ).2)
  obtain ⟨k1, k2, k3⟩ := hc.three_sizes hJ hS ha0 ha hm
  have hX : linkNormSq (u 0) = 1 := by
    rw [hu0]
    exact linkNormSq_single_one (N := Nc) e₀
  rw [hX, mul_one] at k1 k2 k3
  have hC := avgConst_pos (amin := amin) hAm
  have hκ := curlCost_pos ha0
  have hA := avgAmp_pos ha0 hAm
  have hsq : √(avgConst amin amax) ^ 2 = avgConst amin amax := Real.sq_sqrt hC.le
  have hs0 : 0 ≤ √(avgConst amin amax) := Real.sqrt_nonneg _
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hqL : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h4L : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    norm_num
  have hAC : √(avgConst amin amax) ≤ avgAmp amin amax :=
    le_mul_of_one_le_right hs0 (by linarith)
  have hAK : √(avgConst amin amax) * curlCost amin ≤ avgAmp amin amax :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have hAinv : avgAmp amin amax / (1 / 2) ^ m = avgAmp amin amax * 2 ^ m := by
    rw [div_eq_iff hq.ne', mul_assoc, mul_comm ((2 : ℝ) ^ m), hqL, mul_one]
  refine ⟨⟨hA.le, mul_nonneg hA.le hq.le, div_nonneg hA.le hq.le, ?_, ?_, ?_⟩, fun ℓ ↦ ?_⟩
  · calc coarseCurlForm (gaugedPot Nc u m) ≤ avgConst amin amax := k1
      _ = √(avgConst amin amax) ^ 2 := hsq.symm
      _ ≤ avgAmp amin amax ^ 2 := pow_le_pow_left₀ hs0 hAC 2
  · have e1 : linkNormSq (maxwellCur (gaugedPot Nc u m)) =
        ((1 / 2 : ℝ) ^ m) ^ 2 * (4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m))) := by
      rw [h4L]
      calc linkNormSq (maxwellCur (gaugedPot Nc u m))
          = ((1 / 2 : ℝ) ^ m * 2 ^ m) ^ 2 * linkNormSq (maxwellCur (gaugedPot Nc u m)) := by
            rw [hqL]
            ring
        _ = ((1 / 2 : ℝ) ^ m) ^ 2 *
            (2 ^ m * 2 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m))) := by ring
    rw [e1]
    calc ((1 / 2 : ℝ) ^ m) ^ 2 * (4 ^ m * linkNormSq (maxwellCur (gaugedPot Nc u m)))
        ≤ ((1 / 2 : ℝ) ^ m) ^ 2 * (curlCost amin ^ 2 * avgConst amin amax) :=
          mul_le_mul_of_nonneg_left k3 (sq_nonneg _)
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 * (curlCost amin ^ 2 * √(avgConst amin amax) ^ 2) := by rw [hsq]
      _ = (√(avgConst amin amax) * curlCost amin * (1 / 2) ^ m) ^ 2 := by ring
      _ ≤ (avgAmp amin amax * (1 / 2) ^ m) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs0 hκ.le) hq.le)
            (mul_le_mul_of_nonneg_right hAK hq.le) 2
  · rw [hAinv]
    calc linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * avgConst amin amax := k2
      _ = (√(avgConst amin amax) * 2 ^ m) ^ 2 := by
          rw [h4L, mul_pow, hsq]
          ring
      _ ≤ (avgAmp amin amax * 2 ^ m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hAC (by positivity)) 2
  · have h1 := (hc.link_decay hJ hS ha0 ha e₀ hu0 hm ℓ).2
    have e : avgSlope amin amax * (1 / 2) ^ m *
        (siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 =
        4 * avgRate amin amax * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) := by
      unfold avgRate
      rw [one_div, inv_pow]
      ring
    rwa [e, ← mul_assoc] at h1

end Lifts

/-! ## Section 8. The chain above a coarse field: existence, linearity, and the form -/

section Form

variable (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
  (S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ))

/-- **EVERY COARSE FIELD IS THE COARSEST POTENTIAL OF A CHAIN, AND THE CHAIN IS LINEAR IN IT**, for
    any linear averages, positive sharpnesses and every form `|L u|²` of the finest level. -/
theorem exists_linear_chain_of {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (J : ℕ) :
    ∀ (κ : Type) [Fintype κ] (L : (Link4D (N J) → ℝ) →ₗ[ℝ] (κ → ℝ)),
      ∃ H U : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ),
        (∀ X : Link4D (N 0) → ℝ, U 0 X = X) ∧
        (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J → H (i + 1) X = pullOf (S i) (H i X)) ∧
        (∀ (X : Link4D (N 0) → ℝ) (i : ℕ), i < J →
          U i X = S i (U (i + 1) X) + (a i)⁻¹ • H i X) ∧
        ∀ (X : Link4D (N 0) → ℝ) (Y : Link4D (N J) → ℝ),
          ∑ ℓ, H J X ℓ * Y ℓ = ∑ k, L (U J X) k * L Y k := by
  induction J with
  | zero =>
    intro κ _ L
    obtain ⟨A, hA⟩ := exists_linear_adjoint L
    let I₀ : (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N 0) → ℝ) := LinearMap.id
    refine ⟨Function.update (fun _ ↦ 0) 0 (A ∘ₗ L ∘ₗ I₀), Function.update (fun _ ↦ 0) 0 I₀,
      fun X ↦ ?_, fun X i hi ↦ absurd hi (Nat.not_lt_zero i),
      fun X i hi ↦ absurd hi (Nat.not_lt_zero i), fun X Y ↦ ?_⟩
    · rw [Function.update_self]
      rfl
    · rw [Function.update_self, Function.update_self]
      exact hA (L (I₀ X)) Y
  | succ J ih =>
    intro κ _ L
    obtain ⟨T, hT⟩ := exists_linear_minimiser (S J) L (ha J)
    obtain ⟨A, hA⟩ := exists_linear_adjoint (S J)
    have hAp : ∀ z, A z = pullOf (S J) z := fun z ↦ eq_of_sum_mul_eq fun Y ↦ by
      rw [hA z Y, ← linkPair_eq_sum, ← linkPair_eq_sum, linkPair_pullOf]
    let L' : (Link4D (N J) → ℝ) →ₗ[ℝ] (Link4D (N J) ⊕ κ → ℝ) :=
      { toFun := fun v ↦ Sum.elim (fun ℓ ↦ √(a J) * (v ℓ - S J (T v) ℓ)) (fun k ↦ L (T v) k)
        map_add' := fun v w ↦ by
          funext s
          cases s with
          | inl ℓ =>
            simp only [map_add, Pi.add_apply, Sum.elim_inl]
            ring
          | inr k =>
            change L (T (v + w)) k = L (T v) k + L (T w) k
            rw [T.map_add, L.map_add]
            rfl
        map_smul' := fun c v ↦ by
          funext s
          cases s with
          | inl ℓ =>
            simp only [map_smul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]
            ring
          | inr k =>
            change L (T (c • v)) k = c * L (T v) k
            rw [T.map_smul, L.map_smul]
            rfl }
    have hLl : ∀ v ℓ, L' v (Sum.inl ℓ) = √(a J) * (v ℓ - S J (T v) ℓ) := fun _ _ ↦ rfl
    have hLr : ∀ v k, L' v (Sum.inr k) = L (T v) k := fun _ _ ↦ rfl
    obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := ih _ L'
    have hcur : ∀ X : Link4D (N 0) → ℝ, H J X = a J • (U J X - S J (T (U J X))) := by
      intro X
      refine eq_of_sum_mul_eq fun Y ↦ ?_
      rw [htop X Y, Fintype.sum_sum_type]
      simp only [hLl, hLr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← hT (U J X) (T Y), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have e := Real.mul_self_sqrt (ha J).le
      calc √(a J) * (U J X ℓ - S J (T (U J X)) ℓ) * (√(a J) * (Y ℓ - S J (T Y) ℓ)) +
            a J * ((U J X ℓ - S J (T (U J X)) ℓ) * S J (T Y) ℓ)
          = √(a J) * √(a J) * ((U J X ℓ - S J (T (U J X)) ℓ) * (Y ℓ - S J (T Y) ℓ)) +
            a J * ((U J X ℓ - S J (T (U J X)) ℓ) * S J (T Y) ℓ) := by ring
        _ = a J * (U J X ℓ - S J (T (U J X)) ℓ) * Y ℓ := by rw [e]; ring
    have hne : ∀ i, i ≤ J → i ≠ J + 1 := fun i hi ↦ by omega
    refine ⟨Function.update H (J + 1) (A ∘ₗ H J), Function.update U (J + 1) (T ∘ₗ U J),
      fun X ↦ ?_, fun X i hi ↦ ?_, fun X i hi ↦ ?_, fun X Y ↦ ?_⟩
    · rw [Function.update_of_ne (hne 0 (Nat.zero_le J))]
      exact hU0 X
    · rw [Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · rw [Function.update_of_ne (hne (i + 1) h1)]
        exact hpull X i h1
      · subst h1
        rw [Function.update_self]
        exact hAp (H i X)
    · rw [Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi)),
        Function.update_of_ne (hne i (Nat.lt_succ_iff.mp hi))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · rw [Function.update_of_ne (hne (i + 1) h1)]
        exact hrel X i h1
      · subst h1
        rw [Function.update_self, hcur X, smul_smul, inv_mul_cancel₀ (ha i).ne', one_smul]
        change U i X = S i (T (U i X)) + (U i X - S i (T (U i X)))
        abel
    · rw [Function.update_self, Function.update_self]
      have h1 : ∑ ℓ, A (H J X) ℓ * Y ℓ = ∑ ℓ, H J X ℓ * S J Y ℓ := hA (H J X) Y
      have h2 : ∑ ℓ, H J X ℓ * S J Y ℓ =
          ∑ ℓ, a J * ((U J X ℓ - S J (T (U J X)) ℓ) * S J Y ℓ) := by
        rw [hcur X]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      exact h1.trans (h2.trans (hT (U J X) Y))

/-- **A LINEAR CHAIN ABOVE EVERY COARSE FIELD**, with the curl form at the finest level. -/
theorem exists_linear_avgChain {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (J : ℕ) :
    ∃ H U : ∀ i : ℕ, (Link4D (N 0) → ℝ) →ₗ[ℝ] (Link4D (N i) → ℝ),
      ∀ X : Link4D (N 0) → ℝ,
        U 0 X = X ∧ AvgChain N S J a (fun i ↦ H i X) fun i ↦ U i X := by
  obtain ⟨H, U, hU0, hpull, hrel, htop⟩ := exists_linear_chain_of N S ha J _
    (curlMapLin ℝ (N J))
  refine ⟨H, U, fun X ↦ ⟨hU0 X, hpull X, hrel X, fun Y ↦ ?_⟩⟩
  rw [linkPair_eq_sum, curlPair_eq_sum]
  exact htop X Y

variable {N S} {J : ℕ} {a : ℕ → ℝ} {h u h' u' : ∀ j, Link4D (N j) → ℝ}

theorem linkPair_add_smul {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (k X Y : Link4D M → ℝ) (c : ℝ) :
    linkPair k (X + c • Y) = linkPair k X + c * linkPair k Y := by
  rw [linkPair_eq_sum, linkPair_eq_sum, linkPair_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change k ℓ * (X ℓ + c * Y ℓ) = _
  ring

/-- **THE PAIRING OF THE CURRENT OF ONE COARSE FIELD WITH ANOTHER** is the sum over the levels of
    the compliances times the pairings of the currents plus the pairing of the finest curls. -/
theorem AvgChain.pairing (hc : AvgChain N S J a h u) (hc' : AvgChain N S J a h' u') :
    linkPair (h 0) (u' 0) = ∑ i ∈ Finset.range J, (a i)⁻¹ * linkPair (h i) (h' i) +
      curlPair (u J) (u' J) := by
  have key : ∀ j, j ≤ J → linkPair (h 0) (u' 0) =
      ∑ i ∈ Finset.range j, (a i)⁻¹ * linkPair (h i) (h' i) + linkPair (h j) (u' j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
    | succ j ih =>
      intro hj
      have hj' : j < J := hj
      have h1 : linkPair (h j) (u' j) = linkPair (h (j + 1)) (u' (j + 1)) +
          (a j)⁻¹ * linkPair (h j) (h' j) := by
        rw [hc.pull j hj', linkPair_pullOf, ← linkPair_add_smul]
        exact congrArg _ (hc'.rel j hj')
      rw [ih (Nat.le_of_succ_le hj), h1, Finset.sum_range_succ]
      ring
  rw [key J le_rfl, hc.top]

/-- **THE PAIRING IS SYMMETRIC IN THE TWO COARSE FIELDS.** -/
theorem AvgChain.pairing_symm (hc : AvgChain N S J a h u) (hc' : AvgChain N S J a h' u') :
    linkPair (h 0) (u' 0) = linkPair (h' 0) (u 0) := by
  rw [hc.pairing hc', hc'.pairing hc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [linkPair_comm]
  · rw [curlPair_eq_sum, curlPair_eq_sum]
    exact Finset.sum_congr rfl fun P _ ↦ mul_comm _ _

/-- **THE PAIRING OF A CURRENT WITH ITS COARSE FIELD IS THE LEAST ENERGY** of the fields of the
    levels above the coarse field: the form of the `J` block steps through the averages `S`. -/
theorem AvgChain.pairing_le (hc : AvgChain N S J a h u) (ha : ∀ j, j < J → 0 < a j)
    (y : ∀ j, Link4D (N j) → ℝ) (hy : y 0 = u 0) :
    linkPair (h 0) (u 0) ≤ ∑ i ∈ Finset.range J, a i * linkNormSq (y i - S i (y (i + 1))) +
      coarseCurlForm (y J) := by
  have key : ∀ j, j ≤ J → linkPair (h 0) (y 0) =
      ∑ i ∈ Finset.range j, linkPair (h i) (y i - S i (y (i + 1))) + linkPair (h j) (y j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
    | succ j ih =>
      intro hj
      have h1 : linkPair (h (j + 1)) (y (j + 1)) = linkPair (h j) (S j (y (j + 1))) := by
        rw [hc.pull j hj, linkPair_pullOf]
      rw [ih (Nat.le_of_succ_le hj), Finset.sum_range_succ, h1, linkPair_sub_right]
      ring
  have h1 := key J le_rfl
  rw [hy, hc.top] at h1
  have h2 := hc.pairing hc
  rw [curlPair_self] at h2
  have h3 : ∀ i ∈ Finset.range J, 2 * linkPair (h i) (y i - S i (y (i + 1))) ≤
      (a i)⁻¹ * linkPair (h i) (h i) + a i * linkNormSq (y i - S i (y (i + 1))) := by
    intro i hi
    have hi' := ha i (Finset.mem_range.mp hi)
    have h4 := two_linkPair_le (inv_pos.mpr hi') (h i) (y i - S i (y (i + 1)))
    rw [div_inv_eq_mul, mul_comm (linkNormSq _) (a i)] at h4
    have h5 : linkPair (h i) (h i) = linkNormSq (h i) := by
      unfold linkPair linkNormSq
      exact Finset.sum_congr rfl fun ℓ _ ↦ real_inner_self_eq_norm_sq _
    rw [h5]
    exact h4
  have h6 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h6
  have h7 : 2 * curlPair (u J) (y J) ≤ coarseCurlForm (u J) + coarseCurlForm (y J) := by
    rw [← curlPair_self, ← curlPair_self, curlPair_eq_sum, curlPair_eq_sum, curlPair_eq_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun P _ ↦ by
      nlinarith [sq_nonneg (linPlaqCurl (u J) P - linPlaqCurl (y J) P)]
  linarith

end Form

/-! ## Section 9. The lifts through the averages between the two -/

section Mixed

variable (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]

/-- **THE LIFTS OF ONE COARSE LINK THROUGH ANY AVERAGES WITH THE LAWS**: a chain above the field
    equal to one at the link `e₀` and zero at the others, whose potentials in the gauge of the
    lifts have their sizes and their tail at every level, with numbers of the sharpnesses
    alone. -/
theorem exists_tailedLifts
    {S : ∀ i, (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)}
    (hS : ∀ i, StepLaws (S i) 7) {a : ℕ → ℝ} {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, amin ≤ a i ∧ a i ≤ amax) {J : ℕ} (hJ : 1 ≤ J) (e₀ : Link4D Nc) :
    ∃ h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ, AvgChain (fun i ↦ scaleBox4D i Nc) S J a h u ∧
      u 0 = Pi.single e₀ (1 : ℝ) ∧ ∀ m, m ≤ J →
        TailedLift Nc m (avgAmp amin amax) √(avgConst amin amax) (avgRate amin amax) e₀
          (gaugedPot Nc u m) := by
  obtain ⟨H, U, hHU⟩ := exists_linear_avgChain (fun i ↦ scaleBox4D i Nc) S
    (fun i ↦ ha0.trans_le (ha i).1) J
  obtain ⟨hU0, hc⟩ := hHU (Pi.single e₀ (1 : ℝ))
  exact ⟨_, _, hc, hU0, fun m hm ↦ hc.tailedLift hJ hS ha0 (fun i _ ↦ ha i) hm hU0⟩

/-- **THE LIFTS THROUGH THE AVERAGES BETWEEN THE MEAN OVER THE REFLECTIONS AND THE STAPLED
    AVERAGE**, with one share for each step: their sizes and their tail are free of the depth and
    of the shares. -/
theorem exists_tailedLifts_mixLin {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) {a : ℕ → ℝ}
    {amin amax : ℝ} (ha0 : 0 < amin) (ha : ∀ i, amin ≤ a i ∧ a i ≤ amax) {J : ℕ} (hJ : 1 ≤ J)
    (e₀ : Link4D Nc) :
    ∃ h u : ∀ i, Link4D (scaleBox4D i Nc) → ℝ, AvgChain (fun i ↦ scaleBox4D i Nc)
        (fun i ↦ mixLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc) (t i)) J a h u ∧
      u 0 = Pi.single e₀ (1 : ℝ) ∧ ∀ m, m ≤ J →
        TailedLift Nc m (avgAmp amin amax) √(avgConst amin amax) (avgRate amin amax) e₀
          (gaugedPot Nc u m) :=
  exists_tailedLifts Nc (fun i ↦ stepLaws_mixLin (fun _ ↦ rfl) (ht i).1 (ht i).2) ha0 ha hJ e₀

end Mixed

end

end Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D
