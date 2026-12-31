/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
import Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D

/-!
# A chain of block averages contracts a kernel null on gradients along the lifts of a coarse link

Namespace
`Aperanton.ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D`.

## What it binds

`cornerRead y`: the reading of a fine link field along the two fine links below a coarse link, from
the corner of its block. `AverageLaw A c θ`: THE LAWS OF A BLOCK AVERAGE AT THE UNIT FIELD, for a
linear map `A` from the fine to the coarse real link fields: the average of a gradient is the
gradient of the values at the corners; it is the reading at the corner up to `c` times the curls; it
contracts the square norm by `θ` up to a gradient of size at most four times the size of the field;
it reads the fine links within three steps of the corner, with the sum of the coefficients at most
ten. `stapLin`: the stapled average as a linear map. `chainAvg Nc A m`: the averages of `m` steps
one after another. `SlopeKer q η`: a kernel of two links that is null on the gradients in its second
argument, unchanged by the translations, with `|q j e| ≤ η (1 + d) ^ (- 20)`; no symmetry of the two
arguments is asked. `kerCur q y` (root 2873): the field of the values of the kernel on `y`.
`TailedLift Nc m A S γ e₀ y` (root 2780): the lift of the coarse link `e₀` through `m` steps by
its three sizes and its tail. `slopeFactor A S γ c θ m`: a number of the lifts and of the averages
times `(1 + m) ^ 21 / 2 ^ m`.

## What it proves

1. `averageLaw_stapLin`: the stapled average has the laws with `c = 16` and `θ = √17 / 6`, and
   `AverageLaw.mix`: they pass to convex combinations.
2. THE CONTRACTION (`abs_chainAvg_kerCur_lift_le`): for a kernel null on gradients and the lift `y`
   of a coarse link `e₀` through `m` steps, the averages of the `m` steps of the field `kerCur q y`
   are at most `slopeFactor · η · (1 + d(e₀, ℓ)) ^ (- 20)` at the coarse link `ℓ`, whatever the
   number of the sites.
3. `tendsto_slopeFactor`, `exists_slopeFactor_le`: the factor goes to zero with `m`.
4. `abs_stapledChain_kerCur_gaugedPot_le`: the same for the chain of the stapled averages and the
   exact lifts in the gauge of the lifts, with numbers that read the two bounds of the sharpnesses
   alone.

## The proof

Near the lift the field `kerCur q y` is a sum of a field with a bounded sum of its fourth powers and
small curls: its fourth powers are not summable with a smaller exponent, and the average of a step
raises the square norm of such a field. The state of the chain is therefore a sum of three fields: a
field `s` measured by the sum of its fourth powers and by its curls, which the average of the
decimations keeps; a field `w` measured in the square norm, which every step contracts and which
takes the curls of the first field; and a gradient, whose size grows by a fixed amount at every step
(`exists_state_step`, `abs_chainAvg_le`). So `m` steps raise the bound by a multiple of `m` alone.
Far from the lift the tail of the lift and the weight of the kernel give the bound link by link, and
the averages, which read links within three steps, keep it (`abs_chainAvg_kerCur_lift_le_far`).

## The row

Root 2782 reads the form of a kernel null on gradients in BOTH of its arguments along two lifts.
The derivative of a field that joins two ladders is a kernel null on gradients in one argument,
whose first argument is the link of the field; that argument is taken by the averages of the steps
and not by a lift. Here is its contraction, at the same weight.

## The constants at the values the hypotheses force

With the sharpnesses between `1 / 2` and `2` (exact rational enclosures from the definitions,
ck/ck1_numbers.cjs beside the text in the working folder): `liftRate = 1.4 10 ^ (-12)`,
`liftAmp = 8.9 10 ^ 14`, `nearNumber 16 (√17 / 6) < 1.02 10 ^ 6`; the factor is at most
`10 ^ 341 (1 + m) ^ 21 / 2 ^ m`. AGAINST THE QUANTITY IT IS USED WITH: it is at most `1 / 4` from
`m = 1353` on and above it at `1352`, below the number of steps that the contraction of the third
derivative asks (3713, root 2780). With no weight, `(1 + 8 m) nearNumber A / 2 ^ m` is at most
`1 / 4` from `m = 81` on.

## The controls

`η = 0`: both sides are zero. A gradient in the place of the lift: the field is zero by the null
property. The laws of the stapled average were computed from its definition apart from the proof
(ck/ck2_laws.cjs): the contraction `17 / 36` is attained at the momentum `(π, π, π, π)`, the sum of
the coefficients is five. `θ < 1` is used: the reading along two links has the other three laws and
`θ = √2`, and its values grow like `2 ^ (m / 2)` (ck/ck3_theta.cjs). On the exact lifts the largest
value over the kernels of the class that read links one step away halves with each step when no
weight is asked, and with the weight it is `1.55` for one step on a coarse torus of side two: the
number of steps is a part of the statement (ck/ck4_lifts.cjs, numerical). The forged claim gives the
exponent `21` to the weight.

## The field it works towards

The second invariant of the quadratic form of a level for a ladder with an average that is not
symmetric under the reflections, through the field that joins it to the symmetric ladder (root
2873): the slope of that field stays of the weight `(1 + d) ^ (- 20)` with a number free of the
depth when the factor is at most one half and every step adds a bounded kernel. With it the class of
the levels, through `su2_chartModulusOfLevelWeights` (root 2727) the chart modulus of the weight
of every level, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`cornerRead`; `AverageLaw`; `linkNormSq_mix_le`; `AverageLaw.mix`; `abs_linFwdTrans_le`;
`linFwdTrans_map_lin`; `cellCentre`; `cellCentre_eq`; `abs_cellCentre_le`;
`linkNormSq_stapAvg_add_centre_dbl_le`; `linkNormSq_stapAvg_add_centre_le`; `stapLin`;
`stapLin_apply`; `linkNormSq_eq_weight_one`; `averageLaw_stapLin`; `sum_avgDecimation_four_le`;
`coarseCurlForm_avgDecimation_le`; `abs_avgConnector_le`;
`linkNormSq_allOffsetsAvg_sub_corner_le`; `sqrt_linkNormSq_add_le`; `sqrt_linkNormSq_sub_le`;
`abs_le_of_sum_four_le`; `abs_le_of_linkNormSq_le`; `exists_state_step`; `chainAvg`;
`chainAvg_succ`; `abs_chainAvg_state_le`; `abs_chainAvg_le`; `SlopeKer`; `kerCur_sub`;
`SlopeKer.kerCur_grad`; `SlopeKer.abs_kerCur_le`; `SlopeKer.powNorm_kerCur_le`;
`linkNormSq_le_powNorm_two`; `sum_four_le_powNorm`; `SlopeKer.diffField_kerCur`;
`SlopeKer.linkNormSq_kerCur_le`; `coarseCurlForm_le_sum_diffField`;
`SlopeKer.coarseCurlForm_kerCur_le`; `SlopeKer.powNorm_four_kerCur_le`; `pow_le_side`;
`SlopeKer.kerCur_lift_sizes`; `nearNumber`; `nearNumber_nonneg`;
`abs_chainAvg_kerCur_lift_le_near`; `two_mul_siteInfDist_le`; `abs_chainAvg_le_of_antitone`;
`SlopeKer.weight_mul_abs_kerCur_le`; `SlopeKer.abs_kerCur_lift_le`;
`SlopeKer.abs_kerCur_lift_le_far`; `farProfile`; `farProfile_antitone`; `farNumber`;
`farNumber_nonneg`; `far_powers_le`; `abs_chainAvg_kerCur_lift_le_far`; `slopeFactor`;
`abs_chainAvg_kerCur_lift_le`; `tendsto_slopeFactor`; `exists_slopeFactor_le`;
`abs_stapledChain_kerCur_gaugedPot_le`.

## The domain of the statements

Every box of four dimensions, every number `m ≥ 1` of block steps, every family of averages with the
laws for `θ < 1`, every kernel of the class on the finest box; the exact lifts of the stapled chain
for all sharpnesses between two positive numbers.
-/

set_option autoImplicit false

namespace Aperanton.ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm shiftedDecimation allOffsetsAvg)
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
  (avgConnector avgDecimation allOffsetsAvg_eq_avgDecimation_sub_grad sum_avgDecimation_sq_le
    coarseCurlForm_add_latticeGrad)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (coarseCurlForm_allOffsetsAvg_le)
open Aperanton.SixteenOffsetAverageInWeightedNorms4D
  (WeightNear sum_weight_stapAvg_sub_corner_sq_le sum_weight_allOffsetsAvg_sub_corner_sq_le)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
  (wCurlSq wCurlSq_one)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg stapAvg_add stapAvg_latticeGrad)
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_map_lin)
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
  (reEntry oneByOneField reEntry_oneByOneField frobNormSqC_oneByOneField
    sq_reEntry_le_frobNormSqC stepTorus_eq_shiftSite4D stapledReading_eq_linStapledAvg)
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
  (stapledReadingField cornerLift linkL2NormSq_stapledReadingField_sub_le
    stapledReadingField_siteGrad_cornerLift)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (siteGrad)
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D (stapledReading)
open Aperanton.BalabanBlockPropagatorCoercivity4D
  (Torus4D LinkTorus4D stepTorus frobNormSqC linkL2NormSq)
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D (cellLin pathAvg)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (stapCoeff linStapledAvg_eq_sum_coeff sum_abs_stapCoeff_row_le
    siteInfDist_dbl_le_of_stapCoeff_ne_zero)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredNorm)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D (wrapDef)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (linGauge linGauge_shift_sub incSize)
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D (FieldSizes)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D (cornerSeq)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow distPow_nonneg sum_distPow_mul_centredNorm_le defectSum_distPow_le powExpConst
    powExpConst_pos tailPair_le_far sum_links_exp_le TailedLift exp_neg_sixteen_mul_le liftAmp
    liftAmp_pos liftRate liftRate_pos liftRate_le tailedLift_gaugedPot)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (LevelChain chainConst)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D (gaugedPot)
open Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D
  (kerCur linkNormSq_eq_sum_sq)

noncomputable section

/-! ## Section 1. The laws of a block average at the unit field -/

section Laws

variable {Nc Nf : Fin 4 → ℕ}

/-- **The reading of a fine link field along the two fine links below a coarse link**, from the
    corner of its block. -/
def cornerRead (y : Link4D Nf → ℝ) : Link4D Nc → ℝ :=
  fun ℓ ↦ linLongTwoStep y (dblSite4D (Nf := Nf) ℓ.1) ℓ.2

/-- **THE LAWS OF A BLOCK AVERAGE AT THE UNIT FIELD**, for a linear map from the fine to the coarse
    real link fields. The average of a gradient is the gradient of the values at the corners of the
    blocks; the average is the reading at the corner up to the curls, with the number `c`; it
    contracts the square norm by `θ`, up to the gradient of a function of the coarse sites of
    size at most four times the size of the field; and at a coarse link it reads the fine links
    within three steps of the corner, with coefficients of the sum at most ten. -/
structure AverageLaw [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (A : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (c θ : ℝ) : Prop where
  grad : ∀ φ : Site4D Nf → ℝ,
    A (latticeGrad4D φ) = latticeGrad4D fun x : Site4D Nc ↦ φ (dblSite4D x)
  corner : ∀ y : Link4D Nf → ℝ, linkNormSq (A y - cornerRead y) ≤ c ^ 2 * coarseCurlForm y
  contract : ∀ w : Link4D Nf → ℝ, ∃ χ : Site4D Nc → ℝ,
    (∀ B : ℝ, (∀ e, |w e| ≤ B) → ∀ x, |χ x| ≤ 4 * B) ∧
      linkNormSq (A w + latticeGrad4D χ) ≤ θ ^ 2 * linkNormSq w
  range : ∀ (y : Link4D Nf → ℝ) (ℓ : Link4D Nc) (B : ℝ),
    (∀ j : Link4D Nf, siteInfDist j.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 → |y j| ≤ B) →
      |A y ℓ| ≤ 10 * B

/-- The squared norm of a convex combination of two link fields. -/
theorem linkNormSq_mix_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u v : Link4D N → ℝ) :
    linkNormSq ((1 - t) • u + t • v) ≤ (1 - t) * linkNormSq u + t * linkNormSq v := by
  rw [linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  change ((1 - t) * u e + t * v e) ^ 2 ≤ _
  have h2 := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (u e - v e))
  linarith

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **The laws pass to the convex combinations** of two averages, with the same numbers. -/
theorem AverageLaw.mix {A A' : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {c θ t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hA : AverageLaw A c θ) (hA' : AverageLaw A' c θ) :
    AverageLaw ((1 - t) • A + t • A') c θ where
  grad φ := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hA.grad, hA'.grad,
      ← add_smul, sub_add_cancel, one_smul]
  corner y := by
    have e : ((1 - t) • A + t • A') y - cornerRead y =
        (1 - t) • (A y - cornerRead y) + t • (A' y - cornerRead y) := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      module
    rw [e]
    refine (linkNormSq_mix_le h0 h1 _ _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hA.corner y) (sub_nonneg.mpr h1)
    have h3 := mul_le_mul_of_nonneg_left (hA'.corner y) h0
    linarith
  contract w := by
    obtain ⟨χ, hχ, h2⟩ := hA.contract w
    obtain ⟨χ', hχ', h3⟩ := hA'.contract w
    have s : 0 ≤ 1 - t := sub_nonneg.mpr h1
    refine ⟨fun x ↦ (1 - t) * χ x + t * χ' x, fun B hB x ↦ ?_, ?_⟩
    · have a1 := abs_le.mp (hχ B hB x)
      have a2 := abs_le.mp (hχ' B hB x)
      rw [abs_le]
      constructor
      · linarith [mul_le_mul_of_nonneg_left a1.1 s, mul_le_mul_of_nonneg_left a2.1 h0]
      · linarith [mul_le_mul_of_nonneg_left a1.2 s, mul_le_mul_of_nonneg_left a2.2 h0]
    · have e : ((1 - t) • A + t • A') w + latticeGrad4D (fun x ↦ (1 - t) * χ x + t * χ' x) =
          (1 - t) • (A w + latticeGrad4D χ) + t • (A' w + latticeGrad4D χ') := by
        funext ℓ
        change (1 - t) * A w ℓ + t * A' w ℓ +
            ((1 - t) * χ (shiftSite4D ℓ.1 ℓ.2) + t * χ' (shiftSite4D ℓ.1 ℓ.2) -
              ((1 - t) * χ ℓ.1 + t * χ' ℓ.1)) =
          (1 - t) * (A w ℓ + (χ (shiftSite4D ℓ.1 ℓ.2) - χ ℓ.1)) +
            t * (A' w ℓ + (χ' (shiftSite4D ℓ.1 ℓ.2) - χ' ℓ.1))
        ring
      rw [e]
      refine (linkNormSq_mix_le h0 h1 _ _).trans ?_
      have h4 := mul_le_mul_of_nonneg_left h2 s
      have h5 := mul_le_mul_of_nonneg_left h3 h0
      linarith
  range y ℓ B hB := by
    have a1 := abs_le.mp (hA.range y ℓ B hB)
    have a2 := abs_le.mp (hA'.range y ℓ B hB)
    have s : 0 ≤ 1 - t := sub_nonneg.mpr h1
    change |(1 - t) * A y ℓ + t * A' y ℓ| ≤ _
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left a1.1 s, mul_le_mul_of_nonneg_left a2.1 h0]
    · linarith [mul_le_mul_of_nonneg_left a1.2 s, mul_le_mul_of_nonneg_left a2.2 h0]

end Laws

/-! ## Section 2. The stapled average has the laws -/

section Stapled

/-- A path sum reads four links at most. -/
theorem abs_linFwdTrans_le {Nf : Fin 4 → ℕ} {w : Link4D Nf → ℝ} {B : ℝ} (hB : ∀ e, |w e| ≤ B)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    |linFwdTrans w z η σ| ≤ 4 * B := by
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB (z, 0))
  have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), |linCondStep w y ν b| ≤ B := by
    intro y ν b
    cases b
    · change |(0 : ℝ)| ≤ B
      rwa [abs_zero]
    · exact hB _
  unfold linFwdTrans
  dsimp only
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_three (linCondStep w z (σ 0) (η (σ 0)))
    (linCondStep w (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
    (linCondStep w (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2)))
  linarith [h1, hstep z (σ 0) (η (σ 0)),
    hstep (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)),
    hstep (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)),
    hstep (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2))) (σ 3) (η (σ 3))]

/-- A path sum commutes with a linear map of the values. -/
theorem linFwdTrans_map_lin {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (T : E →ₗ[ℝ] E') {Nf : Fin 4 → ℕ} (A : Link4D Nf → E) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (fun e ↦ T (A e)) z η σ = T (linFwdTrans A z η σ) := by
  unfold linFwdTrans linCondStep
  cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;> simp

/-- **The centre of a cell**: the mean of the path sums of a real field from the corner of the
    block to its sixteen sites, over the orders of the four directions. -/
def cellCentre {Nc Nf : Fin 4 → ℕ} (w : Link4D Nf → ℝ) (x : Site4D Nc) : ℝ :=
  reEntry (cellLin (Nc := Nc) (oneByOneField w) x)

theorem cellCentre_eq {Nc Nf : Fin 4 → ℕ} (w : Link4D Nf → ℝ) (x : Site4D Nc) :
    cellCentre w x = 1 / 384 * ∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
      linFwdTrans w (dblSite4D (Nf := Nf) x) η σ := by
  unfold cellCentre cellLin pathAvg
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1

theorem abs_cellCentre_le {Nc Nf : Fin 4 → ℕ} {w : Link4D Nf → ℝ} {B : ℝ}
    (hB : ∀ e, |w e| ≤ B) (x : Site4D Nc) : |cellCentre w x| ≤ 4 * B := by
  rw [cellCentre_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 384)]
  have h : |∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
      linFwdTrans w (dblSite4D (Nf := Nf) x) η σ| ≤
      ∑ _η : Fin 4 → Bool, ∑ _σ : Equiv.Perm (Fin 4), 4 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
        abs_linFwdTrans_le hB _ η σ))
  have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, h16, h24] at h
  simp only [nsmul_eq_mul] at h
  push_cast at h
  linarith

/-- **The contraction of the stapled average with the centre of the cells**, on the box with
    doubled sides. -/
theorem linkNormSq_stapAvg_add_centre_dbl_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] (w : Link4D (fun μ ↦ 2 * N μ) → ℝ) :
    linkNormSq (stapAvg (Nc := N) w + latticeGrad4D (cellCentre w)) ≤
      17 / 36 * linkNormSq w := by
  have e1 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (oneByOneField w e)) = w :=
    funext fun e ↦ reEntry_oneByOneField w e
  have hD : ∀ ℓ : Link4D N,
      (stapAvg (Nc := N) w + latticeGrad4D (cellCentre w) : Link4D N → ℝ) ℓ =
      reEntry ((stapledReadingField (oneByOneField w) - stapledReadingField
        (siteGrad (cornerLift fun y : Torus4D N ↦ cellLin (oneByOneField w) y))) ℓ) := by
    rintro ⟨y, μ⟩
    rw [stapledReadingField_siteGrad_cornerLift, Pi.sub_apply, map_sub]
    change linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) w (y, μ) +
        (reEntry (cellLin (oneByOneField w) (shiftSite4D y μ)) -
          reEntry (cellLin (oneByOneField w) y)) =
      reEntry (stapledReading (oneByOneField w) y μ) -
        reEntry (cellLin (oneByOneField w) y - cellLin (oneByOneField w) (stepTorus y μ))
    rw [stapledReading_eq_linStapledAvg (oneByOneField w) y μ, ← linStapledAvg_map_lin reEntry,
      e1, map_sub, stepTorus_eq_shiftSite4D]
    ring
  have hg := linkL2NormSq_stapledReadingField_sub_le (oneByOneField w)
  calc linkNormSq (stapAvg (Nc := N) w + latticeGrad4D (cellCentre w))
      = ∑ ℓ : Link4D N, reEntry ((stapledReadingField (oneByOneField w) - stapledReadingField
          (siteGrad (cornerLift fun y : Torus4D N ↦ cellLin (oneByOneField w) y))) ℓ) ^ 2 := by
        rw [linkNormSq_eq_sum_sq]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hD ℓ]
    _ ≤ ∑ ℓ : Link4D N, frobNormSqC ((stapledReadingField (oneByOneField w) -
          stapledReadingField
            (siteGrad (cornerLift fun y : Torus4D N ↦ cellLin (oneByOneField w) y))) ℓ) :=
        Finset.sum_le_sum fun ℓ _ ↦ sq_reEntry_le_frobNormSqC _
    _ = linkL2NormSq (stapledReadingField (oneByOneField w) - stapledReadingField
          (siteGrad (cornerLift fun y : Torus4D N ↦ cellLin (oneByOneField w) y))) := rfl
    _ ≤ 17 / 36 * linkL2NormSq (oneByOneField w) := hg
    _ = 17 / 36 * linkNormSq w := by
        rw [linkNormSq_eq_sum_sq]
        unfold linkL2NormSq
        congr 1
        exact Finset.sum_congr rfl fun e _ ↦ frobNormSqC_oneByOneField w e

variable {Nc Nf : Fin 4 → ℕ}

theorem linkNormSq_stapAvg_add_centre_le [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Link4D Nf → ℝ) :
    linkNormSq (stapAvg (Nc := Nc) w + latticeGrad4D (cellCentre w)) ≤ 17 / 36 * linkNormSq w := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact linkNormSq_stapAvg_add_centre_dbl_le w

/-- The stapled average on the real link fields, as a linear map. -/
def stapLin (Nc Nf : Fin 4 → ℕ) : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) where
  toFun y := stapAvg (Nc := Nc) y
  map_add' a b := stapAvg_add a b
  map_smul' r a := funext fun ℓ ↦ linStapledAvg_map_lin (LinearMap.lsmul ℝ ℝ r) a ℓ

theorem stapLin_apply (y : Link4D Nf → ℝ) : stapLin Nc Nf y = stapAvg (Nc := Nc) y := rfl

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The squared norm over the links as a sum over the sites with the weight one. -/
theorem linkNormSq_eq_weight_one (X : Link4D Nc → ℝ) :
    linkNormSq X = ∑ x : Site4D Nc, (1 : ℝ) * ∑ μ : Fin 4, X (x, μ) ^ 2 := by
  rw [linkNormSq_eq_sum_sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ (one_mul _).symm

/-- **THE STAPLED AVERAGE HAS THE LAWS**, with the numbers `16` and `√17 / 6`. -/
theorem averageLaw_stapLin (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    AverageLaw (stapLin Nc Nf) 16 √(17 / 36) where
  grad φ := stapAvg_latticeGrad hNf φ
  corner y := by
    have h := sum_weight_stapAvg_sub_corner_sq_le hNf (fun _ : Site4D Nc ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) y
    rw [wCurlSq_one] at h
    rw [linkNormSq_eq_weight_one]
    refine h.trans (le_of_eq ?_)
    norm_num
  contract w := by
    refine ⟨cellCentre w, fun B hB x ↦ abs_cellCentre_le hB x, ?_⟩
    rw [Real.sq_sqrt (by norm_num)]
    exact linkNormSq_stapAvg_add_centre_le hNf w
  range y ℓ B hB := by
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (dblSite4D ℓ.1, ℓ.2) (by
      rw [siteInfDist_self]
      exact Nat.zero_le _))
    change |linStapledAvg y ℓ| ≤ _
    rw [linStapledAvg_eq_sum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ e : Link4D Nf, |stapCoeff ℓ e • y e| ≤ |stapCoeff ℓ e| * B := by
      intro e
      rw [smul_eq_mul, abs_mul]
      by_cases he : stapCoeff ℓ e = 0
      · rw [he, abs_zero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (hB e (siteInfDist_dbl_le_of_stapCoeff_ne_zero hNf he)) (abs_nonneg _)
    refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_abs_stapCoeff_row_le ℓ) hB0

end Stapled

/-! ## Section 3. The average of the decimations in the fourth power and in the curls -/

section Decimation

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **THE AVERAGE OF THE DECIMATIONS DOES NOT RAISE THE SUM OF THE FOURTH POWERS**: a coarse link
    reads the sum of two fine links, a fine link is read by two of the sixteen offsets, and there
    are sixteen times as many fine links. -/
theorem sum_avgDecimation_four_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Link4D Nf → ℝ) :
    ∑ ℓ : Link4D Nc, avgDecimation (Nc := Nc) y ℓ ^ 4 ≤ ∑ e, y e ^ 4 := by
  have hc : (Fintype.card (Fin 4 → Bool) : ℝ) = 16 := by
    have h : Fintype.card (Fin 4 → Bool) = 16 := by decide
    exact_mod_cast h
  have h1 : ∀ ℓ : Link4D Nc, avgDecimation (Nc := Nc) y ℓ ^ 2 ≤
      2 * avgDecimation (Nc := Nc) (fun e ↦ y e ^ 2) ℓ := by
    intro ℓ
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
      (f := fun η ↦ shiftedDecimation (Nc := Nc) η y ℓ)
    rw [Finset.card_univ, hc] at h2
    have h3 : ∀ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η y ℓ ^ 2 ≤
        2 * shiftedDecimation (Nc := Nc) η (fun e ↦ y e ^ 2) ℓ := by
      intro η
      change (y (blockSite4D ℓ.1 η, ℓ.2) + y (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)) ^ 2 ≤
        2 * (y (blockSite4D ℓ.1 η, ℓ.2) ^ 2 + y (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) ^ 2)
      linarith [sq_nonneg (y (blockSite4D ℓ.1 η, ℓ.2) -
        y (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))]
    have h4 := Finset.sum_le_sum fun η (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦ h3 η
    rw [← Finset.mul_sum] at h4
    have e1 : avgDecimation (Nc := Nc) y ℓ =
        1 / 16 * ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η y ℓ := rfl
    have e2 : avgDecimation (Nc := Nc) (fun e ↦ y e ^ 2) ℓ =
        1 / 16 * ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η (fun e ↦ y e ^ 2) ℓ := rfl
    rw [e1, e2, mul_pow]
    linarith
  have h5 := sum_avgDecimation_sq_le hNf (fun e ↦ y e ^ 2)
  simp only [Real.norm_eq_abs, sq_abs] at h5
  have h6 : ∀ ℓ : Link4D Nc, avgDecimation (Nc := Nc) y ℓ ^ 4 ≤
      4 * avgDecimation (Nc := Nc) (fun e ↦ y e ^ 2) ℓ ^ 2 := by
    intro ℓ
    calc avgDecimation (Nc := Nc) y ℓ ^ 4 = (avgDecimation (Nc := Nc) y ℓ ^ 2) ^ 2 := by ring
      _ ≤ (2 * avgDecimation (Nc := Nc) (fun e ↦ y e ^ 2) ℓ) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (h1 ℓ) 2
      _ = 4 * avgDecimation (Nc := Nc) (fun e ↦ y e ^ 2) ℓ ^ 2 := by ring
  have h7 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Link4D Nc))) ↦ h6 ℓ
  rw [← Finset.mul_sum] at h7
  have h8 : ∀ e, (y e ^ 2) ^ 2 = y e ^ 4 := fun e ↦ by ring
  simp only [h8] at h5
  linarith

/-- **The average of the decimations does not raise the curl form.** -/
theorem coarseCurlForm_avgDecimation_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (y : Link4D Nf → ℝ) : coarseCurlForm (avgDecimation (Nc := Nc) y) ≤ coarseCurlForm y := by
  have e : avgDecimation (Nc := Nc) y =
      allOffsetsAvg (Nc := Nc) y + latticeGrad4D (avgConnector (Nc := Nc) y) := by
    funext ℓ
    rw [Pi.add_apply, allOffsetsAvg_eq_avgDecimation_sub_grad, sub_add_cancel]
  rw [e, coarseCurlForm_add_latticeGrad]
  exact coarseCurlForm_allOffsetsAvg_le hNf y

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem abs_avgConnector_le {y : Link4D Nf → ℝ} {B : ℝ} (hB : ∀ e, |y e| ≤ B) (x : Site4D Nc) :
    |avgConnector (Nc := Nc) y x| ≤ 4 * B := by
  have e : avgConnector (Nc := Nc) y x =
      1 / 16 * ∑ η : Fin 4 → Bool, linFwdTrans y (dblSite4D x) η 1 := rfl
  have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h : |∑ η : Fin 4 → Bool, linFwdTrans y (dblSite4D (Nf := Nf) x) η 1| ≤
      ∑ _η : Fin 4 → Bool, 4 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      abs_linFwdTrans_le hB _ η 1)
  rw [Finset.sum_const, Finset.card_univ, h16, nsmul_eq_mul] at h
  push_cast at h
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  linarith

/-- The average over the sixteen offsets is the reading at the corner up to the curls. -/
theorem linkNormSq_allOffsetsAvg_sub_corner_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (y : Link4D Nf → ℝ) :
    linkNormSq (allOffsetsAvg (Nc := Nc) y - cornerRead y) ≤ 16 ^ 2 * coarseCurlForm y := by
  have hW : WeightNear (Nc := Nc) (Nf := Nf) (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) 1 := by
    intro x ξ
    have h : (1 : ℝ) ≤ 1 * 1 := by norm_num
    exact ⟨h, fun μ ↦ ⟨h, fun ν ↦ h⟩⟩
  have h := sum_weight_allOffsetsAvg_sub_corner_sq_le hNf (fun _ : Site4D Nc ↦ (1 : ℝ))
    (fun _ : Site4D Nf ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) zero_le_one hW y
  rw [wCurlSq_one] at h
  rw [linkNormSq_eq_weight_one]
  refine h.trans (le_of_eq ?_)
  norm_num

end Decimation

/-! ## Section 4. One block average on a sum of a smooth field, a small field and a gradient -/

section Step

/-- The triangle inequality in the square norm of the real link fields. -/
theorem sqrt_linkNormSq_add_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (X Y : Link4D N → ℝ) :
    √(linkNormSq (X + Y)) ≤ √(linkNormSq X) + √(linkNormSq Y) := by
  have h := powNorm_add_le (p := 2) one_le_two X Y
  rw [powNorm_two, powNorm_two, powNorm_two] at h
  rw [linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq]
  exact h

theorem sqrt_linkNormSq_sub_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (X Y : Link4D N → ℝ) :
    √(linkNormSq (X - Y)) ≤ √(linkNormSq X) + √(linkNormSq Y) := by
  have h := sqrt_linkNormSq_add_le X (-Y)
  have e : linkNormSq (-Y) = linkNormSq Y := by
    rw [linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq]
    exact Finset.sum_congr rfl fun e _ ↦ neg_sq (Y e)
  rwa [← sub_eq_add_neg, e] at h

/-- A value of a real link field against the sum of its fourth powers. -/
theorem abs_le_of_sum_four_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : Link4D N → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hs : ∑ e, s e ^ 4 ≤ a ^ 4) (e : Link4D N) : |s e| ≤ a := by
  by_contra h
  rw [not_le] at h
  have h1 : a ^ 4 < |s e| ^ 4 := pow_lt_pow_left₀ h ha (by norm_num)
  have h2 : |s e| ^ 4 = s e ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have h3 : s e ^ 4 ≤ ∑ e, s e ^ 4 :=
    Finset.single_le_sum (f := fun e ↦ s e ^ 4) (fun _ _ ↦ by positivity) (Finset.mem_univ e)
  linarith

/-- A value of a real link field against its square norm. -/
theorem abs_le_of_linkNormSq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {w : Link4D N → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hw : linkNormSq w ≤ b ^ 2) (e : Link4D N) : |w e| ≤ b := by
  refine abs_le_of_sq_le_sq ?_ hb
  rw [linkNormSq_eq_sum_sq] at hw
  exact (Finset.single_le_sum (f := fun e ↦ w e ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ e)).trans hw

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **ONE BLOCK AVERAGE ON THE SUM OF THREE FIELDS**: a field `s` with the fourth-power norm `a`
    and the curls `Λ`, a field `w` with the square norm `b`, and the gradient of a function of
    size `h`. The average is again such a sum, with the same `a`, `Λ`, `b`, and with `h` raised by
    `4 (a + b)` alone: the first field goes to the average of its decimations, the second one
    takes the curls of the first and is contracted, and the connectors go into the gradient. -/
theorem exists_state_step (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {A : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {c θ : ℝ} (hA : AverageLaw A c θ) (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) {a Λ b h : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b)
    (hclose : (c + 16) * Λ + θ * b ≤ b) {s w : Link4D Nf → ℝ} {χ : Site4D Nf → ℝ}
    (hs : ∑ e, s e ^ 4 ≤ a ^ 4) (hcurl : coarseCurlForm s ≤ Λ ^ 2) (hw : linkNormSq w ≤ b ^ 2)
    (hχ : ∀ x, |χ x| ≤ h) :
    ∃ (s' w' : Link4D Nc → ℝ) (χ' : Site4D Nc → ℝ),
      A (s + w - latticeGrad4D χ) = s' + w' - latticeGrad4D χ' ∧ ∑ e, s' e ^ 4 ≤ a ^ 4 ∧
        coarseCurlForm s' ≤ Λ ^ 2 ∧ linkNormSq w' ≤ b ^ 2 ∧ ∀ x, |χ' x| ≤ h + 4 * (a + b) := by
  obtain ⟨ψ, hψ, hψ2⟩ := hA.contract w
  refine ⟨avgDecimation (Nc := Nc) s,
    (A s - allOffsetsAvg (Nc := Nc) s) + (A w + latticeGrad4D ψ),
    fun x ↦ avgConnector (Nc := Nc) s x + ψ x + χ (dblSite4D x), ?_,
    (sum_avgDecimation_four_le hNf s).trans hs, (coarseCurlForm_avgDecimation_le hNf s).trans hcurl,
    ?_, fun x ↦ ?_⟩
  · rw [map_sub, map_add, hA.grad]
    funext ℓ
    have h1 := allOffsetsAvg_eq_avgDecimation_sub_grad (Nc := Nc) s ℓ
    change allOffsetsAvg (Nc := Nc) s ℓ = avgDecimation (Nc := Nc) s ℓ -
      (avgConnector (Nc := Nc) s (shiftSite4D ℓ.1 ℓ.2) - avgConnector (Nc := Nc) s ℓ.1) at h1
    change A s ℓ + A w ℓ - (χ (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) - χ (dblSite4D ℓ.1)) =
      avgDecimation (Nc := Nc) s ℓ + ((A s ℓ - allOffsetsAvg (Nc := Nc) s ℓ) +
        (A w ℓ + (ψ (shiftSite4D ℓ.1 ℓ.2) - ψ ℓ.1))) -
        ((avgConnector (Nc := Nc) s (shiftSite4D ℓ.1 ℓ.2) + ψ (shiftSite4D ℓ.1 ℓ.2) +
          χ (dblSite4D (shiftSite4D ℓ.1 ℓ.2))) -
          (avgConnector (Nc := Nc) s ℓ.1 + ψ ℓ.1 + χ (dblSite4D ℓ.1)))
    rw [h1]
    ring
  · have r1 : √(linkNormSq (A s - cornerRead s)) ≤ c * Λ := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hc hΛ, (hA.corner s).trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcurl (sq_nonneg c)
    have r2 : √(linkNormSq (allOffsetsAvg (Nc := Nc) s - cornerRead s)) ≤ 16 * Λ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,
        (linkNormSq_allOffsetsAvg_sub_corner_le hNf s).trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcurl (by norm_num)
    have r3 : √(linkNormSq (A w + latticeGrad4D ψ)) ≤ θ * b := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hθ hb, hψ2.trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hw (sq_nonneg θ)
    have e : A s - allOffsetsAvg (Nc := Nc) s =
        (A s - cornerRead s) - (allOffsetsAvg (Nc := Nc) s - cornerRead s) := by abel
    have r4 := sqrt_linkNormSq_add_le (A s - allOffsetsAvg (Nc := Nc) s) (A w + latticeGrad4D ψ)
    have r5 := sqrt_linkNormSq_sub_le (A s - cornerRead s)
      (allOffsetsAvg (Nc := Nc) s - cornerRead s)
    rw [← e] at r5
    have r6 : √(linkNormSq ((A s - allOffsetsAvg (Nc := Nc) s) + (A w + latticeGrad4D ψ))) ≤ b := by
      linarith
    exact (Real.sqrt_le_iff.mp r6).2
  · have b1 := abs_avgConnector_le (Nc := Nc) (abs_le_of_sum_four_le ha hs) x
    have b2 := hψ b (abs_le_of_linkNormSq_le hb hw) x
    have b3 := hχ (dblSite4D x)
    have b4 := abs_add_three (avgConnector (Nc := Nc) s x) (ψ x) (χ (dblSite4D x))
    linarith

end Step

/-! ## Section 5. The chain of the averages of `m` block steps -/

section Chain

/-- **The average of `m` block steps**, from the finest of the boxes above `Nc` down to `Nc`. -/
def chainAvg (Nc : Fin 4 → ℕ) (A : ∀ i : ℕ,
    (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)) :
    ∀ m : ℕ, (Link4D (scaleBox4D m Nc) → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)
  | 0 => LinearMap.id
  | m + 1 => (chainAvg Nc A m).comp (A m)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A : ∀ i : ℕ,
    (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {c θ : ℝ}

omit [∀ μ, NeZero (Nc μ)] in
theorem chainAvg_succ (m : ℕ) (y : Link4D (scaleBox4D (m + 1) Nc) → ℝ) :
    chainAvg Nc A (m + 1) y = chainAvg Nc A m (A m y) := rfl

/-- **THE AVERAGE OF `m` BLOCK STEPS ON THE SUM OF THREE FIELDS**: the loss is linear in `m`. -/
theorem abs_chainAvg_state_le (hA : ∀ i, AverageLaw (A i) c θ) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    {a Λ b : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) (hclose : (c + 16) * Λ + θ * b ≤ b) :
    ∀ (m : ℕ) {h : ℝ} {s w : Link4D (scaleBox4D m Nc) → ℝ} {χ : Site4D (scaleBox4D m Nc) → ℝ},
      ∑ e, s e ^ 4 ≤ a ^ 4 → coarseCurlForm s ≤ Λ ^ 2 → linkNormSq w ≤ b ^ 2 →
        (∀ x, |χ x| ≤ h) → ∀ ℓ, |chainAvg Nc A m (s + w - latticeGrad4D χ) ℓ| ≤
          a + b + 2 * (h + 4 * m * (a + b))
  | 0, h, s, w, χ, hs, _, hw, hχ, ℓ => by
    change |s ℓ + w ℓ - (χ (shiftSite4D ℓ.1 ℓ.2) - χ ℓ.1)| ≤ _
    have h1 := abs_le.mp (abs_le_of_sum_four_le ha hs ℓ)
    have h2 := abs_le.mp (abs_le_of_linkNormSq_le hb hw ℓ)
    have h3 := abs_le.mp (hχ (shiftSite4D ℓ.1 ℓ.2))
    have h4 := abs_le.mp (hχ ℓ.1)
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  | m + 1, h, s, w, χ, hs, hcurl, hw, hχ, ℓ => by
    obtain ⟨s', w', χ', e, hs', hcurl', hw', hχ'⟩ :=
      exists_state_step (fun _ ↦ rfl) (hA m) hc hθ ha hΛ hb hclose hs hcurl hw hχ
    have h1 : chainAvg Nc A (m + 1) (s + w - latticeGrad4D χ) ℓ =
        chainAvg Nc A m (s' + w' - latticeGrad4D χ') ℓ :=
      congrFun (congrArg (chainAvg Nc A m) e) ℓ
    refine (le_of_eq (congrArg abs h1)).trans ?_
    refine (abs_chainAvg_state_le hA hc hθ ha hΛ hb hclose m hs' hcurl' hw' hχ' ℓ).trans
      (le_of_eq ?_)
    push_cast
    ring

/-- **THE AVERAGE OF `m` BLOCK STEPS IN THE SUP NORM FROM THE FOURTH POWERS AND THE CURLS**: the
    loss against the two scale-invariant norms of the fine field is `1 + 8 m`. -/
theorem abs_chainAvg_le (hA : ∀ i, AverageLaw (A i) c θ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    {a Λ : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (m : ℕ) {y : Link4D (scaleBox4D m Nc) → ℝ}
    (h4 : ∑ e, y e ^ 4 ≤ a ^ 4) (hcurl : coarseCurlForm y ≤ Λ ^ 2) (ℓ : Link4D Nc) :
    |chainAvg Nc A m y ℓ| ≤ (1 + 8 * m) * (a + (c + 16) * Λ / (1 - θ)) := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨b, hb⟩ : ∃ b, b = (c + 16) * Λ / (1 - θ) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact div_nonneg (mul_nonneg (by linarith) hΛ) h1.le
  have hbe : b * (1 - θ) = (c + 16) * Λ := by
    rw [hb]
    exact div_mul_cancel₀ _ h1.ne'
  have h2 := abs_chainAvg_state_le hA hc hθ ha hΛ hb0 (by linarith) m (h := 0) (s := y)
    (w := 0) (χ := 0) h4 hcurl (by
      rw [linkNormSq_eq_sum_sq]
      refine (le_of_eq ?_).trans (sq_nonneg b)
      exact Finset.sum_eq_zero fun e _ ↦ by rw [Pi.zero_apply, zero_pow two_ne_zero])
    (fun x ↦ by rw [Pi.zero_apply, abs_zero]) ℓ
  have e : y + 0 - latticeGrad4D (0 : Site4D (scaleBox4D m Nc) → ℝ) = y := by
    funext e
    change y e + 0 - (0 - 0) = y e
    ring
  rw [e] at h2
  rw [← hb]
  refine h2.trans (le_of_eq ?_)
  ring

end Chain

/-! ## Section 6. A kernel that is null on the gradients in its second argument -/

section Slope

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **A KERNEL NULL ON THE GRADIENTS IN ITS SECOND ARGUMENT**, unchanged by the translations of the
    torus, with the weight `(1 + d) ^ (- 20)` of the distance of its two links and the constant `η`.
    No symmetry of the two arguments is asked: the first link is the place where a field is read,
    the second one the link of its derivative. -/
structure SlopeKer (q : Link4D N → Link4D N → ℝ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  gaugeNull : ∀ (φ : Site4D N → ℝ) (j : Link4D N),
    ∑ e : Link4D N, q j e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0
  translation : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν)
  bound : ∀ j e : Link4D N, |q j e| ≤ η * distPow 20 (e.1 - j.1)

variable {q : Link4D N → Link4D N → ℝ} {η : ℝ}

theorem kerCur_sub (q : Link4D N → Link4D N → ℝ) (X Y : Link4D N → ℝ) :
    kerCur q (X - Y) = kerCur q X - kerCur q Y := by
  funext j
  change ∑ e, q j e * (X e - Y e) = ∑ e, q j e * X e - ∑ e, q j e * Y e
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ mul_sub _ _ _

theorem SlopeKer.kerCur_grad (hq : SlopeKer q η) (φ : Site4D N → ℝ) :
    kerCur q (latticeGrad4D φ) = 0 := funext fun j ↦ hq.gaugeNull φ j

/-- **The current of the kernel at a link through the increments of the field from that link**, and
    the far side of the torus. -/
theorem SlopeKer.abs_kerCur_le (hq : SlopeKer q η) (Z : Link4D N → ℝ) (j : Link4D N) :
    |kerCur q Z j| ≤ η * (incSum (distPow 20) Z j.1 +
      defectSum (distPow 20) (fun _ ↦ 0) j.1 * siteTotal Z j.1) := by
  have h1 := hq.gaugeNull (linGauge j.1 fun μ ↦ Z (j.1, μ)) j
  have h2 : kerCur q Z j =
      ∑ e, q j e * (Z e - (1 + wrapDef ((e.1 - j.1) e.2)) * Z (j.1, e.2)) := by
    have h3 : ∑ e : Link4D N, q j e * ((1 + wrapDef ((e.1 - j.1) e.2)) * Z (j.1, e.2)) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [linGauge_shift_sub, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h3, sub_zero]
    rfl
  rw [h2, ← sum_incSize_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, ← mul_assoc]
  refine mul_le_mul (hq.bound j e) ?_ (abs_nonneg _)
    (mul_nonneg hq.nonneg (distPow_nonneg _ _))
  have h4 : Z e - (1 + wrapDef ((e.1 - j.1) e.2)) * Z (j.1, e.2) =
      (Z e - Z (j.1, e.2)) - wrapDef ((e.1 - j.1) e.2) * Z (j.1, e.2) := by ring
  rw [h4]
  refine (abs_sub _ _).trans ?_
  unfold incSize
  rw [zero_mul, mul_zero, add_zero, abs_mul]
  exact add_le_add (le_of_eq (Real.norm_eq_abs _).symm)
    (mul_le_mul_of_nonneg_left (norm_le_siteTotal Z j.1 e.2) (abs_nonneg _))

/-- **The current in the norm of every power** from the increments of the field and, over the square
    of the side, its size. -/
theorem SlopeKer.powNorm_kerCur_le (hq : SlopeKer q η) {n : ℝ} (hn : 2 ≤ n) (hN : ∀ μ, n ≤ N μ)
    {p : ℕ} (hp : 1 ≤ p) (Z : Link4D N → ℝ) :
    powNorm p (siteTotal (kerCur q Z)) ≤
      4 * η * (128 * gradPow p Z + 1536 / n ^ 2 * powNorm p (siteTotal Z)) := by
  have hn0 : 0 < n := by linarith
  have h1 : ∀ x, siteTotal (kerCur q Z) x ≤
      4 * η * (incSum (distPow 20) Z x + 1536 / n ^ 2 * siteTotal Z x) := by
    intro x
    unfold siteTotal
    have h2 : ∀ μ : Fin 4, ‖kerCur q Z (x, μ)‖ ≤
        η * (incSum (distPow 20) Z x + 1536 / n ^ 2 * siteTotal Z x) := by
      intro μ
      rw [Real.norm_eq_abs]
      refine (hq.abs_kerCur_le Z (x, μ)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ?_ (siteTotal_nonneg Z x))) hq.nonneg)
      have h3 := defectSum_distPow_le (N := N) (s := 20) (by norm_num) (r := 0) le_rfl hn hN x
      rwa [mul_zero, add_zero] at h3
    refine (Finset.sum_le_sum fun μ _ ↦ h2 μ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    unfold siteTotal
    ring
  refine (powNorm_le_of_le p (siteTotal_nonneg _) h1).trans ?_
  rw [powNorm_const_mul hp (mul_nonneg (by norm_num) hq.nonneg)]
  refine mul_le_mul_of_nonneg_left ((powNorm_add_le hp _ _).trans (add_le_add ?_ ?_))
    (mul_nonneg (by norm_num) hq.nonneg)
  · refine (powNorm_incSum_le hp (distPow_nonneg 20) Z).trans ?_
    exact mul_le_mul_of_nonneg_right (sum_distPow_mul_centredNorm_le (by norm_num))
      (gradPow_nonneg p Z)
  · rw [powNorm_const_mul hp (by positivity)]

/-- The square norm over the links against the size at the sites. -/
theorem linkNormSq_le_powNorm_two (V : Link4D N → ℝ) :
    linkNormSq V ≤ powNorm 2 (siteTotal V) ^ 2 := by
  rw [powNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), linkNormSq_eq_sum_sq,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  unfold siteTotal
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 4)))
    (f := fun μ ↦ ‖V (x, μ)‖) fun μ _ ↦ norm_nonneg _
  refine (le_of_eq ?_).trans h
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The sum of the fourth powers over the links against the size at the sites. -/
theorem sum_four_le_powNorm (V : Link4D N → ℝ) :
    ∑ e, V e ^ 4 ≤ powNorm 4 (siteTotal V) ^ 4 := by
  have h0 : 0 ≤ ∑ x, siteTotal V x ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : powNorm 4 (siteTotal V) ^ 4 = ∑ x, siteTotal V x ^ 4 := by
    rw [powNorm_four]
    calc √√(∑ x, siteTotal V x ^ 4) ^ 4 = (√√(∑ x, siteTotal V x ^ 4) ^ 2) ^ 2 := by ring
      _ = ∑ x, siteTotal V x ^ 4 := by
          rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h2 : ∑ μ : Fin 4, V (x, μ) ^ 2 ≤ siteTotal V x ^ 2 := by
    unfold siteTotal
    refine (le_of_eq ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin 4))) (f := fun μ ↦ ‖V (x, μ)‖) fun μ _ ↦ norm_nonneg _)
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h3 : ∑ μ : Fin 4, (V (x, μ) ^ 2) ^ 2 ≤ (∑ μ : Fin 4, V (x, μ) ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun μ _ ↦ sq_nonneg _
  have h4 := pow_le_pow_left₀ (Finset.sum_nonneg fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦
    sq_nonneg (V (x, μ))) h2 2
  calc ∑ μ : Fin 4, V (x, μ) ^ 4 = ∑ μ : Fin 4, (V (x, μ) ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun μ _ ↦ by ring
    _ ≤ (siteTotal V x ^ 2) ^ 2 := h3.trans h4
    _ = siteTotal V x ^ 4 := by ring

/-- The first differences pass through a kernel that is unchanged by the translations. -/
theorem SlopeKer.diffField_kerCur (hq : SlopeKer q η) (k : Fin 4) (X : Link4D N → ℝ) :
    diffField k (kerCur q X) = kerCur q (diffField k X) := by
  funext j
  have h1 : kerCur q X (j.1 + unitSite k, j.2) =
      ∑ e : Link4D N, q j e * X (e.1 + unitSite k, e.2) := by
    unfold kerCur
    rw [← Equiv.sum_comp ((Equiv.addRight (unitSite k : Site4D N)).prodCongr
      (Equiv.refl (Fin 4))) fun e : Link4D N ↦ q (j.1 + unitSite k, j.2) e * X e]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change q (j.1 + unitSite k, j.2) (e.1 + unitSite k, e.2) * X (e.1 + unitSite k, e.2) = _
    rw [hq.translation]
  change kerCur q X (j.1 + unitSite k, j.2) - kerCur q X j =
    ∑ e, q j e * (X (e.1 + unitSite k, e.2) - X e)
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rfl

/-- **The square norm of the current** through the curls of a field in the Landau gauge and, over
    the square of the side, its size. -/
theorem SlopeKer.linkNormSq_kerCur_le (hq : SlopeKer q η) {n : ℝ} (hn : 2 ≤ n)
    (hN : ∀ μ, n ≤ N μ) {Z : Link4D N → ℝ} (hZ : IsLandau Z) :
    linkNormSq (kerCur q Z) ≤ 32 * η ^ 2 *
      (512 ^ 2 * coarseCurlForm Z + (3072 / n ^ 2) ^ 2 * linkNormSq Z) := by
  have hn0 : 0 < n := by linarith
  have hη := hq.nonneg
  have h1 := hq.powNorm_kerCur_le hn hN (p := 2) one_le_two Z
  have h2 := gradPow_two_le_sqrt Z
  rw [linkGradSq_of_isLandau hZ] at h2
  have h3 := powNorm_two_siteTotal_le Z
  have h4 : powNorm 2 (siteTotal (kerCur q Z)) ≤
      4 * η * (512 * √(coarseCurlForm Z) + 3072 / n ^ 2 * √(linkNormSq Z)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) (by positivity))
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1536 / n ^ 2)
    refine h5.trans (le_of_eq ?_)
    ring
  have hF0 : 0 ≤ coarseCurlForm Z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZ0 : 0 ≤ linkNormSq Z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (linkNormSq_le_powNorm_two _).trans ((pow_le_pow_left₀ (powNorm_nonneg 2 _) h4 2).trans ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = 512 * √(coarseCurlForm Z) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 3072 / n ^ 2 * √(linkNormSq Z) := ⟨_, rfl⟩
  have hu2 : u ^ 2 = 512 ^ 2 * coarseCurlForm Z := by rw [hu, mul_pow, Real.sq_sqrt hF0]
  have hv2 : v ^ 2 = (3072 / n ^ 2) ^ 2 * linkNormSq Z := by rw [hv, mul_pow, Real.sq_sqrt hZ0]
  rw [← hu, ← hv, ← hu2, ← hv2]
  have h6 := mul_nonneg (sq_nonneg η) (sq_nonneg (u - v))
  linarith [h6]

/-- The curl form is at most the sum of the squared first differences. -/
theorem coarseCurlForm_le_sum_diffField (V : Link4D N → ℝ) :
    coarseCurlForm V ≤ ∑ k : Fin 4, linkNormSq (diffField k V) := by
  have h := linkGradSq_eq V
  unfold linkGradSq at h
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **THE CURLS OF THE CURRENT** through the Maxwell current of the field and, over the square of
    the side, its curls. -/
theorem SlopeKer.coarseCurlForm_kerCur_le (hq : SlopeKer q η) {n : ℝ} (hn : 2 ≤ n)
    (hN : ∀ μ, n ≤ N μ) (X : Link4D N → ℝ) :
    coarseCurlForm (kerCur q X) ≤ 32 * η ^ 2 *
      (512 ^ 2 * linkNormSq (maxwellCur X) + (3072 / n ^ 2) ^ 2 * coarseCurlForm X) := by
  obtain ⟨φ, hφ, hφ1, -, -⟩ := exists_landau_gauge X
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X - latticeGrad4D φ := ⟨_, rfl⟩
  have e1 : kerCur q X = kerCur q Z := by
    rw [hZ, kerCur_sub, hq.kerCur_grad, sub_zero]
  have e2 : maxwellCur X = maxwellCur Z := by rw [hZ, maxwellCur_sub_latticeGrad]
  rw [← hZ] at hφ hφ1
  rw [e1, e2, ← sum_coarseCurlForm_diffField, ← hφ1]
  refine (coarseCurlForm_le_sum_diffField _).trans ?_
  unfold linkGradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hq.diffField_kerCur]
  exact hq.linkNormSq_kerCur_le hn hN (isLandau_diffField hφ k)

/-- **THE CURRENT IN THE FOURTH POWER** through the three sizes of the field. -/
theorem SlopeKer.powNorm_four_kerCur_le (hq : SlopeKer q η) {n : ℝ} (hn : 2 ≤ n)
    (hN : ∀ μ, n ≤ N μ) {X : Link4D N → ℝ} {a b s : ℝ} (hX : FieldSizes X a b s) :
    powNorm 4 (siteTotal (kerCur q X)) ≤ 4 * η * (128 * (4 * a / n + 24 * b) +
      1536 / n ^ 2 * (8 * s / n + 12 * a)) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨φ, hφ, -, -, -⟩ := exists_landau_gauge X
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X - latticeGrad4D φ := ⟨_, rfl⟩
  have e1 : kerCur q X = kerCur q Z := by
    rw [hZ, kerCur_sub, hq.kerCur_grad, sub_zero]
  have e2 : maxwellCur Z = maxwellCur X := by rw [hZ, maxwellCur_sub_latticeGrad]
  have e3 : coarseCurlForm Z = coarseCurlForm X := by rw [hZ, coarseCurlForm_sub_latticeGrad]
  rw [← hZ] at hφ
  have e4 : linkNormSq Z ≤ linkNormSq X := by
    have h := linkNormSq_le_of_isLandau hφ φ
    have e : Z + latticeGrad4D φ = X := by rw [hZ, sub_add_cancel]
    rwa [e] at h
  obtain ⟨-, h2, h3⟩ := norms_of_isLandau hn0 hN hφ
  have r1 : √(coarseCurlForm Z) ≤ a := by
    rw [e3]
    exact Real.sqrt_le_iff.mpr ⟨hX.curl_nonneg, hX.curl⟩
  have r2 : √(linkNormSq (maxwellCur Z)) ≤ b := by
    rw [e2]
    exact Real.sqrt_le_iff.mpr ⟨hX.cur_nonneg, hX.cur⟩
  have r3 : √(linkNormSq Z) ≤ s := Real.sqrt_le_iff.mpr ⟨hX.size_nonneg, e4.trans hX.size⟩
  rw [e1]
  refine (hq.powNorm_kerCur_le hn hN (p := 4) (by norm_num) Z).trans ?_
  have hη := hq.nonneg
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (h3.trans ?_)
    (by norm_num)) (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))) (by positivity)
  · exact add_le_add (div_le_div_of_nonneg_right (by linarith) hn0.le) (by linarith)
  · exact add_le_add (div_le_div_of_nonneg_right (by linarith) hn0.le) (by linarith)

end Slope

/-! ## Section 7. The chain of averages on the current along a lift, with no weight -/

section Along

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {m : ℕ} {A S γ : ℝ} {e₀ : Link4D Nc}
  {y : Link4D (scaleBox4D m Nc) → ℝ}
  {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ}

/-- The sides of the box `m` steps above a box. -/
theorem pow_le_side (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ) (μ : Fin 4) :
    (2 : ℝ) ^ m ≤ (scaleBox4D m Nc μ : ℝ) := by
  rw [scaleBox4D_apply]
  push_cast
  have h : (1 : ℝ) ≤ Nc μ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Nc μ))
  exact le_mul_of_one_le_right (by positivity) h

/-- **THE TWO NORMS OF THE CURRENT ALONG A LIFT OF `m` STEPS**: the fourth-power norm and the root
    of the curl form are both of the order `2 ^ (- m)`. -/
theorem SlopeKer.kerCur_lift_sizes (hq : SlopeKer q η) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (hy : TailedLift Nc m A S γ e₀ y) :
    ∑ e, kerCur q y e ^ 4 ≤ (75776 * (η * A * (1 / 2) ^ m)) ^ 4 ∧
      coarseCurlForm (kerCur q y) ≤ (9159 * (η * A * (1 / 2) ^ m)) ^ 2 := by
  have hη := hq.nonneg
  have hsize := hy.size
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2) ^ m := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (le_of_eq (pow_one _))
  have hn : (2 : ℝ) ^ m = 1 / r := by rw [hr, one_div_pow, one_div_one_div]
  have hn2 : (2 : ℝ) ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    linarith
  have hN : ∀ μ, 1 / r ≤ (scaleBox4D m Nc μ : ℝ) := fun μ ↦ by
    rw [← hn]
    exact pow_le_side Nc m μ
  rw [← hr] at hsize ⊢
  have d : ∀ x u : ℝ, x / (1 / u) = x * u := fun x u ↦ by rw [div_div_eq_mul_div, div_one]
  constructor
  · have h := hq.powNorm_four_kerCur_le hn2 hN hsize
    have e8 : 8 * (A / r) * r = 8 * A := by rw [mul_assoc, div_mul_cancel₀ _ hr0.ne']
    rw [d, one_div_pow, d, d, e8] at h
    have h3 : 0 ≤ η * A * r := by positivity
    have h4 := mul_le_mul_of_nonneg_left hr1 h3
    have h5 : 4 * η * (128 * (4 * A * r + 24 * (A * r)) + 1536 * r ^ 2 * (8 * A + 12 * A)) ≤
        75776 * (η * A * r) := by
      have e : 4 * η * (128 * (4 * A * r + 24 * (A * r)) + 1536 * r ^ 2 * (8 * A + 12 * A)) =
          14336 * (η * A * r) + 122880 * (η * A * r * r) := by ring
      rw [e]
      linarith
    exact (sum_four_le_powNorm _).trans (pow_le_pow_left₀ (powNorm_nonneg 4 _) (h.trans h5) 4)
  · have h := hq.coarseCurlForm_kerCur_le hn2 hN y
    rw [one_div_pow, d] at h
    refine h.trans ?_
    have k1 := mul_le_mul_of_nonneg_left hsize.cur (sq_nonneg η)
    have k2 := mul_le_mul_of_nonneg_left hsize.curl (by positivity : 0 ≤ η ^ 2 * r ^ 4)
    have h3 : 0 ≤ η ^ 2 * A ^ 2 * r ^ 2 := by positivity
    have h6 : r ^ 2 ≤ 1 / 4 := by
      calc r ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hr0.le hr1 2
        _ = 1 / 4 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left h6 h3
    have e1 : 32 * η ^ 2 * (512 ^ 2 * linkNormSq (maxwellCur y) +
        (3072 * r ^ 2) ^ 2 * coarseCurlForm y) =
        8388608 * (η ^ 2 * linkNormSq (maxwellCur y)) +
          301989888 * (η ^ 2 * r ^ 4 * coarseCurlForm y) := by ring
    have e2 : η ^ 2 * (A * r) ^ 2 = η ^ 2 * A ^ 2 * r ^ 2 := by ring
    have e3 : η ^ 2 * r ^ 4 * A ^ 2 = η ^ 2 * A ^ 2 * r ^ 2 * r ^ 2 := by ring
    have e4 : (9159 * (η * A * r)) ^ 2 = 83887281 * (η ^ 2 * A ^ 2 * r ^ 2) := by ring
    rw [e1, e4]
    rw [e2] at k1
    rw [e3] at k2
    linarith

variable {Av : ∀ i : ℕ,
    (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {c θ : ℝ}

/-- The number of the bound with no weight. -/
def nearNumber (c θ : ℝ) : ℝ := 75776 + 9159 * (c + 16) / (1 - θ)

theorem nearNumber_nonneg (hc : 0 ≤ c) (hθ1 : θ < 1) : 0 ≤ nearNumber c θ := by
  unfold nearNumber
  have h := div_nonneg (by linarith : 0 ≤ 9159 * (c + 16)) (sub_nonneg.mpr hθ1.le)
  linarith

/-- **THE AVERAGE OF `m` BLOCK STEPS ON THE CURRENT ALONG A LIFT OF `m` STEPS**, at every coarse
    link: at most `(1 + 8 m) 2 ^ (- m)` times a number of the averages, times the constant of the
    kernel and the size of the lift. -/
theorem abs_chainAvg_kerCur_lift_le_near (hAv : ∀ i, AverageLaw (Av i) c θ) (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hq : SlopeKer q η) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (hy : TailedLift Nc m A S γ e₀ y) (ℓ : Link4D Nc) :
    |chainAvg Nc Av m (kerCur q y) ℓ| ≤
      (1 + 8 * m) * nearNumber c θ * (η * A * (1 / 2) ^ m) := by
  obtain ⟨h1, h2⟩ := hq.kerCur_lift_sizes hA hm hy
  have hz : 0 ≤ η * A * (1 / 2) ^ m := mul_nonneg (mul_nonneg hq.nonneg hA) (by positivity)
  refine (abs_chainAvg_le hAv hc hθ hθ1 (by positivity) (by positivity) m h1 h2 ℓ).trans
    (le_of_eq ?_)
  unfold nearNumber
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end Along

/-! ## Section 8. The chain of averages far from the lift -/

section Far

/-- A fine link that a coarse link reads is, from the corner above a coarse site, at least twice as
    far as the coarse link from that site, up to four steps. -/
theorem two_mul_siteInfDist_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x p : Site4D Nc) {j : Site4D Nf}
    (hj : siteInfDist j (dblSite4D (Nf := Nf) x) ≤ 3) :
    2 * (siteInfDist x p : ℝ) - 4 ≤ (siteInfDist j (dblSite4D (Nf := Nf) p) : ℝ) := by
  have h1 := siteInfDist_fineBlock4D_le_half_add_one hNf (dblSite4D (Nf := Nf) x)
    (dblSite4D (Nf := Nf) p)
  rw [fineBlock4D_dblSite4D hNf, fineBlock4D_dblSite4D hNf] at h1
  have h2 := siteInfDist_triangle (dblSite4D (Nf := Nf) x) j (dblSite4D (Nf := Nf) p)
  rw [siteInfDist_symm] at hj
  have h3 : 2 * siteInfDist x p ≤ siteInfDist j (dblSite4D (Nf := Nf) p) + 4 := by omega
  have h4 : 2 * (siteInfDist x p : ℝ) ≤ siteInfDist j (dblSite4D (Nf := Nf) p) + 4 := by
    exact_mod_cast h3
  linarith

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Av : ∀ i : ℕ,
    (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {c θ : ℝ}

/-- **A PROFILE OF THE DISTANCE GOES THROUGH THE CHAIN.** A fine field at most a decreasing profile
    of the distance to the corner above a coarse site: its average over `m` steps is at most
    `10 ^ m` times the profile at `2 ^ m` times the coarse distance, up to `4 (2 ^ m - 1)`. -/
theorem abs_chainAvg_le_of_antitone (hAv : ∀ i, AverageLaw (Av i) c θ) (p : Site4D Nc) :
    ∀ (m : ℕ) {G : ℝ → ℝ}, Antitone G → ∀ {y : Link4D (scaleBox4D m Nc) → ℝ},
      (∀ j, |y j| ≤ G (siteInfDist j.1 (cornerSeq Nc p m))) → ∀ ℓ : Link4D Nc,
        |chainAvg Nc Av m y ℓ| ≤ 10 ^ m * G (2 ^ m * siteInfDist ℓ.1 p - 4 * (2 ^ m - 1))
  | 0, G, _, y, hy, ℓ => by
    rw [pow_zero, pow_zero, one_mul, one_mul, sub_self, mul_zero, sub_zero]
    exact hy ℓ
  | m + 1, G, hG, y, hy, ℓ => by
    rw [chainAvg_succ]
    have h1 : ∀ ℓ' : Link4D (scaleBox4D m Nc), |Av m y ℓ'| ≤
        10 * G (2 * siteInfDist ℓ'.1 (cornerSeq Nc p m) - 4) := by
      intro ℓ'
      refine (hAv m).range y ℓ' _ fun j hj ↦ (hy j).trans (hG ?_)
      exact two_mul_siteInfDist_le (fun _ ↦ rfl) ℓ'.1 (cornerSeq Nc p m) hj
    have h2 := abs_chainAvg_le_of_antitone hAv p m (G := fun t ↦ 10 * G (2 * t - 4))
      (fun s t hst ↦ mul_le_mul_of_nonneg_left (hG (by linarith)) (by norm_num)) h1 ℓ
    refine h2.trans (le_of_eq ?_)
    have e : 2 * (2 ^ m * (siteInfDist ℓ.1 p : ℝ) - 4 * (2 ^ m - 1)) - 4 =
        2 ^ (m + 1) * siteInfDist ℓ.1 p - 4 * (2 ^ (m + 1) - 1) := by
      rw [pow_succ]
      ring
    change 10 ^ m * (10 * G (2 * (2 ^ m * (siteInfDist ℓ.1 p : ℝ) - 4 * (2 ^ m - 1)) - 4)) = _
    rw [e, pow_succ (10 : ℝ)]
    ring

variable {m : ℕ} {A S γ : ℝ} {e₀ : Link4D Nc} {y : Link4D (scaleBox4D m Nc) → ℝ}
  {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ}

/-- **The current along a lift with a weight at the fine link**: from a bound of the weight against
    the tail of the lift and the weight of the kernel. -/
theorem SlopeKer.weight_mul_abs_kerCur_le (hq : SlopeKer q η) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) (hy : TailedLift Nc m A S γ e₀ y) (j : Link4D (scaleBox4D m Nc))
    {W Q : ℝ} (hW : 0 ≤ W) (hQ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m ≤ a + b →
        W * (Real.exp (-(γ * a)) * ((1 + 2 ^ m * b) ^ 20)⁻¹) ≤ Q) :
    W * |kerCur q y j| ≤ η * (2 ^ m * S) * Q * (4 * (16 * 2 ^ m / γ) ^ 4) := by
  have hη := hq.nonneg
  have hL : (0 : ℝ) < 2 ^ m := by positivity
  have hQ0 : 0 ≤ Q := by
    refine le_trans ?_ (hQ ((siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) 0 (by positivity)
      le_rfl (by rw [add_zero]))
    positivity
  have h1 : ∀ e : Link4D (scaleBox4D m Nc), W * |q j e * y e| ≤ η * (2 ^ m * S) * Q *
      Real.exp (-(γ * ((siteInfDist e.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m))) := by
    intro e
    have h4 := hy.tail e
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (siteInfDist e.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (siteInfDist j.1 e.1 : ℝ) / 2 ^ m := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by
      rw [ha]
      positivity
    have hb0 : 0 ≤ b := by
      rw [hb]
      positivity
    have htri : (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m ≤ a + b := by
      rw [ha, hb, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hL.le
      have h : (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) ≤
          siteInfDist j.1 e.1 + siteInfDist e.1 (cornerSeq Nc e₀.1 m) := by
        exact_mod_cast siteInfDist_triangle j.1 e.1 (cornerSeq Nc e₀.1 m)
      linarith
    have hw : distPow 20 (e.1 - j.1) = ((1 + 2 ^ m * b) ^ 20)⁻¹ := by
      unfold distPow
      rw [hb, mul_div_cancel₀ _ hL.ne', siteInfDist_eq_zero_sub j.1 e.1]
    have h2 := hQ a b ha0 hb0 htri
    have h3 := hq.bound j e
    rw [← ha] at h4 ⊢
    rw [hw] at h3
    have h5 : Real.exp (-(4 * γ * a)) ≤ Real.exp (-(γ * a)) * Real.exp (-(γ * a)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_nonneg hγ.le ha0]
    rw [abs_mul]
    have h6 : |q j e| * |y e| ≤ η * ((1 + 2 ^ m * b) ^ 20)⁻¹ *
        (2 ^ m * S * (Real.exp (-(γ * a)) * Real.exp (-(γ * a)))) :=
      mul_le_mul h3 (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) (abs_nonneg _)
        (by positivity)
    calc W * (|q j e| * |y e|) ≤ W * (η * ((1 + 2 ^ m * b) ^ 20)⁻¹ *
          (2 ^ m * S * (Real.exp (-(γ * a)) * Real.exp (-(γ * a))))) :=
          mul_le_mul_of_nonneg_left h6 hW
      _ = η * (2 ^ m * S) * (W * (Real.exp (-(γ * a)) * ((1 + 2 ^ m * b) ^ 20)⁻¹)) *
          Real.exp (-(γ * a)) := by ring
      _ ≤ η * (2 ^ m * S) * Q * Real.exp (-(γ * a)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
            (Real.exp_pos _).le
  have h7 := sum_links_exp_le hγ (by linarith : γ ≤ 1) (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ m)
    (cornerSeq Nc e₀.1 m)
  calc W * |kerCur q y j| ≤ W * ∑ e, |q j e * y e| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hW
    _ = ∑ e, W * |q j e * y e| := Finset.mul_sum _ _ _
    _ ≤ ∑ e : Link4D (scaleBox4D m Nc), η * (2 ^ m * S) * Q *
          Real.exp (-(γ * ((siteInfDist e.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m))) :=
        Finset.sum_le_sum fun e _ ↦ h1 e
    _ = η * (2 ^ m * S) * Q * ∑ e : Link4D (scaleBox4D m Nc),
          Real.exp (-(γ * ((siteInfDist e.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ η * (2 ^ m * S) * Q * (4 * (16 * 2 ^ m / γ) ^ 4) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)

/-- The current along a lift at every fine link. -/
theorem SlopeKer.abs_kerCur_lift_le (hq : SlopeKer q η) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) (hy : TailedLift Nc m A S γ e₀ y) (j : Link4D (scaleBox4D m Nc)) :
    |kerCur q y j| ≤ η * (2 ^ m * S) * 1 * (4 * (16 * 2 ^ m / γ) ^ 4) := by
  have h := hq.weight_mul_abs_kerCur_le hS hγ hγ1 hy j (W := 1) (Q := 1) zero_le_one
    fun a b ha hb _ ↦ by
      rw [one_mul]
      refine (mul_le_mul (Real.exp_le_one_iff.mpr ?_) (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
        (by positivity) zero_le_one).trans_eq (one_mul 1)
      · linarith [mul_nonneg hγ.le ha]
      · have h : 0 ≤ (2 : ℝ) ^ m * b := by positivity
        linarith
  rwa [one_mul] at h

/-- The current along a lift at a fine link far from the corner above the coarse link. -/
theorem SlopeKer.abs_kerCur_lift_le_far (hq : SlopeKer q η) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) (hy : TailedLift Nc m A S γ e₀ y) {D₀ : ℝ} (hD₀ : 4 ≤ D₀)
    (j : Link4D (scaleBox4D m Nc))
    (hj : D₀ ≤ (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) :
    |kerCur q y j| ≤ η * (2 ^ m * S) *
      ((3 / 2 ^ m) ^ 20 + powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * D₀))) *
        (4 * (16 * 2 ^ m / γ) ^ 4) *
          ((1 + (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) ^ 20)⁻¹ := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by linarith
  have h := hq.weight_mul_abs_kerCur_le hS hγ hγ1 hy j (W := (1 + D) ^ 20)
    (Q := (3 / 2 ^ m) ^ 20 + powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * D₀))) (by positivity)
    fun a b ha hb hab ↦ by
      rw [← hD] at hab
      have h1 := tailPair_le_far (s := 20) hγ (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ m) ha
        (le_refl (0 : ℝ)) hb hD₀ (by rwa [hD]) (by linarith : D ≤ a + 0 + b + 1)
      rwa [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  rw [← hD, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- A decreasing profile: a power of the distance beyond `D₀`, a number below. -/
def farProfile (R M D₀ L t : ℝ) : ℝ :=
  if D₀ ≤ t / L then R * ((1 + t / L) ^ 20)⁻¹ else max M R

theorem farProfile_antitone {R M D₀ L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hD₀ : 0 ≤ D₀) :
    Antitone (farProfile R M D₀ L) := by
  intro s t hst
  have h1 : s / L ≤ t / L := div_le_div_of_nonneg_right hst hL.le
  unfold farProfile
  by_cases hs : D₀ ≤ s / L
  · have ht : D₀ ≤ t / L := hs.trans h1
    simp only [hs, ht, ↓reduceIte]
    have h2 : 0 < 1 + s / L := by linarith
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h2 20)
      (pow_le_pow_left₀ h2.le (by linarith) 20)) hR
  · by_cases ht : D₀ ≤ t / L
    · simp only [hs, ht, ↓reduceIte]
      have h2 : ((1 + t / L) ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      exact (mul_le_of_le_one_right hR h2).trans (le_max_right _ _)
    · simp only [hs, ht, ↓reduceIte, le_refl]

/-- The number of the bound far from the lift. -/
def farNumber (S γ : ℝ) : ℝ :=
  2 ^ 20 * (3 ^ 20 + powExpConst 20 (γ / 8)) * S * (4 * (16 / γ) ^ 4)

theorem farNumber_nonneg (hS : 0 ≤ S) (hγ : 0 < γ) : 0 ≤ farNumber S γ := by
  have h := powExpConst_pos 20 (by linarith : 0 < γ / 8)
  unfold farNumber
  positivity

/-- The powers of two of the far part: ten to the `m`, the fifth power of the scale, and what the
    weight and the tail pay. -/
theorem far_powers_le {P : ℝ} (hP : 0 ≤ P) (m : ℕ) :
    10 ^ m * (2 ^ m) ^ 5 * ((3 / 2 ^ m) ^ 20 + P * Real.exp (-(16 * (m : ℝ)))) ≤
      (3 ^ 20 + P) * (1 / 2) ^ m := by
  have h1 := exp_neg_sixteen_mul_le m
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2) ^ m := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hu : (2 : ℝ) ^ m * r = 1 := by
    rw [hr, ← mul_pow]
    norm_num
  have h10 : (10 : ℝ) ^ m ≤ (2 ^ m) ^ 4 := by
    rw [← pow_mul, mul_comm m 4, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h3 : (3 / 2 ^ m : ℝ) = 3 * r := by
    rw [div_eq_iff (by positivity)]
    linarith
  rw [← hr] at h1 ⊢
  rw [h3]
  have h4 : (3 * r) ^ 20 + P * Real.exp (-(16 * (m : ℝ))) ≤ (3 ^ 20 + P) * r ^ 16 := by
    have h5 : r ^ 20 ≤ r ^ 16 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
    have h6 := mul_le_mul_of_nonneg_left h1 hP
    rw [mul_pow, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity)) h6
  have h7 : 10 ^ m * (2 ^ m) ^ 5 ≤ ((2 : ℝ) ^ m) ^ 9 := by
    calc 10 ^ m * (2 ^ m) ^ 5 ≤ ((2 : ℝ) ^ m) ^ 4 * (2 ^ m) ^ 5 :=
          mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = ((2 : ℝ) ^ m) ^ 9 := by ring
  have h8 : r ^ 7 ≤ r := (pow_le_pow_of_le_one hr0.le hr1 (by norm_num : 1 ≤ 7)).trans
    (le_of_eq (pow_one r))
  calc 10 ^ m * (2 ^ m) ^ 5 * ((3 * r) ^ 20 + P * Real.exp (-(16 * (m : ℝ))))
      ≤ ((2 : ℝ) ^ m) ^ 9 * ((3 ^ 20 + P) * r ^ 16) :=
        mul_le_mul h7 h4 (by positivity) (by positivity)
    _ = (3 ^ 20 + P) * ((2 ^ m * r) ^ 9 * r ^ 7) := by ring
    _ = (3 ^ 20 + P) * r ^ 7 := by rw [hu, one_pow, one_mul]
    _ ≤ (3 ^ 20 + P) * r := mul_le_mul_of_nonneg_left h8 (by positivity)

/-- **THE CHAIN OF AVERAGES ON THE CURRENT ALONG A LIFT, FAR FROM THE COARSE LINK OF THE LIFT**: the
    power weight of the coarse distance, with a number of the tail times `2 ^ (- m)`. -/
theorem abs_chainAvg_kerCur_lift_le_far (hAv : ∀ i, AverageLaw (Av i) c θ) (hq : SlopeKer q η)
    (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm : 1 ≤ m)
    (hy : TailedLift Nc m A S γ e₀ y) (ℓ : Link4D Nc)
    (hℓ : 128 / γ * m + 4 ≤ siteInfDist ℓ.1 e₀.1) :
    |chainAvg Nc Av m (kerCur q y) ℓ| ≤
      farNumber S γ * (1 / 2) ^ m * η * distPow 20 (e₀.1 - ℓ.1) := by
  have hη := hq.nonneg
  have hP := (powExpConst_pos 20 (by linarith : 0 < γ / 8)).le
  have hL : (0 : ℝ) < 2 ^ m := by positivity
  have hL1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  obtain ⟨D₀, hD⟩ : ∃ D₀ : ℝ, D₀ = 128 / γ * m := ⟨_, rfl⟩
  have hD₀ : 4 ≤ D₀ := by
    have h1 : (4 : ℝ) ≤ 128 / γ := by
      rw [le_div_iff₀ hγ]
      linarith
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hD]
    calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
      _ ≤ 128 / γ * m := mul_le_mul h1 h2 zero_le_one (by linarith)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = η * (2 ^ m * S) *
      ((3 / 2 ^ m) ^ 20 + powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * D₀))) *
        (4 * (16 * 2 ^ m / γ) ^ 4) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = η * (2 ^ m * S) * 1 * (4 * (16 * 2 ^ m / γ) ^ 4) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    positivity
  have h1 : ∀ j, |kerCur q y j| ≤
      farProfile R M D₀ (2 ^ m) (siteInfDist j.1 (cornerSeq Nc e₀.1 m)) := by
    intro j
    unfold farProfile
    by_cases hj : D₀ ≤ (siteInfDist j.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m
    · simp only [hj, ↓reduceIte]
      rw [hR]
      exact hq.abs_kerCur_lift_le_far hS hγ hγ1 hy hD₀ j hj
    · simp only [hj, ↓reduceIte]
      refine le_trans ?_ (le_max_left _ _)
      rw [hM]
      exact hq.abs_kerCur_lift_le hS hγ hγ1 hy j
  have h2 := abs_chainAvg_le_of_antitone hAv e₀.1 m
    (farProfile_antitone (M := M) hR0 hL (by linarith : 0 ≤ D₀)) h1 ℓ
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = siteInfDist ℓ.1 e₀.1 := ⟨_, rfl⟩
  rw [← hd, ← hD] at hℓ
  rw [← hd] at h2
  have h3 : d - 4 ≤ (2 ^ m * d - 4 * (2 ^ m - 1)) / 2 ^ m := by
    rw [le_div_iff₀ hL]
    linarith
  have h4 : D₀ ≤ (2 ^ m * d - 4 * (2 ^ m - 1)) / 2 ^ m := by linarith
  have h5 : farProfile R M D₀ (2 ^ m) (2 ^ m * d - 4 * (2 ^ m - 1)) ≤
      R * (2 ^ 20 * ((1 + d) ^ 20)⁻¹) := by
    unfold farProfile
    simp only [h4, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ hR0
    have h6 : (1 + d) / 2 ≤ 1 + (2 ^ m * d - 4 * (2 ^ m - 1)) / 2 ^ m := by linarith
    have h7 : 0 < (1 + d) / 2 := by linarith
    refine (inv_anti₀ (pow_pos h7 20) (pow_le_pow_left₀ h7.le h6 20)).trans (le_of_eq ?_)
    rw [div_pow, inv_div, div_eq_mul_inv]
  have hw : distPow 20 (e₀.1 - ℓ.1) = ((1 + d) ^ 20)⁻¹ := by
    unfold distPow
    rw [hd, siteInfDist_eq_zero_sub ℓ.1 e₀.1]
  have hw0 : 0 ≤ ((1 + d) ^ 20)⁻¹ := by
    rw [← hw]
    exact distPow_nonneg _ _
  have h8 : 10 ^ m * R ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * S * (4 * (16 / γ) ^ 4) *
      (1 / 2) ^ m * η := by
    have e1 : γ / 8 * D₀ = 16 * (m : ℝ) := by
      rw [hD]
      field_simp
      norm_num
    have h9 := far_powers_le hP m
    have h10 := mul_le_mul_of_nonneg_left h9
      (by positivity : 0 ≤ η * S * (4 * (16 / γ) ^ 4))
    rw [hR, e1]
    refine (le_of_eq ?_).trans (h10.trans (le_of_eq ?_))
    · rw [mul_div_right_comm 16 ((2 : ℝ) ^ m) γ]
      ring
    · ring
  rw [hw]
  unfold farNumber
  calc |chainAvg Nc Av m (kerCur q y) ℓ| ≤ 10 ^ m * (R * (2 ^ 20 * ((1 + d) ^ 20)⁻¹)) :=
        h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = 10 ^ m * R * (2 ^ 20 * ((1 + d) ^ 20)⁻¹) := by ring
    _ ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * S * (4 * (16 / γ) ^ 4) * (1 / 2) ^ m * η *
          (2 ^ 20 * ((1 + d) ^ 20)⁻¹) :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 2 ^ 20 * (3 ^ 20 + powExpConst 20 (γ / 8)) * S * (4 * (16 / γ) ^ 4) * (1 / 2) ^ m * η *
          ((1 + d) ^ 20)⁻¹ := by ring

end Far

/-! ## Section 9. The contraction of a kernel null on gradients along the lifts -/

section Main

/-- **THE FACTOR OF A KERNEL NULL ON GRADIENTS AFTER `m` BLOCK STEPS**: a number of the lifts and of
    the averages times `(1 + m) ^ 21 / 2 ^ m`. -/
def slopeFactor (A S γ c θ : ℝ) (m : ℕ) : ℝ :=
  (8 * (5 + 128 / γ) ^ 20 * nearNumber c θ * A + farNumber S γ) * (1 + m) ^ 21 * (1 / 2) ^ m

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Av : ∀ i : ℕ,
    (Link4D (scaleBox4D (i + 1) Nc) → ℝ) →ₗ[ℝ] (Link4D (scaleBox4D i Nc) → ℝ)} {c θ : ℝ}
  {m : ℕ} {A S γ : ℝ} {e₀ : Link4D Nc} {y : Link4D (scaleBox4D m Nc) → ℝ}
  {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ}

/-- **THE CONTRACTION OF A KERNEL NULL ON GRADIENTS THROUGH `m` BLOCK STEPS.** A kernel on the fine
    links that is null on the gradients in its second argument and unchanged by the translations,
    with the weight `(1 + d) ^ (- 20)` and the constant `η`; the lift of a coarse link through `m`
    steps in its second argument, the averages of `m` steps in its first one. The kernel of the
    coarse links that results has the same weight, with the constant `slopeFactor · η`: a number
    of the lifts and of the averages times `(1 + m) ^ 21 / 2 ^ m`. No size of the box enters. -/
theorem abs_chainAvg_kerCur_lift_le (hAv : ∀ i, AverageLaw (Av i) c θ) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hq : SlopeKer q η) (hA : 0 ≤ A) (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (hm : 1 ≤ m) (hy : TailedLift Nc m A S γ e₀ y) (ℓ : Link4D Nc) :
    |chainAvg Nc Av m (kerCur q y) ℓ| ≤
      slopeFactor A S γ c θ m * η * distPow 20 (e₀.1 - ℓ.1) := by
  have hη := hq.nonneg
  have hn := nearNumber_nonneg hc hθ1
  have hf := farNumber_nonneg hS hγ
  have hw0 := distPow_nonneg 20 (e₀.1 - ℓ.1)
  have hr0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : 0 < 128 / γ := by positivity
  by_cases hℓ : 128 / γ * m + 4 ≤ siteInfDist ℓ.1 e₀.1
  · refine (abs_chainAvg_kerCur_lift_le_far hAv hq hS hγ hγ1 hm hy ℓ hℓ).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hη) hw0
    unfold slopeFactor
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    have h1 : (1 : ℝ) ≤ (1 + m) ^ 21 := one_le_pow₀ (by linarith)
    have h2 : farNumber S γ ≤ 8 * (5 + 128 / γ) ^ 20 * nearNumber c θ * A + farNumber S γ :=
      le_add_of_nonneg_left (by positivity)
    exact h2.trans (le_mul_of_one_le_right (hf.trans h2) h1)
  · rw [not_le] at hℓ
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = siteInfDist ℓ.1 e₀.1 := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by
      rw [hd]
      exact Nat.cast_nonneg _
    rw [← hd] at hℓ
    have hw : distPow 20 (e₀.1 - ℓ.1) = ((1 + d) ^ 20)⁻¹ := by
      unfold distPow
      rw [hd, siteInfDist_eq_zero_sub ℓ.1 e₀.1]
    have h1 : 1 + d ≤ (5 + 128 / γ) * (1 + m) := by
      have h : (5 + 128 / γ) * (1 + m) = 5 + 128 / γ + 5 * m + 128 / γ * m := by ring
      rw [h]
      linarith
    have h2 : 1 ≤ (5 + 128 / γ) ^ 20 * (1 + m) ^ 20 * distPow 20 (e₀.1 - ℓ.1) := by
      rw [hw, ← div_eq_mul_inv, one_le_div (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h1 20
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = nearNumber c θ * (η * A * (1 / 2) ^ m) := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by
      rw [hz]
      positivity
    have h3 : |chainAvg Nc Av m (kerCur q y) ℓ| ≤ (1 + 8 * m) * z := by
      refine (abs_chainAvg_kerCur_lift_le_near hAv hc hθ hθ1 hq hA hm hy ℓ).trans (le_of_eq ?_)
      rw [hz]
      ring
    have h4 : (1 + 8 * (m : ℝ)) * z ≤ 8 * (1 + m) * z :=
      mul_le_mul_of_nonneg_right (by linarith) hz0
    have h5 := le_mul_of_one_le_right (by positivity : 0 ≤ 8 * (1 + (m : ℝ)) * z) h2
    have h6 : 0 ≤ farNumber S γ * (1 + m) ^ 21 * (1 / 2) ^ m * η * distPow 20 (e₀.1 - ℓ.1) := by
      positivity
    refine ((h3.trans h4).trans h5).trans ?_
    have e : slopeFactor A S γ c θ m * η * distPow 20 (e₀.1 - ℓ.1) =
        8 * (1 + m) * z * ((5 + 128 / γ) ^ 20 * (1 + m) ^ 20 * distPow 20 (e₀.1 - ℓ.1)) +
          farNumber S γ * (1 + m) ^ 21 * (1 / 2) ^ m * η * distPow 20 (e₀.1 - ℓ.1) := by
      unfold slopeFactor
      rw [hz]
      ring
    rw [e]
    exact le_add_of_nonneg_right h6

/-- The factor goes to zero with the number of the steps. -/
theorem tendsto_slopeFactor (A S γ c θ : ℝ) :
    Tendsto (slopeFactor A S γ c θ) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 21
    (by rw [abs_of_pos] <;> norm_num : |(1 / 2 : ℝ)| < 1)).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.const_mul
    ((8 * (5 + 128 / γ) ^ 20 * nearNumber c θ * A + farNumber S γ) * 2)
  rw [mul_zero] at h2
  refine h2.congr fun m ↦ ?_
  change (8 * (5 + 128 / γ) ^ 20 * nearNumber c θ * A + farNumber S γ) * 2 *
    (((m + 1 : ℕ) : ℝ) ^ 21 * (1 / 2) ^ (m + 1)) = slopeFactor A S γ c θ m
  unfold slopeFactor
  push_cast
  rw [pow_succ (1 / 2 : ℝ) m, add_comm (m : ℝ) 1]
  ring

/-- **AFTER ENOUGH STEPS THE FACTOR IS AS SMALL AS ONE ASKS**, with a number of steps that reads the
    numbers of the lifts and of the averages alone. -/
theorem exists_slopeFactor_le (A S γ c θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → slopeFactor A S γ c θ m ≤ ε := by
  obtain ⟨m₀, h⟩ := eventually_atTop.mp ((tendsto_slopeFactor A S γ c θ).eventually_le_const hε)
  exact ⟨max m₀ 1, le_max_right _ _, fun m hm ↦ h m ((le_max_left _ _).trans hm)⟩

/-- **THE CHAIN OF THE STAPLED AVERAGES ALONG THE EXACT LIFTS OF A COARSE LINK.** With the
    sharpnesses in `[amin, amax]`, the lift of a coarse link through `m` steps in the gauge of the
    lifts: the kernel of the coarse links that a kernel null on gradients leaves has the same
    weight, with a constant smaller by `slopeFactor`, whose numbers read `amin`, `amax` alone. -/
theorem abs_stapledChain_kerCur_gaugedPot_le {J : ℕ} (hJ : 1 ≤ J) {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u)
    {amin amax : ℝ} (ha0 : 0 < amin) (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax)
    (hm : 1 ≤ m) (hmJ : m ≤ J) (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) (hq : SlopeKer q η)
    (ℓ : Link4D Nc) :
    |chainAvg Nc (fun i ↦ stapLin (scaleBox4D i Nc) (scaleBox4D (i + 1) Nc)) m
        (kerCur q (gaugedPot Nc u m)) ℓ| ≤
      slopeFactor (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) 16
        √(17 / 36) m * η * distPow 20 (e₀.1 - ℓ.1) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  refine abs_chainAvg_kerCur_lift_le (fun i ↦ averageLaw_stapLin fun _ ↦ rfl) (by norm_num)
    (Real.sqrt_nonneg _) ?_ hq (liftAmp_pos ha0 ha01).le (Real.sqrt_nonneg _)
    (liftRate_pos ha0 ha01) (liftRate_le ha0 ha01) hm
    (tailedLift_gaugedPot Nc hJ hc ha0 ha hmJ hu0) ℓ
  rw [Real.sqrt_lt' zero_lt_one]
  norm_num

end Main

end

end Aperanton.ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D
