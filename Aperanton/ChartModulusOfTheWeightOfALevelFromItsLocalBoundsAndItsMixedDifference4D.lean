/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D
import Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
import Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
/-!
# The chart modulus of the weight of a level from its local bounds and its mixed difference

Namespace `Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`rightDer`, `rightDers`, `brk` (root 2684); `GaugeFun`, `BoundTwo`, `BoundThree`,
`rightDers_expand` (root 2688); `PerfectWith`, `abs_rightDer_atLink_near_unit_le` (root 2712): the
first derivative of a gauge function near the unit; `StepModulusFromDerivatives` (root 2724): the
chart modulus of a step from the first two derivatives of its fine weight; `LinkBounds`,
`nearUnitBounds_regionDirs`, `exists_log_of_near_unit` (the module
`BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D`); `stepChartPot`
(root 2591); `MidConvexOn` (root 868); `RegChartKernelDefect` (root 2402).

## What it proves

1. `abs_deriv_zero_le_of_osc`: a function of the line that changes by at most `A` between the times
   `0` and `t` and has the second derivative at most `B` has at zero a derivative of at most
   `A / t + B t`.
2. `MixedLe F S₀ z R₁ R₂ r δ`: THE MIXED DIFFERENCE ACROSS AN ANNULUS: for four fields that exchange
   their values across the annulus of the radii `R₁`, `R₂` round `z` and are within `r` of the unit
   on it, with ANY values inside and outside, the mixed difference of `F` is at most `δ`.
   `abs_rightDer_sub_le_of_mixed`, `abs_rightDers_two_sub_le_of_mixed`: the first and the second
   derivative at links of the inner ball read the outside through `δ` alone;
   `abs_rightDers_two_far_le`: the second derivative at a link of the inner ball and a link beyond
   the outer radius is small.
3. `LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c`: THE LOCAL BOUNDS OF THE WEIGHT `exp (-F)` OF A
   LEVEL: `F` is smooth and gauge invariant; near the unit its second and third derivatives with one
   direction at a link are bounded with the weights `w`; at every field the derivatives at one link
   are bounded crudely; the mixed difference across every annulus of the width `R` with an inner
   radius at most `R` is at most `δ`; at the unit field the second derivative is at least `c` times
   the curl form. `abs_rightDer_le_of_levelBounds`, `abs_rightDers_two_near_le`: the first two
   derivatives at a field near the unit on a ball, with any values outside;
   `linkBounds_of_levelBounds`: the bounds at the links of a region of any diameter.
4. `ChartModulusOfLevelWeights L`, `chartModulusOfLevelWeights_of_kernelDefect`,
   `su2_chartModulusOfLevelWeights`: THE CHART MODULUS OF THE WEIGHT OF A LEVEL. For numbers
   `α, c, C₂, C₃, m, S, r₀` with `746560 α ≤ c` there are `ε > 0` and `κ₀` such that for every
   `κ ≥ κ₀` and every weight `exp (-F)` with `LevelBounds` in units of `κ` (`b₂ = κ C₂`,
   `b₃ = κ C₃`, `m₂ = m κ²`, `m₃ = m κ³`, `δ = κ^(-28)`, the form `κ c`), every region of at most
   `κ⁴` links, every background within `ε` of the unit at the links within `2 R` of the region and
   on its 2-collar, with any values farther off, and every aligned coarse field: the chart potential
   `stepChartPot` of the step at the kernel sharpness `α κ` is midpoint convex on the box of the
   half side `r`, `2 √m r ≤ ε`, with the modulus `(α / 8704) κ`.

## The row

Root 2645 has the chart modulus of the second step at the whole weight of the first block level,
with a modulus that falls by the factor of the pointwise joint statement at each level. Root 2724
takes three numbers of the first two derivatives of the fine weight on the chart fields. Here the
numbers come from bounds that a weight of a level has in units of its own sharpness `κ`, and the
modulus is a fixed multiple of `κ` with `α`, `ε` and the box free of the level.

## The constants at the values the hypotheses force

`ε ≤ min (10⁻¹⁵, r₀ / 4, α / (69632 (S (2 C₃ S + 17 C₂) + 1)))` and the two radii of the group;
`κ₀ = max (1, 69632 (3 + 7 m) / α)`: numbers of `α, C₂, C₃, m, S, r₀` and the group, free of `κ`, of
the lattice and of the region. AGAINST THE QUANTITY THEY ARE DIVIDED BY: the errors of the first
two derivatives are at most `ε S (2 C₃ S + 17 C₂) κ` plus a number free of `κ`, the modulus is of
the order `κ`; the mixed difference `κ^(-28)` gives, with the crude bounds `m κ²` and `m κ³`, a term
of at most `2 + 6 m` for the sum over `κ⁴` links.

## The controls

`δ = 0` and a function that reads the links one by one: the derivatives at the inner links are those
of the unit outside. Wilson's weight has the bounds at `κ = β` (the module
`WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D`), so the class of weights
holds a member at every coupling. A weight with `F = 0`: `c = 0`, and `746560 α ≤ c` excludes every
kernel: the fine weight has to pay the curl term of the kernel.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1),
(d2) of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`abs_deriv_zero_le_of_osc`; `ExchangeFour`; `MixedLe`; `AgreeNear`; `mul_exp_atLink_of_ne`;
`mul_exp_mem`; `agreeNear_move`; `exchangeFour_move`; `abs_rightDer_sub_le_of_mixed`;
`abs_rightDers_two_sub_le_of_mixed`; `abs_rightDers_two_far_le`; `LevelBounds`;
`rightDers_expand_second`; `abs_rightDers_move_le`; `abs_rightDers_two_exp_sub_one_le`;
`groupField_unit`; `levelBounds_path`; `expField_mem`; `abs_rightDer_le_of_levelBounds`;
`abs_rightDers_two_near_le`; `one_mem_carrierSet`; `linkBounds_of_levelBounds`; `far_numbers`;
`modulus_numbers`; `ChartModulusOfLevelWeights`; `chartModulusOfLevelWeights_of_kernelDefect`;
`su2_chartModulusOfLevelWeights`.

## The domain of the statements

Sections 1 to 3: every four-dimensional torus and every complete normed algebra. Sections 4 to 6:
every compact connected simple Lie group with its carrier, all pairs of lattices `Nf = 2 Nc`, every
region; the closing statement for the groups with `RegChartKernelDefect`, in particular SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDer_zero_dir rightDer_comm contDiff_rightDer contDiff_rightDers
    hasDerivAt_rightMove exp_link brk linDer_zero_fun)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun GroupField atLink atLink_same atLink_ne atLink_mem sumTwo sumThree BoundTwo BoundThree
    rightDers_expand)
open Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D
  (PerfectWith abs_rightDer_atLink_near_unit_le)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField regionDirs chartMatFields StepModulusFromDerivatives
    stepModulusFromDerivatives_of_kernelDefect)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm LinkBounds carrierSet groupField_carrier perfectWith_carrier
    frobNorm_exp_sub_one_le_of_mem exists_log_of_near_unit regionLinks chartMatFields_near_unit
    nearUnitBounds_regionDirs)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (AlignedOnActive)
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
  (RegChartKernelDefect kernelMassErr su2_regChart_kernel_defect)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)

/-! ## Section 1. The derivative at zero from an oscillation and the second derivative -/

/-- **The derivative at zero**: if a function of the line changes between the times `0` and `t` by
    at most `A` and has the second derivative at most `B`, its derivative at zero is at most
    `A / t + B t`. -/
theorem abs_deriv_zero_le_of_osc {g g₁ g₂ : ℝ → ℝ} (h1 : ∀ s, HasDerivAt g (g₁ s) s)
    (h2 : ∀ s, HasDerivAt g₁ (g₂ s) s) {t A B : ℝ} (ht : 0 < t) (hA : |g t - g 0| ≤ A)
    (hB : ∀ s, |g₂ s| ≤ B) : |g₁ 0| ≤ A / t + B * t := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have k1 : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g₁ s - g₁ 0‖ ≤ B * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ ↦ (h2 s).hasDerivWithinAt)
      fun s _ ↦ hB s
  have hd : ∀ s, HasDerivAt (fun s ↦ g s - g₁ 0 * s) (g₁ s - g₁ 0) s := fun s ↦ by
    have h := (hasDerivAt_id s).const_mul (g₁ 0)
    rw [mul_one] at h
    exact (h1 s).sub h
  have k2 : ‖(g t - g₁ 0 * t) - (g 0 - g₁ 0 * 0)‖ ≤ B * t * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ g s - g₁ 0 * s)
      (f' := fun s ↦ g₁ s - g₁ 0) (fun s _ ↦ (hd s).hasDerivWithinAt)
      (fun s hs ↦ (k1 s (Set.Ico_subset_Icc_self hs)).trans (by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left hs.2.le hB0)) t ⟨ht.le, le_rfl⟩
  rw [Real.norm_eq_abs, mul_zero, sub_zero, sub_zero] at k2
  have a1 := abs_le.mp hA
  have a2 := abs_le.mp k2
  have k3 : |g₁ 0 * t| ≤ A + B * t * t :=
    abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  rw [abs_mul, abs_of_pos ht] at k3
  have e : A / t + B * t = (A + B * t * t) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  exact k3

/-! ## Section 2. Four fields that exchange their values across an annulus -/

section Mixed

variable {N : Fin 4 → ℕ} {M : Type*} [NormedRing M]

/-- **FOUR FIELDS THAT EXCHANGE THEIR VALUES ACROSS AN ANNULUS** around the site `z`, of the radii
    `R₁` and `R₂`: their values are in `S₀`; the change of the second index is a change of the links
    farther than `R₂` from `z` alone; the change of the first index is a change of the links within
    `R₁` of `z` alone; on the annulus between, where the four fields agree, they are within `r` of
    the unit. -/
structure ExchangeFour (S₀ : Set M) (z : Site4D N) (R₁ R₂ : ℕ) (r : ℝ)
    (U₁₁ U₁₀ U₀₁ U₀₀ : Link4D N → M) : Prop where
  mem₁₁ : ∀ e, U₁₁ e ∈ S₀
  mem₁₀ : ∀ e, U₁₀ e ∈ S₀
  mem₀₁ : ∀ e, U₀₁ e ∈ S₀
  mem₀₀ : ∀ e, U₀₀ e ∈ S₀
  inner : ∀ e, siteInfDist z e.1 ≤ R₂ → U₁₁ e = U₁₀ e ∧ U₀₁ e = U₀₀ e
  outer : ∀ e, R₁ < siteInfDist z e.1 → U₁₁ e = U₀₁ e ∧ U₁₀ e = U₀₀ e
  near : ∀ e, R₁ < siteInfDist z e.1 → siteInfDist z e.1 ≤ R₂ → ‖U₀₀ e - 1‖ ≤ r

/-- **THE MIXED DIFFERENCE OF A FUNCTION ACROSS AN ANNULUS** is at most `δ`: what a change of the
    inside of the annulus does to the function depends on the outside by at most `δ`. -/
def MixedLe (F : (Link4D N → M) → ℝ) (S₀ : Set M) (z : Site4D N) (R₁ R₂ : ℕ) (r δ : ℝ) : Prop :=
  ∀ U₁₁ U₁₀ U₀₁ U₀₀ : Link4D N → M, ExchangeFour S₀ z R₁ R₂ r U₁₁ U₁₀ U₀₁ U₀₀ →
    |F U₁₁ - F U₁₀ - (F U₀₁ - F U₀₀)| ≤ δ

/-- **Two fields that agree within `R₂` of the site `z`** and are within `r` of the unit on the
    annulus between the radii `R₁` and `R₂`. -/
structure AgreeNear (S₀ : Set M) (z : Site4D N) (R₁ R₂ : ℕ) (r : ℝ) (U U' : Link4D N → M) :
    Prop where
  mem : ∀ e, U e ∈ S₀
  mem' : ∀ e, U' e ∈ S₀
  agree : ∀ e, siteInfDist z e.1 ≤ R₂ → U e = U' e
  near : ∀ e, R₁ < siteInfDist z e.1 → siteInfDist z e.1 ≤ R₂ → ‖U' e - 1‖ ≤ r

variable [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] [CompleteSpace M] {S₀ : Set M}
  {T₀ : Submodule ℝ M} {F : (Link4D N → M) → ℝ}

theorem mul_exp_atLink_of_ne (U : Link4D N → M) {e₀ e : Link4D N} (he : e ≠ e₀) (a : M)
    (s : ℝ) : (U * NormedSpace.exp (s • atLink e₀ a)) e = U e := by
  change U e * NormedSpace.exp (s • atLink e₀ a) e = U e
  rw [exp_link]
  change U e * NormedSpace.exp (s • atLink e₀ a e) = U e
  rw [atLink_ne he, smul_zero, NormedSpace.exp_zero, mul_one]

/-- A right move along a field of directions keeps the values of a gauge function. -/
theorem mul_exp_mem (hF : GaugeFun F S₀ T₀) {U : Link4D N → M} (hU : ∀ e, U e ∈ S₀)
    {X : Link4D N → M} (hX : ∀ e, X e ∈ T₀) (s : ℝ) (e : Link4D N) :
    (U * NormedSpace.exp (s • X)) e ∈ S₀ := by
  change U e * NormedSpace.exp (s • X) e ∈ S₀
  rw [exp_link]
  exact hF.move (U e) (hU e) (X e) (hX e) s

/-- A right move at a link of the inner ball keeps the agreement of two fields. -/
theorem agreeNear_move (hF : GaugeFun F S₀ T₀) {z : Site4D N} {R₁ R₂ : ℕ} {r : ℝ}
    {U U' : Link4D N → M} (h : AgreeNear S₀ z R₁ R₂ r U U') {e₀ : Link4D N}
    (he₀ : siteInfDist z e₀.1 ≤ R₁) {a : M} (ha : a ∈ T₀) (s : ℝ) :
    AgreeNear S₀ z R₁ R₂ r (U * NormedSpace.exp (s • atLink e₀ a))
      (U' * NormedSpace.exp (s • atLink e₀ a)) where
  mem := mul_exp_mem hF h.mem (atLink_mem e₀ ha) s
  mem' := mul_exp_mem hF h.mem' (atLink_mem e₀ ha) s
  agree e he := by
    change U e * NormedSpace.exp (s • atLink e₀ a) e = U' e * NormedSpace.exp (s • atLink e₀ a) e
    rw [h.agree e he]
  near e h1 h2 := by
    have hne : e ≠ e₀ := fun h' ↦ absurd he₀ (not_le.mpr (h' ▸ h1))
    rw [mul_exp_atLink_of_ne U' hne]
    exact h.near e h1 h2

/-- Two fields that agree within `R₂` and their right moves at a link of the inner ball exchange
    their values across the annulus. -/
theorem exchangeFour_move (hF : GaugeFun F S₀ T₀) {z : Site4D N} {R₁ R₂ : ℕ} {r : ℝ}
    {U U' : Link4D N → M} (h : AgreeNear S₀ z R₁ R₂ r U U') {e₀ : Link4D N}
    (he₀ : siteInfDist z e₀.1 ≤ R₁) {a : M} (ha : a ∈ T₀) (s : ℝ) :
    ExchangeFour S₀ z R₁ R₂ r (U * NormedSpace.exp (s • atLink e₀ a))
      (U' * NormedSpace.exp (s • atLink e₀ a)) U U' where
  mem₁₁ := mul_exp_mem hF h.mem (atLink_mem e₀ ha) s
  mem₁₀ := mul_exp_mem hF h.mem' (atLink_mem e₀ ha) s
  mem₀₁ := h.mem
  mem₀₀ := h.mem'
  inner e he := ⟨(agreeNear_move hF h he₀ ha s).agree e he, h.agree e he⟩
  outer e he := by
    have hne : e ≠ e₀ := fun h' ↦ absurd he₀ (not_le.mpr (h' ▸ he))
    exact ⟨mul_exp_atLink_of_ne U hne a s, mul_exp_atLink_of_ne U' hne a s⟩
  near := h.near

/-- **THE FIRST DERIVATIVE AT A LINK OF THE INNER BALL READS THE OUTSIDE THROUGH THE MIXED
    DIFFERENCE ALONE**: at two fields that agree within `R₂` it differs by at most the size of the
    direction times `δ / t + 2 m t`, for every `t > 0`, `m` a bound of the second derivatives at one
    link at every field. -/
theorem abs_rightDer_sub_le_of_mixed (hF : GaugeFun F S₀ T₀) {z : Site4D N} {R₁ R₂ : ℕ}
    {r δ m t : ℝ} (hmix : MixedLe F S₀ z R₁ R₂ r δ)
    (hc : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e, ∀ a ∈ T₀,
      |rightDers [atLink e a, atLink e a] F U| ≤ m * ‖a‖ ^ 2)
    {U U' : Link4D N → M} (h : AgreeNear S₀ z R₁ R₂ r U U') {e₀ : Link4D N}
    (he₀ : siteInfDist z e₀.1 ≤ R₁) {a : M} (ha : a ∈ T₀) (ht : 0 < t) :
    |rightDer (atLink e₀ a) F U - rightDer (atLink e₀ a) F U'| ≤ ‖a‖ * (δ / t + 2 * m * t) := by
  by_cases ha0 : a = 0
  · have hz : atLink e₀ (0 : M) = 0 := Pi.single_zero e₀
    rw [ha0, hz, rightDer_zero_dir, rightDer_zero_dir, sub_zero, abs_zero, norm_zero, zero_mul]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hτ : 0 < t / ‖a‖ := div_pos ht hn
  have hX := atLink_mem (T₀ := T₀) e₀ ha
  have e0 : ∀ V : Link4D N → M, V * NormedSpace.exp ((0 : ℝ) • atLink e₀ a) = V := fun V ↦ by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  have hA : |(F (U * NormedSpace.exp ((t / ‖a‖) • atLink e₀ a)) -
      F (U' * NormedSpace.exp ((t / ‖a‖) • atLink e₀ a))) -
      (F (U * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)) -
        F (U' * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)))| ≤ δ := by
    rw [e0, e0]
    exact hmix _ _ _ _ (exchangeFour_move hF h he₀ ha (t / ‖a‖))
  have hB : ∀ s : ℝ, |rightDers [atLink e₀ a, atLink e₀ a] F
      (U * NormedSpace.exp (s • atLink e₀ a)) - rightDers [atLink e₀ a, atLink e₀ a] F
      (U' * NormedSpace.exp (s • atLink e₀ a))| ≤ 2 * (m * ‖a‖ ^ 2) := fun s ↦ by
    have b1 := abs_le.mp (hc _ (mul_exp_mem hF h.mem hX s) e₀ a ha)
    have b2 := abs_le.mp (hc _ (mul_exp_mem hF h.mem' hX s) e₀ a ha)
    exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  have hG := contDiff_rightDer hF.smooth (atLink e₀ a)
  have k : |rightDer (atLink e₀ a) F (U * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)) -
      rightDer (atLink e₀ a) F (U' * NormedSpace.exp ((0 : ℝ) • atLink e₀ a))| ≤
      δ / (t / ‖a‖) + 2 * (m * ‖a‖ ^ 2) * (t / ‖a‖) :=
    abs_deriv_zero_le_of_osc
      (g := fun s ↦ F (U * NormedSpace.exp (s • atLink e₀ a)) -
        F (U' * NormedSpace.exp (s • atLink e₀ a)))
      (g₁ := fun s ↦ rightDer (atLink e₀ a) F (U * NormedSpace.exp (s • atLink e₀ a)) -
        rightDer (atLink e₀ a) F (U' * NormedSpace.exp (s • atLink e₀ a)))
      (g₂ := fun s ↦ rightDers [atLink e₀ a, atLink e₀ a] F
        (U * NormedSpace.exp (s • atLink e₀ a)) - rightDers [atLink e₀ a, atLink e₀ a] F
        (U' * NormedSpace.exp (s • atLink e₀ a)))
      (fun s ↦ (hasDerivAt_rightMove hF.smooth U (atLink e₀ a) s).sub
        (hasDerivAt_rightMove hF.smooth U' (atLink e₀ a) s))
      (fun s ↦ (hasDerivAt_rightMove hG U (atLink e₀ a) s).sub
        (hasDerivAt_rightMove hG U' (atLink e₀ a) s)) hτ hA hB
  rw [e0, e0] at k
  refine k.trans (le_of_eq ?_)
  have hn' := hn.ne'
  have ht' := ht.ne'
  field_simp

/-- **THE SECOND DERIVATIVE AT TWO LINKS OF THE INNER BALL READS THE OUTSIDE THROUGH THE MIXED
    DIFFERENCE ALONE**: at two fields that agree within `R₂` it differs by at most the sizes of the
    two directions times `2 (δ / t + 2 m t) / t' + 2 m' t'`, for all `t, t' > 0`, `m` and `m'`
    bounds of the second and the third derivatives at every field. -/
theorem abs_rightDers_two_sub_le_of_mixed (hF : GaugeFun F S₀ T₀) {z : Site4D N} {R₁ R₂ : ℕ}
    {r δ m m' t t' : ℝ} (hmix : MixedLe F S₀ z R₁ R₂ r δ)
    (hc : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e, ∀ a ∈ T₀,
      |rightDers [atLink e a, atLink e a] F U| ≤ m * ‖a‖ ^ 2)
    (hc' : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e e', ∀ a ∈ T₀, ∀ b ∈ T₀,
      |rightDers [atLink e a, atLink e a, atLink e' b] F U| ≤ m' * ‖a‖ ^ 2 * ‖b‖)
    {U U' : Link4D N → M} (h : AgreeNear S₀ z R₁ R₂ r U U') {e₀ e₁ : Link4D N}
    (he₀ : siteInfDist z e₀.1 ≤ R₁) (he₁ : siteInfDist z e₁.1 ≤ R₁) {a b : M} (ha : a ∈ T₀)
    (hb : b ∈ T₀) (ht : 0 < t) (ht' : 0 < t') :
    |rightDers [atLink e₀ a, atLink e₁ b] F U - rightDers [atLink e₀ a, atLink e₁ b] F U'| ≤
      ‖a‖ * (2 * (δ / t + 2 * m * t) / t' + 2 * m' * t') * ‖b‖ := by
  by_cases ha0 : a = 0
  · have hz : atLink e₀ (0 : M) = 0 := Pi.single_zero e₀
    have hv : ∀ V : Link4D N → M, rightDers [atLink e₀ (0 : M), atLink e₁ b] F V = 0 := fun V ↦ by
      rw [hz]
      exact rightDer_zero_dir _ V
    rw [ha0, hv, hv, sub_zero, abs_zero, norm_zero, zero_mul, zero_mul]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hτ : 0 < t' / ‖a‖ := div_pos ht' hn
  have hX := atLink_mem (T₀ := T₀) e₀ ha
  have e0 : ∀ V : Link4D N → M, V * NormedSpace.exp ((0 : ℝ) • atLink e₀ a) = V := fun V ↦ by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  have hG := contDiff_rightDer hF.smooth (atLink e₁ b)
  have hG' := contDiff_rightDer hG (atLink e₀ a)
  have hone : ∀ s : ℝ, |rightDer (atLink e₁ b) F (U * NormedSpace.exp (s • atLink e₀ a)) -
      rightDer (atLink e₁ b) F (U' * NormedSpace.exp (s • atLink e₀ a))| ≤
      ‖b‖ * (δ / t + 2 * m * t) := fun s ↦
    abs_rightDer_sub_le_of_mixed hF hmix hc (agreeNear_move hF h he₀ ha s) he₁ hb ht
  have hA : |(rightDer (atLink e₁ b) F (U * NormedSpace.exp ((t' / ‖a‖) • atLink e₀ a)) -
      rightDer (atLink e₁ b) F (U' * NormedSpace.exp ((t' / ‖a‖) • atLink e₀ a))) -
      (rightDer (atLink e₁ b) F (U * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)) -
        rightDer (atLink e₁ b) F (U' * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)))| ≤
      2 * (‖b‖ * (δ / t + 2 * m * t)) := by
    have b1 := abs_le.mp (hone (t' / ‖a‖))
    have b2 := abs_le.mp (hone 0)
    exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  have hB : ∀ s : ℝ, |rightDers [atLink e₀ a, atLink e₀ a, atLink e₁ b] F
      (U * NormedSpace.exp (s • atLink e₀ a)) - rightDers [atLink e₀ a, atLink e₀ a, atLink e₁ b] F
      (U' * NormedSpace.exp (s • atLink e₀ a))| ≤ 2 * (m' * ‖a‖ ^ 2 * ‖b‖) := fun s ↦ by
    have b1 := abs_le.mp (hc' _ (mul_exp_mem hF h.mem hX s) e₀ e₁ a ha b hb)
    have b2 := abs_le.mp (hc' _ (mul_exp_mem hF h.mem' hX s) e₀ e₁ a ha b hb)
    exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  have k : |rightDers [atLink e₀ a, atLink e₁ b] F (U * NormedSpace.exp ((0 : ℝ) • atLink e₀ a)) -
      rightDers [atLink e₀ a, atLink e₁ b] F (U' * NormedSpace.exp ((0 : ℝ) • atLink e₀ a))| ≤
      2 * (‖b‖ * (δ / t + 2 * m * t)) / (t' / ‖a‖) +
        2 * (m' * ‖a‖ ^ 2 * ‖b‖) * (t' / ‖a‖) :=
    abs_deriv_zero_le_of_osc
      (g := fun s ↦ rightDer (atLink e₁ b) F (U * NormedSpace.exp (s • atLink e₀ a)) -
        rightDer (atLink e₁ b) F (U' * NormedSpace.exp (s • atLink e₀ a)))
      (g₁ := fun s ↦ rightDers [atLink e₀ a, atLink e₁ b] F
        (U * NormedSpace.exp (s • atLink e₀ a)) - rightDers [atLink e₀ a, atLink e₁ b] F
        (U' * NormedSpace.exp (s • atLink e₀ a)))
      (g₂ := fun s ↦ rightDers [atLink e₀ a, atLink e₀ a, atLink e₁ b] F
        (U * NormedSpace.exp (s • atLink e₀ a)) -
        rightDers [atLink e₀ a, atLink e₀ a, atLink e₁ b] F
        (U' * NormedSpace.exp (s • atLink e₀ a)))
      (fun s ↦ (hasDerivAt_rightMove hG U (atLink e₀ a) s).sub
        (hasDerivAt_rightMove hG U' (atLink e₀ a) s))
      (fun s ↦ (hasDerivAt_rightMove hG' U (atLink e₀ a) s).sub
        (hasDerivAt_rightMove hG' U' (atLink e₀ a) s)) hτ hA hB
  rw [e0, e0] at k
  refine k.trans (le_of_eq ?_)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = δ / t + 2 * m * t := ⟨_, rfl⟩
  rw [← hQ]
  have hn' := hn.ne'
  have ht'' := ht'.ne'
  field_simp

/-- **THE SECOND DERIVATIVE AT A LINK OF THE INNER BALL AND A LINK FARTHER THAN THE OUTER RADIUS**
    is small: at most the sizes of the two directions times `(δ / t + 2 m t) / t' + m' t'`, for all
    `t, t' > 0`, at every field that is within `r` of the unit on the annulus. -/
theorem abs_rightDers_two_far_le (hF : GaugeFun F S₀ T₀) {z : Site4D N} {R₁ R₂ : ℕ}
    {r δ m m' t t' : ℝ} (hR : R₁ ≤ R₂) (hmix : MixedLe F S₀ z R₁ R₂ r δ)
    (hc : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e, ∀ a ∈ T₀,
      |rightDers [atLink e a, atLink e a] F U| ≤ m * ‖a‖ ^ 2)
    (hc' : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e e', ∀ a ∈ T₀, ∀ b ∈ T₀,
      |rightDers [atLink e a, atLink e a, atLink e' b] F U| ≤ m' * ‖a‖ ^ 2 * ‖b‖)
    {U : Link4D N → M} (hU : ∀ e, U e ∈ S₀)
    (hn : ∀ e, R₁ < siteInfDist z e.1 → siteInfDist z e.1 ≤ R₂ → ‖U e - 1‖ ≤ r)
    {e₀ e₁ : Link4D N} (he₀ : siteInfDist z e₀.1 ≤ R₁) (he₁ : R₂ < siteInfDist z e₁.1) {a b : M}
    (ha : a ∈ T₀) (hb : b ∈ T₀) (ht : 0 < t) (ht' : 0 < t') :
    |rightDers [atLink e₀ a, atLink e₁ b] F U| ≤
      ‖a‖ * ((δ / t + 2 * m * t) / t' + m' * t') * ‖b‖ := by
  have hne : e₀ ≠ e₁ := fun h ↦ by
    rw [← h] at he₁
    exact absurd (he₀.trans hR) (not_le.mpr he₁)
  -- the two directions commute
  have hbr : brk (atLink e₀ a) (atLink e₁ b) = 0 := by
    funext e
    change atLink e₀ a e * atLink e₁ b e - atLink e₁ b e * atLink e₀ a e = 0
    by_cases he : e = e₀
    · rw [he, atLink_ne hne, mul_zero, zero_mul, sub_zero]
    · rw [atLink_ne he, mul_zero, zero_mul, sub_zero]
  have hcomm : rightDers [atLink e₀ a, atLink e₁ b] F U =
      rightDers [atLink e₁ b, atLink e₀ a] F U := by
    have h := rightDer_comm hF.smooth (atLink e₀ a) (atLink e₁ b) U
    rw [hbr, rightDer_zero_dir, add_zero] at h
    exact h
  rw [hcomm]
  by_cases hb0 : b = 0
  · have hz : atLink e₁ (0 : M) = 0 := Pi.single_zero e₁
    have hv : rightDers [atLink e₁ (0 : M), atLink e₀ a] F U = 0 := by
      rw [hz]
      exact rightDer_zero_dir _ U
    rw [hb0, hv, abs_zero, norm_zero, mul_zero]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hτ : 0 < t' / ‖b‖ := div_pos ht' hbn
  have hX := atLink_mem (T₀ := T₀) e₁ hb
  have e0 : U * NormedSpace.exp ((0 : ℝ) • atLink e₁ b) = U := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  have hG := contDiff_rightDer hF.smooth (atLink e₀ a)
  have hG' := contDiff_rightDer hG (atLink e₁ b)
  have hag : AgreeNear S₀ z R₁ R₂ r (U * NormedSpace.exp ((t' / ‖b‖) • atLink e₁ b)) U :=
    ⟨mul_exp_mem hF hU hX _, hU, fun e he ↦ mul_exp_atLink_of_ne U (fun h ↦ by
      rw [h] at he
      exact absurd he (not_le.mpr he₁)) b _, hn⟩
  have hA : |rightDer (atLink e₀ a) F (U * NormedSpace.exp ((t' / ‖b‖) • atLink e₁ b)) -
      rightDer (atLink e₀ a) F (U * NormedSpace.exp ((0 : ℝ) • atLink e₁ b))| ≤
      ‖a‖ * (δ / t + 2 * m * t) := by
    rw [e0]
    exact abs_rightDer_sub_le_of_mixed hF hmix hc hag he₀ ha ht
  have k : |rightDers [atLink e₁ b, atLink e₀ a] F
      (U * NormedSpace.exp ((0 : ℝ) • atLink e₁ b))| ≤
      ‖a‖ * (δ / t + 2 * m * t) / (t' / ‖b‖) + m' * ‖b‖ ^ 2 * ‖a‖ * (t' / ‖b‖) :=
    abs_deriv_zero_le_of_osc
      (g := fun s ↦ rightDer (atLink e₀ a) F (U * NormedSpace.exp (s • atLink e₁ b)))
      (g₁ := fun s ↦ rightDers [atLink e₁ b, atLink e₀ a] F
        (U * NormedSpace.exp (s • atLink e₁ b)))
      (g₂ := fun s ↦ rightDers [atLink e₁ b, atLink e₁ b, atLink e₀ a] F
        (U * NormedSpace.exp (s • atLink e₁ b)))
      (fun s ↦ hasDerivAt_rightMove hG U (atLink e₁ b) s)
      (fun s ↦ hasDerivAt_rightMove hG' U (atLink e₁ b) s) hτ hA
      fun s ↦ hc' _ (mul_exp_mem hF hU hX s) e₁ e₀ b hb a ha
  rw [e0] at k
  refine k.trans (le_of_eq ?_)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = δ / t + 2 * m * t := ⟨_, rfl⟩
  rw [← hQ]
  have hn' := hbn.ne'
  have ht'' := ht'.ne'
  field_simp

end Mixed

/-! ## Section 3. The local bounds of the weight of a level and its derivatives near the unit -/

section Level

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **THE LOCAL BOUNDS OF THE WEIGHT `exp (-F)` OF A LEVEL**, `F` a smooth function of the matrix
    fields that does not change under the gauge transformations, with the values `S₀` and the
    directions `T₀`:

    (two, three) at every field within `r₀` of the unit the second and the third derivative with one
    direction at the link `e` are at most `b₂` and `b₃` times the sums of the norms of the other
    directions with the weights `w e`;
    (crude) at EVERY field the second derivatives at one link are at most `m₂` and the third ones
    with two directions at one link at most `m₃`;
    (mixed) the mixed difference across every annulus of the width `R` and of an inner radius at
    most `R`, on which the fields are within `r₀` of the unit, is at most `δ`, with any values
    inside and outside;
    (form) the second derivative at the unit field is from below `c` times the curl form. -/
structure LevelBounds (F : (Link4D N → M) → ℝ) (S₀ : Set M) (T₀ : Submodule ℝ M)
    (w : Link4D N → Link4D N → ℝ) (R : ℕ) (r₀ b₂ b₃ m₂ m₃ δ c : ℝ) : Prop where
  gauge : GaugeFun F S₀ T₀
  two : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
    BoundTwo F T₀ U e fun e' ↦ b₂ * w e e'
  three : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
    BoundThree F T₀ U e fun e' e'' ↦ b₃ * (w e e' * w e e'')
  crude_two : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e, ∀ a ∈ T₀,
    |rightDers [atLink e a, atLink e a] F U| ≤ m₂ * ‖a‖ ^ 2
  crude_three : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e e', ∀ a ∈ T₀, ∀ b ∈ T₀,
    |rightDers [atLink e a, atLink e a, atLink e' b] F U| ≤ m₃ * ‖a‖ ^ 2 * ‖b‖
  mixed : ∀ (z : Site4D N) (ρ : ℕ), ρ ≤ R → MixedLe F S₀ z ρ (ρ + R) r₀ δ
  form : ∀ Y : Link4D N → M, (∀ e, Y e ∈ T₀) →
    c * ∑ p : Plaquette4D N, ‖linPlaqCurl Y p‖ ^ 2 ≤ rightDers [Y, Y] F 1

variable {S₀ : Set M} {T₀ : Submodule ℝ M} {F : (Link4D N → M) → ℝ}

/-- The second of two entries expanded over a set of links that holds its support. -/
theorem rightDers_expand_second (hF : ContDiff ℝ ∞ F) (A : Link4D N → M) {W : Link4D N → M}
    {Λ : Finset (Link4D N)} (hW : ∀ e, e ∉ Λ → W e = 0) (U : Link4D N → M) :
    rightDers [A, W] F U = ∑ e ∈ Λ, rightDers [A, atLink e (W e)] F U := by
  have h := congrFun (rightDers_expand hF [A] [] W) U
  refine h.trans (Finset.sum_subset (Finset.subset_univ Λ) fun e _ he ↦ ?_).symm
  have hz : atLink e (W e) = 0 := by
    rw [hW e he]
    exact Pi.single_zero e
  change rightDer A (rightDer (atLink e (W e)) F) U = 0
  have h0 : rightDer (atLink e (W e)) F = fun _ ↦ (0 : ℝ) := funext fun V ↦ by
    rw [hz, rightDer_zero_dir]
  rw [h0]
  exact linDer_zero_fun _ U

/-- **The third derivative with a field applied last and one direction at a link**: from the local
    bounds of the second and the third order at the link. -/
theorem abs_rightDers_move_le (hF : ContDiff ℝ ∞ F)
    (hbr : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀) {U x W : Link4D N → M} (hx : ∀ e, x e ∈ T₀)
    (hW : ∀ e, W e ∈ T₀) {ρ : ℝ} (hρ : ∀ e, ‖x e‖ ≤ ρ) {w : Link4D N → ℝ} (hw : ∀ e, 0 ≤ w e)
    {S b₂ b₃ : ℝ} (hS : ∑ e, w e ≤ S) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) {e₀ : Link4D N}
    (h2 : BoundTwo F T₀ U e₀ fun e ↦ b₂ * w e)
    (h3 : BoundThree F T₀ U e₀ fun e e' ↦ b₃ * (w e * w e')) {a : M} (ha : a ∈ T₀) :
    |rightDers [x, atLink e₀ a, W] F U| ≤
      ‖a‖ * (ρ * (b₃ * S + 2 * b₂) * ∑ e, w e * ‖W e‖) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ e₀)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ e, w e * ‖W e‖ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (norm_nonneg _)
  have e1 : brk x (atLink e₀ a) = atLink e₀ (brk (x e₀) a) := by
    funext e
    change x e * atLink e₀ a e - atLink e₀ a e * x e = _
    by_cases he : e = e₀
    · rw [he, atLink_same, atLink_same]
      rfl
    · rw [atLink_ne he, atLink_ne he, mul_zero, zero_mul, sub_zero]
  have h := rightDer_comm (contDiff_rightDer hF W) x (atLink e₀ a) U
  rw [e1] at h
  have b1 := h3 a ha x W hx hW
  have b2 := h2 (brk (x e₀) a) (hbr _ (hx e₀) _ ha) W hW
  have s3 : (sumThree (fun e e' ↦ b₃ * (w e * w e')) (fun e ↦ ‖x e‖) fun e ↦ ‖W e‖) =
      b₃ * ((∑ e, w e * ‖x e‖) * Q) := by
    unfold sumThree
    rw [hQ, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ by ring
  have s2 : (sumTwo (fun e ↦ b₂ * w e) fun e ↦ ‖W e‖) = b₂ * Q := by
    unfold sumTwo
    rw [hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have sx : ∑ e, w e * ‖x e‖ ≤ S * ρ := by
    refine (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hρ e) (hw e)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hS hρ0
  have hbk : ‖brk (x e₀) a‖ ≤ 2 * ρ * ‖a‖ := by
    have k1 := norm_mul_le (x e₀) a
    have k2 := norm_mul_le a (x e₀)
    have k3 := mul_le_mul_of_nonneg_right (hρ e₀) (norm_nonneg a)
    have k4 := norm_sub_le (x e₀ * a) (a * x e₀)
    change ‖x e₀ * a - a * x e₀‖ ≤ _
    linarith [mul_comm ‖a‖ ‖x e₀‖]
  rw [s3] at b1
  rw [s2] at b2
  have c1 : ‖a‖ * (b₃ * ((∑ e, w e * ‖x e‖) * Q)) ≤ ‖a‖ * (b₃ * (S * ρ * Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sx hQ0) hb₃)
      (norm_nonneg a)
  have c2 : ‖brk (x e₀) a‖ * (b₂ * Q) ≤ 2 * ρ * ‖a‖ * (b₂ * Q) :=
    mul_le_mul_of_nonneg_right hbk (mul_nonneg hb₂ hQ0)
  have e2 : rightDers [x, atLink e₀ a, W] F U = rightDers [atLink e₀ a, x, W] F U +
      rightDers [atLink e₀ (brk (x e₀) a), W] F U := h
  rw [e2, ← hQ]
  refine (abs_add_le _ _).trans ((add_le_add (b1.trans c1) (b2.trans c2)).trans (le_of_eq ?_))
  ring

variable [CompleteSpace M]

/-- **THE SECOND DERIVATIVE WITH ONE DIRECTION AT A LINK, AT A FIELD `exp x` AND AT THE UNIT**: the
    difference is at most the size `ρ` of `x` times the numbers of the local bounds. -/
theorem abs_rightDers_two_exp_sub_one_le (hF : ContDiff ℝ ∞ F)
    (hbr : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀) {x W : Link4D N → M} (hx : ∀ e, x e ∈ T₀)
    (hW : ∀ e, W e ∈ T₀) {ρ : ℝ} (hρ : ∀ e, ‖x e‖ ≤ ρ) {w : Link4D N → ℝ} (hw : ∀ e, 0 ≤ w e)
    {S b₂ b₃ : ℝ} (hS : ∑ e, w e ≤ S) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) {e₀ : Link4D N}
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      BoundTwo F T₀ (fun e ↦ NormedSpace.exp (s • x e)) e₀ fun e ↦ b₂ * w e)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      BoundThree F T₀ (fun e ↦ NormedSpace.exp (s • x e)) e₀ fun e e' ↦ b₃ * (w e * w e'))
    {a : M} (ha : a ∈ T₀) :
    |rightDers [atLink e₀ a, W] F (fun e ↦ NormedSpace.exp (x e)) -
      rightDers [atLink e₀ a, W] F 1| ≤
      ‖a‖ * (ρ * (b₃ * S + 2 * b₂) * ∑ e, w e * ‖W e‖) := by
  have hG := contDiff_rightDers hF [atLink e₀ a, W]
  have hp : ∀ s : ℝ, (1 : Link4D N → M) * NormedSpace.exp (s • x) =
      fun e ↦ NormedSpace.exp (s • x e) := fun s ↦ funext fun e ↦ by
    change 1 * NormedSpace.exp (s • x) e = _
    rw [one_mul, exp_link]
    rfl
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ rightDers [atLink e₀ a, W] F (1 * NormedSpace.exp (s • x)))
      (rightDer x (rightDers [atLink e₀ a, W] F) (1 * NormedSpace.exp (s • x))) (Set.Icc 0 1) s :=
    fun s _ ↦ (hasDerivAt_rightMove hG 1 x s).hasDerivWithinAt
  have hB : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖rightDer x (rightDers [atLink e₀ a, W] F) (1 * NormedSpace.exp (s • x))‖ ≤
        ‖a‖ * (ρ * (b₃ * S + 2 * b₂) * ∑ e, w e * ‖W e‖) := fun s hs ↦ by
    rw [Real.norm_eq_abs, hp s]
    exact abs_rightDers_move_le hF hbr hx hW hρ hw hS hb₂ hb₃
      (h2 s (Set.Ico_subset_Icc_self hs)) (h3 s (Set.Ico_subset_Icc_self hs)) ha
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hB
  have e1 : (1 : Link4D N → M) * NormedSpace.exp ((1 : ℝ) • x) =
      fun e ↦ NormedSpace.exp (x e) := by
    rw [hp 1]
    funext e
    rw [one_smul]
  have e0 : (1 : Link4D N → M) * NormedSpace.exp ((0 : ℝ) • x) = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [e1, e0, Real.norm_eq_abs] at h1
  exact h1

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
/-- The unit field is a field of the group. -/
theorem groupField_unit (h1 : (1 : M) ∈ S₀) :
    GroupField S₀ T₀ (1 : Link4D N → M) (1 : Link4D N → M) where
  mem _ := h1
  mul_inv _ := one_mul 1
  inv_mul _ := one_mul 1
  conj_mem e a ha := by
    change 1 * a * 1 ∈ T₀
    rw [one_mul, mul_one]
    exact ha
  norm_left e a := by
    change ‖1 * a‖ ≤ ‖a‖
    rw [one_mul]
  norm_right e a := by
    change ‖a * 1‖ ≤ ‖a‖
    rw [mul_one]

variable {w : Link4D N → Link4D N → ℝ} {R : ℕ} {r₀ b₂ b₃ m₂ m₃ δ c : ℝ}

omit [CompleteSpace M] in
/-- The fields of the path from the unit to `exp x` are near the unit and have their values in
    `S₀`. -/
theorem levelBounds_path (hL : LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c)
    (h1 : (1 : M) ∈ S₀) {x : Link4D N → M} (hx : ∀ e, x e ∈ T₀)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, ‖NormedSpace.exp (s • x e) - 1‖ ≤ r₀) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (e : Link4D N) :
    (BoundTwo F T₀ (fun e ↦ NormedSpace.exp (s • x e)) e fun e' ↦ b₂ * w e e') ∧
      BoundThree F T₀ (fun e ↦ NormedSpace.exp (s • x e)) e fun e' e'' ↦
        b₃ * (w e e' * w e e'') := by
  have hm : ∀ e, NormedSpace.exp (s • x e) ∈ S₀ := fun e ↦ by
    have h := hL.gauge.move 1 h1 (x e) (hx e) s
    rwa [one_mul] at h
  exact ⟨hL.two _ hm (hnear s hs) e, hL.three _ hm (hnear s hs) e⟩

omit [CompleteSpace M] in
theorem expField_mem (hL : LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c) (h1 : (1 : M) ∈ S₀)
    {x : Link4D N → M} (hx : ∀ e, x e ∈ T₀)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, ‖NormedSpace.exp (s • x e) - 1‖ ≤ r₀) (e : Link4D N) :
    NormedSpace.exp (x e) ∈ S₀ ∧ ‖NormedSpace.exp (x e) - 1‖ ≤ r₀ := by
  have h := hL.gauge.move 1 h1 (x e) (hx e) 1
  have h' := hnear 1 (Set.right_mem_Icc.mpr zero_le_one) e
  rw [one_mul, one_smul] at h
  rw [one_smul] at h'
  exact ⟨h, h'⟩

/-- **THE FIRST DERIVATIVE OF A LEVEL WEIGHT AT A FIELD NEAR THE UNIT ON A BALL, WITH ANY VALUES
    OUTSIDE.** The field agrees within `R` of the link with `exp x`, `x` a field of directions of
    the size `ρ`. -/
theorem abs_rightDer_le_of_levelBounds (hL : LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c)
    {γ : ℝ} (hγ : PerfectWith T₀ γ) (h1 : (1 : M) ∈ S₀) (hw : ∀ e e', 0 ≤ w e e') {S : ℝ}
    (hS : ∀ e, ∑ e', w e e' ≤ S) (hb₂ : 0 ≤ b₂) {U x : Link4D N → M} (hU : ∀ e, U e ∈ S₀)
    (hx : ∀ e, x e ∈ T₀) {ρ : ℝ} (hρ : ∀ e, ‖x e‖ ≤ ρ)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, ‖NormedSpace.exp (s • x e) - 1‖ ≤ r₀) {e₀ : Link4D N}
    (hag : ∀ e, siteInfDist e₀.1 e.1 ≤ R → U e = NormedSpace.exp (x e)) {a : M} (ha : a ∈ T₀)
    {t : ℝ} (ht : 0 < t) :
    |rightDer (atLink e₀ a) F U| ≤ (b₂ * S * ρ + (δ / t + 2 * m₂ * t)) * ‖a‖ := by
  classical
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ e₀)
  have hE := expField_mem hL h1 hx hnear
  have k1 := abs_rightDer_sub_le_of_mixed (z := e₀.1) hL.gauge (hL.mixed e₀.1 0 (Nat.zero_le R))
    hL.crude_two (U := U) (U' := fun e ↦ NormedSpace.exp (x e))
    ⟨hU, fun e ↦ (hE e).1, fun e he ↦ hag e (he.trans (le_of_eq (zero_add R))),
      fun e _ _ ↦ (hE e).2⟩ (e₀ := e₀) (le_of_eq (siteInfDist_self e₀.1)) ha ht
  have e1 : ∀ s : ℝ, (fun e ↦ (1 : Link4D N → M) e * NormedSpace.exp (s • x e)) =
      fun e ↦ NormedSpace.exp (s • x e) := fun s ↦ funext fun e ↦ one_mul _
  have e2 : (fun e ↦ (1 : Link4D N → M) e * NormedSpace.exp (x e)) =
      fun e ↦ NormedSpace.exp (x e) := funext fun e ↦ one_mul _
  have k2 := abs_rightDer_atLink_near_unit_le hL.gauge hγ (V := 1) (V' := 1) (x := x)
    (Λ := Finset.univ) (e₀ := e₀) (a := a) (h := fun e ↦ b₂ * w e₀ e) (groupField_unit h1)
    (fun _ _ ↦ rfl) hx (Finset.mem_univ e₀) ha (fun e ↦ mul_nonneg hb₂ (hw e₀ e))
    fun s hs ↦ by
      rw [e1 s]
      exact (levelBounds_path hL h1 hx hnear hs e₀).1
  rw [e2, Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero] at k2
  have k3 : (sumTwo (fun e ↦ b₂ * w e₀ e) fun e ↦ ‖x e‖) ≤ b₂ * S * ρ := by
    unfold sumTwo
    refine (Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hρ e) (mul_nonneg hb₂ (hw e₀ e))).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS e₀) hb₂) hρ0
  have k4 := mul_le_mul_of_nonneg_left k3 (norm_nonneg a)
  have a1 := abs_le.mp k1
  have a2 := abs_le.mp k2
  have e3 : (b₂ * S * ρ + (δ / t + 2 * m₂ * t)) * ‖a‖ =
      ‖a‖ * (b₂ * S * ρ) + ‖a‖ * (δ / t + 2 * m₂ * t) := by ring
  rw [e3]
  exact abs_le.mpr ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

/-- **THE SECOND DERIVATIVE OF A LEVEL WEIGHT AT A FIELD NEAR THE UNIT ON A BALL, WITH ANY VALUES
    OUTSIDE, AGAINST THE ONE AT THE UNIT FIELD**: one direction at a link and one supported in a set
    `Λ` of links; the field agrees with `exp x` within `2 R` of the link and is within `r₀` of the
    unit there; at the links of `Λ` farther than `R` the second derivative itself is small. -/
theorem abs_rightDers_two_near_le (hL : LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c)
    (h1 : (1 : M) ∈ S₀) (hw : ∀ e e', 0 ≤ w e e') {S : ℝ} (hS : ∀ e, ∑ e', w e e' ≤ S)
    (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) {U x W : Link4D N → M} (hU : ∀ e, U e ∈ S₀)
    (hx : ∀ e, x e ∈ T₀) (hW : ∀ e, W e ∈ T₀) {ρ : ℝ} (hρ : ∀ e, ‖x e‖ ≤ ρ)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, ‖NormedSpace.exp (s • x e) - 1‖ ≤ r₀) {e₀ : Link4D N}
    (hag : ∀ e, siteInfDist e₀.1 e.1 ≤ R + R → U e = NormedSpace.exp (x e))
    {Λ : Finset (Link4D N)} (hWΛ : ∀ e, e ∉ Λ → W e = 0) {a : M} (ha : a ∈ T₀) {t t' : ℝ}
    (ht : 0 < t) (ht' : 0 < t') :
    |rightDers [atLink e₀ a, W] F U - rightDers [atLink e₀ a, W] F 1| ≤
      ‖a‖ * ∑ e ∈ Λ, (ρ * (b₃ * S + 2 * b₂) * w e₀ e +
        (2 * (δ / t + 2 * m₂ * t) / t' + 2 * m₃ * t')) * ‖W e‖ := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (δ / t + 2 * m₂ * t) / t' + 2 * m₃ * t' := ⟨_, rfl⟩
  have hE := expField_mem hL h1 hx hnear
  have h00 : ∀ ρ' : ℕ, siteInfDist e₀.1 e₀.1 ≤ ρ' := fun ρ' ↦
    (le_of_eq (siteInfDist_self e₀.1)).trans (Nat.zero_le ρ')
  -- one link of the second direction
  have hlink : ∀ e, |rightDers [atLink e₀ a, atLink e (W e)] F U -
      rightDers [atLink e₀ a, atLink e (W e)] F fun e ↦ NormedSpace.exp (x e)| ≤
      ‖a‖ * Q * ‖W e‖ := fun e ↦ by
    by_cases he : siteInfDist e₀.1 e.1 ≤ R
    · rw [hQ]
      exact abs_rightDers_two_sub_le_of_mixed (z := e₀.1) hL.gauge (hL.mixed e₀.1 R le_rfl)
        hL.crude_two hL.crude_three
        ⟨hU, fun e ↦ (hE e).1, hag, fun e _ _ ↦ (hE e).2⟩ (h00 R) he ha (hW e) ht ht'
    · have hfar : 0 + R < siteInfDist e₀.1 e.1 := by omega
      have k1 := abs_rightDers_two_far_le (z := e₀.1) hL.gauge (Nat.zero_le (0 + R))
        (hL.mixed e₀.1 0 (Nat.zero_le R)) hL.crude_two hL.crude_three hU (fun e' _ h' ↦ by
          rw [hag e' (by omega)]
          exact (hE e').2) (h00 0) hfar ha (hW e) ht ht'
      have k2 := abs_rightDers_two_far_le (z := e₀.1) hL.gauge (Nat.zero_le (0 + R))
        (hL.mixed e₀.1 0 (Nat.zero_le R)) hL.crude_two hL.crude_three
        (U := fun e ↦ NormedSpace.exp (x e)) (fun e' ↦ (hE e').1) (fun e' _ _ ↦ (hE e').2)
        (h00 0) hfar ha (hW e) ht ht'
      have a1 := abs_le.mp k1
      have a2 := abs_le.mp k2
      have e1 : ‖a‖ * Q * ‖W e‖ = ‖a‖ * ((δ / t + 2 * m₂ * t) / t' + m₃ * t') * ‖W e‖ +
          ‖a‖ * ((δ / t + 2 * m₂ * t) / t' + m₃ * t') * ‖W e‖ := by
        rw [hQ]
        ring
      rw [e1]
      exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have k1 : |rightDers [atLink e₀ a, W] F U -
      rightDers [atLink e₀ a, W] F fun e ↦ NormedSpace.exp (x e)| ≤
      ∑ e ∈ Λ, ‖a‖ * Q * ‖W e‖ := by
    rw [rightDers_expand_second hL.gauge.smooth _ hWΛ,
      rightDers_expand_second hL.gauge.smooth _ hWΛ, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ hlink e)
  have k2 := abs_rightDers_two_exp_sub_one_le hL.gauge.smooth hL.gauge.brk_mem hx hW hρ (hw e₀)
    (hS e₀) hb₂ hb₃ (fun s hs ↦ (levelBounds_path hL h1 hx hnear hs e₀).1)
    (fun s hs ↦ (levelBounds_path hL h1 hx hnear hs e₀).2) ha
  have e1 : ∑ e, w e₀ e * ‖W e‖ = ∑ e ∈ Λ, w e₀ e * ‖W e‖ :=
    (Finset.sum_subset (Finset.subset_univ Λ) fun e _ he ↦ by
      rw [hWΛ e he, norm_zero, mul_zero]).symm
  rw [e1] at k2
  rw [← hQ]
  have e2 : ‖a‖ * ∑ e ∈ Λ, (ρ * (b₃ * S + 2 * b₂) * w e₀ e + Q) * ‖W e‖ =
      ‖a‖ * (ρ * (b₃ * S + 2 * b₂) * ∑ e ∈ Λ, w e₀ e * ‖W e‖) +
        ∑ e ∈ Λ, ‖a‖ * Q * ‖W e‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [e2]
  have a1 := abs_le.mp k1
  have a2 := abs_le.mp k2
  exact abs_le.mpr ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

end Level

/-! ## Section 4. The bounds at the links of a region for the weight of a level -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem one_mem_carrierSet : (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ∈ carrierSet L :=
  ⟨1, rfl⟩

/-- **THE BOUNDS AT THE LINKS OF A REGION FROM THE LOCAL BOUNDS OF THE WEIGHT OF A LEVEL**: `Λ` a
    set of links, the fields within `ρ` of the unit at the links within `2 R` of a link of `Λ` and
    with any values farther off. -/
theorem linkBounds_of_levelBounds {F : (Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    {w : Link4D N → Link4D N → ℝ} {R : ℕ} {r₀ b₂ b₃ m₂ m₃ δ c : ℝ}
    (hL : LevelBounds F (carrierSet L) (lieTangent (carrierRange L) (isClosed_carrierRange L)) w
      R r₀ b₂ b₃ m₂ m₃ δ c)
    (hw : ∀ e e', 0 ≤ w e e') {S : ℝ} (hS : ∀ e, ∑ e', w e e' ≤ S)
    (hS' : ∀ e', ∑ e, w e e' ≤ S) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hδ : 0 ≤ δ) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 ≤ m₃) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ r₀) (hρL : ρ < expSurjDelta L)
    {𝒰 : Set (Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
    {Λ : Finset (Link4D N)}
    (h𝒰 : ∀ U ∈ 𝒰, ∃ u : Link4D N → carrierRange L, U = carrierMatField L u ∧
      ∀ e₀ ∈ Λ, ∀ e, siteInfDist e₀.1 e.1 ≤ R + R → frobNorm ((u e).1.1 - 1) ≤ ρ) {n : ℝ}
    (hn : (Λ.card : ℝ) ≤ n) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    LinkBounds F 𝒰 (lieTangent (carrierRange L) (isClosed_carrierRange L)) Λ
      (fun e e' ↦ b₂ * w e e')
      (fun e e' ↦ 2 * ρ * (b₃ * S + 2 * b₂) * w e e' +
        (2 * (δ / t + 2 * m₂ * t) / t' + 2 * m₃ * t'))
      (b₂ * S * (2 * ρ) + (δ / t + 2 * m₂ * t)) (b₂ * S)
      (2 * ρ * (b₃ * S + 2 * b₂) * S +
        n * (2 * (δ / t + 2 * m₂ * t) / t' + 2 * m₃ * t')) := by
  classical
  have hr₀ : 0 ≤ r₀ := (mul_nonneg zero_le_two hρ0).trans h2ρ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (δ / t + 2 * m₂ * t) / t' + 2 * m₃ * t' := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have hS0 : ∀ _ : Link4D N, 0 ≤ S := fun e ↦
    (Finset.sum_nonneg fun e' _ ↦ hw e e').trans (hS e)
  have hrow : ∀ e, ∑ e' ∈ Λ, w e e' ≤ S := fun e ↦
    (Finset.sum_le_univ_sum_of_nonneg fun e' ↦ hw e e').trans (hS e)
  have hcol : ∀ e', ∑ e ∈ Λ, w e e' ≤ S := fun e' ↦
    (Finset.sum_le_univ_sum_of_nonneg fun e ↦ hw e e').trans (hS' e')
  -- the field with the unit off the ball of a link, and its logarithm
  have hfield : ∀ U ∈ 𝒰, ∀ e₀ ∈ Λ, (∀ e, U e ∈ carrierSet L) ∧
      ∃ x : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (∀ e, x e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) ∧
      (∀ e, ‖x e‖ ≤ 2 * ρ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, ‖NormedSpace.exp (s • x e) - 1‖ ≤ r₀) ∧
      ∀ e, siteInfDist e₀.1 e.1 ≤ R + R → U e = NormedSpace.exp (x e) := by
    intro U hU e₀ he₀
    obtain ⟨u, hUu, hu⟩ := h𝒰 U hU
    obtain ⟨u', hu'⟩ : ∃ u' : Link4D N → carrierRange L,
      u' = fun e ↦ if siteInfDist e₀.1 e.1 ≤ R + R then u e else 1 := ⟨_, rfl⟩
    have hin : ∀ e, siteInfDist e₀.1 e.1 ≤ R + R → u' e = u e := fun e he ↦ by
      rw [hu']
      exact ite_eq_left he
    have hout : ∀ e, ¬siteInfDist e₀.1 e.1 ≤ R + R → u' e = 1 := fun e he ↦ by
      rw [hu']
      exact ite_eq_right he
    obtain ⟨x, hx, hxρ, -, hxe⟩ := exists_log_of_near_unit L (U := u')
      (B := {e | siteInfDist e₀.1 e.1 ≤ R + R}) hρ0 hρL (fun e he ↦ by
        rw [hin e he]
        exact hu e₀ he₀ e he) hout
    refine ⟨fun e ↦ by rw [hUu]; exact ⟨u e, rfl⟩, x, hx, fun e ↦ ?_, fun s hs e ↦ ?_,
      fun e he ↦ ?_⟩
    · rw [ringNorm_eq_frobNorm]
      exact hxρ e
    · rw [ringNorm_eq_frobNorm]
      refine (frobNorm_exp_sub_one_le_of_mem L (Submodule.smul_mem _ s (hx e))).trans ?_
      rw [frobNorm_smul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs.2).trans ((hxρ e).trans h2ρ)
    · rw [hUu]
      have k := congrFun hxe e
      change (u' e).1.1 = _ at k
      rw [hin e he] at k
      exact k
  have hγ := perfectWith_carrier L
  refine ⟨fun U hU e₀ he₀ a ha ↦ ?_, fun e₀ _ a ha W hW hWΛ ↦ ?_,
    fun U hU e₀ he₀ a ha W hW hWΛ ↦ ?_, fun e _ e' _ ↦ mul_nonneg hb₂ (hw e e'),
    fun e _ e' _ ↦ ?_, fun e _ ↦ ?_, fun e' _ ↦ ?_, fun e he ↦ ?_, fun e' he' ↦ ?_⟩
  · obtain ⟨hUm, x, hx, hxρ, hexp, hag⟩ := hfield U hU e₀ he₀
    have k := abs_rightDer_le_of_levelBounds hL hγ (one_mem_carrierSet L) hw hS hb₂ hUm hx hxρ
      hexp (e₀ := e₀) (fun e he ↦ hag e (by omega)) ha ht
    rw [ringNorm_eq_frobNorm] at k
    exact k
  · have k := hL.two 1 (fun _ ↦ one_mem_carrierSet L) (fun e ↦ by
      change ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1‖ ≤ r₀
      rw [sub_self, norm_zero]
      exact hr₀) e₀ a ha W hW
    rw [ringNorm_eq_frobNorm] at k
    refine k.trans (le_of_eq ?_)
    unfold sumTwo
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ Λ) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ ?_)
    · change b₂ * w e₀ e * ‖W e‖ = 0
      rw [hWΛ e he, norm_zero, mul_zero]
    · change b₂ * w e₀ e * ‖W e‖ = b₂ * w e₀ e * frobNorm (W e)
      rw [ringNorm_eq_frobNorm]
  · obtain ⟨hUm, x, hx, hxρ, hexp, hag⟩ := hfield U hU e₀ he₀
    have k := abs_rightDers_two_near_le hL (one_mem_carrierSet L) hw hS hb₂ hb₃ hUm hx hW hxρ
      hexp hag hWΛ ha ht ht'
    simp only [ringNorm_eq_frobNorm] at k
    exact k
  · rw [← hQ]
    have h0 := hS0 e
    have h1 := hw e e'
    positivity
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow e) hb₂
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcol e') hb₂
  · have h0 := hS0 e
    rw [← hQ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hrow e) (by positivity))
      (mul_le_mul_of_nonneg_right hn hQ0)
  · have h0 := hS0 e'
    rw [← hQ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcol e') (by positivity))
      (mul_le_mul_of_nonneg_right hn hQ0)

end Carrier

/-! ## Section 5. The numbers -/

/-- The numbers of the mixed difference at a sharpness `κ ≥ 1`: with `δ = κ^(-28)`,
    `t = κ^(-14)`, `t' = κ^(-7)` and derivatives at every field of the orders `κ²` and `κ³`. -/
theorem far_numbers {κ m n : ℝ} (hκ : 1 ≤ κ) (hm : 0 ≤ m) (hn : n ≤ κ ^ 4) :
    (κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹ ≤ 1 + 2 * m ∧
      n * (2 * ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) / (κ ^ 7)⁻¹ +
        2 * (m * κ ^ 3) * (κ ^ 7)⁻¹) ≤ 2 + 6 * m := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = κ⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact inv_le_one_of_one_le₀ hκ
  have hκq : κ * q = 1 := by
    rw [hq]
    exact mul_inv_cancel₀ hκ0.ne'
  have hp : ∀ k : ℕ, q ^ k ≤ 1 := fun k ↦ pow_le_one₀ hq0 hq1
  have hp0 : ∀ k : ℕ, 0 ≤ q ^ k := fun k ↦ pow_nonneg hq0 k
  have e1 : (κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹ =
      q ^ 14 + 2 * m * q ^ 12 := by
    rw [hq]
    field_simp
  have e2 : 2 * ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) / (κ ^ 7)⁻¹ +
      2 * (m * κ ^ 3) * (κ ^ 7)⁻¹ = q ^ 4 * (2 * q ^ 3 + 4 * m * q + 2 * m) := by
    rw [hq]
    field_simp
    ring
  rw [e2, e1]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (hp 12) (mul_nonneg zero_le_two hm)
    linarith [hp 14]
  · have h1 : n * q ^ 4 ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hn (hp0 4)
      rwa [← mul_pow, hκq, one_pow] at h2
    have h3 : 2 * q ^ 3 + 4 * m * q + 2 * m ≤ 2 + 6 * m := by
      have h4 := mul_le_mul_of_nonneg_left hq1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm)
      linarith [hp 3]
    have h5 : 0 ≤ 2 * q ^ 3 + 4 * m * q + 2 * m := by
      have h6 := hp0 3
      positivity
    calc n * (q ^ 4 * (2 * q ^ 3 + 4 * m * q + 2 * m))
        = n * q ^ 4 * (2 * q ^ 3 + 4 * m * q + 2 * m) := by ring
      _ ≤ 1 * (2 + 6 * m) := mul_le_mul h1 h3 h5 zero_le_one
      _ = 2 + 6 * m := one_mul _

/-- **The arithmetic of the modulus of a level weight** at the sharpness `κ` of the weight and
    `α κ` of the kernel, `746560 α ≤ c`: the errors of the derivatives, of the kernel and of the far
    outside are together below `α κ / 8704`. -/
theorem modulus_numbers {α κ C₂ C₃ S m ε s q₁ q₂ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hC₂ : 0 ≤ C₂)
    (hS : 0 ≤ S) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10 ^ 15) (hs0 : 0 ≤ s) (hs : s ≤ ε)
    (hεS : ε * (S * (2 * C₃ * S + 17 * C₂)) ≤ α / 69632) (hq₁ : q₁ ≤ 1 + 2 * m)
    (hq₂ : q₂ ≤ 2 + 6 * m) (hκm : 69632 * (3 + 7 * m) ≤ α * κ) :
    (2 * (2 * ε) * (κ * C₃ * S + 2 * (κ * C₂)) * S + q₂ + 10 * s * (κ * C₂ * S) +
        4 * (κ * C₂ * S * (2 * (2 * ε)) + q₁)) / 2 +
      kernelMassErr (α * κ) ε (48 * (120 * s) + 6 * ε + 2 * ε) (1 / 10 ^ 6) 1 +
      α / 8704 * κ / 2 ≤ α / 8704 * κ := by
  have hακ : 0 < α * κ := mul_pos hα hκ
  -- the errors of the derivatives
  have h1 : κ * (ε * (S * (2 * C₃ * S + 17 * C₂))) ≤ κ * (α / 69632) :=
    mul_le_mul_of_nonneg_left hεS hκ.le
  have h2 : 10 * s * (κ * C₂ * S) ≤ 10 * ε * (κ * C₂ * S) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e1 : (2 * (2 * ε) * (κ * C₃ * S + 2 * (κ * C₂)) * S + 10 * ε * (κ * C₂ * S) +
      4 * (κ * C₂ * S * (2 * (2 * ε)))) / 2 = κ * (ε * (S * (2 * C₃ * S + 17 * C₂))) := by
    ring
  have h3 : (2 * (2 * ε) * (κ * C₃ * S + 2 * (κ * C₂)) * S + q₂ + 10 * s * (κ * C₂ * S) +
      4 * (κ * C₂ * S * (2 * (2 * ε)) + q₁)) / 2 ≤ α * κ / 34816 := by
    linarith
  -- the error of the kernel
  have h4 : 48 * (120 * s) + 6 * ε + 2 * ε ≤ 5768 * ε := by linarith
  have h5 : 0 ≤ 48 * (120 * s) + 6 * ε + 2 * ε := by positivity
  have h6 : (48 * (120 * s) + 6 * ε + 2 * ε) ^ 2 ≤ (5768 * ε) ^ 2 := pow_le_pow_left₀ h5 h4 2
  have h7 : ε ^ 2 ≤ 1 / 10 ^ 30 := by
    have h8 := pow_le_pow_left₀ hε0 hε 2
    refine h8.trans (le_of_eq ?_)
    norm_num
  have h9 : kernelMassErr (α * κ) ε (48 * (120 * s) + 6 * ε + 2 * ε) (1 / 10 ^ 6) 1 ≤
      α * κ / 34816 := by
    unfold kernelMassErr
    have e2 : 6 * (α * κ) / 17 * 1 * (48 * (120 * s) + 6 * ε + 2 * ε) ^ 2 +
        14 * (α * κ) * (1 / 10 ^ 6) + 161256960 * (α * κ) * ε ^ 2 =
        α * κ * (6 / 17 * (48 * (120 * s) + 6 * ε + 2 * ε) ^ 2 + 14 / 10 ^ 6 +
          161256960 * ε ^ 2) := by ring
    have h10 : 6 / 17 * (48 * (120 * s) + 6 * ε + 2 * ε) ^ 2 + 14 / 10 ^ 6 +
        161256960 * ε ^ 2 ≤ 1 / 34816 := by
      have e3 : (5768 * ε) ^ 2 = 33269824 * ε ^ 2 := by ring
      rw [e3] at h6
      have h11 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      norm_num at h7 ⊢
      linarith
    rw [e2]
    refine (mul_le_mul_of_nonneg_left h10 hακ.le).trans (le_of_eq ?_)
    ring
  have e4 : α / 8704 * κ = α * κ / 34816 + α * κ / 34816 + α / 8704 * κ / 2 := by ring
  linarith

/-! ## Section 6. The chart modulus of the weight of a level -/

section Modulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE STATEMENT: THE CHART MODULUS OF THE WEIGHT OF A LEVEL.** For all numbers `α`, `c`, `C₂`,
    `C₃`, `m`, `S`, `r₀` with `746560 α ≤ c` there are a size `ε` and a first sharpness `κ₀` such
    that for every sharpness `κ ≥ κ₀`, every weight `W = exp (-F)` with the local bounds of
    `LevelBounds` in units of `κ` (the second and third derivative near the unit `κ C₂`, `κ C₃`
    with weights whose sums are at most `S`, the crude ones `m κ²`, `m κ³`, the mixed difference
    `κ^(-28)`, the form at the unit field at least `κ c` times the curl form), every region of at
    most `κ⁴` links, every background within `ε` of the unit at the links within `2 R` of the region
    with ANY values farther off, a rough hole of an annulus among them, and every coarse field
    aligned with it: the chart potential of the step at the sharpness `α κ` of the kernel is
    midpoint convex on the box of the half side `r`, `2 √m r ≤ ε`, WITH THE MODULUS
    `(α / 8704) κ`. The size of the box is free of the sharpness. -/
def ChartModulusOfLevelWeights (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ {α c C₂ C₃ m S r₀ : ℝ}, 0 < α → 746560 * α ≤ c → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ m → 0 ≤ S → 0 < r₀ →
    ∃ ε κ₀ : ℝ, 0 < ε ∧ 1 ≤ κ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {R : ℕ} {κ r : ℝ}
        {w : Link4D Nf → Link4D Nf → ℝ}
        (F : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
        (W : (Link4D Nf → carrierRange L) → ℝ)
        (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        κ₀ ≤ κ → (∀ e e', 0 ≤ w e e') → (∀ e, ∑ e', w e e' ≤ S) → (∀ e', ∑ e, w e e' ≤ S) →
        LevelBounds F (carrierSet L) (lieTangent (carrierRange L) (isClosed_carrierRange L)) w
          R r₀ (κ * C₂) (κ * C₃) (m * κ ^ 2) (m * κ ^ 3) (κ ^ 28)⁻¹ (κ * c) →
        (∀ U, W U = Real.exp (-F (carrierMatField L U))) →
        ((regionLinks hNf Λ).card : ℝ) ≤ κ ^ 4 →
        (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ R + R → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * ε) →
        AlignedOnActive L hNf Λ W_bg W_out ε V →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ε) →
        0 ≤ r → 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ ε →
        MidConvexOn (regBlockFibreDim L hNf Λ) (-r) r
          (stepChartPot L hNf Λ (α * κ) W W_bg W_out V) (α / 8704 * κ)

/-- **THE CHART MODULUS OF THE WEIGHT OF A LEVEL**, for every group whose kernel part has the
    defect of root 2402. -/
theorem chartModulusOfLevelWeights_of_kernelDefect (L : IsCompactConnectedSimpleLieGroup G)
    (hK : RegChartKernelDefect L) : ChartModulusOfLevelWeights L := by
  obtain ⟨r_0, hr1, -, hr3, hstep⟩ := stepModulusFromDerivatives_of_kernelDefect L hK
  intro α c C₂ C₃ m S r₀ hα hαc hC₂ hC₃ hm hS hr₀
  obtain ⟨D, hD⟩ : ∃ D, D = S * (2 * C₃ * S + 17 * C₂) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hLδ := expSurjDelta_pos L
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (1 / 10 ^ 15) r_0)
    (min (min (r₀ / 4) (expSurjDelta L / 4)) (α / 69632 / (D + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (by norm_num) hr1) (lt_min (lt_min (by linarith) (by linarith))
      (div_pos (by linarith) (by linarith)))
  have hε1 : ε ≤ 1 / 10 ^ 15 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r_0 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ r₀ / 4 := by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ expSurjDelta L / 4 := by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : ε * D ≤ α / 69632 := by
    have h1 : ε ≤ α / 69632 / (D + 1) := by
      rw [hε]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < D + 1)).mp h1
    linarith
  refine ⟨ε, max 1 (69632 * (3 + 7 * m) / α), hε0, le_max_left _ _, ?_⟩
  intro Nc Nf _ _ hNf Λ R κ r w F W W_bg W_out V hκ hw hSr hSc hL hW hcard hbg hcol hplaq hal
    hV hr hrε
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hκm : 69632 * (3 + 7 * m) ≤ α * κ := by
    have h1 := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hκ)
    linarith [mul_comm κ α]
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hsε : s ≤ ε := by
    rw [hs]
    exact hrε
  have hc : 0 ≤ κ * C₂ := mul_nonneg hκ0.le hC₂
  have hc3 : 0 ≤ κ * C₃ := mul_nonneg hκ0.le hC₃
  -- the bounds at the links of the region
  have hlb := linkBounds_of_levelBounds L hL hw hSr hSc hc hc3 (by positivity) (by positivity)
    (by positivity) (ρ := 2 * ε) (by linarith) (by linarith) (by linarith)
    (𝒰 := chartMatFields L hNf Λ W_bg W_out r) (Λ := regionLinks hNf Λ) (fun U hU ↦ by
      obtain ⟨u, h1, h2⟩ := chartMatFields_near_unit L hNf Λ W_bg W_out hr
        (B := {e | ∃ e₀ ∈ regionLinks hNf Λ, siteInfDist e₀.1 e.1 ≤ R + R})
        (fun e ⟨e₀, he₀, he⟩ ↦ hbg e₀ he₀ e he) hU
      exact ⟨u, h1, fun e₀ he₀ e he ↦ (h2 e ⟨e₀, he₀, he⟩).trans (by linarith)⟩)
    hcard (t := (κ ^ 14)⁻¹) (t' := (κ ^ 7)⁻¹) (by positivity) (by positivity)
  obtain ⟨hq₁, hq₂⟩ := far_numbers hκ1 hm (le_refl (κ ^ 4))
  have hD₁ : 0 ≤ κ * C₂ * S * (2 * (2 * ε)) +
      ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) := by positivity
  have hD₂ : 0 ≤ κ * C₂ * S := by positivity
  have hD₃ : 0 ≤ 2 * (2 * ε) * (κ * C₃ * S + 2 * (κ * C₂)) * S + κ ^ 4 *
      (2 * ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) / (κ ^ 7)⁻¹ +
        2 * (m * κ ^ 3) * (κ ^ 7)⁻¹) := by positivity
  have hnub := nearUnitBounds_regionDirs L hNf Λ hL.gauge.smooth hlb hD₂ hD₃ hD₁
  have hnum := modulus_numbers (q₁ := (κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ +
      2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) hα hκ0 hC₂ hS hε0.le hε1 hs0 hsε
    (by rw [← hD]; exact hε5) hq₁ hq₂ hκm
  have hακ : 4 ≤ α * κ := by linarith
  have hαk : 0 < α * κ := by linarith
  rw [hs] at hnum hs0 hsε
  have hsr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ r_0 := by
    have h1 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := by positivity
    linarith
  have hsm : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10 ^ 15 := hsε.trans hε1
  refine hstep hNf Λ (r_plaq := ε) (r_align := ε) (ρ := ε) (ρc := ε) (ϑ := 1 / 10 ^ 6)
    (σ := 1 / 2) (τ := 1) (c := κ * c) (e1 := α / 8704 * κ) W_bg W_out V W F hακ (by norm_num)
    (by norm_num) zero_le_one (by norm_num) hr hε0.le hε0.le (by norm_num) (by norm_num) hsr
    ?_ ?_ ?_ ?_ ?_ hplaq hal hcol hV hL.gauge.smooth hW hD₁ hD₂ hD₃
    hnub (fun Y hY ↦ ?_) hnum (by positivity) ?_ ?_
  · norm_num at hsm hε1 ⊢
    linarith
  · norm_num at hsm hε1 ⊢
    linarith
  · norm_num at hsm hε1 ⊢
    linarith
  · have h1 : 120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * ε ≤ 1 / 10 ^ 9 := by
      norm_num at hsm hε1 ⊢
      linarith
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    norm_num
  · have h1 : 56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10 ^ 13 := by
      norm_num at hsm ⊢
      linarith
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    norm_num
  · have h1 := hL.form Y hY.1
    simp only [ringNorm_eq_frobNorm] at h1
    exact h1
  · have h1 := mul_le_mul_of_nonneg_left hαc hκ0.le
    have e1 : 65900 * (α / 8704 * κ) + 186640 * (α * κ) =
        (65900 / 8704 + 186640) * (α * κ) := by ring
    have h2 : κ * (746560 * α) = 746560 * (α * κ) := by ring
    rw [h2] at h1
    rw [e1]
    have h3 : (65900 / 8704 + 186640 : ℝ) ≤ 373280 := by norm_num
    linarith [mul_le_mul_of_nonneg_right h3 hαk.le]
  · refine le_of_eq ?_
    ring

/-- **FOR SU(2).** -/
theorem su2_chartModulusOfLevelWeights :
    ChartModulusOfLevelWeights su2IsCompactConnectedSimpleLieGroup :=
  chartModulusOfLevelWeights_of_kernelDefect _ su2_regChart_kernel_defect

end Modulus

end

end Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
