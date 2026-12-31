/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
/-!
# The weight off the chart of a region at a near background and at a moved coarse field

Namespace
`Aperanton.WeightOffTheChartOfARegionAtANearBackgroundAndAtAMovedCoarseField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`expEucl`, `logVec`, `expEucl_sub_one_le` (root 480); `frobLogRadius`,
`expEucl_logVec_of_lt_frobLogRadius` (root 847); `expCubeSet` (root 744);
`frobNorm_unitary_mul_left`, `frobNorm_add_le`, `frobNorm_sub_rev` (the module
`SimpleLieMatrixReduction4D`); `regNonTreeChartEvent4D`, `nonTreeInHaar4D`, `patchNonTree`,
`condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect` (root 852); `regOffChartRatio`
(root 911); `regTreeGaugeCondExpect`, `regTreeGaugePartition` (root 898);
`continuous_regFineField`, `regTreeGaugePartition_pos` (root 2253); `movedBg`,
`nonTreeBgToGroupField_movedBg`, `nonTreeBgToGroupField_of_nonTree`, `patchNonTree_of_mem`
(root 2118); `frobNorm_regChartField_sub_bg_le` (root 2635); `stapledBlockKer`,
`stapledBlockKer_pos`, `continuous_stapledBlockKer_left` (root 469);
`integrable_of_measurable_of_abs_le` (root 2638).

## What it proves

`m` is the dimension of the group; `regOffChartRatio L hNf Λ a β W_bg r Vc W_out` is the
weight, under the law of the fine field of a region `Λ` at the coarse field `Vc` and the
outside `W_out`, of the fields off the chart of the half side `r` about the background `W_bg`.

1. `norm_le_sqrt_mul_of_mem_cube`: a vector of the Euclidean space with coordinates in
   `[-r, r]` has a norm of at most `√m r`.
2. `mem_image_expCubeSet_of_near`: THE TRANSLATE OF THE EXPONENTIAL CUBE AT A NEAR CENTRE. For
   two elements `g0`, `h` of a closed subgroup of a unitary group whose matrices are within
   `δ` in the Frobenius norm: `g0` times the exponential cube of the half side `r1` lies in
   `h` times the exponential cube of the half side `rb`, for `rb ≥ 2 ((3/2) √m r1 + δ)`,
   `√m r1 ≤ 1/10` and `(3/2) √m r1 + δ` below the radius of the logarithm.
3. `nonTreeBgToGroupField_patchNonTree_in`: the background field of a patched non-tree gauge
   at a non-tree link of the region is the carrier value of the gauge at the link.
4. `regNonTreeChartEvent4D_subset_of_near`: THE CHART EVENT OF A BACKGROUND LIES IN THE CHART
   EVENT OF EVERY NEAR BACKGROUND AT A LARGER RADIUS: two non-tree gauges of a region whose
   carrier matrices are within `δ` at every non-tree link of the region, the first at the
   half side `r1`, the second at the half side `rb ≥ 2 ((3/2) √m r1 + δ)`.
5. `frobNorm_carrierOnto_sub_movedBg_le`: at every non-tree link of the region the carrier
   matrix of the background moved to a point of the box of the half side `r'`
   (`2 √m r' ≤ 1/4`) is within `2 (2 √m r')` of the carrier matrix of the first background.
6. `integrable_regWeight_mul`: the kernel times Wilson's weight times a bounded measurable
   function of the fine field is integrable over the inside values of a region.
7. `regTreeGaugeCondExpect_mono_of_bounded`: the mean of a region in the tree gauge is
   monotone on the bounded measurable functions.
8. `regTreeGaugeCondExpect_le_exp_mul_of_kernel_bounds`: THE MEAN OF A REGION AT TWO COARSE
   FIELDS. If at every fine field the kernel at `V'` lies between `exp (-K₁)` and `exp K₁`
   times the kernel at `V`, the mean of a bounded measurable function with no negative value
   at `V'` is at most `exp (2 K₁)` times its mean at `V`.
9. `regOffChartRatio_le_of_near`: THE WEIGHT OFF THE CHART OF A NEAR BACKGROUND AT A LARGER
   RADIUS IS AT MOST THE WEIGHT OFF THE CHART OF THE FIRST BACKGROUND, at every coarse field and
   every outside, under the hypotheses of statement 4.
10. `regOffChartRatio_le_exp_mul_of_kernel_bounds`: THE WEIGHT OFF THE CHART AT TWO COARSE
    FIELDS: `regOffChartRatio` at `V'` is at most `exp (2 K₁)` times `regOffChartRatio` at `V`,
    at the same background, radius and outside, under the kernel bounds of statement 8.
11. `regOffChartRatio_movedBg_le`: THE WEIGHT OFF THE CHART OF A MOVED BACKGROUND: for a
    background moved to a point of the box of the half side `r'` and
    `rb ≥ 2 ((3/2) √m r1 + 2 (2 √m r'))`, `regOffChartRatio` of the moved background at the
    half side `rb` is at most `regOffChartRatio` of the first background at the half side
    `r1`, at every coarse field and every outside.

## The row

On file before this module, each read at its definition or with its proof on 2026-12-25 (the
reading page `proofplan_1219/vf/READING_1225.md`, section 26). Root 911 holds
`regOffChartRatio` as the mean of a region of the indicator of the complement of the chart
event, its sum with the weight of the chart box (one), and its mean over the ladder at the
canonical background on clean collars. Root 2627 holds the cut of the fine fields at which
the share off the chart of the canonical background at the middle coarse field is at most
`p0`, with the one-step mean of the cut. Root 2150 holds the exact frame of a coarse field
as the canonical background moved to a point of the box of a half side `r'` below the half
side of the chart; root 2205 holds a curve of exact frames whose backgrounds at `s + τ`,
`s - τ` are chart fields of the background at `s` at vectors with gauges `τ bL`. Root 2654
reads the weight off the chart at the three frames of a curve, at the three coarse fields of
the curve, at one dial. Here the share at one background, one radius and one coarse field is
carried to every near background at a larger radius and to every coarse field whose kernel is
within `exp (±K₁)`.

## The constants at the values the hypotheses force

Statement 2: the half side grows from `r1` to `rb = 3 √m r1 + 2 δ` (for SU(2), `m = 3`:
`5.2 r1 + 2 δ`): a cube lies in the ball of the radius `√m r1`, the exponential is Lipschitz
with `3/2` there, the logarithm with `2`, and the ball lies in the cube of its radius. Its
hypotheses force `√m r1 ≤ 1/10` and `(3/2) √m r1 + δ < frobLogRadius ≤ 1/20`. Statement 11:
`δ = 2 (2 √m r')`, so `rb = 3 √m r1 + 8 √m r'` (for SU(2): `5.2 r1 + 13.9 r'`), with
`√m rb` below the radius of the chart. Statement 10: the factor `exp (2 K₁)`, with `K₁` of
the first order in the move of the coarse field, at most `e` for `K₁ ≤ 1/2`. AGAINST THE
QUANTITY THE SHARE ENTERS: root 2654 reads the share `ε` through `-log (1 - ε)`; with the
level `p0` of the cut the share at the three frames is at most `exp (2 K₁) p0`, below `1/2`
for `p0 ≤ 1 / (2 e)` and `K₁ ≤ 1/2`.

## The controls

Equal backgrounds, `δ = 0`: statement 4 reads the chart event at `r1` inside the chart event
at `rb ≥ 3 √m r1`, and `3 √m r1 ≥ r1`. `K₁ = 0`, `V' = V`: statements 8 and 10 read `x ≤ x`.
Equal functions: statement 7 reads `x ≤ x`. A point of the box at `r' = 0`: the moved
background has the carrier matrices of the first, and statement 5 reads `0 ≤ 0`.

## The field it works towards

The stiffness of the whole weight of the first block level with its leading coefficient (the
plan page of the wall, sections 24.71, 24.74, 24.75): `su2_abs_fibreStiffness_sub_le` of root
2654 asks the weight off the chart at the three frames of a curve of exact frames, at the
three coarse fields of the curve, at one dial. With statements 9 to 11 that hypothesis
follows from the share off the canonical chart at the middle coarse field, which the cut of
root 2627 holds at the fine fields with no bad cell on the collar: the middle frame is the
canonical background moved to a point of the box (root 2150), the outer frames are within
the gauges of the moves of it (root 2205), and the outer coarse fields have their kernels
within `exp (±K₁)` of the middle one (roots 2392, 2617). For the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the
plan of the seven statements, section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp`
(root 2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root
2374).

## The names it supplies

`norm_le_sqrt_mul_of_mem_cube`; `mem_image_expCubeSet_of_near`;
`nonTreeBgToGroupField_patchNonTree_in`; `regNonTreeChartEvent4D_subset_of_near`;
`frobNorm_carrierOnto_sub_movedBg_le`; `integrable_regWeight_mul`;
`regTreeGaugeCondExpect_mono_of_bounded`;
`regTreeGaugeCondExpect_le_exp_mul_of_kernel_bounds`; `regOffChartRatio_le_of_near`;
`regOffChartRatio_le_exp_mul_of_kernel_bounds`; `regOffChartRatio_movedBg_le`.

## The domain of the statements

Statements 1 and 2: every dimension, every closed subgroup of a unitary group. Statements 6
to 8: every compact second countable Hausdorff group with its Haar probability, every
continuous plaquette function, lattices with `Nf = 2 Nc`, every region, sharpness and
coupling. Statements 3 to 5 and 9 to 11: every compact connected simple Lie group in the frame
of the library, every region, every pair of backgrounds as stated.
-/

set_option autoImplicit false

namespace Aperanton.WeightOffTheChartOfARegionAtANearBackgroundAndAtAMovedCoarseField4D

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

open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D (regOffChartRatio)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regTreeGaugeCondExpect
  regTreeGaugePartition)
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (continuous_regFineField regTreeGaugePartition_pos)
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
  (movedBg nonTreeBgToGroupField_movedBg nonTreeBgToGroupField_of_nonTree patchNonTree_of_mem)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
  (integrable_of_measurable_of_abs_le)

/-! ## Section 1. A translate of the exponential cube inside the translate at a near centre -/

/-- A vector of the Euclidean space with coordinates in `[-r, r]` has a norm of at most
    `sqrt m r`. -/
theorem norm_le_sqrt_mul_of_mem_cube {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r) r) :
    ‖x‖ ≤ Real.sqrt (m : ℝ) * r := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc (∑ i : Fin m, (x.ofLp i) ^ 2)
        = ∑ i : Fin m, |x.ofLp i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ ∑ _i : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨(hx i).1, (hx i).2⟩) 2
      _ = (m : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr) |>.2

section Chart

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- **THE TRANSLATE OF THE EXPONENTIAL CUBE AT A NEAR CENTRE.** For elements `g0`, `h` of a
    closed subgroup of a unitary group whose matrices are within `δ` in the Frobenius norm:
    a point of `g0` times the exponential cube of the half side `r1` is a point of `h` times
    the exponential cube of the half side `rb`, for `rb ≥ 2 ((3/2) sqrt m r1 + δ)`, where
    `sqrt m r1 ≤ 1 / 10` and `(3/2) sqrt m r1 + δ` is below the radius of the logarithm. -/
theorem mem_image_expCubeSet_of_near {g0 h w : H} {r1 rb δ : ℝ} (hr1 : 0 ≤ r1)
    (hw : w ∈ (fun g : H ↦ g0 * g) '' expCubeSet H hClosed r1)
    (hnear : frobNorm ((g0.1 : Matrix (Fin d) (Fin d) ℂ) -
      (h.1 : Matrix (Fin d) (Fin d) ℂ)) ≤ δ)
    (hsm1 : Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1 ≤ 1 / 10)
    (hsm2 : 3 / 2 * (Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1) + δ <
      frobLogRadius H hClosed)
    (hrb : 2 * (3 / 2 * (Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1) + δ) ≤ rb) :
    w ∈ (fun g : H ↦ h * g) '' expCubeSet H hClosed rb := by
  obtain ⟨e, he, rfl⟩ := hw
  obtain ⟨z, hz, rfl⟩ := he
  have hzn : ‖z‖ ≤ Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1 :=
    norm_le_sqrt_mul_of_mem_cube hr1 hz
  have hE := expEucl_sub_one_le H hClosed (hzn.trans hsm1)
  obtain ⟨g, hg⟩ : ∃ g : H, g = h⁻¹ * (g0 * expEucl H hClosed z) := ⟨_, rfl⟩
  have hhg : h * g = g0 * expEucl H hClosed z := by
    rw [hg, mul_inv_cancel_left]
  have hmat : (h.1 : Matrix (Fin d) (Fin d) ℂ) * (g.1 : Matrix (Fin d) (Fin d) ℂ) =
      (g0.1 : Matrix (Fin d) (Fin d) ℂ) *
        ((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) :=
    congrArg (fun x : H ↦ ((x.1 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))
      hhg
  have e1 : (h.1 : Matrix (Fin d) (Fin d) ℂ) * ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) =
      (g0.1 : Matrix (Fin d) (Fin d) ℂ) *
          (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1) +
        ((g0.1 : Matrix (Fin d) (Fin d) ℂ) - (h.1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [mul_sub, mul_one, hmat, mul_sub, mul_one]
    abel
  have hgn : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
      3 / 2 * (Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1) + δ := by
    have e2 := frobNorm_unitary_mul_left h.1 ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1)
    have e3 := frobNorm_unitary_mul_left g0.1
      (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1)
    have h3 : (3 / 2 : ℝ) * ‖z‖ ≤
        3 / 2 * (Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r1) :=
      mul_le_mul_of_nonneg_left hzn (by norm_num)
    have h4 := frobNorm_add_le
      ((g0.1 : Matrix (Fin d) (Fin d) ℂ) *
        (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1))
      ((g0.1 : Matrix (Fin d) (Fin d) ℂ) - (h.1 : Matrix (Fin d) (Fin d) ℂ))
    rw [← e1, e2, e3] at h4
    linarith
  obtain ⟨hy2, -, hyexp⟩ :=
    expEucl_logVec_of_lt_frobLogRadius H hClosed (lt_of_le_of_lt hgn hsm2)
  have hcoord : ∀ i, (logVec H hClosed g).ofLp i ∈ Set.Icc (-rb) rb := fun i ↦ by
    have h1 := PiLp.norm_apply_le (logVec H hClosed g) i
    rw [Real.norm_eq_abs] at h1
    have h2 : |(logVec H hClosed g).ofLp i| ≤ rb := h1.trans (by linarith)
    exact abs_le.mp h2
  exact ⟨g, ⟨logVec H hClosed g, hcoord, hyexp⟩, hhg⟩

end Chart

/-! ## Section 2. The chart event of a background inside the chart event of a near background -/

/-- The background field of a patched non-tree gauge at a non-tree link of the region is the
    carrier value of the gauge at the link. -/
theorem nonTreeBgToGroupField_patchNonTree_in {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (u : NonTreeIn4D Nc Nf hNf Λ) :
    nonTreeBgToGroupField L (patchNonTree hNf Λ W W_out) u.1.1 = carrierOnto L (W u) := by
  have h1 := nonTreeBgToGroupField_of_nonTree L (patchNonTree hNf Λ W W_out) u.1.1 u.1.2
  have h2 := patchNonTree_of_mem hNf Λ W W_out u.1 u.2
  rw [h1]
  exact congrArg (fun g : G ↦ carrierOnto L g) h2

/-- **THE CHART EVENT OF A BACKGROUND LIES IN THE CHART EVENT OF EVERY NEAR BACKGROUND AT A LARGER
    RADIUS.** Two non-tree gauges of a region whose carrier matrices are within `δ` at every
    non-tree link of the region: the chart event of the first at the half side `r1` lies in
    the chart event of the second at the half side `rb`, for
    `rb ≥ 2 ((3/2) sqrt m r1 + δ)`. -/
theorem regNonTreeChartEvent4D_subset_of_near {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg W_bg' : NonTreeIn4D Nc Nf hNf Λ → G) {r1 rb δ : ℝ} (hr1 : 0 ≤ r1)
    (hnear : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      frobNorm ((carrierOnto L (W_bg u)).1.1 - (carrierOnto L (W_bg' u)).1.1) ≤ δ)
    (hsm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ 1 / 10)
    (hsm2 : 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrb : 2 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ) ≤ rb) :
    regNonTreeChartEvent4D L hNf Λ W_bg r1 ⊆ regNonTreeChartEvent4D L hNf Λ W_bg' rb := by
  intro U hU
  have hU' : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      carrierOnto L (treeGaugeFixedNonTree hNf U u.1) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r1 := hU
  have hgoal : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      carrierOnto L (treeGaugeFixedNonTree hNf U u.1) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg' u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) rb := fun u ↦
    mem_image_expCubeSet_of_near (carrierRange L) (isClosed_carrierRange L) hr1
      (hU' u) (hnear u) hsm1 hsm2 hrb
  exact hgoal

/-- **THE BACKGROUND MOVED TO A POINT OF THE BOX IS NEAR THE FIRST BACKGROUND.** At every non-tree
    link of the region the carrier matrix of the background moved to a point of the box of
    the half side `r'`, `2 sqrt m r' ≤ 1 / 4`, is within `2 (2 sqrt m r')` of the carrier
    matrix of the first background. -/
theorem frobNorm_carrierOnto_sub_movedBg_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r' : ℝ}
    (hr : 0 ≤ r') (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 4)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (xs : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hxs : ∀ i, xs i ∈ Set.Icc (-r') r')
    (u : NonTreeIn4D Nc Nf hNf Λ) :
    frobNorm ((carrierOnto L (W_bg u)).1.1 -
        (carrierOnto L (movedBg L hNf Λ W_bg W_out xs u)).1.1) ≤
      2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r') := by
  have e1 := nonTreeBgToGroupField_patchNonTree_in L hNf Λ W_bg W_out u
  have e2 := nonTreeBgToGroupField_patchNonTree_in L hNf Λ
    (movedBg L hNf Λ W_bg W_out xs) W_out u
  rw [nonTreeBgToGroupField_movedBg L hNf Λ W_bg W_out xs] at e2
  have h := frobNorm_regChartField_sub_bg_le L hNf Λ hr hr4 W_bg W_out xs hxs u.1.1
  rw [e1, e2] at h
  rw [frobNorm_sub_rev]
  exact h

/-! ## Section 3. The weight off the chart at another background and another coarse field -/

/-- The kernel times Wilson's weight times a bounded measurable function of the fine field is
    integrable over the inside values of a region. -/
theorem integrable_regWeight_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {B : ℝ} (hb : ∀ U, |F U| ≤ B)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    Integrable (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D
    infer_instance
  have hpatch := continuous_regFineField G hNf Λ W_out
  have hwt_c : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out))) :=
    ((continuous_stapledBlockKer_left G hs a Vc).comp hpatch).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hwt_c.continuousOn
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (fun _ ↦ (1 : G)) (Set.mem_univ _))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb (fun _ ↦ (1 : G)))
  have hbd : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out))| ≤ C * B := fun W_in ↦ by
    rw [abs_mul]
    have h1 := hC W_in (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul h1 (hb _) (abs_nonneg _) hC0
  exact integrable_of_measurable_of_abs_le (nonTreeInHaar4D G Nc Nf hNf Λ)
    (hwt_c.measurable.mul (hF.comp hpatch.measurable)) hbd

/-- **THE MEAN OF A REGION IN THE TREE GAUGE IS MONOTONE** on bounded measurable functions. -/
theorem regTreeGaugeCondExpect_mono_of_bounded (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F F' : (Link4D Nf → G) → ℝ} (hF : Measurable F) (hF' : Measurable F') {B B' : ℝ}
    (hb : ∀ U, |F U| ≤ B) (hb' : ∀ U, |F' U| ≤ B') (hle : ∀ U, F U ≤ F' U)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β F Vc W_out ≤
      regTreeGaugeCondExpect G hNf Λ s a β F' Vc W_out := by
  have hZ := regTreeGaugePartition_pos G hNf Λ hs a β Vc W_out
  have hpt : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out)) ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F' (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := fun W_in ↦
    mul_le_mul_of_nonneg_left (hle _)
      (mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)).le
  have h := integral_mono (integrable_regWeight_mul G hNf Λ hs a β hF hb Vc W_out)
    (integrable_regWeight_mul G hNf Λ hs a β hF' hb' Vc W_out) hpt
  unfold regTreeGaugeCondExpect
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hZ.le)

/-- **THE MEAN OF A REGION AT TWO COARSE FIELDS.** If at every fine field the kernel at `V'`
    lies between `exp (-K₁)` and `exp K₁` times the kernel at `V`, the mean of a region of a
    bounded measurable function with no negative value at `V'` is at most `exp (2 K₁)` times
    its mean at `V`. -/
theorem regTreeGaugeCondExpect_le_exp_mul_of_kernel_bounds (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {B : ℝ} (hb : ∀ U, |F U| ≤ B)
    (hF0 : ∀ U, 0 ≤ F U) (V V' : Link4D Nc → G) {K₁ : ℝ}
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β F V' W_out ≤
      Real.exp (2 * K₁) * regTreeGaugeCondExpect G hNf Λ s a β F V W_out := by
  have hZ := regTreeGaugePartition_pos G hNf Λ hs a β V W_out
  have hZ' := regTreeGaugePartition_pos G hNf Λ hs a β V' W_out
  have hone : ∀ U : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ (1 : ℝ)) U| ≤ 1 := fun _ ↦ by
    rw [abs_one]
  have hw0 : ∀ U : Link4D Nf → G, 0 ≤ wilsonBoltzmann4D s β U := fun U ↦
    (wilsonBoltzmann4D_pos s β U).le
  -- the numerators
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
      ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V' *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
      ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  have hiN := integrable_regWeight_mul G hNf Λ hs a β hF hb V W_out
  have hiN' := integrable_regWeight_mul G hNf Λ hs a β hF hb V' W_out
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact integral_nonneg fun W_in ↦
      mul_nonneg (mul_nonneg (stapledBlockKer_pos G hs a _ V).le (hw0 _)) (hF0 _)
  have hNle : N' ≤ Real.exp K₁ * N := by
    have hpt : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V' *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            F (extendTreeOne (patchNonTree hNf Λ W_in W_out)) ≤
          Real.exp K₁ *
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
              wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
              F (extendTreeOne (patchNonTree hNf Λ W_in W_out))) := fun W_in ↦ by
      have h1 := (hk (extendTreeOne (patchNonTree hNf Λ W_in W_out))).2
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (hw0 (extendTreeOne (patchNonTree hNf Λ W_in W_out))))
        (hF0 (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      linarith
    have h := integral_mono hiN' (hiN.const_mul (Real.exp K₁)) hpt
    rw [integral_const_mul, ← hN, ← hN'] at h
    exact h
  -- the partition integrals
  have hZle : Real.exp (-K₁) * regTreeGaugePartition G hNf Λ s a β V W_out ≤
      regTreeGaugePartition G hNf Λ s a β V' W_out := by
    have hi1 := integrable_regWeight_mul G hNf Λ hs a β
      (measurable_const : Measurable fun _ : Link4D Nf → G ↦ (1 : ℝ)) hone V W_out
    have hi1' := integrable_regWeight_mul G hNf Λ hs a β
      (measurable_const : Measurable fun _ : Link4D Nf → G ↦ (1 : ℝ)) hone V' W_out
    have hpt : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        Real.exp (-K₁) *
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
              wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) * 1) ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V' *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) * 1 :=
      fun W_in ↦ by
        have h1 := (hk (extendTreeOne (patchNonTree hNf Λ W_in W_out))).1
        have h2 := mul_le_mul_of_nonneg_right h1
          (hw0 (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        linarith
    have h := integral_mono (hi1.const_mul (Real.exp (-K₁))) hi1' hpt
    rw [integral_const_mul] at h
    have eV : ∀ V₀ : Link4D Nc → G, (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V₀ *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) * 1
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
        regTreeGaugePartition G hNf Λ s a β V₀ W_out := fun V₀ ↦ by
      have hp1 : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V₀ *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) * 1 =
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V₀ *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
        fun W_in ↦ mul_one _
      unfold regTreeGaugePartition
      exact integral_congr_ae (Filter.Eventually.of_forall hp1)
    rw [eV V, eV V'] at h
    exact h
  -- the quotient
  have hlh : Real.exp (2 * K₁) * Real.exp (-K₁) = Real.exp K₁ := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  unfold regTreeGaugeCondExpect
  rw [← hN, ← hN', div_le_iff₀ hZ']
  have h5 : Real.exp (2 * K₁) * (N / regTreeGaugePartition G hNf Λ s a β V W_out) *
      (Real.exp (-K₁) * regTreeGaugePartition G hNf Λ s a β V W_out) = Real.exp K₁ * N := by
    have e1 : Real.exp (2 * K₁) * (N / regTreeGaugePartition G hNf Λ s a β V W_out) *
        (Real.exp (-K₁) * regTreeGaugePartition G hNf Λ s a β V W_out) =
        Real.exp (2 * K₁) * Real.exp (-K₁) * N *
          (regTreeGaugePartition G hNf Λ s a β V W_out /
            regTreeGaugePartition G hNf Λ s a β V W_out) := by ring
    rw [e1, hlh, div_self hZ.ne', mul_one]
  have h6 : 0 ≤ Real.exp (2 * K₁) * (N / regTreeGaugePartition G hNf Λ s a β V W_out) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hN0 hZ.le)
  have h7 := mul_le_mul_of_nonneg_left hZle h6
  rw [h5] at h7
  exact hNle.trans h7

/-- **THE WEIGHT OFF THE CHART OF A NEAR BACKGROUND AT A LARGER RADIUS IS AT MOST THE WEIGHT OFF THE
    CHART OF THE FIRST BACKGROUND.** Two non-tree gauges of a region whose carrier matrices are
    within `δ` at every non-tree link of the region, `rb ≥ 2 ((3/2) sqrt m r1 + δ)`: at every
    coarse field and every outside, `regOffChartRatio` of the second at the half side `rb` is
    at most `regOffChartRatio` of the first at the half side `r1`. -/
theorem regOffChartRatio_le_of_near {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg W_bg' : NonTreeIn4D Nc Nf hNf Λ → G) {r1 rb δ : ℝ} (hr1 : 0 < r1) (hrb0 : 0 < rb)
    (hc1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hcb : Real.sqrt (blockFibreLieDim L : ℝ) * rb <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hnear : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      frobNorm ((carrierOnto L (W_bg u)).1.1 - (carrierOnto L (W_bg' u)).1.1) ≤ δ)
    (hsm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ 1 / 10)
    (hsm2 : 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrb : 2 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ) ≤ rb)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regOffChartRatio L hNf Λ a β W_bg' rb Vc W_out ≤
      regOffChartRatio L hNf Λ a β W_bg r1 Vc W_out := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hE1 : MeasurableSet (regNonTreeChartEvent4D L hNf Λ W_bg r1) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg hr1 hc1).1
  have hEb : MeasurableSet (regNonTreeChartEvent4D L hNf Λ W_bg' rb) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg' hrb0 hcb).1
  have hsub := regNonTreeChartEvent4D_subset_of_near L hNf Λ W_bg W_bg' hr1.le hnear hsm1
    hsm2 hrb
  have hind : ∀ (E : Set (Link4D Nf → G)) (U : Link4D Nf → G),
      |E.indicator (fun _ ↦ (1 : ℝ)) U| ≤ 1 := fun E U ↦ by
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hle : ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ W_bg' rb)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤
        (regNonTreeChartEvent4D L hNf Λ W_bg r1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦
    Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr hsub)
      (fun _ ↦ zero_le_one) U
  unfold regOffChartRatio
  exact regTreeGaugeCondExpect_mono_of_bounded G hNf Λ hs a β
    (measurable_const.indicator hEb.compl) (measurable_const.indicator hE1.compl)
    (hind _) (hind _) hle Vc W_out

/-- **THE WEIGHT OFF THE CHART AT TWO COARSE FIELDS.** If at every fine field the kernel at `V'`
    lies between `exp (-K₁)` and `exp K₁` times the kernel at `V`: `regOffChartRatio` at `V'`
    is at most `exp (2 K₁)` times `regOffChartRatio` at `V`, at the same background, radius
    and outside. -/
theorem regOffChartRatio_le_exp_mul_of_kernel_bounds {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) {r : ℝ} (hr : 0 < r)
    (hc : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (V V' : Link4D Nc → G) {K₁ : ℝ}
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V' ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V' ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regOffChartRatio L hNf Λ a β W_bg r V' W_out ≤
      Real.exp (2 * K₁) * regOffChartRatio L hNf Λ a β W_bg r V W_out := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hE : MeasurableSet (regNonTreeChartEvent4D L hNf Λ W_bg r) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg hr hc).1
  have hind : ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ W_bg r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U| ≤ 1 :=
    fun U ↦ by
      by_cases hU : U ∈ (regNonTreeChartEvent4D L hNf Λ W_bg r)ᶜ
      · rw [Set.indicator_of_mem hU, abs_one]
      · rw [Set.indicator_of_notMem hU, abs_zero]
        exact zero_le_one
  have hind0 : ∀ U : Link4D Nf → G,
      0 ≤ (regNonTreeChartEvent4D L hNf Λ W_bg r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U :=
    fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  unfold regOffChartRatio
  exact regTreeGaugeCondExpect_le_exp_mul_of_kernel_bounds G hNf Λ hs a β
    (measurable_const.indicator hE.compl) hind hind0 V V' hk W_out

/-- **THE WEIGHT OFF THE CHART OF A MOVED BACKGROUND.** For a background moved to a point of the
    box of the half side `r'` and `rb ≥ 2 ((3/2) sqrt m r1 + 2 (2 sqrt m r'))`:
    `regOffChartRatio` of the moved background at the half side `rb` is at most
    `regOffChartRatio` of the first background at the half side `r1`, at every coarse field
    and every outside. -/
theorem regOffChartRatio_movedBg_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out₀ : NonTreeOut4D Nc Nf hNf Λ → G)
    (xs : Fin (regBlockFibreDim L hNf Λ) → ℝ) {r1 r' rb : ℝ} (hr1 : 0 < r1) (hr' : 0 ≤ r')
    (hrb0 : 0 < rb) (hxs : ∀ i, xs i ∈ Set.Icc (-r') r')
    (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 4)
    (hc1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hcb : Real.sqrt (blockFibreLieDim L : ℝ) * rb <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hsm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ 1 / 10)
    (hsm2 : 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) +
        2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r') <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrb : 2 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) +
        2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤ rb)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regOffChartRatio L hNf Λ a β (movedBg L hNf Λ W_bg W_out₀ xs) rb Vc W_out ≤
      regOffChartRatio L hNf Λ a β W_bg r1 Vc W_out :=
  regOffChartRatio_le_of_near L hNf Λ a β W_bg (movedBg L hNf Λ W_bg W_out₀ xs) hr1 hrb0 hc1
    hcb (fun u ↦ frobNorm_carrierOnto_sub_movedBg_le L hNf Λ hr' hr4 W_bg W_out₀ xs hxs u)
    hsm1 hsm2 hrb Vc W_out

end

end Aperanton.WeightOffTheChartOfARegionAtANearBackgroundAndAtAMovedCoarseField4D
