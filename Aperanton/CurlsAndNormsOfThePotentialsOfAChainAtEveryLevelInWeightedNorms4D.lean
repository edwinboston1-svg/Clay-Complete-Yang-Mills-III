/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageContractsInWeightedNormsModuloTheGradientOfTheCellCentres4D
import Aperanton.SixteenOffsetAverageAgainstTheStapledAverageAndItsCurlsInWeightedNorms4D
/-!
# The curls and the norms of the potentials of a chain at every level, in weighted norms

Namespace `Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The boxes `scaleBox4D i Nc` of the levels, the box `0` the coarsest one; `fineBlock4D`,
`dblSite4D`, `shiftSiteByMask`: the block of a fine site, the corner of a block, the sixteen
neighbours of a site; `siteInfDist`: the distance of two sites; `stapAvg` (root 2477),
`allOffsetsAvg`: the stapled average of the block step and the average over the sixteen offsets;
`wNormSq` (root 2628), `wCurlSq` (root 2644): the squared norm and the curl form with a weight
of the sites; `gaugedPot` (root 2668): the potentials of a chain in the gauge of the lifts;
`exists_grad_wNormSq_stapAvg_sub_le` (root 2664), `wNormSq_stapAvg_sub_allOffsetsAvg_le`,
`wCurlSq_allOffsetsAvg_le`, `wCurlSq_le_wNormSq` (root 2670),
`wNormSq_gaugedPot_succ_le_of_weights` (root 2668): the one-step inequalities.

## What it proves

1. `SlopedWeights`: weights `ω i` of the levels that move by a factor at most `exp (γ / 2 ^ i)`
   across a link of the level `i` and by a factor at most `exp (γ / 2 ^ (i + 1))` between a site and
   its block; `slopedWeights_one`: the weights equal to one, with the slope zero;
   `distWeight`, `slopedWeights_distWeight`: THE EXPONENTIALS OF THE DISTANCE to the corner above
   a coarse site, in the unit of the coarsest box, have the slope `γ`.
2. `exists_split_of_level`: along a chain `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ h i` of `J` levels
   the potential of every level is, up to a gradient and up to `30 (1536 B + W)` in the squared
   weighted norm, a field with the weighted curl form at most `exp (3 γ) B`, `B` the weighted
   curl form of the finest potential, `W` a bound of `(aSeq i)⁻² |h i|²` at every level.
3. `wCurlSq_level_le`: THE WEIGHTED CURL FORM OF THE POTENTIAL OF EVERY LEVEL is at most
   `2600000 B + 1700 W`, for every depth `J` and every slope `γ ≤ 1 / 8`.
4. `wNormSq_gaugedPot_level_le`: THE WEIGHTED NORM OF THE POTENTIAL OF EVERY LEVEL in the gauge
   of the lifts: with `D` a bound of the weighted curl forms,
   `|gaugedPot i|² ≤ 4 ^ i · 24 (|u 0|² + 2400000 D + 78000000 W)`: the unit `4 ^ i` of the level
   times one constant for every depth.

## The row

Root 2477 has the curl form of the iterated stapled average of a field at every level against the
finest one, without a weight and without currents; roots 2664, 2668 and 2670 have one step in
weighted norms. Here the steps are joined at every depth: the factors of the weights over the
levels are a geometric series, so the constants are free of the number of the levels.

## The constants at the values the hypotheses force

`B` and `W` are quantities of the chain. In the energy identity of a chain with a weight (root
2655) the terms of the faces of the weight are the square of the slope `γ` times these constants
times the energy: they are half of the energy at a slope of the order
`10⁻¹⁰ / ((1 + 1 / amin) (1 + amax))` for sharpnesses in `[amin, amax]`, a rate free of the
depth. IT IS COMPARED WITH the unit of the coarsest box, a number of levels chosen once.

## The controls

`γ = 0` and `ω = 1`: the plain norms. `J = 0`: the split is the potential itself and every
inequality holds with the constant one. Currents zero, `u i = stapAvg (u (i + 1))`: `W = 0`,
and the curl form of every level is read from the finest one alone.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth and the lifts of
`m` block steps in the three sizes of root 2766, for the member of the order three and the form of
the class of a level at the next level (the plan page of the wall, sections 24.82 and 24.83), for
the chart modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`SlopedWeights`; `slopedWeights_one`; `cornerSeq`; `distWeight`; `siteInfDist_block_both`;
`slopedWeights_distWeight`; `exp_le_of_mul_one_sub`; `half_pow_le_one`; `exp_slope_le`;
`exp_slope_succ_le`; `exp_three_slope_le`; `shiftSiteByMask_eq_condStep`;
`le_pow_four_mul_shiftSiteByMask`; `weightNear_of_sloped`; `wNormSq_smul_eq`;
`wCurlSq_add_latticeGrad`; `exists_split_of_level`; `wCurlSq_level_le`; `le_exp_sum_mul_of_step`;
`level_step_bound`; `wNormSq_gaugedPot_level_le`.

## The domain of the statements

Every four-dimensional coarsest box with sides at least one, every depth `J`, every real chain with
the relation of the potentials (its sharpnesses enter through `W` alone), every family of weights
with a slope between `0` and `1 / 8`.
-/

set_option autoImplicit false

namespace Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm siteInfDist_triangle siteInfDist_shiftSite4D_le_one)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (siteInfDist_le_two_mul_halfSite4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D fineBlock4D_eq_halfSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
  (latticeGrad4D shiftSiteByMask)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (allOffsetsAvg)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg stapAvg_sub stapAvg_latticeGrad)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq wNormSq_nonneg)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D (wCurlSq)
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D (wCurlSq_nonneg)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
open Aperanton.WeightedContractionOfTheStapledAverage4D (exists_grad_wNormSq_stapAvg_sub_le)
open Aperanton.SixteenOffsetAverageInWeightedNorms4D
open private linPlaqCurl_add_grad_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

open scoped BigOperators

/-- The block of a site of the level `i + 1`, a site of the level `i`. -/
local notation "blk[" M ", " j "]" =>
  fineBlock4D (Nc := scaleBox4D j M) (Nf := scaleBox4D (j + 1) M) (fun _ ↦ rfl)

/-! ## Section 1. Weights of the levels that grow by a factor which halves at each level -/

/-- **WEIGHTS OF THE LEVELS WITH THE SLOPE `γ`.** Positive functions `ω i` of the sites of the
    boxes `scaleBox4D i Nc`, the box `0` the coarsest one. Across a link of the level `i` the
    weight moves by a factor at most `exp (γ / 2 ^ i)`, and a site of the level `i + 1` and its
    block carry weights within the factor `exp (γ / 2 ^ (i + 1))`, both ways. -/
structure SlopedWeights (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (γ : ℝ)
    (ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ) : Prop where
  pos : ∀ (i : ℕ) (x : Site4D (scaleBox4D i Nc)), 0 < ω i x
  fwd : ∀ (i : ℕ) (x : Site4D (scaleBox4D i Nc)) (μ : Fin 4),
    ω i (shiftSite4D x μ) ≤ Real.exp (γ * (1 / 2) ^ i) * ω i x
  back : ∀ (i : ℕ) (x : Site4D (scaleBox4D i Nc)) (μ : Fin 4),
    ω i x ≤ Real.exp (γ * (1 / 2) ^ i) * ω i (shiftSite4D x μ)
  fine : ∀ (i : ℕ) (y : Site4D (scaleBox4D (i + 1) Nc)),
    ω (i + 1) y ≤ Real.exp (γ * (1 / 2) ^ (i + 1)) * ω i (blk[Nc, i] y)
  coarse : ∀ (i : ℕ) (y : Site4D (scaleBox4D (i + 1) Nc)),
    ω i (blk[Nc, i] y) ≤ Real.exp (γ * (1 / 2) ^ (i + 1)) * ω (i + 1) y

/-- The weights equal to one have the slope zero. -/
theorem slopedWeights_one (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    SlopedWeights Nc 0 (fun i (_ : Site4D (scaleBox4D i Nc)) ↦ (1 : ℝ)) where
  pos _ _ := one_pos
  fwd _ _ _ := by simp
  back _ _ _ := by simp
  fine _ _ := by simp
  coarse _ _ := by simp

/-- THE CORNERS ABOVE A SITE `p` OF THE COARSEST BOX: `p` itself, then at each level the corner
    of the block of the level before. -/
def cornerSeq (Nc : Fin 4 → ℕ) (p : Site4D Nc) : ∀ i : ℕ, Site4D (scaleBox4D i Nc)
  | 0 => p
  | i + 1 => dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (cornerSeq Nc p i)

/-- **THE EXPONENTIAL OF THE DISTANCE TO THE CORNER ABOVE `p`, IN THE UNIT OF THE COARSEST
    BOX.** -/
def distWeight (Nc : Fin 4 → ℕ) (γ : ℝ) (p : Site4D Nc) (i : ℕ)
    (x : Site4D (scaleBox4D i Nc)) : ℝ :=
  Real.exp (γ * (1 / 2) ^ i * (siteInfDist x (cornerSeq Nc p i) : ℝ))

/-- The distance of two sites of a level against the distance of their blocks, both ways. -/
theorem siteInfDist_block_both (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (i : ℕ)
    (x y : Site4D (scaleBox4D (i + 1) Nc)) :
    siteInfDist x y ≤ 2 * siteInfDist (blk[Nc, i] x) (blk[Nc, i] y) + 1 ∧
      2 * siteInfDist (blk[Nc, i] x) (blk[Nc, i] y) ≤ siteInfDist x y + 1 := by
  refine ⟨?_, siteInfDist_fineBlock4D_le_half_add_one (N_sc := scaleBox4D i Nc)
    (Nc := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x y⟩
  have h := siteInfDist_le_two_mul_halfSite4D_add_one (Nc := scaleBox4D i Nc) x y
  have ex := fineBlock4D_eq_halfSite4D (Nc := scaleBox4D i Nc) x
  have ey := fineBlock4D_eq_halfSite4D (Nc := scaleBox4D i Nc) y
  rw [← ex, ← ey] at h
  exact h

/-- **THE EXPONENTIALS OF THE DISTANCE ARE WEIGHTS OF THE LEVELS WITH THEIR SLOPE.** -/
theorem slopedWeights_distWeight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {γ : ℝ} (hγ : 0 ≤ γ)
    (p : Site4D Nc) : SlopedWeights Nc γ (distWeight Nc γ p) := by
  have hblk : ∀ i : ℕ, blk[Nc, i] (cornerSeq Nc p (i + 1)) = cornerSeq Nc p i := fun i ↦
    fineBlock4D_dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
      (cornerSeq Nc p i)
  have hg : ∀ i : ℕ, 0 ≤ γ * (1 / 2 : ℝ) ^ i := fun i ↦ by positivity
  refine ⟨fun i x ↦ Real.exp_pos _, fun i x μ ↦ ?_, fun i x μ ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_⟩
  · unfold distWeight
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := siteInfDist_triangle (shiftSite4D x μ) x (cornerSeq Nc p i)
    have h2 := siteInfDist_shiftSite4D_le_one x μ
    rw [siteInfDist_symm] at h2
    have h3 : (siteInfDist (shiftSite4D x μ) (cornerSeq Nc p i) : ℝ) ≤
        1 + siteInfDist x (cornerSeq Nc p i) := by exact_mod_cast h1.trans (by omega)
    linarith [mul_le_mul_of_nonneg_left h3 (hg i)]
  · unfold distWeight
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := siteInfDist_triangle x (shiftSite4D x μ) (cornerSeq Nc p i)
    have h2 := siteInfDist_shiftSite4D_le_one x μ
    have h3 : (siteInfDist x (cornerSeq Nc p i) : ℝ) ≤
        1 + siteInfDist (shiftSite4D x μ) (cornerSeq Nc p i) := by
      exact_mod_cast h1.trans (by omega)
    linarith [mul_le_mul_of_nonneg_left h3 (hg i)]
  · unfold distWeight
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (siteInfDist_block_both Nc i y (cornerSeq Nc p (i + 1))).1
    rw [hblk i] at h1
    have h3 : (siteInfDist y (cornerSeq Nc p (i + 1)) : ℝ) ≤
        2 * siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) + 1 := by exact_mod_cast h1
    have h4 := mul_le_mul_of_nonneg_left h3 (hg (i + 1))
    have e : γ * (1 / 2 : ℝ) ^ (i + 1) * 2 = γ * (1 / 2) ^ i := by rw [pow_succ]; ring
    calc γ * (1 / 2 : ℝ) ^ (i + 1) * (siteInfDist y (cornerSeq Nc p (i + 1)) : ℝ)
        ≤ γ * (1 / 2) ^ (i + 1) * (2 * siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) + 1) := h4
      _ = γ * (1 / 2) ^ (i + 1) + γ * (1 / 2) ^ (i + 1) * 2 *
          siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) := by ring
      _ = γ * (1 / 2) ^ (i + 1) + γ * (1 / 2) ^ i *
          siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) := by rw [e]
  · unfold distWeight
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (siteInfDist_block_both Nc i y (cornerSeq Nc p (i + 1))).2
    rw [hblk i] at h1
    have h3 : 2 * (siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) : ℝ) ≤
        siteInfDist y (cornerSeq Nc p (i + 1)) + 1 := by exact_mod_cast h1
    have h4 := mul_le_mul_of_nonneg_left h3 (hg (i + 1))
    have e : γ * (1 / 2 : ℝ) ^ (i + 1) * 2 = γ * (1 / 2) ^ i := by rw [pow_succ]; ring
    calc γ * (1 / 2 : ℝ) ^ i * (siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i) : ℝ)
        = γ * (1 / 2) ^ (i + 1) * (2 * siteInfDist (blk[Nc, i] y) (cornerSeq Nc p i)) := by
          rw [← e]; ring
      _ ≤ γ * (1 / 2) ^ (i + 1) * (siteInfDist y (cornerSeq Nc p (i + 1)) + 1) := h4
      _ = γ * (1 / 2) ^ (i + 1) + γ * (1 / 2) ^ (i + 1) *
          siteInfDist y (cornerSeq Nc p (i + 1)) := by ring

/-! ## Section 2. The factors of the weights and small rules of the norms -/

theorem exp_le_of_mul_one_sub {x c : ℝ} (hx : x < 1) (h : 1 ≤ c * (1 - x)) :
    Real.exp x ≤ c := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  have h4 : Real.exp x * (1 - x) ≤ c * (1 - x) := by linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

theorem half_pow_le_one (i : ℕ) : (1 / 2 : ℝ) ^ i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The factor of a level is between `1` and `8 / 7` at the slopes up to `1 / 8`. -/
theorem exp_slope_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) (i : ℕ) :
    1 ≤ Real.exp (γ * (1 / 2) ^ i) ∧ Real.exp (γ * (1 / 2) ^ i) ≤ 8 / 7 := by
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
  have h1 : γ * (1 / 2 : ℝ) ^ i ≤ 1 / 8 := by
    calc γ * (1 / 2 : ℝ) ^ i ≤ γ * 1 := mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ
      _ ≤ 1 / 8 := by linarith
  exact ⟨Real.one_le_exp (mul_nonneg hγ h0),
    exp_le_of_mul_one_sub (by linarith) (by linarith)⟩

/-- The factor of a level below the coarsest one is at most `16 / 15`. -/
theorem exp_slope_succ_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) (i : ℕ) :
    Real.exp (γ * (1 / 2) ^ (i + 1)) ≤ 16 / 15 := by
  have h1 : γ * (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 16 := by
    have h2 := mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ
    have e : γ * (1 / 2 : ℝ) ^ (i + 1) = γ * (1 / 2) ^ i / 2 := by rw [pow_succ]; ring
    rw [e]
    linarith
  exact exp_le_of_mul_one_sub (by linarith) (by linarith)

/-- The product of the factors `exp (3 γ / 2 ^ k)` over the levels stays below `3 / 2`. -/
theorem exp_three_slope_le {γ t : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) (ht : t ≤ 1) :
    Real.exp (3 * γ * t) ≤ 3 / 2 := by
  have h1 : 3 * γ * t ≤ 3 * (1 / 8 : ℝ) := by nlinarith
  have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := exp_le_of_mul_one_sub (by norm_num) (by norm_num)
  have h3 : Real.exp (3 * (1 / 8 : ℝ)) = Real.exp (1 / 8) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp (3 * γ * t) ≤ Real.exp (3 * (1 / 8 : ℝ)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (1 / 8) ^ 3 := h3
    _ ≤ (8 / 7 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
    _ ≤ 3 / 2 := by norm_num

/-- A mask is four conditional steps. -/
theorem shiftSiteByMask_eq_condStep {N : Fin 4 → ℕ} (z : Site4D N) (m : Fin 4 → Bool) :
    shiftSiteByMask z m = condStepSite (condStepSite (condStepSite (condStepSite z 0 (m 0))
      1 (m 1)) 2 (m 2)) 3 (m 3) := by
  funext ν
  unfold shiftSiteByMask fineOffset condStepSite
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;> cases h3 : m 3 <;>
    (fin_cases ν <;> simp [shiftSite4D, boolStep, h0, h1, h2, h3])

/-- A function with the factor `c` across the links has the factor `c ^ 4` across a mask. -/
theorem le_pow_four_mul_shiftSiteByMask {N : Fin 4 → ℕ} (f : Site4D N → ℝ)
    (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ (x : Site4D N) (μ : Fin 4), f x ≤ c * f (shiftSite4D x μ)) (z : Site4D N)
    (m : Fin 4 → Bool) : f z ≤ c ^ 4 * f (shiftSiteByMask z m) := by
  have hc0 : 0 ≤ c := by linarith
  have hs : ∀ (x : Site4D N) (μ : Fin 4) (b : Bool), f x ≤ c * f (condStepSite x μ b) := by
    intro x μ b
    cases b with
    | false =>
      change f x ≤ c * f x
      nlinarith [hf x]
    | true => exact h x μ
  rw [shiftSiteByMask_eq_condStep]
  calc f z ≤ c * f (condStepSite z 0 (m 0)) := hs _ _ _
    _ ≤ c * (c * f (condStepSite (condStepSite z 0 (m 0)) 1 (m 1))) :=
        mul_le_mul_of_nonneg_left (hs _ _ _) hc0
    _ ≤ c * (c * (c * f (condStepSite (condStepSite (condStepSite z 0 (m 0)) 1 (m 1))
        2 (m 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs _ _ _) hc0) hc0
    _ ≤ c * (c * (c * (c * f (condStepSite (condStepSite (condStepSite (condStepSite z 0 (m 0))
        1 (m 1)) 2 (m 2)) 3 (m 3))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hs _ _ _) hc0) hc0) hc0
    _ = c ^ 4 * f (condStepSite (condStepSite (condStepSite (condStepSite z 0 (m 0)) 1 (m 1))
        2 (m 2)) 3 (m 3)) := by ring

/-- The weight of a coarse site against the weights of the next level at the sites of its block
    and at one and two steps from them. -/
theorem weightNear_of_sloped {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {γ : ℝ} (hγ : 0 ≤ γ)
    {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ} (hω : SlopedWeights Nc γ ω) (i : ℕ) :
    WeightNear (ω i) (ω (i + 1)) (Real.exp (3 * (γ * (1 / 2) ^ (i + 1)))) := by
  intro x ξ
  have hg1 : 1 ≤ Real.exp (γ * (1 / 2) ^ (i + 1)) := Real.one_le_exp (by positivity)
  have e3 : Real.exp (3 * (γ * (1 / 2) ^ (i + 1))) = Real.exp (γ * (1 / 2) ^ (i + 1)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e3]
  have hb := hω.coarse i (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ)
  have hf : blk[Nc, i] (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ) = x :=
    fineBlock4D_blockSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x ξ
  rw [hf] at hb
  have hstep := hω.back (i + 1)
  have hpos := hω.pos (i + 1)
  generalize Real.exp (γ * (1 / 2) ^ (i + 1)) = g at hg1 hb hstep ⊢
  have hg0 : 0 ≤ g := by linarith
  have up1 : ∀ a : ℝ, 0 ≤ a → g * a ≤ g ^ 3 * a := fun a ha ↦ by
    refine mul_le_mul_of_nonneg_right ?_ ha
    calc g = g ^ 1 := (pow_one g).symm
      _ ≤ g ^ 3 := pow_le_pow_right₀ hg1 (by norm_num)
  have up2 : ∀ a : ℝ, 0 ≤ a → g * (g * a) ≤ g ^ 3 * a := fun a ha ↦ by
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg1 (by norm_num)) ha
  have h1 : ∀ μ : Fin 4, ω i x ≤ g * (g * ω (i + 1)
      (shiftSite4D (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ) μ)) := fun μ ↦
    hb.trans (mul_le_mul_of_nonneg_left (hstep _ μ) hg0)
  refine ⟨hb.trans (up1 _ (hpos _).le), fun μ ↦ ⟨(h1 μ).trans (up2 _ (hpos _).le), fun ν ↦ ?_⟩⟩
  refine (h1 μ).trans ?_
  calc g * (g * ω (i + 1) (shiftSite4D (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ) μ))
      ≤ g * (g * (g * ω (i + 1) (shiftSite4D (shiftSite4D
          (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ) μ) ν))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstep _ ν) hg0) hg0
    _ = g ^ 3 * ω (i + 1) (shiftSite4D (shiftSite4D
          (blockSite4D (Nf := scaleBox4D (i + 1) Nc) x ξ) μ) ν) := by ring

theorem wNormSq_smul_eq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ) (c : ℝ)
    (h : Link4D M → ℝ) : wNormSq ω (c • h) = c ^ 2 * wNormSq ω h := by
  unfold wNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- The weighted curl form of a field plus a gradient is that of the field. -/
theorem wCurlSq_add_latticeGrad {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (u : Link4D M → ℝ) (g : Site4D M → ℝ) :
    wCurlSq ω (u + latticeGrad4D g) = wCurlSq ω u := by
  unfold wCurlSq
  exact Finset.sum_congr rfl fun P _ ↦ by rw [linPlaqCurl_add_grad_msfc]

/-! ## Section 3. The curls of the potentials of every level -/

/-- **THE POTENTIALS OF A CHAIN AGAINST THE SIXTEEN-OFFSET AVERAGES OF THE FINEST ONE, MODULO
    GRADIENTS, IN WEIGHTED NORMS, AT EVERY LEVEL.** Along
    `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ h i` for `i < J`, with weights of the levels of a
    slope `γ ≤ 1 / 8` and `(aSeq i)⁻² |h i|² ≤ W` in the weight of the level: every level
    `i = J - k` has a field `A` and a function `ψ` of its sites with the weighted curl form of
    `A` at most `exp (3 γ (2⁻ⁱ - 2⁻ᴶ))` times the one of `u J`, and
    `|u i - A - grad ψ|² ≤ 30 (1536 curl (u J) + W)`. -/
theorem exists_split_of_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8)
    {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ} (hω : SlopedWeights Nc γ ω)
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ i, i < J → (aSeq i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤ W) :
    ∀ k i, i + k = J → ∃ (A : Link4D (scaleBox4D i Nc) → ℝ)
      (ψ : Site4D (scaleBox4D i Nc) → ℝ),
      wCurlSq (ω i) A ≤
          Real.exp (3 * γ * ((1 / 2) ^ i - (1 / 2) ^ J)) * wCurlSq (ω J) (u J) ∧
        wNormSq (ω i) (u i - A - latticeGrad4D ψ) ≤
          30 * (1536 * wCurlSq (ω J) (u J) + W) := by
  have hB0 : 0 ≤ wCurlSq (ω J) (u J) := wCurlSq_nonneg _ (fun x ↦ (hω.pos J x).le) _
  intro k
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = J := by simpa using hi
    refine ⟨u i, fun _ ↦ 0, ?_, ?_⟩
    · rw [sub_self, mul_zero, Real.exp_zero, one_mul]
    · have e : u i - u i - latticeGrad4D (fun _ : Site4D (scaleBox4D i Nc) ↦ (0 : ℝ)) =
          (0 : ℝ) • u i := by
        funext ℓ
        change u i ℓ - u i ℓ - ((0 : ℝ) - 0) = 0 * u i ℓ
        ring
      rw [e, wNormSq_smul_eq]
      nlinarith
  | succ k ih =>
    intro i hi
    have hiJ : i < J := by omega
    obtain ⟨A, ψ, hA, hM⟩ := ih (i + 1) (by omega)
    generalize wCurlSq (ω J) (u J) = B at hB0 hA hM ⊢
    have hpos : ∀ x, 0 ≤ ω i x := fun x ↦ (hω.pos i x).le
    have hpos' : ∀ x, 0 ≤ ω (i + 1) x := fun x ↦ (hω.pos (i + 1) x).le
    obtain ⟨φ, hφ⟩ := exists_grad_wNormSq_stapAvg_sub_le (Nc := scaleBox4D i Nc)
      (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1) - A - latticeGrad4D ψ)
    have hs : ∀ (y : Site4D (scaleBox4D i Nc)) (μ : Fin 4),
        ω i ((stepEquiv μ).symm y) ≤ Real.exp (γ * (1 / 2) ^ i) * ω i y := by
      intro y μ
      have h1 := hω.back i ((stepEquiv μ).symm y) μ
      have h2 : shiftSite4D ((stepEquiv μ).symm y) μ = y := (stepEquiv μ).apply_symm_apply y
      rwa [h2] at h1
    have hT1 : wNormSq (ω i) (stapAvg (Nc := scaleBox4D i Nc) (u (i + 1) - A - latticeGrad4D ψ) -
        stapAvg (Nc := scaleBox4D i Nc) (latticeGrad4D φ)) ≤
          8 / 15 * (30 * (1536 * B + W)) := by
      have h1 := hφ (ω i) (fun y ↦ ω i (blk[Nc, i] y)) (Real.exp (γ * (1 / 2) ^ i)) (hω.pos i) hs
        (fun _ ↦ rfl)
      have h2 := wNormSq_le_of_weight_le (fun y ↦ ω i (blk[Nc, i] y)) (ω (i + 1)) (hω.coarse i)
        (u (i + 1) - A - latticeGrad4D ψ)
      have q1 := (exp_slope_le hγ hγ1 i).2
      have q2 := exp_slope_succ_le hγ hγ1 i
      have h3 : wNormSq (fun y ↦ ω i (blk[Nc, i] y)) (u (i + 1) - A - latticeGrad4D ψ) ≤
          16 / 15 * (30 * (1536 * B + W)) :=
        h2.trans (mul_le_mul q2 hM (wNormSq_nonneg _ hpos' _) (by norm_num))
      have hq : 43 / 144 + 25 / 144 * Real.exp (γ * (1 / 2) ^ i) ≤ 1 / 2 := by linarith
      refine h1.trans ((mul_le_mul hq h3 (wNormSq_nonneg _ (fun y ↦ hpos _) _)
        (by norm_num)).trans (le_of_eq (by ring)))
    have hE : Real.exp (3 * (γ * (1 / 2) ^ (i + 1))) *
        Real.exp (3 * γ * ((1 / 2) ^ (i + 1) - (1 / 2) ^ J)) =
          Real.exp (3 * γ * ((1 / 2) ^ i - (1 / 2) ^ J)) := by
      rw [← Real.exp_add]
      congr 1
      rw [pow_succ]
      ring
    have hE1 : Real.exp (3 * γ * ((1 / 2) ^ i - (1 / 2) ^ J)) ≤ 3 / 2 := by
      refine exp_three_slope_le hγ hγ1 ?_
      have h1 := half_pow_le_one i
      have h2 : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
      linarith
    have hA2 : Real.exp (3 * (γ * (1 / 2) ^ (i + 1))) * wCurlSq (ω (i + 1)) A ≤
        Real.exp (3 * γ * ((1 / 2) ^ i - (1 / 2) ^ J)) * B := by
      refine (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, hE]
    have hnear := weightNear_of_sloped hγ hω i
    have hT2 : wNormSq (ω i) (stapAvg (Nc := scaleBox4D i Nc) A -
        allOffsetsAvg (Nc := scaleBox4D i Nc) A) ≤ 1536 * B := by
      have h1 := wNormSq_stapAvg_sub_allOffsetsAvg_le (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (ω i) (ω (i + 1)) hpos hpos'
        (Real.exp_pos _).le hnear A
      have h2 := mul_le_mul_of_nonneg_right hE1 hB0
      linarith
    have hT3 : wNormSq (ω i) ((aSeq i)⁻¹ • h i) ≤ W := by
      rw [wNormSq_smul_eq]
      exact hW i hiJ
    refine ⟨allOffsetsAvg (Nc := scaleBox4D i Nc) A, fun x ↦
      ψ (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) +
        φ (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x),
      (wCurlSq_allOffsetsAvg_le (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) (ω i) (ω (i + 1)) hpos hnear A).trans hA2, ?_⟩
    have hid : u i - allOffsetsAvg (Nc := scaleBox4D i Nc) A -
        latticeGrad4D (fun x : Site4D (scaleBox4D i Nc) ↦
          ψ (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) +
            φ (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x)) =
        (stapAvg (Nc := scaleBox4D i Nc) (u (i + 1) - A - latticeGrad4D ψ) -
          stapAvg (Nc := scaleBox4D i Nc) (latticeGrad4D φ)) +
        ((stapAvg (Nc := scaleBox4D i Nc) A - allOffsetsAvg (Nc := scaleBox4D i Nc) A) +
          (aSeq i)⁻¹ • h i) := by
      rw [stapAvg_sub, stapAvg_sub,
        stapAvg_latticeGrad (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) ψ,
        stapAvg_latticeGrad (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) φ,
        hu i hiJ]
      funext ℓ
      simp only [Pi.sub_apply, Pi.add_apply, latticeGrad4D]
      ring
    rw [hid]
    have h4 := wNormSq_add_le_par (ω i) hpos
      (stapAvg (Nc := scaleBox4D i Nc) (u (i + 1) - A - latticeGrad4D ψ) -
        stapAvg (Nc := scaleBox4D i Nc) (latticeGrad4D φ))
      ((stapAvg (Nc := scaleBox4D i Nc) A - allOffsetsAvg (Nc := scaleBox4D i Nc) A) +
        (aSeq i)⁻¹ • h i) (θ := 1 / 4) (by norm_num)
    have h5 := wNormSq_add_le_par (ω i) hpos
      (stapAvg (Nc := scaleBox4D i Nc) A - allOffsetsAvg (Nc := scaleBox4D i Nc) A)
      ((aSeq i)⁻¹ • h i) (θ := 1) one_pos
    norm_num at h4 h5
    linarith

/-- **THE WEIGHTED CURL FORM OF THE POTENTIAL OF EVERY LEVEL FROM THE ONE OF THE FINEST LEVEL
    AND THE CURRENTS, WITH CONSTANTS FREE OF THE DEPTH.** -/
theorem wCurlSq_level_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8)
    {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ} (hω : SlopedWeights Nc γ ω)
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ i, i < J → (aSeq i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤ W) :
    ∀ i, i ≤ J → wCurlSq (ω i) (u i) ≤ 2600000 * wCurlSq (ω J) (u J) + 1700 * W := by
  intro i hi
  have hB0 : 0 ≤ wCurlSq (ω J) (u J) := wCurlSq_nonneg _ (fun x ↦ (hω.pos J x).le) _
  obtain ⟨A, ψ, hA, hM⟩ := exists_split_of_level Nc hγ hγ1 hω hu hW0 hW (J - i) i (by omega)
  have hpos : ∀ x, 0 ≤ ω i x := fun x ↦ (hω.pos i x).le
  have e : u i = (A + (u i - A - latticeGrad4D ψ)) + latticeGrad4D ψ := by abel
  have h1 : wCurlSq (ω i) (u i) = wCurlSq (ω i) (A + (u i - A - latticeGrad4D ψ)) :=
    (congrArg (wCurlSq (ω i)) e).trans (wCurlSq_add_latticeGrad (ω i) _ ψ)
  have h2 := wCurlSq_add_le (ω i) hpos A (u i - A - latticeGrad4D ψ)
  have hE1 : Real.exp (3 * γ * ((1 / 2) ^ i - (1 / 2) ^ J)) ≤ 3 / 2 := by
    refine exp_three_slope_le hγ hγ1 ?_
    have h1 := half_pow_le_one i
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
    linarith
  have h3 := wCurlSq_le_wNormSq (ω i) hpos (lam := 8 / 7) (by norm_num)
    (fun x μ ↦ (hω.back i x μ).trans
      (mul_le_mul_of_nonneg_right (exp_slope_le hγ hγ1 i).2 (hpos _)))
    (u i - A - latticeGrad4D ψ)
  have h4 := hA.trans (mul_le_mul_of_nonneg_right hE1 hB0)
  rw [h1]
  linarith

/-! ## Section 4. The norms of the potentials in the gauge of the lifts -/

/-- A sequence with a factor `exp (p i)` and a remainder `r i` at each step. -/
theorem le_exp_sum_mul_of_step {m p r : ℕ → ℝ} (hm : 0 ≤ m 0) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ r i) {J : ℕ} (hstep : ∀ i, i < J → m (i + 1) ≤ Real.exp (p i) * m i + r i) :
    ∀ i, i ≤ J → m i ≤ Real.exp (∑ k ∈ Finset.range i, p k) *
      (m 0 + ∑ k ∈ Finset.range i, r k)
  | 0, _ => by simp
  | i + 1, hi => by
      have ih := le_exp_sum_mul_of_step hm hp hr hstep i (Nat.le_of_succ_le hi)
      have h1 := hstep i (Nat.lt_of_succ_le hi)
      have h2 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (p i)).le
      have h3 : 1 ≤ Real.exp (∑ k ∈ Finset.range i, p k + p i) :=
        Real.one_le_exp (add_nonneg (Finset.sum_nonneg fun k _ ↦ hp k) (hp i))
      have h4 := mul_le_mul_of_nonneg_right h3 (hr i)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have e : Real.exp (p i) * (Real.exp (∑ k ∈ Finset.range i, p k) *
          (m 0 + ∑ k ∈ Finset.range i, r k)) =
          Real.exp (∑ k ∈ Finset.range i, p k + p i) * (m 0 + ∑ k ∈ Finset.range i, r k) := by
        rw [Real.exp_add]; ring
      rw [e] at h2
      calc m (i + 1) ≤ Real.exp (p i) * m i + r i := h1
        _ ≤ Real.exp (∑ k ∈ Finset.range i, p k + p i) * (m 0 + ∑ k ∈ Finset.range i, r k) +
            Real.exp (∑ k ∈ Finset.range i, p k + p i) * r i := by linarith
        _ = Real.exp (∑ k ∈ Finset.range i, p k + p i) *
            (m 0 + (∑ k ∈ Finset.range i, r k + r i)) := by ring

/-- One step of the norms: with factors `l1, L ≤ 2`, `1 + t ≤ 2` and `t = 2 ^ (- (i + 1))`. -/
theorem level_step_bound {N' N V C D W l1 L t s : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (h1 : 1 ≤ l1) (h1' : l1 ≤ 2) (hL : 1 ≤ L) (hL' : L ≤ 2) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : s = t ^ 2) (hV : V ≤ (1 + t) * N + (1 + 1 / t) * W) (hC : C ≤ 2 * D + 96 * W)
    (h : N' ≤ l1 * ((1 + t) * (4 * L * V) +
      (1 + 1 / t) * (92416 * (l1 * D) + 100608 * (L * C)))) :
    s * N' ≤ l1 * L * (1 + t) ^ 2 * (4 * s * N) +
      2 * t * (1174528 * D + 38633504 * W) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have ht0 : 0 ≤ 1 + 1 / t := by positivity
  have hst : s * (1 + 1 / t) ≤ 2 * t := by
    rw [hs]
    have e : t ^ 2 * (1 + 1 / t) = t ^ 2 + t := by field_simp
    rw [e]
    nlinarith
  have hl0 : 0 ≤ l1 := by linarith
  have hL0 : 0 ≤ L := by linarith
  have a1 : (1 + t) * (4 * L * V) ≤
      (1 + t) * (4 * L * ((1 + t) * N + (1 + 1 / t) * W)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by linarith)) (by linarith)
  have a2 : L * C ≤ 2 * (2 * D + 96 * W) :=
    (mul_le_mul_of_nonneg_left hC hL0).trans
      (mul_le_mul_of_nonneg_right hL' (by linarith))
  have a3 : l1 * D ≤ 2 * D := mul_le_mul_of_nonneg_right h1' hD
  have a4 : (1 + 1 / t) * (92416 * (l1 * D) + 100608 * (L * C)) ≤
      (1 + 1 / t) * (92416 * (2 * D) + 100608 * (2 * (2 * D + 96 * W))) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0
  have a5 : (1 + t) * (4 * L * ((1 + 1 / t) * W)) ≤ (1 + 1 / t) * (16 * W) := by
    have b1 : (1 + t) * (4 * L) ≤ 16 := by nlinarith
    calc (1 + t) * (4 * L * ((1 + 1 / t) * W)) = (1 + t) * (4 * L) * ((1 + 1 / t) * W) := by ring
      _ ≤ 16 * ((1 + 1 / t) * W) := mul_le_mul_of_nonneg_right b1 (mul_nonneg ht0 hW)
      _ = (1 + 1 / t) * (16 * W) := by ring
  have a6 : N' ≤ l1 * ((1 + t) * (4 * L * ((1 + t) * N)) +
      (1 + 1 / t) * (587264 * D + 19316752 * W)) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hl0)
    have e1 : (1 + t) * (4 * L * ((1 + t) * N + (1 + 1 / t) * W)) =
        (1 + t) * (4 * L * ((1 + t) * N)) + (1 + t) * (4 * L * ((1 + 1 / t) * W)) := by ring
    have e2 : (1 + 1 / t) * (16 * W) +
        (1 + 1 / t) * (92416 * (2 * D) + 100608 * (2 * (2 * D + 96 * W))) =
        (1 + 1 / t) * (587264 * D + 19316752 * W) := by ring
    linarith
  have hR : 0 ≤ 587264 * D + 19316752 * W := by linarith
  have a7 := mul_le_mul_of_nonneg_left a6 hs0.le
  have a8 : l1 * (s * (1 + 1 / t) * (587264 * D + 19316752 * W)) ≤
      2 * (2 * t * (587264 * D + 19316752 * W)) :=
    mul_le_mul h1' (mul_le_mul_of_nonneg_right hst hR)
      (mul_nonneg (mul_nonneg hs0.le ht0) hR) (by norm_num)
  have e3 : s * (l1 * ((1 + t) * (4 * L * ((1 + t) * N)) +
      (1 + 1 / t) * (587264 * D + 19316752 * W))) =
      l1 * L * (1 + t) ^ 2 * (4 * s * N) +
        l1 * (s * (1 + 1 / t) * (587264 * D + 19316752 * W)) := by ring
  have hN' : 0 ≤ N := hN
  linarith

/-- **THE WEIGHTED NORM OF THE POTENTIAL OF EVERY LEVEL IN THE GAUGE OF THE LIFTS, IN THE UNIT
    `4 ^ i` OF THE LEVEL, WITH CONSTANTS FREE OF THE DEPTH.** -/
theorem wNormSq_gaugedPot_level_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ}
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 8) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω)
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    {W D : ℝ} (hW0 : 0 ≤ W) (hW : ∀ i, i < J → (aSeq i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤ W)
    (hD : ∀ i, i ≤ J → wCurlSq (ω i) (u i) ≤ D) :
    ∀ i, i ≤ J → wNormSq (ω i) (gaugedPot Nc u i) ≤
      4 ^ i * (24 * (wNormSq (ω 0) (u 0) + 2400000 * D + 78000000 * W)) := by
  have hD0 : 0 ≤ D := (wCurlSq_nonneg _ (fun x ↦ (hω.pos 0 x).le) _).trans (hD 0 (Nat.zero_le J))
  have hNN : ∀ i, 0 ≤ wNormSq (ω i) (gaugedPot Nc u i) := fun i ↦
    wNormSq_nonneg _ (fun x ↦ (hω.pos i x).le) _
  have hstep : ∀ i, i < J → (1 / 4 : ℝ) ^ (i + 1) * wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1)) ≤
      Real.exp (γ * (1 / 2) ^ (i + 1) + 4 * (γ * (1 / 2) ^ i) + 2 * (1 / 2) ^ (i + 1)) *
        ((1 / 4 : ℝ) ^ i * wNormSq (ω i) (gaugedPot Nc u i)) +
      (1 / 2 : ℝ) ^ i * (1174528 * D + 38633504 * W) := by
    intro i hi
    have hpos : ∀ x, 0 ≤ ω i x := fun x ↦ (hω.pos i x).le
    have q := exp_slope_le hγ hγ1 i
    have q' := exp_slope_le hγ hγ1 (i + 1)
    have hL : (Real.exp (γ * (1 / 2) ^ i)) ^ 4 ≤ 2 :=
      (pow_le_pow_left₀ (Real.exp_pos _).le q.2 4).trans (by norm_num)
    have hL1 : 1 ≤ (Real.exp (γ * (1 / 2) ^ i)) ^ 4 := one_le_pow₀ q.1
    have ht : (0 : ℝ) < (1 / 2) ^ (i + 1) := by positivity
    have hV := wNormSq_sub_smul_le (ω i) hpos (gaugedPot Nc u i) (h i) (aSeq i)⁻¹ ht
    have ht1 : (0 : ℝ) ≤ 1 + 1 / (1 / 2) ^ (i + 1) := by positivity
    have hV' : wNormSq (ω i) (gaugedPot Nc u i - (aSeq i)⁻¹ • h i) ≤
        (1 + (1 / 2 : ℝ) ^ (i + 1)) * wNormSq (ω i) (gaugedPot Nc u i) +
          (1 + 1 / (1 / 2 : ℝ) ^ (i + 1)) * W :=
      hV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW i hi) ht1))
    have hC : wCurlSq (ω i) (u i - (aSeq i)⁻¹ • h i) ≤ 2 * D + 96 * W := by
      have e : u i - (aSeq i)⁻¹ • h i = u i + (-(aSeq i)⁻¹) • h i := by
        rw [neg_smul, sub_eq_add_neg]
      rw [e]
      have c1 := wCurlSq_add_le (ω i) hpos (u i) ((-(aSeq i)⁻¹) • h i)
      have c2 := wCurlSq_le_wNormSq (ω i) hpos (lam := 2) (by norm_num)
        (fun x μ ↦ (hω.back i x μ).trans
          (mul_le_mul_of_nonneg_right (q.2.trans (by norm_num)) (hpos _)))
        ((-(aSeq i)⁻¹) • h i)
      rw [wNormSq_smul_eq, neg_sq] at c2
      have c3 := hW i hi
      have c4 := hD i hi.le
      linarith
    have hmask := le_pow_four_mul_shiftSiteByMask (ω i) hpos q.1 (hω.back i)
    have hmain := wNormSq_gaugedPot_succ_le_of_weights Nc u i (hu i hi) (ω i) hpos hmask
      (ω (i + 1)) (Real.exp_pos _).le (hω.fine i) (hω.coarse i) ht
    have hD1 := hD (i + 1) hi
    have hmain' : wNormSq (ω (i + 1)) (gaugedPot Nc u (i + 1)) ≤
        Real.exp (γ * (1 / 2) ^ (i + 1)) * ((1 + (1 / 2 : ℝ) ^ (i + 1)) *
          (4 * Real.exp (γ * (1 / 2) ^ i) ^ 4 *
            wNormSq (ω i) (gaugedPot Nc u i - (aSeq i)⁻¹ • h i)) +
          (1 + 1 / (1 / 2 : ℝ) ^ (i + 1)) *
            (92416 * (Real.exp (γ * (1 / 2) ^ (i + 1)) * D) +
              100608 * (Real.exp (γ * (1 / 2) ^ i) ^ 4 *
                wCurlSq (ω i) (u i - (aSeq i)⁻¹ • h i)))) := by
      refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht1)
      refine add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hD1 (Real.exp_pos _).le) (by norm_num)) le_rfl
    have es : (1 / 4 : ℝ) ^ (i + 1) = ((1 / 2 : ℝ) ^ (i + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (i + 1) 2, pow_mul]
      norm_num
    have hfin := level_step_bound (hNN i) hD0 hW0 q'.1 (q'.2.trans (by norm_num)) hL1 hL ht
      (half_pow_le_one _) es hV' hC hmain'
    have e4 : 4 * (1 / 4 : ℝ) ^ (i + 1) * wNormSq (ω i) (gaugedPot Nc u i) =
        (1 / 4 : ℝ) ^ i * wNormSq (ω i) (gaugedPot Nc u i) := by rw [pow_succ]; ring
    have e2 : 2 * (1 / 2 : ℝ) ^ (i + 1) = (1 / 2) ^ i := by rw [pow_succ]; ring
    rw [e4, e2] at hfin
    refine hfin.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (by positivity) (hNN i))) le_rfl)
    have e5 : Real.exp (γ * (1 / 2) ^ (i + 1) + 4 * (γ * (1 / 2) ^ i) + 2 * (1 / 2) ^ (i + 1)) =
        Real.exp (γ * (1 / 2) ^ (i + 1)) * Real.exp (γ * (1 / 2) ^ i) ^ 4 *
          Real.exp ((1 / 2) ^ (i + 1)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [e5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (i + 1))]
  intro i hi
  have hp : ∀ i : ℕ, 0 ≤ γ * (1 / 2 : ℝ) ^ (i + 1) + 4 * (γ * (1 / 2) ^ i) +
      2 * (1 / 2) ^ (i + 1) := fun i ↦ by positivity
  have hr : ∀ i : ℕ, 0 ≤ (1 / 2 : ℝ) ^ i * (1174528 * D + 38633504 * W) := fun i ↦ by positivity
  have hrec := le_exp_sum_mul_of_step
    (m := fun i ↦ (1 / 4 : ℝ) ^ i * wNormSq (ω i) (gaugedPot Nc u i))
    (mul_nonneg (by positivity) (hNN 0)) hp hr hstep i hi
  have hgeo := sum_geometric_two_le i
  have hsp : ∑ k ∈ Finset.range i, (γ * (1 / 2 : ℝ) ^ (k + 1) + 4 * (γ * (1 / 2) ^ k) +
      2 * (1 / 2) ^ (k + 1)) ≤ 25 / 8 := by
    have e : ∑ k ∈ Finset.range i, (γ * (1 / 2 : ℝ) ^ (k + 1) + 4 * (γ * (1 / 2) ^ k) +
        2 * (1 / 2) ^ (k + 1)) = (9 / 2 * γ + 1) * ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    rw [e]
    have h0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    calc (9 / 2 * γ + 1) * ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k
        ≤ (9 / 2 * γ + 1) * 2 := mul_le_mul_of_nonneg_left hgeo (by linarith)
      _ ≤ 25 / 8 := by linarith
  have hexp : Real.exp (∑ k ∈ Finset.range i, (γ * (1 / 2 : ℝ) ^ (k + 1) +
      4 * (γ * (1 / 2) ^ k) + 2 * (1 / 2) ^ (k + 1))) ≤ 24 := by
    refine (Real.exp_le_exp.mpr hsp).trans ?_
    have e : Real.exp (25 / 8 : ℝ) = Real.exp 1 ^ 3 * Real.exp (1 / 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := exp_le_of_mul_one_sub (by norm_num) (by norm_num)
    have h3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    rw [e]
    calc Real.exp 1 ^ 3 * Real.exp (1 / 8) ≤ (2.7182818286 : ℝ) ^ 3 * (8 / 7) :=
          mul_le_mul h3 h2 (Real.exp_pos _).le (by norm_num)
      _ ≤ 24 := by norm_num
  have hsr : ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k * (1174528 * D + 38633504 * W) ≤
      2400000 * D + 78000000 * W := by
    rw [← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right hgeo
      (show 0 ≤ 1174528 * D + 38633504 * W by linarith)
    linarith
  have h0 : (1 / 4 : ℝ) ^ 0 * wNormSq (ω 0) (gaugedPot Nc u 0) = wNormSq (ω 0) (u 0) := by
    rw [gaugedPot_zero, pow_zero, one_mul]
  have hN0 : 0 ≤ wNormSq (ω 0) (u 0) := wNormSq_nonneg _ (fun x ↦ (hω.pos 0 x).le) _
  have hr0 : 0 ≤ ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k * (1174528 * D + 38633504 * W) :=
    Finset.sum_nonneg fun k _ ↦ hr k
  have hres : (1 / 4 : ℝ) ^ i * wNormSq (ω i) (gaugedPot Nc u i) ≤
      24 * (wNormSq (ω 0) (u 0) + 2400000 * D + 78000000 * W) := by
    refine hrec.trans ?_
    rw [h0]
    refine mul_le_mul hexp (by linarith) (by linarith) (by norm_num)
  have e4 : (4 : ℝ) ^ i * (1 / 4) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc wNormSq (ω i) (gaugedPot Nc u i) =
        4 ^ i * ((1 / 4 : ℝ) ^ i * wNormSq (ω i) (gaugedPot Nc u i)) := by
        rw [← mul_assoc, e4, one_mul]
    _ ≤ 4 ^ i * (24 * (wNormSq (ω 0) (u 0) + 2400000 * D + 78000000 * W)) :=
        mul_le_mul_of_nonneg_left hres (by positivity)

end

end Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
