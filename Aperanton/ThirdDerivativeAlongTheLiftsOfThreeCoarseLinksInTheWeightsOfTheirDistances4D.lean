/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D
import Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
import Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
/-!
# The third derivative along the lifts of three coarse links, in the weights of their distances

Namespace `Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `GroupField`, `BoundTwo`, `BoundThree`, `rightDers` (root 2688): a gauge-invariant
smooth function of the link fields, a field of the group with its inverse, the local bounds of
the orders two and three at a field, the iterated derivatives along right moves; `FieldSizes`
(root 2766); `LevelChain`, `slopeCap`, `chainConst` (root 2773) and `gaugedPot` (root 2668): a
chain of currents and potentials through the levels of a tower and its potentials in the gauge
of the lifts; `lift_three_sizes`, `link_chain_decay` (root 2775): the sizes and the tail of the
lift of one coarse link; `abs_rightDers_three_le_contract_near` (root 2776).

## What it proves

1. `distPow s z = (1 + |z|) ^ (- s)`, `sum_distPow_le`, `sum_distPow_mul_centredNorm_le`,
   `sum_belowWeight_distPow_le`, `defectSum_distPow_le`: THE POWERS OF THE DISTANCE AS
   WEIGHTS: their sums and first moments are numbers free of the torus, and the defect at a
   site is at most `1536 / n ^ 2 + 1024 r`, `n` the least side and `r` the distance of the
   field from the unit.
2. `tailPair_le`, `tailPair_le_far`: two exponential tails and one power weight against the power of
   the distance of their centres; at a distance at least `D₀` they gain `(3 / L) ^ s` plus an
   exponential of `D₀`. `abs_rightDers_three_le_tails`: the third derivative along three fields with
   exponential tails, with the weights of the distances of the three centres.
3. `TailedLift Nc m A S γ e₀ y`: A LIFT OF THE COARSE LINK `e₀` THROUGH `m` BLOCK STEPS WITH ITS
   SIZES AND ITS TAIL: the square norms of its curls, of its Maxwell current and of itself are at
   most `A`, `A 2 ^ (- m)`, `A 2 ^ m`, and its value at a fine link is at most `2 ^ m S` times an
   exponential of the distance to the corner above `e₀`, of the rate `4 γ` in the unit of the
   coarse box. `tailedLift_gaugedPot`: the lifts through a chain of stapled block steps, with the
   numbers `liftAmp`, `√chainConst`, `liftRate` of the sharpnesses alone.
4. `abs_rightDers_three_lifts_near`, `abs_rightDers_three_lifts_far`,
   `abs_rightDers_three_lifts_le`: THE MAIN TERM OF THE THIRD ORDER AT THE NEXT LEVEL, for any
   three lifts with their sizes and tails. For a function with the bounds `B₂ (1 + d) ^ (-20)` and
   `B₃ (1 + d) ^ (-20) (1 + d') ^ (-20)` at a field within `liftRadius` of the unit, its third
   derivative along the lifts of three coarse links through `m ≥ 12` block steps is at most
   `mainFactor · B₃ + lowOrderFactor · B₂` times the SAME weights of the COARSE distances, and
   `mainFactor` is a number of `A`, `S`, `γ` times `(1 + m) ^ 40 / 2 ^ m`.
5. `fieldLift`, `abs_rightDers_three_fieldLift_le`: the same along the lifts of three coarse fields,
   the shape of the member of the third order of the class of a level;
   `abs_rightDers_three_chainLift_le`: its value for the chain of stapled block steps.

## The row

Root 2776 bounds the third derivative along three fields by their sizes, with no weight of the
distance of the coarse links; root 2775 has the tail of a lift. Here the two are joined into the
weights that the class of a level carries, and the constant of the third order contracts. The
average of the block step enters through `TailedLift` alone.

## The constants at the values the hypotheses force

`mainFactor` is `(nearConst + farConst) (1 + m) ^ 40 / 2 ^ m`. For the chain of stapled block
steps at `amin = 1 / 2`, `amax = 2`: `γ = liftRate` is `1 / (7.2 · 10 ^ 11)`, `A = liftAmp` about
`8.9 · 10 ^ 14`, `nearConst` about `10 ^ 611`, `farConst` about `10 ^ 974`, and `mainFactor` is at
most `1 / 4` from `m = 3713` on (`po_const.cjs` beside the module's text in the working folder).
The power of the weight is fixed before `m`, and `m` once for all levels. AGAINST THE QUANTITY IT
IS COMPARED WITH: the constant of the third order at the next level is `mainFactor · B₃` plus a
multiple of `B₂`, so with `mainFactor ≤ 1 / 4` one constant serves every level. `liftRadius` is a
number of `m` and of the ratio of the sides, free of the sharpness of the coupling and of the
side.

## The controls

`B₃ = 0`: the bound is the second order alone. Three lifts of the same link: the weights are
one and the bound is the near one. The power `20` against the sums: the three sums over the
links cost `L ^ 12` and the three sizes `L ^ 3`, `L = 2 ^ m`; the weight at a coarse distance
gives `L ^ (-16)`.

## The field it works towards

The member `three` of the local bounds of a level (`LevelBounds`, root 2727) at the next
level: its main term (the plan page of the wall, sections 24.80 to 24.83), for the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_range_inv_sq_le`; `one_le_one_add_dist`; `distPow`; `distPow_nonneg`; `distPow_mul_pow`;
`distPow_anti`; `sum_distPow_le`; `sum_distPow_mul_centredNorm_le`; `abs_wrapDef_le_dist`;
`sum_belowWeight_distPow_le`; `defectSum_distPow_le`; `powExpConst`; `powExpConst_pos`;
`one_add_pow_le_exp`; `tailPair_le`; `tailPair_le_far`; `sum_links_exp_le`; `sum_three_mul_eq`;
`abs_rightDers_three_le_tails`; `siteInfDist_le_corner`; `linPlaqCurl_smul_vec`;
`coarseCurlForm_smul_vec`; `maxwellCur_smul_vec`; `linkNormSq_smul_vec`;
`linkNormSq_single_one`; `TailedLift`; `liftSum`; `tailedLift_sizes_smul`;
`tailedLift_norm_smul_le`; `tailedLift_sum_norm_smul_le`; `liftAmp`; `liftRate`; `tower_param`;
`liftRate_pos`; `liftRate_le`; `liftAmp_pos`; `tailedLift_gaugedPot`; `nearConst`; `farConst`;
`lowNumber`; `mainFactor`; `lowOrderFactor`; `liftRadius`; `nearConst_pos`; `farConst_nonneg`;
`liftRadius_pos`; `abs_rightDers_three_lifts_near`; `exp_neg_sixteen_mul_le`;
`abs_rightDers_three_lifts_far`; `abs_rightDers_three_lifts_le`; `rightDer_const_mul_fun`;
`rightDers_sum_smul_slot`; `exists_unit_vec`; `fieldLift`; `lift_eq_sum`;
`abs_rightDers_three_fieldLift_le`; `abs_rightDers_three_chainLift_le`.

## The domain of the statements

Section 1: every four-dimensional torus. Section 2: real numbers. Sections 3 to 7: the boxes
`scaleBox4D m Nc` above a base box with the sides between `n₀ ≥ 1` and `Λ n₀`, every family of
lifts with `0 < A`, `0 ≤ S`, `0 < γ ≤ 1 / 64`; for the chain, `J ≥ m` levels with sharpnesses in
`[amin, amax]`, `amin > 0`; every complete real normed algebra for the values and every
gauge-invariant smooth function on it; directions with values in the space `T₀` through an
isometry from a finite-dimensional inner product space.
-/

set_option autoImplicit false

namespace Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
open Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur curlBack)
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
  (curlTowerConst curlTowerConst_pos)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq_one)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D (gaugedPot)
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
  (torus4D_exp_siteInfDist_sum_le)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
  (wrapDef abs_wrapDef_le wrapDef_eq_zero_of_not_far)
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
  (abs_centredCoord_le_siteInfDist centredNorm_nonneg centredNorm_le_four_mul_siteInfDist
    sum_comp_siteInfDist_le)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D (FieldSizes)

open scoped BigOperators

/-! ## Section 1. The powers of the distance as weights on the torus -/

section PolyWeight

/-- The sum of the squares of the inverses. -/
theorem sum_range_inv_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 + (k : ℝ)) ^ 2)⁻¹ ≤ 2 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 + (k : ℝ)) ^ 2)⁻¹ ≤ 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : ((1 + (n : ℝ)) ^ 2)⁻¹ ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
        have e : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          congr 1
          ring
        rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg h0 h0]
      push_cast
      have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
      rw [e]
      linarith
  have h2 : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith [h n]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
theorem one_le_one_add_dist (z : Site4D N) :
    (1 : ℝ) ≤ 1 + (siteInfDist (0 : Site4D N) z : ℝ) := by
  have h : (0 : ℝ) ≤ (siteInfDist (0 : Site4D N) z : ℝ) := Nat.cast_nonneg _
  linarith

/-- **THE WEIGHT `(1 + |z|) ^ (- s)`** of the displacements, `|z|` the sup distance. -/
def distPow (s : ℕ) (z : Site4D N) : ℝ := ((1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ s)⁻¹

omit [∀ μ, NeZero (N μ)] in
theorem distPow_nonneg (s : ℕ) (z : Site4D N) : 0 ≤ distPow s z :=
  inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_one_add_dist z)) s)

omit [∀ μ, NeZero (N μ)] in
/-- A power of the distance taken off the weight. -/
theorem distPow_mul_pow {s k : ℕ} (hk : k ≤ s) (z : Site4D N) :
    distPow s z * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ k = distPow (s - k) z := by
  have h0 : (0 : ℝ) < 1 + (siteInfDist (0 : Site4D N) z : ℝ) :=
    zero_lt_one.trans_le (one_le_one_add_dist z)
  unfold distPow
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero s h0.ne'), ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero (s - k) h0.ne'), ← pow_add, Nat.add_sub_cancel' hk]

omit [∀ μ, NeZero (N μ)] in
theorem distPow_anti {s k : ℕ} (hk : k ≤ s) (z : Site4D N) : distPow s z ≤ distPow k z :=
  inv_anti₀ (pow_pos (zero_lt_one.trans_le (one_le_one_add_dist z)) k)
    (pow_le_pow_right₀ (one_le_one_add_dist z) hk)

/-- **THE WEIGHT HAS A SUM FREE OF THE TORUS.** -/
theorem sum_distPow_le {s : ℕ} (hs : 6 ≤ s) : ∑ z : Site4D N, distPow s z ≤ 32 := by
  have h1 := sum_comp_siteInfDist_le (N := N) (fun d ↦ ((1 + (d : ℝ)) ^ s)⁻¹)
    (fun d ↦ by positivity) (Finset.univ.sup fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z)
    fun z ↦ Finset.le_sup (f := fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z)
      (Finset.mem_univ z)
  refine h1.trans ?_
  have h2 : ∀ d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((1 + (d : ℝ)) ^ s)⁻¹ ≤
      16 * ((1 + (d : ℝ)) ^ 2)⁻¹ := by
    intro d
    have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h3 : (1 : ℝ) ≤ 1 + (d : ℝ) := by linarith
    have h4 : ((1 + (d : ℝ)) ^ s)⁻¹ ≤ ((1 + (d : ℝ)) ^ 6)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h3 hs)
    have h5 : ((2 * d + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (1 + (d : ℝ))) ^ 4 := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4
      push_cast
      linarith
    calc ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((1 + (d : ℝ)) ^ s)⁻¹
        ≤ (2 * (1 + (d : ℝ))) ^ 4 * ((1 + (d : ℝ)) ^ 6)⁻¹ :=
          mul_le_mul h5 h4 (by positivity) (by positivity)
      _ = 16 * ((1 + (d : ℝ)) ^ 2)⁻¹ := by
          have h6 : (1 + (d : ℝ)) ^ 4 * ((1 + (d : ℝ)) ^ 4)⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          have e : ((1 + (d : ℝ)) ^ 6)⁻¹ = ((1 + (d : ℝ)) ^ 4)⁻¹ * ((1 + (d : ℝ)) ^ 2)⁻¹ := by
            rw [← mul_inv, ← pow_add]
          rw [e]
          calc (2 * (1 + (d : ℝ))) ^ 4 * (((1 + (d : ℝ)) ^ 4)⁻¹ * ((1 + (d : ℝ)) ^ 2)⁻¹)
              = 16 * ((1 + (d : ℝ)) ^ 4 * ((1 + (d : ℝ)) ^ 4)⁻¹) * ((1 + (d : ℝ)) ^ 2)⁻¹ := by
                ring
            _ = 16 * ((1 + (d : ℝ)) ^ 2)⁻¹ := by rw [h6, mul_one]
  refine (Finset.sum_le_sum fun d _ ↦ h2 d).trans ?_
  rw [← Finset.mul_sum]
  have h6 := sum_range_inv_sq_le
    ((Finset.univ.sup fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z) + 1)
  linarith

/-- The first moment of the weight. -/
theorem sum_distPow_mul_centredNorm_le {s : ℕ} (hs : 7 ≤ s) :
    ∑ z : Site4D N, distPow s z * centredNorm z ≤ 128 := by
  have h1 : ∀ z : Site4D N, distPow s z * centredNorm z ≤ 4 * distPow (s - 1) z := by
    intro z
    have h2 := centredNorm_le_four_mul_siteInfDist z
    have h3 := distPow_mul_pow (k := 1) (by omega : 1 ≤ s) z
    rw [pow_one] at h3
    rw [← h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (distPow_nonneg s z)
    have h5 := distPow_nonneg s z
    linarith
  refine (Finset.sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [← Finset.mul_sum]
  have h6 := sum_distPow_le (N := N) (by omega : 6 ≤ s - 1)
  linarith

/-- The defect of one step of a centred coordinate is at most three times one plus the distance,
    and zero below half of the side. -/
theorem abs_wrapDef_le_dist (z : Site4D N) (ν : Fin 4) :
    |wrapDef (z ν)| ≤ 3 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) := by
  have h0 : (0 : ℝ) ≤ (siteInfDist (0 : Site4D N) z : ℝ) := Nat.cast_nonneg _
  have h1 := abs_centredCoord_le_siteInfDist z ν
  have h2 := abs_wrapDef_le (z ν)
  rcases lt_or_ge (N ν) 2 with hN | hN
  · have h3 : ((N ν : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N ν ≤ 1)
    linarith
  · by_cases hfar : ((N ν : ℝ) / 2 - 1 ≤ |centredCoord (z ν)|)
    · linarith
    · rw [wrapDef_eq_zero_of_not_far hN (z ν) hfar, abs_zero]
      linarith

/-- The sum of the weight of the terms of the order below. -/
theorem sum_belowWeight_distPow_le {s : ℕ} (hs : 8 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ e : Link4D N, belowWeight (distPow s) r e ≤ 32768 := by
  have h1 : ∀ (z : Site4D N) (ν : Fin 4),
      belowWeight (distPow s) r (z, ν) ≤ 256 * distPow (s - 2) z := by
    intro z ν
    have h0 : (0 : ℝ) ≤ (siteInfDist (0 : Site4D N) z : ℝ) := Nat.cast_nonneg _
    have h2 := centredNorm_le_four_mul_siteInfDist z
    have h3 := centredNorm_nonneg z
    have h4 := abs_wrapDef_le_dist z ν
    have h5 : r * centredNorm z ≤ centredNorm z := mul_le_of_le_one_left h3 hr1
    have h6 : 1 + centredNorm z + |wrapDef (z ν)| + 2 * (r * centredNorm z) ≤
        16 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) := by linarith
    have h7 : 0 ≤ 1 + centredNorm z + |wrapDef (z ν)| + 2 * (r * centredNorm z) := by
      have h8 := abs_nonneg (wrapDef (z ν))
      have h9 := mul_nonneg hr0 h3
      linarith
    change distPow s z * (1 + centredNorm z + |wrapDef (z ν)| + 2 * (r * centredNorm z)) ^ 2 ≤ _
    calc distPow s z * (1 + centredNorm z + |wrapDef (z ν)| + 2 * (r * centredNorm z)) ^ 2
        ≤ distPow s z * (16 * (1 + (siteInfDist (0 : Site4D N) z : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 2) (distPow_nonneg s z)
      _ = 256 * (distPow s z * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 2) := by ring
      _ = 256 * distPow (s - 2) z := by rw [distPow_mul_pow (by omega)]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun ν _ ↦ h1 z ν).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h6 := sum_distPow_le (N := N) (by omega : 6 ≤ s - 2)
  push_cast
  linarith

/-- **THE DEFECT AT A SITE**: small with the side of the torus and with the distance of the field
    from the unit. -/
theorem defectSum_distPow_le {s : ℕ} (hs : 10 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) {n : ℝ} (hn : 2 ≤ n)
    (hN : ∀ μ, n ≤ N μ) (x : Site4D N) :
    defectSum (distPow s) (fun _ ↦ r) x ≤ 1536 / n ^ 2 + 1024 * r := by
  have hn0 : 0 < n := by linarith
  have h1 : ∀ (z : Site4D N) (ν : Fin 4),
      distPow s z * (|wrapDef (z ν)| + 2 * (r * centredNorm z)) ≤
        12 / n ^ 2 * distPow (s - 3) z + 2 * r * (distPow s z * centredNorm z) := by
    intro z ν
    have h0 : (0 : ℝ) ≤ (siteInfDist (0 : Site4D N) z : ℝ) := Nat.cast_nonneg _
    have hp := distPow_nonneg s z
    have h2 : distPow s z * |wrapDef (z ν)| ≤ 12 / n ^ 2 * distPow (s - 3) z := by
      have hN2 : 2 ≤ N ν := by
        have h3 := hn.trans (hN ν)
        exact_mod_cast h3
      by_cases hfar : ((N ν : ℝ) / 2 - 1 ≤ |centredCoord (z ν)|)
      · have h3 := abs_centredCoord_le_siteInfDist z ν
        have h4 := hN ν
        have h5 : n / 2 ≤ 1 + (siteInfDist (0 : Site4D N) z : ℝ) := by linarith
        have h6 : 1 ≤ 4 / n ^ 2 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 2 := by
          have h7 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) h5 2
          have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 4 / n ^ 2)
          have e : 4 / n ^ 2 * (n / 2) ^ 2 = 1 := by
            calc 4 / n ^ 2 * (n / 2) ^ 2 = n ^ 2 / n ^ 2 := by ring
              _ = 1 := div_self (pow_ne_zero 2 hn0.ne')
          linarith
        have h9 := abs_wrapDef_le_dist z ν
        calc distPow s z * |wrapDef (z ν)|
            ≤ distPow s z * (3 * (1 + (siteInfDist (0 : Site4D N) z : ℝ))) :=
              mul_le_mul_of_nonneg_left h9 hp
          _ ≤ distPow s z * (3 * (1 + (siteInfDist (0 : Site4D N) z : ℝ))) *
              (4 / n ^ 2 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 2) :=
              le_mul_of_one_le_right (by positivity) h6
          _ = 12 / n ^ 2 * (distPow s z * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 3) := by ring
          _ = 12 / n ^ 2 * distPow (s - 3) z := by rw [distPow_mul_pow (by omega)]
      · rw [wrapDef_eq_zero_of_not_far hN2 (z ν) hfar, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (distPow_nonneg _ z)
    rw [mul_add]
    refine add_le_add h2 (le_of_eq (by ring))
  have h2 : defectSum (distPow s) (fun _ ↦ r) x = ∑ z : Site4D N, ∑ ν : Fin 4,
      distPow s z * (|wrapDef (z ν)| + 2 * (r * centredNorm z)) := by
    unfold defectSum
    rw [sum_links_from x, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have e : x + z - x = z := add_sub_cancel_left x z
    simp only [e]
  rw [h2]
  refine (Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun ν _ ↦ h1 z ν).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h6 := mul_le_mul_of_nonneg_left (sum_distPow_le (N := N) (by omega : 6 ≤ s - 3))
    (by positivity : (0 : ℝ) ≤ 12 / n ^ 2)
  have h7 := mul_le_mul_of_nonneg_left (sum_distPow_mul_centredNorm_le (N := N) (by omega : 7 ≤ s))
    (by positivity : (0 : ℝ) ≤ 2 * r)
  have e : 1536 / n ^ 2 = 4 * (12 / n ^ 2 * 32) := by ring
  rw [e]
  push_cast
  linarith

end PolyWeight

/-! ## Section 2. A power against an exponential, and the gain at a distance -/

section Pair

/-- A number that bounds a power by an exponential. -/
def powExpConst (s : ℕ) (γ : ℝ) : ℝ := (s.factorial : ℝ) / γ ^ s * Real.exp γ

theorem powExpConst_pos (s : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < powExpConst s γ := by
  unfold powExpConst
  positivity

theorem one_add_pow_le_exp (s : ℕ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    (1 + x) ^ s ≤ powExpConst s γ * Real.exp (γ * x) := by
  have h1 := Real.pow_div_factorial_le_exp (γ * (1 + x)) (by positivity) s
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hg : 0 < γ ^ s := pow_pos hγ s
  rw [div_le_iff₀ hf, mul_pow] at h1
  have e : Real.exp (γ * (1 + x)) = Real.exp γ * Real.exp (γ * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e] at h1
  unfold powExpConst
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hg]
  linarith

/-- THE PAIR OF TWO TAILS AND ONE WEIGHT, AT EVERY DISTANCE: `a`, `b` the distances of the two fine
    places from their coarse ones, `c` their own distance, in coarse units. -/
theorem tailPair_le {s : ℕ} {γ L a b c D : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hD0 : 0 ≤ D) (hD : D ≤ a + b + c + 1) :
    (1 + D) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤
      2 ^ s * powExpConst s γ ^ 2 := by
  have h1 : 1 + D ≤ 2 * ((1 + a) * (1 + b) * (1 + L * c)) := by
    have h2 : c ≤ L * c := le_mul_of_one_le_left hc hL
    have h3 := mul_nonneg ha hb
    have h4 : 0 ≤ L * c := hc.trans h2
    have h5 := mul_nonneg ha h4
    have h6 := mul_nonneg hb h4
    have h7 := mul_nonneg h3 h4
    nlinarith
  have hA := one_add_pow_le_exp s hγ ha
  have hB := one_add_pow_le_exp s hγ hb
  have hCp : 0 < 1 + L * c := by positivity
  have hKp := powExpConst_pos s hγ
  have h3 : (1 + D) ^ s ≤ 2 ^ s * ((powExpConst s γ * Real.exp (γ * a)) *
      (powExpConst s γ * Real.exp (γ * b)) * (1 + L * c) ^ s) := by
    refine (pow_le_pow_left₀ (by positivity) h1 s).trans ?_
    rw [mul_pow, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul hA hB (by positivity) (by positivity)) (by positivity)) (by positivity)
  have hE : 0 ≤ Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_right h3 hE).trans (le_of_eq ?_)
  have ea : Real.exp (γ * a) * Real.exp (-(γ * a)) = 1 := by rw [← Real.exp_add]; simp
  have eb : Real.exp (γ * b) * Real.exp (-(γ * b)) = 1 := by rw [← Real.exp_add]; simp
  have ec : (1 + L * c) ^ s * ((1 + L * c) ^ s)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero s hCp.ne')
  calc 2 ^ s * (powExpConst s γ * Real.exp (γ * a) * (powExpConst s γ * Real.exp (γ * b)) *
          (1 + L * c) ^ s) *
        (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹)
      = 2 ^ s * powExpConst s γ ^ 2 * (Real.exp (γ * a) * Real.exp (-(γ * a))) *
          (Real.exp (γ * b) * Real.exp (-(γ * b))) *
          ((1 + L * c) ^ s * ((1 + L * c) ^ s)⁻¹) := by ring
    _ = 2 ^ s * powExpConst s γ ^ 2 := by rw [ea, eb, ec]; ring

/-- **THE SAME PAIR AT A LARGE DISTANCE**: a power of the scale `L` and an exponential of the least
    distance `D₀ ≥ 4`. -/
theorem tailPair_le_far {s : ℕ} {γ L a b c D D₀ : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hD₀ : 4 ≤ D₀) (hDD : D₀ ≤ D) (hD : D ≤ a + b + c + 1) :
    (1 + D) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤
      (3 / L) ^ s + powExpConst s (γ / 8) * Real.exp (-(γ / 8 * D₀)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD4 : 4 ≤ D := hD₀.trans hDD
  have hK := powExpConst_pos s (by positivity : 0 < γ / 8)
  have hea : Real.exp (-(γ * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hγ.le ha
    linarith)
  have heb : Real.exp (-(γ * b)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hγ.le hb
    linarith)
  have hCp : 0 < 1 + L * c := by positivity
  rcases le_or_gt (D / 2) c with h | h
  · -- the weight carries half of the distance
    have h1 : (1 + D) * (1 + L * c)⁻¹ ≤ 3 / L := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hCp hL0]
      have h2 := mul_le_mul_of_nonneg_left h hL0.le
      have h3 := mul_nonneg hL0.le (by linarith : 0 ≤ D - 4)
      linarith
    have h2 : (1 + D) ^ s * ((1 + L * c) ^ s)⁻¹ ≤ (3 / L) ^ s := by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 s
    have h3 : Real.exp (-(γ * a)) * Real.exp (-(γ * b)) ≤ 1 :=
      (mul_le_mul hea heb (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))
    calc (1 + D) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹)
        = Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + D) ^ s * ((1 + L * c) ^ s)⁻¹) := by
          ring
      _ ≤ 1 * (3 / L) ^ s := mul_le_mul h3 h2 (by positivity) zero_le_one
      _ ≤ (3 / L) ^ s + powExpConst s (γ / 8) * Real.exp (-(γ / 8 * D₀)) := by
          have h4 : 0 ≤ powExpConst s (γ / 8) * Real.exp (-(γ / 8 * D₀)) := by positivity
          linarith
  · -- the two tails carry a quarter of it
    have h1 : D / 4 ≤ a + b := by linarith
    have h2 : Real.exp (-(γ * a)) * Real.exp (-(γ * b)) ≤
        Real.exp (-(γ / 8 * D)) * Real.exp (-(γ / 8 * D₀)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left h1 hγ.le
      have h4 := mul_le_mul_of_nonneg_left hDD hγ.le
      linarith
    have h3 := one_add_pow_le_exp s (by positivity : 0 < γ / 8) (by linarith : 0 ≤ D)
    have h4 : ((1 + L * c) ^ s)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      have := mul_nonneg hL0.le hc
      linarith
    have e : Real.exp (γ / 8 * D) * Real.exp (-(γ / 8 * D)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc (1 + D) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹)
        ≤ powExpConst s (γ / 8) * Real.exp (γ / 8 * D) *
            (Real.exp (-(γ / 8 * D)) * Real.exp (-(γ / 8 * D₀)) * 1) :=
          mul_le_mul h3 (mul_le_mul h2 h4 (by positivity) (by positivity)) (by positivity)
            (by positivity)
      _ = powExpConst s (γ / 8) * Real.exp (-(γ / 8 * D₀)) *
            (Real.exp (γ / 8 * D) * Real.exp (-(γ / 8 * D))) := by ring
      _ ≤ (3 / L) ^ s + powExpConst s (γ / 8) * Real.exp (-(γ / 8 * D₀)) := by
          rw [e, mul_one]
          have h5 : 0 ≤ (3 / L) ^ s := by positivity
          linarith

end Pair

/-! ## Section 3. The third derivative along three fields with exponential tails -/

section Triple

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sum over the links of an exponential of the distance to a site, in units of `L`. -/
theorem sum_links_exp_le {γ L : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hL : 1 ≤ L) (p : Site4D N) :
    ∑ e : Link4D N, Real.exp (-(γ * ((siteInfDist e.1 p : ℝ) / L))) ≤
      4 * (16 * L / γ) ^ 4 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hg : 0 < γ / L := div_pos hγ hL0
  have h1 := torus4D_exp_siteInfDist_sum_le (Nf := N) hg p
  have hx1 : γ / L / 4 ≤ 1 := by
    have h2 : γ / L ≤ 1 := (div_le_one hL0).mpr (hγ1.trans hL)
    linarith
  have hx0 : 0 < γ / L / 4 := by positivity
  have h3 : γ / L / 4 / 2 ≤ 1 - Real.exp (-(γ / L / 4)) := by
    have h4 := Real.add_one_le_exp (γ / L / 4)
    have h5 : Real.exp (-(γ / L / 4)) ≤ (γ / L / 4 + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h4
    have h6 : (γ / L / 4 + 1)⁻¹ ≤ 1 - γ / L / 4 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    linarith
  have h7 : 2 / (1 - Real.exp (-(γ / L / 4))) ≤ 16 * L / γ := by
    have h8 : 0 < 1 - Real.exp (-(γ / L / 4)) := lt_of_lt_of_le (by positivity) h3
    rw [div_le_iff₀ h8]
    have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * L / γ)
    have e : 16 * L / γ * (γ / L / 4 / 2) = 2 := by
      calc 16 * L / γ * (γ / L / 4 / 2) = 2 * (γ / γ) * (L / L) := by ring
        _ = 2 := by rw [div_self hγ.ne', div_self hL0.ne']; norm_num
    linarith
  have h8 : 0 ≤ 2 / (1 - Real.exp (-(γ / L / 4))) :=
    div_nonneg zero_le_two (le_trans (by positivity) h3)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have h9 : ∑ x : Site4D N, Real.exp (-(γ * ((siteInfDist x p : ℝ) / L))) ≤
      (16 * L / γ) ^ 4 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
      (h1.trans (pow_le_pow_left₀ h8 h7 4))
    rw [siteInfDist_symm x p]
    congr 1
    ring
  push_cast
  linarith

/-- A triple sum of a product of three functions. -/
theorem sum_three_mul_eq {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    ∑ a, ∑ b, ∑ c, x a * (y b * z c) = (∑ a, x a) * ((∑ b, y b) * ∑ c, z c) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **THE THIRD DERIVATIVE ALONG THREE FIELDS WITH EXPONENTIAL TAILS**, with the weights of the
    distances of the three places in units of `L`. FROM the local bound of the third order with the
    weights `(1 + |z|) ^ (- s)` of the fine displacements; fields `W_i` at most
    `T_i exp (- 4 γ |ℓ - p_i| / L)`; numbers `Q₁`, `Q₂` that bound the two pairs as in
    `tailPair_le` or `tailPair_le_far`. -/
theorem abs_rightDers_three_le_tails {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {s : ℕ} {B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1))) {γ L : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hL : 1 ≤ L) {p₁ p₂ p₃ : Site4D N} {W₁ W₂ W₃ : Link4D N → M} (hW₁ : ∀ e, W₁ e ∈ T₀)
    (hW₂ : ∀ e, W₂ e ∈ T₀) (hW₃ : ∀ e, W₃ e ∈ T₀) {T₁ T₂ T₃ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hT₃ : 0 ≤ T₃)
    (h₁ : ∀ e, ‖W₁ e‖ ≤ T₁ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₁ : ℝ) / L))))
    (h₂ : ∀ e, ‖W₂ e‖ ≤ T₂ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₂ : ℝ) / L))))
    (h₃ : ∀ e, ‖W₃ e‖ ≤ T₃ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₃ : ℝ) / L))))
    {D₁ D₂ Q₁ Q₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hq₁ : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D₁ ≤ a + b + c + 1 →
      (1 + D₁) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤ Q₁)
    (hq₂ : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D₂ ≤ a + b + c + 1 →
      (1 + D₂) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤ Q₂)
    (hd₁ : D₁ ≤ (siteInfDist p₃ p₁ : ℝ) / L + 1) (hd₂ : D₂ ≤ (siteInfDist p₃ p₂ : ℝ) / L + 1) :
    (1 + D₁) ^ s * (1 + D₂) ^ s * |rightDers [W₃, W₁, W₂] F U| ≤
      B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * (4 * (16 * L / γ) ^ 4) ^ 3 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hdist : ∀ x y : Site4D N, 0 ≤ (siteInfDist x y : ℝ) / L := fun x y ↦
    div_nonneg (Nat.cast_nonneg _) hL0.le
  -- one weight in coarse units
  have hw : ∀ e e' : Link4D N, distPow s (e'.1 - e.1) =
      ((1 + L * ((siteInfDist e.1 e'.1 : ℝ) / L)) ^ s)⁻¹ := by
    intro e e'
    unfold distPow
    rw [← siteInfDist_eq_zero_sub, mul_div_cancel₀ _ hL0.ne']
  -- the two triangles
  have htri : ∀ (e e' : Link4D N) (p : Site4D N), (siteInfDist p₃ p : ℝ) / L ≤
      (siteInfDist e.1 p₃ : ℝ) / L + (siteInfDist e'.1 p : ℝ) / L +
        (siteInfDist e.1 e'.1 : ℝ) / L := by
    intro e e' p
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have t1 := siteInfDist_triangle p₃ e.1 p
    have t2 := siteInfDist_triangle e.1 e'.1 p
    rw [siteInfDist_symm p₃ e.1] at t1
    exact_mod_cast (by omega : siteInfDist p₃ p ≤
      siteInfDist e.1 p₃ + siteInfDist e'.1 p + siteInfDist e.1 e'.1)
  set X : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₃ : ℝ) / L))) with hX
  set Y : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₁ : ℝ) / L))) with hY
  set Z : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₂ : ℝ) / L))) with hZ
  have hX0 : ∀ e, 0 ≤ X e := fun e ↦ (Real.exp_pos _).le
  have hY0 : ∀ e, 0 ≤ Y e := fun e ↦ (Real.exp_pos _).le
  have hZ0 : ∀ e, 0 ≤ Z e := fun e ↦ (Real.exp_pos _).le
  have hfour : ∀ x : ℝ, Real.exp (-(4 * γ * x)) =
      Real.exp (-(γ * x)) * Real.exp (-(γ * x)) * Real.exp (-(γ * x)) * Real.exp (-(γ * x)) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hle1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(γ * x)) ≤ 1 := fun x hx ↦
    Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hγ.le hx
      linarith)
  have hX1 : ∀ e, X e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have hY1 : ∀ e, Y e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have hZ1 : ∀ e, Z e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have k₃ : ∀ e, ‖W₃ e‖ ≤ T₃ * (X e * X e * X e) := fun e ↦ (h₃ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hX0 e) (hX0 e)) (hX0 e)) (hX1 e)) hT₃)
  have k₁ : ∀ e, ‖W₁ e‖ ≤ T₁ * (Y e * Y e) := fun e ↦ (h₁ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour, mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hY0 e) (hY0 e))
        ((mul_le_mul (hY1 e) (hY1 e) (hY0 e) zero_le_one).trans (le_of_eq (one_mul 1)))) hT₁)
  have k₂ : ∀ e, ‖W₂ e‖ ≤ T₂ * (Z e * Z e) := fun e ↦ (h₂ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour, mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hZ0 e) (hZ0 e))
        ((mul_le_mul (hZ1 e) (hZ1 e) (hZ0 e) zero_le_one).trans (le_of_eq (one_mul 1)))) hT₂)
  -- the two pairs at the links of the three fields
  have g₁ : ∀ e₀ e : Link4D N, (1 + D₁) ^ s * (X e₀ * Y e * distPow s (e.1 - e₀.1)) ≤ Q₁ := by
    intro e₀ e
    rw [hw e₀ e]
    refine hq₁ _ _ _ (hdist _ _) (hdist _ _) (hdist _ _) (hd₁.trans ?_)
    have := htri e₀ e p₁
    linarith
  have g₂ : ∀ e₀ e : Link4D N, (1 + D₂) ^ s * (X e₀ * Z e * distPow s (e.1 - e₀.1)) ≤ Q₂ := by
    intro e₀ e
    rw [hw e₀ e]
    refine hq₂ _ _ _ (hdist _ _) (hdist _ _) (hdist _ _) (hd₂.trans ?_)
    have := htri e₀ e p₂
    linarith
  have hQ₁ : 0 ≤ Q₁ := le_trans (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (hX0 (0, 0)) (hY0 (0, 0))) (distPow_nonneg s _))) (g₁ (0, 0) (0, 0))
  have hQ₂ : 0 ≤ Q₂ := le_trans (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (hX0 (0, 0)) (hZ0 (0, 0))) (distPow_nonneg s _))) (g₂ (0, 0) (0, 0))
  have hP : 0 ≤ (1 + D₁) ^ s * (1 + D₂) ^ s := by positivity
  -- the derivative as a sum over the links of the first field
  have hsum : |rightDers [W₃, W₁, W₂] F U| ≤ ∑ e₀, ‖W₃ e₀‖ *
      sumThree (fun e e' ↦ B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1)))
        (fun e ↦ ‖W₁ e‖) fun e ↦ ‖W₂ e‖ := by
    have e : rightDers [W₃, W₁, W₂] F U = ∑ e₀, rightDers [atLink e₀ (W₃ e₀), W₁, W₂] F U :=
      congrFun (rightDers_expand hF [] [W₁, W₂] W₃) U
    rw [e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e₀ _ ↦ hb3 e₀ (W₃ e₀) (hW₃ e₀) W₁ W₂ hW₁ hW₂)
  have hterm : ∀ e₀ e e' : Link4D N, (1 + D₁) ^ s * (1 + D₂) ^ s * (‖W₃ e₀‖ *
      (B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1)) * (‖W₁ e‖ * ‖W₂ e'‖))) ≤
      B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) := by
    intro e₀ e e'
    have a1 := distPow_nonneg s (e.1 - e₀.1)
    have a2 := distPow_nonneg s (e'.1 - e₀.1)
    have b1 : ‖W₃ e₀‖ * (‖W₁ e‖ * ‖W₂ e'‖) ≤
        T₃ * (X e₀ * X e₀ * X e₀) * (T₁ * (Y e * Y e) * (T₂ * (Z e' * Z e'))) :=
      mul_le_mul (k₃ e₀) (mul_le_mul (k₁ e) (k₂ e') (norm_nonneg _)
        (mul_nonneg hT₁ (mul_nonneg (hY0 e) (hY0 e))))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hT₃ (mul_nonneg (mul_nonneg (hX0 e₀) (hX0 e₀)) (hX0 e₀)))
    have b2 := mul_le_mul (g₁ e₀ e) (g₂ e₀ e') (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hX0 e₀) (hZ0 e')) a2)) hQ₁
    have b3 : 0 ≤ (1 + D₁) ^ s * (1 + D₂) ^ s * (B₃ *
        (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1))) :=
      mul_nonneg hP (mul_nonneg hB₃ (mul_nonneg a1 a2))
    have b4 : 0 ≤ B₃ * (T₃ * (T₁ * T₂)) * (X e₀ * (Y e * Z e')) :=
      mul_nonneg (mul_nonneg hB₃ (mul_nonneg hT₃ (mul_nonneg hT₁ hT₂)))
        (mul_nonneg (hX0 e₀) (mul_nonneg (hY0 e) (hZ0 e')))
    calc (1 + D₁) ^ s * (1 + D₂) ^ s * (‖W₃ e₀‖ *
          (B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1)) * (‖W₁ e‖ * ‖W₂ e'‖)))
        = (1 + D₁) ^ s * (1 + D₂) ^ s * (B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1))) *
            (‖W₃ e₀‖ * (‖W₁ e‖ * ‖W₂ e'‖)) := by ring
      _ ≤ (1 + D₁) ^ s * (1 + D₂) ^ s * (B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1))) *
            (T₃ * (X e₀ * X e₀ * X e₀) * (T₁ * (Y e * Y e) * (T₂ * (Z e' * Z e')))) :=
          mul_le_mul_of_nonneg_left b1 b3
      _ = B₃ * (T₃ * (T₁ * T₂)) * (X e₀ * (Y e * Z e')) *
            ((1 + D₁) ^ s * (X e₀ * Y e * distPow s (e.1 - e₀.1)) *
              ((1 + D₂) ^ s * (X e₀ * Z e' * distPow s (e'.1 - e₀.1)))) := by ring
      _ ≤ B₃ * (T₃ * (T₁ * T₂)) * (X e₀ * (Y e * Z e')) * (Q₁ * Q₂) :=
          mul_le_mul_of_nonneg_left b2 b4
      _ = B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) := by ring
  have hS0 : (0 : ℝ) ≤ 4 * (16 * L / γ) ^ 4 := by positivity
  have hXs := sum_links_exp_le hγ hγ1 hL p₃
  have hYs := sum_links_exp_le hγ hγ1 hL p₁
  have hZs := sum_links_exp_le hγ hγ1 hL p₂
  have hY0s : 0 ≤ ∑ e, Y e := Finset.sum_nonneg fun e _ ↦ hY0 e
  have hZ0s : 0 ≤ ∑ e, Z e := Finset.sum_nonneg fun e _ ↦ hZ0 e
  have hCst : 0 ≤ B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) :=
    mul_nonneg (mul_nonneg hB₃ (mul_nonneg hT₃ (mul_nonneg hT₁ hT₂))) (mul_nonneg hQ₁ hQ₂)
  calc (1 + D₁) ^ s * (1 + D₂) ^ s * |rightDers [W₃, W₁, W₂] F U|
      ≤ (1 + D₁) ^ s * (1 + D₂) ^ s * ∑ e₀, ‖W₃ e₀‖ *
          sumThree (fun e e' ↦ B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1)))
            (fun e ↦ ‖W₁ e‖) (fun e ↦ ‖W₂ e‖) := mul_le_mul_of_nonneg_left hsum hP
    _ = ∑ e₀, ∑ e, ∑ e', (1 + D₁) ^ s * (1 + D₂) ^ s * (‖W₃ e₀‖ *
          (B₃ * (distPow s (e.1 - e₀.1) * distPow s (e'.1 - e₀.1)) * (‖W₁ e‖ * ‖W₂ e'‖))) := by
        unfold sumThree
        simp only [Finset.mul_sum]
    _ ≤ ∑ e₀, ∑ e, ∑ e', B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) :=
        Finset.sum_le_sum fun e₀ _ ↦ Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦
          hterm e₀ e e'
    _ = B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * ((∑ e, X e) * ((∑ e, Y e) * ∑ e, Z e)) := by
        rw [← sum_three_mul_eq]
        simp only [Finset.mul_sum]
    _ ≤ B₃ * (T₃ * (T₁ * T₂)) * (Q₁ * Q₂) * (4 * (16 * L / γ) ^ 4) ^ 3 := by
        refine mul_le_mul_of_nonneg_left ?_ hCst
        calc (∑ e, X e) * ((∑ e, Y e) * ∑ e, Z e)
            ≤ 4 * (16 * L / γ) ^ 4 * (4 * (16 * L / γ) ^ 4 * (4 * (16 * L / γ) ^ 4)) :=
              mul_le_mul hXs (mul_le_mul hYs hZs hZ0s hS0) (mul_nonneg hY0s hZ0s) hS0
          _ = (4 * (16 * L / γ) ^ 4) ^ 3 := by ring

end Triple

/-! ## Section 4. The lift of one coarse link: its sizes, its sum and its tail -/

section Lift

/-- The corners above two coarse sites are, in the unit of the coarsest box, as far as the two
    sites up to one. -/
theorem siteInfDist_le_corner (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (p q : Site4D Nc) (m : ℕ) :
    (siteInfDist p q : ℝ) ≤
      (siteInfDist (cornerSeq Nc p m) (cornerSeq Nc q m) : ℝ) / 2 ^ m + 1 := by
  have hblk : ∀ (p : Site4D Nc) (i : ℕ),
      fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (cornerSeq Nc p (i + 1)) = cornerSeq Nc p i := fun p i ↦
    fineBlock4D_dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
      (cornerSeq Nc p i)
  have h : ∀ m : ℕ, (siteInfDist p q : ℝ) ≤
      (siteInfDist (cornerSeq Nc p m) (cornerSeq Nc q m) : ℝ) / 2 ^ m + (1 - 1 / 2 ^ m) := by
    intro m
    induction m with
    | zero =>
      change (siteInfDist p q : ℝ) ≤ (siteInfDist p q : ℝ) / 2 ^ 0 + (1 - 1 / 2 ^ 0)
      norm_num
    | succ m ih =>
      have h1 := (siteInfDist_block_both Nc m (cornerSeq Nc p (m + 1))
        (cornerSeq Nc q (m + 1))).2
      rw [hblk p m, hblk q m] at h1
      have h2 : 2 * (siteInfDist (cornerSeq Nc p m) (cornerSeq Nc q m) : ℝ) ≤
          siteInfDist (cornerSeq Nc p (m + 1)) (cornerSeq Nc q (m + 1)) + 1 := by
        exact_mod_cast h1
      have hp : (0 : ℝ) < 2 ^ m := by positivity
      have h3 : (siteInfDist (cornerSeq Nc p m) (cornerSeq Nc q m) : ℝ) / 2 ^ m ≤
          ((siteInfDist (cornerSeq Nc p (m + 1)) (cornerSeq Nc q (m + 1)) : ℝ) + 1) /
            2 ^ (m + 1) := by
        rw [pow_succ, div_le_div_iff₀ hp (by positivity)]
        have h4 := mul_le_mul_of_nonneg_right h2 hp.le
        linarith
      have e1 : (1 : ℝ) / 2 ^ m = 2 * (1 / 2 ^ (m + 1)) := by
        rw [pow_succ, ← div_div]
        ring
      rw [add_div] at h3
      linarith
  have h5 : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
  linarith [h m]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Vec

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
theorem linPlaqCurl_smul_vec (y : Link4D N → ℝ) (c : E) (P : Plaquette4D N) :
    linPlaqCurl (fun ℓ ↦ y ℓ • c) P = linPlaqCurl y P • c := by
  unfold linPlaqCurl
  simp only [add_smul, sub_smul]

theorem coarseCurlForm_smul_vec (y : Link4D N → ℝ) (c : E) :
    coarseCurlForm (fun ℓ ↦ y ℓ • c) = ‖c‖ ^ 2 * coarseCurlForm y := by
  unfold coarseCurlForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_smul_vec, norm_smul]
  ring

omit [∀ μ, NeZero (N μ)] in
theorem maxwellCur_smul_vec (y : Link4D N → ℝ) (c : E) :
    maxwellCur (fun ℓ ↦ y ℓ • c) = fun ℓ ↦ maxwellCur y ℓ • c := by
  funext ℓ
  unfold maxwellCur curlBack linOrientedCurl
  simp only [Finset.sum_smul, add_smul, sub_smul]

theorem linkNormSq_smul_vec (y : Link4D N → ℝ) (c : E) :
    linkNormSq (fun ℓ ↦ y ℓ • c) = ‖c‖ ^ 2 * linkNormSq y := by
  unfold linkNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [norm_smul]
  ring

theorem linkNormSq_single_one (e₀ : Link4D N) : linkNormSq (Pi.single e₀ (1 : ℝ)) = 1 :=
  (wNormSq_one _).symm.trans (wNormSq_single (fun _ ↦ 1) e₀)

end Vec

/-- **A LIFT OF ONE COARSE LINK THROUGH `m` BLOCK STEPS WITH ITS SIZES AND ITS TAIL**: a real field
    of the fine links with the square norms of its curls, of its Maxwell current and of itself at
    most `A`, `A 2 ^ (- m)` and `A 2 ^ m`, and at most `2 ^ m S` times an exponential of the
    distance to the corner above the coarse link, with the rate `4 γ` in the unit of the coarse
    box. -/
structure TailedLift (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ) (A S γ : ℝ) (e₀ : Link4D Nc)
    (y : Link4D (scaleBox4D m Nc) → ℝ) : Prop where
  size : FieldSizes y A (A * (1 / 2) ^ m) (A / (1 / 2) ^ m)
  tail : ∀ ℓ, |y ℓ| ≤ 2 ^ m * S *
    Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m)))

/-- The bound of the sum of the values of a lift over the links. -/
def liftSum (S γ : ℝ) (m : ℕ) : ℝ := 2 ^ m * S * (4 * (16 * 2 ^ m / (4 * γ)) ^ 4)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {m : ℕ} {A S γ : ℝ} {e₀ : Link4D Nc}
  {y : Link4D (scaleBox4D m Nc) → ℝ}

/-- The sizes of a lift with a vector of norm at most one. -/
theorem tailedLift_sizes_smul (h : TailedLift Nc m A S γ e₀ y) {c : E} (hc1 : ‖c‖ ≤ 1) :
    FieldSizes (fun ℓ ↦ y ℓ • c) A (A * (1 / 2) ^ m) (A / (1 / 2) ^ m) := by
  have hc2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) hc1
  have key : ∀ {Z b : ℝ}, 0 ≤ Z → Z ≤ b ^ 2 → ‖c‖ ^ 2 * Z ≤ b ^ 2 := by
    intro Z b hZ hb
    calc ‖c‖ ^ 2 * Z ≤ 1 * Z := mul_le_mul_of_nonneg_right hc2 hZ
      _ ≤ b ^ 2 := by
        rw [one_mul]
        exact hb
  refine ⟨h.size.curl_nonneg, h.size.cur_nonneg, h.size.size_nonneg, ?_, ?_, ?_⟩
  · rw [coarseCurlForm_smul_vec]
    refine key ?_ h.size.curl
    unfold coarseCurlForm
    positivity
  · rw [maxwellCur_smul_vec, linkNormSq_smul_vec]
    refine key ?_ h.size.cur
    unfold linkNormSq
    positivity
  · rw [linkNormSq_smul_vec]
    refine key ?_ h.size.size
    unfold linkNormSq
    positivity

omit [InnerProductSpace ℝ E] in
theorem tailedLift_norm_smul_le [NormedSpace ℝ E] (h : TailedLift Nc m A S γ e₀ y) {c : E}
    (hc1 : ‖c‖ ≤ 1) (ℓ : Link4D (scaleBox4D m Nc)) :
    ‖y ℓ • c‖ ≤ 2 ^ m * S *
      Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m))) := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |y ℓ| * ‖c‖ ≤ |y ℓ| * 1 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
    _ ≤ _ := by
        rw [mul_one]
        exact h.tail ℓ

omit [InnerProductSpace ℝ E] in
theorem tailedLift_sum_norm_smul_le [NormedSpace ℝ E] (h : TailedLift Nc m A S γ e₀ y)
    (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {c : E} (hc1 : ‖c‖ ≤ 1) :
    ∑ ℓ, ‖y ℓ • c‖ ≤ liftSum S γ m := by
  refine (Finset.sum_le_sum fun ℓ _ ↦ tailedLift_norm_smul_le h hc1 ℓ).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_links_exp_le (by linarith) (by linarith)
    (one_le_pow₀ one_le_two) (cornerSeq Nc e₀.1 m)) (by positivity)

end Lift

/-! ## Section 5. The lifts of a chain of block steps have their sizes and their tail -/

section ChainLift

/-- The size of the lift of one coarse link through a chain of stapled block steps. -/
def liftAmp (amin amax : ℝ) : ℝ :=
  √(chainConst amin amax) * (1 + (curlTowerConst amin amax (10534 * amax))⁻¹)

/-- A quarter of the rate of the tail of the lift, in the unit of the coarsest box. -/
def liftRate (amin amax : ℝ) : ℝ := slopeCap amin amax / 8

theorem tower_param {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    0 < 10534 * amax ∧ 10533 * amax / (10534 * amax) < 1 := by
  have h : 0 < amax := ha0.trans_le ha
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

theorem liftRate_pos {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    0 < liftRate amin amax := by
  have h := slopeCap_pos ha0 ha
  unfold liftRate
  positivity

theorem liftRate_le {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    liftRate amin amax ≤ 1 / 64 := by
  have h := slopeCap_le ha0 ha
  unfold liftRate
  linarith

theorem liftAmp_pos {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    0 < liftAmp amin amax := by
  obtain ⟨h1, h2⟩ := tower_param ha0 ha
  have h3 := curlTowerConst_pos ha0 h1 h2
  have h4 := Real.sqrt_pos.mpr (chainConst_pos ha0 ha)
  unfold liftAmp
  positivity

/-- **THE LIFT OF ONE COARSE LINK THROUGH `m` STAPLED BLOCK STEPS HAS ITS SIZES AND ITS TAIL**, with
    numbers of the sharpnesses alone, at every depth of the chain below. -/
theorem tailedLift_gaugedPot (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) {m : ℕ} (hm : m ≤ J) {e₀ : Link4D Nc}
    (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) :
    TailedLift Nc m (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) e₀
      (gaugedPot Nc u m) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  obtain ⟨t1, t2⟩ := tower_param ha0 ha01
  obtain ⟨k1, k2, k3⟩ := lift_three_sizes Nc hJ hc ha0 ha t1 t2 hm
  have hX : linkNormSq (u 0) = 1 := by
    rw [hu0]
    exact linkNormSq_single_one (N := Nc) e₀
  rw [hX, mul_one] at k1 k2 k3
  have hC := chainConst_pos ha0 ha01
  have hκ := curlTowerConst_pos ha0 t1 t2
  have hA := liftAmp_pos ha0 ha01
  have hsq : √(chainConst amin amax) ^ 2 = chainConst amin amax := Real.sq_sqrt hC.le
  have hs0 : 0 ≤ √(chainConst amin amax) := Real.sqrt_nonneg _
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hqL : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h4L : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    norm_num
  set κ := curlTowerConst amin amax (10534 * amax) with hκd
  have hAC : √(chainConst amin amax) ≤ liftAmp amin amax :=
    le_mul_of_one_le_right hs0 (by
      have := inv_pos.mpr hκ
      linarith)
  have hAK : √(chainConst amin amax) * κ⁻¹ ≤ liftAmp amin amax :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have hAinv : liftAmp amin amax / (1 / 2) ^ m = liftAmp amin amax * 2 ^ m := by
    rw [div_eq_iff hq.ne', mul_assoc, mul_comm ((2 : ℝ) ^ m), hqL, mul_one]
  refine ⟨⟨hA.le, mul_nonneg hA.le hq.le, div_nonneg hA.le hq.le, ?_, ?_, ?_⟩, fun ℓ ↦ ?_⟩
  · calc coarseCurlForm (gaugedPot Nc u m) ≤ chainConst amin amax := k1
      _ = √(chainConst amin amax) ^ 2 := hsq.symm
      _ ≤ liftAmp amin amax ^ 2 := pow_le_pow_left₀ hs0 hAC 2
  · set Z := linkNormSq (maxwellCur (gaugedPot Nc u m)) with hZ
    have e1 : Z = (κ⁻¹ * (1 / 2) ^ m) ^ 2 * (4 ^ m * (κ ^ 2 * Z)) := by
      rw [h4L]
      calc Z = (κ⁻¹ * κ) ^ 2 * ((1 / 2 : ℝ) ^ m * 2 ^ m) ^ 2 * Z := by
            rw [inv_mul_cancel₀ hκ.ne', hqL]
            ring
        _ = (κ⁻¹ * (1 / 2) ^ m) ^ 2 * (2 ^ m * 2 ^ m * (κ ^ 2 * Z)) := by ring
    rw [e1]
    calc (κ⁻¹ * (1 / 2) ^ m) ^ 2 * (4 ^ m * (κ ^ 2 * Z))
        ≤ (κ⁻¹ * (1 / 2) ^ m) ^ 2 * chainConst amin amax :=
          mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = (κ⁻¹ * (1 / 2) ^ m) ^ 2 * √(chainConst amin amax) ^ 2 := by rw [hsq]
      _ = (√(chainConst amin amax) * κ⁻¹ * (1 / 2) ^ m) ^ 2 := by ring
      _ ≤ (liftAmp amin amax * (1 / 2) ^ m) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs0 (inv_pos.mpr hκ).le) hq.le)
            (mul_le_mul_of_nonneg_right hAK hq.le) 2
  · rw [hAinv]
    calc linkNormSq (gaugedPot Nc u m) ≤ 4 ^ m * chainConst amin amax := k2
      _ = (√(chainConst amin amax) * 2 ^ m) ^ 2 := by
          rw [h4L, mul_pow, hsq]
          ring
      _ ≤ (liftAmp amin amax * 2 ^ m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hAC (by positivity)) 2
  · have h1 := (link_chain_decay Nc hJ hc ha0 ha e₀ hu0 hm ℓ).2
    have e : slopeCap amin amax * (1 / 2) ^ m *
        (siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 =
        4 * liftRate amin amax * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m) := by
      unfold liftRate
      rw [one_div, inv_pow]
      ring
    rwa [e, ← mul_assoc] at h1

end ChainLift

/-! ## Section 6. The main term of the third order at the next level -/

section MainTerm

/-- The number of the triples of coarse links near one another. -/
def nearConst (A γ : ℝ) : ℝ := 3045 * 129 ^ 2 * A ^ 3 * (1 + 128 / γ) ^ 40

/-- The number of the triples of coarse links far from one another. -/
def farConst (S γ : ℝ) : ℝ :=
  S ^ 3 * ((3 ^ 20 + powExpConst 20 (γ / 8)) * (2 ^ 20 * powExpConst 20 γ ^ 2)) *
    (4 * (16 / γ) ^ 4) ^ 3

/-- The number of the second order in the third one, near. -/
def lowNumber (A q Λ : ℝ) : ℝ :=
  21168 * (A ^ 2 * (A / q)) * 32768 + 12 * 32 * (((16 * Λ + 26) * (A / q)) * (3 * (A / q)) ^ 2)

/-- **THE FACTOR OF THE CONSTANT OF THE THIRD ORDER AFTER `m` BLOCK STEPS**: a number of the
    size, of the tail and of the rate of the lifts times `(1 + m) ^ 40 / 2 ^ m`. -/
def mainFactor (A S γ : ℝ) (m : ℕ) : ℝ :=
  (nearConst A γ + farConst S γ) * (1 + m) ^ 40 * (1 / 2) ^ m

/-- The factor of the constant of the second order after `m` block steps. -/
def lowOrderFactor (A γ Λ : ℝ) (m : ℕ) : ℝ :=
  (1 + 128 / γ * m) ^ 40 * lowNumber A ((1 / 2) ^ m) Λ

/-- **THE DISTANCE OF THE FIELD FROM THE UNIT** at which the main term is read after `m` steps. -/
def liftRadius (A S γ Λ : ℝ) (m : ℕ) : ℝ :=
  min ((1 / 2) ^ m / 2048) (A * (1 / 2) ^ m /
    (256 * (4 * (2 * Λ + 3) * √(A / (1 / 2) ^ m * liftSum S γ m) + 1)))

theorem nearConst_pos {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) : 0 < nearConst A γ := by
  unfold nearConst
  positivity

theorem farConst_nonneg {S γ : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) : 0 ≤ farConst S γ := by
  have h3 := powExpConst_pos 20 hγ
  have h4 := powExpConst_pos 20 (by positivity : 0 < γ / 8)
  unfold farConst
  positivity

theorem liftRadius_pos {A Λ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (S γ : ℝ) (m : ℕ) :
    0 < liftRadius A S γ Λ m := by
  unfold liftRadius
  refine lt_min (by positivity) (div_pos (by positivity) ?_)
  have h2 : 0 ≤ 4 * (2 * Λ + 3) * √(A / (1 / 2) ^ m * liftSum S γ m) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

/-- **THREE LIFTS AT ANY DISTANCE FROM ONE ANOTHER**, the bound without the weights: the near bound
    of the main term. -/
theorem abs_rightDers_three_lifts_near [FiniteDimensional ℝ E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hN : ∀ μ, n₀ ≤ Nc μ)
    (hΛ : ∀ μ, (Nc μ : ℝ) ≤ Λ * n₀) {A S γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) {m : ℕ} (hm12 : 12 ≤ m) {e₁ e₂ e₃ : Link4D Nc}
    {y₁ y₂ y₃ : Link4D (scaleBox4D m Nc) → ℝ} (hy₁ : TailedLift Nc m A S γ e₁ y₁)
    (hy₂ : TailedLift Nc m A S γ e₂ y₂) (hy₃ : TailedLift Nc m A S γ e₃ y₃)
    {F : (Link4D (scaleBox4D m Nc) → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D (scaleBox4D m Nc) → M}
    (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤ liftRadius A S γ Λ m) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow 20 (e.1 - e₀.1) * distPow 20 (e'.1 - e₀.1))) {c₁ c₂ c₃ : E}
    (hc₁' : ‖c₁‖ ≤ 1) (hc₂' : ‖c₂‖ ≤ 1) (hc₃' : ‖c₃‖ ≤ 1) :
    |rightDers [fun ℓ ↦ j (y₃ ℓ • c₃), fun ℓ ↦ j (y₁ ℓ • c₁),
        fun ℓ ↦ j (y₂ ℓ • c₂)] F U| ≤
      3045 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃ +
        lowNumber A ((1 / 2) ^ m) Λ * B₂ := by
  have hn00 : 0 < n₀ := by linarith
  have hΛ0 : 0 ≤ Λ := aspect_nonneg hn00 hΛ
  set q : ℝ := (1 / 2) ^ m with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 4096 := by
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 12 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm12
    calc q ≤ (1 / 2) ^ 12 := h1
      _ = 1 / 4096 := by norm_num
  have hqL : q * 2 ^ m = 1 := by
    rw [hq, ← mul_pow]
    norm_num
  have hL0 : (0 : ℝ) < 2 ^ m := by positivity
  have hside : ∀ μ, ((scaleBox4D m Nc μ : ℕ) : ℝ) = 2 ^ m * Nc μ := by
    intro μ
    rw [scaleBox4D_apply]
    push_cast
    ring
  have hNn : ∀ μ, 2 ^ m * n₀ ≤ ((scaleBox4D m Nc μ : ℕ) : ℝ) := by
    intro μ
    rw [hside μ]
    exact mul_le_mul_of_nonneg_left (hN μ) hL0.le
  have hNΛ : ∀ μ, ((scaleBox4D m Nc μ : ℕ) : ℝ) ≤ Λ * (2 ^ m * n₀) := by
    intro μ
    rw [hside μ]
    have h1 := mul_le_mul_of_nonneg_left (hΛ μ) hL0.le
    linarith
  have hqn : 1 ≤ q * (2 ^ m * n₀) := by
    rw [← mul_assoc, hqL, one_mul]
    exact hn₀
  set r := liftRadius A S γ Λ m with hrd
  have hr0 : 0 < r := liftRadius_pos hA hΛ0 S γ m
  have hr1 : r ≤ q / 2048 := min_le_left _ _
  have hr2 : r ≤ A * q / (256 * (4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) + 1)) :=
    min_le_right _ _
  have hdef : ∀ x : Site4D (scaleBox4D m Nc), defectSum (distPow 20) (fun _ ↦ r) x ≤ q := by
    intro x
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ m * n₀ := le_mul_of_one_le_right hL0.le hn₀
    have h3 : (2 : ℝ) ≤ 2 ^ m := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
    refine (defectSum_distPow_le (by norm_num) hr0.le (h3.trans h2) hNn x).trans ?_
    have h4 : 1536 / (2 ^ m * n₀) ^ 2 ≤ 1536 * q ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h5 := pow_le_pow_left₀ hL0.le h2 2
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1536 * q ^ 2)
      have h7 : 1536 * q ^ 2 * (2 ^ m) ^ 2 = 1536 := by
        calc 1536 * q ^ 2 * (2 ^ m) ^ 2 = 1536 * (q * 2 ^ m) ^ 2 := by ring
          _ = 1536 := by rw [hqL]; norm_num
      linarith
    have h5 : 1536 * q ^ 2 ≤ q / 2 := by
      have h6 := mul_le_mul_of_nonneg_left hq1 hq0.le
      linarith [sq q]
    linarith
  have hrq : 8 * r * (4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) + 0) ≤ A * q / 32 := by
    set X := 4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) with hX
    have hX0 : 0 ≤ X := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h1 : 8 * r * (X + 0) ≤ 8 * r * (X + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r * (256 * (X + 1)) ≤ A * q := (le_div_iff₀ (by positivity)).mp hr2
    linarith
  have hz : powNorm 2 (fun x : Site4D (scaleBox4D m Nc) ↦
      ‖(0 : Site4D (scaleBox4D m Nc) → E) x‖) ≤ 0 := by
    have h1 : (fun x : Site4D (scaleBox4D m Nc) ↦ ‖(0 : Site4D (scaleBox4D m Nc) → E) x‖) =
        fun _ ↦ (0 : ℝ) := funext fun x ↦ norm_zero
    rw [h1, powNorm_zero one_le_two]
  have hzero : ∀ Y : Link4D (scaleBox4D m Nc) → E,
      (fun e ↦ j ((Y + latticeGrad4D (0 : Site4D (scaleBox4D m Nc) → E)) e)) =
        fun e ↦ j (Y e) := by
    intro Y
    funext e
    change j (Y e + ((0 : E) - 0)) = j (Y e)
    rw [sub_zero, add_zero]
  have hmain := abs_rightDers_three_le_contract_near hF hU j hj hr hq0
    (hq1.trans (by norm_num)) hqn hNn hNΛ (fun z ↦ distPow_nonneg 20 z) hB₂ hB₃ hq0.le le_rfl hb2
    hb3 hdef (tailedLift_sizes_smul hy₁ hc₁') (tailedLift_sizes_smul hy₂ hc₂')
    (tailedLift_sizes_smul hy₃ hc₃') (tailedLift_sum_norm_smul_le hy₁ hS hγ hγ1 hc₁')
    (tailedLift_sum_norm_smul_le hy₂ hS hγ hγ1 hc₂')
    (tailedLift_sum_norm_smul_le hy₃ hS hγ hγ1 hc₃') hz hz hz hrq
  rw [hzero, hzero, hzero] at hmain
  refine hmain.trans ?_
  have hW := sum_distPow_mul_centredNorm_le (N := scaleBox4D m Nc) (by norm_num : 7 ≤ 20)
  have hW0 : 0 ≤ ∑ z : Site4D (scaleBox4D m Nc), distPow 20 z * centredNorm z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (distPow_nonneg 20 z) (centredNorm_nonneg z)
  have hV := sum_distPow_le (N := scaleBox4D m Nc) (by norm_num : 6 ≤ 20)
  have hB := sum_belowWeight_distPow_le (N := scaleBox4D m Nc) (by norm_num : 8 ≤ 20) hr0.le
    (by linarith : r ≤ 1)
  have hAq : 0 ≤ A / q := by positivity
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hB₂)
  · have h1 : ((∑ z : Site4D (scaleBox4D m Nc), distPow 20 z * centredNorm z) + 1) ^ 2 ≤
        129 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 3045 * ((∑ z : Site4D (scaleBox4D m Nc), distPow 20 z * centredNorm z) + 1) ^ 2 *
          A ^ 3 * q * B₃
        = ((∑ z : Site4D (scaleBox4D m Nc), distPow 20 z * centredNorm z) + 1) ^ 2 *
            (3045 * A ^ 3 * q * B₃) := by ring
      _ ≤ 129 ^ 2 * (3045 * A ^ 3 * q * B₃) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3045 * 129 ^ 2 * A ^ 3 * q * B₃ := by ring
  · unfold lowOrderConst lowNumber
    refine add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) ?_
    rw [mul_zero, mul_zero, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) (by positivity)

/-- An exponential against a power of two. -/
theorem exp_neg_sixteen_mul_le (m : ℕ) : Real.exp (-(16 * (m : ℝ))) ≤ ((1 / 2) ^ m) ^ 16 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have e : Real.exp (-(16 * (m : ℝ))) = Real.exp (-1) ^ (m * 16) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e, ← pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 _

omit [CompleteSpace M] in
/-- **THREE LIFTS OF WHICH ONE IS FAR FROM THE THIRD**: the powers of the scale of the sums are
    paid by the tails and by the weight. -/
theorem abs_rightDers_three_lifts_far {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A S γ : ℝ}
    (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {m : ℕ} (hm1 : 1 ≤ m) {e₁ e₂ e₃ : Link4D Nc}
    {y₁ y₂ y₃ : Link4D (scaleBox4D m Nc) → ℝ} (hy₁ : TailedLift Nc m A S γ e₁ y₁)
    (hy₂ : TailedLift Nc m A S γ e₂ y₂) (hy₃ : TailedLift Nc m A S γ e₃ y₃)
    {F : (Link4D (scaleBox4D m Nc) → M) → ℝ}
    {T₀ : Submodule ℝ M} (hF : ContDiff ℝ ∞ F) {U : Link4D (scaleBox4D m Nc) → M}
    (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀) {B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow 20 (e.1 - e₀.1) * distPow 20 (e'.1 - e₀.1))) {c₁ c₂ c₃ : E}
    (hc₁' : ‖c₁‖ ≤ 1) (hc₂' : ‖c₂‖ ≤ 1) (hc₃' : ‖c₃‖ ≤ 1)
    (hfar : 128 / γ * m ≤ siteInfDist e₃.1 e₁.1 ∨
      128 / γ * m ≤ siteInfDist e₃.1 e₂.1) :
    (1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 * (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20 *
        |rightDers [fun ℓ ↦ j (y₃ ℓ • c₃), fun ℓ ↦ j (y₁ ℓ • c₁),
          fun ℓ ↦ j (y₂ ℓ • c₂)] F U| ≤
      farConst S γ * (1 / 2) ^ m * B₃ := by
  have hL1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hL0 : (0 : ℝ) < 2 ^ m := by positivity
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hq1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqL : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hK := powExpConst_pos 20 hγ
  have hK' := powExpConst_pos 20 (by positivity : 0 < γ / 8)
  set Qc := 2 ^ 20 * powExpConst 20 γ ^ 2 with hQc
  set Qg := (3 / (2 : ℝ) ^ m) ^ 20 +
    powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * (128 / γ * m))) with hQg
  have hQc0 : 0 ≤ Qc := by positivity
  have hQg0 : 0 ≤ Qg := by positivity
  have hD0 : (4 : ℝ) ≤ 128 / γ * m := by
    have h1 : 128 ≤ 128 / γ := by
      rw [le_div_iff₀ hγ]
      linarith
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h3 := mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith
  -- the gain
  have hgain : Qg ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 := by
    have e1 : γ / 8 * (128 / γ * m) = 16 * m := by
      calc γ / 8 * (128 / γ * m) = 16 * m * (γ / γ) := by ring
        _ = 16 * m := by rw [div_self hγ.ne', mul_one]
    have e2 : 3 / (2 : ℝ) ^ m = 3 * (1 / 2) ^ m := by
      rw [div_eq_iff hL0.ne', mul_assoc, mul_comm ((1 / 2 : ℝ) ^ m), hqL, mul_one]
    have h1 : (3 / (2 : ℝ) ^ m) ^ 20 ≤ 3 ^ 20 * ((1 / 2) ^ m) ^ 16 := by
      rw [e2, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by norm_num))
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (exp_neg_sixteen_mul_le m) hK'.le
    rw [hQg, e1, add_mul]
    exact add_le_add h1 h2
  have hcrude : ∀ D : ℝ, 0 ≤ D → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D ≤ a + b + c + 1 →
      (1 + D) ^ 20 * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + 2 ^ m * c) ^ 20)⁻¹) ≤
        Qc := fun D hD a b c h1 h2 h3 h4 ↦ tailPair_le hγ hL1 h1 h2 h3 hD h4
  have hfine : ∀ D : ℝ, 128 / γ * m ≤ D → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      D ≤ a + b + c + 1 → (1 + D) ^ 20 *
        (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + 2 ^ m * c) ^ 20)⁻¹) ≤ Qg :=
    fun D hD a b c h1 h2 h3 h4 ↦ tailPair_le_far hγ hL1 h1 h2 h3 hD0 hD h4
  have hT : 0 ≤ 2 ^ m * S := by positivity
  have hW : ∀ {y : Link4D (scaleBox4D m Nc) → ℝ} {e₀ : Link4D Nc} {c : E},
      TailedLift Nc m A S γ e₀ y → ‖c‖ ≤ 1 → ∀ ℓ, ‖j (y ℓ • c)‖ ≤ 2 ^ m * S *
        Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc e₀.1 m) : ℝ) / 2 ^ m))) := by
    intro y e₀ c hy hc1 ℓ
    rw [j.norm_map]
    exact tailedLift_norm_smul_le hy hc1 ℓ
  have hd₁ := siteInfDist_le_corner Nc e₃.1 e₁.1 m
  have hd₂ := siteInfDist_le_corner Nc e₃.1 e₂.1 m
  have hn₁ : (0 : ℝ) ≤ siteInfDist e₃.1 e₁.1 := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ siteInfDist e₃.1 e₂.1 := Nat.cast_nonneg _
  have hend : B₃ * (2 ^ m * S * (2 ^ m * S * (2 ^ m * S))) * (Qg * Qc) *
      (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3 ≤ farConst S γ * (1 / 2) ^ m * B₃ := by
    have h1 : Qg * Qc ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 * Qc :=
      mul_le_mul_of_nonneg_right hgain hQc0
    have h2 : 0 ≤ B₃ * (2 ^ m * S * (2 ^ m * S * (2 ^ m * S))) :=
      mul_nonneg hB₃ (mul_nonneg hT (mul_nonneg hT hT))
    calc B₃ * (2 ^ m * S * (2 ^ m * S * (2 ^ m * S))) * (Qg * Qc) *
          (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3
        ≤ B₃ * (2 ^ m * S * (2 ^ m * S * (2 ^ m * S))) *
            ((3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 * Qc) *
            (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (by positivity)
      _ = (S ^ 3 * ((3 ^ 20 + powExpConst 20 (γ / 8)) * Qc) * (4 * (16 / γ) ^ 4) ^ 3) *
            ((2 ^ m * (1 / 2) ^ m) ^ 15 * (1 / 2) ^ m) * B₃ := by ring
      _ = farConst S γ * (1 / 2) ^ m * B₃ := by
          rw [hqL, one_pow, one_mul]
          rfl
  rcases hfar with hf | hf
  · refine (abs_rightDers_three_le_tails hF hB₃ hb3 hγ (by linarith) hL1 (fun e ↦ hj _)
      (fun e ↦ hj _) (fun e ↦ hj _) hT hT hT (hW hy₁ hc₁') (hW hy₂ hc₂')
      (hW hy₃ hc₃') hn₁ hn₂ (hfine _ hf) (hcrude _ hn₂) hd₁ hd₂).trans hend
  · refine (abs_rightDers_three_le_tails hF hB₃ hb3 hγ (by linarith) hL1 (fun e ↦ hj _)
      (fun e ↦ hj _) (fun e ↦ hj _) hT hT hT (hW hy₁ hc₁') (hW hy₂ hc₂')
      (hW hy₃ hc₃') hn₁ hn₂ (hcrude _ hn₁) (hfine _ hf) hd₁ hd₂).trans ?_
    rw [mul_comm Qc Qg]
    exact hend

/-- **THE MAIN TERM OF THE THIRD ORDER AT THE NEXT LEVEL, THREE COARSE LINKS.** The third derivative
    of a gauge-invariant function of the fine fields along the lifts of three coarse links through
    `m` block steps, at a field within `liftRadius` of the unit, carries the weights
    `(1 + d) ^ (- 20)` of the coarse distances, with the constant `mainFactor · B₃ +
    lowOrderFactor · B₂`: the constant of the third order is multiplied by a number of the lifts
    times `(1 + m) ^ 40 / 2 ^ m`. -/
theorem abs_rightDers_three_lifts_le [FiniteDimensional ℝ E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hN : ∀ μ, n₀ ≤ Nc μ)
    (hΛ : ∀ μ, (Nc μ : ℝ) ≤ Λ * n₀) {A S γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) {m : ℕ} (hm12 : 12 ≤ m) {e₁ e₂ e₃ : Link4D Nc}
    {y₁ y₂ y₃ : Link4D (scaleBox4D m Nc) → ℝ} (hy₁ : TailedLift Nc m A S γ e₁ y₁)
    (hy₂ : TailedLift Nc m A S γ e₂ y₂) (hy₃ : TailedLift Nc m A S γ e₃ y₃)
    {F : (Link4D (scaleBox4D m Nc) → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D (scaleBox4D m Nc) → M}
    (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤ liftRadius A S γ Λ m) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow 20 (e.1 - e₀.1) * distPow 20 (e'.1 - e₀.1))) {c₁ c₂ c₃ : E}
    (hc₁' : ‖c₁‖ ≤ 1) (hc₂' : ‖c₂‖ ≤ 1) (hc₃' : ‖c₃‖ ≤ 1) :
    |rightDers [fun ℓ ↦ j (y₃ ℓ • c₃), fun ℓ ↦ j (y₁ ℓ • c₁),
        fun ℓ ↦ j (y₂ ℓ • c₂)] F U| ≤
      (mainFactor A S γ m * B₃ + lowOrderFactor A γ Λ m * B₂) *
        (distPow 20 (e₁.1 - e₃.1) * distPow 20 (e₂.1 - e₃.1)) := by
  have hΛ0 : 0 ≤ Λ := aspect_nonneg (by linarith) hΛ
  have hnear := (nearConst_pos hA hγ).le
  have hfarc := farConst_nonneg hS hγ
  have hn₁ : (0 : ℝ) ≤ siteInfDist e₃.1 e₁.1 := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ siteInfDist e₃.1 e₂.1 := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlow : 0 ≤ lowNumber A ((1 / 2) ^ m) Λ := by
    unfold lowNumber
    positivity
  set R := |rightDers [fun ℓ ↦ j (y₃ ℓ • c₃),
    fun ℓ ↦ j (y₁ ℓ • c₁), fun ℓ ↦ j (y₂ ℓ • c₂)] F U| with hRd
  have hR0 : 0 ≤ R := abs_nonneg _
  have hP : 0 < (1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 *
      (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20 := by positivity
  have e : distPow 20 (e₁.1 - e₃.1) * distPow 20 (e₂.1 - e₃.1) =
      ((1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 * (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20)⁻¹ := by
    unfold distPow
    rw [← siteInfDist_eq_zero_sub, ← siteInfDist_eq_zero_sub, mul_inv]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hP, mul_comm R]
  have hpm : (1 : ℝ) ≤ (1 + m) ^ 40 := one_le_pow₀ (by linarith)
  have hsplit : mainFactor A S γ m * B₃ + lowOrderFactor A γ Λ m * B₂ =
      nearConst A γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ +
        farConst S γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ +
        (1 + 128 / γ * m) ^ 40 *
          lowNumber A ((1 / 2) ^ m) Λ * B₂ := by
    unfold mainFactor lowOrderFactor
    ring
  have t1 : 0 ≤ nearConst A γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ := by positivity
  have t2 : 0 ≤ (1 + 128 / γ * m) ^ 40 *
      lowNumber A ((1 / 2) ^ m) Λ * B₂ := by positivity
  rw [hsplit]
  by_cases hf : 128 / γ * m ≤ siteInfDist e₃.1 e₁.1 ∨
      128 / γ * m ≤ siteInfDist e₃.1 e₂.1
  · have h1 := abs_rightDers_three_lifts_far hS hγ hγ1 (by omega) hy₁ hy₂ hy₃ hF.smooth j hj hB₃
      hb3 hc₁' hc₂' hc₃' hf
    refine h1.trans ?_
    have h2 : farConst S γ * (1 / 2) ^ m * B₃ ≤
        farConst S γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ := by
      calc farConst S γ * (1 / 2) ^ m * B₃
          = farConst S γ * (1 / 2) ^ m * B₃ * 1 := (mul_one _).symm
        _ ≤ farConst S γ * (1 / 2) ^ m * B₃ * (1 + m) ^ 40 :=
            mul_le_mul_of_nonneg_left hpm (by positivity)
        _ = farConst S γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ := by ring
    linarith
  · rw [not_or, not_le, not_le] at hf
    have h1 := abs_rightDers_three_lifts_near hn₀ hN hΛ hA hS hγ hγ1 hm12 hy₁ hy₂ hy₃ hF hU j hj hr
      hB₂ hB₃ hb2 hb3 hc₁' hc₂' hc₃'
    have hD : 0 ≤ 128 / γ * (m : ℝ) := by positivity
    have h2 : (1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 * (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20 ≤
        (1 + 128 / γ * m) ^ 40 := by
      calc (1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 * (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20
          ≤ (1 + 128 / γ * m) ^ 20 *
              (1 + 128 / γ * m) ^ 20 :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hf.1]) 20)
              (pow_le_pow_left₀ (by linarith) (by linarith [hf.2]) 20) (by positivity)
              (by positivity)
        _ = (1 + 128 / γ * m) ^ 40 := by rw [← pow_add]
    have h3 : (1 + 128 / γ * (m : ℝ)) ^ 40 ≤
        (1 + 128 / γ) ^ 40 * (1 + m) ^ 40 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 40
      have h4 : 0 ≤ 128 / γ := by positivity
      linarith
    have h5 : 0 ≤ 3045 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃ := by positivity
    have h6 : 0 ≤ lowNumber A ((1 / 2) ^ m) Λ * B₂ := mul_nonneg hlow hB₂
    have t3 : 0 ≤ farConst S γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ := by positivity
    calc (1 + (siteInfDist e₃.1 e₁.1 : ℝ)) ^ 20 * (1 + (siteInfDist e₃.1 e₂.1 : ℝ)) ^ 20 * R
        ≤ (1 + 128 / γ * m) ^ 40 *
            (3045 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃ +
              lowNumber A ((1 / 2) ^ m) Λ * B₂) :=
          mul_le_mul h2 h1 hR0 (by positivity)
      _ = (1 + 128 / γ * m) ^ 40 *
            (3045 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃) +
            (1 + 128 / γ * m) ^ 40 *
              lowNumber A ((1 / 2) ^ m) Λ * B₂ := by ring
      _ ≤ (1 + 128 / γ) ^ 40 * (1 + m) ^ 40 *
            (3045 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃) +
            (1 + 128 / γ * m) ^ 40 *
              lowNumber A ((1 / 2) ^ m) Λ * B₂ := by
          have := mul_le_mul_of_nonneg_right h3 h5
          linarith
      _ = nearConst A γ * (1 + m) ^ 40 * (1 / 2) ^ m * B₃ +
            (1 + 128 / γ * m) ^ 40 *
              lowNumber A ((1 / 2) ^ m) Λ * B₂ := by
          unfold nearConst
          ring
      _ ≤ _ := by linarith

end MainTerm

/-! ## Section 7. The main term along the lifts of three coarse fields -/

section Slots

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem rightDer_const_mul_fun {G : A → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) (X U : A) :
    rightDer X (fun V ↦ c * G V) U = c * rightDer X G U := by
  rw [rightDer_apply, rightDer_apply]
  have h : DifferentiableAt ℝ G U := (hG.differentiable (by simp)).differentiableAt
  rw [fderiv_const_mul h]
  rfl

/-- A direction that is a sum of multiples, at any place of the list of the directions. -/
theorem rightDers_sum_smul_slot {F : A → ℝ} (hF : ContDiff ℝ ∞ F) {ι : Type*} [Fintype ι]
    (l l' : List A) (a : ι → ℝ) (W : ι → A) :
    rightDers (l ++ (∑ i, a i • W i) :: l') F =
      fun U ↦ ∑ i, a i * rightDers (l ++ W i :: l') F U := by
  induction l with
  | nil =>
    funext U
    change rightDer (∑ i, a i • W i) (rightDers l' F) U =
      ∑ i, a i * rightDer (W i) (rightDers l' F) U
    rw [rightDer_sum_dir]
    exact Finset.sum_congr rfl fun i _ ↦ rightDer_smul_dir (a i) (W i) _ U
  | cons X l ih =>
    funext U
    change rightDer X (rightDers (l ++ (∑ i, a i • W i) :: l') F) U =
      ∑ i, a i * rightDer X (rightDers (l ++ W i :: l') F) U
    rw [ih, rightDer_sum_fun Finset.univ
      (fun i ↦ contDiff_const.mul (contDiff_rightDers hF _)) X U]
    exact Finset.sum_congr rfl fun i _ ↦
      rightDer_const_mul_fun (contDiff_rightDers hF _) (a i) X U

end Slots

section Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector as its norm times a vector of norm at most one. -/
theorem exists_unit_vec (c : E) : ∃ c' : E, ‖c'‖ ≤ 1 ∧ c = ‖c‖ • c' := by
  by_cases h : c = 0
  · exact ⟨0, by simp, by simp [h]⟩
  · refine ⟨‖c‖⁻¹ • c, le_of_eq ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- **THE LIFT OF A COARSE FIELD**, `y e` the lift of the coarse link `e`. -/
def fieldLift {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (y : Link4D Nc → Link4D Nf → ℝ)
    (X : Link4D Nc → E) : Link4D Nf → E := fun ℓ ↦ ∑ e, y e ℓ • X e

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- The lift of a coarse field as the sum over its links. -/
theorem lift_eq_sum {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (y : Link4D Nc → Link4D Nf → ℝ)
    (j : E →ₗᵢ[ℝ] M) {X Z : Link4D Nc → E} (h : ∀ e, X e = ‖X e‖ • Z e) :
    (fun ℓ ↦ j (fieldLift y X ℓ)) =
      ∑ e, ‖X e‖ • fun ℓ ↦ j (y e ℓ • Z e) := by
  funext ℓ
  have hs : (∑ e, ‖X e‖ • fun ℓ ↦ j (y e ℓ • Z e)) ℓ =
      ∑ e, ‖X e‖ • j (y e ℓ • Z e) :=
    map_sum (Pi.evalAddMonoidHom (fun _ : Link4D Nf ↦ M) ℓ)
      (fun e ↦ ‖X e‖ • fun ℓ ↦ j (y e ℓ • Z e)) Finset.univ
  rw [hs]
  change j (∑ e, y e ℓ • X e) =
    ∑ e, ‖X e‖ • j (y e ℓ • Z e)
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← j.map_smul, smul_comm, ← h e]

variable [CompleteSpace M]

/-- **THE MAIN TERM OF THE THIRD ORDER AT THE NEXT LEVEL, THREE COARSE FIELDS.** The third
    derivative of a gauge-invariant function of the fine fields along the lifts of three coarse
    fields through `m` block steps is bounded with the weights of the coarse distances: the shape
    of the member of the third order of the class of a level, with the constant of the third order
    multiplied by `mainFactor`, a number of the lifts times `(1 + m) ^ 40 / 2 ^ m`. -/
theorem abs_rightDers_three_fieldLift_le [FiniteDimensional ℝ E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hN : ∀ μ, n₀ ≤ Nc μ)
    (hΛ : ∀ μ, (Nc μ : ℝ) ≤ Λ * n₀) {A S γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) {m : ℕ} (hm12 : 12 ≤ m) {y : Link4D Nc → Link4D (scaleBox4D m Nc) → ℝ}
    (hy : ∀ e, TailedLift Nc m A S γ e (y e)) {F : (Link4D (scaleBox4D m Nc) → M) → ℝ}
    {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D (scaleBox4D m Nc) → M} (hU : GroupField S₀ T₀ U U')
    (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀) (hr : ∀ e, ‖U e - 1‖ ≤ liftRadius A S γ Λ m)
    {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow 20 (e.1 - e₀.1) * distPow 20 (e'.1 - e₀.1))) (X₁ X₂ X₃ : Link4D Nc → E) :
    |rightDers [fun ℓ ↦ j (fieldLift y X₃ ℓ), fun ℓ ↦ j (fieldLift y X₁ ℓ),
        fun ℓ ↦ j (fieldLift y X₂ ℓ)] F U| ≤
      ∑ e₃, ‖X₃ e₃‖ * sumThree (fun e₁ e₂ ↦
        (mainFactor A S γ m * B₃ + lowOrderFactor A γ Λ m * B₂) *
          (distPow 20 (e₁.1 - e₃.1) * distPow 20 (e₂.1 - e₃.1))) (fun e ↦ ‖X₁ e‖)
            fun e ↦ ‖X₂ e‖ := by
  choose Z₁ hZ₁ eZ₁ using fun e ↦ exists_unit_vec (X₁ e)
  choose Z₂ hZ₂ eZ₂ using fun e ↦ exists_unit_vec (X₂ e)
  choose Z₃ hZ₃ eZ₃ using fun e ↦ exists_unit_vec (X₃ e)
  have hs := hF.smooth
  rw [lift_eq_sum y j eZ₁, lift_eq_sum y j eZ₂, lift_eq_sum y j eZ₃]
  set L₁ := ∑ e, ‖X₁ e‖ • fun ℓ ↦ j (y e ℓ • Z₁ e) with hL₁
  set L₂ := ∑ e, ‖X₂ e‖ • fun ℓ ↦ j (y e ℓ • Z₂ e) with hL₂
  have s₃ := congrFun (rightDers_sum_smul_slot hs [] [L₁, L₂] (fun e ↦ ‖X₃ e‖)
    fun e ℓ ↦ j (y e ℓ • Z₃ e)) U
  have s₁ : ∀ e₃ : Link4D Nc, _ := fun e₃ ↦ congrFun (rightDers_sum_smul_slot hs
    [fun ℓ ↦ j (y e₃ ℓ • Z₃ e₃)] [L₂] (fun e ↦ ‖X₁ e‖)
    fun e ℓ ↦ j (y e ℓ • Z₁ e)) U
  have s₂ : ∀ e₃ e₁ : Link4D Nc, _ := fun e₃ e₁ ↦ congrFun (rightDers_sum_smul_slot hs
    [fun ℓ ↦ j (y e₃ ℓ • Z₃ e₃), fun ℓ ↦ j (y e₁ ℓ • Z₁ e₁)]
    [] (fun e ↦ ‖X₂ e‖) fun e ℓ ↦ j (y e ℓ • Z₂ e)) U
  refine (le_of_eq (congrArg abs s₃)).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e₃ _ ↦ ?_))
  rw [abs_mul, abs_norm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (le_of_eq (congrArg abs (s₁ e₃))).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  unfold sumThree
  refine Finset.sum_le_sum fun e₁ _ ↦ ?_
  rw [abs_mul, abs_norm]
  refine (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg abs (s₂ e₃ e₁))).trans
    (Finset.abs_sum_le_sum_abs _ _)) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e₂ _ ↦ ?_
  rw [abs_mul, abs_norm]
  have hmain := abs_rightDers_three_lifts_le hn₀ hN hΛ hA hS hγ hγ1 hm12 (hy e₁) (hy e₂)
    (hy e₃) hF hU j hj hr hB₂ hB₃ hb2 hb3 (hZ₁ e₁) (hZ₂ e₂) (hZ₃ e₃)
  calc ‖X₁ e₁‖ * (‖X₂ e₂‖ * _)
      ≤ ‖X₁ e₁‖ * (‖X₂ e₂‖ * ((mainFactor A S γ m * B₃ + lowOrderFactor A γ Λ m * B₂) *
          (distPow 20 (e₁.1 - e₃.1) * distPow 20 (e₂.1 - e₃.1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

/-- **THE MAIN TERM OF THE THIRD ORDER THROUGH A CHAIN OF STAPLED BLOCK STEPS**, `u e` the
    potentials of the chain above the coarse link `e`, in the gauge of the lifts: the numbers are
    numbers of the sharpnesses alone. -/
theorem abs_rightDers_three_chainLift_le [FiniteDimensional ℝ E] (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hN : ∀ μ, n₀ ≤ Nc μ)
    (hΛ : ∀ μ, (Nc μ : ℝ) ≤ Λ * n₀) {J : ℕ} {aSeq : ℕ → ℝ} {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) {m : ℕ} (hm12 : 12 ≤ m) (hm : m ≤ J)
    {h u : Link4D Nc → ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : ∀ e, LevelChain Nc J aSeq (h e) (u e)) (hu : ∀ e, u e 0 = Pi.single e (1 : ℝ))
    {F : (Link4D (scaleBox4D m Nc) → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D (scaleBox4D m Nc) → M} (hU : GroupField S₀ T₀ U U')
    (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤
      liftRadius (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) Λ m)
    {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      B₃ * (distPow 20 (e.1 - e₀.1) * distPow 20 (e'.1 - e₀.1))) (X₁ X₂ X₃ : Link4D Nc → E) :
    |rightDers [fun ℓ ↦ j (fieldLift (fun e ↦ gaugedPot Nc (u e) m) X₃ ℓ),
        fun ℓ ↦ j (fieldLift (fun e ↦ gaugedPot Nc (u e) m) X₁ ℓ),
        fun ℓ ↦ j (fieldLift (fun e ↦ gaugedPot Nc (u e) m) X₂ ℓ)] F U| ≤
      ∑ e₃, ‖X₃ e₃‖ * sumThree (fun e₁ e₂ ↦
        (mainFactor (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) m * B₃ +
          lowOrderFactor (liftAmp amin amax) (liftRate amin amax) Λ m * B₂) *
          (distPow 20 (e₁.1 - e₃.1) * distPow 20 (e₂.1 - e₃.1))) (fun e ↦ ‖X₁ e‖)
            fun e ↦ ‖X₂ e‖ := by
  have hJ : 1 ≤ J := by omega
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  exact abs_rightDers_three_fieldLift_le hn₀ hN hΛ (liftAmp_pos ha0 ha01) (Real.sqrt_nonneg _)
    (liftRate_pos ha0 ha01) (liftRate_le ha0 ha01) hm12
    (fun e ↦ tailedLift_gaugedPot Nc hJ (hc e) ha0 ha hm (hu e)) hF hU j hj hr hB₂ hB₃ hb2 hb3
    X₁ X₂ X₃

end Fields

end

end Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
