/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D
import Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
import Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D

/-!
# The fluxes of all levels of the sixteen-offset average, and a step that keeps the curl form

Namespace
`Aperanton.FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D`.

## What it binds

`allOffsetsAvg`, `coarseCurlForm`, `linPlaqCurl_allOffsetsAvg_eq`, `norm_sq_avg16_le`,
`sum_blockSite_add` (root 2466): the average of a link field over all sixteen offsets of a block and
the sum of the squared curls; `seqAvg`, `seqAvg_curl_le` (root 2474): this average level after
level, with the constant one; `stapAvg`, `StapContracts` (root 2477): the stapled average and its
contraction up to a gradient, with the constant `17/36` in `stapContracts_real`; `maxwellCur`,
`two_mul_linkNormSq_maxwellCur`, `linkNormSq_eq_gradCurlPlaq` (root 2600): the Maxwell current of a
link field and its squared norm as the sum of the squared first differences of the curls;
`linkNormSq_stapAvg_sub_allOffsetsAvg_le` (root 2601): the distance of the two averages; `plaqDiff`
(root 2602); `sqrt_sum_norm_pow_four_le` (root 2692): the inequality of the fourth powers on a torus
of four dimensions.

## What it holds

1. FOUR VECTORS AT THE CORNERS OF A SQUARE, with the differences along the edges kept
   (`norm_add_four_sq_add_edges_le`), summed over a torus (`sum_site_translate`,
   `sum_norm_sq_sheet_add_le`).
2. THE AVERAGE OVER THE SIXTEEN OFFSETS LOSES A PART OF THE MAXWELL CURRENT:
   `sum_site_curl_allOffsetsAvg_add_le` (one plane), `inPlaneGrad`, `ownDiffSq`,
   `coarseCurlForm_allOffsetsAvg_add_inPlaneGrad_le`, `norm_sum_sq_le_three`,
   `sum_norm_sq_curlBack`, `inPlaneGrad_eq_sum_ownDiffSq`, `linkNormSq_maxwellCur_le_inPlaneGrad`
   and `coarseCurlForm_allOffsetsAvg_add_maxwellCur_le`: for every fine link field `A`

       curl (average of A) + (1/24) |maxwellCur A|² ≤ curl (A) ,

   `curl` the sum of the squared curls; `coarseCurlForm_allOffsetsAvg_add_current_le` for a current
   given by its pairings.
3. ALL LEVELS TOGETHER, for a finest field `z` and its averages level after level, whatever the
   number of the levels is (`coarseCurlForm_nonneg`, `two_pow_le_side`, `sum_quarter_pow_le`):
   `coarseCurlForm_seqAvg_add_currents_le`, `sum_currents_seqAvg_le`: the squared Maxwell currents
   of all levels add up to at most `24 curl (z)`; `sum_planes_sqrt_curl_pow_four_le`,
   `sum_levels_sqrt_curl_pow_four_le`: the roots of the sums of the fourth powers of the curls add
   up to at most `1729 curl (z)`; `sum_levels_curl_cube_le` (with `sum_cube_le_sqrt_mul_sqrt`): THE
   CUBES OF THE CURLS OF ALL LEVELS, OVER ALL PLAQUETTES, ADD UP TO AT MOST `1729 curl (z)^(3/2)`.
4. ONE STEP OF THE STAPLED AVERAGE KEEPS THE COEFFICIENT OF THE CURL FORM
   (`linkNormSq_stapAvg_sub_allOffsetsAvg_le_loss`, `sq_add_three_le`, `linkNormSq_add_three_le`,
   `exists_grad_stapAvg_sub_le`, `exists_split_step`): the energy that the sixteen-offset average
   loses pays, with the constant `6912`, for its distance from the stapled average. So for a fine
   field `A + Z` and any coarse field `Y` there is a splitting `Y = A' + Z'` with

       c curl (A') + κ' |Z'|² ≤ c curl (A) + κ |Z|² + a |Y - stapAvg (A + Z)|² ,
       1 / κ' = 1 / a + b / κ + 6912 / c .

5. A CHAIN OF ANY NUMBER OF STEPS (`chainCompliance`, `chainCompliance_pos`, `chainCompliance_step`,
   `exists_split_of_chain`, `coarseCurlForm_level_le`): the curl form of every level is at most
   `48 (1 / amin + 6912 / c) / (1 - b)` times the energy of the levels before it. For real link
   fields and for fields with values in a Euclidean space (`coarseCurlForm_level_le_real`,
   `coarseCurlForm_level_le_euclidean`) the number is `(1728/19) (1 / amin + 6912 / c)`, with no
   hypothesis on the average.

## From which hypotheses

Each lattice is the double of the next one, the sharpnesses of the steps are at least `amin > 0`.
The statements are linear: link fields with values in a real inner product space, with no smallness
and no gauge.

## The names that this module holds

`norm_add_four_sq_add_edges_le`; `sum_site_translate`; `sum_norm_sq_sheet_add_le`;
`sum_site_curl_allOffsetsAvg_add_le`; `inPlaneGrad`; `ownDiffSq`;
`coarseCurlForm_allOffsetsAvg_add_inPlaneGrad_le`; `norm_sum_sq_le_three`; `sum_norm_sq_curlBack`;
`inPlaneGrad_eq_sum_ownDiffSq`; `linkNormSq_maxwellCur_le_inPlaneGrad`;
`coarseCurlForm_allOffsetsAvg_add_maxwellCur_le`; `coarseCurlForm_allOffsetsAvg_add_current_le`;
`coarseCurlForm_seqAvg_add_currents_le`; `coarseCurlForm_nonneg`; `sum_currents_seqAvg_le`;
`sum_planes_sqrt_curl_pow_four_le`; `two_pow_le_side`; `sum_quarter_pow_le`;
`sum_levels_sqrt_curl_pow_four_le`; `sum_cube_le_sqrt_mul_sqrt`; `sum_levels_curl_cube_le`;
`linkNormSq_stapAvg_sub_allOffsetsAvg_le_loss`; `sq_add_three_le`; `linkNormSq_add_three_le`;
`exists_grad_stapAvg_sub_le`; `exists_split_step`; `chainCompliance`; `chainCompliance_pos`;
`chainCompliance_step`; `exists_split_of_chain`; `coarseCurlForm_level_le`;
`coarseCurlForm_level_le_real`; `coarseCurlForm_level_le_euclidean`.

## The domain of the statement

Every torus of four dimensions with doubled sides, every number of levels, every link field; the
last two statements for real fields and for fields with values in a Euclidean space.

## The proof

2: the curl of the average is the mean over the sixteen offsets of the sums of the four curls of a
sheet. The square of the mean is at most the mean of the squares, and the square of a sum of four
vectors is four times the sum of the squares less the squares of the six differences, of which the
four along the edges are first differences of the curls in their own plane. The Maxwell current at a
link is a sum of three such differences, one for each plane that holds the link. 3: a sum over the
levels that telescopes, then the inequality of the fourth powers at each level, the side of the
level that has `m` levels after it being at least `2 ^ m`. 4: `Y` less the average of `A` and a
gradient is the sum of the step, of the average of `Z` up to a gradient, and of the distance of the
two averages; the square of the sum is taken with the weights `a`, `κ / b`, `c / 6912`. 5: one
number for `1 / κ` serves every level.

## The constants at the values the hypotheses force

`1/24 = (1/8) (1/3)`: an eighth from the four edges out of the sixteen sheets, a third from the
three planes at a link. The best number in the place of `1/24` is `1/16`, computed on the tori with
the coarse sides 2 to 8 (`proofplan_1219/rp/plan_1224/s20a/curl_ratio/RECORD.md`).
`6912 = 288 * 24`; the best number there is computed as `71/1152`, a hundred thousand times smaller,
because root 2601 bounds every difference inside a block by a path of three steps. `1729` is
`2/3 + 72 * 24` rounded up. AGAINST THE QUANTITY THEY ARE DIVIDED BY: 5 is linear in the smallest
sharpness and does not read the largest one. No uniform factor below one stands in 2 in the place of
the current: at the smallest momentum of a torus of the side `N` the average keeps all of the curl
form but a part of the order `N⁻²`.

## The controls

A gradient: both sides of 2 are zero. A field of one direction that reads one other coordinate: one
plane carries the curls, the current of the link is one difference, and the loss is the variance of
the differences over the sheets. If its curl alternates from site to site, the curl of the average
is zero and the squared current is four times the curl form: the forged claim, with the coefficient
one in the place of `1/24`, is false there. The chain with no step: 5 is `curl (X 0)` against
`48 * 6912` times itself or more.

## The row

Root 2474 has 2 without the current. Roots 2486 and 2608 bound the form of `J` block steps from
below at every depth: the first with a constant that reads the ratio of the largest sharpness to a
free number, the second with the coefficient one less a multiple of the current. Here the loss
itself is kept, so the currents of the levels can be summed, and one step stands by itself with the
coefficient of the curl form unchanged. The searches of 2026-12-26 over the library by the names
`gradCurlPlaq`, `maxwellCur`, `coarseCurlForm (allOffsetsAvg` find no statement with the loss.

## The field it works towards

The inequality of the energy of a chain of block steps for fields in the group with the stapled
average (`AUDIT_ONE_STEP_1226.md`, section 6a), the classical part of the cleaning bound of the
weight of a level (`CleanedWeightLe`, root 2860) with numbers free of the level: the errors of the
commutators are of the order of the squares of the fluxes, and by 3 their work against the fluxes,
over all levels, is a number times the power three halves of the energy.
-/

set_option autoImplicit false

namespace Aperanton.FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
open Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
open Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D (sqrt_sum_norm_pow_four_le)

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)

/-! ## Section 1. Four vectors at the corners of a square -/

/-- Four vectors at the corners of a square: the square of the norm of their sum and the squares of
    the four differences along the edges are together at most four times the sum of the squares of
    their norms. What is left over is the squares of the two diagonals. -/
theorem norm_add_four_sq_add_edges_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 + (‖b - a‖ ^ 2 + ‖d - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖d - b‖ ^ 2) ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add_sq_real (a + b + c) d
  have h2 := norm_add_sq_real (a + b) c
  have h3 := norm_add_sq_real a b
  rw [inner_add_left, inner_add_left] at h1
  rw [inner_add_left] at h2
  have e1 := norm_sub_sq_real b a
  have e2 := norm_sub_sq_real d c
  have e3 := norm_sub_sq_real c a
  have e4 := norm_sub_sq_real d b
  have e5 := norm_sub_sq_real d a
  have e6 := norm_sub_sq_real c b
  rw [real_inner_comm] at e1 e2 e3 e4 e5 e6
  linarith [sq_nonneg ‖d - a‖, sq_nonneg ‖c - b‖]

/-- A sum over the sites of a torus does not change when every site is moved by one vector. -/
theorem sum_site_translate {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (g : Site4D N → ℝ)
    (w : Site4D N) : ∑ y : Site4D N, g (y + w) = ∑ y : Site4D N, g y :=
  Equiv.sum_comp (Equiv.addRight w) g

/-- The sums of a function over the corners of all squares with the edges `u` and `v`, with the
    squared differences along the two edges. -/
theorem sum_norm_sq_sheet_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (F : Site4D N → E) (u v : Site4D N) :
    ∑ y : Site4D N, ‖F y + F (y + u) + F (y + v) + F (y + u + v)‖ ^ 2 +
        2 * (∑ y : Site4D N, ‖F (y + u) - F y‖ ^ 2 + ∑ y : Site4D N, ‖F (y + v) - F y‖ ^ 2) ≤
      16 * ∑ y : Site4D N, ‖F y‖ ^ 2 := by
  have hpt : ∀ y : Site4D N, ‖F y + F (y + u) + F (y + v) + F (y + u + v)‖ ^ 2 +
      (‖F (y + u) - F y‖ ^ 2 + ‖F (y + v + u) - F (y + v)‖ ^ 2 + ‖F (y + v) - F y‖ ^ 2 +
        ‖F (y + u + v) - F (y + u)‖ ^ 2) ≤
      4 * (‖F y‖ ^ 2 + ‖F (y + u)‖ ^ 2 + ‖F (y + v)‖ ^ 2 + ‖F (y + u + v)‖ ^ 2) := by
    intro y
    rw [add_right_comm y v u]
    exact norm_add_four_sq_add_edges_le (F y) (F (y + u)) (F (y + v)) (F (y + u + v))
  have hs := Finset.sum_le_sum fun (y : Site4D N)
    (_ : y ∈ (Finset.univ : Finset (Site4D N))) ↦ hpt y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have k1 : ∑ y : Site4D N, ‖F (y + v + u) - F (y + v)‖ ^ 2 =
      ∑ y : Site4D N, ‖F (y + u) - F y‖ ^ 2 :=
    sum_site_translate (fun y : Site4D N ↦ ‖F (y + u) - F y‖ ^ 2) v
  have k2 : ∑ y : Site4D N, ‖F (y + u + v) - F (y + u)‖ ^ 2 =
      ∑ y : Site4D N, ‖F (y + v) - F y‖ ^ 2 :=
    sum_site_translate (fun y : Site4D N ↦ ‖F (y + v) - F y‖ ^ 2) u
  have k3 : ∑ y : Site4D N, ‖F (y + u)‖ ^ 2 = ∑ y : Site4D N, ‖F y‖ ^ 2 :=
    sum_site_translate (fun y : Site4D N ↦ ‖F y‖ ^ 2) u
  have k4 : ∑ y : Site4D N, ‖F (y + v)‖ ^ 2 = ∑ y : Site4D N, ‖F y‖ ^ 2 :=
    sum_site_translate (fun y : Site4D N ↦ ‖F y‖ ^ 2) v
  have k5 : ∑ y : Site4D N, ‖F (y + u + v)‖ ^ 2 = ∑ y : Site4D N, ‖F y‖ ^ 2 := by
    have h := sum_site_translate (fun y : Site4D N ↦ ‖F y‖ ^ 2) (u + v)
    simpa only [← add_assoc] using h
  linarith [hs, k1, k2, k3, k4, k5]

/-! ## Section 2. The average over the sixteen offsets loses a part of the Maxwell current -/

/-- **ONE PLANE.** The squared curls of the average over the sixteen offsets in one plane, and an
    eighth of the squared first differences of the fine curls of the plane along its own two
    directions, are together at most the squared fine curls of the plane. -/
theorem sum_site_curl_allOffsetsAvg_add_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ∑ x : Site4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 +
        (1 / 8 : ℝ) * (∑ y : Site4D Nf, ‖plaqDiff A pq.1.1 pq y‖ ^ 2 +
          ∑ y : Site4D Nf, ‖plaqDiff A pq.1.2 pq y‖ ^ 2) ≤
      ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
  have hpt : ∀ x : Site4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 ≤
      (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D x η, pq) +
          linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq) +
          linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq) +
          linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2 := by
    intro x
    have hJ := norm_sq_avg16_le (fun η : Fin 4 → Bool ↦
      linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq))
    simp only [linPlaqCurl_shiftedDecimation_eq hNf] at hJ
    rw [linPlaqCurl_allOffsetsAvg_eq]
    simp only [linPlaqCurl_shiftedDecimation_eq hNf]
    exact hJ
  have hsh : ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖linPlaqCurl A (blockSite4D x η, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2 =
      ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq) + linPlaqCurl A (y + unitSite pq.1.1, pq) +
        linPlaqCurl A (y + unitSite pq.1.2, pq) +
        linPlaqCurl A (y + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦
      ‖linPlaqCurl A (y, pq) + linPlaqCurl A (y + unitSite pq.1.1, pq) +
        linPlaqCurl A (y + unitSite pq.1.2, pq) +
        linPlaqCurl A (y + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2) 0
    simpa only [add_zero] using h
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
  rw [← Finset.mul_sum, hsh] at hs
  have h : ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq) + linPlaqCurl A (y + unitSite pq.1.1, pq) +
        linPlaqCurl A (y + unitSite pq.1.2, pq) +
        linPlaqCurl A (y + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2 +
        2 * (∑ y : Site4D Nf, ‖plaqDiff A pq.1.1 pq y‖ ^ 2 +
          ∑ y : Site4D Nf, ‖plaqDiff A pq.1.2 pq y‖ ^ 2) ≤
      16 * ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 :=
    sum_norm_sq_sheet_add_le (fun y : Site4D Nf ↦ linPlaqCurl A (y, pq)) (unitSite pq.1.1)
      (unitSite pq.1.2)
  linarith [hs, h]

/-- The squared first differences of the curls of the six planes, each along the two directions of
    its own plane. -/
def inPlaneGrad {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D N → E) : ℝ :=
  ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (∑ y : Site4D N, ‖plaqDiff A pq.1.1 pq y‖ ^ 2 +
    ∑ y : Site4D N, ‖plaqDiff A pq.1.2 pq y‖ ^ 2)

/-- The squared first differences along `k` of the oriented curl of the plane `(ν, k)`. -/
def ownDiffSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D N → E) (ν k : Fin 4) : ℝ :=
  ∑ y : Site4D N, ‖curlDiff A k ν k y‖ ^ 2

/-- The average over the sixteen offsets loses an eighth of the squared first differences of the
    curls along their own planes. -/
theorem coarseCurlForm_allOffsetsAvg_add_inPlaneGrad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (allOffsetsAvg (Nc := Nc) A) + (1 / 8 : ℝ) * inPlaneGrad A ≤
      coarseCurlForm A := by
  have e1 : coarseCurlForm (allOffsetsAvg (Nc := Nc) A) =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ x : Site4D Nc,
        ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 :=
    Fintype.sum_prod_type_right
      (fun P : Plaquette4D Nc ↦ ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P‖ ^ 2)
  have e2 : coarseCurlForm A = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
      ‖linPlaqCurl A (y, pq)‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun P : Plaquette4D Nf ↦ ‖linPlaqCurl A P‖ ^ 2)
  rw [e1, e2, inPlaneGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun pq _ ↦ sum_site_curl_allOffsetsAvg_add_le hNf A pq

/-- Four vectors of which one is zero: the square of the norm of the sum is at most three times the
    sum of the squares of the norms. -/
theorem norm_sum_sq_le_three {E : Type*} [SeminormedAddCommGroup E] (f : Fin 4 → E) (ν : Fin 4)
    (h : f ν = 0) : ‖∑ k : Fin 4, f k‖ ^ 2 ≤ 3 * ∑ k : Fin 4, ‖f k‖ ^ 2 := by
  have e : ∑ k : Fin 4, f k = ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase ν, f k :=
    (Finset.sum_erase Finset.univ h).symm
  have hc : ((Finset.univ : Finset (Fin 4)).erase ν).card = 3 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ ν)]
  have h1 : ‖∑ k : Fin 4, f k‖ ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase ν, ‖f k‖ := by
    rw [e]
    exact norm_sum_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)).erase ν)
    (f := fun k : Fin 4 ↦ ‖f k‖)
  rw [hc, Nat.cast_ofNat] at h3
  have h4 : ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase ν, ‖f k‖ ^ 2 ≤ ∑ k : Fin 4, ‖f k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ν Finset.univ)
      (fun _ _ _ ↦ sq_nonneg _)
  linarith [h2, h3, h4]

/-- The differences one step back of the curl of a plane along one of its directions have the same
    sum of squares as the differences one step forward. -/
theorem sum_norm_sq_curlBack {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) (ν k : Fin 4) :
    ∑ y : Site4D N, ‖curlBack A ν k y‖ ^ 2 = ownDiffSq A ν k := by
  have h : ∑ y : Site4D N, ‖curlBack A ν k (y + unitSite k)‖ ^ 2 =
      ∑ y : Site4D N, ‖curlBack A ν k y‖ ^ 2 :=
    sum_site_translate (fun y : Site4D N ↦ ‖curlBack A ν k y‖ ^ 2) (unitSite k)
  rw [← h]
  unfold ownDiffSq
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold curlBack curlDiff
  rw [add_sub_cancel_right]

/-- The part along the planes, read on the ordered pairs of directions. -/
theorem inPlaneGrad_eq_sum_ownDiffSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    inPlaneGrad A = ∑ ν : Fin 4, ∑ k : Fin 4, ownDiffSq A ν k := by
  have hdiag : ∀ a : Fin 4, ownDiffSq A a a = 0 := by
    intro a
    unfold ownDiffSq
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [curlDiff_self, norm_zero, zero_pow two_ne_zero]
  have hp := sum_planes_eq_half_sum_pairs (fun a b ↦ ownDiffSq A a b + ownDiffSq A b a)
    (fun a b ↦ add_comm _ _) (fun a ↦ by
      rw [hdiag a, add_zero])
  have hq : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D N, ‖plaqDiff A pq.1.1 pq y‖ ^ 2 +
        ∑ y : Site4D N, ‖plaqDiff A pq.1.2 pq y‖ ^ 2) =
      ownDiffSq A pq.1.1 pq.1.2 + ownDiffSq A pq.1.2 pq.1.1 := by
    intro pq
    have e1 : ∑ y : Site4D N, ‖plaqDiff A pq.1.2 pq y‖ ^ 2 = ownDiffSq A pq.1.1 pq.1.2 := rfl
    have e2 : ∑ y : Site4D N, ‖plaqDiff A pq.1.1 pq y‖ ^ 2 = ownDiffSq A pq.1.2 pq.1.1 := by
      unfold ownDiffSq
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [curlDiff_swap A pq.1.1 pq.1.1 pq.1.2 y, norm_neg]
      rfl
    rw [e1, e2, add_comm]
  have hc : ∑ a : Fin 4, ∑ b : Fin 4, ownDiffSq A b a =
      ∑ a : Fin 4, ∑ b : Fin 4, ownDiffSq A a b := Finset.sum_comm
  have e : inPlaneGrad A = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
      (ownDiffSq A a b + ownDiffSq A b a) := by
    unfold inPlaneGrad
    rw [Finset.sum_congr rfl fun pq _ ↦ hq pq]
    exact hp
  rw [e]
  simp only [Finset.sum_add_distrib]
  rw [hc]
  ring

/-- The squared norm of the Maxwell current is at most three times the part of the squared first
    differences of the curls along their own planes: the current of a link has one such difference
    for each of the three planes that hold it. -/
theorem linkNormSq_maxwellCur_le_inPlaneGrad {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    linkNormSq (maxwellCur A) ≤ 3 * inPlaneGrad A := by
  have h1 : linkNormSq (maxwellCur A) =
      ∑ ν : Fin 4, ∑ y : Site4D N, ‖∑ k : Fin 4, curlBack A ν k y‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun ℓ : Link4D N ↦ ‖maxwellCur A ℓ‖ ^ 2)
  have h2 : ∀ ν : Fin 4, ∑ y : Site4D N, ‖∑ k : Fin 4, curlBack A ν k y‖ ^ 2 ≤
      3 * ∑ k : Fin 4, ownDiffSq A ν k := by
    intro ν
    have hz : ∀ y : Site4D N, curlBack A ν ν y = 0 := by
      intro y
      unfold curlBack
      rw [linOrientedCurl_self, linOrientedCurl_self, sub_zero]
    calc ∑ y : Site4D N, ‖∑ k : Fin 4, curlBack A ν k y‖ ^ 2
        ≤ ∑ y : Site4D N, 3 * ∑ k : Fin 4, ‖curlBack A ν k y‖ ^ 2 :=
          Finset.sum_le_sum fun y _ ↦
            norm_sum_sq_le_three (fun k : Fin 4 ↦ curlBack A ν k y) ν (hz y)
      _ = 3 * ∑ k : Fin 4, ∑ y : Site4D N, ‖curlBack A ν k y‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 3 * ∑ k : Fin 4, ownDiffSq A ν k := by
          rw [Finset.sum_congr rfl fun k _ ↦ sum_norm_sq_curlBack A ν k]
  rw [h1, inPlaneGrad_eq_sum_ownDiffSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun ν _ ↦ h2 ν

/-- **THE AVERAGE OVER THE SIXTEEN OFFSETS LOSES A PART OF THE MAXWELL CURRENT.** The curl form of
    the average and a twenty-fourth of the squared norm of the Maxwell current of the fine field
    are together at most the curl form of the fine field. -/
theorem coarseCurlForm_allOffsetsAvg_add_maxwellCur_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (allOffsetsAvg (Nc := Nc) A) + (1 / 24 : ℝ) * linkNormSq (maxwellCur A) ≤
      coarseCurlForm A := by
  linarith [coarseCurlForm_allOffsetsAvg_add_inPlaneGrad_le hNf A,
    linkNormSq_maxwellCur_le_inPlaneGrad A]

/-- The same for a current that pairs with every link field as the curls of the field do. -/
theorem coarseCurlForm_allOffsetsAvg_add_current_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h A : Link4D Nf → E}
    (hh : ∀ B : Link4D Nf → E, linkPair h B = curlPair A B) :
    coarseCurlForm (allOffsetsAvg (Nc := Nc) A) + (1 / 24 : ℝ) * linkNormSq h ≤
      coarseCurlForm A := by
  rw [eq_maxwellCur hh]
  exact coarseCurlForm_allOffsetsAvg_add_maxwellCur_le hNf A

/-! ## Section 3. The currents and the fluxes of all levels together -/

/-- **THE CURRENTS OF ALL LEVELS TOGETHER.** For a finest field and its averages over the sixteen
    offsets, level after level: the curl form of the level `j` and a twenty-fourth of the squared
    Maxwell currents of all the levels before it are together at most the curl form of the finest
    field. -/
theorem coarseCurlForm_seqAvg_add_currents_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (z : Link4D (Ns 0) → E) :
    ∀ j ≤ K, coarseCurlForm (seqAvg Ns j z) +
      (1 / 24 : ℝ) * ∑ i ∈ Finset.range j, linkNormSq (maxwellCur (seqAvg Ns i z)) ≤
        coarseCurlForm z
  | 0, _ => by
      have h : coarseCurlForm (seqAvg Ns 0 z) = coarseCurlForm z := rfl
      rw [Finset.sum_range_zero, h]
      linarith
  | j + 1, hj => by
      have h := coarseCurlForm_seqAvg_add_currents_le Ns hNs z j (Nat.le_of_succ_le hj)
      have h1 := coarseCurlForm_allOffsetsAvg_add_maxwellCur_le (hNs j (Nat.lt_of_succ_le hj))
        (seqAvg Ns j z)
      rw [Finset.sum_range_succ, seqAvg_succ]
      linarith [h, h1]

theorem coarseCurlForm_nonneg {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) : 0 ≤ coarseCurlForm A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Maxwell currents of all levels add up to at most 24 times the curl form of the
    finest field, whatever the number of the levels is. -/
theorem sum_currents_seqAvg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (z : Link4D (Ns 0) → E) :
    ∑ i ∈ Finset.range K, linkNormSq (maxwellCur (seqAvg Ns i z)) ≤ 24 * coarseCurlForm z := by
  linarith [coarseCurlForm_seqAvg_add_currents_le Ns hNs z K (le_refl K),
    coarseCurlForm_nonneg (seqAvg Ns K z)]

/-- The fourth powers of the curls of the six planes on a torus with sides at least `n`, from the
    curl form and the Maxwell current (the inequality of the fourth powers in four dimensions). -/
theorem sum_planes_sqrt_curl_pow_four_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (A : Link4D N → E) :
    ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        √(∑ x : Site4D N, ‖linPlaqCurl A (x, pq)‖ ^ 4) ≤
      2 * (coarseCurlForm A / n ^ 2) + 72 * linkNormSq (maxwellCur A) := by
  have h : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      √(∑ x : Site4D N, ‖linPlaqCurl A (x, pq)‖ ^ 4) ≤
        2 * ((∑ x : Site4D N, ‖linPlaqCurl A (x, pq)‖ ^ 2) / n ^ 2) +
          72 * ∑ μ : Fin 4, ∑ x : Site4D N, ‖plaqDiff A μ pq x‖ ^ 2 := by
    intro pq
    have h0 := sqrt_sum_norm_pow_four_le hn hN (fun x : Site4D N ↦ linPlaqCurl A (x, pq))
    have e : ∀ (μ : Fin 4) (x : Site4D N),
        linPlaqCurl A (shiftSite4D x μ, pq) - linPlaqCurl A (x, pq) = plaqDiff A μ pq x := by
      intro μ x
      unfold plaqDiff
      rw [shiftSite4D_eq_add_unitSite]
    simp only [e] at h0
    exact h0
  have hs := Finset.sum_le_sum fun (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (_ : pq ∈ (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })) ↦ h pq
  have e1 : ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ x : Site4D N,
      ‖linPlaqCurl A (x, pq)‖ ^ 2 = coarseCurlForm A :=
    (Fintype.sum_prod_type_right (fun P : Plaquette4D N ↦ ‖linPlaqCurl A P‖ ^ 2)).symm
  have e2 : ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ μ : Fin 4, ∑ x : Site4D N,
      ‖plaqDiff A μ pq x‖ ^ 2 = linkNormSq (maxwellCur A) := by
    rw [linkNormSq_eq_gradCurlPlaq (linkPair_maxwellCur A), gradCurlPlaq_eq_sum_plaqDiff]
    exact Finset.sum_comm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, e1, e2] at hs
  exact hs

/-- The side of the level that has `m` levels after it is at least `2 ^ m`. -/
theorem two_pow_le_side (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) :
    ∀ m ≤ K, ∀ μ : Fin 4, (2 : ℝ) ^ m ≤ (Ns (K - m) μ : ℝ)
  | 0, _, μ => by
      rw [pow_zero]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Ns (K - 0) μ))
  | m + 1, hm, μ => by
      have h := two_pow_le_side Ns hNs m (Nat.le_of_succ_le hm) μ
      have hi : K - (m + 1) < K := by omega
      have e := hNs (K - (m + 1)) hi μ
      have e' : K - (m + 1) + 1 = K - m := by omega
      rw [e'] at e
      rw [e, pow_succ]
      push_cast
      linarith [h]

theorem sum_quarter_pow_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ (K - i) ≤ 1 / 3 := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    norm_num
  | succ K ih =>
    have e : ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ (K + 1 - i) =
        (1 / 4 : ℝ) * ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ (K - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h : K + 1 - i = K - i + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [h, pow_succ, mul_comm]
    rw [Finset.sum_range_succ, e, Nat.add_sub_cancel_left, pow_one]
    linarith [ih]

/-- **THE FOURTH POWERS OF THE FLUXES OF ALL LEVELS TOGETHER**: the square roots of their sums, over
    the six planes and over all levels, add up to at most `1729` times the curl form of the finest
    field. -/
theorem sum_levels_sqrt_curl_pow_four_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (z : Link4D (Ns 0) → E) :
    ∑ i ∈ Finset.range K, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        √(∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 4) ≤
      1729 * coarseCurlForm z := by
  have h0 := coarseCurlForm_nonneg z
  have h1 : ∀ i ∈ Finset.range K, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        √(∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 4) ≤
      2 * ((1 / 4 : ℝ) ^ (K - i) * coarseCurlForm z) +
        72 * linkNormSq (maxwellCur (seqAvg Ns i z)) := by
    intro i hi
    have hiK := Finset.mem_range.mp hi
    have hside : ∀ μ, (2 : ℝ) ^ (K - i) ≤ (Ns i μ : ℝ) := by
      intro μ
      have h := two_pow_le_side Ns hNs (K - i) (Nat.sub_le K i) μ
      have e : K - (K - i) = i := by omega
      rw [e] at h
      exact h
    have h := sum_planes_sqrt_curl_pow_four_le (pow_pos two_pos (K - i)) hside (seqAvg Ns i z)
    have e0 : (((2 : ℝ) ^ (K - i)) ^ 2)⁻¹ = (1 / 4 : ℝ) ^ (K - i) := by
      rw [← pow_mul, mul_comm (K - i) 2, pow_mul, ← inv_pow]
      norm_num
    have hc : coarseCurlForm (seqAvg Ns i z) / ((2 : ℝ) ^ (K - i)) ^ 2 ≤
        (1 / 4 : ℝ) ^ (K - i) * coarseCurlForm z := by
      rw [div_eq_mul_inv, e0, mul_comm]
      exact mul_le_mul_of_nonneg_left (seqAvg_curl_le Ns hNs i hiK.le z)
        (pow_nonneg (by norm_num) _)
    linarith [h, hc]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (sum_quarter_pow_le K) h0
  linarith [h2, h3, sum_currents_seqAvg_le Ns hNs z]

/-- The sum of the cubes of a function against the sums of its squares and of its fourth powers. -/
theorem sum_cube_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ x, f x ^ 3 ≤ √(∑ x, f x ^ 2) * √(∑ x, f x ^ 4) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f (fun x ↦ f x ^ 2)
  have e1 : ∑ x, f x * f x ^ 2 = ∑ x, f x ^ 3 := Finset.sum_congr rfl fun x _ ↦ by ring
  have e2 : ∑ x, (f x ^ 2) ^ 2 = ∑ x, f x ^ 4 := Finset.sum_congr rfl fun x _ ↦ by ring
  rw [← e1, ← e2]
  exact h

/-- **THE CUBES OF THE FLUXES OF ALL LEVELS TOGETHER.** The sum over all levels, over the six planes
    and over the sites of the cubes of the curls of the averages is at most `1729` times the power
    three halves of the curl form of the finest field, whatever the number of the levels is. -/
theorem sum_levels_curl_cube_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (z : Link4D (Ns 0) → E) :
    ∑ i ∈ Finset.range K, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 3 ≤
      1729 * (√(coarseCurlForm z) * coarseCurlForm z) := by
  have h1 : ∀ i ∈ Finset.range K, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 3 ≤
      √(coarseCurlForm z) * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        √(∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 4) := by
    intro i hi
    have hiK := Finset.mem_range.mp hi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    have hplane : ∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 2 ≤
        coarseCurlForm z := by
      have e3 : coarseCurlForm (seqAvg Ns i z) =
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ x : Site4D (Ns i),
            ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 2 :=
        Fintype.sum_prod_type_right
          (fun P : Plaquette4D (Ns i) ↦ ‖linPlaqCurl (seqAvg Ns i z) P‖ ^ 2)
      have h := Finset.single_le_sum
        (f := fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
          ∑ x : Site4D (Ns i), ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ pq)
      exact (h.trans e3.ge).trans (seqAvg_curl_le Ns hNs i hiK.le z)
    exact (sum_cube_le_sqrt_mul_sqrt fun x : Site4D (Ns i) ↦
      ‖linPlaqCurl (seqAvg Ns i z) (x, pq)‖).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hplane) (Real.sqrt_nonneg _))
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_levels_sqrt_curl_pow_four_le Ns hNs z)
    (Real.sqrt_nonneg (coarseCurlForm z))
  linarith [h2, h3]

/-! ## Section 4. The distance of the two averages, and one step -/

/-- **THE ENERGY THAT THE AVERAGE OVER THE SIXTEEN OFFSETS LOSES PAYS FOR ITS DISTANCE FROM THE
    STAPLED AVERAGE.** -/
theorem linkNormSq_stapAvg_sub_allOffsetsAvg_le_loss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      6912 * (coarseCurlForm A - coarseCurlForm (allOffsetsAvg (Nc := Nc) A)) := by
  linarith [linkNormSq_stapAvg_sub_allOffsetsAvg_le hNf A, two_mul_linkNormSq_maxwellCur A,
    coarseCurlForm_allOffsetsAvg_add_maxwellCur_le hNf A]

/-- The square of a sum of three numbers against their weighted squares. -/
theorem sq_add_three_le {a k d : ℝ} (ha : 0 < a) (hk : 0 < k) (hd : 0 < d) (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ (1 / a + 1 / k + 1 / d) * (a * x ^ 2 + k * y ^ 2 + d * z ^ 2) := by
  have h1 : 0 ≤ (a * x - k * y) ^ 2 / (a * k) := by positivity
  have h2 : 0 ≤ (a * x - d * z) ^ 2 / (a * d) := by positivity
  have h3 : 0 ≤ (k * y - d * z) ^ 2 / (k * d) := by positivity
  have e : (1 / a + 1 / k + 1 / d) * (a * x ^ 2 + k * y ^ 2 + d * z ^ 2) - (x + y + z) ^ 2 =
      (a * x - k * y) ^ 2 / (a * k) + (a * x - d * z) ^ 2 / (a * d) +
        (k * y - d * z) ^ 2 / (k * d) := by
    field_simp
    ring
  linarith [h1, h2, h3, e]

/-- The squared norm of a sum of three link fields against their weighted squared norms. -/
theorem linkNormSq_add_three_le {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {a k d : ℝ} (ha : 0 < a) (hk : 0 < k) (hd : 0 < d)
    (u v w : Link4D N → E) :
    linkNormSq (u + v + w) ≤
      (1 / a + 1 / k + 1 / d) * (a * linkNormSq u + k * linkNormSq v + d * linkNormSq w) := by
  have hpt : ∀ ℓ : Link4D N, ‖(u + v + w) ℓ‖ ^ 2 ≤
      (1 / a + 1 / k + 1 / d) * (a * ‖u ℓ‖ ^ 2 + k * ‖v ℓ‖ ^ 2 + d * ‖w ℓ‖ ^ 2) := by
    intro ℓ
    have h : ‖u ℓ + v ℓ + w ℓ‖ ≤ ‖u ℓ‖ + ‖v ℓ‖ + ‖w ℓ‖ := norm_add₃_le
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_add_three_le ha hk hd _ _ _)
  have hs := Finset.sum_le_sum fun (ℓ : Link4D N)
    (_ : ℓ ∈ (Finset.univ : Finset (Link4D N))) ↦ hpt ℓ
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  exact hs

/-- The contraction of the stapled average, with the gradient read on the coarse lattice. -/
theorem exists_grad_stapAvg_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {b : ℝ} (hcon : StapContracts E Nc Nf b)
    (Z : Link4D Nf → E) : ∃ ψ : Site4D Nc → E,
      linkNormSq (stapAvg (Nc := Nc) Z - latticeGrad4D ψ) ≤ b * linkNormSq Z := by
  obtain ⟨φ, hφ⟩ := hcon Z
  rw [stapAvg_latticeGrad hNf] at hφ
  exact ⟨_, hφ⟩

/-- **ONE STEP KEEPS THE COEFFICIENT OF THE CURL FORM.** A fine field `A + Z` and any coarse field
    `Y`: then `Y = A' + Z'`, `A'` with the curls of the sixteen-offset average of `A`, so that

        c curl (A') + κ' |Z'|² ≤ c curl (A) + κ |Z|² + a |Y - stapAvg (A + Z)|² ,
        1 / κ' = 1 / a + b / κ + 6912 / c .

    The number `c` is the same on both sides. -/
theorem exists_split_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {b c κ a : ℝ} (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ)
    (ha : 0 < a) (hcon : StapContracts E Nc Nf b) (A Z : Link4D Nf → E) (Y : Link4D Nc → E) :
    ∃ A' Z' : Link4D Nc → E, Y = A' + Z' ∧
      coarseCurlForm A' = coarseCurlForm (allOffsetsAvg (Nc := Nc) A) ∧
      c * coarseCurlForm A' + 1 / (1 / a + b / κ + 6912 / c) * linkNormSq Z' ≤
        c * coarseCurlForm A + κ * linkNormSq Z +
          a * linkNormSq (Y - stapAvg (Nc := Nc) (A + Z)) := by
  obtain ⟨ψ, hψ⟩ := exists_grad_stapAvg_sub_le hNf hcon Z
  have hcurl : coarseCurlForm (allOffsetsAvg (Nc := Nc) A + latticeGrad4D ψ) =
      coarseCurlForm (allOffsetsAvg (Nc := Nc) A) := coarseCurlForm_add_latticeGrad _ _
  refine ⟨allOffsetsAvg (Nc := Nc) A + latticeGrad4D ψ,
    Y - (allOffsetsAvg (Nc := Nc) A + latticeGrad4D ψ), (add_sub_cancel _ _).symm, hcurl, ?_⟩
  have hid : Y - stapAvg (Nc := Nc) (A + Z) + (stapAvg (Nc := Nc) Z - latticeGrad4D ψ) +
      (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) =
      Y - (allOffsetsAvg (Nc := Nc) A + latticeGrad4D ψ) := by
    rw [stapAvg_add]
    abel
  have hk : 0 < κ / b := div_pos hκ hb
  have hd : 0 < c / 6912 := div_pos hc (by norm_num)
  have h3 := linkNormSq_add_three_le ha hk hd (Y - stapAvg (Nc := Nc) (A + Z))
    (stapAvg (Nc := Nc) Z - latticeGrad4D ψ)
    (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
  rw [hid, one_div_div, one_div_div] at h3
  have hS0 : 0 < 1 / a + b / κ + 6912 / c := by positivity
  have h5 : κ / b * linkNormSq (stapAvg (Nc := Nc) Z - latticeGrad4D ψ) ≤ κ * linkNormSq Z := by
    have h := mul_le_mul_of_nonneg_left hψ hk.le
    have e : κ / b * (b * linkNormSq Z) = κ * linkNormSq Z := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
    exact h.trans e.le
  have h6 : c / 6912 * linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      c * (coarseCurlForm A - coarseCurlForm (allOffsetsAvg (Nc := Nc) A)) := by
    have h := mul_le_mul_of_nonneg_left (linkNormSq_stapAvg_sub_allOffsetsAvg_le_loss hNf A) hd.le
    have e : c / 6912 *
        (6912 * (coarseCurlForm A - coarseCurlForm (allOffsetsAvg (Nc := Nc) A))) =
        c * (coarseCurlForm A - coarseCurlForm (allOffsetsAvg (Nc := Nc) A)) := by ring
    exact h.trans e.le
  have h7 : 1 / (1 / a + b / κ + 6912 / c) *
      linkNormSq (Y - (allOffsetsAvg (Nc := Nc) A + latticeGrad4D ψ)) ≤
      a * linkNormSq (Y - stapAvg (Nc := Nc) (A + Z)) +
        κ / b * linkNormSq (stapAvg (Nc := Nc) Z - latticeGrad4D ψ) +
        c / 6912 * linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hS0]
    exact h3.trans (mul_comm _ _).le
  rw [hcurl]
  linarith [h5, h6, h7]

/-! ## Section 5. A chain of any number of steps -/

/-- The compliance that a chain of any number of steps keeps: `(1 / amin + 6912 / c) / (1 - b)`. -/
def chainCompliance (b c amin : ℝ) : ℝ := (1 / amin + 6912 / c) / (1 - b)

theorem chainCompliance_pos {b c amin : ℝ} (hb1 : b < 1) (hc : 0 < c) (hamin : 0 < amin) :
    0 < chainCompliance b c amin := by
  have h1 : 0 < 1 / amin + 6912 / c := by positivity
  exact div_pos h1 (sub_pos.mpr hb1)

/-- One step does not raise the compliance of the chain. -/
theorem chainCompliance_step {b c amin a : ℝ} (hb1 : b < 1) (hamin : 0 < amin) (ha : amin ≤ a) :
    1 / a + b / (1 / chainCompliance b c amin) + 6912 / c ≤ chainCompliance b c amin := by
  have h1 : 1 / a ≤ 1 / amin := one_div_le_one_div_of_le hamin ha
  have h2 : chainCompliance b c amin * (1 - b) = 1 / amin + 6912 / c :=
    div_mul_cancel₀ _ (sub_pos.mpr hb1).ne'
  have h3 : b / (1 / chainCompliance b c amin) = b * chainCompliance b c amin := by
    rw [div_div_eq_mul_div, div_one]
  rw [h3]
  linarith [h1, h2]

/-- The fields of a chain of levels, each within its step cost of the stapled average of the one
    before it: at every level the field is a sum `A + Z` with the curl form of `A` and the squared
    norm of `Z` paid by the energy of the levels before it. -/
theorem exists_split_of_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b c amin : ℝ} (hb : 0 < b)
    (hb1 : b < 1) (hc : 0 < c) (hamin : 0 < amin) {a : ℕ → ℝ} (ha : ∀ j < K, amin ≤ a j)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b)
    (X : (j : ℕ) → Link4D (Ns j) → E) :
    ∀ j ≤ K, ∃ A Z : Link4D (Ns j) → E, X j = A + Z ∧
      c * coarseCurlForm A + 1 / chainCompliance b c amin * linkNormSq Z ≤
        c * coarseCurlForm (X 0) + ∑ i ∈ Finset.range j,
          a i * linkNormSq (X (i + 1) - stapAvg (Nc := Ns (i + 1)) (X i))
  | 0, _ => ⟨X 0, 0, (add_zero _).symm, by
      have h : linkNormSq (0 : Link4D (Ns 0) → E) = 0 := by
        unfold linkNormSq
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      rw [h, Finset.sum_range_zero, mul_zero]⟩
  | j + 1, hj => by
      obtain ⟨A, Z, hX, hle⟩ := exists_split_of_chain Ns hNs hb hb1 hc hamin ha hcon X j
        (Nat.le_of_succ_le hj)
      have hjK := Nat.lt_of_succ_le hj
      have hR := chainCompliance_pos hb1 hc hamin
      have haj := lt_of_lt_of_le hamin (ha j hjK)
      obtain ⟨A', Z', hY, -, hstep⟩ := exists_split_step (hNs j hjK) hb hc
        (one_div_pos.mpr hR) haj (hcon j hjK) A Z (X (j + 1))
      refine ⟨A', Z', hY, ?_⟩
      have hS0 : 0 < 1 / a j + b / (1 / chainCompliance b c amin) + 6912 / c := by positivity
      have h1 := one_div_le_one_div_of_le hS0
        (chainCompliance_step (c := c) hb1 hamin (ha j hjK))
      have hZ0 : 0 ≤ linkNormSq Z' := by
        unfold linkNormSq
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_right h1 hZ0
      rw [← hX] at hstep
      rw [Finset.sum_range_succ]
      linarith [hle, hstep, h2]

/-- **THE CURL FORM OF EVERY LEVEL OF A CHAIN IS PAID BY ITS ENERGY, WHATEVER THE NUMBER OF THE
    STEPS IS**: with step sharpnesses at least `amin` and the contraction `b` of the stapled
    average,

        curl (X j) ≤ 48 (1 / amin + 6912 / c) / (1 - b)
          * ( c curl (X 0) + ∑ a i |X (i+1) - stapAvg (X i)|² ). -/
theorem coarseCurlForm_level_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b c amin : ℝ} (hb : 0 < b)
    (hb1 : b < 1) (hc : 0 < c) (hamin : 0 < amin) {a : ℕ → ℝ} (ha : ∀ j < K, amin ≤ a j)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b)
    (X : (j : ℕ) → Link4D (Ns j) → E) {j : ℕ} (hj : j ≤ K) :
    coarseCurlForm (X j) ≤ 48 * chainCompliance b c amin *
      (c * coarseCurlForm (X 0) + ∑ i ∈ Finset.range j,
        a i * linkNormSq (X (i + 1) - stapAvg (Nc := Ns (i + 1)) (X i))) := by
  obtain ⟨A, Z, hX, hle⟩ := exists_split_of_chain Ns hNs hb hb1 hc hamin ha hcon X j hj
  have hR := chainCompliance_pos hb1 hc hamin
  have h1 : coarseCurlForm (X j) ≤ 2 * coarseCurlForm A + 2 * coarseCurlForm Z := by
    rw [hX]
    exact coarseCurlForm_add_le A Z
  have h2 := coarseCurlForm_le_linkNormSq Z
  have hRc : 6912 ≤ chainCompliance b c amin * c := by
    have h0 : 0 < 6912 / c := by positivity
    have h00 : 0 < 1 / amin := one_div_pos.mpr hamin
    have h : 6912 / c ≤ chainCompliance b c amin := by
      unfold chainCompliance
      rw [le_div_iff₀ (sub_pos.mpr hb1)]
      nlinarith [mul_pos h0 hb]
    calc (6912 : ℝ) = 6912 / c * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ chainCompliance b c amin * c := mul_le_mul_of_nonneg_right h hc.le
  have h3 := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hR.le)
  have h4 : 48 * chainCompliance b c amin *
      (c * coarseCurlForm A + 1 / chainCompliance b c amin * linkNormSq Z) =
      48 * (chainCompliance b c amin * c * coarseCurlForm A) + 48 * linkNormSq Z := by
    have e : chainCompliance b c amin * (1 / chainCompliance b c amin) = 1 :=
      mul_one_div_cancel hR.ne'
    linear_combination (48 * linkNormSq Z) * e
  have h5 := mul_le_mul_of_nonneg_right hRc (coarseCurlForm_nonneg A)
  have h6 := coarseCurlForm_nonneg A
  rw [h4] at h3
  linarith [h1, h2, h3, h5, h6]

/-- **THE SAME FOR REAL LINK FIELDS, WITH NO HYPOTHESIS ON THE AVERAGE**: the contraction is
    `17/36`. -/
theorem coarseCurlForm_level_le_real (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {c amin : ℝ} (hc : 0 < c)
    (hamin : 0 < amin) {a : ℕ → ℝ} (ha : ∀ j < K, amin ≤ a j)
    (X : (j : ℕ) → Link4D (Ns j) → ℝ) {j : ℕ} (hj : j ≤ K) :
    coarseCurlForm (X j) ≤ 1728 / 19 * (1 / amin + 6912 / c) *
      (c * coarseCurlForm (X 0) + ∑ i ∈ Finset.range j,
        a i * linkNormSq (X (i + 1) - stapAvg (Nc := Ns (i + 1)) (X i))) := by
  have h := coarseCurlForm_level_le Ns hNs (b := 17 / 36) (by norm_num) (by norm_num) hc hamin ha
    (fun i hi ↦ stapContracts_real (hNs i hi)) X hj
  have e : 48 * chainCompliance (17 / 36) c amin = 1728 / 19 * (1 / amin + 6912 / c) := by
    unfold chainCompliance
    ring
  rw [e] at h
  exact h

/-- **THE SAME FOR LINK FIELDS WITH VALUES IN A EUCLIDEAN SPACE.** -/
theorem coarseCurlForm_level_le_euclidean {ι : Type*} [Fintype ι] (Ns : ℕ → Fin 4 → ℕ)
    [∀ j μ, NeZero (Ns j μ)] {K : ℕ} (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    {c amin : ℝ} (hc : 0 < c) (hamin : 0 < amin) {a : ℕ → ℝ} (ha : ∀ j < K, amin ≤ a j)
    (X : (j : ℕ) → Link4D (Ns j) → EuclideanSpace ℝ ι) {j : ℕ} (hj : j ≤ K) :
    coarseCurlForm (X j) ≤ 1728 / 19 * (1 / amin + 6912 / c) *
      (c * coarseCurlForm (X 0) + ∑ i ∈ Finset.range j,
        a i * linkNormSq (X (i + 1) - stapAvg (Nc := Ns (i + 1)) (X i))) := by
  have h := coarseCurlForm_level_le Ns hNs (b := 17 / 36) (by norm_num) (by norm_num) hc hamin ha
    (fun i hi ↦ stapContracts_euclidean (stapContracts_real (hNs i hi))) X hj
  have e : 48 * chainCompliance (17 / 36) c amin = 1728 / 19 * (1 / amin + 6912 / c) := by
    unfold chainCompliance
    ring
  rw [e] at h
  exact h

end

end Aperanton.FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D
