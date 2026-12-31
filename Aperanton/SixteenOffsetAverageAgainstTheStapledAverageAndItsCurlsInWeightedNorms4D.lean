/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialsOfAChainInTheGaugeOfTheLiftsFromTheCoarsestLevelDown4D

/-!
# The sixteen-offset average against the stapled average, and its curls, in weighted norms

Namespace `Aperanton.SixteenOffsetAverageInWeightedNorms4D`.

Root 2466 holds, with no weight: the stapled average of a fine field differs from its average
over all sixteen offsets by at most `1024` times the squared curls, and the average over all
sixteen offsets has squared curls at most those of the field. Both are sums of bounds at the
single coarse links and plaquettes, each by fine curls a few steps from the block. This module
states them with a weight of the coarse sites on the left and a weight of the fine sites on the
right, under one comparison of the two weights near every block.

## The statements

1. `WeightNear ω ω' Λ`: `ω x ≤ Λ ω' y` at every site `y` of the block of the coarse site `x` and
   at the sites one and two steps from a site of the block; `weightNear_le_block`.
2. `sum_weight_linOrientedCurl_sq_le`: the weighted sum over the sites of the squared oriented
   curls of one ordered pair of axes is at most `wCurlSq`.
3. `wNormSq_stapAvg_sub_allOffsetsAvg_le`: for weights with no negative value, `0 ≤ Λ` and
   `WeightNear ω ω' Λ`:

       wNormSq ω (stapAvg A - allOffsetsAvg A) ≤ 1024 Λ wCurlSq ω' A.

4. `wCurlSq_allOffsetsAvg_le`: for a coarse weight with no negative value and `WeightNear ω ω' Λ`,

       wCurlSq ω (allOffsetsAvg A) ≤ Λ wCurlSq ω' A.

5. `wCurlSq_le_wNormSq`: for a weight with no negative value, `1 ≤ lam` and
   `ω x ≤ lam ω (x + e_μ)`: `wCurlSq ω Y ≤ 24 lam wNormSq ω Y`.
6. `wNormSq_add_le_par`, `wCurlSq_add_le`: the weighted squared norm of a sum with a free
   parameter; the weighted squared curls of a sum, at most twice the two.

## From which hypotheses

Real fields on a pair of lattices, one the double of the other; weights with no negative value;
the comparison `WeightNear`; in 5 the comparison of the weight along one step forward.

## The constants at the values the hypotheses force

At the weights one and `Λ = 1`: statement 3 is `sum_linStapledAvg_sub_allOffsetsAvg_sq_le` of
root 2466 with its constant `1024`, statement 4 is `sum_linPlaqCurl_allOffsetsAvg_sq_le` of root
2466 with its constant one, and statement 5 has the constant `24` of
`coarseCurlForm_le_linkNormSq` of root 2474. For a fine weight `ω'` whose values at two neighbours
differ by a factor at most `λ` and `ω x = ω' (dblSite4D x)`: every site of `WeightNear` is at
most six steps from `dblSite4D x`, so `Λ = λ^6`.

## The controls

At a fine gradient `A`: the curls of `A` are zero, statement 3 reads that the two averages of a
gradient agree (both are the coarse gradient of its function at the corners, roots 2469 and
2477) and statement 4 that the average of a gradient has curl zero. At `Λ = 0` the hypothesis
`WeightNear` forces `ω ≤ 0`, so `ω = 0` and both sides of 3 and 4 are zero.

## The row

Root 2466 holds the path of an offset less the two links at the corner as four steps of a
ribbon (`norm_sq_linStapledPath_one_sub_corner_le`), the average over the offsets
(`norm_sq_allOffsetsAvg_sub_corner_le`), the sums over the corners and over the sites of the
blocks moved by a vector (`sum_dblSite_add_le`, `sum_blockSite_add`), the curl of a decimation
as four fine curls (`norm_sq_linPlaqCurl_shiftedDecimation_le`) and the curl of the average
(`linPlaqCurl_allOffsetsAvg_eq`). Root 485 holds the stapled average against the two links at
the corner by the curls of the block (`norm_linStapledAvg_sub_corner_le`). Root 2644 holds that
a step of a path from the corner of a block ends at a site of the block
(`exists_blockSite_condStep`). Root 2367 holds the sum over the plaquettes of a function of the
links at the four links of the plaquette (`sum_plaq_four_links_eq`). Here the weights are
carried through these sums.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): statements 3 and 4 are the second and the third input of the induction of root 2477 in
weighted norms, which bounds the weighted curls of the potentials of the levels between the
coarsest and the finest; statement 5 bounds the weighted curls of a current by its weighted
norm. It is read by the step of the expansion and of the stiffness of the class of a level, for
the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`WeightNear`; `weightNear_le_block`; `sum_weight_linOrientedCurl_sq_le`;
`sum_weight_ribbonSq_le`; `sum_weight_linStapledPath_one_sub_corner_sq_le`;
`sum_weight_allOffsetsAvg_sub_corner_sq_le`; `sum_weight_stapAvg_sub_corner_sq_le`;
`wNormSq_stapAvg_sub_allOffsetsAvg_le`; `wCurlSq_allOffsetsAvg_le`; `wCurlSq_le_wNormSq`;
`wNormSq_add_le_par`; `wCurlSq_add_le`.
-/

set_option autoImplicit false

namespace Aperanton.SixteenOffsetAverageInWeightedNorms4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
open Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D
open Aperanton.WeightedGaugeAgainstTheLift4D
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
  (sum_plaq_four_links_eq)

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private blockSite4D_zero_eq_dbl norm_linStapledAvg_sub_corner_le
  from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. The comparison of the two weights near a block -/

/-- THE COARSE WEIGHT AGAINST THE FINE WEIGHT NEAR A BLOCK: `ω x ≤ Λ ω' y` at every site `y` of
    the block of the coarse site `x` and at the sites one and two steps from a site of the
    block. -/
def WeightNear {Nc Nf : Fin 4 → ℕ} (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ) : Prop :=
  ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool),
    ω x ≤ Λ * ω' (blockSite4D (Nf := Nf) x ξ) ∧
      ∀ μ : Fin 4, ω x ≤ Λ * ω' (shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ) ∧
        ∀ ν : Fin 4,
          ω x ≤ Λ * ω' (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ) ν)

/-- Under `WeightNear` the coarse weight at the block of a fine site is at most `Λ` times the
    fine weight at the site. -/
theorem weightNear_le_block {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ω : Site4D Nc → ℝ} {ω' : Site4D Nf → ℝ} {Λ : ℝ}
    (hW : WeightNear ω ω' Λ) (y : Site4D Nf) : ω (fineBlock4D hNf y) ≤ Λ * ω' y := by
  have h := (hW (fineBlock4D hNf y) ((blockSiteEquiv hNf).symm y).2).1
  have e : blockSite4D (Nf := Nf) (fineBlock4D hNf y) ((blockSiteEquiv hNf).symm y).2 = y :=
    (blockSiteEquiv hNf).apply_symm_apply y
  rw [e] at h
  exact h

/-! ## Section 2. Oriented curls and ribbons with a weight -/

/-- The weighted sum over the sites of the squared oriented curls of one ordered pair of axes
    is at most the weighted sum of the squared curls. -/
theorem sum_weight_linOrientedCurl_sq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ω : Site4D N → ℝ) (hω : ∀ y, 0 ≤ ω y) (A : Link4D N → ℝ) (μ ν : Fin 4) :
    ∑ y : Site4D N, ω y * linOrientedCurl A y μ ν ^ 2 ≤ wCurlSq ω A := by
  have hpl : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ y : Site4D N, ω y * linPlaqCurl A (y, pq) ^ 2 ≤ wCurlSq ω A := by
    intro pq
    unfold wCurlSq
    rw [Fintype.sum_prod_type_right (fun P : Plaquette4D N ↦ ω P.1 * linPlaqCurl A P ^ 2)]
    exact Finset.single_le_sum
      (f := fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        ∑ y : Site4D N, ω y * linPlaqCurl A (y, q) ^ 2)
      (fun q _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hω y) (sq_nonneg _))
      (Finset.mem_univ pq)
  rcases lt_trichotomy μ ν with h | h | h
  · have e : ∀ y : Site4D N,
        linOrientedCurl A y μ ν = linPlaqCurl A (y, ⟨(μ, ν), h⟩) := fun y ↦ rfl
    simp only [e]
    exact hpl ⟨(μ, ν), h⟩
  · have h0 : ∀ y : Site4D N, linOrientedCurl A y μ ν = 0 := by
      intro y
      rw [h]
      unfold linOrientedCurl
      ring
    have hz : ∑ y : Site4D N, ω y * linOrientedCurl A y μ ν ^ 2 = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        rw [h0 y]
        ring
    rw [hz]
    exact wCurlSq_nonneg ω hω A
  · have e : ∀ y : Site4D N,
        linOrientedCurl A y μ ν = -linPlaqCurl A (y, ⟨(ν, μ), h⟩) := by
      intro y
      unfold linOrientedCurl linPlaqCurl
      dsimp only
      ring
    simp only [e, neg_sq]
    exact hpl ⟨(ν, μ), h⟩

/-- The weighted sum over the coarse sites of the cost of one step of the ribbon at the corners
    of the blocks, each moved by one vector, is at most `2 Λ` times the weighted squared curls,
    where the coarse weight is at most `Λ` times the fine weight at the two sites of the
    step. -/
theorem sum_weight_ribbonSq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ)
    (hω' : ∀ y, 0 ≤ ω' y) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (A : Link4D Nf → ℝ) (μ ν : Fin 4)
    (w : Site4D Nf)
    (h1 : ∀ x : Site4D Nc, ω x ≤ Λ * ω' (dblSite4D (Nf := Nf) x + w))
    (h2 : ∀ x : Site4D Nc, ω x ≤ Λ * ω' (shiftSite4D (dblSite4D (Nf := Nf) x + w) μ)) :
    ∑ x : Site4D Nc, ω x * ribbonSq A (dblSite4D (Nf := Nf) x + w) μ ν ≤
      2 * Λ * wCurlSq ω' A := by
  have hg : ∀ z : Site4D Nf, 0 ≤ ω' z * linOrientedCurl A z μ ν ^ 2 := fun z ↦
    mul_nonneg (hω' z) (sq_nonneg _)
  have hA := sum_weight_linOrientedCurl_sq_le ω' hω' A μ ν
  have s1 := sum_dblSite_add_le (Nc := Nc) hNf
    (fun z : Site4D Nf ↦ ω' z * linOrientedCurl A z μ ν ^ 2) hg w
  have s2 := sum_dblSite_add_le (Nc := Nc) hNf
    (fun z : Site4D Nf ↦ ω' z * linOrientedCurl A z μ ν ^ 2) hg (w + unitSite μ)
  have hx : ∀ x : Site4D Nc, ω x * ribbonSq A (dblSite4D (Nf := Nf) x + w) μ ν ≤
      Λ * (ω' (dblSite4D (Nf := Nf) x + w) *
          linOrientedCurl A (dblSite4D (Nf := Nf) x + w) μ ν ^ 2) +
        Λ * (ω' (dblSite4D (Nf := Nf) x + (w + unitSite μ)) *
          linOrientedCurl A (dblSite4D (Nf := Nf) x + (w + unitSite μ)) μ ν ^ 2) := by
    intro x
    have e : shiftSite4D (dblSite4D (Nf := Nf) x + w) μ =
        dblSite4D (Nf := Nf) x + (w + unitSite μ) := by
      rw [shiftSite4D_eq_add_unitSite, add_assoc]
    have k1 := mul_le_mul_of_nonneg_right (h1 x)
      (sq_nonneg (linOrientedCurl A (dblSite4D (Nf := Nf) x + w) μ ν))
    have k2 := mul_le_mul_of_nonneg_right (h2 x)
      (sq_nonneg (linOrientedCurl A (shiftSite4D (dblSite4D (Nf := Nf) x + w) μ) μ ν))
    rw [e] at k2
    unfold ribbonSq
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [k1, k2]
  have m1 := mul_le_mul_of_nonneg_left (s1.trans hA) hΛ0
  have m2 := mul_le_mul_of_nonneg_left (s2.trans hA) hΛ0
  calc ∑ x : Site4D Nc, ω x * ribbonSq A (dblSite4D (Nf := Nf) x + w) μ ν
      ≤ ∑ x : Site4D Nc, (Λ * (ω' (dblSite4D (Nf := Nf) x + w) *
            linOrientedCurl A (dblSite4D (Nf := Nf) x + w) μ ν ^ 2) +
          Λ * (ω' (dblSite4D (Nf := Nf) x + (w + unitSite μ)) *
            linOrientedCurl A (dblSite4D (Nf := Nf) x + (w + unitSite μ)) μ ν ^ 2)) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = Λ * ∑ x : Site4D Nc, ω' (dblSite4D (Nf := Nf) x + w) *
            linOrientedCurl A (dblSite4D (Nf := Nf) x + w) μ ν ^ 2 +
          Λ * ∑ x : Site4D Nc, ω' (dblSite4D (Nf := Nf) x + (w + unitSite μ)) *
            linOrientedCurl A (dblSite4D (Nf := Nf) x + (w + unitSite μ)) μ ν ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * Λ * wCurlSq ω' A := by linarith [m1, m2]

/-! ## Section 3. The sixteen-offset average against the two links at the corner -/

/-- The path of one offset less the two links at the corner, with a weight. -/
theorem sum_weight_linStapledPath_one_sub_corner_sq_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (hω : ∀ x, 0 ≤ ω x) (hω' : ∀ y, 0 ≤ ω' y)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hW : WeightNear ω ω' Λ) (A : Link4D Nf → ℝ) (μ : Fin 4)
    (η : Fin 4 → Bool) :
    ∑ x : Site4D Nc, ω x * (linStapledPath A (x, μ) η 1 -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤ 64 * Λ * wCurlSq ω' A := by
  -- the sites of the path are sites of the block
  have hsite : ∀ x : Site4D Nc, ∃ ξ1 ξ2 ξ3 : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x + condStepVec 0 (η 0) = blockSite4D x ξ1 ∧
      dblSite4D (Nf := Nf) x + (condStepVec 0 (η 0) + condStepVec 1 (η 1)) =
        blockSite4D x ξ2 ∧
      dblSite4D (Nf := Nf) x +
          (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2)) =
        blockSite4D x ξ3 := by
    intro x
    obtain ⟨ξ1, e1, g1⟩ :=
      exists_blockSite_condStep (Nf := Nf) x (fun _ ↦ false) 0 (η 0) rfl
    rw [blockSite4D_zero_eq_dbl] at e1
    have f1 : ξ1 1 = false := g1 1 (by decide)
    obtain ⟨ξ2, e2, g2⟩ := exists_blockSite_condStep (Nf := Nf) x ξ1 1 (η 1) f1
    have f2 : ξ2 2 = false := (g2 2 (by decide)).trans (g1 2 (by decide))
    obtain ⟨ξ3, e3, -⟩ := exists_blockSite_condStep (Nf := Nf) x ξ2 2 (η 2) f2
    refine ⟨ξ1, ξ2, ξ3, ?_, ?_, ?_⟩
    · rw [← condStepSite_eq_add]
      exact e1
    · rw [← ordSite2_eq_add]
      unfold ordSite2 ordSite1
      rw [e1, e2]
    · rw [← ordSite3_eq_add]
      unfold ordSite3 ordSite2 ordSite1
      rw [e1, e2, e3]
  have hs0 : ∀ x : Site4D Nc, ∃ ξ : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x + 0 = blockSite4D x ξ := fun x ↦
    ⟨fun _ ↦ false, by rw [add_zero, blockSite4D_zero_eq_dbl]⟩
  have hs1 : ∀ x : Site4D Nc, ∃ ξ : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x + condStepVec 0 (η 0) = blockSite4D x ξ := fun x ↦ by
    obtain ⟨ξ1, _, _, e1, _, _⟩ := hsite x
    exact ⟨ξ1, e1⟩
  have hs2 : ∀ x : Site4D Nc, ∃ ξ : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x + (condStepVec 0 (η 0) + condStepVec 1 (η 1)) =
        blockSite4D x ξ := fun x ↦ by
    obtain ⟨_, ξ2, _, _, e2, _⟩ := hsite x
    exact ⟨ξ2, e2⟩
  have hs3 : ∀ x : Site4D Nc, ∃ ξ : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x +
          (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2)) =
        blockSite4D x ξ := fun x ↦ by
    obtain ⟨_, _, ξ3, _, _, e3⟩ := hsite x
    exact ⟨ξ3, e3⟩
  -- the two comparisons of the weights at a site of the block and at its neighbour
  have hfrom : ∀ w : Site4D Nf,
      (∀ x : Site4D Nc, ∃ ξ : Fin 4 → Bool, dblSite4D (Nf := Nf) x + w = blockSite4D x ξ) →
      (∀ x : Site4D Nc, ω x ≤ Λ * ω' (dblSite4D (Nf := Nf) x + w)) ∧
        ∀ x : Site4D Nc, ω x ≤ Λ * ω' (shiftSite4D (dblSite4D (Nf := Nf) x + w) μ) := by
    intro w hw
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨ξ, e⟩ := hw x
      rw [e]
      exact (hW x ξ).1
    · obtain ⟨ξ, e⟩ := hw x
      rw [e]
      exact ((hW x ξ).2 μ).1
  have b0 := sum_weight_ribbonSq_le hNf ω ω' hω' hΛ0 A μ 0 0 (hfrom _ hs0).1 (hfrom _ hs0).2
  have b1 := sum_weight_ribbonSq_le hNf ω ω' hω' hΛ0 A μ 1 _ (hfrom _ hs1).1 (hfrom _ hs1).2
  have b2 := sum_weight_ribbonSq_le hNf ω ω' hω' hΛ0 A μ 2 _ (hfrom _ hs2).1 (hfrom _ hs2).2
  have b3 := sum_weight_ribbonSq_le hNf ω ω' hω' hΛ0 A μ 3 _ (hfrom _ hs3).1 (hfrom _ hs3).2
  simp only [add_zero] at b0
  have hpt : ∀ x : Site4D Nc, ω x * (linStapledPath A (x, μ) η 1 -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤
      8 * (ω x * ribbonSq A (dblSite4D (Nf := Nf) x) μ 0 +
        ω x * ribbonSq A (dblSite4D (Nf := Nf) x + condStepVec 0 (η 0)) μ 1 +
        ω x * ribbonSq A
          (dblSite4D (Nf := Nf) x + (condStepVec 0 (η 0) + condStepVec 1 (η 1))) μ 2 +
        ω x * ribbonSq A (dblSite4D (Nf := Nf) x +
          (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2))) μ 3) := by
    intro x
    have h := norm_sq_linStapledPath_one_sub_corner_le hNf A x μ η
    rw [ordSite1_eq_add, ordSite2_eq_add, ordSite3_eq_add, Real.norm_eq_abs, sq_abs] at h
    have h' := mul_le_mul_of_nonneg_left h (hω x)
    linarith [h']
  calc ∑ x : Site4D Nc, ω x * (linStapledPath A (x, μ) η 1 -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2
      ≤ ∑ x : Site4D Nc, 8 * (ω x * ribbonSq A (dblSite4D (Nf := Nf) x) μ 0 +
          ω x * ribbonSq A (dblSite4D (Nf := Nf) x + condStepVec 0 (η 0)) μ 1 +
          ω x * ribbonSq A
            (dblSite4D (Nf := Nf) x + (condStepVec 0 (η 0) + condStepVec 1 (η 1))) μ 2 +
          ω x * ribbonSq A (dblSite4D (Nf := Nf) x +
            (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2))) μ 3) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = 8 * (∑ x : Site4D Nc, ω x * ribbonSq A (dblSite4D (Nf := Nf) x) μ 0 +
          ∑ x : Site4D Nc,
            ω x * ribbonSq A (dblSite4D (Nf := Nf) x + condStepVec 0 (η 0)) μ 1 +
          ∑ x : Site4D Nc, ω x * ribbonSq A
            (dblSite4D (Nf := Nf) x + (condStepVec 0 (η 0) + condStepVec 1 (η 1))) μ 2 +
          ∑ x : Site4D Nc, ω x * ribbonSq A (dblSite4D (Nf := Nf) x +
            (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2))) μ 3) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ ≤ 64 * Λ * wCurlSq ω' A := by linarith [b0, b1, b2, b3]

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS AGAINST THE TWO LINKS AT THE CORNERS, WITH
    WEIGHTS.** -/
theorem sum_weight_allOffsetsAvg_sub_corner_sq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ)
    (ω' : Site4D Nf → ℝ) (hω : ∀ x, 0 ≤ ω x) (hω' : ∀ y, 0 ≤ ω' y) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hW : WeightNear ω ω' Λ) (A : Link4D Nf → ℝ) :
    ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤ 256 * Λ * wCurlSq ω' A := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, ω x * (allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤ 64 * Λ * wCurlSq ω' A := by
    intro μ
    have hx : ∀ x : Site4D Nc, ω x * (allOffsetsAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤
        (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ω x * (linStapledPath A (x, μ) η 1 -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 := by
      intro x
      have h := norm_sq_allOffsetsAvg_sub_corner_le (Nc := Nc) A x μ
      simp only [Real.norm_eq_abs, sq_abs] at h
      have h' := mul_le_mul_of_nonneg_left h (hω x)
      rw [← Finset.mul_sum]
      linarith [h']
    calc ∑ x : Site4D Nc, ω x * (allOffsetsAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2
        ≤ ∑ x : Site4D Nc, (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool,
            ω x * (linStapledPath A (x, μ) η 1 -
              linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ hx x
      _ = (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ∑ x : Site4D Nc,
            ω x * (linStapledPath A (x, μ) η 1 -
              linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / 16 : ℝ) * ∑ _η : Fin 4 → Bool, (64 * Λ * wCurlSq ω' A) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ ↦
            sum_weight_linStapledPath_one_sub_corner_sq_le hNf ω ω' hω hω' hΛ0 hW A μ η)
            (by norm_num)
      _ = 64 * Λ * wCurlSq ω' A := by
          rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, Nat.cast_ofNat]
          ring
  calc ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (allOffsetsAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2
      = ∑ μ : Fin 4, ∑ x : Site4D Nc, ω x * (allOffsetsAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ _μ : Fin 4, 64 * Λ * wCurlSq ω' A := Finset.sum_le_sum fun μ _ ↦ hμ μ
    _ = 256 * Λ * wCurlSq ω' A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-! ## Section 4. The stapled average against the sixteen-offset average -/

/-- The stapled average against the two links at the corners, with a weight of the coarse
    sites: at most `256` times the squared curls in the weight read at the blocks. -/
theorem sum_weight_stapAvg_sub_corner_sq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ)
    (hω : ∀ x, 0 ≤ ω x) (A : Link4D Nf → ℝ) :
    ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤
      256 * wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) A := by
  have hpt : ∀ (x : Site4D Nc) (μ : Fin 4), (stapAvg (Nc := Nc) A (x, μ) -
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤ 64 * blockCurlSq hNf A x := by
    intro x μ
    have h8 := norm_linStapledAvg_sub_corner_le hNf A x μ
    have hS0 : (0 : ℝ) ≤ ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [blockCurlSq_eq_norm, ← sq_abs, ← Real.norm_eq_abs]
    calc ‖stapAvg (Nc := Nc) A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2
        ≤ (8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h8 2
      _ = 64 * ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS0]
          norm_num
  have hx : ∀ x : Site4D Nc, ω x * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 ≤
      256 * (ω x * blockCurlSq hNf A x) := by
    intro x
    have h := Finset.sum_le_sum fun (μ : Fin 4) (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦
      hpt x μ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    have m := mul_le_mul_of_nonneg_left h (hω x)
    linarith [m]
  calc ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2
      ≤ ∑ x : Site4D Nc, 256 * (ω x * blockCurlSq hNf A x) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = 256 * ∑ x : Site4D Nc, ω x * blockCurlSq hNf A x := by rw [Finset.mul_sum]
    _ = 256 * wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) A := by
        rw [sum_weight_blockCurlSq_eq]

/-- **THE STAPLED AVERAGE AGAINST THE AVERAGE OVER ALL SIXTEEN OFFSETS, WITH WEIGHTS.** For
    weights with no negative value, `0 ≤ Λ` and `WeightNear ω ω' Λ`:

      `wNormSq ω (stapAvg A - allOffsetsAvg A) ≤ 1024 Λ wCurlSq ω' A`. -/
theorem wNormSq_stapAvg_sub_allOffsetsAvg_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ)
    (ω' : Site4D Nf → ℝ) (hω : ∀ x, 0 ≤ ω x) (hω' : ∀ y, 0 ≤ ω' y) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hW : WeightNear ω ω' Λ) (A : Link4D Nf → ℝ) :
    wNormSq ω (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      1024 * Λ * wCurlSq ω' A := by
  have hE := sum_weight_stapAvg_sub_corner_sq_le hNf ω hω A
  have hD := sum_weight_allOffsetsAvg_sub_corner_sq_le hNf ω ω' hω hω' hΛ0 hW A
  have hmono := wCurlSq_le_of_weight_le (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) ω'
    (fun y ↦ weightNear_le_block hNf hW y) A
  have hpt : ∀ x : Site4D Nc,
      ∑ μ : Fin 4, (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) (x, μ) ^ 2 ≤
        2 * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 +
          2 * ∑ μ : Fin 4, (allOffsetsAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    change (stapAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ)) ^ 2 ≤ _
    nlinarith [sq_nonneg (stapAvg (Nc := Nc) A (x, μ) + allOffsetsAvg (Nc := Nc) A (x, μ) -
      2 * linLongTwoStep A (dblSite4D (Nf := Nf) x) μ)]
  calc wNormSq ω (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
      = ∑ x : Site4D Nc, ω x *
          ∑ μ : Fin 4, (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) (x, μ) ^ 2 := rfl
    _ ≤ ∑ x : Site4D Nc, (2 * (ω x * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2) +
          2 * (ω x * ∑ μ : Fin 4, (allOffsetsAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2)) :=
        Finset.sum_le_sum fun x _ ↦ by
          have m := mul_le_mul_of_nonneg_left (hpt x) (hω x)
          linarith [m]
    _ = 2 * ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (stapAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 +
          2 * ∑ x : Site4D Nc, ω x * ∑ μ : Fin 4, (allOffsetsAvg (Nc := Nc) A (x, μ) -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 1024 * Λ * wCurlSq ω' A := by linarith [hE, hD, hmono]

/-! ## Section 5. The curls of the sixteen-offset average -/

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS KEEPS THE WEIGHTED SQUARED CURLS WITHIN THE FACTOR
    OF THE WEIGHTS.** For a coarse weight with no negative value and `WeightNear ω ω' Λ`:

      `wCurlSq ω (allOffsetsAvg A) ≤ Λ wCurlSq ω' A`. -/
theorem wCurlSq_allOffsetsAvg_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ)
    (ω' : Site4D Nf → ℝ) (hω : ∀ x, 0 ≤ ω x) {Λ : ℝ} (hW : WeightNear ω ω' Λ)
    (A : Link4D Nf → ℝ) :
    wCurlSq ω (allOffsetsAvg (Nc := Nc) A) ≤ Λ * wCurlSq ω' A := by
  have hpq : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ x : Site4D Nc, ω x * linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq) ^ 2 ≤
        Λ * ∑ y : Site4D Nf, ω' y * linPlaqCurl A (y, pq) ^ 2 := by
    intro pq
    obtain ⟨g, hg⟩ : ∃ g : Site4D Nf → ℝ, ∀ y, g y = ω' y * linPlaqCurl A (y, pq) ^ 2 :=
      ⟨_, fun _ ↦ rfl⟩
    have hpt : ∀ x : Site4D Nc,
        ω x * linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq) ^ 2 ≤
          (1 / 4 : ℝ) * Λ * ((∑ η : Fin 4 → Bool, g (blockSite4D x η)) +
            (∑ η : Fin 4 → Bool, g (blockSite4D x η + unitSite pq.1.1)) +
            (∑ η : Fin 4 → Bool, g (blockSite4D x η + unitSite pq.1.2)) +
            (∑ η : Fin 4 → Bool,
              g (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2))) := by
      intro x
      have hJ := norm_sq_avg16_le
        (fun η : Fin 4 → Bool ↦ linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq))
      simp only [Real.norm_eq_abs, sq_abs] at hJ
      have hη : ∀ η : Fin 4 → Bool,
          ω x * linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq) ^ 2 ≤
            4 * Λ * (g (blockSite4D x η) + g (blockSite4D x η + unitSite pq.1.1) +
              g (blockSite4D x η + unitSite pq.1.2) +
              g (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2)) := by
        intro η
        have h4 := norm_sq_linPlaqCurl_shiftedDecimation_le hNf η A x pq
        simp only [Real.norm_eq_abs, sq_abs] at h4
        obtain ⟨w0, hw⟩ := hW x η
        obtain ⟨w1, hw1⟩ := hw pq.1.1
        obtain ⟨w2, -⟩ := hw pq.1.2
        have w12 := hw1 pq.1.2
        rw [shiftSite4D_eq_add_unitSite] at w1 w2
        rw [shiftSite4D_eq_add_unitSite, shiftSite4D_eq_add_unitSite] at w12
        have m := mul_le_mul_of_nonneg_left h4 (hω x)
        have k0 := mul_le_mul_of_nonneg_right w0
          (sq_nonneg (linPlaqCurl A (blockSite4D x η, pq)))
        have k1 := mul_le_mul_of_nonneg_right w1
          (sq_nonneg (linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq)))
        have k2 := mul_le_mul_of_nonneg_right w2
          (sq_nonneg (linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq)))
        have k3 := mul_le_mul_of_nonneg_right w12
          (sq_nonneg (linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)))
        rw [hg, hg, hg, hg]
        linarith [m, k0, k1, k2, k3]
      have hs := Finset.sum_le_sum fun (η : Fin 4 → Bool)
        (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦ hη η
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib] at hs
      have m := mul_le_mul_of_nonneg_left hJ (hω x)
      rw [linPlaqCurl_allOffsetsAvg_eq]
      linarith [m, hs]
    have k1 := sum_blockSite_add (Nc := Nc) hNf g 0
    simp only [add_zero] at k1
    have k2 := sum_blockSite_add (Nc := Nc) hNf g (unitSite pq.1.1)
    have k3 := sum_blockSite_add (Nc := Nc) hNf g (unitSite pq.1.2)
    have k4 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        g (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2)) = ∑ y : Site4D Nf, g y := by
      have h := sum_blockSite_add (Nc := Nc) hNf g (unitSite pq.1.1 + unitSite pq.1.2)
      simpa only [← add_assoc] using h
    have hsum := Finset.sum_le_sum fun (x : Site4D Nc)
      (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, k1, k2, k3, k4] at hsum
    have e : ∑ y : Site4D Nf, ω' y * linPlaqCurl A (y, pq) ^ 2 = ∑ y : Site4D Nf, g y :=
      Finset.sum_congr rfl fun y _ ↦ (hg y).symm
    rw [e]
    linarith [hsum]
  unfold wCurlSq
  rw [Fintype.sum_prod_type_right
      (fun P : Plaquette4D Nc ↦ ω P.1 * linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P ^ 2),
    Fintype.sum_prod_type_right (fun P : Plaquette4D Nf ↦ ω' P.1 * linPlaqCurl A P ^ 2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun pq _ ↦ hpq pq

/-! ## Section 6. The weighted curls against the weighted norm, and sums of two fields -/

/-- **THE WEIGHTED SQUARED CURLS AGAINST THE WEIGHTED SQUARED NORM.** For a weight with no
    negative value and `ω x ≤ lam ω (x + e_μ)` at every link, `1 ≤ lam`:
    `wCurlSq ω Y ≤ 24 lam wNormSq ω Y`. -/
theorem wCurlSq_le_wNormSq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (hω : ∀ x, 0 ≤ ω x) {lam : ℝ} (hlam : 1 ≤ lam)
    (hstep : ∀ (x : Site4D M) (μ : Fin 4), ω x ≤ lam * ω (shiftSite4D x μ))
    (Y : Link4D M → ℝ) : wCurlSq ω Y ≤ 24 * lam * wNormSq ω Y := by
  obtain ⟨f, hf⟩ : ∃ f : Link4D M → ℝ, ∀ e, f e = ω e.1 * Y e ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hP : ∀ P : Plaquette4D M, ω P.1 * linPlaqCurl Y P ^ 2 ≤
      4 * lam * (f (P.1, P.2.1.1) + f (shiftSite4D P.1 P.2.1.1, P.2.1.2) +
        f (shiftSite4D P.1 P.2.1.2, P.2.1.1) + f (P.1, P.2.1.2)) := by
    rintro ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have h4 : linPlaqCurl Y (x, ⟨(μ, ν), hlt⟩) ^ 2 ≤
        4 * (Y (x, μ) ^ 2 + Y (shiftSite4D x μ, ν) ^ 2 + Y (shiftSite4D x ν, μ) ^ 2 +
          Y (x, ν) ^ 2) := by
      unfold linPlaqCurl
      dsimp only
      nlinarith [sq_nonneg (Y (x, μ) - Y (shiftSite4D x μ, ν)),
        sq_nonneg (Y (x, μ) + Y (shiftSite4D x ν, μ)), sq_nonneg (Y (x, μ) + Y (x, ν)),
        sq_nonneg (Y (shiftSite4D x μ, ν) + Y (shiftSite4D x ν, μ)),
        sq_nonneg (Y (shiftSite4D x μ, ν) + Y (x, ν)),
        sq_nonneg (Y (shiftSite4D x ν, μ) - Y (x, ν))]
    have m0 := mul_le_mul_of_nonneg_left h4 (hω x)
    have m1 := mul_le_mul_of_nonneg_right (hstep x μ) (sq_nonneg (Y (shiftSite4D x μ, ν)))
    have m2 := mul_le_mul_of_nonneg_right (hstep x ν) (sq_nonneg (Y (shiftSite4D x ν, μ)))
    have n1 : ω x * Y (x, μ) ^ 2 ≤ lam * (ω x * Y (x, μ) ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg (hω x) (sq_nonneg _)) hlam
    have n2 : ω x * Y (x, ν) ^ 2 ≤ lam * (ω x * Y (x, ν) ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg (hω x) (sq_nonneg _)) hlam
    change ω x * linPlaqCurl Y (x, ⟨(μ, ν), hlt⟩) ^ 2 ≤
      4 * lam * (f (x, μ) + f (shiftSite4D x μ, ν) + f (shiftSite4D x ν, μ) + f (x, ν))
    rw [hf, hf, hf, hf]
    dsimp only
    linarith [m0, m1, m2, n1, n2]
  have hsum := Finset.sum_le_sum fun (P : Plaquette4D M)
    (_ : P ∈ (Finset.univ : Finset (Plaquette4D M))) ↦ hP P
  rw [← Finset.mul_sum, sum_plaq_four_links_eq f] at hsum
  have eN : wNormSq ω Y = ∑ e : Link4D M, f e := by
    rw [wNormSq_eq_sum_links]
    exact Finset.sum_congr rfl fun e _ ↦ (hf e).symm
  unfold wCurlSq
  rw [eN]
  linarith [hsum]

/-- The weighted squared norm of a sum of two fields, with a free parameter. -/
theorem wNormSq_add_le_par {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (hω : ∀ x, 0 ≤ ω x) (X Y : Link4D M → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    wNormSq ω (X + Y) ≤ (1 + θ) * wNormSq ω X + (1 + 1 / θ) * wNormSq ω Y := by
  unfold wNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h : ∑ μ : Fin 4, (X + Y) (x, μ) ^ 2 ≤
      (1 + θ) * ∑ μ : Fin 4, X (x, μ) ^ 2 + (1 + 1 / θ) * ∑ μ : Fin 4, Y (x, μ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun μ _ ↦ add_sq_le_par (X (x, μ)) (Y (x, μ)) hθ
  have m := mul_le_mul_of_nonneg_left h (hω x)
  linarith [m]

/-- The weighted squared curls of a sum of two fields are at most twice those of the two. -/
theorem wCurlSq_add_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (hω : ∀ x, 0 ≤ ω x) (X Y : Link4D M → ℝ) :
    wCurlSq ω (X + Y) ≤ 2 * wCurlSq ω X + 2 * wCurlSq ω Y := by
  unfold wCurlSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have e : linPlaqCurl (X + Y) P = linPlaqCurl X P + linPlaqCurl Y P := by
    rcases P with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold linPlaqCurl
    dsimp only [Pi.add_apply]
    ring
  rw [e]
  have h : (linPlaqCurl X P + linPlaqCurl Y P) ^ 2 ≤
      2 * linPlaqCurl X P ^ 2 + 2 * linPlaqCurl Y P ^ 2 := by
    nlinarith [sq_nonneg (linPlaqCurl X P - linPlaqCurl Y P)]
  have m := mul_le_mul_of_nonneg_left h (hω P.1)
  linarith [m]

end

end Aperanton.SixteenOffsetAverageInWeightedNorms4D
