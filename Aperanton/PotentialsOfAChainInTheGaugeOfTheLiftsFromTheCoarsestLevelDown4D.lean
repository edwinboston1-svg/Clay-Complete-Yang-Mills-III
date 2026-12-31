/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeightedFormOfTheGaugeOfAFineFieldAgainstTheLiftOfItsStapledAverage4D

/-!
# The potentials of a chain in the gauge of the lifts, from the coarsest level down

Namespace `Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D`.

The potentials `u i` of a chain are fixed up to gradients, and the gauge functions of the levels
are tied: the function of a level reads the function of the level before at the corners of the
blocks. This module chooses all of them, from the coarsest level down, by the gauge of root
2661: the potential of every level is the trilinear lift of the stapled average of itself
plus a remainder in the tree gauge. The chain relations hold for the new potentials, the curls
are those of the old ones, and the weighted squared norm of the potential of a level is bounded
by `4 Λ (1 + θ)` times that of the level before, less its current over its sharpness, plus
weighted curls.

## The statements

1. `wNormSq_le_of_weight_le`, `wCurlSq_le_of_weight_le`: the weighted squared norm and the
   weighted squared curls are monotone in the weight; `wNormSq_sub_smul_le`:
   `wNormSq ψ (g - c h) ≤ (1 + θ) wNormSq ψ g + (1 + 1/θ) c² wNormSq ψ h`.
2. `gaugeSeq Nc u i`, the gauge function of the level `i`: zero at the level `0`, and at the
   level `i + 1` the function of `exists_gauge_against_lift` for the potential `u (i + 1)` and
   the function of the level `i`; `gaugeSeq_dbl`: it reads the function of the level before at
   the corners of the blocks.
3. `gaugedPot Nc u i = u i + latticeGrad4D (gaugeSeq Nc u i)`; `gaugedPot_zero`: at the level
   `0` it is `u 0`; `gaugedPot_chain`: from `u i = stapAvg (u (i + 1)) + a⁻¹ h` the same relation
   for the new potentials; `linPlaqCurl_gaugedPot`, `wCurlSq_gaugedPot`, `curlPair_gaugedPot`:
   the curls are those of `u i`.
4. `wNormSq_gaugedPot_succ_le`: along a chain relation at the level `i`, for every weight `ω`
   of the sites of the level `i` with no negative value and `ω z ≤ Λ ω (shiftSiteByMask z m)`,
   and every `θ > 0`:

       wNormSq (ω ∘ block) (gaugedPot (i + 1)) ≤ (1 + θ) 4 Λ wNormSq ω (gaugedPot i - a⁻¹ h)
           + (1 + 1/θ) (92416 wCurlSq (ω ∘ block) (u (i + 1)) + 100608 Λ wCurlSq ω (u i - a⁻¹ h)).

5. `wNormSq_gaugedPot_succ_le_of_weights`: the same with a weight `ω'` of the sites of the
   level `i + 1` in the place of `ω ∘ block`, where `ω' y ≤ Λ₁ ω (block y)` and
   `ω (block y) ≤ Λ₁ ω' y`.

## From which hypotheses

A family of real fields `u i` on the lattices `scaleBox4D i Nc`. Statements 2 and 3 (up to
`gaugedPot_zero` and the curls): none beyond the family. `gaugedPot_chain` and statements 4, 5:
the chain relation `u i = stapAvg (u (i + 1)) + a⁻¹ h` at the level `i`, with any real `a` and
any field `h` (in a chain, the sharpness and the current of the level). Statements 4, 5: the
weights as stated, `Λ₁ ≥ 0` in statement 5.

## The constants at the values the hypotheses force

For the weights `ω_i z = exp (γ 2^(-i) δ_i z)`, with `δ_i` changing by at most one along a link
of the level `i` and `|δ_(i+1) y - 2 δ_i (block y)| ≤ 1`: `Λ = exp (4 γ 2^(-i))` and
`Λ₁ = exp (γ 2^(-(i+1)))`. In the norms `m_i = 4^(-i) wNormSq ω_i (gaugedPot i)` statement 5 with
`θ = 2^(-i)` reads `m_(i+1) ≤ Λ₁ Λ (1 + θ)² m_i` plus terms with the factor `4^(-(i+1)) (1 + 2^i)`:
the products of the factors and the sums of the terms over all the levels are bounded by
numbers free of the depth.

## The controls

At the level `0` the new potential is the old one (`gaugedPot_zero`). For a family of gradients
`u i = latticeGrad4D (g i)` with `g (i + 1) (dblSite4D x) = g i x` the chain relation holds with
`h = 0`, every curl is zero, and statement 4 reads
`wNormSq (ω ∘ block) (gaugedPot (i + 1)) ≤ (1 + θ) 4 Λ wNormSq ω (gaugedPot i)`.

## The row

Root 2661 holds the gauge of one fine field against the lift of its stapled average; root 2665
holds its weighted form, with one gauge function for every weight. Root 2499 holds
the chains of potentials in the family form. Here the gauge functions of all the levels are
chosen together, and the chain is carried to the new potentials.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): the local energy identity of a chain (roots 2644, 2653, 2655) holds for
every chain, so for the chain of the new potentials; its face terms read the norms
`4^(-i) wNormSq (gaugedPot i)`, which statement 5 bounds along the depth by the weighted curls
of the potentials and the weighted currents. It is read by the step of the expansion and of the
stiffness of the class of a level, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root
2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`wNormSq_le_of_weight_le`; `wCurlSq_le_of_weight_le`; `wNormSq_sub_smul_le`; `gaugeSeq`;
`gaugeSeq_succ`; `gaugeSeq_dbl`; `gaugedPot`; `gaugedPot_zero`; `stapAvg_gaugedPot_succ`;
`gaugedPot_chain`; `linPlaqCurl_gaugedPot`; `wCurlSq_gaugedPot`; `curlPair_gaugedPot`;
`wNormSq_gaugedPot_succ_le`; `wNormSq_gaugedPot_succ_le_of_weights`.
-/

set_option autoImplicit false

namespace Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
open Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D
open Aperanton.WeightedGaugeAgainstTheLift4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private linPlaqCurl_add_grad_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. Weighted norms: elementary properties -/

/-- The weighted squared norm is monotone in the weight. -/
theorem wNormSq_le_of_weight_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ ψ' : Site4D M → ℝ)
    {c : ℝ} (h : ∀ y, ψ y ≤ c * ψ' y) (g : Link4D M → ℝ) :
    wNormSq ψ g ≤ c * wNormSq ψ' g := by
  unfold wNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The weighted squared curls are monotone in the weight. -/
theorem wCurlSq_le_of_weight_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ ψ' : Site4D M → ℝ)
    {c : ℝ} (h : ∀ y, ψ y ≤ c * ψ' y) (u : Link4D M → ℝ) :
    wCurlSq ψ u ≤ c * wCurlSq ψ' u := by
  unfold wCurlSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h P.1) (sq_nonneg _)

/-- The weighted squared norm of a field less a multiple of a second field. -/
theorem wNormSq_sub_smul_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (hψ : ∀ y, 0 ≤ ψ y) (g h : Link4D M → ℝ) (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    wNormSq ψ (g - c • h) ≤
      (1 + θ) * wNormSq ψ g + (1 + 1 / θ) * (c ^ 2 * wNormSq ψ h) := by
  rw [wNormSq_eq_sum_links ψ (g - c • h), wNormSq_eq_sum_links ψ g, wNormSq_eq_sum_links ψ h]
  have hsum : ∑ ℓ : Link4D M, ((1 + θ) * (ψ ℓ.1 * g ℓ ^ 2) +
      (1 + 1 / θ) * (c ^ 2 * (ψ ℓ.1 * h ℓ ^ 2))) =
      (1 + θ) * ∑ ℓ : Link4D M, ψ ℓ.1 * g ℓ ^ 2 +
        (1 + 1 / θ) * (c ^ 2 * ∑ ℓ : Link4D M, ψ ℓ.1 * h ℓ ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [← hsum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hp := add_sq_le_par (g ℓ) (-(c * h ℓ)) hθ
  have e : (g - c • h) ℓ = g ℓ + -(c * h ℓ) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_left hp (hψ ℓ.1)).trans (le_of_eq (by ring))

/-! ## Section 2. The gauge functions of the levels -/

/-- THE GAUGE FUNCTIONS OF THE LEVELS, FROM THE COARSEST LEVEL DOWN: zero at the level `0`; at
    the level `i + 1` the function of `exists_gauge_against_lift` for the potential `u (i + 1)`
    and the function of the level `i`. -/
def gaugeSeq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ
  | 0 => fun _ ↦ 0
  | i + 1 => Classical.choose (exists_gauge_against_lift (Nc := scaleBox4D i Nc)
      (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1)) (gaugeSeq Nc u i))

theorem gaugeSeq_succ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) :
    gaugeSeq Nc u (i + 1) = Classical.choose (exists_gauge_against_lift
      (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1))
      (gaugeSeq Nc u i)) :=
  rfl

/-- The gauge function of a level reads the gauge function of the level before at the corners
    of the blocks. -/
theorem gaugeSeq_dbl (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) (x : Site4D (scaleBox4D i Nc)) :
    gaugeSeq Nc u (i + 1) (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) = gaugeSeq Nc u i x := by
  rw [gaugeSeq_succ Nc u i]
  exact (Classical.choose_spec (exists_gauge_against_lift (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1)) (gaugeSeq Nc u i))).1 x

/-- THE POTENTIAL OF A LEVEL IN THE GAUGE OF THE LIFTS. -/
def gaugedPot (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) : Link4D (scaleBox4D i Nc) → ℝ :=
  u i + latticeGrad4D (gaugeSeq Nc u i)

/-- At the coarsest level the potential is kept. -/
theorem gaugedPot_zero (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) : gaugedPot Nc u 0 = u 0 := by
  funext e
  change u 0 e + ((0 : ℝ) - 0) = u 0 e
  ring

/-- The stapled average of the potential of the level `i + 1` in the gauge of the lifts: the
    stapled average of `u (i + 1)` plus the gradient of the gauge function of the level `i`. -/
theorem stapAvg_gaugedPot_succ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) :
    stapAvg (Nc := scaleBox4D i Nc) (gaugedPot Nc u (i + 1)) =
      stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + latticeGrad4D (gaugeSeq Nc u i) := by
  unfold gaugedPot
  rw [gaugeSeq_succ Nc u i]
  exact (Classical.choose_spec (exists_gauge_against_lift (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1)) (gaugeSeq Nc u i))).2.1

/-- **THE CHAIN RELATION HOLDS FOR THE NEW POTENTIALS.** -/
theorem gaugedPot_chain (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) {a : ℝ}
    {h : Link4D (scaleBox4D i Nc) → ℝ}
    (hu : u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + a⁻¹ • h) :
    gaugedPot Nc u i =
      stapAvg (Nc := scaleBox4D i Nc) (gaugedPot Nc u (i + 1)) + a⁻¹ • h := by
  rw [stapAvg_gaugedPot_succ]
  unfold gaugedPot
  rw [hu]
  abel

/-- The curls of the new potentials are those of the old ones. -/
theorem linPlaqCurl_gaugedPot (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) (P : Plaquette4D (scaleBox4D i Nc)) :
    linPlaqCurl (gaugedPot Nc u i) P = linPlaqCurl (u i) P :=
  congrFun (linPlaqCurl_add_grad_msfc (u i) (gaugeSeq Nc u i)) P

theorem wCurlSq_gaugedPot (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) (ω : Site4D (scaleBox4D i Nc) → ℝ) :
    wCurlSq ω (gaugedPot Nc u i) = wCurlSq ω (u i) := by
  unfold wCurlSq
  exact Finset.sum_congr rfl fun P _ ↦ by rw [linPlaqCurl_gaugedPot]

theorem curlPair_gaugedPot (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ)
    (Y : Link4D (scaleBox4D i Nc) → ℝ) :
    curlPair (gaugedPot Nc u i) Y = curlPair (u i) Y := by
  unfold curlPair
  exact Finset.sum_congr rfl fun P _ ↦ by rw [linPlaqCurl_gaugedPot]

/-! ## Section 3. The weighted norm of the potential of a level against the level before -/

/-- **THE POTENTIAL OF A LEVEL AGAINST THE LEVEL BEFORE, WITH THE WEIGHT READ AT THE BLOCKS.**
    Along the chain relation `u i = stapAvg (u (i + 1)) + a⁻¹ h`, for a weight `ω` of the sites
    of the level `i` with no negative value and `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site
    and mask, and every `θ > 0`. -/
theorem wNormSq_gaugedPot_succ_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) {a : ℝ}
    {h : Link4D (scaleBox4D i Nc) → ℝ}
    (hu : u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + a⁻¹ • h)
    (ω : Site4D (scaleBox4D i Nc) → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ : ℝ}
    (hΛ : ∀ (z : Site4D (scaleBox4D i Nc)) (m : Fin 4 → Bool),
      ω z ≤ Λ * ω (shiftSiteByMask z m)) {θ : ℝ} (hθ : 0 < θ) :
    wNormSq (fun y : Site4D (scaleBox4D (i + 1) Nc) ↦ ω (fineBlock4D
        (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y))
        (gaugedPot Nc u (i + 1)) ≤
      (1 + θ) * (4 * Λ * wNormSq ω (gaugedPot Nc u i - a⁻¹ • h)) +
        (1 + 1 / θ) * (92416 * wCurlSq (fun y : Site4D (scaleBox4D (i + 1) Nc) ↦
            ω (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
              (fun _ ↦ rfl) y)) (u (i + 1)) +
          100608 * (Λ * wCurlSq ω (u i - a⁻¹ • h))) := by
  have hv : stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + latticeGrad4D (gaugeSeq Nc u i) =
      gaugedPot Nc u i - a⁻¹ • h := by
    unfold gaugedPot
    rw [hu]
    abel
  have hc : wCurlSq ω (gaugedPot Nc u i - a⁻¹ • h) = wCurlSq ω (u i - a⁻¹ • h) := by
    have e : gaugedPot Nc u i - a⁻¹ • h =
        (u i - a⁻¹ • h) + latticeGrad4D (gaugeSeq Nc u i) := by
      unfold gaugedPot
      abel
    rw [e]
    unfold wCurlSq
    exact Finset.sum_congr rfl fun P _ ↦ by rw [linPlaqCurl_add_grad_msfc]
  have hpt := (Classical.choose_spec (exists_gauge_against_lift (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1)) (gaugeSeq Nc u i))).2.2
  rw [← gaugeSeq_succ Nc u i] at hpt
  have hw := wNormSq_gauge_le_of_pointwise (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1)) (gaugeSeq Nc u (i + 1)) _ hpt
    ω hω hΛ hθ
  rw [hv, hc] at hw
  exact hw

/-- **THE POTENTIAL OF A LEVEL AGAINST THE LEVEL BEFORE, WITH A WEIGHT OF EACH LEVEL.** As
    `wNormSq_gaugedPot_succ_le`, with a weight `ω'` of the sites of the level `i + 1` that is
    within the factor `Λ₁` of the weight `ω` read at the block of the site, both ways. -/
theorem wNormSq_gaugedPot_succ_le_of_weights (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) {a : ℝ}
    {h : Link4D (scaleBox4D i Nc) → ℝ}
    (hu : u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + a⁻¹ • h)
    (ω : Site4D (scaleBox4D i Nc) → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ : ℝ}
    (hΛ : ∀ (z : Site4D (scaleBox4D i Nc)) (m : Fin 4 → Bool),
      ω z ≤ Λ * ω (shiftSiteByMask z m))
    (ω' : Site4D (scaleBox4D (i + 1) Nc) → ℝ) {Λ₁ : ℝ} (hΛ₁ : 0 ≤ Λ₁)
    (hfine : ∀ y : Site4D (scaleBox4D (i + 1) Nc), ω' y ≤ Λ₁ * ω (fineBlock4D
      (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y))
    (hcoarse : ∀ y : Site4D (scaleBox4D (i + 1) Nc), ω (fineBlock4D
      (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y) ≤ Λ₁ * ω' y)
    {θ : ℝ} (hθ : 0 < θ) :
    wNormSq ω' (gaugedPot Nc u (i + 1)) ≤
      Λ₁ * ((1 + θ) * (4 * Λ * wNormSq ω (gaugedPot Nc u i - a⁻¹ • h)) +
        (1 + 1 / θ) * (92416 * (Λ₁ * wCurlSq ω' (u (i + 1))) +
          100608 * (Λ * wCurlSq ω (u i - a⁻¹ • h)))) := by
  have h1 := wNormSq_le_of_weight_le ω' (fun y : Site4D (scaleBox4D (i + 1) Nc) ↦
    ω (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y))
    hfine (gaugedPot Nc u (i + 1))
  have h2 := wNormSq_gaugedPot_succ_le Nc u i hu ω hω hΛ hθ
  have h3 := wCurlSq_le_of_weight_le (fun y : Site4D (scaleBox4D (i + 1) Nc) ↦
    ω (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y))
    ω' hcoarse (u (i + 1))
  have hθ2 : (0 : ℝ) ≤ 1 + 1 / θ := by positivity
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 92416)) hθ2
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hΛ₁)
  linarith [h2, h4]

end

end Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
