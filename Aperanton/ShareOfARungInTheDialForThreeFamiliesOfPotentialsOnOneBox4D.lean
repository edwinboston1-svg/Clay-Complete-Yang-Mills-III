/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
/-!
# The share of a rung in the dial for three families of potentials on one box

Namespace `Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D`.

## What it binds

The free energy `boxFreeEnergy` and the box mean `boxProbExpect` of a box, the first variation
of the effective potential of a box in a parameter (root 983,
`hasDerivAt_boxMarginalNegLog_of_continuous`), and the second difference of the mean excess
energies `excessSecondDiff` with the increment bound
`abs_increment_sub_mul_le_of_le_inv_sq` of root 2054.

## What it proves

1. `hasDerivAt_boxFreeEnergy_family`, `boxProbExpect_sub_const`: for a family `Φ β` of
   potentials on a box, jointly continuous with a jointly continuous derivative `W β` in the
   dial, the free energy has in the dial the derivative the box mean of `W κ` under `Φ κ`.
2. `freeSecondDiffFam`, `meanSecondDiff3`, `hasDerivAt_freeSecondDiffFam`: for three such
   families the second difference of the free energies has in the dial the derivative the
   second difference of the box means of the three derivatives under the three laws.
3. `scaled_div_eq`, `boxProbExpect_split`, `shareErrorFam`,
   `meanSecondDiff3_eq_levels_add_shareError`: at a dial `κ ≠ 0` and for any three levels that
   derivative is the second difference of the levels plus `shareErrorFam`, the sum of (a) the
   quantity `excessSecondDiff` of root 2054 at the energies `Φ κ / κ` and (b) the second
   difference of the box means of the three functions `W κ - Φ κ / κ`.
4. `abs_shareErrorFam_le`, `exists_dial_share_error_fam`,
   `exists_dial_share_error_fam_of_parts`, `freeSecondDiffFam_affine_of_le_inv_sq`: THE SHARE
   OF A RUNG FOR THREE FAMILIES. With the second difference `q` of the levels positive and
   `|shareErrorFam| ≤ C / κ ^ 2`, the derivative in the dial of the second difference of the
   free energies is `q (1 + ε)` with `|ε| ≤ C / q / κ ^ 2`; with (a) at most `C₁ / κ ^ 2` and (b)
   at most `C₂ / κ ^ 2` the constant is `C₁ + C₂`; and on an interval `[κ₀, κ₁]`, `0 < κ₀`, the
   second difference of the free energies is affine up to `C (1 / κ₀ - 1 / κ₁)`.

## Its place

The chart potential of the block step at a coupling is not the coupling times one fixed
energy: beside the Wilson action of the chart field and the link action of the kernel (whose
sharpness is a fixed multiple of the coupling) it holds the Jacobian of the chart, which does
not read the coupling, and the logarithm of the normaliser `stapledLinkNorm` of the kernel,
which reads the fine field and the coupling. Root 2054 holds the law in the dial for
potentials `k w`. Here the three potentials are any three families in the dial: every
potential at a dial `κ` is `κ` times `Φ κ / κ`, so part (a) is the quantity that root 2051
bounds, at the whole chart potential over the coupling, and part (b) is a second difference
of box means of the three functions `W κ - Φ κ / κ`, which for the chart potential are the
terms that are not linear in the coupling, over the coupling. It works towards the premises
`hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them,
the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension and every box with `lo < hi`; families that are jointly continuous with a
jointly continuous derivative in the dial; every real dial for statements 1 and 2, `κ ≠ 0`
for statements 3 and 4, and an interval `[κ₀, κ₁]` with `0 < κ₀` for the affine law.
-/

set_option autoImplicit false

namespace Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-! ## Section 1. A family of potentials on a box -/

/-- **The free energy of a box along a family of potentials.** For a family `Φ β` of
    potentials that is jointly continuous with a jointly continuous derivative `W β` in the
    dial: the free energy of the box under `Φ β` has in the dial the derivative the box mean of
    `W κ` under `Φ κ`. -/
theorem hasDerivAt_boxFreeEnergy_family (h : lo < hi) {Φ W : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hW : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (W τ x) τ) (κ : ℝ) :
    HasDerivAt (fun β : ℝ ↦ boxFreeEnergy D lo hi (Φ β))
      (boxProbExpect D lo hi (Φ κ) (W κ)) κ :=
  hasDerivAt_boxMarginalNegLog_of_continuous h D hΦ hW hd κ

/-- The box mean of a function less a constant is the box mean of the function less the
    constant. -/
theorem boxProbExpect_sub_const (h : lo < hi) {Q φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) (m : ℝ) :
    boxProbExpect D lo hi Q (fun x ↦ φ x - m) = boxProbExpect D lo hi Q φ - m := by
  rw [boxProbExpect_sub hQ hφ continuous_const, boxProbExpect_const h hQ m]

/-! ## Section 2. Three families -/

/-- The second difference over three families of potentials of the free energy of the box at
    the dial `β`. -/
def freeSecondDiffFam (D : ℕ) (lo hi : ℝ) (Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ) (β : ℝ) : ℝ :=
  boxFreeEnergy D lo hi (Φp β) + boxFreeEnergy D lo hi (Φm β) -
    2 * boxFreeEnergy D lo hi (Φ₀ β)

/-- The second difference over three laws of the box means of three functions. -/
def meanSecondDiff3 (D : ℕ) (lo hi : ℝ) (Qm Q₀ Qp Gm G₀ Gp : (Fin D → ℝ) → ℝ) : ℝ :=
  boxProbExpect D lo hi Qp Gp + boxProbExpect D lo hi Qm Gm -
    2 * boxProbExpect D lo hi Q₀ G₀

/-- **The dial derivative of the second difference of the free energies of three families.**
    It is the second difference of the box means of the three derivatives in the dial under
    the three laws. -/
theorem hasDerivAt_freeSecondDiffFam (h : lo < hi)
    {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ}
    (hΦm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φm p.1 p.2)
    (hWm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wm p.1 p.2)
    (hdm : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φm σ x) (Wm τ x) τ)
    (hΦ₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₀ p.1 p.2)
    (hW₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W₀ p.1 p.2)
    (hd₀ : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₀ σ x) (W₀ τ x) τ)
    (hΦp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φp p.1 p.2)
    (hWp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wp p.1 p.2)
    (hdp : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φp σ x) (Wp τ x) τ) (κ : ℝ) :
    HasDerivAt (freeSecondDiffFam D lo hi Φm Φ₀ Φp)
      (meanSecondDiff3 D lo hi (Φm κ) (Φ₀ κ) (Φp κ) (Wm κ) (W₀ κ) (Wp κ)) κ := by
  have h1 : HasDerivAt
      (fun β : ℝ ↦ boxFreeEnergy D lo hi (Φp β) + boxFreeEnergy D lo hi (Φm β) -
        2 * boxFreeEnergy D lo hi (Φ₀ β))
      (boxProbExpect D lo hi (Φp κ) (Wp κ) + boxProbExpect D lo hi (Φm κ) (Wm κ) -
        2 * boxProbExpect D lo hi (Φ₀ κ) (W₀ κ)) κ :=
    ((hasDerivAt_boxFreeEnergy_family h hΦp hWp hdp κ).add
      (hasDerivAt_boxFreeEnergy_family h hΦm hWm hdm κ)).sub
        ((hasDerivAt_boxFreeEnergy_family h hΦ₀ hW₀ hd₀ κ).const_mul 2)
  exact h1

/-! ## Section 3. The levels and the error of the share -/

/-- The potential `κ (Q / κ)` is `Q`. -/
theorem scaled_div_eq (Q : (Fin D → ℝ) → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (fun x : Fin D → ℝ ↦ κ * (Q x / κ)) = Q := by
  funext x
  exact mul_div_cancel₀ _ hκ

/-- Under one law `Q`: the mean of `Q / κ` less a level plus the mean of `W - Q / κ` is the
    mean of `W` less the level. -/
theorem boxProbExpect_split (h : lo < hi) {Q W : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hW : Continuous W) (m κ : ℝ) :
    boxProbExpect D lo hi Q (fun x ↦ Q x / κ - m) +
        boxProbExpect D lo hi Q (fun x ↦ W x - Q x / κ) =
      boxProbExpect D lo hi Q W - m := by
  have c1 : Continuous fun x : Fin D → ℝ ↦ Q x / κ - m :=
    (hQ.div_const κ).sub continuous_const
  have c2 : Continuous fun x : Fin D → ℝ ↦ W x - Q x / κ := hW.sub (hQ.div_const κ)
  have e : (fun x : Fin D → ℝ ↦ Q x / κ - m + (W x - Q x / κ)) = fun x ↦ W x - m := by
    funext x
    ring
  rw [← boxProbExpect_add hQ c1 c2, e, boxProbExpect_sub_const h hQ hW m]

/-- The error of the share of three families at the dial `k`, with the levels `mm`, `m₀`,
    `mp`: the quantity `excessSecondDiff` of root 2054 at the energies `Φ k / k`, plus the
    second difference of the box means of the three functions `W k - Φ k / k`. -/
def shareErrorFam (D : ℕ) (lo hi : ℝ) (Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ)
    (mm m₀ mp k : ℝ) : ℝ :=
  excessSecondDiff D lo hi (fun x ↦ Φm k x / k) (fun x ↦ Φ₀ k x / k) (fun x ↦ Φp k x / k)
      mm m₀ mp k +
    meanSecondDiff3 D lo hi (Φm k) (Φ₀ k) (Φp k) (fun x ↦ Wm k x - Φm k x / k)
      (fun x ↦ W₀ k x - Φ₀ k x / k) (fun x ↦ Wp k x - Φp k x / k)

/-- **The second difference of the mean derivatives in the levels and the error of the
    share.** At a dial `κ ≠ 0` and for any three levels: the second difference of the box
    means of the three derivatives in the dial is the second difference of the levels plus
    `shareErrorFam`. -/
theorem meanSecondDiff3_eq_levels_add_shareError (h : lo < hi)
    {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ}
    (hΦm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φm p.1 p.2)
    (hWm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wm p.1 p.2)
    (hΦ₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₀ p.1 p.2)
    (hW₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W₀ p.1 p.2)
    (hΦp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φp p.1 p.2)
    (hWp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wp p.1 p.2)
    (mm m₀ mp : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    meanSecondDiff3 D lo hi (Φm κ) (Φ₀ κ) (Φp κ) (Wm κ) (W₀ κ) (Wp κ) =
      (mp + mm - 2 * m₀) + shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp κ := by
  have sp := boxProbExpect_split h (continuous_param_slice Φp hΦp κ)
    (continuous_param_slice Wp hWp κ) mp κ
  have sm := boxProbExpect_split h (continuous_param_slice Φm hΦm κ)
    (continuous_param_slice Wm hWm κ) mm κ
  have s0 := boxProbExpect_split h (continuous_param_slice Φ₀ hΦ₀ κ)
    (continuous_param_slice W₀ hW₀ κ) m₀ κ
  unfold shareErrorFam excessSecondDiff meanSecondDiff3
  rw [scaled_div_eq (Φp κ) hκ, scaled_div_eq (Φm κ) hκ, scaled_div_eq (Φ₀ κ) hκ]
  linarith

/-- **The error of the share of three families from its two parts.** If the quantity
    `excessSecondDiff` at the energies `Φ κ / κ` is at most `C₁ / κ ^ 2` and the second
    difference of the box means of the functions `W κ - Φ κ / κ` is at most `C₂ / κ ^ 2`, the
    error of the share is at most `(C₁ + C₂) / κ ^ 2`. -/
theorem abs_shareErrorFam_le {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ} (mm m₀ mp : ℝ)
    {κ C₁ C₂ : ℝ}
    (h1 : |excessSecondDiff D lo hi (fun x ↦ Φm κ x / κ) (fun x ↦ Φ₀ κ x / κ)
      (fun x ↦ Φp κ x / κ) mm m₀ mp κ| ≤ C₁ / κ ^ 2)
    (h2 : |meanSecondDiff3 D lo hi (Φm κ) (Φ₀ κ) (Φp κ) (fun x ↦ Wm κ x - Φm κ x / κ)
      (fun x ↦ W₀ κ x - Φ₀ κ x / κ) (fun x ↦ Wp κ x - Φp κ x / κ)| ≤ C₂ / κ ^ 2) :
    |shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp κ| ≤ (C₁ + C₂) / κ ^ 2 := by
  unfold shareErrorFam
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [add_div, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ## Section 4. The share of a rung and the law in the dial -/

/-- **THE SHARE OF A RUNG FOR THREE FAMILIES OF POTENTIALS.** For three families of potentials
    on one box, jointly continuous with jointly continuous derivatives in the dial, and levels
    with `0 < mp + mm - 2 m₀`: at a dial `κ ≠ 0` with the error of the share at most
    `C / κ ^ 2`, the second difference of the free energies has in the dial the derivative
    `(mp + mm - 2 m₀) (1 + ε)` with `|ε| ≤ C / (mp + mm - 2 m₀) / κ ^ 2`. -/
theorem exists_dial_share_error_fam (h : lo < hi)
    {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ}
    (hΦm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φm p.1 p.2)
    (hWm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wm p.1 p.2)
    (hdm : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φm σ x) (Wm τ x) τ)
    (hΦ₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₀ p.1 p.2)
    (hW₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W₀ p.1 p.2)
    (hd₀ : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₀ σ x) (W₀ τ x) τ)
    (hΦp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φp p.1 p.2)
    (hWp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wp p.1 p.2)
    (hdp : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φp σ x) (Wp τ x) τ)
    (mm m₀ mp : ℝ) {κ C : ℝ} (hκ : κ ≠ 0) (hq : 0 < mp + mm - 2 * m₀)
    (hε : |shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp κ| ≤ C / κ ^ 2) :
    ∃ ε : ℝ,
      HasDerivAt (freeSecondDiffFam D lo hi Φm Φ₀ Φp) ((mp + mm - 2 * m₀) * (1 + ε)) κ ∧
        |ε| ≤ C / (mp + mm - 2 * m₀) / κ ^ 2 := by
  refine ⟨shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp κ / (mp + mm - 2 * m₀), ?_, ?_⟩
  · refine (hasDerivAt_freeSecondDiffFam h hΦm hWm hdm hΦ₀ hW₀ hd₀ hΦp hWp hdp
      κ).congr_deriv ?_
    rw [meanSecondDiff3_eq_levels_add_shareError h hΦm hWm hΦ₀ hW₀ hΦp hWp mm m₀ mp hκ,
      mul_add, mul_one, mul_div_cancel₀ _ hq.ne']
  · rw [abs_div, abs_of_pos hq, div_right_comm]
    exact div_le_div_of_nonneg_right hε hq.le

/-- **The share of a rung for three families, from the two parts of its error.** With the
    quantity `excessSecondDiff` at the energies `Φ κ / κ` at most `C₁ / κ ^ 2` and the second
    difference of the box means of the functions `W κ - Φ κ / κ` at most `C₂ / κ ^ 2`:
    `|ε| ≤ (C₁ + C₂) / (mp + mm - 2 m₀) / κ ^ 2`. -/
theorem exists_dial_share_error_fam_of_parts (h : lo < hi)
    {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ}
    (hΦm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φm p.1 p.2)
    (hWm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wm p.1 p.2)
    (hdm : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φm σ x) (Wm τ x) τ)
    (hΦ₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₀ p.1 p.2)
    (hW₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W₀ p.1 p.2)
    (hd₀ : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₀ σ x) (W₀ τ x) τ)
    (hΦp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φp p.1 p.2)
    (hWp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wp p.1 p.2)
    (hdp : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φp σ x) (Wp τ x) τ)
    (mm m₀ mp : ℝ) {κ C₁ C₂ : ℝ} (hκ : κ ≠ 0) (hq : 0 < mp + mm - 2 * m₀)
    (h1 : |excessSecondDiff D lo hi (fun x ↦ Φm κ x / κ) (fun x ↦ Φ₀ κ x / κ)
      (fun x ↦ Φp κ x / κ) mm m₀ mp κ| ≤ C₁ / κ ^ 2)
    (h2 : |meanSecondDiff3 D lo hi (Φm κ) (Φ₀ κ) (Φp κ) (fun x ↦ Wm κ x - Φm κ x / κ)
      (fun x ↦ W₀ κ x - Φ₀ κ x / κ) (fun x ↦ Wp κ x - Φp κ x / κ)| ≤ C₂ / κ ^ 2) :
    ∃ ε : ℝ,
      HasDerivAt (freeSecondDiffFam D lo hi Φm Φ₀ Φp) ((mp + mm - 2 * m₀) * (1 + ε)) κ ∧
        |ε| ≤ (C₁ + C₂) / (mp + mm - 2 * m₀) / κ ^ 2 :=
  exists_dial_share_error_fam h hΦm hWm hdm hΦ₀ hW₀ hd₀ hΦp hWp hdp mm m₀ mp hκ hq
    (abs_shareErrorFam_le mm m₀ mp h1 h2)

/-- **The second difference of the free energies of three families is affine in the dial.**
    If the error of the share is at most `C / k ^ 2` at every dial `k` of `[κ₀, κ₁]`,
    `0 < κ₀`, the second difference of the free energies at `κ₁` less that at `κ₀` is
    `(κ₁ - κ₀)` times the second difference of the levels, up to `C (1 / κ₀ - 1 / κ₁)`. -/
theorem freeSecondDiffFam_affine_of_le_inv_sq (h : lo < hi)
    {Φm Φ₀ Φp Wm W₀ Wp : ℝ → (Fin D → ℝ) → ℝ}
    (hΦm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φm p.1 p.2)
    (hWm : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wm p.1 p.2)
    (hdm : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φm σ x) (Wm τ x) τ)
    (hΦ₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₀ p.1 p.2)
    (hW₀ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ W₀ p.1 p.2)
    (hd₀ : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₀ σ x) (W₀ τ x) τ)
    (hΦp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φp p.1 p.2)
    (hWp : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Wp p.1 p.2)
    (hdp : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φp σ x) (Wp τ x) τ)
    (mm m₀ mp : ℝ) {κ₀ κ₁ C : ℝ} (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁)
    (hε : ∀ k ∈ Set.Icc κ₀ κ₁,
      |shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp k| ≤ C / k ^ 2) :
    |freeSecondDiffFam D lo hi Φm Φ₀ Φp κ₁ - freeSecondDiffFam D lo hi Φm Φ₀ Φp κ₀ -
        (mp + mm - 2 * m₀) * (κ₁ - κ₀)| ≤ C * (1 / κ₀ - 1 / κ₁) := by
  refine abs_increment_sub_mul_le_of_le_inv_sq
    (F' := fun k ↦ meanSecondDiff3 D lo hi (Φm k) (Φ₀ k) (Φp k) (Wm k) (W₀ k) (Wp k)) h0 h01
    (fun k _ ↦ hasDerivAt_freeSecondDiffFam h hΦm hWm hdm hΦ₀ hW₀ hd₀ hΦp hWp hdp k)
    (fun k hk ↦ ?_)
  have hk0 : k ≠ 0 := (lt_of_lt_of_le h0 hk.1).ne'
  have e : meanSecondDiff3 D lo hi (Φm k) (Φ₀ k) (Φp k) (Wm k) (W₀ k) (Wp k) -
      (mp + mm - 2 * m₀) = shareErrorFam D lo hi Φm Φ₀ Φp Wm W₀ Wp mm m₀ mp k := by
    rw [meanSecondDiff3_eq_levels_add_shareError h hΦm hWm hΦ₀ hW₀ hΦp hWp mm m₀ mp hk0]
    ring
  exact le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) e) (hε k hk)

end

end Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
