/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D

/-!
# The second difference of a pickup under a change of the outer potential on a flat chain

Namespace `Aperanton.SecondDifferenceOfAPickupUnderAChangeOfTheOuterPotentialOnAFlatChain4D`.

## What it binds

The flat chain `flatLayeredDensity` with its outer potential on the outermost layer
(`flatOuter`), the chain convexity `FlatChainConvex` and the slope constant `chainSlopeConst`;
the response of a pickup to a term of the outermost layer from one convexity (root 1987,
`flatChain_response_of_second_differences`); the covariance `boxCov`, the bracket `boxBracket`
and the second difference of a box mean at the scale `t` (the module before).

## What it proves

* `chainResponse κ ℓ Λ BG w s R N`: the number
  `2 BG (exp (2 chainSlopeConst κ ℓ (s Λ) N w) − 1) + 6 BG (s / R) ^ 3`.
* `flatChain_second_difference_le`: THE SECOND DIFFERENCE ON A CHAIN. Take a chain of `N + 2`
  layers that is midpoint convex with the modulus `κ₀` at the outer potential `B₀`, with
  couplings of the cross constant `ℓ`, and two changed outer potentials `B₀ − t U₊` and
  `B₀ − t U₋` whose changes cancel at the first order, `U₊ + U₋ = t U₂`. Let `U₊`, `U₋` be
  `Λ₁`-Lipschitz, bounded by `b₁`, with second differences bounded by `c₁`, and `U₂` be
  `Λ₂`-Lipschitz, bounded by `b₂`, with second differences bounded by `c₂`. For a continuous
  pickup `G` of the innermost layer with `|G| ≤ BG`, the sum of the box means of the pickup
  under the two changed chains minus twice its box mean under the chain is at most

  `t² (chainResponse (κ₀ − s₂ c₂) ℓ Λ₂ BG w s₂ R₂ N / s₂
        + chainResponse (κ₀ − s₁ c₁) ℓ Λ₁ BG w s₁ R₁ N / s₁ ^ 2 * 2) + 12 BG / R ^ 3`

  with `w = √(D (N+1)) (hi − lo)`, for every `R ≥ 2` with `R t b₁ ≤ 1/4` and every admitted
  `(R₁, s₁)`, `(R₂, s₂)`.

## How it is used

A change of a coarse link by `exp (± t X)` changes the outer potential of the chart of a ring
group round a pickup by `t` times two terms of the outermost shell that cancel at the first
order. The factor `√((ℓ² / (ℓ² + κ²)) ^ N)` of `chainSlopeConst` makes the two responses small
in the number of the layers, and `12 BG / R ^ 3` is of the order `t³`: the second variation of
the mean of the pickup in the coarse link falls geometrically in the number of the layers.

## Its strength

Every sequence of layer dimensions and every box; one convexity of the chain is asked.
-/

namespace Aperanton.SecondDifferenceOfAPickupUnderAChangeOfTheOuterPotentialOnAFlatChain4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D

set_option autoImplicit false

noncomputable section

/-- The bound of the response of a pickup to a term through `N` layers at the tilt `s`. -/
def chainResponse (κ ℓ Λ BG w s R : ℝ) (N : ℕ) : ℝ :=
  2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ (s * Λ) N * w)) - 1) + 6 * BG * (s / R) ^ 3

/-- **The second difference of the mean of a pickup under a change of the outer potential.** -/
theorem flatChain_second_difference_le {D : ℕ → ℕ}
    {lo hi κ₀ ℓ Λ₁ Λ₂ BG b₁ b₂ c₁ c₂ R R₁ R₂ s₁ s₂ t : ℝ}
    (hlt : lo < hi) (hℓ : 0 ≤ ℓ) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 0 ≤ t)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc lo hi) →
      (∀ j, y' j ∈ Set.Icc lo hi) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, x' i ∈ Set.Icc lo hi) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ Up Um U₂ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀)
    (hUpc : Continuous Up) (hUmc : Continuous Um) (hU₂c : Continuous U₂)
    (hUplip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |Up x - Up y| ≤ Λ₁ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hUmlip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |Um x - Um y| ≤ Λ₁ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hU₂lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |U₂ x - U₂ y| ≤ Λ₂ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hUpb : ∀ y, |Up y| ≤ b₁) (hUmb : ∀ y, |Um y| ≤ b₁) (hU₂b : ∀ y, |U₂ y| ≤ b₂)
    (hUpmid : MidConvexOn (D 0) lo hi Up (-c₁))
    (hUpmid' : MidConvexOn (D 0) lo hi (fun y ↦ -Up y) (-c₁))
    (hUmmid : MidConvexOn (D 0) lo hi Um (-c₁))
    (hUmmid' : MidConvexOn (D 0) lo hi (fun y ↦ -Um y) (-c₁))
    (hU₂mid : MidConvexOn (D 0) lo hi U₂ (-c₂))
    (hU₂mid' : MidConvexOn (D 0) lo hi (fun y ↦ -U₂ y) (-c₂))
    (hsum : ∀ y, Up y + Um y = t * U₂ y)
    {J₀ : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D lo hi κ₀ A (fun _ ↦ B₀) 0 (N + 1) J₀)
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, |G y| ≤ BG)
    (hR : 2 ≤ R) (hRb : R * (t * b₁) ≤ 1 / 4)
    (hR₁ : 0 < R₁) (hR₁b : R₁ * b₁ ≤ 1 / 4) (hs₁ : 0 < s₁) (hs₁R : 2 * s₁ ≤ R₁)
    (hκ₁ : s₁ * c₁ < κ₀)
    (hR₂ : 0 < R₂) (hR₂b : R₂ * b₂ ≤ 1 / 4) (hs₂ : 0 < s₂) (hs₂R : 2 * s₂ ≤ R₂)
    (hκ₂ : s₂ * c₂ < κ₀) :
    |boxProbExpect (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - t * Up y) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) +
        boxProbExpect (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - t * Um y) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        2 * boxProbExpect (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      t ^ 2 * (chainResponse (κ₀ - s₂ * c₂) ℓ Λ₂ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₂ R₂ N /
            s₂ +
          chainResponse (κ₀ - s₁ * c₁) ℓ Λ₁ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₁ R₁ N /
            s₁ ^ 2 * 2) + 12 * BG / R ^ 3 := by
  set Q₀ : (Fin (flatDim D (N + 1)) → ℝ) → ℝ :=
    fun z ↦ J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z with hQ₀
  set φ : (Fin (flatDim D (N + 1)) → ℝ) → ℝ := fun z ↦ G (flatHead D (N + 1) z) with hφ
  have hQ₀c : Continuous Q₀ :=
    (hJ.comp (continuous_flatHead D (N + 1))).add
      (continuous_flatLayeredDensity (B := fun _ ↦ B₀) (t := 0) hB₀c (N + 1) hAc)
  have hφc : Continuous φ := hG.comp (continuous_flatHead D (N + 1))
  have hUp' : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦ Up (flatOuter D (N + 1) z) :=
    hUpc.comp (continuous_flatOuter D (N + 1))
  have hUm' : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦ Um (flatOuter D (N + 1) z) :=
    hUmc.comp (continuous_flatOuter D (N + 1))
  have hU₂' : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦ U₂ (flatOuter D (N + 1) z) :=
    hU₂c.comp (continuous_flatOuter D (N + 1))
  -- the two changed chains are the chain minus `t` times the terms at the outermost layer
  have hchg : ∀ U : (Fin (D 0) → ℝ) → ℝ,
      (fun z : Fin (flatDim D (N + 1)) → ℝ ↦ J (flatHead D (N + 1) z) +
          flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - t * U y) (N + 1) 0 z) =
        fun z ↦ Q₀ z - t * U (flatOuter D (N + 1) z) := by
    intro U
    funext z
    rw [flatLayeredDensity_sub_outer A B₀ U t (N + 1) 0 z, hQ₀]
    ring
  rw [hchg Up, hchg Um]
  have hsd := boxProbExpect_second_difference_scaled_le hlt hQ₀c hφc hUp' hUm' hU₂' (a := BG)
    (b := b₁) (R := R) ht (fun x _ ↦ hGb _) (fun x _ ↦ hUpb _) (fun x _ ↦ hUmb _)
    (fun z ↦ hsum (flatOuter D (N + 1) z)) hR hRb
  -- the three responses
  have r₂ := (flatChain_response_of_second_differences hlt hℓ hΛ₂ hc₂ N hAc hX hB₀c hU₂c
    hU₂lip hU₂b hU₂mid hU₂mid' hfull0 hJ hG hGb hR₂ hR₂b hs₂ hs₂R hκ₂).1
  have rp := (flatChain_response_of_second_differences hlt hℓ hΛ₁ hc₁ N hAc hX hB₀c hUpc
    hUplip hUpb hUpmid hUpmid' hfull0 hJ hG hGb hR₁ hR₁b hs₁ hs₁R hκ₁).2
  have rm := (flatChain_response_of_second_differences hlt hℓ hΛ₁ hc₁ N hAc hX hB₀c hUmc
    hUmlip hUmb hUmmid hUmmid' hfull0 hJ hG hGb hR₁ hR₁b hs₁ hs₁R hκ₁).2
  rw [boxCoeff_one_eq_boxCov hlt hQ₀c hU₂' hφc (a := BG) (b := b₂) (fun x _ ↦ hGb _)
    (fun x _ ↦ hU₂b _)] at r₂
  rw [boxCoeff_two_eq hlt hQ₀c hUp' hφc (a := BG) (b := b₁) (fun x _ ↦ hGb _)
    (fun x _ ↦ hUpb _)] at rp
  rw [boxCoeff_two_eq hlt hQ₀c hUm' hφc (a := BG) (b := b₁) (fun x _ ↦ hGb _)
    (fun x _ ↦ hUmb _)] at rm
  have hrp : |boxBracket (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ Up (flatOuter D (N + 1) z))| ≤
      chainResponse (κ₀ - s₁ * c₁) ℓ Λ₁ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₁ R₁ N /
        s₁ ^ 2 * 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)] at rp
    exact rp
  have hrm : |boxBracket (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ Um (flatOuter D (N + 1) z))| ≤
      chainResponse (κ₀ - s₁ * c₁) ℓ Λ₁ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₁ R₁ N /
        s₁ ^ 2 * 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)] at rm
    exact rm
  have hr₂ : |boxCov (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ U₂ (flatOuter D (N + 1) z))| ≤
      chainResponse (κ₀ - s₂ * c₂) ℓ Λ₂ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₂ R₂ N / s₂ :=
    r₂
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  -- the triangle inequality
  set S := boxCov (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ U₂ (flatOuter D (N + 1) z)) +
    (boxBracket (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ Up (flatOuter D (N + 1) z)) +
      boxBracket (flatDim D (N + 1)) lo hi Q₀ φ (fun z ↦ Um (flatOuter D (N + 1) z))) / 2
    with hS
  have hSle : |S| ≤
      chainResponse (κ₀ - s₂ * c₂) ℓ Λ₂ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₂ R₂ N / s₂ +
        chainResponse (κ₀ - s₁ * c₁) ℓ Λ₁ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₁ R₁ N /
          s₁ ^ 2 * 2 := by
    rw [abs_le] at hr₂ hrp hrm ⊢
    constructor <;> linarith [hr₂.1, hr₂.2, hrp.1, hrp.2, hrm.1, hrm.2]
  have htS : |t ^ 2 * S| ≤ t ^ 2 *
      (chainResponse (κ₀ - s₂ * c₂) ℓ Λ₂ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₂ R₂ N / s₂ +
        chainResponse (κ₀ - s₁ * c₁) ℓ Λ₁ BG (Real.sqrt (D (N + 1)) * (hi - lo)) s₁ R₁ N /
          s₁ ^ 2 * 2) := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hSle ht2
  rw [abs_le] at hsd htS ⊢
  constructor <;> linarith [hsd.1, hsd.2, htS.1, htS.2]

end

end Aperanton.SecondDifferenceOfAPickupUnderAChangeOfTheOuterPotentialOnAFlatChain4D
