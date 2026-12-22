/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
import Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D

/-!
# The response of a pickup to a term of the outermost layer on a flat chain of layers

Namespace `Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D`.

## What it binds

The flat chain of layers `flatLayeredDensity` with its inner potential on the innermost layer
(`flatHead`) and its outer potential on the outermost layer (`flatOuter`, root 1192); the chain
convexity `FlatChainConvex` and the fading of a bounded pickup between two outer potentials
(`boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat`, root 911's chain); the
slope constant `chainSlopeConst`; the coefficients `boxCoeff` of root 1977 and the bound of
root 1980 (`boxCoeff_one_two_le_of_fading`).

## What it proves

* `flatLayeredDensity_sub_outer`: the chain with the outer potential `B₀ - σ V₀` is the chain
  with the outer potential `B₀` minus `σ V₀` at the outermost layer.
* `flatChain_tilt_fading`: for a chain of `N + 2` layers with couplings of the cross constant
  `ℓ`, whose densities with the outer potentials `B₀` and `B₀ - σ V₀` are midpoint convex with
  the modulus `κ`, a term `V₀` of the outermost layer that is `Λ₀`-Lipschitz, and a pickup `G`
  of the innermost layer bounded by `BG`: the box means of the pickup under the two densities
  differ by at most
  `2 BG (exp (2 chainSlopeConst κ ℓ (|σ| Λ₀) N √(D (N+1)) (hi - lo)) - 1)`.
* `flatChain_response_to_outer_term`: THE RESPONSE. With `ε` that bound at `σ = s`, `|V₀| ≤ bV`,
  `0 < R`, `R bV ≤ 1/4`, `0 < s`, `2 s ≤ R`: the covariance of the pickup with the term is at
  most `(ε + 6 BG (s/R)³) / s` and the coefficient of the order `2` of the mean of the pickup in
  the term at most `(ε + 6 BG (s/R)³) / s²`.

## How it is used

The library presents the chart potential of the fibre on a punctured ring group as such a
chain (`boxProbExpect_punctured_eq_flatLayered`, root 940), with the modulus `kappaStapledChart`.
`chainSlopeConst κ ℓ lam N = ℓ lam / κ √((ℓ² / (ℓ² + κ²)) ^ N)` is linear in `lam` and falls
geometrically in the number of the layers at every ratio of `ℓ` and `κ`. So the covariance and
the second response of a pickup at the centre with a term of the outermost shell fall
geometrically in the number of the shells between them, with no dimension of a shell in the
rate.

## Its strength

Every sequence of layer dimensions, every box; the convexity of the three chains is asked.
-/

namespace Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D

set_option autoImplicit false

noncomputable section

/-- The chain with the outer potential `B₀ - σ V₀` is the chain with the outer potential `B₀`
    minus `σ V₀` at the outermost layer. -/
theorem flatLayeredDensity_sub_outer {D : ℕ → ℕ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B₀ V₀ : (Fin (D 0) → ℝ) → ℝ) (σ : ℝ) :
    ∀ (n : ℕ) (t : ℝ) (z : Fin (flatDim D n) → ℝ),
      flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - σ * V₀ y) n t z =
        flatLayeredDensity D A (fun _ ↦ B₀) n t z - σ * V₀ (flatOuter D n z)
  | 0, _, _ => rfl
  | n + 1, t, z => by
      change A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - σ * V₀ y) n t (flatTail D n z) =
        (A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A (fun _ ↦ B₀) n t (flatTail D n z)) -
          σ * V₀ (flatOuter D n (flatTail D n z))
      rw [flatLayeredDensity_sub_outer A B₀ V₀ σ n t (flatTail D n z)]
      ring

/-- The fading of a bounded pickup of the innermost layer under a tilt of the outer potential
    by a Lipschitz term of the outermost layer. -/
theorem flatChain_tilt_fading {D : ℕ → ℕ} {lo hi κ ℓ Λ₀ BG : ℝ} (hlt : lo < hi) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ₀)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc lo hi) →
      (∀ j, y' j ∈ Set.Icc lo hi) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, x' i ∈ Set.Icc lo hi) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ V₀ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hV₀c : Continuous V₀)
    (hV₀lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |V₀ x - V₀ y| ≤ Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    {J₀ : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D lo hi κ A (fun _ ↦ B₀) 0 (N + 1) J₀)
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, |G y| ≤ BG) (σ : ℝ)
    (hfullσ : FlatChainConvex D lo hi κ A (fun _ ↦ fun y ↦ B₀ y - σ * V₀ y) 0 (N + 1) J₀) :
    |boxProbExpect (flatDim D (N + 1)) lo hi
          (fun z ↦ (J (flatHead D (N + 1) z) +
              flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z) -
            σ * V₀ (flatOuter D (N + 1) z))
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ (|σ| * Λ₀) N *
        (Real.sqrt (D (N + 1)) * (hi - lo)))) - 1) := by
  have hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |((B₀ x - σ * V₀ x) - B₀ x) - ((B₀ y - σ * V₀ y) - B₀ y)| ≤
        |σ| * Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by
    intro x y hx hy
    have e : ((B₀ x - σ * V₀ x) - B₀ x) - ((B₀ y - σ * V₀ y) - B₀ y) =
        -σ * (V₀ x - V₀ y) := by ring
    rw [e, abs_mul, abs_neg]
    calc |σ| * |V₀ x - V₀ y|
        ≤ |σ| * (Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hV₀lip x y hx hy) (abs_nonneg σ)
      _ = |σ| * Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by ring
  have h := boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat hlt hκ hℓ
    (mul_nonneg (abs_nonneg σ) hΛ) N hAc hX hB₀c
    (show Continuous fun y ↦ B₀ y - σ * V₀ y from hB₀c.sub (continuous_const.mul hV₀c))
    hdiff hfull0 hfullσ hJ hG (fun y _ ↦ hGb y)
  have hQσ : (fun z : Fin (flatDim D (N + 1)) → ℝ ↦
        (J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z) -
          σ * V₀ (flatOuter D (N + 1) z)) =
      fun z ↦ J (flatHead D (N + 1) z) +
        flatLayeredDensity D A (fun _ ↦ fun y ↦ B₀ y - σ * V₀ y) (N + 1) 0 z := by
    funext z
    rw [flatLayeredDensity_sub_outer A B₀ V₀ σ (N + 1) 0 z]
    ring
  rw [hQσ]
  exact h

/-- **The response of a pickup of the innermost layer to a term of the outermost layer.** -/
theorem flatChain_response_to_outer_term {D : ℕ → ℕ} {lo hi κ ℓ Λ₀ BG bV R s : ℝ}
    (hlt : lo < hi) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ₀)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc lo hi) →
      (∀ j, y' j ∈ Set.Icc lo hi) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, x' i ∈ Set.Icc lo hi) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ V₀ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hV₀c : Continuous V₀)
    (hV₀lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |V₀ x - V₀ y| ≤ Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hV₀b : ∀ y, |V₀ y| ≤ bV)
    {J₀ : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D lo hi κ A (fun _ ↦ B₀) 0 (N + 1) J₀)
    (hfullP : FlatChainConvex D lo hi κ A (fun _ ↦ fun y ↦ B₀ y - s * V₀ y) 0 (N + 1) J₀)
    (hfullM : FlatChainConvex D lo hi κ A (fun _ ↦ fun y ↦ B₀ y - -s * V₀ y) 0 (N + 1) J₀)
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, |G y| ≤ BG)
    (hR : 0 < R) (hRb : R * bV ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R) :
    |boxCoeff (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) (fun z ↦ V₀ (flatOuter D (N + 1) z)) 1| ≤
        (2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ (s * Λ₀) N *
            (Real.sqrt (D (N + 1)) * (hi - lo)))) - 1) + 6 * BG * (s / R) ^ 3) / s ∧
      |boxCoeff (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) (fun z ↦ V₀ (flatOuter D (N + 1) z)) 2| ≤
        (2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ (s * Λ₀) N *
            (Real.sqrt (D (N + 1)) * (hi - lo)))) - 1) + 6 * BG * (s / R) ^ 3) / s ^ 2 := by
  have hQc : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦
      J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z :=
    (hJ.comp (continuous_flatHead D (N + 1))).add
      (continuous_flatLayeredDensity (B := fun _ ↦ B₀) (t := 0) hB₀c (N + 1) hAc)
  have hVc : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦ V₀ (flatOuter D (N + 1) z) :=
    hV₀c.comp (continuous_flatOuter D (N + 1))
  have hGc : Continuous fun z : Fin (flatDim D (N + 1)) → ℝ ↦ G (flatHead D (N + 1) z) :=
    hG.comp (continuous_flatHead D (N + 1))
  have hp := flatChain_tilt_fading hlt hκ hℓ hΛ N hAc hX hB₀c hV₀c hV₀lip hfull0 hJ hG hGb s
    hfullP
  have hm := flatChain_tilt_fading hlt hκ hℓ hΛ N hAc hX hB₀c hV₀c hV₀lip hfull0 hJ hG hGb (-s)
    hfullM
  rw [abs_of_pos hs] at hp
  rw [abs_neg, abs_of_pos hs] at hm
  exact boxCoeff_one_two_le_of_fading hlt hQc hVc hGc (fun x _ ↦ hGb _) (fun x _ ↦ hV₀b _) hR
    hRb hs hsR hp hm

end

end Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D
