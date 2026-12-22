/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D

/-!
# The convexity of a flat chain under a term of the outermost layer

Namespace `Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D`.

## What it binds

The flat chain `flatLayeredDensity`, its outermost layer `flatOuter` (root 1192), the midpoint
convexity `MidConvexOn` (root 868) and the chain convexity `FlatChainConvex`; the response of a
pickup to a term of the outermost layer of the module before
(`flatChain_response_to_outer_term`).

## What it proves

* `flatOuter_midpoint`, `flatOuter_mem_box`, `sum_sq_flatOuter_le`: the outermost layer of a
  midpoint is the midpoint of the outermost layers; it keeps the box; its squared distance is
  at most the squared distance of the flat vectors.
* `midConvexOn_comp_flatOuter`: a function of the outermost layer with the modulus `-c`,
  `c ≥ 0`, has the modulus `-c` on the flat box.
* `flatChainConvex_sub_outer`: if the chain with the outer potential `B₀` is midpoint convex
  with the modulus `κ` and `y ↦ -(σ V₀ y)` has the modulus `-c`, the chain with the outer
  potential `B₀ - σ V₀` is midpoint convex with the modulus `κ - c`.
* `midConvexOn_neg_mul_of_bounds`: if `V₀` and `-V₀` have the modulus `-cV` and `0 ≤ s`, the
  functions `-(s V₀)` and `-(-s V₀)` have the modulus `-(s cV)`.
* `flatChain_response_of_second_differences`: THE RESPONSE FROM ONE CONVEXITY. For a chain
  that is midpoint convex with the modulus `κ₀`, a term `V₀` of the outermost layer that is
  `Λ₀`-Lipschitz, bounded by `bV` and whose second differences are bounded by `cV` (the modulus
  `-cV` for `V₀` and for `-V₀`), and `s cV < κ₀`: the bounds of the covariance and of the
  coefficient of the order `2` of the module before hold with the modulus `κ₀ - s cV`.

## How it is used

The library proves the convexity of the chart potential of the fibre on a clean punctured
ring group at every exterior, with the modulus `kappaStapledChart` (root 940). With this
module the response of a pickup at the centre to a term of the outermost shell asks, beside
that convexity, bounds of the term alone: its Lipschitz constant, its supremum and its second
differences.

## Its strength

Every sequence of layer dimensions, every box, every `c ≥ 0`.
-/

namespace Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ResponseOfAPickupToATermOfTheOutermostLayerOnAFlatChain4D

set_option autoImplicit false

noncomputable section

/-- The outermost layer of a midpoint is the midpoint of the outermost layers. -/
theorem flatOuter_midpoint (D : ℕ → ℕ) :
    ∀ (K : ℕ) (z z' : Fin (flatDim D K) → ℝ),
      flatOuter D K (fun i ↦ (z i + z' i) / 2) =
        fun i ↦ (flatOuter D K z i + flatOuter D K z' i) / 2
  | 0, _, _ => rfl
  | K + 1, z, z' => by
      change flatOuter D K (flatTail D K (fun i ↦ (z i + z' i) / 2)) =
        fun i ↦ (flatOuter D K (flatTail D K z) i + flatOuter D K (flatTail D K z') i) / 2
      rw [← flatOuter_midpoint D K (flatTail D K z) (flatTail D K z')]
      rfl

/-- The outermost layer of a vector of the box is in the box. -/
theorem flatOuter_mem_box (D : ℕ → ℕ) {lo hi : ℝ} :
    ∀ (K : ℕ) (z : Fin (flatDim D K) → ℝ), (∀ idx, z idx ∈ Set.Icc lo hi) →
      ∀ i, flatOuter D K z i ∈ Set.Icc lo hi
  | 0, _, hz => hz
  | K + 1, z, hz => by
      change ∀ i, flatOuter D K (flatTail D K z) i ∈ Set.Icc lo hi
      exact flatOuter_mem_box D K (flatTail D K z) fun j ↦ hz (Fin.natAdd (D (K + 1)) j)

/-- The squared distance of the outermost layers is at most the squared distance of the flat
    vectors. -/
theorem sum_sq_flatOuter_le (D : ℕ → ℕ) :
    ∀ (K : ℕ) (z z' : Fin (flatDim D K) → ℝ),
      ∑ i : Fin (D 0), (flatOuter D K z i - flatOuter D K z' i) ^ 2 ≤
        ∑ idx : Fin (flatDim D K), (z idx - z' idx) ^ 2
  | 0, _, _ => le_rfl
  | K + 1, z, z' => by
      have hsplit : (∑ idx : Fin (D (K + 1) + flatDim D K), (z idx - z' idx) ^ 2) =
          (∑ i : Fin (D (K + 1)),
              (z (Fin.castAdd (flatDim D K) i) - z' (Fin.castAdd (flatDim D K) i)) ^ 2) +
            ∑ j : Fin (flatDim D K),
              (z (Fin.natAdd (D (K + 1)) j) - z' (Fin.natAdd (D (K + 1)) j)) ^ 2 :=
        Fin.sum_univ_add _
      have ih := sum_sq_flatOuter_le D K (flatTail D K z) (flatTail D K z')
      change ∑ i : Fin (D 0),
          (flatOuter D K (flatTail D K z) i - flatOuter D K (flatTail D K z') i) ^ 2 ≤
        ∑ idx : Fin (D (K + 1) + flatDim D K), (z idx - z' idx) ^ 2
      rw [hsplit]
      exact ih.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- A function of the outermost layer with the modulus `-c`, `c ≥ 0`, has the modulus `-c` on
    the flat box. -/
theorem midConvexOn_comp_flatOuter {D : ℕ → ℕ} {lo hi c : ℝ} (hc : 0 ≤ c) (K : ℕ)
    {W₀ : (Fin (D 0) → ℝ) → ℝ} (h : MidConvexOn (D 0) lo hi W₀ (-c)) :
    MidConvexOn (flatDim D K) lo hi (fun z ↦ W₀ (flatOuter D K z)) (-c) := by
  intro z z' hz hz'
  have h1 := h (flatOuter D K z) (flatOuter D K z') (flatOuter_mem_box D K z hz)
    (flatOuter_mem_box D K z' hz')
  rw [← flatOuter_midpoint D K z z'] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_sq_flatOuter_le D K z z')
    (by positivity : (0 : ℝ) ≤ c / 8)
  beta_reduce
  linarith

/-- The chain with the outer potential `B₀ - σ V₀` keeps the convexity of the chain with the
    outer potential `B₀`, up to the modulus of the term. -/
theorem flatChainConvex_sub_outer {D : ℕ → ℕ} {lo hi κ c σ : ℝ} (hc : 0 ≤ c)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ V₀ : (Fin (D 0) → ℝ) → ℝ} (K : ℕ) {J₀ : (Fin (D K) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D lo hi κ A (fun _ ↦ B₀) 0 K J₀)
    (hV : MidConvexOn (D 0) lo hi (fun y ↦ -(σ * V₀ y)) (-c)) :
    FlatChainConvex D lo hi (κ - c) A (fun _ ↦ fun y ↦ B₀ y - σ * V₀ y) 0 K J₀ := by
  have h2 := midConvexOn_comp_flatOuter hc K hV
  have h3 := MidConvexOn.add hfull0 h2
  intro z z' hz hz'
  have h4 := h3 z z' hz hz'
  beta_reduce at h4 ⊢
  rw [flatLayeredDensity_sub_outer A B₀ V₀ σ K 0 (fun i ↦ (z i + z' i) / 2),
    flatLayeredDensity_sub_outer A B₀ V₀ σ K 0 z, flatLayeredDensity_sub_outer A B₀ V₀ σ K 0 z']
  have e : (κ + -c) / 8 = (κ - c) / 8 := by ring
  rw [e] at h4
  linarith

/-- The two tilts of a term with bounded second differences. -/
theorem midConvexOn_neg_mul_of_bounds {n : ℕ} {lo hi cV s : ℝ} (hs : 0 ≤ s)
    {V₀ : (Fin n → ℝ) → ℝ} (hV : MidConvexOn n lo hi V₀ (-cV))
    (hV' : MidConvexOn n lo hi (fun y ↦ -V₀ y) (-cV)) :
    MidConvexOn n lo hi (fun y ↦ -(s * V₀ y)) (-(s * cV)) ∧
      MidConvexOn n lo hi (fun y ↦ -(-s * V₀ y)) (-(s * cV)) := by
  constructor
  · intro x y hx hy
    have h := mul_le_mul_of_nonneg_left (hV' x y hx hy) hs
    beta_reduce at h ⊢
    have e : -(s * cV) / 8 * ∑ i : Fin n, (x i - y i) ^ 2 =
        s * (-cV / 8 * ∑ i : Fin n, (x i - y i) ^ 2) := by ring
    rw [e]
    linarith
  · intro x y hx hy
    have h := mul_le_mul_of_nonneg_left (hV x y hx hy) hs
    beta_reduce at h ⊢
    have e : -(s * cV) / 8 * ∑ i : Fin n, (x i - y i) ^ 2 =
        s * (-cV / 8 * ∑ i : Fin n, (x i - y i) ^ 2) := by ring
    rw [e]
    linarith

/-- **The response of a pickup to a term of the outermost layer, from the convexity of one
    chain and bounds of the term.** -/
theorem flatChain_response_of_second_differences {D : ℕ → ℕ}
    {lo hi κ₀ ℓ Λ₀ BG bV cV R s : ℝ}
    (hlt : lo < hi) (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ₀) (hcV : 0 ≤ cV)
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
    (hV₀mid : MidConvexOn (D 0) lo hi V₀ (-cV))
    (hV₀mid' : MidConvexOn (D 0) lo hi (fun y ↦ -V₀ y) (-cV))
    {J₀ : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D lo hi κ₀ A (fun _ ↦ B₀) 0 (N + 1) J₀)
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, |G y| ≤ BG)
    (hR : 0 < R) (hRb : R * bV ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R)
    (hκ : s * cV < κ₀) :
    |boxCoeff (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) (fun z ↦ V₀ (flatOuter D (N + 1) z)) 1| ≤
        (2 * BG * (Real.exp (2 * (chainSlopeConst (κ₀ - s * cV) ℓ (s * Λ₀) N *
            (Real.sqrt (D (N + 1)) * (hi - lo)))) - 1) + 6 * BG * (s / R) ^ 3) / s ∧
      |boxCoeff (flatDim D (N + 1)) lo hi
          (fun z ↦ J (flatHead D (N + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) (fun z ↦ V₀ (flatOuter D (N + 1) z)) 2| ≤
        (2 * BG * (Real.exp (2 * (chainSlopeConst (κ₀ - s * cV) ℓ (s * Λ₀) N *
            (Real.sqrt (D (N + 1)) * (hi - lo)))) - 1) + 6 * BG * (s / R) ^ 3) / s ^ 2 := by
  have hsc : 0 ≤ s * cV := mul_nonneg hs.le hcV
  obtain ⟨hP, hM⟩ := midConvexOn_neg_mul_of_bounds hs.le hV₀mid hV₀mid'
  have hfull0' : FlatChainConvex D lo hi (κ₀ - s * cV) A (fun _ ↦ B₀) 0 (N + 1) J₀ :=
    MidConvexOn.mono hfull0 (by linarith)
  exact flatChain_response_to_outer_term hlt (by linarith) hℓ hΛ N hAc hX hB₀c hV₀c hV₀lip
    hV₀b hfull0' (flatChainConvex_sub_outer hsc (N + 1) hfull0 hP)
    (flatChainConvex_sub_outer hsc (N + 1) hfull0 hM) hJ hG hGb hR hRb hs hsR

end

end Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
