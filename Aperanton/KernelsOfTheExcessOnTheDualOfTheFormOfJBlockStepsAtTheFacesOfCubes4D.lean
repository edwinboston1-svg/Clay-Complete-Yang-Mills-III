/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DualOfTheFormOfJBlockStepsOnTheCurrentsOfTheFacesOfTwoCubesIsTheEntryOfTheFaces4D
import Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D

/-!
# The kernels of the excess on the dual of the form of J block steps, at the faces of cubes

Namespace `Aperanton.KernelsOfTheExcessOnTheDualOfTheFormOfJBlockStepsAtTheFacesOfCubes4D`.

## What it binds

The two-point law of the dual of the form of `J` block steps at the faces of two cubes
(`exists_two_point_window_cube_faces`, root 2622): the pairing `linkPair (h' 0) (u 0)` of the
current of a face with the potential, at the coarsest level, of the current of another face is
within `ε / |x|_∞⁴` of the entry `entry x q p` of the lattice projection (root 1788). The three
kernels in which the numbers of the excess of the third cumulant with the stress field
(`StressExcessAtLargeRungs`, root 2489) are read at the scale of the lattice: `pairKernel`
(root 1788), `planePairKernel` (root 2496) and `stressKernel` (root 2451), sums over the faces
of two or three cubes of products of two or three entries. The size of an entry
(`entry_near_pim`, root 2416; `abs_pim_le`, root 2350) and the limits of the kernels
(`tendsto_pairKernel`, root 2350; `tendsto_stressPairKernel`, root 2496; `stress_axis_kernel`,
root 2451).

## What it holds

1. RULES OF NUMBERS AND OF SUMS OVER THE FACES (`sq_sub_sq_scaled`, `prod_three_scaled`,
   `abs_weighted_double_sum_le`, `abs_weighted_triple_sum_le`, `weighted_double_sub_mul`,
   `weighted_triple_sub_mul`, `natAbs_cast_pow_four`). Two numbers with `|a - b| s ≤ η` and
   `|b| s ≤ B` have `|a² - b²| s² ≤ η (η + 2 B)`; three pairs with `|aᵢ - bᵢ| sᵢ ≤ η ≤ 1` and
   `|bᵢ| sᵢ ≤ 5` have `|a₁ a₂ a₃ - b₁ b₂ b₃| s₁ s₂ s₃ ≤ 91 η`; a sum over two faces of terms of
   size `δ` with weights of size one is at most `576 δ`, over three faces `13824 δ`.
2. THE SIZE OF AN ENTRY AND TWO RULES OF THE NORMS (`exists_entry_scaled_le`,
   `exists_radius_of_tendsto`, `normSq_pow_four_mul_le`). Beyond a radius every entry has
   `|entry x q p| |x|_∞⁴ ≤ 5`; a function of `ℤ⁴` with a limit along the cofinite filter is
   within `ε` of it beyond a radius; `|x|⁸ d ≤ 256 δ` when `d |x|_∞⁸ ≤ δ`, `|x|` the Euclidean
   norm.
3. THE CHAIN OF A PLAQUETTE AND THE THREE KERNELS OF CHAINS (`PlaqChain`,
   `chainPlanePairKernel`, `chainPairKernel`, `chainStressKernel`, `chainPlanePairKernel_third`,
   `chainPlanePairKernel_of_entry`, `chainStressKernel_of_entry`). `PlaqChain J aSeq P h u`:
   `h 0` is the current of the plaquette `P` of the coarsest lattice, `h (i + 1)` a pull of
   `h i` for `i < J`, `u` the chain of the potentials of `h`
   (`u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` for `i < J`), the finest one under the curl
   form: the hypotheses of root 2622 on one face. For families of chains of the faces of cubes
   the three kernels of chains are the sums of roots 1788, 2496 and 2451 with the pairing
   `linkPair (h q 0) (u p 0)` in the place of the entry.
4. THE WINDOWS (`exists_chain_entry_window`, `exists_plane_pair_window`, `exists_pair_window`,
   `exists_stress_window`). For every `ε > 0` there are `Rsep K : ℕ` such that on every cubic
   torus of the side `M₀`, at every depth `J`, for every `aSeq` and all chains of the faces of
   the cubes at `z` and `z + x` with `Rsep ≤ |x|_∞` and `K |x|_∞ ≤ M₀`:

       |chainPlanePairKernel σ τ - planePairKernel σ τ x| |x|_∞⁸ ≤ ε

   for weights of the planes of size at most one, and
   `|chainPairKernel - pairKernel x| |x|_∞⁸ ≤ ε`. For the cubes at `z + x₁`, `z + x₂`, `z + x₃`
   with the three differences in the window:

       |chainStressKernel - stressKernel x₁ x₂ x₃| (|x₂ - x₁|_∞ |x₃ - x₂|_∞ |x₁ - x₃|_∞)⁴ ≤ ε.

5. THE LIMITS AND THE FLOOR (`exists_chainPair_limit`, `exists_chainStressPair_limit`,
   `exists_chainStress_axis_floor`). On such windows `|x|⁸ chainPairKernel` is within `ε` of
   `1 / (16 π⁴)` and `|x|⁸ chainPlanePairKernel sg0 sg0` is within `ε` of `stressLimit x`; at
   three positions `n₁`, `n₂`, `n₃` of the axis `0` with the three differences in the window,
   the fourth power of the product of the three differences times `chainStressKernel` is at
   least `stressFloor / 2`.

## From which hypotheses

The chains of the faces of the cubes (the hypotheses of root 2622, face by face) and the window
`Rsep ≤ |x|_∞`, `K |x|_∞ ≤ M₀`. The bounds hold no `J` and no `aSeq`; the statements name no
weight and no coupling.

## The constants at the values the hypotheses force

The pair windows take the law of root 2622 at `η = min 1 (ε / 38)`: with `|entry| |x|_∞⁴ ≤ 5`
the error is at most `(3 / 512) · 576 · η (η + 10) ≤ (27 / 8) · 11 η`. The stress window takes
it at `η = min 1 (ε / 103)`: the error is at most `(3 / 36864) · 13824 · 91 η = (9 / 8) · 91 η`.
The limits take the windows at `ε / 512`, the factor `256 = 4⁴` standing between the eighth
powers of the two norms, and the limit of the lattice kernel at `ε / 2`. The numbers:
`1 / (16 π⁴)` is about `6.4 · 10⁻⁴`; `stressLimit` is `9 / (16 π⁴)`, about `5.8 · 10⁻³`, on the
axis and at least `6 / (16 π⁴)` in the cone `15 |x|² ≤ 16 x₀²` (root 2496);
`stressFloor = 3 / 36864 · 23000 / (4 π²)³` is about `3.0 · 10⁻⁵` (root 2451).

## The controls

`chainPlanePairKernel_third`: with the weight `1 / 3` on every plane the kernel of chains of
two weighted cubes is the pair kernel of chains, as for the lattice kernels
(`planePairKernel_third`, root 2496). `chainPlanePairKernel_of_entry`,
`chainStressKernel_of_entry`: when the pairings are the entries themselves the kernels of
chains are the kernels of the lattice. In `sq_sub_sq_scaled` at `b = 0` the bound is `η²`, the
square of the bound of `a`.

## The row

Root 2622 holds the law at one pair of faces. Roots 1788, 2496 and 2451 hold the three kernels
as sums over the faces of products of entries, and the laws of Wilson's weight at the scale of
the lattice in which `β²` times a covariance and `β³` times a third cumulant are within their
costs of those kernels (`cube_pair`, `plane_pair`, `stress_cube_cube`). Searched on 2026-12-25:
among the modules that name `linkPair`, root 2622 alone names a kernel of the faces.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489). The term of a level of each of
its three numbers (root 2597) is read under the weight of the level, whose Gaussian part is
`exp (-(κ / 2) Q)` with `Q` the form of the block steps below the level; `κ` times its
covariance of the curls at two faces is the pairing `linkPair (h' 0) (u 0)` of this text. With
this text the three kernels of that Gaussian part have, at every depth, the limits and the
floor of the kernels of the lattice.

## The names it supplies

`sq_sub_sq_scaled`; `prod_three_scaled`; `abs_weighted_double_sum_le`;
`abs_weighted_triple_sum_le`; `weighted_double_sub_mul`; `weighted_triple_sub_mul`;
`natAbs_cast_pow_four`; `exists_entry_scaled_le`; `exists_radius_of_tendsto`;
`normSq_pow_four_mul_le`; `PlaqChain`; `chainPlanePairKernel`; `chainPairKernel`;
`chainStressKernel`; `chainPlanePairKernel_third`; `chainPlanePairKernel_of_entry`;
`chainStressKernel_of_entry`; `exists_chain_entry_window`; `exists_plane_pair_window`;
`exists_pair_window`; `exists_stress_window`; `exists_chainPair_limit`;
`exists_chainStressPair_limit`; `exists_chainStress_axis_floor`.

## The domain of the statements

Every cubic torus, every depth `J`, every sequence `aSeq`; currents and potentials with real
values.
-/

set_option autoImplicit false

namespace Aperanton.KernelsOfTheExcessOnTheDualOfTheFormOfJBlockStepsAtTheFacesOfCubes4D

open Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D (CubeFace4D card_cubeFace4D)
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry pairKernel)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (atSite_add)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (tile)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le normSq_nonneg sq_infNorm_le_normSq)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
  (pim abs_pim_le tendsto_pairKernel)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_sub infNorm_ax entry_near_pim)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 abs_sg0 stressKernel stressKernel_eq stress_axis_kernel stressFloor stressFloor_pos)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (planePairKernel planePairKernel_third stressLimit tendsto_stressPairKernel)
open Aperanton.DualOfTheFormOfJBlockStepsOnTheFacesOfTwoCubes4D
  (exists_two_point_window_cube_faces)
open scoped Real

noncomputable section

/-! ## Section 1. Rules of numbers and of sums over the faces -/

/-- Two numbers whose difference times a scale `s ≥ 0` is at most `η`, the second times the
    scale at most `B`: the difference of their squares times `s²` is at most `η (η + 2 B)`. -/
theorem sq_sub_sq_scaled {a b s η B : ℝ} (hs : 0 ≤ s) (h : |a - b| * s ≤ η)
    (hb : |b| * s ≤ B) : |a ^ 2 - b ^ 2| * s ^ 2 ≤ η * (η + 2 * B) := by
  have hη : 0 ≤ η := le_trans (mul_nonneg (abs_nonneg _) hs) h
  have h3 : |a + b| ≤ |a - b| + 2 * |b| := by
    calc |a + b| = |(a - b) + 2 * b| := by
          congr 1
          ring
      _ ≤ |a - b| + |2 * b| := abs_add_le _ _
      _ = |a - b| + 2 * |b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |a + b| * s ≤ η + 2 * B := by
    calc |a + b| * s ≤ (|a - b| + 2 * |b|) * s := mul_le_mul_of_nonneg_right h3 hs
      _ = |a - b| * s + 2 * (|b| * s) := by ring
      _ ≤ η + 2 * B := by linarith
  have e : |a ^ 2 - b ^ 2| * s ^ 2 = (|a - b| * s) * (|a + b| * s) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
    ring
  rw [e]
  exact mul_le_mul h h2 (mul_nonneg (abs_nonneg _) hs) hη

/-- Three pairs of numbers, each difference times its scale at most `η ≤ 1` and each second
    number times its scale at most `5`: the difference of the two products times the product
    of the scales is at most `91 η`. -/
theorem prod_three_scaled {a₁ a₂ a₃ b₁ b₂ b₃ s₁ s₂ s₃ η : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₃ : 0 ≤ s₃) (hη1 : η ≤ 1)
    (h₁ : |a₁ - b₁| * s₁ ≤ η) (h₂ : |a₂ - b₂| * s₂ ≤ η) (h₃ : |a₃ - b₃| * s₃ ≤ η)
    (k₁ : |b₁| * s₁ ≤ 5) (k₂ : |b₂| * s₂ ≤ 5) (k₃ : |b₃| * s₃ ≤ 5) :
    |a₁ * a₂ * a₃ - b₁ * b₂ * b₃| * (s₁ * s₂ * s₃) ≤ 91 * η := by
  have hη : 0 ≤ η := le_trans (mul_nonneg (abs_nonneg _) hs₁) h₁
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = a₁ * s₁ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = a₂ * s₂ := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = a₃ * s₃ := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = b₁ * s₁ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, B₂ = b₂ * s₂ := ⟨_, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B₃ : ℝ, B₃ = b₃ * s₃ := ⟨_, rfl⟩
  have d₁ : |A₁ - B₁| ≤ η := by
    rw [hA₁, hB₁, ← sub_mul, abs_mul, abs_of_nonneg hs₁]
    exact h₁
  have d₂ : |A₂ - B₂| ≤ η := by
    rw [hA₂, hB₂, ← sub_mul, abs_mul, abs_of_nonneg hs₂]
    exact h₂
  have d₃ : |A₃ - B₃| ≤ η := by
    rw [hA₃, hB₃, ← sub_mul, abs_mul, abs_of_nonneg hs₃]
    exact h₃
  have e₁ : |B₁| ≤ 5 := by
    rw [hB₁, abs_mul, abs_of_nonneg hs₁]
    exact k₁
  have e₂ : |B₂| ≤ 5 := by
    rw [hB₂, abs_mul, abs_of_nonneg hs₂]
    exact k₂
  have f₂ : |A₂| ≤ 6 := by
    have h : |A₂| ≤ |A₂ - B₂| + |B₂| := by
      calc |A₂| = |(A₂ - B₂) + B₂| := by rw [sub_add_cancel]
        _ ≤ |A₂ - B₂| + |B₂| := abs_add_le _ _
    linarith
  have f₃ : |A₃| ≤ 6 := by
    have e₃ : |B₃| ≤ 5 := by
      rw [hB₃, abs_mul, abs_of_nonneg hs₃]
      exact k₃
    have h : |A₃| ≤ |A₃ - B₃| + |B₃| := by
      calc |A₃| = |(A₃ - B₃) + B₃| := by rw [sub_add_cancel]
        _ ≤ |A₃ - B₃| + |B₃| := abs_add_le _ _
    linarith
  have key : (a₁ * a₂ * a₃ - b₁ * b₂ * b₃) * (s₁ * s₂ * s₃) =
      (A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃) := by
    rw [hA₁, hA₂, hA₃, hB₁, hB₂, hB₃]
    ring
  have hs : 0 ≤ s₁ * s₂ * s₃ := mul_nonneg (mul_nonneg hs₁ hs₂) hs₃
  have habs : |a₁ * a₂ * a₃ - b₁ * b₂ * b₃| * (s₁ * s₂ * s₃) =
      |(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)| := by
    rw [← key, abs_mul, abs_of_nonneg hs]
  have t₁ : |(A₁ - B₁) * A₂ * A₃| ≤ η * 6 * 6 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul d₁ f₂ (abs_nonneg _) hη) f₃ (abs_nonneg _)
      (mul_nonneg hη (by norm_num))
  have t₂ : |B₁ * (A₂ - B₂) * A₃| ≤ 5 * η * 6 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul e₁ d₂ (abs_nonneg _) (by norm_num)) f₃ (abs_nonneg _)
      (mul_nonneg (by norm_num) hη)
  have t₃ : |B₁ * B₂ * (A₃ - B₃)| ≤ 5 * 5 * η := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul e₁ e₂ (abs_nonneg _) (by norm_num)) d₃ (abs_nonneg _)
      (by norm_num)
  rw [habs]
  calc |(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)|
      ≤ |(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃| + |B₁ * B₂ * (A₃ - B₃)| := abs_add_le _ _
    _ ≤ |(A₁ - B₁) * A₂ * A₃| + |B₁ * (A₂ - B₂) * A₃| + |B₁ * B₂ * (A₃ - B₃)| := by
        linarith [abs_add_le ((A₁ - B₁) * A₂ * A₃) (B₁ * (A₂ - B₂) * A₃)]
    _ ≤ η * 6 * 6 + 5 * η * 6 + 5 * 5 * η := add_le_add (add_le_add t₁ t₂) t₃
    _ = 91 * η := by ring

/-- A sum over two faces of terms of size at most `δ`, with weights of size at most one, is at
    most `576 δ` in size. -/
theorem abs_weighted_double_sum_le {w D : CubeFace4D → CubeFace4D → ℝ} {δ : ℝ}
    (hw : ∀ q p : CubeFace4D, |w q p| ≤ 1) (hD : ∀ q p : CubeFace4D, |D q p| ≤ δ) :
    |∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * D q p| ≤ 576 * δ := by
  calc |∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * D q p|
      ≤ ∑ _q : CubeFace4D, ∑ _p : CubeFace4D, δ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
            rw [abs_mul]
            calc |w q p| * |D q p| ≤ 1 * δ :=
                  mul_le_mul (hw q p) (hD q p) (abs_nonneg _) zero_le_one
              _ = δ := one_mul δ))
    _ = 576 * δ := by
        simp only [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
        push_cast
        ring

/-- A sum over three faces of terms of size at most `δ`, with weights of size at most one, is
    at most `13824 δ` in size. -/
theorem abs_weighted_triple_sum_le {w : CubeFace4D → ℝ}
    {D : CubeFace4D → CubeFace4D → CubeFace4D → ℝ} {δ : ℝ}
    (hw : ∀ p : CubeFace4D, |w p| ≤ 1) (hD : ∀ p q r : CubeFace4D, |D p q r| ≤ δ) :
    |∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * D p q r| ≤ 13824 * δ := by
  calc |∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * D p q r|
      ≤ ∑ _p : CubeFace4D, ∑ _q : CubeFace4D, ∑ _r : CubeFace4D, δ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by
              rw [abs_mul]
              calc |w p| * |D p q r| ≤ 1 * δ :=
                    mul_le_mul (hw p) (hD p q r) (abs_nonneg _) zero_le_one
                _ = δ := one_mul δ)))
    _ = 13824 * δ := by
        simp only [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
        push_cast
        ring

/-- The difference of two weighted sums over two faces, times a scale. -/
theorem weighted_double_sub_mul (c s : ℝ) (w A E : CubeFace4D → CubeFace4D → ℝ) :
    (c * ∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * A q p -
        c * ∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * E q p) * s =
      c * ∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * ((A q p - E q p) * s) := by
  have h : ∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * ((A q p - E q p) * s) =
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * A q p -
        ∑ q : CubeFace4D, ∑ p : CubeFace4D, w q p * E q p) * s := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h]
  ring

/-- The difference of two weighted sums over three faces, times a scale. -/
theorem weighted_triple_sub_mul (c s : ℝ) (w : CubeFace4D → ℝ)
    (A E : CubeFace4D → CubeFace4D → CubeFace4D → ℝ) :
    (c * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * A p q r -
        c * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * E p q r) * s =
      c * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D,
        w p * ((A p q r - E p q r) * s) := by
  have h : ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D,
      w p * ((A p q r - E p q r) * s) =
      (∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * A p q r -
        ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D, w p * E p q r) * s := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h]
  ring

/-- The fourth power of the size of an integer is the fourth power of the integer. -/
theorem natAbs_cast_pow_four (n : ℤ) : ((n.natAbs : ℕ) : ℝ) ^ 4 = ((n : ℤ) : ℝ) ^ 4 := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  have e : |((n : ℤ) : ℝ)| ^ 4 = (|((n : ℤ) : ℝ)| ^ 2) ^ 2 := by ring
  rw [e, sq_abs]
  ring

/-! ## Section 2. The size of an entry and two rules of the norms -/

/-- Beyond a radius every entry of the lattice projection between two faces of two cubes, times
    the fourth power of the sup norm of the displacement, is at most `5` in size. -/
theorem exists_entry_scaled_le :
    ∃ R : ℕ, ∀ x : SiteZ4, R ≤ infNormZ4 x → ∀ q p : CubeFace4D,
      |entry x q p| * (infNormZ4 x : ℝ) ^ 4 ≤ 5 := by
  obtain ⟨R, hR⟩ := entry_near_pim (ε₁ := 1) one_pos
  refine ⟨R, fun x hx q p ↦ ?_⟩
  have h1 := hR x hx q p
  have h2 := abs_pim_le q.1.2 p.1.2 x
  have h3 : |normSq x ^ 2 * entry x q p| ≤ 5 := by
    have h4 : |normSq x ^ 2 * entry x q p| ≤
        |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| + |pim q.1.2 p.1.2 x| := by
      calc |normSq x ^ 2 * entry x q p|
          = |(normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) + pim q.1.2 p.1.2 x| := by
            rw [sub_add_cancel]
        _ ≤ |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| + |pim q.1.2 p.1.2 x| :=
            abs_add_le _ _
    linarith
  have h5 : (infNormZ4 x : ℝ) ^ 4 ≤ normSq x ^ 2 := by
    have h6 := sq_infNorm_le_normSq x
    have h7 : (0 : ℝ) ≤ (infNormZ4 x : ℝ) ^ 2 := sq_nonneg _
    calc (infNormZ4 x : ℝ) ^ 4 = ((infNormZ4 x : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ normSq x ^ 2 := pow_le_pow_left₀ h7 h6 2
  calc |entry x q p| * (infNormZ4 x : ℝ) ^ 4 ≤ |entry x q p| * normSq x ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    _ = |normSq x ^ 2 * entry x q p| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (normSq x))]
        ring
    _ ≤ 5 := h3

/-- A function of `ℤ⁴` with a limit along the cofinite filter is within `ε` of the limit beyond
    a radius of the sup norm. -/
theorem exists_radius_of_tendsto {f : SiteZ4 → ℝ} {l : ℝ} (h : Tendsto f cofinite (𝓝 l))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ, ∀ x : SiteZ4, R ≤ infNormZ4 x → |f x - l| < ε := by
  have hk := (Metric.tendsto_nhds.mp h) ε hε
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx ↦ Finset.le_sup hx⟩
  refine ⟨K + 1, fun x hx ↦ ?_⟩
  have hxk : dist (f x) l < ε := by
    by_contra hcon
    have h1 := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq] at hxk
  exact hxk

/-- From a bound with the eighth power of the sup norm to a bound with the fourth power of the
    square of the Euclidean norm. -/
theorem normSq_pow_four_mul_le {x : SiteZ4} {d δ : ℝ} (hd : 0 ≤ d)
    (h : d * (infNormZ4 x : ℝ) ^ 8 ≤ δ) : normSq x ^ 4 * d ≤ 256 * δ := by
  have h1 := normSq_le x
  have h0 := normSq_nonneg x
  have h2 : normSq x ^ 4 ≤ (4 * (infNormZ4 x : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
  have h3 : (4 * (infNormZ4 x : ℝ) ^ 2) ^ 4 = 256 * (infNormZ4 x : ℝ) ^ 8 := by ring
  rw [h3] at h2
  calc normSq x ^ 4 * d ≤ 256 * (infNormZ4 x : ℝ) ^ 8 * d := mul_le_mul_of_nonneg_right h2 hd
    _ = 256 * (d * (infNormZ4 x : ℝ) ^ 8) := by ring
    _ ≤ 256 * δ := mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## Section 3. The chain of a plaquette and the three kernels of chains -/

section Chains

variable {M₀ : ℕ} [NeZero M₀]

/-- **The chain of a plaquette through `J` levels**: `h 0` is the current of the plaquette `P`
    of the coarsest lattice, `h (i + 1)` a pull of `h i` for `i < J`, `u` the chain of the
    potentials of `h`, the finest one under the curl form. -/
def PlaqChain (J : ℕ) (aSeq : ℕ → ℝ) (P : Plaquette4D (cube4 M₀))
    (h u : ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ) : Prop :=
  (∀ Y : Link4D (cube4 M₀) → ℝ, linkPair (h 0) Y = linPlaqCurl Y P) ∧
    (∀ i, i < J → IsPull (h i) (h (i + 1))) ∧
    (∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i (cube4 M₀)) (u (i + 1)) + (aSeq i)⁻¹ • h i) ∧
    ∀ Y : Link4D (scaleBox4D J (cube4 M₀)) → ℝ, linkPair (h J) Y = curlPair (u J) Y

/-- **The kernel of chains of two cubes with weights on the planes**: `3 / 512` of the sum over
    the faces of the two cubes of the product of the weights times the square of the pairing
    of the current of a face of the first cube with the potential of a face of the second. -/
def chainPlanePairKernel (σ τ : Plane → ℝ)
    (h₁ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ) : ℝ :=
  (3 / 512 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
    σ q.1.2 * τ p.1.2 * linkPair (h₁ q 0) (u₂ p 0) ^ 2

/-- **The pair kernel of chains of two cubes**: `1 / 1536` of the sum over the faces of the two
    cubes of the squares of the pairings. -/
def chainPairKernel
    (h₁ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ) : ℝ :=
  (1 / 1536 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, linkPair (h₁ q 0) (u₂ p 0) ^ 2

/-- **The kernel of chains of a stress cube and two cubes**: the signed sum over the faces of
    three cubes of the triangles of the pairings. -/
def chainStressKernel
    (h₁ u₁ h₂ u₂ h₃ u₃ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ) : ℝ :=
  -(3 / 36864 : ℝ) * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D,
    sg0 p.1.2 * (linkPair (h₁ p 0) (u₂ q 0) * linkPair (h₂ q 0) (u₃ r 0) *
      linkPair (h₃ r 0) (u₁ p 0))

/-- A KNOWN ANSWER: with the weight `1 / 3` on every plane the kernel of chains of two weighted
    cubes is the pair kernel of chains. -/
theorem chainPlanePairKernel_third
    (h₁ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ) :
    chainPlanePairKernel (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) h₁ u₂ = chainPairKernel h₁ u₂ := by
  have e : ∑ q : CubeFace4D, ∑ p : CubeFace4D,
      (1 / 3 : ℝ) * (1 / 3) * linkPair (h₁ q 0) (u₂ p 0) ^ 2 =
      1 / 9 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, linkPair (h₁ q 0) (u₂ p 0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  change (3 / 512 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
      (1 / 3 : ℝ) * (1 / 3) * linkPair (h₁ q 0) (u₂ p 0) ^ 2 =
    1 / 1536 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, linkPair (h₁ q 0) (u₂ p 0) ^ 2
  rw [e]
  ring

/-- When the pairings are the entries of the lattice projection, the kernel of chains of two
    weighted cubes is the kernel of the lattice. -/
theorem chainPlanePairKernel_of_entry {σ τ : Plane → ℝ} {x : SiteZ4}
    {h₁ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ}
    (h : ∀ q p : CubeFace4D, linkPair (h₁ q 0) (u₂ p 0) = entry x q p) :
    chainPlanePairKernel σ τ h₁ u₂ = planePairKernel σ τ x := by
  unfold chainPlanePairKernel planePairKernel
  simp only [h]

/-- When the pairings are the entries of the lattice projection, the kernel of chains of a
    stress cube and two cubes is the kernel of the lattice. -/
theorem chainStressKernel_of_entry {x₁ x₂ x₃ : SiteZ4}
    {h₁ u₁ h₂ u₂ h₃ u₃ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ}
    (h₁₂ : ∀ p q : CubeFace4D, linkPair (h₁ p 0) (u₂ q 0) = entry (x₂ - x₁) p q)
    (h₂₃ : ∀ q r : CubeFace4D, linkPair (h₂ q 0) (u₃ r 0) = entry (x₃ - x₂) q r)
    (h₃₁ : ∀ r p : CubeFace4D, linkPair (h₃ r 0) (u₁ p 0) = entry (x₁ - x₃) r p) :
    chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ = stressKernel x₁ x₂ x₃ := by
  rw [stressKernel_eq]
  unfold chainStressKernel
  simp only [h₁₂, h₂₃, h₃₁]

end Chains

/-! ## Section 4. The windows -/

/-- **The pairing of the chains of two faces of two cubes on the window**: within `ε` of the
    entry after the scale `|x|_∞⁴`, the entry itself at most `5` after that scale. -/
theorem exists_chain_entry_window {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x : SiteZ4) (q p : CubeFace4D)
      (h' u' h u : ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      PlaqChain J aSeq (tile z q) h' u' → PlaqChain J aSeq (tile (atSite z x) p) h u →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |linkPair (h' 0) (u 0) - entry x q p| * (infNormZ4 x : ℝ) ^ 4 ≤ ε ∧
        |entry x q p| * (infNormZ4 x : ℝ) ^ 4 ≤ 5 := by
  obtain ⟨R₁, K, hR⟩ := exists_two_point_window_cube_faces hε
  obtain ⟨R₂, hE⟩ := exists_entry_scaled_le
  refine ⟨max R₁ R₂, K, ?_⟩
  intro M₀ J _ aSeq z x q p h' u' h u hc' hc hRx hK
  obtain ⟨c1', c2', -, c4'⟩ := hc'
  obtain ⟨c1, c2, c3, c4⟩ := hc
  exact ⟨hR M₀ J aSeq h h' u u' z x q p c1 c1' c2 c2' c3 c4 c4'
    ((le_max_left _ _).trans hRx) hK, hE x ((le_max_right _ _).trans hRx) q p⟩

/-- **THE KERNEL OF CHAINS OF TWO WEIGHTED CUBES ON THE WINDOW.** For every `ε > 0` there are
    `Rsep`, `K` such that on every cubic torus, at every depth, for weights of the planes of size
    at most one and all chains of the faces of the cubes at `z` and `z + x` with
    `Rsep ≤ |x|_∞`, `K |x|_∞ ≤ M₀`: the kernel of chains is within `ε / |x|_∞⁸` of
    `planePairKernel σ τ x`. -/
theorem exists_plane_pair_window {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x : SiteZ4)
      (h₁ u₁ h₂ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ)
      (σ τ : Plane → ℝ), (∀ a, |σ a| ≤ 1) → (∀ a, |τ a| ≤ 1) →
      (∀ q, PlaqChain J aSeq (tile z q) (h₁ q) (u₁ q)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x) p) (h₂ p) (u₂ p)) →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |chainPlanePairKernel σ τ h₁ u₂ - planePairKernel σ τ x| *
        (infNormZ4 x : ℝ) ^ 8 ≤ ε := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (ε / 38) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact min_le_left _ _
  have hηε : η ≤ ε / 38 := by
    rw [hη]
    exact min_le_right _ _
  obtain ⟨Rsep, K, hW⟩ := exists_chain_entry_window hη0
  refine ⟨Rsep, K, ?_⟩
  intro M₀ J _ aSeq z x h₁ u₁ h₂ u₂ σ τ hσ hτ hc₁ hc₂ hRx hK
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (infNormZ4 x : ℝ) ^ 4 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hterm : ∀ q p : CubeFace4D,
      |(linkPair (h₁ q 0) (u₂ p 0) ^ 2 - entry x q p ^ 2) * s ^ 2| ≤ η * (η + 2 * 5) := by
    intro q p
    obtain ⟨w1, w2⟩ := hW M₀ J aSeq z x q p (h₁ q) (u₁ q) (h₂ p) (u₂ p) (hc₁ q) (hc₂ p)
      hRx hK
    rw [← hs] at w1 w2
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact sq_sub_sq_scaled hs0 w1 w2
  have hwt : ∀ q p : CubeFace4D, |σ q.1.2 * τ p.1.2| ≤ 1 := fun q p ↦ by
    rw [abs_mul]
    calc |σ q.1.2| * |τ p.1.2| ≤ 1 * 1 :=
          mul_le_mul (hσ _) (hτ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum := abs_weighted_double_sum_le (w := fun q p : CubeFace4D ↦ σ q.1.2 * τ p.1.2)
    (D := fun q p : CubeFace4D ↦
      (linkPair (h₁ q 0) (u₂ p 0) ^ 2 - entry x q p ^ 2) * s ^ 2) hwt hterm
  have e : (chainPlanePairKernel σ τ h₁ u₂ - planePairKernel σ τ x) * s ^ 2 =
      (3 / 512 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * ((linkPair (h₁ q 0) (u₂ p 0) ^ 2 - entry x q p ^ 2) * s ^ 2) := by
    unfold chainPlanePairKernel planePairKernel
    exact weighted_double_sub_mul (3 / 512 : ℝ) (s ^ 2)
      (fun q p : CubeFace4D ↦ σ q.1.2 * τ p.1.2)
      (fun q p : CubeFace4D ↦ linkPair (h₁ q 0) (u₂ p 0) ^ 2)
      (fun q p : CubeFace4D ↦ entry x q p ^ 2)
  have h8 : (infNormZ4 x : ℝ) ^ 8 = s ^ 2 := by
    rw [hs]
    ring
  have hfin : |chainPlanePairKernel σ τ h₁ u₂ - planePairKernel σ τ x| * s ^ 2 =
      |(chainPlanePairKernel σ τ h₁ u₂ - planePairKernel σ τ x) * s ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
  rw [h8, hfin, e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 512)]
  have h9 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3 / 512)
  have h10 : η * η ≤ η := by
    have h11 := mul_le_mul_of_nonneg_left hη1 hη0.le
    linarith
  exact h9.trans (by nlinarith [h10, hηε, hη0])

/-- **THE PAIR KERNEL OF CHAINS OF TWO CUBES ON THE WINDOW**: within `ε / |x|_∞⁸` of
    `pairKernel x`. -/
theorem exists_pair_window {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x : SiteZ4)
      (h₁ u₁ h₂ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      (∀ q, PlaqChain J aSeq (tile z q) (h₁ q) (u₁ q)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x) p) (h₂ p) (u₂ p)) →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |chainPairKernel h₁ u₂ - pairKernel x| * (infNormZ4 x : ℝ) ^ 8 ≤ ε := by
  obtain ⟨Rsep, K, hB⟩ := exists_plane_pair_window hε
  refine ⟨Rsep, K, ?_⟩
  intro M₀ J _ aSeq z x h₁ u₁ h₂ u₂ hc₁ hc₂ hRx hK
  have h3 : |(1 / 3 : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  have h := hB M₀ J aSeq z x h₁ u₁ h₂ u₂ (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (fun _ ↦ h3)
    (fun _ ↦ h3) hc₁ hc₂ hRx hK
  rw [chainPlanePairKernel_third, planePairKernel_third] at h
  exact h

/-- **THE KERNEL OF CHAINS OF A STRESS CUBE AND TWO CUBES ON THE WINDOW.** For every `ε > 0`
    there are `Rsep`, `K` such that on every cubic torus, at every depth, for all chains of the
    faces of the cubes at `z + x₁`, `z + x₂`, `z + x₃` whose three differences are in the
    window: the kernel of chains is within `ε` over the fourth power of the product of the sup
    norms of the three differences of `stressKernel x₁ x₂ x₃`. -/
theorem exists_stress_window {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x₁ x₂ x₃ : SiteZ4)
      (h₁ u₁ h₂ u₂ h₃ u₃ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      (∀ p, PlaqChain J aSeq (tile (atSite z x₁) p) (h₁ p) (u₁ p)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x₂) p) (h₂ p) (u₂ p)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x₃) p) (h₃ p) (u₃ p)) →
      Rsep ≤ infNormZ4 (x₂ - x₁) → Rsep ≤ infNormZ4 (x₃ - x₂) →
      Rsep ≤ infNormZ4 (x₁ - x₃) →
      K * infNormZ4 (x₂ - x₁) ≤ M₀ → K * infNormZ4 (x₃ - x₂) ≤ M₀ →
      K * infNormZ4 (x₁ - x₃) ≤ M₀ →
      |chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ - stressKernel x₁ x₂ x₃| *
        ((infNormZ4 (x₂ - x₁) : ℝ) * (infNormZ4 (x₃ - x₂) : ℝ) *
          (infNormZ4 (x₁ - x₃) : ℝ)) ^ 4 ≤ ε := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (ε / 103) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact min_le_left _ _
  have hηε : η ≤ ε / 103 := by
    rw [hη]
    exact min_le_right _ _
  obtain ⟨Rsep, K, hW⟩ := exists_chain_entry_window hη0
  refine ⟨Rsep, K, ?_⟩
  intro M₀ J _ aSeq z x₁ x₂ x₃ h₁ u₁ h₂ u₂ h₃ u₃ hc₁ hc₂ hc₃ hR₁ hR₂ hR₃ hK₁ hK₂ hK₃
  have e₁ : x₁ + (x₂ - x₁) = x₂ := by abel
  have e₂ : x₂ + (x₃ - x₂) = x₃ := by abel
  have e₃ : x₃ + (x₁ - x₃) = x₁ := by abel
  have hc₂' : ∀ q : CubeFace4D,
      PlaqChain J aSeq (tile (atSite (atSite z x₁) (x₂ - x₁)) q) (h₂ q) (u₂ q) := fun q ↦ by
    rw [atSite_add, e₁]
    exact hc₂ q
  have hc₃' : ∀ r : CubeFace4D,
      PlaqChain J aSeq (tile (atSite (atSite z x₂) (x₃ - x₂)) r) (h₃ r) (u₃ r) := fun r ↦ by
    rw [atSite_add, e₂]
    exact hc₃ r
  have hc₁' : ∀ p : CubeFace4D,
      PlaqChain J aSeq (tile (atSite (atSite z x₃) (x₁ - x₃)) p) (h₁ p) (u₁ p) := fun p ↦ by
    rw [atSite_add, e₃]
    exact hc₁ p
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, s₁ = (infNormZ4 (x₂ - x₁) : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℝ, s₂ = (infNormZ4 (x₃ - x₂) : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s₃ : ℝ, s₃ = (infNormZ4 (x₁ - x₃) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hs₁0 : 0 ≤ s₁ := by
    rw [hs₁]
    positivity
  have hs₂0 : 0 ≤ s₂ := by
    rw [hs₂]
    positivity
  have hs₃0 : 0 ≤ s₃ := by
    rw [hs₃]
    positivity
  have hS0 : 0 ≤ s₁ * s₂ * s₃ := mul_nonneg (mul_nonneg hs₁0 hs₂0) hs₃0
  have hterm : ∀ p q r : CubeFace4D,
      |(linkPair (h₁ p 0) (u₂ q 0) * linkPair (h₂ q 0) (u₃ r 0) *
            linkPair (h₃ r 0) (u₁ p 0) -
          entry (x₂ - x₁) p q * entry (x₃ - x₂) q r * entry (x₁ - x₃) r p) *
        (s₁ * s₂ * s₃)| ≤ 91 * η := by
    intro p q r
    obtain ⟨a1, b1⟩ := hW M₀ J aSeq (atSite z x₁) (x₂ - x₁) p q (h₁ p) (u₁ p) (h₂ q) (u₂ q)
      (hc₁ p) (hc₂' q) hR₁ hK₁
    obtain ⟨a2, b2⟩ := hW M₀ J aSeq (atSite z x₂) (x₃ - x₂) q r (h₂ q) (u₂ q) (h₃ r) (u₃ r)
      (hc₂ q) (hc₃' r) hR₂ hK₂
    obtain ⟨a3, b3⟩ := hW M₀ J aSeq (atSite z x₃) (x₁ - x₃) r p (h₃ r) (u₃ r) (h₁ p) (u₁ p)
      (hc₃ r) (hc₁' p) hR₃ hK₃
    rw [← hs₁] at a1 b1
    rw [← hs₂] at a2 b2
    rw [← hs₃] at a3 b3
    rw [abs_mul, abs_of_nonneg hS0]
    exact prod_three_scaled hs₁0 hs₂0 hs₃0 hη1 a1 a2 a3 b1 b2 b3
  have hsum := abs_weighted_triple_sum_le (w := fun p : CubeFace4D ↦ sg0 p.1.2)
    (D := fun p q r : CubeFace4D ↦
      (linkPair (h₁ p 0) (u₂ q 0) * linkPair (h₂ q 0) (u₃ r 0) *
            linkPair (h₃ r 0) (u₁ p 0) -
          entry (x₂ - x₁) p q * entry (x₃ - x₂) q r * entry (x₁ - x₃) r p) *
        (s₁ * s₂ * s₃))
    (fun p ↦ (abs_sg0 p.1.2).le) hterm
  have e : (chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ - stressKernel x₁ x₂ x₃) * (s₁ * s₂ * s₃) =
      -(3 / 36864 : ℝ) * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ r : CubeFace4D,
        sg0 p.1.2 *
          ((linkPair (h₁ p 0) (u₂ q 0) * linkPair (h₂ q 0) (u₃ r 0) *
                linkPair (h₃ r 0) (u₁ p 0) -
              entry (x₂ - x₁) p q * entry (x₃ - x₂) q r * entry (x₁ - x₃) r p) *
            (s₁ * s₂ * s₃)) := by
    rw [stressKernel_eq]
    unfold chainStressKernel
    exact weighted_triple_sub_mul (-(3 / 36864 : ℝ)) (s₁ * s₂ * s₃)
      (fun p : CubeFace4D ↦ sg0 p.1.2)
      (fun p q r : CubeFace4D ↦ linkPair (h₁ p 0) (u₂ q 0) * linkPair (h₂ q 0) (u₃ r 0) *
        linkPair (h₃ r 0) (u₁ p 0))
      (fun p q r : CubeFace4D ↦
        entry (x₂ - x₁) p q * entry (x₃ - x₂) q r * entry (x₁ - x₃) r p)
  have hS : ((infNormZ4 (x₂ - x₁) : ℝ) * (infNormZ4 (x₃ - x₂) : ℝ) *
      (infNormZ4 (x₁ - x₃) : ℝ)) ^ 4 = s₁ * s₂ * s₃ := by
    rw [hs₁, hs₂, hs₃]
    ring
  have hfin : |chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ - stressKernel x₁ x₂ x₃| *
      (s₁ * s₂ * s₃) =
      |(chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ - stressKernel x₁ x₂ x₃) * (s₁ * s₂ * s₃)| := by
    rw [abs_mul, abs_of_nonneg hS0]
  have hc : |(-(3 / 36864 : ℝ))| = 3 / 36864 := by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 36864)]
  rw [hS, hfin, e, abs_mul, hc]
  have h9 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3 / 36864)
  exact h9.trans (by linarith [hηε, hη0])

/-! ## Section 5. The limits and the floor -/

/-- **THE LIMIT OF THE PAIR KERNEL OF CHAINS.** For every `ε > 0` there are `Rsep`, `K` such
    that on the window `|x|⁸` times the pair kernel of chains of the cubes at `z` and `z + x` is
    within `ε` of `1 / (16 π⁴)`, at every depth. -/
theorem exists_chainPair_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x : SiteZ4)
      (h₁ u₁ h₂ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      (∀ q, PlaqChain J aSeq (tile z q) (h₁ q) (u₁ q)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x) p) (h₂ p) (u₂ p)) →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |normSq x ^ 4 * chainPairKernel h₁ u₂ - 1 / (16 * π ^ 4)| ≤ ε := by
  obtain ⟨R₁, K, hA⟩ := exists_pair_window (ε := ε / 512) (by positivity)
  obtain ⟨R₂, hT⟩ := exists_radius_of_tendsto tendsto_pairKernel (half_pos hε)
  refine ⟨max R₁ R₂, K, ?_⟩
  intro M₀ J _ aSeq z x h₁ u₁ h₂ u₂ hc₁ hc₂ hRx hK
  have h1 := hA M₀ J aSeq z x h₁ u₁ h₂ u₂ hc₁ hc₂ ((le_max_left _ _).trans hRx) hK
  have h2 := hT x ((le_max_right _ _).trans hRx)
  have h3 := normSq_pow_four_mul_le (abs_nonneg _) h1
  have e : normSq x ^ 4 * chainPairKernel h₁ u₂ - 1 / (16 * π ^ 4) =
      normSq x ^ 4 * (chainPairKernel h₁ u₂ - pairKernel x) +
        (normSq x ^ 4 * pairKernel x - 1 / (16 * π ^ 4)) := by ring
  rw [e]
  have h4 := abs_add_le (normSq x ^ 4 * (chainPairKernel h₁ u₂ - pairKernel x))
    (normSq x ^ 4 * pairKernel x - 1 / (16 * π ^ 4))
  have h5 : |normSq x ^ 4 * (chainPairKernel h₁ u₂ - pairKernel x)| =
      normSq x ^ 4 * |chainPairKernel h₁ u₂ - pairKernel x| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4)]
  linarith [h3, h2.le]

/-- **THE LIMIT OF THE KERNEL OF CHAINS OF TWO STRESS CUBES.** For every `ε > 0` there are
    `Rsep`, `K` such that on the window `|x|⁸` times the kernel of chains with the sign of the
    stress field on both planes is within `ε` of `stressLimit x`, at every depth. -/
theorem exists_chainStressPair_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (x : SiteZ4)
      (h₁ u₁ h₂ u₂ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      (∀ q, PlaqChain J aSeq (tile z q) (h₁ q) (u₁ q)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z x) p) (h₂ p) (u₂ p)) →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |normSq x ^ 4 * chainPlanePairKernel sg0 sg0 h₁ u₂ - stressLimit x| ≤ ε := by
  obtain ⟨R₁, K, hB⟩ := exists_plane_pair_window (ε := ε / 512) (by positivity)
  obtain ⟨R₂, hT⟩ := exists_radius_of_tendsto tendsto_stressPairKernel (half_pos hε)
  refine ⟨max R₁ R₂, K, ?_⟩
  intro M₀ J _ aSeq z x h₁ u₁ h₂ u₂ hc₁ hc₂ hRx hK
  have h1 := hB M₀ J aSeq z x h₁ u₁ h₂ u₂ sg0 sg0 (fun a ↦ (abs_sg0 a).le)
    (fun a ↦ (abs_sg0 a).le) hc₁ hc₂ ((le_max_left _ _).trans hRx) hK
  have h2 := hT x ((le_max_right _ _).trans hRx)
  rw [sub_zero] at h2
  have h3 := normSq_pow_four_mul_le (abs_nonneg _) h1
  have e : normSq x ^ 4 * chainPlanePairKernel sg0 sg0 h₁ u₂ - stressLimit x =
      normSq x ^ 4 * (chainPlanePairKernel sg0 sg0 h₁ u₂ - planePairKernel sg0 sg0 x) +
        (normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x) := by ring
  rw [e]
  have h4 := abs_add_le
    (normSq x ^ 4 * (chainPlanePairKernel sg0 sg0 h₁ u₂ - planePairKernel sg0 sg0 x))
    (normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x)
  have h5 : |normSq x ^ 4 *
      (chainPlanePairKernel sg0 sg0 h₁ u₂ - planePairKernel sg0 sg0 x)| =
      normSq x ^ 4 * |chainPlanePairKernel sg0 sg0 h₁ u₂ - planePairKernel sg0 sg0 x| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4)]
  linarith [h3, h2.le]

/-- **THE FLOOR OF THE KERNEL OF CHAINS OF A STRESS CUBE AND TWO CUBES ON THE AXIS.** There are
    `Rsep`, `K` such that on every cubic torus, at every depth, for all chains of the faces of
    the cubes at three positions of the axis `0` whose three differences are in the window, the
    fourth power of the product of the three differences times the kernel of chains is at
    least `stressFloor / 2`. -/
theorem exists_chainStress_axis_floor :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ) (z : Site4D (cube4 M₀))
      (n₁ n₂ n₃ : ℤ)
      (h₁ u₁ h₂ u₂ h₃ u₃ : CubeFace4D → ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ),
      (∀ p, PlaqChain J aSeq (tile (atSite z (ax n₁)) p) (h₁ p) (u₁ p)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z (ax n₂)) p) (h₂ p) (u₂ p)) →
      (∀ p, PlaqChain J aSeq (tile (atSite z (ax n₃)) p) (h₃ p) (u₃ p)) →
      Rsep ≤ (n₂ - n₁).natAbs → Rsep ≤ (n₃ - n₂).natAbs → Rsep ≤ (n₁ - n₃).natAbs →
      K * (n₂ - n₁).natAbs ≤ M₀ → K * (n₃ - n₂).natAbs ≤ M₀ → K * (n₁ - n₃).natAbs ≤ M₀ →
      stressFloor / 2 ≤
        (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
          chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ := by
  obtain ⟨R₁, hker⟩ := stress_axis_kernel
  obtain ⟨R₂, K, hC⟩ := exists_stress_window (ε := stressFloor / 2) (half_pos stressFloor_pos)
  refine ⟨max R₁ R₂, K, ?_⟩
  intro M₀ J _ aSeq z n₁ n₂ n₃ h₁ u₁ h₂ u₂ h₃ u₃ hc₁ hc₂ hc₃ hR₁ hR₂ hR₃ hK₁ hK₂ hK₃
  have e₁ : infNormZ4 (ax n₂ - ax n₁) = (n₂ - n₁).natAbs := by rw [ax_sub, infNorm_ax]
  have e₂ : infNormZ4 (ax n₃ - ax n₂) = (n₃ - n₂).natAbs := by rw [ax_sub, infNorm_ax]
  have e₃ : infNormZ4 (ax n₁ - ax n₃) = (n₁ - n₃).natAbs := by rw [ax_sub, infNorm_ax]
  have hw := hC M₀ J aSeq z (ax n₁) (ax n₂) (ax n₃) h₁ u₁ h₂ u₂ h₃ u₃ hc₁ hc₂ hc₃
    (by rw [e₁]; exact (le_max_right _ _).trans hR₁)
    (by rw [e₂]; exact (le_max_right _ _).trans hR₂)
    (by rw [e₃]; exact (le_max_right _ _).trans hR₃)
    (by rw [e₁]; exact hK₁) (by rw [e₂]; exact hK₂) (by rw [e₃]; exact hK₃)
  have hk := hker n₁ n₂ n₃ ((le_max_left _ _).trans hR₁) ((le_max_left _ _).trans hR₂)
    ((le_max_left _ _).trans hR₃)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D =
      (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  have hDn : ((infNormZ4 (ax n₂ - ax n₁) : ℝ) * (infNormZ4 (ax n₃ - ax n₂) : ℝ) *
      (infNormZ4 (ax n₁ - ax n₃) : ℝ)) ^ 4 = D := by
    rw [e₁, e₂, e₃, hD]
    have p1 := natAbs_cast_pow_four (n₂ - n₁)
    have p2 := natAbs_cast_pow_four (n₃ - n₂)
    have p3 := natAbs_cast_pow_four (n₁ - n₃)
    calc (((n₂ - n₁).natAbs : ℝ) * ((n₃ - n₂).natAbs : ℝ) * ((n₁ - n₃).natAbs : ℝ)) ^ 4
        = ((n₂ - n₁).natAbs : ℝ) ^ 4 * ((n₃ - n₂).natAbs : ℝ) ^ 4 *
            ((n₁ - n₃).natAbs : ℝ) ^ 4 := by ring
      _ = ((n₂ - n₁ : ℤ) : ℝ) ^ 4 * ((n₃ - n₂ : ℤ) : ℝ) ^ 4 * ((n₁ - n₃ : ℤ) : ℝ) ^ 4 := by
          rw [p1, p2, p3]
      _ = (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 := by ring
  rw [hDn] at hw
  rw [← hD] at hk ⊢
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = chainStressKernel h₁ u₁ h₂ u₂ h₃ u₃ := ⟨_, rfl⟩
  obtain ⟨Kv, hKv⟩ : ∃ Kv : ℝ, Kv = stressKernel (ax n₁) (ax n₂) (ax n₃) := ⟨_, rfl⟩
  rw [← hX, ← hKv] at hw
  rw [← hKv] at hk
  rw [← hX]
  have h1 : Kv - X ≤ |X - Kv| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h2 : (Kv - X) * D ≤ |X - Kv| * D := mul_le_mul_of_nonneg_right h1 hD0
  nlinarith [h2, hw, hk]

end

end Aperanton.KernelsOfTheExcessOnTheDualOfTheFormOfJBlockStepsAtTheFacesOfCubes4D
