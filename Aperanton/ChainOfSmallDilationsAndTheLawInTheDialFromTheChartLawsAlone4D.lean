/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
/-!
# A chain of small dilations, and the law in the dial from the chart laws alone

Namespace `Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D`.

## What it binds

The second differences `freeSecondDiff` (root 2054) and `meanSecondDiff3` (root 2057) of a
box, the law in the dial with no derivative of root 2060
(`abs_freeSecondDiff_dial_dilation_sub_le`), and the expansion of a box mean in a tilt with a
remainder free of the dimension (root 1977, `boxProbExpect_sub_coeffs_le`).

## What it proves

1. `abs_sub_le_of_small_steps`: A CHAIN OF SMALL STEPS. If `|f (u + h) - f u|` is at most
   `Φ u - Φ (u + h) + h ^ 2 B` for every step `h ≤ h₀` inside `[u₀, u₁]`, then
   `|f u₁ - f u₀| ≤ Φ u₀ - Φ u₁`.
2. `dial_step_le`, `abs_sub_le_of_small_dilations`, `abs_sub_le_of_small_dilations_sharp`: A
   CHAIN OF SMALL DILATIONS. If `|g (μ ^ 2 κ) - g κ|` is at most
   `(μ - 1) (A / κ) + (μ - 1) ^ 2 B` for every `1 ≤ μ ≤ μ₀` inside `[κ₀, κ₁]`, `0 < κ₀`,
   `1 < μ₀`, then `|g κ₁ - g κ₀| ≤ A / 2 (1 / κ₀ - 1 / κ₁)`.
3. `dilationDefect`, `natFreeSecondDiff`, `abs_natFreeSecondDiff_step_le`,
   `abs_natFreeSecondDiff_sub_le`: THE LAW IN THE DIAL ON THE BOXES OF THE FLUCTUATIONS. With
   `natFreeSecondDiff` the second difference of the free energies of three energies at the
   dial `κ` on the box of the radius `R / sqrt κ`, less `κ` times the second difference of the
   levels: one dilation `μ` carries the dial `κ` to `μ ^ 2 κ` within a bound of the second
   difference of the box means of the three dilation defects along the tilt, and a chain of
   small dilations gives `|natFreeSecondDiff κ₁ - natFreeSecondDiff κ₀| ≤
   A / 2 (1 / κ₀ - 1 / κ₁)`.
4. `abs_boxProbExpect_sub_tilt_sub_le`, `abs_boxProbExpect_add_tilt_sub_le`,
   `abs_meanSecondDiff3_tilt_sub_le`: under a tilt `τ T`,
   `0 ≤ τ ≤ 1`, with `|T| ≤ b ≤ 1 / 8` on the box, the box mean of `T` moves by at most
   `24 b ^ 2`, and the second difference of three such means by at most `96 b ^ 2`.
5. `abs_natFreeSecondDiff_sub_le_of_chart_laws`: THE LAW IN THE DIAL FROM THE CHART LAWS
   ALONE. If at every dial `μ ^ 2 κ` of the chain the second difference of the box means of
   the three dilation defects under the three laws `μ ^ 2 κ w` is at most `(μ - 1) (A / κ)`,
   and the defects are at most `(μ - 1) K` on the box, with `(μ₀ - 1) K ≤ 1 / 8`, then
   `|natFreeSecondDiff κ₁ - natFreeSecondDiff κ₀| ≤ A / 2 (1 / κ₀ - 1 / κ₁)`. The number `K`
   may hold the size of the box: it leaves the bound.

## Its place

Root 2060 compares two dials through a tilt, and its hypothesis is asked along the tilt, at
laws that are not the box laws of the energies. Here the dilation is taken close to one: the
tilt is then small in the supremum, the laws along it are within its square of the box law of
the energies, and that square is paid by the number of the steps of a chain. What remains is
asked at the box laws of the energies themselves, where the library holds the decay of the
covariances of local terms (root 1195). The statement is on the boxes of the radius
`R / sqrt κ`: in the units of the fluctuations the box is the same at every dial, and a
dilation carries the box of one dial onto the box of the other. It works towards the
premises `hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and,
through them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension; `0 < κ₀ ≤ κ₁`, `1 < μ₀`, `R > 0`; continuous energies; any levels.
-/

set_option autoImplicit false

namespace Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D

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
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D

noncomputable section

variable {D : ℕ}

/-! ## Section 1. A chain of small steps -/

/-- **A chain of small steps.** If `|f (u + h) - f u| ≤ Φ u - Φ (u + h) + h ^ 2 B` for every
    step `0 ≤ h ≤ h₀` with `u₀ ≤ u` and `u + h ≤ u₁`, then `|f u₁ - f u₀| ≤ Φ u₀ - Φ u₁`. -/
theorem abs_sub_le_of_small_steps {f Φ : ℝ → ℝ} {u₀ u₁ h₀ B : ℝ} (h01 : u₀ ≤ u₁)
    (hh : 0 < h₀)
    (hstep : ∀ u h : ℝ, u₀ ≤ u → 0 ≤ h → h ≤ h₀ → u + h ≤ u₁ →
      |f (u + h) - f u| ≤ Φ u - Φ (u + h) + h ^ 2 * B) :
    |f u₁ - f u₀| ≤ Φ u₀ - Φ u₁ := by
  have key : ∀ N : ℕ, 0 < N → (u₁ - u₀) / N ≤ h₀ →
      |f u₁ - f u₀| ≤ Φ u₀ - Φ u₁ + (u₁ - u₀) ^ 2 * B / N := by
    intro N hN hNh
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    obtain ⟨h, hdef⟩ : ∃ h : ℝ, h = (u₁ - u₀) / N := ⟨_, rfl⟩
    rw [← hdef] at hNh
    have hh0 : 0 ≤ h := by
      rw [hdef]
      exact div_nonneg (sub_nonneg.mpr h01) hNr.le
    have hNh2 : (N : ℝ) * h = u₁ - u₀ := by
      rw [hdef]
      exact mul_div_cancel₀ _ hNr.ne'
    have ind : ∀ k : ℕ, k ≤ N →
        |f (u₀ + k * h) - f u₀| ≤ Φ u₀ - Φ (u₀ + k * h) + k * (h ^ 2 * B) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_succ_le hk)
        have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        have hle : u₀ + (k : ℝ) * h + h ≤ u₁ := by
          have h1 : ((k : ℝ) + 1) * h ≤ N * h := mul_le_mul_of_nonneg_right hkN hh0
          linarith
        have hu : u₀ ≤ u₀ + (k : ℝ) * h := by
          have h2 := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hh0
          linarith
        have st := hstep (u₀ + (k : ℝ) * h) h hu hh0 hNh hle
        have tri := abs_sub_le (f (u₀ + (k : ℝ) * h + h)) (f (u₀ + (k : ℝ) * h)) (f u₀)
        have e : u₀ + ((k + 1 : ℕ) : ℝ) * h = u₀ + (k : ℝ) * h + h := by
          push_cast
          ring
        have e2 : ((k + 1 : ℕ) : ℝ) * (h ^ 2 * B) = (k : ℝ) * (h ^ 2 * B) + h ^ 2 * B := by
          push_cast
          ring
        rw [e, e2]
        linarith
    have fin := ind N le_rfl
    have e1 : u₀ + (N : ℝ) * h = u₁ := by linarith
    have e3 : (N : ℝ) * (h ^ 2 * B) = (u₁ - u₀) ^ 2 * B / N := by
      have e4 : (N : ℝ) * (h ^ 2 * B) = (N : ℝ) * h * h * B := by ring
      rw [e4, hNh2, hdef]
      ring
    rw [e1, e3] at fin
    exact fin
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((u₁ - u₀) / h₀) ((u₁ - u₀) ^ 2 * B / ε))
  have hL : 0 ≤ (u₁ - u₀) / h₀ := div_nonneg (sub_nonneg.mpr h01) hh.le
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (le_max_of_le_left hL) hN
  have hN1 : (u₁ - u₀) / N ≤ h₀ := by
    rw [div_le_iff₀ hNpos]
    have h3 := (le_max_left ((u₁ - u₀) / h₀) ((u₁ - u₀) ^ 2 * B / ε)).trans hN.le
    rw [div_le_iff₀ hh] at h3
    linarith
  have hN2 : (u₁ - u₀) ^ 2 * B / N ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have h3 := (le_max_right ((u₁ - u₀) / h₀) ((u₁ - u₀) ^ 2 * B / ε)).trans hN.le
    rw [div_le_iff₀ hε] at h3
    linarith
  have h4 := key N (Nat.cast_pos.mp hNpos) hN1
  linarith

/-! ## Section 2. A chain of small dilations -/

/-- **One step of a dilation against the difference of the inverses of the dials.** -/
theorem dial_step_le {μ μ₀ κ A : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hκ : 0 < κ) (hA : 0 ≤ A) :
    (μ - 1) * (A / κ) ≤ μ₀ ^ 2 * (A / 2) / κ - μ₀ ^ 2 * (A / 2) / (μ ^ 2 * κ) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  have hX : 0 ≤ A / κ := div_nonneg hA hκ.le
  have hμ2 : (1 : ℝ) ≤ μ ^ 2 := by nlinarith
  have ht : (μ ^ 2)⁻¹ * μ ^ 2 = 1 := inv_mul_cancel₀ (pow_pos hμ0 2).ne'
  have ht1 : (μ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ2
  have e : μ₀ ^ 2 * (A / 2) / κ - μ₀ ^ 2 * (A / 2) / (μ ^ 2 * κ) =
      A / κ * (μ₀ ^ 2 * (1 - (μ ^ 2)⁻¹) / 2) := by ring
  rw [e, mul_comm (μ - 1) (A / κ)]
  refine mul_le_mul_of_nonneg_left ?_ hX
  have h1 : μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ0.le hμ₀ 2
  have h2 : μ ^ 2 * (1 - (μ ^ 2)⁻¹) ≤ μ₀ ^ 2 * (1 - (μ ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ht1)
  have h3 : μ ^ 2 * (1 - (μ ^ 2)⁻¹) = μ ^ 2 - 1 := by
    have e2 : μ ^ 2 * (1 - (μ ^ 2)⁻¹) = μ ^ 2 - (μ ^ 2)⁻¹ * μ ^ 2 := by ring
    rw [e2, ht]
  rw [h3] at h2
  have h4 : 2 * (μ - 1) ≤ μ ^ 2 - 1 := by nlinarith [sq_nonneg (μ - 1)]
  linarith

/-- **A chain of small dilations.** If `|g (μ ^ 2 κ) - g κ|` is at most
    `(μ - 1) (A / κ) + (μ - 1) ^ 2 B` for every `1 ≤ μ ≤ μ₀` with `κ₀ ≤ κ` and
    `μ ^ 2 κ ≤ κ₁`, then `|g κ₁ - g κ₀| ≤ μ₀ ^ 2 (A / 2) / κ₀ - μ₀ ^ 2 (A / 2) / κ₁`. -/
theorem abs_sub_le_of_small_dilations {g : ℝ → ℝ} {κ₀ κ₁ μ₀ A B : ℝ} (h0 : 0 < κ₀)
    (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |g (μ ^ 2 * κ) - g κ| ≤ (μ - 1) * (A / κ) + (μ - 1) ^ 2 * B) :
    |g κ₁ - g κ₀| ≤ μ₀ ^ 2 * (A / 2) / κ₀ - μ₀ ^ 2 * (A / 2) / κ₁ := by
  have h1 : 0 < κ₁ := lt_of_lt_of_le h0 h01
  have hlog : Real.log κ₀ / 2 ≤ Real.log κ₁ / 2 := by
    have h2 := Real.log_le_log h0 h01
    linarith
  have e0 : Real.exp (2 * (Real.log κ₀ / 2)) = κ₀ := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log h0]
  have e1 : Real.exp (2 * (Real.log κ₁ / 2)) = κ₁ := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log h1]
  have key : |g (Real.exp (2 * (Real.log κ₁ / 2))) - g (Real.exp (2 * (Real.log κ₀ / 2)))| ≤
      μ₀ ^ 2 * (A / 2) / Real.exp (2 * (Real.log κ₀ / 2)) -
        μ₀ ^ 2 * (A / 2) / Real.exp (2 * (Real.log κ₁ / 2)) := by
    refine abs_sub_le_of_small_steps (f := fun u ↦ g (Real.exp (2 * u)))
      (Φ := fun u ↦ μ₀ ^ 2 * (A / 2) / Real.exp (2 * u)) (B := μ₀ ^ 2 * B) hlog
      (Real.log_pos hμ₀) ?_
    intro u h hu hh hh0 hle
    have hκu : κ₀ ≤ Real.exp (2 * u) := by
      have h3 : Real.log κ₀ ≤ 2 * u := by linarith
      calc κ₀ = Real.exp (Real.log κ₀) := (Real.exp_log h0).symm
        _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr h3
    have hμ1 : 1 ≤ Real.exp h := Real.one_le_exp hh
    have hμ2 : Real.exp h ≤ μ₀ := by
      calc Real.exp h ≤ Real.exp (Real.log μ₀) := Real.exp_le_exp.mpr hh0
        _ = μ₀ := Real.exp_log (lt_trans one_pos hμ₀)
    have eμ : Real.exp h ^ 2 * Real.exp (2 * u) = Real.exp (2 * (u + h)) := by
      rw [← Real.exp_nat_mul h 2, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hκ1 : Real.exp h ^ 2 * Real.exp (2 * u) ≤ κ₁ := by
      rw [eμ]
      have h3 : 2 * (u + h) ≤ Real.log κ₁ := by linarith
      calc Real.exp (2 * (u + h)) ≤ Real.exp (Real.log κ₁) := Real.exp_le_exp.mpr h3
        _ = κ₁ := Real.exp_log h1
    have st := hstep (Real.exp (2 * u)) (Real.exp h) hκu hμ1 hμ2 hκ1
    have d1 := dial_step_le hμ1 hμ2 (Real.exp_pos (2 * u)) hA
    rw [eμ] at st d1
    have hsub : Real.exp h - 1 ≤ h * μ₀ := by
      have a1 := Real.add_one_le_exp (-h)
      have a2 : Real.exp h * Real.exp (-h) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have a3 : Real.exp h * (-h + 1) ≤ 1 := by
        calc Real.exp h * (-h + 1) ≤ Real.exp h * Real.exp (-h) :=
              mul_le_mul_of_nonneg_left a1 (Real.exp_pos h).le
          _ = 1 := a2
      have a4 : h * Real.exp h ≤ h * μ₀ := mul_le_mul_of_nonneg_left hμ2 hh
      linarith
    have hsq : (Real.exp h - 1) ^ 2 ≤ (h * μ₀) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hμ1) hsub 2
    have hB2 : (Real.exp h - 1) ^ 2 * B ≤ h ^ 2 * (μ₀ ^ 2 * B) := by
      calc (Real.exp h - 1) ^ 2 * B ≤ (h * μ₀) ^ 2 * B := mul_le_mul_of_nonneg_right hsq hB
        _ = h ^ 2 * (μ₀ ^ 2 * B) := by ring
    linarith
  rw [e0, e1] at key
  exact key

/-- **A chain of small dilations, with the constant `A / 2`.** Under the same hypothesis:
    `|g κ₁ - g κ₀| ≤ A / 2 (1 / κ₀ - 1 / κ₁)`. -/
theorem abs_sub_le_of_small_dilations_sharp {g : ℝ → ℝ} {κ₀ κ₁ μ₀ A B : ℝ} (h0 : 0 < κ₀)
    (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |g (μ ^ 2 * κ) - g κ| ≤ (μ - 1) * (A / κ) + (μ - 1) ^ 2 * B) :
    |g κ₁ - g κ₀| ≤ A / 2 * (1 / κ₀ - 1 / κ₁) := by
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = A / 2 * (1 / κ₀ - 1 / κ₁) := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by
    have h2 : 1 / κ₁ ≤ 1 / κ₀ := one_div_le_one_div_of_le h0 h01
    rw [hYdef]
    exact mul_nonneg (by linarith) (by linarith)
  rw [← hYdef]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε / (3 * Y + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ * (3 * Y + 1) ≤ ε := by
    have h3 : δ ≤ ε / (3 * Y + 1) := by
      rw [hδdef]
      exact min_le_right _ _
    have h31 : (0 : ℝ) < 3 * Y + 1 := by linarith
    rw [le_div_iff₀ h31] at h3
    exact h3
  have hν1 : 1 < min μ₀ (1 + δ) := lt_min hμ₀ (by linarith)
  have hν2 : min μ₀ (1 + δ) ≤ μ₀ := min_le_left _ _
  have hν3 : min μ₀ (1 + δ) ≤ 1 + δ := min_le_right _ _
  have key := abs_sub_le_of_small_dilations (g := g) (μ₀ := min μ₀ (1 + δ)) h0 h01 hν1 hA hB
    (fun κ μ hκ hμ hμν hle ↦ hstep κ μ hκ hμ (hμν.trans hν2) hle)
  have e : min μ₀ (1 + δ) ^ 2 * (A / 2) / κ₀ - min μ₀ (1 + δ) ^ 2 * (A / 2) / κ₁ =
      min μ₀ (1 + δ) ^ 2 * Y := by
    rw [hYdef]
    ring
  rw [e] at key
  have hν4 : min μ₀ (1 + δ) ^ 2 ≤ (1 + δ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hν3 2
  have p1 : δ ^ 2 * Y ≤ δ * Y := by
    have p2 := mul_nonneg (mul_nonneg hδ.le hY) (sub_nonneg.mpr hδ1)
    nlinarith
  have e5 : (1 + δ) ^ 2 * Y = Y + 2 * (δ * Y) + δ ^ 2 * Y := by ring
  have e6 : δ * (3 * Y + 1) = 3 * (δ * Y) + δ := by ring
  have h5 : (1 + δ) ^ 2 * Y ≤ Y + ε := by
    rw [e5]
    rw [e6] at hδ2
    linarith
  calc |g κ₁ - g κ₀| ≤ min μ₀ (1 + δ) ^ 2 * Y := key
    _ ≤ (1 + δ) ^ 2 * Y := mul_le_mul_of_nonneg_right hν4 hY
    _ ≤ Y + ε := h5

/-! ## Section 3. The law in the dial on the boxes of the fluctuations -/

/-- The centred dilation defect of an energy `w` with the level `m`, at the dial `κ` and the
    dilation `μ`: `κ (w (μ x) - m) - μ ^ 2 κ (w x - m)`. -/
def dilationDefect (w : (Fin D → ℝ) → ℝ) (m κ μ : ℝ) (x : Fin D → ℝ) : ℝ :=
  κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m)

/-- The second difference of the free energies of three energies at the dial `κ` on the box
    of the radius `R / sqrt κ`, less `κ` times the second difference of the levels. -/
def natFreeSecondDiff (D : ℕ) (R : ℝ) (wm w₀ wp : (Fin D → ℝ) → ℝ) (mm m₀ mp κ : ℝ) : ℝ :=
  freeSecondDiff D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) wm w₀ wp κ - κ * (mp + mm - 2 * m₀)

/-- **One dilation on the boxes of the fluctuations.** For `μ > 0`, `κ > 0`, `R > 0`: if at
    every `τ` of `[0, 1]` the second difference of the box means of the three dilation defects
    under the laws `μ ^ 2 κ w + τ (defect)` on the box of the radius `R / sqrt (μ ^ 2 κ)` is at
    most `e`, then `natFreeSecondDiff` at the dials `μ ^ 2 κ` and `κ` differ by at most `e`. -/
theorem abs_natFreeSecondDiff_step_le {μ κ R : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hR : 0 < R)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp : ℝ) {e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (fun x ↦ μ ^ 2 * κ * wm x + τ * dilationDefect wm mm κ μ x)
        (fun x ↦ μ ^ 2 * κ * w₀ x + τ * dilationDefect w₀ m₀ κ μ x)
        (fun x ↦ μ ^ 2 * κ * wp x + τ * dilationDefect wp mp κ μ x)
        (dilationDefect wm mm κ μ) (dilationDefect w₀ m₀ κ μ) (dilationDefect wp mp κ μ)| ≤ e) :
    |natFreeSecondDiff D R wm w₀ wp mm m₀ mp (μ ^ 2 * κ) -
        natFreeSecondDiff D R wm w₀ wp mm m₀ mp κ| ≤ e := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := by
    rw [hsq]
    exact div_pos hR (mul_pos hμ hs)
  have hμr : μ * (R / Real.sqrt (μ ^ 2 * κ)) = R / Real.sqrt κ := by
    rw [hsq, ← mul_div_assoc, mul_div_mul_left _ _ hμ.ne']
  have key := abs_freeSecondDiff_dial_dilation_sub_le (D := D) hμ hr hwm hw₀ hwp mm m₀ mp κ hε
  rw [hμr] at key
  unfold natFreeSecondDiff
  refine le_of_eq_of_le ?_ key
  rw [← abs_neg]
  congr 1
  ring

/-- **THE LAW IN THE DIAL ON THE BOXES OF THE FLUCTUATIONS.** For `0 < κ₀ ≤ κ₁`, `1 < μ₀`,
    `R > 0` and three continuous energies with levels: if for every `κ₀ ≤ κ`, `1 ≤ μ ≤ μ₀`
    with `μ ^ 2 κ ≤ κ₁` and every `τ` of `[0, 1]` the second difference of the box means of
    the three dilation defects along the tilt is at most `(μ - 1) (A / κ) + (μ - 1) ^ 2 B`,
    then `|natFreeSecondDiff κ₁ - natFreeSecondDiff κ₀| ≤ A / 2 (1 / κ₀ - 1 / κ₁)`. -/
theorem abs_natFreeSecondDiff_sub_le {κ₀ κ₁ μ₀ R A B : ℝ} (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁)
    (hμ₀ : 1 < μ₀) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp : ℝ)
    (hε : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (fun x ↦ μ ^ 2 * κ * wm x + τ * dilationDefect wm mm κ μ x)
        (fun x ↦ μ ^ 2 * κ * w₀ x + τ * dilationDefect w₀ m₀ κ μ x)
        (fun x ↦ μ ^ 2 * κ * wp x + τ * dilationDefect wp mp κ μ x)
        (dilationDefect wm mm κ μ) (dilationDefect w₀ m₀ κ μ) (dilationDefect wp mp κ μ)| ≤
        (μ - 1) * (A / κ) + (μ - 1) ^ 2 * B) :
    |natFreeSecondDiff D R wm w₀ wp mm m₀ mp κ₁ -
        natFreeSecondDiff D R wm w₀ wp mm m₀ mp κ₀| ≤ A / 2 * (1 / κ₀ - 1 / κ₁) :=
  abs_sub_le_of_small_dilations_sharp (g := natFreeSecondDiff D R wm w₀ wp mm m₀ mp) h0 h01 hμ₀ hA
    hB fun κ μ hκ hμ hμ' hle ↦
    abs_natFreeSecondDiff_step_le (lt_of_lt_of_le one_pos hμ) (lt_of_lt_of_le h0 hκ) hR hwm
      hw₀ hwp mm m₀ mp (hε κ μ hκ hμ hμ' hle)

/-! ## Section 4. A small tilt of a box law -/

/-- **A small tilt of a box law.** If `|V| ≤ b ≤ 1 / 8` and `|φ| ≤ a` on the box, the box
    means of `φ` under the potentials `Q - V` and `Q` differ by at most `24 a b`. -/
theorem abs_boxProbExpect_sub_tilt_sub_le {lo hi : ℝ} (h : lo < hi)
    {Q V φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hV : Continuous V) (hφ : Continuous φ)
    {a b : ℝ} (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (hb8 : b ≤ 1 / 8) :
    |boxProbExpect D lo hi (fun x ↦ Q x - V x) φ - boxProbExpect D lo hi Q φ| ≤
      24 * a * b := by
  have hc := corner_mem_boxSet D h.le
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha _ hc)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb _ hc)
  have pos : ∀ c : ℝ, 0 < c → c ≤ 1 / 8 → (∀ x ∈ boxSet D lo hi, |V x| ≤ c) →
      |boxProbExpect D lo hi (fun x ↦ Q x - V x) φ - boxProbExpect D lo hi Q φ| ≤
        24 * a * c := by
    intro c hc0 hc8 hVc
    have h4c : (0 : ℝ) < 4 * c := mul_pos (by norm_num) hc0
    have hR : (2 : ℝ) ≤ 1 / (4 * c) := by
      rw [le_div_iff₀ h4c]
      linarith
    have hRb : 1 / (4 * c) * c ≤ 1 / 4 := by
      have e : 1 / (4 * c) * c = 1 / 4 := by
        rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hc0.ne']
        norm_num
      exact e.le
    have key := boxProbExpect_sub_coeffs_le h hQ hV hφ ha hVc hR hRb 1
    rw [Finset.sum_range_one, boxCoeff_zero h hQ hφ, pow_one] at key
    have e2 : 6 * a / (1 / (4 * c)) = 24 * a * c := by
      rw [div_div_eq_mul_div, div_one]
      ring
    rw [e2] at key
    exact key
  rcases hb0.lt_or_eq with hpos | hzero
  · exact pos b hpos hb8 hb
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h24 : (0 : ℝ) < 24 * a + 1 := by linarith
    have hc0 : 0 < min (1 / 8) (ε / (24 * a + 1)) :=
      lt_min (by norm_num) (div_pos hε h24)
    have hVc : ∀ x ∈ boxSet D lo hi, |V x| ≤ min (1 / 8) (ε / (24 * a + 1)) := fun x hx ↦
      ((hb x hx).trans hzero.symm.le).trans hc0.le
    have key := pos _ hc0 (min_le_left _ _) hVc
    have h2 : min (1 / 8) (ε / (24 * a + 1)) ≤ ε / (24 * a + 1) := min_le_right _ _
    have h3 : 24 * a * (ε / (24 * a + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ h24]
      nlinarith
    have h1 : 24 * a * min (1 / 8) (ε / (24 * a + 1)) ≤ ε :=
      (mul_le_mul_of_nonneg_left h2 (by linarith)).trans h3
    rw [← hzero]
    linarith

/-- **A small tilt of a box law, in the form of the chain.** If `|T| ≤ b ≤ 1 / 8` and
    `|φ| ≤ a` on the box and `0 ≤ τ ≤ 1`, the box means of `φ` under the potentials
    `Q + τ T` and `Q` differ by at most `24 a b`. -/
theorem abs_boxProbExpect_add_tilt_sub_le {lo hi : ℝ} (h : lo < hi)
    {Q T φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hT : Continuous T) (hφ : Continuous φ)
    {a b τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hb : ∀ x ∈ boxSet D lo hi, |T x| ≤ b) (hb8 : b ≤ 1 / 8) :
    |boxProbExpect D lo hi (fun x ↦ Q x + τ * T x) φ - boxProbExpect D lo hi Q φ| ≤
      24 * a * b := by
  have e : (fun x : Fin D → ℝ ↦ Q x + τ * T x) = fun x ↦ Q x - -(τ * T x) := by
    funext x
    ring
  rw [e]
  refine abs_boxProbExpect_sub_tilt_sub_le (V := fun x ↦ -(τ * T x)) h hQ
    (continuous_const.mul hT).neg hφ ha ?_ hb8
  intro x hx
  rw [abs_neg, abs_mul, abs_of_nonneg hτ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hb x hx)

/-- **The second difference of three box means under three small tilts.** If the three
    functions `T` are at most `b ≤ 1 / 8` on the box and `0 ≤ τ ≤ 1`, the second difference of
    their box means under the laws `Q + τ T` and under the laws `Q` differ by at most
    `96 b ^ 2`. -/
theorem abs_meanSecondDiff3_tilt_sub_le {lo hi : ℝ} (h : lo < hi)
    {Qm Q₀ Qp Tm T₀ Tp : (Fin D → ℝ) → ℝ} (hQm : Continuous Qm) (hQ₀ : Continuous Q₀)
    (hQp : Continuous Qp) (hTm : Continuous Tm) (hT₀ : Continuous T₀) (hTp : Continuous Tp)
    {b τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hbm : ∀ x ∈ boxSet D lo hi, |Tm x| ≤ b)
    (hb₀ : ∀ x ∈ boxSet D lo hi, |T₀ x| ≤ b) (hbp : ∀ x ∈ boxSet D lo hi, |Tp x| ≤ b)
    (hb8 : b ≤ 1 / 8) :
    |meanSecondDiff3 D lo hi (fun x ↦ Qm x + τ * Tm x) (fun x ↦ Q₀ x + τ * T₀ x)
        (fun x ↦ Qp x + τ * Tp x) Tm T₀ Tp -
      meanSecondDiff3 D lo hi Qm Q₀ Qp Tm T₀ Tp| ≤ 96 * b ^ 2 := by
  have hp := abs_boxProbExpect_add_tilt_sub_le h hQp hTp hTp hτ hbp hbp hb8
  have hm := abs_boxProbExpect_add_tilt_sub_le h hQm hTm hTm hτ hbm hbm hb8
  have hz := abs_boxProbExpect_add_tilt_sub_le h hQ₀ hT₀ hT₀ hτ hb₀ hb₀ hb8
  have e : 24 * b * b = 24 * b ^ 2 := by ring
  rw [e] at hp hm hz
  rw [abs_le] at hp hm hz ⊢
  unfold meanSecondDiff3
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2, hz.1, hz.2]

/-! ## Section 5. The law in the dial from the chart laws alone -/

/-- The dilation defect of a continuous energy is continuous. -/
theorem continuous_dilationDefect {w : (Fin D → ℝ) → ℝ} (hw : Continuous w) (m κ μ : ℝ) :
    Continuous (dilationDefect w m κ μ) := by
  change Continuous fun x : Fin D → ℝ ↦ κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m)
  exact (continuous_const.mul ((hw.comp (continuous_const_smul μ)).sub continuous_const)).sub
    (continuous_const.mul (hw.sub continuous_const))

/-- **THE LAW IN THE DIAL FROM THE CHART LAWS ALONE.** For `0 < κ₀ ≤ κ₁`, `1 < μ₀`, `R > 0`,
    `A ≥ 0`, `K ≥ 0` with `(μ₀ - 1) K ≤ 1 / 8`, three continuous energies and levels: if for
    every `κ₀ ≤ κ` and `1 ≤ μ ≤ μ₀` with `μ ^ 2 κ ≤ κ₁`, on the box of the radius
    `R / sqrt (μ ^ 2 κ)`, the second difference of the box means of the three dilation defects
    under the three laws `μ ^ 2 κ w` is at most `(μ - 1) (A / κ)` and the three defects are at
    most `(μ - 1) K`, then
    `|natFreeSecondDiff κ₁ - natFreeSecondDiff κ₀| ≤ A / 2 (1 / κ₀ - 1 / κ₁)`. -/
theorem abs_natFreeSecondDiff_sub_le_of_chart_laws {κ₀ κ₁ μ₀ R A K : ℝ} (h0 : 0 < κ₀)
    (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hR : 0 < R) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hK8 : (μ₀ - 1) * K ≤ 1 / 8)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp : ℝ)
    (hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (fun x ↦ μ ^ 2 * κ * wm x) (fun x ↦ μ ^ 2 * κ * w₀ x) (fun x ↦ μ ^ 2 * κ * wp x)
        (dilationDefect wm mm κ μ) (dilationDefect w₀ m₀ κ μ) (dilationDefect wp mp κ μ)| ≤
        (μ - 1) * (A / κ))
    (hsup : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |dilationDefect wm mm κ μ x| ≤ (μ - 1) * K ∧
        |dilationDefect w₀ m₀ κ μ x| ≤ (μ - 1) * K ∧
        |dilationDefect wp mp κ μ x| ≤ (μ - 1) * K) :
    |natFreeSecondDiff D R wm w₀ wp mm m₀ mp κ₁ -
        natFreeSecondDiff D R wm w₀ wp mm m₀ mp κ₀| ≤ A / 2 * (1 / κ₀ - 1 / κ₁) := by
  have hB : (0 : ℝ) ≤ 96 * K ^ 2 := by positivity
  refine abs_natFreeSecondDiff_sub_le (B := 96 * K ^ 2) h0 h01 hμ₀ hR hA hB hwm hw₀ hwp mm m₀
    mp ?_
  intro κ μ hκ hμ hμ' hle τ hτ
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  have hκ0 : 0 < κ := lt_of_lt_of_le h0 hκ
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) :=
    div_pos hR (Real.sqrt_pos.mpr (mul_pos (pow_pos hμ0 2) hκ0))
  have hμμ : μ - 1 ≤ μ₀ - 1 := by linarith
  have hb8 : (μ - 1) * K ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hμμ hK).trans hK8
  have hs := hsup κ μ hκ hμ hμ' hle
  have tilt := abs_meanSecondDiff3_tilt_sub_le (D := D) (neg_lt_self hr)
    (Qm := fun x ↦ μ ^ 2 * κ * wm x) (Q₀ := fun x ↦ μ ^ 2 * κ * w₀ x)
    (Qp := fun x ↦ μ ^ 2 * κ * wp x)
    (continuous_const.mul hwm) (continuous_const.mul hw₀) (continuous_const.mul hwp)
    (continuous_dilationDefect hwm mm κ μ) (continuous_dilationDefect hw₀ m₀ κ μ)
    (continuous_dilationDefect hwp mp κ μ) hτ (fun x hx ↦ (hs x hx).1)
    (fun x hx ↦ (hs x hx).2.1) (fun x hx ↦ (hs x hx).2.2) hb8
  have ch := hchart κ μ hκ hμ hμ' hle
  have e : 96 * ((μ - 1) * K) ^ 2 = (μ - 1) ^ 2 * (96 * K ^ 2) := by ring
  rw [e] at tilt
  rw [abs_le] at tilt ch ⊢
  constructor <;> linarith [tilt.1, tilt.2, ch.1, ch.2]

end

end Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D
