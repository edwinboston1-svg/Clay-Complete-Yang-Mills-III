/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
/-!
# The limit at the infinite dial of the second difference of the free energies of three families

Namespace
`Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`natFreeSecondDiffFam`, `famDefect`, `meanSecondDiff3`,
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` and
`abs_sub_le_of_tendsto_of_majorant` (root 2066).

## What it proves

1. `exists_tendsto_of_majorant`: a function `g` of the dial with
   `|g κ₁ - g κ| ≤ Ψ κ - Ψ κ₁` for every `κ₀ ≤ κ ≤ κ₁`, `Ψ` tending to zero at infinity, has a
   limit `G` at the infinite dial, and `|G - g κ| ≤ Ψ κ` at every `κ ≥ κ₀`.
2. `exists_limit_natFreeSecondDiffFam_of_chart_laws_inv_sqrt`: for three families of continuous
   potentials with the two hypotheses of the law in the dial at every dial `κ ≥ κ₀` (the second
   difference of the means of the three defects at most
   `(μ - 1) (A / sqrt κ) + (μ - 1) ^ 2 B`, the three defects at most `(μ - 1) K` on the box,
   `(μ₀ - 1) K ≤ 1 / 8`), `natFreeSecondDiffFam` has a limit `G` at the infinite dial and is
   within `μ₀ A / sqrt κ` of it at every dial `κ ≥ κ₀`.

## The field it works towards

The hypothesis `hG` of `abs_sub_le_of_tendsto_of_majorant` (root 2066): the limit is produced
from the law itself, so the distance of the second difference of the free energies at a dial
from its value at the infinite dial is a conclusion of the two hypotheses `hchart` and `hsup`.

## Domain of the theorems

Every dimension of the box; three families of continuous potentials in the dial.
-/

set_option autoImplicit false

namespace Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D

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
open Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D

noncomputable section

variable {D : ℕ}

/-! ## Section 1. The limit of a function of the dial with a majorant -/

/-- **A FUNCTION OF THE DIAL WITH A MAJORANT THAT TENDS TO ZERO HAS A LIMIT AT THE INFINITE
    DIAL.** If `|g κ₁ - g κ| ≤ Ψ κ - Ψ κ₁` for every `κ₀ ≤ κ ≤ κ₁` and `Ψ` tends to zero at
    infinity, then `g` tends to a limit `G` at infinity and `|G - g κ| ≤ Ψ κ` at every
    `κ ≥ κ₀`. -/
theorem exists_tendsto_of_majorant {g Ψ : ℝ → ℝ} {κ₀ : ℝ}
    (hg : ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ → |g κ₁ - g κ| ≤ Ψ κ - Ψ κ₁)
    (hΨ : Filter.Tendsto Ψ Filter.atTop (nhds 0)) :
    ∃ G : ℝ, Filter.Tendsto g Filter.atTop (nhds G) ∧ ∀ κ : ℝ, κ₀ ≤ κ → |G - g κ| ≤ Ψ κ := by
  have hcauchy : Cauchy (Filter.map g Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hev : ∀ᶠ κ in Filter.atTop, |Ψ κ| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp hΨ) (ε / 2) (by linarith only [hε])
      filter_upwards [h] with κ hκ
      rwa [Real.dist_eq, sub_zero] at hκ
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    refine ⟨g '' Set.Ici (max K κ₀), Filter.image_mem_map (Filter.Ici_mem_atTop _), ?_⟩
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    have haK : K ≤ a := (le_max_left _ _).trans ha
    have hbK : K ≤ b := (le_max_left _ _).trans hb
    have ha0 : κ₀ ≤ a := (le_max_right _ _).trans ha
    have hb0 : κ₀ ≤ b := (le_max_right _ _).trans hb
    have hΨa := abs_lt.mp (hK a haK)
    have hΨb := abs_lt.mp (hK b hbK)
    rw [Real.dist_eq]
    rcases le_total a b with hab | hba
    · have h := hg a b ha0 hab
      rw [abs_sub_comm] at h
      exact lt_of_le_of_lt h (by linarith only [hΨa.2, hΨb.1])
    · have h := hg b a hb0 hba
      exact lt_of_le_of_lt h (by linarith only [hΨa.1, hΨb.2])
  obtain ⟨G, hG⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  exact ⟨G, hG, fun κ hκ ↦
    abs_sub_le_of_tendsto_of_majorant (fun κ₁ hκ₁ ↦ hg κ κ₁ hκ hκ₁) hΨ hG⟩

/-! ## Section 2. The second difference of the free energies at the infinite dial -/

/-- **THE LIMIT AT THE INFINITE DIAL OF THE SECOND DIFFERENCE OF THE FREE ENERGIES OF THREE
    FAMILIES.** For `κ₀ > 0`, `μ₀ > 1`, `R > 0` and three families of continuous potentials: if
    at every dial `κ ≥ κ₀` and every dilation `1 ≤ μ ≤ μ₀` the second difference of the box
    means of the three centred dilation defects under the three laws is at most
    `(μ - 1) (A / sqrt κ) + (μ - 1) ^ 2 B` and the three defects are at most `(μ - 1) K` on the
    box, `(μ₀ - 1) K ≤ 1 / 8`, then `natFreeSecondDiffFam` has a limit `G` at the infinite dial
    and is within `μ₀ A / sqrt κ` of it at every dial `κ ≥ κ₀`. -/
theorem exists_limit_natFreeSecondDiffFam_of_chart_laws_inv_sqrt {κ₀ μ₀ R A B K : ℝ}
    (h0 : 0 < κ₀) (hμ₀ : 1 < μ₀) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hK8 : (μ₀ - 1) * K ≤ 1 / 8)
    {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} (hΦm : ∀ k, Continuous (Φm k))
    (hΦ₀ : ∀ k, Continuous (Φ₀ k)) (hΦp : ∀ k, Continuous (Φp k))
    (hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (Φm (μ ^ 2 * κ)) (Φ₀ (μ ^ 2 * κ)) (Φp (μ ^ 2 * κ))
        (famDefect Φm κ μ) (famDefect Φ₀ κ μ) (famDefect Φp κ μ)| ≤
        (μ - 1) * (A / Real.sqrt κ) + (μ - 1) ^ 2 * B)
    (hsup : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * K ∧ |famDefect Φ₀ κ μ x| ≤ (μ - 1) * K ∧
          |famDefect Φp κ μ x| ≤ (μ - 1) * K) :
    ∃ G : ℝ, Filter.Tendsto (natFreeSecondDiffFam D R Φm Φ₀ Φp) Filter.atTop (nhds G) ∧
      ∀ κ : ℝ, κ₀ ≤ κ →
        |G - natFreeSecondDiffFam D R Φm Φ₀ Φp κ| ≤ μ₀ * A / Real.sqrt κ := by
  have hΨ : Filter.Tendsto (fun κ : ℝ ↦ μ₀ * A / Real.sqrt κ) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds Real.tendsto_sqrt_atTop
  exact exists_tendsto_of_majorant (g := natFreeSecondDiffFam D R Φm Φ₀ Φp)
    (Ψ := fun κ : ℝ ↦ μ₀ * A / Real.sqrt κ) (κ₀ := κ₀)
    (fun κ κ₁ hκ hκ₁ ↦
      abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt (lt_of_lt_of_le h0 hκ) hκ₁ hμ₀ hR hA
        hB hK hK8 hΦm hΦ₀ hΦp
        (fun κ' μ h1 h2 h3 _ ↦ hchart κ' μ (hκ.trans h1) h2 h3)
        (fun κ' μ h1 h2 h3 _ ↦ hsup κ' μ (hκ.trans h1) h2 h3)) hΨ

end

end Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
