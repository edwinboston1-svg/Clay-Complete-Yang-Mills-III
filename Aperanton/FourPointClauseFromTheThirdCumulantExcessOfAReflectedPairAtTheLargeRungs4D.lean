/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D

/-!
# The four-point clause from the excess of a third cumulant of a reflected pair at the large rungs

Namespace
`Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The reflected pairing of root 2209 and the third cumulant `wCum3` of root 2212 at the smeared
rescaled cube fields `rungSmeared` of two symbols at the rungs of the two-loop schedule; the
three-point floor `ReflectedThreePointFloorAt` and the closing theorem of root 2219; the floor
from the third cumulant of root 2248.

## What it proves

* `rungPairing`, `rungThird`: the reflected pairing `⟨X, Y⟩` of the smeared fields of two
  symbols at the rung `m`, and the third cumulant `wCum3 (A ∘ θ) A B` of the reflected first
  field, the first field and the second field at the rung `m`.
* `eventually_rung_fits`: for `t₀ > 0` and `R < ℓ_conf`, at every large rung the spacing is at
  most `t₀` and `R` plus the spacing is below half the side of the torus times the spacing.
* `eventually_floor_of_thirdCumulant_excess`: if at every large rung `⟨A, A⟩ > 0` and
  `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (wCum3 (A ∘ θ) A B)²`, the three-point floor
  holds with the constant `δ` at every large rung.
* `exists_fourPointClause_of_thirdCumulant_excess`: THE LAST CONJUNCT OF THE SECOND PREMISE FROM
  ONE INEQUALITY AT THE LARGE RUNGS. For two symbols supported in a ball of a radius
  `R < ℓ_conf` at times at least `t₀ > 0`, at a positive distance from each other, and
  `δ₄ > 0`: if that inequality holds with `δ₄` at every large rung, there are a separated test
  quadruple `T₀` and `δ > 0` with `δ ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam …) T₀‖` at
  every large rung.
* `exists_fourPointClause_of_limits`: THE SAME FROM FOUR LIMITS. If along the schedule
  `⟨A, A⟩ → a`, `⟨B, B⟩ → b`, `⟨A, B⟩ → c`, `⟨B, A⟩ → c'` and `wCum3 (A ∘ θ) A B → k` with
  `a > 0` and `a (a b + c c') < k²`, the conclusion holds.

## The domain of the theorems

Every faithful carrier, every `ℓ_conf > 0`, every `M₁`, every `K`, every coupling sequence.

## Its place

THE FIELD IT WORKS TOWARDS: the last conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626; the
second premise of root 1594): it is the conclusion of the two closing statements here. Their
hypothesis is an inequality between a three-point function and two-point functions of the
reflected pair at the large rungs, or its form in the limit.
-/

open Filter Topology

namespace Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D

noncomputable section

/-- The reflected pairing of the smeared rescaled cube fields of two symbols at the rung `m`. -/
def rungPairing {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x y : Sym) (m : ℕ) : ℝ :=
  reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (rungSmeared F ℓ_conf M₁ K β_sc m x) (rungSmeared F ℓ_conf M₁ K β_sc m y)

/-- The third cumulant of the reflected first field, the first field and the second field of
    two symbols at the rung `m`. -/
def rungThird {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x₀ x₁ : Sym) (m : ℕ) : ℝ :=
  wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
    (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁)

/-- At every large rung the spacing is at most `t₀`, and `R` plus the spacing is below half
    the side of the torus times the spacing. -/
theorem eventually_rung_fits {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {R t₀ : ℝ} (ht₀ : 0 < t₀) (hRℓ : R < ℓ_conf) :
    ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ t₀ ∧
      R + twoLoopSpacing ℓ_conf M₁ m <
        ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  obtain ⟨-, hprod, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have hc : 0 < min t₀ (ℓ_conf - R) := lt_min ht₀ (sub_pos.mpr hRℓ)
  have hsmall : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m < min t₀ (ℓ_conf - R) :=
    ha_zero.eventually (eventually_lt_nhds hc)
  filter_upwards [hsmall] with m hsm
  have hnℓ : ℓ_conf ≤
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K m := one_le_pow₀ (by norm_num)
    calc ℓ_conf = 1 * ℓ_conf := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ K m * ℓ_conf := mul_le_mul_of_nonneg_right h1 hℓ.le
      _ = (2 : ℝ) ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by
        rw [hprod m]
      _ = (2 : ℝ) ^ K m * (dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
        ring
  refine ⟨(hsm.trans_le (min_le_left _ _)).le, ?_⟩
  have h2 : twoLoopSpacing ℓ_conf M₁ m < ℓ_conf - R := hsm.trans_le (min_le_right _ _)
  linarith

/-- **The three-point floor at the large rungs from the excess of a third cumulant.** If at
    every large rung `⟨A, A⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (wCum3 (A ∘ θ) A B)²`, the three-point floor
    of the reflected pair holds with the constant `δ` at every large rung. -/
theorem eventually_floor_of_thirdCumulant_excess {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hRℓ : R < ℓ_conf) {δ : ℝ}
    (hex : ∀ᶠ m : ℕ in atTop, 0 < rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m ∧
      (δ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m ≤ rungThird F ℓ_conf M₁ K β_sc x₀ x₁ m ^ 2) :
    ∀ᶠ m : ℕ in atTop, ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  filter_upwards [hex, eventually_rung_fits hℓ M₁ K ht₀ hRℓ] with m hm hfit
  exact reflectedThreePointFloorAt_of_thirdCumulant F hℓ M₁ K β_sc m x₀ x₁ hR hbdd₀ hbdd₁
    hpos₀ hpos₁ hfit.1 hfit.2 hm.1 hm.2

/-- **The last conjunct of the second premise from the excess of a third cumulant.** For two
    symbols supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, at a
    positive distance from each other, and `δ₄ > 0`: if at every large rung `⟨A, A⟩ > 0` and
    `(δ₄ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (wCum3 (A ∘ θ) A B)²`, there are a
    separated test quadruple and a positive constant with the four-point lower bound at every
    large rung. -/
theorem exists_fourPointClause_of_thirdCumulant_excess {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {δ₄ : ℝ} (hδ₄ : 0 < δ₄)
    (hex : ∀ᶠ m : ℕ in atTop, 0 < rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m ∧
      (δ₄ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m ≤ rungThird F ℓ_conf M₁ K β_sc x₀ x₁ m ^ 2) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ : ℝ), 0 < δ ∧
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  exists_fourPointClause_of_reflected_three_point_floor F hℓ M₁ K β_sc x₀ x₁ hR ht₀ hδ₀₁
    hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hRℓ hδ₄
    (eventually_floor_of_thirdCumulant_excess F hℓ M₁ K β_sc x₀ x₁ hR ht₀ hbdd₀ hbdd₁
      hpos₀ hpos₁ hRℓ hex)

/-- **The last conjunct of the second premise from four limits.** If along the schedule the
    reflected pairings of the two smeared fields tend to `a`, `b`, `c`, `c'` and the third
    cumulant of the reflected first field, the first field and the second field tends to `k`,
    with `a > 0` and `a (a b + c c') < k²`, there are a separated test quadruple and a positive
    constant with the four-point lower bound at every large rung. -/
theorem exists_fourPointClause_of_limits {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {a b c c' k : ℝ}
    (hAA : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₀) atTop (𝓝 a))
    (hBB : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₁) atTop (𝓝 b))
    (hAB : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 c))
    (hBA : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₀) atTop (𝓝 c'))
    (h3 : Tendsto (rungThird F ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 k))
    (ha : 0 < a) (hk : a * (a * b + c * c') < k ^ 2) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ : ℝ), 0 < δ ∧
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  have h2a : (0 : ℝ) < 2 * a := mul_pos (by norm_num) ha
  have hδ₄ : 0 < (k ^ 2 - a * (a * b + c * c')) / (2 * a) := div_pos (by linarith) h2a
  have hδa : (k ^ 2 - a * (a * b + c * c')) / (2 * a) * a =
      (k ^ 2 - a * (a * b + c * c')) / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff h2a.ne' (by norm_num)]
    ring
  have hL : Tendsto (fun m : ℕ ↦
      ((k ^ 2 - a * (a * b + c * c')) / (2 * a) +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m) atTop
      (𝓝 (((k ^ 2 - a * (a * b + c * c')) / (2 * a) + a * b + c * c') * a)) :=
    ((tendsto_const_nhds.add (hAA.mul hBB)).add (hAB.mul hBA)).mul hAA
  have hRt : Tendsto (fun m : ℕ ↦ rungThird F ℓ_conf M₁ K β_sc x₀ x₁ m ^ 2) atTop
      (𝓝 (k ^ 2)) := h3.pow 2
  have hlt : ((k ^ 2 - a * (a * b + c * c')) / (2 * a) + a * b + c * c') * a < k ^ 2 := by
    have e : ((k ^ 2 - a * (a * b + c * c')) / (2 * a) + a * b + c * c') * a =
        (k ^ 2 - a * (a * b + c * c')) / (2 * a) * a + a * (a * b + c * c') := by ring
    rw [e, hδa]
    linarith
  have hev := hL.eventually_lt hRt hlt
  have hpos := hAA.eventually (eventually_gt_nhds ha)
  refine exists_fourPointClause_of_thirdCumulant_excess F hℓ M₁ K β_sc x₀ x₁ hR ht₀ hδ₀₁
    hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hRℓ hδ₄ ?_
  filter_upwards [hev, hpos] with m h1 h2
  exact ⟨h2, h1.le⟩

end

end Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
