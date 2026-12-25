/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MidpointClauseFromTheProductBoundAndTheModulusAlongAColdSchedule4D
import Aperanton.LimitsOfTheTwoPointFunctionsAreInvariantUnderO4FromTwoMirrorsAndTheLawOnTheAxis4D

/-!
# The midpoint clause from the product bound from three points on, along a cold schedule
(`Aperanton.MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D`)

Root 2568 proves the midpoint clause of the second premise from a product bound of the
correlators of the rungs at every number of points from two on and a common modulus on the
shells. Here the product bound is asked from THREE points on: at two points the bound of the limits
follows from the first and the third clause of the premise (the moment bounds of the annulus and
the coarse law at short distances), by the roots 2538 and 2581.

## What it proves

1. **The eighth power is a product bound at two points** (`norm_sq_le_sum_sq`,
   `inv_pow_four_le_rpow`, `one_add_inv_pow_eight_le`, `two_point_product_form`). If
   `|g v| ≤ C (1 + |v|⁻⁸)` for the Euclidean length `|v|` of a separation `v ≠ 0`, with `C ≥ 0`,
   then for every `s ≥ 4`: `|g v| ≤ 2 C (1 + ‖v‖ ^ (-s)) (1 + ‖v‖ ^ (-s))`, with `‖v‖` the largest
   coordinate of `v`.
2. **The family of the limits** (`mirrorFamily_of_limits_from_three`). Along a cold schedule on
   tori with `m ≤ K m`: limits of the correlators at all numbers of points along one filter are
   a family with two mirrors (`MirrorFamily` of root 2563) at the exponent `s` and some constant,
   from a bound of the two-point functions off the diagonal by a power of the inverse separation,
   the law of the two-point functions near the axis of the time, and the product bound at every
   number of points from three on with `4 ≤ s`. No modulus is asked.
3. **The invariance of the limits** (`invariantLimits_from_three`). With `4 ≤ s < 5`, a bound of
   the correlators off the diagonal at every number of points and the common modulus on the
   shells from two points on: every limit of the correlators is invariant under `O(4)`, at every
   number of points.
4. **The midpoint clause** (`testFreeOffDiagMidpoint_from_three`): `TestFreeOffDiagMidpointHyp`.
5. **The second premise and the end theorem** (`CoverProductBoundFromThreeLayer2AHyp`,
   `coverAnnulusOrdersLayer2AHyp_of_productBound_from_three`,
   `complete_of_cold_schedule_and_productBound_from_three`). The second premise with moment
   bounds, with its midpoint clause replaced by the product bound from three points on and the
   modulus from two points on, gives the second premise; with a cold schedule and the tower
   statement of root 2561 it gives the three structures.
6. **The bound at separated points at the rungs does not depend on the radius**
   (`uniform_shell_bound_of_offDiag_bound`, `uniform_shell_bound_of_annulus_orders`). At every
   number of points: from the moment bounds of the annulus, for every separation `δ > 0` there is
   one constant that bounds the correlators of the rungs on the shell of the separation `δ` and
   of every radius `R`, at all rungs from some rung on (the rung depends on `R`).

## From which hypotheses

The cold schedule (`ColdSchedule`) and `m ≤ K m`; the first and the third conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371); one exponent `s` with `4 ≤ s < 5` and one constant
`K₀ ≥ 0` with the product bound (`ProductBound` of root 2568) at every `k ≥ 3`; the common modulus
(`ShellModulus` of root 2507) at every `k ≥ 2`. In statements 2 to 4 the two conjuncts enter in
the forms the library derives from them: the bound off the diagonal on the balls of a quarter of
the side of the torus, and the law near the axis.

## The constants at the values the hypotheses force

The constant of the family is `K₀ + 2 |C| + 1`, with `C` the constant of the bound of the eighth
power of the function of the separation of the limit at two points (root 2538 gives one; no
statement names it). `s ≥ 4` is what the two-point function of a field of the dimension four
asks: the law near the axis has the eighth power of the inverse distance, which a product bound
at two points with `s < 4` does not hold (an argument of this header, not a statement of the
module). `s < 5` is the bar of root 2563.

## The controls

At `‖v‖ = 1` statement 1 reads `|g v| ≤ 8 C` against the hypothesis `|g v| ≤ 2 C` or less. The
bound off the diagonal is asked at every number of points because the limits along one filter
have to exist at every number of points (`exists_filterLimit` of root 2539); the library gives it
from the first conjunct at every number of points. The forged claim offers statement 1 with the
constant `C` in the place of `2 C`; at a large exponent that is false: at `s = 100` and
`v = (2, 0, 0, 0)` the hypothesis allows `|g v| = C (1 + 2⁻⁸)`, above `C (1 + 2⁻¹⁰⁰)²`.

## The field it works towards

The second conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the premise `h2A` of the end
theorems (root 2374, and root 2562 at the tower statement of root 2561). The product bound from
three points on and the common modulus are hypotheses here.

## The row

Root 2568 (`invariantLimits_of_productBound`, `complete_of_cold_schedule_and_productBound`) asks
the product bound at every number of points from two on, with `3 < s < 5`. Root 2563 proves the
invariance of a family with two mirrors. Root 2538 gives the bound of the eighth power of a
function of one separation with two mirrors from its bound on the axis of the time, and root 2581
gives the two mirrors, the symmetries, the continuity and the two bounds for the function of the
separation of a limit at two points (`twoMirrorPositive_sepFun`) and the continuity of a limit
with no modulus (`continuousAt_of_filterLimit`).

## The proofs

Statement 1: the square of the largest coordinate is at most the sum of the squares; for
`‖v‖ ≥ 1` the eighth power of the inverse is at most one; for `‖v‖ < 1` the fourth power of the
inverse is at most `‖v‖ ^ (-s)`. Statement 2: the fields of `MirrorFamily` other than the bound
are the statements of root 2539 on the limits, with the continuity of root 2581; the bound at no
point and at one point as in root 2568 (the one-point function of the rungs is zero); at two
points statement 1 for the function of the separation; from three points on
`ProductBound.limit` of root 2568 and `K₀ ≤ K₀ + 2 |C| + 1`. Statement 3: as in root 2568, limits
at all numbers of points along an ultrafilter below the subsequence, and
`MirrorFamily.rotation_invariant` of root 2563. Statements 4 and 5: root 2507
(`testFreeOffDiagMidpoint_iff_invariantLimits`), the two statements of the library
`faithful_rescaled_hoffB_linear_factorial_of_simple` and
`iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`, and root 2562
(`complete_of_cold_schedule_and_annulus_orders_base`). Statement 6: the proof of
`shellBound_rungCorr_of_offDiag_bound` of root 2507, whose constant is the bound at the separation
and holds no radius; the bound at every number of points is
`faithful_rescaled_hoffB_linear_factorial_of_simple`, with the constant
`C_lin ^ k * k! * (1 + δ ^ (-(4 k + 3)))`.

## The names it supplies

`norm_sq_le_sum_sq`, `inv_pow_four_le_rpow`, `one_add_inv_pow_eight_le`,
`two_point_product_form`, `mirrorFamily_of_limits_from_three`, `invariantLimits_from_three`,
`testFreeOffDiagMidpoint_from_three`, `uniform_shell_bound_of_offDiag_bound`,
`uniform_shell_bound_of_annulus_orders`, `CoverProductBoundFromThreeLayer2AHyp`,
`coverAnnulusOrdersLayer2AHyp_of_productBound_from_three`,
`complete_of_cold_schedule_and_productBound_from_three`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ProductBoundFromThreePointsOn4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4EquivN IsCompactConnectedSimpleLieGroup)
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
  (injective_o4EquivN)
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.MidpointClauseFromTheLimits4D
open Aperanton.LimitsHaveTwoMirrors4D Aperanton.FamilyWithTwoMirrors4D
open Aperanton.MidpointClauseFromTheProductBound4D
open Aperanton.TwoPointFromTwoMirrors4D (TwoMirrorPositive)
open Aperanton.TwoPointLimitsRound4D (sepFun limit_eq_sepFun twoMirrorPositive_sepFun
  continuousAt_of_filterLimit lib_bound_two_le)
open Aperanton.PerturbativeUVDriftCone4D (kappaBanachUV)
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.UVCompositeOperatorLocalization4D (annulusCondCentred
  faithful_rescaled_hoffB_linear_factorial_of_simple)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVOctaveScales4D (uvCoarseSide)
open Aperanton.UVShortDistanceAFAndAnnulus4D (iterCoarseSiteCorr twoPointRadialAF cAFCube)
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
  (iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)

noncomputable section

/-! ## 1. The eighth power is a product bound at two points -/

section TwoPoints

/-- The square of the largest coordinate is at most the sum of the squares. -/
theorem norm_sq_le_sum_sq (v : Spacetime4) : ‖v‖ ^ 2 ≤ ∑ μ, v μ ^ 2 := by
  have h0 : 0 ≤ ∑ μ, v μ ^ 2 := Finset.sum_nonneg fun μ _ ↦ sq_nonneg (v μ)
  have h1 : ‖v‖ ≤ Real.sqrt (∑ μ, v μ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro μ
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun ν ↦ v ν ^ 2)
      (fun ν _ ↦ sq_nonneg (v ν)) (Finset.mem_univ μ))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ μ, v μ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
    _ = ∑ μ, v μ ^ 2 := Real.sq_sqrt h0

theorem inv_pow_four_le_rpow {w s : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hs : 4 ≤ s) :
    (w ^ 4)⁻¹ ≤ w ^ (-s) := by
  have h : w ^ (4 : ℝ) = w ^ 4 := by exact_mod_cast Real.rpow_natCast w 4
  have h4 : w ^ (-(4 : ℝ)) = (w ^ 4)⁻¹ := by
    rw [Real.rpow_neg hw.le, h]
  rw [← h4]
  exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith)

theorem one_add_inv_pow_eight_le {w s : ℝ} (hw : 0 < w) (hs : 4 ≤ s) :
    1 + (w ^ 8)⁻¹ ≤ 2 * ((1 + w ^ (-s)) * (1 + w ^ (-s))) := by
  have hp : 0 ≤ w ^ (-s) := Real.rpow_nonneg hw.le _
  have hpp : 0 ≤ w ^ (-s) * w ^ (-s) := mul_nonneg hp hp
  have h8 : (w ^ 8)⁻¹ ≤ (1 + w ^ (-s)) * (1 + w ^ (-s)) := by
    rcases le_or_gt 1 w with h | h
    · have h1 : (w ^ 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)
      nlinarith
    · have h1 := inv_pow_four_le_rpow hw h.le hs
      have h2 : 0 ≤ (w ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hw.le 4)
      have e8 : w ^ 8 = w ^ 4 * w ^ 4 := by ring
      have e : (w ^ 8)⁻¹ = (w ^ 4)⁻¹ * (w ^ 4)⁻¹ := by
        rw [e8, mul_inv]
      have h3 := mul_le_mul h1 h1 h2 hp
      rw [e]
      nlinarith
  nlinarith

/-- **THE EIGHTH POWER IS A PRODUCT BOUND AT TWO POINTS.** A bound of a function of one separation
by the eighth power of the inverse Euclidean length is, for every exponent `s ≥ 4`, a bound by
the square of `1 + ‖v‖ ^ (-s)`, with twice the constant. -/
theorem two_point_product_form {g : Spacetime4 → ℝ} {C s : ℝ} (hC : 0 ≤ C) (hs : 4 ≤ s)
    (hg : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹))
    {v : Spacetime4} (hv : v ≠ 0) :
    |g v| ≤ 2 * C * ((1 + ‖v‖ ^ (-s)) * (1 + ‖v‖ ^ (-s))) := by
  have hw : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have e8 : ‖v‖ ^ 8 = (‖v‖ ^ 2) ^ 4 := by ring
  have h1 : ‖v‖ ^ 8 ≤ (∑ μ, v μ ^ 2) ^ 4 := by
    rw [e8]
    exact pow_le_pow_left₀ (sq_nonneg ‖v‖) (norm_sq_le_sum_sq v) 4
  have h3 : ((∑ μ, v μ ^ 2) ^ 4)⁻¹ ≤ (‖v‖ ^ 8)⁻¹ := inv_anti₀ (pow_pos hw 8) h1
  have h4 := one_add_inv_pow_eight_le hw hs
  calc |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹) := hg v hv
    _ ≤ C * (2 * ((1 + ‖v‖ ^ (-s)) * (1 + ‖v‖ ^ (-s)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 2 * C * ((1 + ‖v‖ ^ (-s)) * (1 + ‖v‖ ^ (-s))) := by ring

end TwoPoints

/-! ## 2. The limits of the correlators along a cold schedule -/

section Limits

variable {G : Type} {d : ℕ}

/-- **LIMITS AT ALL NUMBERS OF POINTS ALONG ONE FILTER ARE A FAMILY WITH TWO MIRRORS**, along a cold
schedule, with the product bound asked from three points on: at two points the bound follows from
a bound off the diagonal by a power of the inverse separation and the law near the axis of the
time. -/
theorem mirrorFamily_of_limits_from_three [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ B δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : ∀ k, SpacetimeN k → ℝ}
    (hH : ∀ k, FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) U (H k)) :
    ∃ K₁ : ℝ, MirrorFamily H s K₁ := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hg := twoMirrorPositive_sepFun F hℓ hcs hK @hoff hB hc hlat hU (hH 2)
  obtain ⟨C, hC⟩ := hg.bound
  have hC' : ∀ v : Spacetime4, v ≠ 0 →
      |sepFun (H 2) v| ≤ |C| * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹) := fun v hv ↦
    (hC v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hK₁ : K₀ ≤ K₀ + 2 * |C| + 1 := by linarith [abs_nonneg C]
  have hK₁0 : 0 ≤ K₀ + 2 * |C| + 1 := by linarith [abs_nonneg C]
  have hK2 : 2 * |C| ≤ (K₀ + 2 * |C| + 1) ^ 2 := by nlinarith [abs_nonneg C]
  have hprod : ∀ (k : ℕ) (x : SpacetimeN k),
      0 ≤ ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := fun k x ↦
    Finset.prod_nonneg fun i _ ↦ add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hbound : ∀ (k : ℕ) (x : SpacetimeN k), Function.Injective x →
      |H k x| ≤ (K₀ + 2 * |C| + 1) ^ k *
        ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := by
    intro k
    match k with
    | 0 =>
      intro x _
      rw [limit_zero F hℓ M₁ K _ hU (hH 0) x, abs_one, pow_zero, one_mul, Finset.univ_eq_empty,
        Finset.prod_empty]
    | 1 =>
      intro x hx
      have h1 := hH 1 x hx _ (tendsto_midpoint ha (ha0.mono_left hU) x)
      have h2 : H 1 x = 0 := tendsto_nhds_unique h1
        (tendsto_const_nhds.congr fun m ↦ (rungCorr_one F ℓ M₁ K _ m _).symm)
      rw [h2, abs_zero]
      exact mul_nonneg (pow_nonneg hK₁0 1) (hprod 1 x)
    | 2 =>
      intro x hx
      have hne : x 0 ≠ x 1 := fun h ↦ absurd (hx h) (by decide)
      have e1 : x = ![x 0, x 1] := by
        funext i
        fin_cases i <;> rfl
      have h1 : H 2 x = sepFun (H 2) (x 1 - x 0) :=
        (congrArg (H 2) e1).trans (limit_eq_sepFun F hℓ M₁ K _ hU (hH 2) hne)
      have hv : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h2 := two_point_product_form (abs_nonneg C) hs4 hC' hv
      have hq : 0 ≤ ‖x 1 - x 0‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
      have hq0 : ‖x 1 - x 0‖ ^ (-s) ≤
          ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖x 0 - x j‖ ^ (-s) := by
        rw [norm_sub_rev (x 1) (x 0)]
        exact Finset.single_le_sum (f := fun j ↦ ‖x 0 - x j‖ ^ (-s))
          (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 2)⟩)
      have hq1 : ‖x 1 - x 0‖ ^ (-s) ≤
          ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖x 1 - x j‖ ^ (-s) :=
        Finset.single_le_sum (f := fun j ↦ ‖x 1 - x j‖ ^ (-s))
          (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (0 : Fin 2)⟩)
      have hsq : 0 ≤ (1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s)) :=
        mul_nonneg (by linarith) (by linarith)
      rw [h1, Fin.prod_univ_two]
      calc |sepFun (H 2) (x 1 - x 0)|
          ≤ 2 * |C| * ((1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s))) := h2
        _ ≤ (K₀ + 2 * |C| + 1) ^ 2 *
              ((1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s))) :=
            mul_le_mul_of_nonneg_right hK2 hsq
        _ ≤ (K₀ + 2 * |C| + 1) ^ 2 *
              ((1 + ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖x 0 - x j‖ ^ (-s)) *
                (1 + ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖x 1 - x j‖ ^ (-s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
              (sq_nonneg _)
    | k + 3 =>
      intro x hx
      have h1 := ProductBound.limit ha ha0 (@hb (k + 3) (by omega)) hU (hH (k + 3)) hx
      exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hK₁ _) (hprod _ x))
  exact ⟨K₀ + 2 * |C| + 1,
    { cont := fun k x hx ↦ continuousAt_of_filterLimit ha ha0 hU (hH k) hx
      zero := fun x ↦ limit_zero F hℓ M₁ K _ hU (hH 0) x
      add := fun k _ v hx ↦ limit_add F hℓ M₁ K _ hU (hH k) v hx
      act := fun k g _ hx ↦ limit_act F hℓ M₁ K _ hU (hH k) g hx
      perm := fun k π _ hx ↦ limit_perm F hℓ M₁ K _ hU (hH k) π hx
      time := fun S κ w hw ht c ↦ time_mirror_of_limits F hℓ M₁
        (tendsto_atTop_mono hK tendsto_id) _ hU S κ (fun _ _ _ _ ↦ hH _) w hw ht c
      exch := fun S κ w hw ht c ↦ exchange_mirror_of_limits F hℓ hcs hK hU S κ
        (fun _ _ _ _ ↦ hH _) w hw ht c
      nonneg := hK₁0
      bound := hbound }⟩

/-- **THE LIMITS OF THE CORRELATORS ARE INVARIANT UNDER `O(4)`**, at every number of points: along a
cold schedule, from the product bound from three points on with `4 ≤ s < 5`, a bound off the
diagonal at every number of points, the law of the two-point functions near the axis of the time
and the common modulus on the shells. -/
theorem invariantLimits_from_three [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m) {B : ℕ → ℝ → ℝ}
    (hoff : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B k δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B 2 (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hs5 : s < 5) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    (hmod : ∀ k : ℕ, 2 ≤ k → ShellModulus (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k)) (k : ℕ) :
    InvariantLimits (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := by
  intro φ hφ G' hG Q x hx
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨U, hUφ⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ map φ atTop :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hU : (U : Filter ℕ) ≤ atTop := hUφ.trans hφ.tendsto_atTop
  choose H hH using fun k ↦ exists_filterLimit ha ha0
    (shellBound_rungCorr_of_offDiag_bound F hℓ M₁ hKtop (faithfulTwoLoopBetaSchedule F b e) k
      (fun {_} hδ ↦ hoff k hδ))
    (shellModulus_all F hmod k) U hU
  obtain ⟨K₁, hM⟩ := mirrorFamily_of_limits_from_three F hℓ hcs hK (fun {_} hδ ↦ hoff 2 hδ) hB
    hc hlat hs4 hK₀ hb hU hH
  have h : ∀ y : SpacetimeN k, Function.Injective y → H k y = G' y := fun y hy ↦ by
    have h1 := hH k y hy _ (tendsto_midpoint ha (ha0.mono_left hU) y)
    have h2 := filterLimit_of_cellLimit hG y hy _
      (tendsto_midpoint ha (ha0.mono_left hφ.tendsto_atTop) y)
    exact tendsto_nhds_unique h1 (h2.mono_left hUφ)
  rw [← h _ (injective_o4EquivN Q hx), ← h x hx]
  exact hM.rotation_invariant (by linarith) hs5 k Q hx

/-- **THE MIDPOINT CLAUSE FROM THE PRODUCT BOUND FROM THREE POINTS ON AND THE MODULUS**, along a
cold schedule. -/
theorem testFreeOffDiagMidpoint_from_three [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m) {B : ℕ → ℝ → ℝ}
    (hoff : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B k δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B 2 (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hs5 : s < 5) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    (hmod : ∀ k : ℕ, 2 ≤ k → ShellModulus (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k)) :
    TestFreeOffDiagMidpointHyp F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) :=
  (testFreeOffDiagMidpoint_iff_invariantLimits F hℓ M₁ K _
    (fun k _ ↦ shellBound_rungCorr_of_offDiag_bound F hℓ M₁ (tendsto_atTop_mono hK tendsto_id)
      (faithfulTwoLoopBetaSchedule F b e) k (fun {_} hδ ↦ hoff k hδ)) hmod).mpr
      fun k _ ↦ invariantLimits_from_three F hℓ hcs hK hoff hB hc hlat hs4 hs5 hK₀ hb hmod k

end Limits

/-! ## 3. The bound at separated points that does not depend on the radius -/

section UniformBound

variable {G : Type} {d : ℕ}

/-- **THE BOUND OF THE CORRELATORS OF THE RUNGS ON A SHELL DOES NOT DEPEND ON ITS RADIUS**, at every
number of points: from the bound off the diagonal on the balls of a quarter of the side of the
torus, at every rung from some rung on, on the shell of the separation `δ` and of the radius `R`,
the correlator is at most `B δ`. -/
theorem uniform_shell_bound_of_offDiag_bound [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) (k : ℕ) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B δ)
    {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ, OnShell (twoLoopSpacing ℓ M₁ m) δ R n →
      |rungCorr F ℓ M₁ K β k m n| ≤ B δ := by
  obtain ⟨hpos, -, -, -⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hside := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK).2
  filter_upwards [hoff hδ, hside.eventually (eventually_ge_atTop (4 * R))] with m h1 h2 n hn
  have h3 := h1 (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n) hn.1 fun i ↦
    (hn.2 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)
  unfold siteCorr at h3
  rw [cellIdx_midpoint (hpos m) n] at h3
  exact h3

/-- **THE SAME FROM THE MOMENT BOUNDS OF THE ANNULUS**: at every number of points and every
separation there is one constant for the shells of every radius. -/
theorem uniform_shell_bound_of_annulus_orders [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) {C_ann δ_uv : ℝ} (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ,
      OnShell (twoLoopSpacing ℓ M₁ m) δ R n → |rungCorr F ℓ M₁ K β k m n| ≤ C := by
  have hbound := (faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos huv_le1
    hK β hann_uv).2
  exact ⟨_, fun R hR ↦ uniform_shell_bound_of_offDiag_bound F hℓ M₁ hK β k
    (fun {_} hδ' ↦ hbound k hδ') hδ hR⟩

end UniformBound

/-! ## 4. The second premise and the end theorem -/

section Premise

/-- **THE SECOND PREMISE WITH THE PRODUCT BOUND FROM THREE POINTS ON**: the second premise with
moment bounds (`CoverAnnulusOrdersLayer2AHyp`) with its midpoint clause replaced by the product
bound of the correlators on the shells at every number of points from three on, with one exponent
`4 ≤ s < 5`, and their common modulus on the shells at every number of points from two on. -/
def CoverProductBoundFromThreeLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann δ_uv : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∃ s K₀ : ℝ, 4 ≤ s ∧ s < 5 ∧ 0 ≤ K₀ ∧
      (∀ k : ℕ, 3 ≤ k →
        ProductBound (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) s K₀) ∧
      ∀ k : ℕ, 2 ≤ k →
        ShellModulus (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SECOND PREMISE FROM ITS FORM WITH THE PRODUCT BOUND FROM THREE POINTS ON**, along a cold
schedule. -/
theorem coverAnnulusOrdersLayer2AHyp_of_productBound_from_three
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m)
    (h : CoverProductBoundFromThreeLayer2AHyp L F ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F b e)) :
    CoverAnnulusOrdersLayer2AHyp L F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F b e) := by
  obtain ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, h1, h2, h3, h4, hmom,
    ⟨s, K₀, hs4, hs5, hK₀, hp, hmod⟩, htwo, hfour⟩ := h
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  have hbound := (faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ h1 h2 h3 hKtop
    (faithfulTwoLoopBetaSchedule F b e) hmom).2
  have hlaw := iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L F hℓ K
    (faithfulTwoLoopBetaSchedule F b e) aSeq s₁ htwo
  exact ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, h1, h2, h3, h4, hmom,
    hmid_tendsto_of_testFree_shellC2_kernel F (testFreeOffDiagMidpoint_from_three F hℓ hcs hK
      (fun k {_} hδ ↦ hbound k hδ) (fun _ hδ ↦ lib_bound_two_le _ hδ) hlaw.1.le hlaw.2.1
      hs4 hs5 hK₀ hp hmod), htwo, hfour⟩

end Premise

section EndTheorem

open scoped InnerProductSpace
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- **THE END THEOREM WITH THE PRODUCT BOUND FROM THREE POINTS ON**: the three structures from one
cold schedule, the second premise with the product bound from three points on and the modulus in
the place of its midpoint clause, and the tower statement with growing curvature multipliers at
a base exponent (root 2561), on the tori of any `K` with `m ≤ K m`. -/
theorem complete_of_cold_schedule_and_productBound_from_three
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverProductBoundFromThreeLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_and_annulus_orders_base L hfaith hℓ hcs K hK
    (coverAnnulusOrdersLayer2AHyp_of_productBound_from_three L _ hℓ hcs hK h2A) hfb

end EndTheorem

end

end Aperanton.ProductBoundFromThreePointsOn4D
