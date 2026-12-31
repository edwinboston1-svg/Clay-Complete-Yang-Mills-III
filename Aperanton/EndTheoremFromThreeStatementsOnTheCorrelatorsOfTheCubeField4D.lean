/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitsOfTheCorrelatorsAtGenericConfigurationsWithNoModulus4D

/-!
# The end theorem from three statements on the correlators of the cube field

Namespace `Aperanton.ThreeStatementsOnTheCorrelators4D`.

## What it proves

THE END THEOREM WITH THE SECOND PREMISE ON THE CORRELATORS ALONE
(`complete_of_cold_schedule_and_correlators_base`): for every simply connected compact simple group
with a faithful carrier, the three structures `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D` exist from

* one cold schedule (`ColdSchedule`);
* THREE STATEMENTS ON THE CORRELATORS of the rescaled cube field along it
  (`CoverCorrelatorsLayer2AHyp`):
  1. the product bound (`CorrelatorProductBound`): at every number `k ≥ 2` of points, off the
     diagonal, the correlator is at most `K₀ ^ k ∏ i, (1 + ∑ j ≠ i, ‖y i - y j‖ ^ (-4))`;
  2. the law of the two-point functions near the axis of the time (`TwoPointAxisLaw`);
  3. one four-point cumulant that stays away from zero;
* the tower statement with growing curvature multipliers at a base exponent.

The steps:

1. `prod_factor_le`, `CorrelatorProductBound.offDiag`: the product bound gives the bound off the
   diagonal with one factorial that the moments of the annulus mean give.
2. `tendsto_smeared_turn`: THE LATTICE SCHWINGER FUNCTIONS AT A TEST FUNCTION OF THE OFF-DIAGONAL
   CLASS AND AT ITS TURN HAVE ONE LIMIT along the full sequence of the rungs: almost every
   configuration is generic, over distinct places, with a generic turn (`ae_injective_places`,
   `ae_generic_volume`), there the correlators and their turns have one limit
   (`tendsto_turn_sub`), and the bound off the diagonal dominates.
3. `CoverLimitsLayer2AHyp`: the second premise in the form the end theorem reads: the bound off the
   diagonal, the limits at a turn of a test function, the law near the axis, the four-point
   cumulant. It follows from the correlators alone (`coverLimits_of_correlators`), from the moments
   of the annulus mean with the product bound from three points on and no modulus
   (`coverLimits_of_moments_and_productBound`), and from `CoverAnnulusOrdersLayer2AHyp`
   (`coverLimits_of_annulus_orders`).
4. `complete_on_one_torus_sequence_of_limits`, `complete_of_cold_schedule_and_limits_base`: the end
   theorem from that form.

## From which hypotheses

A cold schedule on tori with `m ≤ K m`, the three statements on the correlators, and the tower
statement. The moment clause of the annulus mean, the midpoint clause and the common modulus of the
library's second premise are not among the hypotheses: the first and the second are consequences
as far as the end theorem reads them, the third is a theorem at almost every configuration.

## The row in the library

`complete_of_cold_schedule_and_annulus_orders_base`
(`EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowthAtABaseExponent4D`) takes four clauses: the
moments of the annulus mean, the midpoint clause, the coarse law and the four-point cumulant;
`complete_of_cold_schedule_and_productBound_from_three`
(`MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D`) has the product bound
from three points on and `ShellModulus` in the place of the midpoint clause.

## The constants at the values the hypotheses force

`C_lin = 96 K₀ + 1`: `16` from the passage between the norms at half the separation, `3` from
`k ^ k ≤ 3 ^ k k!`, `2` from `(1 + u) ^ k ≤ 2 ^ k (1 + u ^ k)`. The exponent `4` of the product
bound is the dimension of the field: at one separation `δ` it gives `δ ^ (-4 k)`.

## The controls

At `k = 0` and `k = 1` the correlators are one and zero and the bound holds with no hypothesis. A
field with correlators that are products of a two-point function `‖x‖ ^ (-8)` over pairings has the
product bound: each pair pays the fourth power at both of its points.

## The field it works towards

The second premise (`h2A`) of the end theorems of the library.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ThreeStatementsOnTheCorrelators4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN schwartzO4N
  IsCompactConnectedSimpleLieGroup)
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
  (o4EquivN_rot01Orthogonal)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
  (rotPlane)
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.LimitsHaveTwoMirrors4D (rungCorr_zero)
open Aperanton.FamilyWithTwoMirrors4D (under)
open Aperanton.FamilyWithTwoMirrorsOffANullSet4D (ae_ne_of_linear ae_generic_volume)
open Aperanton.MidpointClauseFromTheProductBound4D (ProductBound half_le_norm rungCorr_one)
open Aperanton.LimitsOfTheCorrelatorsWithNoModulus4D (tendsto_turn_sub)
open Aperanton.TwoPointLimitsRound4D (lib_bound_two_le)
open Aperanton.PerturbativeUVDriftCone4D (kappaBanachUV)
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.UVCompositeOperatorLocalization4D (annulusCondCentred
  faithful_rescaled_hoffB_linear_factorial_of_simple)
open Aperanton.UVShortDistanceAFAndAnnulus4D (twoPointRadialAF cAFCube
  faithful_hv_floor_of_offDiag_hLat_af)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)

noncomputable section

/-! ## 1. The product bound off the diagonal -/

section ProductBoundOffTheDiagonal

/-- At a configuration whose points are pairwise at least `δ` apart, the product over the points of
    one plus the sum of the inverse fourth powers of the distances is at most
    `96 ^ k * k! * (1 + δ ^ (-(4 k + 3)))`. -/
lemma prod_factor_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) {y : SpacetimeN k}
    (hy : y ∈ offDiagShell4D k δ) :
    ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))
      ≤ 96 ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = δ⁻¹ ^ 4 := ⟨_, rfl⟩
  have hδ' : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact pow_nonneg hδ'.le 4
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := zero_le_one.trans hk1
  have h1 : ∀ i : Fin k, 1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ))
      ≤ 16 * k * (1 + u) := by
    intro i
    have h2 : ∀ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)) ≤ 16 * u := fun j hj ↦ by
      have h3 := Real.rpow_le_rpow_of_nonpos (half_pos hδ)
        (half_le_norm hδ (hy i j (Finset.ne_of_mem_erase hj).symm))
        (by norm_num : (-(4 : ℝ)) ≤ 0)
      refine h3.trans (le_of_eq ?_)
      have h4 : (δ / 2) ^ (4 : ℝ) = (δ / 2) ^ (4 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (δ / 2) 4
      rw [Real.rpow_neg (half_pos hδ).le, h4, hu, div_pow, inv_div, inv_pow, div_eq_mul_inv]
      norm_num
    have h5 : ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)) ≤ k * (16 * u) := by
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hu0)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    calc 1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)) ≤ 1 + k * (16 * u) := by
          linarith
      _ ≤ 16 * k + k * (16 * u) := by linarith
      _ = 16 * k * (1 + u) := by ring
  have h7 : ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))
      ≤ ∏ _i : Fin k, (16 * k * (1 + u)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) fun i _ ↦ h1 i
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h7
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h8 : (k : ℝ) ^ k ≤ 3 ^ k * (Nat.factorial k : ℝ) := by
    have h9 := Real.pow_div_factorial_le_exp (k : ℝ) hk0 k
    rw [div_le_iff₀ hf] at h9
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ hf.le)
    calc Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have e : δ ^ (-(4 * (k : ℤ) + 3)) = δ⁻¹ ^ (4 * k + 3) := by
    rw [zpow_neg, ← inv_zpow]
    exact_mod_cast zpow_natCast δ⁻¹ (4 * k + 3)
  have h15 : 0 ≤ δ⁻¹ ^ (4 * k + 3) := pow_nonneg hδ'.le _
  have h10 : (1 + u) ^ k ≤ 2 ^ k * (1 + δ⁻¹ ^ (4 * k + 3)) := by
    have h11 := add_pow_le zero_le_one hu0 k
    rw [one_pow] at h11
    have h12 : u ^ k ≤ 1 + δ⁻¹ ^ (4 * k + 3) := by
      rw [hu, ← pow_mul]
      rcases le_total δ⁻¹ 1 with h | h
      · have h16 : δ⁻¹ ^ (4 * k) ≤ 1 := pow_le_one₀ hδ'.le h
        linarith
      · have h16 : δ⁻¹ ^ (4 * k) ≤ δ⁻¹ ^ (4 * k + 3) :=
          pow_le_pow_right₀ h (Nat.le_add_right _ 3)
        linarith
    have h13 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, pow_succ']
    calc (1 + u) ^ k ≤ 2 ^ (k - 1) * (1 + u ^ k) := h11
      _ ≤ 2 ^ (k - 1) * (2 * (1 + δ⁻¹ ^ (4 * k + 3))) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg zero_le_two _)
      _ = 2 ^ k * (1 + δ⁻¹ ^ (4 * k + 3)) := by rw [h13]; ring
  rw [e]
  calc ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))
      ≤ (16 * k * (1 + u)) ^ k := h7
    _ = 16 ^ k * (k : ℝ) ^ k * (1 + u) ^ k := by rw [mul_pow, mul_pow]
    _ ≤ 16 ^ k * (3 ^ k * (Nat.factorial k : ℝ)) * (2 ^ k * (1 + δ⁻¹ ^ (4 * k + 3))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h8 (pow_nonneg (by norm_num) _)) h10
          (pow_nonneg (by linarith) _)
          (mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (pow_nonneg (by norm_num) _) hf.le))
    _ = 96 ^ k * (Nat.factorial k : ℝ) * (1 + δ⁻¹ ^ (4 * k + 3)) := by
        have h17 : (96 : ℝ) ^ k = 16 ^ k * 3 ^ k * 2 ^ k := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        rw [h17]
        ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE PRODUCT BOUND OF THE CORRELATORS**: at every number `k ≥ 2` of points and every
    separation `δ`, eventually in the rung, the correlator of the rescaled cube field at a
    configuration in the ball of a quarter of the side of the torus whose points are pairwise at
    least `δ` apart is at most `K₀ ^ k` times the product over the points of one plus the sum of the
    inverse fourth powers of the distances to the other points. -/
def CorrelatorProductBound (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (K₀ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
    y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
    |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
      (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
        (cube4 (twoLoopTorusSide M₁ K m))) k y|
      ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))

/-- **THE LAW OF THE TWO-POINT FUNCTIONS NEAR THE AXIS OF THE TIME**: at short separations `r`,
    eventually in the rung, the two-point function of the rescaled cube field at two points near
    the origin and near the point `r` of the axis is within `ε r⁻⁸ (log (1/r))⁻²` of
    `twoPointRadialAF c`. -/
def TwoPointAxisLaw (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
    ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
            (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε

variable {F : FaithfulGaugeCarrier G d} {ℓ : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β : ℕ → ℝ}
  {K₀ : ℝ}

/-- **THE PRODUCT BOUND GIVES THE BOUND OFF THE DIAGONAL** at every number of points, with one
    factorial: the bound that the moments of the annulus mean give. -/
theorem CorrelatorProductBound.offDiag [T2Space G] [SecondCountableTopology G]
    (h : CorrelatorProductBound F ℓ M₁ K β K₀) (hK₀ : 0 ≤ K₀) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y|
        ≤ (96 * K₀ + 1) ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hz : ∀ n : ℤ, 0 ≤ δ ^ n := fun n ↦ zpow_nonneg hδ.le n
  have hC : 0 ≤ 96 * K₀ + 1 := by linarith
  match k with
  | 0 =>
    refine Eventually.of_forall fun m y _ _ ↦ ?_
    have e := rungCorr_zero F ℓ M₁ K β m (cellIdx (twoLoopSpacing ℓ M₁ m) 0 y)
    change |rungCorr F ℓ M₁ K β 0 m (cellIdx (twoLoopSpacing ℓ M₁ m) 0 y)| ≤ _
    rw [e, abs_one, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact le_add_of_nonneg_right (hz _)
  | 1 =>
    refine Eventually.of_forall fun m y _ _ ↦ ?_
    have e := rungCorr_one F ℓ M₁ K β m (cellIdx (twoLoopSpacing ℓ M₁ m) 1 y)
    change |rungCorr F ℓ M₁ K β 1 m (cellIdx (twoLoopSpacing ℓ M₁ m) 1 y)| ≤ _
    rw [e, abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hC _) (Nat.cast_nonneg _))
      (add_nonneg zero_le_one (hz _))
  | k + 2 =>
    filter_upwards [h (k + 2) (Nat.le_add_left 2 k) hδ] with m hm y hy hyb
    refine (hm y hy hyb).trans ?_
    have h1 := prod_factor_le (Nat.le_add_left 1 (k + 1)) hδ hy
    calc K₀ ^ (k + 2) * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))
        ≤ K₀ ^ (k + 2) * (96 ^ (k + 2) * (Nat.factorial (k + 2) : ℝ) *
            (1 + δ ^ (-(4 * ((k + 2 : ℕ) : ℤ) + 3)))) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hK₀ _)
      _ = (96 * K₀) ^ (k + 2) * (Nat.factorial (k + 2) : ℝ) *
            (1 + δ ^ (-(4 * ((k + 2 : ℕ) : ℤ) + 3))) := by
          rw [mul_pow]
          ring
      _ ≤ (96 * K₀ + 1) ^ (k + 2) * (Nat.factorial (k + 2) : ℝ) *
            (1 + δ ^ (-(4 * ((k + 2 : ℕ) : ℤ) + 3))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg _))
            (add_nonneg zero_le_one (hz _))

/-- The product bound off the diagonal is the product bound on the shells. -/
theorem CorrelatorProductBound.on_shells (h : CorrelatorProductBound F ℓ M₁ K β K₀) (hℓ : 0 < ℓ)
    (hK : Tendsto K atTop atTop) {k : ℕ} (hk : 2 ≤ k) :
    ProductBound (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) 4 K₀ := by
  intro δ R hδ hR
  obtain ⟨hpos, -, -, -⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hside := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK).2
  filter_upwards [h k hk hδ, hside.eventually (eventually_ge_atTop (4 * R))] with m h1 h2 n hn
  have h3 := h1 (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n) hn.1 fun i ↦
    (hn.2 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)
  unfold siteCorr at h3
  rw [cellIdx_midpoint (hpos m) n] at h3
  exact h3

end ProductBoundOffTheDiagonal

/-! ## 2. The turn of a test function -/

section Turn

/-- Almost all configurations have their points over distinct places of the plane of the time and
    the first axis. -/
lemma ae_injective_places (k : ℕ) :
    ∀ᵐ x : SpacetimeN k, Function.Injective fun j ↦ under (x j) := by
  classical
  have h : ∀ᵐ x : SpacetimeN k, ∀ i j : Fin k, i ≠ j → x i 0 ≠ x j 0 := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun x h ↦ absurd hij h
    · have hv : ((LinearMap.proj 0 : Spacetime4 →ₗ[ℝ] ℝ).comp
          ((LinearMap.proj i : (Fin k → Spacetime4) →ₗ[ℝ] Spacetime4) - LinearMap.proj j))
          (Pi.single i (Pi.single 0 1)) ≠ 0 := by
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.proj_apply,
          LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), sub_zero,
          Pi.single_eq_same]
        exact one_ne_zero
      filter_upwards [ae_ne_of_linear (volume : Measure (SpacetimeN k)) _ hv 0] with x hx _ h2
      refine hx ?_
      change x i 0 - x j 0 = 0
      rw [h2, sub_self]
  filter_upwards [h] with x hx i j hij
  by_contra hne
  exact hx i j hne (congrArg Complex.re hij)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE LATTICE SCHWINGER FUNCTIONS AT A TEST FUNCTION AND AT ITS TURN HAVE ONE LIMIT**, along the
    full sequence of the rungs and for every test function of the off-diagonal class: along a cold
    schedule, from the bound off the diagonal at every number of points, the law of the two-point
    functions near the axis of the time and the product bound on the shells from three points on.
    No modulus is among the hypotheses. -/
theorem tendsto_smeared_turn (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℕ → ℝ → ℝ}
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
    (hlat : TwoPointAxisLaw F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) c)
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hs5 : s < 5) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    (k : ℕ) (F_s : OffDiagSchwartzSubmodule k) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
          (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
            (faithfulTwoLoopBetaSchedule F b e m) (cube4 (twoLoopTorusSide M₁ K m))) k
          (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
        latticeSchwinger F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
          (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
            (faithfulTwoLoopBetaSchedule F b e m) (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsupp⟩ := F_s.2
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  have hside := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hKtop).2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) := ⟨_, rfl⟩
  rw [← hQ]
  have hcos : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hturn : ∀ x : SpacetimeN k,
      o4EquivN k Q x = rotPlane (0 : Fin 4) 1 (Real.arccos (3 / 5)) x := fun x ↦ by
    rw [hQ]
    exact o4EquivN_rot01Orthogonal (by norm_num) hcos hsin x
  -- the correlators as functions of the configuration
  obtain ⟨S, hS⟩ : ∃ S : ℕ → SpacetimeN k → ℝ, S = fun m ↦
      siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m) (cube4 (twoLoopTorusSide M₁ K m))) k := ⟨_, rfl⟩
  have hSm : ∀ m, Measurable (S m) := fun m ↦ by
    rw [hS]
    exact measurable_siteCorr _ _ _ _ _ _
  have hSb : ∀ m, ∃ C, ∀ x, |S m x| ≤ C := fun m ↦ by
    rw [hS]
    exact ⟨_, fun x ↦ abs_siteCorr_le _ _ _ _ _ _ x⟩
  have hSc : ∀ m x, S m x = rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m
      (cellIdx (twoLoopSpacing ℓ M₁ m) k x) := fun m x ↦ by
    rw [hS]
    rfl
  have hSi : ∀ (m : ℕ) (f : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
          (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
            (faithfulTwoLoopBetaSchedule F b e m) (cube4 (twoLoopTorusSide M₁ K m))) k f
        = ∫ x, f x * ((S m x : ℝ) : ℂ) := fun m f ↦ by
    rw [hS]
    exact latticeSchwinger_apply_siteCorr _ _ _ _ _ _ f
  have hoff' : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
        |S m y| ≤ B k δ := by
    rw [hS]
    exact hoff k hδ
  -- the turned test function
  obtain ⟨f, hf⟩ : ∃ f, f = schwartzO4N k Q F_s.1 := ⟨_, rfl⟩
  have hfx : ∀ x, f x = F_s.1 (o4EquivN k Q x) := fun x ↦ by
    rw [hf]
    rfl
  have hQm : Measurable (o4EquivN k Q) := (o4EquivN k Q).continuous.measurable
  have hint : ∀ g : SpacetimeN k → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
      Integrable fun x ↦ f x * ((g x : ℝ) : ℂ) := fun g hg ⟨C, hC⟩ ↦
    f.integrable.mul_bdd (c := C) (Complex.measurable_ofReal.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hC x)
  have hdiff : ∀ m, (∫ x, f x * ((S m x : ℝ) : ℂ)) - ∫ x, F_s.1 x * ((S m x : ℝ) : ℂ)
      = ∫ x, f x * ((S m x - S m (o4EquivN k Q x) : ℝ) : ℂ) := fun m ↦ by
    have h1 : ∫ x, F_s.1 x * ((S m x : ℝ) : ℂ)
        = ∫ x, f x * ((S m (o4EquivN k Q x) : ℝ) : ℂ) := by
      refine ((measurePreserving_o4EquivN k Q).integral_comp
        (o4EquivN k Q).toHomeomorph.measurableEmbedding
        fun y ↦ F_s.1 y * ((S m y : ℝ) : ℂ)).symm.trans
          (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
      change F_s.1 (o4EquivN k Q x) * ((S m (o4EquivN k Q x) : ℝ) : ℂ)
        = f x * ((S m (o4EquivN k Q x) : ℝ) : ℂ)
      rw [hfx]
    obtain ⟨C, hC⟩ := hSb m
    rw [h1, ← integral_sub (hint _ (hSm m) ⟨C, hC⟩)
      (hint (fun x ↦ S m (o4EquivN k Q x)) ((hSm m).comp hQm) ⟨C, fun x ↦ hC _⟩)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change f x * ((S m x : ℝ) : ℂ) - f x * ((S m (o4EquivN k Q x) : ℝ) : ℂ)
      = f x * ((S m x - S m (o4EquivN k Q x) : ℝ) : ℂ)
    rw [Complex.ofReal_sub, mul_sub]
  have hlim : Tendsto (fun m ↦ ∫ x, f x * ((S m x - S m (o4EquivN k Q x) : ℝ) : ℂ)) atTop
      (𝓝 (∫ _x : SpacetimeN k, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ * (2 * B k δ))
      (Eventually.of_forall fun m ↦ (f.continuous.measurable.mul (Complex.measurable_ofReal.comp
        ((hSm m).sub ((hSm m).comp hQm)))).aestronglyMeasurable) ?_
      (f.integrable.norm.mul_const _) ?_
    · filter_upwards [hoff', hside.eventually (eventually_ge_atTop (4 * R))] with m h1 h2
      refine Eventually.of_forall fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : f x = 0
      · rw [hx, norm_zero, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hfx] at hx
        obtain ⟨h3, h4⟩ := hsupp _ hx
        have h5 : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2 := fun i ↦ by
          have h := h3 i
          change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ R ^ 2 at h
          rwa [euclidNormSq4_o4Equiv4] at h
        have h6 : x ∈ offDiagShell4D k δ := fun i j hij ↦ by
          have h := h4 i j hij
          change δ ^ 2 ≤ euclidNormSq4 (o4Equiv4 Q (x i) - o4Equiv4 Q (x j)) at h
          rwa [← map_sub, euclidNormSq4_o4Equiv4] at h
        have h7 : R ^ 2 ≤ ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) ^ 2 :=
          pow_le_pow_left₀ hR.le (by linarith) 2
        have h8 := h1 x h6 fun i ↦ (h5 i).trans h7
        have h9 := h1 (o4EquivN k Q x) h4 fun i ↦ (h3 i).trans h7
        exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [ae_generic_volume k,
        (measurePreserving_o4EquivN k Q).quasiMeasurePreserving.ae (ae_generic_volume k),
        ae_injective_places k] with x h1 h2 h3
      rw [hturn] at h2
      have h4 := (tendsto_turn_sub F hℓ hcs hK hoff hB hc hlat hs4 hs5 hK₀ hb _ h1 h2 h3).neg
      rw [neg_zero] at h4
      have h5 := (Complex.continuous_ofReal.tendsto 0).comp h4
      rw [Complex.ofReal_zero] at h5
      have h6 := h5.const_mul (f x)
      rw [mul_zero] at h6
      refine h6.congr fun m ↦ ?_
      rw [Function.comp_apply, neg_sub, hSc, hSc, hturn]
  rw [integral_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  rw [← hf, hSi, hSi]
  exact (hdiff m).symm

end Turn

/-! ## 3. The second premise in the form the end theorem reads, and its sources -/

section Premise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE SECOND PREMISE IN THE FORM THE END THEOREM READS**: the bound of the correlators of the
    rescaled cube field off the diagonal, one limit of the lattice Schwinger functions at a test
    function of the off-diagonal class and at its turn, the law of the two-point functions near
    the axis of the time, and a four-point cumulant that stays away from zero. -/
def CoverLimitsLayer2AHyp (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G d)
    (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  ∃ (C_lin : ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 1 ≤ C_lin ∧ 0 < δ4 ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y|
        ≤ C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k), Tendsto (fun m : ℕ ↦
      latticeSchwinger F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ M₁ m)
          (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
            (cube4 (twoLoopTorusSide M₁ K m))) k
          (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
        latticeSchwinger F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ M₁ m)
          (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1) atTop (𝓝 0)) ∧
    TwoPointAxisLaw F ℓ M₁ K β (cAFCube d F.c_R (simpleLieDim L)) ∧
    ∀ᶠ m : ℕ in atTop, δ4 ≤ ‖ursellCumulant4
      (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ M₁) β
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁)) m) T₀‖

/-- **THE SECOND PREMISE ON THE CORRELATORS ALONE**, in three statements: the product bound at every
    number of points, the law of the two-point functions near the axis of the time, and a
    four-point cumulant that stays away from zero. -/
def CoverCorrelatorsLayer2AHyp (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  (∃ K₀ : ℝ, 0 ≤ K₀ ∧ CorrelatorProductBound F ℓ M₁ K β K₀) ∧
  TwoPointAxisLaw F ℓ M₁ K β (cAFCube d F.c_R (simpleLieDim L)) ∧
  ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧ ∀ᶠ m : ℕ in atTop, δ4 ≤ ‖ursellCumulant4
    (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ M₁) β
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁)) m) T₀‖

/-- The constant of the short-distance law is positive. -/
lemma cAFCube_simple_pos (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G d) :
    0 < cAFCube d F.c_R (simpleLieDim L) := by
  have hN : (0 : ℝ) < (simpleLieDim L : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
  have hd : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hc := F.hc_R_pos
  unfold cAFCube
  positivity

/-- A bound with one factorial is a bound with its square. -/
lemma le_factorial_sq {C w x : ℝ} {k : ℕ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h : x ≤ C ^ k * (Nat.factorial k : ℝ) * w) : x ≤ C ^ k * (Nat.factorial k : ℝ) ^ 2 * w := by
  have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have h2 : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg hC k)) hw)

/-- **THE FORM THE END THEOREM READS, FROM THE CORRELATORS ALONE**, along a cold schedule on tori
    with `m ≤ K m`. -/
theorem coverLimits_of_correlators (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m)
    (h : CoverCorrelatorsLayer2AHyp L F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e)) :
    CoverLimitsLayer2AHyp L F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) := by
  obtain ⟨⟨K₀, hK₀, hP⟩, hlat, T₀, δ4, hδ4, hU⟩ := h
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  refine ⟨96 * K₀ + 1, T₀, δ4, by linarith, hδ4, fun k {δ} hδ ↦ ?_,
    tendsto_smeared_turn F hℓ hcs hK
      (B := fun k δ ↦ (96 * K₀ + 1) ^ k * (Nat.factorial k : ℝ) *
        (1 + δ ^ (-(4 * (k : ℤ) + 3))))
      (fun k {_} hδ ↦ hP.offDiag hK₀ k hδ) (fun _ hδ ↦ lib_bound_two_le _ hδ)
      (cAFCube_simple_pos L F).le hlat (le_refl 4) (by norm_num) hK₀
      fun k hk ↦ hP.on_shells hℓ hKtop (le_trans (by norm_num) hk), hlat, hU⟩
  filter_upwards [hP.offDiag hK₀ k hδ] with m hm y hy hyb
  exact le_factorial_sq (by linarith) (add_nonneg zero_le_one (zpow_nonneg hδ.le _)) (hm y hy hyb)

/-- **THE FORM THE END THEOREM READS, FROM THE MOMENTS OF THE ANNULUS MEAN AND THE PRODUCT BOUND
    FROM THREE POINTS ON**: the premise `CoverProductBoundFromThreeLayer2AHyp` of the library with
    its clause on a common modulus left out. -/
theorem coverLimits_of_moments_and_productBound (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m)
    {C_ann δ_uv : ℝ} (hC_ann : 1 ≤ C_ann) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    (hmom : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hs5 : s < 5) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    (hlat : TwoPointAxisLaw F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e)
      (cAFCube d F.c_R (simpleLieDim L)))
    {T₀ : SeparatedTestQuadruple4D} {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hU : ∀ᶠ m : ℕ in atTop, δ4 ≤ ‖ursellCumulant4
      (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ M₁)
        (faithfulTwoLoopBetaSchedule F b e) (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁)) m)
        T₀‖) :
    CoverLimitsLayer2AHyp L F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hC, hbound⟩ := faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos
    huv_le1 hKtop (faithfulTwoLoopBetaSchedule F b e) hmom
  refine ⟨_, T₀, δ4, hC, hδ4, fun k {δ} hδ ↦ ?_,
    tendsto_smeared_turn F hℓ hcs hK (fun k {_} hδ ↦ hbound k hδ)
      (fun _ hδ ↦ lib_bound_two_le _ hδ) (cAFCube_simple_pos L F).le hlat hs4 hs5 hK₀ hb,
    hlat, hU⟩
  filter_upwards [hbound k hδ] with m hm y hy hyb
  exact le_factorial_sq (zero_le_one.trans hC) (add_nonneg zero_le_one (zpow_nonneg hδ.le _))
    (hm y hy hyb)

/-- **THE FORM THE END THEOREM READS HOLDS UNDER THE SECOND PREMISE WITH MOMENT BOUNDS**, along
    every schedule. -/
theorem coverLimits_of_annulus_orders (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) {β : ℕ → ℝ} (h : CoverAnnulusOrdersLayer2AHyp L F ℓ M₁ K β) :
    CoverLimitsLayer2AHyp L F ℓ M₁ K β := by
  obtain ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, hC_ann, huv_pos, huv_le1, hδ4, hann, hmid, hcoarse,
    hU⟩ := h
  obtain ⟨-, hC, -, -, hoffB, -, hrot, hlat, -, -⟩ :=
    faithful_layer2A_of_annulus_orders_midpointTendsto_and_coarseAF L F hℓ hC_ann huv_pos huv_le1
      hK β aSeq s₁ hann hmid hcoarse
  refine ⟨_, T₀, δ4, hC, hδ4, fun k {δ} hδ ↦ ?_, hrot, hlat, hU⟩
  filter_upwards [hoffB k hδ] with m hm y hy hyb
  exact le_factorial_sq (zero_le_one.trans hC) (add_nonneg zero_le_one (zpow_nonneg hδ.le _))
    (hm y hy hyb)

end Premise

/-! ## 4. One torus sequence -/

section OneTorusSequence

open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

/-- **ONE TORUS SEQUENCE, WITH THE SECOND PREMISE IN THE FORM IT READS.** The theorem
    `complete_on_one_torus_sequence_of_annulus_orders` of the library with its Layer-2A premise
    replaced by `CoverLimitsLayer2AHyp`. -/
theorem complete_on_one_torus_sequence_of_limits
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ}
    (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ_G : ℕ → ℝ} (hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
    (hδG_zero : Tendsto δβ_G atTop (𝓝 0))
    {Δβ_1loop : ℝ}
    (hβ_match : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
    (K : ℕ → ℕ) (hK_level : ∀ m : ℕ, m ≤ K m)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hlayer2A_at :
      CoverLimitsLayer2AHyp L_sc F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3A_at :
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_at :
      MixedBoundsForCarrier (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
        Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K
        F_faith) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono hK_level tendsto_id
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) :=
    diagonal_decay L_sc hℓ F_sc.hc_R_pos K hK_level
  obtain ⟨C_lin, T₀, δ4, hClin_ge1, hδ4, hoffB_F, hrot_F, hLat_af_F, hUrs_F⟩ := hlayer2A_at
  have hcAF_sc_pos : 0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) := cAFCube_simple_pos L_sc F_sc
  obtain ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, _huv_prop, hv_floor_F⟩ :=
    faithful_hv_floor_of_offDiag_hLat_af F_sc hℓ hcAF_sc_pos K β_sc hLat_af_F
  have hNg_pos : 0 < simpleLieDim L_sc := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ := hlayer3A_at
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    set δ_eff : ℝ := min δ r_UV_3A
    have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv_3A
    have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV_3A
    have hδ_eff_le_uv : δ_eff ≤ r_UV_3A := min_le_right δ r_UV_3A
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk hδ_eff_pos hδ_eff_le_uv
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k δ_eff := fun i j hij ↦
      le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'
    rw [hβ_match m] at hm'
    exact hm'
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦
    faithfulTwoLoopBetaSchedule_pos_of_floor F_sc hβ_sc₁ hδ_sc₁_lo m
  obtain ⟨_hΛ_pos, ν₀, hν₀, _hN'_pos, _ha'_pos, _ha'_0, _hIR', _hβ'_pos, _hβ'_top,
    _hgi, _hsh, _hr0, _hloc, _hcont, _h2l, _h1l,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hβ_sc_pos Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]
      unfold twoPointRadialAF
      ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul :
        ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ :=
    hlayer3B_at hC₀_ge1 S hlaws ho4 hreal ν₀
      hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
      hSchw1_zero hUrs
      hLat_af_ν₀
  obtain ⟨hcc, hccf⟩ :=
    layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope (iFinKerG := hπG_ker_fin.fintype)
      F_sc π_G L F_faith hℓ hβc hδG_lo
      hδG_zero K hK_top hν₀ hC₀_ge1 S hlaws hconv_G ho4 hEuclid hgap hUrs
      hcAF_G_pos hLat_af_ν₀ base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm β_sc r_max_sc
      hr_sc_zero
      hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
      hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed
      hbridge1_loc hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hΔ_full_le hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
      SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar
      secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress
      secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_lat_eq
      D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
      M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
      hrot_sc_mc hward_G hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp
      hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos hrefl_st q_norm hSpec_witnesses
      r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound C_ope hsite_ope_sc
  exact ⟨hgrounded, hcc, hccf⟩

end OneTorusSequence

/-! ## 5. The end theorems -/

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

/-- **THE END THEOREM WITH THE SECOND PREMISE IN THE FORM IT READS**: the three structures from one
    cold schedule, `CoverLimitsLayer2AHyp` and the tower statement with growing curvature
    multipliers at a base exponent, on the tori of any `K` with `m ≤ K m`. -/
theorem complete_of_cold_schedule_and_limits_base
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverLimitsLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨hb, hlo, h0, hcold⟩ := hcs
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith b e
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ b := by
    rw [← hslope]
    exact hb
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ e m := fun m ↦ by
    rw [← hslope]
    exact hlo m
  exact complete_on_one_torus_sequence_of_limits L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hb hlo hcold hβc hδG h0
    (fun m ↦ (hid m).1) K hK
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
    h2A
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG h0
      K (tendsto_atTop_mono hK tendsto_id) fun m ↦ by
        rw [(hid m).1]
        exact hcold m)
    (mixed_of_one_free_tower_with_growth_at_base L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ b e _ K
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hfb)

/-- **THE END THEOREM WITH THE SECOND PREMISE ON THE CORRELATORS ALONE.** For a simply connected
    compact simple group with a faithful carrier: from one cold schedule; the product bound of the
    correlators of the rescaled cube field at every number of points, the law of their two-point
    functions near the axis of the time and one four-point cumulant that stays away from zero; and
    the tower statement with growing curvature multipliers at a base exponent: the three structures
    exist. No moment of a conditional mean, no kernel at the midpoints of the cells and no modulus
    is among the hypotheses. -/
theorem complete_of_cold_schedule_and_correlators_base
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverCorrelatorsLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_and_limits_base L hfaith hℓ hcs K hK
    (coverLimits_of_correlators L _ hℓ hcs hK h2A) hfb

end EndTheorem

end

end Aperanton.ThreeStatementsOnTheCorrelators4D
