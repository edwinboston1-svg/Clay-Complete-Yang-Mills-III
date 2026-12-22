/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D

/-!
# An exact microscopic pairing for the whole marked annulus

Keep the sign through the average in the radius. Place the event
inside every projected test. At moment p+1 the test is the p-th
power of the same annulus on the very same restricted law.
-/
namespace Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

def projectedTest (s : G → ℝ) (β : ℝ) (R : ℕ) (S D : Set Ω) (H : Ω → ℝ) (U : Ω) :=
  1 / (R : ℝ) * ∑ j : Fin R, restrictedProjection s β (R + j.val) S (D.indicator H) U

theorem projected_test_bounds (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {H : Ω → ℝ} (hH : Measurable H) {C : ℝ} (hc : ∀ U, |H U| ≤ C) :
    Measurable (projectedTest s β R S D H) ∧ ∀ U, |projectedTest s β R S D H U| ≤ C := by
  have hb (U) : |D.indicator H U| ≤ C := by
    by_cases h : U ∈ D
    · simpa [h] using hc U
    · simpa [h] using (abs_nonneg (H U)).trans (hc U)
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  refine ⟨measurable_const.mul (Finset.measurable_sum _ fun (j : Fin R) _ ↦
    measurable_projection hs β (R + j.val) hS (hH.indicator hD)), fun U ↦ ?_⟩
  unfold projectedTest
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (R : ℝ))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun (j : Fin R) _ ↦ (projection_mass hs β (R + j.val) hS hb U).1))
    (by positivity : 0 ≤ 1 / (R : ℝ))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem annulus_pairing (hs : Continuous s) (β : ℝ) (R : ℕ)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f H : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    (hH : Measurable H) {C : ℝ} (hc : ∀ U, |H U| ≤ C) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator fun U ↦ H U * NormalizedSparseWilsonAnnulus4D.retained s β R S f U) =
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ centredSource s β S f U * projectedTest s β R S D H U) := by
  have hm := hS.measurableSet
  let g := centredSource s β S f
  have hg := centred_measurable s β S hf.measurable
  have hg' := centred_bound hs β hm hf.measurable hb
  have hD' (U) : |D.indicator H U| ≤ C := by
    by_cases h : U ∈ D
    · simpa [h] using hc U
    · simpa [h] using (abs_nonneg (H U)).trans (hc U)
  let F := fun (j : Fin R) (U : Ω) ↦ H U * restrictedProjection s β (R+j.val) S g U
  let W := fun (j : Fin R) (U : Ω) ↦ g U *
    restrictedProjection s β (R+j.val) S (D.indicator H) U
  have hF (j) : Measurable (F j) :=
    hH.mul (measurable_projection hs β _ hm hg)
  have hW (j) : Measurable (W j) :=
    hg.mul (measurable_projection hs β _ hm (hH.indicator hD))
  have hfb (j U) : |F j U| ≤ C * 2 := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hc U) (projection_mass hs β _ hm hg' U).1 (abs_nonneg _)
      ((abs_nonneg _).trans (hc U))
  have hwb (j U) : |W j U| ≤ 2 * C := by
    unfold W
    rw [abs_mul]
    exact mul_le_mul (hg' U) (projection_mass hs β _ hm hD' U).1 (abs_nonneg _) (by norm_num)
  let E := restrictMean (ymExpect4D G s β (cube4 M)) S
  have hl : E (D.indicator fun U ↦ H U * NormalizedSparseWilsonAnnulus4D.retained s β R S f U)
      = E (D.indicator fun U ↦ 1 / (R : ℝ) * ∑ j, F j U) := by
    unfold E restrictMean
    congr 2
    funext U
    by_cases hu : U ∈ S
    · by_cases hd : U ∈ D
      · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hd,
          retained_projections hs β R hS hu hf, F, g, ← Finset.mul_sum]
        ring
      · simp [hu, hd]
    · simp [hu]
  have hr := marked_annulus_average hs β hm MeasurableSet.univ W hW hwb
  simp only [Set.indicator_univ] at hr
  have hw (U) : centredSource s β S f U * projectedTest s β R S D H U =
      1 / (R : ℝ) * ∑ j, W j U := by
    simp only [W, g, projectedTest, ← Finset.mul_sum]
    ring
  unfold E at hl
  rw [hl, marked_annulus_average hs β hm hD F hF hfb, funext hw, hr]
  refine congrArg (fun x : ℝ ↦ 1 / (R : ℝ) * x) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have he : D.indicator (F j) = fun U ↦ D.indicator H U *
      restrictedProjection s β (R+j.val) S g U := by
    funext U
    by_cases h : U ∈ D <;> simp [F, h]
  rw [he]
  exact marked_pairing hs β (R+j.val) hm hD hf.measurable hH hb hc

def dualPower (s : G → ℝ) (β : ℝ) (R : ℕ) (S D : Set Ω) (f : Ω → ℝ) (p : ℕ) :=
  projectedTest s β R S D (fun U ↦ NormalizedSparseWilsonAnnulus4D.retained s β R S f U ^ p)

theorem dual_power_bounds (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    Measurable (dualPower s β R S D f p) ∧ ∀ U, |dualPower s β R S D f p U| ≤ 2 ^ p := by
  refine projected_test_bounds hs β hR hS hD
    ((measurable_retained hs β R hS hf).pow_const p) fun U ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (retained_bound hs β hR hS hf hb U) _

theorem annulus_moment_eq (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator fun U ↦ NormalizedSparseWilsonAnnulus4D.retained s β R S f U ^ (p+1)) =
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ centredSource s β S f U * dualPower s β R S D f p U) := by
  simp only [pow_succ]
  exact annulus_pairing hs β R hS hD hf hb
    ((measurable_retained hs β R hS.measurableSet hf.measurable).pow_const p)
    (C := 2 ^ p) fun U ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (retained_bound hs β hR hS.measurableSet hf.measurable hb U) _

end
end Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D
