/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedWilsonTowerAtEveryExterior4D

/-!
# Centred Wilson insertions under changes of radius

The duality formula projects the marked test as a whole. Its support
need not remain inside the marking event. Scaling the projection by
the fourth power of the radius exposes the exact factor of sixteen
at a doubling.
-/
namespace Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D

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
open Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

omit [T2Space G] [SecondCountableTopology G] in
theorem projection_pull (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (g f : Ω → ℝ)
    (he : ∀ U u, f (patchBallLinks M r 0 u U) = f U) (U : Ω) :
    restrictedProjection s β r S (fun V ↦ g V * f V) U =
      restrictedProjection s β r S g U * f U := by
  have h : S.indicator (fun V ↦ g V * f V) = fun V ↦ S.indicator g V * f V := by
    funext V
    by_cases h : V ∈ S <;> simp [h]
  simp only [restrictedProjection, restrictMean]
  rw [h, ball_pull _ _ _ _ _ he, div_mul_eq_mul_div]

omit [T2Space G] [SecondCountableTopology G] in
theorem projection_scale (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (g : Ω → ℝ)
    (c : ℝ) (U : Ω) :
    restrictedProjection s β r S (fun V ↦ c * g V) U =
      c * restrictedProjection s β r S g U := by
  simpa only [mul_comm _ c] using projection_pull s β r S g (fun _ ↦ c) (fun _ _ ↦ rfl) U

theorem restricted_pairing (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (hb : ∀ U, |f U| ≤ B) (hc : ∀ U, |g U| ≤ C) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ g U * restrictedProjection s β r S f U) =
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ f U * restrictedProjection s β r S g U) := by
  have he {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) {a b : ℝ}
      (ha : ∀ U, |u U| ≤ a) (hb' : ∀ U, |v U| ≤ b) :
      restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ u U * restrictedProjection s β r S v U) =
      restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ restrictedProjection s β r S u U * restrictedProjection s β r S v U) := by
    have h' : ∀ U, |u U * restrictedProjection s β r S v U| ≤ a * b := by
      intro U
      rw [abs_mul]
      exact mul_le_mul (ha U) (projection_mass hs β r hS hb' U).1 (abs_nonneg _)
        ((abs_nonneg _).trans (ha U))
    refine (restricted_full_tower hs β r hS
      (hu.mul (measurable_projection hs β r hS hv)) h').symm.trans ?_
    exact congrArg (restrictMean _ S)
      (funext (projection_pull s β r S u _ (projection_patch s β r S v)))
  rw [he hg hf hc hb, he hf hg hb hc]
  exact congrArg (restrictMean _ S) (funext fun _ ↦ mul_comm _ _)

def centredSource (s : G → ℝ) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) (U : Ω) :=
  f U - restrictMean (ymExpect4D G s β (cube4 M)) S f

omit [T2Space G] [SecondCountableTopology G] in
theorem centred_measurable (s : G → ℝ) (β : ℝ) (S : Set Ω) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (centredSource s β S f) :=
  hf.sub measurable_const

theorem centred_bound (hs : Continuous s) (β : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    |centredSource s β S f U| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hb U)
    (restricted_mean_estimate hs β hS hf hb).1).trans_eq (by norm_num))

def shellSignal (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (U : Ω) :=
  (r : ℝ) ^ 4 * restrictedProjection s β r S (centredSource s β S f) U

theorem nested_signal (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    (r : ℝ)^4 * shellSignal s β R S f U =
      (R : ℝ)^4 * restrictedProjection s β R S (shellSignal s β r S f) U := by
  unfold shellSignal
  rw [projection_scale, restricted_tower hs β hr hS (centred_measurable s β S hf)
    (centred_bound hs β hS hf hb)]
  ring

theorem dyadic_signal (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    shellSignal s β (2 * r) S f U =
      16 * restrictedProjection s β (2 * r) S (shellSignal s β r S f) U := by
  unfold shellSignal
  rw [projection_scale, restricted_tower hs β (show r ≤ 2 * r by omega) hS
    (centred_measurable s β S hf) (centred_bound hs β hS hf hb)]
  push_cast
  ring

theorem marked_pairing (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H)
    (hb : ∀ U, |f U| ≤ 1) {C : ℝ} (hc : ∀ U, |H U| ≤ C) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ D.indicator H U * restrictedProjection s β r S (centredSource s β S f) U) =
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ centredSource s β S f U * restrictedProjection s β r S (D.indicator H) U) := by
  refine restricted_pairing hs β r hS (centred_measurable s β S hf) (hH.indicator hD)
    (centred_bound hs β hS hf hb) (C := C) ?_
  intro U
  by_cases h : U ∈ D
  · simpa [h] using hc U
  · simpa [h] using (abs_nonneg _).trans (hc U)

end
end Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
