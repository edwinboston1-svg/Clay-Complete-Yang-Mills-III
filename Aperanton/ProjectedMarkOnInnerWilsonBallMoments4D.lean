/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
import Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
import Aperanton.RestrictedBallJensenForEveryWilsonMoment4D

/-!
# Changing the radius of a marked conditional moment

The mark becomes its conditional probability. It stays between zero
and one and has the same mean. In particular there is no step replacing
the marked moment by an unmarked moment.
-/
namespace Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D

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
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

def projectedMark (s : G → ℝ) (β : ℝ) (r : ℕ) (S D : Set Ω) :=
  restrictedProjection s β r S (D.indicator fun _ ↦ 1)

theorem measurable_mark (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D) :
    Measurable (projectedMark s β r S D) :=
  measurable_projection hs β r hS (measurable_const.indicator hD)

theorem projected_mark_range (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) (D : Set Ω) (W : Ω) :
    projectedMark s β r S D W ∈ Set.Icc 0 1 := by
  have hb (U : Ω) : |D.indicator (fun _ ↦ (1:ℝ)) U| ≤ 1 := by
    by_cases h : U ∈ D <;> simp [h]
  refine ⟨?_, (le_abs_self _).trans (projection_mass hs β r hS hb W).1⟩
  unfold projectedMark
  rw [projected_average hs β r hS]
  exact integral_nonneg (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem projected_mark_mass (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (projectedMark s β r S D) =
      restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator fun _ ↦ 1) := by
  refine restricted_full_tower hs β r hS (measurable_const.indicator hD) (B := 1) ?_
  intro U
  by_cases h : U ∈ D <;> simp [h]

theorem marked_product_integrable (hs : Continuous s) (β : ℝ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    Integrable (fun U ↦ markedDensity s β S D U * f U) (linkHaar4D G (cube4 M)) := by
  have hw := (marked_integrable hs β hS hD).1
  refine (hw.norm.mul_const B).mono'
    (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun U ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (f U)]
  exact mul_le_mul_of_nonneg_left (hb U) (norm_nonneg _)

theorem marked_mono (hs : Continuous s) (β : ℝ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hb : ∀ U, |f U| ≤ B) (hc : ∀ U, |g U| ≤ C)
    (hle : ∀ U ∈ S, U ∈ D → f U ≤ g U) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator f) ≤
      restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator g) := by
  rw [← marked_integral hs, ← marked_integral hs]
  refine integral_mono (marked_product_integrable hs β hS hD hf hb)
    (marked_product_integrable hs β hS hD hg hc) fun U ↦ ?_
  by_cases h : U ∈ S ∩ D
  · exact mul_le_mul_of_nonneg_left (hle U h.1 h.2) ((marked_integrable hs β hS hD).2.1 U)
  · simp only [markedDensity, Set.indicator_of_notMem h, zero_div, zero_mul, le_refl]

theorem project_mark (hs : Continuous s) (β : ℝ) (R : ℕ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator (restrictedProjection s β R S f)) =
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ f U * projectedMark s β R S D U) := by
  have hm (U : Ω) : |D.indicator (fun _ ↦ (1:ℝ)) U| ≤ 1 := by
    by_cases h : U ∈ D <;> simp [h]
  have he : D.indicator (restrictedProjection s β R S f) = fun U ↦
      D.indicator (fun _ ↦ (1:ℝ)) U * restrictedProjection s β R S f U := by
    funext U
    by_cases h : U ∈ D <;> simp [h]
  rw [he]
  exact restricted_pairing hs β R hS hf (measurable_const.indicator hD) hb hm

theorem marked_power_inner (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B)
    {p : ℕ} (hp : 0 < p) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator fun U ↦ |restrictedProjection s β R S f U| ^ p) ≤
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S f U| ^ p * projectedMark s β R S D U) := by
  have hi (k : ℕ) : Measurable (fun U ↦ |restrictedProjection s β k S f U| ^ p) :=
    (measurable_projection hs β k hS hf).abs.pow_const p
  have h (k : ℕ) (U : Ω) : |(|restrictedProjection s β k S f U| ^ p)| ≤ B ^ p := by
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (projection_mass hs β k hS hb U).1 _
  rw [← project_mark hs β R hS hD (hi r) (h r)]
  exact marked_mono hs β hS hD (hi R) (measurable_projection hs β R hS (hi r))
    (h R) (fun U ↦ (projection_mass hs β R hS (h r) U).1)
    (fun U _ _ ↦ nested_power hs β hr hS hf hb hp U)

end
end Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
