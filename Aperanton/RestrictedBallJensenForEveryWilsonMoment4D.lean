/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedWilsonTowerAtEveryExterior4D
import Aperanton.SingleShellGoodEventSubGammaRiccati4D

/-!
# Conditional Jensen inequalities on the hard restricted Wilson law

Use the Gibbs measure on interior links. Restrict it to patches in
the chosen set before taking the average. All positive orders allow
the zero convention on an empty fibre.
-/
namespace Aperanton.RestrictedBallJensenForEveryWilsonMoment4D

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
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

theorem projected_average (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) (f : Ω → ℝ) (W : Ω) :
    let P := fun u ↦ patchBallLinks M r 0 u W
    restrictedProjection s β r S f W =
      ⨍ u in P ⁻¹' S, f (P u) ∂ballCondGibbsMeasure G s β M r 0 W := by
  intro P
  let ν := ballCondGibbsMeasure G s β M r 0 W
  have hP : Measurable P := (patch_continuous r W).measurable
  have he (g : Ω → ℝ) :
      ballCondExpect G s β M r 0 (S.indicator g) W = ∫ u in P ⁻¹' S, g (P u) ∂ν := by
    rw [← integral_ballCondGibbsMeasure_eq_ballCondExpect G hs,
      ← integral_indicator (hS.preimage hP)]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      change S.indicator g (P u) = (P ⁻¹' S).indicator (fun v ↦ g (P v)) u
      by_cases h : P u ∈ S <;> simp [Set.indicator, h])
  simp only [restrictedProjection, restrictMean, he]
  rw [setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, div_eq_inv_mul]

theorem average_abs_pow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) {p : ℕ} (hp : 0 < p) :
    |⨍ x, f x ∂μ| ^ p ≤ ⨍ x, |f x| ^ p ∂μ := by
  by_cases hμ : μ = 0
  · subst μ
    simp [average_eq, zero_pow hp.ne']
  have : NeZero μ := ⟨hμ⟩
  have hi : Integrable f μ := (integrable_const B).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).le.trans (hb x))
  have hpi : Integrable (fun x ↦ |f x| ^ p) μ := by
    refine (integrable_const (B ^ p)).mono' (hf.abs.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  have h1 : |⨍ x, f x ∂μ| ≤ ⨍ x, |f x| ∂μ := by
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans ?_
  have hpw : ConvexOn ℝ (Set.Ici 0) (fun a : ℝ ↦ a ^ p) := convexOn_pow p
  exact hpw.map_average_le (continuous_id.pow p).continuousOn isClosed_Ici
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hi.abs hpi

theorem restricted_jensen (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ U, |f U| ≤ B) {p : ℕ} (hp : 0 < p) (W : Ω) :
    |restrictedProjection s β r S f W| ^ p ≤
      restrictedProjection s β r S (fun U ↦ |f U| ^ p) W := by
  have := isProbabilityMeasure_ballCondGibbsMeasure G hs β M r 0 W
  rw [projected_average hs β r hS, projected_average hs β r hS]
  exact average_abs_pow _ (hf.comp (patch_continuous r W).measurable)
    (fun u ↦ hb (patchBallLinks M r 0 u W)) hp

theorem nested_power (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ U, |f U| ≤ B) {p : ℕ} (hp : 0 < p) (W : Ω) :
    |restrictedProjection s β R S f W| ^ p ≤
      restrictedProjection s β R S (fun U ↦ |restrictedProjection s β r S f U| ^ p) W := by
  have h := restricted_jensen hs β R hS (measurable_projection hs β r hS hf)
    (fun U ↦ (projection_mass hs β r hS hb U).1) hp W
  rw [restricted_tower hs β hr hS hf hb] at h
  exact h

end
end Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
