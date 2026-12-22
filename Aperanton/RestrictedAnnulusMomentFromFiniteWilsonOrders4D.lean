/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D

/-!
# The marked exponential under the normalized restricted Wilson law

Only dyadic powers through R⁴ are required. Both the local conditional
means and their center use the same restricted law. The marked set D
remains inside the average and never enters the normalization.
-/
namespace Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D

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
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

def markedDensity (s : G → ℝ) (β : ℝ) (S D : Set Ω) (U : Ω) :=
  (S ∩ D).indicator (wilsonBoltzmann4D s β) U /
    ∫ V, S.indicator (wilsonBoltzmann4D s β) V ∂linkHaar4D G (cube4 M)

theorem marked_integral (hs : Continuous s) (β : ℝ) (S D : Set Ω) (g : Ω → ℝ) :
    (∫ U, markedDensity s β S D U * g U ∂linkHaar4D G (cube4 M)) =
      restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator g) := by
  unfold restrictMean ymExpect4D
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  have hf : (fun U ↦ w U * S.indicator (D.indicator g) U) =
      fun U ↦ (S ∩ D).indicator w U * g U := by
    funext U
    by_cases h : U ∈ S <;> by_cases k : U ∈ D <;> simp [h, k]
  have ho : (fun U ↦ w U * S.indicator (fun _ ↦ (1 : ℝ)) U) = S.indicator w := by
    funext U
    by_cases h : U ∈ S <;> simp [h]
  unfold w at hf ho
  rw [hf, ho, div_div_div_cancel_right₀ (wilsonPartition4D_pos G hs β (cube4 M)).ne']
  unfold markedDensity
  simp_rw [div_mul_eq_mul_div, integral_div]

theorem marked_integrable (hs : Continuous s) (β : ℝ) {S D : Set Ω}
    (hS : MeasurableSet S) (hD : MeasurableSet D) :
    Integrable (markedDensity s β S D) (linkHaar4D G (cube4 M)) ∧
    (∀ U, 0 ≤ markedDensity s β S D U) ∧
    (∫ U, markedDensity s β S D U ∂linkHaar4D G (cube4 M)) ≤ 1 := by
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  have hw : Integrable w (linkHaar4D G (cube4 M)) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)
  have h0 (A : Set Ω) (U : Ω) : 0 ≤ A.indicator w U :=
    Set.indicator_nonneg (fun V _ ↦ (wilsonBoltzmann4D_pos _ _ V).le) _
  have hp : 0 ≤ ∫ U, S.indicator w U ∂linkHaar4D G (cube4 M) :=
    integral_nonneg (fun U ↦ h0 S U)
  refine ⟨(hw.indicator (hS.inter hD)).div_const _, fun U ↦ div_nonneg (h0 _ U) hp, ?_⟩
  unfold markedDensity
  rw [integral_div]
  rcases hp.eq_or_lt with hz | hz
  · unfold w at hz
    rw [← hz, div_zero]
    exact zero_le_one
  rw [div_le_iff₀ hz, one_mul]
  exact integral_mono (hw.indicator (hS.inter hD)) (hw.indicator hS) fun U ↦ by
    by_cases h : U ∈ S ∩ D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
    · rw [Set.indicator_of_notMem h]
      exact h0 _ _

def dyadicBound (s : G → ℝ) (β : ℝ) (R : ℕ) (S D : Set Ω) (f : Ω → ℝ) (B : ℝ) : Prop :=
  ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) → p ≤ R ^ 4 →
    restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator
      fun U ↦ ((R : ℝ) ^ 4 * |retained s β R S f U|) ^ p) ≤ (B * p) ^ p

theorem restricted_mgf_of_dyadic (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) (ho : dyadicBound s β R S D f B)
    {c : ℝ} (hc : 0 < c) (hl : c ≤ DyadicMomentsToExponentialTailsAndIntegrals4D.rate B / 2) :
    restrictedMoment s β (c * (R : ℝ)^4) R S D f ≤ 1 + Real.sqrt 2 := by
  let X := fun U ↦ (R : ℝ) ^ 4 * |retained s β R S f U|
  obtain ⟨hw, hp, hm⟩ := marked_integrable hs β hS hD
  have hX : Measurable X := measurable_const.mul (measurable_retained hs β R hS hf).abs
  have h0 (U) : 0 ≤ X U := by unfold X; positivity
  have hmax (U) : X U ≤ 2 * ((R ^ 4 : ℕ) : ℝ) := by
    push_cast
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (retained_bound hs β hR hS hf hb U) (by positivity)
  have horders : Orders (linkHaar4D G (cube4 M)) (markedDensity s β S D) X (R ^ 4) B := by
    intro p hdy hn
    rw [marked_integral hs β S D (fun U ↦ X U ^ p)]
    exact ho p hdy hn
  have h := dyadic_exponential_half hw hp hm hX h0 hmax hB horders hc hl
  rw [marked_integral hs β S D (fun U ↦ Real.exp (c * X U))] at h
  simpa only [restrictedMoment, X, mul_assoc] using h

end
end Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
