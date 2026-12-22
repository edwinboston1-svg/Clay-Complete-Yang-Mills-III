/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D

/-!
# Dyadic inner radii suffice for the large-radius Wilson moments

Choose the inner radius once per annulus. The sparse law and the
marks still refer to the original annulus. The powers above the
fourth power of the inner radius follow directly from the amplitude
bound.
-/
namespace Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D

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
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

theorem inner_radius {R : ℕ} (hR : 1 ≤ R) :
    ∃ r : ℕ, (∃ k : ℕ, r = 2 ^ k) ∧ 1 ≤ r ∧ r ≤ R ∧ R < 2 * r := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ R by exact_mod_cast hR) (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ', mul_comm] at hk'
  refine ⟨2^k, ⟨k,rfl⟩, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_⟩
  · exact_mod_cast hk
  · rw [mul_comm]
    exact_mod_cast hk'

def innerOrders (s : G → ℝ) (β : ℝ) (r R : ℕ) (S D : Set Ω) (f : Ω → ℝ) (B : ℝ) : Prop :=
  ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) → p ≤ r ^ 4 →
    ((r : ℝ) ^ 4) ^ p * innerMoment s β r R S D f p ≤ (B * p) ^ p

theorem marked_power_scale (hs : Continuous s) (β : ℝ) (S D : Set Ω)
    (f : Ω → ℝ) (a : ℝ) (p : ℕ) :
    let E := restrictMean (ymExpect4D G s β (cube4 M)) S
    E (D.indicator fun U ↦ (a * |f U|) ^ p) =
      a ^ p * E (D.indicator fun U ↦ |f U| ^ p) := by
  intro E
  unfold E
  rw [← marked_integral hs, ← marked_integral hs, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [mul_pow]; ring)

theorem marked_power_ceiling (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator fun U ↦ ((R : ℝ) ^ 4 *
        |NormalizedSparseWilsonAnnulus4D.retained s β R S f U|) ^ p) ≤
      ((R : ℝ) ^ 4 * 2) ^ p := by
  let g := fun U ↦ ((R : ℝ) ^ 4 *
    |NormalizedSparseWilsonAnnulus4D.retained s β R S f U|) ^ p
  let A := ((R : ℝ) ^ 4 * 2) ^ p
  have h (U : Ω) : g U ≤ A := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (retained_bound hs β hR hS hf hb U) (by positivity)) _
  have hg : Measurable g :=
    (measurable_const.mul (measurable_retained hs β R hS hf).abs).pow_const _
  have ha : 0 ≤ A := by unfold A; positivity
  have hi := marked_mono hs β hS hD hg (g := fun _ ↦ A) measurable_const
    (B := A) (C := A) (fun U ↦ by rw [abs_of_nonneg (by unfold g; positivity)]; exact h U)
    (fun _ ↦ (abs_of_nonneg ha).le) (fun U _ _ ↦ h U)
  refine hi.trans ?_
  rw [← marked_integral hs, integral_mul_const]
  exact mul_le_of_le_one_left ha (marked_integrable hs β hS hD).2.2

theorem all_orders_of_inner (hs : Continuous s) (β : ℝ) {r R : ℕ}
    (hr : 1 ≤ r) (hrR : r ≤ R) (hR : R < 2 * r)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) (ho : innerOrders s β r R S D f B) :
    dyadicBound s β R S D f (16 * max 2 B) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd : (R : ℝ)^4 ≤ 16 * (r : ℝ)^4 := by
    have h' : (R : ℝ) ≤ 2 * r := by exact_mod_cast hR.le
    exact (pow_le_pow_left₀ (by positivity) h' 4).trans_eq (by ring)
  intro p hdy _
  have hp : 0 < p := by obtain ⟨k, rfl⟩ := hdy; positivity
  rcases le_or_gt p (r ^ 4) with h|h
  · rw [marked_power_scale hs]
    have hi := mul_le_mul_of_nonneg_left
      (annulus_inner_moment hs β hrR (hr.trans hrR) hS hD hf hb hp)
      (show 0 ≤ ((r : ℝ)^4)^p by positivity)
    have hm := hi.trans (ho p hdy h)
    let Y := NormalizedSparseWilsonAnnulus4D.retained s β R S f
    let A := restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator fun U ↦ |Y U| ^ p)
    have hn : 0 ≤ A := by
      unfold A
      rw [← marked_integral hs]
      exact integral_nonneg fun U ↦ mul_nonneg
        ((marked_integrable hs β hS.measurableSet hD).2.1 U) (pow_nonneg (abs_nonneg _) _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd p) hn).trans ?_
    rw [mul_pow, mul_assoc (16 ^ p)]
    refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 16 ^ p)).trans ?_
    rw [← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)) _
  · refine (marked_power_ceiling hs β (hr.trans hrR) hS.measurableSet hD
       hf.measurable hb p).trans ?_
    have h' : (r : ℝ) ^ 4 ≤ p := by exact_mod_cast h.le
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc
      _ ≤ 16 * (r : ℝ) ^ 4 * 2 := mul_le_mul_of_nonneg_right hd (by norm_num)
      _ = 16 * 2 * (r : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        h' (by positivity) (by positivity)

theorem dyadic_radii_suffice (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (ho : ∀ r : ℕ, (∃ k : ℕ, r = 2 ^ k) → r ≤ R → R < 2 * r →
      innerOrders s β r R S D f B) :
    dyadicBound s β R S D f (16 * max 2 B) := by
  obtain ⟨r, hd, hr, h, h'⟩ := inner_radius hR
  exact all_orders_of_inner hs β hr h h' hS hD hf hb hB (ho r hd h h')

end
end Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
