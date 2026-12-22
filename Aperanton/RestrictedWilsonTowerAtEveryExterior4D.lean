/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D

/-!
# Conditional projection for a hard Wilson restriction

The restricted ratio is defined even at a zero denominator. The
numerator bound proves that these fibres lose no mass when the
ratio is integrated back. No positivity of a restricted partition
function or continuity of the indicator is required.
-/
namespace Aperanton.RestrictedWilsonTowerAtEveryExterior4D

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

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

def restrictedProjection (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (U : Ω) :=
  restrictMean (fun g ↦ ballCondExpect G s β M r 0 g U) S f

theorem measurable_projection (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (restrictedProjection s β r S f) :=
  (measurable_ball hs β _ _ (hf.indicator hS)).div
    (measurable_ball hs β _ _ (measurable_const.indicator hS))

omit [T2Space G] [SecondCountableTopology G] in
theorem projection_patch (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (U : Ω)
    (u : Subtype (ballLinkPred M r 0) → G) :
    restrictedProjection s β r S f (patchBallLinks M r 0 u U) =
      restrictedProjection s β r S f U := by
  simp only [restrictedProjection, restrictMean]
  rw [ball_patch, ball_patch]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NeZero M] in
theorem patch_continuous (r : ℕ) (U : Ω) :
    Continuous (fun u ↦ patchBallLinks M r 0 u U) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : ballLinkPred M r 0 e
  · simp only [patchBallLinks, h, ↓reduceDIte]
    exact continuous_apply (⟨e, h⟩ : Subtype (ballLinkPred M r 0))
  · simp only [patchBallLinks, h, ↓reduceDIte]
    exact continuous_const

theorem ball_with_indicator (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} {B : ℝ} (hb : ∀ U, |f U| ≤ B)
    (U : Ω) :
    |ballCondExpect G s β M r 0 (S.indicator f) U| ≤
      ballCondExpect G s β M r 0 (S.indicator fun _ ↦ 1) U * B := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  let P := fun u ↦ patchBallLinks M r 0 u U
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  have hp : Continuous P := patch_continuous r U
  have hi : Integrable (fun u ↦ w (P u) * S.indicator (fun _ ↦ (1:ℝ)) (P u))
      (ballLinkHaar G M r 0) := by
    have hw := ((continuous_wilsonBoltzmann4D G hs β).comp hp).integrable_of_hasCompactSupport
      (μ := ballLinkHaar G M r 0) (HasCompactSupport.of_compactSpace _)
    convert hw.indicator (hS.preimage hp.measurable) using 1
    funext u
    by_cases h : P u ∈ S <;> simp [Set.indicator, h, w]
  have hz := ballCondPartition_pos G hs β M r 0 U
  unfold ballCondExpect
  rw [abs_div, abs_of_pos hz, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hz,
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const B) (Eventually.of_forall fun u ↦ ?_)
  change ‖w (P u) * S.indicator f (P u)‖ ≤ w (P u) * S.indicator (fun _ ↦ (1:ℝ)) (P u) * B
  by_cases h : P u ∈ S
  · have hw : 0 < w (P u) := wilsonBoltzmann4D_pos _ _ _
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Real.norm_eq_abs, abs_mul,
      abs_of_pos hw, mul_one]
    exact mul_le_mul_of_nonneg_left (hb _) hw.le
  · simp [h]

theorem projection_mass (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} {B : ℝ} (hb : ∀ U, |f U| ≤ B)
    (U : Ω) :
    |restrictedProjection s β r S f U| ≤ B ∧
    ballCondExpect G s β M r 0 (S.indicator fun _ ↦ 1) U * restrictedProjection s β r S f U =
      ballCondExpect G s β M r 0 (S.indicator f) U := by
  have h := ball_with_indicator hs β r hS hb U
  have hm := ball_with_indicator hs β r hS (f := fun _ ↦ 1) (B := 1)
    (fun _ ↦ (abs_one (α := ℝ)).le) U
  rw [mul_one] at hm
  simp only [restrictedProjection, restrictMean]
  rcases ((abs_nonneg _).trans hm).eq_or_lt with hz | hz
  · rw [← hz, zero_mul] at h
    rw [← hz, div_zero, abs_zero, zero_mul]
    exact ⟨(abs_nonneg _).trans (hb U), (abs_nonpos_iff.mp h).symm⟩
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm B]
  exact ⟨h, mul_div_cancel₀ _ hz.ne'⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem ball_pull (s : G → ℝ) (β : ℝ) (r : ℕ) (g f : Ω → ℝ)
    (he : ∀ U u, f (patchBallLinks M r 0 u U) = f U) (W : Ω) :
    ballCondExpect G s β M r 0 (fun U ↦ g U * f U) W =
      ballCondExpect G s β M r 0 g W * f W := by
  unfold ballCondExpect
  simp_rw [he W, ← mul_assoc]
  rw [integral_mul_const, div_mul_eq_mul_div]

theorem restrict_idempotent_numerator (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    ballCondExpect G s β M r 0 (S.indicator (restrictedProjection s β r S f)) =
      ballCondExpect G s β M r 0 (S.indicator f) := by
  funext U
  have he : S.indicator (restrictedProjection s β r S f) =
      fun V ↦ S.indicator (fun _ ↦ (1:ℝ)) V * restrictedProjection s β r S f V := by
    funext V
    by_cases h : V ∈ S <;> simp [h]
  rw [he, ball_pull s β r _ _ (projection_patch s β r S f)]
  exact (projection_mass hs β r hS hb U).2

private lemma indicator_bound {X : Type} {B : ℝ} (h0 : 0 ≤ B) {A : Set X} {f : X → ℝ}
    (hb : ∀ x ∈ A, |f x| ≤ B) (x : X) : |A.indicator f x| ≤ B := by
  by_cases h : x ∈ A
  · simpa [h] using hb x h
  · simpa [h] using h0

theorem restricted_tower (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    restrictedProjection s β R S (restrictedProjection s β r S f) =
      restrictedProjection s β R S f := by
  have h0 := (abs_nonneg _).trans (hb (fun _ ↦ 1))
  funext W
  have h := measurable_nested hs β hr ((measurable_projection hs β r hS hf).indicator hS)
    (B := B) (fun U ↦ indicator_bound h0 (fun x _ ↦
      (projection_mass hs β r hS hb x).1) U) W
  rw [restrict_idempotent_numerator hs β r hS hb,
    measurable_nested hs β hr (hf.indicator hS) (B := B)
      (fun U ↦ indicator_bound h0 (fun x _ ↦ hb x) U)] at h
  simp only [restrictedProjection, restrictMean]
  exact congrArg (· / _) h.symm

theorem restricted_full_tower (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (restrictedProjection s β r S f) =
      restrictMean (ymExpect4D G s β (cube4 M)) S f := by
  have h0 := (abs_nonneg _).trans (hb (fun _ ↦ 1))
  have h := measurable_ball_tower hs β r 0 ((measurable_projection hs β r hS hf).indicator hS)
    (B := B) (fun U ↦ indicator_bound h0 (fun x _ ↦
      (projection_mass hs β r hS hb x).1) U)
  rw [restrict_idempotent_numerator hs β r hS hb,
    measurable_ball_tower hs β r 0 (hf.indicator hS) (B := B)
      (fun U ↦ indicator_bound h0 (fun x _ ↦ hb x) U)] at h
  unfold restrictMean
  exact congrArg (· / _) h.symm

end
end Aperanton.RestrictedWilsonTowerAtEveryExterior4D
