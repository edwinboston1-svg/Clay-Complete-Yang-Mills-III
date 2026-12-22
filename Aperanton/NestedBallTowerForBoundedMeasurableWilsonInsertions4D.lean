/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
import Aperanton.NormalizedSparseWilsonAnnulus4D
import Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D

/-!
# Nested ball averaging for bounded measurable Wilson observables

An exterior held fixed may itself have zero measure. The proof runs
on the Haar coordinates inside that exterior, proving the equality
there for every boundary condition including for hard indicators.
-/
namespace Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D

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
open Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

omit [T2Space G] in
theorem freeze_integral_measurable (r : ℕ) (W : Ω) {f : Ω → ℝ}
    (hf : Measurable f) :
    (∫ U, f (freeze r W U) ∂linkHaar4D G (cube4 M)) =
      ∫ u, f (patchBallLinks M r 0 u W) ∂ballLinkHaar G M r 0 := by
  let p := ballLinkPred M r 0
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) p
  let ν : Measure ({e : Link4D (cube4 M) // ¬ p e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hm : MeasurePreserving me (linkHaar4D G (cube4 M)) ((ballLinkHaar G M r 0).prod ν) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ probHaar G) p
  have hp : MeasurePreserving (fun U : Ω ↦ fun e : Subtype p ↦ U e.val)
      (linkHaar4D G (cube4 M)) (ballLinkHaar G M r 0) :=
    measurePreserving_fst.comp hm
  have hc : Continuous (fun u : Subtype p → G ↦ patchBallLinks M r 0 u W) := by
    refine continuous_pi fun e ↦ ?_
    by_cases h : ballLinkPred M r 0 e
    · simp only [patchBallLinks, h, ↓reduceDIte]
      exact continuous_apply (⟨e, h⟩ : Subtype p)
    · simp only [patchBallLinks, h, ↓reduceDIte]
      exact continuous_const
  have hfc : Measurable (fun u : Subtype p → G ↦ f (patchBallLinks M r 0 u W)) :=
    hf.comp hc.measurable
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hfc.aestronglyMeasurable]
  rfl

def average (r : ℕ) (f : Ω → ℝ) (W : Ω) :=
  ∫ u, f (patchBallLinks M r 0 u W) ∂ballLinkHaar G M r 0

omit [T2Space G] [SecondCountableTopology G] in
theorem average_zero (r : ℕ) (f : Ω → ℝ) :
    average r f = ballCondExpect G (fun _ ↦ 0) 0 M r 0 f := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  funext W
  unfold average ballCondExpect ballCondPartition
  simp only [wilsonBoltzmann4D_beta_zero, one_mul, integral_const, probReal_univ, one_smul,
    div_one]

theorem average_measurable (r : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (average r f) := by
  rw [average_zero]
  exact measurable_ball continuous_const 0 r 0 hf

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NeZero M] in
theorem patch_inside_freeze {r R : ℕ} (hr : r ≤ R) (W U : Ω)
    (u : Subtype (ballLinkPred M r 0) → G) :
    freeze R W (patchBallLinks M r 0 u U) = patchBallLinks M r 0 u (freeze R W U) := by
  funext e
  by_cases h : ballLinkPred M r 0 e
  · simp [freeze, patchBallLinks, h, ballLinkPred_mono hr 0 h]
  · by_cases k : ballLinkPred M R 0 e <;> simp [freeze, patchBallLinks, h, k]

theorem average_tower {r R : ℕ} (hr : r ≤ R) {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) (W : Ω) :
    average R (average r f) W = average R f W := by
  have h := measurable_ball_tower (s := fun _ : G ↦ 0) continuous_const 0 r 0
    (f := fun U ↦ f (freeze R W U)) (hf.comp (freeze_cont R W).measurable)
    (fun U ↦ hb (freeze R W U))
  rw [← average_zero] at h
  have he (U : Ω) : average r (fun V ↦ f (freeze R W V)) U = average r f (freeze R W U) := by
    unfold average
    simp_rw [patch_inside_freeze hr]
  have hfun := funext he
  rw [hfun] at h
  simp only [ymExpect4D, wilsonBoltzmann4D_beta_zero, wilsonPartition4D_beta_zero,
    one_mul, div_one] at h
  rw [freeze_integral_measurable R W (average_measurable r hf),
    freeze_integral_measurable R W hf] at h
  exact h

omit [T2Space G] [SecondCountableTopology G] in
theorem average_pull (r : ℕ) (g f : Ω → ℝ)
    (he : ∀ U u, f (patchBallLinks M r 0 u U) = f U) (W : Ω) :
    average r (fun U ↦ g U * f U) W = average r g W * f W := by
  unfold average
  simp_rw [he W]
  exact integral_mul_const _ _

omit [T2Space G] [SecondCountableTopology G] in
theorem ball_patch (s : G → ℝ) (β : ℝ) (r : ℕ) (f : Ω → ℝ) (W : Ω)
    (u : Subtype (ballLinkPred M r 0) → G) :
    ballCondExpect G s β M r 0 f (patchBallLinks M r 0 u W) =
      ballCondExpect G s β M r 0 f W :=
  ballCondExpect_congr_exterior G s β 0 f (fun e he ↦ by simp [patchBallLinks, he])

theorem measurable_nested (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) (W : Ω) :
    ballCondExpect G s β M R 0 (ballCondExpect G s β M r 0 f) W =
      ballCondExpect G s β M R 0 f W := by
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  let Y := ballCondExpect G s β M r 0 f
  have hw : Continuous w := continuous_wilsonBoltzmann4D G hs β
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hmul {g : Ω → ℝ} (hg : Measurable g) (h : ∀ U, |g U| ≤ B) :
      average R (average r (fun U ↦ w U * g U)) W = average R (fun U ↦ w U * g U) W := by
    refine average_tower hr (hw.measurable.mul hg) (B := C * B) (fun U ↦ ?_) W
    change |w U * g U| ≤ C * B
    rw [abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hC U (Set.mem_univ U)) (h U)
      (abs_nonneg _) (le_trans (norm_nonneg _) (hC U (Set.mem_univ U)))
  have he : average r (fun U ↦ w U * Y U) = average r (fun U ↦ w U * f U) := by
    funext U
    rw [average_pull r w Y (ball_patch s β r f)]
    exact mul_div_cancel₀ _ (ballCondPartition_pos G hs β M r 0 U).ne'
  have hy : Measurable Y := measurable_ball hs β r 0 hf
  have hz := hmul hy (ball_bound hs β r 0 hb)
  rw [he, hmul hf hb] at hz
  exact congrArg (· / ballCondPartition G s β M R 0 W) hz.symm

end
end Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D
