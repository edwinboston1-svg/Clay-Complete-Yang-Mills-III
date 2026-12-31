/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D

/-!
# Consumer Probe and Axiom Audit (`su2_flat_in_softGoodExterior_prsbBottleneck_kat`)
-/

set_option autoImplicit false

namespace Aperanton.PuncturedRingChartEquipartitionProbe

open Filter Set Topology MeasureTheory Finset Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D

noncomputable def probeSU2Carrier : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- Concrete `SU(2)` KAT 1: flat configuration `U = 1` lies in the outer spanning-cut-set good event
    and therefore in `softGoodExteriorEvent` for `prsbBottleneckSpanBump4D` with `χ 1 = 1`. -/
theorem su2_flat_in_softGoodExterior_prsbBottleneck_kat :
    let F₂ := probeSU2Carrier
    prsbBottleneckSpanBump4D F₂ 1 20 2 (fun _ ↦ (1 : SU2Group)) = 1 ∧
    (fun _ : Link4D (cube4 20) ↦ (1 : SU2Group)) ∈
      softGoodExteriorEvent SU2Group F₂.wilsonPlaq 4 20 2 0
        (prsbBottleneckSpanBump4D F₂ 1 20 2) 0 := by
  intro F₂
  have hhalf : (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
  have h1_good : (fun _ : Link4D (cube4 20) ↦ (1 : SU2Group)) ∈
      spanningCutSetGoodEvent4D F₂ (1 / 2) 20 (2 * (2 + 1)) := by
    intro ⟨γ, hne, _, hnodes, _, _⟩
    have hrough := (hnodes (γ.head hne) (List.head_mem hne)).1
    obtain ⟨pl, hdef⟩ := hrough
    have hhol : plaquetteHolonomy4D (fun _ : Link4D (cube4 20) ↦ (1 : SU2Group))
        (γ.head hne, pl) = 1 := by
      simp [plaquetteHolonomy4D]
    have hw1 : F₂.wilsonPlaq 1 = 2 := by
      have h1 : charPlaq SU2Group F₂.rep 1 = 2 := by
        simpa using charPlaq_one_dim F₂.rep
      exact h1
    rw [hhol, hw1] at hdef
    norm_num at hdef
  have hone : prsbBottleneckSpanBump4D F₂ 1 20 2 (fun _ ↦ (1 : SU2Group)) = 1 := by
    have h1' : (fun _ : Link4D (cube4 20) ↦ (1 : SU2Group)) ∈
        spanningCutSetGoodEvent4D F₂ ((1 : ℝ) / 2) 20 (2 * (2 + 1)) := h1_good
    exact (prsbBottleneckSpanBump4D_laws_and_one_on_half F₂ zero_lt_one 20 2).2.2.2 _ h1'
  have hsub := spanningCutSet_outer_subset_softGoodExterior_prsbBottleneck F₂
    (by norm_num : (0 : ℝ) < 1 / 2) 4 (M' := 20) (R := 2) (le_refl (0 : ℝ)) h1_good
  rw [← hhalf] at hsub
  exact ⟨hone, hsub⟩

/-- Concrete KAT 2: UV-window pyramid height bound keeps a pyramid of coarse radius
    `R' = 4 ≥ M₁ = 4` at octave `m = 10` with margin `s_UV = 3` within height `7`. -/
theorem uvWindow_pyramid_height_kat {R r : ℕ}
    (hwin : (R : ℝ) * ((1 : ℝ) / ((4 : ℝ) * (2 : ℝ) ^ 10)) ≤ (1 : ℝ) / 16)
    (hρ : 2 ^ (r + 1) * (4 + 1) ≤ R + 1) :
    r + 1 ≤ 7 := by
  have h := uvWindow_pyramid_height_le_sub_octave (M₁ := 4) (s_UV := 3) (m := 10)
    (R' := 4) (R := R) (r := r) (ℓ_conf := 1) (δ_uv := 1)
    zero_lt_one (by decide) (le_refl 4) (by decide) (by norm_num) hwin hρ
  omega

/-- Concrete KAT 3: even quadratic potential `W(x) = (β / 2) * x₀^2` on `[-1, 1]^1` has vanishing
    first moment `|E_W[x₀]| = 0` (`ℓ_asym = 0`) and second moment `E_W[x₀^2] ≤ 1 / β`. -/
theorem even_chartBox_first_and_secondMoment_kat {β : ℝ} (hβ : 0 < β) :
    let W : (Fin 1 → ℝ) → ℝ := fun x ↦ (β / 2) * (x 0) ^ 2
    MidConvexOn 1 (-1) 1 W β →
    boxProbExpect 1 (-1) 1 W (fun x ↦ x 0) = 0 ∧
    boxProbExpect 1 (-1) 1 W (fun x ↦ (x 0) ^ 2) ≤ 1 / β := by
  intro W hsc
  have hW_c : Continuous W := continuous_const.mul ((continuous_apply 0).pow 2)
  have hasym : ∀ x y : Fin 1 → ℝ,
      (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * (0 : ℝ) * Real.sqrt (∑ j : Fin 1, (x j - y j) ^ 2) := by
    intro x y _ _
    have hx : W x - W (-x) = 0 := by dsimp only [W]; simp
    have hy : W y - W (-y) = 0 := by dsimp only [W]; simp
    rw [hx, hy, sub_self, abs_zero, two_mul, add_zero, zero_mul]
  have hsc1 : MidConvexOn 1 (-1) 1 W (1 * β) := by simpa only [one_mul] using hsc
  obtain ⟨h1, h2⟩ := chartBox_coord_mean_and_secondMoment_le_of_almostEven
    zero_lt_one zero_lt_one hβ (le_refl 0) hW_c hsc1 hasym 0
  rw [zero_div, abs_nonpos_iff] at h1
  have h2' : boxProbExpect 1 (-1) 1 W (fun x ↦ (x 0) ^ 2) ≤ 1 / β := by
    have hrw : 1 / (1 * β) + (0 / (1 * β)) ^ 2 = 1 / β := by ring
    rwa [hrw] at h2
  exact ⟨h1, h2'⟩

#print axioms su2_flat_in_softGoodExterior_prsbBottleneck_kat
#print axioms uvWindow_pyramid_height_kat
#print axioms even_chartBox_first_and_secondMoment_kat

end Aperanton.PuncturedRingChartEquipartitionProbe
