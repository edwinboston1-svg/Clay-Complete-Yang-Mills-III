/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# Forged Control 1 for `Aperanton.CurvedSchurSaddlePushforward4D`

Bends the `linkHaar4D` large-field integral hypothesis `hElf_h_bad` in
`schurDressedTube_oneStep_of_curved_decomp` from `(1 / 5120 : ℝ)` to `(1 / 1280 : ℝ)`. Must fail
with `LEAN_RC=1` and a single `Application type mismatch` error.
-/

set_option autoImplicit false

namespace Aperanton.Probes.CurvedSchurSaddlePushforward4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CurvedSchurSaddlePushforward4D

theorem forged1_weakened_linkHaar4D_lf_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] [NeZero (2 * M₀)] (hM₀ : 7 ≤ M₀)
    {β_bare a₀ β_orth β_target c_rect δ₀ : ℝ}
    (hβ_bare : 0 < β_bare) (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 8)
    (hβ_lo : betaUVFloor G L ≤ β_orth) (hβ_hi : β_orth ≤ β_target)
    (hcrect : |c_rect| ≤ 4 * cRectGenUV G L / β_orth)
    (hδ₀ : 0 < δ₀)
    (hΦ_bd : ∀ p : PatchLinkIdx 2 → G,
      |extractedPatchPotential
          (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
            L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect) p| ≤
        4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))
    (hΦ_osc : Aperanton.Measure.OscBound
      (extractedPatchPotential
        (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect))
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))))
    (hpoly_f : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀))
      (fun γ ↦ supAbsOnLinks (pinnedMobiusActivity
        (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect) M₀ γ)) ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)))
    (hpoly_h : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀))
      (fun γ ↦ supAbsOnLinks (pinnedMobiusActivity
        (oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect) M₀ γ)) ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)))
    (hRh_sm : ∀ U : Link4D (boxHalf4D M₀) → G,
      (∀ p : Plaquette4D (boxHalf4D M₀),
        L.carrier.wilsonPlaq 1 - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < 2 * δ₀) →
      |(localPatchAction4D
          (extractedPatchPotential
            (oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
              L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect)) U -
        localPatchAction4D
          (extractedPatchPotential
            (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
              L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect)) U) +
        extractedWrapRemainder
          (oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
            L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect) M₀ U| ≤ 1 / 2560)
    (hRf_sm : ∀ V : Link4D (boxFull4D M₀) → G,
      (∀ p : Plaquette4D (boxFull4D M₀),
        L.carrier.wilsonPlaq 1 - L.carrier.wilsonPlaq (plaquetteHolonomy4D V p) < 2 * δ₀) →
      |Real.log
          (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
              L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect (fun _ ↦ 1) /
            (oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
              L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect (fun _ ↦ 1)) ^ 2) +
        extractedWrapRemainder
          (oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
            L.carrier.wilsonPlaq β_bare a₀ β_orth c_rect) M₀ V| ≤ 1 / 1280)
    (hElf_h_bad :
      let s := L.carrier.wilsonPlaq
      let W_fluct_h := oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
        s β_bare a₀ β_orth c_rect
      let W_fluct_f := oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
        s β_bare a₀ β_orth c_rect
      let Φ_loc := extractedPatchPotential W_fluct_f
      let W_pin_h := pinnedMobiusActivity W_fluct_h M₀
      let R_raw_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
        (localPatchAction4D (extractedPatchPotential W_fluct_h) U - localPatchAction4D Φ_loc U) +
          extractedWrapRemainder W_fluct_h M₀ U
      let R_cut_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
        fun U ↦ coarseSmallFieldCutoff s δ₀ U * R_raw_h U
      let S_cl_h := S_cl_step (Nc := boxHalf4D M₀) s a₀ (S_cl_zero (N := boxHalf4D (2 * M₀)) s)
      let base_h := dressedBoltzmann4D s 0 c_rect
        (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
          pinnedLongPolymerAction4D W_pin_h U')
      let z_half := W_fluct_h (fun _ ↦ 1)
      let E_lf_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
        (stepSmallFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
            s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U -
          z_half * base_h U * Real.exp (R_cut_h U)) +
        stepLargeFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U
      (∫ U, |E_lf_tot_h U| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
        (1 / 1280 : ℝ) * (z_half * dressedPartition4D G s 0 c_rect (boxHalf4D M₀)
          (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
            pinnedLongPolymerAction4D W_pin_h U' + R_cut_h U')))
    (hElf_f_ok :
      let s := L.carrier.wilsonPlaq
      let W_fluct_h := oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
        s β_bare a₀ β_orth c_rect
      let W_fluct_f := oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
        s β_bare a₀ β_orth c_rect
      let Φ_loc := extractedPatchPotential W_fluct_f
      let W_pin_f := pinnedMobiusActivity W_fluct_f M₀
      let R_raw_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
        Real.log (W_fluct_f (fun _ ↦ 1) / (W_fluct_h (fun _ ↦ 1)) ^ 2) +
          extractedWrapRemainder W_fluct_f M₀ V
      let R_cut_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
        fun V ↦ coarseSmallFieldCutoff s δ₀ V * R_raw_f V
      let S_cl_f := S_cl_step (Nc := boxFull4D M₀) s a₀ (S_cl_zero (N := boxFull4D (2 * M₀)) s)
      let base_f := dressedBoltzmann4D s 0 c_rect
        (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
          pinnedLongPolymerAction4D W_pin_f V')
      let z_half := W_fluct_h (fun _ ↦ 1)
      let E_lf_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
        (stepSmallFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
            s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V -
          z_half ^ 2 * base_f V * Real.exp (R_cut_f V)) +
        stepLargeFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V
      (∫ V, |E_lf_tot_f V| ∂(linkHaar4D G (boxFull4D M₀))) ≤
        (1 / 2560 : ℝ) * (z_half ^ 2 * dressedPartition4D G s 0 c_rect (boxFull4D M₀)
          (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
            pinnedLongPolymerAction4D W_pin_f V' + R_cut_f V'))) :
    GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_bare) ∈
      SchurUVTargetBall G L β_target M₀ :=
  schurDressedTube_oneStep_of_curved_decomp G L (M₀ := M₀) hM₀ hβ_bare ha₀_pos ha₀_le
    hβ_lo hβ_hi hcrect hδ₀ hΦ_bd hΦ_osc hpoly_f hpoly_h hRh_sm hRf_sm
    hElf_h_bad hElf_f_ok

end Aperanton.Probes.CurvedSchurSaddlePushforward4D
