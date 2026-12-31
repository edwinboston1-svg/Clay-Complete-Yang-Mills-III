/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Negative Control `Forged1` (Lattice-Measure `linkHaar4D` Control) for
`Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`

Bends the `linkHaar4D` half-box `L¹` remainder bound in `InGeneralRangeCoupledExitTube.mk` fed to
`generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap` from `(1 / 5120 : ℝ)` to
`(1 / 1280 : ℝ)`. Must fail with `LEAN_RC=1` (`errors=1`, `warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D

theorem forged1_weakened_linkHaar4D_l1_budget
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    (B_Φ β_lo β_hi C_rect γ : ℝ)
    (hBΦ_nn : 0 ≤ B_Φ)
    (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) r₀ B_Φ M₀)
    (hβ_lo : β_lo ≤ T.β_eff) (hβ_hi : T.β_eff ≤ β_hi)
    (hrect_bd : |T.c_rect| ≤ C_rect)
    (hΦ_bd : ∀ p : PatchLinkIdx r₀ → SUNGroup 3, |T.Φ_loc p| ≤ B_Φ)
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : ∫ U, |T.E_lf_h U| ∂(linkHaar4D (SUNGroup 3) (boxHalf4D M₀)) ≤
      (1 / 1280 : ℝ) *
        (T.z_half * dressedPartition4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect (boxHalf4D M₀)
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) *
        (T.z_half ^ 2 * dressedPartition4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V')))
    (hγ0 : 0 ≤ γ)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (3 : ℝ) * |T.β_eff| + 12 * (3 : ℝ) * |T.c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (3 : ℝ) * |T.β_eff| + 12 * (3 : ℝ) * |T.c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar (SUNGroup 3))
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar (SUNGroup 3))
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar (SUNGroup 3))
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar (SUNGroup 3))
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f) :
    GradedBridgeReduction4D.theoryDefect (SUNGroup 3) T.sideTheory M₀ ≤ 1 / 80 :=
  generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
    (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) r₀ M₀
    (B_Φ := B_Φ) (β_lo := β_lo) (β_hi := β_hi) (C_rect := C_rect) (γ := γ) T
    (InGeneralRangeCoupledExitTube.mk (G := SUNGroup 3)
      (F := sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) (r₀ := r₀)
      (B_Φ := B_Φ) (β_lo := β_lo) (β_hi := β_hi) (C_rect := C_rect) (T := T)
      hr₀ hBΦ_nn hβ_lo hβ_hi hrect_bd hΦ_bd hRw_h_bd hRw_f_bd hElf_h_bad hElf_f_l1)
    hγ0 hlen hgap_scale hpoinc_half hpoinc_full

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged1
