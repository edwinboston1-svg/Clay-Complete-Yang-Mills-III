/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Negative Forgery 4 for `Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D`

Refuses claiming `theoryDefect ≤ 1 / 320` directly where `≤ 1 / 80` is proved.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

local instance instNeZeroBoxHalfFCSIForged4 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFullFCSIForged4 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

theorem forged4_overtight_defect_bound
    (h3 : 2 ≤ 3)
    (B_Φ β_lo β_hi C_rect C_cov : ℝ) {M₀ : ℕ} [NeZero M₀]
    (hM₀ : 6 * sharpReblockPatchRadius ≤ M₀) (hC_nn : 0 ≤ C_cov)
    (hcov_small : 384 * (sharpReblockPatchRadius : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160)
    (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3 (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ M₀)
    (htube : InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ β_lo β_hi C_rect T)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc x)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤
          C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc
            (embedSite0 M₀ x))
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤
          C_cov) :
    GradedBridgeReduction4D.theoryDefect (SUNGroup 3) T.sideTheory M₀ ≤ 1 / 320 :=
  generalRangeCoupledExit_cold_of_dressedCutMid_cov (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
    sharpReblockPatchRadius B_Φ β_lo β_hi C_rect C_cov hM₀ hC_nn hcov_small T htube
    hcov_half hcov_full

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged4
