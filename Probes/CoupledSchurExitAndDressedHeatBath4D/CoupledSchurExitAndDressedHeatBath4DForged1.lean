/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-! # Negative Control `Forged1` for `Aperanton.CoupledSchurExitAndDressedHeatBath4D` -/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- `Forged1` (lattice-measure control): Bends the `linkHaar4D` `L¹` large-field remainder
    bound `hElf_h_l1` from `(1 / 5120 : ℝ)` to `(1 / 1280 : ℝ)` in `InCoupledL1SchurTube.mk`. -/
theorem forged_coupledL1_haar_l1_bound
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (r₀ : ℕ) (β_target : ℝ)
    {M₀ : ℕ} [iM₀ : NeZero M₀]
    [ih : ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ)]
    [ifull : ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ)]
    (T : CoupledL1SchurTheory G r₀ M₀)
    (hβ_lo : betaUVFloor G L ≤ T.β_eff)
    (hβ_hi : T.β_eff ≤ β_target)
    (hrect_bd : |T.c_rect| ≤ 4 * cRectGenUV G L / T.β_eff)
    (hΦ_bd : ∀ p : PatchLinkIdx r₀ → G,
      |T.Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))
    (hΦ_osc : Aperanton.Measure.OscBound T.Φ_loc
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))))
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : ∫ U, |T.E_lf_h U| ∂(@linkHaar4D G inst1 inst2 inst3 inst4 inst7 inst8
        (boxHalf4D M₀) ih) ≤
      (1 / 1280 : ℝ) * (T.z_half *
        @dressedPartition4D G inst1 inst2 inst3 inst4 inst7 inst8 T.s_plaq T.β_eff T.c_rect
          (boxHalf4D M₀) ih (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(@linkHaar4D G inst1 inst2 inst3 inst4 inst7 inst8
        (boxFull4D M₀) ifull) ≤
      (1 / 2560 : ℝ) * (T.z_half ^ 2 *
        @dressedPartition4D G inst1 inst2 inst3 inst4 inst7 inst8 T.s_plaq T.β_eff T.c_rect
          (boxFull4D M₀) ifull (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))) :
    @InCoupledL1SchurTube G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8
      L r₀ β_target M₀ iM₀ T :=
  @InCoupledL1SchurTube.mk G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8
    L r₀ β_target M₀ iM₀ T hβ_lo hβ_hi hrect_bd hΦ_bd hΦ_osc hRw_h_bd hRw_f_bd
    hElf_h_bad hElf_f_l1

end Aperanton.CoupledSchurExitAndDressedHeatBath4DForged1
