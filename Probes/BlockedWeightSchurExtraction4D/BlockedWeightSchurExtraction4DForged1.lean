/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# Control `Forged1` for `Aperanton.BlockedWeightSchurExtraction4D`

Bends the half-box `linkHaar4D` lattice-measure large-field integral hypothesis `hElf_h_bd`
from `(1 / 5120) * (T.z_half * Z_h₀)` to `(1 / 1280) * (T.z_half * Z_h₀)` when invoking
`(schurDressedTube_defect_eq_and_ball_le G L hβt M₀).1`. Lean must refuse `hElf_h_bad` with
a single application type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D

example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] (T : SchurDressedUVTheory G M₀)
    (hβ_lo : betaUVFloor G L ≤ T.β_orth)
    (hβ_hi : T.β_orth ≤ β_target)
    (htube_f : DressedUVTube (torusSpan4D (boxFull4D M₀))
      (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly)
    (htube_h : DressedUVTube (torusSpan4D (boxHalf4D M₀))
      (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly_h)
    (hΦ_bd : ∀ p : PatchLinkIdx 2 → G,
      |T.Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))
    (hΦ_osc : Aperanton.Measure.OscBound T.Φ_loc
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))))
    (hScl_h_ceil : ∀ U : Link4D (boxHalf4D M₀) → G,
      T.S_cl_h U ≤ 64 * |T.s_plaq 1| * (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ))
    (hScl_f_ceil : ∀ V : Link4D (boxFull4D M₀) → G,
      T.S_cl_f V ≤ 64 * |T.s_plaq 1| * (Fintype.card (Site4D (boxFull4D M₀)) : ℝ))
    (hScl_h_osc : Aperanton.Measure.OscBound T.S_cl_h (fun _ ↦ 16 * |T.s_plaq 1|))
    (hScl_f_osc : Aperanton.Measure.OscBound T.S_cl_f (fun _ ↦ 16 * |T.s_plaq 1|))
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : |∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))| ≤
      (1 / 1280 : ℝ) * (T.z_half * dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀)
        (fun U' ↦ -T.β_orth * T.S_cl_h U' + localPatchAction4D T.Φ_loc U' +
          pinnedLongPolymerAction4D T.W_pin_h U' + T.R_wrap_h U')))
    (hElf_f_bd : |∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))| ≤
      (1 / 2560 : ℝ) * (T.z_half ^ 2 * dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D M₀)
        (fun V' ↦ -T.β_orth * T.S_cl_f V' + localPatchAction4D T.Φ_loc V' +
          pinnedLongPolymerAction4D T.W_pin_f V' + T.R_wrap_f V'))) :
    ∃ (R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ)
      (R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ),
      Continuous R_tot_h ∧ Continuous R_tot_f ∧
      (∀ U, |R_tot_h U| ≤ 1 / 1280) ∧
      (∀ V, |R_tot_f V| ≤ 1 / 640) ∧
      GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
        dressedSwapDefect4D G T.s_plaq 0 T.c_rect M₀
          (fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
            pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U)
          (fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
            pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V) :=
  (schurDressedTube_defect_eq_and_ball_le G L hβt M₀).1 T
    (InSchurDressedUVTube.mk hβ_lo hβ_hi htube_f htube_h hΦ_bd hΦ_osc
      hScl_h_ceil hScl_f_ceil hScl_h_osc hScl_f_osc hRw_h_bd hRw_f_bd
      hElf_h_bad hElf_f_bd)

end Aperanton.BlockedWeightSchurExtraction4DForged1
