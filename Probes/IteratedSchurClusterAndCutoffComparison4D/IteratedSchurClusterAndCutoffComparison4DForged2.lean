/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Forged Control 2 for `Aperanton.IteratedSchurClusterAndCutoffComparison4D`

Attempts to pass `SONGroup 3` into the `[SimplyConnectedSpace G]` `cubicDefect` conclusion of
`finerDepth_cold_and_cubic_of_refDepth_cold`. Must fail with `LEAN_RC=1` and a single `failed to
synthesize instance of type class SimplyConnectedSpace (SONGroup 3)` error with zero `?m`
metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D

theorem forged2_so3_not_simply_connected_in_finerDepth
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d)
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {β_lo β_hi C_rect B_Φ δ_Φ : ℝ}
    (T_N T_K : CoupledL1SchurTheory (SONGroup 3) r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = F.wilsonPlaq)
    (hs_K : T_K.s_plaq = F.wilsonPlaq)
    (htube_N : InGeneralAmplitudeCoupledTube (SONGroup 3) r₀
      β_lo β_hi C_rect B_Φ (1 / 2560 : ℝ) (1 / 5120 : ℝ) T_N)
    (htube_K : InGeneralAmplitudeCoupledTube (SONGroup 3) r₀
      β_lo β_hi C_rect B_Φ (1 / 2560 : ℝ) (1 / 5120 : ℝ) T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → SONGroup 3, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ)
    (href_cold : swapDefect4D (SONGroup 3) F.wilsonPlaq T_K.β_bare (2 ^ K * M₀) ≤ 1 / 160)
    (hbudget :
      (4 * (1 / 2560 : ℝ) + 8 * (1 / 5120 : ℝ)) +
        (4 * (1 / 2560 : ℝ) + 8 * (1 / 5120 : ℝ)) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (d : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (d : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) ≤ 1 / 160) :
    SimplyConnectedSpace (faithfulRange F) ∧
      swapDefect4D (SONGroup 3) F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) ≤ 1 / 80 ∧
      cubicDefect (SONGroup 3) F.rep T_N.β_bare (8 * (2 ^ N * M₀)) ≤ 1 / 120 :=
  finerDepth_cold_and_cubic_of_refDepth_cold (SONGroup 3) (d := d) F
    (r₀ := r₀) (M₀ := M₀) (N := N) (K := K)
    (β_lo_N := β_lo) (β_hi_N := β_hi) (C_rect_N := C_rect) (B_Φ_N := B_Φ)
    (η_wrap_N := (1 / 2560 : ℝ)) (η_l1_N := (1 / 5120 : ℝ))
    (β_lo_K := β_lo) (β_hi_K := β_hi) (C_rect_K := C_rect) (B_Φ_K := B_Φ)
    (η_wrap_K := (1 / 2560 : ℝ)) (η_l1_K := (1 / 5120 : ℝ))
    (δ_Φ := δ_Φ)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    T_N T_K hN_len hK_len hs_N hs_K htube_N htube_K hδΦ href_cold hbudget

end Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D
