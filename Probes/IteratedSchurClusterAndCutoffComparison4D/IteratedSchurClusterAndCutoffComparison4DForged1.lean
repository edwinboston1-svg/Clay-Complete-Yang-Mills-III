/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Forged Control 1 for `Aperanton.IteratedSchurClusterAndCutoffComparison4D`

Bends the `linkHaar4D G (boxHalf4D M₀)` `L¹` half-box remainder bound in
`InGeneralAmplitudeCoupledTube.mk` (fed to `twoDepth_matched_exit_swapDefect_diff_le`) from
`(1 / 5120 : ℝ)` to `(1 / 1280 : ℝ)`. Must fail with `LEAN_RC=1` and a single `Application type
mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D

private instance instNeZeroBoxHalfF1 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullF1 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged1_bent_linkHaar4D_half_l1_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {β_lo β_hi C_rect B_Φ δ_Φ : ℝ}
    (T_N T_K : CoupledL1SchurTheory G r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = F.wilsonPlaq)
    (hs_K : T_K.s_plaq = F.wilsonPlaq)
    (hβ_lo : β_lo ≤ T_N.β_eff)
    (hβ_hi : T_N.β_eff ≤ β_hi)
    (hrect_bd : |T_N.c_rect| ≤ C_rect)
    (hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T_N.Φ_loc p| ≤ B_Φ)
    (hΦ_osc : Aperanton.Measure.OscBound T_N.Φ_loc (fun _ ↦ 2 * B_Φ))
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T_N.R_wrap_h U| ≤ (1 / 2560 : ℝ))
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G,
      |T_N.R_wrap_f V| ≤ 2 * (1 / 2560 : ℝ))
    (hElf_h_bad : ∫ U, |T_N.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      (1 / 1280 : ℝ) * (T_N.z_half * dressedPartition4D G T_N.s_plaq T_N.β_eff T_N.c_rect
        (boxHalf4D M₀) (fun U' ↦ localPatchAction4D T_N.Φ_loc U' + T_N.R_wrap_h U')))
    (hElf_f_ok : ∫ V, |T_N.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      2 * (1 / 5120 : ℝ) * (T_N.z_half ^ 2 *
        dressedPartition4D G T_N.s_plaq T_N.β_eff T_N.c_rect (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D T_N.Φ_loc V' + T_N.R_wrap_f V')))
    (htube_K : InGeneralAmplitudeCoupledTube G r₀
      β_lo β_hi C_rect B_Φ (1 / 2560 : ℝ) (1 / 5120 : ℝ) T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → G, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ) :
    |swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) -
        swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)| ≤
      (4 * (1 / 2560 : ℝ) + 8 * (1 / 5120 : ℝ)) +
        (4 * (1 / 2560 : ℝ) + 8 * (1 / 5120 : ℝ)) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (d : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (d : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) :=
  twoDepth_matched_exit_swapDefect_diff_le G (d := d) F
    (r₀ := r₀) (M₀ := M₀) (N := N) (K := K)
    (β_lo_N := β_lo) (β_hi_N := β_hi) (C_rect_N := C_rect) (B_Φ_N := B_Φ)
    (η_wrap_N := (1 / 2560 : ℝ)) (η_l1_N := (1 / 5120 : ℝ))
    (β_lo_K := β_lo) (β_hi_K := β_hi) (C_rect_K := C_rect) (B_Φ_K := B_Φ)
    (η_wrap_K := (1 / 2560 : ℝ)) (η_l1_K := (1 / 5120 : ℝ))
    (δ_Φ := δ_Φ)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    T_N T_K hN_len hK_len hs_N hs_K
    (InGeneralAmplitudeCoupledTube.mk
      (G := G) (r₀ := r₀) (β_lo := β_lo) (β_hi := β_hi) (C_rect := C_rect) (B_Φ := B_Φ)
      (η_wrap := (1 / 2560 : ℝ)) (η_l1 := (1 / 5120 : ℝ)) (L_cur := M₀) (T := T_N)
      hβ_lo hβ_hi hrect_bd hΦ_bd hΦ_osc hRw_h_bd hRw_f_bd hElf_h_bad hElf_f_ok)
    htube_K hδΦ

end Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D
