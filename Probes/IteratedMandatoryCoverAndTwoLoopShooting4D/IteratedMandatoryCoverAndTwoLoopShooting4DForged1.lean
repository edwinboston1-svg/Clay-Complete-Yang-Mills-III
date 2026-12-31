/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

/-!
# Forged Control 1 for `Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D`

Bends the `linkHaar4D G (boxHalf4D M₀)` `L¹` half-box wrapping remainder bound in
`MandatoryCoverWrappingExitTube.mk` from `(1 / 5120 : ℝ)` to `(1 / 1280 : ℝ)`. Must fail with
`LEAN_RC=1` and a single `Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

private instance instNeZeroBoxHalfIMCS1 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullIMCS1 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged1_bent_linkHaar4D_wrapping_l1
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {r₀ M₀ : ℕ} [NeZero M₀]
    {β_hi C_rect B_Φ : ℝ}
    (T : CoupledL1SchurTheory G r₀ M₀)
    (hβ_bd : |T.β_eff| ≤ β_hi)
    (hrect_bd : |T.c_rect| ≤ C_rect)
    (hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ)
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      (1 / 1280 : ℝ) * (T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f_ok : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) * (T.z_half ^ 2 * dressedPartition4D G T.s_plaq T.β_eff T.c_rect
        (boxFull4D M₀) (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))) :
    MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T :=
  MandatoryCoverWrappingExitTube.mk
    (G := G) (r₀ := r₀) (β_hi := β_hi) (C_rect := C_rect) (B_Φ := B_Φ) (M₀ := M₀) (T := T)
    hβ_bd hrect_bd hΦ_bd hRw_h_bd hRw_f_bd hElf_h_bad hElf_f_ok

end Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D
