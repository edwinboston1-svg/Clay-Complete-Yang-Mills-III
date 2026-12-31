/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Forged Control 2: Bending Positive-Half Margin `((r_loc + 1) : ℝ) * a ≤ δ_supp` in `IC-R1c`

Exhibits a concrete `1`-local observable on `cube4 4` whose cell `σ = 0` (`v_0 ∈ [0, 1)`) straddles
the reflection plane `x_0 = 0` and satisfies `φ 0 (reflLinkConfig0 U) = -φ 0 U`, and verifies that
passing `0 ≤ ((1 + 1 : ℕ) : ℝ) * 1` in place of `((1 + 1 : ℕ) : ℝ) * 1 ≤ 1 / 2` is rejected by the
kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

private def originStraddleObs (W : Link4D (cube4 4) → SU2Group) : ℝ :=
  su2GaugeCarrier.wilsonPlaq (W (0, 0)) -
    su2GaugeCarrier.wilsonPlaq (W ((0 : Site4D (cube4 4)) - Pi.single 0 1, 0))

/-- Real countermodel: at `σ = 0` on `cube4 4`, the `1`-local temporal link difference
    `s(U(0, 0)) - s(U(-e_0, 0))` is strictly reflection-odd under `reflLinkConfig0`, so
    `φ 0 (reflLinkConfig0 U) * φ 0 U = -(φ 0 U)^2 ≤ 0` (strictly `< 0` at non-flat `U`). -/
theorem countermodel_straddling_origin_cell_odd
    (U : Link4D (cube4 4) → SU2Group) :
    originStraddleObs (reflLinkConfig0 U) = -originStraddleObs U := by
  unfold originStraddleObs
  let bm : Site4D (cube4 4) := (0 : Site4D (cube4 4)) - Pi.single 0 1
  have h1 : (reflLinkConfig0 U) ((0 : Site4D (cube4 4)), (0 : Fin 4)) =
      (U (bm, 0))⁻¹ := by
    simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
    have hs1 : Function.update (0 : Site4D (cube4 4)) 0 (-(0 : Site4D (cube4 4)) 0 - 1) = bm := by
      ext ν; fin_cases ν <;> rfl
    rw [hs1]
  have h2 : (reflLinkConfig0 U) (bm, (0 : Fin 4)) =
      (U (0, 0))⁻¹ := by
    simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
    have hs2 : Function.update bm 0 (-bm 0 - 1) = (0 : Site4D (cube4 4)) := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        dsimp only [bm]
        simp only [Function.update_self, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same]
        ring
      · simp [bm, hν]
    rw [hs2]
  change su2GaugeCarrier.wilsonPlaq ((reflLinkConfig0 U) (0, 0)) -
      su2GaugeCarrier.wilsonPlaq ((reflLinkConfig0 U) (bm, 0)) =
    -(su2GaugeCarrier.wilsonPlaq (U (0, 0)) - su2GaugeCarrier.wilsonPlaq (U (bm, 0)))
  rw [h1, h2, su2GaugeCarrier.wilsonPlaq_inv, su2GaugeCarrier.wilsonPlaq_inv]
  ring

/-- Intentional bent invocation: passes `h_bent : (0 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ) * 1` in place of
    `((1 + 1 : ℕ) : ℝ) * 1 ≤ 1 / 2`. -/
theorem forged2_bent_zero_margin (h_bent : (0 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ) * 1) :
    0 ≤ (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8)
            (fun _ ↦ (0 : ℝ) * 0) *
            ((cellCoeff (cube4 8) 1 0 σ).re * (cellCoeff (cube4 8) 1 0 τ).re)) +
        (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8)
            (fun _ ↦ (0 : ℝ) * 0) *
            ((cellCoeff (cube4 8) 1 0 σ).im * (cellCoeff (cube4 8) 1 0 τ).im)) :=
  (bare_positiveHalf_reflection_positivity_and_lip_shift_bound (G := SU2Group)).2.1
    8 4 rfl (Nat.succ_pos 3)
    su2GaugeCarrier.continuous_wilsonPlaq
    su2GaugeCarrier.wilsonPlaq_conj
    su2GaugeCarrier.wilsonPlaq_inv
    0 1 zero_lt_one
    (fun _ _ ↦ 0) 1
    (fun _ ↦ continuous_const)
    (fun _ _ _ _ ↦ rfl)
    1 (1 / 2) zero_lt_one one_half_pos
    0
    (fun _ h ↦ False.elim (h rfl))
    (fun _ h ↦ False.elim (h rfl))
    h_bent
    (by norm_num)

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged2
