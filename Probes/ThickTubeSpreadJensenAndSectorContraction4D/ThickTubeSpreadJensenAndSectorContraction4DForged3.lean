/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# Control 3 of `ThickTubeSpreadJensenAndSectorContraction4D`

Flips `0 ≤ β` to `β ≤ 0` in the unconditional `SUNGroup n` center-twist Jensen lower bound.
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged3

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

theorem forged3 {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ_bad : β ≤ 0)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    letI : NeZero n := ⟨by omega⟩
    ∀ a : Fin 3 → ZMod n,
      Real.exp (-β * (n : ℝ) * ∑ b : Fin 3,
          (1 - Real.cos (2 * Real.pi * ((a b).val : ℝ) / (n : ℝ))) *
            ((∏ μ : Fin 4, (N μ : ℝ)) / ((N 0 : ℝ) * (N (Fin.succ b) : ℝ)))) ≤
        Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N (sunTwist n a) /
          wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N :=
  (sun_ymExpect4D_im_char_eq_zero_and_Zt_jensen_floor hn).2 (β := β) hβ_bad N

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged3
