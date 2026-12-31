/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe for `Aperanton.ColdCubeAllAxisCellCovAndTail4D`

Instantiates `CCAC2`–`CCAC4` unconditionally on `SU(2)` (`SUNGroup 2`) across all dyadic tori
`cube4 (2 * (2 ^ k * 16))` (`1 ≤ k`).

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ColdPairTail4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-- Unconditional `SU(2)` all-axis `cubeCubeCov` decay across all `1 ≤ k` at `β = 1 / 1000`. -/
theorem probe_su2_unconditional_allAxis_cubeCubeCov
    (k : ℕ) (hk : 1 ≤ k)
    (x w : Site4D (cube4 (2 * (2 ^ k * 16))))
    (hd3 : 3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w) :
    |cubeCubeCov (SUNGroup 2) (N := cube4 (2 * (2 ^ k * 16)))
        (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq (1 / 1000) x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * (2 ^ k * 16)) x w - 3 : ℕ) : ℝ) / 16) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hdim : (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim = 2 := rfl
  have hle : (1 / 1000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) := by
    rw [hdim]; norm_num
  have hh := unconditional_dyadic_allAxis_cubeCubeCov_decay (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier (by norm_num) hle k hk x w hd3
  have hcoef :
      (((3 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ) + 2) /
          ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) ^ 2) =
        ((3 * (2 : ℝ) + 2) / 2) ^ 2 := by
    rw [hdim]; norm_num
  exact hh.trans_eq (by rw [hcoef])

/-- Concrete `SU(2)` instantiation of `CCAC2c`, `CCAC3b`, and `CCAC4a`. -/
theorem probe_su2_rescaled_and_far_tail (Z β : ℝ)
    (x w : Site4D (cube4 16)) :
    circ (w 0 - x 0) = torusCoordDist 16 (x 0) (w 0) ∧
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 16)
        (fun U ↦ faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
          Z β (cube4 16) x U *
          faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 (by decide))
          Z β (cube4 16) w U) =
      Z ^ 2 * cubeCubeCov (SUNGroup 2)
        (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β x w ∧
    (∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β' : ℝ), 0 < β' →
      swapDefect4D (SUNGroup 2)
          (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).rep) β' 16 ≤ 1 / 80 →
        ∀ (k : ℕ), j₀ ≤ k → ∀ (M : ℕ) [NeZero M], M = 2 ^ k * 16 →
          ∀ (y : Site4D (cube4 (2 * M))),
            ∑ z : Site4D (cube4 (2 * M)),
              (if ρ < torusInfDist (2 * M) y z then
                |cubeCubeCov (SUNGroup 2) (N := cube4 (2 * M))
                  (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).rep)
                  β' y z| else 0) ≤ 1 / 100) :=
  ⟨circ_eq_torusCoordDist 16 (x 0) (w 0),
   faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov (SUNGroup 2)
     (sunFaithfulGaugeCarrier 2 (by decide)) Z β (cube4 16) x w,
   exists_cold_cube_far_susceptibility_le (SUNGroup 2)
     (sunFaithfulGaugeCarrier 2 (by decide)).rep (by decide : 0 < 16) (by norm_num)⟩

end Aperanton.ColdCubeAllAxisCellCovAndTail4DProbe
