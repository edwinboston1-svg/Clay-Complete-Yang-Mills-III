/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Forged Control 4: Linear `k + 1` Budget Bent to Exponential `2 ^ k` in `MLSU5b`

Countermodel: `∑ (2 ^ k)⁻¹ < ∞` allows `lastColdOf (2 ^ k * M)` to converge to a finite bulk
transition `β_c < ∞` without contradicting `defectSlope ≤ C * 2 ^ k`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.MidpointLocalShiftUnwrapping4D

example
    (L₀ : IsCompactConnectedSimpleLieGroup SU2Group)
    {C : ℝ → ℝ} (hC_cont : Continuous C) (hC_nn : ∀ β, 0 ≤ β → 0 ≤ C β)
    (hcov_bad : ∀ (k m : ℕ) (hm : 0 < m) (β : ℝ),
      m + 1 = 2 ^ k * 2 →
      lastColdOf SU2Group L₀ (2 ^ k * 2) ≤ β →
      swapDefect4D SU2Group L₀.carrier.wilsonPlaq β (2 ^ k * 2) ≤ 1 / 75 →
      -ymCov4D SU2Group L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum SU2Group L₀.carrier.wilsonPlaq m hm)
          (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m) ≤
        C β * ((2 ^ k : ℕ) : ℝ) / (32 * ((2 ^ k * 2 : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D SU2Group L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_continuous_midpoint_swapInner_cov SU2Group L₀
    (M := 2) (le_rfl : 2 ≤ 2) (C := C) hC_cont hC_nn hcov_bad
