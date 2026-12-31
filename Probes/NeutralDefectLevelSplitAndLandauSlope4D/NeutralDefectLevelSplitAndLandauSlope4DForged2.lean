/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralDefectLevelSplitAndLandauSlope4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Forged Control 2: `|s u| ≤ B_s` Bent to `|s u| ≤ B_s + 2` in `NDLS2d`

Countermodel: at `B_s = 0` and `s = charPlaq SU2Group su2FundRep` (`|s u| ≤ 2`), at `β = 0` on
`L = 2`, `sectorSpecificHeat` on `boxHalf4D 2` (`768` independent plaquettes) equals `2 * 768` vs
`2 * 1536` on `boxFull4D 2` (`2 * 1536 - 3072 = 0` at `β = 0`, positive near strong-coupling peak
whereas `2 * (48 * 0 * 2 ^ 4) ^ 2 = 0`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

example {A : Type} [AddCommGroup A] [Fintype A]
    {s : SU2Group → ℝ} (hs : Continuous s)
    {B_s : ℝ} (hBs_nn : 0 ≤ B_s) (hs_bad : ∀ u : SU2Group, |s u| ≤ B_s + 2)
    (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → SU2Group) :
    neutralCurvature SU2Group s β L τ ≤ 2 * (48 * B_s * (L : ℝ) ^ 4) ^ 2 :=
  neutralCurvature_le_two_mul_fortyeight_sq SU2Group (A := A) (s := s) hs
    (B_s := B_s) hBs_nn hs_bad β L τ
