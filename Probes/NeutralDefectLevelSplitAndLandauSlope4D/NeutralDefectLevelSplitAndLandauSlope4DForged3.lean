/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralDefectLevelSplitAndLandauSlope4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Forged Control 3: Window Positivity `0 < h` Flipped to `h < 0` in `NDLS3a`

Countermodel: for `h = -1 < 0` at a coupling `β > 0` where `neutralSlope > 0`, `D_0 / (-1) +
M_curv * (-1) / 2 ≤ 0 < neutralSlope`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

example {A : Type} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep SU2Group d) {β h M_curv : ℝ}
    (hh_bad : h < 0) (hhβ : h ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → SU2Group} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center SU2Group)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hcurv : ∀ b ∈ Set.Icc (β - h) β,
      neutralCurvature SU2Group (charPlaq SU2Group R) b L τ ≤ M_curv) :
    neutralSlope SU2Group (charPlaq SU2Group R) β L τ ≤
      neutralDefect SU2Group (charPlaq SU2Group R) β L τ / h + M_curv * h / 2 :=
  neutralSlope_le_of_curvature_window SU2Group R hh_bad hhβ L hτc hρ hη hmul hcurv
