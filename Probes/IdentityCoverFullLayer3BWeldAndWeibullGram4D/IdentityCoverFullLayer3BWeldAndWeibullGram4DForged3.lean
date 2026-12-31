/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Forged Control 3: Bending `2 ≤ n` to Abelian Trivial `n = 1` in `IC-W2b4`

Proves the real countermodel on `SUNGroup 1` showing every link configuration equals `1` so
`plaqDualPseudoscalarField` vanishes identically (`0` variance), and verifies that passing `n = 1`
with `le_refl 1 : 1 ≤ 1` in `sun_allCoupling_threeSector_strict_gram_dominance` is rejected.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged3

open Finset
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

/-- Real countermodel on `SUNGroup 1`: because `SUNGroup 1` is subsingleton (`sun1_eq_one`), every
    link configuration `U : Link4D (cube4 2) → SUNGroup 1` equals the flat configuration `1`, so
    `plaqDualPseudoscalarField` vanishes identically. -/
theorem countermodel_sun1_pseudoscalar_identically_zero
    (s : SUNGroup 1 → ℝ) (U : Link4D (cube4 2) → SUNGroup 1) :
    plaqDualPseudoscalarField s (0 : Site4D (cube4 2)) U = 0 := by
  have hU : U = fun _ ↦ (1 : SUNGroup 1) := funext fun e ↦ sun1_eq_one (U e)
  rw [hU, plaqDualPseudoscalarField_flat]

/-- Intentional bent invocation: passes `hn_bad : 1 ≤ n` where `2 ≤ n` is required. -/
def forged3_bent_sun1_gram {n : ℕ} (hn_bad : 1 ≤ n) :=
  (sun_allCoupling_threeSector_strict_gram_dominance n hn_bad 2 (le_refl 2) 0).1

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged3
