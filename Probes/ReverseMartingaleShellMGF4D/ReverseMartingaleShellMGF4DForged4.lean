/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D

/-!
# Forged Control 4: Torus Coverage `M ≤ R + R + n` Bent to `M ≤ R + R + n + 4` in `RM3`

Countermodel: `M = 6`, `R = 1`, `n = 0`, `β = 0`, and `ψ 0 U` reading a link at distance `3`
outside `B_2(0)`: `ballCondExpect 2 (ψ 0) = ψ 0` is non-constant while the 1-shell RHS is `0`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.ReverseMartingaleShellMGF4D

example
    {M R n : ℕ} [NeZero M] (hR : 1 ≤ R) (hcov_bad : M ≤ R + R + n + 4)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ)
    (hψ : Continuous (ψ 0)) (U : Link4D (cube4 M) → SU2Group) :
    annulusCondCentred SU2Group (charPlaq SU2Group su2FundRep) 0 M R ψ 0 U =
      ∑ k ∈ Finset.range (R + n), annShellWeight R k *
        (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 M (R + k) 0 (ψ 0) U -
          ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 M (R + k + 1) 0 (ψ 0) U) :=
  @annulusCondCentred_eq_all_shells SU2Group inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep) 0
    M R n inferInstance hR hcov_bad ψ hψ U
