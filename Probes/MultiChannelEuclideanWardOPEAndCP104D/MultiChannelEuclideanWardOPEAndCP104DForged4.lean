/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-!
# Control `Forged4` for `Aperanton.MultiChannelEuclideanWardOPEAndCP104D`

Genuine 4D `#P1` `SU3Group` non-zero-coupling lattice-measure control (`cube4 4`, `ymExpect4D`):
bends the small-coupling bound `|β| ≤ 1 / 16200` in `su3_nonzeroBeta_odderon_vs_su2_vanishing` to
`0 ≤ β`. Lean must refuse `hβ_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D

theorem forged4_unbounded_beta_in_su3_odderon_gram
    (β : ℝ) (hβ_bad : 0 ≤ β) :
    let p₀ : Plaquette4D (cube4 4) := ⟨0, ⟨(0, 1), by decide⟩⟩
    let E₃ := ymExpect4D SU3Group (charPlaq SU3Group su3FundRep) β (cube4 4)
    let X_odd : (Link4D (cube4 4) → SU3Group) → ℝ :=
      fun U ↦ (su3FundRep.char (plaquetteHolonomy4D U p₀)).im
    (1 / 3 : ℝ) < E₃ (fun U ↦ (X_odd U - E₃ X_odd) ^ 2) :=
  (@su3_nonzeroBeta_odderon_vs_su2_vanishing (cube4 4) (fun _ ↦ inferInstance)
    β hβ_bad ⟨0, ⟨(0, 1), by decide⟩⟩ (by decide)).2.1

end Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged4
