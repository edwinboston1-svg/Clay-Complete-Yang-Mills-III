/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D`

`mcLoopCenteredRenormTower_expect_eq_zero` on `SU(2)`, `cube4 4`, `β = 2`, with its hypothesis
`hφ_mean0` (mean `0` at every site) bent to "mean `0` at the site `0`".

The bent statement is false. Take `φ_0pp m x := fun _ ↦ if x = 0 then 0 else 1`: each
`φ_0pp m x` is a constant function, so it is continuous, and its mean at the site `0` is `0`. At a
site `x ≠ 0` of `cube4 4` the channel `Sum.inl .scalar0pp` of `latticeChannelObs4D` is the constant
`1`, whose mean is `1` and not `0`.

Lean must refuse `hφ_bad` with one type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

theorem forged2_scalar_field_of_mean_zero_at_one_site_in_loop_centered_tower_on_su2
    (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 ((fun _ : ℕ ↦ 4) m)) →
      (Link4D (cube4 ((fun _ : ℕ ↦ 4) m)) → SU2Group) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))), Continuous (φ_0pp m x))
    (hφ_bad : ∀ m : ℕ,
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m)) (φ_0pp m 0) = 0) :
    ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))),
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m))
        (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
          su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) φ_0pp
          (mcLoopCenteredRenormTower4D su2IsCompactConnectedSimpleLieGroup.carrier
            su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) (fun _ ↦ 2) base)
          α m x) = 0 :=
  (@mcLoopCenteredRenormTower_expect_eq_zero SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
    su2IsCompactConnectedSimpleLieGroup.carrier
    su2IsCompactConnectedSimpleLieGroup.carrier.rep
    (fun _ ↦ 4) (fun _ ↦ inferInstance) (fun _ ↦ 2) base φ_0pp hφ_cont hφ_bad).1

end Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged2
