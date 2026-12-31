/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Forged Control 1 (`ymExpect4D` mean-zero bend on `WC1a`): `ymExpect4D (φ_0pp m x) = 1`

Bends `hφ_mean0` in `riemLoopCenteredRenormTower4D_laws` from `= 0` to `= 1`.
Countermodel: for `φ_0pp m x ≡ 1` (`ymExpect4D = 1`) and `base.Z_trace_mix m = 4`, the trace sum
`∑ μ, latticeChannelObs4D ... (.stress2pp μ μ) m x = 4` has `ymExpect4D = 4 ≠ 0`, refuting `#1`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

theorem forged_uncentered_scalar_in_tower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean1 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 1)
    (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))) :
    ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat base) α m x) = 0 :=
  (riemLoopCenteredRenormTower4D_laws C R_aux N_lat β_lat base φ_0pp hφ_cont
    hφ_mean1).2.2.2.2.2.1 α m x

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged1
