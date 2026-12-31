/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulRescaledCubeField4D

/-!
# Control `Forged3` for `Aperanton.FaithfulRescaledCubeField4D`

The probe's `K2` with one bent piece: the family at the rung `m` is given the lattice spacing of
the rung `m + 1`. The claim is offered as an unfolding, by `rfl`.

`latS` is sealed for this file, so that Lean compares the arguments the definition hands to
`latS` and does not unfold `latS` itself; unfolded, the comparison of the two spacings did not end
inside Lean's limit, and a time-out refuses nothing. The file is two-sided under the same seal:
the first `example` is the true unfolding and must be accepted, the second is the bent one and
Lean must refuse its `rfl` with a type mismatch. One error in the whole file.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulRescaledCubeField4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum

seal Aperanton.OffDiagOSDatum.latS

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

-- The true unfolding, under the seal: accepted.
example {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (FaithfulRescaledCubeField4D.faithfulRescaledCubeField F (Z_lat m) (β_lat m)
          (cube4 (N_lat m))) :=
  rfl

-- The bent unfolding, under the same seal: the spacing of the next rung. Refused.
example {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat (m + 1))
        (FaithfulRescaledCubeField4D.faithfulRescaledCubeField F (Z_lat m) (β_lat m)
          (cube4 (N_lat m))) :=
  rfl

end Aperanton.FaithfulRescaledCubeField4DForged3
