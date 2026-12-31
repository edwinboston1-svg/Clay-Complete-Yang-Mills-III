/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulRescaledCubeField4D

/-!
# Control `Forged1` for `Aperanton.FaithfulRescaledCubeField4D`

The probe's `K1` with one bent piece: the mean under the lattice measure is taken at the coupling
`β + 1`, where the definition takes it at `β`. The claim is offered as an unfolding, by `rfl`, so
that Lean compares the definition's body with the bent value. Lean must refuse the `rfl` with a
type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulRescaledCubeField4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

example {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U : Link4D N → G) :
    FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N x U =
      Z * (plaqCubeCellField F.wilsonPlaq x U -
        ymExpect4D G F.wilsonPlaq (β + 1) N (plaqCubeCellField F.wilsonPlaq 0)) :=
  rfl

end Aperanton.FaithfulRescaledCubeField4DForged1
