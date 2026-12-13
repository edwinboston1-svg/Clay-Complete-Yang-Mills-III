/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OffDiagCompactnessBall4D
import Aperanton.ClaySpecLatticeVariance4D
import Aperanton.ContinuumO4Restoration4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.ClayMillenniumSpec4D
import Aperanton.LatticeSchwingerO4

/-!
# The Rescaled Cube Field of a Faithful Carrier: Its One Home
(`Aperanton.FaithfulRescaledCubeField4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, section 5,
row `UD1` as corrected in its 5.3.

## What this file holds

Two definitions:

* `faithfulRescaledCubeField F Z β N`: the cube-cell field of the plaquette function of a faithful
  carrier `F`, centred at its mean under the lattice measure at the coupling `β` and rescaled by
  `Z`.
* `faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m`: the off-diagonal lattice Schwinger
  functionals of that field at the rung `m`.

Until this file the library defined the first of them six times, in six modules and under two
orders of its words (`faithfulRescaledCubeField`, `faithfulCubeRescaledField`), and the family as
often. The six were one term (thirteen equalities closed by `rfl`, taken before the change). Each
of those modules now reads these two from here.

## What this file does not prove

It holds no theorem. Nothing about the field is proved here: every statement about it stays in the
module that proves it. `(UNB)` and the four-dimensional continuum gap are not proved, and nothing
here shortens them.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulRescaledCubeField4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The cube-cell field of the plaquette function of a faithful carrier `F`, centred at its mean
    at the coupling `β` and rescaled by `Z`. It asks for no irreducibility of the carrier and for
    no division by a variance. -/
def faithfulRescaledCubeField {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Site4D N → (Link4D N → G) → ℝ :=
  aff Z (fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq))
    (plaqCubeCellField F.wilsonPlaq)

/-- The off-diagonal lattice Schwinger functionals of `faithfulRescaledCubeField` at the rung
    `m`. -/
def faithfulRescaledCubeFam {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m)))

end

end Aperanton.FaithfulRescaledCubeField4D
