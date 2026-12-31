/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.EventuallyUnboundedColdSimplyConnected4D
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.RescaledUrsell4LowerBound4D
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.RescaledPythagoreanRotLimit4D

/-!
# Known answers `K1`–`K3` for `Aperanton.FaithfulRescaledCubeField4D`

Staked on the page
`DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, section 5.5, row
`UD8`, before this file was written.

The module holds two definitions and no theorem, so a known answer here is what a definition
unfolds to.

1. `K1` (`k1_field_at_a_site`): the field at a site `x` and a configuration `U` is `Z` times the
   cube-cell field of the carrier's plaquette function at `(x, U)` minus its mean under the
   lattice measure, written out as `ymExpect4D G F.wilsonPlaq β N` of the field at the site `0`.
2. `K2` (`k2_family_at_a_rung`): the family at the rung `m` is `latS` of that field at the rung's
   coupling, side and spacing.
3. `K3` (`k3_six_modules_export_the_field`, `k3_six_modules_export_the_family`): the twelve
   names that six modules of the library export are these two constants.

The controls `Forged1`–`Forged4` repeat `K1` and `K2` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulRescaledCubeField4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum

-- the field asks for these six; the family asks for two more, named where it is used
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- `K1`. The field at a site, with its mean under the lattice measure written out. -/
theorem k1_field_at_a_site {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U : Link4D N → G) :
    FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N x U =
      Z * (plaqCubeCellField F.wilsonPlaq x U -
        ymExpect4D G F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq 0)) :=
  rfl

/-- `K2`. The family at a rung is `latS` of the field at that rung's coupling, side and
    spacing. -/
theorem k2_family_at_a_rung [T2Space G] [SecondCountableTopology G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (FaithfulRescaledCubeField4D.faithfulRescaledCubeField F (Z_lat m) (β_lat m)
          (cube4 (N_lat m))) :=
  rfl

/-- `K3`, the field. Each of the six modules that held a copy now exports the one constant. -/
theorem k3_six_modules_export_the_field {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Aperanton.EventuallyUnboundedColdSimplyConnected4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
      Aperanton.RescaledOffDiagShellBound4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
      Aperanton.RescaledUrsell4LowerBound4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
      Aperanton.QuotientCoverAndUVEquiv4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
      Aperanton.RescaledPythagoreanRotLimit4D.faithfulRescaledCubeField F Z β N =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `K3`, the family. -/
theorem k3_six_modules_export_the_family [T2Space G] [SecondCountableTopology G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    Aperanton.EventuallyUnboundedColdSimplyConnected4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
      Aperanton.RescaledOffDiagShellBound4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
      Aperanton.RescaledUrsell4LowerBound4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
      Aperanton.QuotientCoverAndUVEquiv4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
      Aperanton.RescaledPythagoreanRotLimit4D.faithfulRescaledCubeFam
          F N_lat a_lat β_lat Z_lat m =
        FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.FaithfulRescaledCubeField4DProbe

#print axioms Aperanton.FaithfulRescaledCubeField4DProbe.k1_field_at_a_site
#print axioms Aperanton.FaithfulRescaledCubeField4DProbe.k2_family_at_a_rung
#print axioms Aperanton.FaithfulRescaledCubeField4DProbe.k3_six_modules_export_the_field
#print axioms Aperanton.FaithfulRescaledCubeField4DProbe.k3_six_modules_export_the_family
