/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Forged Control 3 for `Aperanton.PathHomotopyUniversalCover4D`

Claims a compact simply connected cover of the abelian `SONGroup 2` (`SO(2) ≅ U(1)`, whose universal
cover `ℝ` is non-compact with infinite `π_1 ≅ ℤ`) from
`exists_simplyConnected_universalCover_onto_group`, handing it the structure of ANOTHER group
(`su2IsCompactConnectedSimpleLieGroup`, a structure on `SU2Group`) where the theorem asks an
`IsCompactConnectedSimpleLieGroup (SONGroup 2)` (genuinely false; must fail with `rc = 1`, a type
mismatch at the structure handed).

The first form of this file handed `()` in that place: Lean refused a value of `Unit`, which reads
as a missing argument and not as a wrong one. Rewritten 2026-11-21.
-/

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.PathHomotopyUniversalCover4D

theorem forged3_abelian_so2_compact_universalCover :
    ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (π : G_sc →* SONGroup 2),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧ Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (SONGroup 2) :=
  exists_simplyConnected_universalCover_onto_group (SONGroup 2)
    su2IsCompactConnectedSimpleLieGroup
