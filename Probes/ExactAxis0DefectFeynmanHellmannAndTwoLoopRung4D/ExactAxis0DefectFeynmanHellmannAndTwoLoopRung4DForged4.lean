/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

/-!
# Forged Control 4 for `ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D`

Attempts to pass abelian `u1FundRep4D : ContUnitaryRep Circle 1` where
`FaithfulGaugeCarrier Circle 1` is required in `twoLoopStep_cold_rung_of_plaquette_shift`.
Real countermodel: `Circle` (`U(1)`) is commutative (`IsEmpty (FaithfulGaugeCarrier Circle 1)` in
`EFHR4`), has zero quadratic Casimir / one-loop slope `b_0 = 0`, and enters the Guth (1980) /
Fröhlich–Spencer (1982) massless Coulomb phase at large `β`.
Expected: `LEAN_RC=1`, single application type mismatch at `u1FundRep4D`, zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

open Aperanton
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

theorem forged4_abelian_circle_not_faithful_carrier : True :=
  let i1 : Group Circle := inferInstance
  let i2 : TopologicalSpace Circle := inferInstance
  let i3 : IsTopologicalGroup Circle := inferInstance
  let i4 : CompactSpace Circle := inferInstance
  let i5 : T2Space Circle := inferInstance
  let i6 : SecondCountableTopology Circle := inferInstance
  let i7 : MeasurableSpace Circle := inferInstance
  let i8 : BorelSpace Circle := inferInstance
  let _ := @twoLoopStep_cold_rung_of_plaquette_shift Circle i1 i2 i3 i4 i5 i6 i7 i8 1 u1FundRep4D
  trivial

end Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
