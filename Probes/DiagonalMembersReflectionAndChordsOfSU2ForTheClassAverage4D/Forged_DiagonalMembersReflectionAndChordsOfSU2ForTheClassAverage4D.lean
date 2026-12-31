/-
  A forged claim against root 1528, DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the reflection moves a member `g`
  by the chordal distance `3 |χ g / 2|`. The module holds the distance `2 |χ g / 2|`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D (sqrt_qn_smul_sub)
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "negOne" => ClayYangMillsDefs.su2NegOne

theorem forged_chord_refl (g : SU2Group) : su2ChordDist g (reflNeg g) = 3 * |χ g / 2| :=
  chord_refl g
