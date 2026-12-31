/-
  Known answers of root 1528,
  DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D.
  KA1: the reflection is an involution.
  KA2: the reflection changes the sign of `χ / 2`.
  KA3: the diagonal members at the angles `1` and `0` are at chordal distance at most `|1 - 0|`.
  KA4: the matrix of a conjugate of the diagonal member at the angle `0`.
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

namespace Aperanton.KantorovichRowProbe08

/-- KA1. -/
theorem ka1 (g : SU2Group) : reflNeg (reflNeg g) = g :=
  refl_refl g

/-- KA2. -/
theorem ka2 (g : SU2Group) : χ (reflNeg g) / 2 = -(χ g / 2) :=
  chi_refl g

/-- KA3. -/
theorem ka3 : su2ChordDist (dg 1) (dg 0) ≤ |(1 : ℝ) - 0| :=
  chord_dg_le 1 0

/-- KA4. -/
theorem ka4 (k : SU2Group) :
    su2FundRep.ρ (k * dg 0 * k⁻¹) =
      ((Real.cos 0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sin 0 : ℝ) : ℂ) • su2FundRep.ρ (k * tracelessRef * k⁻¹) :=
  rho_conj_dg k 0

end Aperanton.KantorovichRowProbe08

#print axioms Aperanton.KantorovichRowProbe08.ka1
#print axioms Aperanton.KantorovichRowProbe08.ka2
#print axioms Aperanton.KantorovichRowProbe08.ka3
#print axioms Aperanton.KantorovichRowProbe08.ka4
