/-
  Known answers of root 1522,
  CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D.
  KA1: a tilted law is at Kantorovich distance `0` from itself.
  KA2: the norm of `3 • ρ g` is `3`.
  KA3: the norm of `3 • ρ h - 3 • ρ h'` is three times the chordal distance of `h` and `h'`.
  KA4: `TiltKR k R` at two equal tilts of norm at most `R` is the bound `2 k √qn (B - B)`.
-/
import Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D

local notation "χ" => charPlaq SU2Group su2FundRep

namespace Aperanton.KantorovichRowProbe02

/-- KA1. -/
theorem ka1 (B : Matrix (Fin 2) (Fin 2) ℂ) :
    KrBounded (probHaar SU2Group) su2ChordDist (tiltDens B) (tiltDens B) 0 :=
  krBounded_self _

/-- KA2. -/
theorem ka2 (g : SU2Group) : Real.sqrt (qn (((3 : ℝ) : ℂ) • su2FundRep.ρ g)) = 3 :=
  sqrt_qn_smul_rho (by norm_num) g

/-- KA3. -/
theorem ka3 (h h' : SU2Group) :
    Real.sqrt (qn (((3 : ℝ) : ℂ) • su2FundRep.ρ h - ((3 : ℝ) : ℂ) • su2FundRep.ρ h')) =
      3 * su2ChordDist h h' :=
  sqrt_qn_smul_sub (by norm_num) h h'

/-- KA4. -/
theorem ka4 {k R : ℝ} (hK : TiltKR k R) {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B)
    (hR : Real.sqrt (qn B) ≤ R) :
    KrBounded (probHaar SU2Group) su2ChordDist (tiltDens B) (tiltDens B)
      (2 * k * Real.sqrt (qn (B - B))) :=
  hK B B hB hB hR hR

end Aperanton.KantorovichRowProbe02

#print axioms Aperanton.KantorovichRowProbe02.ka1
#print axioms Aperanton.KantorovichRowProbe02.ka2
#print axioms Aperanton.KantorovichRowProbe02.ka3
#print axioms Aperanton.KantorovichRowProbe02.ka4
