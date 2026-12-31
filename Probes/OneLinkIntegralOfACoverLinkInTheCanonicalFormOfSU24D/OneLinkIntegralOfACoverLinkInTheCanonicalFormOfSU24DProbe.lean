/-
  Known answers of root 1523,
  OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D.
  KA1: the character of a product is at most `2` in absolute value: `abs_pr_le` at the matrix of
       a member.
  KA2: with `D = ρ v' - ρ v`, `pr Dᴴ v' - pr Dᴴ v = 2 qn D`.
-/
import Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep

namespace Aperanton.KantorovichRowProbe03

/-- KA1. -/
theorem ka1 (h g : SU2Group) : |χ (h * g)| ≤ 2 := by
  have e := abs_pr_le (qShape_rho h) g
  rwa [pr_rho, qn_rho, Real.sqrt_one, mul_one] at e

/-- KA2. -/
theorem ka2 (v v' : SU2Group) :
    pr (su2FundRep.ρ v' - su2FundRep.ρ v)ᴴ v' - pr (su2FundRep.ρ v' - su2FundRep.ρ v)ᴴ v =
      2 * qn (su2FundRep.ρ v' - su2FundRep.ρ v) :=
  pr_conjTranspose_sub v v'

end Aperanton.KantorovichRowProbe03

#print axioms Aperanton.KantorovichRowProbe03.ka1
#print axioms Aperanton.KantorovichRowProbe03.ka2
