/-
  Known answers of root 1529,
  ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D.
  KA1: the coordinate is at most `1` in absolute value.
  KA2: the weighted class sum of the constant `1` is the class weight.
  KA3: the coordinate is odd under the reflection.
  KA4: the class weight is positive.
-/
import Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution (fold_cov_le)
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe09

/-- KA1. -/
theorem ka1 (g : SU2Group) : |sc g| ≤ 1 :=
  abs_sc_le g

/-- KA2. -/
theorem ka2 (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    cnum B₀ (fun _ ↦ (1 : ℝ)) g = cw B₀ g :=
  cnum_one g

/-- KA3. -/
theorem ka3 (g : SU2Group) : sc (reflNeg g) = -sc g :=
  sc_refl g

/-- KA4. -/
theorem ka4 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (g : SU2Group) : 0 < cw B₀ g :=
  cw_pos hB g

end Aperanton.KantorovichRowProbe09

#print axioms Aperanton.KantorovichRowProbe09.ka1
#print axioms Aperanton.KantorovichRowProbe09.ka2
#print axioms Aperanton.KantorovichRowProbe09.ka3
#print axioms Aperanton.KantorovichRowProbe09.ka4
