/-
  Known answers of the module DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D, against
  the library.
  KA1: the bound of the propagators times the bound of the second orders at the depth 2 over
  the side 3 is the number of the depth zero.
  KA2: the ceiling of the free operators at zero amplitude at the depth 2 over the side 3, the
  charged family without spin, the triple (1, 2, 3).
  KA3: the first unit defect between the radii at the depth 1 over the side 3, the charged
  family with spin, the triple (0, 0, 0), at the weight w1.
-/
import Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

set_option linter.style.header false

set_option autoImplicit false

/-! Known answers and the axioms of the statements. -/

namespace Aperanton.DefectBoundsBetweenTheRadiiProbe

open Matrix
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D
open Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

/-- KA1. The bound of the propagators times the bound of the second orders at the depth 2 over
the side 3 is the number of the depth zero. -/
theorem ka1 : kap 3 2 * eps 2 = omg 3 := kap_mul_eps 3 2

/-- KA2. The ceiling of the free operators at zero amplitude at the depth 2 over the side 3, the
charged family without spin, the triple `(1, 2, 3)`. -/
theorem ka2 : ‖(allG 3 true false (1, 2, 3) 2).map Jet2.c0‖ ≤ 16 :=
  norm_allG_c0_le 3 le_rfl true false (1, 2, 3) 2

/-- KA3. The first unit defect between the radii at the depth 1 over the side 3, the charged
family with spin, the triple `(0, 0, 0)`, at the weight `w1`. -/
theorem ka3 :
    jn (opLevelNorm (levelIdx 3)) w1 1 1
        (1 - freeProp (cG 3 true true (0, 0, 0) 1) * cG 3 true true (0, 0, 0) 1)
      ≤ jn (opLevelNorm (levelIdx 3)) w1 1 1
          (1 - freeProp (allG 3 true true (0, 0, 0) 1) * allG 3 true true (0, 0, 0) 1)
        + w1 ^ 2 * (2 * (omg 3 * 16)) :=
  jn_theta_cG_le 3 le_rfl true true (0, 0, 0)
    (fun J ↦ norm_allG_c0_le 3 le_rfl true true (0, 0, 0) J) 1

end Aperanton.DefectBoundsBetweenTheRadiiProbe

#print axioms Aperanton.DefectBoundsBetweenTheRadiiProbe.ka1
#print axioms Aperanton.DefectBoundsBetweenTheRadiiProbe.ka2
#print axioms Aperanton.DefectBoundsBetweenTheRadiiProbe.ka3
