/-
  A forged claim on the module DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D, against
  the library: the first unit defect between the radii is said to gain at most w1^2 (omg 3 16),
  half the proved term; the staked proof term is jn_theta_cG_le.  The kernel must refuse it with
  one error, a type mismatch.
-/
import Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

set_option linter.style.header false

set_option autoImplicit false

/-! A forged claim: the first unit defect between the radii is said to gain at most
`w1² (omg 3 · 16)`, half the proved term; the staked proof term is `jn_theta_cG_le`. -/

namespace Aperanton.DefectBoundsBetweenTheRadiiForged

open Matrix
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D
open Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

theorem forged :
    jn (opLevelNorm (levelIdx 3)) w1 1 1
        (1 - freeProp (cG 3 true true (0, 0, 0) 1) * cG 3 true true (0, 0, 0) 1)
      ≤ jn (opLevelNorm (levelIdx 3)) w1 1 1
          (1 - freeProp (allG 3 true true (0, 0, 0) 1) * allG 3 true true (0, 0, 0) 1)
        + w1 ^ 2 * (omg 3 * 16) :=
  jn_theta_cG_le 3 le_rfl true true (0, 0, 0)
    (fun J ↦ norm_allG_c0_le 3 le_rfl true true (0, 0, 0) J) 1

end Aperanton.DefectBoundsBetweenTheRadiiForged
