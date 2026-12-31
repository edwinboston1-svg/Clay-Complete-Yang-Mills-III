/-
  Known answers of the module TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D,
  against the library.
  KA1: the inverse of the two-by-two diagonal of the jets (1, 0, 3).
  KA2: the tower with the matrix penalty at the depth 2 over the side 3, the charged family,
  the triple (1, 2, 3), the sharpness 5 at every depth, for every fine operator.
  KA3: the fields of the maps between the radii at the depth 1 over the side 3, the neutral
  family, the triple (0, 0, 0), at the weight w1.
-/
import Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

set_option linter.style.header false

set_option autoImplicit false

/-! Known answers and the axioms of the statements. -/

namespace Aperanton.TowerWithTheMatrixPenaltyProbe

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

/-- KA1. The inverse of the two-by-two diagonal of the jets `(1, 0, 3)` is the diagonal of the
jets `(1, 0, −3)`. -/
theorem ka1 : (diagJet (fun _ : Fin 2 ↦ (3 : ℂ)))⁻¹ = diagJet (fun _ : Fin 2 ↦ (-3 : ℂ)) :=
  inv_diagJet _

/-- KA2. The tower with the matrix penalty at the depth 2 over the side 3, the charged family,
the triple `(1, 2, 3)`, the sharpness 5 at every depth, for every fine operator. -/
theorem ka2 (H : Matrix (levelIdx 3 2) (levelIdx 3 2) (Jet2 ℂ)) :
    vdescend (levelIdx 3) (allP 3 true (1, 2, 3)) (allPd 3 true (1, 2, 3)) (allT 3)
        (fun _ ↦ 5) 2 H
      = allT 3 0 * descend (levelIdx 3) (cQ 3 true (1, 2, 3)) (cQd 3 true (1, 2, 3))
          (fun _ ↦ 5) 2 ((allT 3 2)⁻¹ * H * (allT 3 2)⁻¹) * allT 3 0 :=
  centred_tower_eq_descend 3 true (1, 2, 3) (fun _ ↦ 5) 2 H

/-- KA3. The fields of the maps between the radii at the depth 1 over the side 3, the neutral
family, the triple `(0, 0, 0)`, at the weight `w1`. -/
theorem ka3 :
    jn (opLevelNorm (levelIdx 3)) w1 1 (1 + 1) (cQ 3 false (0, 0, 0) 1)
        * jn (opLevelNorm (levelIdx 3)) w1 (1 + 1) 1 (cQd 3 false (0, 0, 0) 1) ≤ 49 / 100 :=
  (jn_cQ_mul_jn_cQd_le w1_pos.le le_rfl 3 false (0, 0, 0) 1).1

end Aperanton.TowerWithTheMatrixPenaltyProbe

#print axioms Aperanton.TowerWithTheMatrixPenaltyProbe.ka1
#print axioms Aperanton.TowerWithTheMatrixPenaltyProbe.ka2
#print axioms Aperanton.TowerWithTheMatrixPenaltyProbe.ka3
