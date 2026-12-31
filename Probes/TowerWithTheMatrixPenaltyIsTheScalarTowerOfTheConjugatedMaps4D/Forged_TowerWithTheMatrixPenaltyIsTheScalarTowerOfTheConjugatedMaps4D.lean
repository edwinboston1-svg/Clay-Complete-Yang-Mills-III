/-
  A forged claim on the module TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D,
  against the library: the product of the weighted bounds of the maps between the radii is said
  to be at most 48/100; the staked proof term is the first part of jn_cQ_mul_jn_cQd_le.  The
  kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

set_option linter.style.header false

set_option autoImplicit false

/-! A forged claim: the product of the weighted bounds of the maps between the radii is said to
be at most `48/100`; the staked proof term is the first part of `jn_cQ_mul_jn_cQd_le`. -/

namespace Aperanton.TowerWithTheMatrixPenaltyForged

open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

theorem forged {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ w1) (M : ℕ) [NeZero M] (c : Bool) (T : Triple)
    (k : ℕ) :
    jn (opLevelNorm (levelIdx M)) t k (k + 1) (cQ M c T k)
        * jn (opLevelNorm (levelIdx M)) t (k + 1) k (cQd M c T k) ≤ 48 / 100 :=
  (jn_cQ_mul_jn_cQd_le ht ht1 M c T k).1

end Aperanton.TowerWithTheMatrixPenaltyForged
