/-
  Known answers of the module TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D.
  KA1: the fluctuation operator with a penalty that is a scalar times a product, on
  one-by-one integer matrices, with 12 = 3 (2 · 2).
  KA2: the product of the norms of the two maps of the tower at zero amplitude, at the side 3,
  the charged family, the triple (1, 2, 3).
  KA3: the response to a source at the side 2, the neutral family, the triple (0, 0, 0), the
  sharpness 3, for every fine operator of positive real form at zero amplitude.
-/
import Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
namespace Aperanton.TwoCentredStepsProbe

open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

/-- KA1. The fluctuation operator with a penalty that is a scalar times a product, on
one-by-one integer matrices, with `12 = 3 (2 · 2)`. -/
theorem ka1 (H P Pd T Td : Matrix (Fin 1) (Fin 1) ℤ) :
    H + Pd * ((12 : ℤ) • (Td * T)) * P
      = H + (3 : ℤ) • (((2 : ℤ) • (Pd * Td)) * ((2 : ℤ) • (T * P))) :=
  rung_conj H P Pd T Td (by norm_num)

/-- KA2. The product of the norms of the two maps of the tower at zero amplitude, at the side
3, the charged family, the triple `(1, 2, 3)`. -/
theorem ka2 :
    ‖(normQ 3 true 1 2 3).map Jet2.c0‖ * ‖(normQd 3 true 1 2 3).map Jet2.c0‖ ≤ 17 / 36 :=
  opNorm_normQ_c0_mul_normQd_c0_le 3 true 1 2 3

/-- KA3. The response to a source at the side 2, the neutral family, the triple `(0, 0, 0)`,
the sharpness 3, for every fine operator of positive real form at zero amplitude. -/
theorem ka3
    (H : Matrix ((Fin 4 × Fin (2 * 2)) × Fin 8) ((Fin 4 × Fin (2 * 2)) × Fin 8) (Jet2 ℂ))
    (hH : PosRe (H.map Jet2.c0)) :
    (penalty 2 3 - penalty 2 3 * centredP 2 false 0 0 0
        * (H + jetAdjoint (centredP 2 false 0 0 0) * penalty 2 3 * centredP 2 false 0 0 0)⁻¹
        * (jetAdjoint (centredP 2 false 0 0 0) * penalty 2 3))⁻¹
      = (penalty 2 3)⁻¹ + centredP 2 false 0 0 0 * H⁻¹ * jetAdjoint (centredP 2 false 0 0 0) :=
  (centred_step_of_posRe 2 false 0 0 0 (a := 3) (by norm_num) H hH).2.2.2

end Aperanton.TwoCentredStepsProbe

#print axioms Aperanton.TwoCentredStepsProbe.ka1
#print axioms Aperanton.TwoCentredStepsProbe.ka2
#print axioms Aperanton.TwoCentredStepsProbe.ka3
