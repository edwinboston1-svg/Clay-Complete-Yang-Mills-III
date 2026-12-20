/-
  Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
  The block step of the centred map on the one-loop instrument with the variable sharpness of
  root 1556: the two operators of the step have forms of positive real part at zero amplitude,
  the second-order coefficients of the eight determinants add to those of the two operators
  plus the correction of the radii, and the fluctuation operator has the floor
  min(1, a, 6/37) at zero amplitude.
-/
import Aperanton.VariableSharpnessOfTheStapledJet4D
import Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

set_option linter.style.header false

/-!
# The block step of the centred map with the variable sharpness

## What it binds
Root 1556's `positive_step` (for every map and every sharpness matrix whose value at zero
amplitude is `a · 1`), its sharpness matrix `penalty M a` (the constant `a` times the diagonal
matrix of the radius jets of the 192 paths of each coarse link), `penalty_c0`,
`penalty_logDet` and `correction`; root 1560's centred map `centredP`; root 1562's
`floor_rungOp_centredP`; root 1513's `posRe_blockDiagonal_vecOp_c0` and
`logDetJet2_blockDiagonal`; root 1247's `vecOp_det_c0_ne_zero`; root 1514's `jetAdjoint` and
`aliasTriple`; root 1262's `map_c0_constHom_smul`; root 1509's `map_c0_add`, `map_c0_mul`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step, item 4 of its next proofs: for an
invertible sharpness matrix `D`, `R = H + Q† D Q` and `S = D − D Q R⁻¹ Q† D`, the determinant
identity, with the subtraction of the second-order coefficient of `D` retained. Root 1556
holds the identity for every map (`telescope_variable_sharpness`, `positive_step`) and its
instance for the stapled map of root 1519 (`stapled_vector_step`). This module holds the
instance for the centred map of items 1 to 3 of that order, `centred_vector_step`, and the
floor of its fluctuation operator at zero amplitude, `floor_centred_variable_rung`: the number
that bounds the inverse of `R` at zero amplitude where the step is evaluated (item 5).

## What it proves
* `VC1` (`map_c0_centred_variable_rung`). At zero amplitude the fluctuation operator with the
  sharpness matrix `penalty M a` is the fluctuation operator with the constant sharpness `a`.
* `VC2` (`centred_vector_step`). THE BLOCK STEP OF THE CENTRED MAP WITH THE VARIABLE SHARPNESS:
  both operators of the step have forms of positive real part at zero amplitude, and
  `Σ_k logDetJet2 (B k) = logDetJet2 R + logDetJet2 S + correction M`.
* `VC3` (`floor_centred_variable_rung`). THE FLOOR `min(1, a, 6/37)` of the fluctuation
  operator at zero amplitude.

## From which hypotheses
`VC1`: none. `VC2`: `M ≥ 2`, `a > 0`. `VC3`: `M ≥ 2`, `a ≥ 0`.

## The constants at the values their hypotheses force
The floor is `6/37 = 0.162` at every `a ≥ 6/37`, and `a` below. The sharpness matrix has the
value `a · 1` at zero amplitude, no first order, and on each coarse link the second order
`−a/2` times the variance of the first phase coefficients of its 192 paths; the correction is
half the sum of those variances over the coarse links, the number of the stapled map.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D
open Aperanton.VariableSharpnessOfTheStapledJet4D

namespace Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D

/-! ## VC1. The fluctuation operator with the variable sharpness at zero amplitude -/

/-- `VC1` (`map_c0_centred_variable_rung`). At zero amplitude the fluctuation operator of the
centred block step with the sharpness matrix `penalty M a` of root 1556 is the fluctuation
operator with the constant sharpness `a`. -/
theorem map_c0_centred_variable_rung (M : ℕ) (c s : Bool) (n2 n3 n4 : ℕ) (a : ℝ) :
    ((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
            (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
            (aliasTriple M n2 n3 n4 k).2.2)
          + jetAdjoint (centredP M c n2 n3 n4) * penalty M a * centredP M c n2 n3 n4).map
        Jet2.c0
      = ((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
            (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
            (aliasTriple M n2 n3 n4 k).2.2)
          + constHom ((a : ℝ) : ℂ)
            • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4)).map Jet2.c0 := by
  rw [map_c0_add, map_c0_add, map_c0_mul, map_c0_mul, penalty_c0, map_c0_constHom_smul,
    map_c0_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-! ## VC2. The block step of the centred map with the variable sharpness -/

/-- `VC2` (`centred_vector_step`). THE BLOCK STEP OF THE CENTRED MAP WITH THE VARIABLE SHARPNESS:
with `B` the vector operators of the eight joined triples, `P` the centred map, `D` the
sharpness matrix of root 1556, `R = B + P† D P` and `S = D − D P R⁻¹ P† D`, the two operators
have forms of positive real part at zero amplitude, and the second-order coefficients of the
eight determinants add to those of `R` and `S` plus the correction of the radii. -/
theorem centred_vector_step (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a : ℝ}
    (ha : 0 < a) :
    let T := aliasTriple M n2 n3 n4
    let B := fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s (T k).1 (T k).2.1 (T k).2.2
    let P := centredP M c n2 n3 n4
    let D := penalty M a
    let R := Matrix.blockDiagonal B + jetAdjoint P * D * P
    let S := D - D * P * R⁻¹ * (jetAdjoint P * D)
    PosRe (R.map Jet2.c0) ∧ PosRe (S.map Jet2.c0) ∧
      ∑ k : Fin 8, logDetJet2 (B k) = logDetJet2 R + logDetJet2 S + (correction M : ℂ) := by
  intro T B P D R S
  have hN : 3 ≤ 2 * M := by omega
  have hH : PosRe ((Matrix.blockDiagonal B).map Jet2.c0) :=
    posRe_blockDiagonal_vecOp_c0 (2 * M) hN c s T
  obtain ⟨hr, hs, he⟩ := positive_step _ P D ha (penalty_c0 M a) hH
  refine ⟨hr, hs, ?_⟩
  rw [← logDetJet2_blockDiagonal B fun k ↦ vecOp_det_c0_ne_zero (2 * M) hN c s
    (T k).1 (T k).2.1 (T k).2.2, he, show logDetJet2 D = _ from penalty_logDet M ha,
    sub_neg_eq_add]

/-! ## VC3. The floor of the fluctuation operator with the variable sharpness -/

/-- `VC3` (`floor_centred_variable_rung`). THE FLOOR: at zero amplitude the fluctuation
operator of the centred block step with the variable sharpness has a form of real part at
least `min(1, a, 6/37)` times the squared length. -/
theorem floor_centred_variable_rung (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    min 1 (min a (6 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
              (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
              (aliasTriple M n2 n3 n4 k).2.2)
            + jetAdjoint (centredP M c n2 n3 n4) * penalty M a * centredP M c n2 n3 n4).map
          Jet2.c0) w := by
  rw [map_c0_centred_variable_rung]
  exact floor_rungOp_centredP M hM c s n2 n3 n4 ha w

end Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
