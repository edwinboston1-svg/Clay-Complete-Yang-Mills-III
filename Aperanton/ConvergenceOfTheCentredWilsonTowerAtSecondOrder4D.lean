/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllSecondHarmonicsOfTheAntiperiodicWilsonInstrument4D
import Aperanton.BlockDiagonalActionOfTheCentredWilsonReadingInFrequencySpace4D
import Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D
import Aperanton.LinearBoundForTheWilsonIntertwiningSymbolBetweenTwoFreeInverses4D
import Aperanton.MatrixProductsOnTheGraphOfAWilsonMomentumShift4D
import Aperanton.MomentumTranslationsCommuteWithTheWilsonAliasProjection4D
import Aperanton.OneAndTwoDifferencesOnTheFreeVectorPropagator4D
import Aperanton.ScalingAndDirectSumsOfTheActualWilsonPropagatorDefects4D
import Aperanton.UniformFirstAndSecondDispersionEstimatesForTheWilsonVertices4D

/-!
# Convergence at second order for the centered Wilson tower

We estimate the four free propagator errors in the weighted matrix norm on every
level of the antiperiodic instrument. The intertwining factor is four. At side N,
the unscaled errors through second order cost N, N², N³. The amplitude drops by
one half on refinement, so all three orders cost at most a constant times 2^j
at depth j. The free inverse errors on either side are uniformly bounded.

The proof works in frequency space. It keeps all sixteen children of a parent
and the five signed harmonic shifts, including their possible coincidences.
The resulting error in the second coefficient of the top log determinant is
O((35/36)^j) for scalar sharpness and O((49/50)^j) with the radius-dependent
matrix penalty. The rate applies at each fixed base and triple.
-/

namespace Aperanton.ConvergenceOfTheCentredWilsonTowerAtSecondOrder4D

open Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
open scoped Matrix.Norms.L2Operator
open Matrix hiding scalar
open Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D
open Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D
open Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D
open Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
open Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D
open Aperanton.SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D
open Aperanton.BlockDiagonalActionOfTheCentredWilsonReadingInFrequencySpace4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.OneAndTwoDifferencesOnTheFreeVectorPropagator4D
open Aperanton.TheCentredFourierMultiplierGainsTheParentDifference4D
open Aperanton.LinearBoundForTheWilsonIntertwiningSymbolBetweenTwoFreeInverses4D
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
open Aperanton.AllSecondHarmonicsOfTheAntiperiodicWilsonInstrument4D
open Aperanton.MatrixProductsOnTheGraphOfAWilsonMomentumShift4D
open Aperanton.MomentumTranslationsCommuteWithTheWilsonAliasProjection4D
open Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D
open Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D
open Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D
open Aperanton.FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D
open Aperanton.UniformFirstAndSecondDispersionEstimatesForTheWilsonVertices4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.ScalingAndDirectSumsOfTheActualWilsonPropagatorDefects4D
open Aperanton.UniformWeightedContractionOfTheActualCentredWilsonReadings4D

set_option autoImplicit false
noncomputable section

/-!
## Unequal Fourier normalizations

Direct and adjoint readings in the unnormalized waves differ
by a factor of two. Transfer an arbitrary operator estimate
from the local matrices to the original chain coordinates.
-/

section
section
variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ]
  {U : Matrix ι ι ℂ} {V : Matrix κ σ ℂ} {A : Matrix ι κ ℂ} {X : Matrix ι σ ℂ}
  {n m : ℂ}

theorem unequal_adjoint (hn : n ≠ 0) (hu : Uᴴ * U = m • (1 : Matrix ι ι ℂ))
    (hv : V * Vᴴ = n • (1 : Matrix κ κ ℂ)) (h : A * V = U * X) :
    Aᴴ * U = V * ((m / n) • Xᴴ) := by
  have e := congrArg (fun T ↦ V * Tᴴ * U) h
  change V * (A * V)ᴴ * U = V * (U * X)ᴴ * U at e
  rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc V, hv, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_assoc V Xᴴ,
    Matrix.mul_assoc (V * Xᴴ), hu, Matrix.mul_smul, Matrix.mul_one] at e
  apply smul_right_injective _ hn
  change n • (Aᴴ * U) = n • (V * ((m / n) • Xᴴ))
  rw [e, Matrix.mul_smul, smul_smul, show n * (m / n) = m by field_simp]

theorem unequal_norm [DecidableEq σ] (hn : n ≠ 0) (hm : ‖m‖ ≤ ‖n‖)
    (hu : Uᴴ * U = m • (1 : Matrix ι ι ℂ)) (hv : V * Vᴴ = n • (1 : Matrix κ κ ℂ))
    (h : A * V = U * X) :
    ‖A‖ ≤ ‖X‖ := by
  have hu' : ‖U‖ * ‖U‖ ≤ ‖n‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le).trans hm
  have hv' : ‖Vᴴ‖ * ‖Vᴴ‖ ≤ ‖n‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, hv, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le
  have hprod : ‖U‖ * ‖Vᴴ‖ ≤ ‖n‖ := by nlinarith [sq_nonneg (‖U‖ - ‖Vᴴ‖)]
  have he : U * X * Vᴴ = n • A := by
    rw [← h, Matrix.mul_assoc, hv, Matrix.mul_smul, Matrix.mul_one]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  calc
    ‖n‖ * ‖A‖ = ‖U * X * Vᴴ‖ := by rw [he, norm_smul]
    _ ≤ ‖U * X‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖U‖ * ‖X‖ * ‖Vᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖U‖ * ‖Vᴴ‖ * ‖X‖ := by ring
    _ ≤ ‖n‖ * ‖X‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
end

variable {M : ℕ} [NeZero M]

theorem block_adjoint (c : Bool) (n₂ n₃ n₄ : ℕ) :
    (normQd M c n₂ n₃ n₄).map Jet2.c0 * wave 4 M =
      childWaves M * ((1 / 2 : ℂ) • (blockDiagonal (localBlock M n₂ n₃ n₄))ᴴ) := by
  rw [normQd_c0]
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have e := unequal_adjoint (n := ((2 * M : ℕ) : ℂ))
    (Nat.cast_ne_zero.mpr (NeZero.ne _)) (wave_sq 4 M (NeZero.pos _))
    (child_waves_reverse M) (block_action c n₂ n₃ n₄)
  rwa [show (M : ℂ) / ((2 * M : ℕ) : ℂ) = 1 / 2 by push_cast; field_simp] at e

theorem transfer_blocks {A : Matrix (Idx M) (Fine M) ℂ}
    {X : Fin M → Matrix (Fin 4) Column ℂ}
    (h : A * childWaves M = wave 4 M * blockDiagonal X)
    {B : ℝ} (hb : 0 ≤ B) (hx : ∀ q, ‖X q‖ ≤ B) : ‖A‖ ≤ B := by
  have hm : ‖(M : ℂ)‖ ≤ ‖((2 * M : ℕ) : ℂ)‖ := by
    simp only [Complex.norm_natCast]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  exact (unequal_norm (Nat.cast_ne_zero.mpr (NeZero.ne _)) hm (wave_sq 4 M (NeZero.pos _))
    (child_waves_reverse M) h).trans (norm_alias_sum X hb hx)

end

/-!
## The fine propagator on the regrouped waves

There is one inverse energy for every transverse alias and
each longitudinal bit. The parent frequency labels the outer
blocks, with the polarizations of all sixteen children inside.
-/

section
def fineOp (M : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  blockDiagonal fun k : Fin 8 ↦
    let T := aliasTriple M n₂ n₃ n₄ k
    vecOp (complexPhases (2 * M)) (2 * M) c s T.1 T.2.1 T.2.2

def fineInverse (M : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  ((fineOp M c s n₂ n₃ n₄).map Jet2.c0)⁻¹

def childValue (M n₂ n₃ n₄ : ℕ) (j : Column × Fin M) :=
  (energy (phases M n₂ n₃ n₄ j.2 j.1.2) : ℂ)⁻¹

theorem regroup_multiplier {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U A : Matrix ι ι ℂ} {d : ι → ℂ}
    (e : κ ≃ ι) (h : A * U = U * diagonal d) :
    A * U.submatrix id e = U.submatrix id e * diagonal (d ∘ e) := by
  ext i j
  rw [mul_diagonal]
  have he := congrArg (fun X : Matrix ι ι ℂ ↦ X i (e j)) h
  change (A * U) i (e j) = (U * diagonal d) i (e j) at he
  rw [Matrix.mul_apply, mul_diagonal] at he
  exact he

theorem children_inverse (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    fineInverse M c s n₂ n₃ n₄ * childWaves M =
      childWaves M * diagonal (childValue M n₂ n₃ n₄) := by
  have hN : 3 ≤ 2 * M := by omega
  let T := aliasTriple M n₂ n₃ n₄
  let D := fun k : Fin 8 ↦ invSymbol 4 (2 * M) (T k).1 (T k).2.1 (T k).2.2
  let d := fun j : Fine M ↦ D j.2 j.1
  have he : fineInverse M c s n₂ n₃ n₄ * waves M = waves M * diagonal d := by
    unfold fineInverse fineOp waves
    rw [map_c0_blockDiagonal, inv_blockDiagonal _ (fun k ↦
      isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero (2 * M) hN c s _ _ _)),
      ← blockDiagonal_mul]
    have hd : diagonal d = blockDiagonal fun k ↦ diagonal (D k) :=
      (blockDiagonal_diagonal D).symm
    rw [hd, ← blockDiagonal_mul]
    apply congrArg blockDiagonal
    exact funext fun k ↦ vector_inverse (2 * M) hN c s (T k).1 (T k).2.1 (T k).2.2
  have hd : childValue M n₂ n₃ n₄ = d ∘ regroup M := by
    funext j
    unfold childValue phases childPhase
    simp only [odd_energy]
    rfl
  rw [hd]
  exact regroup_multiplier (regroup M) he

end

/-!
## The free intertwining estimate

On a parent fibre the inverse difference equals the single
symbol defect. The estimate costs one power of the side even
at the bottom of the antiperiodic spectrum.
-/

section
theorem fixed_size_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hm : Fintype.card m ≤ 64) (hn : Fintype.card n ≤ 64) (ha : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ 64 * C := by
  refine opNorm_of_rows_columns _ (by positivity) (fun i ↦ ?_) (fun j ↦ ?_)
  · refine (sum_le_sum (fun j _ ↦ ha i j)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc
  · refine (sum_le_sum (fun i _ ↦ ha i j)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc

def defectBlock (M n₂ n₃ n₄ : ℕ) (q : Fin M) : Matrix (Fin 4) Column ℂ :=
  Matrix.of fun μ j ↦ singleDefect (energy (phases M n₂ n₃ n₄ q j.2))
    (dispersion M n₂ n₃ n₄ q.val) (localBlock M n₂ n₃ n₄ q μ j)

theorem block_defect_bound {M : ℕ} [NeZero M] (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    ‖defectBlock M n₂ n₃ n₄ q‖ ≤ 64 * (defectConstant * M) := by
  have h := defect_constant_nn
  apply fixed_size_bound _ (by positivity) (by simp) (by simp [Column, Children])
  intro μ j
  exact symbol_linear (child_phase_norm n₂ n₃ n₄ _ _) (NeZero.pos M)
    n₂ n₃ n₄ q.val (fibre_parent n₂ n₃ n₄ q j.2) μ j.1

theorem inverse_rule {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ℂ) :
    v * (a : ℂ)⁻¹ - 4 * ((b : ℂ)⁻¹ * v) = singleDefect a b v := by
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  unfold singleDefect
  field_simp

theorem defect_blocks {M : ℕ} [NeZero M] (n₂ n₃ n₄ : ℕ) :
    let X := blockDiagonal (localBlock M n₂ n₃ n₄)
    X * diagonal (childValue M n₂ n₃ n₄) -
      (4 : ℂ) • (diagonal (invSymbol 4 M n₂ n₃ n₄) * X) =
        blockDiagonal (defectBlock M n₂ n₃ n₄) := by
  intro X
  ext ⟨μ, q⟩ ⟨j, p⟩
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul]
  simp only [X, blockDiagonal_apply]
  by_cases e : q = p
  · subst p
    simp only [↓reduceIte, defectBlock, of_apply,
      childValue, invSymbol, phases, childPhase, odd_energy]
    exact inverse_rule (lamReal_pos _ (NeZero.pos (2 * M)) _ _ _ _)
      (lamReal_pos _ (NeZero.pos M) _ _ _ _) _
  · simp [e]

def inverseDefect (M : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  let Q := (normQ M c n₂ n₃ n₄).map Jet2.c0
  Q * fineInverse M c s n₂ n₃ n₄ - (4 : ℂ) • (vectorK M c s n₂ n₃ n₄ * Q)

theorem inverse_defect_linear (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    ‖inverseDefect M c s n₂ n₃ n₄‖ ≤ 64 * (defectConstant * M) := by
  let : NeZero M := ⟨by omega⟩
  have hc := defect_constant_nn
  refine transfer_blocks (X := defectBlock M n₂ n₃ n₄) ?_
    (by positivity) (block_defect_bound n₂ n₃ n₄)
  unfold inverseDefect
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    children_inverse M hM, ← Matrix.mul_assoc, block_action,
    Matrix.mul_assoc (vectorK _ _ _ _ _ _), block_action,
    ← Matrix.mul_assoc (vectorK _ _ _ _ _ _), show vectorK M c s n₂ n₃ n₄ * wave 4 M =
      wave 4 M * diagonal (invSymbol 4 M n₂ n₃ n₄) from vector_inverse M hM c s n₂ n₃ n₄,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_sub,
    defect_blocks]

end

/-!
## Cancellation of the constant part of the Gram defect

On each parent fibre the normalized averaging term has Gram
matrix exactly one half of the identity. The remainder costs
one parent difference in operator norm.
-/

section
def averageEntry (M n₂ n₃ n₄ : ℕ) (q : Fin M) (p : Children) :=
  ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * cellAverage (phases M n₂ n₃ n₄ q p)

def averageBlock (M n₂ n₃ n₄ : ℕ) (q : Fin M) : Matrix (Fin 4) Column ℂ :=
  Matrix.of fun μ j ↦ averageEntry M n₂ n₃ n₄ q j.2 * unitPol j.1 μ

variable {M : ℕ} [NeZero M]

theorem half_mass (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    (∑ p, averageEntry M n₂ n₃ n₄ q p * star (averageEntry M n₂ n₃ n₄ q p)) = 1 / 2 := by
  have hn : (∑ p : Children, ‖averageEntry M n₂ n₃ n₄ q p‖ ^ 2) = 1 / 2 := by
    simp only [averageEntry, phases, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    rw [← Finset.mul_sum, fibre_average_mass]
    norm_num
  simp only [Complex.star_def, Complex.mul_conj']
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hn
  push_cast at h
  exact h

theorem half_gram (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    let P := averageBlock M n₂ n₃ n₄ q
    P * Pᴴ = (1 / 2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro P
  ext μ ν
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : μ = ν
  · subst ν
    simpa [P, averageBlock, unitPol] using half_mass n₂ n₃ n₄ q
  · simp [P, averageBlock, unitPol, h, Ne.symm h]

theorem average_norm (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    ‖averageBlock M n₂ n₃ n₄ q‖ ≤ 1 := by
  let P := averageBlock M n₂ n₃ n₄ q
  have h : ‖Pᴴ‖ * ‖Pᴴ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose,
      show P * Pᴴ = (1 / 2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) from half_gram n₂ n₃ n₄ q,
      norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le).trans (by norm_num)
  rw [Matrix.l2_opNorm_conjTranspose] at h
  change ‖P‖ ≤ 1
  nlinarith

def rowError : ℝ := 64 * (‖((Real.sqrt 8 : ℝ) : ℂ)⁻¹‖ * rowBudget)

theorem row_error_nn : 0 ≤ rowError := by
  have h := row_budget_nn
  unfold rowError
  positivity

theorem average_error (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    ‖localBlock M n₂ n₃ n₄ q - averageBlock M n₂ n₃ n₄ q‖ ≤
      rowError * Real.sqrt (dispersion M n₂ n₃ n₄ q.val) := by
  have hr := row_budget_nn
  rw [rowError, mul_assoc]
  apply fixed_size_bound _ (by positivity) (by simp) (by simp [Column, Children])
  intro μ j
  have h := symbol_remainder (z := phases M n₂ n₃ n₄ q j.2)
    (child_phase_norm n₂ n₃ n₄ _ _) μ j.1
  rw [show (fun i ↦ phases M n₂ n₃ n₄ q j.2 i ^ 2) = oddTuple M n₂ n₃ n₄ q.val from
    fibre_parent n₂ n₃ n₄ q j.2, odd_energy] at h
  rw [Matrix.sub_apply, localBlock, averageBlock, of_apply, of_apply,
    normalizedSymbol, averageEntry, mul_assoc, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end

/-!
## The Gram defect with one parent propagator

Compare the full Gram matrix to the pure average on the same
fibre. Each surviving term contains a parent difference.
-/

section
theorem gram_difference {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P X : Matrix ι κ ℂ) :
    ‖X * Xᴴ - P * Pᴴ‖ ≤ ‖X - P‖ * (‖X‖ + ‖P‖) := by
  have he : X * Xᴴ - P * Pᴴ = (X - P) * Xᴴ + P * (X - P)ᴴ := by
    rw [Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul _ _)
    (Matrix.l2_opNorm_mul _ _)).trans_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  ring

def gramCost := 2 * rowError * (4 * rowError + 2)

theorem gram_cost_nn : 0 ≤ gramCost := by
  have h := row_error_nn
  unfold gramCost
  positivity

def defectGram (M n₂ n₃ n₄ : ℕ) (q : Fin M) :=
  let X := localBlock M n₂ n₃ n₄ q
  (2 : ℂ) • (X * Xᴴ) - 1

variable {M : ℕ} [NeZero M]

theorem gram_root (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    ‖defectGram M n₂ n₃ n₄ q‖ ≤ gramCost * Real.sqrt (dispersion M n₂ n₃ n₄ q.val) := by
  let X := localBlock M n₂ n₃ n₄ q
  let P := averageBlock M n₂ n₃ n₄ q
  let r := Real.sqrt (dispersion M n₂ n₃ n₄ q.val)
  have hR := row_error_nn
  have hr : r ≤ 4 := by
    unfold r
    rw [← odd_energy]
    apply energy_ceiling
    intro i
    fin_cases i <;> exact phase_unit _ _
  have hP : ‖P‖ ≤ 1 := average_norm n₂ n₃ n₄ q
  have he : ‖X - P‖ ≤ rowError * r := average_error n₂ n₃ n₄ q
  have hX : ‖X‖ + ‖P‖ ≤ 4 * rowError + 2 := by
    linarith [norm_le_norm_sub_add X P, mul_le_mul_of_nonneg_left hr hR]
  have hg : defectGram M n₂ n₃ n₄ q = (2 : ℂ) • (X * Xᴴ - P * Pᴴ) := by
    rw [smul_sub, show P * Pᴴ = (1 / 2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      from half_gram n₂ n₃ n₄ q, smul_smul]
    norm_num [defectGram, X]
  rw [hg, norm_smul, Complex.norm_ofNat]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left ((gram_difference P X).trans
    (mul_le_mul he hX (by positivity) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold gramCost r
  ring

def gramWithInverse (M n₂ n₃ n₄ : ℕ) (q : Fin M) :=
  (dispersion M n₂ n₃ n₄ q.val : ℂ)⁻¹ • defectGram M n₂ n₃ n₄ q

theorem gram_inverse_linear (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    ‖gramWithInverse M n₂ n₃ n₄ q‖ ≤ gramCost * M := by
  have hm := NeZero.pos M
  have hm' : 0 < (M : ℝ) := by positivity
  let b := dispersion M n₂ n₃ n₄ q.val
  have hb : 0 < b := lamReal_pos M hm _ _ _ _
  have h := dispersion_floor M hm n₂ n₃ n₄ q.val
  have hs : 4 ≤ Real.sqrt b * M :=
    (div_le_iff₀ hm').mp ((Real.le_sqrt (by positivity) hb.le).mpr h)
  rw [gramWithInverse, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  refine (inv_mul_le_iff₀ hb).mpr ((gram_root n₂ n₃ n₄ q).trans ?_)
  calc
    _ = gramCost * Real.sqrt b * 1 := by rw [mul_one]
    _ ≤ gramCost * Real.sqrt b * (Real.sqrt b * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg gram_cost_nn (Real.sqrt_nonneg _))
    _ = b * (gramCost * M) := by
      rw [show gramCost * Real.sqrt b * (Real.sqrt b * M) =
        Real.sqrt b ^ 2 * (gramCost * M) by ring, Real.sq_sqrt hb.le]

end

/-!
## Two zero-background bounds in the operator norm of the tower

Assemble the direct sums and undo the unnormalized transforms.
The coefficients here are the zeroth components of the two jet
expressions used by the convergence theorem.
-/

section
variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem gram_blocks (n₂ n₃ n₄ : ℕ) :
    let X := blockDiagonal (localBlock M n₂ n₃ n₄)
    diagonal (invSymbol 4 M n₂ n₃ n₄) * ((2 : ℂ) • (X * Xᴴ) - 1) =
      blockDiagonal (gramWithInverse M n₂ n₃ n₄) := by
  intro X
  have he : (2 : ℂ) • (X * Xᴴ) - 1 = blockDiagonal (defectGram M n₂ n₃ n₄) := by
    unfold X
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_smul,
      ← blockDiagonal_one (o := Fin M) (m := Fin 4), ← blockDiagonal_sub]
    rfl
  rw [he]
  ext ⟨μ, q⟩ ⟨ν, p⟩
  rw [diagonal_mul, blockDiagonal_apply, blockDiagonal_apply]
  by_cases e : q = p
  · simp only [e, ↓reduceIte, invSymbol, gramWithInverse, Matrix.smul_apply, smul_eq_mul]
  · simp [e]

theorem gram_action (c : Bool) (n₂ n₃ n₄ : ℕ) :
    let Q := (normQ M c n₂ n₃ n₄).map Jet2.c0
    let D := (normQd M c n₂ n₃ n₄).map Jet2.c0
    let X := blockDiagonal (localBlock M n₂ n₃ n₄)
    ((4 : ℂ) • (Q * D) - 1) * wave 4 M =
      wave 4 M * ((2 : ℂ) • (X * Xᴴ) - 1) := by
  intro Q D X
  have hQ : Q * childWaves M = wave 4 M * X := block_action c n₂ n₃ n₄
  have hD : D * wave 4 M = childWaves M * ((1 / 2 : ℂ) • Xᴴ) := block_adjoint c n₂ n₃ n₄
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hD,
    ← Matrix.mul_assoc, hQ, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_smul, show (4 : ℂ) * (1 / 2) = 2 by norm_num]

def firstDefect (M : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  let G := vecOp (complexPhases M) M c s n₂ n₃ n₄
  freeProp G * (constHom (4 : ℂ) • (normQ M c n₂ n₃ n₄ * normQd M c n₂ n₃ n₄) - 1)

def secondDefect (M : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  let G := vecOp (complexPhases M) M c s n₂ n₃ n₄
  let Q := normQ M c n₂ n₃ n₄
  let H := fineOp M c s n₂ n₃ n₄
  freeProp G * (G * Q - constHom (4 : ℂ) • (Q * H)) * freeProp H

theorem first_defect_c0 (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    ‖(firstDefect M c s n₂ n₃ n₄).map Jet2.c0‖ ≤ gramCost * M := by
  let : NeZero M := ⟨by omega⟩
  have h := wave_sq 4 M (NeZero.pos _)
  have hn : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have g := gram_cost_nn
  refine (unequal_norm hn le_rfl h (wave_reverse hn h) (X :=
    blockDiagonal (gramWithInverse M n₂ n₃ n₄)) ?_).trans
      (norm_alias_sum _ (by positivity) (gram_inverse_linear n₂ n₃ n₄))
  simp only [firstDefect, map_c0_mul, map_c0_sub, map_c0_constHom_smul, map_c0_one,
    map_c0_freeProp]
  rw [Matrix.mul_assoc, gram_action, ← Matrix.mul_assoc, vector_inverse M hM,
    Matrix.mul_assoc, gram_blocks]

theorem second_defect_c0 (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    ‖(secondDefect M c s n₂ n₃ n₄).map Jet2.c0‖ ≤ 64 * (defectConstant * M) := by
  have hg := isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero M hM c s n₂ n₃ n₄)
  have hh : IsUnit ((fineOp M c s n₂ n₃ n₄).map Jet2.c0).det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero_of_posRe
      (posRe_blockDiagonal_vecOp_c0 (2 * M) (by omega) c s (aliasTriple M n₂ n₃ n₄)))
  simp only [secondDefect, map_c0_mul, map_c0_sub, map_c0_constHom_smul, map_c0_freeProp]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg,
    Matrix.one_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hh, Matrix.mul_one]
  exact inverse_defect_linear M hM c s n₂ n₃ n₄

end

/-!
## Full Fourier matrices of the first two Wilson coefficients

The first coefficient has two signed translations. The second has the stationary term and
the two translations by two. On a short side these terms still add with multiplicity.
-/

section
variable {N : ℕ} [NeZero N]

def modeTerms (N : ℕ) (c s : Bool) (u v w : ℕ) :=
  vecTerms (complexPhases N) c s (oddPhase N u) (oddPhase N v) (oddPhase N w)

def modeBlock (N : ℕ) (c s : Bool) (u v w : ℕ) (neg : Bool) (k q p : ℕ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦
    let D := complexPhases N
    let g := fun a b ↦ symK D (modeTerms N c s u v w a b) q (unitPol μ) p (unitPol ν)
    if k = 1 then (g 1 0).c1 + twist N neg * (g 0 1).c1
    else channel D g (twist N neg) (decide (k = 0))

def modeBand (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :=
  singleBand (move N neg k) (fun p ↦
    modeBlock N c s u v w neg k (move N neg k p).val p.val)

theorem modeBand_apply (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) (i j : Idx N) :
    modeBand N c s u v w neg k i j =
      if i.2 = move N neg k j.2 then
        modeBlock N c s u v w neg k i.2.val j.2.val i.1 j.1 else 0 := by
  unfold modeBand singleBand
  rw [Matrix.of_apply]
  split
  · rename_i h
    rw [h]
  · rfl

theorem first_bands (c s : Bool) (u v w : ℕ) :
    (vecOp (complexPhases N) N c s u v w).map Jet2.c1 * wave 4 N =
      wave 4 N * (modeBand N c s u v w false 1 + modeBand N c s u v w true 1) := by
  have hn := NeZero.pos N
  have L := complexPhases_law N hn
  apply symbol_action (Nat.cast_ne_zero.mpr hn.ne') (wave_sq 4 N hn)
  unfold wave
  rw [← planeUs_eq_conjTranspose]
  refine Matrix.ext fun i j ↦ ?_
  have h := L.pair_pw_c1 hn (by decide : 0 < 4) (modeTerms N c s u v w)
    (vecTerms_isQuad _ _ _ _ _ _) i.2.val j.2.val (unitPol i.1) (unitPol j.1)
  rw [planeUs_mul_mul_planeU_apply _ _ _ _ Jet2.sum_c1 (fun a b m ↦ by simp),
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, modeBand_apply, modeBand_apply]
  refine h.trans (congrArg ((N : ℂ) * ·) ?_)
  rw [vtx1_eq_dn_add_up]
  simp only [match_pos, match_neg, ite_mul, zero_mul, one_mul]
  rfl

theorem second_bands (c s : Bool) (u v w : ℕ) :
    (vecOp (complexPhases N) N c s u v w).map Jet2.c2 * wave 4 N =
      wave 4 N * (modeBand N c s u v w false 0 + modeBand N c s u v w false 2 +
        modeBand N c s u v w true 2) := by
  have hn := NeZero.pos N
  have L := complexPhases_law N hn
  apply symbol_action (Nat.cast_ne_zero.mpr hn.ne') (wave_sq 4 N hn)
  unfold wave
  rw [← planeUs_eq_conjTranspose]
  refine Matrix.ext fun i j ↦ ?_
  have h := pair_second L hn (by decide : 0 < 4) (modeTerms N c s u v w)
    i.2.val j.2.val (unitPol i.1) (unitPol j.1) (vecTerms_isQuad _ _ _ _ _ _ _ _ _ _)
  have hm : j.2.val % N = i.2.val % N ↔ i.2 = move N false 0 j.2 := by
    rw [move_zero, Nat.mod_eq_of_lt j.2.isLt, Nat.mod_eq_of_lt i.2.isLt, Fin.ext_iff, eq_comm]
  rw [planeUs_mul_mul_planeU_apply _ _ _ _ Jet2.sum_c2 (fun a b m ↦ by simp),
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.add_apply, modeBand_apply,
    modeBand_apply, modeBand_apply]
  refine h.trans (congrArg ((N : ℂ) * ·) ?_)
  simp only [channels, hm, match_pos, match_neg]
  rfl

end

/-!
## The transfer phase is small on the scale of either adjacent mode

The antiperiodic gap in each coordinate controls the twist even at the lowest frequency.
The estimates include translations through the end of the finite interval.
-/

section
def freqSize (N u v w p : ℕ) := Real.sqrt (dispersion N u v w p)

variable {N : ℕ} [NeZero N]

theorem size_floor (u v w p : ℕ) : 4 / (N : ℝ) ≤ freqSize N u v w p := by
  have hd := dispersion_floor N (NeZero.pos N) u v w p
  exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hd)).mpr hd

theorem size_pos (u v w p : ℕ) : 0 < freqSize N u v w p :=
  lt_of_lt_of_le (div_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos N))) (size_floor u v w p)

theorem size_chord (N u v w p : ℕ) (i : Fin 4) :
    ‖oddTuple N u v w p i - 1‖ ≤ freqSize N u v w p := by
  rw [norm_sub_rev, freqSize, ← odd_energy]
  exact chord_le_root _ i

theorem size_cancel (u v w p : ℕ) :
    ‖(dispersion N u v w p : ℂ)⁻¹‖ * freqSize N u v w p ^ 2 = 1 := by
  have hd := (sq_pos_of_pos (show 0 < 4 / (N : ℝ) from
    div_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos N)))).trans_le
    (dispersion_floor N (NeZero.pos N) u v w p)
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le, freqSize, Real.sq_sqrt hd.le,
    inv_mul_cancel₀ hd.ne']

theorem size_inverse (u v w p : ℕ) :
    ‖(dispersion N u v w p : ℂ)⁻¹‖ * freqSize N u v w p ≤ (N : ℝ) / 4 := by
  apply le_of_mul_le_mul_right _ (size_pos (N := N) u v w p)
  rw [mul_assoc, ← sq, size_cancel]
  have hh := size_floor (N := N) u v w p
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [div_le_iff₀ hn] at hh
  linarith

theorem twist_unit (N : ℕ) (neg : Bool) : ‖twist N neg‖ = 1 := by
  cases neg <;> simp [twist, phase_unit]

theorem twist_distance (neg : Bool) : ‖twist N neg - 1‖ ≤ 16 / (N : ℝ) := by
  let x : ℂ := Real.pi * Complex.I * 2 / (N : ℂ)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hx : 2 * ‖x‖ ≤ 16 / (N : ℝ) := by
    simp only [x, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, Complex.norm_ofNat, Complex.norm_natCast, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith [Real.pi_lt_four]
  have hp : ‖(complexPhases N).e 2 - 1‖ ≤ 16 / (N : ℝ) := by
    by_cases h : ‖x‖ ≤ 1
    · have he : (complexPhases N).e 2 = Complex.exp x := by
        simp [x, complexPhases]
      rw [he]
      exact (Complex.norm_exp_sub_one_le h).trans hx
    · refine (norm_sub_le _ _).trans ?_
      rw [phase_unit, norm_one]
      linarith
  cases neg
  · exact hp
  · change ‖star ((complexPhases N).e 2) - 1‖ ≤ _
    rw [← (show star (1 : ℂ) = 1 from star_one _), ← star_sub, norm_star]
    exact hp

theorem shift_distance (neg : Bool) {k : ℕ} (hk : k ≤ 2) (p : Fin N) (u v w j : ℕ) :
    ‖oddPhase N (move N neg k p).val - oddPhase N p.val‖ ≤ 8 * freqSize N u v w j := by
  rw [move_phase, ← mul_sub_one, norm_mul, oddPhase, phase_unit, one_mul, norm_sub_rev]
  refine (chord_power _ (twist_unit N neg) k).trans ?_
  rw [norm_sub_rev]
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  refine (mul_le_mul hk' (twist_distance neg) (norm_nonneg _) (by norm_num)).trans ?_
  rw [show 2 * (16 / (N : ℝ)) = 8 * (4 / (N : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (size_floor u v w j) (by norm_num)

end

/-!
## Uniform estimates on the actual Wilson momentum bands

Each shifted pair and its three unchanged transverse frequencies determine a tuple
of six unit phases. The radius can be measured at either end of the band.
-/

section
theorem first_value (N : ℕ) (c s : Bool) (u v w : ℕ) (neg : Bool) (q p : ℕ)
    (μ ν : Fin 4) :
    modeBlock N c s u v w neg 1 q p μ ν =
      vOne c s μ ν (momentumPoint N u v w q p (twist N neg)) := by
  rw [vOne, eval_first, value_symbol, value_symbol]
  rfl

theorem second_value (N : ℕ) (c s : Bool) (u v w : ℕ) (neg : Bool)
    {k : ℕ} (hk : k ≠ 1) (q p : ℕ) (μ ν : Fin 4) :
    modeBlock N c s u v w neg k q p μ ν =
      vTwo c s μ ν (decide (k = 0)) (momentumPoint N u v w q p (twist N neg)) := by
  rw [vTwo, eval_second, value_symbol, value_symbol, value_symbol]
  simp only [modeBlock, of_apply, hk, ↓reduceIte]
  rfl

theorem four_norm (A : Matrix (Fin 4) (Fin 4) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ μ ν, ‖A μ ν‖ ≤ C) : ‖A‖ ≤ 4 * C := by
  apply opNorm_of_rows_columns A (by positivity)
  · intro μ
    simpa using sum_le_sum (s := univ) (fun ν _ ↦ h μ ν)
  · intro ν
    simpa using sum_le_sum (s := univ) (fun μ _ ↦ h μ ν)

variable {N : ℕ} [NeZero N]

theorem band_closed (u v w : ℕ) (neg : Bool) {k : ℕ} (hk : k ≤ 2) (p j : Fin N)
    (hj : j = p ∨ j = move N neg k p) :
    ClosedAt (momentumPoint N u v w (move N neg k p).val p.val (twist N neg))
      (9 * freqSize N u v w j.val) := by
  let q := move N neg k p
  let r := freqSize N u v w j.val
  have hr : 0 < r := size_pos _ _ _ _
  have h₁ : ‖oddPhase N j.val - 1‖ ≤ r := size_chord N u v w j.val 0
  have h₂ : ‖oddPhase N q.val - oddPhase N p.val‖ ≤ 8 * r :=
    shift_distance neg hk p u v w j.val
  have ha : ‖oddPhase N q.val - 1‖ ≤ 9 * r ∧ ‖oddPhase N p.val - 1‖ ≤ 9 * r := by
    rcases hj with h | h
    · rw [h] at h₁
      refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (oddPhase N p.val) _).trans ?_, by linarith⟩
      linarith
    · change j = q at h
      rw [h] at h₁
      refine ⟨by linarith, (norm_sub_le_norm_sub_add_norm_sub _ (oddPhase N q.val) _).trans ?_⟩
      rw [norm_sub_rev (oddPhase N p.val)]
      linarith
  have hc (i : Fin 4) : ‖oddTuple N u v w j.val i - 1‖ ≤ 9 * r :=
    (size_chord N u v w j.val i).trans (show r ≤ 9 * r by linarith)
  have hd : ‖twist N neg - 1‖ ≤ 9 * r := by
    refine (twist_distance neg).trans ?_
    have he : 4 / (N : ℝ) ≤ r := size_floor u v w j.val
    rw [show 16 / (N : ℝ) = 4 * (4 / (N : ℝ)) by ring]
    linarith
  refine ⟨mul_nonneg (by norm_num) hr.le, ?_⟩
  intro i
  fin_cases i
  · exact ⟨(phase_unit _ _).le, ha.1⟩
  · exact ⟨(phase_unit _ _).le, ha.2⟩
  · exact ⟨(phase_unit _ _).le, hc 1⟩
  · exact ⟨(phase_unit _ _).le, hc 2⟩
  · exact ⟨(phase_unit _ _).le, hc 3⟩
  · exact ⟨(twist_unit N neg).le, hd⟩

theorem first_matrix :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (p j : Fin L), j = p ∨ j = move L neg 1 p →
      ‖modeBlock L c s u v w neg 1 (move L neg 1 p).val p.val‖ ≤
        C * freqSize L u v w j.val := by
  obtain ⟨B, hB, h⟩ := first_estimates
  refine ⟨36 * B, by positivity, ?_⟩
  intro L _ c s u v w neg p j hj
  rw [show 36 * B * freqSize L u v w j.val = 4 * (B * (9 * freqSize L u v w j.val)) by ring]
  apply four_norm _ (mul_nonneg hB (mul_nonneg (by norm_num) (size_pos _ _ _ _).le))
  intro μ ν
  rw [first_value]
  exact (h c s μ ν _ _ (band_closed u v w neg (by decide : 1 ≤ 2) p j hj)).1

theorem second_matrix :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (c s : Bool) (u v w : ℕ) (neg : Bool)
      (k : ℕ), k ≤ 2 → k ≠ 1 → ∀ p : Fin L,
      ‖modeBlock L c s u v w neg k (move L neg k p).val p.val‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := second_estimates
  refine ⟨4 * B, by positivity, ?_⟩
  intro L _ c s u v w neg k hk h1 p
  apply four_norm _ hB
  intro μ ν
  rw [second_value _ _ _ _ _ _ _ h1]
  exact (h c s _ μ ν _ _ (band_closed u v w neg hk p p (.inl rfl))).1

end

/-!
## The linear vertex absorbs one pole on either side of the product

The two shifts are estimated independently, even when their graphs overlap.
-/

section
variable {N : ℕ} [NeZero N]

def pole (N u v w : ℕ) (p : Fin N) := (dispersion N u v w p.val : ℂ)⁻¹

theorem inv_band (N u v w : ℕ) :
    diagonal (invSymbol 4 N u v w) =
      singleBand id (fun p ↦ pole N u v w p • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
  diagonal_band (m := Fin 4) (pole N u v w)

theorem wave_decreases {A X : Matrix (Idx N) (Idx N) ℂ}
    (h : A * wave 4 N = wave 4 N * X) : ‖A‖ ≤ ‖X‖ := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hu := wave_sq 4 N (NeZero.pos N)
  exact unequal_norm hn le_rfl hu (wave_reverse hn hu) h

theorem pole_mul (u v w : ℕ) (p : Fin N) (A : Matrix (Fin 4) (Fin 4) ℂ)
    {C : ℝ} (hc : 0 ≤ C) (h : ‖A‖ ≤ C * freqSize N u v w p.val) :
    ‖pole N u v w p • A‖ ≤ C * ((N : ℝ) / 4) := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (size_inverse u v w p.val) hc

theorem pole_products (u v w : ℕ) (σ : Fin N ≃ Fin N)
    (A : Fin N → Matrix (Fin 4) (Fin 4) ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ p j, j = p ∨ j = σ p → ‖A p‖ ≤ C * freqSize N u v w j.val) :
    ‖diagonal (invSymbol 4 N u v w) * singleBand σ A‖ ≤ C * ((N : ℝ) / 4) ∧
    ‖singleBand σ A * diagonal (invSymbol 4 N u v w)‖ ≤ C * ((N : ℝ) / 4) := by
  rw [inv_band, band_mul, band_mul]
  constructor
  · simp only [Function.id_comp, Matrix.smul_mul, Matrix.one_mul]
    exact band_norm σ _ (by positivity) fun p ↦ pole_mul u v w (σ p) _ hc (h p _ (.inr rfl))
  · simp only [Function.comp_id, id_eq, Matrix.mul_smul, Matrix.mul_one]
    exact band_norm σ _ (by positivity) fun p ↦ pole_mul u v w p _ hc (h p _ (.inl rfl))

theorem linear_products :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (c s : Bool) (u v w : ℕ),
      let A := (vecOp (complexPhases L) L c s u v w).map Jet2.c1
      let K := vectorK L c s u v w
      ‖K * A‖ ≤ C * L ∧ ‖A * K‖ ≤ C * L := by
  obtain ⟨B, hb, h⟩ := first_matrix
  refine ⟨B / 2, by positivity, ?_⟩
  intro L _ hL c s u v w
  let A := (vecOp (complexPhases L) L c s u v w).map Jet2.c1
  let K := vectorK L c s u v w
  let D := diagonal (invSymbol 4 L u v w)
  let Z := fun neg ↦ modeBand L c s u v w neg 1
  let U := wave 4 L
  have hK : K * U = U * D := vector_inverse L hL c s u v w
  have hA : A * U = U * (Z false + Z true) := first_bands c s u v w
  have hz (neg : Bool) :
      ‖D * Z neg‖ ≤ B * ((L : ℝ) / 4) ∧ ‖Z neg * D‖ ≤ B * ((L : ℝ) / 4) :=
    pole_products u v w (move L neg 1) _ hb (h L c s u v w neg)
  have he : B * ((L : ℝ) / 4) + B * ((L : ℝ) / 4) = B / 2 * L := by ring
  constructor
  · have e : K * A * U = U * (D * (Z false + Z true)) := by
      rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hK, Matrix.mul_assoc]
    refine (wave_decreases e).trans ?_
    rw [Matrix.mul_add]
    exact (norm_add_le _ _).trans ((add_le_add (hz false).1 (hz true).1).trans_eq he)
  · have e : A * K * U = U * ((Z false + Z true) * D) := by
      rw [Matrix.mul_assoc, hK, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
    refine (wave_decreases e).trans ?_
    rw [Matrix.add_mul]
    exact (norm_add_le _ _).trans ((add_le_add (hz false).2 (hz true).2).trans_eq he)

end

/-!
## Uniform size of the quadratic coefficient and its products with a free inverse
-/

section
theorem quadratic_vertex :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ),
      ‖(vecOp (complexPhases N) N c s u v w).map Jet2.c2‖ ≤ C := by
  obtain ⟨B, hb, h⟩ := second_matrix
  refine ⟨B + B + B, by positivity, ?_⟩
  intro N _ c s u v w
  have hz (neg : Bool) (k : ℕ) (hk : k ≤ 2) (hk' : k ≠ 1) :
      ‖modeBand N c s u v w neg k‖ ≤ B := by
    unfold modeBand
    exact band_norm (move N neg k) _ hb (h N c s u v w neg k hk hk')
  refine (wave_decreases (second_bands (N := N) c s u v w)).trans ?_
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hz false 0 (by decide) (by decide))
      (hz false 2 le_rfl (by decide)))) (hz true 2 le_rfl (by decide)))

theorem free_norm (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (u v w : ℕ) :
    ‖vectorK N c s u v w‖ ≤ ((N : ℝ) / 4) ^ 2 := by
  have hn : 0 < N := by omega
  exact multiplier_norm (Nat.cast_ne_zero.mpr hn.ne') (wave_sq 4 N hn)
    (vector_inverse N hN c s u v w) (sq_nonneg _)
    fun j ↦ reciprocal_dispersion N hn u v w j.2.val

theorem quadratic_products :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 3 ≤ N → ∀ (c s : Bool) (u v w : ℕ),
      let A := (vecOp (complexPhases N) N c s u v w).map Jet2.c2
      let K := vectorK N c s u v w
      ‖K * A‖ ≤ C * (N : ℝ) ^ 2 ∧ ‖A * K‖ ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨B, hb, h⟩ := quadratic_vertex
  refine ⟨B / 16, by positivity, ?_⟩
  intro N hN c s u v w
  let : NeZero N := ⟨by omega⟩
  have ha := h N c s u v w
  have hk := free_norm N hN c s u v w
  constructor
  · exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hk ha (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring))
  · exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul ha hk (norm_nonneg _) hb).trans_eq (by ring))

end

/-!
## Exact cancellation of side powers in the two positive orders

The first-order factor is the reciprocal side ratio. Its square acts on the
second order. A common factor in all three estimates passes through unchanged.
-/

section
theorem amplitude_side (M j : ℕ) :
    levelAmplitude j * (levelSide M j : ℝ) = M := by
  rw [level_side_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, levelAmplitude,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]

theorem collect_growth (A : o → Matrix m n (Jet2 ℂ)) (M j : ℕ)
    {t B C D L : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L)
    (h0 : ∀ k, ‖(A k).map Jet2.c0‖ ≤ B * L)
    (h1 : ∀ k, ‖(A k).map Jet2.c1‖ ≤ C * levelSide M j * L)
    (h2 : ∀ k, ‖(A k).map Jet2.c2‖ ≤ D * (levelSide M j : ℝ) ^ 2 * L) :
    coefficientNorm t (collect (levelAmplitude j) A) ≤
      (B + t * (C * M) + t ^ 2 * (D * (M : ℝ) ^ 2)) * L := by
  have ha := (level_range j).1.le
  rw [collect, amplitude_norm _ ha, coefficientNorm]
  have e₀ := alias_coefficient_bound A Jet2.c0 rfl (mul_nonneg hb hl) h0
  have e₁ := alias_coefficient_bound A Jet2.c1 rfl (by positivity :
    0 ≤ C * levelSide M j * L) h1
  have e₂ := alias_coefficient_bound A Jet2.c2 rfl (by positivity :
    0 ≤ D * (levelSide M j : ℝ) ^ 2 * L) h2
  refine (add_le_add (add_le_add e₀ (mul_le_mul_of_nonneg_left e₁ (mul_nonneg ht ha)))
    (mul_le_mul_of_nonneg_left e₂ (sq_nonneg _))).trans_eq ?_
  calc
    _ = (B + t * (C * (levelAmplitude j * levelSide M j)) +
        t ^ 2 * (D * (levelAmplitude j * levelSide M j) ^ 2)) * L := by ring
    _ = _ := by rw [amplitude_side]

theorem collect_linear_growth (A : o → Matrix m n (Jet2 ℂ)) (M j : ℕ)
    {t B C D : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h0 : ∀ k, ‖(A k).map Jet2.c0‖ ≤ B * levelSide M j)
    (h1 : ∀ k, ‖(A k).map Jet2.c1‖ ≤ C * (levelSide M j : ℝ) ^ 2)
    (h2 : ∀ k, ‖(A k).map Jet2.c2‖ ≤ D * (levelSide M j : ℝ) ^ 3) :
    coefficientNorm t (collect (levelAmplitude j) A) ≤
      ((B + t * (C * M) + t ^ 2 * (D * (M : ℝ) ^ 2)) * M) * 2 ^ j := by
  refine (collect_growth A M j ht hb hc hd (Nat.cast_nonneg _) h0 ?_ ?_).trans_eq ?_
  · intro k
    exact (h1 k).trans_eq (by ring)
  · intro k
    exact (h2 k).trans_eq (by ring)
  · rw [level_side_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

end

/-!
## The two uniform errors for the free inverse on the vector tower

The same constants work at every base side, including the first admissible side three.
The dependence on the base side and the jet weight stays explicit.
-/

section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem right_linear (A : Matrix n n (Jet2 ℂ)) :
    (1 - A * freeProp A).map Jet2.c1 = -(A.map Jet2.c1 * (A.map Jet2.c0)⁻¹) := by
  rw [Matrix.map_sub Jet2.c1 Jet2.sub_c1, map_c1_one, map_c1_mul, map_c0_freeProp,
    map_c1_freeProp, Matrix.mul_zero, zero_add, zero_sub]

theorem right_quadratic (A : Matrix n n (Jet2 ℂ)) :
    (1 - A * freeProp A).map Jet2.c2 = -(A.map Jet2.c2 * (A.map Jet2.c0)⁻¹) := by
  rw [Matrix.map_sub Jet2.c2 Jet2.sub_c2, map_c2_one, map_c2_mul, map_c0_freeProp,
    map_c1_freeProp, map_c2_freeProp, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add,
    zero_sub]

theorem tower_inverse_errors :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ M : ℕ, 3 ≤ M →
      ∀ (t : ℝ), 0 ≤ t → ∀ (c s : Bool) (T : Triple) (j : ℕ),
        let G := allG M c s T j
        let ν := opLevelNorm (levelIdx M)
        let θ := t * (C * M) + t ^ 2 * (D * (M : ℝ) ^ 2)
        jn ν t j j (1 - freeProp G * G) ≤ θ ∧
        jn ν t j j (1 - G * freeProp G) ≤ θ := by
  obtain ⟨C, hc, hC⟩ := linear_products
  obtain ⟨D, hd, hD⟩ := quadratic_products
  refine ⟨C, D, hc, hd, ?_⟩
  intro M hM t ht c s T j
  let : NeZero M := ⟨by omega⟩
  let N := levelSide M j
  let P := wordTriple M T j
  let A := fun w ↦ oneG N c s (P w)
  let θ := t * (C * M) + t ^ 2 * (D * (M : ℝ) ^ 2)
  have hn : 3 ≤ N := hM.trans (level_side_ge M j)
  have hu (w : Word j) : det ((A w).map Jet2.c0) ≠ 0 :=
    vecOp_det_c0_ne_zero N hn c s (P w).1 (P w).2.1 (P w).2.2
  have h₁ (w : Word j) := hC N hn c s (P w).1 (P w).2.1 (P w).2.2
  have h₂ (w : Word j) := hD N hn c s (P w).1 (P w).2.1 (P w).2.2
  let Z := collect (levelAmplitude j) A
  change coefficientNorm t (1 - freeProp Z * Z) ≤ θ ∧ coefficientNorm t (1 - Z * freeProp Z) ≤ θ
  unfold Z
  rw [collect_left _ A hu, collect_right _ A hu]
  have e : (0 + t * (C * M) + t ^ 2 * (D * (M : ℝ) ^ 2)) * 1 = θ := by
    rw [zero_add, mul_one]
  constructor
  · refine (collect_growth _ M j ht le_rfl hc hd zero_le_one ?_ ?_ ?_).trans_eq e
    · intro w
      rw [map_c0_one_sub_freeProp_mul _ (hu w), norm_zero, zero_mul]
    · intro w
      rw [map_c1_one_sub_freeProp_mul, norm_neg, mul_one]
      exact (h₁ w).1
    · intro w
      rw [map_c2_one_sub_freeProp_mul, norm_neg, mul_one]
      exact (h₂ w).1
  · refine (collect_growth _ M j ht le_rfl hc hd zero_le_one ?_ ?_ ?_).trans_eq e
    · intro w
      rw [map_c0_one_sub_mul_freeProp _ (hu w), norm_zero, zero_mul]
    · intro w
      rw [right_linear, norm_neg, mul_one]
      exact (h₁ w).2
    · intro w
      rw [right_quadratic, norm_neg, mul_one]
      exact (h₂ w).2

end

/-!
## Both positive orders of the normalized reading Gram defect

At first order there are two products of coefficients. At second order there are
three, including the product of both linear terms.
-/

section
variable {m n : Type*}

theorem scale_first (z : ℂ) (A : Matrix m n (Jet2 ℂ)) :
    (constHom z • A).map Jet2.c1 = z • A.map Jet2.c1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp [smul_eq_mul]

theorem scale_second (z : ℂ) (A : Matrix m n (Jet2 ℂ)) :
    (constHom z • A).map Jet2.c2 = z • A.map Jet2.c2 := by
  refine Matrix.ext fun i j ↦ ?_
  simp [smul_eq_mul]

theorem left_free_first [Fintype m] [DecidableEq m] (G : Matrix m m (Jet2 ℂ))
    (A : Matrix m n (Jet2 ℂ)) :
    (freeProp G * A).map Jet2.c1 = (G.map Jet2.c0)⁻¹ * A.map Jet2.c1 := by
  rw [map_c1_mul, map_c0_freeProp, map_c1_freeProp, Matrix.zero_mul, add_zero]

theorem left_free_second [Fintype m] [DecidableEq m] (G : Matrix m m (Jet2 ℂ))
    (A : Matrix m n (Jet2 ℂ)) :
    (freeProp G * A).map Jet2.c2 = (G.map Jet2.c0)⁻¹ * A.map Jet2.c2 := by
  rw [map_c2_mul, map_c0_freeProp, map_c1_freeProp, map_c2_freeProp, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, add_zero]

theorem right_free_first [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ))
    (A : Matrix m n (Jet2 ℂ)) :
    (A * freeProp G).map Jet2.c1 = A.map Jet2.c1 * (G.map Jet2.c0)⁻¹ := by
  rw [map_c1_mul, map_c0_freeProp, map_c1_freeProp, Matrix.mul_zero, zero_add]

theorem right_free_second [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ))
    (A : Matrix m n (Jet2 ℂ)) :
    (A * freeProp G).map Jet2.c2 = A.map Jet2.c2 * (G.map Jet2.c0)⁻¹ := by
  rw [map_c2_mul, map_c0_freeProp, map_c1_freeProp, map_c2_freeProp, Matrix.mul_zero,
    Matrix.mul_zero, zero_add, zero_add]

theorem product_cost [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℂ} {B : Matrix n m ℂ}
    (ha : ‖A‖ ≤ matrixCost) (hb : ‖B‖ ≤ matrixCost) :
    ‖A * B‖ ≤ matrixCost ^ 2 := by
  rw [sq]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) matrix_cost_nonneg)

theorem gram_positive_orders (M : ℕ) (c : Bool) (u v w : ℕ) :
    let Q := normQ M c u v w
    let D := normQd M c u v w
    let A := constHom (4 : ℂ) • (Q * D) - 1
    ‖A.map Jet2.c1‖ ≤ 8 * matrixCost ^ 2 ∧ ‖A.map Jet2.c2‖ ≤ 12 * matrixCost ^ 2 := by
  have h₀ := coefficient_pair_bound M c u v w Jet2.c0 fun z ↦ (size_coeff z).1
  have h₁ := coefficient_pair_bound M c u v w Jet2.c1 fun z ↦ (size_coeff z).2.1
  have h₂ := coefficient_pair_bound M c u v w Jet2.c2 fun z ↦ (size_coeff z).2.2
  dsimp only
  constructor
  · rw [Matrix.map_sub Jet2.c1 Jet2.sub_c1, map_c1_one, sub_zero, scale_first, map_c1_mul,
      norm_smul, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (product_cost h₀.1 h₁.2) (product_cost h₁.1 h₀.2))) (by norm_num)).trans_eq ?_
    ring
  · rw [Matrix.map_sub Jet2.c2 Jet2.sub_c2, map_c2_one, sub_zero, scale_second, map_c2_mul,
      norm_smul, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (product_cost h₀.1 h₂.2) (product_cost h₁.1 h₁.2)))
      (product_cost h₂.1 h₀.2))) (by norm_num)).trans_eq ?_
    ring

end

/-!
## Linear growth of the full Gram defect on the vector levels

The inverse carries two powers of the side at positive orders. The free term uses
the cancellation of the normalized folded Gram matrix instead.
-/

section
theorem gram_positive_free (N : ℕ) (hn : 3 ≤ N) (c s : Bool) (u v w : ℕ) :
    let A := firstDefect N c s u v w
    ‖A.map Jet2.c1‖ ≤ matrixCost ^ 2 * (N : ℝ) ^ 2 ∧
    ‖A.map Jet2.c2‖ ≤ matrixCost ^ 2 * (N : ℝ) ^ 3 := by
  have hi : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 := free_norm N hn c s u v w
  have hg := gram_positive_orders N c u v w
  dsimp only [firstDefect]
  constructor
  · rw [left_free_first]
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h0 hg.1 (norm_nonneg _) (sq_nonneg _)).trans ?_)
    nlinarith [mul_nonneg (sq_nonneg matrixCost) (sq_nonneg (N : ℝ))]
  · rw [left_free_second]
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h0 hg.2 (norm_nonneg _) (sq_nonneg _)).trans ?_)
    have he := mul_le_mul_of_nonneg_left hi
      (mul_nonneg (sq_nonneg matrixCost) (sq_nonneg (N : ℝ)))
    nlinarith [mul_nonneg (sq_nonneg matrixCost) (sq_nonneg (N : ℝ))]

theorem level_gram (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    let N := levelSide M j
    let P := wordTriple M T j
    allQ M c T j * allQd M c T j =
      collect (levelAmplitude j) (fun w ↦ oneQ N c (P w) * oneQd N c (P w)) := by
  dsimp only [allQ, allQd, collect]
  rw [← amplitude_mul, submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id,
    ← blockDiagonal_mul]

theorem level_first_defect (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple) (j : ℕ) :
    let N := levelSide M j
    let P := wordTriple M T j
    freeProp (allG M c s T j) * (constHom (4 : ℂ) • (allQ M c T j * allQd M c T j) - 1) =
      collect (levelAmplitude j)
        (fun w ↦ firstDefect N c s (P w).1 (P w).2.1 (P w).2.2) := by
  intro N P
  let A := fun w ↦ oneG N c s (P w)
  have hu (w) : det ((A w).map Jet2.c0) ≠ 0 :=
    vecOp_det_c0_ne_zero N (hm.trans (level_side_ge M j)) c s _ _ _
  rw [level_gram, collect_scale, collect_one (levelAmplitude j), collect_sub,
    show allG M c s T j = collect (levelAmplitude j) A from rfl, collect_free _ A hu,
    collect_mul]
  rfl

theorem tower_first_defect (M : ℕ) (hm : 3 ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (c s : Bool) (T : Triple) (j : ℕ) :
    let α := (gramCost + t * (matrixCost ^ 2 * M) +
      t ^ 2 * (matrixCost ^ 2 * (M : ℝ) ^ 2)) * M
    jn (opLevelNorm (levelIdx M)) t j j
      (freeProp (allG M c s T j) * (constHom (4 : ℂ) •
        (allQ M c T j * allQd M c T j) - 1)) ≤ α * 2 ^ j := by
  intro α
  rw [level_first_defect M hm]
  have hn := hm.trans (level_side_ge M j)
  let P := wordTriple M T j
  have h (w) := gram_positive_free _ hn c s (P w).1 (P w).2.1 (P w).2.2
  exact collect_linear_growth _ M j ht gram_cost_nn (sq_nonneg matrixCost) (sq_nonneg matrixCost)
    (fun w ↦ first_defect_c0 _ hn c s (P w).1 (P w).2.1 (P w).2.2)
    (fun w ↦ (h w).1) (fun w ↦ (h w).2)

end

/-!
## The scalar part of the normalized symbol

The scalar is the same at the two ends of a shifted pair. This allows the scalar
to commute through the vertex before either error is estimated.
-/

section
def cornerFunction : Entry (Fin 4) :=
  scalar (1 / 8) * ∏ i : Fin 4, (1 + coordinate i)

theorem corner_at (z : Fin 4 → ℂ) :
    atPoint z cornerFunction = cellAverage z := by
  rw [cornerFunction, map_mul, map_prod, corner_factor]
  simp only [map_add, map_one]
  rfl

theorem corner_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 4 → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖cellAverage z - 2‖ ≤ C * Real.sqrt (energy z) := by
  obtain ⟨C, hc, h⟩ := evaluation_bounds cornerFunction
  refine ⟨C, hc, ?_⟩
  intro z hz
  have hr : ClosedAt z (Real.sqrt (energy z)) := by
    refine ⟨Real.sqrt_nonneg _, fun i ↦ ⟨(hz i).le, ?_⟩⟩
    rw [norm_sub_rev]
    exact chord_le_root z i
  have he : cellAverage (1 : Fin 4 → ℂ) = 2 := by
    rw [corner_factor]
    norm_num
  have hi := (h _ _ hr).first
  rwa [corner_at, corner_at, he] at hi

theorem doubled_root {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    Real.sqrt (energy (fun i ↦ z i ^ 2)) ≤ 2 * Real.sqrt (energy z) := by
  have h := (dispersion_defect z hz).2.1
  have he : energy (fun i ↦ z i ^ 2) ≤ 4 * energy z := sub_nonneg.mp h
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]
  norm_num

def scalarReading : ℂ := ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * 2

theorem reading_variation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 4 → ℂ, (∀ i, ‖z i‖ = 1) → ∀ μ ν : Fin 4,
      ‖normalizedSymbol z μ ν - scalarReading * unitPol ν μ‖ ≤
        C * Real.sqrt (energy z) := by
  obtain ⟨B, hb, h⟩ := corner_lipschitz
  have h0 := row_budget_nn
  refine ⟨‖((Real.sqrt 8 : ℝ) : ℂ)⁻¹‖ * (2 * rowBudget + B), by positivity, ?_⟩
  intro z hz μ ν
  have hu : ‖(unitPol ν μ : ℂ)‖ ≤ 1 := by unfold unitPol; split <;> simp
  have hd : ‖cellAverage z * unitPol ν μ - 2 * (unitPol ν μ : ℂ)‖ ≤
      B * Real.sqrt (energy z) := by
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (h z hz)
  rw [normalizedSymbol, scalarReading, mul_assoc _ 2, ← mul_sub, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cellAverage z * unitPol ν μ) _).trans ?_
  exact (add_le_add ((symbol_remainder hz μ ν).trans
    (mul_le_mul_of_nonneg_right (doubled_root hz) h0)) hd).trans_eq (by ring)

end

/-!
## Exact folding of the two ends of a signed momentum band

No choice of representatives of the shifted frequency enters the statement.
-/

section
variable {M : ℕ} [NeZero M]

theorem rebuild_index (p : Fin (2 * M)) (k : Fin 8) :
    fineIndex (parentFreq p) ((finProdFinEquiv.symm p).1, k) = p := by
  change finProdFinEquiv (finProdFinEquiv.symm p) = p
  exact Equiv.apply_symm_apply _ _

theorem fold_tuple (u v w : ℕ) (p : Fin (2 * M)) (k : Fin 8) :
    (fun i ↦ childPhase M u v w p.val k i ^ 2) =
      oddTuple M u v w (parentFreq p).val := by
  have h := fibre_parent u v w (parentFreq p) ((finProdFinEquiv.symm p).1, k)
  rwa [rebuild_index] at h

theorem twist_square (M : ℕ) (neg : Bool) :
    twist (2 * M) neg ^ 2 = twist M neg := by
  cases neg
  · exact phase_double M 2
  · change (star ((complexPhases (2 * M)).e 2)) ^ 2 = star ((complexPhases M).e 2)
    rw [← star_pow, phase_double]

def transferPoint (M u v w : ℕ) [NeZero M] (neg : Bool) (k : ℕ) (p : Fin M) :=
  momentumPoint M u v w (move M neg k p).val p.val (twist M neg)

theorem transfer_square (u v w : ℕ) (neg : Bool) (k : ℕ) (p : Fin (2 * M)) (b : Fin 8) :
    let T := aliasTriple M u v w b
    (fun i ↦ transferPoint (2 * M) T.1 T.2.1 T.2.2 neg k p i ^ 2) =
      transferPoint M u v w neg k (parentFreq p) := by
  intro T
  have h := fold_tuple u v w p b
  have h' := fold_tuple u v w (move (2 * M) neg k p) b
  rw [move_parent] at h'
  funext i
  fin_cases i
  · exact congrFun h' 0
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact twist_square M neg

end

/-!
## The first and second Wilson vertices at the two physical scales

The estimates are uniform over the eight transverse aliases and both signed shifts.
The first subtraction has a factor two and the second has factor one.
-/

section
def sourceMode (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ)
    (neg : Bool) (k : ℕ) (p : Fin N) :=
  modeBlock N c s u v w neg k (move N neg k p).val p.val

def branchSize (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8) :=
  let T := aliasTriple M u v w b
  freqSize (2 * M) T.1 T.2.1 T.2.2 p.val

def branchMode (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
    (neg : Bool) (k : ℕ) (p : Fin (2 * M)) (b : Fin 8) :=
  let T := aliasTriple M u v w b
  sourceMode (2 * M) c s T.1 T.2.1 T.2.2 neg k p

theorem first_mode_at (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ) (neg : Bool)
    (p : Fin N) (μ ν : Fin 4) :
    sourceMode N c s u v w neg 1 p μ ν = vOne c s μ ν (transferPoint N u v w neg 1 p) :=
  first_value _ _ _ _ _ _ _ _ _ _ _

theorem second_mode_at (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ) (neg : Bool)
    {k : ℕ} (hk : k ≠ 1) (p : Fin N) (μ ν : Fin 4) :
    sourceMode N c s u v w neg k p μ ν =
      vTwo c s μ ν (decide (k = 0)) (transferPoint N u v w neg k p) :=
  second_value _ _ _ _ _ _ _ hk _ _ _ _

theorem first_doubling :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (p : Fin (2 * M)) (b : Fin 8),
    ‖sourceMode M c s u v w neg 1 (parentFreq p) -
      (2 : ℂ) • branchMode M c s u v w neg 1 p b‖ ≤ C * branchSize M u v w p b ^ 2 := by
  obtain ⟨B, hb, h⟩ := first_estimates
  refine ⟨324 * B, by positivity, ?_⟩
  intro M _ c s u v w neg p b
  let T := aliasTriple M u v w b
  let x := transferPoint (2 * M) T.1 T.2.1 T.2.2 neg 1 p
  let r := branchSize M u v w p b
  have hr : 0 < r := size_pos (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hx : ClosedAt x (9 * r) :=
    band_closed T.1 T.2.1 T.2.2 neg (by decide : 1 ≤ 2) p p (.inl rfl)
  have he : (fun i ↦ x i ^ 2) = transferPoint M u v w neg 1 (parentFreq p) :=
    transfer_square u v w neg 1 p b
  rw [show 324 * B * branchSize M u v w p b ^ 2 = 4 * (B * (9 * r) ^ 2) by unfold r; ring]
  apply four_norm _ (by positivity)
  intro μ ν
  have hv := (h c s μ ν x _ hx).2
  rw [he] at hv
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, first_mode_at]
  unfold branchMode
  rw [first_mode_at]
  exact hv

theorem second_doubling :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (k : ℕ), k ≤ 2 → k ≠ 1 → ∀ (p : Fin (2 * M)) (b : Fin 8),
    ‖sourceMode M c s u v w neg k (parentFreq p) -
      branchMode M c s u v w neg k p b‖ ≤ C * branchSize M u v w p b := by
  obtain ⟨B, hb, h⟩ := second_estimates
  refine ⟨108 * B, by positivity, ?_⟩
  intro M _ c s u v w neg k hk hk' p b
  let T := aliasTriple M u v w b
  let x := transferPoint (2 * M) T.1 T.2.1 T.2.2 neg k p
  let r := branchSize M u v w p b
  have hr : 0 < r := size_pos (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hx : ClosedAt x (9 * r) :=
    band_closed T.1 T.2.1 T.2.2 neg hk p p (.inl rfl)
  have he : (fun i ↦ x i ^ 2) = transferPoint M u v w neg k (parentFreq p) :=
    transfer_square u v w neg k p b
  rw [show 108 * B * branchSize M u v w p b = 4 * (3 * B * (9 * r)) by unfold r; ring]
  apply four_norm _ (by positivity)
  intro μ ν
  have hv := (h c s (decide (k = 0)) μ ν x _ hx).2
  rw [he] at hv
  rw [Matrix.sub_apply, second_mode_at _ _ _ _ _ _ _ hk']
  unfold branchMode
  rw [second_mode_at _ _ _ _ _ _ _ hk']
  exact hv

end

/-!
## The same scalar at the two shifted reading matrices

A norm estimate at just the input would leave the second reading in the commutator
uncontrolled. Bound the two remainders by the same input radius.
-/

section
def branchRead (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (normalizedSymbol (childPhase M u v w p.val b))

theorem shifted_size {N : ℕ} [NeZero N] (u v w : ℕ) (neg : Bool)
    {k : ℕ} (hk : k ≤ 2) (p : Fin N) :
    freqSize N u v w (move N neg k p).val ≤ 18 * freqSize N u v w p.val := by
  let r := freqSize N u v w p.val
  let z := oddTuple N u v w (move N neg k p).val
  have hr : 0 < r := size_pos _ _ _ _
  have h := (band_closed u v w neg hk p p (.inl rfl)).2
  have ha (i) : ‖z i - 1‖ ≤ 9 * r := by
    fin_cases i
    · exact (h 0).2
    · exact (h 2).2
    · exact (h 3).2
    · exact (h 4).2
  have hs (i) : Complex.normSq (1 - z i) ≤ (9 * r) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
  rw [freqSize, ← odd_energy, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) hr.le, ?_⟩
  refine (sum_le_sum (s := Finset.univ) fun i _ ↦ hs i).trans_eq ?_
  change ∑ _ : Fin 4, (9 * r) ^ 2 = (18 * r) ^ 2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem branch_radius (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8) :
    Real.sqrt (energy (childPhase M u v w p.val b)) = branchSize M u v w p b := by
  simp only [childPhase, branchSize, freqSize, odd_energy]

theorem branch_unit (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8) :
    ∀ i, ‖childPhase M u v w p.val b i‖ = 1 := by
  intro i
  fin_cases i <;> exact phase_unit _ _

theorem reading_first_order :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8),
    ‖branchRead M u v w p b - scalarReading • (1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ≤
      C * branchSize M u v w p b := by
  obtain ⟨B, hb, h⟩ := reading_variation
  refine ⟨4 * B, by positivity, ?_⟩
  intro M u v w p b
  rw [← branch_radius, mul_assoc]
  apply four_norm _ (by positivity)
  intro μ ν
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, branchRead,
    Matrix.of_apply]
  exact h _ (branch_unit M u v w p b) μ ν

theorem reading_pair :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (u v w : ℕ) (neg : Bool) (k : ℕ),
    k ≤ 2 → ∀ (p : Fin (2 * M)) (b : Fin 8),
      let S := scalarReading • (1 : Matrix (Fin 4) (Fin 4) ℂ)
      let X := branchRead M u v w p b
      let Y := branchRead M u v w (move (2 * M) neg k p) b
      ‖X‖ ≤ C ∧ ‖X - S‖ + ‖Y - S‖ ≤ C * branchSize M u v w p b := by
  obtain ⟨A, ha, h⟩ := reading_first_order
  let S := scalarReading • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  refine ⟨19 * A + ‖S‖, by positivity, ?_⟩
  intro M _ u v w neg k hk p b
  let T := aliasTriple M u v w b
  let r := branchSize M u v w p b
  have hr : 0 < r := size_pos (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hr' : r ≤ 4 := (branch_radius M u v w p b).symm.le.trans
    (energy_ceiling (branch_unit M u v w p b))
  have hq := shifted_size T.1 T.2.1 T.2.2 neg hk p
  have h₁ := h M u v w p b
  have h₂ := (h M u v w (move (2 * M) neg k p) b).trans (mul_le_mul_of_nonneg_left hq ha)
  constructor
  · refine (norm_le_norm_sub_add _ S).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left hr' ha) |>.trans ?_) le_rfl)
    linarith
  · refine (add_le_add h₁ h₂).trans ?_
    change A * r + A * (18 * r) ≤ (19 * A + ‖S‖) * r
    nlinarith [mul_nonneg (norm_nonneg S) hr.le]

end

/-!
## Cancellation of the Wilson vertices against the centred reading

The matrix order is essential. The input and output readings have different
frequencies, but the same constant scalar part.
-/

section
theorem two_readings {m : Type*} [Fintype m] [DecidableEq m]
    (A B X Y : Matrix m m ℂ) (d z : ℂ) :
    ‖A * X - d • (Y * B)‖ ≤ ‖A - d • B‖ * ‖X‖ +
      ‖d‖ * (‖B‖ * (‖X - z • (1 : Matrix m m ℂ)‖ + ‖Y - z • (1 : Matrix m m ℂ)‖)) := by
  let S : Matrix m m ℂ := z • 1
  have he : A * X - d • (Y * B) =
      (A - d • B) * X + d • (B * (X - S) - (Y - S) * B) := by
    simp only [S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add
    (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)).trans_eq ?_)
  change ‖B‖ * ‖X - S‖ + ‖Y - S‖ * ‖B‖ = ‖B‖ * (‖X - S‖ + ‖Y - S‖)
  ring

def transferError (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ) (neg : Bool)
    (k : ℕ) (d : ℂ) (p : Fin (2 * M)) (b : Fin 8) :=
  sourceMode M c s u v w neg k (parentFreq p) * branchRead M u v w p b -
    d • (branchRead M u v w (move (2 * M) neg k p) b * branchMode M c s u v w neg k p b)

theorem first_transfer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (p : Fin (2 * M)) (b : Fin 8),
      ‖transferError M c s u v w neg 1 2 p b‖ ≤ C * branchSize M u v w p b ^ 2 := by
  obtain ⟨D, hd, hD⟩ := first_doubling
  obtain ⟨B, hb, hB⟩ := first_matrix
  obtain ⟨A, ha, hA⟩ := reading_pair
  refine ⟨D * A + 2 * (B * A), by positivity, ?_⟩
  intro M _ c s u v w neg p b
  let T := aliasTriple M u v w b
  let r := branchSize M u v w p b
  have hr : 0 < r := size_pos (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hd' := hD M c s u v w neg p b
  have hb' : ‖branchMode M c s u v w neg 1 p b‖ ≤ B * r :=
    hB (2 * M) c s T.1 T.2.1 T.2.2 neg p p (.inl rfl)
  obtain ⟨hu, hv⟩ := hA M u v w neg 1 (by decide) p b
  unfold transferError
  refine (two_readings _ _ _ _ _ scalarReading).trans ?_
  rw [Complex.norm_ofNat]
  refine (add_le_add (mul_le_mul hd' hu (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul hb' hv (by positivity) (by positivity))
      (by norm_num))).trans_eq ?_
  unfold r
  ring

theorem second_transfer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (k : ℕ), k ≤ 2 → k ≠ 1 → ∀ (p : Fin (2 * M)) (b : Fin 8),
      ‖transferError M c s u v w neg k 1 p b‖ ≤ C * branchSize M u v w p b := by
  obtain ⟨D, hd, hD⟩ := second_doubling
  obtain ⟨B, hb, hB⟩ := second_matrix
  obtain ⟨A, ha, hA⟩ := reading_pair
  refine ⟨D * A + B * A, by positivity, ?_⟩
  intro M _ c s u v w neg k hk hk' p b
  let T := aliasTriple M u v w b
  have hr : 0 < branchSize M u v w p b := size_pos (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hd' := hD M c s u v w neg k hk hk' p b
  have hb' : ‖branchMode M c s u v w neg k p b‖ ≤ B :=
    hB (2 * M) c s T.1 T.2.1 T.2.2 neg k hk hk' p
  obtain ⟨hu, hv⟩ := hA M u v w neg k hk p b
  unfold transferError
  refine (two_readings _ _ _ _ _ scalarReading).trans ?_
  rw [norm_one, one_mul, one_smul]
  refine (add_le_add (mul_le_mul hd' hu (norm_nonneg _) (by positivity))
    (mul_le_mul hb' hv (by positivity) hb)).trans_eq ?_
  ring

end

/-!
## Both inverses on the signed momentum errors

The coarse inverse sees the translated output. The cancellation estimates use
the input radius, which is the radius belonging to the fine inverse.
-/

section
def branchPole (M u v w : ℕ) (p : Fin (2 * M)) (b : Fin 8) :=
  let T := aliasTriple M u v w b
  pole (2 * M) T.1 T.2.1 T.2.2 p

def inverseTransfer (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ) (neg : Bool)
    (k : ℕ) (d : ℂ) (p : Fin (2 * M)) (b : Fin 8) :=
  pole M u v w (move M neg k (parentFreq p)) •
    (branchPole M u v w p b • transferError M c s u v w neg k d p b)

theorem first_inverse_transfer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (p : Fin (2 * M)) (b : Fin 8),
      ‖inverseTransfer M c s u v w neg 1 2 p b‖ ≤ C * (M : ℝ) ^ 2 := by
  obtain ⟨B, hb, h⟩ := first_transfer
  refine ⟨B / 16, by positivity, ?_⟩
  intro M _ c s u v w neg p b
  let T := aliasTriple M u v w b
  have h1 : ‖branchPole M u v w p b‖ * branchSize M u v w p b ^ 2 = 1 :=
    size_cancel (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hh := h M c s u v w neg p b
  have hi : ‖branchPole M u v w p b‖ * ‖transferError M c s u v w neg 1 2 p b‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq ?_
    rw [mul_left_comm, h1, mul_one]
  rw [inverseTransfer, norm_smul, norm_smul]
  refine (mul_le_mul (reciprocal_dispersion M (NeZero.pos M) u v w
      (move M neg 1 (parentFreq p)).val) hi (by positivity) (sq_nonneg _)).trans_eq ?_
  ring

theorem second_inverse_transfer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (k : ℕ), k ≤ 2 → k ≠ 1 → ∀ (p : Fin (2 * M)) (b : Fin 8),
      ‖inverseTransfer M c s u v w neg k 1 p b‖ ≤ C * (M : ℝ) ^ 3 := by
  obtain ⟨B, hb, h⟩ := second_transfer
  refine ⟨B / 32, by positivity, ?_⟩
  intro M _ c s u v w neg k hk hk' p b
  let T := aliasTriple M u v w b
  have h1 : ‖branchPole M u v w p b‖ * branchSize M u v w p b ≤
      ((2 * M : ℕ) : ℝ) / 4 := size_inverse (N := 2 * M) T.1 T.2.1 T.2.2 p.val
  have hh := h M c s u v w neg k hk hk' p b
  have hi : ‖branchPole M u v w p b‖ * ‖transferError M c s u v w neg k 1 p b‖ ≤
      B * (((2 * M : ℕ) : ℝ) / 4) := by
    refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 hb
  rw [inverseTransfer, norm_smul, norm_smul]
  refine (mul_le_mul (reciprocal_dispersion M (NeZero.pos M) u v w
      (move M neg k (parentFreq p)).val) hi (by positivity) (sq_nonneg _)).trans_eq ?_
  push_cast
  ring

end

/-!
## Rectangular momentum transfer with a shifted parent

A shifted many-to-one graph becomes a block diagonal matrix once the rows
are shifted back and the columns are grouped by the unshifted parent.
-/

section
abbrev Fibre (M : ℕ) := Fin (2 * M) × Fin 8
abbrev Flat (M : ℕ) := Fin 4 × Fibre M

def flatten (M : ℕ) : Fine M ≃ Flat M := Equiv.prodAssoc _ _ _

def groupFlat (M : ℕ) : Column × Fin M ≃ Flat M := (regroup M).trans (flatten M)

def shiftedParent (M : ℕ) [NeZero M] (σ : Fin M ≃ Fin M) (p : Fibre M) :=
  σ (parentFreq p.1)

def fibreBlock (M : ℕ) (A : Fibre M → Matrix (Fin 4) (Fin 4) ℂ) (q : Fin M) :
    Matrix (Fin 4) Column ℂ := Matrix.of fun μ j ↦ A (fineIndex q j.2, j.2.2) μ j.1

variable {M : ℕ} [NeZero M]

theorem parent_fineIndex (q : Fin M) (b : Children) :
    parentFreq (fineIndex q b) = q := by
  change (finProdFinEquiv.symm (finProdFinEquiv (b.1, q))).2 = q
  rw [Equiv.symm_apply_apply]

theorem shifted_blocks (σ : Fin M ≃ Fin M) (A : Fibre M → Matrix (Fin 4) (Fin 4) ℂ) :
    (singleBand (shiftedParent M σ) A).submatrix
      (Equiv.prodCongr (Equiv.refl (Fin 4)) σ) (groupFlat M) =
        blockDiagonal (fibreBlock M A) := by
  refine Matrix.ext fun ⟨μ, q⟩ ⟨j, r⟩ ↦ ?_
  change (if σ q = σ (parentFreq (fineIndex r j.2)) then
      A (fineIndex r j.2, j.2.2) μ j.1 else 0) =
    if q = r then A (fineIndex q j.2, j.2.2) μ j.1 else 0
  simp only [parent_fineIndex, σ.injective.eq_iff]
  split
  · subst r
    rfl
  · rfl

theorem shifted_fibre_bound (σ : Fin M ≃ Fin M) (A : Fibre M → Matrix (Fin 4) (Fin 4) ℂ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ p, ‖A p‖ ≤ B) :
    ‖singleBand (shiftedParent M σ) A‖ ≤ 64 * B := by
  rw [← op_relabel _ (Equiv.prodCongr (Equiv.refl (Fin 4)) σ) (groupFlat M), shifted_blocks]
  refine norm_alias_sum _ (by positivity) fun q ↦
    fixed_size_bound _ hb (by simp) (by simp [Column, Children]) ?_
  intro μ j
  exact (norm_entry_le_opNorm (A (fineIndex q j.2, j.2.2)) μ j.1).trans (h _)

end

/-!
## The two wave transforms and the zero-background reading in shift coordinates

The alias sits next to its temporal mode. The orientation of a column is the
polarization of the fine field, and each column has one coarse parent.
-/

section
def flatWaves (M : ℕ) : Matrix (Fine M) (Flat M) ℂ :=
  (waves M).submatrix id (flatten M).symm

def flatRead (M : ℕ) [NeZero M] (u v w : ℕ) :=
  singleBand (fun p : Fibre M ↦ parentFreq p.1) (fun p ↦ branchRead M u v w p.1 p.2)

def flatPole (M u v w : ℕ) :=
  singleBand id (fun p : Fibre M ↦
    branchPole M u v w p.1 p.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ))

variable {M : ℕ} [NeZero M]

theorem flat_reverse (M : ℕ) [NeZero M] :
    flatWaves M * (flatWaves M)ᴴ = ((2 * M : ℕ) : ℂ) • (1 : Matrix (Fine M) (Fine M) ℂ) := by
  unfold flatWaves
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact wave_reverse (Nat.cast_ne_zero.mpr (NeZero.ne _)) (waves_sq M)

omit [NeZero M] in
theorem flat_col (ν : Fin 4) (p : Fin (2 * M)) (b : Fin 8) (i : Fine M) :
    flatWaves M i (ν, p, b) = pureWave M (ν, p) b i := rfl

theorem flat_row (u v w : ℕ) (μ ν : Fin 4) (x : Fin M) (p : Fin (2 * M)) (b : Fin 8) :
    (wave 4 M * flatRead M u v w) (μ, x) (ν, p, b) =
      (oddPhase M (parentFreq p).val) ^ x.val * branchRead M u v w p b μ ν := by
  have L := complexPhases_law M (NeZero.pos _)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [flatRead, singleBand, wave, planeU, unitPol, oddPhase, ← L.e_mul]

theorem flat_action (c : Bool) (u v w : ℕ) :
    (normQ M c u v w).map Jet2.c0 * flatWaves M = wave 4 M * flatRead M u v w := by
  refine Matrix.ext fun ⟨μ, x⟩ ⟨ν, p, b⟩ ↦ ?_
  rw [flat_row, Matrix.mul_apply]
  simp only [Matrix.map_apply, flat_col]
  rw [normalized_alias_action]
  have he : phE M p.val ^ 2 = oddPhase M (parentFreq p).val :=
    congrFun (fold_tuple u v w p b) 0
  rw [he]
  rfl

theorem flat_inverse (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (u v w : ℕ) :
    fineInverse M c s u v w * flatWaves M = flatWaves M * flatPole M u v w := by
  have hn : 3 ≤ 2 * M := by omega
  let T := aliasTriple M u v w
  let D := fun k : Fin 8 ↦ invSymbol 4 (2 * M) (T k).1 (T k).2.1 (T k).2.2
  let d := fun j : Fine M ↦ D j.2 j.1
  have he : fineInverse M c s u v w * waves M = waves M * diagonal d := by
    unfold fineInverse fineOp waves
    rw [map_c0_blockDiagonal, inv_blockDiagonal _ (fun k ↦
      isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero (2 * M) hn c s _ _ _)),
      ← blockDiagonal_mul]
    have hd : diagonal d = blockDiagonal fun k ↦ diagonal (D k) :=
      (blockDiagonal_diagonal D).symm
    rw [hd, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun k ↦
      vector_inverse (2 * M) hn c s (T k).1 (T k).2.1 (T k).2.2)
  have hv : diagonal (d ∘ (flatten M).symm) = flatPole M u v w :=
    diagonal_band (fun p : Fibre M ↦ branchPole M u v w p.1 p.2)
  rw [← hv]
  exact regroup_multiplier (flatten M).symm he

theorem flat_bound (σ : Fin M ≃ Fin M) (A : Fibre M → Matrix (Fin 4) (Fin 4) ℂ)
    {X : Matrix (Idx M) (Fine M) ℂ}
    (hx : X * flatWaves M = wave 4 M * singleBand (shiftedParent M σ) A)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ p, ‖A p‖ ≤ B) : ‖X‖ ≤ 64 * B := by
  have hm : ‖(M : ℂ)‖ ≤ ‖((2 * M : ℕ) : ℂ)‖ := by
    simp only [Complex.norm_natCast]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  exact (unequal_norm (Nat.cast_ne_zero.mpr (NeZero.ne _)) hm (wave_sq 4 M (NeZero.pos _))
    (flat_reverse M) hx).trans (shifted_fibre_bound σ A hb h)

end

/-!
## The two positive orders of the fine matrix in shift coordinates

The eight transverse labels stay fixed under the longitudinal shift. Only the
two first-order and the three second-order translations act.
-/

section
def fineMove (M : ℕ) [NeZero M] (neg : Bool) (k : ℕ) : Fibre M ≃ Fibre M :=
  Equiv.prodCongr (move (2 * M) neg k) (Equiv.refl _)

def fineBand (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :=
  singleBand (fineMove M neg k) (fun p ↦ branchMode M c s u v w neg k p.1 p.2)

def oldBand (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :=
  let T := aliasTriple M u v w
  fun b : Fin 8 ↦ modeBand (2 * M) c s (T b).1 (T b).2.1 (T b).2.2 neg k

variable {M : ℕ} [NeZero M]

theorem flat_band (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :
    (blockDiagonal (oldBand M c s u v w neg k)).submatrix (flatten M).symm (flatten M).symm =
      fineBand M c s u v w neg k := by
  refine Matrix.ext fun ⟨μ, q, t⟩ ⟨ν, p, b⟩ ↦ ?_
  let σ := move (2 * M) neg k
  let A := fun i ↦ branchMode M c s u v w neg k p i μ ν
  change (if t = b then (if q = σ p then A t else 0) else 0) =
    if (q, t) = (σ p, b) then A b else 0
  by_cases ht : t = b
  · subst t
    simp
  · simp [ht]

omit [NeZero M] in
theorem flat_conjugate {A B : Matrix (Fine M) (Fine M) ℂ}
    (h : A * waves M = waves M * B) :
    A * flatWaves M = flatWaves M * B.submatrix (flatten M).symm (flatten M).symm := by
  rw [flatWaves, submatrix_mul_equiv, ← h]
  rfl

theorem fine_first_action (c s : Bool) (u v w : ℕ) :
    (fineOp M c s u v w).map Jet2.c1 * flatWaves M =
      flatWaves M * (fineBand M c s u v w false 1 + fineBand M c s u v w true 1) := by
  let Z := oldBand M c s u v w
  have h : (fineOp M c s u v w).map Jet2.c1 * waves M =
      waves M * blockDiagonal (Z false 1 + Z true 1) := by
    rw [fineOp, blockDiagonal_map _ _ rfl, waves, ← blockDiagonal_mul, ← blockDiagonal_mul]
    apply congrArg blockDiagonal
    exact funext fun _ ↦ first_bands _ _ _ _ _
  rw [← flat_band, ← flat_band]
  have he := flat_conjugate h
  rw [blockDiagonal_add] at he
  exact he

theorem fine_second_action (c s : Bool) (u v w : ℕ) :
    (fineOp M c s u v w).map Jet2.c2 * flatWaves M =
      flatWaves M * (fineBand M c s u v w false 0 + fineBand M c s u v w false 2 +
        fineBand M c s u v w true 2) := by
  let Z := oldBand M c s u v w
  have h : (fineOp M c s u v w).map Jet2.c2 * waves M =
      waves M * blockDiagonal (Z false 0 + Z false 2 + Z true 2) := by
    rw [fineOp, blockDiagonal_map _ _ rfl, waves, ← blockDiagonal_mul, ← blockDiagonal_mul]
    apply congrArg blockDiagonal
    exact funext fun _ ↦ second_bands _ _ _ _ _
  rw [← flat_band, ← flat_band, ← flat_band]
  have he := flat_conjugate h
  rw [blockDiagonal_add, blockDiagonal_add] at he
  exact he

end

/-!
## Both orders of the reading and the momentum shift

The two paths give exactly the same graph from fine to coarse frequencies.
Their matrix entries differ, so the two inverses act on the difference.
-/

section
variable {M : ℕ} [NeZero M]

theorem mode_after_read (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :
    modeBand M c s u v w neg k * flatRead M u v w =
      singleBand (shiftedParent M (move M neg k)) (fun p ↦
        sourceMode M c s u v w neg k (parentFreq p.1) * branchRead M u v w p.1 p.2) := by
  rw [modeBand, flatRead, band_mul]
  rfl

theorem read_after_mode (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) :
    flatRead M u v w * fineBand M c s u v w neg k =
      singleBand (shiftedParent M (move M neg k)) (fun p ↦
        branchRead M u v w (move (2 * M) neg k p.1) p.2 *
          branchMode M c s u v w neg k p.1 p.2) := by
  have he : (fun p : Fibre M ↦ parentFreq p.1) ∘ fineMove M neg k =
      shiftedParent M (move M neg k) := funext fun p ↦ move_parent neg k p.1
  rw [flatRead, fineBand, band_mul, he]
  rfl

def frequencyError (M : ℕ) [NeZero M] (c s : Bool) (u v w : ℕ) (neg : Bool)
    (k : ℕ) (d : ℂ) :=
  diagonal (invSymbol 4 M u v w) *
    (modeBand M c s u v w neg k * flatRead M u v w -
      d • (flatRead M u v w * fineBand M c s u v w neg k)) * flatPole M u v w

theorem frequency_error_eq (c s : Bool) (u v w : ℕ) (neg : Bool) (k : ℕ) (d : ℂ) :
    frequencyError M c s u v w neg k d =
      singleBand (shiftedParent M (move M neg k)) (fun p ↦
        inverseTransfer M c s u v w neg k d p.1 p.2) := by
  rw [frequencyError, mode_after_read, read_after_mode, band_smul, band_sub,
    inv_band, flatPole, band_mul, band_mul]
  simp only [Function.id_comp, Function.comp_id, id_eq, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]
  apply congrArg (singleBand (shiftedParent M (move M neg k)))
  funext p
  exact smul_comm _ _ _

theorem first_frequency :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ)
      (neg : Bool), ‖frequencyError N c s u v w neg 1 2‖ ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨B, hb, h⟩ := first_inverse_transfer
  refine ⟨64 * B, by positivity, ?_⟩
  intro N _ c s u v w neg
  rw [frequency_error_eq, mul_assoc]
  exact shifted_fibre_bound _ _ (by positivity) fun p ↦ h N c s u v w neg p.1 p.2

theorem second_frequency :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (c s : Bool) (u v w : ℕ)
      (neg : Bool) (k : ℕ), k ≤ 2 → k ≠ 1 →
        ‖frequencyError N c s u v w neg k 1‖ ≤ C * (N : ℝ) ^ 3 := by
  obtain ⟨B, hb, h⟩ := second_inverse_transfer
  refine ⟨64 * B, by positivity, ?_⟩
  intro N _ c s u v w neg k hk hk'
  rw [frequency_error_eq, mul_assoc]
  exact shifted_fibre_bound _ _ (by positivity) fun p ↦ h N c s u v w neg k hk hk' p.1 p.2

end

/-!
## The intertwining difference at the physical amplitude ratio

At the fine side the amplitude is half the coarse amplitude. The two powers of
this ratio are applied to the vertices before the difference is taken.
-/

section
def sandwich {m n : Type*} [Fintype m] [Fintype n]
    (K : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : Matrix n n ℂ) (d : ℂ)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :=
  K * (A * Q - d • (Q * B)) * P

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def readTerm (K : Matrix m m ℂ) (P : Matrix n n ℂ) (X : Matrix m n ℂ) :=
  X * P - (4 : ℂ) • (K * X)

def scaledDefect (G : Matrix m m (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ))
    (H : Matrix n n (Jet2 ℂ)) :=
  freeProp G * (G * Q - constHom (4 : ℂ) • (Q * H.map (amplitudeJet (1 / 2)))) * freeProp H

theorem remove_zero_factors (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (ha : IsUnit A.det) (hb : IsUnit B.det) (X : Matrix m n ℂ) :
    A⁻¹ * (A * X - (4 : ℂ) • (X * B)) * B⁻¹ = readTerm A⁻¹ B⁻¹ X := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ha, Matrix.one_mul,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B hb, Matrix.mul_one]
  rfl

variable (G : Matrix m m (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ)) (H : Matrix n n (Jet2 ℂ))

theorem scaled_first (hg : IsUnit (G.map Jet2.c0).det) (hh : IsUnit (H.map Jet2.c0).det) :
    let K := (G.map Jet2.c0)⁻¹
    let P := (H.map Jet2.c0)⁻¹
    (scaledDefect G Q H).map Jet2.c1 =
      sandwich K (Q.map Jet2.c0) P 2 (G.map Jet2.c1) (H.map Jet2.c1) +
      readTerm K P (Q.map Jet2.c1) := by
  dsimp only [scaledDefect, sandwich]
  rw [← remove_zero_factors _ _ hg hh, right_free_first, left_free_first,
    Matrix.map_sub Jet2.c1 Jet2.sub_c1, scale_first, map_c1_mul, map_c1_mul,
    amplitude_c0, amplitude_c1, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  rw [Matrix.mul_smul, smul_add, smul_smul,
    show (4 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 2 by norm_num]
  abel

theorem scaled_second (hg : IsUnit (G.map Jet2.c0).det) (hh : IsUnit (H.map Jet2.c0).det) :
    let K := (G.map Jet2.c0)⁻¹
    let P := (H.map Jet2.c0)⁻¹
    (scaledDefect G Q H).map Jet2.c2 =
      sandwich K (Q.map Jet2.c0) P 1 (G.map Jet2.c2) (H.map Jet2.c2) +
      sandwich K (Q.map Jet2.c1) P 2 (G.map Jet2.c1) (H.map Jet2.c1) +
      readTerm K P (Q.map Jet2.c2) := by
  dsimp only [scaledDefect, sandwich]
  rw [← remove_zero_factors _ _ hg hh, right_free_second, left_free_second,
    Matrix.map_sub Jet2.c2 Jet2.sub_c2, scale_second, map_c2_mul, map_c2_mul,
    amplitude_c0, amplitude_c1, amplitude_c2, ← Matrix.add_mul, ← Matrix.add_mul,
    ← Matrix.mul_add, ← Matrix.mul_add]
  congr 2
  simp only [Matrix.mul_smul, smul_add, smul_smul,
    show (4 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ 2 = 1 by norm_num,
    show (4 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 2 by norm_num, one_smul]
  abel

end

/-!
## The physical intertwining error at the two positive orders

This term contains the varying Wilson vertices and the constant reading.
Terms with positive derivatives of the reading are treated separately.
-/

section
theorem sandwich_add {m n : Type*} [Fintype m] [Fintype n]
    (K : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : Matrix n n ℂ) (d : ℂ)
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    sandwich K Q P d (A + C) (B + D) =
      sandwich K Q P d A B + sandwich K Q P d C D := by
  simp only [sandwich, Matrix.add_mul, Matrix.mul_add, smul_add, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem sandwich_action {m n l r : Type*} [Fintype m] [Fintype n] [Fintype l] [Fintype r]
    {U : Matrix m l ℂ} {V : Matrix n r ℂ} {K A : Matrix m m ℂ} {Q : Matrix m n ℂ}
    {P B : Matrix n n ℂ} {K' A' : Matrix l l ℂ} {Q' : Matrix l r ℂ}
    {P' B' : Matrix r r ℂ} (d : ℂ)
    (hk : K * U = U * K') (hq : Q * V = U * Q') (hp : P * V = V * P')
    (ha : A * U = U * A') (hb : B * V = V * B') :
    sandwich K Q P d A B * V = U * sandwich K' Q' P' d A' B' := by
  have he : (A * Q - d • (Q * B)) * V = U * (A' * Q' - d • (Q' * B')) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc A, hq,
      ← Matrix.mul_assoc A U, ha, Matrix.mul_assoc Q B, hb, ← Matrix.mul_assoc Q V, hq,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc U, Matrix.mul_assoc U]
  unfold sandwich
  rw [Matrix.mul_assoc _ P V, hp, ← Matrix.mul_assoc _ V, Matrix.mul_assoc K _ V,
    he, ← Matrix.mul_assoc K U, hk]
  simp only [Matrix.mul_assoc]

def siteTerm (M : ℕ) (c s : Bool) (u v w : ℕ) (d : ℂ) (π : Jet2 ℂ → ℂ) :=
  sandwich (vectorK M c s u v w) ((normQ M c u v w).map Jet2.c0)
    (fineInverse M c s u v w) d ((vecOp (complexPhases M) M c s u v w).map π)
    ((fineOp M c s u v w).map π)

theorem site_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ (c s : Bool) (u v w : ℕ),
    ‖siteTerm M c s u v w 2 Jet2.c1‖ ≤ C * (M : ℝ) ^ 2 := by
  obtain ⟨B, hb, h⟩ := first_frequency
  refine ⟨2 * B, by positivity, ?_⟩
  intro M hm c s u v w
  let : NeZero M := ⟨by omega⟩
  have he := sandwich_action 2 (vector_inverse M hm c s u v w)
    (flat_action c u v w) (flat_inverse M hm c s u v w) (first_bands c s u v w)
    (fine_first_action c s u v w)
  have hn : ‖(M : ℂ)‖ ≤ ‖((2 * M : ℕ) : ℂ)‖ := by
    simp only [Complex.norm_natCast]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  refine (unequal_norm (Nat.cast_ne_zero.mpr (NeZero.ne _)) hn
    (wave_sq 4 M (NeZero.pos _)) (flat_reverse M) he).trans ?_
  rw [sandwich_add]
  have hh := h M c s u v w
  exact (norm_add_le _ _).trans ((add_le_add (hh false) (hh true)).trans_eq (by ring))

theorem site_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ (c s : Bool) (u v w : ℕ),
    ‖siteTerm M c s u v w 1 Jet2.c2‖ ≤ C * (M : ℝ) ^ 3 := by
  obtain ⟨B, hb, h⟩ := second_frequency
  refine ⟨3 * B, by positivity, ?_⟩
  intro M hm c s u v w
  let : NeZero M := ⟨by omega⟩
  have he := sandwich_action 1 (vector_inverse M hm c s u v w)
    (flat_action c u v w) (flat_inverse M hm c s u v w) (second_bands c s u v w)
    (fine_second_action c s u v w)
  have hn : ‖(M : ℂ)‖ ≤ ‖((2 * M : ℕ) : ℂ)‖ := by
    simp only [Complex.norm_natCast]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  refine (unequal_norm (Nat.cast_ne_zero.mpr (NeZero.ne _)) hn
    (wave_sq 4 M (NeZero.pos _)) (flat_reverse M) he).trans ?_
  rw [sandwich_add, sandwich_add]
  have hh := h M c s u v w
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (hh false 0 (by decide) (by decide)) (hh false 2 le_rfl (by decide))))
    (hh true 2 le_rfl (by decide))).trans_eq (by ring))

end

/-!
## The two remaining terms in the positive intertwining orders

The free inverse on the fine field acts on all eight copies. It costs at most
a square of the coarse side. A neighbouring linear vertex reduces this to
one power of the side.
-/

section
theorem fine_bounds (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (u v w : ℕ) :
    ‖vectorK M c s u v w‖ ≤ (M : ℝ) ^ 2 ∧
    ‖fineInverse M c s u v w‖ ≤ (M : ℝ) ^ 2 := by
  have hn : 3 ≤ 2 * M := by omega
  constructor
  · exact (free_norm M hm c s u v w).trans (by nlinarith [sq_nonneg (M : ℝ)])
  · unfold fineInverse fineOp
    rw [map_c0_blockDiagonal, inv_blockDiagonal _ (fun k ↦
      isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero (2 * M) hn c s _ _ _))]
    refine norm_alias_sum _ (sq_nonneg _) fun k ↦ ?_
    let T := aliasTriple M u v w k
    refine (free_norm (2 * M) hn c s T.1 T.2.1 T.2.2).trans ?_
    push_cast
    nlinarith [sq_nonneg (M : ℝ)]

theorem mixed_linear_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ (c s : Bool) (u v w : ℕ),
    ‖vectorK M c s u v w * (vecOp (complexPhases M) M c s u v w).map Jet2.c1‖ ≤ C * M ∧
    ‖(fineOp M c s u v w).map Jet2.c1 * fineInverse M c s u v w‖ ≤ 2 * (C * M) := by
  obtain ⟨C, hc, h⟩ := linear_products
  refine ⟨C, hc, ?_⟩
  intro M hm c s u v w
  let : NeZero M := ⟨by omega⟩
  have hn : 3 ≤ 2 * M := by omega
  refine ⟨(h M hm c s u v w).1, ?_⟩
  unfold fineInverse fineOp
  rw [map_c0_blockDiagonal, inv_blockDiagonal _ (fun k ↦
    isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero (2 * M) hn c s _ _ _)),
    blockDiagonal_map _ _ rfl, ← blockDiagonal_mul]
  refine norm_alias_sum _ (by positivity) fun k ↦ ?_
  let T := aliasTriple M u v w k
  exact (h (2 * M) hn c s T.1 T.2.1 T.2.2).2.trans_eq (by push_cast; ring)

theorem reading_terms (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (u v w : ℕ)
    (π : Jet2 ℂ → ℂ) (hπ : ∀ z, ‖π z‖ ≤ jetSize z) :
    ‖readTerm (vectorK M c s u v w) (fineInverse M c s u v w)
      ((normQ M c u v w).map π)‖ ≤ (5 * matrixCost) * (M : ℝ) ^ 2 := by
  obtain ⟨hk, hp⟩ := fine_bounds M hm c s u v w
  have hx := (coefficient_pair_bound M c u v w π hπ).1
  unfold readTerm
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_ofNat]
  refine (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hx hp (norm_nonneg _) matrix_cost_nonneg))
    (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hk hx (norm_nonneg _) (sq_nonneg _))) (by norm_num))).trans_eq ?_
  ring

def mixedTerm (M : ℕ) (c s : Bool) (u v w : ℕ) :=
  sandwich (vectorK M c s u v w) ((normQ M c u v w).map Jet2.c1)
    (fineInverse M c s u v w) 2 ((vecOp (complexPhases M) M c s u v w).map Jet2.c1)
    ((fineOp M c s u v w).map Jet2.c1)

theorem mixed_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ (c s : Bool) (u v w : ℕ),
      ‖mixedTerm M c s u v w‖ ≤ C * (M : ℝ) ^ 3 := by
  obtain ⟨B, hb, h⟩ := mixed_linear_bounds
  have hm0 := matrix_cost_nonneg
  refine ⟨5 * B * matrixCost, by positivity, ?_⟩
  intro M hm c s u v w
  obtain ⟨hk, hp⟩ := fine_bounds M hm c s u v w
  obtain ⟨ha, hd⟩ := h M hm c s u v w
  have hx := (coefficient_pair_bound M c u v w Jet2.c1 fun z ↦ (size_coeff z).2.1).1
  let K := vectorK M c s u v w
  let P := fineInverse M c s u v w
  let A := (vecOp (complexPhases M) M c s u v w).map Jet2.c1
  let X := (normQ M c u v w).map Jet2.c1
  let D := (fineOp M c s u v w).map Jet2.c1
  change ‖K * (A * X - (2 : ℂ) • (X * D)) * P‖ ≤ _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
    ← Matrix.mul_assoc K A X, ← Matrix.mul_assoc K X D, Matrix.mul_assoc (K * X) D P]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_ofNat]
  have h₁ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ha hx (norm_nonneg _) (by positivity))
  have h₂ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hk hx (norm_nonneg _) (sq_nonneg _))
  refine (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul h₁ hp (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul h₂ hd (norm_nonneg _) (by positivity))) (by norm_num))).trans_eq ?_
  ring

end

/-!
## Three orders of the intertwining defect for a triple and its children

The estimates are proved before the outer level amplitude is inserted. The three
powers of the side are paired with zero, one and two powers of that amplitude.
-/

section
def tripleDefect (M : ℕ) (c s : Bool) (u v w : ℕ) :=
  scaledDefect (vecOp (complexPhases M) M c s u v w) (normQ M c u v w)
    (fineOp M c s u v w)

theorem scaled_zero (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (u v w : ℕ) :
    ‖(tripleDefect M c s u v w).map Jet2.c0‖ ≤ 64 * defectConstant * M := by
  have he : (tripleDefect M c s u v w).map Jet2.c0 =
      (secondDefect M c s u v w).map Jet2.c0 := by
    simp only [tripleDefect, scaledDefect, secondDefect, map_c0_mul, map_c0_sub,
      map_c0_constHom_smul, amplitude_c0]
  rw [he, mul_assoc]
  exact second_defect_c0 M hm c s u v w

theorem scaled_positive :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ (c s : Bool) (u v w : ℕ),
      let D := tripleDefect M c s u v w
      ‖D.map Jet2.c1‖ ≤ B * (M : ℝ) ^ 2 ∧ ‖D.map Jet2.c2‖ ≤ C * (M : ℝ) ^ 3 := by
  obtain ⟨A, ha, hA⟩ := site_first
  obtain ⟨B, hb, hB⟩ := site_second
  obtain ⟨C, hc, hC⟩ := mixed_bound
  have hm0 := matrix_cost_nonneg
  refine ⟨A + 5 * matrixCost, B + C + 5 * matrixCost, by positivity, by positivity, ?_⟩
  intro M hm c s u v w
  have hg := isUnit_iff_ne_zero.mpr (vecOp_det_c0_ne_zero M hm c s u v w)
  have hh : IsUnit ((fineOp M c s u v w).map Jet2.c0).det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero_of_posRe
      (posRe_blockDiagonal_vecOp_c0 (2 * M) (by omega) c s (aliasTriple M u v w)))
  have h₁ := reading_terms M hm c s u v w Jet2.c1 fun z ↦ (size_coeff z).2.1
  have h₂ := reading_terms M hm c s u v w Jet2.c2 fun z ↦ (size_coeff z).2.2
  dsimp only [tripleDefect]
  constructor
  · rw [scaled_first _ _ _ hg hh, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA M hm c s u v w) h₁)
  · rw [scaled_second _ _ _ hg hh, add_mul, add_mul]
    have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hm' (by decide : 2 ≤ 3)) (by positivity))
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hB M hm c s u v w) (hC M hm c s u v w))) h₃)

end

/-!
## The next level as eight children over every word

The relabelling is an equivalence on the whole fine space. The newest letter
is the alias index and the remaining letters are the parent word.
-/

section
def oneH (N : ℕ) (c s : Bool) (T : Triple) := fineOp N c s T.1 T.2.1 T.2.2

theorem fine_sum (M : ℕ) (c s : Bool) (T : Triple) (j : ℕ) :
    (blockDiagonal fun w ↦ oneG (levelSide M (j + 1)) c s (wordTriple M T (j + 1) w)) =
      (blockDiagonal fun w ↦ oneH (levelSide M j) c s (wordTriple M T j w)).submatrix
        (splitAlias M j) (splitAlias M j) := by
  refine Matrix.ext fun ⟨i, v⟩ ⟨l, w⟩ ↦ ?_
  change (if v = w then
    oneG (levelSide M (j + 1)) c s (wordTriple M T (j + 1) v) i l else 0) =
    if Fin.tail v = Fin.tail w then
      (if v 0 = w 0 then
        oneG (levelSide M (j + 1)) c s (wordTriple M T (j + 1) v) i l else 0) else 0
  by_cases ht : Fin.tail v = Fin.tail w
  · have he : v 0 = w 0 ↔ v = w := by
      constructor
      · intro h
        apply (Fin.consEquiv (fun _ : Fin (j + 1) ↦ Fin 8)).symm.injective
        exact Prod.ext h ht
      · rintro rfl
        rfl
    simp only [ht, ↓reduceIte, he]
  · have h : v ≠ w := fun he ↦ ht (congrArg Fin.tail he)
    simp only [h, ht, ↓reduceIte]

theorem fine_amplitude (M : ℕ) (c s : Bool) (T : Triple) (j : ℕ) :
    allG M c s T (j + 1) =
      (collect (levelAmplitude j) (fun w ↦
        (oneH (levelSide M j) c s (wordTriple M T j w)).map (amplitudeJet (1 / 2)))).submatrix
        (splitAlias M j) (splitAlias M j) := by
  rw [allG, fine_sum, collect, ← blockDiagonal_map _ (amplitudeJet (1 / 2)) (map_zero _)]
  refine Matrix.ext fun i k ↦ ?_
  simp only [Matrix.map_apply, Matrix.submatrix_apply, amplitude_comp, level_succ, mul_one_div]

theorem free_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (G : Matrix m m (Jet2 ℂ)) (e : n ≃ m) :
    freeProp (G.submatrix e e) = (freeProp G).submatrix e e := by
  exact congrArg (fun A : Matrix n n ℂ ↦ A.map constHom)
    (inv_submatrix_equiv (G.map Jet2.c0) e e)

theorem free_amplitude {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m (Jet2 ℂ)) (a : ℝ) :
    freeProp (G.map (amplitudeJet a)) = freeProp G := rfl

theorem fine_free (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple) (j : ℕ) :
    freeProp (allG M c s T (j + 1)) =
      (collect (levelAmplitude j) (fun w ↦
        freeProp (oneH (levelSide M j) c s (wordTriple M T j w)))).submatrix
        (splitAlias M j) (splitAlias M j) := by
  have hn : 3 ≤ 2 * levelSide M j := by have := level_side_ge M j; omega
  have hu (w) : det ((oneH (levelSide M j) c s (wordTriple M T j w)).map Jet2.c0) ≠ 0 :=
    det_ne_zero_of_posRe (posRe_blockDiagonal_vecOp_c0 (2 * levelSide M j) hn c s _)
  rw [fine_amplitude, free_reindex, collect_free _ (fun w ↦
    (oneH (levelSide M j) c s (wordTriple M T j w)).map (amplitudeJet (1 / 2))) hu]
  simp only [free_amplitude]

end

/-!
## The full intertwining estimate on all physical levels

The next side doubles before the common amplitude is inserted. A rearrangement
of columns places each two-scale defect in the parent direct sum. Its weighted
bound has one remaining power of the side.
-/

section
theorem reindex_difference {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    (K G : Matrix m m (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ)) (H P : Matrix n n (Jet2 ℂ))
    (e : l ≃ n) (z : Jet2 ℂ) :
    K * (G * Q.submatrix id e - z • (Q.submatrix id e * H.submatrix e e)) *
        P.submatrix e e =
      (K * (G * Q - z • (Q * H)) * P).submatrix id e := by
  rw [submatrix_mul_equiv]
  change (K * (G * Q - z • (Q * H))).submatrix id e * P.submatrix e e = _
  rw [submatrix_mul_equiv]

def towerDifference (M : ℕ) (c s : Bool) (T : Triple) (j : ℕ) :=
  let G := allG M c s T
  let Q := allQ M c T
  freeProp (G j) * (G j * Q j - constHom (4 : ℂ) • (Q j * G (j + 1))) *
    freeProp (G (j + 1))

theorem tower_difference_eq (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple) (j : ℕ) :
    let N := levelSide M j
    let P := wordTriple M T j
    towerDifference M c s T j =
      (collect (levelAmplitude j) (fun w ↦
        tripleDefect N c s (P w).1 (P w).2.1 (P w).2.2)).submatrix
          (Equiv.refl _) (splitAlias M j) := by
  intro N P
  let A := fun w ↦ oneG N c s (P w)
  let Q := fun w ↦ oneQ N c (P w)
  have hu (w) : det ((A w).map Jet2.c0) ≠ 0 :=
    vecOp_det_c0_ne_zero N (hm.trans (level_side_ge M j)) c s _ _ _
  have hq : allQ M c T j = (collect (levelAmplitude j) Q).submatrix id (splitAlias M j) := rfl
  dsimp only [towerDifference]
  rw [fine_free M hm, fine_amplitude, hq, reindex_difference,
    show allG M c s T j = collect (levelAmplitude j) A from rfl, collect_free _ A hu,
    collect_mul, collect_mul, collect_scale, collect_sub, collect_mul, collect_mul]
  rfl

theorem tower_second_defect (M : ℕ) (hm : 3 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ∃ φ : ℝ, 0 ≤ φ ∧ ∀ (c s : Bool) (T : Triple) (j : ℕ),
      jn (opLevelNorm (levelIdx M)) t j (j + 1) (towerDifference M c s T j) ≤ φ * 2 ^ j := by
  obtain ⟨B, C, hb, hc, h⟩ := scaled_positive
  have hd := defect_constant_nn
  let D := 64 * defectConstant
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(D + t * (B * M) + t ^ 2 * (C * (M : ℝ) ^ 2)) * M, by positivity, ?_⟩
  intro c s T j
  let N := levelSide M j
  let P := wordTriple M T j
  let A := fun w ↦ tripleDefect N c s (P w).1 (P w).2.1 (P w).2.2
  have hn : 3 ≤ N := hm.trans (level_side_ge M j)
  have hp (w) := h N hn c s (P w).1 (P w).2.1 (P w).2.2
  rw [tower_difference_eq M hm]
  exact (weighted_relabel (collect (levelAmplitude j) A) (Equiv.refl _)
    (splitAlias M j) t).le.trans (collect_linear_growth A M j ht hD hb hc
      (fun w ↦ scaled_zero N hn c s (P w).1 (P w).2.1 (P w).2.2)
      (fun w ↦ (hp w).1) (fun w ↦ (hp w).2))

end

open Filter
open scoped Topology
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

/-!
## Quantitative passage from the top propagator to the log determinant

Keep a geometric remainder through all three coefficient matrices. Inversion costs
a bounded factor because the limiting constant coefficient retains the strict floor
from the first penalty. The finite trace then preserves the exponent.
-/

section Rates

variable {r : ℝ}

def GeometricError {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : ℕ → E) (a : E) : Prop :=
  Tendsto x atTop (𝓝 a) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j - a‖ ≤ C * r ^ j

theorem limit_with_rate {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℕ → E} {B : ℝ} (hr : r < 1) (h : ∀ j, ‖x (j + 1) - x j‖ ≤ B * r ^ j) :
    ∃ a, GeometricError r x a := by
  have hp : 0 ≤ B := by simpa using (norm_nonneg _).trans (h 0)
  have hd (j : ℕ) : dist (x j) (x (j + 1)) ≤ B * r ^ j := by
    rw [dist_comm, dist_eq_norm]
    exact h j
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r B hr hd)
  refine ⟨a, ha, B / (1 - r), div_nonneg hp (sub_nonneg.mpr hr.le), fun j ↦ ?_⟩
  rw [← dist_eq_norm, div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto r B hr hd ha j

theorem GeometricError.bounded {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {a : E} (h : GeometricError r x a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j‖ ≤ C := by
  obtain ⟨C, hC⟩ := bddAbove_def.mp h.1.norm.bddAbove_range
  have ht (j : ℕ) : ‖x j‖ ≤ C := hC _ ⟨j, rfl⟩
  exact ⟨C, (norm_nonneg _).trans (ht 0), ht⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : ℕ → Matrix ι ι ℂ} {a b : Matrix ι ι ℂ}

theorem GeometricError.product (ha : GeometricError r A a) (hb : GeometricError r B b) :
    GeometricError r (fun j ↦ A j * B j) (a * b) := by
  obtain ⟨D, hd, hu⟩ := hb.bounded
  obtain ⟨C, hc, h⟩ := ha.2
  obtain ⟨K, hk, h'⟩ := hb.2
  refine ⟨ha.1.mul hb.1, C * D + ‖a‖ * K, by positivity, fun j ↦ ?_⟩
  have he : A j * B j - a * b = (A j - a) * B j + a * (B j - b) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (h j) (hu j) (norm_nonneg _) ((norm_nonneg _).trans (h j))))
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (h' j) (norm_nonneg _)))).trans_eq
      (by ring))

theorem GeometricError.inverse (ha : GeometricError r A a) (h : ∀ j, (A j).det ≠ 0)
    (h0 : a.det ≠ 0) : GeometricError r (fun j ↦ (A j)⁻¹) a⁻¹ := by
  have hi : Tendsto (fun j ↦ (A j)⁻¹) atTop (𝓝 a⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((((continuous_id.matrix_det).tendsto a).comp ha.1).inv₀ h0).smul
      (((continuous_id.matrix_adjugate).tendsto a).comp ha.1)
  obtain ⟨C, hC⟩ := bddAbove_def.mp hi.norm.bddAbove_range
  have hu (j : ℕ) : ‖(A j)⁻¹‖ ≤ C := hC _ ⟨j, rfl⟩
  have hc := (norm_nonneg _).trans (hu 0)
  obtain ⟨D, hd, he⟩ := ha.2
  refine ⟨hi, C * D * ‖a⁻¹‖, by positivity, fun j ↦ ?_⟩
  have eq : (A j)⁻¹ - a⁻¹ = (A j)⁻¹ * (a - A j) * a⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr h0), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h j)),
      Matrix.mul_one, Matrix.one_mul]
  rw [eq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h' := Matrix.l2_opNorm_mul (A j)⁻¹ (a - A j)
  rw [norm_sub_rev a] at h'
  exact (mul_le_mul_of_nonneg_right
    (h'.trans (mul_le_mul (hu j) (he j) (norm_nonneg _) hc)) (norm_nonneg _)).trans_eq (by ring)

theorem GeometricError.trace_error (ha : GeometricError r A a) :
    GeometricError r (fun j ↦ trace (A j)) (trace a) := by
  obtain ⟨C, hc, h⟩ := ha.2
  refine ⟨((continuous_id.matrix_trace).tendsto _).comp ha.1,
    Fintype.card ι * C, by positivity, fun j ↦ ?_⟩
  rw [← Matrix.trace_sub, Matrix.trace]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ ↦
    (norm_entry_le_opNorm (A j - a) i i).trans (h j))).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

theorem GeometricError.sub_complex {x y : ℕ → ℂ} {a b : ℂ} (hx : GeometricError r x a)
    (hy : GeometricError r y b) : GeometricError r (fun j ↦ x j - y j) (a - b) := by
  obtain ⟨C, hc, h⟩ := hx.2
  obtain ⟨D, hd, h'⟩ := hy.2
  refine ⟨hx.1.sub hy.1, C + D, by positivity, fun j ↦ ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h j) (h' j))

theorem GeometricError.scale_complex {x : ℕ → ℂ} {a : ℂ} (hx : GeometricError r x a) (c : ℂ) :
    GeometricError r (fun j ↦ c * x j) (c * a) := by
  obtain ⟨C, hc, h⟩ := hx.2
  refine ⟨hx.1.const_mul _, ‖c‖ * C, by positivity, fun j ↦ ?_⟩
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

end Rates

section QuantitativeTower

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

theorem components_with_rate (X : ℕ → Matrix (κ 0) (κ 0) (Jet2 ℂ))
    {t r B : ℝ} (ht : 0 < t) (hr : r < 1)
    (hx : ∀ j, jn (opLevelNorm κ) t 0 0 (X (j + 1) - X j) ≤ B * r ^ j) :
    ∃ A L D : Matrix (κ 0) (κ 0) ℂ,
      GeometricError r (fun j ↦ (X j).map Jet2.c0) A ∧
      GeometricError r (fun j ↦ (X j).map Jet2.c1) L ∧
      GeometricError r (fun j ↦ (X j).map Jet2.c2) D := by
  have h (j) := hx j
  simp only [jn, opLevelNorm_apply, map_c0_sub, Matrix.map_sub Jet2.c1 Jet2.sub_c1,
    Matrix.map_sub Jet2.c2 Jet2.sub_c2] at h
  have h0 (j) := norm_nonneg ((X (j + 1)).map Jet2.c0 - (X j).map Jet2.c0)
  have h1 (j) := mul_nonneg ht.le (norm_nonneg ((X (j + 1)).map Jet2.c1 - (X j).map Jet2.c1))
  have h2 (j) := mul_nonneg (sq_nonneg t)
    (norm_nonneg ((X (j + 1)).map Jet2.c2 - (X j).map Jet2.c2))
  obtain ⟨A, ha⟩ := limit_with_rate (x := fun j ↦ (X j).map Jet2.c0) (B := B) hr
    (fun j ↦ by linarith only [h j, h1 j, h2 j])
  obtain ⟨L, hl⟩ := limit_with_rate (x := fun j ↦ (X j).map Jet2.c1) (B := B / t) hr
    (fun j ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm _ t]
      linarith only [h j, h0 j, h2 j])
  obtain ⟨D, hd⟩ := limit_with_rate (x := fun j ↦ (X j).map Jet2.c2) (B := B / t ^ 2) hr
    (fun j ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht), mul_comm _ (t ^ 2)]
      linarith only [h j, h0 j, h1 j])
  exact ⟨A, L, D, ha, hl, hd⟩

variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

theorem top_rate_of_increments {t r B : ℝ} (ht : 0 < t) (hr : r < 1)
    (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0))
    (hx : ∀ j, jn (opLevelNorm κ) t 0 0
      (topInv κ Q Qd b G (j + 1) - topInv κ Q Qd b G j) ≤ B * r ^ j) :
    ∃ ℓ : ℂ, GeometricError r (fun j ↦ logDetJet2 (descend κ Q Qd b j (G j))) ℓ := by
  obtain ⟨A, L, D, h0, h1, h2⟩ := components_with_rate κ (topInv κ Q Qd b G) ht hr hx
  have hpos : PosRe A := by
    intro w hw
    have hf : (b 0)⁻¹ * nsq w ≤ reForm A w :=
      ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_reForm h0.1 w))
        fun j ↦ floor_topInv κ Q Qd b G hb hQd hG j w
    exact (mul_pos (inv_pos.mpr (hb 0)) (nsq_pos hw)).trans_le hf
  have hd (j) := det_ne_zero_of_posRe (inv_descend κ Q Qd b hb hQd j (G j) (hG j)).1
  have he (j) : ((topInv κ Q Qd b G j).map Jet2.c0).det ≠ 0 := by
    rw [topInv, map_c0_inv _ (hd j), det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hd j)
  have hi := h0.inverse he (det_ne_zero_of_posRe hpos)
  have hp := hi.product h1
  have ht2 := (hi.product h2).trace_error
  have ht1 := (hp.product hp).trace_error.scale_complex (1 / 2)
  have hg := (ht2.sub_complex ht1).scale_complex (-1)
  have hfun : (fun j ↦ logDetJet2 (descend κ Q Qd b j (G j))) =
      fun j ↦ -1 * logDetJet2 (topInv κ Q Qd b G j) := by
    funext j
    rw [topInv, logDetJet2_inv _ (hd j), neg_one_mul, neg_neg]
  rw [hfun]
  exact ⟨_, hg⟩

end QuantitativeTower

/-! ## Bound the entire tail after any number of integrations -/

theorem geometric_of_four_defects
    (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))
    {t r b₀ θ θ' α φ q : ℝ} (ht : 0 < t) (hr : r * 2 < 1)
    (hb₀ : 0 < b₀) (hb : ∀ k, b₀ ≤ b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0))
    (hrq : ∀ j, jn (opLevelNorm κ) t j (j + 1) (Q j) *
      jn (opLevelNorm κ) t (j + 1) j (Qd j) ≤ r)
    (hq : ∀ j, jn (opLevelNorm κ) t (j + 1) j (Qd j) ≤ q)
    (hθ : ∀ j, jn (opLevelNorm κ) t j j (1 - freeProp (G j) * G j) ≤ θ)
    (hθ' : ∀ j, jn (opLevelNorm κ) t j j (1 - G j * freeProp (G j)) ≤ θ')
    (hα : ∀ j, jn (opLevelNorm κ) t j j
      (freeProp (G j) * (constHom (4 : ℂ) • (Q j * Qd j) - 1)) ≤ α * 2 ^ j)
    (hφ : ∀ j, jn (opLevelNorm κ) t j (j + 1)
      (freeProp (G j) * (G j * Q j - constHom (4 : ℂ) • (Q j * G (j + 1))) *
        freeProp (G (j + 1))) ≤ φ * 2 ^ j) :
    ∃ ℓ : ℂ, GeometricError (r * 2) (fun j ↦ logDetJet2 (descend κ Q Qd b j (G j))) ℓ := by
  have hbp : ∀ k, 0 < b k := fun k ↦ hb₀.trans_le (hb k)
  let B := b₀⁻¹ + (1 + θ + θ ^ 2) * α + (1 + θ + θ ^ 2) * φ * (1 + θ' + θ' ^ 2) * q
  refine top_rate_of_increments κ Q Qd b G ht hr hbp hQd hG (B := B)
    (jn_topInv_succ_sub_le_growing κ Q Qd b G (opLevelNorm κ) ht.le hbp hQd hG hrq ?_)
  intro j
  have hp : jn (opLevelNorm κ) t j j (constHom (((b j : ℝ) : ℂ))⁻¹ •
      (1 : Matrix (κ j) (κ j) (Jet2 ℂ))) ≤ b₀⁻¹ := by
    refine (jn_opNorm_const_smul_one_le κ t j _).trans ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hbp j).le]
    exact inv_anti₀ hb₀ (hb j)
  refine (jn_stepDefect_le κ Q Qd b G (opLevelNorm κ) ht.le hG j (constHom (4 : ℂ))
    hp (jn_opNorm_one_le κ t j) (jn_opNorm_one_le κ t (j + 1)) (hθ j) (hθ' (j + 1))
    (hα j) (hφ j) (hq j)).trans ?_
  have hstep : b₀⁻¹ ≤ b₀⁻¹ * 2 ^ j :=
    le_mul_of_one_le_right (inv_nonneg.mpr hb₀.le) (one_le_pow₀ (by norm_num))
  unfold B
  linarith only [hstep]

/-! ## The two recursions of the Wilson instrument -/

open Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

/-- At each depth the same sharpness sequence is restricted to the levels in use.
The normalized scalar recursion has geometric ratio 35/36. -/
theorem scalar_convergence (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple)
    (b : ℕ → ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀) (hb : ∀ j, b₀ ≤ b j) :
    ∃ ℓ : ℂ, GeometricError (35 / 36) (fun j ↦ logDetJet2
      (descend (levelIdx M) (allQ M c T) (allQd M c T) b j (allG M c s T j))) ℓ := by
  let : NeZero M := ⟨by omega⟩
  obtain ⟨C, D, _, _, he⟩ := tower_inverse_errors
  have hi := he M hm towerWeight tower_weight_positive.le c s T
  obtain ⟨φ, _, hp⟩ := tower_second_defect M hm tower_weight_positive.le
  rw [show (35 / 36 : ℝ) = 35 / 72 * 2 by norm_num]
  exact geometric_of_four_defects (levelIdx M) (allQ M c T) (allQd M c T)
    b (allG M c s T) tower_weight_positive (r := 35 / 72) (by norm_num) hb₀ hb
    (all_adjoint M c T) (all_positive M hm c s T)
    (fun j ↦ (tower_contraction M c T j).1) (fun j ↦ (tower_contraction M c T j).2)
    (fun j ↦ (hi j).1) (fun j ↦ (hi j).2)
    (tower_first_defect M hm tower_weight_positive.le c s T) (hp c s T)

open Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

/-- The second coefficient of the top log determinant with the full matrix penalty.
The limit and its constant can depend on the base, spin, phase and sharpnesses.
The exponent is the same for every triple and every positive lower bound. -/
theorem matrix_penalty_convergence (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple)
    (b : ℕ → ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀) (hb : ∀ j, b₀ ≤ b j) :
    ∃ ℓ : ℂ, GeometricError (49 / 50) (fun j ↦ logDetJet2
      (vdescend (levelIdx M) (allP M c T) (allPd M c T) (allT M) b j (allG M c s T j))) ℓ := by
  let : NeZero M := ⟨by omega⟩
  obtain ⟨C, D, _, _, he⟩ := tower_inverse_errors
  have hi := he M hm w1 w1_pos.le c s T
  obtain ⟨φ, _, hp⟩ := tower_second_defect M hm w1_pos.le
  obtain ⟨h1, h2, h3, h4⟩ := defects_between_the_radii w1_pos.le M hm c s T (constHom (4 : ℂ))
    (fun j ↦ (hi j).1) (fun j ↦ (hi j).2) (tower_first_defect M hm w1_pos.le c s T) (hp c s T)
  have hq := jn_cQ_mul_jn_cQd_le w1_pos.le le_rfl M c T
  obtain ⟨ℓ, hl, K, hk, hK⟩ := geometric_of_four_defects (levelIdx M) (cQ M c T) (cQd M c T)
    b (cG M c s T) w1_pos (r := 49 / 100) (by norm_num) hb₀ hb
    (cQd_adjoint M c T) (cG_posRe M hm c s T) (fun j ↦ (hq j).1) (fun j ↦ (hq j).2)
    h1 h2 h3 h4
  have ht (k : ℕ) : det ((allT M k).map Jet2.c0) ≠ 0 := by
    rw [allT_c0, Matrix.det_one]
    exact one_ne_zero
  have hv (j : ℕ) : logDetJet2
      (vdescend (levelIdx M) (allP M c T) (allPd M c T) (allT M) b j (allG M c s T j)) =
      logDetJet2 (descend (levelIdx M) (cQ M c T) (cQd M c T) b j (cG M c s T j)) +
        2 * logDetJet2 (allT M 0) := by
    have h := logDetJet2_vdescend (levelIdx M) (allP M c T) (allPd M c T)
      (allT M) b ht j (allG M c s T j)
    rw [conjQ_eq, conjQd_eq] at h
    exact h (det_ne_zero_of_posRe
      (inv_descend (levelIdx M) (cQ M c T) (cQd M c T) b (fun k ↦ hb₀.trans_le (hb k))
        (cQd_adjoint M c T) j (cG M c s T j) (cG_posRe M hm c s T j)).1)
  simp only [hv]
  refine ⟨ℓ + 2 * logDetJet2 (allT M 0), hl.add_const _, K, hk, fun j ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, show (49 / 50 : ℝ) = 49 / 100 * 2 by norm_num]
  exact hK j

/-- In the original sharpness convention the normalized penalty uses eight times
the sharpness. The tail bound holds at every depth, including zero. -/
theorem centred_wilson_logDetJet2 (M : ℕ) (hm : 3 ≤ M) (c s : Bool) (T : Triple)
    (a : ℕ → ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ j, a₀ ≤ a j) :
    let x := fun j ↦ logDetJet2 (vdescend (levelIdx M) (allP M c T) (allPd M c T)
      (allT M) (fun k ↦ 8 * a k) j (allG M c s T j))
    ∃ ℓ : ℂ, Tendsto x atTop (𝓝 ℓ) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j - ℓ‖ ≤ C * (49 / 50) ^ j :=
  matrix_penalty_convergence M hm c s T (fun k ↦ 8 * a k)
    (b₀ := 8 * a₀) (by positivity) (fun j ↦ mul_le_mul_of_nonneg_left (ha j) (by norm_num))

/-- Summing over all base momenta and a finite set of colour channels preserves
the geometric rate. The index allows coincident triples and either switch.
The number of summands and the base are fixed as the depth increases. -/
theorem summed_wilson_logDetJet2 {ι : Type*} [Fintype ι] (M : ℕ) (hm : 3 ≤ M)
    (c s : ι → Bool) (T : ι → Triple) (z : ι → ℂ)
    (a : ℕ → ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ j, a₀ ≤ a j) :
    let x := fun i j ↦ logDetJet2 (vdescend (levelIdx M) (allP M (c i) (T i))
      (allPd M (c i) (T i)) (allT M) (fun k ↦ 8 * a k) j (allG M (c i) (s i) (T i) j))
    ∃ ℓ : ι → ℂ, GeometricError (49 / 50) (fun j ↦ ∑ i, z i * x i j) (∑ i, z i * ℓ i) := by
  intro x
  have hx (i : ι) : ∃ L : ℂ, GeometricError (49 / 50) (x i) L :=
    centred_wilson_logDetJet2 M hm (c i) (s i) (T i) a ha₀ ha
  choose L hL using hx
  have h (i : ι) := (hL i).scale_complex (z i)
  choose C hc hC using fun i ↦ (h i).2
  refine ⟨L, tendsto_finsetSum _ (fun i _ ↦ (h i).1), ∑ i, C i,
    sum_nonneg (fun i _ ↦ hc i), fun j ↦ ?_⟩
  rw [← sum_sub_distrib, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hC i j)

end
end Aperanton.ConvergenceOfTheCentredWilsonTowerAtSecondOrder4D
