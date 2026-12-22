/-
  Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
  The centred block step of root 1584 applied a second time, to the coarse operators it
  generates, with the matrix penalty of root 1556 at both levels: both operators of the second
  step have forms of positive real part at zero amplitude, the second-order coefficients of
  the sixty-four determinants add to those of the nine fluctuation operators and of the last
  coarse operator plus the corrections of the radii of both levels, and the response of the
  coarse field to a source is the inverse penalty plus the fine propagator read by the map, at
  each level. The same step in the convention of the tower of roots 1517, 1518, 1563, 1564 and
  1585: a real sharpness `8 a` and the maps divided by `√8` and multiplied by the roots of the
  radii.
-/
import Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
import Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

set_option linter.style.header false

/-!
# Two centred steps with the variable penalty, and the response to a source

## What it binds
Root 1556's `positive_step`, `telescope_variable_sharpness`, `penalty`, `radii`, `radiusJet`,
`phaseVariance`, `penalty_c0`, `penalty_logDet`, `correction`; root 1584's step (`centredP` of
root 1560 with `penalty M a`); root 1513's `posRe_blockDiagonal`, `map_c0_blockDiagonal`,
`logDetJet2_blockDiagonal`, `posRe_blockDiagonal_vecOp_c0`, `vecOp_det_c0_ne_zero`; root 1509's
`PosRe`, `isUnit_det_of_c0`, `det_ne_zero_of_posRe`, `map_c0_mul`; root 1514's `jetAdjoint`,
`aliasTriple`, `map_c0_jetAdjoint`; root 1585's `opNorm_normalised_centredP_mul_adjoint_le`;
root 1247's `vecOp`, `Jet2`, `constHom`.

## The statements it supplies
The order of work of 2026-12-19 at the snapshot `51ab8ce06a`
(`hand_20261210b/proofplan_1219/PLAN.pasted.md`), its first test on the one-loop instrument and
its items 5 and 6.
* The first test (the centred step applied a second time to the interaction it generates,
  with a source): `centred_step_of_posRe` holds the step of root 1584 for every fine operator
  whose form has positive real part at zero amplitude, in the place of the free operators of
  root 1584; `centred_two_steps` applies it to the eight coarse operators of the first steps.
* Item 5 (the change of convention when the reading is divided by `√8`) and the last sentence
  of item 6 (the recursion for a variable penalty): the tower theorems of roots 1518, 1563,
  1564 and 1585 take a real sharpness `b k` (their fields `b`, `hb`) and maps with the field
  `hQd : (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ`. `centred_rung_eq_scalar` and
  `centred_coarse_eq_scalar` write the step with the matrix penalty `penalty M a`, for every
  fine operator, as the step of the tower at the real sharpness `8 a` with the maps `normQ`,
  `normQd`; `normQd_c0` is the field `hQd` for them, and
  `opNorm_normQ_c0_mul_normQd_c0_le` is the zero-amplitude half of the field `hr` with the
  number `17/36`.
* The scalar-penalty form of the response is root 1509's `inv_coarse_eq_propagator`;
  `inv_coarse_variable` is its form for a matrix penalty.

## What it proves
* `TC1` (`inv_coarse_variable`). THE RESPONSE TO A SOURCE. For matrices of jets over a field,
  a fine operator `H`, maps `P`, `Pd` and a penalty `D`, with `H`, `D` and `R = H + Pd D P`
  invertible at zero amplitude: `(D − D P R⁻¹ Pd D)⁻¹ = D⁻¹ + P H⁻¹ Pd`.
* `TC2` (`rung_conj`, `coarse_conj`, `inv_blockDiagonal`). Over a commutative ring, for a
  penalty `a • (Td T)` and scalars with `b (v v) = a`:
  `H + Pd (a • Td T) P = H + b • ((v • Pd Td) (v • T P))`, and for every matrix `X`,
  `a • Td T − (a • Td T) P X Pd (a • Td T)
     = (v v) • Td (b • 1 − (b b) • (v • T P) X (v • Pd Td)) T`.
  The inverse of a block diagonal matrix with invertible blocks is the block diagonal of the
  inverses.
* `TC3` (`rootJet`, `rootJet_mul_self`, `rootRadii`, `rootRadii_mul_self`, `rootRadii_c0`,
  `penalty_eq_root`). The jet `(1, 0, −v/4)`, `v` the variance of the first phase coefficients
  of the 192 paths of a coarse link, has the radius jet `(1, 0, −v/2)` of root 1556 as its
  square; `penalty M a = a • (rootRadii M)²`, and `rootRadii M` is the unit at zero amplitude.
* `TC4` (`normQ`, `normQd`, `centred_rung_eq_scalar`, `centred_coarse_eq_scalar`, `normQ_c0`,
  `normQd_c0`, `opNorm_normQ_c0_mul_normQd_c0_le`). With
  `normQ = (1/√8) • rootRadii M * centredP` and `normQd = (1/√8) • centredP† * rootRadii M`:
  for every fine operator `H`, `H + P† (penalty M a) P = H + (8 a) • normQd normQ`; for every
  `X`, `penalty M a − (penalty M a) P X P† (penalty M a)
     = (1/8) • rootRadii M ((8 a) • 1 − (8 a)² • normQ X normQd) rootRadii M`;
  at zero amplitude `normQ` is `(1/√8) • centredP`, `normQd` is its conjugate transpose, and
  the product of their operator norms is at most `17/36`.
* `TC5` (`centred_step_of_posRe`, `centred_two_steps`). For a fine operator `H` of positive
  real form at zero amplitude and `a > 0`, with `P = centredP M`, `D = penalty M a`,
  `R = H + P† D P`, `S = D − D P R⁻¹ P† D`: `R` and `S` have positive real forms at zero
  amplitude, `logDetJet2 H = logDetJet2 R + logDetJet2 S + correction M`, and
  `S⁻¹ = D⁻¹ + P H⁻¹ P†`. Twice, at a side `M ≥ 2`, `a₁, a₂ > 0`: from the free operators `B`
  of the sixty-four triples at the side `4M`, the eight first steps to the side `2M`
  (`R₁ k`, `S₁ k`), and the second step to the side `M` on the block diagonal of the `S₁ k`
  (`R₂`, `S₂`): `R₂` and `S₂` have positive real forms at zero amplitude,
  `Σ_k Σ_j logDetJet2 (B k j) = Σ_k logDetJet2 (R₁ k) + logDetJet2 R₂ + logDetJet2 S₂
     + 8 · correction (2M) + correction M`, and
  `S₂⁻¹ = D₂⁻¹ + P₂ (blockDiagonal_k (D₁⁻¹ + P₁ k (blockDiagonal (B k))⁻¹ P₁ k†)) P₂†`.

## From which hypotheses
`TC1`: the three determinants at zero amplitude are not zero. `TC2`: `b (v v) = a`; invertible
blocks. `TC3`, `TC4`: none (`M ≥ 1` for the norms). `TC5`: `a > 0` and a fine operator of
positive real form at zero amplitude; for the two steps `M ≥ 2`, `a₁ > 0`, `a₂ > 0`.

## The constants at the values their hypotheses force
`17/36 = 0.472`. The real sharpness of the tower convention is `8 a` and the coarse operator of
the matrix penalty is an eighth of the tower's, between two copies of `rootRadii M`, whose
second order on a coarse link is `−v/4`. The corrections are half the sums of the variances
over the coarse links of a level (`correction`), eight times at the side `2M` for the eight
first steps and once at the side `M`.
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
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open scoped Matrix.Norms.L2Operator

namespace Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

/-! ## TC1. The response of the coarse field to a source, for a matrix penalty -/

section Response

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {F : Type*} [Field F]

/-- `TC1` (`inv_coarse_variable`). THE RESPONSE TO A SOURCE: for a fine operator `H`, maps `P`,
`Pd` and a penalty matrix `D`, all three of `H`, `D` and `H + Pd D P` invertible at zero
amplitude, the inverse of the coarse operator `D − D P (H + Pd D P)⁻¹ Pd D` is the inverse
penalty plus the fine propagator read by the map. -/
theorem inv_coarse_variable (H : Matrix n n (Jet2 F)) (P : Matrix m n (Jet2 F))
    (Pd : Matrix n m (Jet2 F)) (D : Matrix m m (Jet2 F))
    (hH : det (H.map Jet2.c0) ≠ 0) (hD : det (D.map Jet2.c0) ≠ 0)
    (hR : det ((H + Pd * D * P).map Jet2.c0) ≠ 0) :
    (D - D * P * (H + Pd * D * P)⁻¹ * (Pd * D))⁻¹ = D⁻¹ + P * H⁻¹ * Pd := by
  have hHu := isUnit_det_of_c0 H hH
  have hDu := isUnit_det_of_c0 D hD
  have hRu := isUnit_det_of_c0 (H + Pd * D * P) hR
  generalize hRdef : H + Pd * D * P = R at hRu ⊢
  apply Matrix.inv_eq_right_inv
  have e1 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDu
  have hPDP : Pd * (D * (P * (H⁻¹ * Pd))) = R * (H⁻¹ * Pd) - Pd := by
    rw [← hRdef, Matrix.add_mul, ← Matrix.mul_assoc H, Matrix.mul_nonsing_inv H hHu,
      Matrix.one_mul, add_sub_cancel_left]
    simp only [Matrix.mul_assoc]
  have e2 : R⁻¹ * (Pd * (D * (P * (H⁻¹ * Pd)))) = H⁻¹ * Pd - R⁻¹ * Pd := by
    rw [hPDP, Matrix.mul_sub, ← Matrix.mul_assoc R⁻¹ R, Matrix.nonsing_inv_mul R hRu,
      Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [e1, e2, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_sub]
  abel

end Response

/-! ## TC2. A matrix penalty that is a scalar times a product is a scalar penalty of the
conjugated maps -/

section Conjugation

/-- `TC2` (`rung_conj`). With the penalty `a • (Td * T)` and scalars `b`, `v` with
`b * (v * v) = a`, the fluctuation operator is the one of the scalar penalty `b` with the
maps `v • (T * P)` and `v • (Pd * Td)`. -/
theorem rung_conj {m n : Type*} [Fintype m] {A : Type*} [CommRing A] (H : Matrix n n A)
    (P : Matrix m n A) (Pd : Matrix n m A) (T Td : Matrix m m A) {a b v : A} (h : b * (v * v) = a) :
    H + Pd * (a • (Td * T)) * P = H + b • ((v • (Pd * Td)) * (v • (T * P))) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, h]

/-- `TC2` (`coarse_conj`). With the same penalty and scalars, and any matrix `X` in the place
of the inverse of the fluctuation operator, the coarse operator is `v * v` times the coarse
operator of the scalar penalty `b` with the conjugated maps, between `Td` and `T`. -/
theorem coarse_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] {A : Type*}
    [CommRing A] (P : Matrix m n A) (Pd : Matrix n m A) (X : Matrix n n A)
    (T Td : Matrix m m A) {a b v : A} (h : b * (v * v) = a) :
    a • (Td * T) - a • (Td * T) * P * X * (Pd * (a • (Td * T)))
      = (v * v) • (Td * (b • (1 : Matrix m m A)
          - (b * b) • ((v • (T * P)) * X * (v • (Pd * Td)))) * T) := by
  subst h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    smul_smul, Matrix.mul_one, Matrix.mul_assoc]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- The inverse of a block diagonal matrix with invertible blocks. -/
theorem inv_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    {A : Type*} [CommRing A] (N : o → Matrix m m A)
    (h : ∀ k, IsUnit (det (N k))) :
    (Matrix.blockDiagonal N)⁻¹ = Matrix.blockDiagonal fun k ↦ (N k)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal_mul]
  have e : (fun k ↦ N k * (N k)⁻¹) = fun _ ↦ (1 : Matrix m m A) :=
    funext fun k ↦ Matrix.mul_nonsing_inv _ (h k)
  rw [e]
  exact Matrix.blockDiagonal_one

end Conjugation

/-! ## TC3. The roots of the radii -/

section Roots

variable (M : ℕ)

/-- The jet whose square is the radius jet of root 1556: value one, no first order, and the
second order minus a quarter of the variance of the first phase coefficients. -/
noncomputable def rootJet (μ : Fin 4) (X : Fin M) : Jet2 ℂ := ⟨1, 0, -(phaseVariance M μ X : ℂ) / 4⟩

/-- `TC3` (`rootJet_mul_self`). The square of the root jet is the radius jet. -/
theorem rootJet_mul_self (μ : Fin 4) (X : Fin M) :
    rootJet M μ X * rootJet M μ X = radiusJet M μ X := by
  apply Jet2.ext
  · simp [rootJet, radiusJet]
  · simp [rootJet, radiusJet]
  · simp only [rootJet, radiusJet, Jet2.mul_c2]
    ring

/-- The diagonal matrix of the root jets. -/
noncomputable def rootRadii : Matrix (Idx M) (Idx M) (Jet2 ℂ) :=
  Matrix.diagonal fun i ↦ rootJet M i.1 i.2

/-- `TC3` (`rootRadii_mul_self`). The square of the matrix of the roots is the matrix of the
radii. -/
theorem rootRadii_mul_self : rootRadii M * rootRadii M = radii M := by
  unfold rootRadii radii
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact rootJet_mul_self M i.1 i.2

/-- `TC3` (`rootRadii_c0`). At zero amplitude the matrix of the roots is the unit. -/
theorem rootRadii_c0 : (rootRadii M).map Jet2.c0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [rootRadii, rootJet]
  · simp [rootRadii, h]

/-- `TC3` (`penalty_eq_root`). The penalty of root 1556 is the scalar `a` times the square of
the matrix of the roots. -/
theorem penalty_eq_root (a : ℝ) :
    penalty M a = constHom ((a : ℝ) : ℂ) • (rootRadii M * rootRadii M) := by
  rw [rootRadii_mul_self]
  rfl

end Roots

/-! ## TC4. The centred step with the variable penalty in the scalar convention of the tower -/

section Scalar

/-- The centred map in the convention of the tower: divided by `√8` and multiplied on the
coarse side by the roots of the radii. -/
noncomputable def normQ (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) :
    Matrix (Idx M) ((Fin 4 × Fin (2 * M)) × Fin 8) (Jet2 ℂ) :=
  constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) • (rootRadii M * centredP M c n2 n3 n4)

/-- The map back in the convention of the tower. -/
noncomputable def normQd (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) :
    Matrix ((Fin 4 × Fin (2 * M)) × Fin 8) (Idx M) (Jet2 ℂ) :=
  constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) • (jetAdjoint (centredP M c n2 n3 n4) * rootRadii M)

private lemma sqrt8_mul_self : ((Real.sqrt 8 : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) = 8 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt8_mul_self :
    (((Real.sqrt 8 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 8 : ℝ) : ℂ))⁻¹ = (8 : ℂ)⁻¹ := by
  rw [← mul_inv, sqrt8_mul_self]

private lemma scal (a : ℝ) :
    constHom (((8 * a : ℝ)) : ℂ)
        * (constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) * constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹))
      = (constHom ((a : ℝ) : ℂ) : Jet2 ℂ) := by
  rw [← map_mul, ← map_mul, inv_sqrt8_mul_self]
  congr 1
  push_cast
  ring

private lemma vv :
    (constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) * constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) : Jet2 ℂ)
      = constHom ((8 : ℂ)⁻¹) := by
  rw [← map_mul, inv_sqrt8_mul_self]

private lemma bb (x : ℂ) : (constHom x * constHom x : Jet2 ℂ) = constHom (x ^ 2) := by
  rw [← map_mul, pow_two]

/-- `TC4` (`centred_rung_eq_scalar`). For every fine operator `H`, the fluctuation operator of
the centred step with the penalty `penalty M a` is the fluctuation operator of the tower at the
real sharpness `8 a` with the maps `normQ`, `normQd`. -/
theorem centred_rung_eq_scalar (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (a : ℝ)
    (H : Matrix ((Fin 4 × Fin (2 * M)) × Fin 8) ((Fin 4 × Fin (2 * M)) × Fin 8) (Jet2 ℂ)) :
    H + jetAdjoint (centredP M c n2 n3 n4) * penalty M a * centredP M c n2 n3 n4
      = H + constHom (((8 * a : ℝ)) : ℂ) • (normQd M c n2 n3 n4 * normQ M c n2 n3 n4) := by
  rw [penalty_eq_root]
  exact rung_conj H _ _ _ _ (scal a)

/-- `TC4` (`centred_coarse_eq_scalar`). For every matrix `X` in the place of the inverse of
the fluctuation operator, the coarse operator of the centred step with the penalty
`penalty M a` is an eighth of the coarse operator of the tower at the real sharpness `8 a`
with the maps `normQ`, `normQd`, between two copies of the matrix of the roots. -/
theorem centred_coarse_eq_scalar (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (a : ℝ)
    (X : Matrix ((Fin 4 × Fin (2 * M)) × Fin 8) ((Fin 4 × Fin (2 * M)) × Fin 8) (Jet2 ℂ)) :
    penalty M a - penalty M a * centredP M c n2 n3 n4 * X
        * (jetAdjoint (centredP M c n2 n3 n4) * penalty M a)
      = constHom ((8 : ℂ)⁻¹) • (rootRadii M
          * (constHom (((8 * a : ℝ)) : ℂ) • (1 : Matrix (Idx M) (Idx M) (Jet2 ℂ))
            - constHom ((((8 * a : ℝ)) : ℂ) ^ 2)
              • (normQ M c n2 n3 n4 * X * normQd M c n2 n3 n4)) * rootRadii M) := by
  unfold normQ normQd
  rw [penalty_eq_root, coarse_conj (centredP M c n2 n3 n4) (jetAdjoint (centredP M c n2 n3 n4)) X
    (rootRadii M) (rootRadii M) (scal a), vv, bb]

/-- `TC4` (`normQ_c0`). At zero amplitude the map of the tower is the centred map divided by
`√8`. -/
theorem normQ_c0 (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) :
    (normQ M c n2 n3 n4).map Jet2.c0
      = (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) • (centredP M c n2 n3 n4).map Jet2.c0 := by
  unfold normQ
  rw [map_c0_constHom_smul, map_c0_mul, rootRadii_c0, Matrix.one_mul]

/-- `TC4` (`normQd_c0`). At zero amplitude the map back of the tower is the conjugate
transpose of its map: the field `hQd` of roots 1518, 1563, 1564 and 1585. -/
theorem normQd_c0 (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) :
    (normQd M c n2 n3 n4).map Jet2.c0 = ((normQ M c n2 n3 n4).map Jet2.c0)ᴴ := by
  rw [normQ_c0]
  unfold normQd
  rw [map_c0_constHom_smul, map_c0_mul, rootRadii_c0, Matrix.mul_one, map_c0_jetAdjoint,
    Matrix.conjTranspose_smul]
  congr 1
  simp

/-- `TC4` (`opNorm_normQ_c0_mul_normQd_c0_le`). At zero amplitude the product of the operator
norms of the two maps of the tower is at most `17/36`. -/
theorem opNorm_normQ_c0_mul_normQd_c0_le (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ) :
    ‖(normQ M c n2 n3 n4).map Jet2.c0‖ * ‖(normQd M c n2 n3 n4).map Jet2.c0‖ ≤ 17 / 36 := by
  rw [normQd_c0, normQ_c0]
  exact opNorm_normalised_centredP_mul_adjoint_le M c n2 n3 n4

end Scalar

/-! ## TC5. The centred step on every fine operator of positive real form, and twice -/

section Twice

/-- `TC5` (`centred_step_of_posRe`). THE CENTRED STEP ON EVERY FINE OPERATOR: for a fine
operator `H` whose form has positive real part at zero amplitude and `a > 0`, with
`P` the centred map, `D = penalty M a`, `R = H + P† D P` and `S = D − D P R⁻¹ P† D`: both
operators have forms of positive real part at zero amplitude, the second-order coefficient of
`H` is that of `R` plus that of `S` plus the correction of the radii, and the inverse of `S`
is the inverse penalty plus the fine propagator read by the map. -/
theorem centred_step_of_posRe (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) {a : ℝ} (ha : 0 < a)
    (H : Matrix ((Fin 4 × Fin (2 * M)) × Fin 8) ((Fin 4 × Fin (2 * M)) × Fin 8) (Jet2 ℂ))
    (hH : PosRe (H.map Jet2.c0)) :
    let P := centredP M c n2 n3 n4
    let D := penalty M a
    let R := H + jetAdjoint P * D * P
    let S := D - D * P * R⁻¹ * (jetAdjoint P * D)
    PosRe (R.map Jet2.c0) ∧ PosRe (S.map Jet2.c0) ∧
      logDetJet2 H = logDetJet2 R + logDetJet2 S + (correction M : ℂ) ∧
      S⁻¹ = D⁻¹ + P * H⁻¹ * jetAdjoint P := by
  intro P D R S
  obtain ⟨hr, hs, he⟩ := positive_step H P D ha (penalty_c0 M a) hH
  have hd : det (D.map Jet2.c0) ≠ 0 := by
    rw [show D.map Jet2.c0 = _ from penalty_c0 M a, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  refine ⟨hr, hs, ?_, ?_⟩
  · rw [he, show logDetJet2 D = _ from penalty_logDet M ha, sub_neg_eq_add]
  · exact inv_coarse_variable H P (jetAdjoint P) D (det_ne_zero_of_posRe hH) hd
      (det_ne_zero_of_posRe hr)

/-- `TC5` (`centred_two_steps`). THE CENTRED STEP APPLIED TWICE: from the free operators of
the instrument at the side `4M`, through the eight centred steps to the side `2M` with the
penalty `penalty (2M) a₁`, and the centred step to the side `M` with the penalty
`penalty M a₂` applied to the eight coarse operators the first steps generate. Both operators
of the second step have forms of positive real part at zero amplitude; the second-order
coefficients of the sixty-four determinants are those of the eight fluctuation operators of
the first steps, of the fluctuation operator and of the coarse operator of the second step,
plus eight times the correction of the radii at the side `2M` and the correction at the side
`M`; and the inverse of the last coarse operator is the inverse penalty plus the reading, by
the second map, of the inverse penalties and of the free propagators read by the first maps. -/
theorem centred_two_steps (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let T := aliasTriple M n2 n3 n4
    let T₁ := fun k' ↦ aliasTriple (2 * M) (T k').1 (T k').2.1 (T k').2.2
    let B := fun k' k ↦ vecOp (complexPhases (2 * (2 * M))) (2 * (2 * M)) c s
      (T₁ k' k).1 (T₁ k' k).2.1 (T₁ k' k).2.2
    let P₁ := fun k' ↦ centredP (2 * M) c (T k').1 (T k').2.1 (T k').2.2
    let D₁ := penalty (2 * M) a₁
    let R₁ := fun k' ↦ Matrix.blockDiagonal (B k') + jetAdjoint (P₁ k') * D₁ * P₁ k'
    let S₁ := fun k' ↦ D₁ - D₁ * P₁ k' * (R₁ k')⁻¹ * (jetAdjoint (P₁ k') * D₁)
    let P₂ := centredP M c n2 n3 n4
    let D₂ := penalty M a₂
    let R₂ := Matrix.blockDiagonal S₁ + jetAdjoint P₂ * D₂ * P₂
    let S₂ := D₂ - D₂ * P₂ * R₂⁻¹ * (jetAdjoint P₂ * D₂)
    PosRe (R₂.map Jet2.c0) ∧ PosRe (S₂.map Jet2.c0) ∧
      (∑ k' : Fin 8, ∑ k : Fin 8, logDetJet2 (B k' k)
        = ∑ k' : Fin 8, logDetJet2 (R₁ k') + logDetJet2 R₂ + logDetJet2 S₂
          + 8 * (correction (2 * M) : ℂ) + (correction M : ℂ)) ∧
      S₂⁻¹ = D₂⁻¹ + P₂ * (Matrix.blockDiagonal fun k' ↦
        D₁⁻¹ + P₁ k' * (Matrix.blockDiagonal (B k'))⁻¹ * jetAdjoint (P₁ k')) * jetAdjoint P₂ := by
  intro T T₁ B P₁ D₁ R₁ S₁ P₂ D₂ R₂ S₂
  have hN : 3 ≤ 2 * (2 * M) := by omega
  have hB : ∀ k', PosRe ((Matrix.blockDiagonal (B k')).map Jet2.c0) := fun k' ↦
    posRe_blockDiagonal_vecOp_c0 (2 * (2 * M)) hN c s (T₁ k')
  have step1 := fun k' ↦ centred_step_of_posRe (2 * M) c (T k').1 (T k').2.1 (T k').2.2 ha₁
    (Matrix.blockDiagonal (B k')) (hB k')
  have hS₁ : ∀ k', PosRe ((S₁ k').map Jet2.c0) := fun k' ↦ (step1 k').2.1
  have hH₂ : PosRe ((Matrix.blockDiagonal S₁).map Jet2.c0) := by
    rw [map_c0_blockDiagonal]
    exact posRe_blockDiagonal _ hS₁
  obtain ⟨hr, hs, he, hi⟩ := centred_step_of_posRe M c n2 n3 n4 ha₂
    (Matrix.blockDiagonal S₁) hH₂
  refine ⟨hr, hs, ?_, ?_⟩
  · have hsum : ∀ k', ∑ k : Fin 8, logDetJet2 (B k' k)
        = logDetJet2 (R₁ k') + logDetJet2 (S₁ k') + (correction (2 * M) : ℂ) := fun k' ↦ by
      rw [← logDetJet2_blockDiagonal (B k') fun k ↦ vecOp_det_c0_ne_zero (2 * (2 * M)) hN c s
        (T₁ k' k).1 (T₁ k' k).2.1 (T₁ k' k).2.2]
      exact (step1 k').2.2.1
    have hS : logDetJet2 (Matrix.blockDiagonal S₁) = ∑ k', logDetJet2 (S₁ k') :=
      logDetJet2_blockDiagonal S₁ fun k' ↦ det_ne_zero_of_posRe (hS₁ k')
    rw [Finset.sum_congr rfl fun k' _ ↦ hsum k', Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← hS, he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · have hinv : (Matrix.blockDiagonal S₁)⁻¹ = Matrix.blockDiagonal fun k' ↦
        D₁⁻¹ + P₁ k' * (Matrix.blockDiagonal (B k'))⁻¹ * jetAdjoint (P₁ k') := by
      rw [inv_blockDiagonal S₁ fun k' ↦
        isUnit_det_of_c0 (S₁ k') (det_ne_zero_of_posRe (hS₁ k'))]
      exact congrArg Matrix.blockDiagonal (funext fun k' ↦ (step1 k').2.2.2)
    rw [hi, hinv]

end Twice

end Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
