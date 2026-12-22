/-
  Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D
  The tower of block steps with the matrix penalty `b k • (T k * T k)` at every depth is,
  between two copies of the radii `T 0` of the depth zero, the scalar tower of root 1517 with
  the maps taken between the radii of their two sides. On the one-loop instrument, with the
  centred maps divided by `√8` and the roots of the radii of the 192 paths at every depth:
  that identity at every depth; the map fields of root 1585 for the maps between the radii;
  and the convergence of the second-order coefficient at the top of the tower with the matrix
  penalty, from the four defect bounds and a floor of the sharpnesses.
-/
import Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

set_option linter.style.header false

/-!
# The tower with the matrix penalty is the scalar tower of the maps between the radii

## What it binds
Root 1517's `descend`, `descend_succ`, `inv_descend`; root 1518's `jn`, `jn_mul_le`,
`jn_nonneg`; root 1585's `opLevelNorm`, `opNorm_one_le`,
`tendsto_logDetJet2_top_of_free_bounds_opNorm`; root 1564's `freeProp`; root 1597's
`coarse_conj`, `rootRadii`, `normQ`, `normQd`, `normQd_c0`,
`opNorm_normQ_c0_mul_normQd_c0_le`; root 1556's `phaseVariance`; root 1247's `logDetJet2`,
`jetLog2_mul`, `jetLog2_det`, `det_c0`; root 1509's `map_c0_mul`, `isUnit_det_of_c0`,
`det_ne_zero_of_posRe`; root 1614's `coefficientNorm`; root 1618's `amplitudeJet`,
`levelAmplitude`, `level_range`, `amplitude_mul`; root 1619's `phaseCost`,
`phase_variance_le`; root 1628's `allQ`, `allQd`, `allG`, `levelIdx`, `all_adjoint`,
`all_positive`; root 1661's `towerWeight`, `tower_weight_positive`, `tower_contraction` (the
fields `hr` and `hq` on root 1628's tower).

## The statements it supplies
The order of work of 2026-12-19 at the snapshot `51ab8ce06a`
(`hand_20261210b/proofplan_1219/PLAN.pasted.md`), item 6, its last sentences: "Root 1585 uses
scalar sharpnesses. For a variable penalty, prove the corresponding recursion".
* THE RECURSION FOR THE VARIABLE PENALTY: `vstep_conj` (one step between two radii),
  `vdescend_eq_descend` (every depth, any tower of matrices of jets with invertible radii),
  `centred_tower_eq_descend` (the one-loop instrument: the centred maps divided by `√8`, the
  roots of the radii of root 1597 on every joined triple at the amplitude of the depth).
  Root 1597 holds one step and two steps; the tower theorems of roots 1517, 1518, 1563, 1564
  and 1585 are stated for `descend`, with real sharpnesses.
* THE FIELDS OF ROOT 1585'S `tendsto_logDetJet2_top_of_free_bounds_opNorm` FOR THE MAPS BETWEEN
  THE RADII (`cQ`, `cQd`) AND THE FREE OPERATORS BETWEEN THE INVERSE RADII (`cG`): `hQd`
  (`cQd_adjoint`), `hG` (`cG_posRe`), `hr` and `hq` with `g = 2`, `r = 49/100`
  (`jn_cQ_mul_jn_cQd_le`). `tendsto_logDetJet2_top_matrixPenalty` is that theorem for the
  tower with the matrix penalty, from the hypotheses `hθ`, `hθ'`, `hα`, `hφ` on `cG`, `cQ`,
  `cQd` and a floor of the sharpnesses.
* THE CHANGE OF CONVENTION OF THE READING (item 5): `vstep_unit`, the step with the maps
  multiplied by a scalar `v` and the penalty `D` is the step of the maps themselves with the
  penalty `(v v) • D`, divided by `v v`.

## What it proves
* `VP1` (`vstep`, `vstep_conj`, `inv_mul_mul_mul_inv`, `vstep_unit`). With
  `vstep D P Pd H = D − D P (H + Pd D P)⁻¹ Pd D`: for a scalar jet `β`, a matrix `T` and an
  invertible matrix `T'`,
  `vstep (β • T T) P Pd H = T (β • 1 − (β β) • Q̃ (T'⁻¹ H T'⁻¹ + β • Q̃d Q̃)⁻¹ Q̃d) T` with
  `Q̃ = T P T'⁻¹` and `Q̃d = T'⁻¹ Pd T`.
* `VP2` (`vdescend`, `conjQ`, `conjQd`, `conj_step_eq`, `vdescend_eq_descend`). With
  invertible radii `Tm k`, for every depth `J` and every fine operator `H`:
  `vdescend κ P Pd Tm b J H = Tm 0 * descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J
     ((Tm J)⁻¹ * H * (Tm J)⁻¹) * Tm 0`.
* `VP3` (`logDetJet2_mul`, `logDetJet2_conj`, `logDetJet2_vdescend`,
  `tendsto_logDetJet2_vdescend`). The second-order coefficient of the log determinant is
  additive on products of matrices invertible at zero amplitude; at the top of the tower with
  the matrix penalties it is the one of the tower of the conjugated maps plus twice that of
  `Tm 0`; a limit of the one gives a limit of the other.
* `VP4` (`diagJet`, `inv_diagJet`, `diagJet_c0`, `diagJet_c1`, `diagJet_c2`,
  `coefficientNorm_diagJet_le`, `coefficientNorm_mono`, `jn_opLevelNorm_eq`). The diagonal
  matrix of the jets `(1, 0, v i)` has the inverse with `−v`, the coefficient matrices `1`,
  `0`, `diagonal v`, and the weighted bound at most `1 + t² V`. Root 1518's `jn` with root
  1585's operator level norm is root 1614's `coefficientNorm`.
* `VP5` (`allT`, `allV`, `allT_eq_diagJet`, `oneP`, `onePd`, `allP`, `allPd`, `allQ_eq`,
  `allQd_eq`, `cQ`, `cQd`, `cG`, `centred_tower_eq_descend`). `allT M j` is the block diagonal
  of `rootRadii` over the words of the depth at the amplitude `2⁻ʲ`, the diagonal of the jets
  `(1, 0, −4⁻ʲ v/4)`; `allQ = allT * allP` and `allQd = allPd * allT`; with
  `cQ k = allQ k * (allT (k + 1))⁻¹`, `cQd k = (allT (k + 1))⁻¹ * allQd k`:
  `vdescend (levelIdx M) allP allPd allT b J H
     = allT 0 * descend (levelIdx M) cQ cQd b J ((allT J)⁻¹ * H * (allT J)⁻¹) * allT 0`.
* `VP6` (`cQd_adjoint`, `cG_posRe`, `norm_allV_le`, `w1`, `coefficientNorm_inv_allT_le`,
  `jn_cQ_mul_jn_cQd_le`). With `w1` the smaller of root 1661's `towerWeight` and
  `1 / (1 + 1000 phaseCost²)`: at every weight `0 ≤ t ≤ w1` the inverse roots of the radii
  have the weighted bound at most `1001/1000`, the product of the weighted bounds of `cQ` and
  `cQd` in the operator level norm is at most `49/100`, and the bound of `cQd` at most
  `1001/1000`.
* `VP7` (`tendsto_logDetJet2_top_matrixPenalty`). For `M ≥ 3`, a weight `0 < t ≤ w1`,
  sharpnesses with a positive floor and the four defect bounds of root 1585 for `cG`, `cQ`,
  `cQd` with the growth `2 ^ J`: the second-order coefficient of the log determinant of
  `vdescend (levelIdx M) allP allPd allT b J (allG J)` converges as `J` grows.

## From which hypotheses
`VP1`: `T'` of unit determinant. `VP2`: every `Tm k` of unit determinant. `VP3`: the radii and
the operator at the top of the conjugated tower invertible at zero amplitude. `VP4`, `VP5`:
none. `VP6`: a side `M ≥ 1`. `VP7`: `M ≥ 3` (root 1628's `all_positive`), `0 < t ≤ w1`,
`0 < b₀ ≤ b k`, and the four defect bounds on `cG`, `cQ`, `cQd`.

## The constants at the values their hypotheses force
`35/72 · (1001/1000)² = 0.4871 ≤ 49/100`, and `49/100 · 2 = 0.98 < 1`. The second orders of
the roots of the radii at the depth `j` are at most `4⁻ʲ phaseCost²` in modulus,
`phaseCost = 13¹⁰ = 1.38 · 10¹¹` (root 1619). `matrixCost = 6.5 · 10¹⁸⁸` (root 1648), so
`towerWeight = 1/(432 (1 + matrixCost)) = 3.6 · 10⁻¹⁹²` (root 1661),
`1/(1 + 1000 phaseCost²) = 5.3 · 10⁻²⁶`, and `w1 = towerWeight`. A second-order coefficient
read at the weight `t` through root 1518's
`norm_entry_le` carries the factor `1/t²`, about `10³⁸³` at `t = w1`: the statements of this
module give the convergence at the top, with constants of that size.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

namespace Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

/-! ## VP1. One block step with a matrix penalty, between two radii -/

section Step

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `VP1` (`vstep`). The coarse operator of a block step with the penalty matrix `D`, the maps
`P`, `Pd` and the fine operator `H`: `D − D P (H + Pd D P)⁻¹ Pd D`. -/
noncomputable def vstep (D : Matrix m m (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ))
    (Pd : Matrix n m (Jet2 ℂ)) (H : Matrix n n (Jet2 ℂ)) : Matrix m m (Jet2 ℂ) :=
  D - D * P * (H + Pd * D * P)⁻¹ * (Pd * D)

/-- `VP1` (`vstep_conj`). ONE STEP BETWEEN TWO RADII. With the penalty `β • (T * T)` on the
coarse side and an invertible matrix `T'` on the fine side, the coarse operator is, between
two copies of `T`, the coarse operator of the scalar penalty `β` with the maps
`T * P * T'⁻¹` and `T'⁻¹ * Pd * T` on the fine operator `T'⁻¹ * H * T'⁻¹`. -/
theorem vstep_conj (β : Jet2 ℂ) (T : Matrix m m (Jet2 ℂ)) (T' : Matrix n n (Jet2 ℂ))
    (hT' : IsUnit T'.det) (P : Matrix m n (Jet2 ℂ)) (Pd : Matrix n m (Jet2 ℂ))
    (H : Matrix n n (Jet2 ℂ)) :
    vstep (β • (T * T)) P Pd H
      = T * (β • (1 : Matrix m m (Jet2 ℂ))
          - (β * β) • ((T * P * T'⁻¹)
              * (T'⁻¹ * H * T'⁻¹ + β • ((T'⁻¹ * Pd * T) * (T * P * T'⁻¹)))⁻¹
              * (T'⁻¹ * Pd * T))) * T := by
  have hY : T'⁻¹ * H * T'⁻¹ + β • ((T'⁻¹ * Pd * T) * (T * P * T'⁻¹))
      = T'⁻¹ * (H + Pd * (β • (T * T)) * P) * T'⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  unfold vstep
  rw [hY]
  generalize H + Pd * (β • (T * T)) * P = R
  have hYinv : (T'⁻¹ * R * T'⁻¹)⁻¹ = T' * R⁻¹ * T' := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv T' hT']
    exact (Matrix.mul_assoc _ _ _).symm
  have hmid : (T * P * T'⁻¹) * (T' * R⁻¹ * T') * (T'⁻¹ * Pd * T)
      = (T * P) * R⁻¹ * (Pd * T) := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hT', Matrix.mul_nonsing_inv_cancel_left _ _ hT']
  rw [hYinv, hmid, coarse_conj P Pd R⁻¹ T T (a := β) (b := β) (v := 1) (by ring)]
  simp only [one_mul, one_smul]

/-- A matrix between an invertible matrix and its inverse on both sides. -/
theorem inv_mul_mul_mul_inv (T S : Matrix m m (Jet2 ℂ)) (hT : IsUnit T.det) :
    T⁻¹ * (T * S * T) * T⁻¹ = S := by
  calc T⁻¹ * (T * S * T) * T⁻¹ = (T⁻¹ * T) * S * (T * T⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = S := by
        rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul,
          Matrix.mul_one]

omit [DecidableEq m] in
/-- `VP1` (`vstep_unit`). THE CHANGE OF CONVENTION OF THE READING: with the maps multiplied by
a scalar `v` and the penalty `D`, the coarse operator is the one of the maps themselves with
the penalty `(v * v) • D`, divided by `v * v`: for `u` with `u * (v * v) = 1`,
`vstep D (v • P) (v • Pd) H = u • vstep ((v * v) • D) P Pd H`. -/
theorem vstep_unit (D : Matrix m m (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ))
    (Pd : Matrix n m (Jet2 ℂ)) (H : Matrix n n (Jet2 ℂ)) {u v : Jet2 ℂ}
    (huv : u * (v * v) = 1) :
    vstep D (v • P) (v • Pd) H = u • vstep ((v * v) • D) P Pd H := by
  unfold vstep
  have e1 : H + v • Pd * D * (v • P) = H + Pd * ((v * v) • D) * P := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e1]
  generalize (H + Pd * ((v * v) • D) * P)⁻¹ = X
  have e2 : D * (v • P) * X * (v • Pd * D) = (v * v) • (D * P * X * (Pd * D)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have e3 : (v * v) • D * P * X * (Pd * ((v * v) • D))
      = ((v * v) * (v * v)) • (D * P * X * (Pd * D)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e2, e3, smul_sub, smul_smul, smul_smul, huv, one_smul]
  have e4 : u * (v * v * (v * v)) = v * v := by
    calc u * (v * v * (v * v)) = (u * (v * v)) * (v * v) := by ring
      _ = v * v := by rw [huv, one_mul]
  rw [e4]

end Step

/-! ## VP2. The descent with the matrix penalties is the descent of the conjugated maps -/

section Descent

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
  (P : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Pd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
  (Tm : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)

/-- `VP2` (`vdescend`). The operator at the top after the block steps from the level `k`, the
step to the level `j` having the matrix penalty `b j • (Tm j * Tm j)` and the maps `P j`,
`Pd j`. -/
noncomputable def vdescend :
    (k : ℕ) → Matrix (κ k) (κ k) (Jet2 ℂ) → Matrix (κ 0) (κ 0) (Jet2 ℂ)
  | 0, H => H
  | k + 1, H => vdescend k
      (vstep (constHom ((b k : ℝ) : ℂ) • (Tm k * Tm k)) (P k) (Pd k) H)

theorem vdescend_succ (k : ℕ) (H : Matrix (κ (k + 1)) (κ (k + 1)) (Jet2 ℂ)) :
    vdescend κ P Pd Tm b (k + 1) H = vdescend κ P Pd Tm b k
      (vstep (constHom ((b k : ℝ) : ℂ) • (Tm k * Tm k)) (P k) (Pd k) H) :=
  rfl

/-- `VP2` (`conjQ`). The map of the level `k` between the radii of its two sides. -/
noncomputable def conjQ (k : ℕ) : Matrix (κ k) (κ (k + 1)) (Jet2 ℂ) :=
  Tm k * P k * (Tm (k + 1))⁻¹

/-- `VP2` (`conjQd`). The map back of the level `k` between the radii of its two sides. -/
noncomputable def conjQd (k : ℕ) : Matrix (κ (k + 1)) (κ k) (Jet2 ℂ) :=
  (Tm (k + 1))⁻¹ * Pd k * Tm k

/-- `VP2` (`conj_step_eq`). One step with the matrix penalty, taken between the inverse radii
of its coarse side, is the step of root 1517's tower with the real sharpness `b J` and the
conjugated maps, on the fine operator taken between the inverse radii of the fine side. -/
theorem conj_step_eq (hT : ∀ k, IsUnit (Tm k).det) (J : ℕ)
    (H : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ)) :
    (Tm J)⁻¹ * vstep (constHom ((b J : ℝ) : ℂ) • (Tm J * Tm J)) (P J) (Pd J) H * (Tm J)⁻¹
      = constHom ((b J : ℝ) : ℂ) • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))
        - constHom (((b J : ℝ) : ℂ) ^ 2)
          • (conjQ κ P Tm J * ((Tm (J + 1))⁻¹ * H * (Tm (J + 1))⁻¹
              + constHom ((b J : ℝ) : ℂ) • (conjQd κ Pd Tm J * conjQ κ P Tm J))⁻¹
            * conjQd κ Pd Tm J) := by
  have e2 : constHom ((b J : ℝ) : ℂ) * constHom ((b J : ℝ) : ℂ)
      = constHom (((b J : ℝ) : ℂ) ^ 2) := by
    rw [sq, map_mul]
  rw [vstep_conj _ (Tm J) (Tm (J + 1)) (hT (J + 1)), inv_mul_mul_mul_inv _ _ (hT J), e2]
  rfl

/-- `VP2` (`vdescend_eq_descend`). THE RECURSION FOR THE MATRIX PENALTY AT EVERY DEPTH. With
invertible radii `Tm k`, the operator at the top after the steps with the matrix penalties
`b k • (Tm k * Tm k)` from the level `J` is, between two copies of `Tm 0`, the operator at the
top of root 1517's tower with the real sharpnesses `b k` and the conjugated maps
`Tm k * P k * (Tm (k + 1))⁻¹`, `(Tm (k + 1))⁻¹ * Pd k * Tm k`, from the fine operator taken
between the inverse radii of the level `J`. -/
theorem vdescend_eq_descend (hT : ∀ k, IsUnit (Tm k).det) (J : ℕ) :
    ∀ H : Matrix (κ J) (κ J) (Jet2 ℂ),
      vdescend κ P Pd Tm b J H
        = Tm 0 * descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J ((Tm J)⁻¹ * H * (Tm J)⁻¹)
            * Tm 0 := by
  induction J with
  | zero =>
    intro H
    change H = Tm 0 * ((Tm 0)⁻¹ * H * (Tm 0)⁻¹) * Tm 0
    calc H = (Tm 0 * (Tm 0)⁻¹) * H * ((Tm 0)⁻¹ * Tm 0) := by
          rw [Matrix.mul_nonsing_inv _ (hT 0), Matrix.nonsing_inv_mul _ (hT 0),
            Matrix.one_mul, Matrix.mul_one]
      _ = Tm 0 * ((Tm 0)⁻¹ * H * (Tm 0)⁻¹) * Tm 0 := by
          simp only [Matrix.mul_assoc]
  | succ J ih =>
    intro H
    rw [vdescend_succ, ih, descend_succ, conj_step_eq κ P Pd Tm b hT J H]

end Descent

/-! ## VP3. The second-order coefficient of the log determinant along the recursion -/

section LogDet

/-- `VP3` (`logDetJet2_mul`). The second-order coefficient of the log determinant of a product
of two matrices invertible at zero amplitude is the sum of the two. -/
theorem logDetJet2_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n (Jet2 ℂ))
    (hA : det (A.map Jet2.c0) ≠ 0) (hB : det (B.map Jet2.c0) ≠ 0) :
    logDetJet2 (A * B) = logDetJet2 A + logDetJet2 B := by
  have hAB : det ((A * B).map Jet2.c0) ≠ 0 := by
    rw [map_c0_mul, Matrix.det_mul]
    exact mul_ne_zero hA hB
  have hA0 : (det A).c0 ≠ 0 := by
    rw [det_c0]
    exact hA
  have hB0 : (det B).c0 ≠ 0 := by
    rw [det_c0]
    exact hB
  rw [← jetLog2_det _ hAB, Matrix.det_mul, jetLog2_mul hA0 hB0, jetLog2_det _ hA,
    jetLog2_det _ hB]

/-- `VP3` (`logDetJet2_conj`). Between two copies of a matrix `T`, the second-order coefficient
gains twice that of `T`. -/
theorem logDetJet2_conj {n : Type*} [Fintype n] [DecidableEq n] (T D : Matrix n n (Jet2 ℂ))
    (hT : det (T.map Jet2.c0) ≠ 0) (hD : det (D.map Jet2.c0) ≠ 0) :
    logDetJet2 (T * D * T) = logDetJet2 D + 2 * logDetJet2 T := by
  have hTD : det ((T * D).map Jet2.c0) ≠ 0 := by
    rw [map_c0_mul, Matrix.det_mul]
    exact mul_ne_zero hT hD
  rw [logDetJet2_mul _ _ hTD hT, logDetJet2_mul _ _ hT hD]
  ring

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
  (P : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Pd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
  (Tm : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)

/-- `VP3` (`logDetJet2_vdescend`). The second-order coefficient at the top of the tower with
the matrix penalties is the one at the top of the tower of the conjugated maps plus twice that
of the radii of the level zero. -/
theorem logDetJet2_vdescend (hT : ∀ k, det ((Tm k).map Jet2.c0) ≠ 0) (J : ℕ)
    (H : Matrix (κ J) (κ J) (Jet2 ℂ))
    (hD : det ((descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J
      ((Tm J)⁻¹ * H * (Tm J)⁻¹)).map Jet2.c0) ≠ 0) :
    logDetJet2 (vdescend κ P Pd Tm b J H)
      = logDetJet2 (descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J ((Tm J)⁻¹ * H * (Tm J)⁻¹))
        + 2 * logDetJet2 (Tm 0) := by
  rw [vdescend_eq_descend κ P Pd Tm b (fun k ↦ isUnit_det_of_c0 _ (hT k)) J H,
    logDetJet2_conj _ _ (hT 0) hD]

/-- `VP3` (`tendsto_logDetJet2_vdescend`). If the second-order coefficient at the top of the
tower of the conjugated maps converges, the one at the top of the tower with the matrix
penalties converges, to the limit plus twice the coefficient of the radii of the level zero. -/
theorem tendsto_logDetJet2_vdescend (hT : ∀ k, det ((Tm k).map Jet2.c0) ≠ 0)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))
    (hD : ∀ J, det ((descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J
      ((Tm J)⁻¹ * G J * (Tm J)⁻¹)).map Jet2.c0) ≠ 0) {ℓ : ℂ}
    (h : Tendsto (fun J ↦ logDetJet2 (descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J
      ((Tm J)⁻¹ * G J * (Tm J)⁻¹))) atTop (𝓝 ℓ)) :
    Tendsto (fun J ↦ logDetJet2 (vdescend κ P Pd Tm b J (G J))) atTop
      (𝓝 (ℓ + 2 * logDetJet2 (Tm 0))) := by
  have e : (fun J ↦ logDetJet2 (vdescend κ P Pd Tm b J (G J)))
      = fun J ↦ logDetJet2 (descend κ (conjQ κ P Tm) (conjQd κ Pd Tm) b J
          ((Tm J)⁻¹ * G J * (Tm J)⁻¹)) + 2 * logDetJet2 (Tm 0) :=
    funext fun J ↦ logDetJet2_vdescend κ P Pd Tm b hT J (G J) (hD J)
  rw [e]
  exact h.add_const _

end LogDet

/-! ## VP4. Unit diagonal matrices of jets and the weighted bound -/

section Diag

open scoped Matrix.Norms.L2Operator
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `VP4` (`diagJet`). The diagonal matrix of the jets `(1, 0, v i)`. -/
def diagJet (v : ι → ℂ) : Matrix ι ι (Jet2 ℂ) := Matrix.diagonal fun i ↦ (⟨1, 0, v i⟩ : Jet2 ℂ)

theorem diagJet_mul (v w : ι → ℂ) : diagJet v * diagJet w = diagJet (v + w) := by
  unfold diagJet
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  apply Jet2.ext
  · simp [Jet2.mul_c0]
  · simp [Jet2.mul_c1]
  · simp only [Jet2.mul_c2, Pi.add_apply]
    ring

omit [Fintype ι] in
theorem diagJet_zero : diagJet (0 : ι → ℂ) = 1 := by
  unfold diagJet
  rw [← Matrix.diagonal_one]
  rfl

theorem diagJet_mul_neg (v : ι → ℂ) : diagJet v * diagJet (-v) = 1 := by
  rw [diagJet_mul, add_neg_cancel, diagJet_zero]

theorem isUnit_det_diagJet (v : ι → ℂ) : IsUnit (diagJet v).det :=
  Matrix.isUnit_det_of_right_inverse (diagJet_mul_neg v)

/-- `VP4` (`inv_diagJet`). The inverse of the diagonal of the jets `(1, 0, v i)` is the diagonal
of the jets `(1, 0, −v i)`. -/
theorem inv_diagJet (v : ι → ℂ) : (diagJet v)⁻¹ = diagJet (-v) :=
  Matrix.inv_eq_right_inv (diagJet_mul_neg v)

omit [Fintype ι] in
theorem diagJet_c0 (v : ι → ℂ) : (diagJet v).map Jet2.c0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagJet]
  · simp [diagJet, h]

omit [Fintype ι] in
theorem diagJet_c1 (v : ι → ℂ) : (diagJet v).map Jet2.c1 = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagJet]
  · simp [diagJet, h]

omit [Fintype ι] in
theorem diagJet_c2 (v : ι → ℂ) : (diagJet v).map Jet2.c2 = Matrix.diagonal v := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagJet]
  · simp [diagJet, h]

/-- `VP4` (`coefficientNorm_diagJet_le`). The weighted bound of root 1614 of the diagonal of
the jets `(1, 0, v i)` is at most `1 + t² V`, `V` a bound of the moduli of the `v i`. -/
theorem coefficientNorm_diagJet_le {t V : ℝ} (hV : 0 ≤ V) (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ V) :
    coefficientNorm t (diagJet v) ≤ 1 + t ^ 2 * V := by
  have h0 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := opNorm_one_le
  have h2 : ‖v‖ ≤ V := (pi_norm_le_iff_of_nonneg hV).mpr hv
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  unfold coefficientNorm
  rw [diagJet_c0, diagJet_c1, diagJet_c2, norm_zero, mul_zero, add_zero,
    Matrix.l2_opNorm_diagonal]
  linarith

theorem coefficientNorm_nonneg' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {t : ℝ}
    (ht : 0 ≤ t) (A : Matrix m n (Jet2 ℂ)) : 0 ≤ coefficientNorm t A := by
  unfold coefficientNorm
  positivity

theorem coefficientNorm_mono {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (A : Matrix m n (Jet2 ℂ)) :
    coefficientNorm t A ≤ coefficientNorm t' A := by
  unfold coefficientNorm
  have h1 := mul_le_mul_of_nonneg_right htt (norm_nonneg (A.map Jet2.c1))
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (norm_nonneg (A.map Jet2.c2))
  linarith

/-- `VP4` (`jn_opLevelNorm_eq`). The weighted bound of root 1518 with the operator level norm
of root 1585 is the weighted bound of root 1614. -/
theorem jn_opLevelNorm_eq (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (t : ℝ) (i j : ℕ) (A : Matrix (κ i) (κ j) (Jet2 ℂ)) :
    jn (opLevelNorm κ) t i j A = coefficientNorm t A :=
  rfl

end Diag

/-! ## VP5. The tower of the instrument with the matrix penalty of the radii -/

section Instrument

open scoped Matrix.Norms.L2Operator
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

/-- `VP5` (`allT`). The roots of the radii of the 192 paths at the depth `j`, on every joined
triple, at the amplitude of the depth. -/
noncomputable def allT (M j : ℕ) : Matrix (levelIdx M j) (levelIdx M j) (Jet2 ℂ) :=
  (Matrix.blockDiagonal fun _ : Word j ↦ rootRadii (levelSide M j)).map
    (amplitudeJet (levelAmplitude j))

/-- `VP5` (`allV`). The second orders of the roots of the radii at the depth `j`. -/
noncomputable def allV (M j : ℕ) (i : levelIdx M j) : ℂ :=
  -(((levelAmplitude j : ℝ) : ℂ) ^ 2 * (phaseVariance (levelSide M j) i.1.1 i.1.2 : ℂ)) / 4

theorem allT_eq_diagJet (M j : ℕ) : allT M j = diagJet (allV M j) := by
  unfold allT diagJet rootRadii
  rw [Matrix.blockDiagonal_diagonal, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext i
  apply Jet2.ext
  · rfl
  · change ((levelAmplitude j : ℝ) : ℂ) * 0 = 0
    exact mul_zero _
  · change ((levelAmplitude j : ℝ) : ℂ) ^ 2
        * (-(phaseVariance (levelSide M j) i.1.1 i.1.2 : ℂ) / 4)
      = -(((levelAmplitude j : ℝ) : ℂ) ^ 2 * (phaseVariance (levelSide M j) i.1.1 i.1.2 : ℂ)) / 4
    ring

theorem isUnit_det_allT (M j : ℕ) : IsUnit (allT M j).det := by
  rw [allT_eq_diagJet]
  exact isUnit_det_diagJet _

theorem inv_allT (M j : ℕ) : (allT M j)⁻¹ = diagJet (-allV M j) := by
  rw [allT_eq_diagJet, inv_diagJet]

theorem allT_c0 (M j : ℕ) : (allT M j).map Jet2.c0 = 1 := by
  rw [allT_eq_diagJet, diagJet_c0]

/-- `VP5` (`oneP`). The centred map of one triple divided by `√8`. -/
noncomputable def oneP (N : ℕ) (c : Bool) (T : Triple) :
    Matrix (Idx N) (Idx (2 * N) × Fin 8) (Jet2 ℂ) :=
  constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) • centredP N c T.1 T.2.1 T.2.2

/-- `VP5` (`onePd`). The adjoint of the centred map of one triple divided by `√8`. -/
noncomputable def onePd (N : ℕ) (c : Bool) (T : Triple) :
    Matrix (Idx (2 * N) × Fin 8) (Idx N) (Jet2 ℂ) :=
  constHom (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) • jetAdjoint (centredP N c T.1 T.2.1 T.2.2)

theorem oneQ_eq (N : ℕ) (c : Bool) (T : Triple) : oneQ N c T = rootRadii N * oneP N c T := by
  unfold oneQ oneP normQ
  rw [Matrix.mul_smul]

theorem oneQd_eq (N : ℕ) (c : Bool) (T : Triple) :
    oneQd N c T = onePd N c T * rootRadii N := by
  unfold oneQd onePd normQd
  rw [Matrix.smul_mul]

/-- `VP5` (`allP`). The centred maps of the depth `j`, divided by `√8`, on every joined triple,
at the amplitude of the depth. -/
noncomputable def allP (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    Matrix (levelIdx M j) (levelIdx M (j + 1)) (Jet2 ℂ) :=
  ((Matrix.blockDiagonal fun w ↦ oneP (levelSide M j) c (wordTriple M T j w)).submatrix
    (Equiv.refl _) (splitAlias M j)).map (amplitudeJet (levelAmplitude j))

/-- `VP5` (`allPd`). The adjoints of the centred maps of the depth `j`, divided by `√8`. -/
noncomputable def allPd (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    Matrix (levelIdx M (j + 1)) (levelIdx M j) (Jet2 ℂ) :=
  ((Matrix.blockDiagonal fun w ↦ onePd (levelSide M j) c (wordTriple M T j w)).submatrix
    (splitAlias M j) (Equiv.refl _)).map (amplitudeJet (levelAmplitude j))

/-- `VP5` (`allQ_eq`). The map of root 1628's tower at the depth `j` is the centred maps of the
depth, divided by `√8`, after the roots of the radii of the depth. -/
theorem allQ_eq (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    allQ M c T j = allT M j * allP M c T j := by
  have h : (Matrix.blockDiagonal fun w : Word j ↦ oneQ (levelSide M j) c (wordTriple M T j w))
      = Matrix.blockDiagonal (fun _ : Word j ↦ rootRadii (levelSide M j))
        * Matrix.blockDiagonal fun w : Word j ↦
            oneP (levelSide M j) c (wordTriple M T j w) := by
    rw [← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext fun w ↦ oneQ_eq _ _ _)
  unfold allQ allT allP
  rw [h, ← amplitude_mul]
  rfl

theorem allQd_eq (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    allQd M c T j = allPd M c T j * allT M j := by
  have h : (Matrix.blockDiagonal fun w : Word j ↦
        oneQd (levelSide M j) c (wordTriple M T j w))
      = (Matrix.blockDiagonal fun w : Word j ↦ onePd (levelSide M j) c (wordTriple M T j w))
        * Matrix.blockDiagonal fun _ : Word j ↦ rootRadii (levelSide M j) := by
    rw [← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext fun w ↦ oneQd_eq _ _ _)
  unfold allQd allT allPd
  rw [h, ← amplitude_mul]
  rfl

/-- `VP5` (`cQ`). The map of the depth `k` after the inverse roots of the radii of the finer
depth. -/
noncomputable def cQ (M : ℕ) (c : Bool) (T : Triple) (k : ℕ) :
    Matrix (levelIdx M k) (levelIdx M (k + 1)) (Jet2 ℂ) :=
  allQ M c T k * (allT M (k + 1))⁻¹

/-- `VP5` (`cQd`). The map back of the depth `k` before the inverse roots of the radii of the
finer depth. -/
noncomputable def cQd (M : ℕ) (c : Bool) (T : Triple) (k : ℕ) :
    Matrix (levelIdx M (k + 1)) (levelIdx M k) (Jet2 ℂ) :=
  (allT M (k + 1))⁻¹ * allQd M c T k

/-- `VP5` (`cG`). The free operator of the depth `J` between the inverse roots of its radii. -/
noncomputable def cG (M : ℕ) (c s : Bool) (T : Triple) (J : ℕ) :
    Matrix (levelIdx M J) (levelIdx M J) (Jet2 ℂ) :=
  (allT M J)⁻¹ * allG M c s T J * (allT M J)⁻¹

theorem conjQ_eq (M : ℕ) (c : Bool) (T : Triple) :
    conjQ (levelIdx M) (allP M c T) (allT M) = cQ M c T := by
  funext k
  unfold conjQ cQ
  rw [allQ_eq]

theorem conjQd_eq (M : ℕ) (c : Bool) (T : Triple) :
    conjQd (levelIdx M) (allPd M c T) (allT M) = cQd M c T := by
  funext k
  unfold conjQd cQd
  rw [allQd_eq, Matrix.mul_assoc]

/-- `VP5` (`centred_tower_eq_descend`). THE TOWER OF THE CENTRED STEPS WITH THE MATRIX PENALTY
OF THE RADII, AT EVERY DEPTH. On the one-loop instrument, with the centred maps divided by
`√8` and the penalty `b k • (allT M k * allT M k)` at the depth `k`, the operator at the top
after the steps from the depth `J` is, between two copies of the roots of the radii of the
depth zero, the operator at the top of root 1517's tower with the real sharpnesses `b k` and
the maps `cQ`, `cQd`, from the fine operator between the inverse roots of the radii of the
depth `J`. -/
theorem centred_tower_eq_descend (M : ℕ) (c : Bool) (T : Triple) (b : ℕ → ℝ) (J : ℕ)
    (H : Matrix (levelIdx M J) (levelIdx M J) (Jet2 ℂ)) :
    vdescend (levelIdx M) (allP M c T) (allPd M c T) (allT M) b J H
      = allT M 0 * descend (levelIdx M) (cQ M c T) (cQd M c T) b J
          ((allT M J)⁻¹ * H * (allT M J)⁻¹) * allT M 0 := by
  rw [vdescend_eq_descend (levelIdx M) (allP M c T) (allPd M c T) (allT M) b
    (isUnit_det_allT M) J H, conjQ_eq, conjQd_eq]

/-! ## VP6. The fields of the maps between the radii -/

theorem cQ_c0 (M : ℕ) (c : Bool) (T : Triple) (k : ℕ) :
    (cQ M c T k).map Jet2.c0 = (allQ M c T k).map Jet2.c0 := by
  unfold cQ
  rw [map_c0_mul, inv_allT, diagJet_c0, Matrix.mul_one]

theorem cQd_c0 (M : ℕ) (c : Bool) (T : Triple) (k : ℕ) :
    (cQd M c T k).map Jet2.c0 = (allQd M c T k).map Jet2.c0 := by
  unfold cQd
  rw [map_c0_mul, inv_allT, diagJet_c0, Matrix.one_mul]

/-- `VP6` (`cQd_adjoint`). The field `hQd` for the maps between the radii. -/
theorem cQd_adjoint (M : ℕ) (c : Bool) (T : Triple) (k : ℕ) :
    (cQd M c T k).map Jet2.c0 = ((cQ M c T k).map Jet2.c0)ᴴ := by
  rw [cQd_c0, cQ_c0, all_adjoint]

/-- `VP6` (`cG_posRe`). The field `hG` for the free operators between the inverse radii. -/
theorem cG_posRe (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (J : ℕ) :
    PosRe ((cG M c s T J).map Jet2.c0) := by
  unfold cG
  rw [map_c0_mul, map_c0_mul, inv_allT, diagJet_c0, Matrix.one_mul, Matrix.mul_one]
  exact all_positive M hM c s T J

theorem norm_allV_le (M j : ℕ) (i : levelIdx M j) : ‖allV M j i‖ ≤ phaseCost ^ 2 := by
  obtain ⟨ha0, ha1⟩ := level_range j
  have hv0 := phaseVariance_nonneg (levelSide M j) i.1.1 i.1.2
  have hv := phase_variance_le (levelSide M j) i.1.1 i.1.2
  have ha2 : levelAmplitude j ^ 2 ≤ 1 := pow_le_one₀ ha0.le ha1
  have hm : levelAmplitude j ^ 2 * phaseVariance (levelSide M j) i.1.1 i.1.2
      ≤ 1 * (2 * phaseCost) ^ 2 := mul_le_mul ha2 hv hv0 zero_le_one
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  unfold allV
  rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hv0, h4]
  linarith

/-- `VP6` (`w1`). The weight of the jets for the maps between the radii: the smaller of the
weight of root 1661 and `1 / (1 + 1000 phaseCost²)`. -/
noncomputable def w1 : ℝ := min towerWeight (1 / (1 + 1000 * phaseCost ^ 2))

theorem w1_pos : 0 < w1 := lt_min tower_weight_positive (by positivity)

theorem w1_le_towerWeight : w1 ≤ towerWeight := min_le_left _ _

theorem sq_mul_le_of_le_w1 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ w1) :
    t ^ 2 * phaseCost ^ 2 ≤ 1 / 1000 := by
  have hP : (0 : ℝ) ≤ phaseCost ^ 2 := sq_nonneg _
  have hd : (0 : ℝ) < 1 + 1000 * phaseCost ^ 2 := by positivity
  have h1 : t ≤ 1 / (1 + 1000 * phaseCost ^ 2) := ht1.trans (min_le_right _ _)
  have h3 : t * (1 + 1000 * phaseCost ^ 2) ≤ 1 := by rwa [le_div_iff₀ hd] at h1
  have ht' : t ≤ 1 := by nlinarith
  have h2 : t ^ 2 ≤ t := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 hP
  nlinarith

/-- `VP6` (`coefficientNorm_inv_allT_le`). At every weight `0 ≤ t ≤ w1` the inverse roots of the
radii of a depth have the weighted bound at most `1001/1000`. -/
theorem coefficientNorm_inv_allT_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ w1) (M j : ℕ) :
    coefficientNorm t ((allT M j)⁻¹) ≤ 1001 / 1000 := by
  rw [inv_allT]
  have h := coefficientNorm_diagJet_le (t := t) (sq_nonneg phaseCost) (-allV M j) fun i ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact norm_allV_le M j i
  have h2 := sq_mul_le_of_le_w1 ht ht1
  linarith

/-- `VP6` (`jn_cQ_mul_jn_cQd_le`). THE FIELDS `hr` AND `hq` OF ROOT 1585 FOR THE MAPS BETWEEN
THE RADII: at every weight `0 ≤ t ≤ w1`, in the operator level norm, the product of the
weighted bounds of `cQ` and `cQd` is at most `49/100` at every depth and the bound of `cQd` at
most `1001/1000`. With the growth `g = 2`, `49/100 · 2 < 1`. -/
theorem jn_cQ_mul_jn_cQd_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ w1) (M : ℕ) [NeZero M]
    (c : Bool) (T : Triple) (k : ℕ) :
    jn (opLevelNorm (levelIdx M)) t k (k + 1) (cQ M c T k)
        * jn (opLevelNorm (levelIdx M)) t (k + 1) k (cQd M c T k) ≤ 49 / 100
      ∧ jn (opLevelNorm (levelIdx M)) t (k + 1) k (cQd M c T k) ≤ 1001 / 1000 := by
  have h0 := tower_contraction M c T k
  have hxy : jn (opLevelNorm (levelIdx M)) towerWeight k (k + 1) (allQ M c T k)
      * jn (opLevelNorm (levelIdx M)) towerWeight (k + 1) k (allQd M c T k) ≤ 35 / 72 := h0.1
  have hy : jn (opLevelNorm (levelIdx M)) towerWeight (k + 1) k (allQd M c T k) ≤ 1 := h0.2
  have hw := tower_weight_positive.le
  have hx0 : 0 ≤ jn (opLevelNorm (levelIdx M)) towerWeight k (k + 1) (allQ M c T k) :=
    jn_nonneg _ hw _
  have hτ := coefficientNorm_inv_allT_le ht ht1 M (k + 1)
  have hτ0 := coefficientNorm_nonneg' ht ((allT M (k + 1))⁻¹)
  have hQ : jn (opLevelNorm (levelIdx M)) t k (k + 1) (cQ M c T k)
      ≤ jn (opLevelNorm (levelIdx M)) towerWeight k (k + 1) (allQ M c T k)
        * (1001 / 1000) := by
    unfold cQ
    refine (jn_mul_le (opLevelNorm (levelIdx M)) ht _ _).trans ?_
    exact mul_le_mul (coefficientNorm_mono ht (ht1.trans w1_le_towerWeight) _) hτ hτ0 hx0
  have hQd : jn (opLevelNorm (levelIdx M)) t (k + 1) k (cQd M c T k)
      ≤ 1001 / 1000
        * jn (opLevelNorm (levelIdx M)) towerWeight (k + 1) k (allQd M c T k) := by
    unfold cQd
    refine (jn_mul_le (opLevelNorm (levelIdx M)) ht _ _).trans ?_
    exact mul_le_mul hτ (coefficientNorm_mono ht (ht1.trans w1_le_towerWeight) _)
      (coefficientNorm_nonneg' ht _) (by norm_num)
  have hQd0 : 0 ≤ jn (opLevelNorm (levelIdx M)) t (k + 1) k (cQd M c T k) :=
    jn_nonneg _ ht _
  constructor
  · have h := mul_le_mul hQ hQd hQd0 (mul_nonneg hx0 (by norm_num))
    nlinarith
  · nlinarith

/-! ## VP7. The convergence at the top of the tower with the matrix penalty -/

/-- `VP7` (`tendsto_logDetJet2_top_matrixPenalty`). THE CONVERGENCE AT THE TOP OF THE TOWER OF
THE CENTRED STEPS WITH THE MATRIX PENALTY OF THE RADII. For `M ≥ 3`, a weight `0 < t ≤ w1`,
sharpnesses with a positive floor, and the four defect bounds of root 1585 for the free
operators and the maps between the radii (`cG`, `cQ`, `cQd`), with the growth `2 ^ J`: the
second-order coefficient of the log determinant of the operator at the top after the steps
with the matrix penalty from the depth `J`, started at the free operators of the instrument,
converges as `J` grows. -/
theorem tendsto_logDetJet2_top_matrixPenalty {t : ℝ} (ht : 0 < t) (ht1 : t ≤ w1) (M : ℕ)
    (hM : 3 ≤ M) (c s : Bool) (T : Triple) (b : ℕ → ℝ) (cj : Jet2 ℂ) {b₀ θ θ' α φ : ℝ}
    (hb₀ : 0 < b₀) (hfloor : ∀ k, b₀ ≤ b k)
    (hθ : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - freeProp (cG M c s T J) * cG M c s T J) ≤ θ)
    (hθ' : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - cG M c s T J * freeProp (cG M c s T J)) ≤ θ')
    (hα : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (freeProp (cG M c s T J) * (cj • (cQ M c T J * cQd M c T J) - 1)) ≤ α * 2 ^ J)
    (hφ : ∀ J, jn (opLevelNorm (levelIdx M)) t J (J + 1)
      (freeProp (cG M c s T J) * (cG M c s T J * cQ M c T J
        - cj • (cQ M c T J * cG M c s T (J + 1))) * freeProp (cG M c s T (J + 1)))
        ≤ φ * 2 ^ J) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (vdescend (levelIdx M) (allP M c T) (allPd M c T)
      (allT M) b J (allG M c s T J))) atTop (𝓝 ℓ) := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨ℓ, hℓ⟩ := tendsto_logDetJet2_top_of_free_bounds_opNorm (levelIdx M) (cQ M c T)
    (cQd M c T) b (cG M c s T) ht (cQd_adjoint M c T) (cG_posRe M hM c s T) cj (g := 2)
    (r := 49 / 100) one_le_two (by norm_num) hb₀ hfloor
    (fun k ↦ (jn_cQ_mul_jn_cQd_le ht.le ht1 M c T k).1) hθ hθ' hα hφ
    (fun J ↦ (jn_cQ_mul_jn_cQd_le ht.le ht1 M c T J).2)
  have hbp : ∀ k, 0 < b k := fun k ↦ hb₀.trans_le (hfloor k)
  have hT0 : ∀ k, det ((allT M k).map Jet2.c0) ≠ 0 := fun k ↦ by
    rw [allT_c0, Matrix.det_one]
    exact one_ne_zero
  have hD : ∀ J, det ((descend (levelIdx M) (cQ M c T) (cQd M c T) b J
      (cG M c s T J)).map Jet2.c0) ≠ 0 := fun J ↦
    det_ne_zero_of_posRe (inv_descend (levelIdx M) (cQ M c T) (cQd M c T) b hbp
      (cQd_adjoint M c T) J (cG M c s T J) (cG_posRe M hM c s T J)).1
  have h := tendsto_logDetJet2_vdescend (levelIdx M) (allP M c T) (allPd M c T) (allT M) b hT0
    (allG M c s T) (ℓ := ℓ)
  rw [conjQ_eq, conjQd_eq] at h
  exact ⟨ℓ + 2 * logDetJet2 (allT M 0), h hD hℓ⟩

end Instrument

end Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D
