/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift

/-!
# A Gaussian field from its action, pinned at a boundary, and the copies of an observable

Namespace `Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The Gaussian law `multivariateGaussian` of Mathlib on `EuclideanSpace ℝ ι`; the quadratic
observables `quadObs`, their means, variances and covariances and the shift `casimirShift` of
root 2305; orthogonal projections as matrices, `IsStarProjection`.

## What it proves

1. `pinnedCov Λ P`: THE COVARIANCE OF THE FIELD WITH THE ACTION `Λ` ON THE RANGE OF `P`: the inverse
   of the action on the range and `0` on its complement (`pinnedCov_mul_mul_proj`); for `P = 1` it
   is the inverse of the action (`pinnedCov_one`). `mul_mul_transpose_eq_pinnedCov`: it does not
   depend on the coordinates: for every matrix `B` whose columns span the range and every
   generalised inverse `S` of `Bᵀ Λ B`, `B S Bᵀ` is this covariance.
2. `pinnedCov_sub_posSemidef`: PINNING LOWERS THE COVARIANCE: for nested ranges the covariance on
   the larger one less that on the smaller one is positive semidefinite.
3. `inv_smul_sub_mul_mul_posSemidef`: THE OPERATOR BOUND FROM THE ACTION: if `Λ` is at least `b`
   times the form `A`, `b > 0`, then `A D A ≤ (1 / b) A` for the covariance `D`.
4. `integral_mul_eq_integral_pinned`: THE PINNED LAW IS THE LAW GIVEN THE PINNED PART: the mean of
   `K F` for a bounded continuous `K` that reads only the part outside the range of `P` is the mean
   of `K` times the mean of `F` under the Gaussian law whose mean is the harmonic extension of the
   pinned part and whose covariance is that on the range of `P`.
5. `inv_card_mul_variance_sum_eq`: the variance for one tile of the sum of the copies of an
   observable under symmetries of the field is its variance plus the sum of its covariances with
   the other copies.
6. `sum_covariance_le_casimirShift`: THE COVARIANCES WITH THE OTHER COPIES ARE BOUNDED BY THE
   CASIMIR SHIFT: if the pinned field does not fluctuate in the other copies and the action is at
   least `b` times their sum, the sum of the covariances is at most `1 / b` times the shift.
7. `neg_casimirShift_le_excessVariance_tilted`: THE EXCESS VARIANCE UNDER A TILT IS BOUNDED BY THE
   CASIMIR SHIFT ALONE: for an action at least `β` times the sum of the copies, every tilt `a` with
   `|a| < β` and every boundary field, the variance under the pinned law less the variance for one
   tile under the free law is at least `-(3 / (β - |a|) * c + 2 * c ^ 2)`, with `c` the shift.

## The row

Root 2305 bounds the difference of two variances for two covariances `D` and `D + E` that are
given. Here both come from one action and two nested ranges, the law of the smaller covariance is
proved to be the conditional law, and the variance for one tile, with the covariances of the
copies, stands in the place of the variance of one observable.

## The constants

For the action `β` times the unit on all coordinates and copies that are projections on different
coordinates, the coordinates are independent: the shift is `0` when `P` holds every coordinate of
`A o`, and both sides of statement 7 are `0` at the boundary field `0`.

## The controls

Without `P * A t = 0` for the other copies statement 6 fails: for `P = Q` the shift is `0` and the
covariances of the copies need not be. Without `|a| < β` the tilted action need not be positive.

## The field it works towards

The excess conditional variance of roots 2298, 2302 and 2314 for the free lattice field: the
reference law of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of
root 1594) and of the joint moment clause in the third premise of root 1594.

## The proofs

Statement 2: with `T` and `D` the two covariances, `(T - D) Λ (T - D) = T - D`. Statement 3: the
form `(1 / b) (1 - b A D) A (1 - b D A) + A D (Λ - b A) D A`. Statement 4: the free law is the mean
of the pinned laws (root 2305), and the boundary part is its own harmonic extension almost
everywhere. Statement 6: the pinned field leaves only `T - D` between two different copies, and
`(T - D) (Λ - b A') (T - D)` is positive semidefinite for the sum `A'` of the other copies.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
open Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift

namespace Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Section 1. The covariance of the field with an action on a subspace -/

section Pinned

omit [DecidableEq ι] in
theorem proj_isHermitian {P : Matrix ι ι ℝ} (hP : IsStarProjection P) : P.IsHermitian :=
  hP.isSelfAdjoint

omit [DecidableEq ι] in
theorem proj_mul_self {P : Matrix ι ι ℝ} (hP : IsStarProjection P) : P * P = P :=
  hP.isIdempotentElem

omit [DecidableEq ι] in
theorem proj_posSemidef {P : Matrix ι ι ℝ} (hP : IsStarProjection P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [(proj_isHermitian hP).eq, proj_mul_self hP] at h

omit [DecidableEq ι] in
/-- If the range of `P` lies in that of `Q`, the products in the two orders are `P`. -/
theorem proj_mul_of_mul {P Q : Matrix ι ι ℝ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = P) : Q * P = P := by
  have h := congrArg conjTranspose hPQ
  rwa [conjTranspose_mul, (proj_isHermitian hP).eq, (proj_isHermitian hQ).eq] at h

/-- The action on the range of the projection `P`, with the identity on its complement and no
    coupling between the two. -/
def cutAction (Λ P : Matrix ι ι ℝ) : Matrix ι ι ℝ := P * Λ * P + (1 - P)

/-- **THE COVARIANCE OF THE FIELD WITH THE ACTION `Λ` ON THE RANGE OF `P`**: the inverse of the
    action on the range, and `0` on its complement. For `P = 1` it is the inverse of the action. -/
def pinnedCov (Λ P : Matrix ι ι ℝ) : Matrix ι ι ℝ := P * (cutAction Λ P)⁻¹

/-- **THE HARMONIC EXTENSION** of the part of the field in the complement of the range of `P`. -/
def harmonicExt (Λ P : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 - pinnedCov Λ P * Λ

variable {Λ P Q : Matrix ι ι ℝ}

theorem pinnedCov_one (Λ : Matrix ι ι ℝ) : pinnedCov Λ 1 = Λ⁻¹ := by
  rw [pinnedCov, cutAction, sub_self, add_zero, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

theorem cutAction_posDef (hΛ : Λ.PosDef) (hP : IsStarProjection P) : (cutAction Λ P).PosDef := by
  have hPh := proj_isHermitian hP
  have h1 : (P * Λ * P).PosSemidef := by
    have h := hΛ.posSemidef.conjTranspose_mul_mul_same P
    rwa [hPh.eq] at h
  have h2 : (1 - P).PosSemidef := proj_posSemidef hP.one_sub
  refine PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx ↦ ?_
  rw [cutAction, add_mulVec, dotProduct_add]
  have n1 := h1.dotProduct_mulVec_nonneg x
  have n2 := h2.dotProduct_mulVec_nonneg x
  by_cases hx0 : P *ᵥ x = 0
  · have e : (1 - P) *ᵥ x = x := by rw [sub_mulVec, one_mulVec, hx0, sub_zero]
    rw [e]
    have hpos : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
    linarith
  · have h := hΛ.dotProduct_mulVec_pos hx0
    have e : star x ⬝ᵥ (P * Λ * P) *ᵥ x = star (P *ᵥ x) ⬝ᵥ Λ *ᵥ (P *ᵥ x) := by
      rw [star_trivial, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec_symm hPh]
    rw [e]
    linarith

theorem isUnit_det_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M.det :=
  hM.det_pos.ne'.isUnit

theorem proj_mul_cutAction (Λ : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    P * cutAction Λ P = P * Λ * P := by
  rw [cutAction, Matrix.mul_add, Matrix.mul_sub, proj_mul_self hP, Matrix.mul_one, sub_self,
    add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul_self hP]

theorem cutAction_mul_proj (Λ : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    cutAction Λ P * P = P * Λ * P := by
  rw [cutAction, Matrix.add_mul, Matrix.sub_mul, proj_mul_self hP, Matrix.one_mul, sub_self,
    add_zero, Matrix.mul_assoc, proj_mul_self hP]

/-- The projection commutes with the inverse of the cut action. -/
theorem inv_cutAction_mul_proj (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    (cutAction Λ P)⁻¹ * P = pinnedCov Λ P := by
  have hu := isUnit_det_of_posDef (cutAction_posDef hΛ hP)
  have hc : P * cutAction Λ P = cutAction Λ P * P :=
    (proj_mul_cutAction Λ hP).trans (cutAction_mul_proj Λ hP).symm
  calc (cutAction Λ P)⁻¹ * P
      = (cutAction Λ P)⁻¹ * (P * cutAction Λ P) * (cutAction Λ P)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = pinnedCov Λ P := by
        rw [hc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, pinnedCov]

/-- **THE COVARIANCE INVERTS THE ACTION ON THE RANGE OF THE PROJECTION.** -/
theorem pinnedCov_mul_mul_proj (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    pinnedCov Λ P * Λ * P = P := by
  have hu := isUnit_det_of_posDef (cutAction_posDef hΛ hP)
  rw [← inv_cutAction_mul_proj hΛ hP, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P,
    ← cutAction_mul_proj Λ hP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem proj_mul_pinnedCov (Λ : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    P * pinnedCov Λ P = pinnedCov Λ P := by
  rw [pinnedCov, ← Matrix.mul_assoc, proj_mul_self hP]

theorem pinnedCov_mul_proj (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    pinnedCov Λ P * P = pinnedCov Λ P := by
  rw [← inv_cutAction_mul_proj hΛ hP, Matrix.mul_assoc, proj_mul_self hP]

theorem pinnedCov_isHermitian (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    (pinnedCov Λ P).IsHermitian := by
  have hM := (cutAction_posDef hΛ hP).inv.isHermitian
  change (pinnedCov Λ P)ᴴ = pinnedCov Λ P
  conv_lhs => rw [pinnedCov, conjTranspose_mul, hM.eq, (proj_isHermitian hP).eq]
  exact inv_cutAction_mul_proj hΛ hP

theorem proj_mul_mul_pinnedCov (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    P * Λ * pinnedCov Λ P = P := by
  have h1 := congrArg conjTranspose (pinnedCov_mul_mul_proj hΛ hP)
  rwa [conjTranspose_mul, conjTranspose_mul, (proj_isHermitian hP).eq, hΛ.isHermitian.eq,
    (pinnedCov_isHermitian hΛ hP).eq, ← Matrix.mul_assoc] at h1

/-- For nested ranges the larger covariance times the action times the smaller one is the smaller
    one. -/
theorem pinnedCov_mul_mul_pinnedCov (hΛ : Λ.PosDef) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = P) :
    pinnedCov Λ Q * Λ * pinnedCov Λ P = pinnedCov Λ P := by
  have h : Q * pinnedCov Λ P = pinnedCov Λ P := by
    rw [← proj_mul_pinnedCov Λ hP, ← Matrix.mul_assoc, proj_mul_of_mul hP hQ hPQ]
  calc pinnedCov Λ Q * Λ * pinnedCov Λ P = pinnedCov Λ Q * Λ * Q * pinnedCov Λ P := by
        rw [Matrix.mul_assoc _ Q, h]
    _ = pinnedCov Λ P := by rw [pinnedCov_mul_mul_proj hΛ hQ, h]

theorem pinnedCov_mul_mul_pinnedCov' (hΛ : Λ.PosDef) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = P) :
    pinnedCov Λ P * Λ * pinnedCov Λ Q = pinnedCov Λ P := by
  have h1 := congrArg conjTranspose (pinnedCov_mul_mul_pinnedCov hΛ hP hQ hPQ)
  rwa [conjTranspose_mul, conjTranspose_mul, (pinnedCov_isHermitian hΛ hP).eq, hΛ.isHermitian.eq,
    (pinnedCov_isHermitian hΛ hQ).eq, ← Matrix.mul_assoc] at h1

/-- The covariance is its own square in the product of the action. -/
theorem pinnedCov_mul_mul_self (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    pinnedCov Λ P * Λ * pinnedCov Λ P = pinnedCov Λ P :=
  pinnedCov_mul_mul_pinnedCov hΛ hP hP (proj_mul_self hP)

theorem pinnedCov_posSemidef (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    (pinnedCov Λ P).PosSemidef := by
  have h := hΛ.posSemidef.conjTranspose_mul_mul_same (pinnedCov Λ P)
  rwa [(pinnedCov_isHermitian hΛ hP).eq, pinnedCov_mul_mul_self hΛ hP] at h

/-- The difference of the covariances of two nested ranges is its own square in the product of the
    action. -/
theorem sub_mul_mul_sub (hΛ : Λ.PosDef) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = P) :
    (pinnedCov Λ Q - pinnedCov Λ P) * Λ * (pinnedCov Λ Q - pinnedCov Λ P) =
      pinnedCov Λ Q - pinnedCov Λ P := by
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, pinnedCov_mul_mul_self hΛ hQ,
    pinnedCov_mul_mul_pinnedCov hΛ hP hQ hPQ, pinnedCov_mul_mul_pinnedCov' hΛ hP hQ hPQ,
    pinnedCov_mul_mul_self hΛ hP, sub_self, sub_zero]

/-- **PINNING LOWERS THE COVARIANCE.** For nested ranges the covariance on the larger one less that
    on the smaller one is positive semidefinite. -/
theorem pinnedCov_sub_posSemidef (hΛ : Λ.PosDef) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = P) :
    (pinnedCov Λ Q - pinnedCov Λ P).PosSemidef := by
  have hh : (pinnedCov Λ Q - pinnedCov Λ P).IsHermitian :=
    (pinnedCov_isHermitian hΛ hQ).sub (pinnedCov_isHermitian hΛ hP)
  have h := hΛ.posSemidef.conjTranspose_mul_mul_same (pinnedCov Λ Q - pinnedCov Λ P)
  rwa [hh.eq, sub_mul_mul_sub hΛ hP hQ hPQ] at h

/-- **THE COVARIANCE DOES NOT DEPEND ON THE COORDINATES.** Let the columns of `B` span the range of
    `Q`, and let `S` be any generalised inverse of the action `Bᵀ Λ B` in the coordinates of the
    columns: `B S Bᵀ` is the covariance of the field with the action `Λ` on the range of `Q`. -/
theorem mul_mul_transpose_eq_pinnedCov {κ : Type*} [Fintype κ] {B : Matrix ι κ ℝ}
    {B' : Matrix κ ι ℝ} {S : Matrix κ κ ℝ} (hΛ : Λ.PosDef) (hQ : IsStarProjection Q)
    (hQB : Q * B = B) (hBB' : B * B' = Q)
    (hS : Bᵀ * Λ * B * S * (Bᵀ * Λ * B) = Bᵀ * Λ * B) :
    B * S * Bᵀ = pinnedCov Λ Q := by
  have hBQ : Bᵀ * Q = Bᵀ := by
    have h := congrArg Matrix.transpose hQB
    rwa [transpose_mul, (isHermitian_iff_isSymm.mp (proj_isHermitian hQ)).eq] at h
  have hB'B : B'ᵀ * Bᵀ = Q := by
    rw [← transpose_mul, hBB', (isHermitian_iff_isSymm.mp (proj_isHermitian hQ)).eq]
  have h1 : Q * Λ * (B * S * Bᵀ) * Λ * Q = Q * Λ * Q := by
    have e1 : B'ᵀ * (Bᵀ * Λ * B * S * (Bᵀ * Λ * B)) * B' =
        B'ᵀ * Bᵀ * Λ * (B * S * Bᵀ) * Λ * (B * B') := by
      simp only [Matrix.mul_assoc]
    have e2 : B'ᵀ * (Bᵀ * Λ * B) * B' = B'ᵀ * Bᵀ * Λ * (B * B') := by
      simp only [Matrix.mul_assoc]
    rw [hB'B, hBB'] at e1 e2
    rw [← e1, hS, e2]
  have hT := proj_mul_pinnedCov Λ hQ
  have hT' := pinnedCov_mul_proj hΛ hQ
  have h2 : pinnedCov Λ Q * Λ * (B * S * Bᵀ) = B * S * Bᵀ := by
    calc pinnedCov Λ Q * Λ * (B * S * Bᵀ) = pinnedCov Λ Q * Λ * (Q * B * S * Bᵀ) := by rw [hQB]
      _ = pinnedCov Λ Q * Λ * Q * (B * S * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = Q * B * S * Bᵀ := by
          rw [pinnedCov_mul_mul_proj hΛ hQ]
          simp only [Matrix.mul_assoc]
      _ = B * S * Bᵀ := by rw [hQB]
  have h3 : B * S * Bᵀ * Λ * pinnedCov Λ Q = B * S * Bᵀ := by
    calc B * S * Bᵀ * Λ * pinnedCov Λ Q = B * S * (Bᵀ * Q) * Λ * pinnedCov Λ Q := by rw [hBQ]
      _ = B * S * Bᵀ * (Q * Λ * pinnedCov Λ Q) := by simp only [Matrix.mul_assoc]
      _ = B * S * (Bᵀ * Q) := by
          rw [proj_mul_mul_pinnedCov hΛ hQ, Matrix.mul_assoc]
      _ = B * S * Bᵀ := by rw [hBQ]
  have h4 : pinnedCov Λ Q * (Q * Λ * (B * S * Bᵀ) * Λ * Q) * pinnedCov Λ Q =
      pinnedCov Λ Q * Q * Λ * (B * S * Bᵀ) * Λ * (Q * pinnedCov Λ Q) := by
    simp only [Matrix.mul_assoc]
  have h5 : pinnedCov Λ Q * (Q * Λ * Q) * pinnedCov Λ Q =
      pinnedCov Λ Q * Q * Λ * (Q * pinnedCov Λ Q) := by
    simp only [Matrix.mul_assoc]
  rw [hT, hT'] at h4 h5
  rw [h1, h5, pinnedCov_mul_mul_self hΛ hQ, h2, h3] at h4
  exact h4.symm

/-- **THE OPERATOR BOUND FROM THE ACTION.** If the action is at least `b` times the form `A` of the
    observable, `b > 0`, then `A D A ≤ (1 / b) A` for the covariance `D` on the range of `P`. -/
theorem inv_smul_sub_mul_mul_posSemidef (hΛ : Λ.PosDef) (hP : IsStarProjection P)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {b : ℝ} (hb : 0 < b)
    (hbΛ : (Λ - b • A).PosSemidef) : (b⁻¹ • A - A * pinnedCov Λ P * A).PosSemidef := by
  set D := pinnedCov Λ P with hD
  have hDh : D.IsHermitian := pinnedCov_isHermitian hΛ hP
  have hDD : D * Λ * D = D := pinnedCov_mul_mul_self hΛ hP
  have h1 := (hA.conjTranspose_mul_mul_same (1 - b • (D * A))).smul (inv_pos.mpr hb).le
  have h2 := hbΛ.conjTranspose_mul_mul_same (D * A)
  have e1 : (1 - b • (D * A))ᴴ = 1 - b • (A * D) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hDh.eq,
      hA.isHermitian.eq, star_trivial]
  have e2 : (D * A)ᴴ = A * D := by rw [conjTranspose_mul, hDh.eq, hA.isHermitian.eq]
  have e3 : A * D * Λ * (D * A) = A * D * A := by
    rw [Matrix.mul_assoc (A * D), ← Matrix.mul_assoc Λ, Matrix.mul_assoc A D,
      ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hDD, Matrix.mul_assoc]
  have e : b⁻¹ • ((1 - b • (D * A))ᴴ * A * (1 - b • (D * A))) +
      (D * A)ᴴ * (Λ - b • A) * (D * A) = b⁻¹ • A - A * D * A := by
    rw [e1, e2]
    have x1 : (1 - b • (A * D)) * A * (1 - b • (D * A)) =
        A - (2 * b) • (A * D * A) + (b * b) • (A * D * A * (D * A)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      module
    have x2 : A * D * (Λ - b • A) * (D * A) =
        A * D * A - b • (A * D * A * (D * A)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, e3, Matrix.mul_smul, Matrix.smul_mul]
    rw [x1, x2]
    have hb' : b⁻¹ * (2 * b) = 2 := by field_simp
    have hb'' : b⁻¹ * (b * b) = b := by field_simp
    rw [smul_add, smul_sub, smul_smul, smul_smul, hb', hb'']
    module
  rw [← e]
  exact h1.add h2

/-! ## Section 2. The harmonic extension and the law given the pinned part -/

/-- The harmonic extension does not read the part of the field in the range of `P`. -/
theorem harmonicExt_mul_proj (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    harmonicExt Λ P * P = 0 := by
  rw [harmonicExt, Matrix.sub_mul, Matrix.one_mul, pinnedCov_mul_mul_proj hΛ hP, sub_self]

/-- The pinned part has no fluctuation under the covariance on the range of `P`. -/
theorem one_sub_proj_mul_pinnedCov (Λ : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    (1 - P) * pinnedCov Λ P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, proj_mul_pinnedCov Λ hP, sub_self]

/-- The harmonic extension agrees with the field in the pinned part. -/
theorem one_sub_proj_mul_harmonicExt (Λ : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    (1 - P) * harmonicExt Λ P = 1 - P := by
  rw [harmonicExt, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    one_sub_proj_mul_pinnedCov Λ hP, Matrix.zero_mul, sub_zero]

/-- **THE HARMONIC EXTENSION SOLVES THE EQUATION OF THE ACTION ON THE RANGE OF `P`.** -/
theorem proj_mul_action_mul_harmonicExt (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    P * Λ * harmonicExt Λ P = 0 := by
  rw [harmonicExt, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    proj_mul_mul_pinnedCov hΛ hP, sub_self]

theorem harmonicExt_mul_pinnedCov (hΛ : Λ.PosDef) (hP : IsStarProjection P) :
    harmonicExt Λ P * pinnedCov Λ P = 0 := by
  rw [harmonicExt, Matrix.sub_mul, Matrix.one_mul, pinnedCov_mul_mul_self hΛ hP, sub_self]

/-- The harmonic extension is the identity on the range of the covariance of the boundary part. -/
theorem harmonicExt_mul_sub (hΛ : Λ.PosDef) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = P) :
    harmonicExt Λ P * (pinnedCov Λ Q - pinnedCov Λ P) = pinnedCov Λ Q - pinnedCov Λ P := by
  rw [Matrix.mul_sub, harmonicExt_mul_pinnedCov hΛ hP, sub_zero, harmonicExt, Matrix.sub_mul,
    Matrix.one_mul, pinnedCov_mul_mul_pinnedCov' hΛ hP hQ hPQ]

end Pinned

section Conditional

/-- Under the Gaussian law of the mean `h` and the covariance `S`, a linear map `B` with `B S = 0`
    takes the value `B h`. -/
theorem ae_mulVec_eq {S B : Matrix ι ι ℝ} (hS : S.PosSemidef) (hBS : B * S = 0)
    (h : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂(multivariateGaussian h S), B *ᵥ x.ofLp = B *ᵥ h.ofLp := by
  set R := CFC.sqrt S with hR
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hRs : R.IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hBR : B * R = 0 := by
    have h1 : (B * R) * (B * R)ᴴ = 0 := by
      rw [conjTranspose_mul, hRs.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR,
        ← Matrix.mul_assoc, hBS, Matrix.zero_mul]
    exact self_mul_conjTranspose_eq_zero.mp h1
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ h + toEuclideanCLM (𝕜 := ℝ) R x)
      (stdGaussian (EuclideanSpace ℝ ι)) := by fun_prop
  have hcl : IsClosed {x : EuclideanSpace ℝ ι | B *ᵥ x.ofLp = B *ᵥ h.ofLp} := by
    refine isClosed_eq ?_ continuous_const
    exact (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  unfold multivariateGaussian
  rw [ae_map_iff hmeas hcl.measurableSet]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [ofLp_add, ofLp_toEuclideanCLM, mulVec_add, mulVec_mulVec, hBR, zero_mulVec, add_zero]

/-- **THE PINNED LAW IS THE LAW GIVEN THE PINNED PART.** For the field with the action `Λ` on the
    range of `Q`, a projection `P` with its range in that of `Q`, a bounded continuous function `F`
    of the field and a bounded continuous function `K` that reads only the part of the field
    outside the range of `P`: the mean of `K F` is the mean of `K` times the mean of `F` under the
    Gaussian law whose mean is the harmonic extension of the pinned part and whose covariance is
    that on the range of `P`. -/
theorem integral_mul_eq_integral_pinned {Λ P Q : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P)
    {F K : EuclideanSpace ℝ ι → ℝ} (hF : Continuous F) (hK : Continuous K) {f k : ℝ}
    (hFb : ∀ x, |F x| ≤ f) (hKb : ∀ x, |K x| ≤ k)
    (hK_pin : ∀ x y : EuclideanSpace ℝ ι, (1 - P) *ᵥ x.ofLp = (1 - P) *ᵥ y.ofLp → K x = K y) :
    ∫ x, K x * F x ∂(multivariateGaussian 0 (pinnedCov Λ Q)) =
      ∫ x, K x * ∫ y, F y ∂(multivariateGaussian (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp))
        (pinnedCov Λ P)) ∂(multivariateGaussian 0 (pinnedCov Λ Q)) := by
  have hD := pinnedCov_posSemidef hΛ hP
  have hE := pinnedCov_sub_posSemidef hΛ hP hQ hPQ
  have hsum : pinnedCov Λ P + (pinnedCov Λ Q - pinnedCov Λ P) = pinnedCov Λ Q :=
    add_sub_cancel _ _
  have hf0 : 0 ≤ f := (abs_nonneg _).trans (hFb 0)
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hKb 0)
  -- the inner mean as a function of the mean of the pinned law
  set Φ : EuclideanSpace ℝ ι → ℝ := fun h ↦
    ∫ y, F (h + y) ∂(multivariateGaussian 0 (pinnedCov Λ P)) with hΦ
  have hΦc : Continuous Φ := by
    refine continuous_of_dominated (bound := fun _ ↦ f)
      (fun h ↦ (hF.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (fun h ↦ Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hFb _)
      (integrable_const f) (Filter.Eventually.of_forall fun y ↦
        hF.comp (continuous_id.add continuous_const))
  have hΦb : ∀ h, |Φ h| ≤ f := fun h ↦ by
    have h1 := norm_integral_le_of_norm_le_const (μ := multivariateGaussian 0 (pinnedCov Λ P))
      (f := fun y ↦ F (h + y)) (C := f)
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hFb _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have hinner : ∀ h : EuclideanSpace ℝ ι,
      ∫ y, F y ∂(multivariateGaussian h (pinnedCov Λ P)) = Φ h := fun h ↦ by
    rw [multivariateGaussian_eq_map_add h (pinnedCov Λ P),
      integral_map (by fun_prop) hF.aestronglyMeasurable]
  have hbdd : ∀ {Ψ : EuclideanSpace ℝ ι → ℝ}, Continuous Ψ → (∃ c, ∀ x, |Ψ x| ≤ c) →
      Integrable Ψ (multivariateGaussian 0
        (pinnedCov Λ P + (pinnedCov Λ Q - pinnedCov Λ P))) := by
    rintro Ψ hΨ ⟨c, hc⟩
    exact Integrable.of_bound hΨ.aestronglyMeasurable c
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hc x)
  have hH : Continuous fun x : EuclideanSpace ℝ ι ↦
      (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp) : EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  -- both sides are means over the boundary part
  have hL := integral_free_eq_integral_pinned hD hE (F := fun x ↦ K x * F x) (hK.mul hF)
    (hbdd (hK.mul hF) ⟨k * f, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hKb x) (hFb x) (abs_nonneg _) hk0⟩)
  have hR := integral_free_eq_integral_pinned hD hE
    (F := fun x ↦ K x * Φ (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp))) (hK.mul (hΦc.comp hH))
    (hbdd (hK.mul (hΦc.comp hH)) ⟨k * f, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hKb x) (hΦb _) (abs_nonneg _) hk0⟩)
  rw [hsum] at hL hR
  simp only [hinner]
  rw [hL, hR]
  -- the boundary part is its own harmonic extension
  have hbdry := ae_mulVec_eq hE (B := 1 - harmonicExt Λ P)
    (by rw [Matrix.sub_mul, Matrix.one_mul, harmonicExt_mul_sub hΛ hP hQ hPQ, sub_self]) 0
  refine integral_congr_ae (hbdry.mono fun h hh ↦ ?_)
  have hh' : harmonicExt Λ P *ᵥ h.ofLp = h.ofLp := by
    rw [ofLp_zero, mulVec_zero, sub_mulVec, one_mulVec] at hh
    exact (sub_eq_zero.mp hh).symm
  have hq := ae_mulVec_eq hD (one_sub_proj_mul_pinnedCov Λ hP) h
  have hq' := ae_mulVec_eq hD (harmonicExt_mul_pinnedCov hΛ hP) h
  have e1 : ∫ x, K x * F x ∂(multivariateGaussian h (pinnedCov Λ P)) = K h * Φ h := by
    rw [← hinner h, ← integral_const_mul]
    exact integral_congr_ae (hq.mono fun x hx ↦ by
      change K x * F x = K h * F x
      rw [hK_pin x h hx])
  have e2 : ∫ x, K x * Φ (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp))
      ∂(multivariateGaussian h (pinnedCov Λ P)) = K h * Φ h := by
    have e3 : ∫ x, K x * Φ (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp))
        ∂(multivariateGaussian h (pinnedCov Λ P)) =
        ∫ _, K h * Φ h ∂(multivariateGaussian h (pinnedCov Λ P)) := by
      refine integral_congr_ae ((hq.and hq').mono fun x hx ↦ ?_)
      change K x * Φ (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp)) = K h * Φ h
      rw [hK_pin x h hx.1, hx.2, hh', toLp_ofLp]
    rw [e3, integral_const, probReal_univ, one_smul]
  change ∫ x, K x * F x ∂(multivariateGaussian h (pinnedCov Λ P)) =
    ∫ x, K x * Φ (toLp 2 (harmonicExt Λ P *ᵥ x.ofLp)) ∂(multivariateGaussian h (pinnedCov Λ P))
  rw [e1, e2]

end Conditional

/-! ## Section 3. The copies of an observable and the variance for one tile -/

section Copies

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
/-- The covariance of a quadratic observable with a sum of quadratic observables. -/
theorem covariance_quadObs_sum {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) {A : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).IsHermitian)
    (h : EuclideanSpace ℝ ι) :
    cov[quadObs B, quadObs (∑ t, A t); multivariateGaussian h S] =
      ∑ t, cov[quadObs B, quadObs (A t); multivariateGaussian h S] := by
  have hs : (∑ t, A t).IsHermitian := by
    change (∑ t, A t)ᴴ = ∑ t, A t
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (hA t).eq
  rw [covariance_quadObs_multivariateGaussian hB hs hS]
  simp only [covariance_quadObs_multivariateGaussian hB (hA _) hS]
  rw [Finset.sum_add_distrib, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  congr 1
  have e : (∑ t, A t) *ᵥ h.ofLp = ∑ t, A t *ᵥ h.ofLp := by
    rw [sum_mulVec]
  rw [e, mulVec_sum, dotProduct_sum]

/-- **THE VARIANCE FOR ONE TILE OF THE SUM OF THE COPIES.** Let `R t` be symmetries of the field
    that carry the observable `A o` to its copies `A t` and leave the sum of the copies unchanged.
    The variance of the sum of the copies, divided by their number, is the variance of `A o` plus
    the sum of its covariances with the other copies. -/
theorem inv_card_mul_variance_sum_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (o : T)
    {A R : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).IsHermitian)
    (hR : ∀ t, R t * S * (R t)ᵀ = S) (hAR : ∀ t, A t = (R t)ᵀ * A o * R t)
    (hsum : ∀ t, (R t)ᵀ * (∑ t', A t') * R t = ∑ t', A t') :
    (Fintype.card T : ℝ)⁻¹ * Var[quadObs (∑ t, A t); multivariateGaussian 0 S] =
      Var[quadObs (A o); multivariateGaussian 0 S] +
        ∑ t ∈ Finset.univ.erase o,
          cov[quadObs (A o), quadObs (A t); multivariateGaussian 0 S] := by
  have : Nonempty T := ⟨o⟩
  have hK : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (∑ t, A t).IsHermitian := by
    change (∑ t, A t)ᴴ = ∑ t, A t
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (hA t).eq
  have hc : ∀ t, cov[quadObs (A t), quadObs (∑ t', A t'); multivariateGaussian 0 S] =
      cov[quadObs (A o), quadObs (∑ t', A t'); multivariateGaussian 0 S] := by
    intro t
    rw [covariance_quadObs_multivariateGaussian (hA t) hs hS,
      covariance_quadObs_multivariateGaussian (hA o) hs hS, ofLp_zero]
    simp only [mulVec_zero, zero_dotProduct, add_zero]
    congr 1
    set B := ∑ t', A t' with hB
    calc (A t * S * (B * S)).trace
        = ((R t)ᵀ * A o * R t * S * ((R t)ᵀ * B * R t * S)).trace := by rw [hsum t, ← hAR t]
      _ = ((R t)ᵀ * (A o * (R t * S * (R t)ᵀ) * B * (R t * S))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A o * (R t * S * (R t)ᵀ) * B * (R t * S) * (R t)ᵀ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (A o * (R t * S * (R t)ᵀ) * B * (R t * S * (R t)ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A o * S * (B * S)).trace := by rw [hR t, Matrix.mul_assoc (A o * S)]
  have hLs := (quadObs_multivariateGaussian hs hS 0).1
  have hvar : Var[quadObs (∑ t, A t); multivariateGaussian 0 S] =
      (Fintype.card T : ℝ) *
        cov[quadObs (A o), quadObs (∑ t', A t'); multivariateGaussian 0 S] := by
    rw [← covariance_self hLs.aemeasurable, covariance_quadObs_sum hS hs hA 0,
      Finset.sum_congr rfl fun t _ ↦ (covariance_comm _ _).trans (hc t), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hvar, inv_mul_cancel_left₀ hK, covariance_quadObs_sum hS (hA o) hA 0,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o),
    covariance_self (quadObs_multivariateGaussian (hA o) hS 0).1.aemeasurable]

/-- **THE EXCESS VARIANCE OF A GAUSSIAN FIELD FOR ONE TILE, FROM ITS ACTION.** The field with the
    positive definite action `Λ` on the range of `Q`, an observable with the form `A o`, its copies
    `A t` under the symmetries `R t`, and `Λ ≥ b * A o` with `b > 0`. At every boundary field `h`
    the variance of the observable under the law pinned to the range of `P`, less the variance for
    one tile of the sum of the copies under the law on the range of `Q`, is at least
    `-(2 / b * c + 2 * c ^ 2 + K)`, where `c` is the Casimir shift and `K` the sum of the
    covariances of the observable with its other copies. -/
theorem neg_le_variance_pinned_sub_variance_tile {Λ P Q : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) (o : T)
    {A R : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).IsHermitian) (hAo : (A o).PosSemidef)
    (hR : ∀ t, R t * pinnedCov Λ Q * (R t)ᵀ = pinnedCov Λ Q)
    (hAR : ∀ t, A t = (R t)ᵀ * A o * R t)
    (hsum : ∀ t, (R t)ᵀ * (∑ t', A t') * R t = ∑ t', A t') {b : ℝ} (hb : 0 < b)
    (hbΛ : (Λ - b • A o).PosSemidef) (h : EuclideanSpace ℝ ι) :
    -(2 * b⁻¹ * casimirShift (A o) (pinnedCov Λ P) (pinnedCov Λ Q - pinnedCov Λ P) +
        2 * casimirShift (A o) (pinnedCov Λ P) (pinnedCov Λ Q - pinnedCov Λ P) ^ 2 +
          ∑ t ∈ Finset.univ.erase o,
            cov[quadObs (A o), quadObs (A t); multivariateGaussian 0 (pinnedCov Λ Q)]) ≤
      Var[quadObs (A o); multivariateGaussian h (pinnedCov Λ P)] -
        (Fintype.card T : ℝ)⁻¹ *
          Var[quadObs (∑ t, A t); multivariateGaussian 0 (pinnedCov Λ Q)] := by
  have h1 := variance_free_sub_variance_pinned_le hAo (pinnedCov_posSemidef hΛ hP)
    (pinnedCov_sub_posSemidef hΛ hP hQ hPQ)
    (inv_smul_sub_mul_mul_posSemidef hΛ hP hAo hb hbΛ) h
  rw [add_sub_cancel] at h1
  rw [inv_card_mul_variance_sum_eq (pinnedCov_posSemidef hΛ hQ) o hA hR hAR hsum]
  linarith

/-- **THE COVARIANCES WITH THE OTHER COPIES ARE BOUNDED BY THE CASIMIR SHIFT.** If the field pinned
    to the range of `P` does not fluctuate in the other copies, `P * A t = 0` for `t ≠ o`, and the
    action is at least `b` times their sum, the sum of the covariances of the observable with its
    other copies is at most `1 / b` times the Casimir shift. -/
theorem sum_covariance_le_casimirShift {Λ P Q : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) (o : T)
    {A : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).IsHermitian) (hAo : (A o).PosSemidef)
    (hPA : ∀ t, t ≠ o → P * A t = 0) {b : ℝ} (hb : 0 < b)
    (hbΛ : (Λ - b • ∑ t ∈ Finset.univ.erase o, A t).PosSemidef) :
    ∑ t ∈ Finset.univ.erase o,
        cov[quadObs (A o), quadObs (A t); multivariateGaussian 0 (pinnedCov Λ Q)] ≤
      b⁻¹ * casimirShift (A o) (pinnedCov Λ P) (pinnedCov Λ Q - pinnedCov Λ P) := by
  set S := pinnedCov Λ Q with hS
  set D := pinnedCov Λ P with hD
  have hSp : S.PosSemidef := pinnedCov_posSemidef hΛ hQ
  have hE : (S - D).PosSemidef := pinnedCov_sub_posSemidef hΛ hP hQ hPQ
  have hEE : (S - D) * Λ * (S - D) = S - D := sub_mul_mul_sub hΛ hP hQ hPQ
  set A' : Matrix ι ι ℝ := ∑ t ∈ Finset.univ.erase o, A t with hA'
  have hDA : D * A' = 0 := by
    rw [hD, ← pinnedCov_mul_proj hΛ hP, Matrix.mul_assoc, hA', Matrix.mul_sum,
      Finset.sum_eq_zero fun t ht ↦ hPA t (Finset.ne_of_mem_erase ht), Matrix.mul_zero]
  have hA's : A'.IsHermitian := by
    change A'ᴴ = A'
    rw [hA', conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (hA t).eq
  have hAD : A' * D = 0 := by
    have h := congrArg conjTranspose hDA
    rwa [conjTranspose_mul, hA's.eq, (pinnedCov_isHermitian hΛ hP).eq, conjTranspose_zero] at h
  have e1 : ∑ t ∈ Finset.univ.erase o,
      cov[quadObs (A o), quadObs (A t); multivariateGaussian 0 S] =
        1 / 2 * (A o * S * (A' * S)).trace := by
    rw [Finset.sum_congr rfl fun t _ ↦
      covariance_quadObs_multivariateGaussian hAo.isHermitian (hA t) hSp 0]
    simp only [ofLp_zero, mulVec_zero, zero_dotProduct, add_zero]
    rw [← Finset.mul_sum, hA', Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have e2 : A o * S * (A' * S) = A o * ((S - D) * A' * (S - D)) := by
    rw [Matrix.sub_mul, hDA, sub_zero, Matrix.mul_sub, Matrix.mul_assoc S A' D, hAD,
      Matrix.mul_zero, sub_zero]
    simp only [Matrix.mul_assoc]
  have h1 := hbΛ.conjTranspose_mul_mul_same (S - D)
  have e3 : ∀ X : Matrix ι ι ℝ, X * (Λ - b • A') * X = X * Λ * X - b • (X * A' * X) := fun X ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hE.isHermitian.eq, e3, hEE] at h1
  have h2 := Aperanton.WilsonCrossDirection.trace_product_nn hAo h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h2
  rw [e1, e2, casimirShift_eq hAo.isHermitian (pinnedCov_posSemidef hΛ hP) hE]
  have h3 : (A o * ((S - D) * A' * (S - D))).trace ≤ b⁻¹ * (A o * (S - D)).trace := by
    rw [le_inv_mul_iff₀ hb]
    linarith
  linarith

omit [Fintype ι] [DecidableEq ι] [DecidableEq T] in
/-- The action tilted by `a` times the sum of the copies, for an action at least `β` times that
    sum and `|a| < β`, is positive definite and at least `β - |a|` times each copy. -/
theorem tiltedAction_posDef {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) {A : T → Matrix ι ι ℝ}
    (hA : ∀ t, (A t).PosSemidef) {β a : ℝ} (hβΛ : (Λ - β • ∑ t, A t).PosSemidef)
    (ha : |a| < β) :
    (Λ - a • ∑ t, A t).PosDef ∧
      ∀ t, ((Λ - a • ∑ t', A t') - (β - |a|) • A t).PosSemidef := by
  classical
  have hβ : 0 < β := (abs_nonneg a).trans_lt ha
  have hs : (∑ t, A t).PosSemidef := posSemidef_sum _ fun t _ ↦ hA t
  constructor
  · rcases le_or_gt a 0 with ha0 | ha0
    · have e : Λ - a • ∑ t, A t = Λ + (-a) • ∑ t, A t := by rw [neg_smul, sub_eq_add_neg]
      rw [e]
      exact hΛ.add_posSemidef (hs.smul (neg_nonneg.mpr ha0))
    · have hlt : a / β < 1 := (div_lt_one hβ).mpr (lt_of_le_of_lt (le_abs_self a) ha)
      have e : Λ - a • ∑ t, A t =
          (1 - a / β) • Λ + (a / β) • (Λ - β • ∑ t, A t) := by
        have hab : a / β * β = a := div_mul_cancel₀ a hβ.ne'
        rw [smul_sub, smul_smul, hab, sub_smul, one_smul]
        abel
      rw [e]
      exact (hΛ.smul (sub_pos.mpr hlt)).add_posSemidef (hβΛ.smul (div_pos ha0 hβ).le)
  · intro t
    have hsplit : ∑ t', A t' = A t + ∑ t' ∈ Finset.univ.erase t, A t' :=
      (Finset.add_sum_erase Finset.univ A (Finset.mem_univ t)).symm
    have hrest : (∑ t' ∈ Finset.univ.erase t, A t').PosSemidef :=
      posSemidef_sum _ fun t' _ ↦ hA t'
    have hc1 : 0 ≤ β - |a| := (sub_pos.mpr ha).le
    have hc2 : 0 ≤ |a| - a := sub_nonneg.mpr (le_abs_self a)
    have e : (Λ - a • ∑ t', A t') - (β - |a|) • A t =
        ((Λ - β • ∑ t', A t') + (|a| - a) • ∑ t', A t') +
          (β - |a|) • ∑ t' ∈ Finset.univ.erase t, A t' := by
      rw [hsplit]
      module
    rw [e]
    exact (hβΛ.add (hs.smul hc2)).add (hrest.smul hc1)

/-- A symmetry of the action that is an orthogonal matrix and commutes with the projection is a
    symmetry of the covariance. -/
theorem pinnedCov_symmetry {Λ Q R : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hQ : IsStarProjection Q)
    (hRR : Rᵀ * R = 1) (hRQ : R * Q = Q * R) (hRΛ : Rᵀ * Λ * R = Λ) :
    R * pinnedCov Λ Q * Rᵀ = pinnedCov Λ Q := by
  have hRR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hRR
  have hu := isUnit_det_of_posDef (cutAction_posDef hΛ hQ)
  have hRQ' : Rᵀ * Q = Q * Rᵀ := by
    calc Rᵀ * Q = Rᵀ * Q * (R * Rᵀ) := by rw [hRR', Matrix.mul_one]
      _ = Rᵀ * (Q * R) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * R * Q * Rᵀ := by rw [← hRQ, ← Matrix.mul_assoc]
      _ = Q * Rᵀ := by rw [hRR, Matrix.one_mul]
  have hC : Rᵀ * cutAction Λ Q * R = cutAction Λ Q := by
    calc Rᵀ * cutAction Λ Q * R = Rᵀ * Q * Λ * (Q * R) + (Rᵀ * R - Rᵀ * Q * R) := by
          rw [cutAction]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * (Rᵀ * Λ * R) * Q + (Rᵀ * R - Q * (Rᵀ * R)) := by
          rw [← hRQ, hRQ']
          simp only [Matrix.mul_assoc]
      _ = cutAction Λ Q := by rw [hRΛ, hRR, Matrix.mul_one, cutAction]
  have h2 : (cutAction Λ Q)⁻¹ * Rᵀ * cutAction Λ Q * R = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hC,
      Matrix.nonsing_inv_mul _ hu]
  have h3 : R * ((cutAction Λ Q)⁻¹ * Rᵀ * cutAction Λ Q) = 1 := mul_eq_one_comm.mp h2
  have h4 : R * (cutAction Λ Q)⁻¹ * Rᵀ = (cutAction Λ Q)⁻¹ := by
    calc R * (cutAction Λ Q)⁻¹ * Rᵀ
        = R * ((cutAction Λ Q)⁻¹ * Rᵀ * cutAction Λ Q) * (cutAction Λ Q)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (cutAction Λ Q)⁻¹ := by rw [h3, Matrix.one_mul]
  rw [pinnedCov, ← Matrix.mul_assoc, hRQ, Matrix.mul_assoc Q, Matrix.mul_assoc Q, h4]

/-- **THE EXCESS VARIANCE UNDER THE TILT.** For an action `Λ` at least `β` times the sum of the
    copies of an observable that is not negative, and every tilt `a` with `|a| < β`: with the
    tilted action `Λ - a * (sum of the copies)` in the place of the action, the bound holds with
    `b = β - |a|`, at every boundary field. -/
theorem neg_le_excessVariance_tilted {Λ P Q : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) (o : T)
    {A R : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).PosSemidef) {β a : ℝ}
    (hβΛ : (Λ - β • ∑ t, A t).PosSemidef) (ha : |a| < β) (hRR : ∀ t, (R t)ᵀ * R t = 1)
    (hRQ : ∀ t, R t * Q = Q * R t) (hR : ∀ t, (R t)ᵀ * Λ * R t = Λ)
    (hAR : ∀ t, A t = (R t)ᵀ * A o * R t)
    (hsum : ∀ t, (R t)ᵀ * (∑ t', A t') * R t = ∑ t', A t') (h : EuclideanSpace ℝ ι)
    (Λa : Matrix ι ι ℝ) (hΛa : Λa = Λ - a • ∑ t, A t) :
    -(2 * (β - |a|)⁻¹ * casimirShift (A o) (pinnedCov Λa P) (pinnedCov Λa Q - pinnedCov Λa P) +
        2 * casimirShift (A o) (pinnedCov Λa P) (pinnedCov Λa Q - pinnedCov Λa P) ^ 2 +
          ∑ t ∈ Finset.univ.erase o,
            cov[quadObs (A o), quadObs (A t); multivariateGaussian 0 (pinnedCov Λa Q)]) ≤
      Var[quadObs (A o); multivariateGaussian h (pinnedCov Λa P)] -
        (Fintype.card T : ℝ)⁻¹ *
          Var[quadObs (∑ t, A t); multivariateGaussian 0 (pinnedCov Λa Q)] := by
  obtain ⟨hpd, hge⟩ := tiltedAction_posDef hΛ hA hβΛ ha
  rw [← hΛa] at hpd hge
  have h1 : ∀ t, (R t)ᵀ * Λa * R t = Λa := fun t ↦ by
    rw [hΛa, Matrix.mul_sub, Matrix.sub_mul, hR t, Matrix.mul_smul, Matrix.smul_mul, hsum t]
  exact neg_le_variance_pinned_sub_variance_tile hpd hP hQ hPQ o (fun t ↦ (hA t).isHermitian)
    (hA o) (fun t ↦ pinnedCov_symmetry hpd hQ (hRR t) (hRQ t) (h1 t)) hAR hsum
    (sub_pos.mpr ha) (hge o) h

omit [DecidableEq T] in
/-- **THE EXCESS VARIANCE UNDER THE TILT IS BOUNDED BY THE CASIMIR SHIFT ALONE.** In the setting of
    `neg_le_excessVariance_tilted`, if the field pinned to the range of `P` does not fluctuate in
    the other copies: at every boundary field `h` the variance of the observable under the pinned
    law, less the variance for one tile of the sum of the copies under the free law, both under the
    tilt `a`, is at least `-(3 / (β - |a|) * c + 2 * c ^ 2)`, where `c` is the Casimir shift under
    the tilt. -/
theorem neg_casimirShift_le_excessVariance_tilted {Λ P Q : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) (o : T)
    {A R : T → Matrix ι ι ℝ} (hA : ∀ t, (A t).PosSemidef) (hPA : ∀ t, t ≠ o → P * A t = 0)
    {β a : ℝ} (hβΛ : (Λ - β • ∑ t, A t).PosSemidef) (ha : |a| < β)
    (hRR : ∀ t, (R t)ᵀ * R t = 1) (hRQ : ∀ t, R t * Q = Q * R t)
    (hR : ∀ t, (R t)ᵀ * Λ * R t = Λ) (hAR : ∀ t, A t = (R t)ᵀ * A o * R t)
    (hsum : ∀ t, (R t)ᵀ * (∑ t', A t') * R t = ∑ t', A t') (h : EuclideanSpace ℝ ι)
    (Λa : Matrix ι ι ℝ) (hΛa : Λa = Λ - a • ∑ t, A t) :
    -(3 * (β - |a|)⁻¹ * casimirShift (A o) (pinnedCov Λa P) (pinnedCov Λa Q - pinnedCov Λa P) +
        2 * casimirShift (A o) (pinnedCov Λa P) (pinnedCov Λa Q - pinnedCov Λa P) ^ 2) ≤
      Var[quadObs (A o); multivariateGaussian h (pinnedCov Λa P)] -
        (Fintype.card T : ℝ)⁻¹ *
          Var[quadObs (∑ t, A t); multivariateGaussian 0 (pinnedCov Λa Q)] := by
  classical
  have h1 := neg_le_excessVariance_tilted hΛ hP hQ hPQ o hA hβΛ ha hRR hRQ hR hAR hsum h Λa hΛa
  obtain ⟨hpd, -⟩ := tiltedAction_posDef hΛ hA hβΛ ha
  have hb : 0 < β - |a| := sub_pos.mpr ha
  have hge : (Λa - (β - |a|) • ∑ t ∈ Finset.univ.erase o, A t).PosSemidef := by
    have hs : (∑ t, A t).PosSemidef := posSemidef_sum _ fun t _ ↦ hA t
    have hsplit : ∑ t, A t = A o + ∑ t ∈ Finset.univ.erase o, A t :=
      (Finset.add_sum_erase Finset.univ A (Finset.mem_univ o)).symm
    have e : Λa - (β - |a|) • ∑ t ∈ Finset.univ.erase o, A t =
        ((Λ - β • ∑ t, A t) + (|a| - a) • ∑ t, A t) + (β - |a|) • A o := by
      rw [hΛa, hsplit]
      module
    rw [e]
    exact (hβΛ.add (hs.smul (sub_nonneg.mpr (le_abs_self a)))).add ((hA o).smul hb.le)
  rw [← hΛa] at hpd
  have h2 := sum_covariance_le_casimirShift hpd hP hQ hPQ o (fun t ↦ (hA t).isHermitian) (hA o)
    hPA hb hge
  linarith

end Copies

end

end Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable
