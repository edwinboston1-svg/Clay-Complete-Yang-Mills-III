/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitOfTheDeterminantOfTheBlockHessianIntoTracesASumOverSetsOfSitesAndARemainder4D

/-!
# The determinant of the block Hessian as the fine determinant times the retained determinant

`curvedQuadHessMat F hNf U β a` is the Hessian of the block integral at a fine background `U`:
`β` times the form of the plaquette curls, plus `a` times the form of the stapled means, plus
`c_R / 12`. At the sharpness `a = 0` it is the Hessian `Q` of the fine action alone, in the
coordinates of the non-tree links. This module writes the stapled part as a Gram matrix `Mᵀ M`
and factors the determinant.

* `blockUnitFluct`, `blockUnitFluctLie`: the unit fluctuation of a coordinate of the block
  Hessian, as a field of chart vectors and as a field of the Lie algebra on the fine links.
* `curvedQuadHessMat_apply_unitFluct`: the entry of the block Hessian at two coordinates.
* `stapledMeanMat`: the matrix `M` of the stapled means, a row for each coarse link, entry of
  the matrices of the carrier and real or imaginary part, a column for each coordinate.
* `stapledMeanMat_transpose_mul_self_apply`, `curvedQuadHessMat_eq_fine_add_gram`:
  `H(β, a) = H(β, 0) + a Mᵀ M`.
* `det_add_smul_transpose_mul_self`, `det_sub_smul_transpose_mul_self`: for an invertible
  square matrix `Q` and a rectangular `M`,
  `det (Q ± a Mᵀ M) = det Q · det (1 ± a M Q⁻¹ Mᵀ)`.
* `curvedQuadHessMat_det_pos`: for `β ≥ 0`, `a ≥ 0` the determinant of the block Hessian is
  positive at every background.
* `blockRetainedMat`: the retained matrix `1 + a M H(β, 0)⁻¹ Mᵀ`.
* `curvedQuadHessMat_det_eq_fine_mul_retained`: for `β ≥ 0` and every real `a`,
  `det H(β, a) = det H(β, 0) · det (1 + a M H(β, 0)⁻¹ Mᵀ)`.
* `curvedQuadHessMat_fine_det_eq_mul_schur`: for `β ≥ 0`, `a ≥ 0`,
  `det H(β, 0) = det H(β, a) · det (1 - a M H(β, a)⁻¹ Mᵀ)`: the matrix
  `a (1 - a M H(β, a)⁻¹ Mᵀ)` is the Hessian that the block integral leaves to the coarse field.
* `curvedQuadHessMat_logDet_eq_fine_add_retained`: the retained determinant is positive,
  `log det H(β, a) = log det H(β, 0) + log det (1 + a M H(β, 0)⁻¹ Mᵀ)`, and the factor
  `(√det H(β, a))⁻¹` of the block integral is the product of the two factors.
* `curvedQuadHessMat_twoBg_logDet_sub_eq_fine_add_retained`: between two backgrounds the
  logarithm of the determinant of the block Hessian moves by the move of the fine determinant,
  which does not hold the sharpness, plus the move of the retained determinant.
-/

set_option autoImplicit false

namespace Aperanton.BlockDeterminantFactorization

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.BlockIntegralRankMTailAndLinearTransport4D
open Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
open Aperanton.DeterminantSplit

noncomputable section

/-! ## The coordinates -/

private noncomputable def coordIdxEquiv_frt (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def coordToFluct_frt (I : Type*) [Fintype I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) : I → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ WithLp.toLp 2 (fun c ↦ x (coordIdxEquiv_frt I m (i, c)))

private noncomputable def basisFluct_frt (I : Type*) [Fintype I] (m : ℕ)
    (k : Fin (Fintype.card I * m)) : I → EuclideanSpace ℝ (Fin m) :=
  coordToFluct_frt I m (Pi.single k (1 : ℝ))

/-- The unit fluctuation of the coordinate `k` of the block Hessian, as a field of chart
    vectors on the fine links: it is zero on the tree links. -/
noncomputable def blockUnitFluct
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :=
  extendTreeZero (fun w ↦ basisFluct_frt (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
    ((nonTreeCellEquiv hNf).symm w))

/-- The unit fluctuation of the coordinate `k` of the block Hessian, as a field of the Lie
    algebra of the carrier on the fine links. -/
noncomputable def blockUnitFluctLie
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    Link4D Nf → F.lieAlg :=
  treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F
    (basisFluct_frt (Site4D Nc × CellNonTreeIdx)
      (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k i))

/-- The entry of the block Hessian at two coordinates: `β` times the sum over the plaquettes of
    the inner products of the curls of the two unit fluctuations, plus `a` times the sum over
    the coarse links of the inner products of their stapled means, plus `c_R / 12` on the
    diagonal. -/
theorem curvedQuadHessMat_apply_unitFluct
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (β a : ℝ)
    (k₁ k₂ : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    curvedQuadHessMat F hNf U β a k₁ k₂ =
      β * (∑ p : Plaquette4D Nf,
        frobInner (covPlaqCurl F U (blockUnitFluct F hNf k₁) p)
          (covPlaqCurl F U (blockUnitFluct F hNf k₂) p)) +
      a * (∑ ℓ : Link4D Nc,
        frobInner (covStapledMeanCurl F U (blockUnitFluctLie F hNf k₁) ℓ).1
          (covStapledMeanCurl F U (blockUnitFluctLie F hNf k₂) ℓ).1) +
      if k₁ = k₂ then F.c_R / 12 else 0 := rfl

/-! ## The matrix of the stapled means -/

/-- The matrix `M` of the stapled means at the background `U`. A row is a coarse link `ℓ`, an
    entry `(i, j)` of the matrices of the carrier and a part (`false` the real part, `true` the
    imaginary part); a column is a coordinate `k` of the block Hessian. The entry is that part
    of the entry `(i, j)` of the stapled mean at `ℓ` of the unit fluctuation of `k`. -/
noncomputable def stapledMeanMat
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) :
    Matrix (Link4D Nc × (Fin d × Fin d) × Bool)
      (Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) ℝ :=
  fun r k ↦
    bif r.2.2 then
      ((covStapledMeanCurl F U (blockUnitFluctLie F hNf k) r.1).1 r.2.1.1 r.2.1.2).im
    else ((covStapledMeanCurl F U (blockUnitFluctLie F hNf k) r.1).1 r.2.1.1 r.2.1.2).re

/-- The Gram matrix `Mᵀ M` of the stapled means: its entry at two coordinates is the sum over
    the coarse links of the inner products of the stapled means of the two unit
    fluctuations. -/
theorem stapledMeanMat_transpose_mul_self_apply
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (k₁ k₂ : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    ((stapledMeanMat F hNf U)ᵀ * stapledMeanMat F hNf U) k₁ k₂ =
      ∑ ℓ : Link4D Nc,
        frobInner (covStapledMeanCurl F U (blockUnitFluctLie F hNf k₁) ℓ).1
          (covStapledMeanCurl F U (blockUnitFluctLie F hNf k₂) ℓ).1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, frobInner_apply_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [Matrix.transpose_apply, stapledMeanMat, Bool.cond_true, Bool.cond_false]
  ring

/-- **The stapled part of the block Hessian is a Gram matrix.** At every background and every
    `β`, `a`: `H(β, a) = H(β, 0) + a Mᵀ M`, `M` the matrix of the stapled means. -/
theorem curvedQuadHessMat_eq_fine_add_gram
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) (β a : ℝ) :
    curvedQuadHessMat F hNf U β a =
      curvedQuadHessMat F hNf U β 0 +
        a • ((stapledMeanMat F hNf U)ᵀ * stapledMeanMat F hNf U) := by
  ext k₁ k₂
  rw [Matrix.add_apply, Matrix.smul_apply, stapledMeanMat_transpose_mul_self_apply,
    curvedQuadHessMat_apply_unitFluct F hNf U β a,
    curvedQuadHessMat_apply_unitFluct F hNf U β 0, smul_eq_mul]
  ring

/-! ## The determinant of a matrix plus a Gram matrix -/

/-- For an invertible square matrix `Q` and a rectangular matrix `M`:
    `det (Q + a Mᵀ M) = det Q · det (1 + a M Q⁻¹ Mᵀ)`. -/
theorem det_add_smul_transpose_mul_self {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Q : Matrix (Fin n) (Fin n) ℝ) (M : Matrix J (Fin n) ℝ) (a : ℝ) (hQ : IsUnit Q.det) :
    (Q + a • (Mᵀ * M)).det = Q.det * (1 + a • (M * Q⁻¹ * Mᵀ)).det := by
  have h1 : Q * ((Q⁻¹ * (a • Mᵀ)) * M) = a • (Mᵀ * M) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul,
      Matrix.smul_mul]
  have hfac : Q + a • (Mᵀ * M) = Q * (1 + (Q⁻¹ * (a • Mᵀ)) * M) := by
    rw [Matrix.mul_add, Matrix.mul_one, h1]
  have h2 : M * (Q⁻¹ * (a • Mᵀ)) = a • (M * Q⁻¹ * Mᵀ) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm, h2]

/-- For an invertible square matrix `H` and a rectangular matrix `M`:
    `det (H - a Mᵀ M) = det H · det (1 - a M H⁻¹ Mᵀ)`. -/
theorem det_sub_smul_transpose_mul_self {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (H : Matrix (Fin n) (Fin n) ℝ) (M : Matrix J (Fin n) ℝ) (a : ℝ) (hH : IsUnit H.det) :
    (H - a • (Mᵀ * M)).det = H.det * (1 - a • (M * H⁻¹ * Mᵀ)).det := by
  have h1 : H * ((H⁻¹ * (a • Mᵀ)) * M) = a • (Mᵀ * M) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH, Matrix.one_mul,
      Matrix.smul_mul]
  have hfac : H - a • (Mᵀ * M) = H * (1 - (H⁻¹ * (a • Mᵀ)) * M) := by
    rw [Matrix.mul_sub, Matrix.mul_one, h1]
  have h2 : M * (H⁻¹ * (a • Mᵀ)) = a • (M * H⁻¹ * Mᵀ) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul, Matrix.det_one_sub_mul_comm, h2]

/-! ## The factorization -/

/-- For `β ≥ 0` and `a ≥ 0` the determinant of the block Hessian is positive at every
    background. -/
theorem curvedQuadHessMat_det_pos
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    0 < (curvedQuadHessMat F hNf U β a).det := by
  have h := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ ha
  dsimp only at h
  obtain ⟨hsymm, _, hco⟩ := h
  have hc : 0 < F.c_R / 12 := by
    have := F.hc_R_pos
    positivity
  exact (posDef_logDet_sub_mercator_abs_le _ _ hsymm hsymm hc hc hco hco
    (by norm_num : (0 : ℝ) < 1) (fun x ↦ by simp) (fun x ↦ by simp)).1

/-- The retained matrix of the block step at the background `U`: `1 + a M Q⁻¹ Mᵀ`, with `Q` the
    block Hessian at the sharpness zero and `M` the matrix of the stapled means. -/
noncomputable def blockRetainedMat
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) (β a : ℝ) :
    Matrix (Link4D Nc × (Fin d × Fin d) × Bool) (Link4D Nc × (Fin d × Fin d) × Bool) ℝ :=
  1 + a • (stapledMeanMat F hNf U * (curvedQuadHessMat F hNf U β 0)⁻¹ *
    (stapledMeanMat F hNf U)ᵀ)

/-- **The determinant of the block Hessian is the fine determinant times the retained
    determinant.** For `β ≥ 0`, every real `a` and every background:
    `det H(β, a) = det H(β, 0) · det (1 + a M H(β, 0)⁻¹ Mᵀ)`. -/
theorem curvedQuadHessMat_det_eq_fine_mul_retained
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    (curvedQuadHessMat F hNf U β a).det =
      (curvedQuadHessMat F hNf U β 0).det * (blockRetainedMat F hNf U β a).det := by
  rw [curvedQuadHessMat_eq_fine_add_gram F hNf U β a]
  exact det_add_smul_transpose_mul_self _ _ a
    (curvedQuadHessMat_det_pos F hNf U hβ (le_refl (0 : ℝ))).ne'.isUnit

/-- **The fine determinant is the determinant of the block Hessian times the determinant of the
    Hessian left to the coarse field.** For `β ≥ 0`, `a ≥ 0` and every background:
    `det H(β, 0) = det H(β, a) · det (1 - a M H(β, a)⁻¹ Mᵀ)`. -/
theorem curvedQuadHessMat_fine_det_eq_mul_schur
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    (curvedQuadHessMat F hNf U β 0).det =
      (curvedQuadHessMat F hNf U β a).det *
        (1 - a • (stapledMeanMat F hNf U * (curvedQuadHessMat F hNf U β a)⁻¹ *
          (stapledMeanMat F hNf U)ᵀ)).det := by
  have h := det_sub_smul_transpose_mul_self (curvedQuadHessMat F hNf U β a)
    (stapledMeanMat F hNf U) a (curvedQuadHessMat_det_pos F hNf U hβ ha).ne'.isUnit
  rw [← h]
  congr 1
  have hg := curvedQuadHessMat_eq_fine_add_gram F hNf U β a
  rw [eq_sub_iff_add_eq]
  exact hg.symm

/-- **The logarithm of the determinant of the block Hessian is the sum of the fine part and the
    retained part.** For `β ≥ 0`, `a ≥ 0` and every background the retained determinant is
    positive, `log det H(β, a) = log det H(β, 0) + log det (1 + a M H(β, 0)⁻¹ Mᵀ)`, and the
    factor `(√det H(β, a))⁻¹` of the block integral is the product of the two factors. -/
theorem curvedQuadHessMat_logDet_eq_fine_add_retained
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    0 < (blockRetainedMat F hNf U β a).det ∧
    Real.log (curvedQuadHessMat F hNf U β a).det =
      Real.log (curvedQuadHessMat F hNf U β 0).det +
        Real.log (blockRetainedMat F hNf U β a).det ∧
    (Real.sqrt (curvedQuadHessMat F hNf U β a).det)⁻¹ =
      (Real.sqrt (curvedQuadHessMat F hNf U β 0).det)⁻¹ *
        (Real.sqrt (blockRetainedMat F hNf U β a).det)⁻¹ := by
  have hfac := curvedQuadHessMat_det_eq_fine_mul_retained F hNf U hβ a
  have hH := curvedQuadHessMat_det_pos F hNf U hβ ha
  have hQ := curvedQuadHessMat_det_pos F hNf U hβ (le_refl (0 : ℝ))
  have hR : 0 < (blockRetainedMat F hNf U β a).det := by
    by_contra hneg
    rw [hfac] at hH
    exact absurd hH (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hQ.le (not_lt.mp hneg)))
  refine ⟨hR, ?_, ?_⟩
  · rw [hfac, Real.log_mul hQ.ne' hR.ne']
  · rw [hfac, Real.sqrt_mul hQ.le, mul_inv]

/-- **Between two backgrounds the determinant moves by its fine part and its retained part.**
    For `β ≥ 0`, `a ≥ 0` and two backgrounds `U`, `U₀`: the difference of the logarithms of the
    determinants of the block Hessians is the difference for the block Hessians at the sharpness
    zero, which does not hold `a`, plus the difference for the retained matrices. -/
theorem curvedQuadHessMat_twoBg_logDet_sub_eq_fine_add_retained
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U₀ : Link4D Nf → G)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    Real.log (curvedQuadHessMat F hNf U β a).det -
        Real.log (curvedQuadHessMat F hNf U₀ β a).det =
      (Real.log (curvedQuadHessMat F hNf U β 0).det -
        Real.log (curvedQuadHessMat F hNf U₀ β 0).det) +
      (Real.log (blockRetainedMat F hNf U β a).det -
        Real.log (blockRetainedMat F hNf U₀ β a).det) := by
  rw [(curvedQuadHessMat_logDet_eq_fine_add_retained F hNf U hβ ha).2.1,
    (curvedQuadHessMat_logDet_eq_fine_add_retained F hNf U₀ hβ ha).2.1]
  ring

end

end Aperanton.BlockDeterminantFactorization
