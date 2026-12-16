import Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The smooth background of the unit coarse field is the unit field, and the reference matrix of the block integral is coercive

Namespace `Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D`. The module
imports root 1321 `CurvedGaussianDetEvaluationAndOddTaylorFlow4D`.

PROVEN, with no hypothesis beyond `0 < β` and `0 < a`: the first of the two coercivity hypotheses
of the determinant-ratio sandwich of root 1321
(`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive`, hypothesis
`hco_1`) holds with every constant `c ≤ min (β / 46208) (a / 32) + F.c_R / 12`.

* `coarseCurvVec_one`: the curvature vector of the unit coarse field is zero at every site and
  in every plane.
* `covSmoothQuarterConfig_one`: the smooth quarter-angle field of the unit coarse field is the
  unit field.
* `intraBlockTreeGauge_one`: the tree gauge of the unit field is one at every site.
* `covSmoothQuarterNonTree_one`: the tree-fixed smooth background of the unit coarse field is
  one on every non-tree link.
* `extendTreeOne_covSmoothQuarterNonTree_one`: its extension by one on the tree links is the
  unit field.
* `curvedQuadHessMat_reference_coercive`: for `β > 0`, `a > 0`, on every torus with
  `Nf = 2 * Nc`, the reference matrix `H_1 = curvedQuadHessMat` at the smooth background of the
  unit coarse field has `(min (β / 46208) (a / 32) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_1 x`.
* `hco_one_of_le`: for every `c ≤ min (β / 46208) (a / 32) + F.c_R / 12` and every `x`,
  `c * ∑ x_i² ≤ xᵀ H_1 x`: the hypothesis `hco_1` of the sandwich.
-/

set_option autoImplicit false

namespace Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D

noncomputable section

/-- The curvature vector of the unit coarse field is zero. -/
theorem coarseCurvVec_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) (μ ν : Fin 4) :
    coarseCurvVec F (fun _ : Link4D Nc ↦ (1 : G)) x μ ν = 0 := by
  have hplaq1 : ∀ p_c : Plaquette4D Nc,
      plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := fun p_c ↦ by
    unfold plaquetteHolonomy4D; simp
  have hlog1 : logVec (faithfulRange F) (isClosed_faithfulRange F) (faithfulOnto F (1 : G)) = 0 :=
    by
    have h1 : faithfulOnto F (1 : G) = expEucl (faithfulRange F) (isClosed_faithfulRange F) 0 := by
      apply Subtype.ext; apply Subtype.ext
      change F.rep.ρ 1 = ((expEucl (faithfulRange F) (isClosed_faithfulRange F) 0).1 :
        Matrix (Fin d) (Fin d) ℂ)
      rw [F.rep.ρ_one, expEucl_zero_mat]
    rw [h1, logVec_expEucl _ _ (by rw [norm_zero]; norm_num)]
  unfold coarseCurvVec
  by_cases h1 : μ < ν
  · simp only [h1, ↓reduceDIte, hplaq1, hlog1]
  · by_cases h2 : ν < μ
    · simp only [h1, h2, ↓reduceDIte, hplaq1, hlog1, neg_zero]
    · simp only [h1, h2, ↓reduceDIte]

/-- The smooth quarter-angle field of the unit coarse field is the unit field. -/
theorem covSmoothQuarterConfig_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    covSmoothQuarterConfig F hNf (fun _ : Link4D Nc ↦ (1 : G)) = fun _ ↦ 1 := by
  funext e
  have hshift : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      smoothQuarterLinShift (coarseCurvVec F (fun _ : Link4D Nc ↦ (1 : G))) x η μ = 0 :=
    fun x η μ ↦ by
      unfold smoothQuarterLinShift
      simp only [coarseCurvVec_one, smul_zero, Finset.sum_const_zero]
  have hbg : extendTreeOne (coarseBlockBg hNf (fun _ : Link4D Nc ↦ (1 : G))) e = 1 := by
    unfold extendTreeOne coarseBlockBg
    simp
  have hone : faithfulHomeomorph F (1 : G) = 1 := by
    change faithfulOnto F (1 : G) = 1
    exact map_one _
  have hexp : (faithfulHomeomorph F).symm
      (expEucl (faithfulRange F) (isClosed_faithfulRange F) 0) = 1 := by
    rw [expEucl_zero]
    exact (faithfulHomeomorph F).symm_apply_eq.mpr hone.symm
  unfold covSmoothQuarterConfig
  simp only [hshift, hexp, hbg, mul_one]

/-- The tree gauge of the unit field is one at every site. -/
theorem intraBlockTreeGauge_one {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    intraBlockTreeGauge hNf (fun _ : Link4D Nf ↦ (1 : G)) = fun _ ↦ 1 := by
  funext y
  unfold intraBlockTreeGauge fwdTransPath condStepHol
  simp

/-- The tree-fixed smooth background of the unit coarse field is one on every non-tree link. -/
theorem covSmoothQuarterNonTree_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : NonTreeLink4D Nc Nf) :
    covSmoothQuarterNonTree F hNf (fun _ : Link4D Nc ↦ (1 : G)) w = 1 := by
  unfold covSmoothQuarterNonTree
  simp only [covSmoothQuarterConfig_one, intraBlockTreeGauge_one]
  unfold gaugeTransform4D
  simp

/-- The extension by one on the tree links of the tree-fixed smooth background of the unit coarse
    field is the unit field. -/
theorem extendTreeOne_covSmoothQuarterNonTree_one {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ : Link4D Nc ↦ (1 : G))) =
      fun _ ↦ (1 : G) := by
  funext e
  unfold extendTreeOne
  split_ifs <;> first | rfl | exact covSmoothQuarterNonTree_one F hNf _

/-- **The reference matrix of the block integral is coercive.** For `β > 0`, `a > 0`, on every
    torus with `Nf = 2 * Nc`, the matrix `curvedQuadHessMat` at the smooth background of the unit
    coarse field has `(min (β / 46208) (a / 32) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_1 x`. -/
theorem curvedQuadHessMat_reference_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    (min (β / 46208) (a / 32) + F.c_R / 12) * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf
        (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ : Link4D Nc ↦ (1 : G)))) β
          a).mulVec x) := by
  rw [extendTreeOne_covSmoothQuarterNonTree_one]
  exact curvedQuadHessMat_one_coercive F hNf hβ ha x

/-- **The hypothesis `hco_1` of the determinant-ratio sandwich of root 1321.** For every
    `c ≤ min (β / 46208) (a / 32) + F.c_R / 12` and every `x`, `c * ∑ x_i² ≤ xᵀ H_1 x`. -/
theorem hco_one_of_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β a c : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hc_le : c ≤ min (β / 46208) (a / 32) + F.c_R / 12)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    c * (∑ i, x i ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf
        (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ : Link4D Nc ↦ (1 : G)))) β
          a).mulVec x) :=
  (mul_le_mul_of_nonneg_right hc_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))).trans
    (curvedQuadHessMat_reference_coercive F hNf hβ ha x)

end

end Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
