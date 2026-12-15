/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.LatticeGaugeModel4D
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D

/-!
# The paramagnetic channel under a resolvent: a two-sided bound, the flat ceiling, an involution

* `PRFS1`. `posDef_trace_inv_sq_mul_symm_sandwich`: for a real symmetric `H₀` whose form lies
  between `c₀ > 0` and `Λ₀`, and a real symmetric `A`,
  `Λ₀⁻² ∑ᵢⱼ Aᵢⱼ² ≤ Tr((H₀⁻¹ A)²) ≤ c₀⁻² ∑ᵢⱼ Aᵢⱼ²`.
  `orthogonal_involution_trace_sq_split`: for an orthogonal `Q` whose conjugation fixes `H₀` and
  `Δ_e` and reverses `Δ_o`, `Tr((H₀⁻¹ (Δ_e + Δ_o))²) = Tr((H₀⁻¹ Δ_e)²) + Tr((H₀⁻¹ Δ_o)²)`.
  `posDef_logDet_cubic_oddTaylor_prfs`: for symmetric `H₀`, `H₁` with positive forms and
  `Y = H₀⁻¹ (H₁ - H₀)`, `(1/2)(log det H₁ - log det H₀) ≤ (1/2) Tr Y - (1/4) Tr Y² + (1/6) Tr Y³`.
* `PRFS2`. `plaquette_incidence_count_eq_six`: on a four-dimensional torus the pairs of a
  plaquette and one of its four positions whose link is a given link number six.
  `wilsonHessMatCurl_flat_le_24`: the form of the curl matrix of the flat field is at most
  `24 ∑ᵢ vᵢ²`. `flat_wilson_plus_staple_spectral_ceiling`: with a matrix whose form is at most
  `C_st ∑ᵢ vᵢ²` added, the form is at most `(24 + C_st) ∑ᵢ vᵢ²`.
* `PRFS3`. `su2_su3_paramagnetic_resolvent_sq_floor_vs_u1`: on a torus with every period at least
  `2`, at the field with one link turned by the angle `θ` in a Cartan direction,
  `4 Λ₀⁻² sin² θ ≤ Tr((H₀⁻¹ H_para)²)` for SU(2) and `6 Λ₀⁻² sin² θ ≤ Tr((H₀⁻¹ H_para)²)` for
  SU(3); for the circle group `Tr((H₀⁻¹ H_para)²) = 0` at every field.
* `PRFS4`. `involution_paramagnetic_cubic_logDet_reduction`: under the involution of `PRFS1`,
  `(1/2)(log det (H₀ + Δ_e + Δ_o) - log det H₀) ≤ (1/2) Tr(H₀⁻¹ (Δ_e + Δ_o)) -
  (1/4) Tr((H₀⁻¹ Δ_e)²) - (1/4) Λ₀⁻² ∑ᵢⱼ (Δ_o)ᵢⱼ² + (1/6) Tr((H₀⁻¹ (Δ_e + Δ_o))³)`.
  `faithfulCarrier_flat_ceiling_and_haar_resolvent_weld`: for every group with a faithful
  carrier, with `H₀` the curl matrix of the flat field plus a symmetric matrix of form at most
  `C_st`, and the form of `H₀` at least `c₀ > 0`: the form of `H₀` is at most `24 + C_st`, and at
  every field the paramagnetic matrix has trace `0` and
  `(24 + C_st)⁻² ∑ᵢⱼ (H_para)ᵢⱼ² ≤ Tr((H₀⁻¹ H_para)²) ≤ c₀⁻² ∑ᵢⱼ (H_para)ᵢⱼ²`.
-/

set_option autoImplicit false

namespace Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Frobenius
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open MeasureTheory

noncomputable section

/-! ### Section 1 (`PRFS1`): SPD Resolvent-Squared Sandwich, Involution Split & Cubic `log det` -/

private lemma quadForm_orth_mulVec_prfs {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma spectral_bounds_inv_prfs {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsSymm) {c₀ Λ₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (hub : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ Λ₀ * (∑ i : I, (v i) ^ 2)) :
    ∃ (U : Matrix I I ℝ) (lam : I → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, c₀ ≤ lam i ∧ lam i ≤ Λ₀) ∧ (∀ i, 0 < lam i) ∧
      H = U * Matrix.diagonal lam * Uᵀ ∧
      H⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ ∧
      H.det = ∏ i : I, lam i ∧ 0 < H.det := by
  have hH_herm : H.IsHermitian := hH
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data H hH_herm
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hH_herm.eigenvalues
  have hH_diag : H = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hUdet2 : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hlam_bds : ∀ i : I, c₀ ≤ lam i ∧ lam i ≤ Λ₀ := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq : dotProduct (U.mulVec ei) (H.mulVec (U.mulVec ei)) = lam i := by
      rw [hH_diag, quadForm_orth_mulVec_prfs hUtU lam ei, Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hco (U.mulVec ei)
    have h2 := hub (U.mulVec ei)
    rw [hnorm, mul_one, hq] at h1 h2
    exact ⟨h1, h2⟩
  have hlam_pos : ∀ i : I, 0 < lam i := fun i ↦ lt_of_lt_of_le hc₀ (hlam_bds i).1
  have hinv_right : H * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) = 1 := by
    rw [hH_diag]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun i : I ↦ lam i * (lam i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i; exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
            rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hH_inv : H⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ :=
    Matrix.inv_eq_right_inv hinv_right
  have hdet_eq : H.det = ∏ i : I, lam i := by
    rw [hH_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc U.det * (∏ i : I, lam i) * U.det
        = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]
  have hdet_pos : 0 < H.det := hdet_eq ▸ Finset.prod_pos fun i _ ↦ hlam_pos i
  exact ⟨U, lam, hUtU, hUUt, hlam_bds, hlam_pos, hH_diag, hH_inv, hdet_eq, hdet_pos⟩

private lemma trace_sq_real_symm_eq_sum_sq {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (hM : M.IsSymm) :
    Matrix.trace (M * M) = ∑ i : I, ∑ j : I, (M i j) ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : M j i = M i j := congrFun (congrFun hM.eq i) j
  rw [hji, sq]

/-- **`PRFS1a` (`posDef_trace_inv_sq_mul_symm_sandwich`):**
    Exact two-sided SPD resolvent-squared Frobenius sandwich: for every real symmetric `H₀` with
    `0 < c₀ • 1 ≤ H₀ ≤ Λ₀ • 1` (`0 < Λ₀`) and every real symmetric `A`,
    `Λ₀⁻¹ ^ 2 * ∑_{i,j} (A i j)² ≤ Tr((H₀⁻¹ * A) ^ 2) ≤ c₀⁻¹ ^ 2 * ∑_{i,j} (A i j)²`. -/
theorem posDef_trace_inv_sq_mul_symm_sandwich {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ A : Matrix I I ℝ) (hH₀ : H₀.IsSymm) (hA : A.IsSymm)
    {c₀ Λ₀ : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀)
    (hco : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hub : ∀ v : I → ℝ, dotProduct v (H₀.mulVec v) ≤ Λ₀ * (∑ i : I, (v i) ^ 2)) :
    Λ₀⁻¹ ^ 2 * (∑ i : I, ∑ j : I, (A i j) ^ 2) ≤ Matrix.trace ((H₀⁻¹ * A) ^ 2) ∧
    Matrix.trace ((H₀⁻¹ * A) ^ 2) ≤ c₀⁻¹ ^ 2 * (∑ i : I, ∑ j : I, (A i j) ^ 2) := by
  obtain ⟨U, lam, hUtU, hUUt, hlam_bds, hlam_pos, _, hH₀_inv, _, _⟩ :=
    spectral_bounds_inv_prfs H₀ hH₀ hc₀ hco hub
  set B : Matrix I I ℝ := Uᵀ * A * U with hB_def
  have hB_symm : B.IsSymm := by
    rw [hB_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hB_sq : ∑ i : I, ∑ j : I, (B i j) ^ 2 = ∑ i : I, ∑ j : I, (A i j) ^ 2 := by
    rw [← trace_sq_real_symm_eq_sum_sq B hB_symm, ← trace_sq_real_symm_eq_sum_sq A hA, hB_def]
    calc Matrix.trace (Uᵀ * A * U * (Uᵀ * A * U))
        = Matrix.trace (Uᵀ * (A * (U * Uᵀ) * A) * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * (Uᵀ * (A * A))) := by
            rw [hUUt, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = Matrix.trace (A * A) := by
            rw [← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  set D : Matrix I I ℝ := Matrix.diagonal (fun i ↦ (lam i)⁻¹) with hD_def
  have htr_eq : Matrix.trace ((H₀⁻¹ * A) ^ 2) =
      ∑ i : I, ∑ j : I, (lam i)⁻¹ * (lam j)⁻¹ * (B i j) ^ 2 := by
    rw [sq, hH₀_inv]
    have hcyc : Matrix.trace (U * D * Uᵀ * A * (U * D * Uᵀ * A)) =
        Matrix.trace ((D * B) * (D * B)) := by
      rw [hB_def]
      calc Matrix.trace (U * D * Uᵀ * A * (U * D * Uᵀ * A))
          = Matrix.trace (U * (D * (Uᵀ * A * U) * D * (Uᵀ * A))) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((D * (Uᵀ * A * U) * D * (Uᵀ * A)) * U) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (D * (Uᵀ * A * U) * (D * (Uᵀ * A * U))) := by simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDB : ∀ a b : I, (D * B) a b = (lam a)⁻¹ * B a b := fun a b ↦ by
      rw [hD_def, Matrix.diagonal_mul]
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : B j i = B i j := congrFun (congrFun hB_symm.eq i) j
    rw [hDB, hDB, hji]
    ring
  rw [htr_eq, ← hB_sq]
  have hinv_bds : ∀ i : I, Λ₀⁻¹ ≤ (lam i)⁻¹ ∧ (lam i)⁻¹ ≤ c₀⁻¹ := fun i ↦
    ⟨inv_anti₀ (hlam_pos i) (hlam_bds i).2, inv_anti₀ hc₀ (hlam_bds i).1⟩
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmul : Λ₀⁻¹ ^ 2 ≤ (lam i)⁻¹ * (lam j)⁻¹ := by
      rw [sq]
      exact mul_le_mul (hinv_bds i).1 (hinv_bds j).1 (inv_nonneg.mpr hΛ₀.le)
        (inv_nonneg.mpr (hlam_pos i).le)
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmul : (lam i)⁻¹ * (lam j)⁻¹ ≤ c₀⁻¹ ^ 2 := by
      rw [sq]
      exact mul_le_mul (hinv_bds i).2 (hinv_bds j).2 (inv_nonneg.mpr (hlam_pos j).le)
        (inv_nonneg.mpr hc₀.le)
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

/-- **`PRFS1b` (`orthogonal_involution_trace_sq_split`):**
    Exact orthogonal-involution cross-term cancellation: whenever `Qᵀ Q = 1`, `Q * Qᵀ = 1`,
    `Qᵀ H₀ Q = H₀` (hence `Qᵀ H₀⁻¹ Q = H₀⁻¹`), `Qᵀ Δ_e Q = Δ_e`, and `Qᵀ Δ_o Q = -Δ_o`,
    `Tr((H₀⁻¹ * (Δ_e + Δ_o)) ^ 2) = Tr((H₀⁻¹ * Δ_e) ^ 2) + Tr((H₀⁻¹ * Δ_o) ^ 2)`. -/
theorem orthogonal_involution_trace_sq_split {I : Type*} [Fintype I] [DecidableEq I]
    (Q H₀ Δ_e Δ_o : Matrix I I ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hH₀_unit : IsUnit H₀.det)
    (hQH₀ : Qᵀ * H₀ * Q = H₀)
    (hQDe : Qᵀ * Δ_e * Q = Δ_e)
    (hQDo : Qᵀ * Δ_o * Q = -Δ_o) :
    Matrix.trace ((H₀⁻¹ * (Δ_e + Δ_o)) ^ 2) =
      Matrix.trace ((H₀⁻¹ * Δ_e) ^ 2) + Matrix.trace ((H₀⁻¹ * Δ_o) ^ 2) := by
  have hQH₀_inv : Qᵀ * H₀⁻¹ * Q = H₀⁻¹ := by
    have hmul : H₀ * (Qᵀ * H₀⁻¹ * Q) = 1 := by
      calc H₀ * (Qᵀ * H₀⁻¹ * Q)
          = (Qᵀ * H₀ * Q) * (Qᵀ * H₀⁻¹ * Q) := by rw [hQH₀]
        _ = Qᵀ * (H₀ * (Q * Qᵀ) * H₀⁻¹) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (H₀ * H₀⁻¹) * Q := by rw [hQQt, Matrix.mul_one]
        _ = Qᵀ * 1 * Q := by rw [Matrix.mul_nonsing_inv H₀ hH₀_unit]
        _ = 1 := by rw [Matrix.mul_one, hQtQ]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hcross0 : Matrix.trace (H₀⁻¹ * Δ_e * (H₀⁻¹ * Δ_o)) = 0 := by
    have hneg : Matrix.trace (H₀⁻¹ * Δ_e * (H₀⁻¹ * Δ_o)) =
        -Matrix.trace (H₀⁻¹ * Δ_e * (H₀⁻¹ * Δ_o)) := by
      calc Matrix.trace (H₀⁻¹ * Δ_e * (H₀⁻¹ * Δ_o))
          = Matrix.trace ((Qᵀ * H₀⁻¹ * Q) * (Qᵀ * Δ_e * Q) *
              ((Qᵀ * H₀⁻¹ * Q) * (Qᵀ * (-Δ_o) * Q))) := by
              rw [hQH₀_inv, hQDe, Matrix.mul_neg, Matrix.neg_mul, hQDo, neg_neg]
        _ = Matrix.trace (Qᵀ * (H₀⁻¹ * (Q * Qᵀ) * Δ_e * (Q * Qᵀ) * H₀⁻¹ * (Q * Qᵀ) * (-Δ_o)) *
              Q) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Q * (Qᵀ * (H₀⁻¹ * Δ_e * H₀⁻¹ * (-Δ_o)))) := by
              rw [hQQt, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = Matrix.trace (H₀⁻¹ * Δ_e * H₀⁻¹ * (-Δ_o)) := by
              rw [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
        _ = -Matrix.trace (H₀⁻¹ * Δ_e * (H₀⁻¹ * Δ_o)) := by
              rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
    linarith
  have hcross0' : Matrix.trace (H₀⁻¹ * Δ_o * (H₀⁻¹ * Δ_e)) = 0 := by
    rw [Matrix.trace_mul_comm]; exact hcross0
  rw [sq, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross0, hcross0']
  ring

private lemma real_log_one_add_le_cubic_prfs {y : ℝ} (hy : -1 < y) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const (3 : ℝ))
    have h4 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 t := (hasDerivAt_id' t).const_add 1
      exact ha.log h1t
    refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
    field_simp [h1t]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hge0 : 0 ≤ g y := by
    by_cases h0 : 0 ≤ y
    · have hcont : ContinuousOn g (Set.Icc 0 y) := fun t ht ↦
        (hderiv t (show (-1 : ℝ) < t by linarith [ht.1])).continuousAt.continuousWithinAt
      have hmono : MonotoneOn g (Set.Icc 0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hcont
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hderiv t (show (-1 : ℝ) < t by
              linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t (show (-1 : ℝ) < t by linarith [ht.1])).deriv]
            exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.1]))
      have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
      linarith [hg0]
    · have hy0 : y ≤ 0 := le_of_not_ge h0
      have hcont : ContinuousOn g (Set.Icc y 0) := fun t ht ↦
        (hderiv t (show (-1 : ℝ) < t by linarith [ht.1])).continuousAt.continuousWithinAt
      have hanti : AntitoneOn g (Set.Icc y 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc y 0) hcont
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hderiv t (show (-1 : ℝ) < t by
              linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t (show (-1 : ℝ) < t by linarith [ht.1])).deriv]
            have hcube : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t, ht.2]
            exact div_nonpos_of_nonpos_of_nonneg hcube (by linarith [ht.1]))
      have := hanti ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
      linarith [hg0]
  dsimp [g] at hge0
  linarith

private lemma quadForm_conj_prfs {I : Type*} [Fintype I] (S H : Matrix I I ℝ)
    (hS : Sᵀ = S) (w : I → ℝ) :
    dotProduct w ((S * H * S).mulVec w) = dotProduct (S.mulVec w) (H.mulVec (S.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS]

/-- **`PRFS1c` (`posDef_logDet_cubic_oddTaylor_prfs`):**
    Self-contained `HEAD`-only unconditional cubic (`k = 2`) `THEOREM ODD-TAYLOR-LOGDET` upper
    bound across the entire SPD cone: for all symmetric coercive `H₀, H₁`, letting `Δ := H₁ - H₀`,
    `(1/2)(log H₁.det - log H₀.det) ≤ (1/2) Tr(Y) - (1/4) Tr(Y²) + (1/6) Tr(Y³)` (`Y = H₀⁻¹ Δ`). -/
theorem posDef_logDet_cubic_oddTaylor_prfs {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ H₁ : Matrix I I ℝ) (hH₀ : H₀.IsSymm) (hH₁ : H₁.IsSymm)
    {c₀ c₁ Λ₀ Λ₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hub₀ : ∀ v : I → ℝ, dotProduct v (H₀.mulVec v) ≤ Λ₀ * (∑ i : I, (v i) ^ 2))
    (hco₁ : ∀ v : I → ℝ, c₁ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₁.mulVec v))
    (hub₁ : ∀ v : I → ℝ, dotProduct v (H₁.mulVec v) ≤ Λ₁ * (∑ i : I, (v i) ^ 2)) :
    0 < H₀.det ∧ 0 < H₁.det ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (H₁ - H₀)) -
      (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (H₁ - H₀)) ^ 2) +
      (1 / 6 : ℝ) * Matrix.trace ((H₀⁻¹ * (H₁ - H₀)) ^ 3) := by
  obtain ⟨U, lam, hUtU, hUUt, _, hlam_pos, hH₀_diag, hH₀_inv, _, hdet₀_pos⟩ :=
    spectral_bounds_inv_prfs H₀ hH₀ hc₀ hco₀ hub₀
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet₁_pos⟩ :=
    spectral_bounds_inv_prfs H₁ hH₁ hc₁ hco₁ hub₁
  set S : Matrix I I ℝ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ with hS_def
  have hS_symm : Sᵀ = S := by
    rw [hS_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = H₀⁻¹ := by
    rw [hS_def, hH₀_inv]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
            · rfl
  have hSH₀S : S * H₀ * S = 1 := by
    rw [hS_def, hH₀_diag]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal lam * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · have hs : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
                Real.mul_self_sqrt (hlam_pos i).le
              field_simp [hs]; linarith
            · rfl
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hSdet2 : S.det * S.det = H₀.det⁻¹ := by
    have h1 : (S * H₀ * S).det = 1 := by rw [hSH₀S, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hne : H₀.det ≠ 0 := ne_of_gt hdet₀_pos
    field_simp [hne]; linarith
  set M : Matrix I I ℝ := S * H₁ * S with hM_def
  have hM_symm : M.IsSymm := by
    change (S * H₁ * S)ᵀ = S * H₁ * S
    rw [Matrix.transpose_mul, hS_symm, Matrix.transpose_mul, hS_symm, hH₁.eq]
    exact (Matrix.mul_assoc S H₁ S).symm
  have hM_herm : M.IsHermitian := hM_symm
  obtain ⟨V, hVhV, hVVh, hM_spec⟩ := Aperanton.ClusterTrace.spectral_data M hM_herm
  have hVt_eq : Vᴴ = Vᵀ := Matrix.conjTranspose_eq_transpose_of_trivial V
  have hVtV : Vᵀ * V = 1 := hVt_eq ▸ hVhV
  have hVVt : V * Vᵀ = 1 := hVt_eq ▸ hVVh
  set μ : I → ℝ := hM_herm.eigenvalues
  have hM_diag : M = V * Matrix.diagonal μ * Vᵀ := hVt_eq ▸ hM_spec
  have hVdet2 : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hVtV
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hμ_pos : ∀ i : I, 0 < μ i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    let w : I → ℝ := V.mulVec ei
    let z : I → ℝ := S.mulVec w
    have hμ_eq : μ i = dotProduct z (H₁.mulVec z) := by
      have h1 : dotProduct w (M.mulVec w) = μ i := by
        rw [hM_diag, quadForm_orth_mulVec_prfs hVtV μ ei, Finset.sum_eq_single i]
        · simp [ei]
        · intro j _ hji; simp [ei, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← h1]
      exact quadForm_conj_prfs S H₁ hS_symm w
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : (Vᵀ * V).mulVec ei = 0 := by rw [← Matrix.mulVec_mulVec]; simp [w, hw0]
      rw [hVtV, Matrix.one_mulVec] at h1
      have hi := congrFun h1 i; simp [ei] at hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h1 : (S * H₀ * S).mulVec w = 0 := by
        rw [← Matrix.mulVec_mulVec]; change (S * H₀).mulVec z = 0; rw [hz0, Matrix.mulVec_zero]
      rw [hSH₀S, Matrix.one_mulVec] at h1
      exact hw_ne h1
    have hsum_pos : 0 < ∑ j : I, (z j) ^ 2 := by
      have hex : ∃ j : I, z j ≠ 0 := by
        by_contra hall; apply hz_ne; funext j; by_contra hzj; exact hall ⟨j, hzj⟩
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ j₀))
    rw [hμ_eq]
    exact lt_of_lt_of_le (mul_pos hc₁ hsum_pos) (hco₁ z)
  set Δ := H₁ - H₀ with hΔ_def
  set Y := H₀⁻¹ * Δ with hY_def
  set K := S * Δ * S with hK_def
  have hK_eq : K = M - 1 := by
    rw [hK_def, hΔ_def, Matrix.mul_sub, Matrix.sub_mul, hSH₀S, ← hM_def]
  have hK_diag : K = V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ := by
    rw [hK_eq, hM_diag]
    have h1 : (1 : Matrix I I ℝ) = V * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
    conv_lhs => arg 2; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hK_pow_diag : ∀ k : ℕ,
      K ^ (k + 1) = V * Matrix.diagonal (fun i ↦ (μ i - 1) ^ (k + 1)) * Vᵀ := by
    intro k
    induction k with
    | zero => simpa using hK_diag
    | succ k ih =>
      rw [pow_succ, ih, hK_diag]
      calc V * Matrix.diagonal (fun i ↦ (μ i - 1) ^ (k + 1)) * Vᵀ *
            (V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ)
          = V * (Matrix.diagonal (fun i ↦ (μ i - 1) ^ (k + 1)) * (Vᵀ * V) *
              Matrix.diagonal (fun i ↦ μ i - 1)) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i ↦ (μ i - 1) ^ (k + 2)) * Vᵀ := by
              rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              rfl
  have htr_K : ∀ k : ℕ, Matrix.trace (K ^ (k + 1)) = ∑ i : I, (μ i - 1) ^ (k + 1) := fun k ↦ by
    rw [hK_pow_diag k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr_Y1 : Matrix.trace Y = ∑ i : I, (μ i - 1) := by
    have h0 := htr_K 0
    simp only [zero_add, pow_one] at h0
    rw [← h0, hY_def, hK_def, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S,
      Matrix.mul_assoc]
  have htr_Y2 : Matrix.trace (Y ^ 2) = ∑ i : I, (μ i - 1) ^ 2 := by
    rw [← htr_K 1, sq, sq, hY_def, hK_def]
    calc Matrix.trace (H₀⁻¹ * Δ * (H₀⁻¹ * Δ))
        = Matrix.trace (S * (S * Δ * S * S * Δ)) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * Δ * S * S * Δ) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Δ * S * (S * Δ * S)) := by simp only [Matrix.mul_assoc]
  have htr_Y3 : Matrix.trace (Y ^ 3) = ∑ i : I, (μ i - 1) ^ 3 := by
    rw [← htr_K 2, pow_succ, sq, pow_succ, sq, hY_def, hK_def]
    calc Matrix.trace (H₀⁻¹ * Δ * (H₀⁻¹ * Δ) * (H₀⁻¹ * Δ))
        = Matrix.trace (S * (S * Δ * S * S * Δ * S * S * Δ)) := by
            rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * Δ * S * S * Δ * S * S * Δ) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Δ * S * (S * Δ * S) * (S * Δ * S)) := by simp only [Matrix.mul_assoc]
  have hlog_eq : Real.log H₁.det - Real.log H₀.det = ∑ i : I, Real.log (μ i) := by
    have hMdet_eq : M.det = ∏ i : I, μ i := by
      rw [hM_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
      calc V.det * (∏ i : I, μ i) * V.det = (V.det * V.det) * (∏ i : I, μ i) := by ring
        _ = ∏ i : I, μ i := by rw [hVdet2, one_mul]
    have hMdet_ratio : M.det = H₁.det / H₀.det := by
      rw [hM_def, Matrix.det_mul, Matrix.det_mul, div_eq_mul_inv]
      calc S.det * H₁.det * S.det = H₁.det * (S.det * S.det) := by ring
        _ = H₁.det * H₀.det⁻¹ := by rw [hSdet2]
    rw [← Real.log_div (ne_of_gt hdet₁_pos) (ne_of_gt hdet₀_pos), ← hMdet_ratio, hMdet_eq,
      Real.log_prod fun i _ ↦ ne_of_gt (hμ_pos i)]
  have hsum_le : ∑ i : I, Real.log (μ i) ≤
      ∑ i : I, ((μ i - 1) - (μ i - 1) ^ 2 / 2 + (μ i - 1) ^ 3 / 3) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := real_log_one_add_le_cubic_prfs (y := μ i - 1) (by linarith [hμ_pos i])
    simpa [add_sub_cancel] using h1
  refine ⟨hdet₀_pos, hdet₁_pos, ?_⟩
  rw [hlog_eq, htr_Y1, htr_Y2, htr_Y3]
  have hrhs : ∑ i : I, ((μ i - 1) - (μ i - 1) ^ 2 / 2 + (μ i - 1) ^ 3 / 3) =
      (∑ i : I, (μ i - 1)) - (1 / 2 : ℝ) * (∑ i : I, (μ i - 1) ^ 2) +
        (1 / 3 : ℝ) * (∑ i : I, (μ i - 1) ^ 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  linarith

/-! ### Section 2 (`PRFS2`): Exact 4D 6-Plaquette Incidence & Flat Wilson Curl Ceiling `24` -/

private def unshiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

private lemma shiftSite4D_eq_iff {N : Fin 4 → ℕ} (x y : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ = y ↔ x = unshiftSite4D y μ := by
  constructor
  · intro h
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ
      have hc := congrFun h ρ
      simp only [shiftSite4D, Function.update_self] at hc
      simp only [unshiftSite4D, Function.update_self, ← hc, add_sub_cancel_right]
    · have hc := congrFun h ρ
      simp only [shiftSite4D, unshiftSite4D, Function.update_of_ne hρ] at hc ⊢
      exact hc
  · intro h
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ
      have hc := congrFun h ρ
      simp only [unshiftSite4D, Function.update_self] at hc
      simp only [shiftSite4D, Function.update_self, hc, sub_add_cancel]
    · have hc := congrFun h ρ
      simp only [shiftSite4D, unshiftSite4D, Function.update_of_ne hρ] at hc ⊢
      exact hc

/-- **`PRFS2a` (`plaquette_incidence_count_eq_six`):**
    On EVERY 4D torus `N` (`[∀ μ, NeZero (N μ)]`), every link `e : Link4D N` appears in
    EXACTLY `6` `(plaquette, corner)` pairs (`3` orthogonal planes × `2` orientations). -/
theorem plaquette_incidence_count_eq_six {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e : Link4D N) :
    (∑ p : Plaquette4D N, ∑ k : Fin 4, if plaqFourLinks4D p k = e then (1 : ℝ) else 0) = 6 := by
  rcases e with ⟨y, ρ⟩
  rw [Finset.sum_comm, Fin.sum_univ_four]
  have hsum_dir : ∀ (P : (Fin 4 × Fin 4) → Prop) [DecidablePred P],
      (∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if P d.1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun d : {d : Fin 4 × Fin 4 // d.1 < d.2} ↦ P d.1)).card : ℝ) := by
    intro P _
    simp [Finset.sum_boole]
  have h0 : (∑ p : Plaquette4D N, if plaqFourLinks4D p 0 = (y, ρ) then (1 : ℝ) else 0) =
      ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.1 = ρ then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun d _ ↦ by simp [plaqFourLinks4D]
    · intro x _ hxy
      exact Finset.sum_eq_zero fun d _ ↦ by simp [plaqFourLinks4D, hxy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have h3 : (∑ p : Plaquette4D N, if plaqFourLinks4D p 3 = (y, ρ) then (1 : ℝ) else 0) =
      ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.2 = ρ then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun d _ ↦ by simp [plaqFourLinks4D]
    · intro x _ hxy
      exact Finset.sum_eq_zero fun d _ ↦ by simp [plaqFourLinks4D, hxy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have h1 : (∑ p : Plaquette4D N, if plaqFourLinks4D p 1 = (y, ρ) then (1 : ℝ) else 0) =
      ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.2 = ρ then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single (unshiftSite4D y d.1.1)]
    · simp [plaqFourLinks4D, Prod.mk.injEq, shiftSite4D_eq_iff]
    · intro x _ hxne
      simp [plaqFourLinks4D, Prod.mk.injEq, shiftSite4D_eq_iff, hxne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ p : Plaquette4D N, if plaqFourLinks4D p 2 = (y, ρ) then (1 : ℝ) else 0) =
      ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.1 = ρ then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single (unshiftSite4D y d.1.2)]
    · simp [plaqFourLinks4D, Prod.mk.injEq, shiftSite4D_eq_iff]
    · intro x _ hxne
      simp [plaqFourLinks4D, Prod.mk.injEq, shiftSite4D_eq_iff, hxne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2, h3]
  have hcard_nat : ∀ σ : Fin 4,
      (Finset.univ.filter (fun d : {d : Fin 4 × Fin 4 // d.1 < d.2} ↦ d.1.1 = σ)).card +
      (Finset.univ.filter (fun d : {d : Fin 4 × Fin 4 // d.1 < d.2} ↦ d.1.2 = σ)).card = 3 := by
    decide
  have hcard : ∀ σ : Fin 4,
      (∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.1 = σ then (1 : ℝ) else 0) +
      (∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, if d.1.2 = σ then (1 : ℝ) else 0) = 3 := by
    intro σ
    rw [hsum_dir (fun d : Fin 4 × Fin 4 ↦ d.1 = σ),
      hsum_dir (fun d : Fin 4 × Fin 4 ↦ d.2 = σ)]
    exact_mod_cast hcard_nat σ
  linarith [hcard ρ]

/-- **`PRFS2b` (`wilsonHessMatCurl_flat_le_24`):**
    Exact volume-independent flat 4D Wilson curl spectral ceiling: for EVERY 4D torus `N` and
    EVERY Frobenius-orthonormal skew-Hermitian basis `T : Fin m → Matrix (Fin d) (Fin d) ℂ`,
    `dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T).mulVec v) ≤ 24 * ∑ i, (v i) ^ 2`. -/
theorem wilsonHessMatCurl_flat_le_24 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    (v : Link4D N × Fin m → ℝ) :
    dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T).mulVec v) ≤
      24 * ∑ i : Link4D N × Fin m, (v i) ^ 2 := by
  let X := vecToSkewField T v
  have hquad := (wilsonHessMat_symm_and_threeTerm_split
    (fun _ : Link4D N ↦ (1 : Matrix.unitaryGroup (Fin d) ℂ)) T).2.2.2.2.1 v
  rw [hquad]
  have hpt : ∀ p : Plaquette4D N,
      wilsonPlaqQuadCurl (fun _ ↦ 1) X p ≤ 4 * plaqFluctEnergy4D X p := fun p ↦ by
    unfold wilsonPlaqQuadCurl plaqCovCurlExact plaqFluctEnergy4D
    have h0 : ∀ k : Fin 4, frobNorm (plaqBaseTransportedLinks (fun _ ↦ 1) X p k) =
        frobNorm (X (plaqFourLinks4D p k)) := fun k ↦ by
      have hU : ∀ j : Fin 4, frobNorm (((fun _ : Link4D N ↦
          (1 : Matrix.unitaryGroup (Fin d) ℂ)) (plaqFourLinks4D p j)).1 - 1) ≤ 0 :=
        fun _ ↦ by simp
      exact (plaqBaseTransportedLinks_sub_flat_le (fun _ ↦ 1) X p le_rfl hU k).1
    have htri : frobNorm (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0 +
        plaqBaseTransportedLinks (fun _ ↦ 1) X p 1 +
        plaqBaseTransportedLinks (fun _ ↦ 1) X p 2 +
        plaqBaseTransportedLinks (fun _ ↦ 1) X p 3) ≤
        ∑ k : Fin 4, frobNorm (X (plaqFourLinks4D p k)) := by
      have h1 := frobNorm_add_le
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0 +
          plaqBaseTransportedLinks (fun _ ↦ 1) X p 1 +
          plaqBaseTransportedLinks (fun _ ↦ 1) X p 2)
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 3)
      have h2 := frobNorm_add_le
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0 +
          plaqBaseTransportedLinks (fun _ ↦ 1) X p 1)
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 2)
      have h3 := frobNorm_add_le
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0)
        (plaqBaseTransportedLinks (fun _ ↦ 1) X p 1)
      rw [h0 3] at h1
      rw [h0 2] at h2
      rw [h0 0, h0 1] at h3
      simp only [Fin.sum_univ_four]
      linarith
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    let a : Fin 4 → ℝ := fun k ↦ frobNorm (X (plaqFourLinks4D p k))
    have hcs : (∑ k : Fin 4, a k) ^ 2 ≤ 4 * ∑ k : Fin 4, (a k) ^ 2 := by
      simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
        sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 2 - a 3)]
    exact hsq.trans hcs
  have hsum_en : (∑ p : Plaquette4D N, plaqFluctEnergy4D X p) =
      6 * ∑ e : Link4D N, frobNorm (X e) ^ 2 := by
    have hre : (∑ p : Plaquette4D N, plaqFluctEnergy4D X p) =
        ∑ e : Link4D N,
          (∑ p : Plaquette4D N, ∑ k : Fin 4,
            if plaqFourLinks4D p k = e then (1 : ℝ) else 0) * frobNorm (X e) ^ 2 := by
      have hinner : ∀ p : Plaquette4D N,
          plaqFluctEnergy4D X p =
            ∑ e : Link4D N, (∑ k : Fin 4,
              if plaqFourLinks4D p k = e then (1 : ℝ) else 0) * frobNorm (X e) ^ 2 := fun p ↦ by
        unfold plaqFluctEnergy4D
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single (plaqFourLinks4D p k)]
        · simp
        · intro e _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hre]
    simp_rw [plaquette_incidence_count_eq_six, ← Finset.mul_sum]
  have hX_norm : ∀ e : Link4D N, frobNorm (X e) ^ 2 = ∑ a : Fin m, (v (e, a)) ^ 2 := fun e ↦ by
    dsimp [X, vecToSkewField]
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_sum_left_ecwh]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [frobInner_smul_left, frobInner_sum_right_general]
    rw [Finset.sum_eq_single a]
    · rw [frobInner_smul_right, hT_orth a a]; simp [sq]
    · intro b _ hba; rw [frobInner_smul_right, hT_orth a b]; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsum_v : (∑ e : Link4D N, frobNorm (X e) ^ 2) = ∑ i : Link4D N × Fin m, (v i) ^ 2 := by
    rw [Fintype.sum_prod_type (fun i : Link4D N × Fin m ↦ (v i) ^ 2)]
    exact Finset.sum_congr rfl fun e _ ↦ hX_norm e
  calc ∑ p : Plaquette4D N, wilsonPlaqQuadCurl (fun _ ↦ 1) X p
      ≤ ∑ p : Plaquette4D N, 4 * plaqFluctEnergy4D X p := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = 4 * ∑ p : Plaquette4D N, plaqFluctEnergy4D X p := by rw [← Finset.mul_sum]
    _ = 4 * (6 * ∑ e : Link4D N, frobNorm (X e) ^ 2) := by rw [hsum_en]
    _ = 24 * ∑ i : Link4D N × Fin m, (v i) ^ 2 := by rw [hsum_v]; ring

/-- **`PRFS2c` (`flat_wilson_plus_staple_spectral_ceiling`):**
    Volume-independent spectral ceiling `24 + C_st` for `H_curl(1) + H_st`. -/
theorem flat_wilson_plus_staple_spectral_ceiling {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    (H_st : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) {C_st : ℝ}
    (hHst_ub : ∀ v : Link4D N × Fin m → ℝ,
      dotProduct v (H_st.mulVec v) ≤ C_st * ∑ i, (v i) ^ 2)
    (v : Link4D N × Fin m → ℝ) :
    dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T + H_st).mulVec v) ≤
      (24 + C_st) * ∑ i : Link4D N × Fin m, (v i) ^ 2 := by
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 := wilsonHessMatCurl_flat_le_24 T hT_orth v
  have h2 := hHst_ub v
  linarith


/-! ### Section 3 (`PRFS3`): Volume-Independent `SU(2)` / `#P1 SU(3)` vs. `U(1)` Resolvent Floor -/

private lemma symm_block_sum_sq_le_total_prfs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m : ℕ}
    (A : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) (hA : A.IsSymm)
    {e₁ e₂ : Link4D N} (hne : e₁ ≠ e₂) :
    2 * (∑ a : Fin m, ∑ b : Fin m, (A (e₁, a) (e₂, b)) ^ 2) ≤
      ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, (A i j) ^ 2 := by
  have hpair : ∀ e' : Link4D N,
      (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, (A i j) ^ 2) =
      ∑ e : Link4D N, ∑ f : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f, b)) ^ 2 := by
    intro _
    rw [Fintype.sum_prod_type
      (fun i : Link4D N × Fin m ↦ ∑ j : Link4D N × Fin m, (A i j) ^ 2)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : ∀ a : Fin m, (∑ j : Link4D N × Fin m, (A (e, a) j) ^ 2) =
        ∑ f : Link4D N, ∑ b : Fin m, (A (e, a) (f, b)) ^ 2 := fun a ↦
      Fintype.sum_prod_type (fun j : Link4D N × Fin m ↦ (A (e, a) j) ^ 2)
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hpair e₁]
  have hsym : (∑ a : Fin m, ∑ b : Fin m, (A (e₂, a) (e₁, b)) ^ 2) =
      ∑ a : Fin m, ∑ b : Fin m, (A (e₁, a) (e₂, b)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hba : A (e₂, b) (e₁, a) = A (e₁, a) (e₂, b) :=
      congrFun (congrFun hA.eq (e₁, a)) (e₂, b)
    rw [hba]
  have hinner : ∀ e f : Link4D N,
      (∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f, b)) ^ 2) ≤
      ∑ f' : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f', b)) ^ 2 := fun e f ↦
    Finset.single_le_sum
      (f := fun f' : Link4D N ↦ ∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f', b)) ^ 2)
      (fun f' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ f)
  have htwo :
      (∑ f' : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e₁, a) (f', b)) ^ 2) +
      (∑ f' : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e₂, a) (f', b)) ^ 2) ≤
      ∑ e : Link4D N, ∑ f' : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f', b)) ^ 2 := by
    have hsub : ({e₁, e₂} : Finset (Link4D N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun e : Link4D N ↦ ∑ f' : Link4D N, ∑ a : Fin m, ∑ b : Fin m, (A (e, a) (f', b)) ^ 2)
      (fun e _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rwa [Finset.sum_pair hne] at hle
  linarith [hinner e₁ e₂, hinner e₂ e₁, hsym]

/-- **`PRFS3` (`su2_su3_paramagnetic_resolvent_sq_floor_vs_u1`):**
    Exact volume-independent `2 C_A(N) * Λ₀⁻² * sin² θ` non-Abelian paramagnetic resolvent-squared
    separation on EVERY 4D torus (`∀ μ, 2 ≤ N μ`) and EVERY twist angle `θ : ℝ`:
    1. `4D SU(2)`: `4 * Λ₀⁻¹ ^ 2 * (Real.sin θ) ^ 2 ≤ Tr((H₀⁻¹ * H_para(U_θ)) ^ 2)`;
    2. `#P1 4D SU(3)`: `6 * Λ₀⁻¹ ^ 2 * (Real.sin θ) ^ 2 ≤ Tr((H₀⁻¹ * H_para(U_θ)) ^ 2)`;
    3. `4D U(1)`: `Tr((H₀⁻¹ * H_para(U_u1)) ^ 2) = 0` identically. -/
theorem su2_su3_paramagnetic_resolvent_sq_floor_vs_u1
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ, 2 ≤ N μ) (θ : ℝ)
    (U_u1 : Link4D N → Matrix.unitaryGroup (Fin 1) ℂ)
    (H₀_2 : Matrix (Link4D N × Fin 3) (Link4D N × Fin 3) ℝ) (hH2 : H₀_2.IsSymm)
    (H₀_3 : Matrix (Link4D N × Fin 8) (Link4D N × Fin 8) ℝ) (hH3 : H₀_3.IsSymm)
    (H₀_1 : Matrix (Link4D N × Fin 1) (Link4D N × Fin 1) ℝ)
    {c₀ Λ₀ : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀)
    (hco2 : ∀ v, c₀ * (∑ i, (v i) ^ 2) ≤ dotProduct v (H₀_2.mulVec v))
    (hub2 : ∀ v, dotProduct v (H₀_2.mulVec v) ≤ Λ₀ * (∑ i, (v i) ^ 2))
    (hco3 : ∀ v, c₀ * (∑ i, (v i) ^ 2) ≤ dotProduct v (H₀_3.mulVec v))
    (hub3 : ∀ v, dotProduct v (H₀_3.mulVec v) ≤ Λ₀ * (∑ i, (v i) ^ 2)) :
    4 * Λ₀⁻¹ ^ 2 * (Real.sin θ) ^ 2 ≤
      Matrix.trace ((H₀_2⁻¹ * wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ))
        su2OrthoBasis) ^ 2) ∧
    6 * Λ₀⁻¹ ^ 2 * (Real.sin θ) ^ 2 ≤
      Matrix.trace ((H₀_3⁻¹ * wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ))
        su3OrthoBasis) ^ 2) ∧
    Matrix.trace ((H₀_1⁻¹ * wilsonHessMatPara U_u1 u1OrthoBasis) ^ 2) = 0 := by
  let e₁ : Link4D N := (0, 0)
  let e₂ : Link4D N := (shiftSite4D 0 0, 1)
  have hne : e₁ ≠ e₂ := fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
  have hlat := su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1 hN2 θ U_u1
  have hs2 := posDef_trace_inv_sq_mul_symm_sandwich H₀_2
    (wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis)
    hH2 (wilsonHessMat_symm_and_threeTerm_split _ _).2.2.1 hc₀ hΛ₀ hco2 hub2
  have hb2 := symm_block_sum_sq_le_total_prfs
    (wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis)
    (wilsonHessMat_symm_and_threeTerm_split _ _).2.2.1 hne
  rw [hlat.2.2.1] at hb2
  have hs3 := posDef_trace_inv_sq_mul_symm_sandwich H₀_3
    (wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis)
    hH3 (wilsonHessMat_symm_and_threeTerm_split _ _).2.2.1 hc₀ hΛ₀ hco3 hub3
  have hb3 := symm_block_sum_sq_le_total_prfs
    (wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis)
    (wilsonHessMat_symm_and_threeTerm_split _ _).2.2.1 hne
  rw [hlat.2.2.2.1] at hb3
  have hΛ2_nn : 0 ≤ Λ₀⁻¹ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hb2 hΛ2_nn
    linarith [hs2.1]
  · have h1 := mul_le_mul_of_nonneg_left hb3 hΛ2_nn
    linarith [hs3.1]
  · rw [(wilsonHessMat_u1_exact_collapse U_u1).1, Matrix.mul_zero, zero_pow (by norm_num),
      Matrix.trace_zero]

/-! ### Section 4 (`PRFS4`): Involution Cubic `log det` Reduction & `linkHaar4D` Spectral Weld -/

/-- **`PRFS4a` (`involution_paramagnetic_cubic_logDet_reduction`):**
    Combines `PRFS1a`, `PRFS1b`, and `PRFS1c`: for any `Q`-invariant coercive `H₀ ≤ Λ₀ • 1` and
    perturbation `Δ = Δ_e + Δ_o` (`Q`-even + `Q`-odd symmetric), drops the cross term identically
    and bounds the odd-channel `-(1/4) Tr((H₀⁻¹ Δ_o)²)` below by `-(1/4) Λ₀⁻² ∑ (Δ_o i j)²`. -/
theorem involution_paramagnetic_cubic_logDet_reduction {I : Type*} [Fintype I] [DecidableEq I]
    (Q H₀ Δ_e Δ_o : Matrix I I ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hH₀ : H₀.IsSymm) (hDe : Δ_e.IsSymm) (hDo : Δ_o.IsSymm)
    (hQH₀ : Qᵀ * H₀ * Q = H₀) (hQDe : Qᵀ * Δ_e * Q = Δ_e) (hQDo : Qᵀ * Δ_o * Q = -Δ_o)
    {c₀ c₁ Λ₀ Λ₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hΛ₀ : 0 < Λ₀)
    (hco₀ : ∀ v, c₀ * (∑ i, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hub₀ : ∀ v, dotProduct v (H₀.mulVec v) ≤ Λ₀ * (∑ i, (v i) ^ 2))
    (hco₁ : ∀ v, c₁ * (∑ i, (v i) ^ 2) ≤ dotProduct v ((H₀ + (Δ_e + Δ_o)).mulVec v))
    (hub₁ : ∀ v, dotProduct v ((H₀ + (Δ_e + Δ_o)).mulVec v) ≤ Λ₁ * (∑ i, (v i) ^ 2)) :
    let H₁ := H₀ + (Δ_e + Δ_o)
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (Δ_e + Δ_o)) -
      (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * Δ_e) ^ 2) -
      (1 / 4 : ℝ) * Λ₀⁻¹ ^ 2 * (∑ i : I, ∑ j : I, (Δ_o i j) ^ 2) +
      (1 / 6 : ℝ) * Matrix.trace ((H₀⁻¹ * (Δ_e + Δ_o)) ^ 3) := by
  dsimp only
  set H₁ := H₀ + (Δ_e + Δ_o) with hH₁_def
  have hH₁ : H₁.IsSymm := hH₀.add (hDe.add hDo)
  have hcubic := posDef_logDet_cubic_oddTaylor_prfs H₀ H₁ hH₀ hH₁ hc₀ hc₁ hco₀ hub₀ hco₁ hub₁
  have hsub : H₁ - H₀ = Δ_e + Δ_o := by rw [hH₁_def]; abel
  have hH₀_unit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr (ne_of_gt hcubic.1)
  have hsplit := orthogonal_involution_trace_sq_split Q H₀ Δ_e Δ_o hQtQ hQQt hH₀_unit hQH₀ hQDe hQDo
  have hsand := posDef_trace_inv_sq_mul_symm_sandwich H₀ Δ_o hH₀ hDo hc₀ hΛ₀ hco₀ hub₀
  rw [hsub] at hcubic
  linarith [hcubic.2.2, hsplit, hsand.1]

/-- **`PRFS4b` (`faithfulCarrier_flat_ceiling_and_haar_resolvent_weld`):**
    Complete lattice-measure (`linkHaar4D G`) instantiation of the volume-independent `24 + C_st`
    flat ceiling and a.e. resolvent-squared paramagnetic Frobenius sandwich across every
    `FaithfulGaugeCarrier G d` (instantiated on `#P1 4D SU(3)` over `linkHaar4D (SUNGroup 3)`). -/
theorem faithfulCarrier_flat_ceiling_and_haar_resolvent_weld
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d m : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ, 2 ≤ N μ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    (H_st : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) (hHst : H_st.IsSymm)
    {c₀ C_st : ℝ} (hc₀ : 0 < c₀) (hCst : 0 ≤ C_st)
    (hco₀ : ∀ v, c₀ * (∑ i, (v i) ^ 2) ≤
      dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T + H_st).mulVec v))
    (hHst_ub : ∀ v, dotProduct v (H_st.mulVec v) ≤ C_st * ∑ i, (v i) ^ 2) :
    let H₀ := wilsonHessMatCurl (fun _ ↦ 1) T + H_st
    let Λ₀ := 24 + C_st
    linkHaar4D G N (Set.univ : Set (Link4D N → G)) = 1 ∧
    (∀ v, dotProduct v (H₀.mulVec v) ≤ Λ₀ * ∑ i, (v i) ^ 2) ∧
    ∀ᵐ U : Link4D N → G ∂(linkHaar4D G N),
      let U_mat := carrierLinkUnitary F U
      Matrix.trace (wilsonHessMatPara U_mat T) = 0 ∧
      Λ₀⁻¹ ^ 2 * (∑ i, ∑ j, (wilsonHessMatPara U_mat T i j) ^ 2) ≤
        Matrix.trace ((H₀⁻¹ * wilsonHessMatPara U_mat T) ^ 2) ∧
      Matrix.trace ((H₀⁻¹ * wilsonHessMatPara U_mat T) ^ 2) ≤
        c₀⁻¹ ^ 2 * (∑ i, ∑ j, (wilsonHessMatPara U_mat T i j) ^ 2) := by
  dsimp only
  set H₀ := wilsonHessMatCurl (fun _ ↦ 1) T + H_st
  set Λ₀ := 24 + C_st
  have hH₀_symm : H₀.IsSymm :=
    (wilsonHessMat_symm_and_threeTerm_split
      (fun _ : Link4D N ↦ (1 : Matrix.unitaryGroup (Fin d) ℂ)) T).1.add hHst
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  have hub₀ : ∀ v, dotProduct v (H₀.mulVec v) ≤ Λ₀ * ∑ i, (v i) ^ 2 := fun v ↦
    flat_wilson_plus_staple_spectral_ceiling T hT_orth H_st hHst_ub v
  refine ⟨measure_univ, hub₀, Filter.Eventually.of_forall fun U ↦ ?_⟩
  set U_mat := carrierLinkUnitary F U
  have hpara0 := (wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero hN2 U_mat T).2.1
  have hsand := posDef_trace_inv_sq_mul_symm_sandwich H₀ (wilsonHessMatPara U_mat T)
    hH₀_symm (wilsonHessMat_symm_and_threeTerm_split U_mat T).2.2.1 hc₀ hΛ₀_pos hco₀ hub₀
  exact ⟨hpara0, hsand.1, hsand.2⟩

end

end Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D
