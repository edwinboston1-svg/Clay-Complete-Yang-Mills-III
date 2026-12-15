/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.LatticeGaugeModel4D
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
import Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D

/-!
# The Hessian of a box near the flat field: the cubic term under control, and stability

Namespace `Aperanton.CurvedBlockHessianCubicControlAndLocalBoxStability4D`.

## What it proves
* `CBHC2` (`orthogonal_involution_trace_odd_eq_zero`,
  `posDef_perturbation_coercive_and_cubic_dom`,
  `posDef_logDet_cubicFree_envelope_and_involution`). For real matrices on a finite index
  set. If an orthogonal `Q` preserves `H₀` (`Qᵀ H₀ Q = H₀`, `det H₀` a unit) and flips `Δ_o`
  (`Qᵀ Δ_o Q = -Δ_o`), then `tr (H₀⁻¹ Δ_o) = 0`. For symmetric `H₀`, `Δ` with
  `c₀ ‖v‖² ≤ vᵀ H₀ v`, `c₀ > 0`, and `|vᵀ Δ v| ≤ η c₀ ‖v‖²`, `0 ≤ η < 1`:
  `(1 - η) c₀ ‖v‖² ≤ vᵀ (H₀ + Δ) v`, `0 ≤ tr ((H₀⁻¹ Δ)²)` and
  `|tr ((H₀⁻¹ Δ)³)| ≤ η tr ((H₀⁻¹ Δ)²)`. With also `vᵀ H₀ v ≤ Λ₀ ‖v‖²` and
  `Δ = Δ_e + Δ_o`, `Q` preserving `H₀` and `Δ_e` and flipping `Δ_o`: `det H₀ > 0`,
  `det (H₀ + Δ) > 0`,
  `(1/2) (log det (H₀ + Δ) - log det H₀) ≤ (1/2) tr (H₀⁻¹ Δ) - (1/4 - η/6) tr ((H₀⁻¹ Δ)²)`,
  and the same difference is at most
  `(1/2) tr (H₀⁻¹ Δ_e) - (1/4 - η/6) tr ((H₀⁻¹ Δ_e)²) - (1/4 - η/6) Λ₀⁻² ∑ (Δ_o i j)²`.
* `CBHC3` (`wilsonBoxHessMatDiff`, `wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge`,
  `wilsonBoxHessMat_axialGauge_autoSPD_cubicFree_logDet`). `wilsonBoxHessMatDiff U T S`: the
  matrix, in a family `T` of link fields, of the sum over a finite set `S` of plaquettes of
  the three channels of the Wilson Hessian at `U`, less the curl channel at the flat field.
  For a box of side `R ≥ 1` inside the torus, a field `U` whose plaquettes in the box have
  `‖U_p - 1‖ ≤ F_bg`, an orthonormal `T` and a set `S` of plaquettes of the box, after the
  axial gauge of the box (`U' = gaugeTransform4D (axialGaugeSite4D U) U`): the matrix is
  symmetric and `|vᵀ ΔH_S(U') v| ≤ 6 (48 M_R + 144 M_R² + 2 F_bg² + 3 F_bg) ‖v‖²` with
  `M_R = 3 (R - 1) F_bg`; the bound does not depend on the size of the torus. If that bound is
  at most `η c₀` with `0 ≤ η < 1` and `c₀ ‖v‖² ≤ vᵀ H₀ v` for a symmetric `H₀`, then
  `H₁ = H₀ + ΔH_S(U')` has `det H₀ > 0`, `det H₁ > 0`, `(1 - η) c₀ ‖v‖² ≤ vᵀ H₁ v` and
  `(1/2) (log det H₁ - log det H₀) ≤ (1/2) tr (H₀⁻¹ Δ) - (1/4 - η/6) tr ((H₀⁻¹ Δ)²)`.
* `CBHC4` (`involution_strict_negative_logDet_of_even_ratio`). In the setting of `CBHC2`, if
  `(1/2) tr (H₀⁻¹ Δ_e) ≤ κ Λ₀⁻² ∑ (Δ_o i j)²` with `κ < 1/4 - η/6`, then
  `(1/2) (log det (H₀ + Δ) - log det H₀) ≤ -((1/4 - η/6) - κ) Λ₀⁻² ∑ (Δ_o i j)²`, and the
  difference is negative when `Δ_o ≠ 0`.

## What it stands on
Root 1337 (the cubic bound on the logarithm of a determinant, the count of six plaquettes at a
link), root 1336 (the axial gauge of a box and the perturbation of the Hessian), root 1332 (the
exact curved Wilson Hessian and its three channels).
-/

set_option autoImplicit false

namespace Aperanton.CurvedBlockHessianCubicControlAndLocalBoxStability4D

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Frobenius
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D
open MeasureTheory

noncomputable section

/-! ### Section 2 (`CBHC2`): Involution Odd-Trace Vanishing & Operator-Norm Cubic Elimination -/

/-- **`CBHC2a` (`orthogonal_involution_trace_odd_eq_zero`):**
    Under any orthogonal involution `Q` (`Qᵀ Q = 1`, `Q Qᵀ = 1`) preserving `H₀` (`IsUnit H₀.det`,
    `Qᵀ H₀ Q = H₀`) and flipping `Δ_o` (`Qᵀ Δ_o Q = -Δ_o`), the first-order odd trace vanishes
    identically: `Matrix.trace (H₀⁻¹ * Δ_o) = 0`. -/
theorem orthogonal_involution_trace_odd_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (Q H₀ Δ_o : Matrix I I ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hH₀_unit : IsUnit H₀.det)
    (hQH₀ : Qᵀ * H₀ * Q = H₀)
    (hQDo : Qᵀ * Δ_o * Q = -Δ_o) :
    Matrix.trace (H₀⁻¹ * Δ_o) = 0 := by
  have hQH₀_inv : Qᵀ * H₀⁻¹ * Q = H₀⁻¹ := by
    have hmul : H₀ * (Qᵀ * H₀⁻¹ * Q) = 1 := by
      calc H₀ * (Qᵀ * H₀⁻¹ * Q)
          = (Qᵀ * H₀ * Q) * (Qᵀ * H₀⁻¹ * Q) := by rw [hQH₀]
        _ = Qᵀ * (H₀ * (Q * Qᵀ) * H₀⁻¹) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (H₀ * H₀⁻¹) * Q := by rw [hQQt, Matrix.mul_one]
        _ = Qᵀ * 1 * Q := by rw [Matrix.mul_nonsing_inv H₀ hH₀_unit]
        _ = 1 := by rw [Matrix.mul_one, hQtQ]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hneg : Matrix.trace (H₀⁻¹ * Δ_o) = -Matrix.trace (H₀⁻¹ * Δ_o) := by
    calc Matrix.trace (H₀⁻¹ * Δ_o)
        = Matrix.trace ((Qᵀ * H₀⁻¹ * Q) * (Qᵀ * (-Δ_o) * Q)) := by
            rw [hQH₀_inv, Matrix.mul_neg, Matrix.neg_mul, hQDo, neg_neg]
      _ = Matrix.trace (Qᵀ * (H₀⁻¹ * (Q * Qᵀ) * (-Δ_o)) * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (Qᵀ * (H₀⁻¹ * (-Δ_o)))) := by
            rw [hQQt, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = Matrix.trace (H₀⁻¹ * (-Δ_o)) := by
            rw [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
      _ = -Matrix.trace (H₀⁻¹ * Δ_o) := by rw [Matrix.mul_neg, Matrix.trace_neg]
  linarith

private lemma quadForm_orth_mulVec_cbhc {I : Type*} [Fintype I] [DecidableEq I]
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

set_option linter.unusedDecidableInType false in
private lemma real_symm_upper_bound_cbhc {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsSymm) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ Λ * ∑ i : I, (v i) ^ 2 := by
  have hH_herm : H.IsHermitian := hH
  obtain ⟨U, hUhU, _, hspec⟩ := Aperanton.ClusterTrace.spectral_data H hH_herm
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  set lam : I → ℝ := hH_herm.eigenvalues
  have hH_diag : H = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  let Λ : ℝ := 1 + ∑ i : I, |lam i|
  have hΛ_pos : 0 < Λ := by
    have : 0 ≤ ∑ i : I, |lam i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨Λ, hΛ_pos, fun v ↦ ?_⟩
  let u : I → ℝ := Uᵀ.mulVec v
  have hv_eq : v = U.mulVec u := by
    dsimp [u]
    have hUUt : U * Uᵀ = 1 := by
      have hU_unit : IsUnit U.det := by
        have hd := congrArg Matrix.det hUtU
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
        exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hd; exact zero_ne_one hd
      have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hUtU
      rw [← hinv, Matrix.mul_nonsing_inv U hU_unit]
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hnorm : ∑ i : I, (v i) ^ 2 = ∑ i : I, (u i) ^ 2 := by
    have h1 : ∑ i : I, (v i) ^ 2 = dotProduct v v := Finset.sum_congr rfl fun _ _ ↦ sq _
    have h2 : ∑ i : I, (u i) ^ 2 = dotProduct u u := Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [h1, h2, hv_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]
  rw [hnorm]
  conv_lhs => rw [hv_eq, hH_diag]
  rw [quadForm_orth_mulVec_cbhc hUtU lam u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : lam i ≤ Λ := by
    have h1 : lam i ≤ |lam i| := le_abs_self _
    have h2 : |lam i| ≤ ∑ j : I, |lam j| :=
      Finset.single_le_sum (f := fun j : I ↦ |lam j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The quadratic form of `S H S` at `w`, `S` symmetric, is the quadratic form of `H` at
    `S w`. -/
private lemma quadForm_conj_cbhc {I : Type*} [Fintype I] (S H : Matrix I I ℝ)
    (hS : Sᵀ = S) (w : I → ℝ) :
    dotProduct w ((S * H * S).mulVec w) = dotProduct (S.mulVec w) (H.mulVec (S.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS]

/-- **`CBHC2b` (`posDef_perturbation_coercive_and_cubic_dom`):**
    For EVERY finite index type `I`, every real symmetric coercive `H₀` (`c₀ • 1 ≤ H₀`, `0 < c₀`),
    and every real symmetric `Δ` with `|vᵀ Δ v| ≤ η * c₀ * ‖v‖²` (`0 ≤ η`, `η < 1`):
    1. `H₀ + Δ` is automatically SPD with coercivity `(1 - η) * c₀ > 0`;
    2. `|Tr((H₀⁻¹ * Δ) ^ 3)| ≤ η * Tr((H₀⁻¹ * Δ) ^ 2)` (exact spectral-radius cubic domination). -/
theorem posDef_perturbation_coercive_and_cubic_dom {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ Δ : Matrix I I ℝ) (hH₀ : H₀.IsSymm) (hΔ : Δ.IsSymm)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hΔ_op : ∀ v : I → ℝ, |dotProduct v (Δ.mulVec v)| ≤ η * c₀ * ∑ i : I, (v i) ^ 2) :
    (∀ v : I → ℝ, (1 - η) * c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v ((H₀ + Δ).mulVec v)) ∧
    0 ≤ Matrix.trace ((H₀⁻¹ * Δ) ^ 2) ∧
    |Matrix.trace ((H₀⁻¹ * Δ) ^ 3)| ≤ η * Matrix.trace ((H₀⁻¹ * Δ) ^ 2) := by
  have hco₁ : ∀ v : I → ℝ,
      (1 - η) * c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v ((H₀ + Δ).mulVec v) := fun v ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    have h1 := hco₀ v
    have h2 := (abs_le.mp (hΔ_op v)).1
    linarith
  have hH₀_herm : H₀.IsHermitian := hH₀
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data H₀ hH₀_herm
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hH₀_herm.eigenvalues
  have hH₀_diag : H₀ = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hlam_pos : ∀ i : I, 0 < lam i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hnorm : ∑ j : I, (U.mulVec ei j) ^ 2 = 1 := by
      have hdp : ∑ j : I, (U.mulVec ei j) ^ 2 = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq : dotProduct (U.mulVec ei) (H₀.mulVec (U.mulVec ei)) = lam i := by
      rw [hH₀_diag, quadForm_orth_mulVec_cbhc hUtU lam ei, Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hco₀ (U.mulVec ei)
    rw [hnorm, mul_one, hq] at h1
    linarith
  have hH₀_inv : H₀⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hH₀_diag]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun i : I ↦ lam i * (lam i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i; exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
            rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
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
  set K : Matrix I I ℝ := S * Δ * S with hK_def
  have hK_symm : K.IsSymm := by
    change (S * Δ * S)ᵀ = S * Δ * S
    rw [Matrix.transpose_mul, hS_symm, Matrix.transpose_mul, hS_symm, hΔ.eq]
    exact (Matrix.mul_assoc S Δ S).symm
  have hK_herm : K.IsHermitian := hK_symm
  obtain ⟨V, hVhV, _, hK_spec⟩ := Aperanton.ClusterTrace.spectral_data K hK_herm
  have hVt_eq : Vᴴ = Vᵀ := Matrix.conjTranspose_eq_transpose_of_trivial V
  have hVtV : Vᵀ * V = 1 := hVt_eq ▸ hVhV
  set ν : I → ℝ := hK_herm.eigenvalues
  have hK_diag : K = V * Matrix.diagonal ν * Vᵀ := hVt_eq ▸ hK_spec
  have hν_le : ∀ i : I, |ν i| ≤ η := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    let w : I → ℝ := V.mulVec ei
    let z : I → ℝ := S.mulVec w
    have hν_eq : ν i = dotProduct z (Δ.mulVec z) := by
      have h1 : dotProduct w (K.mulVec w) = ν i := by
        rw [hK_diag, quadForm_orth_mulVec_cbhc hVtV ν ei, Finset.sum_eq_single i]
        · simp [ei]
        · intro j _ hji; simp [ei, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← h1, hK_def]
      exact quadForm_conj_cbhc S Δ hS_symm w
    have hzH₀ : dotProduct z (H₀.mulVec z) = 1 := by
      have h1 : dotProduct z (H₀.mulVec z) = dotProduct w ((S * H₀ * S).mulVec w) :=
        (quadForm_conj_cbhc S H₀ hS_symm w).symm
      rw [h1, hSH₀S, Matrix.one_mulVec]
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV,
        Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hz_norm : c₀ * ∑ j : I, (z j) ^ 2 ≤ 1 := by
      have h1 := hco₀ z
      rwa [hzH₀] at h1
    rw [hν_eq]
    have h2 := hΔ_op z
    calc |dotProduct z (Δ.mulVec z)|
        ≤ η * (c₀ * ∑ j : I, (z j) ^ 2) := by linarith
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hz_norm hη0
      _ = η := mul_one η
  have htr2 : Matrix.trace ((H₀⁻¹ * Δ) ^ 2) = ∑ i : I, (ν i) ^ 2 := by
    have hcyc : Matrix.trace ((H₀⁻¹ * Δ) ^ 2) = Matrix.trace (K * K) := by
      rw [sq, hK_def]
      calc Matrix.trace (H₀⁻¹ * Δ * (H₀⁻¹ * Δ))
          = Matrix.trace (S * (S * Δ * S * S * Δ)) := by rw [← hSS]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((S * Δ * S * S * Δ) * S) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (S * Δ * S * (S * Δ * S)) := by simp only [Matrix.mul_assoc]
    rw [hcyc, hK_diag]
    calc Matrix.trace (V * Matrix.diagonal ν * Vᵀ * (V * Matrix.diagonal ν * Vᵀ))
        = Matrix.trace (V * (Matrix.diagonal ν * (Vᵀ * V) * Matrix.diagonal ν) * Vᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * (V * Matrix.diagonal (fun i ↦ (ν i) ^ 2))) := by
            rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_mul_comm]
            refine congrArg (fun D : I → ℝ ↦ Matrix.trace (Vᵀ * (V * Matrix.diagonal D)))
              (funext fun i ↦ ?_)
            ring
      _ = ∑ i : I, (ν i) ^ 2 := by
            rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul, Matrix.trace_diagonal]
  have htr3 : Matrix.trace ((H₀⁻¹ * Δ) ^ 3) = ∑ i : I, (ν i) ^ 3 := by
    have hcyc : Matrix.trace ((H₀⁻¹ * Δ) ^ 3) = Matrix.trace (K * K * K) := by
      rw [pow_succ, sq, hK_def]
      calc Matrix.trace (H₀⁻¹ * Δ * (H₀⁻¹ * Δ) * (H₀⁻¹ * Δ))
          = Matrix.trace (S * (S * Δ * S * S * Δ * S * S * Δ)) := by
              rw [← hSS]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((S * Δ * S * S * Δ * S * S * Δ) * S) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (S * Δ * S * (S * Δ * S) * (S * Δ * S)) := by simp only [Matrix.mul_assoc]
    rw [hcyc, hK_diag]
    calc Matrix.trace (V * Matrix.diagonal ν * Vᵀ * (V * Matrix.diagonal ν * Vᵀ) *
          (V * Matrix.diagonal ν * Vᵀ))
        = Matrix.trace (V * (Matrix.diagonal ν * (Vᵀ * V) * Matrix.diagonal ν * (Vᵀ * V) *
            Matrix.diagonal ν) * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * (V * Matrix.diagonal (fun i ↦ (ν i) ^ 3))) := by
            rw [hVtV, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal, Matrix.trace_mul_comm]
            refine congrArg (fun D : I → ℝ ↦ Matrix.trace (Vᵀ * (V * Matrix.diagonal D)))
              (funext fun i ↦ ?_)
            ring
      _ = ∑ i : I, (ν i) ^ 3 := by
            rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul, Matrix.trace_diagonal]
  have _ : η < 1 := hη1
  refine ⟨hco₁, by rw [htr2]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  rw [htr2, htr3]
  calc |∑ i : I, (ν i) ^ 3|
      ≤ ∑ i : I, |(ν i) ^ 3| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : I, |ν i| * (ν i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ', abs_mul, abs_pow, sq_abs]
    _ ≤ ∑ i : I, η * (ν i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hν_le i) (sq_nonneg _)
    _ = η * ∑ i : I, (ν i) ^ 2 := by rw [← Finset.mul_sum]

/-- **`CBHC2c` (`posDef_logDet_cubicFree_envelope_and_involution`):**
    Combines `PRFS1c` (`THEOREM ODD-TAYLOR-LOGDET`) + `CBHC2b` to eliminate the cubic remainder
    completely under `|vᵀ Δ v| ≤ η * c₀ * ‖v‖²` (`0 ≤ η < 1`):
    1. General cubic-free `log det` bound with strictly positive quadratic coefficient `1/4 - η/6`;
    2. Under orthogonal involution `Q` (`Δ = Δ_e + Δ_o`), drops BOTH `Tr(H₀⁻¹ Δ_o)` and the
       even–odd cross term identically, yielding the pure paramagnetic floor
       `-(1 / 4 - η / 6) * Λ₀⁻¹ ^ 2 * ∑_{i,j} (Δ_o i j) ^ 2`. -/
theorem posDef_logDet_cubicFree_envelope_and_involution {I : Type*} [Fintype I] [DecidableEq I]
    (Q H₀ Δ_e Δ_o : Matrix I I ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hH₀ : H₀.IsSymm) (hDe : Δ_e.IsSymm) (hDo : Δ_o.IsSymm)
    (hQH₀ : Qᵀ * H₀ * Q = H₀) (hQDe : Qᵀ * Δ_e * Q = Δ_e) (hQDo : Qᵀ * Δ_o * Q = -Δ_o)
    {c₀ Λ₀ η : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hub₀ : ∀ v : I → ℝ, dotProduct v (H₀.mulVec v) ≤ Λ₀ * (∑ i : I, (v i) ^ 2))
    (hΔ_op : ∀ v : I → ℝ,
      |dotProduct v ((Δ_e + Δ_o).mulVec v)| ≤ η * c₀ * ∑ i : I, (v i) ^ 2) :
    let H₁ := H₀ + (Δ_e + Δ_o)
    0 < H₀.det ∧ 0 < H₁.det ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (Δ_e + Δ_o)) -
      (1 / 4 - η / 6) * Matrix.trace ((H₀⁻¹ * (Δ_e + Δ_o)) ^ 2) ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * Δ_e) -
      (1 / 4 - η / 6) * Matrix.trace ((H₀⁻¹ * Δ_e) ^ 2) -
      (1 / 4 - η / 6) * Λ₀⁻¹ ^ 2 * (∑ i : I, ∑ j : I, (Δ_o i j) ^ 2) := by
  dsimp only
  set Δ := Δ_e + Δ_o with hΔ_def
  set H₁ := H₀ + Δ with hH₁_def
  have hΔ_symm : Δ.IsSymm := hDe.add hDo
  have hH₁_symm : H₁.IsSymm := hH₀.add hΔ_symm
  have hdom := posDef_perturbation_coercive_and_cubic_dom H₀ Δ hH₀ hΔ_symm hc₀ hη0 hη1 hco₀ hΔ_op
  obtain ⟨Λ₁, _, hub₁⟩ := real_symm_upper_bound_cbhc H₁ hH₁_symm
  have hc₁ : 0 < (1 - η) * c₀ := mul_pos (by linarith) hc₀
  have hcubic := posDef_logDet_cubic_oddTaylor_prfs H₀ H₁ hH₀ hH₁_symm hc₀ hc₁ hco₀ hub₀ hdom.1 hub₁
  have hsub : H₁ - H₀ = Δ := by rw [hH₁_def]; abel
  rw [hsub] at hcubic
  have htr3_le : Matrix.trace ((H₀⁻¹ * Δ) ^ 3) ≤ η * Matrix.trace ((H₀⁻¹ * Δ) ^ 2) :=
    (le_abs_self _).trans hdom.2.2
  have hgen : (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * Δ) -
      (1 / 4 - η / 6) * Matrix.trace ((H₀⁻¹ * Δ) ^ 2) := by
    linarith [hcubic.2.2, htr3_le]
  have hH₀_unit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr (ne_of_gt hcubic.1)
  have hodd0 := orthogonal_involution_trace_odd_eq_zero Q H₀ Δ_o hQtQ hQQt hH₀_unit hQH₀ hQDo
  have htr1 : Matrix.trace (H₀⁻¹ * Δ) = Matrix.trace (H₀⁻¹ * Δ_e) := by
    rw [hΔ_def, Matrix.mul_add, Matrix.trace_add, hodd0, add_zero]
  have hsplit := orthogonal_involution_trace_sq_split Q H₀ Δ_e Δ_o hQtQ hQQt hH₀_unit hQH₀ hQDe hQDo
  have hsand := posDef_trace_inv_sq_mul_symm_sandwich H₀ Δ_o hH₀ hDo hc₀ hΛ₀ hco₀ hub₀
  have hcoeff_pos : 0 < (1 / 4 : ℝ) - η / 6 := by linarith
  have hmul_sand := mul_le_mul_of_nonneg_left hsand.1 hcoeff_pos.le
  refine ⟨hcubic.1, hcubic.2.1, hgen, ?_⟩
  rw [htr1, hΔ_def, hsplit] at hgen
  linarith

/-! ### Section 3 (`CBHC3`): Local-Box Restricted Wilson Perturbation & Automatic SPD Stability -/

/-- Exact local-box restricted Wilson Hessian perturbation matrix `ΔH_S(U)` supported on any
    finite subset `S : Finset (Plaquette4D N)` of plaquettes. -/
def wilsonBoxHessMatDiff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Plaquette4D N)) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ p ∈ S,
      ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
        wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
        wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
       wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j))

private lemma wilsonBoxHessMatDiff_quad_cbhc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Plaquette4D N)) (v : Link4D N × Fin m → ℝ) :
    dotProduct v ((wilsonBoxHessMatDiff U T S).mulVec v) =
      ∑ p ∈ S,
        ((wilsonPlaqQuadCurl U (vecToSkewField T v) p +
          wilsonPlaqQuadCos U (vecToSkewField T v) p +
          wilsonPlaqQuadPara U (vecToSkewField T v) p) -
         wilsonPlaqQuadCurl (fun _ ↦ 1) (vecToSkewField T v) p) := by
  have hB_eq : ∀ (p : Plaquette4D N),
      (wilsonPlaqBilinCurl U p (vecToSkewField T v) (vecToSkewField T v) +
        wilsonPlaqBilinCos U p (vecToSkewField T v) (vecToSkewField T v) +
        wilsonPlaqBilinPara U p (vecToSkewField T v) (vecToSkewField T v)) -
       wilsonPlaqBilinCurl (fun _ ↦ 1) p (vecToSkewField T v) (vecToSkewField T v) =
      (wilsonPlaqQuadCurl U (vecToSkewField T v) p +
        wilsonPlaqQuadCos U (vecToSkewField T v) p +
        wilsonPlaqQuadPara U (vecToSkewField T v) p) -
       wilsonPlaqQuadCurl (fun _ ↦ 1) (vecToSkewField T v) p := fun p ↦ by
    unfold wilsonPlaqBilinCurl wilsonPlaqQuadCurl wilsonPlaqBilinCos wilsonPlaqQuadCos
      wilsonPlaqBilinPara wilsonPlaqQuadPara plaqCommutatorSumExact
    rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq]
    ring
  have hsingle : ∀ (p : Plaquette4D N),
      (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
        v i * v j * ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
         wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j))) =
      (wilsonPlaqQuadCurl U (vecToSkewField T v) p +
        wilsonPlaqQuadCos U (vecToSkewField T v) p +
        wilsonPlaqQuadPara U (vecToSkewField T v) p) -
       wilsonPlaqQuadCurl (fun _ ↦ 1) (vecToSkewField T v) p := by
    intro p
    rw [← hB_eq p]
    have hv_eq : vecToSkewField T v =
        fun e ↦ ∑ i : Link4D N × Fin m, (v i) • basisLinkSkewField T i e := by
      funext e; exact vecToSkewField_eq_sum_basis T v e
    have hcurl : ∀ (W : Link4D N → Matrix.unitaryGroup (Fin d) ℂ),
        wilsonPlaqBilinCurl W p (vecToSkewField T v) (vecToSkewField T v) =
          ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
            v i * v j * wilsonPlaqBilinCurl W p (basisLinkSkewField T i)
              (basisLinkSkewField T j) := fun W ↦ by
      rw [hv_eq]
      unfold wilsonPlaqBilinCurl
      rw [plaqCovCurlExact_sum_ecwh, frobInner_sum_left_ecwh]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [plaqCovCurlExact_smul, frobInner_smul_left, frobInner_sum_right_general,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [plaqCovCurlExact_smul, frobInner_smul_right]; ring
    have hcos : wilsonPlaqBilinCos U p (vecToSkewField T v) (vecToSkewField T v) =
        ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
          v i * v j * wilsonPlaqBilinCos U p (basisLinkSkewField T i)
            (basisLinkSkewField T j) := by
      rw [hv_eq]
      unfold wilsonPlaqBilinCos
      rw [plaqCovCurlExact_sum_ecwh, Finset.sum_mul, frobInner_sum_left_ecwh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [plaqCovCurlExact_smul, Algebra.smul_mul_assoc, frobInner_smul_left,
        frobInner_sum_right_general, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [plaqCovCurlExact_smul, Algebra.smul_mul_assoc, frobInner_smul_right]; ring
    have hpara : wilsonPlaqBilinPara U p (vecToSkewField T v) (vecToSkewField T v) =
        ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
          v i * v j * wilsonPlaqBilinPara U p (basisLinkSkewField T i)
            (basisLinkSkewField T j) := by
      have hcomm_sum : ∀ (X Z : Link4D N × Fin m → Link4D N → Matrix (Fin d) (Fin d) ℂ),
          plaqCommutatorBilin U (fun e ↦ ∑ i : Link4D N × Fin m, X i e)
              (fun e ↦ ∑ j : Link4D N × Fin m, Z j e) p =
            ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
              plaqCommutatorBilin U (X i) (Z j) p := fun X Z ↦ by
        have h1 : ∀ (k l : Fin 4),
            (plaqBaseTransportedLinks U (fun e ↦ ∑ i, X i e) p k *
                plaqBaseTransportedLinks U (fun e ↦ ∑ j, Z j e) p l -
              plaqBaseTransportedLinks U (fun e ↦ ∑ j, Z j e) p l *
                plaqBaseTransportedLinks U (fun e ↦ ∑ i, X i e) p k) =
            ∑ i, ∑ j, (plaqBaseTransportedLinks U (X i) p k * plaqBaseTransportedLinks U (Z j) p l -
              plaqBaseTransportedLinks U (Z j) p l * plaqBaseTransportedLinks U (X i) p k) := by
          intro k l
          rw [plaqBaseTransportedLinks_sum_ecwh, plaqBaseTransportedLinks_sum_ecwh]
          have hA : (∑ i : Link4D N × Fin m, plaqBaseTransportedLinks U (X i) p k) *
              (∑ j : Link4D N × Fin m, plaqBaseTransportedLinks U (Z j) p l) =
              ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
                plaqBaseTransportedLinks U (X i) p k * plaqBaseTransportedLinks U (Z j) p l :=
            Finset.sum_mul_sum _ _ _ _
          have hB : (∑ j : Link4D N × Fin m, plaqBaseTransportedLinks U (Z j) p l) *
              (∑ i : Link4D N × Fin m, plaqBaseTransportedLinks U (X i) p k) =
              ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
                plaqBaseTransportedLinks U (Z j) p l * plaqBaseTransportedLinks U (X i) p k := by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
          rw [hA, hB, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
        unfold plaqCommutatorBilin
        dsimp only
        simp only [h1, ← Finset.sum_add_distrib]
      have hs1 : ∀ i j : Link4D N × Fin m,
          plaqCommutatorBilin U (fun e ↦ v i • basisLinkSkewField T i e)
            (fun e ↦ v j • basisLinkSkewField T j e) p =
          (v i * v j) • plaqCommutatorBilin U (basisLinkSkewField T i)
            (basisLinkSkewField T j) p := by
        intro i j
        unfold plaqCommutatorBilin; dsimp only
        simp only [plaqBaseTransportedLinks_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_sub, smul_add, smul_smul, mul_comm (v j) (v i)]
      have hR : ∀ Sn : Matrix (Fin d) (Fin d) ℂ,
          frobInner (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
              plaqCommutatorBilin U (fun e ↦ v i • basisLinkSkewField T i e)
                (fun e ↦ v j • basisLinkSkewField T j e) p) Sn =
            ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
              frobInner (plaqCommutatorBilin U (basisLinkSkewField T i)
                (basisLinkSkewField T j) p) Sn := by
        intro Sn
        rw [frobInner_sum_left_ecwh]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [frobInner_sum_left_ecwh]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hs1 i j, frobInner_smul_left]
      have hswap : ∀ Sn : Matrix (Fin d) (Fin d) ℂ,
          (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
              frobInner (plaqCommutatorBilin U (basisLinkSkewField T j)
                (basisLinkSkewField T i) p) Sn) =
            ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
              frobInner (plaqCommutatorBilin U (basisLinkSkewField T i)
                (basisLinkSkewField T j) p) Sn := by
        intro Sn
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (v j) (v i)]
      have hsplit : ∀ Sn : Matrix (Fin d) (Fin d) ℂ,
          (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
              (1 / 2 * (frobInner (plaqCommutatorBilin U (basisLinkSkewField T i)
                  (basisLinkSkewField T j) p) Sn +
                frobInner (plaqCommutatorBilin U (basisLinkSkewField T j)
                  (basisLinkSkewField T i) p) Sn))) =
            1 / 2 * (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
                frobInner (plaqCommutatorBilin U (basisLinkSkewField T i)
                  (basisLinkSkewField T j) p) Sn) +
              1 / 2 * (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, v i * v j *
                frobInner (plaqCommutatorBilin U (basisLinkSkewField T j)
                  (basisLinkSkewField T i) p) Sn) := by
        intro Sn
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hv_eq]
      unfold wilsonPlaqBilinPara
      rw [hcomm_sum, hR, hsplit, hswap]
      ring
    rw [hcurl U, hcurl (fun _ ↦ 1), hcos, hpara]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hre : (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
      v i * ((∑ p ∈ S,
        ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
         wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j))) *
        v j)) =
      ∑ p ∈ S, ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
        v i * v j * ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
         wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j)) := by
    have hinner : ∀ i j : Link4D N × Fin m,
        v i * ((∑ p ∈ S,
          ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
           wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j))) *
          v j) =
        ∑ p ∈ S, v i * v j *
          ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
           wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i)
             (basisLinkSkewField T j)) := by
      intro i j
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hinner]
    have hswap : (∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m, ∑ p ∈ S,
        v i * v j * ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
          wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
         wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j))) =
        ∑ i : Link4D N × Fin m, ∑ p ∈ S, ∑ j : Link4D N × Fin m,
          v i * v j * ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
           wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i)
             (basisLinkSkewField T j)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, Finset.sum_comm]
  have hexp : dotProduct v ((wilsonBoxHessMatDiff U T S).mulVec v) =
      ∑ i : Link4D N × Fin m, ∑ j : Link4D N × Fin m,
        v i * ((∑ p ∈ S,
          ((wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
            wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)) -
           wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i)
             (basisLinkSkewField T j))) *
          v j) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    rfl
  exact hexp.trans (hre.trans (Finset.sum_congr rfl fun p _ ↦ hsingle p))

private lemma sum_plaqFluctEnergy_le_six_vec_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    (S : Finset (Plaquette4D N)) (v : Link4D N × Fin m → ℝ) :
    (∑ p ∈ S, plaqFluctEnergy4D (vecToSkewField T v) p) ≤
      6 * ∑ i : Link4D N × Fin m, (v i) ^ 2 := by
  let X := vecToSkewField T v
  have hsub : (∑ p ∈ S, plaqFluctEnergy4D X p) ≤ ∑ p : Plaquette4D N, plaqFluctEnergy4D X p :=
    Finset.sum_le_univ_sum_of_nonneg fun p ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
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
  rw [hsum_en, hsum_v] at hsub
  exact hsub

/-- **`CBHC3a` (`wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge`):**
    After local box axial gauge `U' = gaugeTransform4D (axialGaugeSite4D U) U`, the local-box
    Wilson Hessian perturbation matrix `ΔH_S(U')` over any finite set `S` of interior plaquettes
    of `B_R` is real symmetric and satisfies the volume-independent operator bound
    `|vᵀ ΔH_S(U') v| ≤ 6 * (48 M_R + 144 M_R² + 2 F_bg² + 3 F_bg) * ∑ (v i)²`. -/
theorem wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (R : ℕ) (hR1 : 1 ≤ R) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    {F_bg : ℝ} (hF_nn : 0 ≤ F_bg)
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg)
    (S : Finset (Plaquette4D N)) (hS : ∀ p ∈ S, plaqInBox4D R p) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    let M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
    (wilsonBoxHessMatDiff U' T S).IsSymm ∧
    ∀ v : Link4D N × Fin m → ℝ,
      |dotProduct v ((wilsonBoxHessMatDiff U' T S).mulVec v)| ≤
        6 * (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          ∑ i : Link4D N × Fin m, (v i) ^ 2 := by
  dsimp only
  set U' := gaugeTransform4D (axialGaugeSite4D U) U
  set M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
  have hsym : (wilsonBoxHessMatDiff U' T S).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, wilsonBoxHessMatDiff, Matrix.of_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc1 : wilsonPlaqBilinCurl U' p (basisLinkSkewField T j) (basisLinkSkewField T i) =
        wilsonPlaqBilinCurl U' p (basisLinkSkewField T i) (basisLinkSkewField T j) :=
      frobInner_symm _ _
    have hc2 : wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T j) (basisLinkSkewField T i) =
        wilsonPlaqBilinCurl (fun _ ↦ 1) p (basisLinkSkewField T i) (basisLinkSkewField T j) :=
      frobInner_symm _ _
    have hcos : wilsonPlaqBilinCos U' p (basisLinkSkewField T j) (basisLinkSkewField T i) =
        wilsonPlaqBilinCos U' p (basisLinkSkewField T i) (basisLinkSkewField T j) := by
      unfold wilsonPlaqBilinCos; rw [frobInner_symm]
    have hpara : wilsonPlaqBilinPara U' p (basisLinkSkewField T j) (basisLinkSkewField T i) =
        wilsonPlaqBilinPara U' p (basisLinkSkewField T i) (basisLinkSkewField T j) := by
      unfold wilsonPlaqBilinPara; ring
    rw [hc1, hc2, hcos, hpara]
  refine ⟨hsym, fun v ↦ ?_⟩
  rw [wilsonBoxHessMatDiff_quad_cbhc U' T S v]
  have hlagh := axialGauge_localBox_totalHessian_perturbation_le R hR1 hR_le U hF_nn hF_plaq S hS
    (vecToSkewField T v)
  have hfluct := sum_plaqFluctEnergy_le_six_vec_sq T hT_orth S v
  have hM_nn : 0 ≤ M_R := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hF_nn
  have hcoeff_nn : 0 ≤ 48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg := by nlinarith
  calc |∑ p ∈ S, ((wilsonPlaqQuadCurl U' (vecToSkewField T v) p +
          wilsonPlaqQuadCos U' (vecToSkewField T v) p +
          wilsonPlaqQuadPara U' (vecToSkewField T v) p) -
        wilsonPlaqQuadCurl (fun _ ↦ 1) (vecToSkewField T v) p)|
      ≤ (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          ∑ p ∈ S, plaqFluctEnergy4D (vecToSkewField T v) p := hlagh
    _ ≤ (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          (6 * ∑ i : Link4D N × Fin m, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_left hfluct hcoeff_nn
    _ = 6 * (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          ∑ i : Link4D N × Fin m, (v i) ^ 2 := by ring

/-- **`CBHC3b` (`wilsonBoxHessMat_axialGauge_autoSPD_cubicFree_logDet`):**
    Under the volume-independent local-box small-curvature threshold
    `6 * (48 M_R + 144 M_R² + 2 F_bg² + 3 F_bg) ≤ η * c₀` (`0 ≤ η < 1`), the curved local-box
    Hessian `H₁ = H₀ + ΔH_S(U')` is automatically SPD with coercivity `(1 - η) c₀` and satisfies
    the exact cubic-free `log det` upper bound with strictly positive quadratic coefficient
    `1 / 4 - η / 6`. -/
theorem wilsonBoxHessMat_axialGauge_autoSPD_cubicFree_logDet
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (R : ℕ) (hR1 : 1 ≤ R) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hT_orth : ∀ a b : Fin m, frobInner (T a) (T b) = if a = b then 1 else 0)
    (H₀ : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) (hH₀ : H₀.IsSymm)
    {c₀ F_bg η : ℝ} (hc₀ : 0 < c₀) (hF_nn : 0 ≤ F_bg) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hco₀ : ∀ v, c₀ * (∑ i, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg)
    (S : Finset (Plaquette4D N)) (hS : ∀ p ∈ S, plaqInBox4D R p)
    (hsmall : let M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
      6 * (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) ≤ η * c₀) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    let Δ := wilsonBoxHessMatDiff U' T S
    let H₁ := H₀ + Δ
    0 < H₀.det ∧ 0 < H₁.det ∧
    (∀ v, (1 - η) * c₀ * (∑ i, (v i) ^ 2) ≤ dotProduct v (H₁.mulVec v)) ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * Δ) -
      (1 / 4 - η / 6) * Matrix.trace ((H₀⁻¹ * Δ) ^ 2) := by
  dsimp only at hsmall ⊢
  set U' := gaugeTransform4D (axialGaugeSite4D U) U
  set Δ := wilsonBoxHessMatDiff U' T S
  set H₁ := H₀ + Δ with hH₁_def
  have hop := wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge R hR1 hR_le U T hT_orth
    hF_nn hF_plaq S hS
  have hΔ_op : ∀ v, |dotProduct v (Δ.mulVec v)| ≤ η * c₀ * ∑ i, (v i) ^ 2 := fun v ↦
    (hop.2 v).trans (mul_le_mul_of_nonneg_right hsmall
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdom := posDef_perturbation_coercive_and_cubic_dom H₀ Δ hH₀ hop.1 hc₀ hη0 hη1 hco₀ hΔ_op
  obtain ⟨Λ₀, _, hub₀⟩ := real_symm_upper_bound_cbhc H₀ hH₀
  obtain ⟨Λ₁, _, hub₁⟩ := real_symm_upper_bound_cbhc H₁ (hH₀.add hop.1)
  have hc₁ : 0 < (1 - η) * c₀ := mul_pos (by linarith) hc₀
  have hcubic := posDef_logDet_cubic_oddTaylor_prfs H₀ H₁ hH₀ (hH₀.add hop.1) hc₀ hc₁
    hco₀ hub₀ hdom.1 hub₁
  have hsub : H₁ - H₀ = Δ := by rw [hH₁_def]; abel
  rw [hsub] at hcubic
  have htr3_le : Matrix.trace ((H₀⁻¹ * Δ) ^ 3) ≤ η * Matrix.trace ((H₀⁻¹ * Δ) ^ 2) :=
    (le_abs_self _).trans hdom.2.2
  refine ⟨hcubic.1, hcubic.2.1, hdom.1, ?_⟩
  linarith [hcubic.2.2, htr3_le]

/-! ### Section 4 (`CBHC4`): Strict-Negative `log det` Criterion -/

/-- **`CBHC4a` (`involution_strict_negative_logDet_of_even_ratio`):**
    Exact algebraic criterion for strict negative 1-loop `log det` shift: under orthogonal
    involution `Q` and `|vᵀ (Δ_e + Δ_o) v| ≤ η c₀ ‖v‖²` (`0 ≤ η < 1`), whenever the even-channel
    trace satisfies `(1/2) Tr(H₀⁻¹ Δ_e) ≤ κ Λ₀⁻² ‖Δ_o‖_F²` with `κ < 1/4 - η/6`, the full
    non-perturbative `log det` shift is `≤ -((1/4 - η/6) - κ) Λ₀⁻² ‖Δ_o‖_F²` (strictly `< 0`
    whenever `Δ_o ≠ 0`). -/
theorem involution_strict_negative_logDet_of_even_ratio {I : Type*} [Fintype I] [DecidableEq I]
    (Q H₀ Δ_e Δ_o : Matrix I I ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hH₀ : H₀.IsSymm) (hDe : Δ_e.IsSymm) (hDo : Δ_o.IsSymm)
    (hQH₀ : Qᵀ * H₀ * Q = H₀) (hQDe : Qᵀ * Δ_e * Q = Δ_e) (hQDo : Qᵀ * Δ_o * Q = -Δ_o)
    {c₀ Λ₀ η κ : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hκ_lt : κ < 1 / 4 - η / 6)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hub₀ : ∀ v : I → ℝ, dotProduct v (H₀.mulVec v) ≤ Λ₀ * (∑ i : I, (v i) ^ 2))
    (hΔ_op : ∀ v : I → ℝ,
      |dotProduct v ((Δ_e + Δ_o).mulVec v)| ≤ η * c₀ * ∑ i : I, (v i) ^ 2)
    (heven_ratio : (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * Δ_e) ≤
      κ * Λ₀⁻¹ ^ 2 * ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2) :
    let H₁ := H₀ + (Δ_e + Δ_o)
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      -((1 / 4 - η / 6) - κ) * Λ₀⁻¹ ^ 2 * ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 ∧
    (Δ_o ≠ 0 → (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) < 0) := by
  dsimp only
  set H₁ := H₀ + (Δ_e + Δ_o)
  have hcf := posDef_logDet_cubicFree_envelope_and_involution Q H₀ Δ_e Δ_o hQtQ hQQt
    hH₀ hDe hDo hQH₀ hQDe hQDo hc₀ hΛ₀ hη0 hη1 hco₀ hub₀ hΔ_op
  have htr_e_nn : 0 ≤ Matrix.trace ((H₀⁻¹ * Δ_e) ^ 2) :=
    (mul_nonneg (sq_nonneg (Λ₀⁻¹ : ℝ))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (posDef_trace_inv_sq_mul_symm_sandwich H₀ Δ_e hH₀ hDe hc₀ hΛ₀ hco₀ hub₀).1
  have hcoeff_pos : 0 < (1 / 4 : ℝ) - η / 6 := by linarith
  have hdrop : 0 ≤ (1 / 4 - η / 6) * Matrix.trace ((H₀⁻¹ * Δ_e) ^ 2) :=
    mul_nonneg hcoeff_pos.le htr_e_nn
  have hub : (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      -((1 / 4 - η / 6) - κ) * Λ₀⁻¹ ^ 2 * ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 := by
    linarith [hcf.2.2.2, heven_ratio, hdrop]
  refine ⟨hub, fun hne ↦ ?_⟩
  have hex : ∃ i j : I, Δ_o i j ≠ 0 := by
    by_contra hall
    apply hne
    ext i j
    by_contra hij
    exact hall ⟨i, j, hij⟩
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hsum_pos : 0 < ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 := by
    have h1 : (Δ_o i₀ j₀) ^ 2 ≤ ∑ j : I, (Δ_o i₀ j) ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have h2 : (∑ j : I, (Δ_o i₀ j) ^ 2) ≤ ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hij₀) (h1.trans h2)
  have hgap_pos : 0 < (1 / 4 - η / 6) - κ := by linarith
  have hinv_pos : 0 < Λ₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hΛ₀)
  have hneg : -((1 / 4 - η / 6) - κ) * Λ₀⁻¹ ^ 2 * ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 < 0 := by
    have hprod : 0 < ((1 / 4 - η / 6) - κ) * Λ₀⁻¹ ^ 2 * ∑ i : I, ∑ j : I, (Δ_o i j) ^ 2 :=
      mul_pos (mul_pos hgap_pos hinv_pos) hsum_pos
    linarith
  exact lt_of_le_of_lt hub hneg

end

end Aperanton.CurvedBlockHessianCubicControlAndLocalBoxStability4D
