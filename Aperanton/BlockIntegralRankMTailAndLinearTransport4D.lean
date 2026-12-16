/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

/-!
# Rank-`m` Product-Ball Gaussian Tail, Small-Link Spectral Sandwich for `CGDE4a`,
# and Full-Integral Complement Control of the One-Step Block Integral
(`Aperanton.BlockIntegralRankMTailAndLinearTransport4D`)

Directly continues Root 1321 (`CurvedGaussianDetEvaluationAndOddTaylorFlow4D`), Root 1389
(`UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D`), and Root 1390
(`CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D`), resolving three concrete
bottlenecks of the normalized one-step block integral:

1. **`BIRT1` (`spd_gaussian_product_ball_tail_bound`):**
   Replaces the single-Euclidean-ball Gaussian tail `(1 - θ) ^ (-N_tot / 2) * exp (-(θ c / 2) r_f²)`
   of `CGDE1c`/`CGDE2c` (which fails whenever `N_tot ≥ c r_f²`, i.e. linear volume `|Nc| ~ β`)
   with the sharp **rank-`m` marginal product-ball tail bound** on
   `B_prod = { x | ∀ i : I, ∑ c : Fin m, x (coordIdx (i, c))² < r_f² }`:
   ```
   (1 - |I| * (1 - θ) ^ (-m / 2) * exp (-(θ * c / 2) * r_f²)) * I_full ≤ ∫_{B_prod} exp(-½ xᵀ H x) ≤ I_full.
   ```
   The exponent drops from `N_tot / 2 = |I| m / 2` to the constant Lie-algebra dimension `m / 2`,
   lifting the admissible torus volume from linear `|I| < c r_f²` to **exponential**
   `|I| < (1 - θ) ^ (m / 2) * exp ((θ c / 2) r_f²)`.

2. **`BIRT2` (`covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich`):**
   Upgrades Root 1390's `covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_smallDeficit`
   so that `hco_V` (Root 1390, no small-link assumption on inter-block links), `hco_1` (Root 1389),
   and `hlog_J` (`haarExpJacobian_log_bound_of_simple`) are **all discharged**, and the tail term
   `δ_tail` is upgraded from `(1 - θ) ^ (-N_tot / 2) * exp(...)` to the rank-`m` union bound
   `|I| * (1 - θ) ^ (-m / 2) * exp(...)`.

3. **`BIRT3` (`curvedQuadHessMat_smallLink_spectral_sandwich`,
   `curvedQuadHessMat_smallLink_linearTransport_detRatio`):**
   Proves the explicit `Nc`-independent quadratic-form perturbation bound
   `‖Δ_plaq‖² ≤ 384 ε² ∑ x²`, `‖Δ_stap‖² ≤ 320000 ε² ∑ x²` for backgrounds `U` with
   `∀ e, frobNorm (ρ (U e) - 1) ≤ ε`, yielding the two-sided spectral sandwich
   `(1 - η₀)² H_1 ≤ H_U ≤ (1 + η₀)² H_1`, and applies `CGDE4a`
   (`posDef_linearTransport_half_thirdOrder_bound`) directly to `curvedQuadHessMat` with explicit
   `O(Tr(Y⁴))` remainder.

4. **`BIRT4` (`fullBlockIntegral_log_ratio_of_smallChart_and_complement`,
   `fullBlockIntegral_complement_ratio_of_action_gap`):**
   Connects the chart-restricted block integral `I_block V = ∫_{S_cov_of V}` to the **full**
   non-tree Haar integral `I_full V = ∫_{all W}` on `NonTreeLink4D Nc Nf → G`, proving exact
   two-sided log-ratio control in terms of `I_comp / I_block` and turning any pointwise action gap
   on `S_cov_of Vᶜ` into an explicit upper bound on `I_comp / I_block`.
-/

namespace Aperanton.BlockIntegralRankMTailAndLinearTransport4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D

noncomputable section

/-! ## Section 1 (`BIRT1`): Rank-`m` Marginal Gaussian Tail on Product of `|I|` Balls -/

section BIRT1

/-- Concavity of `log` on `(0, ∞)` gives `(t / θ) * log (1 - θ) ≤ log (1 - t)` for `0 ≤ t ≤ θ < 1`. -/
private lemma mul_log_one_sub_le_log_one_sub_birt {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ht0 : 0 ≤ t) (htθ : t ≤ θ) :
    (t / θ) * Real.log (1 - θ) ≤ Real.log (1 - t) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hα0 : 0 ≤ t / θ := div_nonneg ht0 hθ0.le
  have hα1 : 0 ≤ 1 - t / θ := by
    have : t / θ ≤ 1 := (div_le_one hθ0).mpr htθ
    linarith
  have hsum : (1 - t / θ) + (t / θ) = 1 := by ring
  have hcomb : (1 - t / θ) * 1 + (t / θ) * (1 - θ) = 1 - t := by
    field_simp [hθ0.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα1 hα0 zero_le_one h1θ.le hsum
  rw [Real.one_rpow, one_mul, hcomb] at hgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1θ _) hgm
  rwa [Real.log_rpow h1θ] at hlog

private lemma quadFormMat_eq_dotProduct_birt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    quadFormMat H x = dotProduct x (H.mulVec x) := by
  simp only [quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rpow_half_pi_eq_sqrt_pow_birt (n : ℕ) :
    (Real.sqrt (2 * Real.pi)) ^ n = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi]
  congr 1; ring

/-- Symmetric inverse square root of a symmetric coercive matrix `H`. -/
private lemma spd_inv_sqrt_birt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH_symm : H.IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hH_co : ∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x)) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      0 < H.det ∧ S.IsSymm ∧ S * S = H⁻¹ ∧ S * H * S = 1 ∧ S.det ^ 2 = H.det⁻¹ := by
  have hHh : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH_symm
  obtain ⟨U, hUtU, hUUt, hspec⟩ := Aperanton.ClusterTrace.spectral_data H hHh
  have hUtU' : Uᵀ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU
  have hUUt' : U * Uᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUUt
  have hspec' : H = U * Matrix.diagonal hHh.eigenvalues * Uᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have hev_pos : ∀ k : Fin n, c ≤ hHh.eigenvalues k := fun k ↦ by
    let ek : Fin n → ℝ := Pi.single k 1
    have hnorm : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = 1 := by
      have hdp : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = dotProduct (U.mulVec ek) (U.mulVec ek) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hq : dotProduct (U.mulVec ek) (H.mulVec (U.mulVec ek)) = hHh.eigenvalues k := by
      have hHU : H * U = U * Matrix.diagonal hHh.eigenvalues := by
        calc H * U = U * Matrix.diagonal hHh.eigenvalues * Uᵀ * U := congrArg (· * U) hspec'
          _ = U * Matrix.diagonal hHh.eigenvalues * (Uᵀ * U) := by rw [Matrix.mul_assoc]
          _ = U * Matrix.diagonal hHh.eigenvalues := by rw [hUtU', Matrix.mul_one]
      have hHv : H.mulVec (U.mulVec ek) =
          U.mulVec ((Matrix.diagonal hHh.eigenvalues).mulVec ek) := by
        calc H.mulVec (U.mulVec ek) = (H * U).mulVec ek := Matrix.mulVec_mulVec _ _ _
          _ = (U * Matrix.diagonal hHh.eigenvalues).mulVec ek := by rw [hHU]
          _ = U.mulVec ((Matrix.diagonal hHh.eigenvalues).mulVec ek) :=
              (Matrix.mulVec_mulVec _ _ _).symm
      rw [hHv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have h1 := hH_co (U.mulVec ek)
    rw [hnorm, mul_one, hq] at h1; exact h1
  have hdet_pos : 0 < H.det := by
    rw [hHh.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.prod_pos fun k _ ↦ lt_of_lt_of_le hc (hev_pos k)
  let S : Matrix (Fin n) (Fin n) ℝ :=
    U * Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) * Uᵀ
  have hS_symm : S.IsSymm := by
    dsimp only [S]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = U * Matrix.diagonal (fun k ↦ (hHh.eigenvalues k)⁻¹) * Uᵀ := by
    dsimp only [S]
    calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) *
            Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹)) * Uᵀ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
      _ = U * Matrix.diagonal (fun k ↦ (hHh.eigenvalues k)⁻¹) * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext k
            rw [← mul_inv, Real.mul_self_sqrt (lt_of_lt_of_le hc (hev_pos k)).le]
  have hHSS : H * (S * S) = 1 := by
    rw [hspec', hSS]
    calc (U * Matrix.diagonal hHh.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal (fun k ↦ (hHh.eigenvalues k)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal hHh.eigenvalues *
            Matrix.diagonal (fun k ↦ (hHh.eigenvalues k)⁻¹)) * Uᵀ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd : Matrix.diagonal (fun k ↦ hHh.eigenvalues k * (hHh.eigenvalues k)⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]; congr 1; ext k
              exact mul_inv_cancel₀ (lt_of_lt_of_le hc (hev_pos k)).ne'
            rw [hd]
      _ = 1 := by rw [Matrix.mul_one, hUUt']
  have hSS_inv : S * S = H⁻¹ := (Matrix.inv_eq_right_inv hHSS).symm
  have hSHS : S * H * S = 1 := by
    have hH' : S * H * S = S * (U * Matrix.diagonal hHh.eigenvalues * Uᵀ) * S :=
      congrArg (fun B ↦ S * B * S) hspec'
    rw [hH']; dsimp only [S]
    calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) * Uᵀ) *
          (U * Matrix.diagonal hHh.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹) *
            Matrix.diagonal hHh.eigenvalues *
            Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹)) * Uᵀ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have hd : Matrix.diagonal (fun k ↦ (Real.sqrt (hHh.eigenvalues k))⁻¹ *
                hHh.eigenvalues k * (Real.sqrt (hHh.eigenvalues k))⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]; congr 1; ext k
              have hk : 0 < hHh.eigenvalues k := lt_of_lt_of_le hc (hev_pos k)
              have hrt : Real.sqrt (hHh.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
              have hss : Real.sqrt (hHh.eigenvalues k) * Real.sqrt (hHh.eigenvalues k) =
                  hHh.eigenvalues k := Real.mul_self_sqrt hk.le
              calc (Real.sqrt (hHh.eigenvalues k))⁻¹ * hHh.eigenvalues k *
                    (Real.sqrt (hHh.eigenvalues k))⁻¹
                  = (Real.sqrt (hHh.eigenvalues k))⁻¹ *
                      (Real.sqrt (hHh.eigenvalues k) * Real.sqrt (hHh.eigenvalues k)) *
                      (Real.sqrt (hHh.eigenvalues k))⁻¹ := by rw [hss]
                _ = 1 := by
                    rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul, mul_inv_cancel₀ hrt]
            rw [hd]
      _ = 1 := by rw [Matrix.mul_one, hUUt']
  have hSdet : S.det ^ 2 = H.det⁻¹ := by
    have h1 : S.det ^ 2 * H.det = 1 := by
      calc S.det ^ 2 * H.det = (S.det * H.det) * S.det := by ring
        _ = (S * H * S).det := by rw [Matrix.det_mul (S * H) S, Matrix.det_mul S H]
        _ = 1 := by rw [hSHS, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_left h1
  exact ⟨S, hdet_pos, hS_symm, hSS_inv, hSHS, hSdet⟩

/-- **Rank-`m` determinant ratio bound (`det_sub_rankM_proj_ge`):**
    If `H` is symmetric coercive (`c * ∑ x² ≤ xᵀ H x`), `P` is a diagonal `{0, 1}` projection with
    `P.trace ≤ m`, and `0 < θ < 1`, then `(1 - θ) ^ m * H.det ≤ (H - (θ * c) • P).det`. -/
theorem det_sub_rankM_proj_ge {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH_symm : H.IsSymm)
    {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hH_co : ∀ x : Fin n → ℝ, c * (∑ k : Fin n, x k ^ 2) ≤ dotProduct x (H.mulVec x))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP_symm : P.IsSymm)
    (hP_nn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (P.mulVec x))
    (hP_le : ∀ x : Fin n → ℝ, dotProduct x (P.mulVec x) ≤ ∑ k : Fin n, x k ^ 2)
    (hP_diag_le : ∀ k : Fin n, 0 ≤ P k k)
    (hP_off : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → P k₁ k₂ = 0)
    (hP_tr : P.trace ≤ (m : ℝ)) :
    (1 - θ) ^ m * H.det ≤ (H - (θ * c) • P).det := by
  obtain ⟨S, hH_det, hS_symm, hSS, hSHS, hSdet⟩ := spd_inv_sqrt_birt H hH_symm hc hH_co
  let A : Matrix (Fin n) (Fin n) ℝ := (θ * c) • (S * P * S)
  have hA_symm : A.IsSymm := by
    dsimp only [A]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      hS_symm, hP_symm, Matrix.mul_assoc]
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA_symm
  obtain ⟨Q, hQtQ, hQQt, hAspec⟩ := Aperanton.ClusterTrace.spectral_data A hA_herm
  have hQtQ' : Qᵀ * Q = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQtQ
  have hQQt' : Q * Qᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQt
  have hAspec' : A = Q * Matrix.diagonal hA_herm.eigenvalues * Qᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAspec
  let μ : Fin n → ℝ := hA_herm.eigenvalues
  have hQ_quad : ∀ k : Fin n,
      dotProduct (Q.mulVec (Pi.single k 1)) (A.mulVec (Q.mulVec (Pi.single k 1))) = μ k ∧
      (∑ r : Fin n, (Q.mulVec (Pi.single k 1) r) ^ 2) = 1 := fun k ↦ by
    let ek : Fin n → ℝ := Pi.single k 1
    have hnorm : (∑ r : Fin n, (Q.mulVec ek r) ^ 2) = 1 := by
      have hdp : (∑ r : Fin n, (Q.mulVec ek r) ^ 2) = dotProduct (Q.mulVec ek) (Q.mulVec ek) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hAQ : A * Q = Q * Matrix.diagonal μ := by
      calc A * Q = Q * Matrix.diagonal μ * Qᵀ * Q := congrArg (· * Q) hAspec'
        _ = Q * Matrix.diagonal μ * (Qᵀ * Q) := by rw [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal μ := by rw [hQtQ', Matrix.mul_one]
    have hq : dotProduct (Q.mulVec ek) (A.mulVec (Q.mulVec ek)) = μ k := by
      have hAv : A.mulVec (Q.mulVec ek) = Q.mulVec ((Matrix.diagonal μ).mulVec ek) := by
        calc A.mulVec (Q.mulVec ek) = (A * Q).mulVec ek := Matrix.mulVec_mulVec _ _ _
          _ = (Q * Matrix.diagonal μ).mulVec ek := by rw [hAQ]
          _ = Q.mulVec ((Matrix.diagonal μ).mulVec ek) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [hAv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    exact ⟨hq, hnorm⟩
  have hdot_symm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
      dotProduct (M.mulVec a) b = dotProduct a (Mᵀ.mulVec b) := fun M a b ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Every eigenvalue of `A = (θ c) S P S` lies in `[0, θ]`.
  have hμ_bounds : ∀ k : Fin n, 0 ≤ μ k ∧ μ k ≤ θ := fun k ↦ by
    let v : Fin n → ℝ := Q.mulVec (Pi.single k 1)
    let w : Fin n → ℝ := S.mulVec v
    have hAv : dotProduct v (A.mulVec v) = (θ * c) * dotProduct w (P.mulVec w) := by
      change dotProduct v (((θ * c) • (S * P * S)).mulVec v) = _
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      calc dotProduct v ((S * P * S).mulVec v)
          = dotProduct v (S.mulVec (P.mulVec w)) := by
              dsimp only [w]
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = dotProduct (Sᵀ.mulVec v) (P.mulVec w) := by
              have h := hdot_symm Sᵀ v (P.mulVec w)
              rw [Matrix.transpose_transpose] at h
              exact h.symm
        _ = dotProduct w (P.mulVec w) := by rw [hS_symm]
    have hSHS_v : dotProduct w (H.mulVec w) = 1 := by
      calc dotProduct (S.mulVec v) (H.mulVec (S.mulVec v))
          = dotProduct v (Sᵀ.mulVec (H.mulVec (S.mulVec v))) := hdot_symm S v _
        _ = dotProduct v ((S * H * S).mulVec v) := by
              rw [hS_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [hSHS, Matrix.one_mulVec]
        _ = ∑ r : Fin n, v r ^ 2 := Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
        _ = 1 := (hQ_quad k).2
    have hcw : c * (∑ r : Fin n, w r ^ 2) ≤ 1 := by linarith [hH_co w]
    have hPw_nn : 0 ≤ dotProduct w (P.mulVec w) := hP_nn w
    have hPw_le : dotProduct w (P.mulVec w) ≤ ∑ r : Fin n, w r ^ 2 := hP_le w
    rw [← (hQ_quad k).1, hAv]
    refine ⟨mul_nonneg (mul_pos hθ0 hc).le hPw_nn, ?_⟩
    have hcPw : c * dotProduct w (P.mulVec w) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hPw_le hc.le).trans hcw
    nlinarith [mul_le_mul_of_nonneg_left hcPw hθ0.le]
  -- Trace bound: `∑ k, μ k = A.trace ≤ m * θ`.
  have hμ_sum : (∑ k : Fin n, μ k) ≤ (m : ℝ) * θ := by
    have htr_eq : (∑ k : Fin n, μ k) = A.trace := by
      rw [hAspec', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ', Matrix.one_mul]
      simp [Matrix.trace, μ]
    have htr_A : A.trace = (θ * c) * (P * (S * S)).trace := by
      dsimp only [A]
      rw [Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (S * P * S).trace = (S * (S * P)).trace := Matrix.trace_mul_comm _ _
        _ = ((S * S) * P).trace := by rw [Matrix.mul_assoc]
        _ = (P * (S * S)).trace := Matrix.trace_mul_comm _ _
    have hdiag_SS : ∀ r : Fin n, (S * S) r r ≤ c⁻¹ := fun r ↦ by
      let er : Fin n → ℝ := Pi.single r 1
      let w : Fin n → ℝ := S.mulVec er
      have hSS_rr : (S * S) r r = ∑ l : Fin n, w l ^ 2 := by
        have h1 : (S * S) r r = dotProduct w w := by
          dsimp only [w, Matrix.mul_apply, dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hSl : (∑ j : Fin n, S l j * er j) = S l r := by
            rw [Finset.sum_eq_single r]
            · simp [er]
            · intro j _ hj; simp [er, hj]
            · intro h; exact absurd (Finset.mem_univ r) h
          have hSr : S r l = S l r := by
            have := congrFun (congrFun hS_symm l) r
            simpa [Matrix.transpose_apply] using this
          rw [hSl, hSr]
        rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      have hwHw : dotProduct w (H.mulVec w) = 1 := by
        calc dotProduct (S.mulVec er) (H.mulVec (S.mulVec er))
            = dotProduct er (Sᵀ.mulVec (H.mulVec (S.mulVec er))) := hdot_symm S er _
          _ = dotProduct er ((S * H * S).mulVec er) := by
                rw [hS_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = dotProduct er er := by rw [hSHS, Matrix.one_mulVec]
          _ = 1 := by
                unfold dotProduct; rw [Finset.sum_eq_single r]
                · simp [er]
                · intro j _ hj; simp [er, hj]
                · intro h; exact absurd (Finset.mem_univ r) h
      have hcw : c * (∑ l : Fin n, w l ^ 2) ≤ 1 := by linarith [hH_co w]
      rw [hSS_rr]
      calc (∑ l : Fin n, w l ^ 2) = (c * ∑ l : Fin n, w l ^ 2) * c⁻¹ := by field_simp [hc.ne']
        _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right hcw (inv_nonneg.mpr hc.le)
        _ = c⁻¹ := one_mul _
    have htr_PSS : (P * (S * S)).trace ≤ P.trace * c⁻¹ := by
      have h1 : (P * (S * S)).trace = ∑ r : Fin n, P r r * (S * S) r r := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · intro l _ hlr; rw [hP_off r l hlr.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [h1, Matrix.trace, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hdiag_SS r) (hP_diag_le r)
    rw [htr_eq, htr_A]
    have hstep1 : (θ * c) * (P * (S * S)).trace ≤ (θ * c) * (P.trace * c⁻¹) :=
      mul_le_mul_of_nonneg_left htr_PSS (mul_pos hθ0 hc).le
    have hstep2 : (θ * c) * (P.trace * c⁻¹) = P.trace * θ := by field_simp [hc.ne']
    have hstep3 : P.trace * θ ≤ (m : ℝ) * θ := mul_le_mul_of_nonneg_right hP_tr hθ0.le
    linarith
  -- Apply `log` concavity on `[0, θ]` and exponentiate!
  have h1θ : 0 < 1 - θ := by linarith
  have hlog_neg : Real.log (1 - θ) < 0 := Real.log_neg h1θ (by linarith)
  have hprod_pos : ∀ k : Fin n, 0 < 1 - μ k := fun k ↦ by linarith [(hμ_bounds k).2]
  have hlog_sum_ge : (m : ℝ) * Real.log (1 - θ) ≤ ∑ k : Fin n, Real.log (1 - μ k) := by
    have h1 : (∑ k : Fin n, (μ k / θ) * Real.log (1 - θ)) ≤ ∑ k : Fin n, Real.log (1 - μ k) :=
      Finset.sum_le_sum fun k _ ↦
        mul_log_one_sub_le_log_one_sub_birt hθ0 hθ1 (hμ_bounds k).1 (hμ_bounds k).2
    have h2 : (∑ k : Fin n, (μ k / θ) * Real.log (1 - θ)) =
        (∑ k : Fin n, μ k) * (Real.log (1 - θ) / θ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : (m : ℝ) * Real.log (1 - θ) = ((m : ℝ) * θ) * (Real.log (1 - θ) / θ) := by
      field_simp [hθ0.ne']
    have h4 : ((m : ℝ) * θ) * (Real.log (1 - θ) / θ) ≤
        (∑ k : Fin n, μ k) * (Real.log (1 - θ) / θ) :=
      mul_le_mul_of_nonpos_right hμ_sum (div_nonpos_of_nonpos_of_nonneg hlog_neg.le hθ0.le)
    linarith
  have hexp_ge : (1 - θ) ^ m ≤ ∏ k : Fin n, (1 - μ k) := by
    have hL : Real.exp ((m : ℝ) * Real.log (1 - θ)) = (1 - θ) ^ m := by
      rw [mul_comm, ← Real.rpow_def_of_pos h1θ, Real.rpow_natCast]
    have hR : Real.exp (∑ k : Fin n, Real.log (1 - μ k)) = ∏ k : Fin n, (1 - μ k) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hprod_pos k)
    rw [← hL, ← hR]
    exact Real.exp_le_exp.mpr hlog_sum_ge
  -- Identify `∏ k, (1 - μ k) = (H - (θ c) • P).det / H.det`.
  have h1mA_eq : S * (H - (θ * c) • P) * S = 1 - A := by
    dsimp only [A]
    rw [Matrix.mul_sub, Matrix.sub_mul, hSHS, Matrix.mul_smul, Matrix.smul_mul]
  have h1mA_det : (1 - A).det = ∏ k : Fin n, (1 - μ k) := by
    have hdiag : 1 - A = Q * Matrix.diagonal (fun k ↦ 1 - μ k) * Qᵀ := by
      rw [hAspec', ← hQQt']
      calc Q * Qᵀ - Q * Matrix.diagonal μ * Qᵀ
          = Q * (1 - Matrix.diagonal μ) * Qᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = Q * Matrix.diagonal (fun k ↦ 1 - μ k) * Qᵀ := by
              congr 2; rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQt', Matrix.det_one]
    calc Q.det * (∏ k : Fin n, (1 - μ k)) * Qᵀ.det
        = (Q.det * Qᵀ.det) * (∏ k : Fin n, (1 - μ k)) := by ring
      _ = ∏ k : Fin n, (1 - μ k) := by rw [hQdet, one_mul]
  have hdet_rel : (1 - A).det = H.det⁻¹ * (H - (θ * c) • P).det := by
    rw [← h1mA_eq, Matrix.det_mul, Matrix.det_mul]
    calc S.det * (H - (θ * c) • P).det * S.det
        = S.det ^ 2 * (H - (θ * c) • P).det := by ring
      _ = H.det⁻¹ * (H - (θ * c) • P).det := by rw [hSdet]
  rw [h1mA_det] at hdet_rel
  have hmul := mul_le_mul_of_nonneg_right hexp_ge hH_det.le
  rw [hdet_rel] at hmul
  have hcancel : H.det⁻¹ * (H - (θ * c) • P).det * H.det = (H - (θ * c) • P).det := by
    field_simp [hH_det.ne']
  linarith

/-- **`BIRT1` (`spd_gaussian_product_ball_tail_bound`):**
    Sharp rank-`m` marginal Gaussian tail bound on the product of `|I|` balls
    `B_prod = { x | ∀ i : I, ∑ j : Fin m, x (coordIdx (i, j))² < r_f² }`.
    Replaces the `(1 - θ) ^ (-|I| * m / 2)` prefactor of `CGDE1c` with the exponential-volume
    bound `|I| * (1 - θ) ^ (-m / 2)`. -/
theorem spd_gaussian_product_ball_tail_bound
    {I : Type*} [Fintype I] {m : ℕ}
    (coordIdx : I × Fin m ≃ Fin (Fintype.card I * m))
    (H : Matrix (Fin (Fintype.card I * m)) (Fin (Fintype.card I * m)) ℝ)
    (hH_symm : H.IsSymm)
    {c r_f θ : ℝ} (hc : 0 < c) (_hrf : 0 ≤ r_f) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hH_co : ∀ x : Fin (Fintype.card I * m) → ℝ,
      c * (∑ k : Fin (Fintype.card I * m), x k ^ 2) ≤ dotProduct x (H.mulVec x)) :
    let n := Fintype.card I * m
    let I_full : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H.det)⁻¹
    let B_prod : Set (Fin n → ℝ) :=
      { x | ∀ i : I, (∑ j : Fin m, x (coordIdx (i, j)) ^ 2) < r_f ^ 2 }
    0 < H.det ∧
    (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) = I_full ∧
    (1 - (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2)) *
        I_full ≤
      (∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ∧
    (∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤ I_full := by
  classical
  intro n I_full B_prod
  have h1θ : 0 < 1 - θ := by linarith
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH_symm
  have hco_q : ∀ x : Fin n → ℝ, c * (∑ k : Fin n, x k ^ 2) ≤ quadFormMat H x := fun x ↦ by
    rw [quadFormMat_eq_dotProduct_birt]; exact hH_co x
  obtain ⟨hdet_pos, hint_q, hZ_eq⟩ := gaussian_multidim_integral_eq_det H hH_herm hc hco_q
  have hfn_eq : (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat H x) := by
    funext x; rw [quadFormMat_eq_dotProduct_birt]
  have hint_g : Integrable
      (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) volume := by
    rw [hfn_eq]; exact hint_q
  have hfull_eq : (∫ x : Fin n → ℝ,
      Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) = I_full := by
    rw [hfn_eq]; change multidimGaussZ H = I_full
    rw [hZ_eq, Fintype.card_fin, rpow_half_pi_eq_sqrt_pow_birt, div_eq_mul_inv]
  -- Define per-index bad events `E i := { x | r_f² ≤ ∑ j, x(coordIdx(i,j))² }`.
  let E : I → Set (Fin n → ℝ) := fun i ↦
    { x | r_f ^ 2 ≤ ∑ j : Fin m, x (coordIdx (i, j)) ^ 2 }
  have hE_meas : ∀ i : I, MeasurableSet (E i) := fun i ↦ by
    have hcont : Continuous (fun x : Fin n → ℝ ↦ ∑ j : Fin m, x (coordIdx (i, j)) ^ 2) :=
      continuous_finsetSum _ fun j _ ↦ (continuous_apply (coordIdx (i, j))).pow 2
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hB_compl_eq : B_prodᶜ = ⋃ i : I, E i := by
    ext x
    simp only [B_prod, E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_iUnion]
  have hB_meas : MeasurableSet B_prod := by
    have hcm : MeasurableSet B_prodᶜ := by
      rw [hB_compl_eq]; exact MeasurableSet.iUnion hE_meas
    exact hcm.of_compl
  -- Single-link marginal bound: for each `i : I`, `∫_{E i} g ≤ (1 - θ)^(-m/2) exp(-(θ c / 2) r_f²) I_full`.
  have hEi_bd : ∀ i : I,
      (∫ x in E i, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤
        (1 - θ) ^ (-(m : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2) * I_full := fun i ↦ by
    let P : Matrix (Fin n) (Fin n) ℝ := fun k₁ k₂ ↦
      if k₁ = k₂ ∧ (coordIdx.symm k₁).1 = i then 1 else 0
    have hP_symm : P.IsSymm := by
      ext k₁ k₂; simp only [Matrix.transpose_apply]; dsimp only [P]
      by_cases h : k₂ = k₁
      · subst h; rfl
      · have h' : k₁ ≠ k₂ := Ne.symm h; simp [h, h']
    have hP_quad : ∀ x : Fin n → ℝ,
        dotProduct x (P.mulVec x) = ∑ j : Fin m, x (coordIdx (i, j)) ^ 2 := fun x ↦ by
      have h1 : dotProduct x (P.mulVec x) =
          ∑ k : Fin n, if (coordIdx.symm k).1 = i then x k ^ 2 else 0 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrow : (∑ k₂ : Fin n, P k k₂ * x k₂) =
            if (coordIdx.symm k).1 = i then x k else 0 := by
          rw [Finset.sum_eq_single k]
          · dsimp only [P]; simp only [true_and]; split_ifs <;> simp
          · intro k₂ _ hk₂; dsimp only [P]; simp [Ne.symm hk₂]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hrow]
        by_cases h : (coordIdx.symm k).1 = i <;> simp [h, sq]
      rw [h1, ← Equiv.sum_comp coordIdx
        (fun k ↦ if (coordIdx.symm k).1 = i then x k ^ 2 else 0)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    have hP_nn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (P.mulVec x) := fun x ↦ by
      rw [hP_quad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hP_le : ∀ x : Fin n → ℝ, dotProduct x (P.mulVec x) ≤ ∑ k : Fin n, x k ^ 2 := fun x ↦ by
      rw [hP_quad, ← Equiv.sum_comp coordIdx (fun k ↦ x k ^ 2), Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin m, x (coordIdx (i', j)) ^ 2)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hP_diag_le : ∀ k : Fin n, 0 ≤ P k k := fun k ↦ by
      dsimp only [P]; split_ifs <;> norm_num
    have hP_off : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → P k₁ k₂ = 0 := fun k₁ k₂ hne ↦ by
      dsimp only [P]; simp [hne]
    have hP_tr : P.trace ≤ (m : ℝ) := by
      have h1 : P.trace = ∑ k : Fin n, if (coordIdx.symm k).1 = i then (1 : ℝ) else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [P]; simp only [true_and]
      rw [h1, ← Equiv.sum_comp coordIdx
        (fun k ↦ if (coordIdx.symm k).1 = i then (1 : ℝ) else 0)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    let H_i : Matrix (Fin n) (Fin n) ℝ := H - (θ * c) • P
    have hHi_symm : H_i.IsSymm := by
      dsimp only [H_i]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
        hH_symm, hP_symm]
    have hHi_herm : H_i.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hHi_symm
    have hHi_co : ∀ x : Fin n → ℝ, ((1 - θ) * c) * (∑ k : Fin n, x k ^ 2) ≤ quadFormMat H_i x :=
      fun x ↦ by
        rw [quadFormMat_eq_dotProduct_birt]
        dsimp only [H_i]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have h1 := hH_co x
        have h2 := mul_le_mul_of_nonneg_left (hP_le x) (mul_pos hθ0 hc).le
        linarith
    obtain ⟨hdet_i_pos, hint_i, hZi_eq⟩ :=
      gaussian_multidim_integral_eq_det H_i hHi_herm (mul_pos h1θ hc) hHi_co
    have hdet_bound : (1 - θ) ^ m * H.det ≤ H_i.det :=
      det_sub_rankM_proj_ge H hH_symm hc hθ0 hθ1 hH_co P hP_symm hP_nn hP_le hP_diag_le hP_off hP_tr
    have hZi_le : multidimGaussZ H_i ≤ (1 - θ) ^ (-(m : ℝ) / 2) * I_full := by
      rw [hZi_eq, Fintype.card_fin, rpow_half_pi_eq_sqrt_pow_birt, div_eq_mul_inv]
      have hrt_le : Real.sqrt ((1 - θ) ^ m * H.det) ≤ Real.sqrt H_i.det := Real.sqrt_le_sqrt hdet_bound
      rw [Real.sqrt_mul (pow_nonneg h1θ.le m)] at hrt_le
      have hrt_pos : 0 < Real.sqrt ((1 - θ) ^ m) * Real.sqrt H.det :=
        mul_pos (Real.sqrt_pos.mpr (pow_pos h1θ m)) (Real.sqrt_pos.mpr hdet_pos)
      have hinv : (Real.sqrt H_i.det)⁻¹ ≤ (Real.sqrt ((1 - θ) ^ m))⁻¹ * (Real.sqrt H.det)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ hrt_pos hrt_le
      have hrt_pow : (Real.sqrt ((1 - θ) ^ m))⁻¹ = (1 - θ) ^ (-(m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1θ.le, ← Real.rpow_neg h1θ.le]
        congr 1; ring
      rw [hrt_pow] at hinv
      have hpi_nn : 0 ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      calc (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_i.det)⁻¹
          ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) * ((1 - θ) ^ (-(m : ℝ) / 2) * (Real.sqrt H.det)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv hpi_nn
        _ = (1 - θ) ^ (-(m : ℝ) / 2) * I_full := by dsimp only [I_full]; ring
    have hpt : ∀ x ∈ E i,
        Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ≤
          Real.exp (-(θ * c / 2) * r_f ^ 2) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H_i x) := by
      intro x hx
      rw [← Real.exp_add, quadFormMat_eq_dotProduct_birt]
      dsimp only [H_i]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hP_quad]
      have hge : r_f ^ 2 ≤ ∑ j : Fin m, x (coordIdx (i, j)) ^ 2 := hx
      have hmul := mul_le_mul_of_nonneg_left hge (mul_pos hθ0 hc).le
      exact Real.exp_le_exp.mpr (by linarith)
    have hm1 := setIntegral_mono_on hint_g.integrableOn (hint_i.const_mul _).integrableOn
      (hE_meas i) hpt
    have hm2 : (∫ x in E i, Real.exp (-(θ * c / 2) * r_f ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H_i x) ∂volume) ≤
        Real.exp (-(θ * c / 2) * r_f ^ 2) * multidimGaussZ H_i := by
      change _ ≤ Real.exp (-(θ * c / 2) * r_f ^ 2) *
        ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * quadFormMat H_i x) ∂volume
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_le_integral (hint_i.const_mul _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hm3 := mul_le_mul_of_nonneg_left hZi_le (Real.exp_pos (-(θ * c / 2) * r_f ^ 2)).le
    calc (∫ x in E i, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume)
        ≤ Real.exp (-(θ * c / 2) * r_f ^ 2) * ((1 - θ) ^ (-(m : ℝ) / 2) * I_full) :=
          hm1.trans (hm2.trans hm3)
      _ = (1 - θ) ^ (-(m : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2) * I_full := by ring
  -- Finite union bound over `i : I`: `∫_{B_prodᶜ} g ≤ ∑ i, ∫_{E i} g`.
  have hcompl_bd : (∫ x in B_prodᶜ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤
      (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2) *
        I_full := by
    let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))
    have hpt_sum : ∀ x : Fin n → ℝ,
        B_prodᶜ.indicator g x ≤ ∑ i : I, (E i).indicator g x := fun x ↦ by
      by_cases hx : x ∈ B_prodᶜ
      · rw [Set.indicator_of_mem hx]
        rw [hB_compl_eq, Set.mem_iUnion] at hx
        obtain ⟨i₀, hi₀⟩ := hx
        have hle := Finset.single_le_sum (f := fun i : I ↦ (E i).indicator g x)
          (fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ (Real.exp_pos _).le) x)
          (Finset.mem_univ i₀)
        rwa [Set.indicator_of_mem hi₀] at hle
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
    have hind_compl : Integrable (B_prodᶜ.indicator g) volume := hint_g.indicator hB_meas.compl
    have hind_E : ∀ i : I, Integrable ((E i).indicator g) volume := fun i ↦
      hint_g.indicator (hE_meas i)
    have hstep1 : (∫ x in B_prodᶜ, g x ∂volume) ≤ ∑ i : I, ∫ x in E i, g x ∂volume := by
      rw [← MeasureTheory.integral_indicator hB_meas.compl]
      calc (∫ x, B_prodᶜ.indicator g x ∂volume)
          ≤ ∫ x, (∑ i : I, (E i).indicator g x) ∂volume :=
            MeasureTheory.integral_mono hind_compl (integrable_finsetSum _ fun i _ ↦ hind_E i)
              hpt_sum
        _ = ∑ i : I, ∫ x, (E i).indicator g x ∂volume :=
            MeasureTheory.integral_finsetSum _ fun i _ ↦ hind_E i
        _ = ∑ i : I, ∫ x in E i, g x ∂volume :=
            Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_indicator (hE_meas i)
    have hstep2 : (∑ i : I, ∫ x in E i, g x ∂volume) ≤
        ∑ _i : I, ((1 - θ) ^ (-(m : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2) * I_full) :=
      Finset.sum_le_sum fun i _ ↦ hEi_bd i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstep2
    exact (hstep1.trans hstep2).trans_eq (by ring)
  have hadd := MeasureTheory.integral_add_compl hB_meas hint_g
  have hup : (∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤
      I_full := by
    rw [← hfull_eq]
    exact setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  refine ⟨hdet_pos, hfull_eq, ?_, hup⟩
  linarith [hadd, hfull_eq, hcompl_bd]

end BIRT1

/-! ## Section 2 (`BIRT2`): Upgraded One-Step Block-Integral Determinant Ratio with Rank-`m` Tail -/

section BIRT2

private noncomputable def coordIdxEquiv_birt (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def fluctToCoord_birt (I : Type*) [Fintype I] (m : ℕ)
    (ξ : I → EuclideanSpace ℝ (Fin m)) : Fin (Fintype.card I * m) → ℝ :=
  fun k ↦ (ξ ((coordIdxEquiv_birt I m).symm k).1).ofLp ((coordIdxEquiv_birt I m).symm k).2

private lemma measurePreserving_fluctToCoord_birt (I : Type*) [Fintype I] (m : ℕ) :
    let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin (Fintype.card I * m) → ℝ) :=
      (euclFlattenEquiv I m).trans
        (MeasurableEquiv.arrowCongr' (coordIdxEquiv_birt I m) (MeasurableEquiv.refl ℝ))
    (∀ ξ : I → EuclideanSpace ℝ (Fin m), e_meas ξ = fluctToCoord_birt I m ξ) ∧
    MeasurePreserving e_meas volume volume := by
  intro e_meas
  have hmp1 : MeasurePreserving (euclFlattenEquiv I m) volume volume := by
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
    have hm1 : MeasurePreserving (MeasurableEquiv.arrowCongr' eI me_eucl) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' eI me_eucl (PiLp.volume_preserving_ofLp (Fin m))
    let unc : ∀ n : ℕ, (Fin n → Fin m → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) := fun n ↦
      { toFun := fun f p ↦ f p.1 p.2
        invFun := fun g i c ↦ g (i, c)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦
          measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (i, c) }
    have hfun_unc : ∀ n : ℕ, MeasurePreserving (unc n) volume volume := by
      intro n; induction n with
      | zero =>
          let e1 : (Fin 0 → Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin m → ℝ) Unit
          let e2 : (Fin 0 × Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 × Fin m → ℝ) Unit
          have hm1' : MeasurePreserving e1 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ Fin m → ℝ)
          have hm2' : MeasurePreserving e2 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 × Fin m ↦ ℝ)
          have hcomp : unc 0 = e1.trans e2.symm := by
            ext f ⟨i, _⟩; exact Fin.elim0 i
          rw [hcomp]; exact hm2'.symm.comp hm1'
      | succ k ih =>
          let s1 : (Fin (k + 1) → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k → Fin m → ℝ) :=
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → ℝ) 0
          have hms1 : MeasurePreserving s1 volume volume :=
            MeasureTheory.measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) ↦ (volume : Measure (Fin m → ℝ))) 0
          let s2 : (Fin m → ℝ) × (Fin k → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k × Fin m → ℝ) :=
            (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr (unc k)
          have hms2 : MeasurePreserving s2 volume volume :=
            (MeasurePreserving.id volume).prod ih
          let s3 : (Fin m → ℝ) × (Fin k × Fin m → ℝ) ≃ᵐ (Fin m ⊕ (Fin k × Fin m) → ℝ) :=
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)).symm
          have hms3 : MeasurePreserving s3 volume volume :=
            MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
              (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)
          let eqvIdx : (Fin m ⊕ (Fin k × Fin m)) ≃ (Fin (k + 1) × Fin m) :=
            { toFun := fun s ↦ match s with
                | Sum.inl c => (0, c)
                | Sum.inr (i, c) => (i.succ, c)
              invFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
              left_inv := fun s ↦ by
                cases s with
                | inl c => rfl
                | inr ic => rcases ic with ⟨i, c⟩; simp
              right_inv := fun ⟨j, c⟩ ↦ by
                refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl }
          let s4 : (Fin m ⊕ (Fin k × Fin m) → ℝ) ≃ᵐ (Fin (k + 1) × Fin m → ℝ) :=
            MeasurableEquiv.arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
          have hms4 : MeasurePreserving s4 volume volume :=
            MeasureTheory.volume_preserving_arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
              (MeasurePreserving.id volume)
          have hfn : (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) =
              s4 ∘ s3 ∘ s2 ∘ s1 := by
            funext f ⟨j, c⟩
            refine Fin.cases ?_ (fun i ↦ ?_) j
            · rfl
            · rfl
          change MeasurePreserving
            (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) volume volume
          rw [hfn]
          exact hms4.comp (hms3.comp (hms2.comp hms1))
    have hm3 : MeasurePreserving
        (MeasurableEquiv.arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
          (MeasurableEquiv.refl ℝ)) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
        (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
    exact hm3.comp ((hfun_unc (Fintype.card I)).comp hm1)
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_birt I m) (MeasurableEquiv.refl ℝ))
      volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (coordIdxEquiv_birt I m)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  refine ⟨fun ξ ↦ ?_, hmp2.comp hmp1⟩
  funext k
  have h := (Fintype.equivFin I).symm_apply_apply ((coordIdxEquiv_birt I m).symm k).1
  exact congrArg (fun i ↦ (ξ i).ofLp ((coordIdxEquiv_birt I m).symm k).2) h

private lemma covSmoothQuarter_one_identities_birt
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c) = 0) ∧
    (∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V₀ z α p q = 0) := by
  intro V₀
  have hplaq1 : ∀ p_c : Plaquette4D Nc, plaquetteHolonomy4D V₀ p_c = 1 := fun p_c ↦ by
    unfold plaquetteHolonomy4D V₀; simp
  have hD : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c) = 0 :=
    fun p_c ↦ by
      rw [hplaq1]
      change (d : ℝ) - charPlaq G F.rep 1 = 0
      rw [charPlaq_one_dim F.rep, sub_self]
  refine ⟨hD, fun z α p q ↦ ?_⟩
  unfold covCurvGrad coarseCurvMat
  have hcv : ∀ x, coarseCurvVec F V₀ x p q = 0 := fun x ↦ coarseCurvVec_one F x p q
  simp only [hcv, map_zero, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- **`BIRT2` (`covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich`):**
    Upgrades Root 1390's normalized one-step block-integral determinant-ratio sandwich:
    - `hco_V` is discharged via Root 1390 (`c = min (β / 2691840) (a / 192) + F.c_R / 12`);
    - `hco_1` is discharged via Root 1389;
    - The Gaussian truncation tail `δ_tail` is upgraded from `(1 - θ) ^ (-N_tot / 2) * exp(...)`
      to the rank-`m` union bound `|I| * (1 - θ) ^ (-m / 2) * exp(-(θ c / 2) r_f²)` (`BIRT1`). -/
theorem covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V r_f r_J C_J θ : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hδ_cov : 1053 * Real.sqrt (2 * δ_V) ≤ 1)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0)
    (hsmall_tot : 200 * r_f ^ 2 +
      (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2)
    (htail_lt :
      (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
        (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
        Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    let U_V := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let U_1 := extendTreeOne (covSmoothQuarterNonTree F hNf V₀)
    let H_V := curvedQuadHessMat F hNf U_V β a
    let H_1 := curvedQuadHessMat F hNf U_1 β a
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
    let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
    let E_link : ℝ := 2 * ε_link * L_free +
      a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
      2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot_V : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let r_rem1 : ℝ := 12000 * r_f ^ 3
    let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
    let E_link1 : ℝ := 2 * ε_link1 * L_free +
      a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let δ_tail_m : ℝ :=
      (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
        Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2)
    let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in S_cov_of V',
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)
    0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block V₀ ∧
    |-Real.log (I_block V / I_block V₀) -
        (β * S_W + (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      E_tot_V + E_tot_1 - Real.log (1 - δ_tail_m) := by
  intro H hCl m I V₀ U_V U_1 H_V H_1 S_W L_free r_rem ε_link E_link E_wilson E_tot_V
    r_rem1 ε_link1 E_link1 E_tot_1 δ_tail_m S_cov_of I_block
  have ha_pos : 0 < a := by linarith
  have ha_nn : 0 ≤ a := ha_pos.le
  set c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
  have hcR := F.hc_R_pos
  have hc_pos : 0 < c := add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hc_le : c ≤ min (β / 46208) (a / 32) + F.c_R / 12 := by
    have h1 : β / 2691840 ≤ β / 46208 := by linarith
    have h2 : a / 192 ≤ a / 32 := by linarith
    dsimp only [c]
    linarith [min_le_min h1 h2]
  have hco_V := curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit G F hNf hβ ha_pos
    hδ_nn hrad hδ_cov hV
  have hco_1 := hco_one_of_le F hNf hβ ha_pos hc_le
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZ_pref_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    mul_pos (inv_pos.mpr (pow_pos hZa_pos _)) (pow_pos (haarChartConst_pos H hCl) _)
  -- Step 1: Apply `CSGK4a` at `V` and at `V₀ = 1`.
  have hp_V := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha hδ_nn hrad hδ_10
    hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J hV hcov_const hsmall_tot
  obtain ⟨hV₀_D, hV₀_cov⟩ := covSmoothQuarter_one_identities_birt F (Nc := Nc)
  have hrad0 : 2 * Real.sqrt (2 * (0 : ℝ)) < faithfulChartExtRadius F := by
    simp only [mul_zero, Real.sqrt_zero]; exact (faithfulChartExtRadius_spec F).1
  have hsmall0 : 200 * r_f ^ 2 +
      (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 := by
    have hnn : 0 ≤ 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) := by positivity
    simp only [mul_zero, Real.sqrt_zero, zero_add]; linarith
  have hp_1 := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha le_rfl hrad0
    (by norm_num) hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J
    (fun p_c ↦ (hV₀_D p_c).le) hV₀_cov hsmall0
  have hSW1 : (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c))) = 0 :=
    Finset.sum_eq_zero fun p_c _ ↦ hV₀_D p_c
  -- Step 2: Evaluate BOTH Gaussian product-ball integrals using `BIRT1` (exact rank-`m` tail!).
  let N_tot := Fintype.card I * m
  let B_fluct : Set (I → EuclideanSpace ℝ (Fin m)) := { ξ | ∀ i : I, ‖ξ i‖ < r_f }
  let B_prod : Set (Fin N_tot → ℝ) :=
    { x | ∀ i : I, (∑ j : Fin m, x (coordIdxEquiv_birt I m (i, j)) ^ 2) < r_f ^ 2 }
  let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin N_tot → ℝ) :=
    (euclFlattenEquiv I m).trans
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_birt I m) (MeasurableEquiv.refl ℝ))
  obtain ⟨he_apply, hmp_e⟩ := measurePreserving_fluctToCoord_birt I m
  have hpre_prod : e_meas ⁻¹' B_prod = B_fluct := by
    ext ξ
    simp only [Set.mem_preimage, B_prod, B_fluct, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hnsq : (∑ j : Fin m, e_meas ξ (coordIdxEquiv_birt I m (i, j)) ^ 2) = ‖ξ i‖ ^ 2 := by
      rw [he_apply, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [fluctToCoord_birt]
      rw [(coordIdxEquiv_birt I m).symm_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnsq]
    constructor
    · intro h; nlinarith [norm_nonneg (ξ i), hrf_pos]
    · intro h; nlinarith [norm_nonneg (ξ i), hrf_pos]
  have hBprod_meas : MeasurableSet B_prod := by
    have hE_m : ∀ i : I, MeasurableSet
        { x : Fin N_tot → ℝ | (∑ j : Fin m, x (coordIdxEquiv_birt I m (i, j)) ^ 2) < r_f ^ 2 } :=
      fun i ↦ (isOpen_lt
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply (coordIdxEquiv_birt I m (i, j))).pow 2)
        continuous_const).measurableSet
    have heq : B_prod = ⋂ i : I,
        { x : Fin N_tot → ℝ | (∑ j : Fin m, x (coordIdxEquiv_birt I m (i, j)) ^ 2) < r_f ^ 2 } := by
      ext x; simp [B_prod]
    rw [heq]; exact MeasurableSet.iInter hE_m
  have hgauss_eval : ∀ (U_bg : Link4D Nf → G),
      (∀ x : Fin N_tot → ℝ, c * (∑ k, x k ^ 2) ≤
        dotProduct x ((curvedQuadHessMat F hNf U_bg β a).mulVec x)) →
      let H_bg := curvedQuadHessMat F hNf U_bg β a
      let I_full := (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_bg.det)⁻¹
      let Q_bg : (I → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
        let X_e := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
        let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_bg X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
      0 < H_bg.det ∧
      (1 - δ_tail_m) * I_full ≤ (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ∧
      (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ≤ I_full := by
    intro U_bg hco H_bg I_full Q_bg
    obtain ⟨hHsymm, hHquad, _⟩ :=
      curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_bg hβ.le ha_nn
    obtain ⟨hdet, _, hlo, hhi⟩ := spd_gaussian_product_ball_tail_bound (coordIdxEquiv_birt I m)
      H_bg hHsymm hc_pos hrf_pos.le hθ0 hθ1 hco
    have hint_eq : (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) =
        ∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)) ∂volume := by
      have hmp_res : MeasurePreserving e_meas (volume.restrict B_fluct) (volume.restrict B_prod) := by
        rw [← hpre_prod]; exact hmp_e.restrict_preimage hBprod_meas
      have hcomp := hmp_res.integral_comp e_meas.measurableEmbedding
        (fun x : Fin N_tot → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hξ : e_meas ξ = fluctToCoord_birt I m ξ := he_apply ξ
      have hq : (1 / 2 : ℝ) * dotProduct (fluctToCoord_birt I m ξ)
          (H_bg.mulVec (fluctToCoord_birt I m ξ)) = Q_bg ξ := hHquad ξ
      change Real.exp (-Q_bg ξ) =
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e_meas ξ) (H_bg.mulVec (e_meas ξ)))
      rw [hξ, ← hq]; congr 1; ring
    rw [hint_eq]
    exact ⟨hdet, hlo, hhi⟩
  obtain ⟨hdetV, hGV_lo, hGV_hi⟩ := hgauss_eval U_V hco_V
  obtain ⟨hdet1, hG1_lo, hG1_hi⟩ := hgauss_eval U_1 hco_1
  -- Step 3: Cancel prefactors in `I_block V / I_block V₀` exactly as in `CGDE2c`.
  have h1mδ : 0 < 1 - δ_tail_m := by linarith
  have hpi_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hIF_V_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
  have hIF_1_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))
  have hIV_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W - E_tot_V) *
      ((1 - δ_tail_m) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹)) ≤
      I_block V :=
    (mul_le_mul_of_nonneg_left hGV_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans hp_V.1
  have hIV_hi : I_block V ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W + E_tot_V) *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹) :=
    hp_V.2.trans (mul_le_mul_of_nonneg_left hGV_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le))
  have hE1_eq : (β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * (0 : ℝ) ^ (3 / 2 : ℝ) +
      2450 * (0 : ℝ) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * (0 : ℝ)) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) *
        (2 * (200 * r_f ^ 2 +
            (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2) * L_free +
          a * ((48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) / 2 +
            10 * r_f * (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) +
              12000 * r_f ^ 3) + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)) +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4) = E_tot_1 := by
    dsimp only [E_tot_1, E_link1, ε_link1, r_rem1]
    simp only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_mul,
      Real.sqrt_zero, zero_add]
  have hI1_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-E_tot_1) *
      ((1 - δ_tail_m) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) ≤
      I_block V₀ := by
    have h1 := hp_1.1
    rw [hSW1, mul_zero, zero_sub, hE1_eq] at h1
    exact (mul_le_mul_of_nonneg_left hG1_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans
      h1
  have hI1_hi : I_block V₀ ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp E_tot_1 *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹) := by
    have h2 := hp_1.2
    rw [hSW1, mul_zero, zero_add, hE1_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hG1_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le))
  have hIV_pos : 0 < I_block V :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_V_pos)) hIV_lo
  have hI1_pos : 0 < I_block V₀ :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)) hI1_lo
  have hrat_lo : Real.exp (-β * S_W - E_tot_V - E_tot_1) * (1 - δ_tail_m) *
      ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) ≤ I_block V / I_block V₀ := by
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ hIV_pos.le hIV_lo hI1_pos hI1_hi
    refine (le_of_eq ?_).trans hstep
    have hz_ne := hZ_pref_pos.ne'
    have hpi_ne := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W - E_tot_V - E_tot_1 = (-β * S_W - E_tot_V) + (-E_tot_1) by ring,
      Real.exp_add, Real.exp_neg]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, (Real.exp_pos E_tot_1).ne']
  have hrat_hi : I_block V / I_block V₀ ≤
      Real.exp (-β * S_W + E_tot_V + E_tot_1) * (1 - δ_tail_m)⁻¹ *
        ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) := by
    have hden_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-E_tot_1) *
        ((1 - δ_tail_m) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) :=
      mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ (hIV_pos.le.trans hIV_hi) hIV_hi hden_pos hI1_lo
    refine hstep.trans (le_of_eq ?_)
    have hz_ne := hZ_pref_pos.ne'
    have hpi_ne := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W + E_tot_V + E_tot_1 = (-β * S_W + E_tot_V) - (-E_tot_1) by ring,
      Real.exp_sub]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, h1mδ.ne', (Real.exp_pos (-E_tot_1)).ne']
  have hlog_rt : Real.log ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) =
      -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
    rw [Real.log_div (inv_ne_zero (Real.sqrt_pos.mpr hdetV).ne')
        (inv_ne_zero (Real.sqrt_pos.mpr hdet1).ne'),
      Real.log_inv, Real.log_inv, Real.log_sqrt hdetV.le, Real.log_sqrt hdet1.le]
    ring
  have hlog_lo := Real.log_le_log
    (mul_pos (mul_pos (Real.exp_pos _) h1mδ)
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV)) (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))))
    hrat_lo
  rw [Real.log_mul (mul_pos (Real.exp_pos _) h1mδ).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' h1mδ.ne', Real.log_exp, hlog_rt] at hlog_lo
  have hlog_hi := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (inv_pos.mpr h1mδ)).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr h1mδ).ne', Real.log_exp,
    Real.log_inv, hlog_rt] at hlog_hi
  refine ⟨hdetV, hdet1, hIV_pos, hI1_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **`BIRT2b` (`covSmoothQuarter_rankMTail_sandwich_of_simple`):**
    Specializes `BIRT2` to any compact connected simple Lie group `L` with faithful carrier:
    `hco_V`, `hco_1`, AND `hlog_J` are ALL discharged automatically (no Jacobian hypothesis). -/
theorem covSmoothQuarter_rankMTail_sandwich_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V r_f θ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc,
            (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0) →
          200 * r_f ^ 2 +
            (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let m := lieDimSubgroup H hCl
          let I := Site4D Nc × CellNonTreeIdx
          let V₀ : Link4D Nc → G := fun _ ↦ 1
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V₀)) β a
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
          let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
          let E_link : ℝ := 2 * ε_link * L_free +
            a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
            2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_V : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail_m : ℝ :=
            (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
              Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2)
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
                Real.exp (-β * ∑ p : Plaquette4D Nf,
                  ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
              ∂(nonTreeHaar4D G Nc Nf)
          0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block V₀ ∧
          |-Real.log (I_block V / I_block V₀) -
              (β * S_W + (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            E_tot_V + E_tot_1 - Real.log (1 - δ_tail_m) := by
  intro F
  obtain ⟨C_J, hCJ_pos, hlog_J⟩ := haarExpJacobian_log_bound_of_simple L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ hβ ha hδ_nn hrad hδ_10 hδ_cov hrf_pos hrf_32 hrf_chart
    hθ0 hθ1 V hV hcov_const hsmall_tot htail_lt
  have hrf_10 : r_f ≤ 1 / 10 := by linarith
  exact covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich G F hNf hβ ha
    hδ_nn hrad hδ_10 hδ_cov hrf_pos hrf_32 hrf_chart hrf_10 le_rfl hCJ_pos.le hlog_J hθ0 hθ1
    hV hcov_const hsmall_tot htail_lt

end BIRT2

/-! ## Section 3 (`BIRT3`): Small-Link Spectral Sandwich & `CGDE4a` Linear Transport on `curvedQuadHessMat` -/

section BIRT3

private lemma frobNorm_rep_sub_one_mul_birt {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ (g * h) - 1) ≤
      frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := by
  have heq : F.rep.ρ (g * h) - 1 = (F.rep.ρ g - 1) * F.rep.ρ h + (F.rep.ρ h - 1) := by
    rw [F.rep.ρ_mul, sub_mul, one_mul]; abel
  rw [heq]
  have h1 := frobNorm_add_le ((F.rep.ρ g - 1) * F.rep.ρ h) (F.rep.ρ h - 1)
  have hu : F.rep.ρ h ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact F.rep.ρ_unitary h
  rw [frobNorm_unitary_mul_right _ ⟨F.rep.ρ h, hu⟩] at h1
  exact h1

private lemma frobNorm_rep_sub_one_inv_birt {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, ← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact F.rep.ρ_unitary g
  rw [← frobNorm_unitary_mul_left ⟨F.rep.ρ g, hu⟩ (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_conj_sub_self_birt {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M * F.rep.ρ g⁻¹ - M) ≤
      2 * frobNorm (F.rep.ρ g - 1) * frobNorm M := by
  have heq : F.rep.ρ g * M * F.rep.ρ g⁻¹ - M =
      (F.rep.ρ g - 1) * M * F.rep.ρ g⁻¹ + M * (F.rep.ρ g⁻¹ - 1) := by
    rw [sub_mul, sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [heq]
  have h1 := frobNorm_add_le ((F.rep.ρ g - 1) * M * F.rep.ρ g⁻¹) (M * (F.rep.ρ g⁻¹ - 1))
  have hu : F.rep.ρ g⁻¹ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact F.rep.ρ_unitary g⁻¹
  rw [frobNorm_unitary_mul_right _ ⟨F.rep.ρ g⁻¹, hu⟩] at h1
  have h2 := frobNorm_mul_le (F.rep.ρ g - 1) M
  have h3 := frobNorm_mul_le M (F.rep.ρ g⁻¹ - 1)
  rw [frobNorm_rep_sub_one_inv_birt] at h3
  linarith

private lemma frobNorm_adConj_sub_self_birt {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Y : F.lieAlg) :
    frobNorm ((faithfulAdjointConj F g Y).1 - Y.1) ≤
      2 * frobNorm (F.rep.ρ g - 1) * frobNorm Y.1 := by
  have hinv : (F.rep.ρ g)ᴴ = F.rep.ρ g⁻¹ := by
    calc (F.rep.ρ g)ᴴ = (F.rep.ρ g)ᴴ * (F.rep.ρ g * F.rep.ρ g⁻¹) := by
          rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one, Matrix.mul_one]
      _ = ((F.rep.ρ g)ᴴ * F.rep.ρ g) * F.rep.ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = F.rep.ρ g⁻¹ := by rw [F.rep.ρ_conjTranspose_mul, Matrix.one_mul]
  change frobNorm (F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ - Y.1) ≤ _
  rw [hinv]
  exact frobNorm_conj_sub_self_birt F g Y.1

/-- List-inductive transport perturbation bound for `signedStepsTransportList`:
    zero case splits, exact factor `2 * (δW + steps.length * ε)`. -/
private lemma frobNorm_signedStepsTransportList_sub_one_birt
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (steps : List (G × F.lieAlg × Bool)) (W : G) (δW : ℝ),
      0 ≤ δW →
      frobNorm (F.rep.ρ W - 1) ≤ δW →
      (∀ t ∈ steps, frobNorm (F.rep.ρ t.1 - 1) ≤ ε) →
      frobNorm ((signedStepsTransportList F W steps).sum.1 -
          (signedStepsTransportList F 1 (steps.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1) ≤
        2 * (δW + (steps.length : ℝ) * ε) * (steps.map fun t ↦ frobNorm t.2.1.1).sum
  | [], _, _, _, _, _ => by simp [signedStepsTransportList, frobNorm_zero]
  | (g, X, true) :: rest, W, δW, hδW, hW, hsteps => by
      have hg : frobNorm (F.rep.ρ g - 1) ≤ ε := hsteps (g, X, true) List.mem_cons_self
      have hrest : ∀ t ∈ rest, frobNorm (F.rep.ρ t.1 - 1) ≤ ε :=
        fun t ht ↦ hsteps t (List.mem_cons_of_mem _ ht)
      have hWg : frobNorm (F.rep.ρ (W * g) - 1) ≤ δW + ε :=
        (frobNorm_rep_sub_one_mul_birt F W g).trans (by linarith)
      have h1 : (faithfulAdjointConj F (1 * 1) X).1 = X.1 := by
        simp [faithfulAdjointConj, F.rep.ρ_one]
      have hhead : frobNorm ((faithfulAdjointConj F (W * g) X).1 -
          (faithfulAdjointConj F (1 * 1) X).1) ≤ 2 * (δW + ε) * frobNorm X.1 := by
        rw [h1]
        exact (frobNorm_adConj_sub_self_birt F (W * g) X).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWg (by norm_num))
            (frobNorm_nonneg _))
      have hih := frobNorm_signedStepsTransportList_sub_one_birt F hε rest (W * g) (δW + ε)
        (by linarith) hWg hrest
      simp only [List.map_cons, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
        List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      have h11 : ((1 : G) * 1) = 1 := mul_one 1
      rw [show (faithfulAdjointConj F (W * g) X).1 + (signedStepsTransportList F (W * g) rest).sum.1 -
          ((faithfulAdjointConj F (1 * 1) X).1 +
            (signedStepsTransportList F (1 * 1)
              (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1) =
          ((faithfulAdjointConj F (W * g) X).1 - (faithfulAdjointConj F (1 * 1) X).1) +
          ((signedStepsTransportList F (W * g) rest).sum.1 -
            (signedStepsTransportList F 1 (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1) by
        rw [h11]; abel]
      have htri := frobNorm_add_le
        ((faithfulAdjointConj F (W * g) X).1 - (faithfulAdjointConj F (1 * 1) X).1)
        ((signedStepsTransportList F (W * g) rest).sum.1 -
          (signedStepsTransportList F 1 (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1)
      have hlen_nn : 0 ≤ (rest.length : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
      have hX_nn : 0 ≤ frobNorm X.1 := frobNorm_nonneg _
      have hhead2 : 2 * (δW + ε) * frobNorm X.1 ≤
          2 * (δW + ((rest.length : ℝ) + 1) * ε) * frobNorm X.1 := by nlinarith
      have hih2 : 2 * (δW + ε + (rest.length : ℝ) * ε) *
          (rest.map fun t ↦ frobNorm t.2.1.1).sum =
          2 * (δW + ((rest.length : ℝ) + 1) * ε) *
          (rest.map fun t ↦ frobNorm t.2.1.1).sum := by ring
      linarith
  | (g, X, false) :: rest, W, δW, hδW, hW, hsteps => by
      have hg : frobNorm (F.rep.ρ g - 1) ≤ ε := hsteps (g, X, false) List.mem_cons_self
      have hrest : ∀ t ∈ rest, frobNorm (F.rep.ρ t.1 - 1) ≤ ε :=
        fun t ht ↦ hsteps t (List.mem_cons_of_mem _ ht)
      have hWg : frobNorm (F.rep.ρ (W * g⁻¹) - 1) ≤ δW + ε := by
        have h1 := frobNorm_rep_sub_one_mul_birt F W g⁻¹
        rw [frobNorm_rep_sub_one_inv_birt] at h1; linarith
      have h1 : (faithfulAdjointConj F (1 : G) (-X)).1 = (-X).1 := by
        simp [faithfulAdjointConj, F.rep.ρ_one]
      have hneg_norm : frobNorm (-X : F.lieAlg).1 = frobNorm X.1 := by
        change frobNorm (-X.1) = frobNorm X.1
        rw [show -X.1 = (-1 : ℝ) • X.1 by simp, frobNorm_smul]; norm_num
      have hhead : frobNorm ((faithfulAdjointConj F W (-X)).1 -
          (faithfulAdjointConj F (1 : G) (-X)).1) ≤ 2 * δW * frobNorm X.1 := by
        rw [h1]
        have h2 := frobNorm_adConj_sub_self_birt F W (-X)
        rw [hneg_norm] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
          (frobNorm_nonneg _))
      have hih := frobNorm_signedStepsTransportList_sub_one_birt F hε rest (W * g⁻¹) (δW + ε)
        (by linarith) hWg hrest
      simp only [List.map_cons, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
        List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      have h11 : ((1 : G) * (1 : G)⁻¹) = 1 := by simp
      rw [show (faithfulAdjointConj F W (-X)).1 + (signedStepsTransportList F (W * g⁻¹) rest).sum.1 -
          ((faithfulAdjointConj F 1 (-X)).1 +
            (signedStepsTransportList F (1 * 1⁻¹)
              (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1) =
          ((faithfulAdjointConj F W (-X)).1 - (faithfulAdjointConj F 1 (-X)).1) +
          ((signedStepsTransportList F (W * g⁻¹) rest).sum.1 -
            (signedStepsTransportList F 1 (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1) by
        rw [h11]; abel]
      have htri := frobNorm_add_le
        ((faithfulAdjointConj F W (-X)).1 - (faithfulAdjointConj F 1 (-X)).1)
        ((signedStepsTransportList F (W * g⁻¹) rest).sum.1 -
          (signedStepsTransportList F 1 (rest.map fun t ↦ ((1 : G), t.2.1, t.2.2))).sum.1)
      have hlen_nn : 0 ≤ ((rest.length : ℝ) + 1) * ε := mul_nonneg (by positivity) hε
      have hX_nn : 0 ≤ frobNorm X.1 := frobNorm_nonneg _
      have hhead2 : 2 * δW * frobNorm X.1 ≤
          2 * (δW + ((rest.length : ℝ) + 1) * ε) * frobNorm X.1 := by nlinarith
      have hih2 : 2 * (δW + ε + (rest.length : ℝ) * ε) *
          (rest.map fun t ↦ frobNorm t.2.1.1).sum =
          2 * (δW + ((rest.length : ℝ) + 1) * ε) *
          (rest.map fun t ↦ frobNorm t.2.1.1).sum := by ring
      linarith

private lemma shiftSite4D_blockSite4D_false_birt {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  funext μ
  by_cases h : μ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, h]

private lemma condStepSite_block_birt {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (b : Bool) (hξ : ξ α = false) :
    condStepSite (blockSite4D (Nf := Nf) x ξ) α b =
      blockSite4D (Nf := Nf) x (if b then Function.update ξ α true else ξ) := by
  cases b
  · simp [condStepSite]
  · simp [condStepSite, shiftSite4D_blockSite4D_false_birt x hξ]

private lemma frobNorm_abs_sub_le_birt {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  rw [abs_le]
  constructor
  · have h1 := frobNorm_add_le (B - A) A
    rw [sub_add_cancel, frobNorm_sub_rev] at h1; linarith
  · have h1 := frobNorm_add_le (A - B) B
    rw [sub_add_cancel] at h1; linarith

private lemma plaq_curl_diff_sum_le_birt
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (U : Link4D Nf → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε)
    (X_e : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    (∑ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2) ≤
      384 * ε ^ 2 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hpt : ∀ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2 ≤
        64 * ε ^ 2 *
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) := by
    intro p
    set y := p.1; set μ := p.2.1.1; set ν := p.2.1.2
    set u₁ := U (y, μ); set u₂ := U (shiftSite4D y μ, ν)
    set u₃ := U (shiftSite4D y ν, μ); set u₄ := U (y, ν)
    set A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X_e e)).1
    have hA_n : ∀ e, frobNorm (A e) = ‖X_e e‖ := fun e ↦ frobNorm_chartToLie H hCl (X_e e)
    set T₁ := F.rep.ρ u₁ * A (y, μ) * F.rep.ρ u₁⁻¹ - A (y, μ)
    set T₂ := F.rep.ρ (u₁ * u₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (u₁ * u₂)⁻¹ -
      A (shiftSite4D y μ, ν)
    set T₃ := F.rep.ρ (u₄ * u₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (u₄ * u₃)⁻¹ -
      A (shiftSite4D y ν, μ)
    set T₄ := F.rep.ρ u₄ * A (y, ν) * F.rep.ρ u₄⁻¹ - A (y, ν)
    have hdiff_eq : covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p =
        T₁ + T₂ - T₃ - T₄ := by
      unfold covPlaqCurl; dsimp only [T₁, T₂, T₃, T₄]
      simp only [mul_one, inv_one, F.rep.ρ_one, Matrix.one_mul]
      abel
    rw [hdiff_eq]
    have ht1 := frobNorm_sub_le (T₁ + T₂ - T₃) T₄
    have ht2 := frobNorm_sub_le (T₁ + T₂) T₃
    have ht3 := frobNorm_add_le T₁ T₂
    have hb1 : frobNorm T₁ ≤ 4 * ε * ‖X_e (y, μ)‖ := by
      have := frobNorm_conj_sub_self_birt F u₁ (A (y, μ))
      rw [hA_n] at this; nlinarith [hU (y, μ), norm_nonneg (X_e (y, μ))]
    have hb2 : frobNorm T₂ ≤ 4 * ε * ‖X_e (shiftSite4D y μ, ν)‖ := by
      have := frobNorm_conj_sub_self_birt F (u₁ * u₂) (A (shiftSite4D y μ, ν))
      have h12 := (frobNorm_rep_sub_one_mul_birt F u₁ u₂).trans
        (add_le_add (hU (y, μ)) (hU (shiftSite4D y μ, ν)))
      rw [hA_n] at this; nlinarith [norm_nonneg (X_e (shiftSite4D y μ, ν))]
    have hb3 : frobNorm T₃ ≤ 4 * ε * ‖X_e (shiftSite4D y ν, μ)‖ := by
      have := frobNorm_conj_sub_self_birt F (u₄ * u₃) (A (shiftSite4D y ν, μ))
      have h43 := (frobNorm_rep_sub_one_mul_birt F u₄ u₃).trans
        (add_le_add (hU (y, ν)) (hU (shiftSite4D y ν, μ)))
      rw [hA_n] at this; nlinarith [norm_nonneg (X_e (shiftSite4D y ν, μ))]
    have hb4 : frobNorm T₄ ≤ 4 * ε * ‖X_e (y, ν)‖ := by
      have := frobNorm_conj_sub_self_birt F u₄ (A (y, ν))
      rw [hA_n] at this; nlinarith [hU (y, ν), norm_nonneg (X_e (y, ν))]
    have hlin : frobNorm (T₁ + T₂ - T₃ - T₄) ≤ 4 * ε * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
        ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖) := by linarith
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hlin 2
    have hcs : ∀ a₁ a₂ a₃ a₄ : ℝ, (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) :=
      fun a₁ a₂ a₃ a₄ ↦ by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
          sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
    calc _ ≤ (4 * ε * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
          ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖)) ^ 2 := hsq
      _ = 16 * ε ^ 2 * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
          ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖) ^ 2 := by ring
      _ ≤ 16 * ε ^ 2 * (4 * (‖X_e (y, μ)‖ ^ 2 + ‖X_e (shiftSite4D y μ, ν)‖ ^ 2 +
          ‖X_e (shiftSite4D y ν, μ)‖ ^ 2 + ‖X_e (y, ν)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcs _ _ _ _) (by positivity)
      _ = _ := by ring
  have hshift_sum : ∀ (α β' : Fin 4),
      (∑ y : Site4D Nf, ‖X_e (shiftSite4D y α, β')‖ ^ 2) =
        ∑ y : Site4D Nf, ‖X_e (y, β')‖ ^ 2 := fun α β' ↦ by
    let e_sh : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun y ↦ shiftSite4D y α
        invFun := fun y ↦ Function.update y α (y α - 1)
        left_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h]
        right_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h] }
    exact Equiv.sum_comp e_sh (fun y ↦ ‖X_e (y, β')‖ ^ 2)
  have hsum_all : (∑ p : Plaquette4D Nf,
      (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
       ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2)) =
      6 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
    let Sdir : Fin 4 → ℝ := fun α ↦ ∑ y : Site4D Nf, ‖X_e (y, α)‖ ^ 2
    have hLHS : (∑ p : Plaquette4D Nf,
        (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
         ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2)) =
        ∑ pl : { q : Fin 4 × Fin 4 // q.1 < q.2 }, (2 * Sdir pl.1.1 + 2 * Sdir pl.1.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun pl _ ↦ ?_
      simp only [Finset.sum_add_distrib, hshift_sum]
      dsimp only [Sdir]; ring
    have hdir_sum : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) = ∑ α : Fin 4, Sdir α := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hLHS, hdir_sum]
    have hplanes : (∑ pl : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        (2 * Sdir pl.1.1 + 2 * Sdir pl.1.2)) =
        6 * (Sdir 0 + Sdir 1 + Sdir 2 + Sdir 3) := by
      have huniv : (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 }) =
          { ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
            ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩ } := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
        and_false, false_and]
      ring
    rw [hplanes, Fin.sum_univ_four]
  calc (∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2)
      ≤ ∑ p : Plaquette4D Nf, 64 * ε ^ 2 *
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
    _ = 64 * ε ^ 2 * (6 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2) := by
        rw [← Finset.mul_sum, hsum_all]
    _ = 384 * ε ^ 2 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by ring

private lemma stapled_mean_curl_diff_sum_le_birt
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε)
    (X_l : Link4D Nf → F.lieAlg) :
    (∑ ℓ : Link4D Nc,
      frobNorm ((covStapledMeanCurl F U X_l ℓ).1 -
        (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) ≤
      320000 * ε ^ 2 * ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by
  let B : Site4D Nc → ℝ := fun z ↦
    ∑ ζ : Fin 4 → Bool, ∑ α : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ^ 2
  have hB_sum : (∑ z : Site4D Nc, B z) = ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by
    have h1 : (∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2) =
        ∑ y : Site4D Nf, ∑ α : Fin 4, frobNorm (X_l (y, α)).1 ^ 2 := Fintype.sum_prod_type _
    rw [h1, ← Equiv.sum_comp (blockSiteEquiv hNf)
      (fun y : Site4D Nf ↦ ∑ α : Fin 4, frobNorm (X_l (y, α)).1 ^ 2), Fintype.sum_prod_type]
    rfl
  have hcell_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ≤ Real.sqrt (B z) := fun z ζ α ↦ by
    have h1 : frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ^ 2 ≤
        ∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2 :=
      Finset.single_le_sum
        (f := fun α' : Fin 4 ↦ frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    have h2 : (∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2) ≤ B z :=
      Finset.single_le_sum
        (f := fun ζ' : Fin 4 → Bool ↦
          ∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ', α')).1 ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ζ)
    exact Real.le_sqrt_of_sq_le (h1.trans h2)
  have hpath_le : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      η ∈ faceOffsets4D ℓ.2 →
      frobNorm ((covStapledPathCurl F U X_l ℓ η σ).1 -
        (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1) ≤
        20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) := by
    intro ℓ η σ hη
    have hstep_map_if : ∀ (s : Site4D Nf) (α : Fin 4) (b dir : Bool),
        ((1 : G),
          (if b then (U (s, α), X_l (s, α), dir) else ((1 : G), (0 : F.lieAlg), dir)).2.1,
          (if b then (U (s, α), X_l (s, α), dir) else ((1 : G), (0 : F.lieAlg), dir)).2.2) =
        if b then ((1 : G), X_l (s, α), dir) else ((1 : G), (0 : F.lieAlg), dir) :=
      fun _ _ b _ ↦ by cases b <;> rfl
    have hsteps_map : (stapledPathSteps F U X_l ℓ η σ).map (fun t ↦ ((1 : G), t.2.1, t.2.2)) =
        stapledPathSteps F (fun _ ↦ 1) X_l ℓ η σ := by
      unfold stapledPathSteps
      simp only [List.map_cons, List.map_nil, hstep_map_if]
    have hstep_U_if : ∀ (s : Site4D Nf) (α : Fin 4) (b dir : Bool),
        frobNorm (F.rep.ρ (if b then (U (s, α), X_l (s, α), dir)
          else ((1 : G), (0 : F.lieAlg), dir)).1 - 1) ≤ ε :=
      fun s α b _ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one, sub_self, frobNorm_zero]; exact hε
        · simp only [↓reduceIte]; exact hU (s, α)
    have hsteps_U : ∀ t ∈ stapledPathSteps F U X_l ℓ η σ, frobNorm (F.rep.ρ t.1 - 1) ≤ ε := by
      intro t ht
      unfold stapledPathSteps at ht; dsimp only at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
      · exact hU _
      · exact hU _
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
      · exact hstep_U_if _ _ _ _
    have hbd := frobNorm_signedStepsTransportList_sub_one_birt F hε
      (stapledPathSteps F U X_l ℓ η σ) 1 0 le_rfl
      (by rw [F.rep.ρ_one, sub_self, frobNorm_zero]) hsteps_U
    rw [hsteps_map] at hbd
    change frobNorm ((covStapledPathCurl F U X_l ℓ η σ).1 -
      (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1) ≤ _ at hbd
    have hlen : (stapledPathSteps F U X_l ℓ η σ).length = 10 := by
      unfold stapledPathSteps; rfl
    rw [hlen] at hbd
    have hfwd4 : ∀ (z : Site4D Nc),
        let s0 := dblSite4D (Nf := Nf) z
        let s1 := condStepSite s0 (σ 0) (η (σ 0))
        let s2 := condStepSite s1 (σ 1) (η (σ 1))
        let s3 := condStepSite s2 (σ 2) (η (σ 2))
        (∃ ζ0, s0 = blockSite4D (Nf := Nf) z ζ0) ∧
        (∃ ζ1, s1 = blockSite4D (Nf := Nf) z ζ1) ∧
        (∃ ζ2, s2 = blockSite4D (Nf := Nf) z ζ2) ∧
        (∃ ζ3, s3 = blockSite4D (Nf := Nf) z ζ3) := fun z ↦ by
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
        funext γ; simp [blockSite4D]
      have hσ01 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      have hσ02 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      have hσ12 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      let ζ1 : Fin 4 → Bool := if η (σ 0) then Function.update (fun _ ↦ false) (σ 0) true else fun _ ↦ false
      have h1 : condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)) =
          blockSite4D (Nf := Nf) z ζ1 := by
        rw [h0]; exact condStepSite_block_birt z _ (σ 0) (η (σ 0)) rfl
      have hζ1_1 : ζ1 (σ 1) = false := by
        dsimp only [ζ1]; split_ifs <;> simp [hσ01]
      let ζ2 : Fin 4 → Bool := if η (σ 1) then Function.update ζ1 (σ 1) true else ζ1
      have h2 : condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) =
          blockSite4D (Nf := Nf) z ζ2 := by
        rw [h1]; exact condStepSite_block_birt z ζ1 (σ 1) (η (σ 1)) hζ1_1
      have hζ2_2 : ζ2 (σ 2) = false := by
        dsimp only [ζ2, ζ1]; split_ifs <;> simp [hσ02, hσ12]
      let ζ3 : Fin 4 → Bool := if η (σ 2) then Function.update ζ2 (σ 2) true else ζ2
      have h3 : condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) = blockSite4D (Nf := Nf) z ζ3 := by
        rw [h2]; exact condStepSite_block_birt z ζ2 (σ 2) (η (σ 2)) hζ2_2
      exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
    obtain ⟨⟨ζy0, hy0⟩, ⟨ζy1, hy1⟩, ⟨ζy2, hy2⟩, ⟨ζy3, hy3⟩⟩ := hfwd4 ℓ.1
    obtain ⟨⟨ζz0, hz0⟩, ⟨ζz1, hz1⟩, ⟨ζz2, hz2⟩, ⟨ζz3, hz3⟩⟩ := hfwd4 (shiftSite4D ℓ.1 ℓ.2)
    have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hb1 : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
        blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true) :=
      shiftSite4D_blockSite4D_false_birt ℓ.1 hη_false
    have hcond_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
        frobNorm ((if b then (U (blockSite4D (Nf := Nf) z ζ, α),
          X_l (blockSite4D (Nf := Nf) z ζ, α), true) else (1, 0, true)).2.1).1 ≤
          Real.sqrt (B z) := fun z ζ α b ↦ by
      cases b
      · simp [frobNorm_zero, Real.sqrt_nonneg]
      · simpa using hcell_le z ζ α
    have hcond_b_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
        frobNorm ((if b then (U (blockSite4D (Nf := Nf) z ζ, α),
          X_l (blockSite4D (Nf := Nf) z ζ, α), false) else (1, 0, false)).2.1).1 ≤
          Real.sqrt (B z) := fun z ζ α b ↦ by
      cases b
      · simp [frobNorm_zero, Real.sqrt_nonneg]
      · simpa using hcell_le z ζ α
    have hsum10 : ((stapledPathSteps F U X_l ℓ η σ).map fun t ↦ frobNorm t.2.1.1).sum ≤
        6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)) := by
      unfold stapledPathSteps; dsimp only
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 := hcond_le ℓ.1 ζy0 (σ 0) (η (σ 0)); rw [← hy0] at h0
      have h1 := hcond_le ℓ.1 ζy1 (σ 1) (η (σ 1)); rw [← hy1] at h1
      have h2 := hcond_le ℓ.1 ζy2 (σ 2) (η (σ 2)); rw [← hy2] at h2
      have h3 := hcond_le ℓ.1 ζy3 (σ 3) (η (σ 3)); rw [← hy3] at h3
      have h4 := hcell_le ℓ.1 η ℓ.2
      have h5 := hcell_le ℓ.1 (Function.update η ℓ.2 true) ℓ.2; rw [← hb1] at h5
      have h6 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz3 (σ 3) (η (σ 3)); rw [← hz3] at h6
      have h7 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz2 (σ 2) (η (σ 2)); rw [← hz2] at h7
      have h8 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz1 (σ 1) (η (σ 1)); rw [← hz1] at h8
      have h9 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz0 (σ 0) (η (σ 0)); rw [← hz0] at h9
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    have h20 : 2 * (0 + (10 : ℝ) * ε) = 20 * ε := by ring
    rw [Nat.cast_ofNat, h20] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hsum10 (by positivity))
  have hmean_sq : ∀ ℓ : Link4D Nc,
      frobNorm ((covStapledMeanCurl F U X_l ℓ).1 -
        (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2 ≤
        40000 * ε ^ 2 * (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
    have hcard_f : (faceOffsets4D ℓ.2).card = 8 := by
      generalize ℓ.2 = μ; fin_cases μ <;> decide
    have hcard_p : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by decide
    have hdiff_eq : (covStapledMeanCurl F U X_l ℓ).1 -
        (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1 =
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 -
            (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1) := by
      unfold covStapledMeanCurl
      simp only [Submodule.coe_smul, Submodule.coe_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_eq, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    have hsum_le : frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 -
            (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1)) ≤
        192 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) := by
      have h1 := frobNorm_sum_le (faceOffsets4D ℓ.2) (fun η ↦ ∑ σ : Equiv.Perm (Fin 4),
        ((covStapledPathCurl F U X_l ℓ η σ).1 -
          (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1))
      have h2 : (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 -
            (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1))) ≤
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) :=
        Finset.sum_le_sum fun η hη ↦
          (frobNorm_sum_le Finset.univ _).trans
            (Finset.sum_le_sum fun σ _ ↦ hpath_le ℓ η σ hη)
      simp only [Finset.sum_const, hcard_p, hcard_f, nsmul_eq_mul, Nat.cast_ofNat] at h2
      calc frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((covStapledPathCurl F U X_l ℓ η σ).1 -
                (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1))
          ≤ 8 * (24 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))))) :=
            h1.trans h2
        _ = 192 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) := by ring
    have hlin : (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 -
            (covStapledPathCurl F (fun _ ↦ 1) X_l ℓ η σ).1)) ≤
        20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) := by
      linarith only [hsum_le]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (frobNorm_nonneg _)) hlin 2
    have hB1 : 0 ≤ B ℓ.1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB2 : 0 ≤ B (shiftSite4D ℓ.1 ℓ.2) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) ^ 2 ≤
        100 * (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2)) := by
      have h1 : (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) ^ 2 ≤
          (36 + 16) * (Real.sqrt (B ℓ.1) ^ 2 + Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)) ^ 2) := by
        nlinarith [sq_nonneg (4 * Real.sqrt (B ℓ.1) - 6 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))]
      rw [Real.sq_sqrt hB1, Real.sq_sqrt hB2] at h1
      linarith
    calc _ ≤ (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) ^ 2 := hsq
      _ = 400 * ε ^ 2 * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) ^ 2 := by ring
      _ ≤ 400 * ε ^ 2 * (100 * (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  have hshift_B : ∀ α : Fin 4, (∑ z : Site4D Nc, B (shiftSite4D z α)) = ∑ z : Site4D Nc, B z :=
    fun α ↦ by
      let e_sh : Site4D Nc ≃ Site4D Nc :=
        { toFun := fun z ↦ shiftSite4D z α
          invFun := fun z ↦ Function.update z α (z α - 1)
          left_inv := fun z ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h]
          right_inv := fun z ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h] }
      exact Equiv.sum_comp e_sh B
  calc (∑ ℓ : Link4D Nc, frobNorm ((covStapledMeanCurl F U X_l ℓ).1 -
          (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2)
      ≤ ∑ ℓ : Link4D Nc, 40000 * ε ^ 2 * (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hmean_sq ℓ
    _ = 40000 * ε ^ 2 * (∑ ℓ : Link4D Nc, (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2))) := by
        rw [Finset.mul_sum]
    _ = 40000 * ε ^ 2 * (8 * ∑ z : Site4D Nc, B z) := by
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.sum_add_distrib, hshift_B]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 320000 * ε ^ 2 * ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by rw [hB_sum]; ring

/-- **`BIRT3a` (`curvedQuadHessMat_smallLink_spectral_sandwich`):**
    Exact `Nc`-independent quadratic-form perturbation bound between `curvedQuadHessMat F hNf U β a`
    and `curvedQuadHessMat F hNf (fun _ ↦ 1) β a`: whenever `∀ e, frobNorm (ρ (U e) - 1) ≤ ε`,
    `|√(xᵀ H_U x) - √(xᵀ H_1 x)| ≤ η₀ * √(xᵀ H_1 x)` with `η₀ = √((384 β + 320000 a) ε² / c₁)`. -/
theorem curvedQuadHessMat_smallLink_spectral_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) {β a ε : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε) :
    let H_U := curvedQuadHessMat F hNf U β a
    let H_1 := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let c₁ : ℝ := min (β / 46208) (a / 32) + F.c_R / 12
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₁)
    0 < c₁ ∧
    (∀ x, |Real.sqrt (dotProduct x (H_U.mulVec x)) - Real.sqrt (dotProduct x (H_1.mulVec x))| ≤
      η₀ * Real.sqrt (dotProduct x (H_1.mulVec x))) ∧
    (∀ x, dotProduct x (H_U.mulVec x) ≤ (1 + η₀) ^ 2 * dotProduct x (H_1.mulVec x)) ∧
    (η₀ ≤ 1 → ∀ x, (1 - η₀) ^ 2 * dotProduct x (H_1.mulVec x) ≤ dotProduct x (H_U.mulVec x)) := by
  intro H_U H_1 c₁ η₀
  have hcR := F.hc_R_pos
  have hc₁ : 0 < c₁ := add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hsqrt_diff : ∀ x,
      |Real.sqrt (dotProduct x (H_U.mulVec x)) - Real.sqrt (dotProduct x (H_1.mulVec x))| ≤
        η₀ * Real.sqrt (dotProduct x (H_1.mulVec x)) := by
    intro x
    obtain ⟨_, hquadU, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
    obtain ⟨_, hquad1, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf (fun _ ↦ (1 : G)) hβ.le ha.le
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let ξ_x : I → EuclideanSpace ℝ (Fin m) := fun i ↦
      WithLp.toLp 2 (fun c ↦ x (coordIdxEquiv_birt I m (i, c)))
    have hfluct_id : fluctToCoord_birt I m ξ_x = x := by
      funext k; dsimp only [fluctToCoord_birt, ξ_x]
      have hp : (((coordIdxEquiv_birt I m).symm k).1, ((coordIdxEquiv_birt I m).symm k).2) =
          (coordIdxEquiv_birt I m).symm k := Prod.mk.eta
      rw [hp, (coordIdxEquiv_birt I m).apply_symm_apply]
    have hsum_ξx : (∑ i : I, ‖ξ_x i‖ ^ 2) = ∑ k, x k ^ 2 := by
      have h1 : ∀ i : I, ‖ξ_x i‖ ^ 2 = ∑ c : Fin m, x (coordIdxEquiv_birt I m (i, c)) ^ 2 :=
        fun i ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [ξ_x]; rw [Real.norm_eq_abs, sq_abs]
      simp_rw [h1]; rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp (coordIdxEquiv_birt I m) (fun k ↦ x k ^ 2)
    have hqU' : dotProduct x (H_U.mulVec x) =
        β * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U
          (extendTreeZero (fun w ↦ ξ_x ((nonTreeCellEquiv hNf).symm w))) p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ_x i))) ℓ).1 ^ 2) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) := by
      have h := hquadU ξ_x
      change (1 / 2 : ℝ) * dotProduct (fluctToCoord_birt I m ξ_x) (H_U.mulVec (fluctToCoord_birt I m ξ_x)) = _ at h
      rw [hfluct_id] at h; linarith
    have hq1' : dotProduct x (H_1.mulVec x) =
        β * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F (fun _ ↦ 1)
          (extendTreeZero (fun w ↦ ξ_x ((nonTreeCellEquiv hNf).symm w))) p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F (fun _ ↦ 1)
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ_x i))) ℓ).1 ^ 2) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) := by
      have h := hquad1 ξ_x
      change (1 / 2 : ℝ) * dotProduct (fluctToCoord_birt I m ξ_x) (H_1.mulVec (fluctToCoord_birt I m ξ_x)) = _ at h
      rw [hfluct_id] at h; linarith
    set X_e := extendTreeZero (fun w ↦ ξ_x ((nonTreeCellEquiv hNf).symm w))
    set X_l := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ_x i))
    have hsum_Xe : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) = ∑ k, x k ^ 2 := by
      dsimp only [X_e]
      rw [sum_norm_sq_extendTreeZero, Equiv.sum_comp (nonTreeCellEquiv hNf).symm (fun i ↦ ‖ξ_x i‖ ^ 2),
        hsum_ξx]
    have hsum_Xl : (∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2) = ∑ k, x k ^ 2 := by
      have hpt : ∀ e : Link4D Nf, frobNorm (X_l e).1 = ‖X_e e‖ := fun e ↦ by
        dsimp only [X_l, X_e, treeZeroLieEmbed, extendTreeZero]
        split_ifs with he
        · simp [frobNorm_zero]
        · exact frobNorm_chartToLie H hCl _
      simp_rw [hpt]; exact hsum_Xe
    have hplaq_diff : (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2) ≤
        384 * ε ^ 2 * ∑ k, x k ^ 2 := by
      rw [← hsum_Xe]; exact plaq_curl_diff_sum_le_birt F U hε hU X_e
    have hstap_diff : (∑ ℓ : Link4D Nc,
        frobNorm ((covStapledMeanCurl F U X_l ℓ).1 -
          (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) ≤
        320000 * ε ^ 2 * ∑ k, x k ^ 2 := by
      rw [← hsum_Xl]; exact stapled_mean_curl_diff_sum_le_birt F hNf U hε hU X_l
    -- `L²` triangle inequality on `(√β covPlaqCurl, √a covStapledMeanCurl, √(c_R/12) ξ)`:
    have hdiff_tot : (β * ∑ p : Plaquette4D Nf,
          (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) ^ 2) +
        (a * ∑ ℓ : Link4D Nc,
          (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
            frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) ≤
        (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 := by
      have hp1 : (∑ p : Plaquette4D Nf,
          (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) ^ 2) ≤
          ∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ by
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (frobNorm_abs_sub_le_birt (covPlaqCurl F U X_e p) (covPlaqCurl F (fun _ ↦ 1) X_e p)) 2
          rwa [sq_abs] at hsq
      have hs1 : (∑ ℓ : Link4D Nc,
          (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
            frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) ≤
          ∑ ℓ : Link4D Nc,
            frobNorm ((covStapledMeanCurl F U X_l ℓ).1 -
              (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ by
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (frobNorm_abs_sub_le_birt (covStapledMeanCurl F U X_l ℓ).1
              (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) 2
          rwa [sq_abs] at hsq
      have h1 := mul_le_mul_of_nonneg_left (hp1.trans hplaq_diff) hβ.le
      have h2 := mul_le_mul_of_nonneg_left (hs1.trans hstap_diff) ha.le
      linarith only [h1, h2]
    -- Reverse triangle inequality in `L²`: `(√(∑ u²) - √(∑ v²))² ≤ ∑ (u - v)²`.
    set SU := dotProduct x (H_U.mulVec x)
    set S1 := dotProduct x (H_1.mulVec x)
    have hSU_nn : 0 ≤ SU := by
      rw [hqU']
      exact add_nonneg (add_nonneg (mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hS1_ge : c₁ * (∑ k, x k ^ 2) ≤ S1 := curvedQuadHessMat_one_coercive F hNf hβ ha x
    have hS1_nn : 0 ≤ S1 := le_trans (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hS1_ge
    -- Cauchy–Schwarz on the sum of cross terms gives `√SU * √S1 ≥ β ∑ u_p v_p + a ∑ u_ℓ v_ℓ + (c_R/12) ∑ ‖ξ‖²`.
    have hcross : (β * ∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) +
        (a * ∑ ℓ : Link4D Nc,
          frobNorm (covStapledMeanCurl F U X_l ℓ).1 *
            frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) ≤ Real.sqrt SU * Real.sqrt S1 := by
      have hcs_fin : ∀ {α : Type} (s : Finset α) (u v : α → ℝ),
          (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) :=
        fun s u v ↦ by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq s u v
          have h2 : 0 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) :=
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le h1
      have hp_cs := hcs_fin Finset.univ
        (fun p : Plaquette4D Nf ↦ Real.sqrt β * frobNorm (covPlaqCurl F U X_e p))
        (fun p : Plaquette4D Nf ↦ Real.sqrt β * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p))
      have hs_cs := hcs_fin Finset.univ
        (fun ℓ : Link4D Nc ↦ Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1)
        (fun ℓ : Link4D Nc ↦ Real.sqrt a * frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1)
      set P_U := β * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2
      set P_1 := β * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2
      set W_U := a * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2
      set W_1 := a * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1 ^ 2
      set D_0 := F.c_R / 12 * ∑ i : I, ‖ξ_x i‖ ^ 2
      have hp_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F U X_e p)) *
          (Real.sqrt β * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p))) =
          β * ∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]
      have hpU_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F U X_e p)) ^ 2) = P_U := by
        dsimp only [P_U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hβ.le]
      have hp1_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) ^ 2) = P_1 := by
        dsimp only [P_1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hβ.le]
      have hs_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1) *
          (Real.sqrt a * frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1)) =
          a * ∑ ℓ : Link4D Nc,
            frobNorm (covStapledMeanCurl F U X_l ℓ).1 *
              frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt ha.le]
      have hsU_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1) ^ 2) = W_U := by
        dsimp only [W_U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha.le]
      have hs1_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) = W_1 := by
        dsimp only [W_1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha.le]
      rw [hp_eq, hpU_eq, hp1_eq] at hp_cs
      rw [hs_eq, hsU_eq, hs1_eq] at hs_cs
      have hPU_nn : 0 ≤ P_U := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hP1_nn : 0 ≤ P_1 := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hWU_nn : 0 ≤ W_U := mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hW1_nn : 0 ≤ W_1 := mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hD0_nn : 0 ≤ D_0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h3cs : Real.sqrt P_U * Real.sqrt P_1 + Real.sqrt W_U * Real.sqrt W_1 + D_0 ≤
          Real.sqrt (P_U + W_U + D_0) * Real.sqrt (P_1 + W_1 + D_0) := by
        set rPU := Real.sqrt P_U; set rP1 := Real.sqrt P_1
        set rWU := Real.sqrt W_U; set rW1 := Real.sqrt W_1
        set rD := Real.sqrt D_0
        have hPU : rPU ^ 2 = P_U := Real.sq_sqrt hPU_nn
        have hP1 : rP1 ^ 2 = P_1 := Real.sq_sqrt hP1_nn
        have hWU : rWU ^ 2 = W_U := Real.sq_sqrt hWU_nn
        have hW1 : rW1 ^ 2 = W_1 := Real.sq_sqrt hW1_nn
        have hD : rD ^ 2 = D_0 := Real.sq_sqrt hD0_nn
        have hident : (P_U + W_U + D_0) * (P_1 + W_1 + D_0) -
            (rPU * rP1 + rWU * rW1 + D_0) ^ 2 =
            (rPU * rW1 - rWU * rP1) ^ 2 + (rPU * rD - rD * rP1) ^ 2 +
            (rWU * rD - rD * rW1) ^ 2 := by
          rw [← hPU, ← hP1, ← hWU, ← hW1, ← hD]; ring
        have hnn : 0 ≤ (rPU * rW1 - rWU * rP1) ^ 2 + (rPU * rD - rD * rP1) ^ 2 +
            (rWU * rD - rD * rW1) ^ 2 :=
          add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        have hsq : (rPU * rP1 + rWU * rW1 + D_0) ^ 2 ≤ (P_U + W_U + D_0) * (P_1 + W_1 + D_0) := by
          linarith only [hident, hnn]
        rw [← Real.sqrt_mul (add_nonneg (add_nonneg hPU_nn hWU_nn) hD0_nn)]
        exact Real.le_sqrt_of_sq_le hsq
      have hSU_eq : SU = P_U + W_U + D_0 := hqU'
      have hS1_eq : S1 = P_1 + W_1 + D_0 := hq1'
      rw [hSU_eq, hS1_eq]
      exact (add_le_add (add_le_add hp_cs hs_cs) (le_refl D_0)).trans h3cs
    have hsq_rt : (Real.sqrt SU - Real.sqrt S1) ^ 2 ≤ (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 := by
      have hexp_d : (β * ∑ p : Plaquette4D Nf,
            (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) ^ 2) +
          (a * ∑ ℓ : Link4D Nc,
            (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
              frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) =
          SU + S1 - 2 * ((β * ∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) +
          (a * ∑ ℓ : Link4D Nc,
            frobNorm (covStapledMeanCurl F U X_l ℓ).1 *
              frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) +
          F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2)) := by
        rw [hqU', hq1']
        have hp_exp : (∑ p : Plaquette4D Nf,
            (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p)) ^ 2) =
            (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2) +
            (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p) ^ 2) -
            2 * ∑ p : Plaquette4D Nf,
              frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F (fun _ ↦ 1) X_e p) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        have hs_exp : (∑ ℓ : Link4D Nc,
            (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
              frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1) ^ 2) =
            (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2) +
            (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1 ^ 2) -
            2 * ∑ ℓ : Link4D Nc,
              frobNorm (covStapledMeanCurl F U X_l ℓ).1 *
                frobNorm (covStapledMeanCurl F (fun _ ↦ 1) X_l ℓ).1 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
        rw [hp_exp, hs_exp]; ring
      have hsq_id : (Real.sqrt SU - Real.sqrt S1) ^ 2 = SU + S1 - 2 * (Real.sqrt SU * Real.sqrt S1) := by
        rw [sub_sq, Real.sq_sqrt hSU_nn, Real.sq_sqrt hS1_nn]; ring
      linarith only [hsq_id, hexp_d, hcross, hdiff_tot]
    have hbound_S1 : (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 ≤ η₀ ^ 2 * S1 := by
      have hdiv : ((384 * β + 320000 * a) * ε ^ 2) / c₁ ≥ 0 := by positivity
      rw [show η₀ ^ 2 = ((384 * β + 320000 * a) * ε ^ 2) / c₁ from Real.sq_sqrt hdiv]
      have h1 : (∑ k, x k ^ 2) ≤ S1 / c₁ := (le_div_iff₀ hc₁).mpr (by linarith only [hS1_ge])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (384 * β + 320000 * a) * ε ^ 2)
      have heq : ((384 * β + 320000 * a) * ε ^ 2) * (S1 / c₁) =
          (((384 * β + 320000 * a) * ε ^ 2) / c₁) * S1 := by ring
      linarith only [h2, heq]
    have hsq2 : |Real.sqrt SU - Real.sqrt S1| ^ 2 ≤ (η₀ * Real.sqrt S1) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hS1_nn]; exact hsq_rt.trans hbound_S1
    have hη_nn : 0 ≤ η₀ := Real.sqrt_nonneg _
    have habs_le := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg hη_nn (Real.sqrt_nonneg S1))] at habs_le
  refine ⟨hc₁, hsqrt_diff, fun x ↦ ?_, fun hη1 x ↦ ?_⟩
  · have h1 := (abs_le.mp (hsqrt_diff x)).2
    have h2 : Real.sqrt (dotProduct x (H_U.mulVec x)) ≤
        (1 + η₀) * Real.sqrt (dotProduct x (H_1.mulVec x)) := by linarith
    have hS1_nn : 0 ≤ dotProduct x (H_1.mulVec x) :=
      le_trans (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (curvedQuadHessMat_one_coercive F hNf hβ ha x)
    have hSU_nn : 0 ≤ dotProduct x (H_U.mulVec x) := by
      obtain ⟨_, _, hco0⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
      exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco0 x)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hSU_nn, mul_pow, Real.sq_sqrt hS1_nn] at hsq
    exact hsq
  · have h1 := (abs_le.mp (hsqrt_diff x)).1
    have h2 : (1 - η₀) * Real.sqrt (dotProduct x (H_1.mulVec x)) ≤
        Real.sqrt (dotProduct x (H_U.mulVec x)) := by linarith
    have hS1_nn : 0 ≤ dotProduct x (H_1.mulVec x) :=
      le_trans (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (curvedQuadHessMat_one_coercive F hNf hβ ha x)
    have hSU_nn : 0 ≤ dotProduct x (H_U.mulVec x) := by
      obtain ⟨_, _, hco0⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
      exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco0 x)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h2 2
    rw [Real.sq_sqrt hSU_nn, mul_pow, Real.sq_sqrt hS1_nn] at hsq
    exact hsq

/-- **`BIRT3b` (`curvedQuadHessMat_smallLink_linearTransport_detRatio`):**
    Directly instantiates `CGDE4a` (`posDef_linearTransport_half_thirdOrder_bound`) on
    `H_0 = curvedQuadHessMat F hNf 1 β a` and `H = curvedQuadHessMat F hNf U β a` whenever
    `η₀ ≤ 1 / 4` (`(384 β + 320000 a) ε² ≤ c₁ / 16`): proves the exact `(1/2, 5/2)` spectral box
    and delivers the `O(Tr(Y⁴))` linear-transport determinant-ratio bound directly on the block
    Hessian! -/
theorem curvedQuadHessMat_smallLink_linearTransport_detRatio
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) {β a ε : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε)
    (hsmall : (384 * β + 320000 * a) * ε ^ 2 ≤ (min (β / 46208) (a / 32) + F.c_R / 12) / 16) :
    let H₀ := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let H := curvedQuadHessMat F hNf U β a
    let Y := H₀⁻¹ * (H - H₀)
    let M_half := 1 - (1 / 2 : ℝ) • Y
    0 < M_half.det ∧
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      -Real.log M_half.det +
        (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace ∧
    (-Real.log M_half.det +
      (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace) -
      (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      (3 / 4 : ℝ) * (Y ^ 4).trace := by
  intro H₀ H Y M_half
  obtain ⟨hc₁, _, hup, hlo⟩ :=
    curvedQuadHessMat_smallLink_spectral_sandwich F hNf U hβ ha hε hU
  set c₁ : ℝ := min (β / 46208) (a / 32) + F.c_R / 12
  set η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₁)
  have hη_le : η₀ ≤ 1 / 4 := by
    dsimp only [η₀]
    have hdiv : ((384 * β + 320000 * a) * ε ^ 2) / c₁ ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hc₁]; linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  have hH₀_symm : H₀.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have hH_symm : H.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have hH₀_co : ∀ x, c₁ * (∑ k, x k ^ 2) ≤ dotProduct x (H₀.mulVec x) :=
    curvedQuadHessMat_one_coercive F hNf hβ ha
  have hH_co : ∀ x, ((9 / 16 : ℝ) * c₁) * (∑ k, x k ^ 2) ≤ dotProduct x (H.mulVec x) := fun x ↦ by
    have h1 := hlo (by linarith) x
    have h2 : (9 / 16 : ℝ) ≤ (1 - η₀) ^ 2 := by nlinarith
    have hS1_nn : 0 ≤ dotProduct x (H₀.mulVec x) :=
      le_trans (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hH₀_co x)
    calc ((9 / 16 : ℝ) * c₁) * (∑ k, x k ^ 2)
        = (9 / 16 : ℝ) * (c₁ * ∑ k, x k ^ 2) := by ring
      _ ≤ (9 / 16 : ℝ) * dotProduct x (H₀.mulVec x) :=
          mul_le_mul_of_nonneg_left (hH₀_co x) (by norm_num)
      _ ≤ (1 - η₀) ^ 2 * dotProduct x (H₀.mulVec x) := mul_le_mul_of_nonneg_right h2 hS1_nn
      _ ≤ dotProduct x (H.mulVec x) := h1
  have hH_lt3 : ∀ x, x ≠ 0 → dotProduct x (H.mulVec x) < 3 * dotProduct x (H₀.mulVec x) := by
    intro x hx
    have hsum_pos : 0 < ∑ k, x k ^ 2 := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, x k₀ ≠ 0 := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
    have hS1_pos : 0 < dotProduct x (H₀.mulVec x) := lt_of_lt_of_le (mul_pos hc₁ hsum_pos) (hH₀_co x)
    have h1 := hup x
    have h2 : (1 + η₀) ^ 2 < 3 := by nlinarith [Real.sqrt_nonneg (((384 * β + 320000 * a) * ε ^ 2) / c₁)]
    nlinarith
  have hbox : ∀ x, (1 / 2 : ℝ) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x) ∧
      dotProduct x (H.mulVec x) ≤ (5 / 2 : ℝ) * dotProduct x (H₀.mulVec x) := fun x ↦ by
    have hS1_nn : 0 ≤ dotProduct x (H₀.mulVec x) :=
      le_trans (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hH₀_co x)
    have h1 := hlo (by linarith) x
    have h2 := hup x
    have h3 : (1 / 2 : ℝ) ≤ (1 - η₀) ^ 2 := by nlinarith
    have h4 : (1 + η₀) ^ 2 ≤ (5 / 2 : ℝ) := by
      nlinarith [Real.sqrt_nonneg (((384 * β + 320000 * a) * ε ^ 2) / c₁)]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hdet, hle1, hle2⟩ := posDef_linearTransport_half_thirdOrder_bound H₀ H hH₀_symm hH_symm
    hc₁ (by positivity) hH₀_co hH_co hH_lt3
  exact ⟨hdet, hle1, hle2 hbox⟩

end BIRT3

/-! ## Section 4 (`BIRT4`): Full Non-Tree Integral vs. Chart-Restricted Integral Complement Control -/

section BIRT4

/-- **`BIRT4a` (`fullBlockIntegral_log_ratio_of_smallChart_and_complement`):**
    Exact two-sided log-ratio bridge between the full non-tree Haar integral `I_full = I_small + I_comp`
    and the chart-restricted block integral `I_small` at `V` and `V₀`:
    `|log(I_full_V / I_full_1) - log(I_small_V / I_small_1)| ≤ max (I_comp_V / I_small_V) (I_comp_1 / I_small_1)`. -/
theorem fullBlockIntegral_log_ratio_of_smallChart_and_complement
    {I_small_V I_comp_V I_small_1 I_comp_1 : ℝ}
    (hSV : 0 < I_small_V) (hCV : 0 ≤ I_comp_V)
    (hS1 : 0 < I_small_1) (hC1 : 0 ≤ I_comp_1) :
    let I_full_V := I_small_V + I_comp_V
    let I_full_1 := I_small_1 + I_comp_1
    0 < I_full_V ∧ 0 < I_full_1 ∧
    0 ≤ Real.log (I_full_V / I_small_V) ∧
    Real.log (I_full_V / I_small_V) ≤ I_comp_V / I_small_V ∧
    |Real.log (I_full_V / I_full_1) - Real.log (I_small_V / I_small_1)| ≤
      max (I_comp_V / I_small_V) (I_comp_1 / I_small_1) := by
  intro I_full_V I_full_1
  have hFV : 0 < I_full_V := by linarith
  have hF1 : 0 < I_full_1 := by linarith
  have hlog_step : ∀ {s c : ℝ}, 0 < s → 0 ≤ c →
      0 ≤ Real.log ((s + c) / s) ∧ Real.log ((s + c) / s) ≤ c / s := fun {s c} hs hc ↦ by
    have hrat : (s + c) / s = 1 + c / s := by field_simp [hs.ne']
    rw [hrat]
    refine ⟨Real.log_nonneg (by linarith [div_nonneg hc hs.le]), ?_⟩
    linarith [Real.log_le_sub_one_of_pos (by linarith [div_nonneg hc hs.le] : (0 : ℝ) < 1 + c / s)]
  obtain ⟨hV0, hV1⟩ := hlog_step hSV hCV
  obtain ⟨h10, h11⟩ := hlog_step hS1 hC1
  have hdiff : Real.log (I_full_V / I_full_1) - Real.log (I_small_V / I_small_1) =
      Real.log (I_full_V / I_small_V) - Real.log (I_full_1 / I_small_1) := by
    rw [Real.log_div hFV.ne' hF1.ne', Real.log_div hSV.ne' hS1.ne',
      Real.log_div hFV.ne' hSV.ne', Real.log_div hF1.ne' hS1.ne']
    ring
  refine ⟨hFV, hF1, hV0, hV1, ?_⟩
  rw [hdiff, abs_le]
  constructor
  · linarith [le_max_right (I_comp_V / I_small_V) (I_comp_1 / I_small_1)]
  · linarith [le_max_left (I_comp_V / I_small_V) (I_comp_1 / I_small_1)]

/-- **`BIRT4b` (`fullBlockIntegral_complement_ratio_of_action_gap`):**
    Turns any pointwise Boltzmann action gap `exp(-S_eff(W)) ≤ M_out` on `S_covᶜ` together with a
    lower bound `m_in ≤ I_small` into the exact full-integral decomposition
    `∫_{univ} f = I_small + I_comp` with `I_comp / I_small ≤ M_out * (μ S_covᶜ) / m_in`. -/
theorem fullBlockIntegral_complement_ratio_of_action_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω)
    {m_in M_out : ℝ} (hm_pos : 0 < m_in) (hM_nn : 0 ≤ M_out)
    (hin : m_in ≤ ∫ ω in S, f ω ∂μ)
    (hout : ∀ ω ∈ Sᶜ, f ω ≤ M_out) :
    (∫ ω, f ω ∂μ) = (∫ ω in S, f ω ∂μ) + (∫ ω in Sᶜ, f ω ∂μ) ∧
    0 ≤ (∫ ω in Sᶜ, f ω ∂μ) ∧
    (∫ ω in Sᶜ, f ω ∂μ) / (∫ ω in S, f ω ∂μ) ≤ M_out * (μ Sᶜ).toReal / m_in := by
  have hadd := MeasureTheory.integral_add_compl hS hf_int
  have hcomp_nn : 0 ≤ ∫ ω in Sᶜ, f ω ∂μ :=
    MeasureTheory.setIntegral_nonneg hS.compl fun ω _ ↦ hf_nn ω
  have hcomp_le : (∫ ω in Sᶜ, f ω ∂μ) ≤ M_out * (μ Sᶜ).toReal := by
    have hconst : IntegrableOn (fun _ : Ω ↦ M_out) Sᶜ μ := integrableOn_const (measure_ne_top μ Sᶜ)
    have h1 := setIntegral_mono_on hf_int.integrableOn hconst hS.compl hout
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  refine ⟨hadd.symm, hcomp_nn, ?_⟩
  exact div_le_div₀ (mul_nonneg hM_nn ENNReal.toReal_nonneg) hcomp_le hm_pos hin

end BIRT4

end

end Aperanton.BlockIntegralRankMTailAndLinearTransport4D
