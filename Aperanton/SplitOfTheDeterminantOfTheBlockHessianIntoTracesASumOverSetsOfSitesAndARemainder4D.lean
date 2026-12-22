/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
import Aperanton.TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D

/-!
# The split of the determinant of the block Hessian: traces, a sum over sets of sites, a remainder

The Gaussian part of the block integral at a coarse field `V` carries the factor
`(√(det H_V))⁻¹` of the block Hessian `curvedQuadHessMat`. This module writes that factor, for
every pair of symmetric coercive matrices whose forms are within a factor `1 ± η`, `η < 1`, as

    (√(det H))⁻¹ = (√(det H₀))⁻¹ · exp(-(1/2) Tr Y) · exp((1/4) Tr Y²)
                     · exp(-(1/2) Σ_X P_X) · exp(-(1/2) R),        Y = H₀⁻¹ (H - H₀),

with `P_X` the closed-walk activities of `CombesThomasLogDetAndNonlinearStepClosure4D` on the
sets `X` of sites and `|R| ≤ n η^(N+3) / (1 - η)` for the series cut at `N` terms past the
second; `n` is the size of the matrices. The remainder falls geometrically in `N`.

* `posDef_logDet_sub_mercator_abs_le`: for symmetric coercive `H₀`, `H` with
  `(1 - η) xᵀH₀x ≤ xᵀHx ≤ (1 + η) xᵀH₀x`, `η < 1`, and every `N`,
  `|log det H - log det H₀ - Σ_{j<N} ((-1)^j / (j+1)) Tr(Y^(j+1))| ≤ n η^(N+1) / (1 - η)`.
  `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` bounds the difference from above by the odd
  partial sums, and `CurvedStapledKernelNormalizationAndGaussianSaddle4D` from both sides to
  second order with the constant one on the square; this statement is two-sided at every order
  with the coefficients of the series.
* `posDef_inv_sqrt_det_mercator_split`: the same as an identity with a named remainder `R`, and
  the product form of `(√(det H))⁻¹`.
* `posDef_logDet_second_order`: the case `N = 2`,
  `log det H - log det H₀ = Tr Y - (1/2) Tr Y² + R`, `|R| ≤ n η³ / (1 - η)`.
* `trace_first_two_orders_as_sums_over_sets`: under the same decay the traces of `K` and of
  `K²` are sums over sets of sites of closed-walk activities with pinned norms at most
  `|α| η_ct` and `2 (|α| η_ct)² S`.
* `posDef_logDet_polymer_split`: with an enumeration `e` of the index set by sites and a
  finite fibre, and the decay `|Y (x,a) (y,b)| ≤ η_ct exp(-κ dist(x,y))`, the terms of order
  three and higher are the sum over sets of sites of the activities `detRem3Polymer`, whose
  norm pinned at a site is at most `(|α| η_ct)³ S² / (1 - q)` with no factor of the volume, and
  whose part on sets of span at least `L` is at most the number of sites times that constant
  times `exp(-(κ/2) L)`.
* `curvedQuadHessMat_twoBg_logDet_mercator`: the block Hessian at two backgrounds within `ε` on
  every link, the second with a coercive Hessian: the split holds with `η = 3 η₀`,
  `η₀ = √((384 β + 320000 a) ε² / c₀)`.
* `curvedQuadHessMat_smallLink_logDet_mercator`,
  `curvedQuadHessMat_smoothBackground_logDet_mercator`: the reference at the unit field; the
  smooth background of a coarse field with links near one.
-/

set_option autoImplicit false

namespace Aperanton.DeterminantSplit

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
open Aperanton.TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

noncomputable section

/-! ## The congruent diagonalization of a coercive pair -/

/-- Shared symmetric-coercive inverse square root and congruent diagonalization helper. -/
private lemma spd_congruent_spectral_dsp
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x)) :
    ∃ (S Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      0 < H₀.det ∧ 0 < H.det ∧ S.IsSymm ∧ S * S = H₀⁻¹ ∧ S * H₀ * S = 1 ∧
      S.det ^ 2 = H₀.det⁻¹ ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      S * H * S = Q * Matrix.diagonal lam * Qᵀ ∧
      (∀ k : Fin n, 0 < lam k) ∧
      (∀ k : Fin n, lam k =
        dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (H.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) ∧
        dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (H₀.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) = 1) := by
  have hspec_pos : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hSymm : A.IsSymm) {c : ℝ}, 0 < c →
      (∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (A.mulVec x)) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ,
        0 < A.det ∧ S.IsSymm ∧ S * S = A⁻¹ ∧ S * A * S = 1 ∧ S.det ^ 2 = A.det⁻¹ := by
    intro A hSymm c hc hco
    have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
    obtain ⟨U, hUtU, hUUt, hspec⟩ := Aperanton.ClusterTrace.spectral_data A hAh
    have hUtU' : Uᵀ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU
    have hUUt' : U * Uᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUUt
    have hspec' : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hev_pos : ∀ k : Fin n, c ≤ hAh.eigenvalues k := fun k ↦ by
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
      have hq : dotProduct (U.mulVec ek) (A.mulVec (U.mulVec ek)) = hAh.eigenvalues k := by
        have hAU : A * U = U * Matrix.diagonal hAh.eigenvalues := by
          calc A * U = U * Matrix.diagonal hAh.eigenvalues * Uᵀ * U := congrArg (· * U) hspec'
            _ = U * Matrix.diagonal hAh.eigenvalues * (Uᵀ * U) := by rw [Matrix.mul_assoc]
            _ = U * Matrix.diagonal hAh.eigenvalues := by rw [hUtU', Matrix.mul_one]
        have hAv : A.mulVec (U.mulVec ek) =
            U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) := by
          calc A.mulVec (U.mulVec ek) = (A * U).mulVec ek := Matrix.mulVec_mulVec _ _ _
            _ = (U * Matrix.diagonal hAh.eigenvalues).mulVec ek := by rw [hAU]
            _ = U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) :=
                (Matrix.mulVec_mulVec _ _ _).symm
        rw [hAv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUtU', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 := hco (U.mulVec ek)
      rw [hnorm, mul_one, hq] at h1; exact h1
    have hdet_pos : 0 < A.det := by
      rw [hAh.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.prod_pos fun k _ ↦ lt_of_lt_of_le hc (hev_pos k)
    let S : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hSS : S * S = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
              have hdiag : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
                  Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) =
                  Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; funext k
                rw [← mul_inv, Real.mul_self_sqrt (lt_of_lt_of_le hc (hev_pos k)).le]
              rw [hdiag]
    have hASS : A * (S * S) = 1 := by
      rw [hspec', hSS]
      calc (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ hAh.eigenvalues k * (hAh.eigenvalues k)⁻¹) = 1 :=
                by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                exact mul_inv_cancel₀ (lt_of_lt_of_le hc (hev_pos k)).ne'
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSS_inv : S * S = A⁻¹ := (Matrix.inv_eq_right_inv hASS).symm
    have hSAS : S * A * S = 1 := by
      have hA' : S * A * S = S * (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) * S :=
        congrArg (fun B ↦ S * B * S) hspec'
      rw [hA']
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                  hAh.eigenvalues k * (Real.sqrt (hAh.eigenvalues k))⁻¹) = 1 := by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                have hk : 0 < hAh.eigenvalues k := lt_of_lt_of_le hc (hev_pos k)
                have hrt : Real.sqrt (hAh.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
                have hss : Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k) =
                    hAh.eigenvalues k := Real.mul_self_sqrt hk.le
                calc (Real.sqrt (hAh.eigenvalues k))⁻¹ * hAh.eigenvalues k *
                      (Real.sqrt (hAh.eigenvalues k))⁻¹
                    = (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                        (Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k)) *
                        (Real.sqrt (hAh.eigenvalues k))⁻¹ := by rw [hss]
                  _ = 1 := by
                      rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul, mul_inv_cancel₀ hrt]
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSdet : S.det ^ 2 = A.det⁻¹ := by
      have h1 : S.det ^ 2 * A.det = 1 := by
        calc S.det ^ 2 * A.det = (S.det * A.det) * S.det := by ring
          _ = (S * A * S).det := by rw [Matrix.det_mul (S * A) S, Matrix.det_mul S A]
          _ = 1 := by rw [hSAS, Matrix.det_one]
      exact eq_inv_of_mul_eq_one_left h1
    exact ⟨S, hdet_pos, hS_symm, hSS_inv, hSAS, hSdet⟩
  obtain ⟨S, hH₀_det, hSs, hSS, hSAS, hSdet⟩ := hspec_pos H₀ hH₀_symm hc₀ hH₀_co
  obtain ⟨_, hH_det, _, _, _, _⟩ := hspec_pos H hH_symm hc₁ hH_co
  let M : Matrix (Fin n) (Fin n) ℝ := S * H * S
  have hMs : M.IsSymm := by
    dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSs, hH_symm,
      Matrix.mul_assoc]
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hMs
  obtain ⟨Q, hQtQ, hQQt, hMspec⟩ := Aperanton.ClusterTrace.spectral_data M hMh
  have hQtQ' : Qᵀ * Q = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQtQ
  have hQQt' : Q * Qᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQt
  have hMspec' : M = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMspec
  have hM_ev_quad : ∀ k : Fin n,
      hMh.eigenvalues k = dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
        (H.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) ∧
      dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
        (H₀.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) = 1 := fun k ↦ by
    let ek : Fin n → ℝ := Pi.single k 1
    let u := Q.mulVec ek
    have hu_norm : dotProduct u u = 1 := by
      dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hMu : dotProduct u (M.mulVec u) = hMh.eigenvalues k := by
      dsimp only [u]
      have hMQ : M * Q = Q * Matrix.diagonal hMh.eigenvalues := by
        calc M * Q = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ * Q := congrArg (· * Q) hMspec'
          _ = Q * Matrix.diagonal hMh.eigenvalues * (Qᵀ * Q) := by rw [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal hMh.eigenvalues := by rw [hQtQ', Matrix.mul_one]
      have hMv : M.mulVec (Q.mulVec ek) =
          Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) := by
        calc M.mulVec (Q.mulVec ek) = (M * Q).mulVec ek := Matrix.mulVec_mulVec _ _ _
          _ = (Q * Matrix.diagonal hMh.eigenvalues).mulVec ek := by rw [hMQ]
          _ = Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) :=
              (Matrix.mulVec_mulVec _ _ _).symm
      rw [hMv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hSt : ∀ C : Matrix (Fin n) (Fin n) ℝ,
        dotProduct (S.mulVec u) (C.mulVec (S.mulVec u)) =
          dotProduct u ((S * C * S).mulVec u) := fun C ↦ by
      have hSt' : Sᵀ = S := hSs
      calc dotProduct (S.mulVec u) (C.mulVec (S.mulVec u))
          = dotProduct (Sᵀ.mulVec u) (C.mulVec (S.mulVec u)) := by rw [hSt']
        _ = dotProduct (Matrix.vecMul u S) (C.mulVec (S.mulVec u)) := by
              rw [Matrix.mulVec_transpose]
        _ = dotProduct u (S.mulVec (C.mulVec (S.mulVec u))) :=
              (Matrix.dotProduct_mulVec u S _).symm
        _ = dotProduct u ((S * C * S).mulVec u) := by
              rw [Matrix.mulVec_mulVec (S.mulVec u) S C, Matrix.mulVec_mulVec u (S * C) S]
    refine ⟨?_, ?_⟩
    · rw [hSt H]; exact hMu.symm
    · rw [hSt H₀, hSAS, Matrix.one_mulVec]; exact hu_norm
  have hM_ev_pos : ∀ k : Fin n, 0 < hMh.eigenvalues k := fun k ↦ by
    rw [(hM_ev_quad k).1]
    set v := S.mulVec (Q.mulVec (Pi.single k 1))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hq := (hM_ev_quad k).2
      change dotProduct v (H₀.mulVec v) = 1 at hq
      rw [hv0, Matrix.mulVec_zero, dotProduct_zero] at hq
      norm_num at hq
    have hsum_pos : 0 < ∑ i : Fin n, v i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact lt_of_lt_of_le (mul_pos hc₁ hsum_pos) (hH_co v)
  exact ⟨S, Q, hMh.eigenvalues, hH₀_det, hH_det, hSs, hSS, hSAS, hSdet, hQtQ', hQQt',
    hMspec', hM_ev_pos, hM_ev_quad⟩

private lemma trace_congruent_pow_eq_dsp {n : ℕ}
    (S Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m : ℕ, ((S * S * Δ) ^ (m + 1)).trace = ((S * Δ * S) ^ (m + 1)).trace := by
  have hshift : ∀ m : ℕ, (S * S * Δ) ^ (m + 1) = S * ((S * Δ * S) ^ m * (S * Δ)) := by
    intro m; induction m with
    | zero => simp [Matrix.mul_assoc]
    | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
  intro m
  rw [hshift m, Matrix.trace_mul_comm]
  have hr : (S * Δ * S) ^ m * (S * Δ) * S = (S * Δ * S) ^ (m + 1) := by
    rw [pow_succ]; simp only [Matrix.mul_assoc]
  rw [hr]

private lemma trace_orth_diag_pow_dsp {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQtQ : Qᵀ * Q = 1) (d_v : Fin n → ℝ) :
    ∀ m : ℕ, ((Q * Matrix.diagonal d_v * Qᵀ) ^ (m + 1)).trace = ∑ i : Fin n, d_v i ^ (m + 1) := by
  have hpow : ∀ m : ℕ,
      (Q * Matrix.diagonal d_v * Qᵀ) ^ (m + 1) =
        Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)) * Qᵀ := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        calc (Q * Matrix.diagonal (fun i ↦ d_v i ^ (k + 1)) * Qᵀ) *
              (Q * Matrix.diagonal d_v * Qᵀ)
            = Q * (Matrix.diagonal (fun i ↦ d_v i ^ (k + 1)) * Matrix.diagonal d_v) * Qᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul]
          _ = Q * Matrix.diagonal (fun i ↦ d_v i ^ (k + 1 + 1)) * Qᵀ := by
                rw [Matrix.diagonal_mul_diagonal]; congr 2
  intro m; rw [hpow m]
  calc (Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)) * Qᵀ).trace
      = (Qᵀ * (Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)))).trace := Matrix.trace_mul_comm _ _
    _ = (Matrix.diagonal (fun i ↦ d_v i ^ (m + 1))).trace := by
          rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    _ = ∑ i : Fin n, d_v i ^ (m + 1) := by simp [Matrix.trace]

/-! ## The logarithm of one eigenvalue -/

private lemma log_sub_mercator_abs_le {lam η : ℝ} (hη : η < 1)
    (hlo : 1 - η ≤ lam) (hhi : lam ≤ 1 + η) (N : ℕ) :
    |Real.log lam -
        ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam - 1) ^ (j + 1)| ≤
      η ^ (N + 1) / (1 - η) := by
  have habs : |1 - lam| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans habs
  have hlt : |1 - lam| < 1 := lt_of_le_of_lt habs hη
  have h := Real.abs_log_sub_add_sum_range_le hlt N
  have hsum : (∑ i ∈ Finset.range N, (1 - lam) ^ (i + 1) / ((i : ℝ) + 1)) =
      -∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam - 1) ^ (j + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (1 - lam) ^ (j + 1) = -((-1 : ℝ) ^ j * (lam - 1) ^ (j + 1)) := by
      rw [show (1 - lam) = (-1) * (lam - 1) by ring, mul_pow]
      ring
    rw [h1]
    ring
  rw [hsum, show (1 : ℝ) - (1 - lam) = lam by ring] at h
  have hgoal : Real.log lam -
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam - 1) ^ (j + 1) =
      -(∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam - 1) ^ (j + 1)) +
        Real.log lam := by ring
  rw [hgoal]
  refine h.trans ?_
  have h1 : |1 - lam| ^ (N + 1) ≤ η ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg _) habs _
  have h3 : 1 - η ≤ 1 - |1 - lam| := by linarith
  exact (div_le_div_of_nonneg_right h1 (by linarith)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hη_nn _) (by linarith) h3)

/-! ## The inverse square root of a determinant -/

private lemma inv_sqrt_eq_exp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
  have hy : x = Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) := by
    rw [← Real.exp_add, add_halves, Real.exp_log hx]
  have h : Real.sqrt x = Real.exp (Real.log x / 2) := by
    have h2 : Real.sqrt (Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2)) =
        Real.exp (Real.log x / 2) := Real.sqrt_mul_self (Real.exp_pos _).le
    rwa [← hy] at h2
  rw [h, ← Real.exp_neg]
  congr 1
  ring

private lemma inv_sqrt_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt b)⁻¹ =
      (Real.sqrt a)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (Real.log b - Real.log a)) := by
  rw [inv_sqrt_eq_exp ha, inv_sqrt_eq_exp hb, ← Real.exp_add]
  congr 1
  ring

/-! ## The first two terms of the series apart from the rest -/

private lemma mercator_split_two (t : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) * t (j + 1) =
      t 1 - (1 / 2 : ℝ) * t 2 +
        ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * t (m + 3) := by
  induction N with
  | zero =>
      norm_num [Finset.sum_range_succ]
      ring
  | succ N ih =>
      have h1 : ∑ j ∈ Finset.range (N + 1 + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) * t (j + 1) =
          ∑ j ∈ Finset.range (N + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) * t (j + 1) +
            (-1 : ℝ) ^ (N + 2) / (((N + 2 : ℕ) : ℝ) + 1) * t (N + 3) :=
        Finset.sum_range_succ _ (N + 2)
      have h2 : ∑ m ∈ Finset.range (N + 1),
            ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * t (m + 3) =
          ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * t (m + 3) +
            ((-1 : ℝ) ^ (N + 4) / ((N + 3 : ℕ) : ℝ)) * t (N + 3) :=
        Finset.sum_range_succ _ N
      have h3 : (-1 : ℝ) ^ (N + 2) / (((N + 2 : ℕ) : ℝ) + 1) * t (N + 3) =
          ((-1 : ℝ) ^ (N + 4) / ((N + 3 : ℕ) : ℝ)) * t (N + 3) := by
        have hp : (-1 : ℝ) ^ (N + 4) = (-1 : ℝ) ^ (N + 2) := by
          rw [show N + 4 = (N + 2) + 2 by ring, pow_add]
          norm_num
        have hc : ((N + 2 : ℕ) : ℝ) + 1 = ((N + 3 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hp, hc]
      rw [h1, ih, h2, h3]
      ring

/-! ## Powers and traces under an enumeration of the index set -/

private lemma submatrix_equiv_pow {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (A : Matrix J J ℝ) (e : I ≃ J) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

private lemma trace_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J J ℝ) (e : I ≃ J) : (A.submatrix e e).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j ↦ A j j)

/-! ## The logarithm of the determinant as traces, with a remainder at every order -/

/-- **The logarithm of the determinant of a coercive pair as traces, two-sided at every order.**
    For symmetric coercive `H₀`, `H` with `(1 - η) xᵀH₀x ≤ xᵀHx ≤ (1 + η) xᵀH₀x`, `η < 1`, and
    every `N`: `log det H - log det H₀` differs from the first `N` terms
    `Σ_{j<N} ((-1)^j / (j+1)) Tr(Y^(j+1))` of the series of `Y = H₀⁻¹ (H - H₀)` by at most
    `n η^(N+1) / (1 - η)`, `n` the size of the matrices. -/
theorem posDef_logDet_sub_mercator_abs_le
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {η : ℝ} (hη : η < 1)
    (hform_lo : ∀ x : Fin n → ℝ,
      (1 - η) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x))
    (hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) ≤ (1 + η) * dotProduct x (H₀.mulVec x)) :
    0 < H₀.det ∧ 0 < H.det ∧
    ∀ N : ℕ, |Real.log H.det - Real.log H₀.det -
        ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace| ≤
      (n : ℝ) * (η ^ (N + 1) / (1 - η)) := by
  obtain ⟨S, Q, lam, hH₀_det, hH_det, _, hSS, hSAS, hSdet, hQtQ, hQQt, hMspec, hlam_pos,
    hM_ev_quad⟩ := spd_congruent_spectral_dsp H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
  have hlam_lo : ∀ i : Fin n, 1 - η ≤ lam i := fun i ↦ by
    have h := hform_lo (S.mulVec (Q.mulVec (Pi.single i 1)))
    rw [(hM_ev_quad i).2, mul_one, ← (hM_ev_quad i).1] at h
    exact h
  have hlam_hi : ∀ i : Fin n, lam i ≤ 1 + η := fun i ↦ by
    have h := hform_hi (S.mulVec (Q.mulVec (Pi.single i 1)))
    rw [(hM_ev_quad i).2, mul_one, ← (hM_ev_quad i).1] at h
    exact h
  let Mt : Matrix (Fin n) (Fin n) ℝ := S * H * S
  have hM_det : Mt.det = H.det / H₀.det := by
    dsimp only [Mt]
    rw [Matrix.det_mul, Matrix.det_mul, show S.det * H.det * S.det = S.det ^ 2 * H.det by ring,
      hSdet, inv_mul_eq_div]
  have hM_det_prod : Mt.det = ∏ i : Fin n, lam i := by
    change (S * H * S).det = _
    rw [hMspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    calc Q.det * (∏ i : Fin n, lam i) * Qᵀ.det
        = (Q.det * Qᵀ.det) * (∏ i : Fin n, lam i) := by ring
      _ = ∏ i : Fin n, lam i := by rw [hQdet, one_mul]
  have hlog_eq : Real.log H.det - Real.log H₀.det = ∑ i : Fin n, Real.log (lam i) := by
    rw [← Real.log_div hH_det.ne' hH₀_det.ne', ← hM_det, hM_det_prod]
    exact Real.log_prod fun i _ ↦ (hlam_pos i).ne'
  have hM1_spec : S * (H - H₀) * S = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
    have h1 : S * (H - H₀) * S = Mt - 1 := by
      dsimp only [Mt]
      rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
    rw [h1]
    change S * H * S - 1 = _
    rw [hMspec, ← hQQt]
    have hd : Matrix.diagonal lam - 1 = Matrix.diagonal (fun i ↦ lam i - 1) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    calc Q * Matrix.diagonal lam * Qᵀ - Q * Qᵀ
        = Q * (Matrix.diagonal lam - 1) * Qᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = _ := by rw [hd]
  have htr_pow : ∀ j : ℕ, ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace =
      ∑ i : Fin n, (lam i - 1) ^ (j + 1) := fun j ↦ by
    rw [← hSS, trace_congruent_pow_eq_dsp S (H - H₀) j, hM1_spec]
    exact trace_orth_diag_pow_dsp Q hQtQ (fun i ↦ lam i - 1) j
  refine ⟨hH₀_det, hH_det, fun N ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace) =
      ∑ i : Fin n, ∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam i - 1) ^ (j + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htr_pow j, Finset.mul_sum]
  rw [hlog_eq, hsum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (Real.log (lam i) -
          ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam i - 1) ^ (j + 1))|
      ≤ ∑ i : Fin n, |Real.log (lam i) -
          ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (lam i - 1) ^ (j + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, η ^ (N + 1) / (1 - η) :=
        Finset.sum_le_sum fun i _ ↦ log_sub_mercator_abs_le hη (hlam_lo i) (hlam_hi i) N
    _ = (n : ℝ) * (η ^ (N + 1) / (1 - η)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The inverse square root of the determinant as a product, at every order.** Under the
    hypotheses of `posDef_logDet_sub_mercator_abs_le`, for every `N` there is a remainder `R`
    with `|R| ≤ n η^(N+1) / (1 - η)`,
    `log det H - log det H₀ = Σ_{j<N} ((-1)^j / (j+1)) Tr(Y^(j+1)) + R` and
    `(√(det H))⁻¹ = (√(det H₀))⁻¹ exp(-(1/2) Σ_{j<N} …) exp(-(1/2) R)`. -/
theorem posDef_inv_sqrt_det_mercator_split
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {η : ℝ} (hη : η < 1)
    (hform_lo : ∀ x : Fin n → ℝ,
      (1 - η) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x))
    (hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) ≤ (1 + η) * dotProduct x (H₀.mulVec x)) :
    0 < H₀.det ∧ 0 < H.det ∧
    ∀ N : ℕ, ∃ R : ℝ, |R| ≤ (n : ℝ) * (η ^ (N + 1) / (1 - η)) ∧
      Real.log H.det - Real.log H₀.det =
        (∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace) + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
  obtain ⟨hd0, hd, hN⟩ := posDef_logDet_sub_mercator_abs_le H₀ H hH₀_symm hH_symm hc₀ hc₁
    hH₀_co hH_co hη hform_lo hform_hi
  refine ⟨hd0, hd, fun N ↦ ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.log H.det - Real.log H₀.det -
      ∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace := ⟨_, rfl⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hR]
    exact hN N
  · rw [hR]
    ring
  · rw [inv_sqrt_ratio hd0 hd, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hR]
    ring

/-- **The logarithm of the determinant to second order.** Under the hypotheses of
    `posDef_logDet_sub_mercator_abs_le` there is `R` with `|R| ≤ n η³ / (1 - η)`,
    `log det H - log det H₀ = Tr Y - (1/2) Tr Y² + R` and
    `(√(det H))⁻¹ = (√(det H₀))⁻¹ exp(-(1/2) Tr Y) exp((1/4) Tr Y²) exp(-(1/2) R)`. -/
theorem posDef_logDet_second_order
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {η : ℝ} (hη : η < 1)
    (hform_lo : ∀ x : Fin n → ℝ,
      (1 - η) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x))
    (hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) ≤ (1 + η) * dotProduct x (H₀.mulVec x)) :
    ∃ R : ℝ, |R| ≤ (n : ℝ) * (η ^ 3 / (1 - η)) ∧
      Real.log H.det - Real.log H₀.det =
        (H₀⁻¹ * (H - H₀)).trace - (1 / 2 : ℝ) * ((H₀⁻¹ * (H - H₀)) ^ 2).trace + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (H₀⁻¹ * (H - H₀)).trace) *
        Real.exp ((1 / 4 : ℝ) * ((H₀⁻¹ * (H - H₀)) ^ 2).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
  obtain ⟨hd0, hd, hN⟩ := posDef_logDet_sub_mercator_abs_le H₀ H hH₀_symm hH_symm hc₀ hc₁
    hH₀_co hH_co hη hform_lo hform_hi
  have h2 := hN (0 + 2)
  have hs := mercator_split_two (fun k ↦ ((H₀⁻¹ * (H - H₀)) ^ k).trace) 0
  beta_reduce at hs
  rw [Finset.sum_range_zero, add_zero, pow_one] at hs
  rw [hs] at h2
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.log H.det - Real.log H₀.det -
      ((H₀⁻¹ * (H - H₀)).trace - (1 / 2 : ℝ) * ((H₀⁻¹ * (H - H₀)) ^ 2).trace) := ⟨_, rfl⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hR]
    exact h2
  · rw [hR]
    ring
  · have hexp : Real.exp (-(1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det)) =
        Real.exp (-(1 / 2 : ℝ) * (H₀⁻¹ * (H - H₀)).trace) *
        Real.exp ((1 / 4 : ℝ) * ((H₀⁻¹ * (H - H₀)) ^ 2).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hR]
      ring
    rw [inv_sqrt_ratio hd0 hd, hexp]
    ring

/-! ## The first two orders as sums over sets of sites -/

/-- **The first two traces as sums over sets of sites.** For a matrix `K` on the sites of a
    torus and a finite fibre `α` with `|K (x, a) (y, b)| ≤ η_ct exp(-κ dist(x, y))`: the trace
    of `K` and the trace of `K²` are the sums over the sets of sites of the closed-walk
    activities of length one and two; the norm of the first, pinned at a site, is at most
    `|α| η_ct`, and of half the second at most `(|α| η_ct)² (2 / (1 - exp(-κ/8)))⁴`, with no
    factor of the volume. -/
theorem trace_first_two_orders_as_sums_over_sets
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ}
    {κ η_ct : ℝ} (hκ : 0 < κ) (hη_ct : 0 ≤ η_ct)
    (hK : ∀ (x y : Site4D Nc) (a b : α),
      |K (x, a) (y, b)| ≤ η_ct * Real.exp (-κ * (torusPairDist4D x y : ℝ))) :
    K.trace = ∑ X : Finset (Site4D Nc), walkTraceSupport K 0 X ∧
    (K ^ 2).trace = ∑ X : Finset (Site4D Nc), walkTraceSupport K 1 X ∧
    polymerBanachNorm (κ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then walkTraceSupport K 0 X else 0) ≤
      (Fintype.card α : ℝ) * η_ct ∧
    polymerBanachNorm (κ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then walkTraceSupport K 1 X / 2 else 0) ≤
      ((Fintype.card α : ℝ) * η_ct) ^ 2 * (2 / (1 - Real.exp (-(κ / 8)))) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (walkTraceSupport_locality_and_sum_eq_trace K 0).2
    rw [zero_add, pow_one] at h
    exact h.symm
  · exact ((walkTraceSupport_locality_and_sum_eq_trace K 1).2).symm
  · have h := walkTraceSupport_pinned_banach_le hκ hη_ct hK 0
    simpa using h
  · have h := walkTraceSupport_pinned_banach_le hκ hη_ct hK 1
    simpa using h

/-! ## The terms of order three and higher as a sum over sets of sites -/

/-- **The split of the determinant with the terms of order three and higher as a sum over sets
    of sites.** Under the hypotheses of `posDef_logDet_sub_mercator_abs_le`, let `e` enumerate
    the index set by the sites of a torus and a finite fibre `α`, let `K` be
    `Y = H₀⁻¹ (H - H₀)` in that enumeration, and let
    `|K (x, a) (y, b)| ≤ η_ct exp(-κ dist(x, y))` with `q = |α| η_ct S < 1`,
    `S = (2 / (1 - exp(-κ/8)))⁴`. Then for every `N` there is `R` with
    `|R| ≤ n η^(N+3) / (1 - η)`,
    `log det H - log det H₀ = Tr K - (1/2) Tr K² + Σ_X detRem3Polymer K N X + R`, the product
    form of `(√(det H))⁻¹`, the bound `(|α| η_ct)³ S² / (1 - q)` of the norm of the activities
    pinned at a site, with no factor of the volume, and the bound of their sum over the sets
    of span at least `L`. -/
theorem posDef_logDet_polymer_split
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {η : ℝ} (hη : η < 1)
    (hform_lo : ∀ x : Fin n → ℝ,
      (1 - η) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x))
    (hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) ≤ (1 + η) * dotProduct x (H₀.mulVec x))
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    (e : Site4D Nc × α ≃ Fin n)
    {κ η_ct : ℝ} (hκ : 0 < κ) (hη_ct : 0 ≤ η_ct)
    (hK : ∀ (x y : Site4D Nc) (a b : α),
      |((H₀⁻¹ * (H - H₀)).submatrix e e) (x, a) (y, b)| ≤
        η_ct * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (hq : (Fintype.card α : ℝ) * η_ct * ((2 / (1 - Real.exp (-(κ / 8)))) ^ 4) < 1)
    (N_ord : ℕ) :
    let K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ := (H₀⁻¹ * (H - H₀)).submatrix e e
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    let q : ℝ := (Fintype.card α : ℝ) * η_ct * S_ct
    let B_rem3 : ℝ := ((Fintype.card α : ℝ) * η_ct) ^ 3 * S_ct ^ 2 / (1 - q)
    (∃ R : ℝ, |R| ≤ (n : ℝ) * (η ^ (N_ord + 3) / (1 - η)) ∧
      Real.log H.det - Real.log H₀.det =
        K.trace - (1 / 2 : ℝ) * (K ^ 2).trace +
          (∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * K.trace) *
        Real.exp ((1 / 4 : ℝ) * (K ^ 2).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) *
        Real.exp (-(1 / 2 : ℝ) * R)) ∧
    polymerBanachNorm (κ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then detRem3Polymer K N_ord X else 0) ≤ B_rem3 ∧
    (∀ L_wrap : ℕ,
      |∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          detRem3Polymer K N_ord X| ≤
        (Fintype.card (Site4D Nc) : ℝ) * B_rem3 * Real.exp (-(κ / 2) * (L_wrap : ℝ))) := by
  intro K S_ct q B_rem3
  obtain ⟨hcons, hban, hwrap⟩ :=
    combesThomas_log_det_rem3_banach_and_wrap_le (K := K) hκ hη_ct hK hq N_ord
  obtain ⟨hd0, hd, hN⟩ := posDef_logDet_sub_mercator_abs_le H₀ H hH₀_symm hH_symm hc₀ hc₁
    hH₀_co hH_co hη hform_lo hform_hi
  have hMN := hN (N_ord + 2)
  have htrK : ∀ k : ℕ, (K ^ k).trace = ((H₀⁻¹ * (H - H₀)) ^ k).trace := fun k ↦ by
    rw [show K = (H₀⁻¹ * (H - H₀)).submatrix e e from rfl, submatrix_equiv_pow,
      trace_submatrix_equiv]
  have hser : (∑ j ∈ Finset.range (N_ord + 2),
        (-1 : ℝ) ^ j / ((j : ℝ) + 1) * ((H₀⁻¹ * (H - H₀)) ^ (j + 1)).trace) =
      K.trace - (1 / 2 : ℝ) * (K ^ 2).trace +
        ∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X := by
    have h := mercator_split_two (fun k ↦ ((H₀⁻¹ * (H - H₀)) ^ k).trace) N_ord
    beta_reduce at h
    rw [h, hcons, ← htrK 1, pow_one, ← htrK 2]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [htrK (m + 3)]
  rw [hser] at hMN
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.log H.det - Real.log H₀.det -
      (K.trace - (1 / 2 : ℝ) * (K ^ 2).trace +
        ∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) := ⟨_, rfl⟩
  refine ⟨⟨R, ?_, ?_, ?_⟩, hban, hwrap⟩
  · rw [hR]
    exact hMN
  · rw [hR]
    ring
  · have hexp : Real.exp (-(1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det)) =
        Real.exp (-(1 / 2 : ℝ) * K.trace) *
        Real.exp ((1 / 4 : ℝ) * (K ^ 2).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hR]
      ring
    rw [inv_sqrt_ratio hd0 hd, hexp]
    ring

/-! ## The block Hessian -/

/-- **The split of the determinant of the block Hessian at two backgrounds.** For `β > 0`,
    `a > 0` and two backgrounds `U`, `U₀` on the fine torus within `ε` on every link, the
    Hessian at `U₀` coercive with a constant `c₀`, and `3 η₀ < 1` for
    `η₀ = √((384 β + 320000 a) ε² / c₀)`: both determinants are positive and, for every `N`,
    there is `R` with `|R| ≤ n (3 η₀)^(N+1) / (1 - 3 η₀)`,
    `log det H - log det H₀ = Σ_{j<N} ((-1)^j / (j+1)) Tr(Y^(j+1)) + R` and
    `(√(det H))⁻¹ = (√(det H₀))⁻¹ exp(-(1/2) Σ_{j<N} …) exp(-(1/2) R)`. -/
theorem curvedQuadHessMat_twoBg_logDet_mercator
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U₀ : Link4D Nf → G)
    {β a ε c₀ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε) (hc₀ : 0 < c₀)
    (hUU₀ : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf U₀ β a).mulVec x))
    (h3 : 3 * Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀) < 1) :
    let H₀ := curvedQuadHessMat F hNf U₀ β a
    let H := curvedQuadHessMat F hNf U β a
    let Y := H₀⁻¹ * (H - H₀)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀)
    0 < H₀.det ∧ 0 < H.det ∧
    ∀ N : ℕ, ∃ R : ℝ, |R| ≤ (n : ℝ) * ((3 * η₀) ^ (N + 1) / (1 - 3 * η₀)) ∧
      Real.log H.det - Real.log H₀.det =
        (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
  intro H₀ H Y n η₀
  have hsand := curvedQuadHessMat_twoBg_spectral_sandwich F hNf U U₀ hβ ha hε hc₀ hUU₀ hco₀
  dsimp only at hsand
  obtain ⟨_, hup, hlow⟩ := hsand
  have hη₀_nn : 0 ≤ η₀ := Real.sqrt_nonneg _
  have hη₀_lt : 3 * η₀ < 1 := h3
  have hη₀_le1 : η₀ ≤ 1 := by linarith
  obtain ⟨hH₀_symm, _, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U₀ hβ.le ha.le
  obtain ⟨hH_symm, _, hH_co⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
  have hcR : 0 < F.c_R / 12 := by
    have := F.hc_R_pos
    positivity
  have hq0_nn : ∀ x, 0 ≤ dotProduct x (H₀.mulVec x) := fun x ↦
    (mul_nonneg hc₀.le (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k))).trans (hco₀ x)
  have hlo : ∀ x, (1 - 3 * η₀) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x) :=
    fun x ↦ by
      have h1 := hlow hη₀_le1 x
      have h2 : 1 - 3 * η₀ ≤ (1 - η₀) ^ 2 := by nlinarith [hη₀_nn, sq_nonneg η₀]
      exact (mul_le_mul_of_nonneg_right h2 (hq0_nn x)).trans h1
  have hhi : ∀ x, dotProduct x (H.mulVec x) ≤ (1 + 3 * η₀) * dotProduct x (H₀.mulVec x) :=
    fun x ↦ by
      have h1 := hup x
      have h2 : (1 + η₀) ^ 2 ≤ 1 + 3 * η₀ := by
        nlinarith [mul_nonneg hη₀_nn (sub_nonneg.mpr hη₀_le1)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hq0_nn x))
  exact posDef_inv_sqrt_det_mercator_split H₀ H hH₀_symm hH_symm hc₀ hcR hco₀ hH_co hη₀_lt
    hlo hhi

/-- **The split of the determinant of the block Hessian against the unit field.** For `β > 0`,
    `a > 0` and a background `U` on the fine torus within `ε` of one on every link, with
    `3 η₀ < 1` for `η₀ = √((384 β + 320000 a) ε² / (min (β / 46208) (a / 32) + c_R / 12))`: the
    statement of `curvedQuadHessMat_twoBg_logDet_mercator` with the unit field as reference. -/
theorem curvedQuadHessMat_smallLink_logDet_mercator
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β a ε : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε)
    (h3 : 3 * Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12)) < 1) :
    let H₀ := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let H := curvedQuadHessMat F hNf U β a
    let Y := H₀⁻¹ * (H - H₀)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12))
    0 < H₀.det ∧ 0 < H.det ∧
    ∀ N : ℕ, ∃ R : ℝ, |R| ≤ (n : ℝ) * ((3 * η₀) ^ (N + 1) / (1 - 3 * η₀)) ∧
      Real.log H.det - Real.log H₀.det =
        (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) := by
  have hc₁ : 0 < min (β / 46208) (a / 32) + F.c_R / 12 := by
    have h1 : 0 < min (β / 46208) (a / 32) := lt_min (by positivity) (by positivity)
    have h2 := F.hc_R_pos
    positivity
  exact curvedQuadHessMat_twoBg_logDet_mercator F hNf U (fun _ ↦ (1 : G)) hβ ha hε hc₁
    (fun e ↦ by
      show frobNorm (F.rep.ρ (U e) - F.rep.ρ 1) ≤ ε
      rw [F.rep.ρ_one]
      exact hU e)
    (fun x ↦ curvedQuadHessMat_one_coercive F hNf hβ ha x) h3

/-- **The split of the determinant at the smooth background of a coarse field with links near
    one.** For a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10` and
    whose links are within `ε_V` of one, the statement of
    `curvedQuadHessMat_smallLink_logDet_mercator` holds at the tree-fixed smooth background of
    `V` with `ε = 27 / 2 * s + ε_V`. -/
theorem curvedQuadHessMat_smoothBackground_logDet_mercator
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {β a s ε_V : ℝ} (hβ : 0 < β) (ha : 0 < a) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hεV_nn : 0 ≤ ε_V) (hεV : ∀ ℓ : Link4D Nc, frobNorm (F.rep.ρ (V ℓ) - 1) ≤ ε_V)
    (h3 : 3 * Real.sqrt (((384 * β + 320000 * a) * (27 / 2 * s + ε_V) ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12)) < 1) :
    let H₀ := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let H := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
    let Y := H₀⁻¹ * (H - H₀)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * (27 / 2 * s + ε_V) ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12))
    0 < H₀.det ∧ 0 < H.det ∧
    ∀ N : ℕ, ∃ R : ℝ, |R| ≤ (n : ℝ) * ((3 * η₀) ^ (N + 1) / (1 - 3 * η₀)) ∧
      Real.log H.det - Real.log H₀.det =
        (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) + R ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) *
        Real.exp (-(1 / 2 : ℝ) * R) :=
  curvedQuadHessMat_smallLink_logDet_mercator F hNf
    (extendTreeOne (covSmoothQuarterNonTree F hNf V)) hβ ha
    (add_nonneg (mul_nonneg (by norm_num) hs_nn) hεV_nn)
    (fun e ↦ frobNorm_smoothBackground_sub_one_le_of_links_near_one F hNf V hs_nn hs10 hs
      hεV_nn hεV e) h3

end

end Aperanton.DeterminantSplit
