/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitOfTheDeterminantOfTheBlockHessianIntoTracesASumOverSetsOfSitesAndARemainder4D

/-!
# The cubic remainder of the determinant of the block Hessian along a curve of backgrounds

The coupling of the coarse lattice is read from the curvature, at zero amplitude, of the
logarithm of the block integral along a curve of backgrounds. This module shows that the part
of that curvature carried by the determinant of the block Hessian is carried by the first two
traces of the split of
`SplitOfTheDeterminantOfTheBlockHessianIntoTracesASumOverSetsOfSitesAndARemainder4D`.

* `sum_range_two_mercator`: the first two terms of the series of traces are
  `Tr Y - (1 / 2) Tr Y²`.
* `curvedQuadHessMat_curve_logDet_sub_two_traces_abs_le`: along a curve `t ↦ U_t` of fine
  backgrounds with `‖ρ(U_t e) - ρ(U_0 e)‖ ≤ L |t|` on every link, the Hessian at `U_0` coercive
  at `c₀`, and `κ = √((384 β + 320000 a) L² / c₀)`: wherever `3 κ |t| < 1`,
  `|log det H_t - log det H_0 - (Tr Y_t - (1 / 2) Tr Y_t²)| ≤ n (3 κ |t|)³ / (1 - 3 κ |t|)`.
* `curvedQuadHessMat_curve_logDet_sub_two_traces_isLittleO`: that difference is `o(t²)` at
  `t = 0`. The terms of order three and higher of the split do not move the coefficient of
  `t²`: the determinant enters the coupling read at zero amplitude through `Tr Y` and `Tr Y²`
  alone.
-/

set_option autoImplicit false

namespace Aperanton.DeterminantSplitCurve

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

/-- The first two terms of the series of traces: `Tr Y - (1 / 2) Tr Y²`. -/
theorem sum_range_two_mercator {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    (∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Y ^ (j + 1)).trace) =
      Y.trace - (1 / 2 : ℝ) * (Y ^ 2).trace := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : (-1 : ℝ) ^ 0 / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  have e1 : (-1 : ℝ) ^ 1 / (((1 : ℕ) : ℝ) + 1) = -(1 / 2) := by norm_num
  rw [e0, e1, zero_add, pow_one, one_mul, show (1 + 1 : ℕ) = 2 from rfl]
  ring

/-- **The cubic remainder of the determinant along a curve of backgrounds.** Let `t ↦ U_t` be
    fine backgrounds with `‖ρ(U_t e) - ρ(U_0 e)‖ ≤ L |t|` on every link, the block Hessian at
    `U_0` coercive at `c₀`, `β > 0`, `a > 0`, and `κ = √((384 β + 320000 a) L² / c₀)`. Wherever
    `3 κ |t| < 1`, the logarithm of the determinant of the block Hessian at `U_t` less the one
    at `U_0` differs from `Tr Y_t - (1 / 2) Tr Y_t²` by at most
    `n (3 κ |t|)³ / (1 - 3 κ |t|)`. -/
theorem curvedQuadHessMat_curve_logDet_sub_two_traces_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Uc : ℝ → Link4D Nf → G)
    {β a c₀ L : ℝ} (hβ : 0 < β) (ha : 0 < a) (hc₀ : 0 < c₀) (hL : 0 ≤ L)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf (Uc 0) β a).mulVec x))
    (hLip : ∀ (t : ℝ) (e : Link4D Nf),
      frobNorm (F.rep.ρ (Uc t e) - F.rep.ρ (Uc 0 e)) ≤ L * |t|)
    (t : ℝ) (ht : 3 * (Real.sqrt ((384 * β + 320000 * a) * L ^ 2 / c₀) * |t|) < 1) :
    |Real.log (curvedQuadHessMat F hNf (Uc t) β a).det -
        Real.log (curvedQuadHessMat F hNf (Uc 0) β a).det -
        (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
            (curvedQuadHessMat F hNf (Uc t) β a - curvedQuadHessMat F hNf (Uc 0) β a)).trace -
          (1 / 2 : ℝ) * (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
            (curvedQuadHessMat F hNf (Uc t) β a -
              curvedQuadHessMat F hNf (Uc 0) β a)) ^ 2).trace)| ≤
      ((Fintype.card (Site4D Nc × CellNonTreeIdx) *
          lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℕ) : ℝ) *
        ((3 * (Real.sqrt ((384 * β + 320000 * a) * L ^ 2 / c₀) * |t|)) ^ 3 /
          (1 - 3 * (Real.sqrt ((384 * β + 320000 * a) * L ^ 2 / c₀) * |t|))) := by
  have hκ : Real.sqrt (((384 * β + 320000 * a) * (L * |t|) ^ 2) / c₀) =
      Real.sqrt ((384 * β + 320000 * a) * L ^ 2 / c₀) * |t| := by
    have h1 : ((384 * β + 320000 * a) * (L * |t|) ^ 2) / c₀ =
        ((384 * β + 320000 * a) * L ^ 2 / c₀) * |t| ^ 2 := by ring
    have h2 : (0 : ℝ) ≤ (384 * β + 320000 * a) * L ^ 2 / c₀ := by positivity
    rw [h1, Real.sqrt_mul h2, Real.sqrt_sq (abs_nonneg t)]
  have h3 : 3 * Real.sqrt (((384 * β + 320000 * a) * (L * |t|) ^ 2) / c₀) < 1 := by
    rw [hκ]
    exact ht
  have hmerc := curvedQuadHessMat_twoBg_logDet_mercator F hNf (Uc t) (Uc 0) hβ ha
    (mul_nonneg hL (abs_nonneg t)) hc₀ (fun e ↦ hLip t e) hco₀ h3
  dsimp only at hmerc
  obtain ⟨_, _, hN⟩ := hmerc
  obtain ⟨R, hR, hid, _⟩ := hN 2
  rw [sum_range_two_mercator] at hid
  rw [hκ] at hR
  have hdiff : Real.log (curvedQuadHessMat F hNf (Uc t) β a).det -
      Real.log (curvedQuadHessMat F hNf (Uc 0) β a).det -
      (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
          (curvedQuadHessMat F hNf (Uc t) β a - curvedQuadHessMat F hNf (Uc 0) β a)).trace -
        (1 / 2 : ℝ) * (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
          (curvedQuadHessMat F hNf (Uc t) β a -
            curvedQuadHessMat F hNf (Uc 0) β a)) ^ 2).trace) = R := by
    rw [hid]
    ring
  rw [hdiff]
  exact hR

/-- **The terms of order three and higher do not move the coefficient of `t²`.** Under the
    hypotheses of `curvedQuadHessMat_curve_logDet_sub_two_traces_abs_le`, the difference between
    `log det H_t - log det H_0` and `Tr Y_t - (1 / 2) Tr Y_t²` is `o(t²)` at `t = 0`. -/
theorem curvedQuadHessMat_curve_logDet_sub_two_traces_isLittleO
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Uc : ℝ → Link4D Nf → G)
    {β a c₀ L : ℝ} (hβ : 0 < β) (ha : 0 < a) (hc₀ : 0 < c₀) (hL : 0 ≤ L)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf (Uc 0) β a).mulVec x))
    (hLip : ∀ (t : ℝ) (e : Link4D Nf),
      frobNorm (F.rep.ρ (Uc t e) - F.rep.ρ (Uc 0 e)) ≤ L * |t|) :
    (fun t : ℝ ↦ Real.log (curvedQuadHessMat F hNf (Uc t) β a).det -
        Real.log (curvedQuadHessMat F hNf (Uc 0) β a).det -
        (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
            (curvedQuadHessMat F hNf (Uc t) β a - curvedQuadHessMat F hNf (Uc 0) β a)).trace -
          (1 / 2 : ℝ) * (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ *
            (curvedQuadHessMat F hNf (Uc t) β a -
              curvedQuadHessMat F hNf (Uc 0) β a)) ^ 2).trace)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.sqrt ((384 * β + 320000 * a) * L ^ 2 / c₀) := ⟨_, rfl⟩
  have hκ_nn : 0 ≤ κ := by
    rw [hκ]
    exact Real.sqrt_nonneg _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn_nn : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  have hC_nn : 0 ≤ 54 * n * κ ^ 3 := by positivity
  have hr : 0 < min (1 / (6 * (κ + 1))) (c / (54 * n * κ ^ 3 + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| < 1 / (6 * (κ + 1)) := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < c / (54 * n * κ ^ 3 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  have habs := abs_nonneg t
  have h6 : 6 * (κ * |t|) ≤ 1 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (κ + 1))).mp ht1
    nlinarith
  have hx_nn : 0 ≤ κ * |t| := mul_nonneg hκ_nn habs
  have h3 : 3 * (κ * |t|) < 1 := by linarith
  have hb := curvedQuadHessMat_curve_logDet_sub_two_traces_abs_le F hNf Uc hβ ha hc₀ hL hco₀
    hLip t (by rw [← hκ]; exact h3)
  rw [← hκ, ← hn] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  refine hb.trans ?_
  have hden : (1 / 2 : ℝ) ≤ 1 - 3 * (κ * |t|) := by linarith
  have hcube_nn : 0 ≤ (3 * (κ * |t|)) ^ 3 := by positivity
  have h1 : (3 * (κ * |t|)) ^ 3 / (1 - 3 * (κ * |t|)) ≤ 2 * (3 * (κ * |t|)) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : n * (2 * (3 * (κ * |t|)) ^ 3) = (54 * n * κ ^ 3 * |t|) * |t| ^ 2 := by ring
  have h4 : 54 * n * κ ^ 3 * |t| ≤ c := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 54 * n * κ ^ 3 + 1)).mp ht2
    nlinarith
  calc n * ((3 * (κ * |t|)) ^ 3 / (1 - 3 * (κ * |t|)))
      ≤ n * (2 * (3 * (κ * |t|)) ^ 3) := mul_le_mul_of_nonneg_left h1 hn_nn
    _ = (54 * n * κ ^ 3 * |t|) * |t| ^ 2 := h2
    _ ≤ c * |t| ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)

end

end Aperanton.DeterminantSplitCurve
