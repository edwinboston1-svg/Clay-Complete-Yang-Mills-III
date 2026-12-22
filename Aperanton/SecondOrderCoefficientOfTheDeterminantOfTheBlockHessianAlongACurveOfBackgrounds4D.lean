/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CubicRemainderOfTheDeterminantOfTheBlockHessianAlongACurveOfBackgrounds4D

/-!
# The coefficient of `t²` of the determinant of the block Hessian along a curve of backgrounds

Along a curve `t ↦ U_t` of fine backgrounds the logarithm of the determinant of the block Hessian
`H_t` differs from `Tr Y_t - (1 / 2) Tr Y_t²`, `Y_t = H_0⁻¹ (H_t - H_0)`, by `o(t²)`
(`curvedQuadHessMat_curve_logDet_sub_two_traces_isLittleO`). This module reads the two traces to
the second order.

* `mul_sub_sq_mul_isLittleO`: if `y₁ = a₁ t + d₁`, `y₂ = a₂ t + d₂` with `d₁`, `d₂` of the order
  `t²` at zero, then `y₁ y₂ - t² a₁ a₂ = o(t²)`.
* `two_traces_second_order`: for matrices `H t` with `H t = H 0 + t H₁ + t² H₂ + o(t²)` in every
  entry, and `A = (H 0)⁻¹ H₁`, `B = (H 0)⁻¹ H₂`:
  `Tr Y_t - (1 / 2) Tr Y_t² = t Tr A + t² (Tr B - (1 / 2) Tr A²) + o(t²)`.
* `curvedQuadHessMat_curve_logDet_second_order`: along a curve of backgrounds with
  `‖ρ(U_t e) - ρ(U_0 e)‖ ≤ L |t|` on every link, the Hessian at `U_0` coercive, and the block
  Hessian `H_t = H_0 + t H₁ + t² H₂ + o(t²)` in every entry:
  `log det H_t - log det H_0 = t Tr (H_0⁻¹ H₁) + t² (Tr (H_0⁻¹ H₂) - (1 / 2) Tr ((H_0⁻¹ H₁)²))`
  up to `o(t²)`. The coefficient of `t²` of the logarithm of the determinant is the trace of
  `H_0⁻¹ H₂` less half the trace of the square of `H_0⁻¹ H₁`.
-/

set_option autoImplicit false

namespace Aperanton.DeterminantSecondOrder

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
open Aperanton.DeterminantSplit Aperanton.DeterminantSplitCurve

noncomputable section

private lemma isLittleO_fun_sum_dso {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ i ∈ s, f i =o[𝓝 (0 : ℝ)] g) :
    (fun t ↦ ∑ i ∈ s, f i t) =o[𝓝 (0 : ℝ)] g := by
  refine (Asymptotics.IsLittleO.sum h).congr_left fun t ↦ ?_
  rw [Finset.sum_apply]

/-- If `y₁ = a₁ t + d₁` and `y₂ = a₂ t + d₂` with `d₁`, `d₂` of the order `t²` at zero, then
    `y₁ y₂ - t² a₁ a₂ = o(t²)` at zero. -/
theorem mul_sub_sq_mul_isLittleO {y₁ y₂ d₁ d₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (hy₁ : ∀ t, y₁ t = a₁ * t + d₁ t) (hy₂ : ∀ t, y₂ t = a₂ * t + d₂ t)
    (hd₁ : d₁ =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2))
    (hd₂ : d₂ =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2)) :
    (fun t ↦ y₁ t * y₂ t - t ^ 2 * (a₁ * a₂)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have h3 : (fun t : ℝ ↦ t ^ 3) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    Asymptotics.isLittleO_pow_pow (by norm_num)
  have h4 : (fun t : ℝ ↦ t ^ 4) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    Asymptotics.isLittleO_pow_pow (by norm_num)
  have ht : (fun t : ℝ ↦ t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := Asymptotics.isBigO_refl _ _
  have e1 : (fun t ↦ (a₁ * t) * d₂ t) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    have h := (ht.const_mul_left a₁).mul hd₂
    exact (h.congr_right fun t ↦ by ring).trans_isLittleO h3
  have e2 : (fun t ↦ d₁ t * (a₂ * t)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    have h := hd₁.mul (ht.const_mul_left a₂)
    exact (h.congr_right fun t ↦ by ring).trans_isLittleO h3
  have e3 : (fun t ↦ d₁ t * d₂ t) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    have h := hd₁.mul hd₂
    exact (h.congr_right fun t ↦ by ring).trans_isLittleO h4
  refine ((e1.add e2).add e3).congr_left fun t ↦ ?_
  rw [hy₁ t, hy₂ t]
  ring

/-- **The two traces to the second order.** Let `H t` be square matrices with
    `H t = H 0 + t H₁ + t² H₂ + o(t²)` in every entry at `t = 0`. Put `Y_t = (H 0)⁻¹ (H t - H 0)`,
    `A = (H 0)⁻¹ H₁`, `B = (H 0)⁻¹ H₂`. Then
    `Tr Y_t - (1 / 2) Tr Y_t² = t Tr A + t² (Tr B - (1 / 2) Tr A²) + o(t²)`. -/
theorem two_traces_second_order {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    (hexp : ∀ k l, (fun t : ℝ ↦ (H t - H 0 - t • H₁ - t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ ((H 0)⁻¹ * (H t - H 0)).trace -
        (1 / 2 : ℝ) * (((H 0)⁻¹ * (H t - H 0)) ^ 2).trace -
        (t * ((H 0)⁻¹ * H₁).trace +
          t ^ 2 * (((H 0)⁻¹ * H₂).trace -
            (1 / 2 : ℝ) * (((H 0)⁻¹ * H₁) ^ 2).trace))) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P = (H 0)⁻¹ := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ, A = P * H₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, B = P * H₂ := ⟨_, rfl⟩
  rw [← hA, ← hB]
  set Rm : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ H t - H 0 - t • H₁ - t ^ 2 • H₂ with hRm
  have hR : ∀ k l, (fun t : ℝ ↦ Rm t k l) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := hexp
  have hYeq : ∀ t : ℝ, P * (H t - H 0) = t • A + (t ^ 2 • B + P * Rm t) := by
    intro t
    have h : H t - H 0 = t • H₁ + (t ^ 2 • H₂ + Rm t) := by
      simp only [hRm]
      abel
    rw [h, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, hB]
  have hE : ∀ i j, (fun t : ℝ ↦ (P * Rm t) i j) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    intro i j
    simp only [Matrix.mul_apply]
    exact isLittleO_fun_sum_dso Finset.univ fun k _ ↦ (hR k j).const_mul_left (P i k)
  have hentry : ∀ (t : ℝ) (i j : Fin n), (P * (H t - H 0)) i j =
      A i j * t + (B i j * t ^ 2 + (P * Rm t) i j) := by
    intro t i j
    rw [hYeq t]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hD : ∀ i j, (fun t : ℝ ↦ B i j * t ^ 2 + (P * Rm t) i j) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := fun i j ↦
    ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 (0 : ℝ))).const_mul_left (B i j)).add
      (hE i j).isBigO
  have hprod : ∀ i j, (fun t : ℝ ↦ (P * (H t - H 0)) i j * (P * (H t - H 0)) j i -
      t ^ 2 * (A i j * A j i)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := fun i j ↦
    mul_sub_sq_mul_isLittleO (fun t ↦ hentry t i j) (fun t ↦ hentry t j i) (hD i j) (hD j i)
  have hsum1 : (fun t : ℝ ↦ ∑ i, (P * Rm t) i i) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    isLittleO_fun_sum_dso Finset.univ fun i _ ↦ hE i i
  have hsum2 : (fun t : ℝ ↦ ∑ i, ∑ j, ((P * (H t - H 0)) i j * (P * (H t - H 0)) j i -
      t ^ 2 * (A i j * A j i))) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
    isLittleO_fun_sum_dso Finset.univ fun i _ ↦
      isLittleO_fun_sum_dso Finset.univ fun j _ ↦ hprod i j
  refine (hsum1.sub (hsum2.const_mul_left (1 / 2 : ℝ))).congr_left fun t ↦ ?_
  have htr : (P * (H t - H 0)).trace =
      t * A.trace + (t ^ 2 * B.trace + ∑ i, (P * Rm t) i i) := by
    rw [hYeq t, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    rfl
  have hsq : ((P * (H t - H 0)) ^ 2).trace =
      ∑ i, ∑ j, (P * (H t - H 0)) i j * (P * (H t - H 0)) j i := by
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hA2 : (A ^ 2).trace = ∑ i, ∑ j, A i j * A j i := by
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hsplit : (∑ i, ∑ j, ((P * (H t - H 0)) i j * (P * (H t - H 0)) j i -
      t ^ 2 * (A i j * A j i))) =
      (∑ i, ∑ j, (P * (H t - H 0)) i j * (P * (H t - H 0)) j i) -
        t ^ 2 * ∑ i, ∑ j, A i j * A j i := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [htr, hsq, hA2, hsplit]
  ring

/-- **The coefficient of `t²` of the logarithm of the determinant of the block Hessian along a
    curve of backgrounds.** Let `t ↦ U_t` be fine backgrounds with
    `‖ρ(U_t e) - ρ(U_0 e)‖ ≤ L |t|` on every link, the block Hessian at `U_0` coercive at `c₀`,
    `β > 0`, `a > 0`, and let the block Hessian be `H_0 + t H₁ + t² H₂ + o(t²)` in every entry.
    Then `log det H_t - log det H_0` is
    `t Tr (H_0⁻¹ H₁) + t² (Tr (H_0⁻¹ H₂) - (1 / 2) Tr ((H_0⁻¹ H₁)²))` up to `o(t²)`. -/
theorem curvedQuadHessMat_curve_logDet_second_order
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Uc : ℝ → Link4D Nf → G)
    {β a c₀ L : ℝ} (hβ : 0 < β) (ha : 0 < a) (hc₀ : 0 < c₀) (hL : 0 ≤ L)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf (Uc 0) β a).mulVec x))
    (hLip : ∀ (t : ℝ) (e : Link4D Nf),
      frobNorm (F.rep.ρ (Uc t e) - F.rep.ρ (Uc 0 e)) ≤ L * |t|)
    (H₁ H₂ : Matrix
      (Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
      (Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) ℝ)
    (hexp : ∀ k l, (fun t : ℝ ↦ (curvedQuadHessMat F hNf (Uc t) β a -
        curvedQuadHessMat F hNf (Uc 0) β a - t • H₁ - t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (curvedQuadHessMat F hNf (Uc t) β a).det -
        Real.log (curvedQuadHessMat F hNf (Uc 0) β a).det -
        (t * ((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ * H₁).trace +
          t ^ 2 * (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ * H₂).trace -
            (1 / 2 : ℝ) * (((curvedQuadHessMat F hNf (Uc 0) β a)⁻¹ * H₁) ^ 2).trace))) =o[𝓝
        (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have h1 := curvedQuadHessMat_curve_logDet_sub_two_traces_isLittleO F hNf Uc hβ ha hc₀ hL
    hco₀ hLip
  have h2 := two_traces_second_order (fun t ↦ curvedQuadHessMat F hNf (Uc t) β a) H₁ H₂ hexp
  refine (h1.add h2).congr_left fun t ↦ ?_
  ring

end

end Aperanton.DeterminantSecondOrder
