import Aperanton.BlockIntegralRankMTailAndLinearTransport4D

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The determinant ratio and the trace terms of the block Hessian at a background with every link near one (`Aperanton.TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D`)

The odd Taylor bound and the linear-transport bound of root 1321
(`posDef_logDet_oddTaylor_upper_bound`, `posDef_linearTransport_half_thirdOrder_bound`) bound
`(1 / 2) * (log det H - log det H₀)` by traces of powers of `Y = H₀⁻¹ * (H - H₀)`. This module
gives the size of those traces and of the determinant ratio at the block Hessian
`curvedQuadHessMat`.

## What this file holds

* `curvedQuadHessMat_smallLink_logDet_and_trace_bounds`: for `β > 0`, `a > 0` and a background
  `U` with `frobNorm (ρ (U e) - 1) ≤ ε` on every link, with
  `c₁ = min (β / 46208) (a / 32) + F.c_R / 12`, `(384 * β + 320000 * a) * ε ^ 2 < c₁`,
  `η₀ = sqrt ((384 * β + 320000 * a) * ε ^ 2 / c₁)`, `H₀` the block Hessian at the unit field,
  `H` the one at `U`, `n` their size and `Y = H₀⁻¹ * (H - H₀)`: `η₀ < 1`,
  `2 * n * log (1 - η₀) ≤ log det H - log det H₀ ≤ 2 * n * log (1 + η₀)`, and for every `j`,
  `|Tr (Y ^ (j + 1))| ≤ n * (3 * η₀) ^ (j + 1)`.
* `frobNorm_smoothBackground_sub_one_le_of_links_near_one`: for a coarse field `V` whose
  quarter-angle shifts are bounded by `s ≤ 1 / 10` and whose links are within `ε_V` of one, every
  link of the tree-fixed smooth background of `V`, extended by one on the tree links, is within
  `27 / 2 * s + ε_V` of one.
* `curvedQuadHessMat_smoothBackground_logDet_and_trace_bounds`: the bounds of the first statement
  at the smooth background of such a `V`, with `ε = 27 / 2 * s + ε_V`.

## From which hypotheses

Each statement takes the hypotheses it names. The first and the third take a bound of the
distance from one of EVERY link of the background; a coarse field whose plaquettes are near one
and whose links are not near one is outside them. They use the two-sided bound of the forms of
root 1391 (`curvedQuadHessMat_smallLink_spectral_sandwich`) and the statement
`posDef_logDet_and_trace_bounds_of_form_sandwich` of root 1321.
-/

set_option autoImplicit false

namespace Aperanton.TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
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

noncomputable section

/-- **The determinant ratio and the trace terms of the block Hessian at a background with every
    link near one.** For `β > 0`, `a > 0` and a background `U` on the fine torus with
    `frobNorm (ρ (U e) - 1) ≤ ε` on every link, with
    `(384 * β + 320000 * a) * ε ^ 2 < min (β / 46208) (a / 32) + F.c_R / 12`: the number
    `η₀ = sqrt ((384 * β + 320000 * a) * ε ^ 2 / (min (β / 46208) (a / 32) + F.c_R / 12))` is
    below one, the logarithm of the determinant of the block Hessian at `U` minus the one at the
    unit field lies between `2 * n * log (1 - η₀)` and `2 * n * log (1 + η₀)`, and the trace of
    every power `Y ^ (j + 1)` of `Y = H₀⁻¹ * (H - H₀)` is at most `n * (3 * η₀) ^ (j + 1)` in
    absolute value; `n` is the size of the matrices. -/
theorem curvedQuadHessMat_smallLink_logDet_and_trace_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {β a ε : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε)
    (hU : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - 1) ≤ ε)
    (hη : (384 * β + 320000 * a) * ε ^ 2 < min (β / 46208) (a / 32) + F.c_R / 12) :
    let H₀ := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let H := curvedQuadHessMat F hNf U β a
    let Y := H₀⁻¹ * (H - H₀)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12))
    η₀ < 1 ∧
    2 * (n : ℝ) * Real.log (1 - η₀) ≤ Real.log H.det - Real.log H₀.det ∧
    Real.log H.det - Real.log H₀.det ≤ 2 * (n : ℝ) * Real.log (1 + η₀) ∧
    ∀ j : ℕ, |(Y ^ (j + 1)).trace| ≤ (n : ℝ) * (3 * η₀) ^ (j + 1) := by
  intro H₀ H Y n η₀
  have hsand := curvedQuadHessMat_smallLink_spectral_sandwich F hNf U hβ ha hε hU
  dsimp only at hsand
  obtain ⟨hc₁, _, hup, hlow⟩ := hsand
  have hη₀_nn : 0 ≤ η₀ := Real.sqrt_nonneg _
  have hη₀_lt : η₀ < 1 := by
    refine (Real.sqrt_lt' one_pos).mpr ?_
    rw [one_pow, div_lt_one hc₁]
    exact hη
  obtain ⟨hH₀_symm, _, _⟩ :=
    curvedQuadHessMat_isSymm_and_quadForm_eq F hNf (fun _ ↦ (1 : G)) hβ.le ha.le
  obtain ⟨hH_symm, _, hH_co⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
  have hcR : 0 < F.c_R / 12 := by
    have := F.hc_R_pos
    positivity
  have hlo_pos : 0 < (1 - η₀) ^ 2 := pow_pos (by linarith) 2
  have hmain := posDef_logDet_and_trace_bounds_of_form_sandwich H₀ H hH₀_symm hH_symm hc₁ hcR
    (fun x ↦ curvedQuadHessMat_one_coercive F hNf hβ ha x) hH_co hlo_pos
    (fun x ↦ hlow hη₀_lt.le x) (fun x ↦ hup x)
  dsimp only at hmain
  obtain ⟨hlog_lo, hlog_hi, htr⟩ := hmain
  refine ⟨hη₀_lt, ?_, ?_, fun j ↦ ?_⟩
  · have h2 : (n : ℝ) * Real.log ((1 - η₀) ^ 2) = 2 * (n : ℝ) * Real.log (1 - η₀) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← h2]
    exact hlog_lo
  · have h2 : (n : ℝ) * Real.log ((1 + η₀) ^ 2) = 2 * (n : ℝ) * Real.log (1 + η₀) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← h2]
    exact hlog_hi
  · refine (htr j).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have hmax_nn : 0 ≤ max (1 - (1 - η₀) ^ 2) ((1 + η₀) ^ 2 - 1) :=
      le_max_of_le_right (by nlinarith)
    have hmax_le : max (1 - (1 - η₀) ^ 2) ((1 + η₀) ^ 2 - 1) ≤ 3 * η₀ :=
      max_le (by nlinarith) (by nlinarith)
    exact pow_le_pow_left₀ hmax_nn hmax_le _

/-- **Every link of the smooth background of a coarse field with links near one is near one.**
    For a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10` and whose links
    are within `ε_V` of one, every link of the tree-fixed smooth background of `V`, extended by
    one on the tree links, is within `27 / 2 * s + ε_V` of one. -/
theorem frobNorm_smoothBackground_sub_one_le_of_links_near_one
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {s ε_V : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hεV_nn : 0 ≤ ε_V) (hεV : ∀ ℓ : Link4D Nc, frobNorm (F.rep.ρ (V ℓ) - 1) ≤ ε_V)
    (e : Link4D Nf) :
    frobNorm (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V) e) - 1) ≤
      27 / 2 * s + ε_V := by
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeOne (covSmoothQuarterNonTree F hNf V) e = 1 := by
      unfold extendTreeOne
      rw [dite_eq_right (not_not.mpr he)]
    rw [h1, F.rep.ρ_one, sub_self, frobNorm_zero]
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 2) hs_nn
    linarith
  · have h1 : extendTreeOne (covSmoothQuarterNonTree F hNf V) e =
        covSmoothQuarterNonTree F hNf V ⟨e, he⟩ := by
      unfold extendTreeOne
      rw [dite_eq_left he]
    rw [h1]
    have hbg := frobNorm_smoothBackground_sub_coarseBlockBg_le F hNf V hs_nn hs10 hs ⟨e, he⟩
    have hblock : frobNorm (F.rep.ρ (coarseBlockBg hNf V ⟨e, he⟩) - 1) ≤ ε_V := by
      unfold coarseBlockBg
      dsimp only
      split_ifs
      · exact hεV _
      · rw [F.rep.ρ_one, sub_self, frobNorm_zero]
        exact hεV_nn
    have hsplit : F.rep.ρ (covSmoothQuarterNonTree F hNf V ⟨e, he⟩) - 1 =
        (F.rep.ρ (covSmoothQuarterNonTree F hNf V ⟨e, he⟩) -
          F.rep.ρ (coarseBlockBg hNf V ⟨e, he⟩)) +
        (F.rep.ρ (coarseBlockBg hNf V ⟨e, he⟩) - 1) := by abel
    rw [hsplit]
    have h3 := frobNorm_add_le
      (F.rep.ρ (covSmoothQuarterNonTree F hNf V ⟨e, he⟩) -
        F.rep.ρ (coarseBlockBg hNf V ⟨e, he⟩))
      (F.rep.ρ (coarseBlockBg hNf V ⟨e, he⟩) - 1)
    linarith

/-- **The determinant ratio and the trace terms at the smooth background of a coarse field with
    links near one.** For a coarse field `V` whose quarter-angle shifts are bounded by
    `s ≤ 1 / 10` and whose links are within `ε_V` of one, the bounds of
    `curvedQuadHessMat_smallLink_logDet_and_trace_bounds` hold at the tree-fixed smooth background
    of `V` with `ε = 27 / 2 * s + ε_V`. -/
theorem curvedQuadHessMat_smoothBackground_logDet_and_trace_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {β a s ε_V : ℝ} (hβ : 0 < β) (ha : 0 < a) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hεV_nn : 0 ≤ ε_V) (hεV : ∀ ℓ : Link4D Nc, frobNorm (F.rep.ρ (V ℓ) - 1) ≤ ε_V)
    (hη : (384 * β + 320000 * a) * (27 / 2 * s + ε_V) ^ 2 <
      min (β / 46208) (a / 32) + F.c_R / 12) :
    let H₀ := curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a
    let H := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
    let Y := H₀⁻¹ * (H - H₀)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * (27 / 2 * s + ε_V) ^ 2) /
      (min (β / 46208) (a / 32) + F.c_R / 12))
    η₀ < 1 ∧
    2 * (n : ℝ) * Real.log (1 - η₀) ≤ Real.log H.det - Real.log H₀.det ∧
    Real.log H.det - Real.log H₀.det ≤ 2 * (n : ℝ) * Real.log (1 + η₀) ∧
    ∀ j : ℕ, |(Y ^ (j + 1)).trace| ≤ (n : ℝ) * (3 * η₀) ^ (j + 1) :=
  curvedQuadHessMat_smallLink_logDet_and_trace_bounds F hNf
    (extendTreeOne (covSmoothQuarterNonTree F hNf V)) hβ ha
    (add_nonneg (mul_nonneg (by norm_num) hs_nn) hεV_nn)
    (fun e ↦ frobNorm_smoothBackground_sub_one_le_of_links_near_one F hNf V hs_nn hs10 hs
      hεV_nn hεV e) hη

end

end Aperanton.TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D
