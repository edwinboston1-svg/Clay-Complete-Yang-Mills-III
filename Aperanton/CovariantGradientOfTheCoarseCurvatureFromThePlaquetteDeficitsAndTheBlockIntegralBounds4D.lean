/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D

/-!
# The covariant gradient of the coarse curvature from the plaquette deficits, and the block
# integrals with no premise on it

The five statements of `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D` and
`BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D` on the block integral at a smooth
coarse background take a bound `η_g` of the covariant gradient of the coarse curvature,

    ∀ z α p q, frobNorm (covCurvGrad F V z α p q) ≤ η_g,

as a premise. This module proves that bound from the plaquette deficits of the coarse field and
states the five again without it.

* `wilsonDeficit_eq_half_frobNorm_sq`: `d - s(g) = (1 / 2) ‖ρ(g) - 1‖²` for a faithful carrier.
* `frobNorm_rep_sub_one_le_of_deficit`: a deficit at most `δ` gives `‖ρ(g) - 1‖ ≤ √(2 δ)`.
* `norm_logVec_le_two_frobNorm`: inside half the chart radius the chart logarithm has norm at
  most `2 ‖ρ(g) - 1‖`.
* `frobNorm_rep_mul_left`, `frobNorm_rep_mul_right`, `frobNorm_rep_conj`: the matrices of the
  carrier leave the Frobenius norm.
* `norm_coarseCurvVec_le_of_deficit`, `frobNorm_coarseCurvMat_le_of_deficit`: with every
  plaquette deficit of the coarse field at most `δ` and `2 √(2 δ)` under the chart radius, the
  coarse curvature has norm at most `2 √(2 δ)`.
* `frobNorm_covCurvGrad_le_of_deficit`: its covariant gradient has norm at most `4 √(2 δ)`.
* `covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_deficit`,
  `stepStapledWeight_wilson_log_ratio_sandwich_of_deficit`,
  `covSmoothQuarter_chartIntegral_absolute_bounds_of_deficit`,
  `stepStapledWeight_wilson_log_ratio_sandwich_relative_of_deficit`,
  `stepStapledWeight_wilson_log_ratio_sandwich_closedForm_of_deficit`: the five statements with
  `η_g = 4 √(2 δ_V)`. Their premise `12 √(2 δ_V) + 8 η_g ≤ 1 / 10` follows from
  `1053 √(2 δ_V) ≤ 1`, and is not asked.
-/

set_option autoImplicit false

namespace Aperanton.CoarseCurvatureFromDeficit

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
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.BlockIntegralRankMTailAndLinearTransport4D
open Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Aperanton.BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D

noncomputable section

/-! ## The coarse curvature and its covariant gradient from the deficits -/

/-- The deficit of a faithful carrier at `g` is half the square of the distance of its matrix
    from the unit matrix. -/
theorem wilsonDeficit_eq_half_frobNorm_sq {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    (d : ℝ) - F.wilsonPlaq g = (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  rwa [h1] at hid

/-- A deficit at most `δ` puts the matrix within `√(2 δ)` of the unit matrix. -/
theorem frobNorm_rep_sub_one_le_of_deficit {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {g : G} {δ : ℝ}
    (hg : (d : ℝ) - F.wilsonPlaq g ≤ δ) :
    frobNorm (F.rep.ρ g - 1) ≤ Real.sqrt (2 * δ) := by
  have hid := wilsonDeficit_eq_half_frobNorm_sq F g
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 ≤ 2 * δ := by linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt

/-- Inside half the chart radius the chart logarithm has norm at most twice the distance of the
    matrix from the unit matrix. -/
theorem norm_logVec_le_two_frobNorm {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {g : G}
    (hg : frobNorm (F.rep.ρ g - 1) < (1 / 2 : ℝ) * faithfulChartExtRadius F) :
    ‖logVec (faithfulRange F) (isClosed_faithfulRange F) (faithfulOnto F g)‖ ≤
      2 * frobNorm (F.rep.ρ g - 1) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hspec := faithfulChartExtRadius_spec F
  have hmem : faithfulOnto F g ∈ expBall H hCl (faithfulChartExtRadius F) := by
    by_contra hout
    have hfloor := hspec.2.2 hspec.1 le_rfl g hout
    have hid := wilsonDeficit_eq_half_frobNorm_sq F g
    have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < ((1 / 2 : ℝ) * faithfulChartExtRadius F) ^ 2 := by
      nlinarith [frobNorm_nonneg (F.rep.ρ g - 1)]
    linarith
  rcases hmem with ⟨X_lie, hX_ball, hX_eq⟩
  let x := (chartToLie H hCl).symm X_lie
  have hx_lt : ‖x‖ < faithfulChartExtRadius F := by
    have h := frobNorm_chartToLie H hCl x
    rw [(chartToLie H hCl).apply_symm_apply] at h
    rw [← h]
    exact hX_ball
  have hx_10 : ‖x‖ ≤ 1 / 10 :=
    hx_lt.le.trans (hspec.2.1.trans (haarChartRadius_le_tenth H hCl))
  have hexp_x : expEucl H hCl x = faithfulOnto F g := by
    unfold expEucl
    rw [(chartToLie H hCl).apply_symm_apply]
    exact hX_eq
  have hlog : logVec H hCl (faithfulOnto F g) = x := by
    rw [← hexp_x, logVec_expEucl H hCl hx_10]
  rw [hlog]
  have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
    rw [norm_zero]
    norm_num
  have hbilip := (expEucl_biLipschitz_tenth H hCl (x₁ := x) (x₂ := 0) hx_10 h0_10).1
  rw [sub_zero, expEucl_zero_mat H hCl] at hbilip
  have hmat : ((expEucl H hCl x).1 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ g :=
    congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) hexp_x
  rw [hmat] at hbilip
  linarith

/-- A matrix of the carrier on the left leaves the Frobenius norm. -/
theorem frobNorm_rep_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M) = frobNorm M := by
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact F.rep.ρ_unitary g
  exact frobNorm_unitary_mul_left ⟨F.rep.ρ g, hu⟩ M

/-- A matrix of the carrier on the right leaves the Frobenius norm. -/
theorem frobNorm_rep_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (M * F.rep.ρ g) = frobNorm M := by
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact F.rep.ρ_unitary g
  exact frobNorm_unitary_mul_right M ⟨F.rep.ρ g, hu⟩

/-- Conjugation by a matrix of the carrier leaves the Frobenius norm. -/
theorem frobNorm_rep_conj {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M * F.rep.ρ g⁻¹) = frobNorm M := by
  rw [frobNorm_rep_mul_right F (F.rep.ρ g * M) g⁻¹, frobNorm_rep_mul_left F g M]

/-- With every plaquette deficit of the coarse field at most `δ`, and `2 √(2 δ)` under the
    chart radius, the coarse curvature vector has norm at most `2 √(2 δ)`. -/
theorem norm_coarseCurvVec_le_of_deficit {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {V : Link4D Nc → G} {δ : ℝ}
    (hrad : 2 * Real.sqrt (2 * δ) < faithfulChartExtRadius F)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ)
    (x : Site4D Nc) (μ ν : Fin 4) :
    ‖coarseCurvVec F V x μ ν‖ ≤ 2 * Real.sqrt (2 * δ) := by
  have key : ∀ p_c : Plaquette4D Nc,
      ‖logVec (faithfulRange F) (isClosed_faithfulRange F)
        (faithfulOnto F (plaquetteHolonomy4D V p_c))‖ ≤ 2 * Real.sqrt (2 * δ) := by
    intro p_c
    have hfn := frobNorm_rep_sub_one_le_of_deficit F (hV p_c)
    exact (norm_logVec_le_two_frobNorm F (by linarith)).trans (by linarith)
  unfold coarseCurvVec
  by_cases hlt : μ < ν
  · simp only [hlt, ↓reduceDIte]
    exact key _
  · by_cases hgt : ν < μ
    · simp only [hlt, hgt, ↓reduceDIte, norm_neg]
      exact key _
    · simp only [hlt, hgt, ↓reduceDIte, norm_zero]
      positivity

/-- The coarse curvature matrix has Frobenius norm at most `2 √(2 δ)`. -/
theorem frobNorm_coarseCurvMat_le_of_deficit {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {V : Link4D Nc → G} {δ : ℝ}
    (hrad : 2 * Real.sqrt (2 * δ) < faithfulChartExtRadius F)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ)
    (x : Site4D Nc) (μ ν : Fin 4) :
    frobNorm (coarseCurvMat F V x μ ν) ≤ 2 * Real.sqrt (2 * δ) := by
  unfold coarseCurvMat
  rw [frobNorm_chartToLie]
  exact norm_coarseCurvVec_le_of_deficit F hrad hV x μ ν

/-- **The covariant gradient of the coarse curvature from the deficits.** With every plaquette
    deficit of the coarse field at most `δ`, and `2 √(2 δ)` under the chart radius, the
    covariant gradient of the coarse curvature has Frobenius norm at most `4 √(2 δ)` at every
    site, along every link and in every plane. -/
theorem frobNorm_covCurvGrad_le_of_deficit {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {V : Link4D Nc → G} {δ : ℝ}
    (hrad : 2 * Real.sqrt (2 * δ) < faithfulChartExtRadius F)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ)
    (x : Site4D Nc) (α μ ν : Fin 4) :
    frobNorm (covCurvGrad F V x α μ ν) ≤ 4 * Real.sqrt (2 * δ) := by
  unfold covCurvGrad
  refine (frobNorm_sub_le _ _).trans ?_
  rw [frobNorm_rep_conj]
  have h1 := frobNorm_coarseCurvMat_le_of_deficit F hrad hV (shiftSite4D x α) μ ν
  have h2 := frobNorm_coarseCurvMat_le_of_deficit F hrad hV x μ ν
  linarith

/-! ## The five statements on the block integral, with no premise on the gradient -/

/-- The sandwich of the ratio of the two block integrals of root 1394, with the bound of the
    covariant gradient of the coarse curvature at `4 √(2 δ_V)` from the plaquette deficits: no
    premise on the gradient. -/
theorem covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_deficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤
              δ_V) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) +
                8 * (4 * Real.sqrt (2 * δ_V))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * (4 * Real.sqrt (2 * δ_V))
          let r_rem_g : ℝ := (56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * h₀_g +
              12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 *
                (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * (4 * Real.sqrt (2 * δ_V)) + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * (4 * Real.sqrt (2 * δ_V)) + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
                Real.exp (-β * ∑ p : Plaquette4D Nf,
                  ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
              ∂(nonTreeHaar4D G Nc Nf)
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block (fun _ ↦ 1) ∧
          (1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) ≤ I_block V / I_block (fun _ ↦ 1) ∧
          I_block V / I_block (fun _ ↦ 1) ≤
            (1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) := by
  intro F
  obtain ⟨C_J, hCJ, h⟩ := covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound G L
      hfaith
  refine ⟨C_J, hCJ, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ hβ ha hδ hrad hδco hrf hrf32 hrfc hθ0 hθ1 V hV hsmall htail
  exact h hNf hβ ha hδ (by positivity) hrad (by linarith [Real.sqrt_nonneg (2 * δ_V)]) hδco hrf
      hrf32 hrfc hθ0 hθ1 hV (fun z α p q ↦ frobNorm_covCurvGrad_le_of_deficit F hrad hV z α p q)
      hsmall htail

/-- The sandwich of the logarithm of the ratio of the two stapled step weights of root 1394,
    with no premise on the covariant gradient of the coarse curvature. -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_of_deficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V r_f θ ε τ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        0 ≤ ε → 0 ≤ τ →
        20 * τ + 3 * ε + (81 / 4 : ℝ) * Real.sqrt (2 * δ_V) < 1 / 2 * r_f →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤
              δ_V) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) +
                8 * (4 * Real.sqrt (2 * δ_V))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * (4 * Real.sqrt (2 * δ_V))
          let r_rem_g : ℝ := (56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * h₀_g +
              12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 *
                (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * (4 * Real.sqrt (2 * δ_V)) + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * (4 * Real.sqrt (2 * δ_V)) + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
            UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
              F.wilsonPlaq a W_wilson V'
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let C_peierls : ℝ := Real.exp (2 * a * (L.repDim : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
            Real.exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2)))
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          0 < W_full V ∧ 0 < W_full (fun _ ↦ 1) ∧ 0 < H_V.det ∧ 0 < H_1.det ∧
          |Real.log (W_full V / W_full (fun _ ↦ 1)) -
              (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) +
              C_peierls / I_block V + C_peierls / I_block (fun _ ↦ 1) := by
  intro F
  obtain ⟨C_J, hCJ, h⟩ := stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound G L hfaith
  refine ⟨C_J, hCJ, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ ε τ hβ ha hδ hrad hδco hrf hrf32 hrfc hθ0 hθ1 hε hτ hchart V
      hV hsmall htail
  exact h hNf hβ ha hδ (by positivity) hrad (by linarith [Real.sqrt_nonneg (2 * δ_V)]) hδco hrf
      hrf32 hrfc hθ0 hθ1 hε hτ hchart hV (fun z α p q ↦ frobNorm_covCurvGrad_le_of_deficit F hrad
      hV z α p q) hsmall htail

/-- The chart integral between its two closed expressions (root 1395), with no premise on the
    covariant gradient of the coarse curvature. -/
theorem covSmoothQuarter_chartIntegral_absolute_bounds_of_deficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤
              δ_V) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) +
                8 * (4 * Real.sqrt (2 * δ_V))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * (4 * Real.sqrt (2 * δ_V))
          let r_rem_g : ℝ := (56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * h₀_g +
              12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 *
                (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * (4 * Real.sqrt (2 * δ_V)) + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * (4 * Real.sqrt (2 * δ_V)) + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
                Real.exp (-β * ∑ p : Plaquette4D Nf,
                  ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
              ∂(nonTreeHaar4D G Nc Nf)
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
          let G_V : ℝ := (2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
            (Real.sqrt H_V.det)⁻¹
          let G_1 : ℝ := (2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
            (Real.sqrt H_1.det)⁻¹
          0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block (fun _ ↦ 1) ∧
          (1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) ≤ I_block V / I_block (fun _ ↦ 1) ∧
          I_block V / I_block (fun _ ↦ 1) ≤
            (1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) ∧
          0 < Z_pref ∧
          Z_pref * Real.exp (-β * S_W - E_tot_g) * ((1 - δ_tail) * G_V) ≤ I_block V ∧
          I_block V ≤ Z_pref * Real.exp (-β * S_W + E_tot_g) * G_V ∧
          Z_pref * Real.exp (-E_tot_1) * ((1 - δ_tail) * G_1) ≤ I_block (fun _ ↦ 1) ∧
          I_block (fun _ ↦ 1) ≤ Z_pref * Real.exp E_tot_1 * G_1 := by
  intro F
  obtain ⟨C_J, hCJ, h⟩ := covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound G L hfaith
  refine ⟨C_J, hCJ, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ hβ ha hδ hrad hδco hrf hrf32 hrfc hθ0 hθ1 V hV hsmall htail
  exact h hNf hβ ha hδ (by positivity) hrad (by linarith [Real.sqrt_nonneg (2 * δ_V)]) hδco hrf
      hrf32 hrfc hθ0 hθ1 hV (fun z α p q ↦ frobNorm_covCurvGrad_le_of_deficit F hrad hV z α p q)
      hsmall htail

/-- The relative form of the sandwich of the two stapled step weights (root 1395), with no
    premise on the covariant gradient of the coarse curvature. -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_relative_of_deficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤
              δ_V) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) +
                8 * (4 * Real.sqrt (2 * δ_V))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * (4 * Real.sqrt (2 * δ_V))
          let r_rem_g : ℝ := (56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * h₀_g +
              12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 *
                (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * (4 * Real.sqrt (2 * δ_V)) + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * (4 * Real.sqrt (2 * δ_V)) + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
            UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
              F.wilsonPlaq a W_wilson V'
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let I_comp : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in (S_cov_of V')ᶜ,
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          0 < W_full V ∧ 0 < W_full (fun _ ↦ 1) ∧ 0 < H_V.det ∧ 0 < H_1.det ∧
          |Real.log (W_full V / W_full (fun _ ↦ 1)) -
              (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) +
              max (I_comp V / I_block V) (I_comp (fun _ ↦ 1) / I_block (fun _ ↦ 1)) := by
  intro F
  obtain ⟨C_J, hCJ, h⟩ := stepStapledWeight_wilson_log_ratio_sandwich_relative G L hfaith
  refine ⟨C_J, hCJ, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ hβ ha hδ hrad hδco hrf hrf32 hrfc hθ0 hθ1 V hV hsmall htail
  exact h hNf hβ ha hδ (by positivity) hrad (by linarith [Real.sqrt_nonneg (2 * δ_V)]) hδco hrf
      hrf32 hrfc hθ0 hθ1 hV (fun z α p q ↦ frobNorm_covCurvGrad_le_of_deficit F hrad hV z α p q)
      hsmall htail

/-- The closed form of the sandwich of the two stapled step weights (root 1395), with no
    premise on the covariant gradient of the coarse curvature. -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_closedForm_of_deficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V r_f θ ε τ s r : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        0 ≤ ε → 0 < τ → 12 * ε ≤ τ → 0 < r → 0 ≤ s → s ≤ 1 / 10 →
        20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤
              δ_V) →
          (∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
            ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) +
                8 * (4 * Real.sqrt (2 * δ_V))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * (4 * Real.sqrt (2 * δ_V))
          let r_rem_g : ℝ := (56 * δ_V + 8 * (4 * Real.sqrt (2 * δ_V))) + 30 * r_f * h₀_g +
              12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 *
                (4 * Real.sqrt (2 * δ_V)) + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * (4 * Real.sqrt (2 * δ_V)) + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * (4 * Real.sqrt (2 * δ_V)) + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
            UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
              F.wilsonPlaq a W_wilson V'
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let Cap : ℝ := chartComplementCap G F Nc a β ε τ r
          let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          let L_V : ℝ := Z_pref * Real.exp (-β * S_W - E_tot_g) *
            ((1 - δ_tail) * ((2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
              (Real.sqrt H_V.det)⁻¹))
          let L_1 : ℝ := Z_pref * Real.exp (-E_tot_1) *
            ((1 - δ_tail) * ((2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
              (Real.sqrt H_1.det)⁻¹))
          0 < W_full V ∧ 0 < W_full (fun _ ↦ 1) ∧ 0 < H_V.det ∧ 0 < H_1.det ∧
          0 < L_V ∧ L_V ≤ I_block V ∧ 0 < L_1 ∧ L_1 ≤ I_block (fun _ ↦ 1) ∧
          |Real.log (W_full V / W_full (fun _ ↦ 1)) -
              (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) +
              max (Cap / L_V) (Cap / L_1) := by
  intro F
  obtain ⟨C_J, hCJ, h⟩ := stepStapledWeight_wilson_log_ratio_sandwich_closedForm G L hfaith
  refine ⟨C_J, hCJ, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V r_f θ ε τ s r hβ ha hδ hrad hδco hrf hrf32 hrfc hθ0 hθ1 hε hτ h12
      hr hs hs10 hchart V hV hshift hsmall htail
  exact h hNf hβ ha hδ (by positivity) hrad (by linarith [Real.sqrt_nonneg (2 * δ_V)]) hδco hrf
      hrf32 hrfc hθ0 hθ1 hε hτ h12 hr hs hs10 hchart hV hshift (fun z α p q ↦
      frobNorm_covCurvGrad_le_of_deficit F hrad hV z α p q) hsmall htail

end

end Aperanton.CoarseCurvatureFromDeficit
