/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockIntegralRankMTailAndLinearTransport4D

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Curved Block Integral Completion: General Curvature Gradients (`η_g`), Arbitrary Large-Gauge Spectral Transport, Exact Gauge Invariance of `det(H_U)`, and End-to-End Full `stepStapledWeight` Effective-Action Sandwich (`CBIF`)

Namespace `Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D`.
Imports `BlockIntegralRankMTailAndLinearTransport4D` (`BIRT1`–`BIRT4`) and root 1390
(`CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D`, including
`blockIntegrand_le_of_not_mem_chartSet`, `frobNorm_smoothBackground_sub_coarseBlockBg_le`,
and `stepStapledChartPart_between_chartSet_integrals`).

Closes all three remaining Item-1 obligations directly on the genuine Wilson + stapled block
integral:

1. **`CBIF1` — General Smooth Curved Coarse Backgrounds (`‖covCurvGrad‖_F ≤ η_g`, NO `covCurvGrad = 0`!):**
   * `covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound` (`CBIF1a`):
     lifts `CSGK4a` from covariantly constant backgrounds (`covCurvGrad = 0`) to arbitrary smooth
     coarse backgrounds obeying `∀ z α p q, frobNorm (covCurvGrad F V z α p q) ≤ η_g`.
   * `covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound` (`CBIF1b`):
     lifts `BIRT2b` (`covSmoothQuarter_rankMTail_sandwich_of_simple`) to arbitrary smooth coarse
     backgrounds (`‖covCurvGrad‖_F ≤ η_g`), discharging `hco_V` (root 1390), `hco_1` (root 1389),
     and `hlog_J` (simple Lie carrier) simultaneously with the exponential-volume rank-`m`
     product-ball Gaussian tail `δ_tail = |I| · (1 - θ)^(-m/2) · exp(-(θ c / 2) r_f²)`.

2. **`CBIF2` — Arbitrary Large-Gauge Spectral Sandwich, `CGDE4a` Linear Transport, and Exact Gauge Invariance of `det(curvedQuadHessMat)`:**
   * `curvedQuadHessMat_twoBg_spectral_sandwich` (`CBIF2a`):
     extends `BIRT3a` from `U₀ = 1` to **any two** fine backgrounds `U, U₀ : Link4D Nf → G` with
     `∀ e, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε` and `c₀`-coercive `H_{U₀}`, with the
     same `Nc`-independent constant `η₀ = √(((384 β + 320000 a) ε²) / c₀)`.
   * `curvedQuadHessMat_smoothBg_vs_coarseBlockBg_linearTransport_detRatio` (`CBIF2b`):
     combines `CBIF2a` with root 1390's `frobNorm_smoothBackground_sub_coarseBlockBg_le`
     (`ε = (27/2) s`, NO small-link hypothesis on `V`!) and
     `curvedQuadHessMat_coercive_of_intraBlock_near_one` at `coarseBlockBg hNf V` (`δ = 0`,
     `c_V = min (β / 2691840) (a / 192) + F.c_R / 12`) to feed `CGDE4a`
     (`posDef_linearTransport_half_thirdOrder_bound`) directly on `log(det H_{U_V} / det H_{B_V})`
     for arbitrary large-gauge coarse fields `V : Link4D Nc → G`.
   * `curvedQuadHessMat_gaugeTransform_det_eq` (`CBIF2c`):
     for **every** fine gauge transformation `g : Site4D Nf → G` and every background `U`,
     constructs the block-diagonal orthogonal matrix `Q_g` (`Q_gᵀ Q_g = 1`) implementing
     endpoint `Ad_{g(shiftSite4D e.1 e.2)}` conjugation on non-tree fluctuations, proving via
     `CQSF1c` and `CSGK3c` that `Q_gᵀ * H_{g·U} * Q_g = H_U` and hence **`det(H_{g·U}) = det(H_U)`**
     identically.

3. **`CBIF3` — Concrete Peierls Complement Bound & End-to-End Full `stepStapledWeight` Effective-Action Sandwich:**
   * `setIntegral_compl_chartSet_wilson_le_peierls` (`CBIF3a`):
     integrates root 1390's `blockIntegrand_le_of_not_mem_chartSet` against the probability
     measure `nonTreeHaar4D G Nc Nf` to bound `∫_{S_cov(r_f, V)ᶜ}` of the genuine Wilson + stapled
     block integrand by `exp (2 * a * d * |L_c|) * exp (-(min (β * ε² / 2) (a * τ²)))`.
   * `stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound` (`CBIF3b`):
     unifies `CBIF1b`, `CBIF3a`, `BIRT4`, and tree-gauge Fubini
     (`integral_linkHaar4D_eq_nonTree_integral`) into a single end-to-end two-sided
     effective-action log-ratio sandwich for the **full** Wilson + stapled block RG weight
     `stepStapledWeight G F.wilsonPlaq a (fun U ↦ exp (-β * S_W(U))) V / stepStapledWeight ... 1`
     with zero `covCurvGrad = 0`, zero `hco_V`, zero `hco_1`, zero `hlog_J`, exponential-volume
     rank-`m` Gaussian tail, and explicit Peierls complement control.
-/

set_option autoImplicit false

namespace Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D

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

noncomputable section

/-! ## Shared Local Matrix, Coordinate, & Carrier Helpers -/

private noncomputable def coordIdxEquiv_cbif (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def fluctToCoord_cbif (I : Type*) [Fintype I] (m : ℕ)
    (ξ : I → EuclideanSpace ℝ (Fin m)) : Fin (Fintype.card I * m) → ℝ :=
  fun k ↦ (ξ ((coordIdxEquiv_cbif I m).symm k).1).ofLp ((coordIdxEquiv_cbif I m).symm k).2

private lemma frobNorm_rep_mul_left_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M) = frobNorm M := by
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact F.rep.ρ_unitary g
  exact frobNorm_unitary_mul_left ⟨F.rep.ρ g, hu⟩ M

private lemma frobNorm_rep_mul_right_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (M * F.rep.ρ g) = frobNorm M := by
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact F.rep.ρ_unitary g
  exact frobNorm_unitary_mul_right M ⟨F.rep.ρ g, hu⟩

private lemma rep_inv_eq_conjTranspose_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g⁻¹ = (F.rep.ρ g)ᴴ := by
  calc F.rep.ρ g⁻¹ = F.rep.ρ g⁻¹ * (F.rep.ρ g * (F.rep.ρ g)ᴴ) := by
        rw [F.rep.ρ_unitary g, Matrix.mul_one]
    _ = (F.rep.ρ g⁻¹ * F.rep.ρ g) * (F.rep.ρ g)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (F.rep.ρ g)ᴴ := by
        rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]

private lemma frobNorm_rep_sub_inv_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ g⁻¹ - F.rep.ρ h⁻¹) = frobNorm (F.rep.ρ g - F.rep.ρ h) := by
  rw [rep_inv_eq_conjTranspose_cbif, rep_inv_eq_conjTranspose_cbif,
    ← Matrix.conjTranspose_sub, frobNorm_conjTranspose]

private lemma frobNorm_rep_mul_sub_mul_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g₁ g₂ h₁ h₂ : G) :
    frobNorm (F.rep.ρ (g₁ * g₂) - F.rep.ρ (h₁ * h₂)) ≤
      frobNorm (F.rep.ρ g₁ - F.rep.ρ h₁) + frobNorm (F.rep.ρ g₂ - F.rep.ρ h₂) := by
  have hsp : F.rep.ρ (g₁ * g₂) - F.rep.ρ (h₁ * h₂) =
      (F.rep.ρ g₁ - F.rep.ρ h₁) * F.rep.ρ g₂ + F.rep.ρ h₁ * (F.rep.ρ g₂ - F.rep.ρ h₂) := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsp]
  have ht := frobNorm_add_le ((F.rep.ρ g₁ - F.rep.ρ h₁) * F.rep.ρ g₂)
    (F.rep.ρ h₁ * (F.rep.ρ g₂ - F.rep.ρ h₂))
  rw [frobNorm_rep_mul_right_cbif, frobNorm_rep_mul_left_cbif] at ht
  exact ht

private lemma frobNorm_conj_diff_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g h : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M * F.rep.ρ g⁻¹ - F.rep.ρ h * M * F.rep.ρ h⁻¹) ≤
      2 * frobNorm (F.rep.ρ g - F.rep.ρ h) * frobNorm M := by
  have hsp : F.rep.ρ g * M * F.rep.ρ g⁻¹ - F.rep.ρ h * M * F.rep.ρ h⁻¹ =
      (F.rep.ρ g - F.rep.ρ h) * M * F.rep.ρ g⁻¹ +
      F.rep.ρ h * (M * (F.rep.ρ g⁻¹ - F.rep.ρ h⁻¹)) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]; abel
  rw [hsp]
  have ht := frobNorm_add_le ((F.rep.ρ g - F.rep.ρ h) * M * F.rep.ρ g⁻¹)
    (F.rep.ρ h * (M * (F.rep.ρ g⁻¹ - F.rep.ρ h⁻¹)))
  rw [frobNorm_rep_mul_right_cbif, frobNorm_rep_mul_left_cbif] at ht
  have h1 := frobNorm_mul_le (F.rep.ρ g - F.rep.ρ h) M
  have h2 := frobNorm_mul_le M (F.rep.ρ g⁻¹ - F.rep.ρ h⁻¹)
  rw [frobNorm_rep_sub_inv_cbif] at h2
  linarith only [ht, h1, h2]

private lemma frobNorm_abs_sub_le_cbif {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  rw [abs_le]
  have h1 : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
    have := frobNorm_add_le (A - B) B
    rwa [sub_add_cancel] at this
  have h2 : frobNorm B ≤ frobNorm (B - A) + frobNorm A := by
    have := frobNorm_add_le (B - A) A
    rwa [sub_add_cancel] at this
  have hneg : frobNorm (B - A) = frobNorm (A - B) := by
    rw [show B - A = -(A - B) by abel, frobNorm_neg]
  rw [hneg] at h2
  constructor <;> linarith

private lemma wilsonDefect_eq_half_frobNorm_sq_cbif {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    (d : ℝ) - F.wilsonPlaq g = (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  rwa [h1] at hid

private lemma skew_exp_sub_one_le_cbif {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hskew : Xᴴ = -X) :
    frobNorm (NormedSpace.exp X - 1) ≤ frobNorm X := by
  have hskew_smul : ∀ s : ℝ, (s • X)ᴴ = -(s • X) := fun s ↦ by
    change ((s : ℂ) • X)ᴴ = -((s : ℂ) • X)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew, smul_neg]
  have hunit_mul : ∀ s : ℝ, frobNorm (X * NormedSpace.exp (s • X)) = frobNorm X := fun s ↦
    frobNorm_unitary_mul_right X (expUnitary (s • X) (hskew_smul s))
  let g₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp (t • X) - 1
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (X * NormedSpace.exp (s • X)) s := fun s ↦
    (hasDerivAt_exp_smul_const' X s).sub_const (1 : Matrix (Fin d) (Fin d) ℂ)
  have hftc : ∫ s in (0 : ℝ)..1, X * NormedSpace.exp (s • X) = g₁ 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g₁) (f' := fun s ↦ X * NormedSpace.exp (s • X)) (a := 0) (b := 1)
      (fun s _ ↦ hg₁_deriv s)
      ((continuous_const.mul (continuous_exp_smul X)).intervalIntegrable 0 1)
    have hg0 : g₁ 0 = 0 := by simp [g₁, NormedSpace.exp_zero]
    rw [hg0, sub_zero] at h
    exact h
  have hg1 : g₁ 1 = NormedSpace.exp X - 1 := by simp [g₁]
  rw [← hg1, ← hftc, frobNorm_eq_frob]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := frobNorm X) fun s _ ↦ by
      rw [← frobNorm_eq_frob, hunit_mul s]
  simpa using hle

private lemma logVec_norm_le_two_frobNorm_cbif {G : Type*} [Group G] [TopologicalSpace G]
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
    have hid := wilsonDefect_eq_half_frobNorm_sq_cbif F g
    have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < ((1 / 2 : ℝ) * faithfulChartExtRadius F) ^ 2 := by
      nlinarith [frobNorm_nonneg (F.rep.ρ g - 1)]
    linarith
  rcases hmem with ⟨X_lie, hX_ball, hX_eq⟩
  let x := (chartToLie H hCl).symm X_lie
  have hx_lt : ‖x‖ < faithfulChartExtRadius F := by
    have h := frobNorm_chartToLie H hCl x
    rw [(chartToLie H hCl).apply_symm_apply] at h
    rw [← h]; exact hX_ball
  have hx_10 : ‖x‖ ≤ 1 / 10 :=
    hx_lt.le.trans (hspec.2.1.trans (haarChartRadius_le_tenth H hCl))
  have hexp_x : expEucl H hCl x = faithfulOnto F g := by
    unfold expEucl; rw [(chartToLie H hCl).apply_symm_apply]; exact hX_eq
  have hlog : logVec H hCl (faithfulOnto F g) = x := by
    rw [← hexp_x, logVec_expEucl H hCl hx_10]
  rw [hlog]
  have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
    rw [norm_zero]; norm_num
  have hbilip := (expEucl_biLipschitz_tenth H hCl (x₁ := x) (x₂ := 0) hx_10 h0_10).1
  rw [sub_zero, expEucl_zero_mat H hCl] at hbilip
  have hmat : ((expEucl H hCl x).1 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ g :=
    congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) hexp_x
  rw [hmat] at hbilip
  linarith

private lemma frobNorm_smoothQuarterLinShift_le_cbif
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {V : Link4D Nc → G} {δ_V : ℝ} (_hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hcurv_le : ∀ ρ : Fin 4, ‖coarseCurvVec F V x μ ρ‖ ≤ M := fun ρ ↦ by
    unfold coarseCurvVec
    have hfn_sp : ∀ (p q : Fin 4) (h : p < q),
        ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)))‖ ≤ M :=
      fun p q h ↦ by
        have hid := wilsonDefect_eq_half_frobNorm_sq_cbif F (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩))
        have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ≤
            Real.sqrt (2 * δ_V) := by
          have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ^ 2 ≤
              2 * δ_V := by linarith [hV (x, ⟨(p, q), h⟩)]
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
        have h2 := logVec_norm_le_two_frobNorm_cbif F (g := plaquetteHolonomy4D V (x, ⟨(p, q), h⟩))
          (by linarith)
        exact h2.trans (by dsimp only [M]; linarith)
    by_cases h1 : μ < ρ
    · simp only [h1, ↓reduceDIte]; exact hfn_sp μ ρ h1
    · by_cases h2 : ρ < μ
      · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact hfn_sp ρ μ h2
      · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
  unfold smoothQuarterLinShift
  have hdiag : quarterCoeff (η μ) (η μ) • coarseCurvVec F V x μ μ = 0 := by
    unfold coarseCurvVec; simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), hdiag, zero_add]
  calc ‖∑ ρ ∈ Finset.univ.erase μ, quarterCoeff (η μ) (η ρ) • coarseCurvVec F V x μ ρ‖
      ≤ ∑ ρ ∈ Finset.univ.erase μ, ‖quarterCoeff (η μ) (η ρ) • coarseCurvVec F V x μ ρ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ρ ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hq : |quarterCoeff (η μ) (η ρ)| ≤ 1 / 4 := by
          cases η μ <;> cases η ρ <;> norm_num [quarterCoeff]
        exact mul_le_mul hq (hcurv_le ρ) (norm_nonneg _) (by norm_num)
    _ = (3 / 4 : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by dsimp only [M]; ring

private lemma exitLink_notMem_treeLinkFinset_cbif {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) (hη : η μ = true) :
    (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  unfold intraBlockTreeLink at ht
  have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
      (blockSiteEquiv hNf) (x, η) := congrArg Prod.fst ht
  have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
  have hpair := (blockSiteEquiv hNf).injective hsite
  have hpar : treeParentParity t.parity.1 = η := congrArg Prod.snd hpair
  have hfalse : η μ = false := by
    rw [← hpar, ← hax]
    simp [treeParentParity]
  rw [hη] at hfalse
  exact Bool.false_ne_true hfalse.symm

private lemma extendTreeOne_coarseBlockBg_apply_cbif {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeOne (coarseBlockBg hNf V) (blockSite4D (Nf := Nf) x η, μ) =
      if η μ then V (x, μ) else 1 := by
  cases hη : η μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold extendTreeOne
    by_cases he : (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; unfold coarseBlockBg
      have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
        (blockSiteEquiv hNf).left_inv (x, η)
      simp [hs, hη]
    · simp only [he, ↓reduceDIte]
  · simp only [↓reduceIte]
    have hnot := exitLink_notMem_treeLinkFinset_cbif hNf x η μ hη
    unfold extendTreeOne; simp only [hnot]; unfold coarseBlockBg
    have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
      (blockSiteEquiv hNf).left_inv (x, η)
    simp [hs, hη]

private lemma freeLinkPartition_anti_cbif
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) :
    freeLinkPartition G F a₂ ≤ freeLinkPartition G F a₁ := by
  unfold freeLinkPartition
  have hcont : ∀ c : ℝ, Continuous fun u : G ↦ Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u)) :=
    fun c ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq))
  refine integral_mono ((hcont a₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hcont a₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun u ↦ ?_
  have hdef : 0 ≤ (d : ℝ) - F.wilsonPlaq u := by
    rw [wilsonDefect_eq_half_frobNorm_sq_cbif F u]; positivity
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma two_exp_lin_err_cbif {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hA₁ : frobNorm A₁ ≤ r) (hA₂ : frobNorm A₂ ≤ r)
    (hsk₂ : A₂ᴴ = -A₂) :
    frobNorm (NormedSpace.exp A₁ * NormedSpace.exp A₂ - (1 + (A₁ + A₂))) ≤ 4 * r ^ 2 := by
  have hR : ∀ (A : Matrix (Fin d) (Fin d) ℂ), frobNorm A ≤ r →
      frobNorm (NormedSpace.exp A - (1 + A)) ≤ r ^ 2 := fun A hA ↦ by
    have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
    have ht2 : expTaylorPoly 2 A = 1 + A := by
      unfold expTaylorPoly
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [ht2] at hrem
    have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
    rw [hf2] at hrem
    have hexp : Real.exp (frobNorm A) ≤ 2 :=
      (Real.exp_le_exp.mpr (hA.trans (by linarith : r ≤ 1 / 2))).trans
        (by
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)])
    have hp2 : frobNorm A ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hA 2
    nlinarith [sq_nonneg r, sq_nonneg (frobNorm A)]
  set R₁ := NormedSpace.exp A₁ - (1 + A₁)
  set R₂ := NormedSpace.exp A₂ - (1 + A₂)
  have hR₁ : frobNorm R₁ ≤ r ^ 2 := hR A₁ hA₁
  have hR₂ : frobNorm R₂ ≤ r ^ 2 := hR A₂ hA₂
  have hsp : NormedSpace.exp A₁ * NormedSpace.exp A₂ - (1 + (A₁ + A₂)) =
      R₁ * NormedSpace.exp A₂ + (1 + A₁) * R₂ + A₁ * A₂ := by
    dsimp only [R₁, R₂]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  rw [hsp]
  have hb1 : frobNorm (R₁ * NormedSpace.exp A₂) ≤ r ^ 2 := by
    have hu : NormedSpace.exp A₂ = (expUnitary A₂ hsk₂).1 := rfl
    rw [hu, frobNorm_unitary_mul_right R₁ (expUnitary A₂ hsk₂)]
    exact hR₁
  have hb2 : frobNorm ((1 + A₁) * R₂) ≤ (5 / 4 : ℝ) * r ^ 2 := by
    have h1 : (1 + A₁) * R₂ = R₂ + A₁ * R₂ := by rw [Matrix.add_mul, Matrix.one_mul]
    rw [h1]
    have ht := frobNorm_add_le R₂ (A₁ * R₂)
    have hm := (frobNorm_mul_le A₁ R₂).trans
      (mul_le_mul hA₁ hR₂ (frobNorm_nonneg _) hr0)
    nlinarith [sq_nonneg r]
  have hb3 : frobNorm (A₁ * A₂) ≤ r ^ 2 :=
    (frobNorm_mul_le A₁ A₂).trans
      ((mul_le_mul hA₁ hA₂ (frobNorm_nonneg _) hr0).trans_eq (sq r).symm)
  have ht1 := frobNorm_add_le (R₁ * NormedSpace.exp A₂ + (1 + A₁) * R₂) (A₁ * A₂)
  have ht2 := frobNorm_add_le (R₁ * NormedSpace.exp A₂) ((1 + A₁) * R₂)
  linarith only [ht1, ht2, hb1, hb2, hb3, sq_nonneg r]

/-! ## Section 1 (`CBIF1`): General Smooth Curved Background (`‖covCurvGrad‖_F ≤ η_g`) Pullback & Rank-`m` Sandwich -/

section CBIF1

private lemma measurePreserving_fluctToCoord_cbif (I : Type*) [Fintype I] (m : ℕ) :
    let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin (Fintype.card I * m) → ℝ) :=
      (euclFlattenEquiv I m).trans
        (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cbif I m) (MeasurableEquiv.refl ℝ))
    (∀ ξ : I → EuclideanSpace ℝ (Fin m), e_meas ξ = fluctToCoord_cbif I m ξ) ∧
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
            refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl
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
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cbif I m) (MeasurableEquiv.refl ℝ))
      volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (coordIdxEquiv_cbif I m)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  refine ⟨fun ξ ↦ ?_, hmp2.comp hmp1⟩
  funext k
  have h := (Fintype.equivFin I).symm_apply_apply ((coordIdxEquiv_cbif I m).symm k).1
  exact congrArg (fun i ↦ (ξ i).ofLp ((coordIdxEquiv_cbif I m).symm k).2) h

set_option maxHeartbeats 1600000 in
-- Large finite sum over 24 permutations and 8 face offsets plus 2nd-order Taylor remainder algebra.
/-- **`CBIF1a` (`covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound`):**
    Complete generalization of `CSGK4a` (`covSmoothQuarter_normalized_stapledSaddle_pullback`)
    from covariantly constant coarse curvature (`covCurvGrad = 0`) to **arbitrary** smooth curved
    coarse backgrounds `V : Link4D Nc → G` satisfying `∀ z α p q, frobNorm (covCurvGrad F V z α p q) ≤ η_g`
    (`η_g ≥ 0`, NO `covCurvGrad = 0` hypothesis, NO global gauge fixing, arbitrarily large `V(x, μ) ∈ G`). -/
theorem covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V η_g r_f r_J C_J : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V) (hη_nn : 0 ≤ η_g)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hgrad : ∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g)
    (hsmall_tot : 200 * r_f ^ 2 +
      ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let I := Site4D Nc × CellNonTreeIdx
    let W_cov := covSmoothQuarterNonTree F hNf V
    let U_nt := extendTreeOne W_cov
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
    let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
    let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
    let E_link_g : ℝ := 2 * ε_link_g * L_free +
      a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
      (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
        16 * δ_V ^ 2)
    let E_wilson_g : ℝ := β * (E_rel_g +
      (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf, faithfulOnto F ((W_cov w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let B_fluct : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_f }
    let Q_tot : (I → E) → ℝ := fun ξ ↦
      let X_e : Link4D Nf → E := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
      let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) +
      (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) +
      (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
    let I_gauss : ℝ := ∫ ξ in B_fluct, Real.exp (-Q_tot ξ) ∂volume
    let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
    Z_pref * Real.exp (-β * S_W - E_tot_g) * I_gauss ≤
      (∫ W in S_cov,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ∧
    (∫ W in S_cov,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      Z_pref * Real.exp (-β * S_W + E_tot_g) * I_gauss := by
  intro H hCl E I W_cov U_nt S_W L_free h₀_g r_rem_g ε_link_g E_link_g E_rel_g E_wilson_g E_tot_g
    S_cov B_fluct Q_tot I_gauss Z_pref
  have hδ_10' : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  have ha_pos : 0 < a := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZh_pos : 0 < freeLinkPartition G F (a / 2) := (freeLinkPartition_pos G F (a / 2)).1
  have hL_nn : 0 ≤ L_free :=
    Real.log_nonneg ((one_le_div hZa_pos).mpr (freeLinkPartition_anti_cbif G F (by linarith)))
  let F_int : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
  have hF_cont : Continuous F_int := by
    dsimp only [F_int]
    have hext : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦ extendTreeOne W) :=
      continuous_pi fun e ↦ by
        unfold extendTreeOne
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [dite_eq_left he]
          exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
        · simp only [he, ↓reduceDIte]; exact continuous_const
    have hker : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V) :=
      (continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V).comp hext
    have hact : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
        ∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) :=
      continuous_finsetSum _ fun p _ ↦ continuous_const.sub
        (F.continuous_wilsonPlaq.comp
          ((continuous_plaquetteHolonomy4D G p).comp hext))
    exact hker.mul (Real.continuous_exp.comp (continuous_const.mul hact))
  have hpull := faithfulNonTreeSaddlePullback F hNf W_cov hF_cont hrf_pos hrf_chart
  have hcfg_eq_e : ∀ ξ : I → E,
      extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦
        W_cov w * (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) =
      rightExpPerturb F U_nt (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) := by
    intro ξ; funext e
    unfold rightExpPerturb extendTreeOne extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hU : U_nt e = W_cov ⟨e, he⟩ := by
        dsimp only [U_nt]; unfold extendTreeOne; rw [dite_eq_left he]
      rw [hU, dite_eq_left he, dite_eq_left he]
    · simp only [he, ↓reduceDIte, U_nt, extendTreeOne]
      have h1 : (faithfulHomeomorph F).symm (expEucl H hCl (0 : E)) = 1 := by
        apply F.faithful
        have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (0 : E))
        have hmat : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (0 : E))) =
            ((expEucl H hCl (0 : E)).1 : Matrix (Fin d) (Fin d) ℂ) :=
          congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hmat, expEucl_zero_mat H hCl, F.rep.ρ_one]
      rw [h1, mul_one]
  have hcfg_eq_lie : ∀ ξ : I → E,
      rightExpPerturb F U_nt (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) =
      rightExpPerturbLie F U_nt (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) := by
    intro ξ; funext e
    unfold rightExpPerturb rightExpPerturbLie treeZeroLieEmbed extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, not_false_eq_true, ↓reduceDIte, Function.comp_apply]
      refine congrArg (fun g ↦ U_nt e * g) ?_
      apply F.faithful; rw [rep_expElemFaithful]
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    · simp only [he, ↓reduceDIte]
      congr 1; apply F.faithful; rw [rep_expElemFaithful]
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (0 : E))
      have hmat : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (0 : E))) =
          ((expEucl H hCl (0 : E)).1 : Matrix (Fin d) (Fin d) ℂ) :=
        congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      rw [hmat, expEucl_zero_mat H hCl]; exact NormedSpace.exp_zero.symm
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hM_60 : M ≤ 1 / 60 := by dsimp only [M]; linarith
  have hsh_bd : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ α‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) :=
    frobNorm_smoothQuarterLinShift_le_cbif F hδ_nn hrad hV
  have hsh4 : 4 * ((3 / 2 : ℝ) * Real.sqrt (2 * δ_V)) ≤ 1 := by linarith
  -- (1) Fine plaquette background bound: `‖ρ(P_f(U_nt)) - 1‖_F ≤ 3 √(2 δ_V) + 2 η_g`.
  have hU_nt_bg : ∀ p : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt p) - 1) ≤ 3 * Real.sqrt (2 * δ_V) + 2 * η_g := by
    intro ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hnt_eq : U_nt = gaugeTransform4D (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V))
        (covSmoothQuarterConfig F hNf V) := by
      funext e; dsimp only [U_nt, W_cov]; unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he]; rfl
      · simp only [he, ↓reduceDIte]
        rcases Finset.mem_image.mp (not_not.mp he) with ⟨t, _, rfl⟩
        exact (intraBlockTreeGauge_fixes_tree hNf (covSmoothQuarterConfig F hNf V) t).symm
    have hconj_fn : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt (y, ⟨(μ, ν), hlt⟩)) - 1) =
        frobNorm (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (y, ⟨(μ, ν), hlt⟩)) - 1) := by
      set g_tr := intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
      rw [hnt_eq, plaquetteHolonomy4D_gaugeTransform]
      have hsub : F.rep.ρ (g_tr y * plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (y, ⟨(μ, ν), hlt⟩) * (g_tr y)⁻¹) - 1 =
          F.rep.ρ (g_tr y) * (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (y, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (g_tr y)⁻¹ := by
        have hgg : F.rep.ρ (g_tr y) * F.rep.ρ (g_tr y)⁻¹ = 1 := by
          rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
        rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgg]
      rw [hsub, frobNorm_rep_mul_right_cbif, frobNorm_rep_mul_left_cbif]
    rw [hconj_fn]
    set x := ((blockSiteEquiv hNf).symm y).1
    set η := ((blockSiteEquiv hNf).symm y).2
    have hy_eq : blockSite4D (Nf := Nf) x η = y := (blockSiteEquiv hNf).right_inv y
    rw [← hy_eq]
    have happ := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10' hV x η hlt
    have hgrad_bd : (1 / 4 : ℝ) *
        ((∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) +
         (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))) ≤ 2 * η_g := by
      have hs1 : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) ≤ 4 * η_g := by
        calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ))
            ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad x μ ν ρ
          _ = 4 * η_g := by simp [Finset.sum_const, nsmul_eq_mul]
      have hs2 : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ)) ≤ 4 * η_g := by
        calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))
            ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad x ν μ ρ
          _ = 4 * η_g := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith only [hs1, hs2]
    have hcurv_M : frobNorm (coarseCurvMat F V x μ ν) ≤ M := by
      unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      simp only [hlt, ↓reduceDIte]
      have hid := wilsonDefect_eq_half_frobNorm_sq_cbif F
        (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
      have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (x, ⟨(μ, ν), hlt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      exact (logVec_norm_le_two_frobNorm_cbif F (by linarith)).trans (by dsimp only [M]; linarith)
    have hq_bd : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
      change frobNorm ((1 / 4 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      dsimp only [M] at hcurv_M; linarith
    have hsp : F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 =
        (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) +
        ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν := by abel
    rw [hsp]
    have h400 : 400 * δ_V ≤ 2 * Real.sqrt (2 * δ_V) := by
      have hsq : Real.sqrt (2 * δ_V) * Real.sqrt (2 * δ_V) = 2 * δ_V :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * δ_V)]
    have ht := frobNorm_add_le
      (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
        (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν)
      (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν)
    linarith only [ht, happ, hgrad_bd, hq_bd, h400, Real.sqrt_nonneg (2 * δ_V)]
  -- (2) Shared exact stapled-path split via `CQSF3a′`: `P_L * E_2 * P_R⁻¹` within `8 * η_g` of `P_L * E_2 * P_L⁻¹`.
  let U_cov := covSmoothQuarterConfig F hNf V
  let E_el : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun x ζ α ↦
    (faithfulHomeomorph F).symm
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
  have hpath_split : ∀ (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (_hη : η ∈ faceOffsets4D μ)
      (σ : Equiv.Perm (Fin 4)),
      let P_L := fwdTransPath U_cov (dblSite4D x) η σ
      frobNorm (F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) -
        F.rep.ρ (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ) * P_L⁻¹)) ≤ 8 * η_g := by
    intro x μ η hη σ P_L
    let P_R := V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹
    have hgauge : U_nt = gaugeTransform4D (intraBlockTreeGauge hNf U_cov) U_cov := by
      funext e; dsimp only [U_nt, W_cov]; unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he]; rfl
      · simp only [he, ↓reduceDIte]
        rcases Finset.mem_image.mp (not_not.mp he) with ⟨t, _, rfl⟩
        exact (intraBlockTreeGauge_fixes_tree hNf U_cov t).symm
    have hgt := stapledPathHolonomy_gaugeTransform hNf (intraBlockTreeGauge hNf U_cov) U_cov
      (x, μ) η σ
    have hg1 : ∀ z : Site4D Nc, intraBlockTreeGauge hNf U_cov (dblSite4D z) = 1 := fun z ↦ by
      unfold intraBlockTreeGauge
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
        funext γ; simp [blockSite4D]
      have hbs0 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) z (fun _ ↦ false)) = (z, fun _ ↦ false) :=
        (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
      rw [h0, hbs0]; simp [fwdTransPath, condStepHol]
    have hcg : ∀ z : Site4D Nc, coarseGaugeOf (intraBlockTreeGauge hNf U_cov) z = 1 := fun z ↦ hg1 z
    have hημ : η μ = false := (Finset.mem_filter.mp hη).2
    have hlong : longTwoStep U_cov (blockSite4D x η) μ =
        E_el x η μ * E_el x (Function.update η μ true) μ * V (x, μ) := by
      unfold longTwoStep
      have hsh : shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
          blockSite4D (Nf := Nf) x (Function.update η μ true) := by
        funext ρ; by_cases hρ : ρ = μ
        · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hημ]
        · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
      rw [hsh]; dsimp only [U_cov, covSmoothQuarterConfig, E_el]
      have hbs3 : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
        (blockSiteEquiv hNf).symm_apply_apply (x, η)
      have hbs4 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) x (Function.update η μ true)) =
            (x, Function.update η μ true) :=
        (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
      simp only [extendTreeOne_coarseBlockBg_apply_cbif, hbs3, hbs4, hημ, Function.update_self,
        Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [mul_assoc]
    have hpath_eq : stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹ =
        P_L * (E_el x η μ * E_el x (Function.update η μ true) μ) * P_R⁻¹ := by
      rw [hgauge, hgt, hcg, hcg, inv_one, one_mul, mul_one]
      unfold stapledPathHolonomy; dsimp only; rw [hlong]
      dsimp only [P_L, P_R]; group
    rw [hpath_eq]
    have hdiff : F.rep.ρ (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ) * P_R⁻¹) -
        F.rep.ρ (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ) * P_L⁻¹) =
        F.rep.ρ (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ)) *
          (F.rep.ρ P_R⁻¹ - F.rep.ρ P_L⁻¹) := by
      rw [F.rep.ρ_mul (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ)) P_R⁻¹,
        F.rep.ρ_mul (P_L * (E_el x η μ * E_el x (Function.update η μ true) μ)) P_L⁻¹,
        Matrix.mul_sub]
    rw [hdiff, frobNorm_rep_mul_left_cbif, frobNorm_rep_sub_inv_cbif]
    exact (covSmoothQuarter_stapledPath_reduction_of_gradBound F hNf V hη_nn hsh4 hsh_bd hgrad
      x μ η hη σ).1
  -- (3) Per-path bound `hst_bg`: `‖ρ(stapledPath * V⁻¹) - 1‖_F ≤ 12 √(2 δ_V) + 8 η_g`.
  have hE_bd : ∀ (x : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (F.rep.ρ (E_el x ζ α) - 1) ≤ (3 / 4 : ℝ) * M := fun x ζ α ↦ by
    have happ := (faithfulHomeomorph F).apply_symm_apply
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
    have hρ : F.rep.ρ (E_el x ζ α) =
        NormedSpace.exp (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1 :=
      congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [hρ]
    refine (skew_exp_sub_one_le_cbif (lieTangent_skew
      (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).2)).trans ?_
    rw [frobNorm_chartToLie]
    exact (hsh_bd x ζ α).trans_eq (by dsimp only [M]; ring)
  have hst_bg : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (F.rep.ρ (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹) - 1) ≤ h₀_g := by
    intro ⟨x, μ⟩ η hη σ
    set P_L := fwdTransPath U_cov (dblSite4D x) η σ
    set E₂ := E_el x η μ * E_el x (Function.update η μ true) μ
    have h1 := hpath_split x μ η hη σ
    have h2 : frobNorm (F.rep.ρ (P_L * E₂ * P_L⁻¹) - 1) ≤ (3 / 2 : ℝ) * M := by
      have hconj : F.rep.ρ (P_L * E₂ * P_L⁻¹) - 1 =
          F.rep.ρ P_L * (F.rep.ρ E₂ - 1) * F.rep.ρ P_L⁻¹ := by
        have hpp : F.rep.ρ P_L * F.rep.ρ P_L⁻¹ = 1 := by
          rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
        rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hpp]
      rw [hconj, frobNorm_rep_mul_right_cbif, frobNorm_rep_mul_left_cbif]
      have hm := frobNorm_rep_mul_sub_mul_cbif F (E_el x η μ) (E_el x (Function.update η μ true) μ) 1 1
      rw [mul_one, F.rep.ρ_one] at hm
      linarith only [hm, hE_bd x η μ, hE_bd x (Function.update η μ true) μ]
    have hsp : F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) - 1 =
        (F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) -
          F.rep.ρ (P_L * E₂ * P_L⁻¹)) + (F.rep.ρ (P_L * E₂ * P_L⁻¹) - 1) := by abel
    rw [hsp]
    have ht := frobNorm_add_le
      (F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) -
        F.rep.ρ (P_L * E₂ * P_L⁻¹))
      (F.rep.ρ (P_L * E₂ * P_L⁻¹) - 1)
    dsimp only [h₀_g, M] at h2 ⊢
    linarith only [ht, h1, h2, Real.sqrt_nonneg (2 * δ_V)]
  -- (4) Relative mean matrix bound `hMrel_bd`: `‖1 - stapledRelMeanMat F U_nt V ℓ‖_F ≤ 56 δ_V + 8 η_g`.
  have hMrel_bd : ∀ ℓ : Link4D Nc,
      frobNorm (1 - stapledRelMeanMat F U_nt V ℓ) ≤ 56 * δ_V + 8 * η_g := by
    intro ⟨x, μ⟩
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have h1_avg : (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((1 / 192 : ℝ) : ℂ) • ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h192 : (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
          (1 : Matrix (Fin d) (Fin d) ℂ)) = (192 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Finset.sum_const, card_faceOffsets4D μ, Finset.sum_const, Finset.card_univ, hcard_p,
          ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        norm_num
      rw [h192, smul_smul]; norm_num
    let A_mat : (Fin 4 → Bool) → Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun ζ α ↦
      (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1
    have hA_eq : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
        A_mat ζ α = ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ :=
      fun ζ α ↦ by
        dsimp only [A_mat]; unfold smoothQuarterLinShift coarseCurvMat
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    have hcurv_le : ∀ α β : Fin 4, frobNorm (coarseCurvMat F V x α β) ≤ M := fun α β ↦ by
      unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      have hfn_sp : ∀ (p q : Fin 4) (h : p < q),
          ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)))‖ ≤ M :=
        fun p q h ↦ by
          have hid := wilsonDefect_eq_half_frobNorm_sq_cbif F
            (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩))
          have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ≤
              Real.sqrt (2 * δ_V) := by
            have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ^ 2 ≤
                2 * δ_V := by linarith [hV (x, ⟨(p, q), h⟩)]
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
          exact (logVec_norm_le_two_frobNorm_cbif F (by linarith)).trans (by dsimp only [M]; linarith)
      by_cases h1 : α < β
      · simp only [h1, ↓reduceDIte]; exact hfn_sp α β h1
      · by_cases h2 : β < α
        · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact hfn_sp β α h2
        · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
    have hA_norm : ∀ ζ α, frobNorm (A_mat ζ α) ≤ (3 / 4 : ℝ) * M := fun ζ α ↦ by
      dsimp only [A_mat]; rw [frobNorm_chartToLie]
      exact (hsh_bd x ζ α).trans_eq (by dsimp only [M]; ring)
    have hA_skew : ∀ (ζ : Fin 4 → Bool) (α : Fin 4), (A_mat ζ α)ᴴ = -(A_mat ζ α) := fun ζ α ↦
      lieTangent_skew (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).2
    have hE_rep : ∀ ζ α, F.rep.ρ (E_el x ζ α) = NormedSpace.exp (A_mat ζ α) := fun ζ α ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    let Fwd : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → G := fun η σ ↦
      fwdTransPath U_cov (dblSite4D x) η σ
    let B_mat : (Fin 4 → Bool) → Matrix (Fin d) (Fin d) ℂ := fun η ↦
      A_mat η μ + A_mat (Function.update η μ true) μ
    have hB_expr : ∀ η ∈ faceOffsets4D μ,
        B_mat η = ∑ ν ∈ Finset.univ.erase μ,
          ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) • coarseCurvMat F V x μ ν :=
      fun η hη ↦ by
        have hημ : η μ = false := (Finset.mem_filter.mp hη).2
        dsimp only [B_mat]; rw [hA_eq, hA_eq, ← Finset.sum_add_distrib]
        have hdiag : ((quarterCoeff (η μ) (η μ) : ℂ) • coarseCurvMat F V x μ μ +
            (quarterCoeff (Function.update η μ true μ) (Function.update η μ true μ) : ℂ) •
              coarseCurvMat F V x μ μ) = 0 := by
          unfold coarseCurvMat coarseCurvVec; simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), hdiag, zero_add]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        rw [hημ, Function.update_self, Function.update_of_ne hne, ← add_smul]
        congr 1; cases η ν <;> norm_num [quarterCoeff]
    have hB_sum0 : (∑ η ∈ faceOffsets4D μ, B_mat η) = 0 := by
      rw [Finset.sum_congr rfl hB_expr, Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [← Finset.sum_smul]
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
        { toFun := fun η ↦ Function.update η ν (!η ν)
          invFun := fun η ↦ Function.update η ν (!η ν)
          left_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h]
          right_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h] }
      have hmem : ∀ η, η ∈ faceOffsets4D μ ↔ flip η ∈ faceOffsets4D μ := fun η ↦ by
        simp [faceOffsets4D, flip, Function.update_of_ne hne.symm]
      have hreidx : (∑ η ∈ faceOffsets4D μ,
            ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
          ∑ η ∈ faceOffsets4D μ, ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) :=
        (Finset.sum_equiv flip (fun η ↦ hmem η) (fun η _ ↦ rfl)).symm
      have hneg : (∑ η ∈ faceOffsets4D μ,
            ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
          -(∑ η ∈ faceOffsets4D μ, ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        have h1 : flip η ν = !η ν := by simp [flip]
        rw [h1]; cases η ν <;> norm_num
      have h2z : (2 : ℂ) * (∑ η ∈ faceOffsets4D μ,
          ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) = 0 := by
        linear_combination hreidx.trans hneg
      rw [(mul_eq_zero.mp h2z).resolve_left (by norm_num), zero_smul]
    have hsub_eq : 1 - stapledRelMeanMat F U_nt V (x, μ) =
        ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹)) := by
      have hrel_avg : stapledRelMeanMat F U_nt V (x, μ) =
          ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) := by
        unfold stapledRelMeanMat stapledMeanMat
        rw [Matrix.smul_mul, Matrix.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [F.rep.ρ_mul, F.rep.ρ_inv]
      have hsum_split : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹))) =
          (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (1 : Matrix (Fin d) (Fin d) ℂ)) +
            (∑ η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), B_mat η) -
            ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hB0 : (∑ η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), B_mat η) = 0 := by
        simp only [Finset.sum_const, ← Finset.smul_sum, hB_sum0, smul_zero]
      rw [hsum_split, hB0, add_zero, smul_sub, ← h1_avg, ← hrel_avg]
    rw [hsub_eq]
    change frobNorm ((1 / 192 : ℝ) • _) ≤ _
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    have hpt : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹)) ≤
          7 * M ^ 2 + 8 * η_g := by
      intro η hη σ
      set E₂ := E_el x η μ * E_el x (Function.update η μ true) μ
      have hη_split := hpath_split x μ η hη σ
      have hFwd_3M : frobNorm (F.rep.ρ (Fwd η σ) - 1) ≤ 3 * M := by
        have hstep_bd : ∀ (y : Site4D Nf) (α : Fin 4) (b : Bool),
            ((blockSiteEquiv hNf).symm y).1 = x → ((blockSiteEquiv hNf).symm y).2 α = false →
            frobNorm (F.rep.ρ (condStepHol U_cov y α b) - 1) ≤ (3 / 4 : ℝ) * M :=
              fun y α b hx hb ↦ by
          cases b
          · simp only [condStepHol, Bool.cond_false, F.rep.ρ_one, sub_self, frobNorm_zero]
            exact mul_nonneg (by norm_num) hM_nn
          · simp only [condStepHol, Bool.cond_true]
            have hUc : U_cov (y, α) = E_el x ((blockSiteEquiv hNf).symm y).2 α := by
              have hy_eq : blockSite4D (Nf := Nf) x ((blockSiteEquiv hNf).symm y).2 = y := by
                rw [← hx]; exact (blockSiteEquiv hNf).right_inv y
              dsimp only [U_cov, covSmoothQuarterConfig, E_el]
              conv_lhs => rw [← hy_eq, extendTreeOne_coarseBlockBg_apply_cbif, hy_eq, hx, hb]
              simp; rfl
            rw [hUc]; exact hE_bd x _ α
        dsimp only [Fwd, fwdTransPath]
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 := Function.update ζ0 (σ 0) (η (σ 0))
        let ζ2 := Function.update ζ1 (σ 1) (η (σ 1))
        let ζ3 := Function.update ζ2 (σ 2) (η (σ 2))
        have hcs : ∀ (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool), ζ α = false →
            condStepSite (blockSite4D (Nf := Nf) x ζ) α b =
              blockSite4D (Nf := Nf) x (Function.update ζ α b) := fun ζ α b hζ ↦ by
          cases b
          · have h1 : condStepSite (blockSite4D (Nf := Nf) x ζ) α false =
                blockSite4D (Nf := Nf) x ζ := rfl
            rw [h1, ← hζ, Function.update_eq_self]
          · simp only [condStepSite, Bool.cond_true]; funext ρ; by_cases hρ : ρ = α
            · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hζ]
            · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
        have hz0 : ζ0 (σ 0) = false := rfl
        have hz1 : ζ1 (σ 1) = false := by
          have : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ1, ζ0, this]
        have hz2 : ζ2 (σ 2) = false := by
          have h0 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          have h1 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ2, ζ1, ζ0, h0, h1]
        have hz3 : ζ3 (σ 3) = false := by
          have h0 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          have h1 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have h2 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ3, ζ2, ζ1, ζ0, h0, h1, h2]
        have h0eq : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x ζ0 := by
          funext γ; simp [blockSite4D, ζ0]
        rw [h0eq, hcs ζ0 (σ 0) _ hz0, hcs ζ1 (σ 1) _ hz1, hcs ζ2 (σ 2) _ hz2]
        have hbs : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
            (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) := fun z ζ ↦
          (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
        have s0 := hstep_bd (blockSite4D x ζ0) (σ 0) (η (σ 0)) (by rw [hbs]) (by rw [hbs])
        have s1 := hstep_bd (blockSite4D x ζ1) (σ 1) (η (σ 1)) (by rw [hbs]) (by rw [hbs]; exact hz1)
        have s2 := hstep_bd (blockSite4D x ζ2) (σ 2) (η (σ 2)) (by rw [hbs]) (by rw [hbs]; exact hz2)
        have s3 := hstep_bd (blockSite4D x ζ3) (σ 3) (η (σ 3)) (by rw [hbs]) (by rw [hbs]; exact hz3)
        have hm1 := frobNorm_rep_mul_sub_mul_cbif F
          (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)) *
            condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)) *
            condStepHol U_cov (blockSite4D x ζ2) (σ 2) (η (σ 2)))
          (condStepHol U_cov (blockSite4D x ζ3) (σ 3) (η (σ 3))) 1 1
        have hm2 := frobNorm_rep_mul_sub_mul_cbif F
          (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)) *
            condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)))
          (condStepHol U_cov (blockSite4D x ζ2) (σ 2) (η (σ 2))) 1 1
        have hm3 := frobNorm_rep_mul_sub_mul_cbif F
          (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)))
          (condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1))) 1 1
        simp only [mul_one, F.rep.ρ_one] at hm1 hm2 hm3
        linarith only [hm1, hm2, hm3, s0, s1, s2, s3]
      have hB_34 : frobNorm (B_mat η) ≤ (3 / 4 : ℝ) * M := by
        rw [hB_expr η hη]
        calc frobNorm (∑ ν ∈ Finset.univ.erase μ, _)
            ≤ ∑ ν ∈ Finset.univ.erase μ,
                frobNorm (((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) •
                  coarseCurvMat F V x μ ν) := frobNorm_sum_le _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              cases η ν
              · simp only [Bool.false_eq_true, ↓reduceIte]
                change frobNorm ((1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
                rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
                exact mul_le_mul_of_nonneg_left (hcurv_le μ ν) (by norm_num)
              · simp only [↓reduceIte]
                change frobNorm ((-1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
                have hq : |(-1 / 4 : ℝ)| = 1 / 4 := by
                  rw [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; norm_num
                rw [frobNorm_smul, hq]
                exact mul_le_mul_of_nonneg_left (hcurv_le μ ν) (by norm_num)
          _ = (3 / 4 : ℝ) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hE_lin : frobNorm (NormedSpace.exp (A_mat η μ) *
          NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) ≤
            (9 / 4 : ℝ) * M ^ 2 := by
        have h := two_exp_lin_err_cbif (r := (3 / 4 : ℝ) * M) (by positivity) (by linarith)
          (hA_norm η μ) (hA_norm (Function.update η μ true) μ) (hA_skew _ _)
        dsimp only [B_mat]
        linarith only [h, show 4 * ((3 / 4 : ℝ) * M) ^ 2 = (9 / 4 : ℝ) * M ^ 2 by ring]
      have hconj_bd : frobNorm (1 + B_mat η - F.rep.ρ (Fwd η σ * E₂ * (Fwd η σ)⁻¹)) ≤
          7 * M ^ 2 := by
        rw [F.rep.ρ_mul, F.rep.ρ_mul, rep_inv_eq_conjTranspose_cbif, F.rep.ρ_mul, hE_rep, hE_rep]
        have hunit : F.rep.ρ (Fwd η σ) * (F.rep.ρ (Fwd η σ))ᴴ = 1 := F.rep.ρ_unitary (Fwd η σ)
        have hsp : 1 + B_mat η - F.rep.ρ (Fwd η σ) *
            (NormedSpace.exp (A_mat η μ) * NormedSpace.exp (A_mat (Function.update η μ true) μ)) *
            (F.rep.ρ (Fwd η σ))ᴴ =
            -(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
                NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
              (F.rep.ρ (Fwd η σ))ᴴ) -
            (F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ -
            B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul, hunit]; abel
        rw [hsp]
        have b1 : frobNorm (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
            NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
            (F.rep.ρ (Fwd η σ))ᴴ)) ≤ (9 / 4 : ℝ) * M ^ 2 := by
          rw [frobNorm_neg, ← rep_inv_eq_conjTranspose_cbif, frobNorm_rep_mul_right_cbif,
            frobNorm_rep_mul_left_cbif]
          exact hE_lin
        have b2 : frobNorm ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ) ≤
            (9 / 4 : ℝ) * M ^ 2 := by
          rw [← rep_inv_eq_conjTranspose_cbif, frobNorm_rep_mul_right_cbif]
          exact (frobNorm_mul_le _ _).trans
            ((mul_le_mul hFwd_3M hB_34 (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
        have b3 : frobNorm (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1)) ≤ (9 / 4 : ℝ) * M ^ 2 := by
          have hhc : frobNorm ((F.rep.ρ (Fwd η σ))ᴴ - 1) = frobNorm (F.rep.ρ (Fwd η σ) - 1) := by
            rw [← frobNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose]
          exact (frobNorm_mul_le _ _).trans (by
            rw [hhc]
            exact (mul_le_mul hB_34 hFwd_3M (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
        have t1 := frobNorm_sub_le (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
          NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
          (F.rep.ρ (Fwd η σ))ᴴ) - (F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
          (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1))
        have t2 := frobNorm_sub_le (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
          NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
          (F.rep.ρ (Fwd η σ))ᴴ)) ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
        linarith only [t1, t2, b1, b2, b3, sq_nonneg M]
      have htot_sp : 1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) =
          (1 + B_mat η - F.rep.ρ (Fwd η σ * E₂ * (Fwd η σ)⁻¹)) -
          (F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) -
            F.rep.ρ (Fwd η σ * E₂ * (Fwd η σ)⁻¹)) := by abel
      rw [htot_sp]
      exact (frobNorm_sub_le _ _).trans (by linarith only [hconj_bd, hη_split])
    calc (1 / 192 : ℝ) * frobNorm _
        ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (7 * M ^ 2 + 8 * η_g) :=
          mul_le_mul_of_nonneg_left
            ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
              (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)))
            (by norm_num)
      _ = 7 * M ^ 2 + 8 * η_g := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D μ,
            nsmul_eq_mul]; ring
      _ = 56 * δ_V + 8 * η_g := by rw [hM_sq]; ring
  -- (5) Pointwise two-sided envelope on `ξ ∈ B_fluct`!
  have hrel_W := (covSmoothQuarterNonTree_wilsonDeficit_relaxation_le F hNf hδ_nn hη_nn hrad
    hδ_10' hV hgrad).1
  have hpt_sand : ∀ ξ ∈ B_fluct,
      ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
          Real.exp (-β * S_W - E_tot_g) * Real.exp (-Q_tot ξ) ≤
        F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
            (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : I, jacEucl H hCl (ξ i)) ∧
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
            (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : I, jacEucl H hCl (ξ i)) ≤
        ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
          Real.exp (-β * S_W + E_tot_g) * Real.exp (-Q_tot ξ) := by
    intro ξ hξ
    let X_e : Link4D Nf → E := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
    let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
    have hXe_bd : ∀ e : Link4D Nf, ‖X_e e‖ ≤ r_f := fun e ↦ by
      dsimp only [X_e]; unfold extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he]; exact (hξ _).le
      · simp only [he, ↓reduceDIte, norm_zero]; exact hrf_pos.le
    have hX_bd : ∀ e : Link4D Nf, frobNorm (X e).1 ≤ r_f := fun e ↦ by
      dsimp only [X]; unfold treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he, Function.comp_apply]
        change frobNorm (chartToLie H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))).1 ≤ r_f
        rw [frobNorm_chartToLie]; exact (hξ _).le
      · simp only [he, ↓reduceDIte]; simp [frobNorm_zero, hrf_pos.le]
    have hW_fluct := wilsonDeficit_fluctuation_twoSided_expansion_noAbg F U_nt X_e
      (by positivity : 0 ≤ 3 * Real.sqrt (2 * δ_V) + 2 * η_g) (by linarith) hrf_pos.le
      (by linarith) hU_nt_bg hXe_bd
    have htad := (covSmoothQuarter_wilsonCovTadpole_cancel_le F hNf hδ_nn hη_nn hrad hδ_10' hV
      hgrad X_e).2
    have hsumX_le : (∑ e : Link4D Nf, ‖X_e e‖) ≤ (Fintype.card (Link4D Nf) : ℝ) * r_f :=
      (Finset.sum_le_sum fun e _ ↦ hXe_bd e).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsumX2_le : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) ≤
        (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2 :=
      (Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hXe_bd e) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hW_diff : |β * (∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
        (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)| ≤
        E_wilson_g := by
      have h1 : |(∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (S_W + (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)| ≤
          E_rel_g +
          (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
          240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
            (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2 := by
        have ht1 := abs_add_le
          ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) -
            (wilsonCovTadpole F U_nt X_e +
              (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2))
          ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W +
            wilsonCovTadpole F U_nt X_e)
        have ht2 := abs_add_le
          ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W)
          (wilsonCovTadpole F U_nt X_e)
        have hrew : ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) -
            (wilsonCovTadpole F U_nt X_e +
              (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) +
            ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W +
              wilsonCovTadpole F U_nt X_e) =
            (∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (S_W + (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) :=
          by ring
        rw [hrew] at ht1
        have htad' : |wilsonCovTadpole F U_nt X_e| ≤
            (15 * η_g + 2450 * δ_V) * ((Fintype.card (Link4D Nf) : ℝ) * r_f) :=
          htad.trans (mul_le_mul_of_nonneg_left hsumX_le (by positivity))
        have hw_sq : 240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 ≤
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
              ((Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) :=
          mul_le_mul_of_nonneg_left hsumX2_le (by positivity)
        linarith only [ht1, ht2, hW_fluct, htad', hw_sq, hrel_W]
      have hmul : β * (∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) =
          β * ((∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (S_W + (1 / 2 : ℝ) *
              ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) := by ring
      rw [hmul, abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left h1 hβ.le
    have hker_log : |Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
        (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) +
        (a / 2 : ℝ) * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2| ≤
        (Fintype.card (Link4D Nc) : ℝ) * E_link_g := by
      rw [hcfg_eq_lie ξ]
      have hlog_prod : Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) V) =
          ∑ ℓ : Link4D Nc,
            Real.log (stapledLinkKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) ℓ (V ℓ)) := by
        unfold stapledBlockKer
        exact Real.log_prod fun ℓ _ ↦
          (stapledLinkKer_pos G F.continuous_wilsonPlaq a _ ℓ (V ℓ)).ne'
      have hcard_log : (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) =
          ∑ _ℓ : Link4D Nc, Real.log (freeLinkPartition G F a) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hlog_prod, hcard_log, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ℓ : Link4D Nc,
        |Real.log (stapledLinkKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) ℓ (V ℓ)) +
              Real.log (freeLinkPartition G F a) +
              (a / 2 : ℝ) * frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2|
          ≤ ∑ _ℓ : Link4D Nc, E_link_g := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            have hk := stapledLinkKer_fluctuation_gaussian_mean_sandwich_noAbg G F
              (a := a) (h₀ := h₀_g) (M₀ := r_f)
              (ε_bg := 0) (k_bg := 0) (r_bg := 56 * δ_V + 8 * η_g)
              ha (by positivity) hrf_pos.le hrf_32 le_rfl le_rfl (by positivity)
              U_nt V X ℓ (hst_bg ℓ) hX_bd
              0 0 (-(1 - stapledRelMeanMat F U_nt V ℓ))
              (by abel)
              (fun _ ↦ by simp) (by simp) (by simp [frobNorm_zero])
              (by rw [frobNorm_neg]; exact hMrel_bd ℓ)
              (by linarith)
            exact hk.trans (by dsimp only [E_link_g, ε_link_g, r_rem_g, h₀_g]; nlinarith [hL_nn, sq_nonneg r_f])
        _ = (Fintype.card (Link4D Nc) : ℝ) * E_link_g := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hjac_pos : ∀ i : I, 0 < jacEucl H hCl (ξ i) := fun i ↦ by
      unfold jacEucl
      exact haarExpJacobian_pos (by
        rw [frobNorm_chartToLie]
        exact (hξ i).le.trans (hrf_J.trans (hrJ_10.trans (by norm_num))))
    have hjac_log : |Real.log (∏ i : I, jacEucl H hCl (ξ i)) +
        (F.c_R / 24 : ℝ) * ∑ i : I, ‖ξ i‖ ^ 2| ≤ C_J * (Fintype.card I : ℝ) * r_f ^ 4 := by
      rw [Real.log_prod fun i _ ↦ (hjac_pos i).ne', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : I, |Real.log (jacEucl H hCl (ξ i)) + (F.c_R / 24 : ℝ) * ‖ξ i‖ ^ 2|
          ≤ ∑ _i : I, (C_J * r_f ^ 4) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle_J : frobNorm (chartToLie H hCl (ξ i)).1 ≤ r_J := by
              rw [frobNorm_chartToLie]; exact (hξ i).le.trans hrf_J
            have hj := hlog_J (chartToLie H hCl (ξ i)) hle_J
            rw [frobNorm_chartToLie] at hj
            exact hj.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hξ i).le 4) hCJ)
        _ = C_J * (Fintype.card I : ℝ) * r_f ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hF_pos : 0 < F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) := by
      dsimp only [F_int]
      exact mul_pos (stapledBlockKer_pos G F.continuous_wilsonPlaq a _ V) (Real.exp_pos _)
    have hprod_pos : 0 < ∏ i : I, jacEucl H hCl (ξ i) := Finset.prod_pos fun i _ ↦ hjac_pos i
    have hlog_tot : |Real.log (F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
            (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : I, jacEucl H hCl (ξ i))) -
        (-((Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) -
          β * S_W - Q_tot ξ)| ≤ E_tot_g := by
      rw [Real.log_mul hF_pos.ne' hprod_pos.ne']
      dsimp only [F_int]
      rw [hcfg_eq_e ξ, Real.log_mul (stapledBlockKer_pos G F.continuous_wilsonPlaq a _ V).ne'
        (Real.exp_pos _).ne', Real.log_exp]
      have hrew : (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
            -β * ∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p)) +
            Real.log (∏ i : I, jacEucl H hCl (ξ i))) -
          (-((Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) -
            β * S_W - Q_tot ξ) =
          -(β * (∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) +
          (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
            (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) +
            (a / 2 : ℝ) * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) +
          (Real.log (∏ i : I, jacEucl H hCl (ξ i)) + (F.c_R / 24 : ℝ) * ∑ i : I, ‖ξ i‖ ^ 2) := by
        dsimp only [Q_tot]; ring
      rw [hrew]
      have ht1 := abs_add_le
        (-(β * (∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) +
        (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
          (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) +
          (a / 2 : ℝ) * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2))
        (Real.log (∏ i : I, jacEucl H hCl (ξ i)) + (F.c_R / 24 : ℝ) * ∑ i : I, ‖ξ i‖ ^ 2)
      have ht2 := abs_add_le
        (-(β * (∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)))
        (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
          (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) +
          (a / 2 : ℝ) * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2)
      rw [abs_neg] at ht2
      dsimp only [E_tot_g]
      linarith only [ht1, ht2, hW_diff, hker_log, hjac_log]
    have hZ_exp : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ =
        Real.exp (-((Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a))) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hZa_pos]
    have hlo_exp : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        Real.exp (-β * S_W - E_tot_g) * Real.exp (-Q_tot ξ) =
        Real.exp (-((Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) -
          β * S_W - Q_tot ξ - E_tot_g) := by
      rw [hZ_exp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hhi_exp : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        Real.exp (-β * S_W + E_tot_g) * Real.exp (-Q_tot ξ) =
        Real.exp (-((Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) -
          β * S_W - Q_tot ξ + E_tot_g) := by
      rw [hZ_exp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hlo_exp, hhi_exp, ← Real.exp_log (mul_pos hF_pos hprod_pos)]
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlog_tot).1]),
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlog_tot).2])⟩
  -- (6) Integrate the pointwise sandwich over `B_fluct` and multiply by `(haarChartConst)^|NonTree|`.
  have hB_open : IsOpen B_fluct := by
    have heq : B_fluct = ⋂ i : I, (fun ξ : I → E ↦ ‖ξ i‖) ⁻¹' Set.Iio r_f := by
      ext ξ; simp [B_fluct]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage ((continuous_apply i).norm)
  have hB_meas : MeasurableSet B_fluct := hB_open.measurableSet
  have hQ_cont : Continuous Q_tot := by
    let H_mat := curvedQuadHessMat F hNf U_nt β a
    obtain ⟨_, hquad, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_nt hβ.le ha_pos.le
    have hQ_eq : Q_tot = fun ξ : I → E ↦
        (1 / 2 : ℝ) * ∑ k, fluctToCoord_cbif I (lieDimSubgroup H hCl) ξ k *
          ∑ j, H_mat k j * fluctToCoord_cbif I (lieDimSubgroup H hCl) ξ j := by
      funext ξ; exact (hquad ξ).symm
    rw [hQ_eq]
    have hcoord : ∀ k, Continuous fun ξ : I → E ↦ fluctToCoord_cbif I (lieDimSubgroup H hCl) ξ k :=
      fun k ↦ (continuous_apply _).comp
        ((EuclideanSpace.equiv (Fin (lieDimSubgroup H hCl)) ℝ).continuous_toFun.comp
          (continuous_apply _))
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (hcoord k).mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hcoord j)))
  have hB_cl : IsCompact (Set.univ.pi fun _ : I ↦ Metric.closedBall (0 : E) r_f) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r_f
  have hB_sub : B_fluct ⊆ Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) r_f) := fun ξ hξ i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ i).le
  have hQ_int : IntegrableOn (fun ξ : I → E ↦ Real.exp (-Q_tot ξ)) B_fluct volume :=
    ((Real.continuous_exp.comp hQ_cont.neg).continuousOn.integrableOn_compact hB_cl).mono_set hB_sub
  have hF_pull_cont : Continuous fun ξ : I → E ↦
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
      (∏ i : I, jacEucl H hCl (ξ i)) := by
    have h1 : Continuous fun ξ : I → E ↦
        F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
          (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) :=
      hF_cont.comp (continuous_pi fun w ↦ continuous_const.mul
        ((faithfulHomeomorph F).symm.continuous.comp
          ((continuous_expEucl H hCl).comp (continuous_apply _))))
    have h2 : Continuous fun ξ : I → E ↦ ∏ i : I, jacEucl H hCl (ξ i) :=
      continuous_finsetProd _ fun i _ ↦ (continuous_jacEucl H hCl).comp (continuous_apply i)
    exact h1.mul h2
  have hF_int : IntegrableOn (fun ξ : I → E ↦
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
      (∏ i : I, jacEucl H hCl (ξ i))) B_fluct volume :=
    (hF_pull_cont.continuousOn.integrableOn_compact hB_cl).mono_set hB_sub
  have hint_lo := setIntegral_mono_on (hQ_int.const_mul _) hF_int hB_meas
    (fun ξ hξ ↦ (hpt_sand ξ hξ).1)
  have hint_hi := setIntegral_mono_on hF_int (hQ_int.const_mul _) hB_meas
    (fun ξ hξ ↦ (hpt_sand ξ hξ).2)
  rw [MeasureTheory.integral_const_mul] at hint_lo hint_hi
  have hcH_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  have hlo := mul_le_mul_of_nonneg_left hint_lo hcH_nn
  have hhi := mul_le_mul_of_nonneg_left hint_hi hcH_nn
  change _ ≤ (∫ W in S_cov, F_int W ∂(nonTreeHaar4D G Nc Nf)) ∧
    (∫ W in S_cov, F_int W ∂(nonTreeHaar4D G Nc Nf)) ≤ _
  rw [hpull]
  refine ⟨?_, ?_⟩
  · calc Z_pref * Real.exp (-β * S_W - E_tot_g) * I_gauss
        = (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
            (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
              Real.exp (-β * S_W - E_tot_g) * I_gauss) := by dsimp only [Z_pref, I_gauss]; ring
      _ ≤ _ := hlo
  · calc _ ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
            (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
              Real.exp (-β * S_W + E_tot_g) * I_gauss) := hhi
      _ = Z_pref * Real.exp (-β * S_W + E_tot_g) * I_gauss := by dsimp only [Z_pref, I_gauss]; ring

/-- **`CBIF1b` (`covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound`):**
    Complete normalized effective-action determinant-ratio sandwich on `S_cov(r_f, V)` vs
    `S_cov(r_f, 1)` for **arbitrary** smooth curved coarse backgrounds
    (`∀ z α p q, frobNorm (covCurvGrad F V z α p q) ≤ η_g`, NO `covCurvGrad = 0`!),
    discharging `hco_V` (root 1390), `hco_1` (root 1389), AND `hlog_J` (simple Lie carrier)
    simultaneously, with the exponential-volume rank-`m` product-ball Gaussian tail
    `δ_tail = |I| · (1 - θ)^(-m/2) · exp(-(θ c / 2) r_f²)`. -/
theorem covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V η_g r_f θ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V → 0 ≤ η_g →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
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
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
          let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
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
  obtain ⟨C_J, hCJ_pos, hlog_J⟩ := haarExpJacobian_log_bound_of_simple L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V η_g r_f θ hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32 hrf_chart
    hθ0 hθ1 V hV hgrad hsmall_tot htail H hCl I m c S_W L_free h₀_g r_rem_g ε_link_g E_link_g
    E_rel_g E_wilson_g E_tot_g r_rem1 ε_link1 E_link1 E_tot_1 δ_tail S_cov_of I_block H_V H_1
  have hrf_10 : r_f ≤ 1 / 10 := by linarith
  have hCJ_nn : 0 ≤ C_J := hCJ_pos.le
  have hrJ_10 : (1 / 10 : ℝ) ≤ 1 / 10 := le_rfl
  have hrf_J : r_f ≤ 1 / 10 := hrf_10
  have ha_pos : 0 < a := by linarith
  have hc_pos : 0 < c := by
    have hcR := F.hc_R_pos
    dsimp only [c]; exact add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_10' : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  have hco_V : ∀ x, c * (∑ i, x i ^ 2) ≤ dotProduct x (H_V.mulVec x) :=
    curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit G F hNf hβ ha_pos hδ_nn hrad
      hδ_co hV
  have hco_1 : ∀ x, c * (∑ i, x i ^ 2) ≤ dotProduct x (H_1.mulVec x) := by
    have hc_le : c ≤ min (β / 46208) (a / 32) + F.c_R / 12 := by
      dsimp only [c]
      have h1 : min (β / 2691840) (a / 192) ≤ min (β / 46208) (a / 32) :=
        min_le_min (by linarith) (by linarith)
      linarith
    exact hco_one_of_le F hNf hβ ha_pos hc_le
  -- Pullback sandwich at `V` (general `η_g`) and at `V₀ = 1` (`δ_V = 0, η_g = 0`).
  obtain ⟨hV_lo, hV_hi⟩ := covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound G F hNf
    hβ ha hδ_nn hη_nn hrad hδ_10 hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ_nn hlog_J hV hgrad
    hsmall_tot
  have hV0_rad : 2 * Real.sqrt (2 * (0 : ℝ)) < faithfulChartExtRadius F := by
    simpa using (faithfulChartExtRadius_spec F).1
  have hV0_def : ∀ p_c : Plaquette4D Nc,
      (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c) ≤ 0 := by
    intro p_c; have hp : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := by
      unfold plaquetteHolonomy4D; simp
    rw [hp]; change (L.repDim : ℝ) - charPlaq G F.rep 1 ≤ 0
    rw [charPlaq_one_dim F.rep, sub_self]
  have hV0_grad : ∀ (z : Site4D Nc) (α p q : Fin 4),
      covCurvGrad F (fun _ : Link4D Nc ↦ (1 : G)) z α p q = 0 := by
    intro z α p q
    unfold covCurvGrad coarseCurvMat
    simp only [coarseCurvVec_one, map_zero, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero]
  have hsmall_1 : 200 * r_f ^ 2 +
      (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * 0)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 := by
    have h1 : (0 : ℝ) ≤ (56 * δ_V + 8 * η_g) +
        30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) := by positivity
    simp only [mul_zero, Real.sqrt_zero, zero_add]; linarith
  obtain ⟨h1_lo, h1_hi⟩ := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha le_rfl
    hV0_rad (by norm_num) hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ_nn hlog_J hV0_def hV0_grad
    hsmall_1
  have hSW1 : (∑ p_c : Plaquette4D Nc,
      ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c))) = 0 :=
    Finset.sum_eq_zero fun p_c _ ↦ by
      have hp : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp]; change (L.repDim : ℝ) - charPlaq G F.rep 1 = 0
      rw [charPlaq_one_dim F.rep, sub_self]
  simp only [hSW1, mul_zero, zero_mul, zero_sub, zero_add, add_zero, Real.sqrt_zero,
    show (0 : ℝ) ^ (3 / 2 : ℝ) = 0 from Real.zero_rpow (by norm_num)] at h1_lo h1_hi
  -- Evaluate both restricted Gaussian integrals `I_gauss_V` and `I_gauss_1` via `BIRT1` (`spd_gaussian_product_ball_tail_bound`).
  let E_sp := EuclideanSpace ℝ (Fin m)
  let B_fluct : Set (I → E_sp) := { ξ | ∀ i : I, ‖ξ i‖ < r_f }
  let coordIdx := coordIdxEquiv_cbif I m
  let n : ℕ := Fintype.card I * m
  have heval_gauss : ∀ (U_bg : Link4D Nf → G),
      let H_M := curvedQuadHessMat F hNf U_bg β a
      (∀ x, c * (∑ k, x k ^ 2) ≤ dotProduct x (H_M.mulVec x)) →
      let Q_M : (I → E_sp) → ℝ := fun ξ ↦
        let X_e : Link4D Nf → E_sp := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
        let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_bg X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
      0 < H_M.det ∧
      (1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_M.det)⁻¹) ≤
        (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) ∧
      (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) ≤
        (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_M.det)⁻¹ := by
    intro U_bg H_M hco_M Q_M
    obtain ⟨hM_symm, hM_quad, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_bg hβ.le ha_pos.le
    obtain ⟨hdet_pos, _, hbd_lo, hbd_hi⟩ := spd_gaussian_product_ball_tail_bound coordIdx H_M
      hM_symm hc_pos hrf_pos.le hθ0 hθ1 hco_M
    obtain ⟨he_eq, hmp⟩ := measurePreserving_fluctToCoord_cbif I m
    let e_meas := (euclFlattenEquiv I m).trans
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cbif I m) (MeasurableEquiv.refl ℝ))
    let B_prod : Set (Fin n → ℝ) := { x | ∀ i : I, ∑ j : Fin m, x (coordIdx (i, j)) ^ 2 < r_f ^ 2 }
    have hpre : e_meas ⁻¹' B_prod = B_fluct := by
      ext ξ
      simp only [Set.mem_preimage, B_prod, B_fluct]
      refine forall_congr' fun i ↦ ?_
      have hsum_eq : (∑ j : Fin m, (e_meas ξ) (coordIdx (i, j)) ^ 2) = ‖ξ i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [he_eq ξ, Real.norm_eq_abs, sq_abs]
        dsimp only [fluctToCoord_cbif, coordIdx]
        rw [(coordIdxEquiv_cbif I m).symm_apply_apply (i, j)]
      rw [hsum_eq]
      constructor
      · intro hlt; nlinarith [norm_nonneg (ξ i), hrf_pos]
      · intro hlt; exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)
    have hmeas_Bp : MeasurableSet B_prod := by
      have hE_m : ∀ i : I, MeasurableSet
          { x : Fin n → ℝ | (∑ j : Fin m, x (coordIdx (i, j)) ^ 2) < r_f ^ 2 } :=
        fun i ↦ (isOpen_lt
          (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply (coordIdx (i, j))).pow 2)
          continuous_const).measurableSet
      have heq : B_prod = ⋂ i : I,
          { x : Fin n → ℝ | (∑ j : Fin m, x (coordIdx (i, j)) ^ 2) < r_f ^ 2 } := by
        ext x; simp [B_prod]
      rw [heq]; exact MeasurableSet.iInter hE_m
    have hint_eq : (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) =
        ∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_M.mulVec x)) ∂volume := by
      have hmp_res : MeasurePreserving e_meas (volume.restrict B_fluct) (volume.restrict B_prod) := by
        rw [← hpre]; exact hmp.restrict_preimage hmeas_Bp
      have hcomp := hmp_res.integral_comp e_meas.measurableEmbedding
        (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_M.mulVec x)))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hξ : e_meas ξ = fluctToCoord_cbif I m ξ := he_eq ξ
      have hq : (1 / 2 : ℝ) * dotProduct (fluctToCoord_cbif I m ξ)
          (H_M.mulVec (fluctToCoord_cbif I m ξ)) = Q_M ξ := hM_quad ξ
      change Real.exp (-Q_M ξ) =
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e_meas ξ) (H_M.mulVec (e_meas ξ)))
      rw [hξ, ← hq]; congr 1; ring
    rw [hint_eq]
    exact ⟨hdet_pos, hbd_lo, hbd_hi⟩
  obtain ⟨hdetV_pos, hGV_lo, hGV_hi⟩ := heval_gauss _ hco_V
  obtain ⟨hdet1_pos, hG1_lo, hG1_hi⟩ := heval_gauss _ hco_1
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hZ_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    mul_pos (inv_pos.mpr (pow_pos (freeLinkPartition_pos G F a).1 _))
      (pow_pos (haarChartConst_pos H hCl) _)
  have hfp_ne : freeLinkPartition G F a ≠ 0 := (freeLinkPartition_pos G F a).1.ne'
  have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
  have h2pi_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hIV_lo : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-β * S_W - E_tot_g) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹)) ≤ I_block V :=
    (mul_le_mul_of_nonneg_left hGV_lo (by positivity)).trans hV_lo
  have hIV_hi : I_block V ≤ (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-β * S_W + E_tot_g) *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹) :=
    hV_hi.trans (mul_le_mul_of_nonneg_left hGV_hi (by positivity))
  have hI1_lo : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-E_tot_1) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) ≤
        I_block (fun _ ↦ 1) :=
    (mul_le_mul_of_nonneg_left hG1_lo (by positivity)).trans h1_lo
  have hI1_hi : I_block (fun _ ↦ 1) ≤ (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp E_tot_1 *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹) :=
    h1_hi.trans (mul_le_mul_of_nonneg_left hG1_hi (by positivity))
  have hIV_pos : 0 < I_block V := lt_of_lt_of_le (by positivity) hIV_lo
  have hI1_pos : 0 < I_block (fun _ ↦ 1) := lt_of_lt_of_le (by positivity) hI1_lo
  have hdet_rpow : (H_1.det / H_V.det) ^ (1 / 2 : ℝ) = Real.sqrt H_1.det / Real.sqrt H_V.det := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hdet1_pos.le]
  refine ⟨hdetV_pos, hdet1_pos, hIV_pos, hI1_pos, ?_, ?_⟩
  · have hdiv := div_le_div₀ (by positivity) hIV_lo hI1_pos hI1_hi
    refine le_trans (le_of_eq ?_) hdiv
    rw [hdet_rpow, show -β * S_W - (E_tot_g + E_tot_1) = (-β * S_W - E_tot_g) - E_tot_1 by ring,
      Real.exp_sub]
    field_simp [hfp_ne, hch_ne, h2pi_pos.ne', (Real.sqrt_pos.mpr hdetV_pos).ne',
      (Real.sqrt_pos.mpr hdet1_pos).ne', (Real.exp_pos E_tot_1).ne']
  · have hdiv := div_le_div₀ (by positivity) hIV_hi (by positivity) hI1_lo
    refine hdiv.trans (le_of_eq ?_)
    rw [hdet_rpow, show -β * S_W + (E_tot_g + E_tot_1) = (-β * S_W + E_tot_g) - (-E_tot_1) by ring,
      Real.exp_sub]
    field_simp [hfp_ne, hch_ne, h2pi_pos.ne', (Real.sqrt_pos.mpr hdetV_pos).ne',
      (Real.sqrt_pos.mpr hdet1_pos).ne', (Real.exp_pos (-E_tot_1)).ne', h1mδ.ne']

end CBIF1

/-! ## Section 2 (`CBIF2`): Arbitrary Large-Gauge Spectral Transport & Exact Gauge Invariance of `det(H_U)` -/

section CBIF2

private lemma plaq_curl_diff_sum_twoBg_le_cbif
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (U U₀ : Link4D Nf → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hUU₀ : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε)
    (X_e : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p) ^ 2) ≤
      384 * ε ^ 2 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hplaq_pt : ∀ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p) ^ 2 ≤
        64 * ε ^ 2 *
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) := by
    intro p
    set y := p.1; set μ := p.2.1.1; set ν := p.2.1.2
    set u₁ := U (y, μ); set u₂ := U (shiftSite4D y μ, ν)
    set u₃ := U (shiftSite4D y ν, μ); set u₄ := U (y, ν)
    set v₁ := U₀ (y, μ); set v₂ := U₀ (shiftSite4D y μ, ν)
    set v₃ := U₀ (shiftSite4D y ν, μ); set v₄ := U₀ (y, ν)
    set A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X_e e)).1
    have hA_n : ∀ e, frobNorm (A e) = ‖X_e e‖ := fun e ↦ frobNorm_chartToLie H hCl (X_e e)
    set T₁ := F.rep.ρ u₁ * A (y, μ) * F.rep.ρ u₁⁻¹ - F.rep.ρ v₁ * A (y, μ) * F.rep.ρ v₁⁻¹
    set T₂ := F.rep.ρ (u₁ * u₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (u₁ * u₂)⁻¹ -
      F.rep.ρ (v₁ * v₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (v₁ * v₂)⁻¹
    set T₃ := F.rep.ρ (u₄ * u₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (u₄ * u₃)⁻¹ -
      F.rep.ρ (v₄ * v₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (v₄ * v₃)⁻¹
    set T₄ := F.rep.ρ u₄ * A (y, ν) * F.rep.ρ u₄⁻¹ - F.rep.ρ v₄ * A (y, ν) * F.rep.ρ v₄⁻¹
    have hdiff_eq : covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p = T₁ + T₂ - T₃ - T₄ := by
      unfold covPlaqCurl; dsimp only [T₁, T₂, T₃, T₄]; abel
    rw [hdiff_eq]
    have ht1 := frobNorm_sub_le (T₁ + T₂ - T₃) T₄
    have ht2 := frobNorm_sub_le (T₁ + T₂) T₃
    have ht3 := frobNorm_add_le T₁ T₂
    have hb1 : frobNorm T₁ ≤ 4 * ε * ‖X_e (y, μ)‖ := by
      have := frobNorm_conj_diff_cbif F u₁ v₁ (A (y, μ))
      rw [hA_n] at this; nlinarith [hUU₀ (y, μ), norm_nonneg (X_e (y, μ))]
    have hb2 : frobNorm T₂ ≤ 4 * ε * ‖X_e (shiftSite4D y μ, ν)‖ := by
      have := frobNorm_conj_diff_cbif F (u₁ * u₂) (v₁ * v₂) (A (shiftSite4D y μ, ν))
      have h12 := (frobNorm_rep_mul_sub_mul_cbif F u₁ u₂ v₁ v₂).trans
        (add_le_add (hUU₀ (y, μ)) (hUU₀ (shiftSite4D y μ, ν)))
      rw [hA_n] at this; nlinarith [norm_nonneg (X_e (shiftSite4D y μ, ν))]
    have hb3 : frobNorm T₃ ≤ 4 * ε * ‖X_e (shiftSite4D y ν, μ)‖ := by
      have := frobNorm_conj_diff_cbif F (u₄ * u₃) (v₄ * v₃) (A (shiftSite4D y ν, μ))
      have h43 := (frobNorm_rep_mul_sub_mul_cbif F u₄ u₃ v₄ v₃).trans
        (add_le_add (hUU₀ (y, ν)) (hUU₀ (shiftSite4D y ν, μ)))
      rw [hA_n] at this; nlinarith [norm_nonneg (X_e (shiftSite4D y ν, μ))]
    have hb4 : frobNorm T₄ ≤ 4 * ε * ‖X_e (y, ν)‖ := by
      have := frobNorm_conj_diff_cbif F u₄ v₄ (A (y, ν))
      rw [hA_n] at this; nlinarith [hUU₀ (y, ν), norm_nonneg (X_e (y, ν))]
    have hlin : frobNorm (T₁ + T₂ - T₃ - T₄) ≤ 4 * ε * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
        ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖) := by
      linarith only [ht1, ht2, ht3, hb1, hb2, hb3, hb4]
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hlin 2
    have hcs : ∀ a₁ a₂ a₃ a₄ : ℝ, (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) :=
      fun a₁ a₂ a₃ a₄ ↦ by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
          sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
    calc frobNorm (T₁ + T₂ - T₃ - T₄) ^ 2
        ≤ (4 * ε * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
            ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖)) ^ 2 := hsq
      _ = 16 * ε ^ 2 * (‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
            ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖) ^ 2 := by ring
      _ ≤ 16 * ε ^ 2 * (4 * (‖X_e (y, μ)‖ ^ 2 + ‖X_e (shiftSite4D y μ, ν)‖ ^ 2 +
            ‖X_e (shiftSite4D y ν, μ)‖ ^ 2 + ‖X_e (y, ν)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs _ _ _ _) (by positivity)
      _ = _ := by ring
  have hshift_sum : ∀ (α β : Fin 4),
      (∑ y : Site4D Nf, ‖X_e (shiftSite4D y α, β)‖ ^ 2) = ∑ y : Site4D Nf, ‖X_e (y, β)‖ ^ 2 :=
    fun α β ↦ by
      let e_sh : Site4D Nf ≃ Site4D Nf :=
        { toFun := fun y ↦ shiftSite4D y α
          invFun := fun y ↦ Function.update y α (y α - 1)
          left_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h]
          right_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h] }
      exact Equiv.sum_comp e_sh (fun y ↦ ‖X_e (y, β)‖ ^ 2)
  have hsum_dir : (∑ p : Plaquette4D Nf,
        (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
         ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2)) =
      6 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
    let D : Fin 4 → ℝ := fun α ↦ ∑ y : Site4D Nf, ‖X_e (y, α)‖ ^ 2
    have hD_tot : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) = ∑ α : Fin 4, D α := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hD_tot, Fintype.sum_prod_type, Finset.sum_comm]
    have hplane : ∀ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 },
        (∑ y : Site4D Nf,
          (‖X_e (y, pl.1.1)‖ ^ 2 + ‖X_e (shiftSite4D y pl.1.1, pl.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D y pl.1.2, pl.1.1)‖ ^ 2 + ‖X_e (y, pl.1.2)‖ ^ 2)) =
        2 * D pl.1.1 + 2 * D pl.1.2 := fun pl ↦ by
      simp only [Finset.sum_add_distrib, hshift_sum, D]; ring
    simp_rw [hplane]
    have h6 : ∀ f : Fin 4 → ℝ,
        (∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 }, (2 * f pl.1.1 + 2 * f pl.1.2)) =
          6 * ∑ α : Fin 4, f α := fun f ↦ by
      have hcard : ∀ α : Fin 4,
          ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
            pl.1.1 = α).card : ℕ) +
          ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
            pl.1.2 = α).card : ℕ) = 3 := by intro α; fin_cases α <;> decide
      have h1 : (∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 }, f pl.1.1) =
          ∑ α : Fin 4, ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
            pl.1.1 = α).card : ℝ) * f α := by
        calc (∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 }, f pl.1.1)
            = ∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 },
                ∑ α : Fin 4, if pl.1.1 = α then f α else 0 :=
                Finset.sum_congr rfl fun pl _ ↦ by rw [Finset.sum_ite_eq]; simp
          _ = ∑ α : Fin 4, ∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 },
                if pl.1.1 = α then f α else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun α _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 }, f pl.1.2) =
          ∑ α : Fin 4, ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
            pl.1.2 = α).card : ℝ) * f α := by
        calc (∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 }, f pl.1.2)
            = ∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 },
                ∑ α : Fin 4, if pl.1.2 = α then f α else 0 :=
                Finset.sum_congr rfl fun pl _ ↦ by rw [Finset.sum_ite_eq]; simp
          _ = ∑ α : Fin 4, ∑ pl : { p : Fin 4 × Fin 4 // p.1 < p.2 },
                if pl.1.2 = α then f α else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun α _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2,
        ← mul_add, ← Finset.sum_add_distrib]
      have h3 : (∑ α : Fin 4,
          (((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
              pl.1.1 = α).card : ℝ) * f α +
           ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
              pl.1.2 = α).card : ℝ) * f α)) = 3 * ∑ α : Fin 4, f α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hc : ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
              pl.1.1 = α).card : ℝ) +
            ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
              pl.1.2 = α).card : ℝ) = 3 := by exact_mod_cast hcard α
        calc ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
                pl.1.1 = α).card : ℝ) * f α +
              ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
                pl.1.2 = α).card : ℝ) * f α
            = (((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
                pl.1.1 = α).card : ℝ) +
              ((Finset.univ.filter fun pl : { p : Fin 4 × Fin 4 // p.1 < p.2 } ↦
                pl.1.2 = α).card : ℝ)) * f α := by ring
          _ = 3 * f α := by rw [hc]
      rw [h3]; ring
    exact h6 D
  calc (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p) ^ 2)
      ≤ ∑ p : Plaquette4D Nf, 64 * ε ^ 2 *
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hplaq_pt p
    _ = 64 * ε ^ 2 * ∑ p : Plaquette4D Nf,
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) := by
        rw [Finset.mul_sum]
    _ = 384 * ε ^ 2 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by rw [hsum_dir]; ring

private lemma frobNorm_signedStepsTransportList_twoBg_cbif
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (L : List (G × G × F.lieAlg × Bool)) (g h : G) (C : ℝ),
      0 ≤ C → frobNorm (F.rep.ρ g - F.rep.ρ h) ≤ C →
      (∀ t ∈ L, frobNorm (F.rep.ρ t.1 - F.rep.ρ t.2.1) ≤ ε) →
      frobNorm (((signedStepsTransportList F g (L.map fun t ↦ (t.1, t.2.2))).sum).1 -
        ((signedStepsTransportList F h (L.map fun t ↦ (t.2.1, t.2.2))).sum).1) ≤
        2 * (C + (L.length : ℝ) * ε) * (L.map fun t ↦ frobNorm t.2.2.1.1).sum := by
  intro L
  induction L with
  | nil =>
      intro g h C _ _ _
      simp [signedStepsTransportList, frobNorm_zero]
  | cons hd tl ih =>
      rcases hd with ⟨u, v, X, dir⟩
      intro g h C hC hgh hL
      have huv : frobNorm (F.rep.ρ u - F.rep.ρ v) ≤ ε := hL (u, v, X, dir) List.mem_cons_self
      have htl : ∀ t ∈ tl, frobNorm (F.rep.ρ t.1 - F.rep.ρ t.2.1) ≤ ε :=
        fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
      have hsum_nn : 0 ≤ (tl.map fun t ↦ frobNorm t.2.2.1.1).sum :=
        List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨t, _, rfl⟩; exact frobNorm_nonneg _
      have hconj_bd : ∀ (a b : G) (Y : F.lieAlg),
          frobNorm ((faithfulAdjointConj F a Y).1 - (faithfulAdjointConj F b Y).1) ≤
            2 * frobNorm (F.rep.ρ a - F.rep.ρ b) * frobNorm Y.1 := fun a b Y ↦ by
        dsimp only [faithfulAdjointConj]
        rw [← rep_inv_eq_conjTranspose_cbif, ← rep_inv_eq_conjTranspose_cbif]
        exact frobNorm_conj_diff_cbif F a b Y.1
      cases dir
      · simp only [List.map_cons, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        have hgh' : frobNorm (F.rep.ρ (g * u⁻¹) - F.rep.ρ (h * v⁻¹)) ≤ C + ε := by
          have h1 := frobNorm_rep_mul_sub_mul_cbif F g u⁻¹ h v⁻¹
          rw [frobNorm_rep_sub_inv_cbif] at h1
          linarith only [h1, hgh, huv]
        have hrest := ih (g * u⁻¹) (h * v⁻¹) (C + ε) (by linarith) hgh' htl
        have hhd : frobNorm ((faithfulAdjointConj F g (-X)).1 -
            (faithfulAdjointConj F h (-X)).1) ≤ 2 * C * frobNorm X.1 := by
          have h1 := hconj_bd g h (-X)
          have hneg : frobNorm (-X : F.lieAlg).1 = frobNorm X.1 := frobNorm_neg X.1
          rw [hneg] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgh (by norm_num)) (frobNorm_nonneg _))
        have hsp : ((faithfulAdjointConj F g (-X)).1 +
              ((signedStepsTransportList F (g * u⁻¹) (tl.map fun t ↦ (t.1, t.2.2))).sum).1) -
            ((faithfulAdjointConj F h (-X)).1 +
              ((signedStepsTransportList F (h * v⁻¹) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1) =
            ((faithfulAdjointConj F g (-X)).1 - (faithfulAdjointConj F h (-X)).1) +
            (((signedStepsTransportList F (g * u⁻¹) (tl.map fun t ↦ (t.1, t.2.2))).sum).1 -
              ((signedStepsTransportList F (h * v⁻¹) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1) := by
          abel
        rw [hsp]
        have ht := frobNorm_add_le
          ((faithfulAdjointConj F g (-X)).1 - (faithfulAdjointConj F h (-X)).1)
          (((signedStepsTransportList F (g * u⁻¹) (tl.map fun t ↦ (t.1, t.2.2))).sum).1 -
            ((signedStepsTransportList F (h * v⁻¹) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1)
        have hX_nn : 0 ≤ frobNorm X.1 := frobNorm_nonneg _
        have hstep1 : 2 * C * frobNorm X.1 ≤ 2 * (C + ((tl.length : ℝ) + 1) * ε) * frobNorm X.1 :=
          mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) tl.length]) hX_nn
        have hstep2 : 2 * (C + ε + (tl.length : ℝ) * ε) * (tl.map fun t ↦ frobNorm t.2.2.1.1).sum =
            2 * (C + ((tl.length : ℝ) + 1) * ε) * (tl.map fun t ↦ frobNorm t.2.2.1.1).sum := by
          ring
        linarith only [ht, hhd, hrest, hstep1, hstep2]
      · simp only [List.map_cons, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        have hgh' : frobNorm (F.rep.ρ (g * u) - F.rep.ρ (h * v)) ≤ C + ε := by
          have h1 := frobNorm_rep_mul_sub_mul_cbif F g u h v
          linarith only [h1, hgh, huv]
        have hrest := ih (g * u) (h * v) (C + ε) (by linarith) hgh' htl
        have hhd : frobNorm ((faithfulAdjointConj F (g * u) X).1 -
            (faithfulAdjointConj F (h * v) X).1) ≤ 2 * (C + ε) * frobNorm X.1 :=
          (hconj_bd (g * u) (h * v) X).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgh' (by norm_num)) (frobNorm_nonneg _))
        have hsp : ((faithfulAdjointConj F (g * u) X).1 +
              ((signedStepsTransportList F (g * u) (tl.map fun t ↦ (t.1, t.2.2))).sum).1) -
            ((faithfulAdjointConj F (h * v) X).1 +
              ((signedStepsTransportList F (h * v) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1) =
            ((faithfulAdjointConj F (g * u) X).1 - (faithfulAdjointConj F (h * v) X).1) +
            (((signedStepsTransportList F (g * u) (tl.map fun t ↦ (t.1, t.2.2))).sum).1 -
              ((signedStepsTransportList F (h * v) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1) := by
          abel
        rw [hsp]
        have ht := frobNorm_add_le
          ((faithfulAdjointConj F (g * u) X).1 - (faithfulAdjointConj F (h * v) X).1)
          (((signedStepsTransportList F (g * u) (tl.map fun t ↦ (t.1, t.2.2))).sum).1 -
            ((signedStepsTransportList F (h * v) (tl.map fun t ↦ (t.2.1, t.2.2))).sum).1)
        have hX_nn : 0 ≤ frobNorm X.1 := frobNorm_nonneg _
        have hstep1 : 2 * (C + ε) * frobNorm X.1 ≤
            2 * (C + ((tl.length : ℝ) + 1) * ε) * frobNorm X.1 :=
          mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) tl.length]) hX_nn
        have hstep2 : 2 * (C + ε + (tl.length : ℝ) * ε) * (tl.map fun t ↦ frobNorm t.2.2.1.1).sum =
            2 * (C + ((tl.length : ℝ) + 1) * ε) * (tl.map fun t ↦ frobNorm t.2.2.1.1).sum := by
          ring
        linarith only [ht, hhd, hrest, hstep1, hstep2]

private lemma stapled_mean_curl_diff_sum_twoBg_le_cbif
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U U₀ : Link4D Nf → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hUU₀ : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε)
    (X_l : Link4D Nf → F.lieAlg) :
    (∑ ℓ : Link4D Nc,
      frobNorm ((covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) ≤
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
  have hcond_block : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
      ζ α = false →
      condStepSite (blockSite4D (Nf := Nf) z ζ) α b =
        blockSite4D (Nf := Nf) z (if b then Function.update ζ α true else ζ) := fun z ζ α b hζ ↦ by
    cases b
    · rfl
    · simp only [condStepSite, Bool.cond_true, ↓reduceIte]
      funext γ; by_cases hγ : γ = α
      · subst hγ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hζ]
      · simp [shiftSite4D, blockSite4D, fineOffset, hγ]
  have hpath_le : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      η ∈ faceOffsets4D ℓ.2 →
      frobNorm ((covStapledPathCurl F U X_l ℓ η σ).1 -
        (covStapledPathCurl F U₀ X_l ℓ η σ).1) ≤
        20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))) := by
    intro ℓ η σ hη
    let y0 := dblSite4D (Nf := Nf) ℓ.1
    let y1 := condStepSite y0 (σ 0) (η (σ 0))
    let y2 := condStepSite y1 (σ 1) (η (σ 1))
    let y3 := condStepSite y2 (σ 2) (η (σ 2))
    let b0 := blockSite4D (Nf := Nf) ℓ.1 η
    let b1 := shiftSite4D b0 ℓ.2
    let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
    let z1 := condStepSite z0 (σ 0) (η (σ 0))
    let z2 := condStepSite z1 (σ 1) (η (σ 1))
    let z3 := condStepSite z2 (σ 2) (η (σ 2))
    let mkPair : Site4D Nf → Fin 4 → Bool → Bool → (G × G × F.lieAlg × Bool) :=
      fun s α b dir ↦ if b then (U (s, α), U₀ (s, α), X_l (s, α), dir)
        else ((1 : G), (1 : G), (0 : F.lieAlg), dir)
    let L : List (G × G × F.lieAlg × Bool) :=
      [mkPair y0 (σ 0) (η (σ 0)) true, mkPair y1 (σ 1) (η (σ 1)) true,
       mkPair y2 (σ 2) (η (σ 2)) true, mkPair y3 (σ 3) (η (σ 3)) true,
       (U (b0, ℓ.2), U₀ (b0, ℓ.2), X_l (b0, ℓ.2), true),
       (U (b1, ℓ.2), U₀ (b1, ℓ.2), X_l (b1, ℓ.2), true),
       mkPair z3 (σ 3) (η (σ 3)) false, mkPair z2 (σ 2) (η (σ 2)) false,
       mkPair z1 (σ 1) (η (σ 1)) false, mkPair z0 (σ 0) (η (σ 0)) false]
    have hmap1_if : ∀ (s : Site4D Nf) (α : Fin 4) (b dir : Bool),
        ((if b then (U (s, α), U₀ (s, α), X_l (s, α), dir) else ((1 : G), (1 : G), (0 : F.lieAlg), dir)).1,
         (if b then (U (s, α), U₀ (s, α), X_l (s, α), dir) else ((1 : G), (1 : G), (0 : F.lieAlg), dir)).2.2) =
          if b then (U (s, α), X_l (s, α), dir) else ((1 : G), (0 : F.lieAlg), dir) :=
      fun _ _ b _ ↦ by cases b <;> rfl
    have hmap2_if : ∀ (s : Site4D Nf) (α : Fin 4) (b dir : Bool),
        ((if b then (U (s, α), U₀ (s, α), X_l (s, α), dir) else ((1 : G), (1 : G), (0 : F.lieAlg), dir)).2.1,
         (if b then (U (s, α), U₀ (s, α), X_l (s, α), dir) else ((1 : G), (1 : G), (0 : F.lieAlg), dir)).2.2) =
          if b then (U₀ (s, α), X_l (s, α), dir) else ((1 : G), (0 : F.lieAlg), dir) :=
      fun _ _ b _ ↦ by cases b <;> rfl
    have hL1 : L.map (fun t ↦ (t.1, t.2.2)) = stapledPathSteps F U X_l ℓ η σ := by
      dsimp only [L, mkPair, y0, y1, y2, y3, b0, b1, z0, z1, z2, z3]; unfold stapledPathSteps
      simp only [List.map_cons, List.map_nil, hmap1_if]
    have hL2 : L.map (fun t ↦ (t.2.1, t.2.2)) = stapledPathSteps F U₀ X_l ℓ η σ := by
      dsimp only [L, mkPair, y0, y1, y2, y3, b0, b1, z0, z1, z2, z3]; unfold stapledPathSteps
      simp only [List.map_cons, List.map_nil, hmap2_if]
    have hpair_bd : ∀ (s : Site4D Nf) (α : Fin 4) (b dir : Bool),
        frobNorm (F.rep.ρ (mkPair s α b dir).1 - F.rep.ρ (mkPair s α b dir).2.1) ≤ ε :=
      fun s α b _ ↦ by
        cases b
        · simp only [mkPair, Bool.false_eq_true, ↓reduceIte, sub_self, frobNorm_zero]; exact hε
        · simp only [mkPair, ↓reduceIte]; exact hUU₀ (s, α)
    have hL_bd : ∀ t ∈ L, frobNorm (F.rep.ρ t.1 - F.rep.ρ t.2.1) ≤ ε := by
      intro t ht
      dsimp only [L] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
      · exact hUU₀ _
      · exact hUU₀ _
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
      · exact hpair_bd _ _ _ _
    have hbd := frobNorm_signedStepsTransportList_twoBg_cbif F hε L 1 1 0 le_rfl
      (by rw [sub_self, frobNorm_zero]) hL_bd
    rw [hL1, hL2] at hbd
    change frobNorm ((covStapledPathCurl F U X_l ℓ η σ).1 -
      (covStapledPathCurl F U₀ X_l ℓ η σ).1) ≤ _ at hbd
    have hlen : L.length = 10 := rfl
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
        rw [h0]; exact hcond_block z _ (σ 0) (η (σ 0)) rfl
      have hζ1_1 : ζ1 (σ 1) = false := by dsimp only [ζ1]; split_ifs <;> simp [hσ01]
      let ζ2 : Fin 4 → Bool := if η (σ 1) then Function.update ζ1 (σ 1) true else ζ1
      have h2 : condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) =
          blockSite4D (Nf := Nf) z ζ2 := by
        rw [h1]; exact hcond_block z ζ1 (σ 1) (η (σ 1)) hζ1_1
      have hζ2_2 : ζ2 (σ 2) = false := by dsimp only [ζ2, ζ1]; split_ifs <;> simp [hσ02, hσ12]
      let ζ3 : Fin 4 → Bool := if η (σ 2) then Function.update ζ2 (σ 2) true else ζ2
      have h3 : condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) = blockSite4D (Nf := Nf) z ζ3 := by
        rw [h2]; exact hcond_block z ζ2 (σ 2) (η (σ 2)) hζ2_2
      exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
    obtain ⟨⟨ζy0, hy0⟩, ⟨ζy1, hy1⟩, ⟨ζy2, hy2⟩, ⟨ζy3, hy3⟩⟩ := hfwd4 ℓ.1
    obtain ⟨⟨ζz0, hz0⟩, ⟨ζz1, hz1⟩, ⟨ζz2, hz2⟩, ⟨ζz3, hz3⟩⟩ := hfwd4 (shiftSite4D ℓ.1 ℓ.2)
    have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hb1_eq : b1 = blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true) := by
      dsimp only [b1, b0]; funext γ; by_cases hγ : γ = ℓ.2
      · subst hγ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hη_false]
      · simp [shiftSite4D, blockSite4D, fineOffset, hγ]
    have hmk_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b dir : Bool),
        frobNorm (mkPair (blockSite4D (Nf := Nf) z ζ) α b dir).2.2.1.1 ≤ Real.sqrt (B z) :=
      fun z ζ α b _ ↦ by
        cases b
        · simp [mkPair, frobNorm_zero, Real.sqrt_nonneg]
        · simpa [mkPair] using hcell_le z ζ α
    have hsum10 : (L.map fun t ↦ frobNorm t.2.2.1.1).sum ≤
        6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)) := by
      dsimp only [L]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 := hmk_le ℓ.1 ζy0 (σ 0) (η (σ 0)) true; rw [← hy0] at h0
      have h1 := hmk_le ℓ.1 ζy1 (σ 1) (η (σ 1)) true; rw [← hy1] at h1
      have h2 := hmk_le ℓ.1 ζy2 (σ 2) (η (σ 2)) true; rw [← hy2] at h2
      have h3 := hmk_le ℓ.1 ζy3 (σ 3) (η (σ 3)) true; rw [← hy3] at h3
      have h4 := hcell_le ℓ.1 η ℓ.2
      have h5 := hcell_le ℓ.1 (Function.update η ℓ.2 true) ℓ.2; rw [← hb1_eq] at h5
      have h6 := hmk_le (shiftSite4D ℓ.1 ℓ.2) ζz3 (σ 3) (η (σ 3)) false; rw [← hz3] at h6
      have h7 := hmk_le (shiftSite4D ℓ.1 ℓ.2) ζz2 (σ 2) (η (σ 2)) false; rw [← hz2] at h7
      have h8 := hmk_le (shiftSite4D ℓ.1 ℓ.2) ζz1 (σ 1) (η (σ 1)) false; rw [← hz1] at h8
      have h9 := hmk_le (shiftSite4D ℓ.1 ℓ.2) ζz0 (σ 0) (η (σ 0)) false; rw [← hz0] at h9
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    have h20 : 2 * (0 + (10 : ℝ) * ε) = 20 * ε := by ring
    rw [Nat.cast_ofNat, h20] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hsum10 (by positivity))
  have hmean_sq : ∀ ℓ : Link4D Nc,
      frobNorm ((covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2 ≤
        40000 * ε ^ 2 * (B ℓ.1 + B (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
    have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
    have hcard_p : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by decide
    have hdiff_eq : (covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1 =
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1) := by
      unfold covStapledMeanCurl
      simp only [Submodule.coe_smul, Submodule.coe_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_eq, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    have hsum_le : frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1)) ≤
        192 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) := by
      have h1 := frobNorm_sum_le (faceOffsets4D ℓ.2) (fun η ↦ ∑ σ : Equiv.Perm (Fin 4),
        ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1))
      have h2 : (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1))) ≤
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) :=
        Finset.sum_le_sum fun η hη ↦
          (frobNorm_sum_le Finset.univ _).trans
            (Finset.sum_le_sum fun σ _ ↦ hpath_le ℓ η σ hη)
      simp only [Finset.sum_const, hcard_p, hcard_f, nsmul_eq_mul, Nat.cast_ofNat] at h2
      calc frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1))
          ≤ 8 * (24 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2))))) :=
            h1.trans h2
        _ = 192 * (20 * ε * (6 * Real.sqrt (B ℓ.1) + 4 * Real.sqrt (B (shiftSite4D ℓ.1 ℓ.2)))) := by
            ring
    have hlin : (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U X_l ℓ η σ).1 - (covStapledPathCurl F U₀ X_l ℓ η σ).1)) ≤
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
      linarith only [h1, hB1, hB2]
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
  calc (∑ ℓ : Link4D Nc,
          frobNorm ((covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2)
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

/-- **`CBIF2a` (`curvedQuadHessMat_twoBg_spectral_sandwich`):**
    Arbitrary-background `Nc`-independent spectral sandwich for **any two** fine backgrounds
    `U, U₀ : Link4D Nf → G` with `∀ e, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε` and
    `c₀`-coercive `H_{U₀}` (NO `U₀ = 1` assumption!). -/
theorem curvedQuadHessMat_twoBg_spectral_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U U₀ : Link4D Nf → G) {β a ε c₀ : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε) (hc₀ : 0 < c₀)
    (hUU₀ : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf U₀ β a).mulVec x)) :
    let H_U := curvedQuadHessMat F hNf U β a
    let H_0 := curvedQuadHessMat F hNf U₀ β a
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀)
    (∀ x, |Real.sqrt (dotProduct x (H_U.mulVec x)) - Real.sqrt (dotProduct x (H_0.mulVec x))| ≤
      η₀ * Real.sqrt (dotProduct x (H_0.mulVec x))) ∧
    (∀ x, dotProduct x (H_U.mulVec x) ≤ (1 + η₀) ^ 2 * dotProduct x (H_0.mulVec x)) ∧
    (η₀ ≤ 1 → ∀ x, (1 - η₀) ^ 2 * dotProduct x (H_0.mulVec x) ≤ dotProduct x (H_U.mulVec x)) := by
  intro H_U H_0 η₀
  have hsqrt_diff : ∀ x,
      |Real.sqrt (dotProduct x (H_U.mulVec x)) - Real.sqrt (dotProduct x (H_0.mulVec x))| ≤
        η₀ * Real.sqrt (dotProduct x (H_0.mulVec x)) := by
    intro x
    obtain ⟨_, hquadU, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
    obtain ⟨_, hquad0, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U₀ hβ.le ha.le
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let ξ_x : I → EuclideanSpace ℝ (Fin m) := fun i ↦
      WithLp.toLp 2 (fun c ↦ x (coordIdxEquiv_cbif I m (i, c)))
    have hfluct_id : fluctToCoord_cbif I m ξ_x = x := by
      funext k; dsimp only [fluctToCoord_cbif, ξ_x]
      have hp : (((coordIdxEquiv_cbif I m).symm k).1, ((coordIdxEquiv_cbif I m).symm k).2) =
          (coordIdxEquiv_cbif I m).symm k := Prod.mk.eta
      rw [hp, (coordIdxEquiv_cbif I m).apply_symm_apply]
    have hsum_ξx : (∑ i : I, ‖ξ_x i‖ ^ 2) = ∑ k, x k ^ 2 := by
      have h1 : ∀ i : I, ‖ξ_x i‖ ^ 2 = ∑ c : Fin m, x (coordIdxEquiv_cbif I m (i, c)) ^ 2 :=
        fun i ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [ξ_x]; rw [Real.norm_eq_abs, sq_abs]
      simp_rw [h1]; rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp (coordIdxEquiv_cbif I m) (fun k ↦ x k ^ 2)
    have hqU' : dotProduct x (H_U.mulVec x) =
        β * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U
          (extendTreeZero (fun w ↦ ξ_x ((nonTreeCellEquiv hNf).symm w))) p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ_x i))) ℓ).1 ^ 2) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) := by
      have h := hquadU ξ_x
      change (1 / 2 : ℝ) * dotProduct (fluctToCoord_cbif I m ξ_x) (H_U.mulVec (fluctToCoord_cbif I m ξ_x)) = _ at h
      rw [hfluct_id] at h; linarith
    have hq0' : dotProduct x (H_0.mulVec x) =
        β * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U₀
          (extendTreeZero (fun w ↦ ξ_x ((nonTreeCellEquiv hNf).symm w))) p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U₀
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ_x i))) ℓ).1 ^ 2) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) := by
      have h := hquad0 ξ_x
      change (1 / 2 : ℝ) * dotProduct (fluctToCoord_cbif I m ξ_x) (H_0.mulVec (fluctToCoord_cbif I m ξ_x)) = _ at h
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
        frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p) ^ 2) ≤
        384 * ε ^ 2 * ∑ k, x k ^ 2 := by
      rw [← hsum_Xe]; exact plaq_curl_diff_sum_twoBg_le_cbif F U U₀ hε hUU₀ X_e
    have hstap_diff : (∑ ℓ : Link4D Nc,
        frobNorm ((covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) ≤
        320000 * ε ^ 2 * ∑ k, x k ^ 2 := by
      rw [← hsum_Xl]; exact stapled_mean_curl_diff_sum_twoBg_le_cbif F hNf U U₀ hε hUU₀ X_l
    have hdiff_tot : (β * ∑ p : Plaquette4D Nf,
          (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F U₀ X_e p)) ^ 2) +
        (a * ∑ ℓ : Link4D Nc,
          (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
            frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) ≤
        (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 := by
      have hp1 : (∑ p : Plaquette4D Nf,
          (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F U₀ X_e p)) ^ 2) ≤
          ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p - covPlaqCurl F U₀ X_e p) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ by
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (frobNorm_abs_sub_le_cbif (covPlaqCurl F U X_e p) (covPlaqCurl F U₀ X_e p)) 2
          rwa [sq_abs] at hsq
      have hs1 : (∑ ℓ : Link4D Nc,
          (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
            frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) ≤
          ∑ ℓ : Link4D Nc,
            frobNorm ((covStapledMeanCurl F U X_l ℓ).1 - (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ by
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (frobNorm_abs_sub_le_cbif (covStapledMeanCurl F U X_l ℓ).1
              (covStapledMeanCurl F U₀ X_l ℓ).1) 2
          rwa [sq_abs] at hsq
      have h1 := mul_le_mul_of_nonneg_left (hp1.trans hplaq_diff) hβ.le
      have h2 := mul_le_mul_of_nonneg_left (hs1.trans hstap_diff) ha.le
      linarith only [h1, h2]
    set SU := dotProduct x (H_U.mulVec x)
    set S0 := dotProduct x (H_0.mulVec x)
    have hSU_nn : 0 ≤ SU := by
      have hcR := F.hc_R_pos
      rw [hqU']
      exact add_nonneg (add_nonneg (mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hS0_ge : c₀ * (∑ k, x k ^ 2) ≤ S0 := hco₀ x
    have hS0_nn : 0 ≤ S0 := le_trans (mul_nonneg hc₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hS0_ge
    have hcross : (β * ∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F U₀ X_e p)) +
        (a * ∑ ℓ : Link4D Nc,
          frobNorm (covStapledMeanCurl F U X_l ℓ).1 * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) +
        F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2) ≤ Real.sqrt SU * Real.sqrt S0 := by
      have hcs_fin : ∀ {α : Type} (s : Finset α) (u v : α → ℝ),
          (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) :=
        fun s u v ↦ by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq s u v
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le h1
      have hp_cs := hcs_fin Finset.univ
        (fun p : Plaquette4D Nf ↦ Real.sqrt β * frobNorm (covPlaqCurl F U X_e p))
        (fun p : Plaquette4D Nf ↦ Real.sqrt β * frobNorm (covPlaqCurl F U₀ X_e p))
      have hs_cs := hcs_fin Finset.univ
        (fun ℓ : Link4D Nc ↦ Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1)
        (fun ℓ : Link4D Nc ↦ Real.sqrt a * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1)
      set P_U := β * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2
      set P_0 := β * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U₀ X_e p) ^ 2
      set W_U := a * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2
      set W_0 := a * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1 ^ 2
      set D_0 := F.c_R / 12 * ∑ i : I, ‖ξ_x i‖ ^ 2
      have hp_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F U X_e p)) *
          (Real.sqrt β * frobNorm (covPlaqCurl F U₀ X_e p))) =
          β * ∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F U₀ X_e p) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]
      have hpU_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F U X_e p)) ^ 2) = P_U := by
        dsimp only [P_U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hβ.le]
      have hp0_eq : (∑ p : Plaquette4D Nf,
          (Real.sqrt β * frobNorm (covPlaqCurl F U₀ X_e p)) ^ 2) = P_0 := by
        dsimp only [P_0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hβ.le]
      have hs_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1) *
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1)) =
          a * ∑ ℓ : Link4D Nc,
            frobNorm (covStapledMeanCurl F U X_l ℓ).1 * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt ha.le]
      have hsU_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U X_l ℓ).1) ^ 2) = W_U := by
        dsimp only [W_U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha.le]
      have hs0_eq : (∑ ℓ : Link4D Nc,
          (Real.sqrt a * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) = W_0 := by
        dsimp only [W_0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha.le]
      rw [hp_eq, hpU_eq, hp0_eq] at hp_cs
      rw [hs_eq, hsU_eq, hs0_eq] at hs_cs
      have hcR := F.hc_R_pos
      have hPU_nn : 0 ≤ P_U := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hP0_nn : 0 ≤ P_0 := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hWU_nn : 0 ≤ W_U := mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hW0_nn : 0 ≤ W_0 := mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hD0_nn : 0 ≤ D_0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h3cs : Real.sqrt P_U * Real.sqrt P_0 + Real.sqrt W_U * Real.sqrt W_0 + D_0 ≤
          Real.sqrt (P_U + W_U + D_0) * Real.sqrt (P_0 + W_0 + D_0) := by
        set rPU := Real.sqrt P_U; set rP0 := Real.sqrt P_0
        set rWU := Real.sqrt W_U; set rW0 := Real.sqrt W_0
        set rD := Real.sqrt D_0
        have hident : (P_U + W_U + D_0) * (P_0 + W_0 + D_0) -
            (rPU * rP0 + rWU * rW0 + D_0) ^ 2 =
            (rPU * rW0 - rWU * rP0) ^ 2 + (rPU * rD - rD * rP0) ^ 2 +
            (rWU * rD - rD * rW0) ^ 2 := by
          rw [← Real.sq_sqrt hPU_nn, ← Real.sq_sqrt hP0_nn, ← Real.sq_sqrt hWU_nn,
            ← Real.sq_sqrt hW0_nn, ← Real.sq_sqrt hD0_nn]; ring
        have hnn : 0 ≤ (rPU * rW0 - rWU * rP0) ^ 2 + (rPU * rD - rD * rP0) ^ 2 +
            (rWU * rD - rD * rW0) ^ 2 :=
          add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        have hsq : (rPU * rP0 + rWU * rW0 + D_0) ^ 2 ≤ (P_U + W_U + D_0) * (P_0 + W_0 + D_0) := by
          linarith only [hident, hnn]
        rw [← Real.sqrt_mul (add_nonneg (add_nonneg hPU_nn hWU_nn) hD0_nn)]
        exact Real.le_sqrt_of_sq_le hsq
      rw [hqU', hq0']
      exact (add_le_add (add_le_add hp_cs hs_cs) (le_refl D_0)).trans h3cs
    have hsq_rt : (Real.sqrt SU - Real.sqrt S0) ^ 2 ≤
        (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 := by
      have hexp_d : (β * ∑ p : Plaquette4D Nf,
            (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F U₀ X_e p)) ^ 2) +
          (a * ∑ ℓ : Link4D Nc,
            (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
              frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) =
          SU + S0 - 2 * ((β * ∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F U₀ X_e p)) +
          (a * ∑ ℓ : Link4D Nc,
            frobNorm (covStapledMeanCurl F U X_l ℓ).1 * frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) +
          F.c_R / 12 * (∑ i : I, ‖ξ_x i‖ ^ 2)) := by
        rw [hqU', hq0']
        have hp_exp : (∑ p : Plaquette4D Nf,
            (frobNorm (covPlaqCurl F U X_e p) - frobNorm (covPlaqCurl F U₀ X_e p)) ^ 2) =
            (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2) +
            (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U₀ X_e p) ^ 2) -
            2 * ∑ p : Plaquette4D Nf,
              frobNorm (covPlaqCurl F U X_e p) * frobNorm (covPlaqCurl F U₀ X_e p) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        have hs_exp : (∑ ℓ : Link4D Nc,
            (frobNorm (covStapledMeanCurl F U X_l ℓ).1 -
              frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1) ^ 2) =
            (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2) +
            (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1 ^ 2) -
            2 * ∑ ℓ : Link4D Nc,
              frobNorm (covStapledMeanCurl F U X_l ℓ).1 *
                frobNorm (covStapledMeanCurl F U₀ X_l ℓ).1 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
        rw [hp_exp, hs_exp]; ring
      have hsq_id : (Real.sqrt SU - Real.sqrt S0) ^ 2 = SU + S0 - 2 * (Real.sqrt SU * Real.sqrt S0) := by
        rw [sub_sq, Real.sq_sqrt hSU_nn, Real.sq_sqrt hS0_nn]; ring
      linarith only [hsq_id, hexp_d, hcross, hdiff_tot]
    have hbound_S0 : (384 * β + 320000 * a) * ε ^ 2 * ∑ k, x k ^ 2 ≤ η₀ ^ 2 * S0 := by
      have hdiv : ((384 * β + 320000 * a) * ε ^ 2) / c₀ ≥ 0 := by positivity
      rw [show η₀ ^ 2 = ((384 * β + 320000 * a) * ε ^ 2) / c₀ from Real.sq_sqrt hdiv]
      have h1 : (∑ k, x k ^ 2) ≤ S0 / c₀ := (le_div_iff₀ hc₀).mpr (by linarith only [hS0_ge])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (384 * β + 320000 * a) * ε ^ 2)
      have heq : ((384 * β + 320000 * a) * ε ^ 2) * (S0 / c₀) =
          (((384 * β + 320000 * a) * ε ^ 2) / c₀) * S0 := by ring
      linarith only [h2, heq]
    have hsq2 : |Real.sqrt SU - Real.sqrt S0| ^ 2 ≤ (η₀ * Real.sqrt S0) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hS0_nn]; exact hsq_rt.trans hbound_S0
    have hη_nn : 0 ≤ η₀ := Real.sqrt_nonneg _
    have habs_le := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg hη_nn (Real.sqrt_nonneg S0))] at habs_le
  refine ⟨hsqrt_diff, fun x ↦ ?_, fun hη1 x ↦ ?_⟩
  · have h1 := (abs_le.mp (hsqrt_diff x)).2
    have h2 : Real.sqrt (dotProduct x (H_U.mulVec x)) ≤
        (1 + η₀) * Real.sqrt (dotProduct x (H_0.mulVec x)) := by linarith
    have hS0_nn : 0 ≤ dotProduct x (H_0.mulVec x) :=
      le_trans (mul_nonneg hc₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco₀ x)
    have hSU_nn : 0 ≤ dotProduct x (H_U.mulVec x) := by
      have hcR := F.hc_R_pos
      obtain ⟨_, _, hco_u⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
      exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco_u x)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hSU_nn, mul_pow, Real.sq_sqrt hS0_nn] at hsq
    exact hsq
  · have h1 := (abs_le.mp (hsqrt_diff x)).1
    have h2 : (1 - η₀) * Real.sqrt (dotProduct x (H_0.mulVec x)) ≤
        Real.sqrt (dotProduct x (H_U.mulVec x)) := by linarith
    have hS0_nn : 0 ≤ dotProduct x (H_0.mulVec x) :=
      le_trans (mul_nonneg hc₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco₀ x)
    have hSU_nn : 0 ≤ dotProduct x (H_U.mulVec x) := by
      have hcR := F.hc_R_pos
      obtain ⟨_, _, hco_u⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
      exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco_u x)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h2 2
    rw [mul_pow, Real.sq_sqrt hS0_nn, Real.sq_sqrt hSU_nn] at hsq
    exact hsq

/-- **`CBIF2b` (`curvedQuadHessMat_smoothBg_vs_coarseBlockBg_linearTransport_detRatio`):**
    Large-gauge `CGDE4a` linear-transport determinant evaluation comparing the smooth curved
    background Hessian `H_{U_V}` directly to the piecewise-constant coarse-block background
    Hessian `H_{B_V}` (`B_V = extendTreeOne (coarseBlockBg hNf V)`) for **EVERY** smooth coarse
    field `V : Link4D Nc → G` with **ARBITRARY** large-gauge exit links `V(x, μ) ∈ G`
    (ZERO small-link assumption on `V`!). Uses root 1390's
    `frobNorm_smoothBackground_sub_coarseBlockBg_le` and
    `curvedQuadHessMat_coercive_of_intraBlock_near_one` at `δ = 0`. -/
theorem curvedQuadHessMat_smoothBg_vs_coarseBlockBg_linearTransport_detRatio
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hsmall : (384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2 ≤
      (min (β / 2691840) (a / 192) + F.c_R / 12) / 16) :
    let H₀ := curvedQuadHessMat F hNf (extendTreeOne (coarseBlockBg hNf V)) β a
    let H := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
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
  set c_V : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
  have hcR := F.hc_R_pos
  have hcV : 0 < c_V := add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hco₀ : ∀ x, c_V * (∑ k, x k ^ 2) ≤ dotProduct x (H₀.mulVec x) := by
    refine curvedQuadHessMat_coercive_of_intraBlock_near_one F hNf
      (extendTreeOne (coarseBlockBg hNf V)) hβ ha le_rfl (by norm_num : 52 * (0 : ℝ) ≤ 1) ?_
    intro x ξ α hξ
    rw [extendTreeOne_coarseBlockBg_apply_cbif hNf V x ξ α, hξ]
    simp [F.rep.ρ_one, frobNorm_zero]
  have hdiff : ∀ e : Link4D Nf,
      frobNorm (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V) e) -
        F.rep.ρ (extendTreeOne (coarseBlockBg hNf V) e)) ≤ (27 / 2 : ℝ) * s := fun e ↦ by
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact frobNorm_smoothBackground_sub_coarseBlockBg_le F hNf V hs_nn hs10 hs ⟨e, he⟩
    · simp only [he, ↓reduceDIte, sub_self, frobNorm_zero]; positivity
  obtain ⟨_, hup, hlo⟩ := curvedQuadHessMat_twoBg_spectral_sandwich F hNf
    (extendTreeOne (covSmoothQuarterNonTree F hNf V)) (extendTreeOne (coarseBlockBg hNf V))
    hβ ha (by positivity) hcV hdiff hco₀
  set η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2) / c_V)
  have hη_le : η₀ ≤ 1 / 4 := by
    dsimp only [η₀]
    have hdiv : ((384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2) / c_V ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hcV]; linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  have hH₀_symm : H₀.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have hH_symm : H.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have hH_co : ∀ x, ((9 / 16 : ℝ) * c_V) * (∑ k, x k ^ 2) ≤ dotProduct x (H.mulVec x) := fun x ↦ by
    have h1 := hlo (by linarith) x
    have h2 : (9 / 16 : ℝ) ≤ (1 - η₀) ^ 2 := by nlinarith
    have hS0_nn : 0 ≤ dotProduct x (H₀.mulVec x) :=
      le_trans (mul_nonneg hcV.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco₀ x)
    calc ((9 / 16 : ℝ) * c_V) * (∑ k, x k ^ 2)
        = (9 / 16 : ℝ) * (c_V * ∑ k, x k ^ 2) := by ring
      _ ≤ (9 / 16 : ℝ) * dotProduct x (H₀.mulVec x) :=
          mul_le_mul_of_nonneg_left (hco₀ x) (by norm_num)
      _ ≤ (1 - η₀) ^ 2 * dotProduct x (H₀.mulVec x) := mul_le_mul_of_nonneg_right h2 hS0_nn
      _ ≤ dotProduct x (H.mulVec x) := h1
  have hH_lt3 : ∀ x, x ≠ 0 → dotProduct x (H.mulVec x) < 3 * dotProduct x (H₀.mulVec x) := by
    intro x hx
    have hsum_pos : 0 < ∑ k, x k ^ 2 := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, x k₀ ≠ 0 := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
    have hS0_pos : 0 < dotProduct x (H₀.mulVec x) := lt_of_lt_of_le (mul_pos hcV hsum_pos) (hco₀ x)
    have h1 := hup x
    have h2 : (1 + η₀) ^ 2 < 3 := by nlinarith [Real.sqrt_nonneg (((384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2) / c_V)]
    nlinarith
  have hbox : ∀ x, (1 / 2 : ℝ) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x) ∧
      dotProduct x (H.mulVec x) ≤ (5 / 2 : ℝ) * dotProduct x (H₀.mulVec x) := fun x ↦ by
    have hS0_nn : 0 ≤ dotProduct x (H₀.mulVec x) :=
      le_trans (mul_nonneg hcV.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hco₀ x)
    have h1 := hlo (by linarith) x
    have h2 := hup x
    have h3 : (1 / 2 : ℝ) ≤ (1 - η₀) ^ 2 := by nlinarith
    have h4 : (1 + η₀) ^ 2 ≤ (5 / 2 : ℝ) := by
      nlinarith [Real.sqrt_nonneg (((384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2) / c_V)]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hdet, hle1, hle2⟩ := posDef_linearTransport_half_thirdOrder_bound H₀ H hH₀_symm hH_symm
    hcV (by positivity) hco₀ hH_co hH_lt3
  exact ⟨hdet, hle1, hle2 hbox⟩

/-- **`CBIF2b'` (`curvedQuadHessMat_smoothBg_vs_coarseBlockBg_logDet_and_trace_bounds`):**
    Large-gauge upgrade of root 1393 (`TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D`):
    for **every** coarse field `V : Link4D Nc → G` whose quarter-angle shifts satisfy `s ≤ 1/10`
    (with **NO** bound on the distance of `V ℓ` from `1`), comparing `H_V` at the smooth background
    `extendTreeOne (covSmoothQuarterNonTree F hNf V)` against `H_B` at the coarse block background
    `extendTreeOne (coarseBlockBg hNf V)` with `c_V = min (β / 2691840) (a / 192) + F.c_R / 12`
    and `η_B = √((384 β + 320000 a) ((27 / 2) s)² / c_V) < 1` gives:
    `2 n log (1 - η_B) ≤ log det H_V - log det H_B ≤ 2 n log (1 + η_B)` and
    `|trace ((H_B⁻¹ (H_V - H_B))^(j + 1))| ≤ n (3 η_B)^(j + 1)` for every `j : ℕ`. -/
theorem curvedQuadHessMat_smoothBg_vs_coarseBlockBg_logDet_and_trace_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hsmall : (384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2 <
      min (β / 2691840) (a / 192) + F.c_R / 12) :
    let H_g := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) * lieDimSubgroup H_g hCl
    let c_V : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
    let η_B : ℝ := Real.sqrt (((384 * β + 320000 * a) * ((27 / 2 : ℝ) * s) ^ 2) / c_V)
    let H₀ := curvedQuadHessMat F hNf (extendTreeOne (coarseBlockBg hNf V)) β a
    let H := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
    let Y := H₀⁻¹ * (H - H₀)
    η_B < 1 ∧
    2 * (n : ℝ) * Real.log (1 - η_B) ≤ Real.log H.det - Real.log H₀.det ∧
    Real.log H.det - Real.log H₀.det ≤ 2 * (n : ℝ) * Real.log (1 + η_B) ∧
    ∀ j : ℕ, |(Y ^ (j + 1)).trace| ≤ (n : ℝ) * (3 * η_B) ^ (j + 1) := by
  intro H_g hCl n c_V η_B H₀ H Y
  have hcR := F.hc_R_pos
  have hcV : 0 < c_V := add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hη_nn : 0 ≤ η_B := Real.sqrt_nonneg _
  have hη_lt : η_B < 1 := by
    dsimp only [η_B]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact (div_lt_one hcV).mpr hsmall
  have hco₀ : ∀ x, c_V * (∑ k, x k ^ 2) ≤ dotProduct x (H₀.mulVec x) := by
    refine curvedQuadHessMat_coercive_of_intraBlock_near_one F hNf
      (extendTreeOne (coarseBlockBg hNf V)) hβ ha le_rfl (by norm_num : 52 * (0 : ℝ) ≤ 1) ?_
    intro x ξ α hξ
    rw [extendTreeOne_coarseBlockBg_apply_cbif hNf V x ξ α, hξ]
    simp [F.rep.ρ_one, frobNorm_zero]
  have hdiff : ∀ e : Link4D Nf,
      frobNorm (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V) e) -
        F.rep.ρ (extendTreeOne (coarseBlockBg hNf V) e)) ≤ (27 / 2 : ℝ) * s := fun e ↦ by
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact frobNorm_smoothBackground_sub_coarseBlockBg_le F hNf V hs_nn hs10 hs ⟨e, he⟩
    · simp only [he, ↓reduceDIte, sub_self, frobNorm_zero]; positivity
  obtain ⟨_, hup, hlo⟩ := curvedQuadHessMat_twoBg_spectral_sandwich F hNf
    (extendTreeOne (covSmoothQuarterNonTree F hNf V)) (extendTreeOne (coarseBlockBg hNf V))
    hβ ha (by positivity) hcV hdiff hco₀
  have hH₀_symm : H₀.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have hH_symm : H.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf _ hβ.le ha.le).1
  have h1m_pos : 0 < (1 - η_B) ^ 2 := sq_pos_of_pos (by linarith)
  have hH_co : ∀ x, ((1 - η_B) ^ 2 * c_V) * (∑ k, x k ^ 2) ≤ dotProduct x (H.mulVec x) := fun x ↦ by
    calc ((1 - η_B) ^ 2 * c_V) * (∑ k, x k ^ 2)
        = (1 - η_B) ^ 2 * (c_V * ∑ k, x k ^ 2) := by ring
      _ ≤ (1 - η_B) ^ 2 * dotProduct x (H₀.mulVec x) :=
          mul_le_mul_of_nonneg_left (hco₀ x) h1m_pos.le
      _ ≤ dotProduct x (H.mulVec x) := hlo hη_lt.le x
  obtain ⟨hlog_lo, hlog_hi, htr⟩ := posDef_logDet_and_trace_bounds_of_form_sandwich H₀ H
    hH₀_symm hH_symm hcV (mul_pos h1m_pos hcV) hco₀ hH_co h1m_pos (hlo hη_lt.le) hup
  have hlog1 : (n : ℝ) * Real.log ((1 - η_B) ^ 2) = 2 * (n : ℝ) * Real.log (1 - η_B) := by
    rw [Real.log_pow]; push_cast; ring
  have hlog2 : (n : ℝ) * Real.log ((1 + η_B) ^ 2) = 2 * (n : ℝ) * Real.log (1 + η_B) := by
    rw [Real.log_pow]; push_cast; ring
  have hmax_nn : 0 ≤ max (1 - (1 - η_B) ^ 2) ((1 + η_B) ^ 2 - 1) :=
    le_trans (by nlinarith) (le_max_right _ _)
  have hmax_le : max (1 - (1 - η_B) ^ 2) ((1 + η_B) ^ 2 - 1) ≤ 3 * η_B :=
    max_le (by nlinarith) (by nlinarith)
  refine ⟨hη_lt, ?_, ?_, fun j ↦ ?_⟩
  · exact (le_of_eq hlog1.symm).trans hlog_lo
  · exact hlog_hi.trans (le_of_eq hlog2)
  · exact (htr j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hmax_nn hmax_le (j + 1)) (Nat.cast_nonneg n))

/-- **`CBIF2c` (`curvedQuadHessMat_gaugeTransform_det_eq`):**
    Exact gauge invariance of `det(curvedQuadHessMat)` under **every** fine gauge transformation
    `g : Site4D Nf → G` and every fine background `U : Link4D Nf → G`: there exists an orthogonal
    matrix `Q` (`Qᵀ * Q = 1`) with `Qᵀ * H_{g·U} * Q = H_U`, hence
    **`(curvedQuadHessMat F hNf (gaugeTransform4D g U) β a).det = (curvedQuadHessMat F hNf U β a).det`**.
    Transfers `BIRT3b` immediately to every background gauge-equivalent to a small-link field. -/
theorem curvedQuadHessMat_gaugeTransform_det_eq
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (U : Link4D Nf → G) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) * lieDimSubgroup H hCl
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧
      Qᵀ * curvedQuadHessMat F hNf (gaugeTransform4D g U) β a * Q =
        curvedQuadHessMat F hNf U β a ∧
      (curvedQuadHessMat F hNf (gaugeTransform4D g U) β a).det =
        (curvedQuadHessMat F hNf U β a).det := by
  intro H hCl n
  let m : ℕ := lieDimSubgroup H hCl
  let I := Site4D Nc × CellNonTreeIdx
  let E := EuclideanSpace ℝ (Fin m)
  let eIdx := coordIdxEquiv_cbif I m
  let H_U := curvedQuadHessMat F hNf U β a
  let H_gU := curvedQuadHessMat F hNf (gaugeTransform4D g U) β a
  have hHU_symm : H_U.IsSymm := (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ ha).1
  have hHgU_symm : H_gU.IsSymm :=
    (curvedQuadHessMat_isSymm_and_quadForm_eq F hNf (gaugeTransform4D g U) hβ ha).1
  -- Per-element adjoint conjugation on `E = EuclideanSpace ℝ (Fin m)` as an `ℝ`-linear isometry.
  let adLie : G → lieTangent H hCl →ₗ[ℝ] lieTangent H hCl := fun h ↦
    { toFun := fun X ↦
        let X_alg : F.lieAlg := ⟨X.1, by rw [faithfulGaugeCarrier_lieAlg_eq_lieTangent F]; exact X.2⟩
        let Y_alg : F.lieAlg := faithfulAdjointConj F h X_alg
        ⟨Y_alg.1, by rw [← faithfulGaugeCarrier_lieAlg_eq_lieTangent F]; exact Y_alg.2⟩
      map_add' := fun X Y ↦ by
        apply Subtype.ext; dsimp only [faithfulAdjointConj]
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by
        apply Subtype.ext; dsimp only [faithfulAdjointConj, RingHom.id_apply]
        simp only [Submodule.coe_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let adE : G → E →ₗ[ℝ] E := fun h ↦
    ((chartToLie H hCl).symm.toLinearMap.comp (adLie h)).comp (chartToLie H hCl).toLinearMap
  have hadE_mat : ∀ (h : G) (v : E),
      (chartToLie H hCl (adE h v)).1 = F.rep.ρ h * (chartToLie H hCl v).1 * F.rep.ρ h⁻¹ := by
    intro h v
    change (chartToLie H hCl ((chartToLie H hCl).symm (adLie h (chartToLie H hCl v)))).1 = _
    rw [(chartToLie H hCl).apply_symm_apply]
    dsimp only [adLie, LinearMap.coe_mk, AddHom.coe_mk, faithfulAdjointConj]
    rw [rep_inv_eq_conjTranspose_cbif]; rfl
  have hadE_norm : ∀ (h : G) (v : E), ‖adE h v‖ = ‖v‖ := fun h v ↦ by
    rw [← frobNorm_chartToLie H hCl, hadE_mat, frobNorm_rep_mul_right_cbif,
      frobNorm_rep_mul_left_cbif, frobNorm_chartToLie H hCl]
  -- Coordinate-space linear map `L_g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` acting blockwise by `adE`.
  let toField : (Fin n → ℝ) →ₗ[ℝ] (I → E) :=
    { toFun := fun x i ↦ WithLp.toLp 2 (fun c ↦ x (eIdx (i, c)))
      map_add' := fun x y ↦ by funext i; apply PiLp.ext; intro c; rfl
      map_smul' := fun r x ↦ by funext i; apply PiLp.ext; intro c; rfl }
  let fromField : (I → E) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun ξ k ↦ (ξ (eIdx.symm k).1).ofLp (eIdx.symm k).2
      map_add' := fun ξ η ↦ by funext k; rfl
      map_smul' := fun r ξ ↦ by funext k; rfl }
  let siteOf : I → G := fun i ↦
    let e := (nonTreeCellEquiv hNf i).1
    g (shiftSite4D e.1 e.2)
  let actField : (I → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun ξ i ↦ adE (siteOf i) (ξ i)
      map_add' := fun ξ η ↦ by funext i; exact map_add (adE (siteOf i)) (ξ i) (η i)
      map_smul' := fun r ξ ↦ by funext i; exact map_smul (adE (siteOf i)) r (ξ i) }
  let L_g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (fromField.comp actField).comp toField
  let Q : Matrix (Fin n) (Fin n) ℝ := fun r c ↦ L_g (Pi.single c 1) r
  have hQ_mulVec : ∀ x : Fin n → ℝ, Q.mulVec x = L_g x := fun x ↦ by
    have hx : x = ∑ c : Fin n, x c • Pi.single c (1 : ℝ) := by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp [Pi.single_eq_same]
      · intro c _ hc; simp [Pi.single_eq_of_ne (Ne.symm hc)]
      · intro h; exact absurd (Finset.mem_univ r) h
    conv_rhs => rw [hx, map_sum]
    funext r
    simp only [Matrix.mulVec, dotProduct, Q, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hfrom_to : ∀ x : Fin n → ℝ, fromField (toField x) = x := fun x ↦ by
    funext k; dsimp only [fromField, toField, LinearMap.coe_mk, AddHom.coe_mk]
    have hp : ((eIdx.symm k).1, (eIdx.symm k).2) = eIdx.symm k := Prod.mk.eta
    rw [hp, eIdx.apply_symm_apply]
  have hsum_field : ∀ ξ : I → E, dotProduct (fromField ξ) (fromField ξ) = ∑ i : I, ‖ξ i‖ ^ 2 := by
    intro ξ
    have h1 : dotProduct (fromField ξ) (fromField ξ) = ∑ k : Fin n, (fromField ξ k) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [h1, ← Equiv.sum_comp eIdx (fun k ↦ (fromField ξ k) ^ 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [fromField, LinearMap.coe_mk, AddHom.coe_mk]
    rw [eIdx.symm_apply_apply (i, c), Real.norm_eq_abs, sq_abs]
  have hdot_symm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
      dotProduct a (Mᵀ.mulVec b) = dotProduct (M.mulVec a) b := fun M a b ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Symmetric matrix equality from quadratic form equality (polarization).
  have hsymm_eq_of_quad : ∀ (A B : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → B.IsSymm →
      (∀ x : Fin n → ℝ, dotProduct x (A.mulVec x) = dotProduct x (B.mulVec x)) → A = B := by
    intro A B hA hB hq
    have hbil : ∀ u v : Fin n → ℝ, dotProduct u (A.mulVec v) = dotProduct u (B.mulVec v) :=
      fun u v ↦ by
        have hdot_sym : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
            dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := fun M hM ↦ by
          have h := hdot_symm Mᵀ v u
          rw [Matrix.transpose_transpose] at h
          calc dotProduct v (M.mulVec u) = dotProduct (Mᵀ.mulVec v) u := h
            _ = dotProduct (M.mulVec v) u := by rw [hM]
            _ = dotProduct u (M.mulVec v) := dotProduct_comm _ _
        have hsum_id : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
            dotProduct (u + v) (M.mulVec (u + v)) =
              dotProduct u (M.mulVec u) + dotProduct v (M.mulVec v) + 2 * dotProduct u (M.mulVec v) :=
          fun M hM ↦ by
            rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hdot_sym M hM]
            ring
        have h1 := hq (u + v); have h2 := hq u; have h3 := hq v
        rw [hsum_id A hA, hsum_id B hB] at h1
        linarith only [h1, h2, h3]
    ext i j
    have heval : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        dotProduct (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single j (1 : ℝ))) = M i j := fun M ↦ by
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same, mul_one]
        · intro k _ hk; simp only [Pi.single_eq_of_ne hk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; simp only [Pi.single_eq_of_ne hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h := hbil (Pi.single i 1) (Pi.single j 1)
    rwa [heval A, heval B] at h
  -- (1) `Qᵀ * Q = 1`: `dotProduct (Q x) (Q x) = dotProduct x x`.
  have hQtQ : Qᵀ * Q = 1 := by
    refine hsymm_eq_of_quad (Qᵀ * Q) 1
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])
      Matrix.isSymm_one fun x ↦ ?_
    have h1 : dotProduct x ((Qᵀ * Q).mulVec x) = dotProduct (Q.mulVec x) (Q.mulVec x) := by
      rw [← Matrix.mulVec_mulVec]; exact hdot_symm Q x (Q.mulVec x)
    rw [h1, Matrix.one_mulVec, hQ_mulVec]
    dsimp only [L_g, LinearMap.comp_apply]
    rw [hsum_field (actField (toField x))]
    conv_rhs => rw [← hfrom_to x, hsum_field (toField x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [actField, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hadE_norm]
  -- (2) `Qᵀ * H_gU * Q = H_U`: quadratic form equality via `CQSF1c` and `CSGK3c`.
  have hQtHQ : Qᵀ * H_gU * Q = H_U := by
    refine hsymm_eq_of_quad (Qᵀ * H_gU * Q) H_U
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hHgU_symm, Matrix.mul_assoc])
      hHU_symm fun x ↦ ?_
    have h1 : dotProduct x ((Qᵀ * H_gU * Q).mulVec x) =
        dotProduct (Q.mulVec x) (H_gU.mulVec (Q.mulVec x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hdot_symm Q x (H_gU.mulVec (Q.mulVec x))
    rw [h1, hQ_mulVec]
    let ξ : I → E := toField x
    let ξ' : I → E := actField ξ
    have hqx : fromField ξ = x := hfrom_to x
    have hqx' : L_g x = fromField ξ' := rfl
    rw [hqx']
    obtain ⟨_, hquadU, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ ha
    obtain ⟨_, hquadgU, _⟩ :=
      curvedQuadHessMat_isSymm_and_quadForm_eq F hNf (gaugeTransform4D g U) hβ ha
    have hq1 := hquadU ξ
    have hq2 := hquadgU ξ'
    change (1 / 2 : ℝ) * dotProduct (fromField ξ) (H_U.mulVec (fromField ξ)) = _ at hq1
    change (1 / 2 : ℝ) * dotProduct (fromField ξ') (H_gU.mulVec (fromField ξ')) = _ at hq2
    rw [hqx] at hq1
    let X_e : Link4D Nf → E := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
    let X_e' : Link4D Nf → E := extendTreeZero (fun w ↦ ξ' ((nonTreeCellEquiv hNf).symm w))
    let X_l : Link4D Nf → F.lieAlg := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
    let X_l' : Link4D Nf → F.lieAlg := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ' i))
    have hXe_conj : ∀ e : Link4D Nf,
        (chartToLie H hCl (X_e' e)).1 =
          F.rep.ρ (g (shiftSite4D e.1 e.2)) * (chartToLie H hCl (X_e e)).1 *
            F.rep.ρ (g (shiftSite4D e.1 e.2))⁻¹ := fun e ↦ by
      dsimp only [X_e', X_e]; unfold extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        dsimp only [ξ', actField, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hadE_mat]
        have hsite : siteOf ((nonTreeCellEquiv hNf).symm ⟨e, he⟩) = g (shiftSite4D e.1 e.2) := by
          dsimp only [siteOf]
          have happ := (nonTreeCellEquiv hNf).apply_symm_apply ⟨e, he⟩
          rw [happ]
        rw [hsite]
      · simp only [he, ↓reduceDIte, map_zero, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hXl_conj : X_l' = fun e ↦ faithfulAdjointConj F (g (shiftSite4D e.1 e.2)) (X_l e) := by
      funext e; apply Subtype.ext
      dsimp only [X_l', X_l, faithfulAdjointConj, treeZeroLieEmbed, extendTreeZero]
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        dsimp only [Function.comp_apply]
        change (chartToLie H hCl (ξ' ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))).1 = _
        have hc := hXe_conj e
        dsimp only [X_e', X_e] at hc; unfold extendTreeZero at hc
        rw [dite_eq_left he, dite_eq_left he] at hc
        rw [hc, rep_inv_eq_conjTranspose_cbif]; rfl
      · simp only [he, ↓reduceDIte, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hplaq_eq : (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F (gaugeTransform4D g U) X_e' p) ^ 2) =
        ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [(covPlaqCurl_and_tadpole_gauge_inv F g U X_e X_e' hXe_conj p).2.1]
    have hstap_eq : (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F (gaugeTransform4D g U) X_l' ℓ).1 ^ 2) =
        ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [hXl_conj, (covStapledPathCurl_gauge_cov F hNf g U X_l ℓ (fun _ ↦ false) 1).2.2]
    have hnorm_eq : (∑ i : I, ‖ξ' i‖ ^ 2) = ∑ i : I, ‖ξ i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [ξ', actField, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hadE_norm]
    have hq_eq : (1 / 2 : ℝ) * dotProduct (fromField ξ') (H_gU.mulVec (fromField ξ')) =
        (1 / 2 : ℝ) * dotProduct x (H_U.mulVec x) := by
      rw [hq2, hq1]; dsimp only [X_e, X_e', X_l, X_l'] at hplaq_eq hstap_eq
      rw [hplaq_eq, hstap_eq, hnorm_eq]
    linarith only [hq_eq]
  -- (3) Determinant equality: `det(H_U) = det(Qᵀ * H_gU * Q) = det(Q)² * det(H_gU) = det(H_gU)`.
  have hQdet_sq : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hdet_eq : H_gU.det = H_U.det := by
    have h := congrArg Matrix.det hQtHQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    calc H_gU.det = (Q.det * Q.det) * H_gU.det := by rw [hQdet_sq, one_mul]
      _ = Q.det * H_gU.det * Q.det := by ring
      _ = H_U.det := h
  exact ⟨Q, hQtQ, hQtHQ, hdet_eq⟩

end CBIF2

/-! ## Section 3 (`CBIF3`): Concrete Peierls Complement Bound & End-to-End Full `stepStapledWeight` Sandwich -/

section CBIF3

/-- **`CBIF3a` (`setIntegral_compl_chartSet_wilson_le_peierls`):**
    Concrete Peierls upper bound on the complement integral `∫_{S_cov(r_f, V)ᶜ}` of the genuine
    Wilson + stapled block integrand against the probability measure `nonTreeHaar4D G Nc Nf`,
    obtained directly by integrating root 1390's `blockIntegrand_le_of_not_mem_chartSet`. -/
theorem setIntegral_compl_chartSet_wilson_le_peierls
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {a β ε τ s r_f : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hsmall : 20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f) :
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f }
    (∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
        Real.exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2))) := by
  intro S_cov
  set C : ℝ := Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
    Real.exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2)))
  have hC_nn : 0 ≤ C := by positivity
  let Φ : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
  have hΦ_cont : Continuous Φ := by
    have hext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) :=
      continuous_pi fun e ↦ by
        unfold extendTreeOne
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [dite_eq_left he]; exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
        · simp only [he, ↓reduceDIte]; exact continuous_const
    exact ((continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V).comp hext).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (F.continuous_wilsonPlaq.comp
          ((continuous_plaquetteHolonomy4D G p).comp hext)))))
  have hΦ_int : Integrable Φ (nonTreeHaar4D G Nc Nf) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_open : IsOpen S_cov := by
    have hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
      hrf_le.trans (faithfulChartExtRadius_spec F).2.1
    have heq : S_cov = ⋂ w : NonTreeLink4D Nc Nf,
        (fun W : NonTreeLink4D Nc Nf → G ↦
          faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w)) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f := by
      ext W; simp [S_cov]
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrf_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
  have hpt : ∀ W ∈ S_covᶜ, Φ W ≤ C := fun W hW ↦
    blockIntegrand_le_of_not_mem_chartSet G F hNf V W ha hβ hε hτ hs_nn hs10 hs hrf_pos hrf_le
      hsmall hW
  have hmono := setIntegral_mono_on hΦ_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
    hS_open.measurableSet.compl hpt
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hmeas_le : (nonTreeHaar4D G Nc Nf).real S_covᶜ ≤ 1 := by
    rw [Measure.real]
    have h1 : (nonTreeHaar4D G Nc Nf) S_covᶜ ≤ (nonTreeHaar4D G Nc Nf) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [measure_univ] at h1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  calc (∫ W in S_covᶜ, Φ W ∂(nonTreeHaar4D G Nc Nf))
      ≤ (nonTreeHaar4D G Nc Nf).real S_covᶜ * C := hmono
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hmeas_le hC_nn
    _ = C := one_mul C

/-- **`CBIF3b` (`stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound`):**
    **Complete End-to-End One-Step Full Block Integral Effective-Action Sandwich** on the genuine
    full Wilson + stapled block RG weight
    `stepStapledWeight G F.wilsonPlaq a (fun U ↦ exp (-β * S_W(U))) V / stepStapledWeight ... 1`:
    unifies `CBIF1b` (general `‖covCurvGrad‖_F ≤ η_g`, zero `covCurvGrad = 0`, `hco_V`/`hco_1`/`hlog_J`
    all discharged, rank-`m` exponential-volume Gaussian tail), `CBIF3a` (concrete Wilson + stapled
    Peierls bound on `S_cov(r_f, V)ᶜ` and `S_cov(r_f, 1)ᶜ`), `BIRT4`
    (`fullBlockIntegral_log_ratio_of_smallChart_and_complement`), and tree-gauge Fubini
    (`integral_linkHaar4D_eq_nonTree_integral`). -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V η_g r_f θ ε τ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V → 0 ≤ η_g →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        0 ≤ ε → 0 ≤ τ →
        20 * τ + 3 * ε + (81 / 4 : ℝ) * Real.sqrt (2 * δ_V) < 1 / 2 * r_f →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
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
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
          let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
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
  obtain ⟨C_J, hCJ_pos, hcore⟩ :=
    covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound G L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V η_g r_f θ ε τ hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32
    hrf_ext hθ0 hθ1 hε hτ hpeierls_small V hV hgrad hsmall_tot htail H hCl I m c S_W L_free h₀_g
    r_rem_g ε_link_g E_link_g E_rel_g E_wilson_g E_tot_g r_rem1 ε_link1 E_link1 E_tot_1 δ_tail
    W_wilson W_full S_cov_of I_block C_peierls H_V H_1
  have hrf_chart : r_f ≤ haarChartRadius H hCl :=
    hrf_ext.trans (faithfulChartExtRadius_spec F).2.1
  obtain ⟨hdetV_pos, hdet1_pos, hIV_pos, hI1_pos, hrat_lo, hrat_hi⟩ :=
    hcore hNf hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32 hrf_chart hθ0 hθ1 hV hgrad
      hsmall_tot htail
  have ha_pos : 0 < a := by linarith
  have h1mδ : 0 < 1 - δ_tail := by linarith
  -- Tree-gauge Fubini + chart/complement split for any coarse field `V'`.
  have hsplit_full : ∀ V' : Link4D Nc → G,
      let I_comp_of : ℝ := ∫ W in (S_cov_of V')ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)
      W_full V' = I_block V' + I_comp_of ∧ 0 ≤ I_comp_of := fun V' ↦ by
    intro I_comp_of
    have hW_cont : Continuous W_wilson :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (F.continuous_wilsonPlaq.comp (continuous_plaquetteHolonomy4D G p))))
    have hW_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
        W_wilson (gaugeTransform4D g U) = W_wilson U := fun g U ↦ by
      dsimp only [W_wilson]; congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform]
      congr 1; unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
      rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul, inv_mul_cancel,
        F.rep.ρ_one, Matrix.one_mul]
    have hΨ_cont : Continuous fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V' * W_wilson U :=
      ((continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V').mul hW_cont)
    have hfub : W_full V' = ∫ W : NonTreeLink4D Nc Nf → G,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf) := by
      unfold W_full UVMultiscalePolymerDescent4D.stepStapledWeight
      exact integral_linkHaar4D_eq_nonTree_integral G hNf hΨ_cont fun g hgc U ↦ by
        rw [stapledBlockKer_intraBlock_gauge_inv G hNf F.continuous_wilsonPlaq
          (fun h u ↦ by
            unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
            rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul, inv_mul_cancel,
              F.rep.ρ_one, Matrix.one_mul]) a hgc U V', hW_gi g U]
    have hext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) :=
      continuous_pi fun e ↦ by
        unfold extendTreeOne
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [dite_eq_left he]; exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
        · simp only [he, ↓reduceDIte]; exact continuous_const
    have hΦ_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W))
        (nonTreeHaar4D G Nc Nf) :=
      (hΨ_cont.comp hext).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hS_open : IsOpen (S_cov_of V') := by
      have heq : S_cov_of V' = ⋂ w : NonTreeLink4D Nc Nf,
          (fun W : NonTreeLink4D Nc Nf → G ↦
            faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w)) ⁻¹'
            expBall H hCl r_f := by
        ext W; simp [S_cov_of]
      rw [heq]
      exact isOpen_iInter_of_finite fun w ↦
        (isOpen_expBall H hCl hrf_chart).preimage
          ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
    refine ⟨?_, MeasureTheory.setIntegral_nonneg hS_open.measurableSet.compl fun W _ ↦
      mul_nonneg (stapledBlockKer_pos G F.continuous_wilsonPlaq a _ V').le (Real.exp_pos _).le⟩
    rw [hfub, ← MeasureTheory.integral_add_compl hS_open.measurableSet hΦ_int]
  obtain ⟨hfullV_eq, hcompV_nn⟩ := hsplit_full V
  obtain ⟨hfull1_eq, hcomp1_nn⟩ := hsplit_full (fun _ ↦ 1)
  -- Peierls bounds on both complements via `CBIF3a`.
  have hsh_V : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) :=
    frobNorm_smoothQuarterLinShift_le_cbif F hδ_nn hrad hV
  have hsh_V10 : (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  have hcompV_le : (∫ W in (S_cov_of V)ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ≤ C_peierls :=
    setIntegral_compl_chartSet_wilson_le_peierls G F hNf V ha_pos hβ.le hε hτ (by positivity)
      hsh_V10 hsh_V hrf_pos hrf_ext (by linarith)
  have hsh_1 : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F (fun _ : Link4D Nc ↦ (1 : G))) x η μ‖ ≤ 0 := by
    intro x η μ; unfold smoothQuarterLinShift
    simp only [coarseCurvVec_one, smul_zero, Finset.sum_const_zero, norm_zero, le_rfl]
  have hcomp1_le : (∫ W in (S_cov_of (fun _ ↦ 1))ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) (fun _ ↦ 1) * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ≤ C_peierls :=
    setIntegral_compl_chartSet_wilson_le_peierls G F hNf (fun _ ↦ 1) ha_pos hβ.le hε hτ le_rfl
      (by norm_num) hsh_1 hrf_pos hrf_ext
      (by
        have hpos : 0 ≤ (81 / 4 : ℝ) * Real.sqrt (2 * δ_V) := by positivity
        linarith only [hpeierls_small, hpos])
  -- Convert `CBIF1b`'s multiplicative sandwich to a log sandwich, then combine with `BIRT4`.
  have hlog_block : |Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) := by
    have hdet_log : Real.log ((H_1.det / H_V.det) ^ (1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
      rw [Real.log_rpow (div_pos hdet1_pos hdetV_pos), Real.log_div hdet1_pos.ne' hdetV_pos.ne']
      ring
    have hlo_log := Real.log_le_log (by positivity) hrat_lo
    have hhi_log := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
    change Real.log ((1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
        (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) ≤ Real.log (I_block V / I_block (fun _ ↦ 1)) at hlo_log
    change Real.log (I_block V / I_block (fun _ ↦ 1)) ≤
        Real.log ((1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
          (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) at hhi_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul h1mδ.ne' (Real.exp_pos _).ne', Real.log_exp, hdet_log] at hlo_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (inv_pos.mpr h1mδ).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      hdet_log] at hhi_log
    rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log]
  obtain ⟨hfullV_pos, hfull1_pos, _, _, hbridge0⟩ :=
    fullBlockIntegral_log_ratio_of_smallChart_and_complement hIV_pos hcompV_nn hI1_pos hcomp1_nn
  have hbridge : |Real.log (W_full V / W_full (fun _ ↦ 1)) -
      Real.log (I_block V / I_block (fun _ ↦ 1))| ≤
      max (C_peierls / I_block V) (C_peierls / I_block (fun _ ↦ 1)) := by
    rw [hfullV_eq, hfull1_eq]
    exact hbridge0.trans (max_le_max
      (div_le_div_of_nonneg_right hcompV_le hIV_pos.le)
      (div_le_div_of_nonneg_right hcomp1_le hI1_pos.le))
  rw [← hfullV_eq] at hfullV_pos
  rw [← hfull1_eq] at hfull1_pos
  refine ⟨hfullV_pos, hfull1_pos, hdetV_pos, hdet1_pos, ?_⟩
  have htri := abs_add_le
    (Real.log (W_full V / W_full (fun _ ↦ 1)) - Real.log (I_block V / I_block (fun _ ↦ 1)))
    (Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)))
  have hrew : (Real.log (W_full V / W_full (fun _ ↦ 1)) -
        Real.log (I_block V / I_block (fun _ ↦ 1))) +
      (Real.log (I_block V / I_block (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))) =
      Real.log (W_full V / W_full (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)) := by ring
  rw [hrew] at htri
  have hmax_le : max (C_peierls / I_block V) (C_peierls / I_block (fun _ ↦ 1)) ≤
      C_peierls / I_block V + C_peierls / I_block (fun _ ↦ 1) :=
    max_le (le_add_of_nonneg_right (div_nonneg (by positivity) hI1_pos.le))
      (le_add_of_nonneg_left (div_nonneg (by positivity) hIV_pos.le))
  linarith only [htri, hbridge, hmax_le, hlog_block]

end CBIF3

end

end Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D

