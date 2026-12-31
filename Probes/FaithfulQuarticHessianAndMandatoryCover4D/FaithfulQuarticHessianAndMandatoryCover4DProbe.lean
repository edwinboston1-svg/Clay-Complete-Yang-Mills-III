/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# Positive Probe for `Aperanton.FaithfulQuarticHessianAndMandatoryCover4D`

Exercises `K1`–`K4` (`FQMC1`–`FQMC4`) under `LINTSET=1` with zero `decide +kernel` and zero
linter-disabling `set_option`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulQuarticHessianAndMandatoryCover4DProbe

open MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanMultiscaleDescent4D

local instance instNeZeroBoxHalfFQMCProbe (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFullFQMCProbe (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroDyadicOneFQMCProbe {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    ∀ μ : Fin 4, NeZero (dyadicGrid N 1 μ) := fun μ ↦
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩

/-- `K1`: Group-level parallel-transport factorization and 4th-order multiplicative saddle
    plaquette expansion on `SUNGroup 3` (`FQMC1`). -/
theorem k1_quartic_saddle_plaquette_on_su3
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U_bg : Link4D N → SUNGroup 3)
    (Y : Link4D N → (sunFaithfulGaugeCarrier 3 (by decide)).lieAlg)
    {r_bg r_f : ℝ} (hr_bg0 : 0 ≤ r_bg) (hr_bg : r_bg ≤ 1 / 20)
    (hr_f0 : 0 ≤ r_f) (hr_f : r_f ≤ 1 / 20)
    (hbg : ∀ e : Link4D N,
      frobNorm ((sunFaithfulGaugeCarrier 3 (by decide)).rep.ρ (U_bg e) - 1) ≤ r_bg)
    (hY : ∀ e : Link4D N, frobNorm (Y e).1 ≤ r_f)
    (p : Plaquette4D N) :
    let F := sunFaithfulGaugeCarrier 3 (by decide)
    let U_pos : Link4D N → SUNGroup 3 := fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2
    let U_neg : Link4D N → SUNGroup 3 := fun e ↦ U_bg e * expElemFaithful F (-(Y e)).1 (-(Y e)).2
    let P₀ := F.rep.ρ (plaquetteHolonomy4D U_bg p)
    let Yt : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
      fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1
    F.rep.ρ (plaquetteHolonomy4D U_pos p) =
      (NormedSpace.exp (Yt 0) * NormedSpace.exp (Yt 1) *
        NormedSpace.exp (-(Yt 2)) * NormedSpace.exp (-(Yt 3))) * P₀ ∧
    |(1 / 2 : ℝ) *
        (((3 : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
          ((3 : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
        ((3 : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
        (plaqQuarticOrbitalQuad P₀ Yt + plaqParamagneticSpinQuad P₀ Yt)| ≤
      640 * (r_bg * r_f ^ 3 + r_f ^ 4) := by
  intro F U_pos U_neg P₀ Yt
  exact ⟨plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg F U_bg Y p,
    (faithful_plaquette_quartic_saddle_expansion F U_bg Y hr_bg0 hr_bg hr_f0 hr_f hbg hY p).2⟩

/-- `K2`: 2nd-order cumulant `log det`, `Tr(ad_X) = 0` + Casimir trace, and Nielsen–Hughes
    `faithfulOneLoopShift2` on `SUNGroup 3` and `Spin4kGroup 2` (`FQMC2`). -/
theorem k2_cumulant_logdet_casimir_and_nielsenHughes
    (H₀ V : Matrix (Fin 2) (Fin 2) ℝ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {c_lo δ : ℝ} (hc_lo : 0 < c_lo) (hδ_nn : 0 ≤ δ) (hδ : δ ≤ c_lo / 2)
    (hco : ∀ v : Fin 2 → ℝ, c_lo * (∑ i : Fin 2, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hV_bd : ∀ v : Fin 2 → ℝ, |quadFormMat V v| ≤ δ * (∑ i : Fin 2, (v i) ^ 2)) :
    let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
    let F_sp := spin4kDiracFaithfulCarrier 2 (by decide)
    |Real.log (H₀ + V).det - Real.log H₀.det -
        (Matrix.trace (H₀⁻¹ * V) - (1 / 2 : ℝ) * Matrix.trace ((H₀⁻¹ * V) ^ 2))| ≤
      (2 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (δ / c_lo) ^ 3 / (1 - δ / c_lo) ∧
    |-(1 / 2 : ℝ) * (Real.log (H₀ + ((0 : Matrix (Fin 2) (Fin 2) ℝ) + V)).det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2))| ≤
      (Fintype.card (Fin 2) : ℝ) *
        ((2 / 3 : ℝ) * ((0 + δ) / c_lo) ^ 3 +
          (1 / 2 : ℝ) * (0 / c_lo) * (δ / c_lo) +
          (1 / 4 : ℝ) * (δ / c_lo) ^ 2) ∧
    (∃ (k : ℕ) (e : Fin k → F₃.lieAlg),
      IsFrobOrthonormal e ∧
      ∀ w : F₃.lieAlg, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) ∧
    0 < faithfulOneLoopShift2 F₃ ∧
    faithfulOneLoopShift2 F_sp =
      (1 / 2 : ℝ) *
        oneLoopBetaShift2 (Spin4kGroup 2) (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)) :=
by
  intro F₃ F_sp
  have hcum := (hermitian_log_det_second_order_cumulant_bound
    H₀ V hH₀ hV hc_lo hδ_nn hδ hco hV_bd).2.2
  have hcum2 := (gaussian_twoVertex_log_det_contact_plus_variance_bound
    H₀ 0 V hH₀ Matrix.isHermitian_zero hV hc_lo le_rfl hδ_nn (by linarith) hco
    (fun v ↦ by simp [quadFormMat]) hV_bd (by simp)).2.2
  have hcas := (faithful_adjoint_trace_zero_and_casimir_trace_eq F₃).1
  have hnh3 := (faithful_nielsenHughes_dyadic_shift_and_exit_landing.{0, 0} F₃).1
  have hnh_sp :=
    (faithful_nielsenHughes_dyadic_shift_and_exit_landing.{0, 0} F_sp).2.2.2.2.1 2 (by decide)
  exact ⟨hcum, hcum2, hcas, hnh3, hnh_sp⟩

/-- `K3`: `SU(2)` correlation-length exit-volume global-`L¹` blowup (`exp(16 H)`),
    double-exponential wrapping decay, and `mandatoryCoverSum4D` conservation (`FQMC3`). -/
theorem k3_su2_exitVolume_blowup_and_mandatory_cover
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (D : Finset (Site4D N)) (r₀ : ℕ) (w : Finset (Site4D N) → ℝ)
    {H : ℝ} {M₀ : ℕ} (hH : 0 < H)
    (hM₀ : Real.exp (H / faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide))) ≤ (M₀ : ℝ)) :
    faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide)) < 1 / 5 ∧
    Real.exp (16 * H) ≤ (M₀ : ℝ) ^ 4 * Real.exp (-4 * H) ∧
    mandatoryCoverSum4D N ∅ w = 1 ∧
    |∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ),
        ∏ γ ∈ 𝒞, w γ| ≤
      ∑ x₀ ∈ D,
        ∑ γ₀ ∈ Finset.univ.filter (fun γ : Finset (Site4D N) ↦
            x₀ ∈ γ ∧ r₀ + 1 ≤ torusSpan4D N γ),
          |w γ₀| * mandatoryCoverSum4D N (D \ γ₀) (fun γ ↦ |w γ|) := by
  obtain ⟨_, _, hsl_lt, hblow, _⟩ := su2_exitVolume_globalPeierls_blowup_and_wrapping_superexp
  obtain ⟨_, hemp_one, _, hmaj⟩ := mandatoryCover_empty_and_disjoint_split N D r₀ w
  exact ⟨hsl_lt, hblow hH hM₀, hemp_one, hmaj⟩

/-- `K4`: `SPLR4` non-wrapping patch routing (`B_Φ = 16 * B_site`) into
    `InGeneralRangeCoupledExitTube` and `faithfulFormB_of_mandatoryCoverExit_and_cutMidCov` at
    `r₀ = sharpReblockPatchRadius = 417` (`FQMC4`). -/
theorem k4_nonWrapping_routing_and_formB_at_r417
    {M₀ : ℕ} [NeZero M₀]
    (hM₀6 : 6 * sharpReblockPatchRadius ≤ M₀)
    (B_site β_lo β_hi C_rect C_cov β_eff c_rect β_sc₀ z_half : ℝ)
    (δβ_sc : ℕ → ℝ) (m : ℕ)
    (hB_site : 0 ≤ B_site)
    (hβ_lo : β_lo ≤ β_eff) (hβ_hi : β_eff ≤ β_hi) (hrect : |c_rect| ≤ C_rect)
    (hβ_bare : 0 ≤ faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide))
      β_sc₀ δβ_sc m)
    (hz_half : 0 < z_half)
    (hC_nn : 0 ≤ C_cov)
    (hcov_small : 384 * (sharpReblockPatchRadius : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160)
    (sharpnesses : List ℝ) (hsharp_pos : ∀ a ∈ sharpnesses, 0 < a)
    (hm_len : sharpnesses.length = m)
    (hdens_h : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3,
      ((GradedBridgeReduction4D.blockAlong (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq sharpnesses
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide))
              β_sc₀ δβ_sc m))) M₀).half U =
        z_half * dressedBoltzmann4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
          (fun _ ↦ ∑ _γ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)), (0 : ℝ)) U + 0)
    (hdens_f : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3,
      ((GradedBridgeReduction4D.blockAlong (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq sharpnesses
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide))
              β_sc₀ δβ_sc m))) M₀).full V =
        z_half ^ 2 * dressedBoltzmann4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
          β_eff c_rect
          (fun _ ↦ ∑ _γ : Finset (Site4D (dyadicGrid (boxFull4D M₀) 1)), (0 : ℝ)) V + 0)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) x)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) y)| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) (embedSite0 M₀ x))
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_eff c_rect
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl)
              (fun (_ : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)))
                (_ : Link4D (boxHalf4D M₀) → SUNGroup 3) ↦ (0 : ℝ))) y)| ≤ C_cov) :
    let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
    swapDefect4D (SUNGroup 3) F₃.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F₃ β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
    cubicDefect (SUNGroup 3) F₃.rep
      (faithfulTwoLoopBetaSchedule F₃ β_sc₀ δβ_sc m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := by
  intro F₃
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by change 2 ≤ 417; decide
  have hM₀3 : 3 * sharpReblockPatchRadius + 1 ≤ M₀ := by
    have : sharpReblockPatchRadius = 417 := rfl
    omega
  let W0_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) →
      (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ := fun _ _ ↦ 0
  let K0_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) → ℝ := fun _ ↦ 0
  let W0_f : Finset (Site4D (dyadicGrid (boxFull4D M₀) 1)) →
      (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ := fun _ _ ↦ 0
  have hpatch0 : shortPolymerToPatch4D (Nc := boxFull4D M₀) sharpReblockPatchRadius
        (fun _ ↦ rfl) W0_f =
      shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W0_h := by
    funext p; simp [shortPolymerToPatch4D, W0_f, W0_h]
  have hΦ_gi : IsPatchGaugeInvariant
      (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W0_h) := by
    intro p g; simp [shortPolymerToPatch4D, W0_h]
  have hK0_site : sitePolymerNorm kappaBanachUV (dyadicGrid (boxHalf4D M₀) 1) K0_h ≤ B_site := by
    have hz : sitePolymerNorm kappaBanachUV (dyadicGrid (boxHalf4D M₀) 1) K0_h = 0 := by
      simp [sitePolymerNorm, polymerBanachNorm, K0_h]
    rw [hz]; exact hB_site
  have hRw0_h : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3,
      |∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
          reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl)
            (sharpReblockPatchRadius + 1) (fun γ ↦ W0_h γ U) Γ_c| ≤ 1 / 2560 := fun _ ↦ by
    simp [reblockPolymerActivity, W0_h]
  have hRw0_f : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3,
      |∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
          reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl)
            (sharpReblockPatchRadius + 1) (fun γ ↦ W0_f γ V) Γ_c| ≤ 1 / 1280 := fun _ ↦ by
    simp [reblockPolymerActivity, W0_f]
  have hZ_h_nn : 0 ≤ (1 / 5120 : ℝ) *
      (z_half * dressedPartition4D (SUNGroup 3) F₃.wilsonPlaq β_eff c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D
          (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius
            (fun _ ↦ rfl) W0_h) U' +
          ∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
            reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl)
              (sharpReblockPatchRadius + 1) (fun γ ↦ W0_h γ U') Γ_c)) := by
    refine mul_nonneg (by norm_num) (mul_nonneg hz_half.le ?_)
    unfold dressedPartition4D
    exact integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZ_f_nn : 0 ≤ (1 / 2560 : ℝ) *
      (z_half ^ 2 * dressedPartition4D (SUNGroup 3) F₃.wilsonPlaq β_eff c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D
          (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius
            (fun _ ↦ rfl) W0_h) V' +
          ∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
            reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl)
              (sharpReblockPatchRadius + 1) (fun γ ↦ W0_f γ V') Γ_c)) := by
    refine mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) ?_)
    unfold dressedPartition4D
    exact integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  obtain ⟨T, hβe, hcr, hβb, hsh, hΦ, htube⟩ := nonWrappingPolymer_to_generalRangeExitTube
    (SUNGroup 3) F₃ sharpReblockPatchRadius M₀ hr₀ hM₀3
    B_site β_lo β_hi C_rect β_eff c_rect
    (faithfulTwoLoopBetaSchedule F₃ β_sc₀ δβ_sc m) z_half
    hB_site hβ_lo hβ_hi hrect hβ_bare hz_half sharpnesses hsharp_pos
    W0_h K0_h W0_f (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) continuous_const continuous_const
    (fun _ ↦ rfl) (fun _ ↦ rfl) hΦ_gi hpatch0
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp [W0_h, K0_h]) (fun _ _ ↦ rfl) hK0_site
    hRw0_h hRw0_f hdens_h hdens_f
    (by simpa using hZ_h_nn) (by simpa using hZ_f_nn)
  have hcov_hT := hβe.symm ▸ hcr.symm ▸ hΦ.symm ▸ hcov_half
  have hcov_fT := hβe.symm ▸ hcr.symm ▸ hΦ.symm ▸ hcov_full
  exact (faithfulFormB_of_mandatoryCoverExit_and_cutMidCov
    (SUNGroup 3) F₃ sharpReblockPatchRadius M₀ hM₀6
    (16 * B_site) β_lo β_hi C_rect C_cov β_sc₀ δβ_sc m
    hC_nn hcov_small T ((congrArg List.length hsh).trans hm_len) hβb htube hcov_hT hcov_fT).2

end Aperanton.FaithfulQuarticHessianAndMandatoryCover4DProbe
