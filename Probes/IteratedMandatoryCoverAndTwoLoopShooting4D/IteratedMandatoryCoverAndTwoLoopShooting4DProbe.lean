/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

/-!
# Positive Probe for `Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D`

Exercises `K1`–`K4` across `IMCS1`–`IMCS4` on concrete non-abelian gauge carriers (`SUNGroup 3` and
`Spin4kGroup 2`) with standard foundations only and zero linter warnings under `LINTSET=1`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D
open Aperanton.BalabanMultiscaleDescent4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

noncomputable section

private instance instNeZeroBoxHalfIMCSProbe (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullIMCSProbe (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `K1` (`IMCS1`): `Y ↦ -Y` fluctuation parity, `cosh` symmetrization, and `O(β⁻²)` cumulant drop
    vs `1 / √u` divergence. -/
theorem probe_K1_parity_and_cumulant_drop
    {I : Type} [Fintype I] {S : Set (I → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    (H : Matrix I I ℝ)
    {W₀ V_odd V_even : (I → ℝ) → ℝ} {δ_odd δ_even : ℝ}
    (hW_nn : ∀ ξ : I → ℝ, 0 ≤ W₀ ξ)
    (hW_even : ∀ ξ : I → ℝ, W₀ (-ξ) = W₀ ξ)
    (hW_int : IntegrableOn W₀ S volume)
    (hZ_pos : 0 < (∫ ξ in S, W₀ ξ))
    (hodd : ∀ ξ : I → ℝ, V_odd (-ξ) = -V_odd ξ)
    (heven : ∀ ξ : I → ℝ, V_even (-ξ) = V_even ξ)
    (hVo_bd : ∀ ξ ∈ S, |V_odd ξ| ≤ δ_odd)
    (hVe_bd : ∀ ξ ∈ S, |V_even ξ| ≤ δ_even)
    (hδo_le : δ_odd ≤ 1 / 3)
    (hδe_le : δ_even ≤ 1 / 4)
    (hint_g : IntegrableOn
      (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)) S volume)
    (hint_exp : IntegrableOn (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) S volume)
    (hint_quad : IntegrableOn (fun ξ ↦ (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) S volume) :
    (∫ ξ in S, V_odd ξ * W₀ ξ) = 0 ∧
    (∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)) =
      (∫ ξ in S, Real.cosh (V_odd ξ) * Real.exp (V_even ξ) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)) ∧
    (∀ u : ℝ, 1 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
    (∀ u : ℝ, |u| ≤ 1 → |Real.cosh u - (1 + u ^ 2 / 2)| ≤ u ^ 4 / 12) ∧
    Tendsto (fun m : ℕ ↦ ∑ s ∈ Finset.range m, 1 / Real.sqrt (2 + (s : ℝ) * Real.log 2))
      atTop atTop ∧
    |Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)) -
        (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)| ≤
      12 * (δ_odd ^ 4 + δ_even ^ 2) := by
  have h0 := originSymm_integral_odd_mul_even_eq_zero hS_meas hS_symm hodd hW_even
  have hc := originSymm_gaussian_exp_odd_even_eq_cosh hS_meas hS_symm H hodd heven hint_g
  have hcs := cosh_sandwich_and_fourth_order_bounds
  have hdiv := parity_cumulant_second_order_drop_vs_inv_sqrt_div.{0}.1 two_pos
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hdrop := (parity_cumulant_second_order_drop_vs_inv_sqrt_div.2 hS_meas hS_symm
    hW_nn hW_even hW_int hZ_pos hodd heven hVo_bd hVe_bd hδo_le hδe_le hint_exp hint_quad).2
  exact ⟨h0, hc, hcs.1, hcs.2, hdiv, hdrop⟩

/-- `K2` (`IMCS2`): Polylog two-loop telescoping & exact upward IVT shooting onto `H_exit` on
    `SUNGroup 3` with `δβ_sc → 0`. -/
theorem probe_K2_polylog_shooting_su3
    (h3 : 2 ≤ 3) (p : ℕ) (C_rem β_min : ℝ)
    (g : ℕ → ℝ → ℝ)
    (hg_cont : ∀ s : ℕ, ContinuousOn (g s) (Set.Ici β_min))
    (hg_step : ∀ (s : ℕ) {β : ℝ}, β_min ≤ β →
      |g s β - (β - faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ^ 2 *
            Real.log 2) / β)| ≤
        max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2) :
    (∀ {x : ℝ}, 1 ≤ x → (1 + |Real.log x|) ^ p ≤ (2 * ((p + 1 : ℕ) : ℝ)) ^ p * Real.sqrt x) ∧
    (∃ β_shoot_floor : ℝ,
      max β_min (4 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3)) ≤ β_shoot_floor ∧
      ∀ {H_exit : ℝ},
        faithfulTwoLoopTargetCenter (sunFaithfulGaugeCarrier 3 h3) β_shoot_floor ≤ H_exit →
        ∃ (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
          2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ β_sc₀ ∧
          (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ δβ_sc m) ∧
          Tendsto δβ_sc atTop (𝓝 0) ∧
          (∀ m : ℕ,
            H_exit ≤ faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_sc₀ δβ_sc m) ∧
          (∀ m : ℕ,
            iterDownCoupling g m
              (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_sc₀ δβ_sc m) =
                H_exit)) :=
  ⟨(polylog_div_sq_le_inv_sqrt_diff p).1,
   upward_twoLoop_ivt_schedule_exact_exit (sunFaithfulGaugeCarrier 3 h3) p C_rem β_min g
     hg_cont hg_step⟩

/-- `K3` (`IMCS3`): Volume-free `sharpSiteReblockRadius = 2081` `≤ 1 / 2` contraction on
    `sitePolymerNorm`, `0`-pinned Banach bridge, and `MandatoryCoverWrappingExitTube` two-sided
    guard on `SUNGroup 3` and `Spin4kGroup 2` (`S_+ ⊕ S_-`). -/
theorem probe_K3_siteNorm_and_mandatoryCover_spin8
    (h3 : 2 ≤ 3) (hk : 2 ≤ 2) {L_c M₀ : ℕ} [NeZero L_c] [NeZero M₀]
    (K_old : Finset (Site4D (boxFull4D (2 * L_c))) → ℝ)
    (K_sh : Finset (Site4D (boxFull4D L_c)) → ℝ)
    (hK0 : K_sh ∅ = 0)
    (hsh : ∀ (v : Site4D (boxFull4D L_c)) (Γ : Finset (Site4D (boxFull4D L_c))),
      |K_sh (Γ.image (· + v))| = |K_sh Γ|) :
    let _ : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    let hNf : ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ :=
      fun μ ↦ by fin_cases μ <;> simp [boxFull4D]
    sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) (boxFull4D L_c)
        (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) ≤
      (1 / 2 : ℝ) *
        sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) (boxFull4D (2 * L_c)) K_old ∧
    sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) (boxFull4D L_c) K_sh ≤
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D (boxFull4D L_c))
        (fun Γ ↦ if (0 : Site4D (boxFull4D L_c)) ∈ Γ then K_sh Γ else 0) ∧
    (∃ β_hot : ℝ, ∀ β : ℝ, β_hot < β → 0 ≤ β →
      ¬ ∃ T : CoupledL1SchurTheory (SUNGroup 3) sharpSiteReblockRadius M₀,
          T.sideTheory = GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 h3).continuous_wilsonPlaq β ∧
          T.s_plaq = (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq ∧
          MandatoryCoverWrappingExitTube (SUNGroup 3) sharpSiteReblockRadius 10 1 1 T) ∧
    (∃ β_hot8 : ℝ, ∀ β : ℝ, β_hot8 < β → 0 ≤ β →
      ¬ ∃ T : CoupledL1SchurTheory (Spin4kGroup 2) sharpSiteReblockRadius M₀,
          T.sideTheory = GradedBridgeReduction4D.wilsonTheory (Spin4kGroup 2)
            (spin4kDiracFaithfulCarrier 2 hk).continuous_wilsonPlaq β ∧
          T.s_plaq = (spin4kDiracFaithfulCarrier 2 hk).wilsonPlaq ∧
          MandatoryCoverWrappingExitTube (Spin4kGroup 2) sharpSiteReblockRadius 10 1 1 T) := by
  let _ : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  let _ : ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
    fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  let _ : ∀ μ : Fin 4, NeZero (boxFull4D (2 * L_c) μ) := fun μ ↦ by
    fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 * L_c))⟩
  let hNf : ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ :=
    fun μ ↦ by fin_cases μ <;> simp [boxFull4D]
  have hc := (sharpSite_reblock_sitePolymerNorm_half_contract hNf K_old).2.2
  have hp := sitePolymerNorm_le_origin_pinned_banach (sharpNonTreeCTRate aBlockUV / 2) K_sh hK0 hsh
  have hg3 := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 h3) sharpSiteReblockRadius
    (β_lo := 0) (β_hi := 10) (C_rect := 1) (B_Φ := 1)
    le_rfl zero_le_one zero_le_one M₀).2.2.2
  have hg8 := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube (Spin4kGroup 2)
    (spin4kDiracFaithfulCarrier 2 hk) sharpSiteReblockRadius
    (β_lo := 0) (β_hi := 10) (C_rect := 1) (B_Φ := 1)
    le_rfl zero_le_one zero_le_one M₀).2.2.2
  exact ⟨hc, hp, hg3, hg8⟩

/-- `K4` (`IMCS4` + `IMCS3e`): Joint `r_exit = O(ln M₀)` closure, two-depth exact-shot comparison,
    and `mandatoryCover_shooting_and_taperedKnabe_formB` weld on `SUNGroup 3`. -/
theorem probe_K4_logExit_and_formB_weld
    (h3 : 2 ≤ 3) :
    (∃ (r_exit m_patch M₀ : ℕ),
      8 ≤ M₀ ∧
      sharpSiteReblockRadius ≤ r_exit ∧
      3 * r_exit + 1 ≤ M₀ ∧
      m_patch + 1 ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (2 * (1 : ℝ)) *
        Real.exp (-(sharpNonTreeCTRate aBlockUV / 2) * ((r_exit + 1 : ℕ) : ℝ)) ≤ 1 / 2560 ∧
      8 * Real.log 2 ≤ (1 : ℝ) * (M₀ : ℝ) ∧
      16 * (1 : ℝ) * (M₀ : ℝ) ^ 4 * Real.exp (-(1 : ℝ) * (M₀ : ℝ) / 2) /
          (1 - Real.exp (-2)) ≤ 1 / 5120 ∧
      (1 : ℝ) * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) /
          ((m_patch + 1 : ℕ) : ℝ) ^ 2 < (1 / 10 : ℝ)) ∧
    (∀ {r₀ m_patch M₀ : ℕ} [NeZero M₀] (_hr₀ : 2 ≤ r₀)
      {β_hi C_rect B_Φ C_GM Γ_gap : ℝ} (_hBΦ : 0 ≤ B_Φ)
      (_hGM : C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
        ((m_patch + 1 : ℕ) : ℝ) ^ 2 < Γ_gap)
      (_hlen : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (3 : ℝ) * |β_eff| + 12 * (3 : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (3 : ℝ) * |β_eff| + 12 * (3 : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
          Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
            ((m_patch + 1 : ℕ) : ℝ) ^ 2)
      {β_sc₀ : ℝ} (_hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ β_sc₀)
      {δβ_sc : ℕ → ℝ}
      (_hδ_lo : ∀ k : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ δβ_sc k)
      (_hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
      (as : ℕ → List ℝ) (_has_len : ∀ k : ℕ, (as k).length = k)
      (T_exit : ℕ → CoupledL1SchurTheory (SUNGroup 3) r₀ M₀)
      (_hT_side : ∀ k : ℕ, (T_exit k).sideTheory =
        GradedBridgeReduction4D.blockAlong (SUNGroup 3)
          (continuous_charPlaq (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).rep) (as k)
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (continuous_charPlaq (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).rep)
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_sc₀ δβ_sc k)))
      (_hT_splaq : ∀ k : ℕ, (T_exit k).s_plaq = (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq)
      (_hT_tube : ∀ k : ℕ,
        MandatoryCoverWrappingExitTube (SUNGroup 3) r₀ β_hi C_rect B_Φ (T_exit k))
      (_hp_h : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          (Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
              ((m_patch + 1 : ℕ) : ℝ) ^ 2) *
            gibbsVar (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f ≤
            heatBathDirichlet (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f)
      (_hp_f : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          (Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
              ((m_patch + 1 : ℕ) : ℝ) ^ 2) *
            gibbsVar (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f ≤
            heatBathDirichlet (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f)
      (k : ℕ),
      swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_sc₀ δβ_sc k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).rep
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_sc₀ δβ_sc k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120) := by
  have hκ0 : 0 < sharpNonTreeCTRate aBlockUV / 2 := by
    linarith [sharpNonTreeCTRate_aBlockUV_ge.1]
  obtain ⟨r_e, m_p, M₀, h1, h2, h3', h4, h5, h6, h7, h8, _⟩ :=
    exists_logExitRadius_and_side_for_mandatoryCover hκ0 one_pos zero_le_one zero_le_one
      zero_le_one (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 10) zero_le_one zero_le_one 8
  refine ⟨⟨r_e, m_p, M₀, h1, h2, h3', h4, h5, h6, h7, h8⟩, ?_⟩
  intro r₀ m_patch M₀' _ hr₀ β_hi C_rect B_Φ C_GM Γ_gap hBΦ hGM hlen β_sc₀ hβ_sc₀ δβ_sc
    hδ_lo hδ_zero as has_len T_exit hT_side hT_splaq hT_tube hp_h hp_f k
  exact mandatoryCover_shooting_and_taperedKnabe_formB (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 h3) hr₀ hBΦ hGM hlen hβ_sc₀ hδ_lo hδ_zero as has_len T_exit
    hT_side hT_splaq hT_tube hp_h hp_f k

end

end Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D
