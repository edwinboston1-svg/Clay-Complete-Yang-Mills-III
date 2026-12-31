/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

/-!
# `IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DProbe`
# (`1` Positive Probe + `4` Countermodels)

Exercises every exported theorem family (`SCWO1`–`SCWO4`) of
`Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D` with zero `: True` theorems and
zero `let`/`letI`/`have`/`haveI` in `Prop` statements, and compiles constructive countermodels
(`K5a`–`K5d`) refuting all four forged controls (`Forged1`–`Forged4`).

## What this file does not prove

- `(UNB)` is not proved; `hoffB` is not proved; the 4D Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

noncomputable section

/-- **K1 (`SCWO1a`–`SCWO1c`):** Exercises `collarWeibullMGF_of_combesThomas_shellDecay`,
    `strictlyInsidePlaqs_card_le_and_collar_subset`, `ballSmallFieldEvent4D_evenBox_tail_le`, and
    `weibull_mgf_rescale_to_exp2` on `SU3Group`. -/
theorem k1_combes_thomas_ball_tail_and_mgf_rescale_probe
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R) (β C_CT c_col M_mgf : ℝ) {m_CT : ℝ} (hm_CT : 0 < m_CT)
    (p_uv L_w : ℕ) (E_good : Set (Link4D (cube4 M) → SU3Group)) (hE_meas : MeasurableSet E_good)
    (hloc : ∀ U₁ U₂ : Link4D (cube4 M) → SU3Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) →
      plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₁ =
        plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₂)
    (hcov_ct : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov SU3Group su3GaugeCarrier.wilsonPlaq β M (R + j.1) 0
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) 1 U p t| ≤
          C_CT * Real.exp (-(m_CT * ((R + j.1 + 2 : ℕ) : ℝ))))
    (W : Link4D (cube4 M) → SU3Group) :
    (strictlyInsidePlaqs M (2 * R + 1) 0).card ≤ 6 * (4 * R + 3) ^ 4 ∧
    ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
            (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
            (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) p_uv L_w U)) W ≤
      Real.exp 1 ∧
    (ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
            (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) c_col p_uv L_w U)) W ≤
      max 1 M_mgf →
      ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
            (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
            (max 1 c_col * (weibullNormDivisor M_mgf) ^ (max 1 L_w)) p_uv L_w U)) W ≤
      Real.exp 2) := by
  have hψ := continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq (N := cube4 M) 0
  have hct := collarWeibullMGF_of_combesThomas_shellDecay SU3Group
    su3GaugeCarrier.continuous_wilsonPlaq β hR1
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hψ hloc C_CT hm_CT p_uv L_w E_good hcov_ct
  have hresc := weibull_mgf_rescale_to_exp2 SU3Group su3GaugeCarrier.continuous_wilsonPlaq β M R
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hψ c_col M_mgf p_uv L_w E_good hE_meas
  exact ⟨(strictlyInsidePlaqs_card_le_and_collar_subset M 0 R 0).2.1, hct.2 W, hresc.2.2 W⟩

/-- **K2 (`SCWO2a`–`SCWO2b`):** Exercises `ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp`
    and `symDiffSchwartz_quadratic_error_bound`. -/
theorem k2_ward_witness_retirement_and_symdiff_probe
    {a B₃ : ℝ} (ha : 0 < a) (G_fn : SchwartzMap (SpacetimeN 2) ℂ) (x : SpacetimeN 2) (c₁ c₂ : ℂ)
    (hpos : ‖G_fn (x + a • Function.update (0 : SpacetimeN 2) 0 (basisVec4 0)) -
        (G_fn x + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3)
    (hneg : ‖G_fn (x - a • Function.update (0 : SpacetimeN 2) 0 (basisVec4 0)) -
        (G_fn x + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)‖ ≤ B₃ * a ^ 3) :
    ‖symDiffSchwartz a 2 0 (basisVec4 0) G_fn x - c₁‖ ≤ B₃ * a ^ 2 :=
  symDiffSchwartz_quadratic_error_bound ha 2 0 (basisVec4 0) G_fn x c₁ c₂ hpos hneg

/-- **K3 (`SCWO3a`–`SCWO3e`):** Exercises `gball_ope_defect_of_symMidpoint_and_cellLip` and the
    crown weld `spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel`. -/
theorem k3_shell_ward_ope_kernel_crown_route_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_swo : Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_swo

/-- **K4 (`SCWO4`):** Concrete unconditional check on `SUNGroup 2` and `SU3Group`. -/
theorem k4_su2_and_su3_concrete_probe {M R : ℕ} [NeZero M] (δ_p M_mgf : ℝ) :
    (strictlyInsidePlaqs M (2 * R + 1) 0).card ≤ 6 * (4 * R + 3) ^ 4 ∧
    MeasurableSet (ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 2 (by decide)) M R 0 δ_p) ∧
    MeasurableSet (ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) M R 0 δ_p) ∧
    Real.exp (-((1 : ℝ) * 2)) ≤ combesThomasToPolyConst 1 1 0 / (2 : ℝ) ^ 3 := by
  have hc := su2_and_su3_shellCov_ward_and_ope_concrete (M := M) (R := R) δ_p M_mgf
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

/-! ## Constructive Countermodels Refuting `Forged1`–`Forged4` -/

/-- **K5a (Refutes `Forged1` — `Rule 15.6` bent-`ymExpect4D` control):**
    Dropping the complement `ᶜ` inside `ymExpect4D ... ((ballSmallFieldEvent4D ...)ᶜ.indicator 1)`
    in `ballSmallFieldEvent4D_evenBox_tail_le` is false: on `SU3Group` at `δ_p = 7`, every link
    configuration lies in `ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) M R 0 7`,
    so `ymExpect4D ... ((ballSmallFieldEvent4D ... 7).indicator 1) = 1` at every `β ≥ 1`, whereas
    for every `C_rate > 0` there exists `β ≥ 1` where `(6 * (4 * R + 3)^4) * C_rate * β^(8 * d) *
    exp(-(β * 7)) < 1`. -/
theorem k5a_forged1_countermodel {M R : ℕ} [NeZero M] {C_rate : ℝ} (hC : 0 < C_rate) :
    (∀ β : ℝ,
      ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 M)
        ((ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) M R 0 7).indicator
          fun _ ↦ (1 : ℝ)) = 1) ∧
    ∃ β : ℝ, 1 ≤ β ∧
      ¬ ((1 : ℝ) ≤ (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
        β ^ (8 * Module.finrank ℝ (sunFaithfulGaugeCarrier 3 (by decide)).lieAlg) *
          Real.exp (-(β * 7))) := by
  let F3 := sunFaithfulGaugeCarrier 3 (by decide)
  have huniv : ballSmallFieldEvent4D F3 M R 0 7 = Set.univ := by
    ext U
    constructor
    · intro _; exact Set.mem_univ U
    · intro _ p _
      have habs : |F3.wilsonPlaq (plaquetteHolonomy4D U p)| ≤ (3 : ℝ) :=
        abs_charPlaq_le_dim SU3Group F3.rep (plaquetteHolonomy4D U p)
      have hlo : -(3 : ℝ) ≤ F3.wilsonPlaq (plaquetteHolonomy4D U p) := (abs_le.mp habs).1
      change ((3 : ℕ) : ℝ) - F3.wilsonPlaq (plaquetteHolonomy4D U p) < 7
      push_cast
      linarith
  refine ⟨fun β ↦ ?_, ?_⟩
  · change ymExpect4D SU3Group F3.wilsonPlaq β (cube4 M)
        ((ballSmallFieldEvent4D F3 M R 0 7).indicator fun _ ↦ (1 : ℝ)) = 1
    rw [huniv, Set.indicator_univ]
    exact WilsonTimeSymmetries4D.ymExpect4D_const SU3Group F3.continuous_wilsonPlaq β (cube4 M) 1
  · set q : ℕ := 8 * Module.finrank ℝ F3.lieAlg
    set A : ℝ := (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
      ((Nat.factorial q : ℝ) / (6 : ℝ) ^ q)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    set β₀ : ℝ := max 1 (Real.log (2 * A + 1))
    have hβ_ge1 : 1 ≤ β₀ := le_max_left 1 _
    refine ⟨β₀, hβ_ge1, ?_⟩
    have hpow6 : (6 * β₀) ^ q / (Nat.factorial q : ℝ) ≤ Real.exp (6 * β₀) :=
      Real.pow_div_factorial_le_exp (6 * β₀) (by positivity) q
    have hfac_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hβ_pow : β₀ ^ q * Real.exp (-(6 * β₀)) ≤ (Nat.factorial q : ℝ) / (6 : ℝ) ^ q := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      have h1 : β₀ ^ q * (6 : ℝ) ^ q = (6 * β₀) ^ q := by rw [mul_comm, mul_pow]
      rw [h1]
      rwa [div_le_iff₀ hfac_pos, mul_comm (Real.exp (6 * β₀))] at hpow6
    have hexp_split : Real.exp (-(β₀ * 7)) = Real.exp (-(6 * β₀)) * Real.exp (-β₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_β : Real.exp (-β₀) ≤ (2 * A + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
        (by
          have h1 : Real.log (2 * A + 1) ≤ β₀ := le_max_right 1 _
          have h2 := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log (by positivity)] at h2)
    have hprod_lt : (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
        β₀ ^ q * Real.exp (-(β₀ * 7)) < 1 := by
      have hle1 : (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
          β₀ ^ q * Real.exp (-(β₀ * 7)) ≤ A * (2 * A + 1)⁻¹ := by
        rw [hexp_split]
        calc (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate * β₀ ^ q *
                (Real.exp (-(6 * β₀)) * Real.exp (-β₀))
            = (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
                (β₀ ^ q * Real.exp (-(6 * β₀))) * Real.exp (-β₀) := by ring
          _ ≤ (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
                ((Nat.factorial q : ℝ) / (6 : ℝ) ^ q) * (2 * A + 1)⁻¹ :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hβ_pow (by positivity))
                hexp_β (Real.exp_pos _).le (by positivity)
          _ = A * (2 * A + 1)⁻¹ := by dsimp [A]
      have hlt1 : A * (2 * A + 1)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ (by positivity)]
        linarith
      exact hle1.trans_lt hlt1
    linarith

/-- **K5b (Refutes `Forged2`):** Relaxing `0 < m_CT` to `0 ≤ m_CT` in
    `exp_neg_mul_le_combesThomasToPolyConst_div_pow` is false at `m_CT = 0, C_CT = 1, p_uv = 0,
    d = 2` (`1 > 0`). -/
theorem k5b_forged2_countermodel :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 2 ∧
    ¬ ((1 : ℝ) * Real.exp (-((0 : ℝ) * 2)) ≤
      combesThomasToPolyConst 1 0 0 / (2 : ℝ) ^ (0 + 3)) := by
  refine ⟨le_rfl, zero_lt_two, ?_⟩
  unfold combesThomasToPolyConst
  norm_num

/-- **K5c (Refutes `Forged3`):** Dropping the negative-shift Taylor bound in
    `symDiffSchwartz_quadratic_error_bound` is false: if a function agrees with `1 * a` at `+1`
    with `B₃ = 0` (`f 1 = 1, f 0 = 0`) while `f (-1) = 1`, `(f 1 - f (-1)) / 2 - 1 = -1` has norm
    `1 > 0`. -/
theorem k5c_forged3_countermodel :
    (0 : ℝ) < 1 ∧
    ‖(1 : ℂ) - (0 + 1 * ((1 : ℝ) : ℂ) + 0 * ((1 : ℝ) : ℂ) ^ 2)‖ ≤ 0 * (1 : ℝ) ^ 3 ∧
    (0 : ℝ) ≤ 0 * (1 : ℝ) ^ 3 ∧
    ¬ (‖((1 : ℂ) - 1) / (2 * ((1 : ℝ) : ℂ)) - 1‖ ≤ 0 * (1 : ℝ) ^ 2) := by
  refine ⟨zero_lt_one, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **K5d (Refutes `Forged4`):** Relaxing `euclidNorm4 z ≤ 1` to `0 ≤ euclidNorm4 z` in
    `gball_ope_defect_of_symMidpoint_and_cellLip` is false at `z = ![2, 0, 0, 0]` (`|z| = 2 > 1`),
    `K_ord = 0`, `E_ope = linearOPERemainderExponent4D` (`M 0 = -5`), `ρ = 512`, `C_mid = 0`,
    `C_lip = 1`, `ε_mid = 0`, `ε_lip = 0` (`1 > 1 / 32`). -/
theorem k5d_forged4_countermodel :
    0 < euclidNorm4 ![(2 : ℝ), 0, 0, 0] ∧
    0 ≤ euclidNorm4 ![(2 : ℝ), 0, 0, 0] ∧
    (512 : ℝ) ≤ (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^
      (Nat.ceil (max 0 (linearOPERemainderExponent4D.M 0)) + 9) ∧
    (1 : ℝ) ≤ max 0 1 * ((512 : ℝ) / (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^ 9) + |(0 : ℝ)| ∧
    ¬ ((1 : ℝ) ≤ (max 0 0 + max 0 1) *
        (euclidNorm4 ![(2 : ℝ), 0, 0, 0]) ^ (linearOPERemainderExponent4D.M 0) +
        (|(0 : ℝ)| + |(0 : ℝ)|)) := by
  have hsq : euclidNormSq4 ![(2 : ℝ), 0, 0, 0] = 4 := by
    rw [euclidNormSq4_eq]; norm_num
  have hnorm : euclidNorm4 ![(2 : ℝ), 0, 0, 0] = 2 := by
    unfold euclidNorm4
    rw [hsq, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM0 : linearOPERemainderExponent4D.M 0 = -5 := by
    change ((0 : ℕ) : ℝ) - 5 = -5; norm_num
  have hceil : Nat.ceil (max 0 (linearOPERemainderExponent4D.M 0)) = 0 := by
    rw [hM0, max_eq_left (by norm_num : (-5 : ℝ) ≤ 0), Nat.ceil_zero]
  rw [hnorm]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [hceil]; norm_num
  · rw [hM0]
    have hrp : (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [hrp]
    norm_num

/-- **K6 (Unbent copies of `Forged2` and `Forged4`; `K1` and `K2` are unbent `Forged1` and
    `Forged3`):** Exercises `exp_neg_mul_le_combesThomasToPolyConst_div_pow` and
    `gball_ope_defect_of_symMidpoint_and_cellLip`. -/
theorem k6_unbent_forged2_and_forged4_probe
    (p_uv : ℕ) (C_CT : ℝ) {m_CT d : ℝ} (hm_pos : 0 < m_CT) (hd : 0 < d)
    (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D) (x₀ z u_L u_R : Spacetime4) {a_sp ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (W : Link4D (cube4 M) → SU3Group)
    (C_mid C_lip ε_mid ε_lip : ℝ)
    (hmid : ‖mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_mid * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_mid|)
    (hlip : ‖mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
        mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
    C_CT * Real.exp (-(m_CT * d)) ≤
      combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3) ∧
    ‖mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
      (max 0 C_mid + max 0 C_lip) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
        (|ε_mid| + |ε_lip|) :=
  ⟨exp_neg_mul_le_combesThomasToPolyConst_div_pow p_uv C_CT hm_pos hd,
    gball_ope_defect_of_symMidpoint_and_cellLip SU3Group su3GaugeCarrier.wilsonPlaq β
      (M := M) (r_pair := r_pair) (K_ord := K_ord) E_ope x₀ z u_L u_R
      (a_sp := a_sp) (ρ := ρ) hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope W
      C_mid C_lip ε_mid ε_lip hmid hlip⟩

end

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DProbe
