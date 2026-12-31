/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

/-!
# `IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DProbe`
# (`1` Positive Probe + `4` Countermodels)

Exercises every exported theorem family (`ILWA1`–`ILWA4`) of
`Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D` with zero `: True` theorems and
zero `let`/`letI`/`have`/`haveI` in `Prop` statements, and compiles constructive countermodels
(`P5a`–`P5d`) refuting all four forged controls (`Forged1`–`Forged4`).

## What this file does not prove

- `(UNB)` is not proved; `hoffB` is not proved; the 4D Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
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
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

noncomputable section

/-- **P1 (`ILWA1a`–`ILWA1b`):** Exercises `latRenormSymDivStress_iso_aniso_trace_decomp` and
    `latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq` on `SU3Group`. -/
theorem p1_ward_stress_decomp_and_contact_probe
    {M : ℕ} [NeZero M] (P : CurvatureRenormTower4D) (a β : ℝ) (ν : Fin 4)
    (e_at : Fin 1 → Site4D (cube4 M) → Link4D (cube4 M))
    (g_step : Fin 1 → SU3Group)
    (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeMixedSchwinger su3GaugeCarrier.wilsonPlaq β (cube4 M) a 2
        (Function.update
          (fun _ : Fin 2 ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0
          (latRenormSymDivStress su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
            (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a 0 ν)) F =
      -(∫ y : SpacetimeN 2,
          F y * ((ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
            (spectatorLinkContactOp su3GaugeCarrier.wilsonPlaq β (0 : Fin 2)
              (fun _ : Fin 2 ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
              e_at g_step (fun _ _ _ ↦ (1 : ℝ))
              (fun j ↦ idxSite (cube4 M) (cellIdx a 2 y j))) : ℝ) : ℂ)) +
        latticeMixedSchwinger su3GaugeCarrier.wilsonPlaq β (cube4 M) a 2
          (Function.update
            (fun _ : Fin 2 ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0
            (latWardCloverDefect su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
              (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a β 0 ν
              e_at g_step (fun _ _ _ ↦ (1 : ℝ)))) F := by
  have hφ_c : ∀ (_k : ℕ) (x : Site4D (cube4 M)),
      Continuous (plaqCubeCellField su3GaugeCarrier.wilsonPlaq x) :=
    fun _ x ↦ continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq x
  exact (latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq
    su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
    (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) hφ_c P a β 0 0 ν 0
    (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
    (fun _ x ↦ continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq x)
    e_at g_step (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ continuous_const) F).1

/-- **P2 (`ILWA2a`–`ILWA2b`):** Exercises `movingOctave_powerLog_scaling_and_beta_poly_bound` and
    `shortDist_twoPoint_and_wilsonC_of_fixedOctave_smallField` on `SUNGroup 2`. -/
theorem p2_moving_octave_power_log_probe
    {z : Spacetime4} (hz_pos : 0 < euclidNorm4 z)
    (hz_le : euclidNorm4 z ≤ movingOctaveRadiusCap 1 2) (q_log : ℕ) :
    ((twoLoopSpacing 1 2 (movingOctaveSel 1 2 0 (euclidNorm4 z)))⁻¹) ^ 8 ≤
      (2 : ℝ) ^ 8 * ((euclidNorm4 z)⁻¹) ^ 8 ∧
    (1 + faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 (by decide))
        (2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide))) (fun _ ↦ 0)
        (movingOctaveSel 1 2 0 (euclidNorm4 z))) ^ q_log ≤
      (movingOctaveBetaLogConst (sunFaithfulGaugeCarrier 2 (by decide)) 1 2 0
        (2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide))) 0) ^ q_log *
        (1 + |Real.log (euclidNorm4 z)|) ^ q_log := by
  let F2 := sunFaithfulGaugeCarrier 2 (by decide)
  have hc1 : 0 < faithfulOneLoopSlope F2 := mul_pos (by positivity) F2.hc_R_pos
  have h := movingOctave_powerLog_scaling_and_beta_poly_bound F2 zero_lt_one (by decide : 0 < 2) 0
    (le_refl _) (δβ := fun _ ↦ 0) 0 (fun _ ↦ by linarith) (fun _ ↦ by simp) hz_pos hz_le
  exact ⟨h.2.2.2.1, h.2.2.2.2.2 q_log⟩

/-- **P3 (`ILWA3a`–`ILWA3e`):** Exercises
    `spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel`. -/
theorem p3_anomaly_and_ope_kernel_crown_probe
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
    (hlayer3B_anom : Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_anom

/-- **P4 (`ILWA4`):** Concrete `SUNGroup 2` and `SU3Group` check. -/
theorem p4_su2_and_su3_concrete_probe
    {M r_pair : ℕ} [NeZero M] (P : CurvatureRenormTower4D) (a β : ℝ)
    (W₃ : Link4D (cube4 M) → SU3Group) (x₀ w : Spacetime4) :
    0 < movingOctaveRadiusCap 1 2 ∧
    symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a
        (plaqStressTensorField su3GaugeCarrier.wilsonPlaq 0 1)
        (plaqStressTensorField su3GaugeCarrier.wilsonPlaq 0 1) W₃ (-w) =
      symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a
        (plaqStressTensorField su3GaugeCarrier.wilsonPlaq 0 1)
        (plaqStressTensorField su3GaugeCarrier.wilsonPlaq 0 1) W₃ w := by
  have hc := su2_and_su3_ward_clover_and_shortDist_concrete (M := M) (r_pair := r_pair)
    P a β 0 0 (fun _ ↦ 1) W₃ (fun _ _ ↦ (0, 0)) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ ↦ 0) x₀ w
  exact ⟨hc.2.2.1, hc.2.2.2.2⟩

/-! ## Constructive Countermodels Refuting `Forged1`–`Forged4` -/

/-- **P5a (Refutes `Forged1` — `Rule 15.6` bent-`ymExpect4D` overlapping-contact control):**
    Dropping `spectatorLinkContactOp` on overlapping supports is false: on `SU2Group` (`cube4 2`,
    `β = 1`), varying link `(0, 0)` by `su2NegOne` against the coincident spectator
    `1 - exp(-linkMulDeltaAction ... (0, 0) su2NegOne)` yields strictly negative contact expectation
    `ymExpect4D ... (spectatorLinkContactOp ...) < 0` (`≠ 0`) via `OZSD4`. -/
theorem p5a_forged1_countermodel :
    ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 2)
      (spectatorLinkContactOp su2GaugeCarrier.wilsonPlaq 1 (0 : Fin 2)
        (fun j _ U ↦
          if j = 0 then 0
          else 1 - Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U))
        (fun (_ : Fin 1) _ ↦ (0, 0))
        (fun (_ : Fin 1) ↦ su2NegOne)
        (fun (_ : Fin 1) _ _ ↦ (1 : ℝ))
        (fun _ ↦ 0)) < 0 := by
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := su2GaugeCarrier.continuous_wilsonPlaq
  have hd_c := continuous_linkMulDeltaAction_config hs 1 ((0, 0) : Link4D (cube4 2)) su2NegOne
  let Φ : Fin 2 → Site4D (cube4 2) → (Link4D (cube4 2) → SU2Group) → ℝ := fun j _ U ↦
    if j = 0 then 0
    else 1 - Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)
  have hΦ_c : ∀ (j : Fin 2) (x : Site4D (cube4 2)), Continuous (Φ j x) := fun j _ ↦ by
    dsimp only [Φ]
    split_ifs
    · exact continuous_const
    · exact continuous_const.sub (Real.continuous_exp.comp hd_c.neg)
  have hsd0 := ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero hs 1 (0 : Fin 2) Φ hΦ_c
    (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
    (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (fun _ _ ↦ continuous_const) (fun _ ↦ 0)
  have herase : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have hprod_eq : (fun U : Link4D (cube4 2) → SU2Group ↦
        localFiniteStepSDOp su2GaugeCarrier.wilsonPlaq 1
          (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
          (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) 0 U *
        (∏ j ∈ Finset.univ.erase (0 : Fin 2), Φ j 0 U)) =
      fun U ↦ (1 - Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) *
        (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1) := by
    funext U
    rw [herase, Finset.prod_singleton]
    unfold localFiniteStepSDOp
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Φ, one_ne_zero,
      ↓reduceIte]
    ring
  have hA_c : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
      (1 - Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) *
        (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1)) :=
    (continuous_const.sub (Real.continuous_exp.comp hd_c.neg)).mul
      ((Real.continuous_exp.comp hd_c).sub continuous_const)
  have hB_c : Continuous (spectatorLinkContactOp su2GaugeCarrier.wilsonPlaq 1 (0 : Fin 2) Φ
      (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
      (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (fun _ ↦ 0)) := by
    unfold spectatorLinkContactOp
    refine continuous_finsetSum _ fun _ _ ↦ ?_
    have hO : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
        ∏ j ∈ Finset.univ.erase (0 : Fin 2), Φ j 0 U) :=
      continuous_finsetProd _ fun j _ ↦ hΦ_c j 0
    have hOm := hO.comp (continuous_linkMul_config (0, 0) su2NegOne)
    exact (continuous_const.mul (Real.continuous_exp.comp hd_c)).mul (hOm.sub hO)
  have hsum_eq : ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 2)
        (fun U ↦ (1 - Real.exp
            (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) *
          (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1)) +
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 2)
        (spectatorLinkContactOp su2GaugeCarrier.wilsonPlaq 1 (0 : Fin 2) Φ
          (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
          (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (fun _ ↦ 0)) = 0 := by
    rw [← WilsonTimeSymmetries4D.ymExpect4D_add SU2Group hs 1 (cube4 2) hA_c hB_c]
    have hcongr : (fun U ↦ (1 - Real.exp
            (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) *
          (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1) +
        spectatorLinkContactOp su2GaugeCarrier.wilsonPlaq 1 (0 : Fin 2) Φ
          (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
          (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) U) =
        fun U ↦ localFiniteStepSDOp su2GaugeCarrier.wilsonPlaq 1
            (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
            (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) 0 U *
          (∏ j ∈ Finset.univ.erase (0 : Fin 2), Φ j 0 U) +
          spectatorLinkContactOp su2GaugeCarrier.wilsonPlaq 1 (0 : Fin 2) Φ
            (fun (_ : Fin 1) _ ↦ (0, 0)) (fun (_ : Fin 1) ↦ su2NegOne)
            (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) U :=
      funext fun U ↦ by rw [← congrFun hprod_eq U]
    rwa [hcongr]
  have hpos := (su2_offDiag_plaq_zero_vs_onDiag_shift_pos (L := 2) (by decide)).2 one_ne_zero
  linarith

/-- **P5b (Refutes `Forged2`):** Relaxing `euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁` to
    `0 ≤ euclidNorm4 z` in `movingOctave_powerLog_scaling_and_beta_poly_bound` is false at
    `z = ![(1 : ℝ), 0, 0, 0]` (`|z| = 1`, where `1 + |log 1| = 1 < 1 + log 2`). -/
theorem p5b_forged2_countermodel :
    0 < euclidNorm4 ![(1 : ℝ), 0, 0, 0] ∧
    0 ≤ euclidNorm4 ![(1 : ℝ), 0, 0, 0] ∧
    ¬ (1 + Real.log 2 ≤ 1 + |Real.log (euclidNorm4 ![(1 : ℝ), 0, 0, 0])|) := by
  have hsq : euclidNormSq4 ![(1 : ℝ), 0, 0, 0] = 1 := by rw [euclidNormSq4_eq]; norm_num
  have hnorm : euclidNorm4 ![(1 : ℝ), 0, 0, 0] = 1 := by
    unfold euclidNorm4; rw [hsq, Real.sqrt_one]
  rw [hnorm, Real.log_one, abs_zero]
  refine ⟨zero_lt_one, zero_le_one, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **P5c (Refutes `Forged3`):** Dropping midpoint parity in odd-Taylor cancellation is false for an
    odd dipole kernel `w ↦ (w 0 : ℂ)` at `z = ![(1 : ℝ), 0, 0, 0]`: the degree-1 monomial
    `monom4D ![1, 0, 0, 0]` matches `w 0` with `0` error at `±z`, whereas the even-filtered sub-jet
    is empty (`0`), leaving error `1 > 0`. -/
theorem p5c_forged3_countermodel :
    deg4D ![1, 0, 0, 0] = 1 ∧
    monom4D ![1, 0, 0, 0] ![(1 : ℝ), 0, 0, 0] = 1 ∧
    (∑ α ∈ ({![1, 0, 0, 0]} : Finset (Fin 4 → ℕ)).filter (fun α ↦ deg4D α % 2 = 0),
      (1 : ℂ) * (monom4D α ![(1 : ℝ), 0, 0, 0] : ℂ)) = 0 ∧
    ¬ (‖(1 : ℂ) - 0‖ ≤ (0 : ℝ)) := by
  have hdeg : deg4D ![1, 0, 0, 0] = 1 := by
    unfold deg4D
    rw [Fin.sum_univ_four]
    norm_num
  have hmon : monom4D ![1, 0, 0, 0] ![(1 : ℝ), 0, 0, 0] = 1 := by
    unfold monom4D
    rw [Fin.prod_univ_four]
    norm_num
  have hfilt : (({![1, 0, 0, 0]} : Finset (Fin 4 → ℕ)).filter (fun α ↦ deg4D α % 2 = 0)) = ∅ := by
    rw [Finset.filter_singleton]
    have hne : ¬ (deg4D ![1, 0, 0, 0] % 2 = 0) := by rw [hdeg]; decide
    simp [hne]
  refine ⟨hdeg, hmon, ?_, by norm_num⟩
  rw [hfilt, Finset.sum_empty]

/-- **P5d (Refutes `Forged4`):** Relaxing `0 < ℓ_conf` to `0 ≤ ℓ_conf` violates positive lattice
    spacing at `ℓ_conf = 0` (`twoLoopSpacing 0 1 0 = 0`). -/
theorem p5d_forged4_countermodel :
    (0 : ℝ) ≤ 0 ∧ twoLoopSpacing 0 1 0 = 0 ∧ ¬ (0 < twoLoopSpacing 0 1 0) := by
  have h0 : twoLoopSpacing 0 1 0 = 0 := by
    unfold twoLoopSpacing dyadicConfBase
    norm_num
  exact ⟨le_rfl, h0, by rw [h0]; norm_num⟩

/-- **P6 (`ILWA1c`, `ILWA3a` part 2, `ILWA3c` — unbent copies of `Forged1`, `Forged3`,
    `Forged4`):** Exercises `ward_symDiv_of_cloverDefect_origin_L2`,
    `symMidpoint_diag_exact_even_and_oddTaylor_ope_bound`, and
    `anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel`. -/
theorem p6_unbent_forged1_forged3_forged4_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D)
    (hclov : ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) x U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ, (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ (latWardCloverDefect L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
                  (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
                  (e_at m) (g_step m) (K_pre m) 0 U) ^ 2) * B_spec2 m)
              atTop (𝓝 0))
    (hanom : Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    (∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_sc.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf :=
  ⟨ward_symDiv_of_cloverDefect_origin_L2 L F_sc hℓ M₁ β_cross δβ K hK_top P_ctr hclov,
    anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel L F_sc hℓ hanom⟩

/-- **P7 (`ILWA3a` part 2 — unbent copy of `Forged3`):** Exercises odd-Taylor cancellation under
    `‖symMidpointPairExpect ... (-z) - symMidpointPairExpect ... z‖ ≤ |ε_par|`. -/
theorem p7_unbent_forged3_oddTaylor_probe
    (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D) (x₀ z u_L u_R : Spacetime4) (a_sp ρ : ℝ)
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → SU3Group) → ℝ)
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 M) → SU3Group)
    (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ)
    (hpar : ‖symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a_sp
        φ_a φ_b W (-z) -
      symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a_sp
        φ_a φ_b W z‖ ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a_sp
        φ_a φ_b W z - ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a_sp
        φ_a φ_b W (-z) - ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch : ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k : Fin K_ord, c_ope k *
          ((ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
            (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
            (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))) W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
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
    ‖mcboBallCondOPEDefect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
      (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
      (|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|) :=
  (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound SU3Group su3GaugeCarrier.wilsonPlaq β
    (M := M) (r_pair := r_pair) (K_ord := K_ord)).2
    E_ope x₀ z u_L u_R (a_sp := a_sp) (ρ := ρ) hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope
    S_jet c_jet W C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
    hpar htay_pos htay_neg hwmatch hlip

end

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DProbe
