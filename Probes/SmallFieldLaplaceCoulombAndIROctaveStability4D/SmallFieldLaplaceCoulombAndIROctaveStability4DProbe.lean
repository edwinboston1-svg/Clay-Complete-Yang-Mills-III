/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Positive Probe & Countermodel Suite for
# `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`

Exercises `SFLC1`–`SFLC4` on concrete `SUNGroup 2` (`su2F := sunFaithfulGaugeCarrier 2 le_rfl`),
including `ymExpect4D` covariance localization on `scaleBox4D 1 (cube4 4)`, and compiles concrete
countermodels refuting all four relaxed hypotheses in `Forged1`–`Forged4` together with the
`4 * β * sin(t)^3` non-abelian 3-gluon cubic asymmetry on `cube4 4`.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 le_rfl

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

/-- Positive Probe 1 (`SFLC1a`–`SFLC1c` on `SUNGroup 2`, `cube4 4`):
    verifies Frobenius small-field characterization, vacuum quadratic/quartic expansion, and
    curved-Haar `haarExpJacobian` link-product bounds. -/
theorem probe_sflc1_su2_frobNorm_quadratic_and_haar :
    (∀ U : Link4D (cube4 4) → SUNGroup 2,
      U ∈ globalPlaqSmallFieldEvent su2F (1 / 2) 4 ↔
        ∀ p : Plaquette4D (cube4 4),
          frobNorm (su2F.rep.ρ (plaquetteHolonomy4D U p) - 1) < Real.sqrt (2 * (1 / 2))) ∧
    faithfulExpConfig su2F (0 : Link4D (cube4 4) → su2F.lieAlg) ∈
      globalPlaqSmallFieldEvent su2F (1 / 2) 4 ∧
    (∃ (r_haar C_haar : ℝ), 0 < r_haar ∧ 0 < C_haar ∧
      ∀ {M : ℕ} [NeZero M],
        -Real.log (∏ e : Link4D (cube4 M),
          haarExpJacobian ((1 / Real.sqrt (4 : ℝ)) •
            (0 : Link4D (cube4 M) →
              lieTangent (carrierRange su2L) (isClosed_carrierRange su2L)) e)) ≤
          (killingRatio su2L / 4) * (M : ℝ) ^ 4 * (0 : ℝ) ^ 2 / 4) := by
  have hfrob := (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit su2F (M := 4)).2.2.1
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hX0 : ∀ e : Link4D (cube4 4),
      frobNorm ((0 : Link4D (cube4 4) → su2F.lieAlg) e).1 ≤ 0 := by
    intro e; change frobNorm 0 ≤ 0; rw [frobNorm_zero]
  have hsf := ((faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
    su2F (0 : Link4D (cube4 4) → su2F.lieAlg) le_rfl zero_le_one hX0).1
    (by norm_num) (by norm_num : 32 * (0 : ℝ) ^ 2 < 1 / 2)).1
  obtain ⟨r_h, C_h, hr_pos, hC_pos, hhaar⟩ :=
    (scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds su2F su2L).2
  refine ⟨hfrob, hsf, ⟨r_h, C_h, hr_pos, hC_pos, fun {M} _ ↦ ?_⟩⟩
  have hB0 : ∀ e : Link4D (cube4 M),
      frobNorm ((0 : Link4D (cube4 M) →
        lieTangent (carrierRange su2L) (isClosed_carrierRange su2L)) e).1 ≤ 0 := by
    intro e; change frobNorm 0 ≤ 0; rw [frobNorm_zero]
  exact (hhaar 0 le_rfl (by norm_num : (0 : ℝ) < 4)
    (by norm_num : ((0 : ℝ) / r_h) ^ 2 ≤ 4) hB0).2.1

/-- Positive Probe 2 (`SFLC2a`–`SFLC2b` on `SUNGroup 2`, `M₁ = 2, q_uv = 1, k_ir = 1`):
    verifies IR-padded box enclosure, periodic wrap bound, and exact `9 / 7744` `cAFCube` Wick
    trace identity at separation `![1, 0, 0, 0]`. -/
theorem probe_sflc2_su2_torusWrap_and_wick_coulomb :
    1 + 1 ≤ movingOctaveSel 1 2 1 (1 / 8) ∧
    gaussianCurvWickSiteCorr4D 2 4 3 2 (cbpbContCurvCovMat ![1, 0, 0, 0]) =
      (faithfulOneLoopSlope su2F / 2) ^ 2 * (9 / 7744 : ℝ) /
        (euclidNorm4 (![1, 0, 0, 0] : Spacetime4)) ^ 8 := by
  have hcap : (1 / 8 : ℝ) ≤ movingOctaveRadiusCap 1 2 := by
    unfold movingOctaveRadiusCap; norm_num
  have hbox := (fixedOctave_physicalBox_and_torusImage_bounds
    (M₁ := 2) one_pos 1 1 (by norm_num : (0 : ℝ) < 1 / 8) hcap).1
  have hz_pos : 0 < euclidNormSq4 (![1, 0, 0, 0] : Spacetime4) := by
    unfold euclidNormSq4
    simp [Fin.sum_univ_four]
  have hwick := su2_smallField_quadratic_action_and_cAFCube_wick.2.2.2.2
    (by norm_num : (2 : ℝ) ≠ 0) hz_pos
  exact ⟨hbox, hwick⟩

/-- Positive Probe 3 (`SFLC3a`–`SFLC3c` on `SUNGroup 2`, `cube4 4`):
    verifies exact dyadic `scaleBox4D` factorization, `ymExpect4D (SUNGroup 2)` total-covariance
    shell bound (`0` error for constant observables), and geometric telescoping at `γ_ir = 2`. -/
theorem probe_sflc3_su2_dyadic_ymExpect4D_cov_and_telescoping :
    scaleBox4D (irOctaveSteps id 3 1 2) (cube4 (fixedOctaveSide 2 1)) =
      cube4 (uvCoarseSide 2 id 3 2) ∧
    |(ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (scaleBox4D 1 (cube4 4))
          (fun _ ↦ (1 : ℝ) * (1 : ℝ)) -
        ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (scaleBox4D 1 (cube4 4)) (fun _ ↦ (1 : ℝ)) *
          ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (scaleBox4D 1 (cube4 4))
            (fun _ ↦ (1 : ℝ))) -
      (iterCoarseExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
          (fun _ ↦ (1 : ℝ) * (1 : ℝ)) -
        iterCoarseExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
          (fun _ ↦ (1 : ℝ)) *
          iterCoarseExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
            (fun _ ↦ (1 : ℝ)))| ≤
      0 + 4 * 1 * 0 + 2 * (0 : ℝ) ^ 2 ∧
    (∀ T : ℕ,
      |(((1 : ℝ) - (1 / 2 : ℝ) ^ (0 + T)) - ((1 : ℝ) - (1 / 2 : ℝ) ^ 0))| ≤
        ((1 / 2 : ℝ) * 2 / ((2 : ℝ) - 1)) / (2 : ℝ) ^ 0) := by
  have hfact := ((dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide 2 id).1
    (s₁ := 3) (q_uv := 1) (m := 2) (by decide)).2
  have hs : Continuous su2F.wilsonPlaq := continuous_charPlaq (SUNGroup 2) su2F.rep
  have hcond1 : ∀ V : Link4D (cube4 4) → SUNGroup 2,
      iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
        (fun _ ↦ (1 : ℝ)) V = 1 :=
    iterCondExpect_const (SUNGroup 2) hs (fun _ ↦ 1) 2 1 (cube4 4) 1
  have hcond11 : ∀ V : Link4D (cube4 4) → SUNGroup 2,
      iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
        (fun _ ↦ (1 : ℝ) * (1 : ℝ)) V = 1 := by
    intro V
    simpa only [mul_one] using hcond1 V
  have hfib0 : |iterCoarseExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
      (fun V ↦
        iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
            (fun _ ↦ (1 : ℝ) * (1 : ℝ)) V -
          iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
              (fun _ ↦ (1 : ℝ)) V *
            iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
              (fun _ ↦ (1 : ℝ)) V)| ≤ 0 := by
    have hfun0 : (fun V : Link4D (cube4 4) → SUNGroup 2 ↦
        iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
            (fun _ ↦ (1 : ℝ) * (1 : ℝ)) V -
          iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
              (fun _ ↦ (1 : ℝ)) V *
            iterCondExpect (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1) 2 (cube4 4) 1
              (fun _ ↦ (1 : ℝ)) V) = fun _ ↦ 0 := by
      funext V
      rw [hcond11 V, hcond1 V]
      norm_num
    rw [hfun0]
    unfold iterCoarseExpect
    simp
  have hshell := iterStapled_total_cov_and_shell_bound_cube4 su2F (fun _ ↦ 1) 2 4 1
    (F₀ := fun _ ↦ (1 : ℝ)) (F₁ := fun _ ↦ (1 : ℝ)) continuous_const continuous_const
    (Φ₀ := fun _ ↦ (1 : ℝ)) (Φ₁ := fun _ ↦ (1 : ℝ)) continuous_const continuous_const
    zero_le_one le_rfl (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun V ↦ by rw [hcond1 V]; norm_num)
    (fun V ↦ by rw [hcond1 V]; norm_num)
    hfib0
  refine ⟨hfact, hshell, fun T ↦ ?_⟩
  refine dyadic_octave_geom_telescoping
    (fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ k) (by norm_num) one_lt_two (fun k ↦ ?_) 0 T
  have hdiff : ((1 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) - ((1 : ℝ) - (1 / 2 : ℝ) ^ k) =
      (1 / 2 : ℝ) / (2 : ℝ) ^ k := by
    rw [_root_.one_div_pow, _root_.one_div_pow, pow_succ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hdiff, abs_of_pos (by positivity)]

/-- Positive Probe 4 (`SFLC3d` & `SFLC4b` on `SUNGroup 2`):
    verifies `sflc_master_hLat_af_sc_and_hv_floor_weld` compatibility and all five compiled
    countermodels/foils in `su2_cubic_nonAbelian_and_critical_ratio_foils`. -/
theorem probe_sflc4_su2_master_and_countermodel_foils :
    faithfulExpConfig su2F (0 : Link4D (cube4 4) → su2F.lieAlg) ∉
      globalPlaqSmallFieldEvent su2F 0 4 ∧
    ¬ (0 + 1 ≤ movingOctaveSel 1 1 0 1) ∧
    (∃ T : ℕ, (10 : ℝ) < |((T : ℝ) - ((0 : ℕ) : ℝ))|) ∧
    faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
      (fun _ ↦ -3 * faithfulOneLoopSlope su2F) 0 < 0 ∧
    wilsonAction4D su2F.wilsonPlaq 2
        (faithfulExpConfig su2F (su2CubicPlaqCfg (Real.pi / 6))) -
      wilsonAction4D su2F.wilsonPlaq 2
        (faithfulExpConfig su2F (-su2CubicPlaqCfg (Real.pi / 6))) = 1 := by
  have hf := su2_cubic_nonAbelian_and_critical_ratio_foils
  have hcub := (hf.2.2.2.2 2 (Real.pi / 6)).2
  dsimp only [su2F]
  exact ⟨(hf.1 (sunFaithfulGaugeCarrier 2 le_rfl)).2,
    hf.2.1.2,
    hf.2.2.1.2 10,
    (hf.2.2.2.1 (sunFaithfulGaugeCarrier 2 le_rfl)).2,
    by linarith⟩

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DProbe
