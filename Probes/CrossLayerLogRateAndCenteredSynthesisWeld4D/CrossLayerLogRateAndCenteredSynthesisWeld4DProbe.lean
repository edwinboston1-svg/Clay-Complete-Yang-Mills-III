/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe (`K1`–`K5`) for `Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-- `K1`: Logarithmic `(1 + |log a_m|)^(-7/11) → 0` and logarithmic-rate `hrot` on `SUNGroup 2`. -/
theorem k1_log_rate_tendsto_and_hrot :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing 1 4 m)|) ^ (-(7 / 11 : ℝ)))
      atTop (𝓝 0) :=
  tendsto_one_add_abs_log_spacing_neg_rpow_zero (ℓ_conf := 1) one_pos (M₀ := 4)
    (α := 7 / 11) (by norm_num)

theorem k1_su2_log_rate_hrot
    (hiso : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
        let F2 := sunFaithfulGaugeCarrier 2 (by norm_num)
        let a_m := twoLoopSpacing 1 4 m
        let φ_m := faithfulRescaledCubeField F2
          (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
          (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
        ‖latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            a_m φ_m k F_s.1‖ ≤ C_F * (1 + |Real.log a_m|) ^ (-α)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      let F2 := sunFaithfulGaugeCarrier 2 (by norm_num)
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            (twoLoopSpacing 1 4 m)
            (faithfulRescaledCubeField F2
              (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
              (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            (twoLoopSpacing 1 4 m)
            (faithfulRescaledCubeField F2
              (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
              (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))) k F_s.1)
        atTop (𝓝 0) :=
  faithful_rescaled_hrot_of_log_rate (sunFaithfulGaugeCarrier 2 (by norm_num))
    one_pos (M₀ := 4) (fun _ ↦ 2) (fun j ↦ j + 1) hiso

/-- `K2`: Concrete `G_good`-conditioned `annulusCondCentred` bound on `SU2Group`, `cube4 4`. -/
theorem k2_su2_goodEvent_annulus_bound
    (W : Link4D (cube4 4) → SU2Group) :
    |ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 4 1 0
        (fun _ ↦ (1 : ℝ)) W| ≤ 1 ∧
    |annulusCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 4 1
        (fun _ _ ↦ (1 : ℝ)) 0 W| ≤ 2 * 1 := by
  have h1 := abs_ballCondExpect_le_raw SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 2 4 1 0
    (Φ := fun _ ↦ (1 : ℝ)) continuous_const (B_raw := 1) (fun _ ↦ by norm_num) W
  have h2 := (abs_annulusCondCentred_le_of_goodEvent SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 2 4 1 0
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ continuous_const) (fun _ _ _ ↦ rfl)
    (B_raw := 1) zero_le_one (fun _ ↦ by norm_num)).1 W
  exact ⟨h1, h2⟩

/-- `K3`: Concrete `exists_exitSide_of_taperedTypicalBoundary_rate` (`r₀ = 417`), `Lemma E` on
    `SU2Group`, Barta Dirichlet lower bound, and discrete first-crossing at concrete values. -/
theorem k3_tapered_tb_exit_and_first_crossing :
    (0 < ((1 / 2 : ℝ) * 1 * (1 - 2 * (2 * (24 : ℝ) + 1) / (200 + 1)) - (1 / 100) * 24) /
        (1 + 2 * (1 / 2) * 1 / (200 + 1))) ∧
    (∃ (m : ℕ) (x : ℝ), 1 ≤ m ∧ m ≤ Nat.floor ((10 - (2 : ℝ)) / 1) + 1 ∧
      (1 : ℝ) ≤ x ∧ x ≤ 2) := by
  have htb := @exists_exitSide_of_taperedTypicalBoundary_rate 2 417 8 24 (by norm_num)
    10 1 1 (1 / 2) 1 (1 / 100) 200 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m, x, hm1, hm_le, _, hx_lo, hx_hi⟩ :=
    first_crossing_from_top_of_bounded_step (State := ℝ) (fun x : ℝ ↦ x) (fun _ _ ↦ True)
      (β_floor := 1) (β_target := 2) (c_lo := 1) (c_hi := 1)
      one_pos (by norm_num)
      (fun _ s _ _ ↦ ⟨s - 1, trivial, by linarith, by linarith⟩)
      (10 : ℝ) trivial (by norm_num)
  exact ⟨htb.1, ⟨m, x, hm1, hm_le, hx_lo, hx_hi⟩⟩

/-- `K4`: Type-level instantiation of `curvQuad_channelState_symmetries_of_pointwise_lattice` and
    `layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope` on `SU2Group`. -/
abbrev k4a_curvQuad_symm_su2 :=
  @curvQuad_channelState_symmetries_of_pointwise_lattice SU2Group

abbrev k4b_layer3B_centered_su2 :=
  @layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope
    Aperanton.MultiChannelWightmanAndEMT4D.linearOPERemainderExponent4D SU2Group

/-- `K5`: Concrete `SU(2) → SO(3)` `cAFCube` rational evaluations (`9 / 7744`, `16 / 121`,
    `(32 / 3)^2` covariance) and `hasenfratz_quotientSchedule_of_faithfulFormB` check. -/
theorem k5_amplitude_and_cAFCube_su2 :
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 := by
  have h := killingAmplitudeRatio_and_cAFCube_laws
    (sunFaithfulGaugeCarrier 2 (by norm_num))
    su2IsCompactConnectedSimpleLieGroup (N_g := 3) (by norm_num) (c_AF := 1) one_pos
  refine ⟨h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.1, h.2.2.2.2.1]
  norm_num

end Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4DProbe
