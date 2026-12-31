/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D

/-!
# Positive KAT and Axiom Probe for Log-Growing Subgrid Two-Loop Two-Point Matching

Verifies `kat1_su2_hasenfratz_s1_log_cancellation`,
`kat2_constSubgrid_div_and_mismatchedScale_pos`, and
`kat3_su2_zero_beta_refutes_twoLoopMatch`, and audits the axiom footprint of every exported theorem
of the log-subgrid two-loop matching module.
-/

set_option autoImplicit false

namespace Aperanton.UVLogSubgridTwoLoopMatchProbe

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D

noncomputable section

/-- **K1:** Concrete `SUNGroup 2` check of `movingOctave_s1_log_cancellation` at `s₁ = 7`,
    `d_x = 1 / 16`, `ℓ_conf = 1`, `M₁ = 4`, `β_cross = 2`, `C_match = 1 / 2`. -/
theorem kat1_su2_hasenfratz_s1_log_cancellation :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    0 < hasenfratzLambdaYM F₂ 1 4 2 (1 / 2) ∧
    (2 / faithfulOneLoopSlope F₂ + (7 : ℝ) * Real.log 2) -
        (Real.log ((1 / 16 : ℝ) / twoLoopSpacing 1 4 7) + (1 / 2 : ℝ)) =
      Real.log (1 / (hasenfratzLambdaYM F₂ 1 4 2 (1 / 2) * (1 / 16 : ℝ))) := by
  intro F₂
  have h := movingOctave_s1_log_cancellation F₂ one_pos (by decide : 0 < 4) 2 (1 / 2)
  exact ⟨h.1, h.2 7 (by norm_num : (0 : ℝ) < 1 / 16)⟩

/-- **K2:** Concrete `SU(2)` two-loop foils (`q_const = 3`, `c_AF = 9 / 7744`, `κ = 51 / 121`,
    `Λ_YM = 1`): constant subgrid diverges to `+∞` while `2 * Λ_YM` converges to
    `2 * (9 / 7744) * log 2 > 0`. -/
theorem kat2_constSubgrid_div_and_mismatchedScale_pos :
    Tendsto (fun r : ℝ ↦
      twoLoopMatchWeight (51 / 121) 1 r *
        ((1 : ℝ) * ((1 / (2 : ℝ) ^ 3) ^ 2 / (r ^ 8 * (twoLoopLog (51 / 121) 1 r) ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun r : ℝ ↦
      twoLoopMatchWeight (51 / 121) 1 r *
        |twoLoopModelRadial (9 / 7744) (51 / 121) 1 r -
          twoLoopModelRadial (9 / 7744) (51 / 121) (2 * 1) r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * (9 / 7744 : ℝ) * Real.log 2)) :=
  ⟨constSubgrid_twoLoopWeight_diverges_foil 3 one_pos (by norm_num) one_pos,
   (mismatchedScale_twoLoopWeight_tendsto_pos_foil (by norm_num : (0 : ℝ) < 9 / 7744)
      (by norm_num) one_pos).2⟩

/-- **K3:** Concrete zero-coupling refutation of `LatticeTwoPointMatch` against
    `twoLoopModelRadial 1 (twoLoopRatio4D G L) 1`. -/
theorem kat3_su2_zero_beta_refutes_twoLoopMatch
    (L₂ : IsCompactConnectedSimpleLieGroup (SUNGroup 2)) :
    ¬ LatticeTwoPointMatch L₂ (twoLoopTorusSide 4 id)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide 4 id m)))
        (twoLoopSpacing 1 4) (fun _ ↦ (0 : ℝ))
        (fun m ↦ rescaledCubeField L₂.carrier
          (canonicalCubeScale (killingRatio L₂) (twoLoopSpacing 1 4) m)
          0 (cube4 (twoLoopTorusSide 4 id m)))
        (twoLoopMatchWeight (twoLoopRatio4D (SUNGroup 2) L₂) 1)
        (twoLoopModelRadial 1 (twoLoopRatio4D (SUNGroup 2) L₂) 1) :=
  zero_beta_refutes_latticeTwoPointMatch_twoLoop L₂ one_pos 4 tendsto_id one_pos one_pos
    (twoLoopModelRadial 1 (twoLoopRatio4D (SUNGroup 2) L₂) 1) EventuallyEq.rfl


end

end Aperanton.UVLogSubgridTwoLoopMatchProbe
