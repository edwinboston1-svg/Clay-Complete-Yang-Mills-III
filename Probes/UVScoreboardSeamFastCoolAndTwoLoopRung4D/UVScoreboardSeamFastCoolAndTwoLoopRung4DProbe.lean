/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

/-!
# Probe for UVScoreboardSeamFastCoolAndTwoLoopRung4D

Instantiates the fast-cooling schedule dichotomy, periodic torus wrap collision, zero-coupling and
abelian Rung-(d) beds, and Caswell-Jones 51 / 121 unification on SU(2), and prints kernel axioms
across all exported declarations (`su2_wave3_fastCool_wrap_and_rungPartD_probe`).
-/

set_option autoImplicit false

namespace Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRungProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.Peristrophe Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

/-- Concrete `SUNGroup 2` specialization verifying fast-cool `S5` satisfaction, `S4` and `S6`
    refutation, zero-coupling untwisted and odd-seam twisted remainder vanishing, and Caswell-Jones
    `51 / 121` unification. -/
theorem su2_wave3_fastCool_wrap_and_rungPartD_probe :
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F₂ := su2FaithfulCarrier
    let c_min := min F₂.c_R (killingRatio L₂)
    let β_fast := fastCoolSchedule F₂ c_min 1 1 id
    0 < flatDeficitHaarMass4D (SUNGroup 2) F₂.wilsonPlaq (cube4 2) ((1 / 2 : ℝ) / 2) ∧
    Tendsto β_fast atTop atTop ∧
    SpanningCutSetFiniteModeO4MidpointHyp F₂ 1 1 id β_fast ∧
    ¬ SpanningCutSetCondPlanarSquareBoxHyp L₂ F₂ zero_lt_one 1 id β_fast ∧
    ¬ SpanningCutSetLogSubgridTwoLoopCoarseHyp L₂ F₂ 1 1 id β_fast ∧
    polymerRem (SUNGroup 2)
      (stapledBlockKer (SUNGroup 2) (Nf := cube4 4) (Nc := cube4 2) F₂.wilsonPlaq 0)
      F₂.wilsonPlaq 0 0 (fun _ ↦ 1) = 0 ∧
    twPolymerRem (SUNGroup 2) (Nf := cube4 4) (Nc := cube4 2) F₂.wilsonPlaq 0 0 0
      (fun _ ↦ 1) (fun _ ↦ 1) = 0 ∧
    twoLoopRatio4D (SUNGroup 2) L₂ = (51 / 121 : ℝ) := by
  intro L₂ F₂ c_min β_fast
  have hs_cont : Continuous F₂.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₂.rep
  have hs1 : F₂.wilsonPlaq 1 = 2 := by
    have h1 : charPlaq (SUNGroup 2) F₂.rep 1 = 2 := by
      simpa using charPlaq_one_dim F₂.rep
    exact h1
  have hmax : ∀ u : SUNGroup 2, F₂.wilsonPlaq u ≤ F₂.wilsonPlaq 1 := fun u ↦ by
    rw [hs1]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim (SUNGroup 2) F₂.rep u)
  have hs1_pos : 0 < F₂.wilsonPlaq 1 := by
    rw [hs1]
    norm_num
  have hmass := (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax hs1_pos
    le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (cube4 2)).1
  have hfc := fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6 L₂ F₂ rfl
    zero_lt_one 1 id
  have hbeds := rungPartD_zero_beta_and_abelian_beds (Nf := cube4 4) (Nc := cube4 2)
    F₂.wilsonPlaq (fun _ : Fin 4 ↦ (1 : SUNGroup 2)) (fun _ ↦ (1 : SUNGroup 2))
  have hcj := (rungPartD_caswellJones_51_div_121_unifies_S1_and_S6 L₂ F₂).1.2
  exact ⟨hmass, hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2.1, hbeds.1, hbeds.2.1, hcj⟩

#print axioms su2_wave3_fastCool_wrap_and_rungPartD_probe

end Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRungProbe
