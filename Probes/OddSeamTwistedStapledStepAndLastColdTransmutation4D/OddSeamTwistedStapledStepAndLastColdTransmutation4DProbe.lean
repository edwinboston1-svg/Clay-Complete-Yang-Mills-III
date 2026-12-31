/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

/-!
# Consumer Probe and Axiom Audit

Exercises concrete instantiations of the odd-seam twisted stapled block kernel, the abelian circle
foil refutation, the above-window dyadic cold step, the fixed-bar quadratic-doubling deficit, and
the forward Caswell-Jones two-loop RG transmutation theorems:
* `kat1_su2_oddSeam_vs_evenSeam_two_to_four`
* `kat2_u1_foil_and_fixedBar_deficit`
* `kat3_su2_above_window_and_transmutation_refs`
-/

set_option autoImplicit false

namespace Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutationProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.ContinuumRungBridge4D Aperanton.SwapDefectEnlargement
open Aperanton.PerfectCoverDecimation4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

/-- Concrete instantiation of the odd-seam vs even-seam 192-wire contrast and twisted partition
    identity on (2, 2, 2, 2) -> (4, 4, 4, 4) for SU(2). -/
theorem kat1_su2_oddSeam_vs_evenSeam_two_to_four (a β : ℝ) :
    let Nc : Fin 4 → ℕ := fun _ ↦ 2
    let Nf : Fin 4 → ℕ := fun _ ↦ 4
    let z₁ : Fin 4 → SU2Group := Function.update 1 1 su2NegOne
    let V_eat : Link4D Nc → SU2Group := su2CoarseTwistEater
    let U_odd : Link4D Nf → SU2Group := canonicalFineField (fun _ ↦ rfl) V_eat
    let U_even : Link4D Nf → SU2Group := su2EvenSeamFineEater
    twPartition SU2Group su2GaugeCarrier.wilsonPlaq β Nf (oddSeamTwist z₁) =
      Zt SU2Group su2GaugeCarrier.wilsonPlaq β Nf z₁ ∧
    (∀ ℓ : Link4D Nc,
      stapledLinkAct su2GaugeCarrier.wilsonPlaq a U_odd ℓ (V_eat ℓ) = 2 * a) ∧
    (∀ v : SU2Group,
      stapledLinkAct su2GaugeCarrier.wilsonPlaq a U_even ((0 : Site4D Nc), (0 : Fin 4)) v = 0) := by
  intro Nc Nf z₁ V_eat U_odd U_even
  obtain ⟨_, hodd_act, _, heven_zero⟩ :=
    su2_evenSeam_frustrates_stapledLinkAct_zero_while_oddSeam_aligns
      (Nc := Nc) (Nf := Nf) (fun _ ↦ rfl) a
  exact ⟨twPartition_oddSeamTwist_eq_Zt SU2Group su2GaugeCarrier.wilsonPlaq β Nf z₁,
    hodd_act, heven_zero⟩

/-- Concrete instantiation of the abelian circle coupling-shift refutation at L = 2, b = 1,
    dbeta = 1 / 10 and the Row-34 fixed-bar quadratic-doubling deficit. -/
theorem kat2_u1_foil_and_fixedBar_deficit :
    u1AspectTwistRatio (1 + 1 / 10) (cube4 (2 * 2)) < u1AspectTwistRatio 1 (cube4 2) ∧
    Real.log (Real.log (1 / (68 * (1 / 80 : ℝ) ^ 2)) / Real.log (1 / (1 / 80 : ℝ))) < 1 / 5 ∧
    Real.log (Real.log (1 / (68 * (1 / 80 : ℝ) ^ 2)) / Real.log (1 / (1 / 80 : ℝ))) <
      Real.log 2 := by
  obtain ⟨_, hlt5, hlt2⟩ := fixedBar_68sq_loglog_lt_fifth_and_lt_log_two
  exact ⟨u1AspectTwistRatio_lt_shifted_cube4 2 1 (Δβ := 1 / 10) (by norm_num), hlt5, hlt2⟩

/-- Concrete verification of the SU(2) above-window base anchor M0 > 0 with
    lastColdOf(2^k * M0) >= 241 / 2000 for all k : Nat. -/
theorem kat3_su2_above_window_and_transmutation_refs :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ k : ℕ, (241 / 2000 : ℝ) ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M₀) := by
  obtain ⟨M₀, _, hM₀, hall, _⟩ := su2_hstep_above_proved_window_of_cold_stapled_tilted_step
  exact ⟨M₀, hM₀, hall⟩

end Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutationProbe

section AxiomAudit
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutationProbe

#print axioms kat1_su2_oddSeam_vs_evenSeam_two_to_four
#print axioms kat2_u1_foil_and_fixedBar_deficit
#print axioms kat3_su2_above_window_and_transmutation_refs
end AxiomAudit
