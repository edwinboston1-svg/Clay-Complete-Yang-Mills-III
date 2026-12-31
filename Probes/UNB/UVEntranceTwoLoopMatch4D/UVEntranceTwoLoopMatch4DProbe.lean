/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Probe of `Aperanton.UVEntranceTwoLoopMatch4D`

Known answers `K1` to `K7` of the page
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, section 22.3.

`K1` to `K3` say what the ball is: it contains Wilson's theory at every coupling, it is cold at no
side, and it contains the side theory of every record. `K4` is the landing theorem and `K5` the
bound on the label of the iterated record. `K6` is the step of the recursion with its tadpole
term, the identity the first form of the module's text failed.
-/

set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.DressedBlockedTheory4D Aperanton.UVEntranceTwoLoopMatch4D

attribute [local instance] instNeZeroDyadicSide

/-- **K1.** Wilson's theory at ANY coupling `β ≥ 0` is in the ball of any target above the
    floor. -/
theorem k1_wilson_at_any_coupling_is_in_the_ball
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    {β : ℝ} (hβ : 0 ≤ β) :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
      UVTargetDressedBall G L β_target M₀ :=
  wilsonTheory_mem_uvTargetDressedBall_of_any_coupling L hβt M₀ hβ

/-- **K2.** The ball of any target above the floor is cold at no side. -/
theorem k2_the_ball_is_cold_at_no_side
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    (M : ℕ) [NeZero M] :
    ¬ GradedBridgeReduction4D.ColdAt G (UVTargetDressedBall G L β_target M₀) M :=
  not_coldAt_uvTargetDressedBall L hβt M₀ M

/-- **K3.** The ball of any target above the floor contains the side theory of every record with
    the carrier's plaquette function: no hypothesis on its labels and none on its tube. -/
theorem k3_every_record_is_in_the_ball
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) {M₀ : ℕ} [NeZero M₀]
    (T : DressedUVTheory G M₀) (hsT : T.s_plaq = L.carrier.wilsonPlaq) :
    T.sideTheory ∈ UVTargetDressedBall G L β_target M₀ :=
  dressedRecord_sideTheory_mem_uvTargetDressedBall L hβt T hsT

/-- **K4.** The landing theorem at its hypotheses, its three conjuncts as it states them. -/
theorem k4_landing_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      T_m.sideTheory ∈ UVTargetDressedBall G L (twoLoopTargetCenter G L β_cross) M₀ ∧
      (∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
        T_m.sideTheory =
          GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq as
            (GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_m)) ∧
      dressedTheoryDefect4D G T_m M₀ =
        swapDefect4D G L.carrier.wilsonPlaq β_m (dyadicConfBase M₀ m) :=
  twoLoopSchedule_lands_in_uvTargetDressedBall G L hM₀ hβc m

/-- **K5.** The iterated record is in the tube and its label is within
    `(1 / 2) * min c₁ 1 + Δ₁ / 12` of the centre, for every group. -/
theorem k5_label_of_the_iterated_record
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      InDressedUVTube G L T_m ∧
      |T_m.β_orth - twoLoopTargetCenter G L β_cross| ≤
        (1 / 2) * min (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) 1 +
          oneLoopBetaShift2 G L / 12 :=
  twoLoopSchedule_blockTheoryIter_tube_and_label_bound G L hM₀ hβc m

/-- **K6.** The step of the recursion of the labels holds the tadpole term of the block step. -/
theorem k6_the_step_holds_the_tadpole
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (n : ℕ) (β c : ℝ) :
    (uvCouplingStep G L n (β, c)).1 =
      β - oneLoopBetaShift2 G L - hhStepTadpole G L n -
        (51 / 121 : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 *
          Real.log 2 / β + (1 / 4 : ℝ) * c / β :=
  rfl

/-- **K7.** The one-loop slope of `SU(2)` is `11 / (6 π²)`. -/
theorem k7_su2_one_loop_slope :
    ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D SU2Group
        su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) :=
  su2_twoloop_swap_log_coeff_alignment.2.2.1

end Aperanton.UVEntranceTwoLoopMatch4DProbe
