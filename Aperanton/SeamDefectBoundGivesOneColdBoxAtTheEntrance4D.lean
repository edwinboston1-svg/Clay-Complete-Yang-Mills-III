/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D
import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/-!
# A bound of the seam defect at one coupling above the entrance gives the one cold box of S2
(`Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D`, `SDB1` to `SDB3`)

The operator's plan for S2 of 2026-12-10, Stage 3 (the seal), read at the bridges of Stage 1:
root 958 asks of S2 one side `N₁` whose last cold coupling is at or above the entrance
threshold. By roots 1043 and 1044 that is ONE INEQUALITY on the ladder's weights at two
reference coarsest fields, at one coupling `β₀` at or above the threshold.

## What it binds

`lastColdOf`, `le_lastColdOf`, `uvTwoLoopEntranceThreshold`, `UnboundedCold`,
`dyadicLastColdSchedule` and root 958's
`unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds`; root 1043's
`seamDefect` and `swapDefect4D_le_of_seamDefect_le`; root 1044's `oneLinkTerm`,
`KernelRatioMeanBound` and `abs_swapDefect4D_sub_conditioned_le`.

## What it proves

1. **`SDB1` (`le_lastColdOf_of_seamDefect_le`).** FROM `seamDefect ≤ p` at `β₀ ≥ 0`, the depth
   `r + 1` and any pair of reference fields, with
   `p + 2 |aSeq 0| b (2 #links_half + #links_full) ≤ 1 / 80`: `β₀ ≤ lastColdOf G L
   (2 ^ (r + 1) * L_c)`.
2. **`SDB2` (`le_lastColdOf_of_conditioned_le`).** FROM root 1042's bounds of the fibre means on
   the two boxes and `seamDefect - 2 oneLinkTerm_half + oneLinkTerm_full ≤ p` with
   `p + 2 R_half + R_full ≤ 1 / 80`: the same conclusion.
3. **`SDB3` (`unboundedCold_and_stepRow_of_seamDefect_le_and_endpoint_bounds`).** With
   `uvTwoLoopEntranceThreshold ≤ β₀` and root 958's endpoint bounds `hend` (statement S1's
   form): `UnboundedCold`, the divergence of the dyadic schedule and the step row, by root 958
   at the side `N₁ = 2 ^ (r + 1) * L_c`.

## Its strength

Each statement is a weld FROM a bound of the seam defect (and, in items 2 and 3, the named
bounds). No bound of the seam defect is proved here; the count read from root 961 stays seven.

## The control

The last cold coupling claimed at least `β₀ + 1` from the same bound of the seam defect (false:
at `β₀` the last cold coupling itself and the bottom sharpness `0`), rejected at the claim.
-/

set_option autoImplicit false

namespace Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D

noncomputable section

/-- **`SDB1` (`le_lastColdOf_of_seamDefect_le`).** ONE COLD BOX FROM THE SEAM DEFECT: FROM a
    bound `p` of the seam defect of the ladder of depth `r + 1` at the coupling `β₀ ≥ 0` and
    `p + 2 |aSeq 0| b (2 #links_half + #links_full) ≤ 1 / 80`, the last cold coupling of the
    side `2 ^ (r + 1) * L_c` is at least `β₀`. -/
theorem le_lastColdOf_of_seamDefect_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) {bs : ℝ}
    (hb : ∀ g, |L.carrier.wilsonPlaq g| ≤ bs) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : seamDefect G L.carrier.wilsonPlaq aSeq β₀ L_c (r + 1) V_h V_f ≤ p)
    (hsmall : p + 2 * (|aSeq 0| * bs) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) ≤ 1 / 80) :
    β₀ ≤ lastColdOf G L (2 ^ (r + 1) * L_c) := by
  have hN : 0 < 2 ^ (r + 1) * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  exact le_lastColdOf G L hN
    ((swapDefect4D_le_of_seamDefect_le G L.carrier.continuous_wilsonPlaq hb aSeq hβ₀ L_c r
      V_h V_f hp).trans hsmall)

/-- **`SDB2` (`le_lastColdOf_of_conditioned_le`).** ONE COLD BOX FROM THE REFERENCE FIELDS AND
    THEIR ONE-LINK NEIGHBOURS: FROM root 1042's bounds of the fibre means on the two boxes, a
    bound `p` of `seamDefect - 2 oneLinkTerm_half + oneLinkTerm_full` at `β₀ ≥ 0` and
    `p + 2 R_half + R_full ≤ 1 / 80`, the last cold coupling of the side `2 ^ (r + 1) * L_c`
    is at least `β₀`. -/
theorem le_lastColdOf_of_conditioned_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ρh : Link4D (boxHalf4D L_c) → Link4D (boxHalf4D L_c) → ℝ} (hρh : ∀ ℓ ℓ', 1 ≤ ρh ℓ ℓ')
    (hcovh : KernelRatioMeanBound G L.carrier.wilsonPlaq aSeq β₀ (boxHalf4D L_c) r ρh)
    {ρf : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hρf : ∀ ℓ ℓ', 1 ≤ ρf ℓ ℓ')
    (hcovf : KernelRatioMeanBound G L.carrier.wilsonPlaq aSeq β₀ (boxFull4D L_c) r ρf)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : seamDefect G L.carrier.wilsonPlaq aSeq β₀ L_c (r + 1) V_h V_f -
        2 * oneLinkTerm G L.carrier.wilsonPlaq aSeq β₀ (boxHalf4D L_c) (r + 1) V_h +
        oneLinkTerm G L.carrier.wilsonPlaq aSeq β₀ (boxFull4D L_c) (r + 1) V_f ≤ p)
    (hsmall : p +
        (2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρh ℓ ℓ')) +
          ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρf ℓ ℓ')) ≤
        1 / 80) :
    β₀ ≤ lastColdOf G L (2 ^ (r + 1) * L_c) := by
  have hN : 0 < 2 ^ (r + 1) * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  have h := (abs_le.mp (abs_swapDefect4D_sub_conditioned_le G L.carrier.continuous_wilsonPlaq
    aSeq hβ₀ L_c r hρh hcovh hρf hcovf V_h V_f)).2
  exact le_lastColdOf G L hN (by linarith)

/-- **`SDB3` (`unboundedCold_and_stepRow_of_seamDefect_le_and_endpoint_bounds`).** THE SEAL AT
    THE BRIDGES: FROM a bound of the seam defect at one coupling `β₀` at or above the entrance
    threshold (as in `SDB1`) and root 958's endpoint bounds: `UnboundedCold`, the divergence of
    the dyadic last cold schedule and the step row, by root 958 at the side
    `2 ^ (r + 1) * L_c`. -/
theorem unboundedCold_and_stepRow_of_seamDefect_le_and_endpoint_bounds
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀) {C_rem : ℝ} {bs : ℝ}
    (hb : ∀ g, |L.carrier.wilsonPlaq g| ≤ bs) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hthr : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ β₀)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : seamDefect G L.carrier.wilsonPlaq aSeq β₀ L_c (r + 1) V_h V_f ≤ p)
    (hsmall : p + 2 * (|aSeq 0| * bs) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) ≤ 1 / 80)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F_sc b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    (∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M₀) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) := by
  have hN : 0 < 2 ^ (r + 1) * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  exact unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds L F_sc hplaq
    hcR hM₀_ge hN
    (hthr.trans (le_lastColdOf_of_seamDefect_le L hb aSeq hβ₀ L_c r V_h V_f hp hsmall)) hend

end

end Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D
