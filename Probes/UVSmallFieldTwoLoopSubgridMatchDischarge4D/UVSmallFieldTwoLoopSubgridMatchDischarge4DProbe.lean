/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D

/-!
# Positive KAT and Axiom Probe for Small-Field Two-Loop Subgrid Match Discharge

Verifies `kat1_su2_coarsePairTwoLoopEffLog_oneLoop_cancellation`,
`kat2_su2_coarsePairTwoLoopModel_weighted_diff_zero`, and
`kat3_unalignedCoarseRounding_singleLogDepth_pos_floor`, and audits the axiom footprint of every
exported theorem of the small-field two-loop subgrid match discharge module.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldTwoLoopSubgridMatchProbe

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D

noncomputable section

/-- **K1:** Concrete `SUNGroup 2` check of `coarsePairTwoLoopEffLog_sub_twoLoopLog_eq` at
    `ℓ_conf = 1`, `M₁ = 4`, `κ = 51 / 121`, `d_x = 1 / 8`: all one-loop terms cancel identically
    onto the pure two-loop log-of-log shift. -/
theorem kat1_su2_coarsePairTwoLoopEffLog_oneLoop_cancellation (r : ℝ) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let c₁ := faithfulOneLoopSlope F₂
    let s₁ := movingOctaveSel 1 4 (logSubgridDepth r) r
    let Λ_YM := hasenfratzLambdaYM F₂ 1 4 2 0
    coarsePairTwoLoopEffLog F₂ 1 4 2 0 (51 / 121) r (1 / 8) - twoLoopLog (51 / 121) Λ_YM (1 / 8) =
      (51 / 121 : ℝ) * (Real.log (2 / c₁ + (s₁ : ℝ) * Real.log 2) -
        Real.log (Real.log (1 / (Λ_YM * (1 / 8))))) :=
  coarsePairTwoLoopEffLog_sub_twoLoopLog_eq (sunFaithfulGaugeCarrier 2 le_rfl) one_pos
    (by decide : 0 < 4) 2 0 (51 / 121) r (by norm_num : (0 : ℝ) < 1 / 8)

/-- **K2:** Concrete `SUNGroup 2` check of `coarsePairTwoLoopModel_weighted_diff_tendsto_zero` at
    tolerance `ε = 1 / 1000`. -/
theorem kat2_su2_coarsePairTwoLoopModel_weighted_diff_zero :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let Λ_YM := hasenfratzLambdaYM F₂ 1 4 2 0
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let d_x := euclidNorm4 (x 0 - x 1)
          let ℓ_eff := coarsePairTwoLoopEffLog F₂ 1 4 2 0 (51 / 121) r d_x
          twoLoopMatchWeight (51 / 121) Λ_YM r *
            (|(9 / 7744 : ℝ) / (d_x ^ 8 * ℓ_eff ^ 2) -
                twoLoopModelRadial (9 / 7744) (51 / 121) Λ_YM d_x| +
              (1 : ℝ) * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 /
                  (r ^ 8 * (Real.log (1 / r)) ^ 2) +
                1 / (r ^ 8 * (Real.log (1 / r)) ^ 4))) ≤ 1 / 1000 :=
  coarsePairTwoLoopModel_weighted_diff_tendsto_zero (sunFaithfulGaugeCarrier 2 le_rfl) one_pos
    (by decide : 0 < 4) 2 0 (by norm_num : (0 : ℝ) < 9 / 7744)
    (by norm_num : (0 : ℝ) ≤ 51 / 121) zero_le_one (1 / 1000) (by norm_num)

/-- **K3:** Concrete `c_AF = 1`, `κ = 51 / 121`, `Λ_YM = 1` check of
    `unalignedCoarseRounding_singleLogDepth_pos_floor_foil`. -/
theorem kat3_unalignedCoarseRounding_singleLogDepth_pos_floor :
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      let s₁ := movingOctaveSel 1 1 (logSubgridDepth r) r
      let a₁ := twoLoopSpacing 1 1 s₁
      (1 : ℝ) / 64 ≤
        twoLoopMatchWeight (51 / 121) 1 r *
          |twoLoopModelRadial 1 (51 / 121) 1 (r + a₁ / 2) -
            twoLoopModelRadial 1 (51 / 121) 1 r|) ∧
    ¬ Tendsto
      (fun r : ℝ ↦
        let s₁ := movingOctaveSel 1 1 (logSubgridDepth r) r
        let a₁ := twoLoopSpacing 1 1 s₁
        twoLoopMatchWeight (51 / 121) 1 r *
          |twoLoopModelRadial 1 (51 / 121) 1 (r + a₁ / 2) -
            twoLoopModelRadial 1 (51 / 121) 1 r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  (unalignedCoarseRounding_singleLogDepth_pos_floor_foil one_pos Nat.one_pos one_pos
    (by norm_num : (0 : ℝ) ≤ 51 / 121) one_pos).2

#print axioms coarsePairTwoLoopEffLog_sub_twoLoopLog_eq
#print axioms coarsePairTwoLoopModel_weighted_diff_tendsto_zero
#print axioms unalignedCoarseRounding_singleLogDepth_pos_floor_foil
#print axioms spanningCutSetLogSubgridTwoLoopCoarse_of_smallFieldSubgridRG
#print axioms hmatch_twoLoopSchedule_of_smallFieldSubgridRG
#print axioms uvWindow_and_J0_twoLoopSchedule_of_wave2_smallField

end

end Aperanton.UVSmallFieldTwoLoopSubgridMatchProbe
