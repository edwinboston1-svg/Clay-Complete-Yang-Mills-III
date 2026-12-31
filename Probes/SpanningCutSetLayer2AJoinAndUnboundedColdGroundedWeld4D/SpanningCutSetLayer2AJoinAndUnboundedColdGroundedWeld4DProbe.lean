/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Positive probe (`K1`–`K5`) for
  `Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`

- `K1`: `J1` on the cover `SUNGroup N` at any data.
- `K2`: known answers of `S1`: the side `dyadicConfBase 3 5` is `96`, the schedule at `m` is the
  last cold coupling at that side, and it is positive and cold there on `SU2Group`.
- `K3`: `S1` in both directions on `SUNGroup N`.
- `K4`: `U1` on `SUNGroup N`, `2 ≤ N`, with the faithfulness of its defining carrier.
- `K5`: typed references to `J2`, `S2`, `S3` on the cover, `U0`, `U3`, `U2`.
- `K6`: `S3` on a concrete family (the zero family along the schedule `m ↦ m`).
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UnboundedCold
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

/-- `K1`: `J1` on the cover `SUNGroup N`. -/
theorem probe_k1_j1_sun (N : ℕ) (hN : 2 ≤ N)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SUNGroup N) d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hβ_top : Tendsto β_sc atTop atTop)
    (h : CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN) F_sc
      ℓ_conf M₁ K β_sc) :
    CoverSubExpMGFLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN) F_sc ℓ_conf M₁ K β_sc :=
  coverSubExpMGFLayer2AHyp_of_spanningCutSet _ F_sc hβ_top h

/-- `K2`: known answers of `S1`. -/
theorem probe_k2_s1_known_answers :
    dyadicConfBase 3 5 = 96 ∧
    dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 3 5 =
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 96 ∧
    0 < dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 3 5 ∧
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 3 5) 96 ≤ 1 / 80 :=
  ⟨by decide, rfl,
    dyadicLastColdSchedule_pos SU2Group su2IsCompactConnectedSimpleLieGroup (by norm_num) 5,
    dyadicLastColdSchedule_cold SU2Group su2IsCompactConnectedSimpleLieGroup
      (M₀ := 3) (by norm_num) 5⟩

/-- `K3`: `S1` in both directions on `SUNGroup N`. -/
theorem probe_k3_s1_iff_sun (N : ℕ) (hN : 2 ≤ N) :
    (UnboundedCold (swapDefect4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq) →
      Tendsto (dyadicLastColdSchedule (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) 1)
        atTop atTop) ∧
    (Tendsto (dyadicLastColdSchedule (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) 7)
        atTop atTop →
      UnboundedCold (swapDefect4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq)) :=
  ⟨(unboundedCold_iff_tendsto_dyadicLastColdSchedule (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN) one_pos).mp,
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN) (by norm_num)).mpr⟩

/-- `K4`: `U1` on `SUNGroup N`, `2 ≤ N`. -/
theorem probe_k4_u1_sun (N : ℕ) (hN : 2 ≤ N)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hU : UnboundedCold (swapDefect4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq))
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN)
        (FaithfulGaugeCarrier.ofSimpleLieGroup (sunIsCompactConnectedSimpleLieGroup N hN)
          (sunFaithfulGaugeCarrier N hN).faithful)
        ℓ_conf M₀ K
        (dyadicLastColdSchedule (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) M₀)) :
    Nonempty (GroundedYangMills4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN)) :=
  groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN).faithful hℓ hU
    hlayer2A

/-- `K6`: `S3` on a concrete family: the zero family is cold along the schedule `m ↦ m`. -/
theorem probe_k6_s3_zero_family : UnboundedCold (fun (_ : ℝ) (_ : ℕ) ↦ (0 : ℝ)) :=
  unboundedCold_of_cold_along_tendsto_atTop (β_lat := fun m : ℕ ↦ (m : ℝ)) (N₀ := fun _ ↦ 1)
    (fun _ ↦ one_pos) tendsto_natCast_atTop_atTop (fun _ ↦ by norm_num)

/-- `K5`: typed references to `J2`, `S2`, `S3` on the cover, `U0`, `U3` and `U2`. -/
theorem probe_k5_refs : True := by
  have _ := @spanningCutSet_fourLayer_clayComplete4D
  have _ := @unboundedCold_of_faithfulTwoLoop_cold.{0}
  have _ := @groundedYangMills4D_of_coldSchedule_minimal_four_walls.{0}
  have _ := @groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A.{0}
  have _ := @groundedYangMills4D_of_twoLoop_cold_and_spanningCutSet_layer2A.{0}
  have _ := @groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A.{0, 0}
  trivial

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DProbe
