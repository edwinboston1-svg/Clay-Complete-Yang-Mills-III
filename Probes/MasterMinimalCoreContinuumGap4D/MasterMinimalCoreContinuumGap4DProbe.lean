/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MasterMinimalCoreContinuumGap4D

/-!
# Positive Probe (`K1`–`K4`) for `Aperanton.MasterMinimalCoreContinuumGap4D`
-/

set_option autoImplicit false

namespace Aperanton.MasterMinimalCoreContinuumGap4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MasterMinimalCoreContinuumGap4D

/-- `K1`: Two-sided `hv_floor` vs. `ColdCubeVarianceFloor4D` reconciliation on `SUNGroup 2`. -/
abbrev k1a_selfNorm_minimal_su2 :=
  @groundedYangMills4D_of_unboundedCold_selfNorm_minimal (SUNGroup 2)

theorem k1b_hv_floor_reconciliation_su2 :
    ∃ K₀ : ℕ → ℕ, ∀ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) →
      Tendsto K atTop atTop ∧
      (∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
          |canonicalCubeScale
            (Aperanton.SimpleLieKillingCasimir4D.killingRatio
              (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
            (twoLoopSpacing 1 2) m| ^ p)
        atTop (𝓝 0)) := by
  have h := (hv_floor_reconciliation_canonical_vs_selfNorm (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) (ℓ_conf := 1) (c_AF := 1)
    one_pos one_pos (M₀ := 2) (fun m ↦ (m : ℝ) + 1)).1
  obtain ⟨K₀, hK₀⟩ := h
  exact ⟨K₀, fun K hK ↦ ⟨(hK₀ K hK).1, (hK₀ K hK).2.1⟩⟩

/-- `K2`: Canonical two-loop 4-wall weld, full-sequence `StepI3` weld, & `InterfaceICrit` check. -/
abbrev k2a_twoLoop_minimal_su2 :=
  @groundedYangMills4D_of_twoLoop_minimal_four_walls (SUNGroup 2)

abbrev k2b_fullSeq_symanzik_su2 :=
  @unique_fullSequence_groundedYangMills4D_of_symanzik_minimal (SUNGroup 2)

theorem k2c_interfaceICrit_su2_su3 :
    Nonempty (InterfaceICrit (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)) ∧
    Nonempty (InterfaceICrit (swapDefect4D (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num)).carrier.wilsonPlaq)) :=
  ⟨(massGapChain_interfaceICrit_discharged_for_all_simple (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))).1,
   (massGapChain_interfaceICrit_discharged_for_all_simple (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num))).1⟩

/-- `K3`: Master minimal-core `ClayCompleteYangMills4D` and `ClayYangMillsStatement4D` hooks. -/
abbrev k3a_master_minimalCore_su2 :=
  @master_minimalCore_clayCompleteYangMills4D_of_cover (SUNGroup 2) (SUNGroup 2)

abbrev k3b_clay_statements_of_minimalCore :=
  @clayYangMillsUniformCarrier_and_statement_of_minimalCore

/-- `K4`: Zero-open-hypothesis anchors, non-vacuity refusals, and `SO(2)` exclusion. -/
theorem k4_zeroHyp_anchors_and_controls :
    (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 ∧
    (∀ d : ℕ, IsEmpty (FaithfulGaugeCarrier (SONGroup 2) d)) ∧
    (∃ (d : ℕ) (F : FaithfulGaugeCarrier (SUNGroup 2) d), 2 ≤ d ∧ Function.Injective F.rep.ρ) :=
  ⟨mmcg_zeroHyp_interfaceICrit_and_cAF_anchors.2.2.2.2,
   (mmcg_zeroHyp_abelian_exclusion_vs_simple_faithful (SUNGroup 2)
     (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))).1,
   (mmcg_zeroHyp_abelian_exclusion_vs_simple_faithful (SUNGroup 2)
     (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))).2⟩

abbrev k4b_nonvacuity_su2 :=
  mmcg_zeroHyp_nonvacuity_controls (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))

end Aperanton.MasterMinimalCoreContinuumGap4DProbe
