/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

/-!
# Consumer Probe for `ColdReadSchedulePadRadiusAndPlaqPickupShield4D`
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

namespace Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShieldProbe

noncomputable section

/-- Concrete check of `walshBit_zero_eq_false`, `walshCoordNat_succ_mod_two_eq_zero`,
    `walshSite_succ_eq_dblSite4D`, and `plaqCubeCellField_oddCorner_not_coreBlock_local_lie`
    across every compact connected simple Lie group `(G, L)`. -/
theorem probe_lie_walshSite_blockOrigin_and_oddCorner_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    (∀ μ : Fin 4, walshBit μ 0 = false) ∧
    (∀ (r : ℕ) (μ : Fin 4), walshCoordNat (r + 1) μ % 2 = 0) ∧
    (∃ U₁ U₂ : Link4D (cube4 4) → G,
      (∀ e : Link4D (cube4 4),
        fineBlock4D hNf e.1 = fineBlock4D hNf oddCornerFoilSite4D → U₁ e = U₂ e) ∧
      plaqCubeCellField L.carrier.wilsonPlaq oddCornerFoilSite4D U₁ ≠
        plaqCubeCellField L.carrier.wilsonPlaq oddCornerFoilSite4D U₂) :=
  ⟨walshBit_zero_eq_false, walshCoordNat_succ_mod_two_eq_zero,
    plaqCubeCellField_oddCorner_not_coreBlock_local_lie L⟩

/-- Concrete check of `bounded_schedule_fails_linear_floor_foil` and
    `allRung_twoCase_plaqCubeCell_shield_le_inv32_pow` constants across every `(G, L)`. -/
theorem probe_lie_twoCase_allRung_shield_and_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ¬ (∀ᶠ m : ℕ in atTop, (1 / 10 : ℝ) * ((m : ℝ) + 1) ≤ (2 : ℝ)) ∧
    ∃ (C_rad : ℕ) (T_c_max β_all C_all : ℝ),
      0 < C_rad ∧ 0 < T_c_max ∧ 1 ≤ β_all ∧ 0 < C_all := by
  have hfoil := bounded_schedule_fails_linear_floor_foil
    (β_foil := fun _ ↦ (2 : ℝ)) (B_max := 2) (c_lin := 1 / 10)
    (fun _ ↦ le_rfl) (by norm_num)
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have ha_pos : 0 < 1 / (10 ^ 18 * (L.repDim : ℝ) ^ 2) := by positivity
  have ha_max : 1 / (10 ^ 18 * (L.repDim : ℝ) ^ 2) ≤
      1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (L.repDim : ℝ)])
  obtain ⟨C_rad, _, _, _, T_c_max, β_all, C_all, h1, _, _, _, h2, h3, h4, _⟩ :=
    allRung_twoCase_plaqCubeCell_shield_le_inv32_pow L ha_pos ha_max
      (c_lin := 1 / 10) (by norm_num)
  exact ⟨hfoil, C_rad, T_c_max, β_all, C_all, h1, h2, h3, h4⟩

/-- A numeric reading of `linearChartCap_of_pow_five_mul_le`: at `C_lin = 1`, the rung `0`,
    `T_c = 1` and `r = 216`, where `23328 ≤ 216 ^ 2`. -/
theorem probe_linearChartCap_numeric :
    12 * (2 * ((1 * (0 + 1) : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((1 * (0 + 1) : ℕ) : ℝ)) * Real.sqrt 1 ≤ (216 : ℝ) :=
  linearChartCap_of_pow_five_mul_le (C_lin := 1) (j := 0) le_rfl (by norm_num) (by norm_num)
    (by norm_num)

end

end Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShieldProbe

#print axioms Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShieldProbe.probe_lie_walshSite_blockOrigin_and_oddCorner_foil
#print axioms Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShieldProbe.probe_lie_twoCase_allRung_shield_and_foil
#print axioms Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShieldProbe.probe_linearChartCap_numeric
