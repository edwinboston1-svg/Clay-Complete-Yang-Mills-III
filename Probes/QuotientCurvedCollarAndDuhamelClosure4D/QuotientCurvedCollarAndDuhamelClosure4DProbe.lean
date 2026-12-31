/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 17.3:

1. `K1` (`k1_su2_id_trivial_ker_bridgeI_exact_zero`): concrete verification of
   `piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero` (`QCCD1a`) on `SUNGroup 2`
   (`π_G = MonoidHom.id`, `sheetWeight = 1`, `sheetTamedCoverPlaq = wilsonPlaq`, finite-lattice
   Bridge-I `siteCorr` difference `= 0`).
2. `K2` (`k2_su2_so3_raw_half_floor_vs_tamed_chessboard_decay`): concrete two-sided contrast on
   `SU(2) → SO(3)` at `cube4 (2 * 3)`, `L = 2`: `1 / 2 ≤ ymExpect4D ... s_pull ... (relBoxCondProbLF
   ...)` (`QSIB1a`) vs `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` (`QCCD2b`) under
   `s_tamed`.
3. `K3` (`k3_su2_so3_plaq_lipschitz_and_cube4_ten_shell_card`): concrete verification of
   `quotient_plaq_deficit_le_mul_cover_deficit` (`QCCD2a`) on `SU(2) → SO(3)` and
   `plaqDistShell_card_le_and_duhamelCov_sum_le` (`QCCD3a`) on `cube4 10` (`d = 1`, `n = 2` shell
   `≤ 972`).
4. `K4` (`k4_su2_so3_twoLoop_freeAlpha_tamed_tendsto_zero`): concrete instantiation of
   `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` along
   `(twoLoopBetaSchedule, freeAlphaSchedule)` on `SU(2) → SO(3)` (`→ 0` as `m → ∞`).

Controls `Forged1`–`Forged4` bend one hypothesis each of `QCCD1a`, `QCCD2b`, `QCCD2b`, and `QCCD3a`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientCurvedCollarAndDuhamelClosure4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

private instance sun2IdKerFintype : Fintype (MonoidHom.id (SUNGroup 2)).ker where
  elems := {1}
  complete z := by
    rw [Finset.mem_singleton]
    exact Subtype.ext (MonoidHom.mem_ker.mp z.2)

private noncomputable instance sun2ToSO3KerFintype : Fintype sun2ToSO3Carrier.ker :=
  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2.fintype

private lemma sun2ToSO3Carrier_ker_le_center :
    sun2ToSO3Carrier.ker ≤ Subgroup.center (SUNGroup 2) := fun g hg ↦ by
  have honto_inj : Function.Injective (carrierOnto so3IsCompactConnectedSimpleLieGroup) :=
    fun a b hab ↦
      son_ext (congrArg
        (fun x : carrierRange so3IsCompactConnectedSimpleLieGroup ↦
          (x.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) hab)
  have hsu2_ker : su2ToSO3 ⟨g.1, g.2⟩ = 1 :=
    honto_inj ((MonoidHom.mem_ker.mp hg).trans
      (map_one (carrierOnto so3IsCompactConnectedSimpleLieGroup)).symm)
  have hc : (⟨g.1, g.2⟩ : SU2Group) ∈ Subgroup.center SU2Group := by
    rw [← su2ToSO3_ker_eq_center]
    exact hsu2_ker
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro u
  have hcu := hc ⟨u.1, u.2⟩
  exact Subtype.ext (Subtype.ext
    (congrArg (fun x : SU2Group ↦ (x.1 : Matrix (Fin 2) (Fin 2) ℂ)) hcu))

/-- **K1:** Concrete verification of `piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero` (`QCCD1a`)
    on `SUNGroup 2` (`π_G = MonoidHom.id (SUNGroup 2)`): `sheetWeight = 1` and exact zero Bridge-I
    `siteCorr` difference across all `(β, α, Z_G, M, a, n, y)`. -/
theorem k1_su2_id_trivial_ker_bridgeI_exact_zero :
    (∀ (α : ℝ) (u : SUNGroup 2),
      sheetWeight (sunFaithfulGaugeCarrier 2 le_rfl)
        (MonoidHom.id (SUNGroup 2)) α u = 1) ∧
    (∀ (β α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      siteCorr (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq β
          (cube4 M) a
          (rescaledCubeField (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier
            Z_G β (cube4 M)) n y =
        siteCorr
          (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl) (MonoidHom.id (SUNGroup 2))
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq β α)
          β (cube4 M) a
          (aff Z_G
            (fieldMean
              (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl) (MonoidHom.id (SUNGroup 2))
                (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq β α)
              β (cube4 M)
              (plaqCubeCellField
                ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq ∘
                  MonoidHom.id (SUNGroup 2))))
            (plaqCubeCellField
              ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq ∘
                MonoidHom.id (SUNGroup 2)))) n y) := by
  have hhaar : Measure.map (MonoidHom.id (SUNGroup 2)) (probHaar (SUNGroup 2)) =
      probHaar (SUNGroup 2) := by
    change Measure.map id (probHaar (SUNGroup 2)) = probHaar (SUNGroup 2)
    exact Measure.map_id
  have htriv : ∀ z : (MonoidHom.id (SUNGroup 2)).ker, z = 1 :=
    fun z ↦ Subtype.ext (MonoidHom.mem_ker.mp z.2)
  have h := piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero
    (sunFaithfulGaugeCarrier 2 le_rfl)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
    (MonoidHom.id (SUNGroup 2)) continuous_id hhaar htriv
  exact ⟨h.1, h.2.2⟩

/-- **K2:** Concrete two-sided contrast on `SU(2) → SO(3)` at `cube4 (2 * 3)`, `L = 2`:
    `1 / 2 ≤ ymExpect4D ... s_pull ... (relBoxCondProbLF ...)` for **all** `β : ℝ` (`QSIB1a`) vs
    `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` (`QCCD2b`) under `s_tamed`. -/
theorem k2_su2_so3_raw_half_floor_vs_tamed_chessboard_decay :
    (∀ β : ℝ,
      1 / 2 ≤ ymExpect4D (SUNGroup 2)
        (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β
        (cube4 (2 * 3))
        (relBoxCondProbLF (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
          sun2ToSO3Group sun2ToSO3Carrier 1 1 β (2 * 3) 2 0)) ∧
    (∃ (C_tamed δ_eff : ℝ), 0 < C_tamed ∧ 0 < δ_eff ∧
      ∀ {β α : ℝ}, 1 ≤ β → 0 ≤ α →
        ymExpect4D (SUNGroup 2)
          (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier
            (matrixPlaq so3IsCompactConnectedSimpleLieGroup) β α)
          β (cube4 (2 * 3))
          (relBoxTamedCondProbLF (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier 1 1 β α (2 * 3) 2 0) ≤
        ((24 * (2 + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
          β ^ (8 * Module.finrank ℝ (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) *
          (Real.exp (-(β * δ_eff)) +
            Real.exp (-(α *
              (centralKernelPlaqGap (sunFaithfulGaugeCarrier 2 le_rfl)
                sun2ToSO3Carrier / 2))))) := by
  refine ⟨fun β ↦ su2_so3_raw_relBoxCondProbLF_ge_half_foil
    (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 2 * 3) 0 (by norm_num : (1 : ℝ) ≤ 2) 1 β, ?_⟩
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  obtain ⟨C_tamed, hCt_pos, hmain⟩ :=
    evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier hpC.1 hpC.2.1 sun2ToSO3Carrier_ker_le_center
  obtain ⟨δ_eff, hδe_pos, hbd, _⟩ := hmain (δ_sc := 1) (δ_lift := 1) one_pos one_pos
  exact ⟨C_tamed, δ_eff, hCt_pos, hδe_pos, fun hβ hα ↦ (hbd 3 2 0 hβ hα).2⟩

/-- **K3:** Concrete verification of `quotient_plaq_deficit_le_mul_cover_deficit` (`QCCD2a`) on
    `SU(2) → SO(3)` and `plaqDistShell_card_le_and_duhamelCov_sum_le` (`QCCD3a`) on `cube4 10`
    (`d = 1`, `n = 2` shell `≤ 6 * 2 * (2 * 1 + 1)^4 = 972`). -/
theorem k3_su2_so3_plaq_lipschitz_and_cube4_ten_shell_card :
    (∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ u : SUNGroup 2,
        (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
            matrixPlaq so3IsCompactConnectedSimpleLieGroup (sun2ToSO3Carrier u) ≤
          C_lip * ((2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq u)) ∧
    (plaqDistShell 10 (![0, fun _ ↦ 5] : Fin 2 → Site4D (cube4 10)) 1).card ≤ 972 ∧
    Summable (fun d : ℕ ↦ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) := by
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  refine ⟨quotient_plaq_deficit_le_mul_cover_deficit
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2, ?_,
    plaqDistShell_card_le_and_duhamelCov_sum_le.{0}.2.1⟩
  have hsh := plaqDistShell_card_le_and_duhamelCov_sum_le.{0}.1
    (![0, fun _ ↦ 5] : Fin 2 → Site4D (cube4 10)) 1
  exact hsh.trans (by norm_num)

/-- **K4:** Concrete instantiation of `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` along
    `(twoLoopBetaSchedule, freeAlphaSchedule)` on `SU(2) → SO(3)` (`→ 0` as `m → ∞`). -/
theorem k4_su2_so3_twoLoop_freeAlpha_tamed_tendsto_zero :
    ∃ (C_tamed δ_eff : ℝ), 0 < C_tamed ∧ 0 < δ_eff ∧
      Tendsto (fun m : ℕ ↦
        let δ_Z := centralKernelPlaqGap (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier
        let β_m := twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup
          (2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup)
          (fun _ ↦ 0) m
        let α_m := freeAlphaSchedule δ_Z (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) 8 m + (m : ℝ)
        ((24 * (2 + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
          β_m ^ (8 * Module.finrank ℝ (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) *
          (Real.exp (-(β_m * δ_eff)) + Real.exp (-(α_m * (δ_Z / 2)))))
        atTop (𝓝 0) := by
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  obtain ⟨C_tamed, hCt_pos, hmain⟩ :=
    evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier hpC.1 hpC.2.1 sun2ToSO3Carrier_ker_le_center
  obtain ⟨δ_eff, hδe_pos, _, htend⟩ := hmain (δ_sc := 1) (δ_lift := 1) one_pos one_pos
  have hsl : ∀ m : ℕ,
      -oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ (0 : ℝ) := fun _ ↦
    neg_nonpos.mpr
      (oneLoopSlope_and_dyadicStep_pos (SONGroup 3) so3IsCompactConnectedSimpleLieGroup).1.le
  have ha_pos : ∀ k : ℕ, 0 < ((1 / 2 : ℝ) ^ k) := fun _ ↦ by positivity
  have ha_zero : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨C_tamed, δ_eff, hCt_pos, hδe_pos,
    htend 2 le_rfl hsl tendsto_const_nhds ha_pos ha_zero 8⟩

end Aperanton.QuotientCurvedCollarAndDuhamelClosure4DProbe
