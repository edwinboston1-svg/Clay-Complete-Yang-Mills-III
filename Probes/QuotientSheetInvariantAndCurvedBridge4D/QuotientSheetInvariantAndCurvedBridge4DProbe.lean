/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientSheetInvariantAndCurvedBridge4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientSheetInvariantAndCurvedBridge4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 16.3:

1. `K1` (`k1_su2_so3_raw_half_floor_vs_quotient_sl2b_decay`): concrete two-sided contrast on
   `SU(2) → SO(3)` at `cube4 (2 * 3)`, `L = 2`: `1 / 2 ≤ ymExpect4D ... (relBoxCondProbLF ...)`
   for **all** `β : ℝ` (`QSIB1a`) vs `ymExpect4D ... (relBoxQuotientCondProbLF ...) ≤
   (24 * 3^4) * C_rate * β^24 * exp(-β)` for all `1 ≤ β` (`QSIB2b`).
2. `K2` (`k2_su2_so3_bianchi_frustrated_foil_and_bdryAligned_upgrade`): concrete instantiation on
   `SU(2) → SO(3)` of `relBox_frustrated_boundary_sheet_suppression_foil` (`QSIB2a-1`) and
   `relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le` (`QSIB2a-2`).
3. `K3` (`k3_centered_outerBox_conditioning_cube4_eight`): concrete instantiation of
   `centered_outerBox_conditioning_replaces_supNorm_by_collarOsc` (`QSIB3b`) on `SUNGroup 2`,
   `cube4 8` across two plaquette-disjoint `L_out = 2` boxes at `(0,0,0,0)` and `(4,4,4,4)`.
4. `K4` (`k4_so3_twoLoop_quotient_largeField_tendsto_zero`): concrete instantiation of
   `evenTorus_relBoxQuotientCondProbLF_expect_le` along `twoLoopBetaSchedule` on `SONGroup 3`
   (`→ 0` as `m → ∞`).

Controls `Forged1`–`Forged4` bend one hypothesis each of `QSIB2b`, `QSIB2b`, `QSIB1a`, and `QSIB3b`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientSheetInvariantAndCurvedBridge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D

/-- **K1:** Two-sided `SU(2) → SO(3)` contrast at `cube4 (2 * 3)`, `L = 2`:
    `1 / 2 ≤ ymExpect4D ... (relBoxCondProbLF ...)` for **all** `β : ℝ` (`QSIB1a`) vs
    `SL2b` exponential upper bound on `relBoxQuotientCondProbLF` for `1 ≤ β` (`QSIB2b`). -/
theorem k1_su2_so3_raw_half_floor_vs_quotient_sl2b_decay :
    (∀ β : ℝ,
      1 / 2 ≤ ymExpect4D (SUNGroup 2)
        (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β
        (cube4 (2 * 3))
        (relBoxCondProbLF (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
          sun2ToSO3Group sun2ToSO3Carrier 1 1 β (2 * 3) 2 0)) ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {β : ℝ}, 1 ≤ β →
        ymExpect4D (SUNGroup 2)
          (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β
          (cube4 (2 * 3))
          (relBoxQuotientCondProbLF so3IsCompactConnectedSimpleLieGroup
            sun2ToSO3Group sun2ToSO3Carrier 1 β (2 * 3) 2 0) ≤
          ((24 * (2 + 1) ^ 4 : ℕ) : ℝ) * C_rate *
            β ^ (8 * simpleLieDim so3IsCompactConnectedSimpleLieGroup) *
            Real.exp (-(β * 1))) := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hhaarG := probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  refine ⟨fun β ↦ su2_so3_raw_relBoxCondProbLF_ge_half_foil
    (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 2 * 3) 0 (by norm_num : (1 : ℝ) ≤ 2) 1 β, ?_⟩
  obtain ⟨C_rate, hC_pos, hbound, _⟩ :=
    evenTorus_relBoxQuotientCondProbLF_expect_le so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group hpG.1 hpG.2.1 hhaarG sun2ToSO3Carrier hpC.1 hpG.2.2
  exact ⟨C_rate, hC_pos, fun hβ ↦ hbound 3 2 0 1 hβ⟩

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

private lemma k2_part1_frustrated_foil :
    ∃ (δ_lift δ_Z : ℝ), 0 < δ_lift ∧ 0 < δ_Z ∧
      ∃ W : Link4D (cube4 6) → SUNGroup 2,
        (∀ e : Link4D (cube4 6), sun2ToSO3Carrier (W e) = 1) ∧
        ∀ u_in : Subtype (relBoxLinkPred 6 3 0) → SUNGroup 2,
          u_in ∉ relBoxQuotientLFSet so3IsCompactConnectedSimpleLieGroup
            sun2ToSO3Carrier δ_lift 6 3 0 W →
          ∀ [DecidablePred (relBoxPlaqPred 6 3 0)],
            (∏ p ∈ Finset.univ.filter (relBoxPlaqPred 6 3 0),
              sheetWeight (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier 2
                (plaquetteHolonomy4D (patchRelBoxLinks 6 3 0 u_in W) p)) ≤
              Real.exp (-(2 * (δ_Z / 2))) := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hn1_ker : sun2NegOne ∈ sun2ToSO3Carrier.ker := by
    change sun2ToSO3Carrier sun2NegOne = 1
    rw [hpG.2.2 sun2NegOne]
    have hs : sun2ToSO3Group sun2NegOne = 1 := by
      change su2ToSO3 su2NegOne = 1
      rw [← MonoidHom.mem_ker, su2ToSO3_ker_eq_center]
      exact (su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)
    rw [hs, map_one]
  have hz_ne1 : (⟨sun2NegOne, hn1_ker⟩ : sun2ToSO3Carrier.ker) ≠ 1 := fun h ↦ by
    have hm : (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg (fun x : sun2ToSO3Carrier.ker ↦ (x.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) h
    change (su2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 at hm
    rw [su2NegOne_val] at hm
    have h00 := congrFun (congrFun hm 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  obtain ⟨δ_lift, δ_Z, hδ_l, hδ_z, hfoil⟩ :=
    relBox_frustrated_boundary_sheet_suppression_foil so3IsCompactConnectedSimpleLieGroup
      (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier
      hpC.1 hpC.2.1 sun2ToSO3Carrier_ker_le_center
  obtain ⟨W, hW1, hW_le⟩ := hfoil (M := 6) (L := 3) (le_rfl : 3 ≤ 3)
    (by omega : 3 + 2 ≤ 6) (0 : Site4D (cube4 6)) ⟨sun2NegOne, hn1_ker⟩ hz_ne1
  refine ⟨δ_lift, δ_Z, hδ_l, hδ_z, W, hW1, fun u_in hu iDec ↦ ?_⟩
  have hraw := hW_le (by norm_num : (0 : ℝ) ≤ 2) u_in hu
  refine le_trans (le_of_eq ?_) hraw
  exact Finset.prod_congr
    (by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun _ _ ↦ rfl)

private lemma k2_part2_bdryAligned_upgrade :
    ∃ (δ_sc δ_lift' δ_Z' : ℝ), 0 < δ_sc ∧ 0 < δ_lift' ∧ 0 < δ_Z' ∧
      |relBoxCondExpect (SUNGroup 2)
          (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) 2 6 2 0
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) -
        relBoxCondExpect (SUNGroup 2)
          (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier
            (matrixPlaq so3IsCompactConnectedSimpleLieGroup) 2 1) 2 6 2 0
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)| ≤
        4 * 1 *
          (relBoxQuotientCondProbLF so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Group sun2ToSO3Carrier δ_lift' 2 6 2 0 (fun _ ↦ 1) +
            6 * (2 : ℝ) ^ 4 * (Fintype.card sun2ToSO3Carrier.ker : ℝ) *
              Real.exp (-(1 * (δ_Z' / 2)))) := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  obtain ⟨δ_sc, δ_lift', δ_Z', h1, h2, h3, hbd⟩ :=
    relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le
      so3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 2 le_rfl)
      sun2ToSO3Group hpG.1 sun2ToSO3Carrier hpC.1 hpC.2.1
      sun2ToSO3Carrier_ker_le_center hpG.2.2
  refine ⟨δ_sc, δ_lift', δ_Z', h1, h2, h3, ?_⟩
  refine hbd (M := 6) (L := 2) (le_rfl : 2 ≤ 2) (by omega : 2 + 2 ≤ 6) (0 : Site4D (cube4 6))
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1)
    continuous_const (fun _ _ ↦ rfl) (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ 1) (fun c _ i _ ↦ ?_)
  have hhol1 : plaquetteHolonomy4D (fun _ : Link4D (cube4 6) ↦ (1 : SUNGroup 2))
      (cubeFacePlaq c i) = 1 := by
    unfold plaquetteHolonomy4D; simp
  rw [hhol1, (faithful_wilsonPlaq_laws (sunFaithfulGaugeCarrier 2 le_rfl)).2.2.2.2.1, sub_self]
  exact h1

/-- **K2:** Concrete instantiation on `SU(2) → SO(3)` of
    `relBox_frustrated_boundary_sheet_suppression_foil` (`QSIB2a-1`, `M = 6`, `L = 3`) and
    `relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le` (`QSIB2a-2`, `M = 6`, `L = 2`,
    `W = fun _ ↦ 1`). -/
theorem k2_su2_so3_bianchi_frustrated_foil_and_bdryAligned_upgrade :
    (∃ (δ_lift δ_Z : ℝ), 0 < δ_lift ∧ 0 < δ_Z ∧
      ∃ W : Link4D (cube4 6) → SUNGroup 2,
        (∀ e : Link4D (cube4 6), sun2ToSO3Carrier (W e) = 1) ∧
        ∀ u_in : Subtype (relBoxLinkPred 6 3 0) → SUNGroup 2,
          u_in ∉ relBoxQuotientLFSet so3IsCompactConnectedSimpleLieGroup
            sun2ToSO3Carrier δ_lift 6 3 0 W →
          ∀ [DecidablePred (relBoxPlaqPred 6 3 0)],
            (∏ p ∈ Finset.univ.filter (relBoxPlaqPred 6 3 0),
              sheetWeight (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier 2
                (plaquetteHolonomy4D (patchRelBoxLinks 6 3 0 u_in W) p)) ≤
              Real.exp (-(2 * (δ_Z / 2)))) ∧
    (∃ (δ_sc δ_lift' δ_Z' : ℝ), 0 < δ_sc ∧ 0 < δ_lift' ∧ 0 < δ_Z' ∧
      |relBoxCondExpect (SUNGroup 2)
          (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) 2 6 2 0
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) -
        relBoxCondExpect (SUNGroup 2)
          (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Carrier
            (matrixPlaq so3IsCompactConnectedSimpleLieGroup) 2 1) 2 6 2 0
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)| ≤
        4 * 1 *
          (relBoxQuotientCondProbLF so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Group sun2ToSO3Carrier δ_lift' 2 6 2 0 (fun _ ↦ 1) +
            6 * (2 : ℝ) ^ 4 * (Fintype.card sun2ToSO3Carrier.ker : ℝ) *
              Real.exp (-(1 * (δ_Z' / 2))))) :=
  ⟨k2_part1_frustrated_foil, k2_part2_bdryAligned_upgrade⟩

/-- **K3:** Concrete instantiation of `centered_outerBox_conditioning_replaces_supNorm_by_collarOsc`
    (`QSIB3b`) on `SUNGroup 2`, `cube4 8` across two plaquette-disjoint `L_out = 2` boxes at
    `z_out 0 = (0,0,0,0)` and `z_out 1 = (4,4,4,4)`. -/
theorem k3_centered_outerBox_conditioning_cube4_eight
    (β : ℝ)
    (E₀ : (Link4D (cube4 8) → SUNGroup 2) → ℝ) (hE₀_cont : Continuous E₀)
    (hE₀_loc : ∀ U₁ U₂ : Link4D (cube4 8) → SUNGroup 2,
      (∀ e : Link4D (cube4 8), relBoxLinkPred 8 2 0 e → U₁ e = U₂ e) → E₀ U₁ = E₀ U₂)
    (Φ₀ : (Link4D (cube4 8) → SUNGroup 2) → ℝ) (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_loc : ∀ U₁ U₂ : Link4D (cube4 8) → SUNGroup 2,
      (∀ e : Link4D (cube4 8), relBoxLinkPred 8 2 (fun _ ↦ 4) e → U₁ e = U₂ e) →
        Φ₀ U₁ = Φ₀ U₂)
    {B_col : ℝ} (hB_nn : 0 ≤ B_col)
    (hB_le : ∀ W : Link4D (cube4 8) → SUNGroup 2,
      |relBoxCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β 8 2
        (fun _ ↦ 4) Φ₀ W| ≤ B_col) :
    |ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 8)
        (fun U ↦ E₀ U * Φ₀ U)| ≤
      B_col * ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 8)
        (fun U ↦ |E₀ U|) := by
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let z_out : Fin 2 → Site4D (cube4 8) := ![0, fun _ ↦ 4]
  have hsep : ∀ a : ZMod 8, a.val ≤ 2 → ¬ (a - 4).val ≤ 2 := by decide
  have hle0 : ∀ (z : Site4D (cube4 8)) (p : Plaquette4D (cube4 8)),
      relBoxPlaqPred 8 2 z p → relCoord z p.1 0 ≤ 2 := fun z p hp ↦ by
    by_cases h01 : (0 : Fin 4) = p.2.1.1
    · rw [h01]; exact hp.1.le
    · by_cases h02 : (0 : Fin 4) = p.2.1.2
      · rw [h02]; exact hp.2.1.le
      · exact (hp.2.2 0 h01 h02).2.le
  have hdisj : ∀ (i₁ i₂ : Fin 2), i₁ ≠ i₂ →
      ∀ p : Plaquette4D (cube4 8),
        relBoxPlaqPred 8 2 (z_out i₁) p → ¬ relBoxPlaqPred 8 2 (z_out i₂) p := by
    intro i₁ i₂ hne p hp₁ hp₂
    fin_cases i₁ <;> fin_cases i₂
    · exact hne rfl
    · have h1 := hle0 0 p hp₁
      have h2 := hle0 (fun _ ↦ 4) p hp₂
      unfold relCoord at h1 h2
      simp only [Pi.zero_apply, sub_zero] at h1
      exact hsep (p.1 0) h1 h2
    · have h1 := hle0 0 p hp₂
      have h2 := hle0 (fun _ ↦ 4) p hp₁
      unfold relCoord at h1 h2
      simp only [Pi.zero_apply, sub_zero] at h1
      exact hsep (p.1 0) h1 h2
    · exact hne rfl
  have hmain := (centered_outerBox_conditioning_replaces_supNorm_by_collarOsc
    (SUNGroup 2) (faithful_wilsonPlaq_laws F₂).2.1 β (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 8)
    z_out hdisj hE₀_cont hE₀_loc (fun _ ↦ Φ₀) (fun _ ↦ hΦ₀_cont)
    (fun j U₁ U₂ hU ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact hΦ₀_loc U₁ U₂ hU)).2 hB_nn
    (fun j W ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact hB_le W)
  simpa only [Fin.prod_univ_one, pow_one] using hmain

/-- **K4:** Concrete instantiation of `evenTorus_relBoxQuotientCondProbLF_expect_le` along
    `twoLoopBetaSchedule` on `SONGroup 3` (`→ 0` as `m → ∞`). -/
theorem k4_so3_twoLoop_quotient_largeField_tendsto_zero :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      Tendsto (fun m : ℕ ↦
        let β_m := twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup
          (2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup)
          (fun _ ↦ 0) m
        ((24 * (2 + 1) ^ 4 : ℕ) : ℝ) * C_rate *
          β_m ^ (8 * simpleLieDim so3IsCompactConnectedSimpleLieGroup) *
          Real.exp (-(β_m * 1)))
        atTop (𝓝 0) := by
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hhaarG := probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  obtain ⟨C_rate, hC_pos, _, htend⟩ :=
    evenTorus_relBoxQuotientCondProbLF_expect_le L₃
      sun2ToSO3Group hpG.1 hpG.2.1 hhaarG sun2ToSO3Carrier hpC.1 hpG.2.2
  have hsl : ∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3) L₃ ≤ (0 : ℝ) := fun _ ↦
    neg_nonpos.mpr (oneLoopSlope_and_dyadicStep_pos (SONGroup 3) L₃).1.le
  exact ⟨C_rate, hC_pos, htend zero_lt_one 2 le_rfl hsl tendsto_const_nhds⟩

end Aperanton.QuotientSheetInvariantAndCurvedBridge4DProbe
