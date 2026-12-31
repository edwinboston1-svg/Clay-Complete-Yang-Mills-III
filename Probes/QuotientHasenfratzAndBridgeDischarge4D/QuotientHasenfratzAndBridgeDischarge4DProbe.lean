/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientHasenfratzAndBridgeDischarge4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 13.3:

1. `K1` (`k1_pauli_quartic_tadpole_and_su2_so3_commutator_cancel`): concrete `2 × 2` Pauli check of
   `quarticTadpoleCross_eq_six_sq_add_commutator_sq` (`4 = 12 - 8`) and
   `killingMatched_commutator_sq_sub_eq_zero` on `SU(2) → SO(3)`.
2. `K2` (`k2_su2_so3_tadpole_five_eighths_and_shift_neg_five_eighths`): concrete evaluation of
   `carrierTadpoleScalar_so3_eq_one` (`= 1`) and
   `coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths` (`= 3 / 8`,
   difference `5 / 8 ≠ 0`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`).
3. `K3` (`k3_relBox_markov_tower_and_collar_locality_cube4_six`): concrete instantiation of
   `ymExpect4D_mul_relBoxCondExpect_eq` and `relBox_collar_locality_and_disjoint_prod_diff_le` on
   `SU2Group`, `cube4 6` at `L = 2`.
4. `K4` (`k4_self_pullback_zero_shift_and_schedule_reindex`): concrete instantiation of
   `hasenfratzOneLoopShift_eq_zero_of_self_pullback` (`= 0` on `SUNGroup 2`) and
   `hasenfratz_schedule_cold_transfer_and_self_zero`.

Controls `Forged1`–`Forged4` bend one hypothesis each of `QHBD1a`, `QHBD3b`, `QHBD3a`, and `QHBD2b`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

private lemma sun2_onto_ker_finite :
    ((carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)).ker :
      Set (SUNGroup 2)).Finite :=
  (Set.finite_singleton (1 : SUNGroup 2)).subset fun _u hu ↦
    Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext
      (congrArg (fun x : carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) ↦
        (x.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
        (MonoidHom.mem_ker.mp hu))))

/-- **K1:** Pauli `2 × 2` check of `quarticTadpoleCross_eq_six_sq_add_commutator_sq` (`= 4`) and
    `killingMatched_commutator_sq_sub_eq_zero` on `SU(2) → SO(3)`. -/
theorem k1_pauli_quartic_tadpole_and_su2_so3_commutator_cancel
    (A E : (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) :
    Matrix.trace (quarticTadpoleCross !![Complex.I, 0; 0, -Complex.I] !![0, 1; -1, 0]) = 4 ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup *
        (Matrix.trace ((A.1 * E.1 - E.1 * A.1) ^ 2)).re -
      (Matrix.trace
        ((((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) A).1 *
            ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) E).1 -
          ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) E).1 *
            ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
              sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) A).1) ^ 2)).re = 0 := by
  have htr :
      Matrix.trace (quarticTadpoleCross !![Complex.I, 0; 0, -Complex.I] !![0, 1; -1, 0]) = 4 := by
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    change Matrix.trace (quarticTadpoleCross P₁ P₂) = 4
    rw [quarticTadpoleCross_eq_six_sq_add_commutator_sq P₁ P₂]
    have hsq1 : Matrix.trace (P₁ ^ 2 * P₂ ^ 2) = 2 := by
      simp [P₁, P₂, sq, Matrix.trace, Fin.sum_univ_two]
      norm_num
    have hcomm : Matrix.trace ((P₁ * P₂ - P₂ * P₁) ^ 2) = -8 := by
      simp [P₁, P₂, sq, Matrix.trace, Fin.sum_univ_two]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hsq1, hcomm]
    norm_num
  exact ⟨htr, killingMatched_commutator_sq_sub_eq_zero
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 A E⟩

/-- **K2:** `carrierTadpoleScalar_so3_eq_one` (`= 1`) and
    `coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths` (`= 3 / 8`,
    difference `5 / 8 ≠ 0`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`). -/
theorem k2_su2_so3_tadpole_five_eighths_and_shift_neg_five_eighths :
    carrierTadpoleScalar so3IsCompactConnectedSimpleLieGroup = 1 ∧
    coverTadpoleScalar (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
        sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = 3 / 8 ∧
    carrierTadpoleScalar so3IsCompactConnectedSimpleLieGroup -
        coverTadpoleScalar (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
          sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = 5 / 8 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
        sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
        sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ≠ 0 :=
  ⟨carrierTadpoleScalar_so3_eq_one.2.2,
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.1,
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.1,
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.2.2.1,
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.2.2.2⟩

/-- **K3:** `ymExpect4D_mul_relBoxCondExpect_eq` and
    `relBox_collar_locality_and_disjoint_prod_diff_le` on `SU2Group`, `cube4 6` at `L = 2`. -/
theorem k3_relBox_markov_tower_and_collar_locality_cube4_six
    (β : ℝ) (z₀ : Site4D (cube4 6))
    (Φ : (Link4D (cube4 6) → SU2Group) → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 6) → SU2Group,
      (∀ e : Link4D (cube4 6), relBoxLinkPred 6 2 z₀ e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (W₁ W₂ : Link4D (cube4 6) → SU2Group)
    (hW : ∀ p : Plaquette4D (cube4 6), relBoxPlaqPred 6 2 z₀ p →
      ∀ i : Fin 4, W₁ (plaqEdgeLink p i) = W₂ (plaqEdgeLink p i)) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 6) Φ =
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 6)
        (relBoxCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 6 2
          z₀ Φ) ∧
    relBoxCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 6 2 z₀
        Φ W₁ =
      relBoxCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 6 2 z₀
        Φ W₂ := by
  let L₂ := su2IsCompactConnectedSimpleLieGroup
  let F₂ := FaithfulGaugeCarrier.ofSimpleLieGroup L₂
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  have htow : ymExpect4D SU2Group L₂.carrier.wilsonPlaq β (cube4 6) Φ =
      ymExpect4D SU2Group L₂.carrier.wilsonPlaq β (cube4 6)
        (relBoxCondExpect SU2Group L₂.carrier.wilsonPlaq β 6 2 z₀ Φ) := by
    have ht := ymExpect4D_mul_relBoxCondExpect_eq SU2Group L₂.carrier.continuous_wilsonPlaq
      β z₀ (L := 2) (G_ext := fun _ ↦ 1) continuous_const hΦ_cont (fun _ _ _ ↦ rfl)
    simpa only [one_mul] using ht
  have honto_inj : Function.Injective (carrierOnto L₂) := fun a b hab ↦
    Subtype.ext (Subtype.ext
      (congrArg (fun x : carrierRange L₂ ↦ (x.1.1 : Matrix (Fin L₂.repDim) (Fin L₂.repDim) ℂ))
        hab))
  have hker_sub : ((carrierOnto L₂).ker : Set SU2Group) ⊆ {1} := fun u hu ↦
    Set.mem_singleton_iff.mpr (honto_inj (MonoidHom.mem_ker.mp hu))
  have hker_cent : (carrierOnto L₂).ker ≤ Subgroup.center SU2Group := fun u hu ↦ by
    rw [Set.mem_singleton_iff.mp (hker_sub hu)]
    exact Subgroup.one_mem _
  let iFin : Fintype (carrierOnto L₂).ker := ((Set.finite_singleton 1).subset hker_sub).fintype
  have hloc := (@relBox_collar_locality_and_disjoint_prod_diff_le SU2Group SU2Group
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L₂ L₂.repDim F₂
    (MonoidHom.id SU2Group) continuous_id Function.surjective_id
    (carrierOnto L₂) (continuous_carrierOnto L₂) (surjective_carrierOnto L₂)
    hker_cent (fun _ ↦ rfl) iFin).1 (s := L₂.carrier.wilsonPlaq)
    β (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 6) z₀ hΦ_loc W₁ W₂ hW
  exact ⟨htow, hloc⟩

/-- **K4:** `hasenfratzOneLoopShift_eq_zero_of_self_pullback` (`= 0` on `SUNGroup 2`) and
    `hasenfratz_schedule_cold_transfer_and_self_zero` on both `SUNGroup 2` (`Δβ_1loop = 0`) and
    `SUNGroup 2 → SONGroup 3` (`Δβ_1loop = -5 / 8`). -/
theorem k4_self_pullback_zero_shift_and_schedule_reindex
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀)
    (hcold_sc₀ : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ (fun _ ↦ 0) m)
        (dyadicConfBase 1 m) ≤ 1 / 80) :
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
        (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
        (carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
        sun2_onto_ker_finite = 0 ∧
    (∃ (_m₁ : ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ),
      2 * oneLoopBetaSlope4D (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤
        β_cross ∧
      (∀ m : ℕ,
        -oneLoopBetaSlope4D (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤
          δβ m) ∧
      Tendsto δβ atTop (𝓝 0)) ∧
    (∃ (m₁' : ℕ) (β_cross' : ℝ) (δβ' : ℕ → ℝ),
      2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_cross' ∧
      (∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ δβ' m) ∧
      Tendsto δβ' atTop (𝓝 0) ∧
      ∀ m : ℕ,
        swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (4 * twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross'
            δβ' m + (-5 / 8))
          (dyadicConfBase (dyadicConfBase 1 m₁') m) ≤ 1 / 80) := by
  have hzero := (hasenfratzOneLoopShift_eq_zero_of_self_pullback
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) (sunFaithfulGaugeCarrier 2 le_rfl)
    (carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    sun2_onto_ker_finite (fun _ ↦ rfl)).2
  have hc₁ : 0 < faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) := by
    unfold faithfulOneLoopSlope
    exact mul_pos (by positivity) (sunFaithfulGaugeCarrier 2 le_rfl).hc_R_pos
  have hsl : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ (0 : ℝ) :=
    fun _ ↦ neg_nonpos.mpr hc₁.le
  obtain ⟨m₁, β_cross, δβ, _, h1, h2, h3, _, _, _⟩ :=
    hasenfratz_schedule_cold_transfer_and_self_zero (sunFaithfulGaugeCarrier 2 le_rfl)
      (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      sun2_onto_ker_finite 1 1 hβ_sc₀ hsl tendsto_const_nhds hcold_sc₀
  obtain ⟨m₁', β_cross', δβ', _, h1', h2', h3', _, _, hcold'⟩ :=
    hasenfratz_schedule_cold_transfer_and_self_zero (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2
      1 1 hβ_sc₀ hsl tendsto_const_nhds hcold_sc₀
  have hrK4 := coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.1
  have hsh :=
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.2.2.1
  refine ⟨hzero, ⟨m₁, β_cross, δβ, h1, h2, h3⟩, ⟨m₁', β_cross', δβ', h1', h2', h3', fun m ↦ ?_⟩⟩
  have hβ_eq :
      4 * twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross' δβ' m +
        (-5 / 8) =
      killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup *
        twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross' δβ' m +
        hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
          sun2ToSO3Carrier_continuous_surjective_finiteKer.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 :=
    (congrArg₂ (· + ·) (congrArg₂ (· * ·) hrK4 rfl) hsh).symm
  have hsd_eq := congrArg
    (fun b ↦ swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq b
      (dyadicConfBase (dyadicConfBase 1 m₁') m)) hβ_eq
  exact hsd_eq.le.trans (hcold' m)

end Aperanton.QuotientHasenfratzAndBridgeDischarge4DProbe
