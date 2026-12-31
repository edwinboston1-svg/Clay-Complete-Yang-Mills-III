/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 14.3:

1. `K1` (`k1_duhamel_bool_cov_quarter_and_relBox_collar_card`): concrete check of
   `hasDerivAt_duhamelActionExpect_and_ftc` (constant observable zero covariance vs fair `Bool`
   non-zero covariance `1 / 4 > 0`) and `relBoxCondExpect_sub_eq_intervalIntegral_collarCov` on
   `SU2Group`, `cube4 6`, `L = 2` (`card ≤ 48 * 27 = 1296`).
2. `K2` (`k2_su2_so3_smallField_log_sheetWeight_at_one`): concrete instantiation of
   `log_sheetWeight_smallField_neg_exp_bound` on `su2ToSO3 : SU2Group →* SONGroup 3` at `u = 1`
   (`|su2ToSO3.ker| = 2`, giving `-exp(-α * (δ_Z / 2)) ≤ log(sheetWeight) ≤ 0`).
3. `K3` (`k3_su2_so3_tadpole_cancel_zero_vs_unshifted_foil`): concrete instantiation of
   `feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` (`= 0`) vs
   `su2_so3_unshifted_quarticTadpole_nonzero_foil` (`= -(5 / 16) * frobNorm X.1 ^ 2`) on
   `SU(2) → SO(3)`.
4. `K4` (`k4_sun2_plaqCov_integral_and_unconditional_layer3A_self`): concrete instantiation of
   `ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov` and
   `faithful_pullback_satisfies_layer3A_contract_unconditional` on `SUNGroup 2`.

Controls `Forged1`–`Forged4` bend one hypothesis each of `QDBD2b`, `QDBD2a`, `QDBD3a`, and `QDBD4b`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

private noncomputable def fairBoolMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

private instance instIsProbFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  unfold fairBoolMeasure
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  unfold fairBoolMeasure
  have h1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac true) :=
    (integrable_dirac (f := f) (a := true) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac false) :=
    (integrable_dirac (f := f) (a := false) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    smul_eq_mul]

/-- **K1:** Constant-observable zero covariance vs `Bool` covariance `1 / 4 > 0` in
    `hasDerivAt_duhamelActionExpect_and_ftc`, paired with
    `relBoxCondExpect_sub_eq_intervalIntegral_collarCov` on `SU2Group`, `cube4 6`, `L = 2`. -/
theorem k1_duhamel_bool_cov_quarter_and_relBox_collar_card
    (β : ℝ) (z₀ : Site4D (cube4 6))
    (Φ : (Link4D (cube4 6) → SU2Group) → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 6) → SU2Group,
      (∀ e : Link4D (cube4 6), relBoxLinkPred 6 2 z₀ e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (W₀ W₁ : Link4D (cube4 6) → SU2Group) :
    let A₀ : Bool → ℝ := fun _ ↦ 0
    let A₁ : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Ψ_id : Bool → ℝ := fun b ↦ if b then 1 else 0
    let L₂ := su2IsCompactConnectedSimpleLieGroup
    duhamelActionCov fairBoolMeasure A₀ A₁ (fun _ ↦ (7 : ℝ)) 0 = 0 ∧
    duhamelActionCov fairBoolMeasure A₀ A₁ Ψ_id 0 = 1 / 4 ∧
    (0 : ℝ) < duhamelActionCov fairBoolMeasure A₀ A₁ Ψ_id 0 ∧
    (by classical exact
      (Finset.univ.filter (relBoxCollarPlaqPred 6 2 z₀)).card ≤ 1296) ∧
    relBoxCondExpect SU2Group L₂.carrier.wilsonPlaq β 6 2 z₀ Φ W₁ -
      relBoxCondExpect SU2Group L₂.carrier.wilsonPlaq β 6 2 z₀ Φ W₀ =
      ∫ t in (0 : ℝ)..1,
        relBoxDuhamelCollarCov SU2Group L₂.carrier.wilsonPlaq β 6 2 z₀ Φ W₀ W₁ t := by
  intro A₀ A₁ Ψ_id L₂
  have hA₁_b : ∀ b : Bool, |A₁ b| ≤ 1 := fun b ↦ by cases b <;> norm_num [A₁]
  have hftc0 := hasDerivAt_duhamelActionExpect_and_ftc fairBoolMeasure
    (aestronglyMeasurable_const : AEStronglyMeasurable A₀ fairBoolMeasure)
    (measurable_of_finite A₁).aestronglyMeasurable
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Bool ↦ (0 : ℝ)) fairBoolMeasure)
    (B₀ := 0) (B₁ := 1) (B_Ψ := 0)
    (fun _ ↦ by norm_num) hA₁_b (fun _ ↦ by simp)
  have hconst0 : duhamelActionCov fairBoolMeasure A₀ A₁ (fun _ ↦ (7 : ℝ)) 0 = 0 := by
    have hsh := hftc0.2.2.2.1 7 0
    simp only [zero_add] at hsh
    rw [hsh]
    unfold duhamelActionCov duhamelActionCovPair duhamelActionExpect
    simp
  have hcov_q : duhamelActionCov fairBoolMeasure A₀ A₁ Ψ_id 0 = 1 / 4 := by
    unfold duhamelActionCov duhamelActionCovPair duhamelActionExpect duhamelActionPartition
    simp only [sub_zero, one_mul, zero_mul, add_zero, A₀, Real.exp_zero]
    simp_rw [integral_fairBoolMeasure]
    norm_num [A₁, Ψ_id]
  have hcol := relBoxCondExpect_sub_eq_intervalIntegral_collarCov SU2Group
    L₂.carrier.continuous_wilsonPlaq β (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 6) z₀
    hΦ_cont hΦ_loc W₀ W₁
  refine ⟨hconst0, hcov_q, by rw [hcov_q]; norm_num, ?_, hcol.2⟩
  exact hcol.1.1.trans (by norm_num)

private noncomputable instance instFintypeKerSu2ToSO3Probe :
    Fintype su2ToSO3.ker := by
  have hfin : (su2ToSO3.ker : Set SU2Group).Finite := by
    rw [su2ToSO3_ker_eq_center]
    exact su2IsCompactConnectedSimpleLieGroup.hCenter_finite
  exact hfin.fintype

private noncomputable def su2FaithfulProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- **K2:** `log_sheetWeight_smallField_neg_exp_bound` on `su2ToSO3 : SU2Group →* SONGroup 3` at
    `u = 1` (`|su2ToSO3.ker| = 2`, giving `-exp(-α * (δ_Z / 2)) ≤ log(sheetWeight) ≤ 0`). -/
theorem k2_su2_so3_smallField_log_sheetWeight_at_one
    {α : ℝ} (hα : 0 ≤ α) :
    0 < centralKernelPlaqGap su2FaithfulProbe su2ToSO3 ∧
    -Real.exp (-(α * (centralKernelPlaqGap su2FaithfulProbe su2ToSO3 / 2))) ≤
      Real.log (sheetWeight su2FaithfulProbe su2ToSO3 α 1) ∧
    Real.log (sheetWeight su2FaithfulProbe su2ToSO3 α 1) ≤ 0 := by
  have hbd := log_sheetWeight_smallField_neg_exp_bound su2FaithfulProbe su2ToSO3
  have hδZ_pos : 0 < centralKernelPlaqGap su2FaithfulProbe su2ToSO3 := hbd.1
  have h1_plaq : su2FaithfulProbe.wilsonPlaq 1 = 2 :=
    (faithful_wilsonPlaq_laws su2FaithfulProbe).2.2.2.2.1
  have hsf : (2 : ℝ) - su2FaithfulProbe.wilsonPlaq 1 ≤
      centralKernelPlaqGap su2FaithfulProbe su2ToSO3 / 4 := by
    rw [h1_plaq, sub_self]
    positivity
  have hpair := hbd.2.1 hα 1 hsf
  have hcard2 : Fintype.card su2ToSO3.ker = 2 := by
    rw [← Nat.card_eq_fintype_card, su2ToSO3_ker_eq_center,
      su2IsCompactConnectedSimpleLieGroup.hCenter_card]
    rfl
  have hlo := hpair.1
  rw [hcard2] at hlo
  norm_num at hlo
  exact ⟨hδZ_pos, hlo, hpair.2⟩

/-- **K3:** `feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` (`= 0`) vs
    `su2_so3_unshifted_quarticTadpole_nonzero_foil` (`= -(5 / 16) * frobNorm X.1 ^ 2`) on
    `SU(2) → SO(3)`. -/
theorem k3_su2_so3_tadpole_cancel_zero_vs_unshifted_foil
    {β_G : ℝ} (hβ : 0 < β_G) (X : (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) :
    ((1 / 2 : ℝ) *
        hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
          sun2ToSO3Carrier_continuous_surjective_finiteKer.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 *
        frobNorm X.1 ^ 2 -
      (β_G / 24) * (1 / (2 * β_G)) *
        (∑ i : Fin (lieDim so3IsCompactConnectedSimpleLieGroup),
          (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                so3IsCompactConnectedSimpleLieGroup *
              (Matrix.trace (quarticTadpoleCross X.1
                (((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                    so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2).symm
                  (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i)).1))).re -
            (Matrix.trace (quarticTadpoleCross
              ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                  so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 X)).1
              (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1)).re)) = 0) ∧
    (((β_G / 24) * (1 / (2 * β_G)) *
        (∑ i : Fin (lieDim so3IsCompactConnectedSimpleLieGroup),
          (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                so3IsCompactConnectedSimpleLieGroup *
              (Matrix.trace (quarticTadpoleCross X.1
                (((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                    so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2).symm
                  (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i)).1))).re -
            (Matrix.trace (quarticTadpoleCross
              ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                  so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 X)).1
              (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1)).re))) =
      -(5 / 16 : ℝ) * frobNorm X.1 ^ 2) :=
  ⟨feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 hβ X,
    (su2_so3_unshifted_quarticTadpole_nonzero_foil hβ).2.1 X⟩

private lemma sun2_onto_ker_fin_probe :
    ((carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)).ker :
      Set (SUNGroup 2)).Finite :=
  (Set.finite_singleton (1 : SUNGroup 2)).subset fun _u hu ↦
    Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext
      (congrArg (fun x : carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) ↦
        (x.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
        (MonoidHom.mem_ker.mp hu))))

private noncomputable instance instFintypeKerSun2IdProbe :
    Fintype (MonoidHom.id (SUNGroup 2)).ker :=
  ((Set.finite_singleton (1 : SUNGroup 2)).subset
    (fun _ hu ↦ Set.mem_singleton_iff.mpr hu)).fintype

/-- **K4:** `ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov` and
    `faithful_pullback_satisfies_layer3A_contract_unconditional` on `SUNGroup 2`. -/
theorem k4_sun2_plaqCov_integral_and_unconditional_layer3A_self
    (β_G α β_sc : ℝ)
    (Ψ : (Link4D (cube4 4) → SUNGroup 2) → ℝ) (hΨ_cont : Continuous Ψ) :
    (ymExpect4D (SUNGroup 2)
        (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl)
          (MonoidHom.id (SUNGroup 2))
          (sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_G α)
        β_G (cube4 4) Ψ -
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_sc (cube4 4) Ψ =
      ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 4),
        duhamelActionCovPair (linkHaar4D (SUNGroup 2) (cube4 4))
          (wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_sc)
          (wilsonAction4D (sheetTamedCoverPlaq (sunFaithfulGaugeCarrier 2 le_rfl)
            (MonoidHom.id (SUNGroup 2))
            (sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_G α) β_G)
          Ψ
          (fun U ↦ bridgeIIPlaqActionDiff (sunFaithfulGaugeCarrier 2 le_rfl)
            (MonoidHom.id (SUNGroup 2))
            (sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_G α β_sc
            (plaquetteHolonomy4D U p)) t) ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
      sun2_onto_ker_fin_probe = 0 := by
  have hplaq := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    (sunFaithfulGaugeCarrier 2 le_rfl)
    (MonoidHom.id (SUNGroup 2))
    ((sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.continuous_wilsonPlaq.comp
      continuous_id)
    β_G α β_sc (M := 4) hΨ_cont
  have hcR : (sunFaithfulGaugeCarrier 2 le_rfl).c_R =
      killingRatio (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) := rfl
  have huncond := faithful_pullback_satisfies_layer3A_contract_unconditional
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) (sunFaithfulGaugeCarrier 2 le_rfl)
    (MonoidHom.id (SUNGroup 2))
    (carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    continuous_id Function.surjective_id
    (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
    sun2_onto_ker_fin_probe (fun _ ↦ rfl) (fun _ ↦ rfl) hcR
  exact ⟨hplaq, huncond.1⟩

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DProbe
