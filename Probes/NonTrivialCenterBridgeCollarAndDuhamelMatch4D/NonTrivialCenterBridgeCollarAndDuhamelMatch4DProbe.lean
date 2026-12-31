/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

/-!
# Probe & Compiled Countermodels for `NonTrivialCenterBridgeCollarAndDuhamelMatch4D`
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

noncomputable section

theorem k1_all_ten_quotient_families_and_superAlpha :
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦ isQuotientTag20 t = true)).card = 10 ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.psp 1 le_rfl).tag = true ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.suQuot 2 3 (by decide) (by decide)
      (by decide)).tag = true ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.soOdd 2 le_rfl).tag = true ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.ssDeven 2 le_rfl).tag = true ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.psoDeven 2 le_rfl).tag = true ∧
    isQuotientTag20 CompactSimpleGaugeFamily.e6Ad.tag = true ∧
    isQuotientTag20 CompactSimpleGaugeFamily.e7Ad.tag = true ∧
    (∀ q : ℕ, Tendsto (fun m : ℕ ↦
        ((2 : ℝ)⁻¹ ^ m) ^ (-(q : ℤ)) *
          Real.exp (-(superAlphaSchedule 1 (fun k ↦ (2 : ℝ)⁻¹ ^ k) m * (1 / 2))))
      atTop (𝓝 0)) := by
  have hc := card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two
  have hs := superAlphaSchedule_beats_all_freeAlpha_and_poly one_pos
    (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) (fun _ ↦ by positivity)
  exact ⟨hc.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.2.2⟩

theorem k2_su2_so3_quartic_defect_and_amplitude_foil :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    killingAmplitudeRatio F₂ L₃ = 32 / 3 ∧
    (∀ (a_lat : ℕ → ℝ) (m : ℕ) (β_sc : ℝ) (x : Site4D (cube4 4))
      (U : Link4D (cube4 4) → SUNGroup 2),
      let Z_G := canonicalCubeScale (killingRatio L₃) a_lat m
      let Z_sc := killingAmplitudeRatio F₂ L₃ * canonicalCubeScale F₂.c_R a_lat m
      let s_pull := L₃.carrier.wilsonPlaq ∘ sun2ToSO3Group
      aff Z_G (fieldMean F₂.wilsonPlaq β_sc (cube4 4) (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull) x U -
        faithfulRescaledCubeField F₂ Z_sc β_sc (cube4 4) x U =
      cubeQuarticDefectField F₂ L₃ sun2ToSO3Group (a_lat m) x U -
        fieldMean F₂.wilsonPlaq β_sc (cube4 4)
          (cubeQuarticDefectField F₂ L₃ sun2ToSO3Group (a_lat m))) := by
  intro F₂ L₃
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hc := cubeQuarticDefectField_centering_and_quartic_bound F₂ L₃
    sun2ToSO3Group hpG.1 sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 hpG.2.2
  exact ⟨su2_so3_wrong_amplitudeRatio_quadratic_noncancel_foil.1,
    fun a_lat m β_sc x U ↦ hc.2.1 a_lat m β_sc x U⟩

/-- Kernel-compiled countermodels refuting all four forged controls:
    1. `F = .suSC 1 le_rfl` (`SU(2)`) satisfies `1 ≤ F.pi1Order` yet `SimplyConnectedSpace
       (SUNGroup 2)` holds and `Nat.card (MonoidHom.id (SUNGroup 2)).ker = 1 < 2`;
    2. At `α = 0` (`α ≤ 0`), `sheetTamedCoverPlaq` on `SU(2) → SO(3)` differs from `s_pull` by the
       constant `-β⁻¹ * log 2`, so `ymExpect4D ... (relBoxCondProbLF ... 1 1 β 4 2 0) ≥ 1 / 2` for
       every `0 < β` (`QSIB1a`), never decaying to `0`;
    3. Replacing `(d + 1) ^ 6` by `(d + 1) ^ 4` yields the divergent shell series
       `¬ Summable (fun d : ℕ ↦ (2 * d + 1)^4 / (d + 1)^4)`;
    4. Replacing `killingCouplingRatio F₂ L₃ = 4` by `1` on `SU(2) → SO(3)` leaves the non-zero
       quadratic Lie residual `-(3 / 2) * frobNorm X.1 ^ 2 ≠ 0` on every `X.1 ≠ 0`. -/
theorem k3_compiled_countermodels_for_all_four_controls :
    (1 ≤ (CompactSimpleGaugeFamily.suSC 1 le_rfl).pi1Order ∧
      SimplyConnectedSpace (SUNGroup 2) ∧
      ¬ (2 ≤ Nat.card (MonoidHom.id (SUNGroup 2)).ker)) ∧
    ((0 : ℝ) ≤ 0 ∧ ∀ {β : ℝ}, 0 < β →
      let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
      let L₃ := so3IsCompactConnectedSimpleLieGroup
      let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
      let _ : Fintype sun2ToSO3Carrier.ker := hpC.2.2.fintype
      let s_tamed0 := sheetTamedCoverPlaq F₂ sun2ToSO3Carrier (matrixPlaq L₃) β 0
      1 / 2 ≤ ymExpect4D (SUNGroup 2) s_tamed0 β (cube4 4)
        (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier 1 1 β 4 2 0)) ∧
    (¬ Summable (fun d : ℕ ↦ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 4)) ∧
    (let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
     let L₃ := so3IsCompactConnectedSimpleLieGroup
     let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
     let Φ := coverLieEquiv F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2
     killingCouplingRatio F₂ L₃ = 4 ∧
     ∀ X : F₂.lieAlg, X.1 ≠ 0 →
       1 * ((1 / 2 : ℝ) * frobNorm X.1 ^ 2) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2 =
         -(3 / 2 : ℝ) * frobNorm X.1 ^ 2 ∧
       1 * ((1 / 2 : ℝ) * frobNorm X.1 ^ 2) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : Subsingleton (MonoidHom.id (SUNGroup 2)).ker :=
      ⟨fun a b ↦ Subtype.ext ((MonoidHom.mem_ker.mp a.2).trans (MonoidHom.mem_ker.mp b.2).symm)⟩
    have hne : Nonempty (MonoidHom.id (SUNGroup 2)).ker := ⟨1⟩
    have hcard1 : Nat.card (MonoidHom.id (SUNGroup 2)).ker = 1 :=
      @Nat.card_unique _ hne hsub
    exact ⟨le_rfl, inferInstance, by rw [hcard1]; decide⟩
  · refine ⟨le_rfl, fun {β} _hβ ↦ ?_⟩
    dsimp only
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    let iFinC : Fintype sun2ToSO3Carrier.ker := hpC.2.2.fintype
    let s_pull : SUNGroup 2 → ℝ := L₃.carrier.wilsonPlaq ∘ sun2ToSO3Group
    let c₀ : ℝ := β⁻¹ * Real.log ((@Fintype.card sun2ToSO3Carrier.ker iFinC : ℝ)⁻¹)
    have hst_eq : @sheetTamedCoverPlaq _ _ _ _ _ 2 F₂ sun2ToSO3Carrier iFinC (matrixPlaq L₃) β 0 =
        fun u ↦ s_pull u + c₀ := by
      funext u
      unfold sheetTamedCoverPlaq sheetWeight
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, one_div]
      congr 1
    -- Constant shift in plaquette action cancels identically between numerator and denominator!
    have hexp_eq : ymExpect4D (SUNGroup 2) (fun u ↦ s_pull u + c₀) β (cube4 4)
          (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier 1 1 β 4 2 0) =
        ymExpect4D (SUNGroup 2) s_pull β (cube4 4)
          (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier 1 1 β 4 2 0) := by
      let C_exp : ℝ := Real.exp (β * ((Fintype.card (Plaquette4D (cube4 4)) : ℝ) * c₀))
      have hC_ne : C_exp ≠ 0 := (Real.exp_pos _).ne'
      have hboltz : ∀ U : Link4D (cube4 4) → SUNGroup 2,
          wilsonBoltzmann4D (fun u ↦ s_pull u + c₀) β U =
            C_exp * wilsonBoltzmann4D s_pull β U := fun U ↦ by
        unfold wilsonBoltzmann4D wilsonAction4D
        dsimp only [C_exp]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, Real.exp_add, mul_comm]
      unfold ymExpect4D wilsonPartition4D
      simp_rw [hboltz, mul_assoc]
      rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hC_ne]
    change 1 / 2 ≤ ymExpect4D (SUNGroup 2)
      (@sheetTamedCoverPlaq _ _ _ _ _ 2 F₂ sun2ToSO3Carrier iFinC (matrixPlaq L₃) β 0) β (cube4 4)
      (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier 1 1 β 4 2 0)
    rw [hst_eq, hexp_eq]
    exact su2_so3_raw_relBoxCondProbLF_ge_half_foil (by decide) (by decide) 0 (by norm_num) 1 β
  · intro hsum
    have ht0 := hsum.tendsto_atTop_zero
    have hge1 : ∀ d : ℕ, (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 4 := fun d ↦ by
      have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ 4 := by positivity
      rw [one_le_div hd_pos]
      have hle : ((d + 1 : ℕ) : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      exact pow_le_pow_left₀ (by positivity) hle 4
    have hlt := ht0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨d, hd⟩ := hlt.exists
    linarith [hge1 d]
  · dsimp only
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    have hso3 := so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3
    have hrK : killingCouplingRatio F₂ L₃ = 4 := by
      unfold killingCouplingRatio; rw [hso3.2.1, hso3.1]; norm_num
    let Φ := coverLieEquiv F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2
    have hΦ_props := coverLieEquiv_exp_and_commutator F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2
    refine ⟨hrK, fun X hX_ne ↦ ?_⟩
    have hsq : frobNorm (Φ X).1 ^ 2 = 4 * frobNorm X.1 ^ 2 := by
      have hm := hΦ_props.2.2 X X
      change F₂.c_R * frobInner X.1 X.1 = killingRatio L₃ * frobInner (Φ X).1 (Φ X).1 at hm
      rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq, hso3.2.1, hso3.1] at hm
      linarith
    have heq : 1 * ((1 / 2 : ℝ) * frobNorm X.1 ^ 2) - (1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2 =
        -(3 / 2 : ℝ) * frobNorm X.1 ^ 2 := by rw [hsq]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hfn_ne : frobNorm X.1 ≠ 0 := fun h0 ↦ hX_ne (frobNorm_eq_zero.mp h0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hfn_ne)

end

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DProbe
