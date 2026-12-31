/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.ColdWindowMacroscopicTailElimination4D`

- `K1`: unconditional witness of `sixteen_mul_seventeen_twentieths_pow_eighteen_le`,
  `real_exp_half_le_two`, and `SU2Group` `mesoConfCutoff_badTail_eventually_le_one` (`CWMT1`) at
  `C_step = 18`, `C_base = 18`, `M₁ = 1`, `K = id`, `β_sc m = m + 1`.
- `K2`: unconditional `SU2Group` witness on `cube4 8` at `r = 2` of
  `ballCondExpect_eq_regionCondExpect` and `ballCondExpect_plaqCubeCellField_gauge_inv` (`CWMT2`).
- `K3`: unconditional witness of `riccati_mesoShell_step_sum_le` (`CWMT3`) at
  `R = 2`, `N_conf = 4`, `η = 1`, `C_pot = 1`, `β = 2`, `K_st = 4`, and
  `tendsto_sixteen_pow_mul_coldRate_eighteen 18`.
- `K4`: `SU2Group` witness of `CWMT4`
  (`spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only`) binding `ymExpect4D` with zero
  `M_bad` and zero `M_ir` parameters (`12 ≤ M_mgf` only).
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4DProbe

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

private def su2CarrierProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- `K1`: unconditional rate pins and `SU2Group` `M_bad ≤ 1` out to `mesoConfCutoff 18 18 1`
    along `K = id`, `β_sc m = m + 1` (`CWMT1`). -/
theorem probe_k1_meso_rate_and_bad_tail_su2 :
    ((16 : ℝ) * (17 / 20 : ℝ) ^ 18 ≤ 12 / 13 ∧ (12 / 13 : ℝ) < 1) ∧
    Real.exp (1 / 2 : ℝ) ≤ 2 ∧
    (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq ((m : ℝ) + 1)
        (cube4 (twoLoopTorusSide 1 id m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (mesoConfCutoff 18 18 1 m)),
          evenCollarBandGoodEvent4D su2CarrierProbe 1
            (twoLoopTorusSide 1 id m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp (((1 : ℝ)⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq
                  ((m : ℝ) + 1) (twoLoopTorusSide 1 id m) R 0
                  (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U -
                fieldMean su2CarrierProbe.wilsonPlaq ((m : ℝ) + 1)
                  (cube4 (twoLoopTorusSide 1 id m))
                  (plaqCubeCellField su2CarrierProbe.wilsonPlaq)|))) ≤ 1) := by
  have hβ : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ⟨sixteen_mul_seventeen_twentieths_pow_eighteen_le, real_exp_half_le_two,
    mesoConfCutoff_badTail_eventually_le_one su2CarrierProbe zero_lt_one zero_lt_one 18 18
      (M₁ := 1) (Eventually.of_forall fun _ ↦ le_rfl) hβ⟩

/-- `K2`: unconditional `SU2Group` witness on `cube4 8` at `r = 2` of
    `ballCondExpect = regionCondExpect (ballLinkPred 8 2 0)` and 4D gauge invariance (`CWMT2`). -/
theorem probe_k2_ball_region_eq_and_gauge_inv_su2 (β : ℝ)
    (γ : Site4D (cube4 8) → SU2Group) (W : Link4D (cube4 8) → SU2Group) :
    ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
        (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) W =
      regionCondExpect SU2Group su2CarrierProbe.wilsonPlaq β (ballLinkPred 8 2 0)
        (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) W ∧
    ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
        (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) (gaugeTransform4D γ W) =
      ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
        (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) W :=
  ⟨ballCondExpect_eq_regionCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 2 0
      (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) W,
    ballCondExpect_plaqCubeCellField_gauge_inv SU2Group
      (continuous_charPlaq SU2Group su2CarrierProbe.rep)
      (charPlaq_conj SU2Group su2CarrierProbe.rep) β 2 0 0 γ W⟩

/-- `K3`: unconditional witness of `riccati_mesoShell_step_sum_le` and
    `tendsto_sixteen_pow_mul_coldRate_eighteen` (`CWMT1`, `CWMT3`). -/
theorem probe_k3_riccati_meso_sum_and_tendsto :
    ∑ j ∈ (Finset.range 4).filter (fun j ↦ 4 ≤ 2 ^ j * 2),
        (1 : ℝ) * (2 : ℝ) ^ 8 / ((2 : ℝ) * ((2 ^ j * 2 : ℕ) : ℝ) ^ 8) ≤
      (256 / 255 : ℝ) * 1 * (1 : ℝ) ^ 8 / 2 ∧
    Tendsto (fun m : ℕ ↦
      (16 : ℝ) ^ m * ((17 / 20 : ℝ) ^ (18 * m + 18) + (17 / 20 : ℝ) ^ (2 ^ m)))
      atTop (𝓝 0) :=
  ⟨riccati_mesoShell_step_sum_le (R := 2) (N_conf := 4) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4,
    tendsto_sixteen_pow_mul_coldRate_eighteen 18⟩

/-- `K4`: `SU2Group` witness of `CWMT4`
    (`spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only`) producing `1 ≤ A_su2` together
    with the `M_bad`-free, `M_ir`-free (`12 ≤ M_mgf`) bridge. -/
theorem probe_k4_cwmt4_su2 :
    ∃ A_su2 : ℝ, 1 ≤ A_su2 ∧
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, (∀ᶠ m : ℕ in atTop, m ≤ K m) →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        ColdCollarCondExpectDecayHyp su2CarrierProbe M₁ K β_sc 1 →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          su2CarrierProbe.c_R * 1 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β_sc m <
            4 * A_su2 * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing 1 M₁ m ≤ (1 : ℝ) / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ U, V (2 ^ dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m) * R) U ≤ 1 / 4) ∧
            (∀ r : ℕ, R ≤ r → r < mesoConfCutoff 18 18 M₁ m →
              ∀ {t : ℝ}, |t| * (su2CarrierProbe.c_R * 1) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D su2CarrierProbe 1 (twoLoopTorusSide M₁ K m) r,
                ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement SU2Group su2CarrierProbe.wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((su2CarrierProbe.c_R * 1) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W))) →
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing 1 M₁ m ≤ (1 : ℝ) / 16 →
          ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D su2CarrierProbe 1
              (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((su2CarrierProbe.c_R * 1)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred SU2Group su2CarrierProbe.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField su2CarrierProbe.wilsonPlaq) 0 U|))) ≤ 12 := by
  obtain ⟨A_G, hAG, hmain⟩ :=
    spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only su2IsCompactConnectedSimpleLieGroup
  refine ⟨A_G, hAG, fun {M₁} _ {K} hK {β_sc} hβ hdec hric ↦ ?_⟩
  exact (hmain su2CarrierProbe rfl zero_lt_one le_rfl (le_refl (12 : ℝ)) zero_lt_one le_rfl
    zero_lt_one zero_lt_one hK hβ hdec hric).1

end

end Aperanton.ColdWindowMacroscopicTailElimination4DProbe
