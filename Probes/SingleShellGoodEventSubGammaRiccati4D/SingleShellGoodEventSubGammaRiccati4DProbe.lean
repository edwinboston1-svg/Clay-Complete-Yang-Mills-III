/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K5`) for `Aperanton.SingleShellGoodEventSubGammaRiccati4D`

- `K1`: unconditional `SU2Group` witness on `cube4 8` at `r = 2` of
  `isProbabilityMeasure_ballCondGibbsMeasure`, `integral_ballCondGibbsMeasure_eq_ballCondExpect`,
  `ballCondExpect_mul_sq_le`, and `continuous_coleHopfRiccatiStep` (`SSGR1`).
- `K2`: unconditional `SU2Group` witness on `cube4 8` at `r = 1` of
  `ballCondExpect_exp_abs_increment_le_of_ball_ref` (`SSGR2b`).
- `K3`: unconditional `SU2Group` witness of `herbst_hubbard_stratonovich_multi_sq_mgf_le` (`SSGR3a`)
  at `M = 2` on `ballCondGibbsMeasure SU2Group ... 8 2 0 W` (`σ_max = 1`, `lam = 1 / 12`,
  yielding `≤ 2`).
- `K4`: unconditional `SU2Group` witness on `cube4 16` at `r = 1` of `SSGR5a` (`§9AU` bidirectional
  equivalence `evenCollarBandGoodEvent4D_v0_iff_forall_exterior`) and `SSGR5b₁`
  (`thinOuterCollarSublevelEvent_open_exterior_and_active`).
- `K5`: `SU2Group` witness of `SSGR6c`
  (`spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost`)
  binding `ymExpect4D` with `M_bad = 0` and integrated `ymExpect4D (exp (2 * V_top)) ≤ 2` (`12 ≤
  M_mgf`).
-/

set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4DProbe

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

noncomputable section

private def su2CarrierProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- `K1`: unconditional `SU2Group` witness on `cube4 8` at `r = 2` of `SSGR1`
    (`ballCondGibbsMeasure`, integral identity, Cauchy–Schwarz, and `coleHopfRiccatiStep`
    continuity). -/
theorem probe_k1_gibbs_cs_colehopf_su2 (β : ℝ) (W : Link4D (cube4 8) → SU2Group) :
    IsProbabilityMeasure
      (ballCondGibbsMeasure SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0 W) ∧
    (∫ u_in, plaqCubeCellField su2CarrierProbe.wilsonPlaq 0
        (patchBallLinks 8 2 0 u_in W)
        ∂(ballCondGibbsMeasure SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0 W)) =
      ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
        (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) W ∧
    (ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
        (fun U ↦ plaqCubeCellField su2CarrierProbe.wilsonPlaq 0 U * (1 : ℝ)) W) ^ 2 ≤
      ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
          (fun U ↦ (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0 U) ^ 2) W *
        ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
          (fun _ ↦ (1 : ℝ) ^ 2) W ∧
    Continuous (coleHopfRiccatiStep SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0
      (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0)
      (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0)) := by
  have hs := continuous_charPlaq SU2Group su2CarrierProbe.rep
  have hψ := continuous_plaqCubeCellField hs (0 : Site4D (cube4 8))
  exact ⟨isProbabilityMeasure_ballCondGibbsMeasure SU2Group hs β 8 2 0 W,
    integral_ballCondGibbsMeasure_eq_ballCondExpect SU2Group hs β 8 2 0 _ W,
    ballCondExpect_mul_sq_le SU2Group hs β 0 hψ continuous_const W,
    continuous_coleHopfRiccatiStep SU2Group hs β 8 2 0 hψ hψ⟩

/-- `K2`: unconditional `SU2Group` witness on `cube4 8` at `r = 1` of `SSGR2b`
    (`ballCondExpect_exp_abs_increment_le_of_ball_ref`). -/
theorem probe_k2_ref_subtracted_increment_su2 (β c_ref : ℝ)
    (W : Link4D (cube4 8) → SU2Group) :
    ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 (2 * 1) 0
        (fun U ↦ Real.exp ((1 : ℝ) *
          |ballIncrement SU2Group su2CarrierProbe.wilsonPlaq β 8 1 (2 * 1) 0
            (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U|)) W ≤
      (ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 (2 * 1) 0
        (fun U ↦ Real.exp ((1 : ℝ) *
          |ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 8 1 0
            (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U - c_ref|)) W) ^ 2 := by
  have hs := continuous_charPlaq SU2Group su2CarrierProbe.rep
  exact ballCondExpect_exp_abs_increment_le_of_ball_ref SU2Group hs β (r := 1) 0
    (continuous_plaqCubeCellField hs 0) c_ref zero_le_one W

/-- `K3`: unconditional `SU2Group` witness of `SSGR3a`
    (`herbst_hubbard_stratonovich_multi_sq_mgf_le`) at `M = 2`, `σ_max = 1`, `lam = 1 / 12`
    (`2 * (2 + 1) * (1 / 12) = 1 / 2`, dimension-free ceiling `2`). -/
theorem probe_k3_multi_sq_mgf_su2 (β : ℝ) (W : Link4D (cube4 8) → SU2Group) :
    ∫ _u_in, Real.exp ((1 / 12 : ℝ) * ∑ _j : Fin 2, ((0 : ℝ)) ^ 2)
        ∂(ballCondGibbsMeasure SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0 W) ≤ 2 := by
  have hs := continuous_charPlaq SU2Group su2CarrierProbe.rep
  let μ_f := ballCondGibbsMeasure SU2Group su2CarrierProbe.wilsonPlaq β 8 2 0 W
  have : IsProbabilityMeasure μ_f :=
    isProbabilityMeasure_ballCondGibbsMeasure SU2Group hs β 8 2 0 W
  refine (herbst_hubbard_stratonovich_multi_sq_mgf_le μ_f
    (fun (_ : Fin 2) _ ↦ (0 : ℝ)) (fun _ ↦ aestronglyMeasurable_const)
    (B_comp := 0) (σ_max := 1) (lam := 1 / 12) zero_lt_one (by norm_num) (by norm_num)
    (fun _ _ ↦ by simp) (fun s ↦ ?_)).2.2.2 (by norm_num)
  simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, integral_const, probReal_univ,
    one_smul]
  exact Real.one_le_exp (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- `K4`: unconditional `SU2Group` witness on `cube4 16` at `r = 1` of `SSGR5a` (`§9AU`
    `evenCollarBandGoodEvent4D_v0_iff_forall_exterior`). -/
theorem probe_k4_9au_band_v0_equivalence_su2 (β B : ℝ) (g : ℝ → ℝ) :
    (∀ W ∈ evenCollarBandGoodEvent4D su2CarrierProbe 1 16 1,
      ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 16 (2 * 1) 0
        (fun V ↦ g (ballIncrement SU2Group su2CarrierProbe.wilsonPlaq β 16 1 (2 * 1) 0
          (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) V)) W ≤ B) ↔
    (∀ W : Link4D (cube4 16) → SU2Group,
      ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq β 16 (2 * 1) 0
        (fun V ↦ g (ballIncrement SU2Group su2CarrierProbe.wilsonPlaq β 16 1 (2 * 1) 0
          (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) V)) W ≤ B) :=
  evenCollarBandGoodEvent4D_v0_iff_forall_exterior su2CarrierProbe zero_lt_one β
    (le_refl 1) (by decide : 8 * 1 + 8 ≤ 16) g B

/-- `K5`: `SU2Group` witness of `SSGR6c`
    (`spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost`) binding `ymExpect4D` with
    `M_bad = 0` and integrated `ymExpect4D (exp (2 * V_top)) ≤ 2` (`12 ≤ M_mgf`). -/
theorem probe_k5_ssgr6_colehopf_su2 :
    ∃ A_su2 : ℝ, 1 ≤ A_su2 ∧
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, (∀ᶠ m : ℕ in atTop, m ≤ K m) →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        ColdCollarCondExpectDecayHyp su2CarrierProbe M₁ K β_sc 1 →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          su2CarrierProbe.c_R * 1 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β_sc m <
            4 * A_su2 * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing 1 M₁ m ≤ (1 : ℝ) / 16 →
          ∃ Φ_cost : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) → ℝ,
            (∀ r : ℕ, Continuous (Φ_cost r)) ∧
            (ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ Real.exp (2 * coleHopfRiccatiDyadicChain SU2Group
                su2CarrierProbe.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0 Φ_cost
                (dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m)) U)) ≤ 2) ∧
            (∀ j < dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m),
              ∀ {t : ℝ}, |t| * (su2CarrierProbe.c_R * 1) ≤ ((2 ^ j * R : ℕ) : ℝ) ^ 4 →
              ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group,
                ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) (2 * (2 ^ j * R)) 0
                  (fun U ↦ Real.exp ((2 * t) * ballIncrement SU2Group su2CarrierProbe.wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) (2 ^ j * R) (2 * (2 ^ j * R)) 0
                    (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U)) W ≤
                Real.exp (((su2CarrierProbe.c_R * 1) / ((2 ^ j * R : ℕ) : ℝ) ^ 4) ^ 2 * t ^ 2 +
                  2 * Φ_cost (2 ^ j * R) W))) →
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
    spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost su2IsCompactConnectedSimpleLieGroup
  refine ⟨A_G, hAG, fun {M₁} _ {K} hK {β_sc} hβ hdec hch ↦ ?_⟩
  exact (hmain su2CarrierProbe rfl (ℓ_conf := 1) (C_ann₀ := 1) (M_mgf := 12) (δ_uv := 1)
    (ε₀ := 1) (C_cl := 1) zero_lt_one le_rfl le_rfl zero_lt_one le_rfl zero_lt_one
    hK hβ hdec hch).1

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4DProbe
