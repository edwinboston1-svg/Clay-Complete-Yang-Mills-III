/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Positive Probe & Countermodel Suite for `Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`

Exercises `FOSC1`–`FOSC4` on concrete `SUNGroup 2` (`su2F := sunFaithfulGaugeCarrier 2`) and
compiles explicit `SUNGroup 2` countermodels refuting the four relaxed hypotheses in
`Forged1`–`Forged4`.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 (by decide)

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

/-- Positive Probe 1 (`FOSC1a` on `SUNGroup 2`, `cube4 4`, `β = 2`, `ε = 1 / 2`):
    verifies open/closed/measurable structure, vacuum membership, `gaugeTransform4D` invariance,
    and both `carrierRateConst 2` and sharp `8 * finrank ℝ su2F.lieAlg` tail bounds. -/
theorem probe_fosc1a_su2_open_gaugeInv_and_tail_cube4 :
    IsOpen (globalPlaqSmallFieldEvent su2F (1 / 2) 4) ∧
    IsClosed (globalPlaqSmallFieldEvent su2F (1 / 2) 4)ᶜ ∧
    MeasurableSet (globalPlaqSmallFieldEvent su2F (1 / 2) 4) ∧
    ((fun _ : Link4D (cube4 4) ↦ (1 : SUNGroup 2)) ∈
      globalPlaqSmallFieldEvent su2F (1 / 2) 4) ∧
    (∀ (g : Site4D (cube4 4) → SUNGroup 2) (U : Link4D (cube4 4) → SUNGroup 2),
      gaugeTransform4D g U ∈ globalPlaqSmallFieldEvent su2F (1 / 2) 4 ↔
        U ∈ globalPlaqSmallFieldEvent su2F (1 / 2) 4) ∧
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F (1 / 2) 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤
      6 * (4 : ℝ) ^ 4 * carrierRateConst 2 * (2 : ℝ) ^ (16 * 2 ^ 2) *
        Real.exp (-((2 : ℝ) * (1 / 2))) ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
          (Set.indicator (globalPlaqSmallFieldEvent su2F (1 / 2) 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        6 * (4 : ℝ) ^ 4 * C_rate * (2 : ℝ) ^ (8 * Module.finrank ℝ su2F.lieAlg) *
          Real.exp (-((2 : ℝ) * (1 / 2)))) := by
  have h1 := globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox su2F
  have htop := h1.1 (1 / 2) 4
  have htail := (h1.2.1 (M := 4) (n := 2) rfl (by norm_num : (1 : ℝ) ≤ 2) (1 / 2)).1
  obtain ⟨C_rate, hCr, hsharp⟩ := h1.2.2
  exact ⟨htop.1, htop.2.1, htop.2.2.1, htop.2.2.2.2.1 (by norm_num), htop.2.2.2.2.2,
    htail, ⟨C_rate, hCr, hsharp (M := 4) (n := 2) rfl (by norm_num : (1 : ℝ) ≤ 2) (1 / 2)⟩⟩

/-- Positive Probe 2 (`FOSC1b` & `FOSC1c` on `SUNGroup 2`, `p_pow = 2`):
    verifies `β^2`-weighted super-polynomial `1 / √β` and constant-`ε₀` truncation convergence on
    `cube4 4` along `β_seq s = (s : ℝ) + 2`. -/
theorem probe_fosc1bc_su2_truncation_and_superpoly :
    Tendsto
      (fun s : ℕ ↦ ((s : ℝ) + 2) ^ 2 *
        |siteCorr su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4) 1
            (centred su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
              (plaqCubeCellField su2F.wilsonPlaq)) 2 0 -
          smallFieldCondSiteCorr (SUNGroup 2) su2F (1 / Real.sqrt ((s : ℝ) + 2))
            ((s : ℝ) + 2) 4 1
            (centred su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
              (plaqCubeCellField su2F.wilsonPlaq)) 2 0|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ ((s : ℝ) + 2) ^ 2 *
        |siteCorr su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4) 1
            (centred su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
              (plaqCubeCellField su2F.wilsonPlaq)) 4 0 -
          smallFieldCondSiteCorr (SUNGroup 2) su2F (1 / 2)
            ((s : ℝ) + 2) 4 1
            (centred su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
              (plaqCubeCellField su2F.wilsonPlaq)) 4 0|)
      atTop (𝓝 0) := by
  have hβ_top : Tendsto (fun s : ℕ ↦ (s : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpoly : ∀ᶠ s : ℕ in atTop, ((4 : ℕ) : ℝ) ≤ 4 * ((s : ℝ) + 2) ^ 0 :=
    Eventually.of_forall fun _ ↦ by norm_num
  have hsq := superpoly_tendsto_zero_smallField_truncation_sqrtInv su2F
    (fun s ↦ (s : ℝ) + 2) (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ rfl)
    (by norm_num : (0 : ℝ) < 4) 0 hpoly hβ_top 2 (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0)
  have hc := superpoly_tendsto_zero_smallField_truncation_constEps su2F
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun s ↦ (s : ℝ) + 2) (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ rfl)
    (by norm_num : (0 : ℝ) < 4) 0 hpoly hβ_top 2 (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0)
  exact ⟨hsq.2.1, hc.2.2.1⟩

/-- Positive Probe 3 (`FOSC2` on `SUNGroup 2`, `M₁ = 2`, `q_uv = 1`):
    verifies `fixedOctaveSide 2 1 = 32` and unconditional uniform `r^8 (log(1/r))^2` small-field
    truncation along `movingOctaveSel`. -/
theorem probe_fosc2_su2_fixedOctave_uniform :
    fixedOctaveSide 2 1 = 32 ∧
    ∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
        ymExpect4D (SUNGroup 2) su2F.wilsonPlaq
          (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
            (movingOctaveSel 1 2 1 r))
          (cube4 (fixedOctaveSide 2 1))
          (Set.indicator
            (globalPlaqSmallFieldEvent su2F
              (1 / Real.sqrt
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                  (movingOctaveSel 1 2 1 r)))
              (fixedOctaveSide 2 1))ᶜ
            (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 := by
  have _hcR : 0 < su2F.c_R := su2F.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope su2F := by unfold faithfulOneLoopSlope; positivity
  obtain ⟨r_tr, hr_pos, htr⟩ := fixedOctave_rescaled_smallField_truncation_uniform su2F
    one_pos (M₁ := 2) 1 le_rfl (δβ := fun _ ↦ 0) (le_rfl : (0 : ℝ) ≤ 0)
    (fun _ ↦ by linarith [hc₁]) (fun _ ↦ by simp) 1 one_pos
  exact ⟨by decide, ⟨r_tr, hr_pos, fun r hr1 hr2 ↦ (htr r hr1 hr2).1⟩⟩

/-- Positive Probe 4 (`FOSC3b` on `SUNGroup 2`):
    exercises `fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace` together with
    `deepUVReflPairTest4D` and `deepUVBumpLatVar4D`. -/
theorem probe_fosc3_su2_master_weld
    (hsmallField_laplace : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr (SUNGroup 2) su2F
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                    (movingOctaveSel 1 2 q_uv r)))
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                  (movingOctaveSel 1 2 q_uv r))
                (fixedOctaveSide 2 q_uv)
                (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                (faithfulRescaledCubeField su2F
                  (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                    (movingOctaveSel 1 2 q_uv r))
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                    (movingOctaveSel 1 2 q_uv r))
                  (cube4 (fixedOctaveSide 2 q_uv)))
                2 x -
              (faithfulOneLoopSlope su2F /
                faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                  (movingOctaveSel 1 2 q_uv r)) ^ 2 *
                cAFCube 2 su2F.c_R (simpleLieDim su2L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε)
    (hrg_ir : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_rg : ℝ, 0 < r_rg ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel 1 2 q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr (SUNGroup 2) su2F.wilsonPlaq 1
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) m)
                  (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))
                  (m - movingOctaveSel 1 2 q_uv r)
                  (twoLoopSpacing 1 2 m)
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m)
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) m)
                    (scaleBox4D (m - movingOctaveSel 1 2 q_uv r)
                      (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))))
                  2 x -
                siteCorr su2F.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                    (movingOctaveSel 1 2 q_uv r))
                  (cube4 (fixedOctaveSide 2 q_uv))
                  (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                      (movingOctaveSel 1 2 q_uv r))
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0)
                      (movingOctaveSel 1 2 q_uv r))
                    (cube4 (fixedOctaveSide 2 q_uv)))
                  2 x| ≤ ε) :
    0 < cAFCube 2 su2F.c_R (simpleLieDim su2L) ∧
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ), 0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D 1 one_pos s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m) ^ 2 *
          siteCorr su2F.wilsonPlaq
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) m)
            (cube4 (twoLoopTorusSide 2 id m)) (twoLoopSpacing 1 2 m)
            (centred su2F.wilsonPlaq
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) m)
              (cube4 (twoLoopTorusSide 2 id m))
              (plaqCubeCellField su2F.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m) ^ 2 *
          deepUVBumpLatVar4D su2F
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) m)
            (twoLoopTorusSide 2 id m) (twoLoopSpacing 1 2 m) 1 one_pos s₀) := by
  have _hcR : 0 < su2F.c_R := su2F.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope su2F := by unfold faithfulOneLoopSlope; positivity
  have hm := fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace
    su2L su2F su2L rfl one_pos (M₁ := 2) id (fun _ _ ↦ 1)
    le_rfl (δβ := fun _ ↦ 0) (le_rfl : (0 : ℝ) ≤ 0)
    (fun _ ↦ by linarith [hc₁]) (fun _ ↦ by simp)
    hsmallField_laplace hrg_ir
  exact ⟨hm.2.1, hm.2.2.2.2⟩

/-- Countermodel Suite (`FOSC4b`): explicitly refutes all four relaxed hypotheses from
    `Forged1`–`Forged4` on `SUNGroup 2`. -/
theorem probe_fosc4_countermodels_refute_all_four_forged :
    (ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 ∧
      ¬ (1 / 2 ≤ ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
          (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4) (fun _ ↦ (1 : ℝ))))) ∧
    ¬ Tendsto
        (fun s : ℕ ↦ ((s : ℝ) + 2) ^ 0 *
          ymExpect4D (SUNGroup 2) su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
            (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))))
        atTop (𝓝 0) ∧
    ¬ (ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 0 (cube4 4)
          (Set.indicator (globalPlaqSmallFieldEvent su2F 1 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        6 * (4 : ℝ) ^ 4 * carrierRateConst 2 * (0 : ℝ) ^ 64 * Real.exp (-((0 : ℝ) * 1))) ∧
    ¬ (∀ m : ℕ,
        0 < faithfulTwoLoopBetaSchedule su2F 0 (fun _ ↦ -faithfulOneLoopSlope su2F) m) := by
  have hf := su2_smallField_empty_nonpos_and_zero_beta_foils
  have hf1_0 := hf.1 su2F (M := 4) le_rfl 2
  refine ⟨⟨by rw [hf1_0.2.2], by rw [hf1_0.2.1]; norm_num⟩, ?_, ?_, ?_⟩
  · intro ht
    have h1 : (fun s : ℕ ↦ ((s : ℝ) + 2) ^ 0 *
          ymExpect4D (SUNGroup 2) su2F.wilsonPlaq ((s : ℝ) + 2) (cube4 4)
            (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ)))) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      funext s
      rw [(hf.1 su2F (M := 4) le_rfl ((s : ℝ) + 2)).2.2]
      norm_num
    rw [h1] at ht
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at heq
  · intro hle
    have hpos : 0 < ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 0 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F 1 4)ᶜ (fun _ ↦ (1 : ℝ))) := by
      unfold su2F; exact hf.2.1.1
    rw [hf.2.1.2] at hle
    linarith [hpos]
  · intro hall
    have h0 := hall 0
    have hneg := (hf.2.2 su2F).2
    linarith [h0, hneg]

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DProbe
