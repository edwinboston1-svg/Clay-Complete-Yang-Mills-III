/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

/-!
# Consumer Probe for Task A3 (`OneRungShieldWithPocketsAtEveryOutside4D`)
-/

set_option autoImplicit false

namespace Aperanton.OneRungShieldWithPocketsAtEveryOutsideProbe

open MeasureTheory Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

/-- Concrete Bed 1 KAT: alternating frozen-hole shells (`H = univ` freezes every odd shell,
    in particular shell `1`) give identically zero exterior-fading shift on `SU(2)`. -/
theorem kat_su2_puncturedAlternatingShells_zero_fading
    (V : Link4D (cube4 4) → SU2Group)
    (W_bg : NonTreeIn4D (cube4 4) (cube4 8) (fun _ ↦ rfl)
      (puncturedAnnulus4D 0 0 2 Finset.univ) → SU2Group)
    (W_out₁ W_out₀ : NonTreeOut4D (cube4 4) (cube4 8) (fun _ ↦ rfl)
      (puncturedAnnulus4D 0 0 2 Finset.univ) → SU2Group)
    (hagree : ∀ v : NonTreeOut4D (cube4 4) (cube4 8) (fun _ ↦ rfl)
        (puncturedAnnulus4D 0 0 2 Finset.univ),
      siteInfDist (0 : Site4D (cube4 4))
        (fineBlock4D (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) v.1.1.1) ≤ 0 + 2 →
      W_out₁ v = W_out₀ v)
    (hW1 : Continuous (regStapledChartNegLogDensity su2IsCompactConnectedSimpleLieGroup
      (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl)
      (puncturedAnnulus4D 0 0 2 Finset.univ) 1 2 W_bg W_out₁ V))
    (hW0 : Continuous (regStapledChartNegLogDensity su2IsCompactConnectedSimpleLieGroup
      (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl)
      (puncturedAnnulus4D 0 0 2 Finset.univ) 1 2 W_bg W_out₀ V)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 8 μ = 2 * cube4 4 μ := fun _ ↦ rfl
    let Λ_p := puncturedAnnulus4D (0 : Site4D (cube4 4)) 0 2 Finset.univ
    boxProbExpect (regBlockFibreDim L hNf Λ_p) (-1) 1
        (regStapledChartNegLogDensity L hNf Λ_p 1 2 W_bg W_out₁ V) (fun _ ↦ (1 : ℝ)) -
      boxProbExpect (regBlockFibreDim L hNf Λ_p) (-1) 1
        (regStapledChartNegLogDensity L hNf Λ_p 1 2 W_bg W_out₀ V) (fun _ ↦ (1 : ℝ)) = 0 := by
  intro L hNf Λ_p
  have heq := (puncturedAlternatingShells_zero_fading_bed L hNf (0 : Site4D (cube4 4)) 0 1
    (le_refl 1) Finset.univ (fun _ _ ↦ Finset.mem_univ _) zero_lt_one 1 2 W_bg W_out₁ W_out₀ V
    hagree hW1 hW0 (G_in := fun _ ↦ (1 : ℝ)) continuous_const).2
  exact sub_eq_zero.mpr heq

/-- Concrete Bed 2 KAT: at `ρ = 1` (`r = 1, κ = 2, u₁ = 1/2`), the 1D harmonic chart box shift
    is strictly positive (`> 0`), refuting `θ_sh = 0`. -/
theorem kat_rho_one_chart_response_pos :
    0 < boxProbExpect 1 (-1) 1
          (fun x ↦ ((2 : ℝ) / 2) * (x 0) ^ 2 - 2 * (1 / 2 : ℝ) * (x 0)) (fun x ↦ x 0) -
        boxProbExpect 1 (-1) 1
          (fun x ↦ ((2 : ℝ) / 2) * (x 0) ^ 2 - 2 * (0 : ℝ) * (x 0)) (fun x ↦ x 0) :=
  rho_one_chart_response_pos_bed (r := 1) (κ := 2) (u₁ := 1 / 2)
    zero_lt_one zero_lt_two (by norm_num)

/-- Concrete SWITCH KAT: `oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent` at identical
    coarse field `Vc₁ = Vc₀ = 1` and full event `E_good = Set.univ` collapses to `0`. -/
theorem kat_su2_chartEvent_refPickup_self_zero :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    |oneRungRefPickup SU2Group hNf L.carrier.wilsonPlaq 1 2 ({0} : Finset (Site4D (cube4 2)))
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) -
        oneRungRefPickup SU2Group hNf L.carrier.wilsonPlaq 1 2 ({0} : Finset (Site4D (cube4 2)))
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)| ≤ 0 := by
  intro L hNf
  have h := oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent SU2Group hNf
    L.carrier.continuous_wilsonPlaq 1 2 ({0} : Finset (Site4D (cube4 2)))
    (F := fun _ ↦ (1 : ℝ)) continuous_const (B := 1) (δ := 0) le_rfl
    (fun _ ↦ by rw [abs_one]) (fun _ _ _ ↦ rfl)
    (Vc₁ := fun _ ↦ 1) (Vc₀ := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    (E_good := Set.univ) MeasurableSet.univ (fun _ _ ↦ by simp)
  dsimp only at h
  have hE : ({W | collar2ProjField hNf ({0} : Finset (Site4D (cube4 2)))
      (fun _ ↦ (1 : SU2Group)) W ∈ (Set.univ : Set _)} :
      Set (Link4D (cube4 4) → SU2Group)) = Set.univ := by
    ext W; simp
  have h0 : (Set.univᶜ : Set (Link4D (cube4 4) → SU2Group)).indicator (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (0 : ℝ) := by simp
  have hzero : oneRungRefPickup SU2Group hNf L.carrier.wilsonPlaq 1 2
      ({0} : Finset (Site4D (cube4 2))) (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) = 0 := by
    unfold oneRungRefPickup
    exact stepSetCondExpect_const SU2Group L.carrier.continuous_wilsonPlaq 1 2 _ 0 _ _
  rw [hE, h0, hzero, mul_zero, Real.exp_zero] at h
  linarith

/-- Concrete Task A3 EXIT KAT: `oneRung_mean_near_refPickup_all_outsides` instantiated on 4D
    `SU(2)` with `plaqCubeCellField` (`B = 1, C_lip = 6`) at flat coarse field `Vc = 1` across
    every wide decidable slice `S` and every outside `U`. -/
theorem kat_su2_oneRung_mean_near_refPickup_flat :
    let L := su2IsCompactConnectedSimpleLieGroup
    let a_ker : ℝ := 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M_c : ℕ} [NeZero M_c]
        (hNf : ∀ μ : Fin 4, cube4 (2 * M_c) μ = 2 * cube4 M_c μ)
        {ρ : ℕ}, 1 ≤ ρ → 2 * (ρ + D_sh + 4) + 1 < M_c →
        ∀ (S : Link4D (cube4 (2 * M_c)) → Prop) [DecidablePred S],
          (∀ e : Link4D (cube4 (2 * M_c)),
            e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := cube4 (2 * M_c)) →
            fineBlock4D hNf e.1 ∈ concentricBlockBall4D (0 : Site4D (cube4 M_c)) (ρ + D_sh) →
            S e) →
          ∀ {β : ℝ}, β_sh ≤ β → (ρ : ℝ) ≤ c_sw * β →
          ∀ (U : Link4D (cube4 (2 * M_c)) → SU2Group),
            |stepSetCondExpect SU2Group (Nf := cube4 (2 * M_c)) (Nc := cube4 M_c)
                  L.carrier.wilsonPlaq (a_ker * β) β S
                  (plaqCubeCellField L.carrier.wilsonPlaq
                    (blockSite4D (Nf := cube4 (2 * M_c)) (0 : Site4D (cube4 M_c))
                      (fun _ ↦ false)))
                  (fun _ ↦ 1) U -
                wideSliceRefPickup SU2Group hNf L.carrier.wilsonPlaq (a_ker * β) β S
                  (plaqCubeCellField L.carrier.wilsonPlaq
                    (blockSite4D (Nf := cube4 (2 * M_c)) (0 : Site4D (cube4 M_c))
                      (fun _ ↦ false)))
                  (fun _ ↦ 1)| ≤
              1 * C_sh * θ_sh ^ ρ := by
  intro L a_ker
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (L.repDim : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; positivity
  obtain ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
      hD, hrsf, hrm100, hcsw, hTc, hβsh, hCsh, hθ0, hθ1, hmain⟩ :=
    oneRung_mean_near_refPickup_all_outsides L ha_pos le_rfl (C_lip := 6) (by norm_num)
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hcsw, hβsh, hCsh, hθ0, hθ1, ?_⟩
  intro M_c _ hNf ρ hρ hMc S _ hS β hβ hρ_sw U
  have hcap0 : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt 0 ≤
      localCarrierLogRadius L := by
    rw [Real.sqrt_zero, mul_zero]; exact (localCarrierLogRadius_props L).1.le
  have hVc0 : ∀ P_c : Plaquette4D (cube4 M_c),
      P_c.1 ∈ concentricBlockBall4D (0 : Site4D (cube4 M_c)) (ρ + D_sh + 4) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group)) P_c) ≤ 0 :=
    fun P_c _ ↦ by
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D (cube4 M_c) ↦ (1 : SU2Group)) P_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, pairDeficit_self]
  obtain ⟨hΨ_c, hΨ_bd, hΨ_inv_all, hΨ_loc, hΨ_lip_raw⟩ :=
    plaqCubeCellCarrier4D_laws L hNf (0 : Site4D (cube4 M_c))
  have hrm16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    hrm100.trans (by norm_num)
  have h6_le : 6 / Real.sqrt (L.repDim : ℝ) ≤ 6 * (1 : ℝ) := by
    rw [mul_one]; exact div_le_self (by norm_num) hd_ge1
  have hbd := hmain hNf 0 hρ hMc S hS (fun _ ↦ 1) le_rfl hTc.le hcap0 hVc0 hβ hρ_sw
    (plaqCubeCellCarrier4D L hNf 0) (B := 1) hΨ_c hΨ_bd hΨ_loc
    (fun γ _ U' ↦ hΨ_inv_all γ U')
    (fun y y' hy hy' ↦ (hΨ_lip_raw ρ _ hrsf hrm16 y y' hy hy').trans
      (mul_le_mul_of_nonneg_right h6_le (Real.sqrt_nonneg _)))
    U
  have hΦ_eq : (fun U' : Link4D (cube4 (2 * M_c)) → SU2Group ↦
      plaqCubeCellCarrier4D L hNf 0 (fun e ↦ carrierOnto L (U' e))) =
      plaqCubeCellField L.carrier.wilsonPlaq
        (blockSite4D (Nf := cube4 (2 * M_c)) (0 : Site4D (cube4 M_c)) (fun _ ↦ false)) :=
    funext fun U' ↦ plaqCubeCellCarrier4D_carrierOnto_eq L hNf 0 U'
  simpa only [hΦ_eq] using hbd


end Aperanton.OneRungShieldWithPocketsAtEveryOutsideProbe
