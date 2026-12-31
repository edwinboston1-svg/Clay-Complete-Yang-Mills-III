/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D

/-!
# Consumer Probe for Task A2
-/

set_option autoImplicit false

namespace Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInductionProbe

open MeasureTheory Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D

/-- Concrete Bed 2 KAT: single-site gauge turn at non-origin fine site `(fun _ ↦ 1)` leaves
    `restFactor` invariant on `SU(2)` doubled torus `cube4 2 → cube4 4`. -/
theorem kat_su2_singleSiteGauge_restFactor
    (Vc : Link4D (cube4 2) → SU2Group) (U : Link4D (cube4 4) → SU2Group) (h : SU2Group) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    let w : Site4D (cube4 4) := fun _ ↦ 1
    restFactor SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf 1 2 {0} Vc
        (gaugeTransform4D (Function.update (fun _ ↦ (1 : SU2Group)) w h) U) =
      restFactor SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf 1 2 {0} Vc U := by
  intro hNf w
  refine restFactor_singleSiteNonOriginGauge_eq SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf 1 2 {0} Vc U (fun z hz ↦ ?_) h
  have h0 := congrArg ZMod.val (congrFun hz 0)
  change ((2 * (z 0).val : ℕ) : ZMod 4).val = 1 at h0
  rw [ZMod.val_natCast] at h0
  omega

/-- Concrete Task A2 EXIT KAT: unconditional `SU(2)` connected bad-pocket bound at `T_c = 0`
    (flat coarse field `Vc = 1`) across every wide decidable slice `S` and every outside `U`. -/
theorem kat_su2_oneRung_connectedBadPocket_flat :
    let L := su2IsCompactConnectedSimpleLieGroup
    let a_ker : ℝ := 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)
    ∃ (D₀ : ℕ) (δ_f δ_w c_gain β_c : ℝ),
      0 < D₀ ∧ 0 < δ_f ∧ 256 * δ_f < δ_w ∧ 0 < c_gain ∧ 1 ≤ β_c ∧
      ∀ {M_c : ℕ} [NeZero M_c]
        (hNf : ∀ μ : Fin 4, cube4 (2 * M_c) μ = 2 * cube4 M_c μ),
        2 * (1 + D₀ + 4) + 1 < M_c →
        ∀ (S : Link4D (cube4 (2 * M_c)) → Prop) [DecidablePred S],
          (∀ e : Link4D (cube4 (2 * M_c)),
            e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := cube4 (2 * M_c)) →
            fineBlock4D hNf e.1 ∈ regCollarBlocks (cube4 M_c) (1 + D₀) {0} → S e) →
          ∀ {β : ℝ}, β_c ≤ β → ∀ (U : Link4D (cube4 (2 * M_c)) → SU2Group),
            ∃ q₀ : ℝ, 0 < q₀ ∧ 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) ∧
              stepSetCondExpect SU2Group (Nf := cube4 (2 * M_c)) (Nc := cube4 M_c)
                  L.carrier.wilsonPlaq (a_ker * β) β S
                  ((existsConnectedBadPocketSection
                    (fun z ↦ {U' : Link4D (cube4 (2 * M_c)) → SU2Group |
                      ((fun _ ↦ (1 : SU2Group)), U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
                    1 ({0} : Finset (Site4D (cube4 M_c))) 1).indicator fun _ ↦ (1 : ℝ))
                  (fun _ ↦ 1) U ≤
                (({0} : Finset (Site4D (cube4 M_c))).card : ℝ) *
                  ((((2 * 1 + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀)) ^ 1 := by
  intro L a_ker
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; positivity
  obtain ⟨D₀, δ_f, δ_w, c_gain, T_c_max, β_c, hD, hδf, hgap, hcg, hTc, hβc, hmain⟩ :=
    oneRung_connectedBadPocket_le L ha_pos le_rfl 1
  refine ⟨D₀, δ_f, δ_w, c_gain, β_c, hD, hδf, hgap, hcg, hβc, ?_⟩
  intro M_c _ hNf hMc S _ hS β hβ U
  have h1 : 2 * (1 - 1) * 1 + 1 + D₀ = 1 + D₀ := by simp
  have hS' : ∀ e : Link4D (cube4 (2 * M_c)),
      e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := cube4 (2 * M_c)) →
      fineBlock4D hNf e.1 ∈
        regCollarBlocks (cube4 M_c) (2 * (1 - 1) * 1 + 1 + D₀) {0} → S e := by
    simpa only [h1] using hS
  have hMc' : 2 * (2 * (1 - 1) * 1 + 1 + D₀ + 4) + 1 < M_c := by simpa only [h1] using hMc
  have hcap0 : 12 * (2 * ((2 * (1 - 1) * 1 + 1 + D₀ + 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.sqrt (2 * ((2 * (1 - 1) * 1 + 1 + D₀ + 4 : ℕ) : ℝ)) * Real.sqrt 0 ≤
      localCarrierLogRadius L := by
    rw [Real.sqrt_zero, mul_zero]; exact (localCarrierLogRadius_props L).1.le
  have hVc0 : ∀ P_c : Plaquette4D (cube4 M_c),
      P_c.1 ∈ regCollarBlocks (cube4 M_c) (2 * (1 - 1) * 1 + 1 + D₀ + 4) {0} →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group)) P_c) ≤ 0 :=
    fun P_c _ ↦ by
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D (cube4 M_c) ↦ (1 : SU2Group)) P_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, pairDeficit_self]
  obtain ⟨q₀, hq_pos, hq_exp, _, hbd⟩ :=
    hmain hNf {0} (le_refl 1) hMc' S hS' (fun _ ↦ 1) le_rfl hTc.le hcap0 hVc0 hβ U
  exact ⟨q₀, hq_pos, hq_exp, hbd⟩


end Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInductionProbe
