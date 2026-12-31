/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

/-!
# Consumer Probe for Task A2 Part 1 (`PuncturedFreeHoleChartEquipartitionAndFading4D`)
-/

set_option autoImplicit false

namespace Aperanton.PuncturedFreeHoleChartEquipartitionAndFadingProbe

open MeasureTheory Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

/-- Concrete Bed 2 KAT: single-site gauge turn at non-origin fine site `(fun _ ↦ 1)` leaves
    `restFactor` invariant on `SU(2)` doubled torus `cube4 2 → cube4 4`. -/
theorem kat_su2_singleSiteGauge_restFactor_pfhc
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

set_option maxHeartbeats 800000 in
-- 4D SU(2) free-hole chart pair-deficit KAT unification
/-- Concrete `ORP2a` KAT: `puncturedFreeHole_chart_pairDeficit_mean_le` instantiated on `SU(2)`
    at flat coarse field `Vc = 1` (`T_c = 0`, `r_ext = 0`, `ε_fade = 1`). -/
theorem kat_su2_puncturedFreeHole_chart_pairDeficit_flat :
    let L := su2IsCompactConnectedSimpleLieGroup
    let a_ker : ℝ := 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)
    ∃ (r_sf : ℝ) (n_buf : ℕ) (C_eq C_bg : ℝ),
      0 < r_sf ∧ 0 < C_eq ∧ 0 < C_bg ∧
      ∀ {M_c : ℕ} [NeZero M_c]
        (hNf : ∀ μ : Fin 4, cube4 (2 * M_c) μ = 2 * cube4 M_c μ)
        (Λ H_del : Finset (Site4D (cube4 M_c)))
        {β : ℝ}, 1 ≤ β →
        ∀ u : FreeHoleNonTreeIn4D (cube4 M_c) (cube4 (2 * M_c)) hNf Λ H_del,
          concentricBlockBall4D (fineBlock4D hNf u.1.1.1) (n_buf + 3) \ H_del ⊆ Λ →
          boxProbExpect (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
              (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β
                (canonicalCoarseBg hNf (fun _ ↦ (1 : SU2Group))) (fun _ ↦ 1))
              (fun x_f ↦ pairDeficit L.carrier.rep
                (canonicalCoarseBg hNf (fun _ ↦ (1 : SU2Group)) u.1)
                (liftFromCarrier L (blockFibreGroupField L (cube4 M_c) (cube4 (2 * M_c))
                  (nonTreeBgToGroupField L (canonicalCoarseBg hNf (fun _ ↦ 1)))
                  (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1))) ≤
            C_eq * (1 + Real.log β) / β + C_bg * 0 + 1 := by
  intro L a_ker
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; positivity
  obtain ⟨r_sf, r_ext_max, T_c_max, hrsf, _, _, _, hrext, hTc, hgen⟩ :=
    puncturedFreeHole_chart_pairDeficit_mean_le L ha_pos le_rfl
  obtain ⟨n_buf, C_eq, C_bg, hCeq, hCbg, hmain⟩ := hgen zero_lt_one
  refine ⟨r_sf, n_buf, C_eq, C_bg, hrsf, hCeq, hCbg, ?_⟩
  intro M_c _ hNf Λ H_del β hβ u hu
  have hVc0 : ∀ P_c : Plaquette4D (cube4 M_c),
      P_c.1 ∈ regCollarBlocks (cube4 M_c) 1 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group)) P_c) ≤ 0 :=
    fun P_c _ ↦ by
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D (cube4 M_c) ↦ (1 : SU2Group)) P_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, pairDeficit_self]
  exact (hmain hNf Λ H_del (canonicalCoarseBg hNf (fun _ ↦ 1)) (fun _ ↦ 1)
    le_rfl hrext.le le_rfl hTc.le hβ hVc0
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by rw [sub_self, frobNorm_zero, mul_zero])).2 u hu


end Aperanton.PuncturedFreeHoleChartEquipartitionAndFadingProbe
