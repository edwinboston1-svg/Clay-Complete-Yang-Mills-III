/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D

/-!
# Consumer Probe for `RegionalChartPairDeficitMeanAtAFreeHole4D` (Task A1)
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPairDeficitMeanAtAFreeHoleProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D

/-- Concrete Bed 1 (Task A1 Step 1): on the `3`-dimensional quadratic box `[-1, 1]^3` at stiffness
    `κ = 4`, the second moment of coordinate `0` is at most `1 / 4`. -/
theorem kat_quadraticBox_su2_dim :
    boxProbExpect 3 (-1) 1 (fun x : Fin 3 → ℝ ↦ ((4 : ℝ) / 2) * ∑ j : Fin 3, (x j) ^ 2)
      (fun x ↦ (x 0) ^ 2) ≤ 1 / 4 :=
  quadraticBox_coord_sq_mean_le_inv_kappa 3 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) 0

/-- Concrete KAT 2: Haar exponential Jacobian parity symmetry on `SU(2)` doubled torus
    `cube4 2 → cube4 4`. -/
theorem kat_su2_haarJacobian_even
    (x : Fin (blockFibreDim su2IsCompactConnectedSimpleLieGroup (cube4 2) (cube4 4)) → ℝ) :
    haarJacobianChartSum su2IsCompactConnectedSimpleLieGroup (cube4 2) (cube4 4) (-x) =
      haarJacobianChartSum su2IsCompactConnectedSimpleLieGroup (cube4 2) (cube4 4) x :=
  (haarJacobianChartSum_even su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 2) (Nf := cube4 4) (fun _ ↦ rfl) ∅ x 0).1

/-- Concrete KAT 3: `log (cosh u)` positivity and `1`-Lipschitz check at `(1, 0)`. -/
theorem kat_log_cosh_one_zero :
    0 < Real.cosh (1 : ℝ) ∧ |Real.log (Real.cosh (1 : ℝ)) - Real.log (Real.cosh (0 : ℝ))| ≤ 1 := by
  have h := log_cosh_lip_and_quad_bounds 1 0
  refine ⟨h.1, ?_⟩
  simpa using h.2.1

/-- Concrete Bed 2 (Task A1 Step 1 degenerate instance `T_c = 0`, flat outside `Vc = 1, W_out = 1`)
    on `SU(2)` at `a_ker = 1 / (10 ^ 17 * 4)`: positive thermal mean bounded by
    `C_eq * (1 + log β) / β` with zero background error. -/
theorem kat_su2_flatDegenerate_freeHole_pos_and_le :
    ∃ (r_sf : ℝ) (C_eq0 : ℝ), 0 < r_sf ∧ 0 < C_eq0 ∧
      ∀ {β : ℝ}, 1 ≤ β →
        ∀ (u : NonTreeIn4D (cube4 4) (cube4 8) (fun _ ↦ rfl)
            (concentricBlockBall4D (0 : Site4D (cube4 4)) 2 \ ({0} : Finset (Site4D (cube4 4))))),
          let Λ := concentricBlockBall4D (0 : Site4D (cube4 4)) 2 \
            ({0} : Finset (Site4D (cube4 4)))
          let hNf : ∀ μ : Fin 4, cube4 8 μ = 2 * cube4 4 μ := fun _ ↦ rfl
          let L := su2IsCompactConnectedSimpleLieGroup
          let a_ker : ℝ := 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)
          let W_bg : NonTreeIn4D (cube4 4) (cube4 8) hNf Λ → SU2Group := fun _ ↦ 1
          let W_out : NonTreeOut4D (cube4 4) (cube4 8) hNf Λ → SU2Group := fun _ ↦ 1
          let Vc : Link4D (cube4 4) → SU2Group := fun _ ↦ 1
          let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)
          0 < boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out Vc)
              (fun x_Λ ↦ pairDeficit L.carrier.rep 1
                (liftFromCarrier L (blockFibreGroupField L (cube4 4) (cube4 8) V_bg
                  (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ∧
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out Vc)
              (fun x_Λ ↦ pairDeficit L.carrier.rep 1
                (liftFromCarrier L (blockFibreGroupField L (cube4 4) (cube4 8) V_bg
                  (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ≤
            C_eq0 * (1 + Real.log β) / β := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let a_ker : ℝ := 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; positivity
  obtain ⟨r_sf, C_eq0, hr_pos, hC_pos, hflat⟩ :=
    regChart_pairDeficit_mean_le_at_freeHole_flatDegenerate L ha_pos le_rfl
  exact ⟨r_sf, C_eq0, hr_pos, hC_pos, fun {β} hβ u ↦
    hflat (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl)
      (concentricBlockBall4D (0 : Site4D (cube4 4)) 2 \ ({0} : Finset (Site4D (cube4 4))))
      hβ u⟩


end Aperanton.RegionalChartPairDeficitMeanAtAFreeHoleProbe
