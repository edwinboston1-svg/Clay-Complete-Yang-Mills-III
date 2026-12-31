/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-!
# Probe of `Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D` (`TVSD1`–`TVSD5`)
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DProbe

open Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SectorPurity
open Aperanton.UnboundedCold Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-- P1 (`TVSD1`): `4D` `L`-uniform `[8 β, π^2 β]` saddle bracket vs `5D` `≥ 16 β L` divergence. -/
theorem p1_dim4_bounded_vs_dim5_divergent {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) :
    8 * β ≤ latSpreadSaddleDeficit β 4 L ∧
    latSpreadSaddleDeficit β 4 L ≤ Real.pi ^ 2 * β ∧
    16 * β * (L : ℝ) ≤ latSpreadSaddleDeficit β 5 L := by
  have hb := latSpreadSaddleDeficit_two_sided_bracket hβ.le
  exact ⟨(hb.2.1 rfl hL).1, (hb.2.1 rfl hL).2, hb.2.2 hL⟩

/-- P2 (`TVSD2`): `4D U(1)` (`Circle`) spread-twist `Zt / Z` floor and harmonic spin-wave `< 1`. -/
theorem p2_u1_circle_floor_and_harmonic_foil {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] :
    Real.exp (-Real.pi ^ 2 * β) ≤
      Zt Circle u1Plaq β (boxHalf4D L) u1Twist01 /
        wilsonPartition4D Circle u1Plaq β (boxHalf4D L) ∧
    u1HarmonicTwistRatio β L < 1 := by
  have hc := Zt_circle_eq_spread_ymExpect4D_and_floor.2 hβ.le L
  exact ⟨le_trans hc.1 hc.2,
    u1_harmonic_spinWave_decoupling_and_oneLoop_zero_foil.2.1 hβ L⟩

/-- P3 (`TVSD3`): Single-plane negative Hessian mode vs self-dual toron PSD + `SU(2)` slope. -/
theorem p3_toron_psd_vs_singlePlane_and_paramag {B : ℝ} (hB : 0 < B) :
    (∃ v : Fin 4 → ℂ, (star v ⬝ᵥ (spin1CovHessian4D B 0 *ᵥ v)).re < 0) ∧
    (∀ v : Fin 4 → ℂ, 0 ≤ (star v ⬝ᵥ (spin1CovHessian4D B B *ᵥ v)).re) ∧
    su2ParamagSlope * Real.log 2 =
      (1 / 2 : ℝ) * oneLoopBetaShift2 SU2Group su2IsCompactConnectedSimpleLieGroup :=
  ⟨selfDualToron_hessian_foil_and_nielsenHughes_pos.2.2.2.1 hB,
   selfDualToron_hessian_foil_and_nielsenHughes_pos.2.2.2.2.1 hB.le,
   su2_paramag_stiffness_and_corrScale_foil.2.1⟩

/-- P4 (`TVSD4`–`TVSD5`): Sharp `1 / 70` vs `1 / 69` bracket and coarse-window `(UNB)` weld. -/
theorem p4_sharp_bar70_and_coarse_unb {β_IR : ℝ}
    (hcoarse : CoarseWindowThickEquilibrationHyp β_IR) :
    SwapDefectSpine.F_4d_sharp (1 / 70) < 1 / 70 ∧
    (1 / 69 : ℝ) < SwapDefectSpine.F_4d_sharp (1 / 69) ∧
    UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  ⟨bar70_fourStep_contraction_and_sixtyNine_foil.{0}.1,
   bar70_fourStep_contraction_and_sixtyNine_foil.{0}.2.1,
   (su2_unboundedCold_of_coarseWindowThickEquilibration hcoarse).2.1⟩

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DProbe
