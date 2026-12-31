/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Negative Control `Forged2` (`SONGroup 3` Non-Simply-Connected Guard) for
`Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`

Attempts to pass `SONGroup 3` (`π₁(SO(3)) ≅ ℤ₂`) into
`faithful_unboundedCold_of_firstCrossing_and_window_gap`. Must fail with `LEAN_RC=1` (`errors=1`,
`warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CubicColdBoxCriterion4D

theorem forged2_so3_not_simplyConnected
    (F_so3 : FaithfulGaugeCarrier (SONGroup 3) 3)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    (B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory (SONGroup 3) 3 F_so3 r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube (SONGroup 3) F_so3 r₀ B_Φ β_floor β_bare C_rect T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory (SONGroup 3) 3 F_so3 r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube (SONGroup 3) F_so3 r₀ B_Φ β_floor β_bare C_rect T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → SONGroup 3) → ℝ},
        Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SONGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_so3.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SONGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_so3.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SONGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_so3.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SONGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_so3.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ γ : Path (1 : SONGroup 3) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D (SONGroup 3) F_so3.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect (SONGroup 3) F_so3.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D (SONGroup 3) F_so3.wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SONGroup 3) F_so3.rep) :=
  faithful_unboundedCold_of_firstCrossing_and_window_gap (SONGroup 3)
    (d_sc := 3) F_so3 r₀ hr₀
    (B_Φ := B_Φ) (C_rect := C_rect) (β_floor := β_floor) (β_target := β_target)
    (c_lo := c_lo) (c_hi := c_hi) (γ₀ := γ₀)
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀ hstep_tube hwin_poinc

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged2
