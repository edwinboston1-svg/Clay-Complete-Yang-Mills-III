/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-!
# Forged Probe 4 (`CTEW3` — Zero Poincaré Gap Refusal)

Weakens `(hγ₀ : 0 < γ₀)` to `(hγ₀_bad : 0 ≤ γ₀)` in
`exitTube_scoped_unboundedCold_of_firstCrossing`. Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged4

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
open Aperanton.UnboundedCold (UnboundedCold)

theorem forged4_zero_gap_rejected
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
      GeneralRangeCoupledExitTheory (SUNGroup 3) 3
        (sunFaithfulGaugeCarrier 3 (by decide)) 2 B_Φ M₀ → Prop)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀_bad : 0 ≤ γ₀)
    (hinit : ∀ (M₀ : ℕ) [NeZero M₀], 3 * 2 + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T₀ : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) 2 B_Φ M₀),
        T₀.β_bare = β_bare → T₀.sharpnesses = [] → T₀.β_eff = β_bare →
        T₀.c_rect = 0 → T₀.Φ_loc = (fun _ ↦ 0) →
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          2 B_Φ β_floor β_bare C_rect T₀ →
        InCorridor M₀ T₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * 2 + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) 2 B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          2 B_Φ β_floor β_bare C_rect T →
        InCorridor M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
            (sunFaithfulGaugeCarrier 3 (by decide)) 2 B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
            2 B_Φ β_floor β_bare C_rect T' ∧
          InCorridor M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc_corridor : ∀ (M₀ : ℕ) [NeZero M₀], 8 * 2 ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) 2 B_Φ M₀),
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          2 B_Φ β_floor β_target C_rect T →
        InCorridor M₀ T →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f)) :
    (∀ γ : Path (1 : SUNGroup 3) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_bare N ≤
          1 / 80 ∧
        cubicDefect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).rep β_bare (8 * N) ≤
          1 / 120) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).rep) :=
  exitTube_scoped_unboundedCold_of_firstCrossing (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl
    (B_Φ := B_Φ) (C_rect := C_rect) (β_floor := β_floor) (β_target := β_target)
    (c_lo := c_lo) (c_hi := c_hi) (γ₀ := γ₀)
    InCorridor hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀_bad hinit hstep_tube hwin_poinc_corridor

end Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged4
