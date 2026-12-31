/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-!
# Positive Probe for `Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D` (`CTEW1`–`CTEW4`)

Exercises all four staked rows (`UNB §84`) on concrete `T × L^3` compact-torus `4D U(1)`
parameters and on `SUNGroup 3` (`sunFaithfulGaugeCarrier 3`), confirming clean kernel
verification with zero warnings under `LINTSET=1`.
-/

set_option autoImplicit false

namespace Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DProbe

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

theorem probe_ctew1_zeroMode_exact {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    periodicRingGaussianKernel β T x y =
      (Real.sqrt (2 * Real.pi / β)) ^ (T - 1) / Real.sqrt (T : ℝ) *
        Real.exp (-(β / (2 * (T : ℝ))) * (y - x) ^ 2) ∧
    Real.log (((u1ZeroModePartition1D T L β) ^ 3) ^ 2 /
      (u1ZeroModePartition1D (2 * T) L β) ^ 3) =
      (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) :=
  ⟨periodicRingGaussianKernel_closedForm hβ hT x y,
    (u1ZeroMode_os_defect_exact_4D hT hL hβ).2.2.2⟩

theorem probe_ctew2_oscillator_and_torus {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    {ω β₁ β₂ : ℝ} (hω : 0 < ω) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    0 < u1OscillatorDefect1Mode T ω ∧
    u1CompactTorusOSDefect4D T L β₂ - u1CompactTorusOSDefect4D T L β₁ =
      (3 / 2 : ℝ) * Real.log (β₂ / β₁) ∧
    (∀ M : ℝ, ∃ β : ℝ, 0 < β ∧ M ≤ u1CompactTorusOSDefect4D T (2 * T) β) := by
  have h1 := u1OscillatorDefect1Mode_eq_logCoth_pos hT hω
  have h2 := u1CompactTorusOSDefect4D_decomposition_and_unbounded hT hL
  exact ⟨h1.2, h2.2.2.1 hβ₁ hβ₂, h2.2.2.2.2⟩

theorem probe_ctew3_scoped_unboundedCold_su3
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
      GeneralRangeCoupledExitTheory (SUNGroup 3) 3
        (sunFaithfulGaugeCarrier 3 (by decide)) r₀ B_Φ M₀ → Prop)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hinit : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T₀ : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) r₀ B_Φ M₀),
        T₀.β_bare = β_bare → T₀.sharpnesses = [] → T₀.β_eff = β_bare →
        T₀.c_rect = 0 → T₀.Φ_loc = (fun _ ↦ 0) →
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          r₀ B_Φ β_floor β_bare C_rect T₀ →
        InCorridor M₀ T₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          r₀ B_Φ β_floor β_bare C_rect T →
        InCorridor M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
            (sunFaithfulGaugeCarrier 3 (by decide)) r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
            r₀ B_Φ β_floor β_bare C_rect T' ∧
          InCorridor M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc_corridor : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by decide)) r₀ B_Φ M₀),
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
          r₀ B_Φ β_floor β_target C_rect T →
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
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).rep) := by
  have h := exitTube_scoped_unboundedCold_of_firstCrossing (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by decide)) r₀ hr₀ InCorridor
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀ hinit hstep_tube hwin_poinc_corridor
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem probe_ctew4_bcStar_and_candor_su3 :
    Continuous
      (singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10)) ∧
    IsPatchGaugeInvariant
      (singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10)) ∧
    (∀ P : PatchLinkIdx 2 → SUNGroup 3,
      |singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10) P| ≤
        18 / 5) ∧
    singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10)
      (fun _ ↦ 1) = 18 / 5 ∧
    singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10) ≠
      (fun _ ↦ 0) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hf := ctew_candor_fence_4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl
    (T := 2) (by decide)
  exact ⟨hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, hf.2.2.1⟩

theorem probe_ctew4_implication_su3 {B_Φ C_rect β_floor β_target γ₀ : ℝ} :
    ∀ B_site : ℝ, 9 / 40 ≤ B_site →
      ∀ P : PatchLinkIdx 2 → SUNGroup 3,
        |singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl (9 / 10) P| ≤
          16 * B_site :=
  (bcStar_in_ball_and_corridor_strictly_weaker_4D (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by decide)) 2 le_rfl
    (B_Φ := B_Φ) (C_rect := C_rect) (β_floor := β_floor) (β_target := β_target)
    (γ₀ := γ₀)).2.1.2.1

end Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DProbe
