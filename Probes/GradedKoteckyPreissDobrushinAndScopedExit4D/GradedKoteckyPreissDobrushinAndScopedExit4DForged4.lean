import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

namespace Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D

/-- **Forged4:** Replaces `RealizedExitColdAt` (`≤ 1 / 160`) with `≤ 1` in
    `realizedExit_unboundedCold_noWholeBallPoincare`. Must be rejected. -/
theorem forged4_weak_realized_exit_cold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect c₁ β_floor β_target B_start : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_fl_nn : 0 ≤ β_floor)
    (htraj : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ (S_seq : ℕ → GradedBridgeReduction4D.SideTheory G) (β_seq a_seq : ℕ → ℝ),
        S_seq 0 = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare ∧
        β_seq 0 = β_bare ∧
        (∀ k : ℕ, β_target < β_seq k →
          0 < a_seq k ∧
          S_seq (k + 1) =
            GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
          (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
          β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2) ∧
        (∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
          WeakenedStepRecordAt G F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)))
    (hreal_weak : ∀ (T_exit : CoupledL1SchurTheory G r₀ M₀),
      T_exit.s_plaq = F.wilsonPlaq →
      ExitWindowAt β_floor β_target T_exit.β_eff →
      MandatoryCoverWrappingExitTube G r₀ (max |β_floor| |β_target|) C_rect B_Φ T_exit →
      |dressedSwapDefect4D G T_exit.s_plaq T_exit.β_eff T_exit.c_rect M₀
        (localPatchAction4D (N := boxHalf4D M₀) T_exit.Φ_loc)
        (localPatchAction4D (N := boxFull4D M₀) T_exit.Φ_loc)| ≤ 1) :
    (∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect G F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G F.rep) :=
  realizedExit_unboundedCold_noWholeBallPoincare G F hr₀ hBΦ hCr hc₁ hwin_width hβ_fl_nn
    htraj hreal_weak

end Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D
