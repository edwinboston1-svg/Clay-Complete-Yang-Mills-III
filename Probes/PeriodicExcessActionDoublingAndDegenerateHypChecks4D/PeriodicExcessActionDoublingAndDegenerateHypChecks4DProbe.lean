/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

/-!
# Positive KATs & Axiom Audit for `PeriodicExcessActionDoublingAndDegenerateHypChecks4D`
-/

set_option autoImplicit false

namespace Aperanton.PeriodicExcessActionAndDegenerateHypProbe

open Set
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

/-- `K1`: Positive-coupling `β = 1 / 10 > 0` separation (`SU2Group` satisfies
    `DyadicTwistRatioStepLaw` at `y_bar = 1 / 326`, `Circle` refutes it at `β = 1 / 10`), plus
    non-vacuous hot start `r₀ = 1 / 4 ≤ 1 - 1 / 326`. -/
theorem kat1_positive_coupling_su2_vs_u1_and_hot_quarter :
    (∃ (L₀ : ℕ) (_ : NeZero L₀), 2 ≤ L₀ ∧
      ∀ a : SU2Twists,
        DyadicTwistRatioStepLaw
          (fun k : ℕ ↦
            let _ : NeZero (2 ^ k * L₀) :=
              ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
            periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) (1 / 10)
              (boxHalf4D (2 ^ k * L₀)) (su2Twist a))
          (1 / 326) (1 / 1000)) ∧
    ¬ DyadicTwistRatioStepLaw
        (fun k : ℕ ↦
          let _ : NeZero (2 ^ k * 2) :=
            ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (by decide)⟩
          u1AspectTwistRatio (1 / 10) (cube4 (2 ^ k * 2)))
        (1 / 326) (1 / 1000) ∧
    ((pedhDefectFreeMap^[0]) (1 / 4 : ℝ) ≤ 1 - 1 / 326 ∧
      DyadicTwistRatioStepLaw (fun k : ℕ ↦ (pedhDefectFreeMap^[k]) (1 / 4 : ℝ))
        (1 / 326) (1 / 5)) := by
  obtain ⟨⟨L₀, instL₀, hL₀, hsu2⟩, hu1⟩ :=
    su2_positiveWindow_satisfies_dyadicTwistRatioStepLaw_while_u1_refutes
  exact ⟨⟨L₀, instL₀, hL₀, hsu2 (by norm_num) (by norm_num) (by norm_num)⟩,
    hu1 2 (1 / 1000), pedhDefectFreeMap_hot_quarter_nonvacuous_dyadicStep⟩

/-- `K2`: Degenerate `β = 0` check on `SU2Group` `cube4 6` (`annulusCondCentred = 0` and
    `M_mom = 1` Weibull collar across all `n : ℕ`). -/
theorem kat2_su2_zero_beta_annulus_and_weibull_M_one (n : ℕ)
    (W : Link4D (cube4 6) → SU2Group) :
    let s₀ := charPlaq SU2Group su2FundRep
    annulusCondCentred SU2Group s₀ 0 6 2 (plaqCubeCellField s₀) 0 W = 0 ∧
    ballCondExpect SU2Group s₀ 0 6 (2 * 2 + 1) 0
      (Set.univ.indicator (fun U ↦
        |annulusCondCentred SU2Group s₀ 0 6 2 (plaqCubeCellField s₀) 0 U| ^ n)) W ≤
      (1 : ℝ) * (1 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ (1 : ℕ) := by
  have hs₀ : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  refine ⟨?_, algebraicCollar_zero_beta_satisfied_at_M_mom_one SU2Group hs₀ 6
    (by decide : 1 ≤ 2) Set.univ MeasurableSet.univ zero_le_one 1 n W⟩
  exact (ballCondExpect_zero_beta_const_and_annulusCondCentred_zero SU2Group hs₀
    (plaqCubeCellField (charPlaq SU2Group su2FundRep))
    (fun x ↦ continuous_plaqCubeCellField hs₀ x)
    (fun x u U ↦ plaqCubeCellField_shift (charPlaq SU2Group su2FundRep) x u U)
    0 (fun _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred _ (by decide : 1 ≤ 2) 0 hU)).2 W

/-- `K3`: Rule of `2026-11-28` degenerate `n = 0` refusal of `M_mom = 1 / 4` when
    `ymExpect4D (G_locᶜ) ≤ 1 / 2`. -/
theorem kat3_n_zero_refutes_M_mom_quarter
    (G_loc : Set (Link4D (cube4 4) → SU2Group)) (hG : MeasurableSet G_loc)
    (hlf : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 1 (cube4 4)
      (G_locᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ 1 / 2) :
    ¬ (∀ (n : ℕ) (W : Link4D (cube4 4) → SU2Group),
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 1 4 (2 * 1 + 1) 0
          (G_loc.indicator (fun _ ↦ |(0 : ℝ)| ^ n)) W ≤
          (1 / 4 : ℝ) * (1 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ (1 : ℕ)) := by
  intro hmom
  have hge := (algebraicCollar_n_zero_forces_M_mom_and_refutes_lt_one SU2Group
    (continuous_charPlaq SU2Group su2FundRep)).1 1 4 1 G_loc (fun _ ↦ 0) hG hmom hlf
  linarith


end Aperanton.PeriodicExcessActionAndDegenerateHypProbe
