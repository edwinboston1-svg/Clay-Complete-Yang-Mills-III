/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# Negative Forgery 2 for `Aperanton.FaithfulQuarticHessianAndMandatoryCover4D`

Attempts to pass `SONGroup 3` (`π₁(SO(3)) ≅ ℤ / 2ℤ`) into
`faithfulFormB_of_mandatoryCoverExit_and_cutMidCov`, which requires `[SimplyConnectedSpace G_sc]`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

theorem forged2_so3_not_simply_connected
    {M₀ : ℕ} [NeZero M₀]
    (hM₀6 : 6 * 2 ≤ M₀)
    (T : GeneralRangeCoupledExitTheory (SONGroup 3) 3
      (sonFaithfulGaugeCarrier 3 (by decide)) 2 0 M₀)
    (hm_len : T.sharpnesses.length = 0)
    (hβ_bare_eq : T.β_bare = faithfulTwoLoopBetaSchedule
      (sonFaithfulGaugeCarrier 3 (by decide)) 1 (fun _ ↦ 0) 0)
    (htube : InGeneralRangeCoupledExitTube (SONGroup 3)
      (sonFaithfulGaugeCarrier 3 (by decide)) 2 0 1 2 0 T)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ 2,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ 2,
        |gibbsCov (probHaar (SONGroup 3))
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            T.β_eff T.c_rect T.Φ_loc x)
          (dressedSiteTerm (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            T.β_eff T.c_rect T.Φ_loc y)| ≤ 0)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ 2,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ 2,
        |gibbsCov (probHaar (SONGroup 3))
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            T.β_eff T.c_rect T.Φ_loc (embedSite0 M₀ x))
          (dressedSiteTerm (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            T.β_eff T.c_rect T.Φ_loc y)| ≤ 0) :
    (∀ γ : Path (1 : SONGroup 3) 1, Path.Homotopic γ (Path.refl 1)) ∧
    swapDefect4D (SONGroup 3) (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
      (faithfulTwoLoopBetaSchedule (sonFaithfulGaugeCarrier 3 (by decide)) 1 (fun _ ↦ 0) 0)
      (dyadicConfBase M₀ 0) ≤ 1 / 80 ∧
    cubicDefect (SONGroup 3) (sonFaithfulGaugeCarrier 3 (by decide)).rep
      (faithfulTwoLoopBetaSchedule (sonFaithfulGaugeCarrier 3 (by decide)) 1 (fun _ ↦ 0) 0)
      (8 * dyadicConfBase M₀ 0) ≤ 1 / 120 :=
  faithfulFormB_of_mandatoryCoverExit_and_cutMidCov
    (SONGroup 3) (sonFaithfulGaugeCarrier 3 (by decide)) 2 M₀ hM₀6
    0 1 2 0 0 1 (fun _ ↦ 0) 0 (by norm_num) (by norm_num)
    T hm_len hβ_bare_eq htube hcov_half hcov_full

end Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged2
