/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedArea

/-!
# A bound of the signed mean at the two-loop coupling for every cold input

Namespace `Aperanton.SignedWilson`. `cut F n = 1 + 4 c n` and
`areaCost F n = 128 n³ perSite d (2 cut F n)`.

## What it proves
* `step_ceiling`: for `y ≥ 4 c`, `stepSize F y ≤ 2 c`. `perSite_mono`: `perSite d` is monotone.
* `uniform_upper`: for `y ≥ 4 c`, `D (T y) (2 n) - D y (2 n) ≤ areaCost F n`.
* `uniform_signed`: if moreover `D y n ≤ 1/80`, then
  `D (T y) (2 n) - D y n ≤ areaCost F n - D y n / 2`.
* `uniform_matching`: under the same hypotheses, for every stiffness sequence,
  `meanMatching F.wilsonPlaq aSeq (T y) y n 0 ≤ areaCost F n - D y n / 2`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.WilsonStepControl Aperanton.Klitys
namespace Aperanton.SignedWilson
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SecondStatementInTheTheoryOwnMean4D

/-- The comparison scale is independent of the initial coupling. -/
def cut (n : ℕ) := 1 + 4 * faithfulOneLoopSlope F * n
def areaCost (n : ℕ) := 128 * (n:ℝ)^3 * perSite d (2 * cut F n)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma step_ceiling {y : ℝ} (hy : 4 * faithfulOneLoopSlope F ≤ y) :
    stepSize F y ≤ 2 * faithfulOneLoopSlope F := by
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  change 4 * c ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd : (51/121:ℝ)*c^2*Real.log 2 / y ≤ c := by
    rw [div_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg c), mul_le_mul_of_nonneg_left hy hc.le]
  change y + c * Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/y - y ≤ 2*c
  linarith [mul_le_mul_of_nonneg_left hl hc.le]


lemma perSite_mono (d : ℕ) : Monotone (perSite d) := by
  intro a b hab
  have hm : cells d a ≤ cells d b :=
    Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab)
      (by positivity))) 1
  have hp : 0 < cells d a := Nat.succ_pos _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hm)) (by positivity))

/-- Both sides of the change are controlled at the doubled side. -/
theorem uniform_upper (n : ℕ) [NeZero n] (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y) :
    swapDefect4D G F.wilsonPlaq (carrierTwoLoopStep F y) (2*n) -
      swapDefect4D G F.wilsonPlaq y (2*n) ≤ areaCost F n := by
  let z := carrierTwoLoopStep F y
  let b := cut F n
  let c := faithfulOneLoopSlope F
  let V := 2 * ((2*n : ℕ) : ℝ)
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hb : 0 < b := by change 0 < 1 + 4*c*n; positivity
  have hc' : 4*c ≤ y := hy
  have hzy : y ≤ z := sub_nonneg.mp (step_range F hy).1.le
  have hz : 0 ≤ z := by linarith
  have hstep : z-y ≤ 2*c := step_ceiling F hy
  have hu : areaCost F n = 2 * V^3 * perSite d (2*b) := by
    unfold areaCost V b
    push_cast
    ring
  rw [hu]
  rcases le_total y b with hl | hl
  · have hsmall : z ≤ 2*b := by
      have ht : 2*c ≤ b := by
        change 2*c ≤ 1 + 4*c*n
        nlinarith
      linarith
    have nn : 0 ≤ swapDefect4D G F.wilsonPlaq y (2*n) :=
      (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg _ _
    exact (sub_le_self _ nn).trans (area_bound F (2*n) hz (by positivity) hsmall)
  · refine (increment_bound F (2*n) hb hl hzy).trans ?_
    have hV : 0 ≤ V := by unfold V; positivity
    have hfactor : (z-y)/b * V ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      refine (mul_le_mul_of_nonneg_right hstep hV).trans ?_
      change 2*c * (2*((2*n : ℕ) : ℝ)) ≤ 2 * (1+4*c*n)
      push_cast
      linarith
    calc
      _ = ((z-y)/b * V) * V^3 * perSite d b := by unfold V z; ring
      _ ≤ 2 * V^3 * perSite d (2*b) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfactor (by positivity))
          (perSite_mono d (by linarith : b ≤ 2*b)) (perSite_pos d b).le (by positivity)

theorem uniform_signed (n : ℕ) [NeZero n] (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (hc : swapDefect4D G F.wilsonPlaq y n ≤ 1/80) :
    let D := swapDefect4D G F.wilsonPlaq
    D (carrierTwoLoopStep F y) (2*n) - D y n ≤ areaCost F n - D y n / 2 := by
  dsimp only
  linarith [half_drop F y n hc, uniform_upper F n y hy]

theorem uniform_matching (n : ℕ) [NeZero n] (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (hc : swapDefect4D G F.wilsonPlaq y n ≤ 1/80) (aSeq : ℕ → ℝ) :
    meanMatching F.wilsonPlaq aSeq (carrierTwoLoopStep F y) y n 0 ≤
      areaCost F n - swapDefect4D G F.wilsonPlaq y n / 2 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hh := step_range F hy
  unfold stepSize at hh
  rw [← swapDefect4D_oneStep_sub_eq_meanMatching hs aSeq
    (by linarith : 0 ≤ carrierTwoLoopStep F y) (by linarith : 0 ≤ y) n 0,
    Nat.zero_add, pow_one, pow_zero, one_mul]
  exact uniform_signed F n y hy hc

end
end Aperanton.SignedWilson
