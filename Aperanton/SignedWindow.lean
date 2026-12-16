/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedDensity

/-!
# Both signs of the change of the comparison, and the step at the two-loop coupling on a window

Namespace `Aperanton.SignedWilson`. `capacity F y = y / (81920 c perSite d y)`.

## What it proves
* `increment_abs`: for every side `m` and `0 < y ≤ z`,
  `|D z m - D y m| ≤ ((z - y) / y) (2 m)⁴ perSite d y`.
* `capacity_unbounded`: `capacity F y → ∞` as `y → ∞`.
* `uniform_window`: for `y ≥ 4 c` and `n⁴ ≤ capacity F y`,
  `|D (T y) (2 n) - D y (2 n)| ≤ 1/160`.
* `signed_window`: if moreover `D y n ≤ 1/80`, then for every stiffness sequence
  `meanMatching F.wilsonPlaq aSeq (T y) y n 0 ≤ 1/80 - D y n`. The signed mean on the left is
  `D (T y) (2 n) - D y n` (`swapDefect4D_oneStep_sub_eq_meanMatching`).
* `cold_step_on_window`: for `y ≥ 4 c`, `n⁴ ≤ capacity F y` and `D y n ≤ 1/80`:
  `D (T y) (2 n) ≤ 1/80`. The box of the doubled side is cold at the two-loop coupling.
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

/-- The other sign uses the half-box loss. Its factor of two exactly compensates
for the smaller volume. This estimate holds with no cold input. -/
theorem increment_abs (m : ℕ) [NeZero m] {y z : ℝ} (hy : 0 < y) (hz : y ≤ z) :
    |swapDefect4D G F.wilsonPlaq z m - swapDefect4D G F.wilsonPlaq y m| ≤
      (z-y)/y * ((2*(m:ℝ))^4 * perSite d y) := by
  refine abs_le.mpr ⟨?_, increment_bound F m hy le_rfl hz⟩
  rw [box_loss F _ (hy.le.trans hz), box_loss F _ hy.le]
  have h := (loss_step F (boxHalf4D m) hy le_rfl hz).trans
    (mul_le_mul_of_nonneg_left (loss_le F (boxHalf4D m) hy)
      (div_nonneg (sub_nonneg.mpr hz) hy.le))
  have hp : ((∏ i, boxHalf4D m i : ℕ) : ℝ) = (2*(m:ℝ))^4 / 2 := by
    simp [boxHalf4D, Fin.prod_univ_four]
    ring
  rw [hp] at h
  linarith [loss_mono F (boxFull4D m) hz]

def capacity (y : ℝ) := y / (81920 * faithfulOneLoopSlope F * perSite d y)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem capacity_unbounded : Tendsto (capacity F) atTop atTop := by
  let c := faithfulOneLoopSlope F
  let r := ((d*(d*2):ℕ) : ℝ)
  let A := 96 + 4*r*(2*(d:ℝ)+1)
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (max b 0 * (81920*c*A)))] with y hy h
  have ht : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hl : Real.log (cells d y) ≤ 2*(d:ℝ)*Real.sqrt y + 1 := by
    refine (Real.log_le_self (by positivity : (0:ℝ) ≤ cells d y)).trans ?_
    unfold cells
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hu : perSite d y ≤ A * Real.sqrt y := by
    refine (add_le_add (show (96:ℝ) ≤ 96 * Real.sqrt y by linarith)
      (mul_le_mul_of_nonneg_left (hl.trans (add_le_add le_rfl ht)) (by positivity : 0 ≤ 4*r))).trans ?_
    unfold A
    exact le_of_eq (by ring)
  have hp := perSite_pos d y
  change b ≤ y/(81920*c*perSite d y)
  refine (le_max_left b 0).trans ((le_div_iff₀ (by positivity : 0 < 81920*c*perSite d y)).mpr ?_)
  calc
    _ ≤ max b 0 * (81920*c*(A*Real.sqrt y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (le_max_right _ _)
    _ = max b 0 * (81920*c*A) * Real.sqrt y := by ring
    _ ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg y)
    _ = y := Real.mul_self_sqrt (by linarith)

/-- Two-sided control of the change at the doubled box, uniformly over a growing
range of sides. The initial defect may be arbitrarily large. -/
theorem uniform_window (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (n : ℕ) [NeZero n] (hn : (n:ℝ)^4 ≤ capacity F y) :
    |swapDefect4D G F.wilsonPlaq (carrierTwoLoopStep F y) (2*n) -
      swapDefect4D G F.wilsonPlaq y (2*n)| ≤ 1/160 := by
  let c := faithfulOneLoopSlope F
  let z := carrierTwoLoopStep F y
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hy' : 0 < y := by change 4*c ≤ y at hy; linarith
  have hp := perSite_pos d y
  have he : z-y ≤ 2*c := step_ceiling F hy
  have hz : y ≤ z := sub_nonneg.mp (step_range F hy).1.le
  have hs : (n:ℝ)^4 * (81920*c*perSite d y) ≤ y := (le_div_iff₀ (by positivity)).mp hn
  refine (increment_abs F (2*n) hy' hz).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hy']
  push_cast
  linarith [mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (2*(2*(n:ℝ)))^4 * perSite d y)]

theorem signed_window (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (n : ℕ) [NeZero n] (hn : (n:ℝ)^4 ≤ capacity F y)
    (hc : swapDefect4D G F.wilsonPlaq y n ≤ 1/80) (aSeq : ℕ → ℝ) :
    meanMatching F.wilsonPlaq aSeq (carrierTwoLoopStep F y) y n 0 ≤
      1/80 - swapDefect4D G F.wilsonPlaq y n := by
  have hh := step_range F hy
  unfold stepSize at hh
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  rw [← swapDefect4D_oneStep_sub_eq_meanMatching hs aSeq
    (by linarith : 0 ≤ carrierTwoLoopStep F y) (by linarith : 0 ≤ y) n 0,
    Nat.zero_add, pow_one, pow_zero, one_mul]
  linarith [half_drop F y n hc, (abs_le.mp (uniform_window F y hy n hn)).2]

/-- For `y ≥ 4 c` and a side `n` with `n⁴ ≤ capacity F y`: if the box of the side `n` is cold at
    `y`, the box of the side `2 n` is cold at the two-loop coupling `T y`. -/
theorem cold_step_on_window (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (n : ℕ) [NeZero n] (hn : (n:ℝ)^4 ≤ capacity F y)
    (hc : swapDefect4D G F.wilsonPlaq y n ≤ 1/80) :
    swapDefect4D G F.wilsonPlaq (carrierTwoLoopStep F y) (2*n) ≤ 1/80 := by
  linarith [half_drop F y n hc, (abs_le.mp (uniform_window F y hy n hn)).2]

end
end Aperanton.SignedWilson
