/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SparseWilsonResponse4D
import Aperanton.RepairedWall1ClayCompleteBridge4D

/-!
# A cold orbit from one cold box and the tests of the moments of the action, and the test in
# the form of a bound of the slope of the comparison

Namespace `Aperanton.ColdOrbitFromTheMomentTestsAndTheSlopeFormOfTheTest4D`.

Root 1405 (`SparseWilsonResponse4D`, `eventual_cold_step`) proves, for all large `j`: a cold
box of the side `2 ^ j M` at the setting `y` and the test
`directEstimate F M k ε q y h j + 6 bound M k q j ≤ 1/1200` give a cold box of the doubled side
at `y + h`. Root 1406 (`RepairedWall1ClayCompleteBridge4D`) takes a cold route
`Wall1GroundedColdRoute4D F` as its first hypothesis. This module applies the step of root 1405
along the two-loop orbit and concludes the cold route of root 1406.

## The statements
* `coldRoute_of_cold_rung_and_moment_tests`: for all large `j₀`, a cold box at the rung `j₀` of
  the two-loop orbit and the test at every rung `j ≥ j₀` give `Wall1GroundedColdRoute4D F`.
* `moment_test_of_rise`: for all large `j`, the test at `(y, h)` follows from
  `A (y + h) - A y + 15 bound ≤ 1/1200`, `A` the comparison at the fixed side `2 ^ j M`.
* `rise_le_of_slope_le`: the rise of the comparison at a fixed side over `[y, y + h]` is at
  most `S h` when its slope `Klitys.defectSlope` is at most `S` on `[y, y + h]`.
* `coldRoute_of_cold_rung_and_slope_bounds`: for all large `j₀`, a cold box at the rung `j₀`
  and, at every rung `j ≥ j₀`, a bound `S` of the slope of the comparison at the side
  `2 ^ j M` on the step of the orbit with `S h + 15 bound ≤ 1/1200`, give
  `Wall1GroundedColdRoute4D F`.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.SparseWilson Aperanton.SparseResponse
open Aperanton.RepairedWall1ClayCompleteBridge4D

namespace Aperanton.ColdOrbitFromTheMomentTestsAndTheSlopeFormOfTheTest4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

/-! ## Section 1. The two-loop orbit -/

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The two-loop orbit of root 1406 is the orbit of the explicit step. -/
theorem twoLoopOrbitOf_eq_twoLoopOrbit (x : ℝ) (j : ℕ) :
    twoLoopOrbitOf F x j = twoLoopOrbit (faithfulOneLoopSlope F) x j := rfl

/-- The orbit from a point of the orbit. -/
theorem twoLoopOrbit_of_twoLoopOrbit (c x : ℝ) (m j : ℕ) :
    twoLoopOrbit c (twoLoopOrbit c x j) m = twoLoopOrbit c x (m + j) :=
  (Function.iterate_add_apply (twoLoopStep c) m j x).symm

/-- The orbit is at least the rung times the one-loop step. -/
theorem twoLoopOrbit_mul_log_le {x : ℝ} (hx : 0 < x) (j : ℕ) :
    faithfulOneLoopSlope F * Real.log 2 * (j : ℝ) ≤
      twoLoopOrbit (faithfulOneLoopSlope F) x j := by
  have hc : 0 < faithfulOneLoopSlope F :=
    ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  rw [mul_comm]
  exact (le_add_of_nonneg_left hx.le).trans (twoLoopOrbit_ge_linear hc hx j)

/-- The increment of the two-loop step at a positive setting is nonnegative. -/
theorem caswellJonesDyadicIncrement_nonneg_of_pos {y : ℝ} (hy : 0 < y) :
    0 ≤ caswellJonesDyadicIncrement F y := by
  have hc : 0 < faithfulOneLoopSlope F :=
    ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change 0 ≤ faithfulOneLoopSlope F * Real.log 2 +
    ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) / y
  exact add_nonneg (mul_nonneg hc.le hlog.le)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc.le 2)) hlog.le) hy.le)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The next point of the orbit is the point plus the increment of the two-loop step. -/
theorem twoLoopOrbit_succ_eq_add_increment (x : ℝ) (j : ℕ) :
    twoLoopOrbit (faithfulOneLoopSlope F) x (j + 1) =
      twoLoopOrbit (faithfulOneLoopSlope F) x j +
        caswellJonesDyadicIncrement F (twoLoopOrbit (faithfulOneLoopSlope F) x j) :=
  (twoLoopOrbit_succ (faithfulOneLoopSlope F) x j).trans
    (carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement F
      (twoLoopOrbit (faithfulOneLoopSlope F) x j))

/-! ## Section 2. The cold orbit from one cold box and the tests -/

/-- **A COLD ORBIT FROM ONE COLD BOX AND THE TESTS OF THE MOMENTS.** Let `x, ε, q > 0`, let
    `y_j` be the two-loop orbit from `x` and `k = cap ε (c₁ log 2) q`. For all large `j₀`: if
    the box of the side `2 ^ j₀ M` is cold at `y_{j₀}`, and at every rung `j ≥ j₀` the test
    `directEstimate F M k ε q y_j h_j j + 6 bound M k q j ≤ 1/1200` holds, `h_j` the increment
    of the two-loop step at `y_j`, then the box of the side `2 ^ j M` is cold at `y_j` for
    every `j ≥ j₀`, and `Wall1GroundedColdRoute4D F` holds. -/
theorem coldRoute_of_cold_rung_and_moment_tests (M : ℕ) [NeZero M] {x ε q : ℝ}
    (hx : 0 < x) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ j₀ : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (twoLoopOrbit (faithfulOneLoopSlope F) x j₀)
        (2 ^ j₀ * M) ≤ 1 / 80 →
      (∀ j : ℕ, j₀ ≤ j →
        directEstimate F M (cap ε (faithfulOneLoopSlope F * Real.log 2) q) ε q
            (twoLoopOrbit (faithfulOneLoopSlope F) x j)
            (caswellJonesDyadicIncrement F (twoLoopOrbit (faithfulOneLoopSlope F) x j)) j +
          6 * bound M (cap ε (faithfulOneLoopSlope F * Real.log 2) q) q j ≤ 1 / 1200) →
      Wall1GroundedColdRoute4D F := by
  have hc : 0 < faithfulOneLoopSlope F :=
    ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < faithfulOneLoopSlope F * Real.log 2 :=
    mul_pos hc (Real.log_pos (by norm_num))
  have hE : ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ,
      faithfulOneLoopSlope F * Real.log 2 * (j : ℝ) ≤ y → 0 ≤ h →
      swapDefect4D G F.wilsonPlaq y (2 ^ j * M) ≤ 1 / 80 →
      directEstimate F M (cap ε (faithfulOneLoopSlope F * Real.log 2) q) ε q y h j +
        6 * bound M (cap ε (faithfulOneLoopSlope F * Real.log 2) q) q j ≤ 1 / 1200 →
      swapDefect4D G F.wilsonPlaq (y + h) (2 * (2 ^ j * M)) ≤ 1 / 80 :=
    eventual_cold_step F M hε hs hq
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hE
  refine eventually_atTop.mpr ⟨J, fun j₀ hj₀ hcold htest ↦ ?_⟩
  have hy0 : ∀ j, 0 < twoLoopOrbit (faithfulOneLoopSlope F) x j := fun j ↦
    twoLoopOrbit_pos hc hx j
  have hall : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq
      (twoLoopOrbit (faithfulOneLoopSlope F) x (m + j₀)) (2 ^ (m + j₀) * M) ≤ 1 / 80 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_add]
      exact hcold
    | succ m ih =>
      have h := hJ (m + j₀) (le_trans hj₀ (Nat.le_add_left j₀ m))
        (twoLoopOrbit (faithfulOneLoopSlope F) x (m + j₀))
        (caswellJonesDyadicIncrement F (twoLoopOrbit (faithfulOneLoopSlope F) x (m + j₀)))
        (twoLoopOrbit_mul_log_le F hx (m + j₀))
        (caswellJonesDyadicIncrement_nonneg_of_pos F (hy0 (m + j₀))) ih
        (htest (m + j₀) (Nat.le_add_left j₀ m))
      rw [show m + 1 + j₀ = m + j₀ + 1 by omega, twoLoopOrbit_succ_eq_add_increment F x (m + j₀),
        show 2 ^ (m + j₀ + 1) * M = 2 * (2 ^ (m + j₀) * M) by ring]
      exact h
  refine Wall1GroundedColdRoute4D.from_cold_orbit (2 ^ j₀ * M)
    (twoLoopOrbit (faithfulOneLoopSlope F) x j₀)
    (Nat.mul_pos (Nat.two_pow_pos j₀) (NeZero.pos M)) (hy0 j₀) fun m ↦ ?_
  rw [twoLoopOrbitOf_eq_twoLoopOrbit F, twoLoopOrbit_of_twoLoopOrbit,
    show 2 ^ m * (2 ^ j₀ * M) = 2 ^ (m + j₀) * M by ring]
  exact hall m

/-! ## Section 3. The test in the form of a bound of the slope of the comparison -/

/-- **The test from the rise of the comparison at a fixed side.** For all large `j`: at
    `s j ≤ y` and `h ≥ 0`, if the rise of the comparison of the side `2 ^ j M` from `y` to
    `y + h`, plus `15 bound M k q j`, is at most `1/1200`, then the test of
    `eventual_cold_step` holds. -/
theorem moment_test_of_rise (M : ℕ) [NeZero M] {ε s q : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ, s * (j : ℝ) ≤ y → 0 ≤ h →
      swapDefect4D G F.wilsonPlaq (y + h) (2 ^ j * M) -
          swapDefect4D G F.wilsonPlaq y (2 ^ j * M) + 15 * bound M (cap ε s q) q j ≤
        1 / 1200 →
      directEstimate F M (cap ε s q) ε q y h j + 6 * bound M (cap ε s q) q j ≤ 1 / 1200 := by
  have hE : ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ, s * (j : ℝ) ≤ y → 0 ≤ h →
      directEstimate F M (cap ε s q) ε q y h j - 9 * bound M (cap ε s q) q j ≤
          swapDefect4D G F.wilsonPlaq (y + h) (2 ^ j * M) -
            swapDefect4D G F.wilsonPlaq y (2 ^ j * M) ∧
        swapDefect4D G F.wilsonPlaq (y + h) (2 ^ j * M) -
            swapDefect4D G F.wilsonPlaq y (2 ^ j * M) ≤
          directEstimate F M (cap ε s q) ε q y h j + 6 * bound M (cap ε s q) q j :=
    eventual_direct F M hε hs hq
  filter_upwards [hE] with j hj y h hy hh hrise
  have h1 := (hj y h hy hh).1
  linarith

/-- **The rise of the comparison at a fixed side from a bound of its slope.** For a positive
    setting `y`, `h ≥ 0` and a side `N > 0`: if the slope of the comparison in the setting is
    at most `S` on `[y, y + h]`, the comparison at `y + h` is at most the comparison at `y`
    plus `S h`. -/
theorem rise_le_of_slope_le {N : ℕ} (hN : 0 < N) {y h S : ℝ} (hy : 0 < y) (hh : 0 ≤ h)
    (hS : ∀ t ∈ Set.Icc y (y + h), Klitys.defectSlope F.wilsonPlaq t N ≤ S) :
    swapDefect4D G F.wilsonPlaq (y + h) N - swapDefect4D G F.wilsonPlaq y N ≤ S * h := by
  have hderiv : ∀ t ∈ Set.Icc y (y + h),
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G F.wilsonPlaq b N)
        (Klitys.defectSlope F.wilsonPlaq t N) t := fun t ht ↦
    hasDerivAt_swapDefect4D F.continuous_wilsonPlaq (hy.trans_le ht.1) hN
  have h1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc y (y + h))
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hS t (interior_subset ht))
    y (Set.left_mem_Icc.mpr (by linarith)) (y + h) (Set.right_mem_Icc.mpr (by linarith))
    (by linarith)
  have e : y + h - y = h := by ring
  rw [e] at h1
  exact h1

/-- **The test from a bound of the slope of the comparison.** For all large `j`: at
    `s j ≤ y` and `h ≥ 0`, if the slope of the comparison of the side `2 ^ j M` is at most `S`
    on `[y, y + h]` and `S h + 15 bound M k q j ≤ 1/1200`, then the test of
    `eventual_cold_step` holds. -/
theorem moment_test_of_slope_le (M : ℕ) [NeZero M] {ε s q : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ y h S : ℝ, s * (j : ℝ) ≤ y → 0 ≤ h →
      (∀ t ∈ Set.Icc y (y + h), Klitys.defectSlope F.wilsonPlaq t (2 ^ j * M) ≤ S) →
      S * h + 15 * bound M (cap ε s q) q j ≤ 1 / 1200 →
      directEstimate F M (cap ε s q) ε q y h j + 6 * bound M (cap ε s q) q j ≤ 1 / 1200 := by
  filter_upwards [moment_test_of_rise F M hε hs hq, eventually_ge_atTop 1] with j hj h1
  intro y h S hy hh hS hle
  have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast h1
  have hy' : 0 < y := (mul_pos hs hjp).trans_le hy
  have hr := rise_le_of_slope_le F (Nat.mul_pos (Nat.two_pow_pos j) (NeZero.pos M)) hy' hh hS
  exact hj y h hy hh (by linarith)

/-- **A COLD ORBIT FROM ONE COLD BOX AND BOUNDS OF THE SLOPE OF THE COMPARISON.** Let
    `x, ε, q > 0`, `y_j` the two-loop orbit from `x`, `k = cap ε (c₁ log 2) q`. For all large
    `j₀`: if the box of the side `2 ^ j₀ M` is cold at `y_{j₀}`, and at every rung `j ≥ j₀`
    there is `S` with the slope of the comparison of the side `2 ^ j M` at most `S` on
    `[y_j, y_{j+1}]` and `S (y_{j+1} - y_j) + 15 bound M k q j ≤ 1/1200`, then
    `Wall1GroundedColdRoute4D F` holds. -/
theorem coldRoute_of_cold_rung_and_slope_bounds (M : ℕ) [NeZero M] {x ε q : ℝ}
    (hx : 0 < x) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ j₀ : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (twoLoopOrbit (faithfulOneLoopSlope F) x j₀)
        (2 ^ j₀ * M) ≤ 1 / 80 →
      (∀ j : ℕ, j₀ ≤ j → ∃ S : ℝ,
        (∀ t ∈ Set.Icc (twoLoopOrbit (faithfulOneLoopSlope F) x j)
            (twoLoopOrbit (faithfulOneLoopSlope F) x (j + 1)),
          Klitys.defectSlope F.wilsonPlaq t (2 ^ j * M) ≤ S) ∧
        S * caswellJonesDyadicIncrement F (twoLoopOrbit (faithfulOneLoopSlope F) x j) +
          15 * bound M (cap ε (faithfulOneLoopSlope F * Real.log 2) q) q j ≤ 1 / 1200) →
      Wall1GroundedColdRoute4D F := by
  have hc : 0 < faithfulOneLoopSlope F :=
    ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < faithfulOneLoopSlope F * Real.log 2 :=
    mul_pos hc (Real.log_pos (by norm_num))
  filter_upwards [coldRoute_of_cold_rung_and_moment_tests F M hx hε hq,
    eventually_forall_ge_atTop.mpr (moment_test_of_slope_le F M hε hs hq)] with j₀ h1 h2
  intro hcold hslope
  refine h1 hcold fun j hj ↦ ?_
  obtain ⟨S, hS, hle⟩ := hslope j hj
  rw [twoLoopOrbit_succ_eq_add_increment F x j] at hS
  exact h2 j hj _ _ S (twoLoopOrbit_mul_log_le F hx j)
    (caswellJonesDyadicIncrement_nonneg_of_pos F (twoLoopOrbit_pos hc hx j)) hS hle

end

end Aperanton.ColdOrbitFromTheMomentTestsAndTheSlopeFormOfTheTest4D
