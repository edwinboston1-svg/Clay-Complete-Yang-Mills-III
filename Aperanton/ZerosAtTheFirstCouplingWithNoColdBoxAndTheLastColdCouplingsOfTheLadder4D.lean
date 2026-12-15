/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.WilsonExcitedTrace4D
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The zeros at the first coupling with no cold box, and the last cold couplings of the ladder

The statements of `ComplexCouplingStripTwoConstants4D`,
`ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D` and
`ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D`, each in the
form that names the zeros of the two partition functions, and what they give for the last cold
couplings of a compact connected simple Lie group.

* `swapDefect4D_le_twoConstants_of_no_zero`: the two constants on a disc free of zeros. If
  neither partition function of the side `L` has a zero in the open disc of radius `R` about a
  real `β₀`, and the comparison of the side `L` is at most `ε` on `[β₀ - r, β₀]`, `0 < r < R`,
  `0 ≤ β₀ - r`, then at every `β₁` of `(β₀, β₀ + r)` it is at most `ε ^ (1 - θ) * M ^ θ`, with
  `θ = (4 / π) arctan √((β₁ - β₀) / r)` in `(0, 1)` and
  `M = A (β₀; L) + 384 d L ^ 4 (β₀ + R) r / (R - r)`.
* `exists_cold_side_on_next_segment_of_no_zero`: the step. A segment `[β₀ - r, β₀]` on which
  the box of one side `2 ^ k₀ * M` is cold, and a disc of radius `R > r` about `β₀` free of
  zeros of the two partition functions of the sides `2 ^ k * M` for the `k` of an infinite
  set: every coupling of `(β₀, β₀ + r)` is cold at one of those sides.
* `exists_first_noncold_with_zeros_at_all_large_sides`: a coupling with no cold box lies at or
  above a first such coupling `βc > 1 / (430 d)`. Every coupling below `βc` has a cold box, no
  box is cold at `βc`, a box of the side `N` cold at `b < βc` has `1638400 d N ^ 4 (βc - b) > 1`,
  and in every disc of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r` and `βc` in
  `(β₀, β₀ + r)`, for every base side `M`, a partition function of the side `2 ^ k * M` has a
  zero for every `k` from some `k₀` on.
* `mem_coldSet_of_zeros_away_from_every_coupling`: if every positive coupling lies in
  `(β₀, β₀ + r)` for a disc of radius `R > r` about a real `β₀`, `0 ≤ β₀ - r`, free of zeros of
  the two partition functions of the sides `2 ^ k * M` for the `k` of an infinite set, then
  every coupling has a cold box.
* `eventually_le_lastColdOf_of_mem_coldSet`, `eventually_le_lastColdScheduleOf_of_mem_coldSet`:
  for a compact connected simple Lie group, the last cold coupling of every side from some
  side on, and of every rung of the ladder of a base side from some rung on, is at or above
  every coupling that has a cold box.
* `tendsto_lastColdOf_of_zeros_away_from_every_coupling`,
  `tendsto_lastColdScheduleOf_of_zeros_away_from_every_coupling`: with the zeros away from
  every positive coupling in that sense, the last cold couplings tend to infinity along all
  sides and along the ladder of every base side.
* `Aperanton.ZerosAtEverySide`: the same at EVERY large side. `hasBoxZero C L U` says that the
  partition function of the half box or of the full box of the side `L` has a zero in the set
  `U` of complex couplings. `all_sides_on_disc`: a cold segment `[b - r, b]`, `0 ≤ b - r`, and a
  coupling of `(b, b + r)` with no cold box put a zero in the disc of radius `R > r` about `b` at
  every large side. `all_sides_at_first_failure`: at a coupling `x > 0` with no cold box below
  which every coupling has one, every disc about `x` holds a zero at every large side.
  `cold_at_every_large_side_of_no_zero`: the step at every large side, in the positive form.
  `every_coupling_of_arbitrary_frequent_sides`: if every coupling `x > 0` has a disc about it
  free of zeros at infinitely many sides, of any kind, then every coupling has a cold box.
  `tendsto_lastColdOf_of_zero_free_discs_at_frequent_sides`,
  `tendsto_lastColdScheduleOf_of_zero_free_discs_at_frequent_sides`: under that hypothesis the
  last cold couplings of a compact connected simple Lie group tend to infinity along all sides
  and along the ladder of every base side.
* `Aperanton.SurvivingZeros`: the count. A coupling `z` survives at the side `L` when twice the
  order of vanishing at `z` of the partition function of the half box differs from the order of
  vanishing of the partition function of the full box (zeros whose orders stand as one to two
  cancel in the comparison); `survivorCount C L U` is the number of the surviving couplings of
  `U`. `strip_zeros`, `regularized_ratio`, `wilson_regular`: on a disc about a real coupling
  `2 Z_half' / Z_half - Z_full' / Z_full`, times the product over the surviving zeros `a` of
  `(z - a) / (2 r)`, is holomorphic and at most `M L ^ 4`. `cold_of_few_survivors`: a stretch
  `[b - ρ, b]` of positive couplings with cold boxes and a coupling `x` of `(b, b + ρ)`: there
  is `c > 0` such that at every large side `L` a count `k` in the disc of radius `2 ρ` about `b`
  with `k log L ≤ c L` gives a cold box of the side `L` at `x`. `survivors_at_first_failure`: at
  a first coupling with no cold box, in every disc about it `k log L > c L` at every large side.
  `every_coupling_of_sparse_survivors`: if every coupling `x > 0` has a disc in which, for every
  `η > 0`, `k log L ≤ η L` at infinitely many sides, every coupling has a cold box.
  `cold_point_of_linearly_few_survivors`: a stretch `[c - ρ, c + ρ]` of positive couplings with
  cold boxes and an interval `[p, q]` within `a ≥ ρ` of `c`: there is `κ > 0` such that at every
  large side `L` a count at most `κ L` in the disc of radius `12 a` about `c` gives a cold box of
  the side `L` at a coupling of `[p, q]` (`annulus_bound`, `disc_of_diameter`,
  `small_on_large_disc`: from the cold stretch to a disc; `exists_far_interval`: an interval far,
  in the product, from finitely many reals; `ratio_along_segment`, `ratio_along_path`,
  `path_step`: along a path that avoids the zeros). `linearly_many_survivors_of_bounded_cold`:
  if the couplings with a cold box are bounded above, the count in every disc about their
  supremum exceeds `κ L` at every large side. `unboundedCold_of_linearly_sparse_survivors`: if
  every coupling `x > 0` has a disc in which, for every `κ > 0`, the count is at most `κ L` at
  infinitely many sides, cold boxes exist at unbounded couplings.
  `tendsto_lastColdOf_of_sparse_survivors`, `tendsto_lastColdScheduleOf_of_sparse_survivors`,
  `tendsto_lastColdOf_of_linearly_sparse_survivors`,
  `tendsto_lastColdScheduleOf_of_linearly_sparse_survivors`: under either hypothesis the last
  cold couplings of a compact connected simple Lie group tend to infinity along all sides and
  along the ladder of every base side. `contourMoment`, `moment_formula`, `hankel_rank`,
  `contour_rank`: the moments on a circle of a function with `k` simple poles of nonzero weights
  form a Hankel matrix of rank `k`. `ratio_poles`, `wilson_poles`: off the zeros of the two boxes
  `2 Z_half' / Z_half - Z_full' / Z_full = g + ∑ mₐ / (z - a)`, the sum over the surviving zeros
  `a` of a disc, `g` holomorphic there, `mₐ` twice the order of the half box at `a` less the order
  of the full box. `survivor_rank`: on a circle about a real coupling through no zero of the two
  boxes, the matrix of the moments of the orders `i + j`, `i, j < k`, of that function has rank
  `k`, the number of the surviving zeros inside the circle.
* `Aperanton.FiniteWilsonOrbit`: the orbit of the explicit two-loop step `t ↦ t + a + b / t`,
  `a = c₁ log 2`, `b = (51 / 121) c₁ ^ 2 log 2`, of the faithful carrier of a compact connected
  simple Lie group, and the readings of the dyadic boxes along it. `response C N z` is the real
  part of `2 Z_half' / Z_half - Z_full' / Z_full` of the side `N` at a real coupling `z`.
  `failed_step`: if the box of the side `N` is cold at `x > 0` and the box of the side `2 N` is
  not cold at `y > x`, some `z` of `(x, y)` has the swap defect of the side `2 N` strictly
  between `1 / 160` and `1 / 80` and `(y - x)` times the response of the side `2 N` above
  `1 / 160`. `response_eq_defectSlope`, `failed_step_slope`: at a positive coupling the response
  is `defectSlope`, twice the mean action of the half box less the mean action of the full box,
  and the failed doubling in that form. `orbit`, `reading`, `orbit_increases`. `finite_iff`: on
  a compact set of positive
  couplings and a fixed base side, a coupling with every reading up to the rung `n` at most
  `1 / 80 + 1 / (n + 1)` at every horizon `n` exists if and only if one coupling has every
  reading at most `1 / 80`. `cold_sequence_of_finite`: the former gives a cold sequence with
  summable two-loop steps. `orbit_or_uniform_failure`: on a base side `M ≥ 13728` and a compact
  set of positive couplings below the ceiling of the entry box, either one coupling has every
  reading at most `1 / 80`, or at one horizon every coupling has a first failed doubling with
  the band and the response of `failed_step`. `uniform_separation`: for `0 < b ≤ a ^ 2`,
  `2 q ^ 2 ≤ b` and `a q ≤ b`, two couplings of `(0, q]` keep at least half of their distance
  under every iterate of the step. `seed_interval`: there is `q > 0`, `q ≤ 1 / (24 d)`, with
  that property for the orbits from `[q / 2, q]`. `widthTest M q`: at every horizon the seeds
  of `[q / 2, q]` that fail by more than `1 / (n + 1)` are covered by the preimages, under
  iterates of the step, of finitely many intervals of total length below `q / 4`.
  `cold_sequence_of_width`, `exists_seed_interval_cold_sequence_of_width`: the width test on
  the seed interval gives a cold sequence with summable two-loop steps.
  `exists_seed_interval_groundedGap_of_width`: with the four statements on the fields along
  cold two-loop schedules, the width test gives a grounded theory whose gap is
  `log (20 / 17) / ℓ_conf`.
* `Aperanton.LastColdCorrelation`: `general_lastCold_gap_le_of_surviving_correlation`,
  `general_lastCold_gap_le_of_eventually_surviving_correlation`. In the datum of the time-slice
  fields of a compact connected simple Lie group read along the last cold couplings of the
  ladder of a base side `M`, a centred observable of positive time whose lattice states along
  the rungs have the reflected pairing with itself at most `B` and the reflected pairing with
  its translate by `t > 0` at least `ε > 0` gives a state orthogonal to the vacuum that is not
  zero, and `(13 / 80) / (M a_UV) ≤ log (B / ε) / t`.
* `Aperanton.ClassicalGluing`: the transfer weight between opposite slices of one torus.
  `slab`, `gluing`, `slice_CS`, `slab_trace`, `square`: the slab of `n + 1` layers of a finite
  family of continuous features, its gluing law, and the traces of the powers of the Gram
  matrix. `transfer R β M K n`: the slab of the gauge-averaged features of a slice;
  `poly_gluing`: the integral of its diagonal and the integral of its square are the truncated
  partition functions of `n + 1` and of `2 (n + 1)` layers; `transfer_nonneg`. Three tests of
  the transfer weight of `N` layers on the slice of the side `4 N`, each asked at truncation
  degrees beyond every bound, each giving a cold box of the side `2 N`: `factorTest`,
  `wilson_factor` (two functions `f`, `g` of unit square integral whose overlap with the weight
  has a square of at least `161 / 162` of the integral of its square: the comparison is at most
  `323 / 25921`; `overlap_fourth`, `product_error`, `projection_error`); `productTest`,
  `wilson_product`, `hot_obstruction` (the relative entropy of the two-slice density against a
  product density is at most `b`: the comparison is at most `2 b`; `defect_le_entropy`);
  `badShare`, `cold_of_badShare` (the pairs of slices at which the square of the weight of
  `2 N` layers is below `161 / 162` of the product of its diagonal values have a share of at
  most `1 / 161`; `pair_bound`). `referenceTest`, `factor_of_reference_pair`,
  `factorTest_of_referenceTest`, `wilson_reference`: two reference slices `u`, `v` with
  `w u v > 0` and the integral of the square of `w x z · w u v - w x v · w u z` at most
  `1 / 162` of the integral of `w ^ 2` times `(w u v) ^ 2` give the factor test.
  `sq_sub_le_of_share`, `reference_of_pointwise_share`, `referenceTest_of_pointwise_share`,
  `wilson_pointwise_share`: if `|w x z · w u v - w x v · w u z| ≤ η (w x z · w u v + w x v · w u z)`
  at all pairs of slices `x`, `z`, with `0 ≤ η ≤ 1 / 27`, the reference test holds at `u`, `v`,
  and the comparison of the side `2 N` is at most `323 / 25921`.
  `sliceTest`, `step_of_sliceTest`, `sequence_of_sliceTests`, `sequence_of_referenceTests` (the
  reference test alone, at every rung reached cold): slice tests at the next coupling
  of the orbit, at every rung up to which the readings are cold to within `1 / (m + 1)`, for
  one seed at every horizon `m`, give a cold sequence with summable two-loop steps;
  `grounded_of_sliceTests`: with the four statements on the fields, a grounded theory whose gap
  is `log (20 / 17) / ℓ`. `twoState_fixed`, `twoState_moving`: the control on two states, in
  which positivity, one limit of the totals and the exact squaring of the excess at every
  fixed ratio stand beside a comparison above `1 / 80` along the lengths.
-/

set_option autoImplicit false

namespace Aperanton.ZerosAndTheLadder

open Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D
open Aperanton.ZerosAccumulate

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-! ## ZL1. The two constants on a disc free of zeros -/

/-- **ZL1.** THE TWO CONSTANTS ON A DISC FREE OF ZEROS. For a carrier: if neither partition
    function of the side `L` has a zero in the open disc of radius `R` about a real `β₀`, with
    `0 ≤ β₀ - r` and `0 < r < R`, and the comparison of the side `L` is at most `ε` on
    `[β₀ - r, β₀]`, then at every `β₁` of `(β₀, β₀ + r)` the comparison of the side `L` is at
    most `ε ^ (1 - θ) * M ^ θ`, where `θ = (4 / π) arctan √((β₁ - β₀) / r)` lies in `(0, 1)`
    and `M` is the comparison at `β₀` plus `384 d L ^ 4 (β₀ + R) r / (R - r)`. -/
theorem swapDefect4D_le_twoConstants_of_no_zero (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r β₁ ε : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R)
    (hβ₁ : β₁ ∈ Set.Ioo β₀ (β₀ + r)) (L : ℕ) [NeZero L]
    (hfree : ∀ z ∈ Metric.ball (β₀ : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D L) ≠ 0 ∧
        wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D L) ≠ 0)
    (hanchor : ∀ b ∈ Set.Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b L ≤ ε) :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
    let M_BC := swapDefect4D G C.wilsonPlaq β₀ L +
      384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r)
    θ ∈ Set.Ioo 0 1 ∧ swapDefect4D G C.wilsonPlaq β₁ L ≤ ε ^ (1 - θ) * M_BC ^ θ := by
  obtain ⟨P⟩ := (nonempty_zeroFreeLogPairOnBall_iff G C.continuous_wilsonPlaq L).mpr hfree
  exact complexDefect_slitDisc_twoConstants C hβ₀r hr hrR hβ₁ L P hanchor

/-! ## ZL2. The step -/

/-- **ZL2.** THE STEP. For a carrier: let the box of one side `2 ^ k₀ * M` be cold on
    `[β₀ - r, β₀]`, `0 ≤ β₀ - r`, `0 < r < R`, and let neither partition function of the side
    `2 ^ k * M` have a zero in the open disc of radius `R` about `β₀`, for the `k` of an
    infinite set `J`. Then every coupling `β₁` of `(β₀, β₀ + r)` is cold at a side `2 ^ k * M`
    with `k` in `J`. -/
theorem exists_cold_side_on_next_segment_of_no_zero (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r β₁ : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R)
    (hβ₁ : β₁ ∈ Set.Ioo β₀ (β₀ + r)) (M : ℕ) [NeZero M] (k₀ : ℕ)
    (hbase : ∀ b ∈ Set.Icc (β₀ - r) β₀,
      swapDefect4D G C.wilsonPlaq b (2 ^ k₀ * M) ≤ 1 / 80)
    {J : Set ℕ} (hJ : J.Infinite)
    (hfree : ∀ k ∈ J, ∀ z ∈ Metric.ball (β₀ : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
        wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0) :
    ∃ k ∈ J, swapDefect4D G C.wilsonPlaq β₁ (2 ^ k * M) ≤ 1 / 80 :=
  exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs C hβ₀r hr hrR hβ₁ M k₀ hbase hJ
    fun k hk ↦ (nonempty_zeroFreeLogPairOnBall_iff G C.continuous_wilsonPlaq (2 ^ k * M)).mpr
      (hfree k hk)

/-! ## ZL3. The first coupling with no cold box, and the zeros at it -/

/-- **ZL3.** A COUPLING WITH NO COLD BOX LIES AT OR ABOVE A FIRST ONE, AND THE ZEROS ARRIVE
    THERE. For a carrier, let `β₁` be cold at no side. Then there is `βc ≤ β₁`,
    `1 / (430 d) < βc`, such that every coupling below `βc` is cold at some side, `βc` is cold
    at no side, a box of the side `N` cold at `b < βc` has `1638400 d N ^ 4 (βc - b) > 1`, and
    in every disc of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r` and `βc` in
    `(β₀, β₀ + r)`, for every base side `M`, the partition function of the half box or that of
    the full box of the side `2 ^ k * M` has a zero for every `k` from some `k₀` on. -/
theorem exists_first_noncold_with_zeros_at_all_large_sides
    (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} (h : β₁ ∉ coldSet C) :
    ∃ βc : ℝ, βc ≤ β₁ ∧ 1 / (430 * (d : ℝ)) < βc ∧
      (∀ b : ℝ, b < βc → b ∈ coldSet C) ∧
      (∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N) ∧
      (∀ (b : ℝ) (N : ℕ), b < βc → 0 < N → swapDefect4D G C.wilsonPlaq b N ≤ 1 / 80 →
        1 < 1638400 * (d : ℝ) * (N : ℝ) ^ 4 * (βc - b)) ∧
      ∀ (β₀ R r : ℝ) (M : ℕ) [NeZero M], 0 ≤ β₀ - r → 0 < r → r < R →
        βc ∈ Set.Ioo β₀ (β₀ + r) →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ z ∈ Metric.ball (β₀ : ℂ) R,
          wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) = 0 ∨
            wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) = 0 := by
  obtain ⟨βc, hle, hlo, _, hbelow, hhot, hside⟩ := carrier_first_noncold C h
  exact ⟨βc, hle, hlo, hbelow, hhot, hside, fun β₀ R r M _ h1 h2 h3 h4 ↦
    exists_zero_at_all_large_sides_at_first_noncold C hbelow hhot h1 h2 h3 h4 M⟩

/-! ## ZL4. Every coupling has a cold box where the zeros keep away -/

/-- **ZL4.** EVERY COUPLING HAS A COLD BOX WHERE THE ZEROS KEEP AWAY. For a carrier: if every
    positive coupling `β_star` lies in `(β₀, β₀ + r)` for a disc of radius `R > r` about a
    real `β₀` with `0 ≤ β₀ - r`, in which neither partition function of the side `2 ^ k * M`
    has a zero for the `k` of an infinite set, then every coupling is cold at some side. -/
theorem mem_coldSet_of_zeros_away_from_every_coupling (C : CompactNonAbelianGaugeCarrier G d)
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          ∀ z ∈ Metric.ball (β₀ : ℂ) R,
            wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
              wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0)
    (β : ℝ) : β ∈ coldSet C := by
  by_contra hβ
  obtain ⟨βc, _, hlo, _, hbelow, hhot, _⟩ := carrier_first_noncold C hβ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hβc_pos : 0 < βc := lt_trans (by positivity) hlo
  obtain ⟨β₀, R, r, M, hM, J, h1, h2, h3, h4, hJ, hfree⟩ := hdisc βc hβc_pos
  have hMne : NeZero M := ⟨hM.ne'⟩
  obtain ⟨k₀, hk₀⟩ :=
    exists_zero_at_all_large_sides_at_first_noncold C hbelow hhot h1 h2 h3 h4 M
  obtain ⟨k, hkJ, hk⟩ : ∃ k ∈ J, k₀ ≤ k := by
    by_contra hall_lt
    push Not at hall_lt
    refine hJ (Set.Finite.subset (Finset.finite_toSet (Finset.range k₀)) ?_)
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hall_lt k hk))
  obtain ⟨z, hz, hzero⟩ := hk₀ k hk
  have hne := hfree k hkJ z hz
  rcases hzero with h0 | h0
  · exact hne.1 h0
  · exact hne.2 h0

end Carrier

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-! ## ZL5. The last cold couplings pass every coupling that has a cold box -/

/-- **ZL5.** For a compact connected simple Lie group, a coupling `b` that is cold at some side
    is at or below the last cold coupling of every side from some side on. -/
theorem eventually_le_lastColdOf_of_mem_coldSet {b : ℝ} (hb : b ∈ coldSet L.carrier) :
    ∀ᶠ N : ℕ in atTop, b ≤ lastColdOf G L N := by
  obtain ⟨N, hN, hcold⟩ := hb
  exact eventually_atTop.mpr ⟨32 * N, fun M hM ↦
    (le_lastColdOf G L hN hcold).trans (lastColdOf_le_far G L hN hM)⟩

/-- **ZL5.** For a compact connected simple Lie group and a base side `M`, a coupling `b` that
    is cold at some side is at or below the last cold coupling of every rung `13 ^ m * M` of
    the ladder from some rung on. -/
theorem eventually_le_lastColdScheduleOf_of_mem_coldSet {M : ℕ} (hM : 0 < M) {b : ℝ}
    (hb : b ∈ coldSet L.carrier) :
    ∀ᶠ m : ℕ in atTop, b ≤ lastColdScheduleOf G L M m := by
  have h := (tendsto_rungN hM).eventually (eventually_le_lastColdOf_of_mem_coldSet G L hb)
  exact h

/-! ## ZL6. The last cold couplings tend to infinity where the zeros keep away -/

/-- **ZL6.** For a compact connected simple Lie group: if every positive coupling `β_star` lies
    in `(β₀, β₀ + r)` for a disc of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r`, in which
    neither partition function of the side `2 ^ k * M` has a zero for the `k` of an infinite
    set, then the last cold coupling tends to infinity along all sides. -/
theorem tendsto_lastColdOf_of_zeros_away_from_every_coupling
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          ∀ z ∈ Metric.ball (β₀ : ℂ) R,
            wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
              wilsonPartition4DComplex G L.carrier.wilsonPlaq z
                (boxFull4D (2 ^ k * M)) ≠ 0) :
    Tendsto (lastColdOf G L) atTop atTop :=
  (unboundedCold_iff_tendsto_lastColdOf G L).mp
    (unboundedCold_of_zeros_away_from_every_coupling L.carrier hdisc)

/-- **ZL6.** For a compact connected simple Lie group and a base side `M₀`: with the zeros away
    from every positive coupling as in `tendsto_lastColdOf_of_zeros_away_from_every_coupling`,
    the last cold couplings of the rungs `13 ^ m * M₀` of the ladder tend to infinity. -/
theorem tendsto_lastColdScheduleOf_of_zeros_away_from_every_coupling {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          ∀ z ∈ Metric.ball (β₀ : ℂ) R,
            wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
              wilsonPartition4DComplex G L.carrier.wilsonPlaq z
                (boxFull4D (2 ^ k * M)) ≠ 0) :
    Tendsto (lastColdScheduleOf G L M₀) atTop atTop :=
  (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM₀).mp
    (unboundedCold_of_zeros_away_from_every_coupling L.carrier hdisc)

end Simple

end Aperanton.ZerosAndTheLadder


/-! ## ZL7. The zeros at every large side -/

namespace Aperanton.ZerosAtEverySide

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.ContinuumRungBridge4D

noncomputable section

open Aperanton.OneColdBoxClusteringRate4D Aperanton.UnboundedColdDichotomy
open Aperanton.ComplexCouplingStripTwoConstants4D Aperanton.ZerosAndTheLadder
open Aperanton.EveryOrderOnColdSets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- A geometric sequence outruns a fourth power: for `0 < q < 1`, `0 < θ < 1` and `c ≥ 0`,
    `(q ^ L) ^ (1 - θ) (1 + c L ^ 4) ^ θ < 1 / 80` at every large `L`. -/
theorem polynomial_loss {q θ c : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : θ ∈ Ioo 0 1)
    (hc : 0 ≤ c) : ∀ᶠ L : ℕ in atTop, ((q ^ L : ℝ) ^ (1-θ)) *
      (1 + c * (L : ℝ) ^ 4)^θ < (1 / 80 : ℝ) := by
  let v := q ^ (1-θ)
  have hv : 0 < v := by unfold v; positivity
  have hv1 : v < 1 := Real.rpow_lt_one hq.le hq1 (sub_pos.mpr ht.2)
  have hlim : Tendsto (fun L : ℕ ↦ v^L + c*((L:ℝ)^4 * v^L)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hv.le hv1).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hv.le hv1).const_mul c)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/80))] with L hL
  have he : (q ^ L : ℝ) ^ (1-θ) = v ^ L := by
    unfold v
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast_mul hq.le, mul_comm (L:ℝ)]
  rw [he]
  have hM : (1 + c*(L:ℝ)^4)^θ ≤ 1 + c*(L:ℝ)^4 :=
    Real.rpow_le_self_of_one_le (by exact le_add_of_nonneg_right (by positivity)) ht.2.le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM (pow_nonneg hv.le L)) ?_
  change v^L + c*((L:ℝ)^4 * v^L) < 1/80 at hL
  linarith only [hL]

/-- The partition function of the half box `(L, 2L, 2L, 2L)` or of the full box `(2L)⁴` has a zero
    in the set `U` of complex couplings. -/
def hasBoxZero (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) (U : Set ℂ) : Prop :=
  ∃ hL : 0 < L, letI : NeZero L := ⟨hL.ne'⟩
  ∃ z ∈ U,
    wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D L) = 0 ∨
    wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D L) = 0

/-- The step at every large side. A stretch `[b - r, b]` each of whose couplings has a cold box,
    with `0 ≤ b - r`, and a disc of radius `R > r` about `b`: for every coupling `x` of
    `(b, b + r)` and every side `L` from some side on, if neither the half box nor the full box
    of the side `L` has a zero in the disc, the box of the side `L` is cold at `x`. -/
theorem cold_at_every_large_side_of_no_zero (C : CompactNonAbelianGaugeCarrier G d)
    {x b R r : ℝ} (hs : Icc (b - r) b ⊆ coldSet C)
    (hb : 0 ≤ b - r) (hr : 0 < r) (hR : r < R) (hx : x ∈ Ioo b (b + r)) :
    ∀ᶠ L : ℕ in atTop, ¬ hasBoxZero C L (Metric.ball (b : ℂ) R) →
      swapDefect4D G C.wilsonPlaq x L ≤ 1 / 80 := by
  obtain ⟨q,hq,hq1,hg⟩ := compact_geometric C isCompact_Icc hs
  let θ := (4/Real.pi)*Real.arctan (Real.sqrt ((x-b)/r))
  have ht : θ ∈ Ioo 0 1 := (slitDiscMap_real_hit b hr hx).1
  let c := 384*(d:ℝ)*(b+R)*r/(R-r)
  have hbr : 0 < b+R := by linarith
  have hc : 0 ≤ c := div_nonneg (by positivity) (sub_nonneg.mpr hR.le)
  filter_upwards [hg, polynomial_loss hq hq1 ht hc, eventually_ge_atTop 1] with L hL hsmall hl
  intro hn
  have hpos : 0 < L := hl
  let _ : NeZero L := ⟨hpos.ne'⟩
  have hfree : ∀ z ∈ Metric.ball (b : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D L) ≠ 0 ∧
      wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D L) ≠ 0 :=
    fun z hz ↦ ⟨fun h ↦ hn ⟨hpos,z,hz,.inl h⟩,
                 fun h ↦ hn ⟨hpos,z,hz,.inr h⟩⟩
  have htwo := (swapDefect4D_le_twoConstants_of_no_zero C hb hr hR hx L hfree hL).2
  have hbase : swapDefect4D G C.wilsonPlaq b L ≤ 1 :=
    (hL b ⟨by linarith, le_rfl⟩).trans (pow_le_one₀ hq.le hq1.le)
  have he : 384*(d:ℝ)*(L:ℝ)^4*(b+R)*r/(R-r) = c*(L:ℝ)^4 := by unfold c; ring
  rw [he] at htwo
  have hnn := C.interfaceICrit_swapDefect4D.hA_nonneg b L
  refine htwo.trans (le_trans ?_ hsmall.le)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg hnn (by positivity)) (add_le_add_left hbase _) ht.1.le)
    (by positivity)

/-- A cold segment `[b - r, b]` and a coupling of `(b, b + r)` with no cold box: the disc of radius
    `R > r` about `b` holds a zero of the half box or of the full box at every large side. -/
theorem all_sides_on_disc (C : CompactNonAbelianGaugeCarrier G d)
    {x b R r : ℝ} (hs : Icc (b - r) b ⊆ coldSet C) (hh : x ∉ coldSet C)
    (hb : 0 ≤ b - r) (hr : 0 < r) (hR : r < R) (hx : x ∈ Ioo b (b + r)) :
    ∀ᶠ L : ℕ in atTop, hasBoxZero C L (Metric.ball (b : ℂ) R) := by
  obtain ⟨q,hq,hq1,hg⟩ := compact_geometric C isCompact_Icc hs
  let θ := (4/Real.pi)*Real.arctan (Real.sqrt ((x-b)/r))
  have ht : θ ∈ Ioo 0 1 := (slitDiscMap_real_hit b hr hx).1
  let c := 384*(d:ℝ)*(b+R)*r/(R-r)
  have hbr : 0 < b+R := by linarith
  have hc : 0 ≤ c := div_nonneg (by positivity) (sub_nonneg.mpr hR.le)
  filter_upwards [hg, polynomial_loss hq hq1 ht hc, eventually_ge_atTop 1] with L hL hsmall hl
  have hpos : 0 < L := hl
  let _ : NeZero L := ⟨hpos.ne'⟩
  by_contra hn
  have hfree : ∀ z ∈ Metric.ball (b : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D L) ≠ 0 ∧
      wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D L) ≠ 0 :=
    fun z hz ↦ ⟨fun h ↦ hn ⟨hpos,z,hz,.inl h⟩,
                 fun h ↦ hn ⟨hpos,z,hz,.inr h⟩⟩
  have htwo := (swapDefect4D_le_twoConstants_of_no_zero C hb hr hR hx L hfree hL).2
  have hbase : swapDefect4D G C.wilsonPlaq b L ≤ 1 :=
    (hL b ⟨by linarith, le_rfl⟩).trans (pow_le_one₀ hq.le hq1.le)
  have he : 384*(d:ℝ)*(L:ℝ)^4*(b+R)*r/(R-r) = c*(L:ℝ)^4 := by unfold c; ring
  rw [he] at htwo
  have hnn := C.interfaceICrit_swapDefect4D.hA_nonneg b L
  apply hh
  refine ⟨L,hpos,htwo.trans (le_trans ?_ hsmall.le)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg hnn (by positivity)) (add_le_add_left hbase _) ht.1.le)
    (by positivity)

/-- At a first coupling with no cold box, every disc about it holds a zero of the half box or of
    the full box at every large side. -/
theorem all_sides_at_first_failure (C : CompactNonAbelianGaugeCarrier G d) {x : ℝ}
    (hx : 0 < x) (hs : ∀ b : ℝ, b < x → b ∈ coldSet C) (hh : x ∉ coldSet C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, hasBoxZero C L (Metric.ball (x : ℂ) ε) := by
  let δ := min x ε / 5
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : 5*δ ≤ x := by unfold δ; linarith [min_le_left x ε]
  have h2 : 5*δ ≤ ε := by unfold δ; linarith [min_le_right x ε]
  have ha := all_sides_on_disc C (b := x-δ) (r := 2*δ) (R := 3*δ)
    (fun b hb ↦ hs b (by linarith [hb.2])) hh (by linarith) (by linarith) (by linarith)
    ⟨by linarith,by linarith⟩
  filter_upwards [ha] with L hL
  obtain ⟨hN,z,hz,hzero⟩ := hL
  refine ⟨hN,z,Metric.mem_ball.mpr ?_,hzero⟩
  have hd' : dist ((x-δ : ℝ) : ℂ) (x:ℂ) = δ := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show x-δ-x = -δ by ring, abs_neg, abs_of_pos hd]
  exact (dist_triangle z ((x-δ:ℝ):ℂ) (x:ℂ)).trans_lt
    (by linarith [Metric.mem_ball.mp hz])

/-- If every coupling `x > 0` has a disc about it free of zeros of the half box and of the full
    box at infinitely many sides, then every coupling has a cold box. -/
theorem every_coupling_of_arbitrary_frequent_sides (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ L : ℕ in atTop, ¬ hasBoxZero C L (Metric.ball (x : ℂ) ε))
    (b : ℝ) : b ∈ coldSet C := by
  by_contra hn
  obtain ⟨x,_,hlo,hh,hs,_⟩ := carrier_first_noncold C hn
  have hd : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hx : 0 < x := lt_trans (by positivity) hlo
  obtain ⟨ε,he,hf⟩ := h x hx
  obtain ⟨L,hno,hyes⟩ := (hf.and_eventually (all_sides_at_first_failure C hx hs hh he)).exists
  exact hno hyes

/-- For a compact connected simple Lie group: if every coupling `x > 0` has a disc about it free
    of zeros of the half box and of the full box at infinitely many sides, the last cold coupling
    tends to infinity along all sides. -/
theorem tendsto_lastColdOf_of_zero_free_discs_at_frequent_sides
    (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ¬ hasBoxZero L.carrier N (Metric.ball (x : ℂ) ε)) :
    Tendsto (lastColdOf G L) atTop atTop := by
  refine (unboundedCold_iff_tendsto_lastColdOf G L).mp fun B ↦ ?_
  obtain ⟨N, hN, hc⟩ := every_coupling_of_arbitrary_frequent_sides L.carrier h B
  exact ⟨B, le_rfl, N, hN, hc⟩

/-- For a compact connected simple Lie group and a base side `M₀`: under the hypothesis of
    `tendsto_lastColdOf_of_zero_free_discs_at_frequent_sides` the last cold couplings of the rungs
    `13 ^ m * M₀` of the ladder tend to infinity. -/
theorem tendsto_lastColdScheduleOf_of_zero_free_discs_at_frequent_sides
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ¬ hasBoxZero L.carrier N (Metric.ball (x : ℂ) ε)) :
    Tendsto (lastColdScheduleOf G L M₀) atTop atTop := by
  refine (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM₀).mp fun B ↦ ?_
  obtain ⟨N, hN, hc⟩ := every_coupling_of_arbitrary_frequent_sides L.carrier h B
  exact ⟨B, le_rfl, N, hN, hc⟩

end
end Aperanton.ZerosAtEverySide

/-! ## ZL8. The count of the surviving zeros -/

namespace Aperanton.SurvivingZeros

open Filter Set Topology Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.UnboundedCold Aperanton.ContinuumRungBridge4D
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.EveryOrderOnColdSets Aperanton.ZeroFreeAlone Aperanton.ZerosAtEverySide

noncomputable section

/-! ### The zeros of an entire function taken out one at a time -/

private theorem finite_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} (hc : f c ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ c) (mem_univ z)
      (by rw [analyticOrderAt_eq_zero.mpr (.inr hc)]; simp)

private theorem ord_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun x ↦ a * f x) z = analyticOrderNatAt f z := by
  change (analyticOrderAt ((fun _ : ℂ ↦ a) * f) z).toNat = _
  rw [analyticOrderAt_mul analyticAt_const (hf.analyticAt z),
    analyticOrderAt_eq_zero.mpr (.inr ha),zero_add]
  rfl

/-- The zeros taken out. An entire function `f` with `f c ≠ 0` and `‖f‖ ≤ M` on the closed disc of
    radius `3 r` about `c`, `M < 2 ^ m ‖f c‖`: there are an entire `g` with no zero in the disc of
    radius `r`, `‖f c‖ ≤ ‖g c‖` and `‖g‖ ≤ M` on the closed disc of radius `3 r`, and the finite
    set `s` of the zeros of `f` in the disc of radius `r`; the orders of the zeros sum to at most
    `m`, and off the zeros `f' / f = g' / g + ∑ (order of f at a) / (x - a)`. -/
theorem strip_zeros (m : ℕ) {c : ℂ} {r M : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hc : f c ≠ 0)
    (hm : M < 2 ^ m * ‖f c‖) (hM : ∀ z ∈ closedBall c (3 * r), ‖f z‖ ≤ M) :
    ∃ (g : ℂ → ℂ) (s : Finset ℂ), Differentiable ℂ g ∧ ‖f c‖ ≤ ‖g c‖ ∧
      (∀ z ∈ closedBall c (3 * r), ‖g z‖ ≤ M) ∧
      (∀ z ∈ ball c r, g z ≠ 0) ∧
      (∀ z, z ∈ s ↔ z ∈ ball c r ∧ f z = 0) ∧
      ∀ t : Finset ℂ, s ⊆ t → (∀ a ∈ t, a ∈ ball c r) →
        (∑ a ∈ t, analyticOrderNatAt f a) ≤ m ∧
        ∀ x ∈ ball c r, f x ≠ 0 →
          logDeriv f x = logDeriv g x + ∑ a ∈ t, (analyticOrderNatAt f a : ℂ) / (x - a) := by
  classical
  induction m generalizing f with
  | zero =>
    rw [pow_zero,one_mul] at hm
    exact (hm.not_ge (hM c (mem_closedBall_self (by positivity)))).elim
  | succ m ih =>
    by_cases hfree : ∀ z ∈ ball c r, f z ≠ 0
    · refine ⟨f,∅,hf,le_rfl,hM,hfree,fun z ↦ ?_,?_⟩
      · simp only [Finset.notMem_empty,false_iff,not_and]
        exact hfree z
      intro t _ ht
      have ho (a : ℂ) (ha : a ∈ t) : analyticOrderNatAt f a = 0 := by
        rw [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (.inr (hfree a (ht a ha)))]
        rfl
      refine ⟨(Finset.sum_eq_zero ho).le.trans (Nat.zero_le _),?_⟩
      intro x _ _
      rw [Finset.sum_eq_zero (fun a ha ↦ by rw [ho a ha]; simp),add_zero]
    push Not at hfree
    obtain ⟨a,ha,hfa⟩ := hfree
    let y := dslope f a
    have hy : Differentiable ℂ y := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 a)).mpr
        hf.differentiableOn)
    have he (z : ℂ) : (z-a)*y z = f z := sub_smul_dslope_of_zero hfa z
    have hyc : y c ≠ 0 := by intro h; apply hc; rw [← he,h,mul_zero]
    let b : ℂ := ((2*r:ℝ):ℂ)
    have hb : ‖b‖ = 2*r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hb0 : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; positivity)
    let F := fun z ↦ b*y z
    have hF : Differentiable ℂ F := hy.const_mul b
    have hFc : F c ≠ 0 := mul_ne_zero hb0 hyc
    have hFn (z : ℂ) : ‖F z‖ = 2*r*‖y z‖ := by rw [show F z = b*y z from rfl,norm_mul,hb]
    have hn (z : ℂ) : dist z a * ‖y z‖ = ‖f z‖ := by
      rw [dist_eq_norm,← norm_mul,he]
    have h2 : 2*‖f c‖ ≤ ‖F c‖ := by
      rw [hFn,← hn,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [dist_comm]; linarith [mem_ball.mp ha])
        (norm_nonneg _)
    have hm' : M < 2^m * ‖F c‖ := by
      rw [pow_succ,mul_assoc] at hm
      exact hm.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hM' (z : ℂ) (hz : z ∈ closedBall c (3*r)) : ‖F z‖ ≤ M := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
        (show DiffContOnCl ℂ F (closedBall c (3*r)) from
          ⟨hF.differentiableOn,hF.continuous.continuousOn⟩) _ (subset_closure hz)
      intro w hw
      rw [frontier_closedBall _ (by positivity)] at hw
      have hdist : 2*r ≤ dist w a := by
        linarith [dist_triangle w a c,mem_sphere.mp hw,mem_ball.mp ha]
      rw [hFn]
      exact (mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans
        ((hn w).le.trans (hM w (sphere_subset_closedBall hw)))
    obtain ⟨g,s,hg,hgc,hgM,hgn,hs,ht⟩ := ih hF hFc hm' hM'
    have hfe : f = (fun z : ℂ ↦ z-a) * y := funext fun z ↦ (he z).symm
    refine ⟨g,insert a s,hg,(by linarith [norm_nonneg (f c)] : ‖f c‖ ≤ ‖F c‖).trans hgc,
      hgM,hgn,?_,?_⟩
    · intro z
      rw [Finset.mem_insert,hs,← he]
      simp only [F,mul_eq_zero,hb0,false_or,sub_eq_zero]
      grind
    intro t ht' ht''
    have hat : a ∈ t := ht' (Finset.mem_insert_self _ _)
    obtain ⟨hnm,hd⟩ := ht t (Finset.Subset.trans (Finset.subset_insert _ _) ht') ht''
    have hord (z : ℂ) : analyticOrderNatAt f z =
        (if z = a then 1 else 0) + analyticOrderNatAt F z := by
      rw [hfe,analyticOrderNatAt_mul (by fun_prop) (hy.analyticAt z) _
        (finite_order hy hyc z),ord_const_mul hy hb0]
      · by_cases hz : z = a
        · subst z; simp [analyticOrderNatAt]
        · simp [analyticOrderNatAt,analyticOrderAt_id_sub_const_of_ne hz,hz]
      · by_cases hz : z = a
        · subst z; simp
        · rw [analyticOrderAt_id_sub_const_of_ne hz]; simp
    constructor
    · simp_rw [hord,Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',hat,ite_true]
      omega
    intro x hx hfx
    have hx' : x-a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    have hyx : y x ≠ 0 := by intro he'; apply hfx; rw [← he,he',mul_zero]
    have hFx : F x ≠ 0 := mul_ne_zero hb0 hyx
    have hl := hd x hx hFx
    rw [logDeriv_const_mul x b hb0] at hl
    have hlx : logDeriv (fun z : ℂ ↦ z-a) x = 1/(x-a) := by
      rw [logDeriv_apply,((hasDerivAt_id' x).sub_const a).deriv]
    simp_rw [hord,Nat.cast_add,add_div,Finset.sum_add_distrib]
    have hs' : ∑ z ∈ t, ((if z = a then 1 else 0 : ℕ):ℂ)/(x-z) = 1/(x-a) := by
      rw [Finset.sum_eq_single_of_mem a hat]
      · simp
      · intro z _ hza
        simp [hza]
    rw [hs']
    conv_lhs => rw [hfe,logDeriv_mul x hx' hyx (by fun_prop) (hy x),hlx,hl]
    ring

/-! ### The regularized logarithmic derivative of a ratio -/

/-- An entire function with no zero in the disc of radius `r` about `c`, `1 ≤ ‖f c‖` and
    `‖f‖ ≤ exp P` on the closed disc of radius `3 r`, has `‖f' / f‖ ≤ 24 P / r` on the closed disc
    of radius `r / 2`. -/
theorem logDeriv_bound {f : ℂ → ℂ} {c : ℂ} {r P : ℝ} (hr : 0 < r) (hP : 0 < P)
    (hf : Differentiable ℂ f) (hc : 1 ≤ ‖f c‖)
    (hM : ∀ z ∈ closedBall c (3 * r), ‖f z‖ ≤ Real.exp P)
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∀ z ∈ closedBall c (r / 2), ‖logDeriv f z‖ ≤ 24 * P / r := by
  obtain ⟨g,hgc,hg,he⟩ := Aperanton.ZeroFreeAlone.exists_log_on_ball hf hn
  have hd : DifferentiableOn ℂ g (ball c r) := fun z hz ↦
    (hg z hz).differentiableAt.differentiableWithinAt
  let h := fun w ↦ g (c+w)
  have hb (w : ℂ) (hw : w ∈ ball 0 r) : c+w ∈ ball c r := by
    simpa [mem_ball,dist_eq_norm] using hw
  have hhd : DifferentiableOn ℂ h (ball 0 r) :=
    hd.comp (differentiable_id.const_add c).differentiableOn hb
  have hre : MapsTo h (ball 0 r) {z : ℂ | z.re ≤ P} := by
    intro w hw
    have hu := hM _ (closedBall_subset_closedBall (by linarith : r ≤ 3*r)
      (ball_subset_closedBall (hb w hw)))
    rw [he _ (hb w hw),norm_mul,Complex.norm_exp] at hu
    exact Real.exp_le_exp.mp ((le_mul_of_one_le_left (Real.exp_pos _).le hc).trans hu)
  intro z hz
  have hsub : closedBall z (r/4) ⊆ ball c r := by
    intro w hw
    rw [mem_ball]
    linarith [dist_triangle w z c,mem_closedBall.mp hz,mem_closedBall.mp hw]
  have hdc : DiffContOnCl ℂ g (ball z (r/4)) :=
    ⟨hd.mono (ball_subset_closedBall.trans hsub),
      hd.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have hbd (w : ℂ) (hw : w ∈ sphere z (r/4)) : ‖g w‖ ≤ 6*P := by
    have hw' : ‖w-c‖ ≤ 3*r/4 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w z c,mem_closedBall.mp hz,mem_sphere.mp hw]
    have hb' := Complex.borelCaratheodory_zero hP hhd hre hr
      (mem_ball_zero_iff.mpr (by linarith : ‖w-c‖ < r)) (by simp [h,hgc])
    simp only [h,add_sub_cancel] at hb'
    exact hb'.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  have he' : deriv g z = logDeriv f z := (hg z (hsub (mem_closedBall_self (by positivity)))).deriv
  rw [← he']
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc hbd).trans_eq
    (by ring)

/-- At `a`, twice the order of vanishing of `H` is the order of vanishing of `F`: the zeros
    cancel in `H ^ 2 / F`. -/
def cancelsAt (H F : ℂ → ℂ) (a : ℂ) : Prop :=
  2 * analyticOrderNatAt H a = analyticOrderNatAt F a

/-- The product over the points `a` of `s` of `(z - a) / (2 r)`. -/
def weight (r : ℝ) (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z-a)/((2*r:ℝ):ℂ)

/-- For points of the disc of radius `r` about `c`, the weight has modulus at most `1` on the
    closed disc of radius `r / 2`. -/
theorem weight_le {r : ℝ} {c z : ℂ} {s : Finset ℂ} (hr : 0 < r)
    (hs : ∀ a ∈ s, a ∈ ball c r) (hz : z ∈ closedBall c (r / 2)) :
    ‖weight r s z‖ ≤ 1 := by
  unfold weight
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun a ha ↦ ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_le_one (by positivity),←dist_eq_norm]
  linarith [dist_triangle z c a,mem_closedBall.mp hz,mem_ball.mp (hs a ha),dist_comm a c]

/-- The regularized logarithmic derivative of a ratio. For entire `H`, `F`, at least `1` in
    modulus at `c` and at most `exp P` on the closed disc of radius `3 r`, `exp P < 2 ^ m`: with
    `s` the finite set of the points of the disc of radius `r` at which the zeros do not cancel,
    the weight of `s` times `2 H' / H - F' / F` extends to a function holomorphic on the disc of
    radius `r`, at most `72 P / r + 3 m / (2 r)` on the closed disc of radius `r / 2`. -/
theorem regularized_ratio {H F : ℂ → ℂ} {c : ℂ} {r P : ℝ} {m : ℕ}
    (hr : 0 < r) (hp : 0 < P) (hm : Real.exp P < 2 ^ m)
    (hh : Differentiable ℂ H) (hf : Differentiable ℂ F)
    (hhc : 1 ≤ ‖H c‖) (hfc : 1 ≤ ‖F c‖)
    (hH : ∀ z ∈ closedBall c (3 * r), ‖H z‖ ≤ Real.exp P)
    (hF : ∀ z ∈ closedBall c (3 * r), ‖F z‖ ≤ Real.exp P) :
    ∃ (s : Finset ℂ) (R : ℂ → ℂ),
      (∀ z, z ∈ s ↔ z ∈ ball c r ∧ ¬ cancelsAt H F z) ∧
      (∀ z ∈ s, H z = 0 ∨ F z = 0) ∧
      DifferentiableOn ℂ R (ball c r) ∧
      (∀ z ∈ closedBall c (r / 2), ‖R z‖ ≤ 72 * P / r + 3 * (m : ℝ) / (2 * r)) ∧
      ∀ z ∈ ball c r, H z ≠ 0 → F z ≠ 0 →
        R z = weight r s z * (2 * logDeriv H z - logDeriv F z) := by
  classical
  obtain ⟨g,A,hg,hgc,hgM,hgn,hA,hAg⟩ :=
    strip_zeros m hr hh (norm_pos_iff.mp (by linarith))
      (hm.trans_le (le_mul_of_one_le_right (by positivity) hhc)) hH
  obtain ⟨u,B,hu,huc,huM,hun,hB,hBu⟩ :=
    strip_zeros m hr hf (norm_pos_iff.mp (by linarith))
      (hm.trans_le (le_mul_of_one_le_right (by positivity) hfc)) hF
  let t := A ∪ B
  have ht (z : ℂ) : z ∈ t ↔ z ∈ ball c r ∧ (H z = 0 ∨ F z = 0) := by
    simp only [t,Finset.mem_union,hA,hB,and_or_left]
  have ht' (a : ℂ) (ha : a ∈ t) := ((ht a).mp ha).1
  obtain ⟨hAm,hAd⟩ := hAg t Finset.subset_union_left ht'
  obtain ⟨hBm,hBd⟩ := hBu t Finset.subset_union_right ht'
  let s := t.filter (fun a ↦ ¬ cancelsAt H F a)
  have hst : s ⊆ t := Finset.filter_subset _ _
  have hs (z : ℂ) : z ∈ s ↔ z ∈ ball c r ∧ ¬ cancelsAt H F z := by
    rw [show s = t.filter (fun a ↦ ¬ cancelsAt H F a) from rfl,Finset.mem_filter,ht]
    refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,?_⟩,h.2⟩⟩
    by_contra! hn
    apply h.2
    unfold cancelsAt analyticOrderNatAt
    rw [analyticOrderAt_eq_zero.mpr (.inr hn.1),analyticOrderAt_eq_zero.mpr (.inr hn.2)]
    simp
  let w := fun a ↦ 2*(analyticOrderNatAt H a : ℂ) - (analyticOrderNatAt F a : ℂ)
  let b : ℂ := ((2*r:ℝ):ℂ)
  have hb : ‖b‖ = 2*r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  let R := fun z ↦ weight r s z * (2*logDeriv g z - logDeriv u z) +
    ∑ a ∈ s, (w a/b) * weight r (s.erase a) z
  refine ⟨s,R,hs,fun z hz ↦ ((ht z).mp (hst hz)).2,?_,?_,?_⟩
  · have hw (v : Finset ℂ) : Differentiable ℂ (weight r v) := by unfold weight; fun_prop
    have hgd : DifferentiableOn ℂ (logDeriv g) (ball c r) :=
      hg.deriv.differentiableOn.div hg.differentiableOn hgn
    have hud : DifferentiableOn ℂ (logDeriv u) (ball c r) :=
      hu.deriv.differentiableOn.div hu.differentiableOn hun
    apply ((hw s).differentiableOn.mul ((hgd.const_mul 2).sub hud)).add
    exact DifferentiableOn.fun_sum fun a _ ↦ ((hw (s.erase a)).const_mul _).differentiableOn
  · intro z hz
    have hg' := logDeriv_bound hr hp hg (hhc.trans hgc) hgM hgn z hz
    have hu' := logDeriv_bound hr hp hu (hfc.trans huc) huM hun z hz
    have hw (v : Finset ℂ) (hv : v ⊆ t) : ‖weight r v z‖ ≤ 1 :=
      weight_le hr (fun a ha ↦ ht' a (hv ha)) hz
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw _ hst)).trans
        ((norm_sub_le _ _).trans ?_)
      rw [norm_mul,Complex.norm_two]
      have e72 : 72*P/r = 2*(24*P/r) + 24*P/r := by ring
      rw [e72]
      linarith only [hg',hu']
    · have hw' (a : ℂ) : ‖w a‖ ≤ 2*(analyticOrderNatAt H a:ℝ) + analyticOrderNatAt F a := by
        unfold w
        simpa only [norm_mul,Complex.norm_two,Complex.norm_natCast] using
          norm_sub_le (2*(analyticOrderNatAt H a:ℂ)) (analyticOrderNatAt F a:ℂ)
      have hsum : ∑ a ∈ s, ‖w a‖ ≤ 3*(m:ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hst (fun a _ _ ↦ norm_nonneg _)).trans ?_
        refine (Finset.sum_le_sum (fun a _ ↦ hw' a)).trans ?_
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        have h1 : ∑ a ∈ t, (analyticOrderNatAt H a:ℝ) ≤ m := by exact_mod_cast hAm
        have h2 : ∑ a ∈ t, (analyticOrderNatAt F a:ℝ) ≤ m := by exact_mod_cast hBm
        linarith only [h1,h2]
      refine (norm_sum_le _ _).trans (le_trans ?_ (div_le_div_of_nonneg_right hsum (by positivity)))
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [norm_mul,norm_div,hb]
      exact mul_le_of_le_one_right (by positivity) (hw _ ((Finset.erase_subset _ _).trans hst))
  · intro z hz hzH hzF
    have ha (a : ℂ) (ha : a ∈ t) : z-a ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      subst a
      exact ((ht z).mp ha).2.elim hzH hzF
    have he : 2*logDeriv H z - logDeriv F z = 2*logDeriv g z - logDeriv u z +
        ∑ a ∈ s, w a/(z-a) := by
      have hfilter : ∑ a ∈ s, w a/(z-a) = ∑ a ∈ t, w a/(z-a) := by
        refine Finset.sum_subset hst fun a hat has ↦ ?_
        have hh' : cancelsAt H F a := by by_contra h; exact has (Finset.mem_filter.mpr ⟨hat,h⟩)
        have hw : w a = 0 := sub_eq_zero.mpr (by exact_mod_cast hh')
        rw [hw,zero_div]
      rw [hfilter,hAd z hz hzH,hBd z hz hzF]
      simp only [w,sub_div,mul_div_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
      ring
    unfold R
    rw [he,mul_add,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a has ↦ ?_
    have hprod : weight r s z = (z-a)/b * weight r (s.erase a) z :=
      (Finset.mul_prod_erase s (fun a ↦ (z-a)/b) has).symm
    rw [hprod]
    have hza := ha a (hst has)
    field_simp

/-! ### The moments of a logarithmic derivative on a circle -/

section Moments

open Matrix

/-- The moment of order `n` of `D` on the circle of radius `r` about `c`, without the factor
    `1 / (2 π i)`. -/
def contourMoment (D : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  ∮ z in C(c,r), z^n * D z

/-- The moments of `g + ∑ mᵢ / (z - aᵢ)`, `g` holomorphic on the closed disc and the `aᵢ` inside:
    the moment of order `n` is `∑ 2 π i mᵢ aᵢ ^ n`. -/
theorem moment_formula {k : ℕ} {D g : ℂ → ℂ} {a m : Fin k → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ∀ i, a i ∈ ball c r)
    (hg : DifferentiableOn ℂ g (closedBall c r))
    (hD : ∀ z ∈ sphere c r, D z = g z + ∑ i, m i / (z - a i)) (n : ℕ) :
    contourMoment D c r n = ∑ i, (2 * (Real.pi : ℂ) * Complex.I * m i) * a i ^ n := by
  let A := fun z : ℂ ↦ z^n * g z
  let B := fun (i : Fin k) (z : ℂ) ↦ (z-a i)⁻¹ * (m i*z^n)
  have hA : DifferentiableOn ℂ A (closedBall c r) := by unfold A; fun_prop
  have hB (i : Fin k) : CircleIntegrable (B i) c r := by
    have hn : ∀ z ∈ sphere c r, z - a i ≠ 0 := by
      intro z hz
      apply sub_ne_zero.mpr
      intro he
      subst z
      exact (mem_ball.mp (ha i)).ne (mem_sphere.mp hz)
    apply ContinuousOn.circleIntegrable hr.le
    unfold B
    exact ((continuousOn_id.sub continuousOn_const).inv₀ hn).mul (by fun_prop)
  have he : contourMoment D c r n = ∮ z in C(c,r), A z + ∑ i, B i z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    change z^n*D z = A z + ∑ i, B i z
    rw [hD z hz,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by unfold B; rw [div_eq_mul_inv]; ring
  have hA0 : ∮ z in C(c,r), A z = 0 :=
    (hA.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  have hAi := (hA.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hBi : CircleIntegrable (fun z ↦ ∑ i, B i z) c r :=
    by
      have e : (fun z ↦ ∑ i, B i z) = ∑ i, B i := by funext z; simp only [Finset.sum_apply]
      rw [e]
      exact CircleIntegrable.sum Finset.univ (f := B) (fun i _ ↦ hB i)
  rw [he,circleIntegral.integral_add hAi hBi,hA0,zero_add,
      circleIntegral.integral_fun_sum (f := B) (fun i _ ↦ hB i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ m i * z^n) (closedBall c r) := by fun_prop
  simpa only [B,smul_eq_mul,mul_assoc] using hd.circleIntegral_sub_inv_smul (ha i)

/-- For `s n = ∑ wᵢ aᵢ ^ n` with `k` distinct points `aᵢ` and nonzero weights `wᵢ`: every matrix
    `s (uᵢ + vⱼ)` has rank at most `k`, and the matrix `s (i + j)`, `i, j < k`, has rank `k`. -/
theorem hankel_rank {k : ℕ} {s : ℕ → ℂ} {a w : Fin k → ℂ}
    (ha : Function.Injective a) (hw : ∀ i, w i ≠ 0)
    (h : ∀ n, s n = ∑ i, w i * a i ^ n) :
    (∀ (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ),
      (Matrix.of fun i j ↦ s (u i + v j)).rank ≤ k) ∧
    (Matrix.of fun i j : Fin k ↦ s (i.val + j.val)).rank = k := by
  constructor
  · intro p q u v
    let A : Matrix (Fin p) (Fin k) ℂ := Matrix.of fun i t ↦ w t * a t ^ u i
    let B : Matrix (Fin k) (Fin q) ℂ := Matrix.of fun t j ↦ a t ^ v j
    have he : (Matrix.of fun i j ↦ s (u i + v j)) = A * B := by
      apply Matrix.ext
      intro i j
      simp only [A,B,Matrix.of_apply,Matrix.mul_apply,h,pow_add,mul_assoc]
    rw [he]
    exact (rank_mul_le_left _ _).trans A.rank_le_width
  · have he : (Matrix.of fun i j : Fin k ↦ s (i.val + j.val)) =
        (vandermonde a)ᵀ * diagonal w * vandermonde a := by
      apply Matrix.ext
      intro i j
      rw [Matrix.of_apply,h,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_diagonal,transpose_apply,vandermonde_apply,vandermonde_apply,pow_add]
      ring
    rw [he]
    have ha' := det_vandermonde_ne_zero_iff.mpr ha
    have hw' : ∏ i, w i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i
    rw [rank_of_det_ne_zero (by rw [det_mul,det_mul,det_transpose,det_diagonal]
                                exact mul_ne_zero (mul_ne_zero ha' hw') ha'),Fintype.card_fin]

/-- The Hankel matrix of the moments on a circle of a function with `k` simple poles of nonzero
    weights inside the circle has rank `k`. -/
theorem contour_rank {k : ℕ} {D g : ℂ → ℂ} {a m : Fin k → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ∀ i, a i ∈ ball c r)
    (hg : DifferentiableOn ℂ g (closedBall c r))
    (hD : ∀ z ∈ sphere c r, D z = g z + ∑ i, m i / (z - a i))
    (hinj : Function.Injective a) (hm : ∀ i, m i ≠ 0) :
    (Matrix.of fun i j : Fin k ↦ contourMoment D c r (i.val + j.val)).rank = k :=
  (hankel_rank hinj (fun i ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (hm i))
    (moment_formula hr ha hg hD)).2

/-- A count from a jump. A function `A` on `[0, 1]` with derivative `D`, a jump
    `|A 1 - A 0| ≥ exp (-γ L / 2)`, a weight `Q` with `|Q D| ≤ exp (-γ L)` and `|Q| ≥ exp (-k loss)`
    on `[0, 1)`: then `γ L / 2 ≤ k loss`. -/
theorem weighted_jump_count {k : ℕ} {L γ loss : ℝ} {A D Q : ℝ → ℝ}
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (D x) (Icc (0 : ℝ) 1) x)
    (hj : Real.exp (-(γ * L) / 2) ≤ |A 1 - A 0|)
    (hsmall : ∀ x ∈ Ico (0 : ℝ) 1, |Q x * D x| ≤ Real.exp (-(γ * L)))
    (hQ : ∀ x ∈ Ico (0 : ℝ) 1, Real.exp (-(k : ℝ) * loss) ≤ |Q x|) :
    γ * L / 2 ≤ (k : ℝ) * loss := by
  have hb (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      ‖D x‖ ≤ Real.exp (-(γ*L) + (k:ℝ)*loss) := by
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(k:ℝ)*loss))
    rw [← Real.exp_add, show -(k:ℝ)*loss + (-(γ*L) + (k:ℝ)*loss) = -(γ*L) by ring]
    exact (mul_le_mul_of_nonneg_right (hQ x hx) (abs_nonneg _)).trans
      (by rw [← abs_mul]; exact hsmall x hx)
  have hi := norm_image_sub_le_of_norm_deriv_le_segment_01' hA hb
  rw [Real.norm_eq_abs] at hi
  linarith only [Real.exp_le_exp.mp (hj.trans hi)]

end Moments

/-! ### The two boxes -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- The partition function of the box `N` at a complex coupling. -/
def part (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (z : ℂ) :=
  wilsonPartition4DComplex G C.wilsonPlaq z N

/-- The partition function of a box is an entire function of the coupling. -/
theorem part_diff (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] : Differentiable ℂ (part C N) :=
  differentiable_wilsonPartition4DComplex C.continuous_wilsonPlaq (abs_charPlaq_le_dim G C.rep) N

/-- The partition function of a box does not vanish at a real coupling. -/
theorem part_real (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (b : ℝ) : part C N b ≠ 0 := by
  unfold part
  rw [wilsonPartition4DComplex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (wilsonPartition4D_pos G C.continuous_wilsonPlaq b N).ne'

/-- At a real coupling the logarithmic derivative of the partition function of a box is the mean of
    the action. -/
theorem part_response (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (b : ℝ) :
    logDeriv (part C N) b = (ymExpect4D G C.wilsonPlaq b N (plaqSum C.wilsonPlaq) : ℂ) := by
  have hd := (part_diff C N (b:ℂ)).hasDerivAt.comp_ofReal
  have he : (fun y : ℝ ↦ part C N y) = fun y : ℝ ↦ (wilsonPartition4D G C.wilsonPlaq y N:ℂ) :=
    funext fun y ↦ wilsonPartition4DComplex_ofReal _ _ _ _
  rw [he] at hd
  have hr := hd.unique (hasDerivAt_wilsonPartition4D C.continuous_wilsonPlaq b N).ofReal_comp
  rw [logDeriv_apply,hr,show part C N b = _ from congrFun he b,← Complex.ofReal_div]
  rfl

/-- At the coupling `z` the zeros of the half box and of the full box of the side `L` do not
    cancel: twice the order of vanishing of the half box differs from the order of vanishing of
    the full box. -/
def survives (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (z : ℂ) : Prop :=
  ¬ cancelsAt (part C (boxHalf4D L)) (part C (boxFull4D L)) z

/-- At a real coupling `x > 0`, `2 Z_half' / Z_half - Z_full' / Z_full` is the slope of the
    comparison of the side `L`. -/
theorem wilson_logDeriv (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L]
    (x : ℝ) (hx : 0 < x) :
    2 * logDeriv (part C (boxHalf4D L)) x - logDeriv (part C (boxFull4D L)) x =
      ((deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) x : ℝ) : ℂ) := by
  have hl := NeZero.pos L
  rw [part_response,part_response,(hasDerivAt_swapDefect4D C.continuous_wilsonPlaq hx hl).deriv]
  unfold defectSlope
  rw [meanActionHalf_of_pos _ _ hl,meanActionFull_of_pos _ _ hl]
  push_cast
  rfl

/-- The regularized slope of the two boxes. On the disc of radius `r` about a real coupling `c`
    there is `M > 0` such that at every side `L`, with `s` the finite set of the surviving zeros in
    the disc, a function `R` holomorphic on the disc is at most `M L ^ 4` on the closed disc of
    radius `r / 2`, equals the weight of `s` times the slope of the comparison at the real
    couplings `x > 0` of the disc, and equals the weight of `s` times
    `2 Z_half' / Z_half - Z_full' / Z_full` off the zeros of the two boxes. -/
theorem wilson_regular (C : CompactNonAbelianGaugeCarrier G d) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, ∀ [_inst : NeZero L], ∃ (s : Finset ℂ) (R : ℂ → ℂ),
      (∀ z, z ∈ s ↔ z ∈ ball (c : ℂ) r ∧ survives C L z) ∧
      (∀ z ∈ s, part C (boxHalf4D L) z = 0 ∨ part C (boxFull4D L) z = 0) ∧
      DifferentiableOn ℂ R (ball (c : ℂ) r) ∧
      (∀ z ∈ closedBall (c : ℂ) (r / 2), ‖R z‖ ≤ M * (L : ℝ) ^ 4) ∧
      (∀ x : ℝ, 0 < x → |x - c| < r →
        R x = weight r s x * ((deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) x : ℝ) : ℂ)) ∧
      ∀ z ∈ ball (c : ℂ) r, part C (boxHalf4D L) z ≠ 0 → part C (boxFull4D L) z ≠ 0 →
        R z = weight r s z * (2 * logDeriv (part C (boxHalf4D L)) z -
          logDeriv (part C (boxFull4D L)) z) := by
  have hd : 0 < d := by have := C.two_le_dim; omega
  let p := (|c|+3*r)*(d:ℝ)*96
  have hp : 0 < p := by unfold p; positivity
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (p / Real.log 2)
  refine ⟨72*p/r + 3*(N:ℝ)/(2*r),by positivity,?_⟩
  intro L hL
  have hl : 0 < L := NeZero.pos L
  have hm : Real.exp (p*(L:ℝ)^4) < 2^(N*L^4) := by
    have hf := mul_lt_mul_of_pos_right ((div_lt_iff₀ htwo).mp hN) (by positivity : 0 < (L:ℝ)^4)
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    linarith only [hf]
  have hB : ∀ g : G, |C.wilsonPlaq g| ≤ (d:ℝ) := abs_charPlaq_le_dim G C.rep
  have hbd (V : Fin 4 → ℕ) [∀ μ, NeZero (V μ)]
      (hv : (6 * ∏ μ : Fin 4, (V μ : ℝ)) ≤ 96 * (L:ℝ)^4) :
      ∀ z ∈ closedBall (c:ℂ) (3*r), ‖part C V z‖ ≤ Real.exp (p*(L:ℝ)^4) := by
    intro z hz
    have hz' : |z.re| ≤ |c|+3*r := by
      have he := (Complex.abs_re_le_norm z).trans (norm_le_norm_sub_add z (c:ℂ))
      rw [Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm] at he
      linarith [mem_closedBall.mp hz]
    refine (norm_wilsonPartition4DComplex_le C.continuous_wilsonPlaq hB z V).2.trans
      (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg d)) hv
      (by positivity) (by positivity)).trans_eq ?_
    unfold p
    ring
  have hh := hbd (boxHalf4D L) (by
    simp [Fin.prod_univ_four,boxHalf4D]; nlinarith [show 0 ≤ (L:ℝ)^4 by positivity])
  have hf := hbd (boxFull4D L) (by
    simp [Fin.prod_univ_four,boxFull4D]; nlinarith [show 0 ≤ (L:ℝ)^4 by positivity])
  have hc (V : Fin 4 → ℕ) [∀ μ, NeZero (V μ)]
      (hV : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, 1 < V pq.1.2) :
      1 ≤ ‖part C V c‖ := by
    unfold part
    rw [wilsonPartition4DComplex_ofReal,Complex.norm_real,Real.norm_eq_abs]
    exact (one_le_wilsonPartition4D_of_mean_zero C.continuous_wilsonPlaq V
      (fun v ↦ carrier_plaquette_mean_zero C v (hV v.2)) c).trans (le_abs_self _)
  obtain ⟨s,R,hs,hz,hR,hu,he⟩ := regularized_ratio hr (by positivity) hm
    (part_diff C (boxHalf4D L)) (part_diff C (boxFull4D L))
    (hc _ (boxHalf4D_snd_gt_one hl)) (hc _ (boxFull4D_snd_gt_one hl)) hh hf
  refine ⟨s,R,hs,hz,hR,?_,?_,he⟩
  · intro z hz
    exact (hu z hz).trans_eq (by push_cast; ring)
  · intro x hx hxc
    have hmem : (x:ℂ) ∈ ball (c:ℂ) r := by
      rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hxc
    rw [he _ hmem (part_real C _ x) (part_real C _ x),wilson_logDeriv C L x hx]

/-! ### The count of the surviving zeros -/

/-- The number of the couplings of `U` at which twice the order of vanishing of the partition
    function of the half box `(L, 2L, 2L, 2L)` differs from the order of vanishing of the
    partition function of the full box `(2L)⁴`. At every other coupling the zeros of the two
    boxes cancel in the comparison. -/
def survivorCount (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) (U : Set ℂ) : ℕ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    Set.ncard {z : ℂ | z ∈ U ∧ survives C L z}
  else 0

/-- In a disc about a real coupling the surviving zeros are finitely many. -/
theorem survivors_finite (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L]
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    {z : ℂ | z ∈ ball (c : ℂ) r ∧ survives C L z}.Finite := by
  obtain ⟨M, -, h⟩ := wilson_regular C c hr
  obtain ⟨s, R, hs, -⟩ := h L
  exact s.finite_toSet.subset fun z hz ↦ Finset.mem_coe.mpr ((hs z).mpr hz)

omit [T2Space G] [SecondCountableTopology G] in
/-- The count is the number of elements of a finite set that lists the surviving zeros. -/
theorem survivorCount_eq_card (C : CompactNonAbelianGaugeCarrier G d) {L : ℕ} [NeZero L]
    {U : Set ℂ} {s : Finset ℂ} (hs : ∀ z, z ∈ s ↔ z ∈ U ∧ survives C L z) :
    survivorCount C L U = s.card := by
  have he : {z : ℂ | z ∈ U ∧ survives C L z} = (s : Set ℂ) := by
    ext z
    exact (hs z).symm
  unfold survivorCount
  rw [dite_eq_left (NeZero.pos L)]
  exact (congrArg Set.ncard he).trans (Set.ncard_coe_finset s)

/-- The count grows with the set, inside a disc about a real coupling. -/
theorem survivorCount_mono (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) {U : Set ℂ}
    {c r : ℝ} (hr : 0 < r) (hU : U ⊆ ball (c : ℂ) r) :
    survivorCount C L U ≤ survivorCount C L (ball (c : ℂ) r) := by
  unfold survivorCount
  by_cases hL : 0 < L
  · rw [dite_eq_left hL, dite_eq_left hL]
    have : NeZero L := ⟨hL.ne'⟩
    exact Set.ncard_le_ncard (fun z hz ↦ ⟨hU hz.1, hz.2⟩) (survivors_finite C L c hr)
  · rw [dite_eq_right hL, dite_eq_right hL]

omit [T2Space G] [SecondCountableTopology G] in
/-- Where neither box has a zero there is no surviving zero. -/
theorem survivorCount_eq_zero_of_no_zero (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    (U : Set ℂ) (h : ¬ hasBoxZero C L U) : survivorCount C L U = 0 := by
  unfold survivorCount
  by_cases hL : 0 < L
  · rw [dite_eq_left hL]
    have : NeZero L := ⟨hL.ne'⟩
    have he : {z : ℂ | z ∈ U ∧ survives C L z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz hsv
      unfold survives at hsv
      apply hsv
      have h1 : part C (boxHalf4D L) z ≠ 0 := fun h0 ↦ h ⟨hL, z, hz, .inl h0⟩
      have h2 : part C (boxFull4D L) z ≠ 0 := fun h0 ↦ h ⟨hL, z, hz, .inr h0⟩
      unfold cancelsAt analyticOrderNatAt
      rw [analyticOrderAt_eq_zero.mpr (.inr h1), analyticOrderAt_eq_zero.mpr (.inr h2)]
      simp
    exact (congrArg Set.ncard he).trans (by simp)
  · rw [dite_eq_right hL]

/-- A zero of the half box or of the full box of the side `L` keeps the distance
    `1 / (64 d L ^ 4)` from every real coupling. -/
theorem real_sub_zero_ge (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {a : ℂ}
    (ha : part C (boxHalf4D L) a = 0 ∨ part C (boxFull4D L) a = 0) (y : ℝ) :
    1 / (64 * (d : ℝ) * (L : ℝ) ^ 4) ≤ ‖(y : ℂ) - a‖ := by
  by_contra hcon
  have hlt := not_le.mp hcon
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hL0 : 0 < L := NeZero.pos L
  have hne : 64 * (d : ℝ) * (L : ℝ) ^ 4 ≠ 0 := by positivity
  have hmem : a ∈ ball (y : ℂ) (1 / (64 * (d : ℝ) * (L : ℝ) ^ 4)) := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hlt
  have hR : 1 / (64 * (d : ℝ) * (L : ℝ) ^ 4) * (96 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2 := by
    have e : 1 / (64 * (d : ℝ) * (L : ℝ) ^ 4) * (96 * (d : ℝ) * (L : ℝ) ^ 4) = 3 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hne]
      ring
    rw [e]
    linarith [Real.pi_gt_three]
  obtain ⟨h1, h2⟩ := re_wilsonPartition4DComplex_pos_of_mem_ball C.continuous_wilsonPlaq
    (abs_charPlaq_le_dim G C.rep) y L hR hmem
  rcases ha with h | h
  · change wilsonPartition4DComplex G C.wilsonPlaq a (boxHalf4D L) = 0 at h
    rw [h, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  · change wilsonPartition4DComplex G C.wilsonPlaq a (boxFull4D L) = 0 at h
    rw [h, Complex.zero_re] at h2
    exact lt_irrefl _ h2

/-- At a real coupling the weight of a set of zeros of the two boxes is at least
    `(1 / (128 r d L ^ 4)) ^ k`, `k` the number of the zeros. -/
theorem weight_real_ge (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {r : ℝ}
    (hr : 0 < r) {s : Finset ℂ}
    (hs : ∀ z ∈ s, part C (boxHalf4D L) z = 0 ∨ part C (boxFull4D L) z = 0) (y : ℝ) :
    (1 / (128 * r * (d : ℝ) * (L : ℝ) ^ 4)) ^ s.card ≤ ‖weight r s y‖ := by
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hL0 : 0 < L := NeZero.pos L
  unfold weight
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a ha ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * r),
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
  have e : 1 / (128 * r * (d : ℝ) * (L : ℝ) ^ 4) * (2 * r) = 1 / (64 * (d : ℝ) * (L : ℝ) ^ 4) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e]
  exact real_sub_zero_ge C L (hs a ha) y

/-- **Few surviving zeros give a cold box.** A stretch `[b - ρ, b]` of positive couplings each of
    which has a cold box, and a coupling `x` of `(b, b + ρ)`: there is `c > 0` such that at every
    large side `L`, if the number `k` of the surviving zeros in the disc of radius `2 ρ` about
    `b` has `k log L ≤ c L`, the box of the side `L` is cold at `x`. -/
theorem cold_of_few_survivors (C : CompactNonAbelianGaugeCarrier G d) {b ρ x : ℝ}
    (hs : Icc (b - ρ) b ⊆ coldSet C) (hb : 0 < b - ρ) (hρ : 0 < ρ)
    (hx : x ∈ Ioo b (b + ρ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      (survivorCount C L (ball (b : ℂ) (2 * ρ)) : ℝ) * Real.log L ≤ c * L →
        swapDefect4D G C.wilsonPlaq x L ≤ 1 / 80 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hb0 : 0 < b := by linarith
  obtain ⟨q, hq, hq1, hg⟩ := compact_geometric C isCompact_Icc hs
  obtain ⟨v, hv, hv1, hdec⟩ := all_order_decay C (K := Icc (b - ρ) b) isCompact_Icc
    fun y hy ↦ ⟨hs hy, lt_of_lt_of_le hb hy.1⟩
  obtain ⟨M, hM, hreg⟩ := wilson_regular C b (r := 2 * ρ) (by positivity)
  -- the angle of the bound between two constants, and its exponent
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.arctan (Real.sqrt ((x - b) / ρ)) := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = 4 / Real.pi * θ := ⟨_, rfl⟩
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [ht₀def, hθdef]
    exact (slitDiscMap_real_hit b hρ hx).1
  have hθ0 : 0 < θ := by
    rw [hθdef]
    exact Real.arctan_pos.mpr (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hx.1) hρ))
  have ht₀π : t₀ * Real.pi = 4 * θ := by
    rw [ht₀def, div_mul_eq_mul_div, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hθle : θ ≤ Real.pi / 4 := by
    nlinarith [ht₀.2, Real.pi_pos]
  have hxeq : b + ρ * Real.tan θ ^ 2 = x := by
    rw [hθdef, Real.tan_arctan, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.1.le) hρ.le),
      mul_comm, div_mul_cancel₀ _ hρ.ne']
    ring
  -- the constants
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = max M (1536 * (d : ℝ)) := ⟨_, rfl⟩
  have hK₁M : M ≤ K₁ := by
    rw [hK₁def]
    exact le_max_left _ _
  have hK₁d : 1536 * (d : ℝ) ≤ K₁ := by
    rw [hK₁def]
    exact le_max_right _ _
  have hK₁ : 0 < K₁ := hM.trans_le hK₁M
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = v ^ (1 - t₀) := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [hwdef]
    exact Real.rpow_pos_of_pos hv _
  have hw1 : w < 1 := by
    rw [hwdef]
    exact Real.rpow_lt_one hv.le hv1 (sub_pos.mpr ht₀.2)
  have hvw : v ≤ w := by
    rw [hwdef]
    calc v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
      _ ≤ v ^ (1 - t₀) := Real.rpow_le_rpow_of_exponent_ge hv hv1.le (by linarith [ht₀.1])
  obtain ⟨w₂, hw₂def⟩ : ∃ w₂ : ℝ, w₂ = (1 + w) / 2 := ⟨_, rfl⟩
  have hww₂ : w < w₂ := by
    rw [hw₂def]
    linarith
  have hw₂1 : w₂ < 1 := by
    rw [hw₂def]
    linarith
  have hw₂0 : 0 < w₂ := hw.trans hww₂
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log (w₂ / w) / 5 := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact div_pos (Real.log_pos ((one_lt_div hw).mpr hww₂)) (by norm_num)
  have hexp : Real.exp (5 * c) = w₂ / w := by
    have e : 5 * c = Real.log (w₂ / w) := by
      rw [hcdef]
      ring
    rw [e, Real.exp_log (div_pos hw₂0 hw)]
  obtain ⟨Lam, hLamdef⟩ : ∃ Lam : ℝ, Lam = 256 * ρ * (d : ℝ) := ⟨_, rfl⟩
  have hLam0 : 0 < Lam := by
    rw [hLamdef]
    positivity
  have hlim : Tendsto (fun L : ℕ ↦ q ^ L + (x - b) * K₁ * ((L : ℝ) ^ 4 * w₂ ^ L)) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hw₂0.le hw₂1).const_mul ((x - b) * K₁))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hg, hdec, eventually_ge_atTop 1, eventually_ge_atTop ⌈Lam⌉₊,
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 80))] with L hL hD hl hLamL hsmall
  intro hcount
  have hsmall' : q ^ L + (x - b) * K₁ * ((L : ℝ) ^ 4 * w₂ ^ L) < 1 / 80 := hsmall
  have hpos : 0 < L := hl
  have : NeZero L := ⟨hpos.ne'⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hpos
  obtain ⟨s, R, hsm, hsz, hRd, hRb, hRr, -⟩ := hreg L
  rw [survivorCount_eq_card C hsm] at hcount
  have h2ρ : 2 * ρ / 2 = ρ := by ring
  rw [h2ρ] at hRb
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = K₁ * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    positivity
  have hvL : 0 < v ^ L := pow_pos hv L
  -- the regularized function on the disc and on the cold radius
  have hFM : ∀ z ∈ closedBall (b : ℂ) ρ, ‖R z‖ ≤ B := fun z hz ↦
    (hRb z hz).trans (by
      rw [hBdef]
      exact mul_le_mul_of_nonneg_right hK₁M (by positivity))
  have hleft : ∀ y : ℝ, b - ρ ≤ y → y ≤ b → ‖R (y : ℂ)‖ ≤ B * v ^ L := by
    intro y hy1 hy2
    have hy0 : 0 < y := lt_of_lt_of_le hb hy1
    have habs : |y - b| < 2 * ρ := by
      rw [abs_lt]
      constructor <;> linarith
    have hyc : (y : ℂ) ∈ closedBall (b : ℂ) (2 * ρ / 2) := by
      rw [h2ρ, mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hW : ‖weight (2 * ρ) s (y : ℂ)‖ ≤ 1 :=
      weight_le (by positivity) (fun a ha ↦ ((hsm a).mp ha).1) hyc
    have h1 := hD y ⟨hy1, hy2⟩ 1
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1
    rw [hRr y hy0 habs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖weight (2 * ρ) s (y : ℂ)‖ * |deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y|
        ≤ 1 * (1536 * (d : ℝ) * (L : ℝ) ^ 4 * v ^ L) :=
          mul_le_mul hW h1 (abs_nonneg _) zero_le_one
      _ ≤ B * v ^ L := by
          rw [one_mul, hBdef]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK₁d (by positivity)) hvL.le
  have hdiff : DiffContOnCl ℂ R (ball (b : ℂ) ρ) :=
    hRd.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have hwL : (v ^ L : ℝ) ^ (1 - t₀) = w ^ L := by
    rw [hwdef, ← Real.rpow_mul_natCast hv.le, ← Real.rpow_natCast_mul hv.le, mul_comm (L : ℝ)]
  -- between the two constants, at the couplings of `[b, x]`
  have hRy : ∀ y ∈ Icc b x, ‖R (y : ℂ)‖ ≤ B * w ^ L := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hyb | hyb
    · rw [← hyb]
      exact (hleft b (by linarith) le_rfl).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvw L) hB.le)
    · obtain ⟨t, ht0, htθ, hty⟩ := exists_exponent_of_slitDisc hρ hθ0 hθle hdiff hFM hleft
        (x := y) hyb (hy.2.trans hxeq.ge)
      have ht4 : t * Real.pi ≤ 4 * θ := by linarith
      have htt : t ≤ t₀ := by
        refine le_of_mul_le_mul_right ?_ Real.pi_pos
        rw [ht₀π]
        exact ht4
      have e1 : (B * v ^ L) ^ (1 - t) * B ^ t = B * (v ^ L) ^ (1 - t) := by
        rw [Real.mul_rpow hB.le hvL.le, mul_right_comm, ← Real.rpow_add hB, sub_add_cancel,
          Real.rpow_one]
      rw [e1] at hty
      refine hty.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
      rw [← hwL]
      exact Real.rpow_le_rpow_of_exponent_ge hvL (pow_le_one₀ hv.le hv1.le) (by linarith)
  -- the slope of the comparison on `[b, x]`
  have hLamL4 : Lam * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 5 := by
    have hLamle : Lam ≤ L := (Nat.le_ceil Lam).trans (by exact_mod_cast hLamL)
    calc Lam * (L : ℝ) ^ 4 ≤ L * (L : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hLamle (by positivity)
      _ = (L : ℝ) ^ 5 := by ring
  have hder : ∀ y ∈ Icc b x, ‖deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y‖ ≤
      B * w ^ L * (Lam * (L : ℝ) ^ 4) ^ s.card := by
    intro y hy
    have hy0 : 0 < y := hb0.trans_le hy.1
    have habs : |y - b| < 2 * ρ := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2, hx.2]
    have hW := weight_real_ge C L (by positivity : 0 < 2 * ρ) hsz y
    have hRn := hRy y hy
    rw [hRr y hy0 habs, norm_mul, Complex.norm_real] at hRn
    have hμ : 1 / (128 * (2 * ρ) * (d : ℝ) * (L : ℝ) ^ 4) * (Lam * (L : ℝ) ^ 4) = 1 := by
      rw [hLamdef, one_div, inv_mul_eq_div, div_eq_one_iff_eq (by positivity)]
      ring
    have hk1 : (1 / (128 * (2 * ρ) * (d : ℝ) * (L : ℝ) ^ 4)) ^ s.card *
        (Lam * (L : ℝ) ^ 4) ^ s.card = 1 := by
      rw [← mul_pow, hμ, one_pow]
    calc ‖deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y‖
        = (1 / (128 * (2 * ρ) * (d : ℝ) * (L : ℝ) ^ 4)) ^ s.card *
            ‖deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y‖ *
            (Lam * (L : ℝ) ^ 4) ^ s.card := by
          rw [mul_right_comm, hk1, one_mul]
      _ ≤ ‖weight (2 * ρ) s (y : ℂ)‖ * ‖deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y‖ *
            (Lam * (L : ℝ) ^ 4) ^ s.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
            (by positivity)
      _ ≤ B * w ^ L * (Lam * (L : ℝ) ^ 4) ^ s.card :=
          mul_le_mul_of_nonneg_right hRn (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun y ↦ swapDefect4D G C.wilsonPlaq y L) (s := Icc b x)
    (fun y hy ↦ (hasDerivAt_swapDefect4D C.continuous_wilsonPlaq (hb0.trans_le hy.1)
      hpos).differentiableAt)
    hder (convex_Icc b x) (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le)
  beta_reduce at hmvt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.1)] at hmvt
  have hx0 : swapDefect4D G C.wilsonPlaq x L ≤ swapDefect4D G C.wilsonPlaq b L +
      B * w ^ L * (Lam * (L : ℝ) ^ 4) ^ s.card * (x - b) := by
    linarith [(le_abs_self _).trans hmvt]
  -- the count against the rate
  have hpowk : (Lam * (L : ℝ) ^ 4) ^ s.card ≤ (w₂ / w) ^ L := by
    calc (Lam * (L : ℝ) ^ 4) ^ s.card ≤ ((L : ℝ) ^ 5) ^ s.card :=
          pow_le_pow_left₀ (by positivity) hLamL4 _
      _ = Real.exp ((s.card : ℝ) * Real.log L * 5) := by
          rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hLr]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp ((L : ℝ) * (5 * c)) := Real.exp_le_exp.mpr (by linarith)
      _ = (w₂ / w) ^ L := by rw [Real.exp_nat_mul, hexp]
  have hbase : swapDefect4D G C.wilsonPlaq b L ≤ q ^ L := hL b ⟨by linarith, le_rfl⟩
  have hww : w ^ L * (w₂ / w) ^ L = w₂ ^ L := by
    rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hw.ne']
  calc swapDefect4D G C.wilsonPlaq x L
      ≤ swapDefect4D G C.wilsonPlaq b L +
          B * w ^ L * (Lam * (L : ℝ) ^ 4) ^ s.card * (x - b) := hx0
    _ ≤ q ^ L + B * w ^ L * (w₂ / w) ^ L * (x - b) :=
        add_le_add hbase (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowk (by positivity)) (sub_nonneg.mpr hx.1.le))
    _ = q ^ L + (x - b) * K₁ * ((L : ℝ) ^ 4 * w₂ ^ L) := by
        rw [mul_assoc B, hww, hBdef]
        ring
    _ ≤ 1 / 80 := hsmall'.le

/-- A cold stretch `[b - ρ, b]` of positive couplings and a coupling of `(b, b + ρ)` with no cold
    box: the number `k` of the surviving zeros in the disc of radius `2 ρ` about `b` has
    `k log L > c L` at every large side `L`, with one `c > 0`. -/
theorem survivors_of_not_cold (C : CompactNonAbelianGaugeCarrier G d) {b ρ x : ℝ}
    (hs : Icc (b - ρ) b ⊆ coldSet C) (hh : x ∉ coldSet C) (hb : 0 < b - ρ) (hρ : 0 < ρ)
    (hx : x ∈ Ioo b (b + ρ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      c * L < (survivorCount C L (ball (b : ℂ) (2 * ρ)) : ℝ) * Real.log L := by
  obtain ⟨c, hc, h⟩ := cold_of_few_survivors C hs hb hρ hx
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with L hL hl
  by_contra hn
  exact hh ⟨L, hl, hL (not_lt.mp hn)⟩

/-- At a first coupling with no cold box, in every disc about it the number `k` of the surviving
    zeros has `k log L > c L` at every large side `L`, with one `c > 0`. -/
theorem survivors_at_first_failure (C : CompactNonAbelianGaugeCarrier G d) {x : ℝ}
    (hx : 0 < x) (hs : ∀ b : ℝ, b < x → b ∈ coldSet C) (hh : x ∉ coldSet C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      c * L < (survivorCount C L (ball (x : ℂ) ε) : ℝ) * Real.log L := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min x ε / 5 := ⟨_, rfl⟩
  have hd : 0 < δ := by
    rw [hδdef]
    positivity
  have h1 : 5 * δ ≤ x := by
    rw [hδdef]
    linarith [min_le_left x ε]
  have h2 : 5 * δ ≤ ε := by
    rw [hδdef]
    linarith [min_le_right x ε]
  obtain ⟨c, hc, ha⟩ := survivors_of_not_cold C (b := x - δ) (ρ := 2 * δ)
    (fun b hb ↦ hs b (by linarith [hb.2])) hh (by linarith) (by linarith)
    ⟨by linarith, by linarith⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [ha, eventually_ge_atTop 1] with L hL hl
  have hsub : ball ((x - δ : ℝ) : ℂ) (2 * (2 * δ)) ⊆ ball (x : ℂ) ε := by
    intro z hz
    have hd' : dist ((x - δ : ℝ) : ℂ) (x : ℂ) = δ := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x - δ - x = -δ by ring, abs_neg, abs_of_pos hd]
    exact mem_ball.mpr ((dist_triangle z ((x - δ : ℝ) : ℂ) (x : ℂ)).trans_lt
      (by linarith [mem_ball.mp hz]))
  have hmono : (survivorCount C L (ball ((x - δ : ℝ) : ℂ) (2 * (2 * δ))) : ℝ) ≤
      survivorCount C L (ball (x : ℂ) ε) :=
    Nat.cast_le.mpr (survivorCount_mono C L he hsub)
  exact hL.trans_le (mul_le_mul_of_nonneg_right hmono
    (Real.log_nonneg (by exact_mod_cast hl)))

/-- If every coupling `x > 0` has a disc about it in which, for every `η > 0`, the number `k` of
    the surviving zeros has `k log L ≤ η L` at infinitely many sides `L`, then every coupling has
    a cold box. -/
theorem every_coupling_of_sparse_survivors (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∃ᶠ L : ℕ in atTop, (survivorCount C L (ball (x : ℂ) ε) : ℝ) * Real.log L ≤ η * L)
    (b : ℝ) : b ∈ coldSet C := by
  by_contra hn
  obtain ⟨x, _, hlo, hh, hs, _⟩ := carrier_first_noncold C hn
  have hd : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hx : 0 < x := lt_trans (by positivity) hlo
  obtain ⟨ε, he, hf⟩ := h x hx
  obtain ⟨c, hc, hev⟩ := survivors_at_first_failure C hx hs hh he
  obtain ⟨L, hle, hlt⟩ := ((hf c hc).and_eventually hev).exists
  exact absurd hle (not_le.mpr hlt)

/-- For a compact connected simple Lie group: under the hypothesis of
    `every_coupling_of_sparse_survivors` the last cold coupling tends to infinity along all
    sides. -/
theorem tendsto_lastColdOf_of_sparse_survivors (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∃ᶠ N : ℕ in atTop,
        (survivorCount L.carrier N (ball (x : ℂ) ε) : ℝ) * Real.log N ≤ η * N) :
    Tendsto (lastColdOf G L) atTop atTop := by
  refine (unboundedCold_iff_tendsto_lastColdOf G L).mp fun B ↦ ?_
  obtain ⟨N, hN, hc⟩ := every_coupling_of_sparse_survivors L.carrier h B
  exact ⟨B, le_rfl, N, hN, hc⟩

/-- For a compact connected simple Lie group and a base side `M₀`: under the hypothesis of
    `every_coupling_of_sparse_survivors` the last cold couplings of the rungs `13 ^ m * M₀` of
    the ladder tend to infinity. -/
theorem tendsto_lastColdScheduleOf_of_sparse_survivors
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∃ᶠ N : ℕ in atTop,
        (survivorCount L.carrier N (ball (x : ℂ) ε) : ℝ) * Real.log N ≤ η * N) :
    Tendsto (lastColdScheduleOf G L M₀) atTop atTop := by
  refine (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM₀).mp fun B ↦ ?_
  obtain ⟨N, hN, hc⟩ := every_coupling_of_sparse_survivors L.carrier h B
  exact ⟨B, le_rfl, N, hN, hc⟩

/-! ### A count that grows with the side where the cold couplings stop -/

/-- Between two circles. A function differentiable on the closed disc of radius `R₃` about `c`,
    at most `M` there and at most `M δ` on the closed disc of radius `R₁`, is at most
    `M max (δ (R₂ ^ n / R₁ ^ n)) (R₂ ^ n / R₃ ^ n)` on the closed disc of radius `R₂`, for
    every `n`. -/
theorem annulus_bound {f : ℂ → ℂ} {c : ℂ} {R₁ R₂ R₃ M δ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂)
    (h23 : R₂ ≤ R₃) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : DifferentiableOn ℂ f (closedBall c R₃))
    (hb : ∀ z ∈ closedBall c R₃, ‖f z‖ ≤ M)
    (hs : ∀ z ∈ closedBall c R₁, ‖f z‖ ≤ M * δ) (n : ℕ)
    {z : ℂ} (hz : z ∈ closedBall c R₂) :
    ‖f z‖ ≤ M * max (δ * (R₂ ^ n / R₁ ^ n)) (R₂ ^ n / R₃ ^ n) := by
  have h2 : 0 < R₂ := h1.trans_le h12
  have h3 : 0 < R₃ := h2.trans_le h23
  by_cases hz1 : dist z c ≤ R₁
  · refine (hs z (mem_closedBall.mpr hz1)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact (le_mul_of_one_le_right hδ ((one_le_div (pow_pos h1 n)).mpr
      (pow_le_pow_left₀ h1.le h12 n))).trans (le_max_left _ _)
  have hz1' : R₁ < dist z c := not_le.mp hz1
  by_cases hz3 : dist z c = R₃
  · have h23' : R₃ ≤ R₂ := hz3 ▸ mem_closedBall.mp hz
    have hone : (1 : ℝ) ≤ R₂ ^ n / R₃ ^ n :=
      (one_le_div (pow_pos h3 n)).mpr (pow_le_pow_left₀ h3.le h23' n)
    calc ‖f z‖ ≤ M := hb z (mem_closedBall.mpr hz3.le)
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * max (δ * (R₂ ^ n / R₁ ^ n)) (R₂ ^ n / R₃ ^ n) :=
          mul_le_mul_of_nonneg_left (hone.trans (le_max_right _ _)) hM
  have hz3' : dist z c < R₃ := lt_of_le_of_ne ((mem_closedBall.mp hz).trans h23) hz3
  have hdist : Continuous fun w : ℂ ↦ dist w c := continuous_id.dist continuous_const
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ, U = {w | R₁ < dist w c} ∩ {w | dist w c < R₃} := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℂ, T = {w | R₁ ≤ dist w c} ∩ {w | dist w c ≤ R₃} := ⟨_, rfl⟩
  have hUmem : ∀ w, w ∈ U ↔ R₁ < dist w c ∧ dist w c < R₃ := fun w ↦ by
    rw [hUdef]
    exact Iff.rfl
  have hTmem : ∀ w, w ∈ T ↔ R₁ ≤ dist w c ∧ dist w c ≤ R₃ := fun w ↦ by
    rw [hTdef]
    exact Iff.rfl
  have hUo : IsOpen U := by
    rw [hUdef]
    exact (isOpen_lt continuous_const hdist).inter (isOpen_lt hdist continuous_const)
  have hTc : IsClosed T := by
    rw [hTdef]
    exact (isClosed_le continuous_const hdist).inter (isClosed_le hdist continuous_const)
  have hUT : closure U ⊆ T :=
    closure_minimal (fun w hw ↦ (hTmem w).mpr ⟨((hUmem w).mp hw).1.le, ((hUmem w).mp hw).2.le⟩)
      hTc
  have hTsub : T ⊆ closedBall c R₃ := fun w hw ↦ mem_closedBall.mpr ((hTmem w).mp hw).2
  have hne : ∀ w ∈ T, (w - c) ^ n ≠ 0 := fun w hw ↦
    pow_ne_zero n (sub_ne_zero.mpr (dist_pos.mp (h1.trans_le ((hTmem w).mp hw).1)))
  have hpow : Differentiable ℂ fun w : ℂ ↦ (w - c) ^ n := by fun_prop
  have hgd : DiffContOnCl ℂ (fun w ↦ f w / (w - c) ^ n) U :=
    ⟨(hf.mono fun w hw ↦ hTsub (hUT (subset_closure hw))).div hpow.differentiableOn
        fun w hw ↦ hne w (hUT (subset_closure hw)),
      ((hf.continuousOn.mono hTsub).div hpow.continuous.continuousOn hne).mono hUT⟩
  have hUb : Bornology.IsBounded U :=
    isBounded_closedBall.subset fun w hw ↦ mem_closedBall.mpr ((hUmem w).mp hw).2.le
  have hfr : ∀ w ∈ frontier U, ‖f w / (w - c) ^ n‖ ≤ M * max (δ / R₁ ^ n) (1 / R₃ ^ n) := by
    intro w hw
    have hwT : w ∈ T := hUT (frontier_subset_closure hw)
    have hwU : w ∉ U := by
      rw [frontier, hUo.interior_eq] at hw
      exact hw.2
    rw [norm_div, norm_pow, ← dist_eq_norm]
    by_cases hw1 : dist w c ≤ R₁
    · have he : dist w c = R₁ := le_antisymm hw1 ((hTmem w).mp hwT).1
      rw [he]
      refine (div_le_div_of_nonneg_right (hs w (mem_closedBall.mpr hw1)) (by positivity)).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hM
    · have he : dist w c = R₃ :=
        le_antisymm ((hTmem w).mp hwT).2
          (not_lt.mp fun hlt ↦ hwU ((hUmem w).mpr ⟨not_le.mp hw1, hlt⟩))
      rw [he]
      refine (div_le_div_of_nonneg_right (hb w (mem_closedBall.mpr he.le))
        (by positivity)).trans ?_
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM
  have hzU : z ∈ U := (hUmem z).mpr ⟨hz1', hz3'⟩
  have hg := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hgd hfr (subset_closure hzU)
  beta_reduce at hg
  have hzc : 0 < dist z c := h1.trans hz1'
  have hfz : ‖f z‖ = ‖f z / (z - c) ^ n‖ * dist z c ^ n := by
    rw [norm_div, norm_pow, ← dist_eq_norm, div_mul_cancel₀ _ (pow_ne_zero n hzc.ne')]
  have e1 : δ / R₁ ^ n * R₂ ^ n = δ * (R₂ ^ n / R₁ ^ n) := by ring
  have e2 : 1 / R₃ ^ n * R₂ ^ n = R₂ ^ n / R₃ ^ n := by ring
  rw [hfz]
  calc ‖f z / (z - c) ^ n‖ * dist z c ^ n
      ≤ M * max (δ / R₁ ^ n) (1 / R₃ ^ n) * R₂ ^ n :=
        mul_le_mul hg (pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) n)
          (pow_nonneg dist_nonneg n) (mul_nonneg hM (le_max_of_le_left (by positivity)))
    _ = M * max (δ * (R₂ ^ n / R₁ ^ n)) (R₂ ^ n / R₃ ^ n) := by
        rw [mul_assoc, max_mul_of_nonneg _ _ (pow_nonneg h2.le n), e1, e2]

/-- From a real diameter to a disc. A function differentiable on the closed disc of radius `ρ`
    about a real centre `c`, at most `B` there and at most `B exp (-t)` on the real diameter, is
    at most `B exp (-t / 2)` on the closed disc of radius `ρ / 8`. -/
theorem disc_of_diameter {f : ℂ → ℂ} {c ρ B t : ℝ} (hρ : 0 < ρ) (hB : 0 < B) (ht : 0 ≤ t)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (c : ℂ) ρ, ‖f z‖ ≤ B)
    (hd : ∀ y : ℝ, |y - c| ≤ ρ → ‖f (y : ℂ)‖ ≤ B * Real.exp (-t))
    {z : ℂ} (hz : z ∈ closedBall (c : ℂ) (ρ / 8)) : ‖f z‖ ≤ B * Real.exp (-t / 2) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hmaps : MapsTo (fun w : ℂ ↦ (c : ℂ) + (ρ : ℂ) * w) (closedBall 0 1)
      (closedBall (c : ℂ) ρ) := by
    intro w hw
    change (c : ℂ) + (ρ : ℂ) * w ∈ closedBall (c : ℂ) ρ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp hw)
  have hφ : DifferentiableOn ℂ (fun w : ℂ ↦ (c : ℂ) + (ρ : ℂ) * w) (closedBall 0 1) := by
    fun_prop
  have hgd : DifferentiableOn ℂ (fun w : ℂ ↦ f ((c : ℂ) + (ρ : ℂ) * w) / (B : ℂ))
      (closedBall 0 1) := (hf.comp hφ hmaps).div_const _
  have hBn : ‖(B : ℂ)‖ = B := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hgb : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f ((c : ℂ) + (ρ : ℂ) * w) / (B : ℂ)‖ ≤ 1 := by
    intro w hw
    rw [norm_div, hBn, div_le_one hB]
    exact hb _ (hmaps (mem_closedBall_zero_iff.mpr hw))
  have hgr : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 →
      ‖f ((c : ℂ) + (ρ : ℂ) * w) / (B : ℂ)‖ ≤ Real.exp (-t) := by
    intro w hw him
    have hpt : (c : ℂ) + (ρ : ℂ) * w = ((c + ρ * w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    have habs : |c + ρ * w.re - c| ≤ ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le ((Complex.abs_re_le_norm w).trans hw)
    rw [norm_div, hBn, div_le_iff₀ hB, hpt, mul_comm (Real.exp (-t)) B]
    exact hd _ habs
  have hw8 : ‖(z - (c : ℂ)) / (ρ : ℂ)‖ ≤ 1 / 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_le_iff₀ hρ,
      ← dist_eq_norm]
    linarith [mem_closedBall.mp hz]
  have h1 := diameter_bound (f := fun w : ℂ ↦ f ((c : ℂ) + (ρ : ℂ) * w) / (B : ℂ)) le_rfl ht
    hgd hgb hgr ((z - (c : ℂ)) / (ρ : ℂ)) hw8
  beta_reduce at h1
  rw [mul_comm (ρ : ℂ), div_mul_cancel₀ _ hρc, add_sub_cancel, norm_div, hBn, one_mul,
    div_le_iff₀ hB] at h1
  rw [mul_comm B]
  exact h1

/-- The product of the distances to `i + j` points, `i ≤ j`, when `i` of them are at least
    `ℓ / 128` away in the product and each of the other `j` is at least `ℓ / 8` away. -/
theorem split_pow {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {i j : ℕ} (hij : i ≤ j) :
    (ℓ / 32) ^ (i + j) ≤ (ℓ / 128) ^ i * (ℓ / 8) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have e : (ℓ / 128) ^ i * (ℓ / 8) ^ i = (ℓ / 32) ^ i * (ℓ / 32) ^ i := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  calc (ℓ / 32) ^ (i + (i + m)) = (ℓ / 32) ^ i * (ℓ / 32) ^ i * (ℓ / 32) ^ m := by
        rw [pow_add, pow_add]
        ring
    _ ≤ (ℓ / 32) ^ i * (ℓ / 32) ^ i * (ℓ / 8) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m)
          (by positivity)
    _ = (ℓ / 128) ^ i * (ℓ / 8) ^ (i + m) := by
        rw [pow_add, ← e]
        ring

/-- An interval far, in the product, from finitely many reals. For reals `g a`, `a ∈ s`, and
    `α < β` there is a subinterval `[α', β']` of `[α, β]`, `α' < β'`, on which
    `((β - α) / 32) ^ k ≤ ∏ a ∈ s, |t - g a|`, `k` the number of elements of `s`. -/
theorem exists_far_interval {ι : Type*} (g : ι → ℝ) :
    ∀ (k : ℕ) (s : Finset ι), s.card = k → ∀ α β : ℝ, α < β →
      ∃ α' β' : ℝ, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧
        ∀ t ∈ Icc α' β', ((β - α) / 32) ^ s.card ≤ ∏ a ∈ s, |t - g a| := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hk α β hαβ
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hs : s = ∅ := Finset.card_eq_zero.mp (hk.trans h0)
      exact ⟨α, β, le_rfl, hαβ, le_rfl, fun t _ ↦ by rw [hs]; simp⟩
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = β - α := ⟨_, rfl⟩
    have hℓ0 : 0 < ℓ := by
      rw [hℓdef]
      linarith
    rw [← hℓdef]
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Finset ι, s₁ = s.filter fun a ↦ g a < α + ℓ / 2 := ⟨_, rfl⟩
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : Finset ι, s₂ = s.filter fun a ↦ ¬ g a < α + ℓ / 2 := ⟨_, rfl⟩
    have hcard : s₁.card + s₂.card = s.card := by
      rw [hs₁, hs₂]
      exact Finset.card_filter_add_card_filter_not _
    have hprod : ∀ t : ℝ,
        (∏ a ∈ s₁, |t - g a|) * ∏ a ∈ s₂, |t - g a| = ∏ a ∈ s, |t - g a| := fun t ↦ by
      rw [hs₁, hs₂]
      exact Finset.prod_filter_mul_prod_filter_not s _ _
    rcases le_or_gt s₁.card s₂.card with hle | hgt
    · obtain ⟨α', β', h1, h2, h3, h4⟩ :=
        ih s₁.card (by omega) s₁ rfl (α + ℓ / 8) (α + 3 * ℓ / 8) (by linarith)
      refine ⟨α', β', by linarith, h2, by linarith, fun t ht ↦ ?_⟩
      have hfar : ∀ a ∈ s₂, ℓ / 8 ≤ |t - g a| := by
        intro a ha
        rw [hs₂] at ha
        have hga : α + ℓ / 2 ≤ g a := not_lt.mp (Finset.mem_filter.mp ha).2
        rw [abs_sub_comm]
        exact le_trans (by linarith [ht.2]) (le_abs_self _)
      have h2' : (ℓ / 8) ^ s₂.card ≤ ∏ a ∈ s₂, |t - g a| := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfar
      have h1' := h4 t ht
      rw [show (α + 3 * ℓ / 8 - (α + ℓ / 8)) / 32 = ℓ / 128 by ring] at h1'
      rw [← hprod t, ← hcard]
      exact (split_pow hℓ0.le hle).trans
        (mul_le_mul h1' h2' (by positivity) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
    · obtain ⟨α', β', h1, h2, h3, h4⟩ :=
        ih s₂.card (by omega) s₂ rfl (α + 5 * ℓ / 8) (α + 7 * ℓ / 8) (by linarith)
      refine ⟨α', β', by linarith, h2, by linarith, fun t ht ↦ ?_⟩
      have hfar : ∀ a ∈ s₁, ℓ / 8 ≤ |t - g a| := by
        intro a ha
        rw [hs₁] at ha
        have hga : g a < α + ℓ / 2 := (Finset.mem_filter.mp ha).2
        exact le_trans (by linarith [ht.1]) (le_abs_self _)
      have h1' : (ℓ / 8) ^ s₁.card ≤ ∏ a ∈ s₁, |t - g a| := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfar
      have h2' := h4 t ht
      rw [show (α + 7 * ℓ / 8 - (α + 5 * ℓ / 8)) / 32 = ℓ / 128 by ring] at h2'
      rw [← hprod t, ← hcard, add_comm s₁.card s₂.card, mul_comm (∏ a ∈ s₁, |t - g a|)]
      exact (split_pow hℓ0.le hgt.le).trans
        (mul_le_mul h2' h1' (by positivity) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))

/-- A point of `[α, β]` outside a finite set and far, in the product, from finitely many
    reals. -/
theorem exists_far_point {ι : Type*} (g : ι → ℝ) (s : Finset ι) {α β : ℝ} (h : α < β)
    {bad : Set ℝ} (hbad : bad.Finite) :
    ∃ t ∈ Icc α β, t ∉ bad ∧ ((β - α) / 32) ^ s.card ≤ ∏ a ∈ s, |t - g a| := by
  obtain ⟨α', β', h1, h2, h3, h4⟩ := exists_far_interval g s.card s rfl α β h
  obtain ⟨t, ht, htb⟩ := (Icc_infinite h2).exists_notMem_finite hbad
  exact ⟨t, ⟨h1.trans ht.1, ht.2.trans h3⟩, htb, h4 t ht⟩

/-- The zeros of an entire function in a disc about a point where it does not vanish are
    finitely many. -/
theorem zeros_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0) (r : ℝ) :
    {z : ℂ | z ∈ ball c r ∧ f z = 0}.Finite := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr]
    simp
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (3 * r)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hpos : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / ‖f c‖) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨g, s, -, -, -, -, hs, -⟩ := strip_zeros m hr hf hc ((div_lt_iff₀ hpos).mp hm)
    fun z hz ↦ hM z hz
  exact s.finite_toSet.subset fun z hz ↦ Finset.mem_coe.mpr ((hs z).mpr hz)

/-- Along a segment. For entire `H`, `F` that do not vanish on the segment `p + s e`,
    `0 ≤ s ≤ T`, with `‖2 H' / H - F' / F‖ ≤ D` on it: the modulus of `H ^ 2 / F` at the end of
    the segment is at most its modulus at the start times `exp (D ‖e‖ T)`. -/
theorem ratio_along_segment {H F : ℂ → ℂ} (hH : Differentiable ℂ H) (hF : Differentiable ℂ F)
    {p e : ℂ} {T D : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ s ∈ Icc (0 : ℝ) T, H (p + (s : ℂ) * e) ≠ 0 ∧ F (p + (s : ℂ) * e) ≠ 0)
    (hD : ∀ s ∈ Icc (0 : ℝ) T,
      ‖2 * logDeriv H (p + (s : ℂ) * e) - logDeriv F (p + (s : ℂ) * e)‖ ≤ D) :
    ‖H (p + (T : ℂ) * e) * H (p + (T : ℂ) * e) / F (p + (T : ℂ) * e)‖ ≤
      ‖H p * H p / F p‖ * Real.exp (D * ‖e‖ * T) := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ p + (s : ℂ) * e) e s := fun s ↦ by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const e).const_add p
  have hΦ : ∀ w : ℂ, H w ≠ 0 → F w ≠ 0 → HasDerivAt (fun z ↦ H z * H z / F z)
      ((2 * logDeriv H w - logDeriv F w) * (H w * H w / F w)) w := by
    intro w hHw hFw
    have hne : H w * H w / F w ≠ 0 := div_ne_zero (mul_ne_zero hHw hHw) hFw
    have hmul : DifferentiableAt ℂ (fun z ↦ H z * H z) w := (hH w).mul (hH w)
    have hd : DifferentiableAt ℂ (fun z ↦ H z * H z / F z) w := hmul.div (hF w) hFw
    have hlog : logDeriv (fun z ↦ H z * H z / F z) w = 2 * logDeriv H w - logDeriv F w := by
      rw [logDeriv_fun_div (f := fun z ↦ H z * H z) (g := F) w (mul_ne_zero hHw hHw) hFw hmul
          (hF w), logDeriv_fun_mul (f := H) (g := H) w hHw hHw (hH w) (hH w)]
      ring
    have hder : deriv (fun z ↦ H z * H z / F z) w =
        (2 * logDeriv H w - logDeriv F w) * (H w * H w / F w) := by
      rw [← hlog, logDeriv_apply, div_mul_cancel₀ _ hne]
    rw [← hder]
    exact hd.hasDerivAt
  have hder : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt
      (fun s : ℝ ↦ H (p + (s : ℂ) * e) * H (p + (s : ℂ) * e) / F (p + (s : ℂ) * e))
      (e * ((2 * logDeriv H (p + (s : ℂ) * e) - logDeriv F (p + (s : ℂ) * e)) *
        (H (p + (s : ℂ) * e) * H (p + (s : ℂ) * e) / F (p + (s : ℂ) * e)))) s :=
    fun s hs ↦ HasDerivAt.scomp s (hΦ _ (h0 s hs).1 (h0 s hs).2) (hγ s)
  have hcont : ContinuousOn
      (fun s : ℝ ↦ H (p + (s : ℂ) * e) * H (p + (s : ℂ) * e) / F (p + (s : ℂ) * e))
      (Icc 0 T) := fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f' := fun s : ℝ ↦ e * ((2 * logDeriv H (p + (s : ℂ) * e) - logDeriv F (p + (s : ℂ) * e)) *
      (H (p + (s : ℂ) * e) * H (p + (s : ℂ) * e) / F (p + (s : ℂ) * e))))
    (δ := ‖H p * H p / F p‖) (K := D * ‖e‖) (ε := 0) hcont
    (fun s hs ↦ (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp)
    (fun s hs ↦ by
      rw [add_zero, norm_mul, norm_mul]
      calc _ ≤ ‖e‖ * (D * ‖H (p + (s : ℂ) * e) * H (p + (s : ℂ) * e) / F (p + (s : ℂ) * e)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hD s (Ico_subset_Icc_self hs)) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring)
    T (right_mem_Icc.mpr hT)
  rw [gronwallBound_ε0, sub_zero] at hbound
  exact hbound

/-- At a real coupling `y ≥ 0` the modulus of `Z_half ^ 2 / Z_full` is the exponential of the
    comparison. -/
theorem norm_ratio_real (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {y : ℝ}
    (hy : 0 ≤ y) :
    ‖part C (boxHalf4D L) y * part C (boxHalf4D L) y / part C (boxFull4D L) y‖ =
      Real.exp (swapDefect4D G C.wilsonPlaq y L) := by
  have hl := NeZero.pos L
  have hh := wilsonPartition4D_pos G C.continuous_wilsonPlaq y (boxHalf4D L)
  have hf := wilsonPartition4D_pos G C.continuous_wilsonPlaq y (boxFull4D L)
  have e1 : swapDefect4D G C.wilsonPlaq y L =
      2 * Real.log (wilsonPartition4D G C.wilsonPlaq y (boxHalf4D L)) -
        Real.log (wilsonPartition4D G C.wilsonPlaq y (boxFull4D L)) := by
    unfold swapDefect4D
    rw [dite_eq_left hl, max_eq_left hy]
  unfold part
  rw [wilsonPartition4DComplex_ofReal, wilsonPartition4DComplex_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (mul_pos hh hh) hf), e1, two_mul, ← Real.log_mul hh.ne' hh.ne',
    ← Real.log_div (mul_pos hh hh).ne' hf.ne', Real.exp_log (div_pos (mul_pos hh hh) hf)]

/-- The weight of a finite set of couplings at `w` is at least `(ℓ / (64 r)) ^ k` when the
    product of the distances of a coordinate of `w` to the same coordinate of the `k` couplings
    is at least `(ℓ / 32) ^ k`. -/
theorem weight_ge_of_proj {pr : ℂ → ℝ} (hpr : ∀ z w : ℂ, |pr w - pr z| ≤ ‖w - z‖) {r : ℝ}
    (hr : 0 < r) (s : Finset ℂ) (w : ℂ) {ℓ : ℝ}
    (h : (ℓ / 32) ^ s.card ≤ ∏ a ∈ s, |pr w - pr a|) :
    (ℓ / (64 * r)) ^ s.card ≤ ‖weight r s w‖ := by
  have e : ℓ / (64 * r) = ℓ / 32 / (2 * r) := by
    rw [div_div]
    congr 1
    ring
  unfold weight
  rw [e, div_pow, norm_prod]
  calc (ℓ / 32) ^ s.card / (2 * r) ^ s.card
      ≤ (∏ a ∈ s, |pr w - pr a|) / (2 * r) ^ s.card :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = ∏ a ∈ s, |pr w - pr a| / (2 * r) := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
    _ ≤ ∏ a ∈ s, ‖(w - a) / ((2 * r : ℝ) : ℂ)‖ := by
        refine Finset.prod_le_prod₀ (fun a _ ↦ by positivity) fun a _ ↦ ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
        exact div_le_div_of_nonneg_right (hpr a w) (by positivity)

/-- For `x ≥ 1` and `k ≤ κ L`: `x ^ k ≤ (x ^ κ) ^ L`. -/
theorem pow_le_pow_const {x κ : ℝ} (hx : 1 ≤ x) {k L : ℕ} (h : (k : ℝ) ≤ κ * L) :
    x ^ k ≤ (x ^ κ) ^ L := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_natCast (x ^ κ) L, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hx h

/-- For `x > 1` and `y > 0`: `x ^ (log y / log x) = y`. -/
theorem rpow_log_div {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x ^ (Real.log y / Real.log x) = y := by
  rw [Real.rpow_def_of_pos (by linarith), mul_comm, div_mul_cancel₀ _ (Real.log_pos hx).ne',
    Real.exp_log hy]

/-- The rate on the larger disc. For `0 < v₁`, `0 < v₂`, `Gam > 1`, `lam > 0` with
    `Gam ^ lam = v₂ / v₁`, and `n` the integer part of `lam L`:
    `max (v₁ ^ L Gam ^ n) ((1 / 2) ^ n) ≤ 2 (max v₂ ((1 / 2) ^ lam)) ^ L`. -/
theorem rate_of_floor {v₁ v₂ Gam lam : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hGam : 1 < Gam)
    (hlam : 0 < lam) (hGamlam : Gam ^ lam = v₂ / v₁) (L : ℕ) :
    max (v₁ ^ L * Gam ^ ⌊lam * (L : ℝ)⌋₊) (((1 : ℝ) / 2) ^ ⌊lam * (L : ℝ)⌋₊) ≤
      2 * max v₂ (((1 : ℝ) / 2) ^ lam) ^ L := by
  have hn1 : ((⌊lam * (L : ℝ)⌋₊ : ℕ) : ℝ) ≤ lam * L := Nat.floor_le (by positivity)
  have hn2 : lam * L - 1 ≤ ((⌊lam * (L : ℝ)⌋₊ : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one (lam * (L : ℝ))]
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = ⌊lam * (L : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hndef] at hn1 hn2 ⊢
  obtain ⟨h₂, hh₂def⟩ : ∃ h₂ : ℝ, h₂ = ((1 : ℝ) / 2) ^ lam := ⟨_, rfl⟩
  rw [← hh₂def]
  have hh₂0 : 0 < h₂ := by
    rw [hh₂def]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hw0 : 0 < max v₂ h₂ := lt_max_of_lt_left hv₂
  refine max_le ?_ ?_
  · have h2 : Gam ^ n ≤ (v₂ / v₁) ^ L := by
      rw [← hGamlam]
      exact pow_le_pow_const hGam.le hn1
    calc v₁ ^ L * Gam ^ n ≤ v₁ ^ L * (v₂ / v₁) ^ L :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hv₁.le L)
      _ = v₂ ^ L := by rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hv₁.ne']
      _ ≤ max v₂ h₂ ^ L := pow_le_pow_left₀ hv₂.le (le_max_left _ _) L
      _ ≤ 2 * max v₂ h₂ ^ L := by linarith [pow_pos hw0 L]
  · have h3 : ((1 : ℝ) / 2) ^ n ≤ 2 * h₂ ^ L := by
      rw [hh₂def, ← Real.rpow_natCast ((1 : ℝ) / 2) n, ← Real.rpow_natCast _ L,
        ← Real.rpow_mul (x := (1 : ℝ) / 2) (by norm_num)]
      calc ((1 : ℝ) / 2) ^ (n : ℝ) ≤ ((1 : ℝ) / 2) ^ (lam * L - 1) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn2
        _ = 2 * ((1 : ℝ) / 2) ^ (lam * L) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]
            ring
    exact h3.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh₂0.le (le_max_right _ _) L) (by norm_num))

/-- From the real diameter of a small disc to a larger disc. A function differentiable on the
    disc of radius `12 a` about a real centre `c`, at most `B` on the closed disc of radius `6 a`
    and at most `B v₀ ^ L` on the real diameter of the disc of radius `ρ ≤ a`, is at most
    `B max (exp (log v₀ / 2) ^ L (3 a / (ρ / 8)) ^ n) ((1 / 2) ^ n)` on the closed disc of
    radius `3 a`, for every `n`. -/
theorem small_on_large_disc {R : ℂ → ℂ} {c ρ a B v₀ : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ a)
    (hB : 0 < B) (hv₀ : 0 < v₀) (hv₀1 : v₀ < 1) (L n : ℕ)
    (hRd : DifferentiableOn ℂ R (ball (c : ℂ) (12 * a)))
    (hFM : ∀ z ∈ closedBall (c : ℂ) (6 * a), ‖R z‖ ≤ B)
    (hdiam : ∀ y : ℝ, |y - c| ≤ ρ → ‖R (y : ℂ)‖ ≤ B * v₀ ^ L)
    {z : ℂ} (hz : z ∈ closedBall (c : ℂ) (3 * a)) :
    ‖R z‖ ≤ B * max (Real.exp (Real.log v₀ / 2) ^ L * (3 * a / (ρ / 8)) ^ n)
      (((1 : ℝ) / 2) ^ n) := by
  have ha : 0 < a := hρ.trans_le hρa
  have hsub1 : closedBall (c : ℂ) ρ ⊆ closedBall (c : ℂ) (6 * a) :=
    closedBall_subset_closedBall (by linarith)
  have hsub2 : closedBall (c : ℂ) (6 * a) ⊆ ball (c : ℂ) (12 * a) :=
    closedBall_subset_ball (by linarith)
  have ht : 0 ≤ (L : ℝ) * (-Real.log v₀) :=
    mul_nonneg (Nat.cast_nonneg L) (neg_nonneg.mpr (Real.log_neg hv₀ hv₀1).le)
  have hexp1 : Real.exp (-((L : ℝ) * (-Real.log v₀))) = v₀ ^ L := by
    rw [mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hv₀]
  have hexp2 : Real.exp (-((L : ℝ) * (-Real.log v₀)) / 2) =
      Real.exp (Real.log v₀ / 2) ^ L := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsmall1 : ∀ w ∈ closedBall (c : ℂ) (ρ / 8),
      ‖R w‖ ≤ B * Real.exp (Real.log v₀ / 2) ^ L := by
    intro w hw
    have h1 := disc_of_diameter hρ hB ht (hRd.mono (hsub1.trans hsub2))
      (fun z hz ↦ hFM z (hsub1 hz))
      (fun y hy ↦ by
        rw [hexp1]
        exact hdiam y hy) hw
    rwa [hexp2] at h1
  have h1 := annulus_bound (R₁ := ρ / 8) (R₂ := 3 * a) (R₃ := 6 * a) (M := B)
    (δ := Real.exp (Real.log v₀ / 2) ^ L) (by positivity) (by linarith) (by linarith) hB.le
    (pow_nonneg (Real.exp_pos _).le L) (hRd.mono hsub2) hFM hsmall1 n hz
  have e2 : 3 * a / (6 * a) = 1 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [← div_pow, ← div_pow, e2] at h1
  exact h1

/-- Up, across, down. For entire `H`, `F`, real `u`, `v` within `a` of `c` and a height `τ ≥ 0`:
    if at every `w` of the three segments from `u` up to `u + i τ`, across to `v + i τ` and down
    to `v` neither function vanishes and `‖2 H' / H - F' / F‖ ≤ Dn`, then the modulus of
    `H ^ 2 / F` at `v` is at most its modulus at `u` times `exp (Dn (τ + |v - u| + τ))`. -/
theorem ratio_along_path {H F : ℂ → ℂ} (hH : Differentiable ℂ H) (hF : Differentiable ℂ F)
    {u v τ c a Dn : ℝ} (hτ : 0 ≤ τ) (huc : |u - c| ≤ a) (hvc : |v - c| ≤ a)
    (hpath : ∀ w : ℂ, |w.re - c| ≤ a → 0 ≤ w.im → w.im ≤ τ →
      (w.re = u ∨ w.re = v ∨ w.im = τ) →
      (H w ≠ 0 ∧ F w ≠ 0) ∧ ‖2 * logDeriv H w - logDeriv F w‖ ≤ Dn) :
    ‖H v * H v / F v‖ ≤
      ‖H u * H u / F u‖ * Real.exp (Dn * τ + Dn * |v - u| + Dn * τ) := by
  -- up from `u`
  have p1 : ∀ σ ∈ Icc (0 : ℝ) τ,
      (H ((u : ℂ) + (σ : ℂ) * Complex.I) ≠ 0 ∧ F ((u : ℂ) + (σ : ℂ) * Complex.I) ≠ 0) ∧
        ‖2 * logDeriv H ((u : ℂ) + (σ : ℂ) * Complex.I) -
          logDeriv F ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ Dn := by
    intro σ hσ
    have hre : ((u : ℂ) + (σ : ℂ) * Complex.I).re = u := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : ((u : ℂ) + (σ : ℂ) * Complex.I).im = σ := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    exact hpath _ (by rw [hre]; exact huc) (by rw [him]; exact hσ.1) (by rw [him]; exact hσ.2)
      (Or.inl hre)
  have r1 := ratio_along_segment hH hF (p := (u : ℂ)) (e := Complex.I) (T := τ) (D := Dn) hτ
    (fun σ hσ ↦ (p1 σ hσ).1) (fun σ hσ ↦ (p1 σ hσ).2)
  -- across at the height `τ`
  have p2 : ∀ σ ∈ Icc (0 : ℝ) 1,
      (H ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ)) ≠ 0 ∧
        F ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ)) ≠ 0) ∧
        ‖2 * logDeriv H ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ)) -
          logDeriv F ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ))‖ ≤ Dn := by
    intro σ hσ
    have hre : ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ)).re =
        u + σ * (v - u) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : ((u : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * ((v - u : ℝ) : ℂ)).im = τ := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have h1 := abs_le.mp huc
    have h2 := abs_le.mp hvc
    have hmid : |u + σ * (v - u) - c| ≤ a := by
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hσ.2)
            (by linarith [h1.1] : (0 : ℝ) ≤ u - c + a),
          mul_nonneg hσ.1 (by linarith [h2.1] : (0 : ℝ) ≤ v - c + a)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hσ.2)
            (by linarith [h1.2] : (0 : ℝ) ≤ a - (u - c)),
          mul_nonneg hσ.1 (by linarith [h2.2] : (0 : ℝ) ≤ a - (v - c))]
    exact hpath _ (by rw [hre]; exact hmid) (by rw [him]; exact hτ) (by rw [him])
      (Or.inr (Or.inr him))
  have r2 := ratio_along_segment hH hF (p := (u : ℂ) + (τ : ℂ) * Complex.I)
    (e := ((v - u : ℝ) : ℂ)) (T := 1) (D := Dn) zero_le_one
    (fun σ hσ ↦ (p2 σ hσ).1) (fun σ hσ ↦ (p2 σ hσ).2)
  -- down to `v`
  have p3 : ∀ σ ∈ Icc (0 : ℝ) τ,
      (H ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I) ≠ 0 ∧
        F ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I) ≠ 0) ∧
        ‖2 * logDeriv H ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I) -
          logDeriv F ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I)‖ ≤ Dn := by
    intro σ hσ
    have hre : ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I).re = v := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    have him : ((v : ℂ) + (τ : ℂ) * Complex.I + (σ : ℂ) * -Complex.I).im = τ - σ := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    exact hpath _ (by rw [hre]; exact hvc) (by rw [him]; linarith [hσ.2])
      (by rw [him]; linarith [hσ.1]) (Or.inr (Or.inl hre))
  have r3 := ratio_along_segment hH hF (p := (v : ℂ) + (τ : ℂ) * Complex.I)
    (e := -Complex.I) (T := τ) (D := Dn) hτ
    (fun σ hσ ↦ (p3 σ hσ).1) (fun σ hσ ↦ (p3 σ hσ).2)
  have e2 : (u : ℂ) + (τ : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * ((v - u : ℝ) : ℂ) =
      (v : ℂ) + (τ : ℂ) * Complex.I := by
    push_cast
    ring
  have e3 : (v : ℂ) + (τ : ℂ) * Complex.I + (τ : ℂ) * -Complex.I = (v : ℂ) := by ring
  rw [e2] at r2
  rw [e3] at r3
  rw [Complex.norm_I, mul_one] at r1
  rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at r2
  rw [norm_neg, Complex.norm_I, mul_one] at r3
  calc ‖H v * H v / F v‖
      ≤ ‖H ((v : ℂ) + (τ : ℂ) * Complex.I) * H ((v : ℂ) + (τ : ℂ) * Complex.I) /
          F ((v : ℂ) + (τ : ℂ) * Complex.I)‖ * Real.exp (Dn * τ) := r3
    _ ≤ ‖H ((u : ℂ) + (τ : ℂ) * Complex.I) * H ((u : ℂ) + (τ : ℂ) * Complex.I) /
          F ((u : ℂ) + (τ : ℂ) * Complex.I)‖ * Real.exp (Dn * |v - u|) * Real.exp (Dn * τ) :=
        mul_le_mul_of_nonneg_right r2 (Real.exp_pos _).le
    _ ≤ ‖H u * H u / F u‖ * Real.exp (Dn * τ) * Real.exp (Dn * |v - u|) * Real.exp (Dn * τ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r1 (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = ‖H u * H u / F u‖ * Real.exp (Dn * τ + Dn * |v - u| + Dn * τ) := by
        rw [Real.exp_add, Real.exp_add]
        ring

/-- The step along the path. For the two boxes of the side `L`, a function `R` equal on the disc
    of radius `12 a` about `c`, off the zeros of the two boxes, to the weight of a finite set `s`
    times `2 Z_half' / Z_half - Z_full' / Z_full`, and at most `E` on the closed disc of radius
    `3 a`: there are a coupling `u` of `[c - ρ / 2, c + ρ / 2]` and a coupling `v` of `[p, q]`
    with `A (v; L) ≤ A (u; L) + (E / μ ^ k) 6 a`, where `μ = min ρ (q - p) / (768 a)` and `k` is
    the number of elements of `s`. -/
theorem path_step (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L]
    {c ρ a p q E : ℝ} (hc : 0 < c - ρ) (hρ : 0 < ρ) (hρa : ρ ≤ a) (hpq : p < q) (hp0 : 0 ≤ p)
    (hp : |p - c| ≤ a) (hq : |q - c| ≤ a) (hE : 0 ≤ E) {s : Finset ℂ} {R : ℂ → ℂ}
    (hRe : ∀ z ∈ ball (c : ℂ) (12 * a), part C (boxHalf4D L) z ≠ 0 →
      part C (boxFull4D L) z ≠ 0 → R z = weight (12 * a) s z *
        (2 * logDeriv (part C (boxHalf4D L)) z - logDeriv (part C (boxFull4D L)) z))
    (hsmall2 : ∀ z ∈ closedBall (c : ℂ) (3 * a), ‖R z‖ ≤ E) :
    ∃ u ∈ Icc (c - ρ / 2) (c + ρ / 2), ∃ v ∈ Icc p q,
      swapDefect4D G C.wilsonPlaq v L ≤ swapDefect4D G C.wilsonPlaq u L +
        E / (min ρ (q - p) / (768 * a)) ^ s.card * (6 * a) := by
  have ha : 0 < a := hρ.trans_le hρa
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min ρ (q - p) / (768 * a) := ⟨_, rfl⟩
  rw [← hμdef]
  have hμ0 : 0 < μ := by
    rw [hμdef]
    exact div_pos (lt_min hρ (sub_pos.mpr hpq)) (by positivity)
  -- the zeros of the two boxes in the disc, and the three choices
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set ℂ,
      Z = {z : ℂ | z ∈ ball (c : ℂ) (12 * a) ∧ part C (boxHalf4D L) z = 0} ∪
        {z : ℂ | z ∈ ball (c : ℂ) (12 * a) ∧ part C (boxFull4D L) z = 0} := ⟨_, rfl⟩
  have hZfin : Z.Finite := by
    rw [hZdef]
    exact (zeros_finite (part_diff C (boxHalf4D L)) (part_real C (boxHalf4D L) c) _).union
      (zeros_finite (part_diff C (boxFull4D L)) (part_real C (boxFull4D L) c) _)
  have hZmem : ∀ w ∈ ball (c : ℂ) (12 * a),
      part C (boxHalf4D L) w = 0 ∨ part C (boxFull4D L) w = 0 → w ∈ Z := by
    intro w hw hz
    rw [hZdef]
    rcases hz with hz | hz
    · exact Or.inl ⟨hw, hz⟩
    · exact Or.inr ⟨hw, hz⟩
  have hre : ∀ z w : ℂ, |w.re - z.re| ≤ ‖w - z‖ := fun z w ↦ by
    simpa using Complex.abs_re_le_norm (w - z)
  have him : ∀ z w : ℂ, |w.im - z.im| ≤ ‖w - z‖ := fun z w ↦ by
    simpa using Complex.abs_im_le_norm (w - z)
  obtain ⟨u, hu, hubad, huprod⟩ := exists_far_point (fun z : ℂ ↦ z.re) s
    (α := c - ρ / 2) (β := c + ρ / 2) (by linarith) (hZfin.image fun z : ℂ ↦ z.re)
  obtain ⟨v, hv, hvbad, hvprod⟩ := exists_far_point (fun z : ℂ ↦ z.re) s hpq
    (hZfin.image fun z : ℂ ↦ z.re)
  obtain ⟨τ, hτ, hτbad, hτprod⟩ := exists_far_point (fun z : ℂ ↦ z.im) s
    (α := a) (β := 2 * a) (by linarith) (hZfin.image fun z : ℂ ↦ z.im)
  have huprod' : (ρ / 32) ^ s.card ≤ ∏ z ∈ s, |u - z.re| := by
    have e : c + ρ / 2 - (c - ρ / 2) = ρ := by ring
    rw [e] at huprod
    exact huprod
  have hτprod' : (a / 32) ^ s.card ≤ ∏ z ∈ s, |τ - z.im| := by
    have e : 2 * a - a = a := by ring
    rw [e] at hτprod
    exact hτprod
  have huc : |u - c| ≤ a := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have hvc : |v - c| ≤ a := by
    have h1 := abs_le.mp hp
    have h2 := abs_le.mp hq
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  have hτ0 : 0 < τ := ha.trans_le hτ.1
  have hμρ : μ ≤ ρ / (64 * (12 * a)) := by
    rw [hμdef, show 64 * (12 * a) = 768 * a by ring]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hμpq : μ ≤ (q - p) / (64 * (12 * a)) := by
    rw [hμdef, show 64 * (12 * a) = 768 * a by ring]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hμa : μ ≤ a / (64 * (12 * a)) :=
    hμρ.trans (div_le_div_of_nonneg_right hρa (by positivity))
  obtain ⟨Dn, hDndef⟩ : ∃ Dn : ℝ, Dn = E / μ ^ s.card := ⟨_, rfl⟩
  rw [← hDndef]
  have hDn0 : 0 ≤ Dn := by
    rw [hDndef]
    positivity
  -- on the three segments of the path
  have hpath : ∀ w : ℂ, |w.re - c| ≤ a → 0 ≤ w.im → w.im ≤ τ →
      (w.re = u ∨ w.re = v ∨ w.im = τ) →
      (part C (boxHalf4D L) w ≠ 0 ∧ part C (boxFull4D L) w ≠ 0) ∧
        ‖2 * logDeriv (part C (boxHalf4D L)) w - logDeriv (part C (boxFull4D L)) w‖ ≤ Dn := by
    intro w hwre hwim0 hwim hcase
    have hw3 : w ∈ closedBall (c : ℂ) (3 * a) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        abs_of_nonneg hwim0]
      linarith [hτ.2]
    have hw12 : w ∈ ball (c : ℂ) (12 * a) :=
      closedBall_subset_ball (by linarith) hw3
    have hne : part C (boxHalf4D L) w ≠ 0 ∧ part C (boxFull4D L) w ≠ 0 := by
      by_contra hcon
      have hz : part C (boxHalf4D L) w = 0 ∨ part C (boxFull4D L) w = 0 := by
        by_contra h'
        exact hcon ⟨fun h0 ↦ h' (.inl h0), fun h0 ↦ h' (.inr h0)⟩
      have hwZ : w ∈ Z := hZmem w hw12 hz
      rcases hcase with h1 | h1 | h1
      · exact hubad ⟨w, hwZ, h1⟩
      · exact hvbad ⟨w, hwZ, h1⟩
      · exact hτbad ⟨w, hwZ, h1⟩
    refine ⟨hne, ?_⟩
    have hWge : μ ^ s.card ≤ ‖weight (12 * a) s w‖ := by
      rcases hcase with h1 | h1 | h1
      · refine (pow_le_pow_left₀ hμ0.le hμρ _).trans
          (weight_ge_of_proj (pr := fun z : ℂ ↦ z.re) hre (by positivity) s w ?_)
        change (ρ / 32) ^ s.card ≤ ∏ z ∈ s, |w.re - z.re|
        rw [h1]
        exact huprod'
      · refine (pow_le_pow_left₀ hμ0.le hμpq _).trans
          (weight_ge_of_proj (pr := fun z : ℂ ↦ z.re) hre (by positivity) s w ?_)
        change ((q - p) / 32) ^ s.card ≤ ∏ z ∈ s, |w.re - z.re|
        rw [h1]
        exact hvprod
      · refine (pow_le_pow_left₀ hμ0.le hμa _).trans
          (weight_ge_of_proj (pr := fun z : ℂ ↦ z.im) him (by positivity) s w ?_)
        change (a / 32) ^ s.card ≤ ∏ z ∈ s, |w.im - z.im|
        rw [h1]
        exact hτprod'
    have hRw := hsmall2 w hw3
    rw [hRe w hw12 hne.1 hne.2, norm_mul] at hRw
    rw [hDndef, le_div_iff₀ (pow_pos hμ0 _)]
    calc ‖2 * logDeriv (part C (boxHalf4D L)) w - logDeriv (part C (boxFull4D L)) w‖ *
          μ ^ s.card
        ≤ ‖2 * logDeriv (part C (boxHalf4D L)) w - logDeriv (part C (boxFull4D L)) w‖ *
          ‖weight (12 * a) s w‖ := mul_le_mul_of_nonneg_left hWge (norm_nonneg _)
      _ = ‖weight (12 * a) s w‖ *
          ‖2 * logDeriv (part C (boxHalf4D L)) w - logDeriv (part C (boxFull4D L)) w‖ :=
          mul_comm _ _
      _ ≤ E := hRw
  -- up from `u`, across at the height `τ`, down to `v`
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := hp0.trans hv.1
  have hratio := ratio_along_path (part_diff C (boxHalf4D L)) (part_diff C (boxFull4D L))
    hτ0.le huc hvc hpath
  rw [norm_ratio_real C L hv0, norm_ratio_real C L hu0, ← Real.exp_add] at hratio
  have hAv := Real.exp_le_exp.mp hratio
  have hvu : |v - u| ≤ 2 * a := by
    have h3 := abs_le.mp huc
    have h4 := abs_le.mp hvc
    rw [abs_le]
    constructor <;> linarith
  have hlen : Dn * τ + Dn * |v - u| + Dn * τ ≤ Dn * (6 * a) := by
    have e : Dn * τ + Dn * |v - u| + Dn * τ = Dn * (τ + |v - u| + τ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hDn0
  exact ⟨u, hu, v, hv, hAv.trans (add_le_add le_rfl hlen)⟩

/-- **Linearly few surviving zeros give a cold coupling.** A stretch `[c - ρ, c + ρ]` of positive
    couplings each of which has a cold box, and an interval `[p, q]`, `p < q`, of couplings at
    distance at most `a ≥ ρ` from `c`: there is `κ > 0` such that at every large side `L`, if the
    number of the surviving zeros in the disc of radius `12 a` about `c` is at most `κ L`, the
    box of the side `L` is cold at a coupling of `[p, q]`. -/
theorem cold_point_of_linearly_few_survivors (C : CompactNonAbelianGaugeCarrier G d)
    {c ρ a p q : ℝ} (hs : Icc (c - ρ) (c + ρ) ⊆ coldSet C) (hc : 0 < c - ρ) (hρ : 0 < ρ)
    (hρa : ρ ≤ a) (hpq : p < q) (hp0 : 0 ≤ p) (hp : |p - c| ≤ a) (hq : |q - c| ≤ a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L : ℕ in atTop,
      (survivorCount C L (ball (c : ℂ) (12 * a)) : ℝ) ≤ κ * L →
        ∃ v ∈ Icc p q, swapDefect4D G C.wilsonPlaq v L ≤ 1 / 80 := by
  have ha : 0 < a := hρ.trans_le hρa
  obtain ⟨g₀, hg₀, hg₀1, hg⟩ := compact_geometric C isCompact_Icc hs
  obtain ⟨v₀, hv₀, hv₀1, hdec⟩ := all_order_decay C (K := Icc (c - ρ) (c + ρ)) isCompact_Icc
    fun y hy ↦ ⟨hs hy, lt_of_lt_of_le hc hy.1⟩
  obtain ⟨M, hM, hreg⟩ := wilson_regular C c (r := 12 * a) (by positivity)
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = max M (1536 * (d : ℝ)) := ⟨_, rfl⟩
  have hK₁M : M ≤ K₁ := by
    rw [hK₁def]
    exact le_max_left _ _
  have hK₁d : 1536 * (d : ℝ) ≤ K₁ := by
    rw [hK₁def]
    exact le_max_right _ _
  have hK₁ : 0 < K₁ := hM.trans_le hK₁M
  -- the rate on the disc of radius `ρ / 8`, and on the disc of radius `3 a`
  obtain ⟨v₁, hv₁def⟩ : ∃ v₁ : ℝ, v₁ = Real.exp (Real.log v₀ / 2) := ⟨_, rfl⟩
  have hv₁ : 0 < v₁ := by
    rw [hv₁def]
    exact Real.exp_pos _
  have hv₁1 : v₁ < 1 := by
    rw [hv₁def, Real.exp_lt_one_iff]
    linarith [Real.log_neg hv₀ hv₀1]
  obtain ⟨Gam, hGamdef⟩ : ∃ Gam : ℝ, Gam = 3 * a / (ρ / 8) := ⟨_, rfl⟩
  have hGam1 : 1 < Gam := by
    rw [hGamdef, one_lt_div (by positivity)]
    linarith
  obtain ⟨v₂, hv₂def⟩ : ∃ v₂ : ℝ, v₂ = (1 + v₁) / 2 := ⟨_, rfl⟩
  have hv₁v₂ : v₁ < v₂ := by
    rw [hv₂def]
    linarith
  have hv₂1 : v₂ < 1 := by
    rw [hv₂def]
    linarith
  have hv₂0 : 0 < v₂ := hv₁.trans hv₁v₂
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = Real.log (v₂ / v₁) / Real.log Gam := ⟨_, rfl⟩
  have hlam : 0 < lam := by
    rw [hlamdef]
    exact div_pos (Real.log_pos ((one_lt_div hv₁).mpr hv₁v₂)) (Real.log_pos hGam1)
  have hGamlam : Gam ^ lam = v₂ / v₁ := by
    rw [hlamdef]
    exact rpow_log_div hGam1 (div_pos hv₂0 hv₁)
  obtain ⟨w₃, hw₃def⟩ : ∃ w₃ : ℝ, w₃ = max v₂ (((1 : ℝ) / 2) ^ lam) := ⟨_, rfl⟩
  have hw₃0 : 0 < w₃ := by
    rw [hw₃def]
    exact lt_max_of_lt_left hv₂0
  have hw₃1 : w₃ < 1 := by
    rw [hw₃def]
    exact max_lt hv₂1 (Real.rpow_lt_one (by norm_num) (by norm_num) hlam)
  -- the weight on the path, and the rate against the count
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min ρ (q - p) / (768 * a) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμdef]
    exact div_pos (lt_min hρ (sub_pos.mpr hpq)) (by positivity)
  have hμ1 : μ < 1 := by
    rw [hμdef, div_lt_one (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨w₄, hw₄def⟩ : ∃ w₄ : ℝ, w₄ = (1 + w₃) / 2 := ⟨_, rfl⟩
  have hw₃w₄ : w₃ < w₄ := by
    rw [hw₄def]
    linarith
  have hw₄1 : w₄ < 1 := by
    rw [hw₄def]
    linarith
  have hw₄0 : 0 < w₄ := hw₃0.trans hw₃w₄
  have hμinv : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ1
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = Real.log (w₄ / w₃) / Real.log (1 / μ) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    exact div_pos (Real.log_pos ((one_lt_div hw₃0).mpr hw₃w₄)) (Real.log_pos hμinv)
  have hμκ : (1 / μ) ^ κ = w₄ / w₃ := by
    rw [hκdef]
    exact rpow_log_div hμinv (div_pos hw₄0 hw₃0)
  have hlim : Tendsto (fun L : ℕ ↦ g₀ ^ L + 12 * a * K₁ * ((L : ℝ) ^ 4 * w₄ ^ L)) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg₀.le hg₀1).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hw₄0.le hw₄1).const_mul (12 * a * K₁))
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hg, hdec, eventually_ge_atTop 1,
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 80))] with L hL hD hl hsmall
  intro hcount
  have hsmall' : g₀ ^ L + 12 * a * K₁ * ((L : ℝ) ^ 4 * w₄ ^ L) < 1 / 80 := hsmall
  have hpos : 0 < L := hl
  have : NeZero L := ⟨hpos.ne'⟩
  obtain ⟨s, R, hsm, hsz, hRd, hRb, hRr, hRe⟩ := hreg L
  rw [survivorCount_eq_card C hsm] at hcount
  have h6 : 12 * a / 2 = 6 * a := by ring
  rw [h6] at hRb
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = K₁ * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    positivity
  have hFM : ∀ z ∈ closedBall (c : ℂ) (6 * a), ‖R z‖ ≤ B := fun z hz ↦
    (hRb z hz).trans (by
      rw [hBdef]
      exact mul_le_mul_of_nonneg_right hK₁M (by positivity))
  -- on the real diameter of the cold disc
  have hdiam : ∀ y : ℝ, |y - c| ≤ ρ → ‖R (y : ℂ)‖ ≤ B * v₀ ^ L := by
    intro y hy
    have hy1 := abs_le.mp hy
    have hy0 : 0 < y := by linarith [hy1.1]
    have habs : |y - c| < 12 * a := lt_of_le_of_lt hy (by linarith)
    have hyc : (y : ℂ) ∈ closedBall (c : ℂ) (12 * a / 2) := by
      rw [h6, mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hy.trans (by linarith)
    have hW : ‖weight (12 * a) s (y : ℂ)‖ ≤ 1 :=
      weight_le (by positivity) (fun z hz ↦ ((hsm z).mp hz).1) hyc
    have h1 := hD y ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ 1
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1
    rw [hRr y hy0 habs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖weight (12 * a) s (y : ℂ)‖ * |deriv (fun y ↦ swapDefect4D G C.wilsonPlaq y L) y|
        ≤ 1 * (1536 * (d : ℝ) * (L : ℝ) ^ 4 * v₀ ^ L) :=
          mul_le_mul hW h1 (abs_nonneg _) zero_le_one
      _ ≤ B * v₀ ^ L := by
          rw [one_mul, hBdef]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK₁d (by positivity)) (pow_pos hv₀ L).le
  -- on the disc of radius `3 a`
  have hsmall2 : ∀ z ∈ closedBall (c : ℂ) (3 * a), ‖R z‖ ≤ 2 * B * w₃ ^ L := by
    intro z hz
    have h1 := small_on_large_disc hρ hρa hB hv₀ hv₀1 L ⌊lam * (L : ℝ)⌋₊ hRd hFM hdiam hz
    have h2 := rate_of_floor hv₁ hv₂0 hGam1 hlam hGamlam L
    rw [← hv₁def, ← hGamdef] at h1
    rw [← hw₃def] at h2
    calc ‖R z‖ ≤ B * (2 * w₃ ^ L) := h1.trans (mul_le_mul_of_nonneg_left h2 hB.le)
      _ = 2 * B * w₃ ^ L := by ring
  -- the step along the path, and the rate against the count
  obtain ⟨u, hu, v, hv, hstep⟩ := path_step C L hc hρ hρa hpq hp0 hp hq
    (by positivity : (0 : ℝ) ≤ 2 * B * w₃ ^ L) hRe hsmall2
  rw [← hμdef] at hstep
  have hDn : 2 * B * w₃ ^ L / μ ^ s.card ≤ 2 * B * w₄ ^ L := by
    have e : 2 * B * w₃ ^ L / μ ^ s.card = 2 * B * (w₃ ^ L * (1 / μ) ^ s.card) := by
      rw [one_div_pow]
      ring
    have h1 : (1 / μ) ^ s.card ≤ (w₄ / w₃) ^ L := by
      rw [← hμκ]
      exact pow_le_pow_const hμinv.le hcount
    have h2 : w₃ ^ L * (w₄ / w₃) ^ L = w₄ ^ L := by
      rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hw₃0.ne']
    rw [e, ← h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hw₃0.le L))
      (by positivity)
  have hubase : swapDefect4D G C.wilsonPlaq u L ≤ g₀ ^ L :=
    hL u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨v, hv, ?_⟩
  calc swapDefect4D G C.wilsonPlaq v L
      ≤ swapDefect4D G C.wilsonPlaq u L + 2 * B * w₃ ^ L / μ ^ s.card * (6 * a) := hstep
    _ ≤ g₀ ^ L + 2 * B * w₄ ^ L * (6 * a) :=
        add_le_add hubase (mul_le_mul_of_nonneg_right hDn (by positivity))
    _ = g₀ ^ L + 12 * a * K₁ * ((L : ℝ) ^ 4 * w₄ ^ L) := by
        rw [hBdef]
        ring
    _ ≤ 1 / 80 := hsmall'.le

/-- If the couplings that have a cold box are bounded above, then in every disc about their
    supremum the number of the surviving zeros exceeds `κ L` at every large side `L`, with one
    `κ > 0`. -/
theorem linearly_many_survivors_of_bounded_cold (C : CompactNonAbelianGaugeCarrier G d)
    (hbd : BddAbove (coldSet C)) {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L : ℕ in atTop,
      κ * L < (survivorCount C L (ball ((sSup (coldSet C) : ℝ) : ℂ) ε) : ℝ) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hmem : 1 / (430 * (d : ℝ)) ∈ coldSet C := ⟨1, one_pos, carrier_cold_side_one C le_rfl⟩
  have hne : (coldSet C).Nonempty := ⟨_, hmem⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = sSup (coldSet C) := ⟨_, rfl⟩
  rw [← hxdef]
  have hx0 : 0 < x := by
    rw [hxdef]
    exact lt_of_lt_of_le (by positivity) (le_csSup hbd hmem)
  have hgt : ∀ y : ℝ, x < y → y ∉ coldSet C := fun y hy ↦
    notMem_of_csSup_lt (by rw [← hxdef]; exact hy) hbd
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min x ε / 40 := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    positivity
  have hηx : 40 * η ≤ x := by
    rw [hηdef]
    linarith [min_le_left x ε]
  have hηε : 40 * η ≤ ε := by
    rw [hηdef]
    linarith [min_le_right x ε]
  obtain ⟨y, hyc, hyx⟩ := exists_lt_of_lt_csSup hne
    (by rw [← hxdef]; linarith : x - η < sSup (coldSet C))
  have hyle : y ≤ x := by
    rw [hxdef]
    exact le_csSup hbd hyc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (carrier_isOpen_coldSet C) y hyc
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / 2) η := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    positivity
  have hρδ : ρ ≤ δ / 2 := by
    rw [hρdef]
    exact min_le_left _ _
  have hρη : ρ ≤ η := by
    rw [hρdef]
    exact min_le_right _ _
  have hcold : Icc (y - ρ) (y + ρ) ⊆ coldSet C := fun z hz ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2])
  obtain ⟨κ, hκ, hev⟩ := cold_point_of_linearly_few_survivors C (c := y) (ρ := ρ) (a := 3 * η)
    (p := x + η) (q := x + 2 * η) hcold (by linarith) hρ (by linarith) (by linarith)
    (by linarith) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hl
  by_contra hn
  have hsub : ball (y : ℂ) (12 * (3 * η)) ⊆ ball (x : ℂ) ε := by
    intro z hz
    have hd' : dist (y : ℂ) (x : ℂ) ≤ η := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    exact mem_ball.mpr ((dist_triangle z (y : ℂ) (x : ℂ)).trans_lt
      (by linarith [mem_ball.mp hz]))
  have hmono : (survivorCount C L (ball (y : ℂ) (12 * (3 * η))) : ℝ) ≤
      survivorCount C L (ball (x : ℂ) ε) :=
    Nat.cast_le.mpr (survivorCount_mono C L he hsub)
  obtain ⟨v, hv, hvc⟩ := hL (hmono.trans (not_lt.mp hn))
  exact hgt v (by linarith [hv.1]) ⟨L, hl, hvc⟩

/-- If every coupling `x > 0` has a disc about it in which, for every `κ > 0`, the number of the
    surviving zeros is at most `κ L` at infinitely many sides `L`, then cold boxes exist at
    unbounded couplings. -/
theorem unboundedCold_of_linearly_sparse_survivors (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
      ∃ᶠ L : ℕ in atTop, (survivorCount C L (ball (x : ℂ) ε) : ℝ) ≤ κ * L) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  by_contra hU
  have hU' : ¬ ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := hU
  obtain ⟨B, hB⟩ := not_forall.mp hU'
  have hbd : BddAbove (coldSet C) :=
    ⟨B, fun β hβ ↦ not_lt.mp fun hlt ↦ hB ⟨β, hlt.le, hβ⟩⟩
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hmem : 1 / (430 * (d : ℝ)) ∈ coldSet C := ⟨1, one_pos, carrier_cold_side_one C le_rfl⟩
  have hx0 : 0 < sSup (coldSet C) := lt_of_lt_of_le (by positivity) (le_csSup hbd hmem)
  obtain ⟨ε, he, hf⟩ := h _ hx0
  obtain ⟨κ, hκ, hev⟩ := linearly_many_survivors_of_bounded_cold C hbd he
  obtain ⟨L, hle, hlt⟩ := ((hf κ hκ).and_eventually hev).exists
  exact absurd hle (not_le.mpr hlt)

/-- For a compact connected simple Lie group: under the hypothesis of
    `unboundedCold_of_linearly_sparse_survivors` the last cold coupling tends to infinity along
    all sides. -/
theorem tendsto_lastColdOf_of_linearly_sparse_survivors
    (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
      ∃ᶠ N : ℕ in atTop, (survivorCount L.carrier N (ball (x : ℂ) ε) : ℝ) ≤ κ * N) :
    Tendsto (lastColdOf G L) atTop atTop :=
  (unboundedCold_iff_tendsto_lastColdOf G L).mp
    (unboundedCold_of_linearly_sparse_survivors L.carrier h)

/-- For a compact connected simple Lie group and a base side `M₀`: under the hypothesis of
    `unboundedCold_of_linearly_sparse_survivors` the last cold couplings of the rungs
    `13 ^ m * M₀` of the ladder tend to infinity. -/
theorem tendsto_lastColdScheduleOf_of_linearly_sparse_survivors
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
      ∃ᶠ N : ℕ in atTop, (survivorCount L.carrier N (ball (x : ℂ) ε) : ℝ) ≤ κ * N) :
    Tendsto (lastColdScheduleOf G L M₀) atTop atTop :=
  (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM₀).mp
    (unboundedCold_of_linearly_sparse_survivors L.carrier h)

/-! ### The poles of the slope, and the count read from its moments -/

/-- The poles of the logarithmic derivative of a ratio. For entire `H`, `F`, at least `1` in
    modulus at `c` and at most `exp P` on the closed disc of radius `3 r`, `exp P < 2 ^ m`: with
    `s` the finite set of the points of the disc of radius `r` at which the zeros do not cancel,
    off the zeros `2 H' / H - F' / F = g + ∑ (2 ord_a H - ord_a F) / (z - a)`, the sum over the
    points `a` of `s`, with `g` holomorphic on the disc. -/
theorem ratio_poles {H F : ℂ → ℂ} {c : ℂ} {r P : ℝ} {m : ℕ}
    (hr : 0 < r) (hm : Real.exp P < 2 ^ m)
    (hh : Differentiable ℂ H) (hf : Differentiable ℂ F)
    (hhc : 1 ≤ ‖H c‖) (hfc : 1 ≤ ‖F c‖)
    (hH : ∀ z ∈ closedBall c (3 * r), ‖H z‖ ≤ Real.exp P)
    (hF : ∀ z ∈ closedBall c (3 * r), ‖F z‖ ≤ Real.exp P) :
    ∃ (s : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, z ∈ s ↔ z ∈ ball c r ∧ ¬ cancelsAt H F z) ∧
      (∀ z ∈ s, H z = 0 ∨ F z = 0) ∧
      DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, H z ≠ 0 → F z ≠ 0 →
        2 * logDeriv H z - logDeriv F z = g z + ∑ a ∈ s,
          (2 * (analyticOrderNatAt H a : ℂ) - (analyticOrderNatAt F a : ℂ)) / (z - a) := by
  classical
  obtain ⟨g, A, hg, -, -, hgn, hA, hAg⟩ :=
    strip_zeros m hr hh (norm_pos_iff.mp (by linarith))
      (hm.trans_le (le_mul_of_one_le_right (by positivity) hhc)) hH
  obtain ⟨u, B, hu, -, -, hun, hB, hBu⟩ :=
    strip_zeros m hr hf (norm_pos_iff.mp (by linarith))
      (hm.trans_le (le_mul_of_one_le_right (by positivity) hfc)) hF
  obtain ⟨t, htdef⟩ : ∃ t : Finset ℂ, t = A ∪ B := ⟨_, rfl⟩
  have ht (z : ℂ) : z ∈ t ↔ z ∈ ball c r ∧ (H z = 0 ∨ F z = 0) := by
    rw [htdef]
    simp only [Finset.mem_union, hA, hB, and_or_left]
  have ht' (a : ℂ) (ha : a ∈ t) : a ∈ ball c r := ((ht a).mp ha).1
  obtain ⟨-, hAd⟩ := hAg t (by rw [htdef]; exact Finset.subset_union_left) ht'
  obtain ⟨-, hBd⟩ := hBu t (by rw [htdef]; exact Finset.subset_union_right) ht'
  obtain ⟨s, hsdef⟩ : ∃ s : Finset ℂ, s = t.filter fun a ↦ ¬ cancelsAt H F a := ⟨_, rfl⟩
  have hst : s ⊆ t := by
    rw [hsdef]
    exact Finset.filter_subset _ _
  have hs (z : ℂ) : z ∈ s ↔ z ∈ ball c r ∧ ¬ cancelsAt H F z := by
    rw [hsdef, Finset.mem_filter, ht]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    by_contra hn
    apply h.2
    unfold cancelsAt analyticOrderNatAt
    rw [analyticOrderAt_eq_zero.mpr (.inr fun h0 ↦ hn (.inl h0)),
      analyticOrderAt_eq_zero.mpr (.inr fun h0 ↦ hn (.inr h0))]
    simp
  refine ⟨s, fun z ↦ 2 * logDeriv g z - logDeriv u z, hs,
    fun z hz ↦ ((ht z).mp (hst hz)).2, ?_, ?_⟩
  · have hgd : DifferentiableOn ℂ (logDeriv g) (ball c r) :=
      hg.deriv.differentiableOn.div hg.differentiableOn hgn
    have hud : DifferentiableOn ℂ (logDeriv u) (ball c r) :=
      hu.deriv.differentiableOn.div hu.differentiableOn hun
    exact (hgd.const_mul 2).sub hud
  · intro z hz hzH hzF
    have hfilter : ∑ a ∈ s,
        (2 * (analyticOrderNatAt H a : ℂ) - (analyticOrderNatAt F a : ℂ)) / (z - a) =
        ∑ a ∈ t, (2 * (analyticOrderNatAt H a : ℂ) - (analyticOrderNatAt F a : ℂ)) / (z - a) := by
      refine Finset.sum_subset hst fun a hat has ↦ ?_
      have hh' : cancelsAt H F a := by
        by_contra h
        exact has (by rw [hsdef]; exact Finset.mem_filter.mpr ⟨hat, h⟩)
      have hw : 2 * (analyticOrderNatAt H a : ℂ) - (analyticOrderNatAt F a : ℂ) = 0 :=
        sub_eq_zero.mpr (by exact_mod_cast hh')
      rw [hw, zero_div]
    rw [hfilter, hAd z hz hzH, hBd z hz hzF]
    simp only [sub_div, mul_div_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

/-- The size of the two boxes on a disc about a real coupling: there are `P` and `m` with
    `exp P < 2 ^ m` such that both partition functions of the side `L` are at least `1` in
    modulus at the centre and at most `exp P` on the closed disc of radius `3 r`. -/
theorem part_bounds (C : CompactNonAbelianGaugeCarrier G d) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (L : ℕ) [NeZero L] :
    ∃ (P : ℝ) (m : ℕ), Real.exp P < 2 ^ m ∧
      1 ≤ ‖part C (boxHalf4D L) c‖ ∧ 1 ≤ ‖part C (boxFull4D L) c‖ ∧
      (∀ z ∈ closedBall (c : ℂ) (3 * r), ‖part C (boxHalf4D L) z‖ ≤ Real.exp P) ∧
      ∀ z ∈ closedBall (c : ℂ) (3 * r), ‖part C (boxFull4D L) z‖ ≤ Real.exp P := by
  have hl : 0 < L := NeZero.pos L
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (|c| + 3 * r) * (d : ℝ) * 96 * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.exp P) (by norm_num : (1 : ℝ) < 2)
  have hB : ∀ g : G, |C.wilsonPlaq g| ≤ (d : ℝ) := abs_charPlaq_le_dim G C.rep
  have hbd (V : Fin 4 → ℕ) [∀ μ, NeZero (V μ)]
      (hv : (6 * ∏ μ : Fin 4, (V μ : ℝ)) ≤ 96 * (L : ℝ) ^ 4) :
      ∀ z ∈ closedBall (c : ℂ) (3 * r), ‖part C V z‖ ≤ Real.exp P := by
    intro z hz
    have hz' : |z.re| ≤ |c| + 3 * r := by
      have he := (Complex.abs_re_le_norm z).trans (norm_le_norm_sub_add z (c : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm] at he
      linarith [mem_closedBall.mp hz]
    refine (norm_wilsonPartition4DComplex_le C.continuous_wilsonPlaq hB z V).2.trans
      (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg d)) hv
      (by positivity) (by positivity)).trans_eq ?_
    rw [hPdef]
    ring
  have hc (V : Fin 4 → ℕ) [∀ μ, NeZero (V μ)]
      (hV : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, 1 < V pq.1.2) :
      1 ≤ ‖part C V c‖ := by
    unfold part
    rw [wilsonPartition4DComplex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact (one_le_wilsonPartition4D_of_mean_zero C.continuous_wilsonPlaq V
      (fun v ↦ carrier_plaquette_mean_zero C v (hV v.2)) c).trans (le_abs_self _)
  refine ⟨P, m, hm, hc _ (boxHalf4D_snd_gt_one hl), hc _ (boxFull4D_snd_gt_one hl),
    hbd (boxHalf4D L) ?_, hbd (boxFull4D L) ?_⟩
  · simp [Fin.prod_univ_four, boxHalf4D]
    nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ 4 by positivity]
  · simp [Fin.prod_univ_four, boxFull4D]
    nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ 4 by positivity]

/-- The poles of the slope of the two boxes. On the disc of radius `r` about a real coupling
    `c`, with `s` the finite set of the surviving zeros of the side `L` in the disc: off the
    zeros of the two boxes, `2 Z_half' / Z_half - Z_full' / Z_full = g + ∑ mₐ / (z - a)`, the
    sum over the points `a` of `s`, with `g` holomorphic on the disc and `mₐ` twice the order of
    vanishing of the half box at `a` less the order of vanishing of the full box. -/
theorem wilson_poles (C : CompactNonAbelianGaugeCarrier G d) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (L : ℕ) [NeZero L] :
    ∃ (s : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, z ∈ s ↔ z ∈ ball (c : ℂ) r ∧ survives C L z) ∧
      (∀ z ∈ s, part C (boxHalf4D L) z = 0 ∨ part C (boxFull4D L) z = 0) ∧
      DifferentiableOn ℂ g (ball (c : ℂ) r) ∧
      ∀ z ∈ ball (c : ℂ) r, part C (boxHalf4D L) z ≠ 0 → part C (boxFull4D L) z ≠ 0 →
        2 * logDeriv (part C (boxHalf4D L)) z - logDeriv (part C (boxFull4D L)) z = g z +
          ∑ a ∈ s, (2 * (analyticOrderNatAt (part C (boxHalf4D L)) a : ℂ) -
            (analyticOrderNatAt (part C (boxFull4D L)) a : ℂ)) / (z - a) := by
  obtain ⟨P, m, hm, hhc, hfc, hH, hF⟩ := part_bounds C c hr L
  exact ratio_poles hr hm (part_diff C (boxHalf4D L)) (part_diff C (boxFull4D L)) hhc hfc hH hF

/-- The count read from the moments. On a circle about a real coupling `c` through no zero of
    the two boxes of the side `L`, with `k` the number of the surviving zeros inside: the matrix
    of the moments of the orders `i + j`, `i, j < k`, of `2 Z_half' / Z_half - Z_full' / Z_full`
    on the circle has rank `k`. -/
theorem survivor_rank (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (c : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hcirc : ∀ z ∈ sphere (c : ℂ) r,
      part C (boxHalf4D L) z ≠ 0 ∧ part C (boxFull4D L) z ≠ 0)
    {k : ℕ} (hk : survivorCount C L (ball (c : ℂ) r) = k) :
    (Matrix.of fun i j : Fin k ↦ contourMoment
      (fun z ↦ 2 * logDeriv (part C (boxHalf4D L)) z - logDeriv (part C (boxFull4D L)) z)
      (c : ℂ) r (i.val + j.val)).rank = k := by
  classical
  obtain ⟨s, g, hs, hsz, hg, hD⟩ := wilson_poles C c (r := 2 * r) (by positivity) L
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ → ℂ, w = fun a ↦
      2 * (analyticOrderNatAt (part C (boxHalf4D L)) a : ℂ) -
        (analyticOrderNatAt (part C (boxFull4D L)) a : ℂ) := ⟨_, rfl⟩
  have hw0 : ∀ a : ℂ, survives C L a → w a ≠ 0 := by
    intro a hsv
    unfold survives cancelsAt at hsv
    rw [hwdef]
    exact sub_ne_zero.mpr (by exact_mod_cast hsv)
  obtain ⟨si, hsidef⟩ : ∃ si : Finset ℂ, si = s.filter fun a ↦ dist a (c : ℂ) < r := ⟨_, rfl⟩
  obtain ⟨so, hsodef⟩ : ∃ so : Finset ℂ, so = s.filter fun a ↦ ¬ dist a (c : ℂ) < r :=
    ⟨_, rfl⟩
  have hsi : ∀ z, z ∈ si ↔ z ∈ ball (c : ℂ) r ∧ survives C L z := by
    intro z
    rw [hsidef, Finset.mem_filter, hs, mem_ball, mem_ball]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  have hso : ∀ a ∈ so, r < dist a (c : ℂ) := by
    intro a ha
    rw [hsodef, Finset.mem_filter] at ha
    refine lt_of_le_of_ne (not_lt.mp ha.2) fun he ↦ ?_
    have hne := hcirc a (mem_sphere.mpr he.symm)
    rcases hsz a ha.1 with h0 | h0
    · exact hne.1 h0
    · exact hne.2 h0
  have hcard : si.card = k := (survivorCount_eq_card C hsi).symm.trans hk
  subst hcard
  have hgt : DifferentiableOn ℂ (fun z ↦ g z + ∑ a ∈ so, w a / (z - a))
      (closedBall (c : ℂ) r) := by
    refine (hg.mono (closedBall_subset_ball (by linarith))).add
      (DifferentiableOn.fun_sum fun a ha ↦ ?_)
    refine (differentiableOn_const _).div (differentiableOn_id.sub_const a) fun z hz ↦ ?_
    refine sub_ne_zero.mpr fun he ↦ ?_
    have h1 := hso a ha
    rw [← he] at h1
    exact absurd (mem_closedBall.mp hz) (not_le.mpr h1)
  have hsum : ∀ f : ℂ → ℂ, ∑ a ∈ si, f a = ∑ i : Fin si.card, f (si.equivFin.symm i).1 := by
    intro f
    rw [← Finset.sum_coe_sort si f]
    exact (Equiv.sum_comp si.equivFin.symm fun x : si ↦ f x.1).symm
  refine contour_rank (a := fun i ↦ (si.equivFin.symm i).1)
    (m := fun i ↦ w (si.equivFin.symm i).1) hr ?_ hgt ?_ ?_ ?_
  · intro i
    exact ((hsi _).mp (si.equivFin.symm i).2).1
  · intro z hz
    have hz2 : z ∈ ball (c : ℂ) (2 * r) := by
      rw [mem_ball, mem_sphere.mp hz]
      linarith
    have h1 := hD z hz2 (hcirc z hz).1 (hcirc z hz).2
    have hsplit : ∑ a ∈ s, w a / (z - a) =
        ∑ a ∈ si, w a / (z - a) + ∑ a ∈ so, w a / (z - a) := by
      rw [hsidef, hsodef]
      exact (Finset.sum_filter_add_sum_filter_not s _ _).symm
    rw [hwdef] at hsplit
    beta_reduce at hsplit
    rw [h1, hsplit, hsum, hwdef]
    ring
  · intro i j hij
    exact si.equivFin.symm.injective (Subtype.ext hij)
  · intro i
    exact hw0 _ ((hsi _).mp (si.equivFin.symm i).2).2

end
end Aperanton.SurvivingZeros

/-! ## The orbit of the two-loop step: the first failed doubling, finite horizons, and widths -/

namespace Aperanton.FiniteWilsonOrbit

noncomputable section

section Orbit

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SurvivingZeros
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SimplyConnectedHeatKernelBridge4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- A continuous function that is at most `1 / 160` at `x` and above `1 / 80` at `y > x`, and
    differentiable between the two, has a point `z` of `(x, y)` where its value lies strictly
    between `1 / 160` and `1 / 80` and `y - x` times its derivative exceeds `1 / 160`. The
    point lies between the last point at most `1 / 160` before the first point at least
    `1 / 80` and that point; no monotonicity is used. -/
private theorem band {f : ℝ → ℝ} (hc : Continuous f) {x y : ℝ} (hxy : x < y)
    (h0 : f x ≤ 1 / 160) (h1 : 1 / 80 < f y)
    (hd : ∀ z ∈ Ioo x y, DifferentiableAt ℝ f z) :
    ∃ z ∈ Ioo x y, f z ∈ Ioo (1 / 160) (1 / 80) ∧ 1 / 160 < (y - x) * deriv f z := by
  have hp : IsCompact (Icc x y ∩ {u | 1 / 80 ≤ f u}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨b, ⟨⟨hxb, hby⟩, hb⟩, hmin⟩ :=
    hp.exists_isLeast ⟨y, ⟨hxy.le, le_rfl⟩, h1.le⟩
  change 1 / 80 ≤ f b at hb
  have hq : IsCompact (Icc x b ∩ {u | f u ≤ 1 / 160}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨a, ⟨⟨hxa, hab⟩, ha⟩, hmax⟩ :=
    hq.exists_isGreatest ⟨x, ⟨le_rfl, hxb⟩, h0⟩
  change f a ≤ 1 / 160 at ha
  have hab' : a < b := hab.lt_of_ne (by intro e; rw [e] at ha; linarith)
  obtain ⟨z, ⟨haz, hzb⟩, hz⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab' hc.continuousOn
    (fun u hu ↦ (hd u ⟨hxa.trans_lt hu.1, hu.2.trans_le hby⟩).hasDerivAt)
  have hxz := hxa.trans_lt haz
  have hzy := hzb.trans_le hby
  refine ⟨z, ⟨hxz, hzy⟩, ⟨lt_of_not_ge (fun h ↦ haz.not_ge (hmax ⟨⟨hxz.le, hzb.le⟩, h⟩)),
    lt_of_not_ge (fun h ↦ hzb.not_ge (hmin ⟨⟨hxz.le, hzy.le⟩, h⟩))⟩, ?_⟩
  have hp' : 1 / 160 < f b - f a ∨ b < y := by
    rcases hby.eq_or_lt with e | h
    · left
      rw [e]
      linarith
    exact .inr h
  rw [hz, ← mul_div_assoc]
  apply (lt_div_iff₀ (sub_pos.mpr hab')).mpr
  rcases hp' with h | h
  · exact lt_of_le_of_lt (by linarith : 1 / 160 * (b - a) ≤ (y - x) * (1 / 160))
      (mul_lt_mul_of_pos_left h (sub_pos.mpr hxy))
  exact lt_of_lt_of_le (by linarith : 1 / 160 * (b - a) < (y - x) * (1 / 160))
    (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hxy.le))

/-- **THE RESPONSE OF THE COMPARISON.** At a real coupling `z`: the real part of twice the
    logarithmic derivative of the partition function of the half box less the logarithmic
    derivative of the partition function of the full box, of the side `N`. By
    `wilson_logDeriv` it is the derivative of the swap defect at `z`. -/
def response (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) [NeZero N] (z : ℝ) : ℝ :=
  (2 * logDeriv (part C (boxHalf4D N)) z - logDeriv (part C (boxFull4D N)) z).re

/-- **A FAILED DOUBLING FORCES A LARGE RESPONSE IN A NARROW BAND.** If the box of the side `N`
    is cold at a coupling `x > 0` and the box of the side `2 N` is not cold at a coupling
    `y > x`, there is a coupling `z` of `(x, y)` at which the swap defect of the side `2 N`
    lies strictly between `1 / 160` and `1 / 80` and `y - x` times the response of the side
    `2 N` exceeds `1 / 160`. -/
theorem failed_step (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) (hN : 0 < N)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h0 : swapDefect4D G C.wilsonPlaq x N ≤ 1 / 80)
    (h1 : 1 / 80 < swapDefect4D G C.wilsonPlaq y (2 * N)) :
    letI : NeZero (2 * N) := ⟨by omega⟩
    ∃ z ∈ Ioo x y, swapDefect4D G C.wilsonPlaq z (2 * N) ∈ Ioo (1 / 160) (1 / 80) ∧
      1 / 160 < (y - x) * response C (2 * N) z := by
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hsq := swapDefect4D_double_le_sq_of_le_one_sixtieth G C.rep x N
    (h0.trans (by norm_num))
  have hnn := C.interfaceICrit_swapDefect4D.hA_nonneg x N
  have he : swapDefect4D G C.wilsonPlaq x (2 * N) ≤ 1 / 160 := by
    refine hsq.trans ?_
    have hh := pow_le_pow_left₀ hnn h0 2
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 40)).trans (by norm_num)
  obtain ⟨z, hz, hb, hd⟩ := band (carrier_defect_continuous C _) hxy he h1
    (fun t ht ↦ (hasDerivAt_swapDefect4D C.continuous_wilsonPlaq (hx.trans ht.1)
      (by omega : 0 < 2 * N)).differentiableAt)
  refine ⟨z, hz, hb, ?_⟩
  unfold response
  rw [wilson_logDeriv C _ z (hx.trans hz.1), Complex.ofReal_re]
  exact hd

/-- **THE RESPONSE IS THE SLOPE OF THE SWAP DEFECT.** At a positive coupling the response of a
    side is `defectSlope`: twice the mean action of the half box less the mean action of the
    full box. -/
theorem response_eq_defectSlope (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) [NeZero N]
    {z : ℝ} (hz : 0 < z) : response C N z = defectSlope C.wilsonPlaq z N := by
  unfold response
  rw [wilson_logDeriv C N z hz, Complex.ofReal_re,
    (hasDerivAt_swapDefect4D C.continuous_wilsonPlaq hz (NeZero.pos N)).deriv]

/-- **A FAILED DOUBLING IN THE MEAN ACTIONS.** If the box of the side `N` is cold at a coupling
    `x > 0` and the box of the side `2 N` is not cold at a coupling `y > x`, there is a
    coupling `z` of `(x, y)` at which the swap defect of the side `2 N` lies strictly between
    `1 / 160` and `1 / 80` and `y - x` times the slope of the swap defect of the side `2 N`,
    twice the mean action of its half box less the mean action of its full box, exceeds
    `1 / 160`. -/
theorem failed_step_slope (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) (hN : 0 < N)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h0 : swapDefect4D G C.wilsonPlaq x N ≤ 1 / 80)
    (h1 : 1 / 80 < swapDefect4D G C.wilsonPlaq y (2 * N)) :
    ∃ z ∈ Ioo x y, swapDefect4D G C.wilsonPlaq z (2 * N) ∈ Ioo (1 / 160) (1 / 80) ∧
      1 / 160 < (y - x) * defectSlope C.wilsonPlaq z (2 * N) := by
  have hN2 : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨z, hz, hb, hd⟩ := failed_step C N hN hx hxy h0 h1
  refine ⟨z, hz, hb, ?_⟩
  rwa [response_eq_defectSlope C (2 * N) (hx.trans hz.1)] at hd

variable (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)

/-- The orbit of the explicit two-loop step of the faithful carrier of a simple group, from
    the coupling `x`. -/
def orbit (x : ℝ) (j : ℕ) : ℝ :=
  (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[j] x

/-- The reading of the rung `j`: the swap defect of the dyadic box of the base side `M` at
    the rung `j`, at the `j`-th coupling of the orbit from `x`. -/
def reading (M : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  swapDefect4D G L.carrier.wilsonPlaq (orbit L hfaith x j) (dyadicConfBase M j)

/-- From a positive coupling the orbit increases strictly at every step. -/
theorem orbit_increases {x : ℝ} (hx : 0 < x) (j : ℕ) :
    orbit L hfaith x j < orbit L hfaith x (j + 1) := by
  let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := iterate_carrierTwoLoopStep_pos F hx j
  change (carrierTwoLoopStep F)^[j] x < (carrierTwoLoopStep F)^[j + 1] x
  rw [Function.iterate_succ_apply']
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hc hl))
    (le_add_of_nonneg_right (by positivity))

private theorem reading_continuous (M j : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun u ↦ reading L hfaith M u j) x := by
  let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have h (k : ℕ) : ContinuousAt ((carrierTwoLoopStep F)^[k]) x := by
    induction k with
    | zero => exact continuousAt_id
    | succ k ih =>
      rw [Function.iterate_succ']
      have hnon := (iterate_carrierTwoLoopStep_pos F hx k).ne'
      exact (ih.add continuousAt_const).add (continuousAt_const.div ih hnon)
  exact (carrier_defect_continuous L.carrier _).continuousAt.comp (h j)

/-- **FINITE HORIZONS GIVE ONE ORBIT.** On a fixed compact set `K` of positive couplings and a
    fixed base side `M`: for every horizon `n` some coupling of `K` has every reading up to
    the rung `n` at most `1 / 80 + 1 / (n + 1)`, if and only if one coupling of `K` has every
    reading at most `1 / 80`. The coupling may change with the horizon; one coupling serves
    the whole of each horizon. -/
theorem finite_iff (M : ℕ) {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0) :
    (∀ n : ℕ, ∃ x ∈ K, ∀ j ≤ n, reading L hfaith M x j ≤ 1 / 80 + 1 / ((n : ℝ) + 1)) ↔
      ∃ x ∈ K, ∀ j : ℕ, reading L hfaith M x j ≤ 1 / 80 := by
  constructor
  · intro hav
    choose x hx hread using hav
    obtain ⟨b, hb, φ, hφ, ht⟩ := hk.tendsto_subseq hx
    refine ⟨b, hb, fun j ↦ ?_⟩
    have h₁ : Tendsto (fun n ↦ reading L hfaith M (x (φ n)) j) atTop
        (𝓝 (reading L hfaith M b j)) :=
      (reading_continuous L hfaith M j (hp hb)).tendsto.comp ht
    have h₂ : Tendsto (fun n ↦ (1 : ℝ) / 80 + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (1 / 80)) := by
      simpa only [add_zero, Function.comp_def] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hφ.tendsto_atTop).const_add ((1 : ℝ) / 80)
    exact le_of_tendsto_of_tendsto h₁ h₂ (by
      filter_upwards [eventually_ge_atTop j] with n hn
      exact hread _ j (hn.trans (hφ.id_le n)))
  · rintro ⟨x, hx, h⟩ n
    exact ⟨x, hx, fun j _ ↦ (h j).trans (le_add_of_nonneg_right (by positivity))⟩

/-- **FROM FINITE HORIZONS, THE COLD SEQUENCE.** On a positive base side and a compact set of
    positive couplings: if for every horizon `n` some coupling of the set has every reading
    up to the rung `n` at most `1 / 80 + 1 / (n + 1)`, there is a cold sequence with summable
    two-loop steps on that base side. -/
theorem cold_sequence_of_finite {M : ℕ} (hM : 0 < M) {K : Set ℝ}
    (hk : IsCompact K) (hp : K ⊆ Ioi 0)
    (h : ∀ n : ℕ, ∃ x ∈ K, ∀ j ≤ n, reading L hfaith M x j ≤ 1 / 80 + 1 / ((n : ℝ) + 1)) :
    ColdSequenceWithSummableTwoLoopSteps (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  obtain ⟨x, hx, ha⟩ := (finite_iff L hfaith M hk hp).mp h
  exact coldSequence_of_cold_orbit_of_pos _ hM (hp hx) ha

/-- **ONE COLD ORBIT, OR A FIRST FAILED DOUBLING WITH A LARGE RESPONSE AT EVERY SEED.** On a
    base side `M ≥ 13728` and a compact set `K` of positive couplings below the ceiling of
    the entry box: either one coupling of `K` has every reading at most `1 / 80`, or there is
    one horizon `n` such that every coupling `x` of `K` has a reading above
    `1 / 80 + 1 / (n + 1)` up to the rung `n`, and a rung `j < n` up to which its readings
    are at most `1 / 80`, whose next reading is above `1 / 80`, with a coupling `z` between
    the `j`-th and the `(j + 1)`-th couplings of its orbit at which the swap defect of the
    doubled side lies strictly between `1 / 160` and `1 / 80` and the step of the orbit
    times the response of the doubled side exceeds `1 / 160`. -/
theorem orbit_or_uniform_failure {M : ℕ} (hM : 13728 ≤ M) {K : Set ℝ} (hk : IsCompact K)
    (hp : K ⊆ Ioi 0) (hK : K ⊆ Iic (dobrushinColdCeiling L.repDim)) :
    (∃ x ∈ K, ∀ j : ℕ, reading L hfaith M x j ≤ 1 / 80) ∨
    ∃ n : ℕ, ∀ x ∈ K,
      (∃ i ≤ n, 1 / 80 + 1 / ((n : ℝ) + 1) < reading L hfaith M x i) ∧
      ∃ j < n, (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80) ∧
        1 / 80 < reading L hfaith M x (j + 1) ∧
        let N := dyadicConfBase M j
        letI : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero
          (dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        ∃ z ∈ Ioo (orbit L hfaith x j) (orbit L hfaith x (j + 1)),
          swapDefect4D G L.carrier.wilsonPlaq z (2 * N) ∈ Ioo (1 / 160) (1 / 80) ∧
          1 / 160 < (orbit L hfaith x (j + 1) - orbit L hfaith x j) *
            response L.carrier (2 * N) z := by
  classical
  by_cases he : ∃ x ∈ K, ∀ j : ℕ, reading L hfaith M x j ≤ 1 / 80
  · exact .inl he
  right
  have hf := mt (finite_iff L hfaith M hk hp).mp he
  push Not at hf
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, fun x hx ↦ ⟨hn x hx, ?_⟩⟩
  have hx0 : 0 < x := hp hx
  have hentry : reading L hfaith M x 0 ≤ 1 / 80 := by
    have h := simple_entry_box_of_oneLink L hx0.le (hK hx) hM
    simpa [reading, orbit, dyadicConfBase] using
      (show swapDefect4D G L.carrier.wilsonPlaq x M ≤ 1 / 80 by linarith)
  obtain ⟨i, hi, hi'⟩ := hn x hx
  have hex : ∃ k : ℕ, 1 / 80 < reading L hfaith M x k :=
    ⟨i, lt_trans (lt_add_of_pos_right _ (by positivity)) hi'⟩
  have hle : Nat.find hex ≤ n :=
    (Nat.find_min' hex (show 1 / 80 < reading L hfaith M x i from
      lt_trans (lt_add_of_pos_right _ (by positivity)) hi')).trans hi
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro e
    have h := Nat.find_spec hex
    rw [e] at h
    exact h.not_ge hentry)
  have hpre (k : ℕ) (h : k ≤ j) : reading L hfaith M x k ≤ 1 / 80 :=
    le_of_not_gt (Nat.find_min hex (by omega : k < Nat.find hex))
  have hhot : 1 / 80 < reading L hfaith M x (j + 1) := by
    have hs := Nat.find_spec hex
    rw [hj] at hs
    exact hs
  refine ⟨j, by omega, hpre, hhot, ?_⟩
  have hdy : dyadicConfBase M (j + 1) = 2 * dyadicConfBase M j := by
    unfold dyadicConfBase
    ring
  unfold reading at hhot
  rw [hdy] at hhot
  exact failed_step L.carrier _ (dyadicConfBase_pos (by omega : 0 < M) j)
    (iterate_carrierTwoLoopStep_pos _ hx0 j) (orbit_increases L hfaith hx0 j)
    (hpre j le_rfl) hhot

end Orbit

section Widths

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.ClayMillenniumSpec4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D

/-- The step `x ↦ x + a + b / x`. -/
private def T (a b x : ℝ) : ℝ := x + a + b / x

private theorem delta {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    T a b x - T a b y = (x - y) * (1 - b / (x * y)) := by
  unfold T
  field_simp
  ring

/-- **THE ITERATES OF THE STEP KEEP HALF OF EVERY DISTANCE.** For `0 < b ≤ a ^ 2`, `0 < a`
    and `q` with `2 q ^ 2 ≤ b` and `a q ≤ b`: any two couplings `x, y` of `(0, q]` have
    `|x - y| ≤ 2 |Tⁿ x - Tⁿ y|` at every `n`, `T` the step `t ↦ t + a + b / t`. The first
    step reverses the order and does not shrink the distance; the `k`-th later step keeps
    at least `1 - 1 / (k + 1) ^ 2` of it, and the product of these factors is at least
    `1 / 2`. -/
theorem uniform_separation {a b q x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a ^ 2) (hq : 2 * q ^ 2 ≤ b) (hqa : a * q ≤ b)
    (hx : 0 < x) (hxq : x ≤ q) (hy : 0 < y) (hyq : y ≤ q) (n : ℕ) :
    |x - y| ≤ 2 * |(fun t ↦ t + a + b / t)^[n] x - (fun t ↦ t + a + b / t)^[n] y| := by
  change |x - y| ≤ 2 * |(T a b)^[n] x - (T a b)^[n] y|
  have hfirst : |x - y| ≤ |T a b x - T a b y| := by
    have hxy : x * y ≤ q ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hxq hyq hy.le (hx.trans_le hxq).le
    have h2 : 2 ≤ b / (x * y) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [delta hx hy, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (by linarith [neg_le_abs (1 - b / (x * y))])
  have hmin (t : ℝ) (ht : 0 < t) (htq : t ≤ q) (k : ℕ) :
      ((k : ℝ) + 2) * a ≤ (T a b)^[k + 1] t := by
    induction k with
    | zero =>
      have h : a ≤ b / t :=
        (le_div_iff₀ ht).mpr ((mul_le_mul_of_nonneg_left htq ha.le).trans hqa)
      simp only [zero_add, Function.iterate_one, Nat.cast_zero, T]
      linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T a b) (k + 1)]
      have hpos := lt_of_lt_of_le (by positivity) ih
      change _ ≤ (T a b)^[k + 1] t + a + b / ((T a b)^[k + 1] t)
      push_cast
      linarith [div_pos hb hpos]
  have hchain (k : ℕ) :
      (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) * |x - y| ≤
        |(T a b)^[k + 1] x - (T a b)^[k + 1] y| := by
    induction k with
    | zero =>
      norm_num
      exact hfirst
    | succ k ih =>
      let u := (T a b)^[k + 1] x
      let v := (T a b)^[k + 1] y
      let s := (k : ℝ) + 2
      have hs : 0 < s := by
        unfold s
        positivity
      have hu : s * a ≤ u := hmin x hx hxq k
      have hv : s * a ≤ v := hmin y hy hyq k
      have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
      have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
      have hfrac : b / (u * v) ≤ 1 / s ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact (mul_le_mul_of_nonneg_right hba (sq_nonneg s)).trans
          ((show a ^ 2 * s ^ 2 = s * a * (s * a) by ring).le.trans
            (mul_le_mul hu hv (by positivity) hu'.le))
      have hfac : 1 - 1 / s ^ 2 ≤ |1 - b / (u * v)| :=
        (sub_le_sub_left hfrac _).trans (le_abs_self _)
      have hfac0 : 0 ≤ 1 - 1 / s ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by
          unfold s
          nlinarith [Nat.cast_nonneg (α := ℝ) k]))
      rw [Function.iterate_succ_apply' (T a b) (k + 1) x,
        Function.iterate_succ_apply' (T a b) (k + 1) y]
      change _ ≤ |T a b u - T a b v|
      rw [delta hu' hv', abs_mul]
      refine le_trans ?_ (mul_le_mul ih hfac hfac0 (abs_nonneg _))
      apply le_of_eq
      unfold s
      push_cast
      field_simp
      ring
  cases n with
  | zero => simpa using (show |x - y| ≤ 2 * |x - y| by linarith [abs_nonneg (x - y)])
  | succ k =>
    have hhalf : (1 : ℝ) / 2 ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith only [(mul_le_mul_of_nonneg_right hhalf (abs_nonneg (x - y))).trans (hchain k)]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)

/-- **THE SEED INTERVAL.** There is `q > 0` with `q ≤ 1 / (24 d)`, `d` the dimension of the
    carrier, such that any two couplings `x, y` of `[q / 2, q]` have
    `|x - y| ≤ 2 |orbit x n - orbit y n|` at every rung `n`. The interval lies below the
    ceiling of the entry box. -/
theorem seed_interval :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 / (24 * (L.repDim : ℝ)) ∧
    ∀ x ∈ Icc (q / 2) q, ∀ y ∈ Icc (q / 2) q, ∀ n : ℕ,
      |x - y| ≤ 2 * |orbit L hfaith x n - orbit L hfaith y n| := by
  let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  let c := faithfulOneLoopSlope F
  let a := c * Real.log 2
  let b := 51 / 121 * c ^ 2 * Real.log 2
  have hc : 0 < c := by
    unfold c faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := mul_pos hc hl
  have hb : 0 < b := by
    unfold b
    positivity
  have hd : 0 < L.repDim := by
    have := L.hrepDim
    omega
  have hba : b ≤ a ^ 2 := by
    have hlog : 51 / 121 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right hlog
      (by positivity : 0 ≤ c ^ 2 * Real.log 2)]
  let q := min (1 / (24 * (L.repDim : ℝ))) (min (Real.sqrt (b / 2)) (b / a))
  have hq : 0 < q := by
    unfold q
    positivity
  have hs := (le_min_iff.mp (show q ≤ min (Real.sqrt (b / 2)) (b / a) from min_le_right _ _))
  have hs2 := pow_le_pow_left₀ hq.le hs.1 2
  rw [Real.sq_sqrt (by positivity)] at hs2
  have hs3 := (le_div_iff₀ ha).mp hs.2
  refine ⟨q, hq, min_le_left _ _, ?_⟩
  intro x hx y hy n
  exact uniform_separation ha hb hba (by linarith : 2 * q ^ 2 ≤ b) (by linarith)
    (by linarith [hx.1]) hx.2 (by linarith [hy.1]) hy.2 n

/-- **THE WIDTH TEST** on the seed interval `[q / 2, q]` of a base side `M`. For every
    horizon `n` there are finitely many intervals `[u i, v i]` of couplings, each with a
    rung `j i`, of total length below `q / 4`, such that every seed with a reading above
    `1 / 80 + 1 / (n + 1)` up to the rung `n` has the coupling of its orbit at the rung
    `j i` in `[u i, v i]` for some `i`. The intervals and their rungs may change with the
    horizon. -/
def widthTest (M : ℕ) (q : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (j : Fin k → ℕ) (u v : Fin k → ℝ),
    (∀ i, u i ≤ v i) ∧ (∑ i, (v i - u i)) < q / 4 ∧
    ∀ x ∈ Icc (q / 2) q,
      (∃ m ≤ n, 1 / 80 + 1 / ((n : ℝ) + 1) < reading L hfaith M x m) →
      ∃ i, orbit L hfaith x (j i) ∈ Icc (u i) (v i)

/-- **THE WIDTH TEST GIVES THE COLD SEQUENCE.** On a positive base side `M` and a seed
    interval `[q / 2, q]` on which the orbits keep half of every distance, the width test
    gives a cold sequence with summable two-loop steps: the seeds that fail at a horizon lie
    in finitely many sets of total length below `q / 2`, the length of the seed interval, so
    a seed is left at every horizon, and `cold_sequence_of_finite` applies. -/
theorem cold_sequence_of_width {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 0 < q)
    (hd : ∀ x ∈ Icc (q / 2) q, ∀ y ∈ Icc (q / 2) q, ∀ n : ℕ,
      |x - y| ≤ 2 * |orbit L hfaith x n - orbit L hfaith y n|)
    (hw : widthTest L hfaith M q) :
    ColdSequenceWithSummableTwoLoopSteps (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  apply cold_sequence_of_finite L hfaith hM (K := Icc (q / 2) q) isCompact_Icc
    (fun x hx ↦ (show 0 < x by linarith [hx.1]))
  intro n
  obtain ⟨k, j, u, v, hu, hv, hcover⟩ := hw n
  let s := fun i ↦ {x | x ∈ Icc (q / 2) q ∧ orbit L hfaith x (j i) ∈ Icc (u i) (v i)}
  have hvol (i : Fin k) : volume (s i) ≤ ENNReal.ofReal (2 * (v i - u i)) := by
    apply (Real.volume_le_diam _).trans
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    refine (hd x hx.1 y hy.1 (j i)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h1 := hx.2
    have h2 := hy.2
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  by_contra! h
  have hsub : Icc (q / 2) q ⊆ ⋃ i, s i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx (h x hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have he := (measure_mono hsub).trans ((measure_iUnion_fintype_le volume s).trans
    (Finset.sum_le_sum fun i _ ↦ hvol i))
  rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (hu i))), ← Finset.mul_sum] at he
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q - q / 2) |>.mpr
    (by linarith only [hv])).not_ge he

/-- **THE WIDTH TEST ON THE SEED INTERVAL OF THE ENTRY REGION.** On every positive base side
    `M` there is `q > 0` with `q ≤ 1 / (24 d)` such that the width test on `[q / 2, q]`
    gives a cold sequence with summable two-loop steps. -/
theorem exists_seed_interval_cold_sequence_of_width {M : ℕ} (hM : 0 < M) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 / (24 * (L.repDim : ℝ)) ∧
      (widthTest L hfaith M q →
        ColdSequenceWithSummableTwoLoopSteps
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M) := by
  obtain ⟨q, hq, hq', hd⟩ := seed_interval L hfaith
  exact ⟨q, hq, hq', cold_sequence_of_width L hfaith hM hq hd⟩

end Widths

section FinishLine

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.ClayMillenniumSpec4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D

/-- **THE WIDTH TEST AT THE FINISH LINE.** For a compact connected simple Lie group with a
    faithful carrier, on every positive base side `M` there is `q > 0` with `q ≤ 1 / (24 d)`
    such that: FROM the width test on `[q / 2, q]` and the four statements on the fields
    along cold two-loop schedules, a grounded theory whose gap is `log (20 / 17) / ℓ_conf`.
    The width test stands in the place of the cold sequence of
    `groundedGap_of_coldSequence_and_reduced_forms`. -/
theorem exists_seed_interval_groundedGap_of_width
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 / (24 * (L.repDim : ℝ)) ∧
      (widthTest L hfaith M q →
        ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨q, hq, hq', hseq⟩ := exists_seed_interval_cold_sequence_of_width L hfaith hM
  exact ⟨q, hq, hq', fun hw ↦
    groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ (hseq hw) hS3 hS4 hS5 hS6⟩

end FinishLine

end

end Aperanton.FiniteWilsonOrbit

/-! ## A correlation that survives along the last cold couplings of the ladder -/

namespace Aperanton.LastColdCorrelation

open Filter Topology
open scoped RealInnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.WilsonExcitedTrace4D

/-- **THE GAP OF THE LADDER FROM BOTH SIDES, FOR EVERY SIMPLE GROUP, ALONG THE LIMIT OF THE
    RUNGS.** In the datum of the time-slice fields of a compact connected simple Lie group read
    along the last cold couplings of the ladder of a base side `M`: a centred observable `x` of
    positive time whose lattice states have the reflected pairing of `x` with itself at most
    `B`, and the reflected pairing of `x` with its translate by `t > 0` at least `ε > 0`, along
    the hyperfilter in the rung. Then the datum holds a state orthogonal to the vacuum that is
    not zero, and the gap `(13 / 80) / (M a_UV)` of `general_slice_gap_along_lastCold` is at
    most `log (B / ε) / t`. -/
theorem general_lastCold_gap_le_of_surviving_correlation {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : Obs (carrierRange L) M} (hx : x ∈ posAlg (carrierRange L) M)
    (hcen : ev (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha x = 0)
    {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hB : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      evLat (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha m (reflAlg x * x) ≤ B)
    (hl : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ε ≤ evLat (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha m
        (reflAlg x * transAlg t x)) :
    (∃ ψ : OSHilbert
        (sliceDatum (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha).toOSData,
        ⟪osVacuum
          (sliceDatum (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha).toOSData,
          ψ⟫ = 0 ∧ ψ ≠ 0) ∧
      (13 / 80 : ℝ) / ((M : ℝ) * a_UV) ≤ Real.log (B / ε) / t := by
  have h := slice_gap_le_of_surviving_correlation (carrierRangeGaugeCarrier L)
    (lastColdScheduleOf G L M) M ha hx hcen ht he hB hl
  exact ⟨h.1, h.2 _ (general_slice_gap_along_lastCold L M ha)⟩

/-- **THE SAME WITH THE BOUNDS AT EVERY RUNG FROM SOME RUNG ON.** In the datum of the
    time-slice fields of a compact connected simple Lie group read along the last cold
    couplings of the ladder of a base side `M`: a centred observable `x` of positive time
    whose lattice state of the rung `m` has the reflected pairing of `x` with itself at most
    `B`, and the reflected pairing of `x` with its translate by `t > 0` at least `ε > 0`, at
    every rung `m` from some rung on. Then the datum holds a state orthogonal to the vacuum
    that is not zero, and `(13 / 80) / (M a_UV) ≤ log (B / ε) / t`. -/
theorem general_lastCold_gap_le_of_eventually_surviving_correlation {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : Obs (carrierRange L) M} (hx : x ∈ posAlg (carrierRange L) M)
    (hcen : ev (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha x = 0)
    {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hB : ∀ᶠ m : ℕ in atTop,
      evLat (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha m (reflAlg x * x) ≤ B)
    (hl : ∀ᶠ m : ℕ in atTop,
      ε ≤ evLat (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha m
        (reflAlg x * transAlg t x)) :
    (∃ ψ : OSHilbert
        (sliceDatum (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha).toOSData,
        ⟪osVacuum
          (sliceDatum (carrierRangeGaugeCarrier L) (lastColdScheduleOf G L M) M ha).toOSData,
          ψ⟫ = 0 ∧ ψ ≠ 0) ∧
      (13 / 80 : ℝ) / ((M : ℝ) * a_UV) ≤ Real.log (B / ε) / t :=
  general_lastCold_gap_le_of_surviving_correlation L M ha hx hcen ht he
    (hB.filter_mono hyperfilter_le_atTop) (hl.filter_mono hyperfilter_le_atTop)

end Aperanton.LastColdCorrelation

/-! ## The weight between opposite slices of one torus: three tests for a cold box -/

namespace Aperanton.ClassicalGluing

noncomputable section

section Features

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonSlabCluster4D Aperanton.TraceRung

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {I : Type*} [Fintype I] [DecidableEq I] (a : I → X → ℝ)

/-- The weight of a slab of `n + 1` layers between two points, for the features `a`: the
    combination of the features at `y` with the coefficients `Gⁿ a(x)`, `G` the Gram matrix. -/
def slab (n : ℕ) (x y : X) : ℝ :=
  comb a ((WeightedGramBlocks.gram μ a ^ n) *ᵥ (fun i ↦ a i x)) y

/-- **GLUING.** The integral over the middle point of the product of two slabs of `n + 1`
    layers is the slab of `2 n + 2` layers. -/
lemma gluing (ha : ∀ i, Continuous (a i)) (n : ℕ) (x y : X) :
    (∫ z, slab μ a n x z * slab μ a n y z ∂μ) = slab μ a (2 * n + 1) x y := by
  have hs : (WeightedGramBlocks.gram μ a)ᵀ = WeightedGramBlocks.gram μ a := by
    ext i j
    simp only [transpose_apply, WeightedGramBlocks.gram]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  unfold slab
  rw [← gram_dot μ a ha, mulVec_mulVec, ← pow_succ', dotProduct_comm,
    ← vecMul_transpose (WeightedGramBlocks.gram μ a ^ (n + 1)), transpose_pow, hs,
    ← dotProduct_mulVec, mulVec_mulVec, ← pow_add, show n + 1 + n = 2 * n + 1 by omega,
    dotProduct_comm]
  rfl

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
lemma slab_cont (ha : ∀ i, Continuous (a i)) (n : ℕ) :
    Continuous fun p : X × X ↦ slab μ a n p.1 p.2 := by
  unfold slab comb Matrix.mulVec dotProduct
  refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ((ha i).comp continuous_snd)
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((ha j).comp continuous_fst)

/-- The slab of an even number of layers is a positive kernel: its diagonal is not negative
    and it obeys the Cauchy–Schwarz inequality. -/
lemma slice_CS (ha : ∀ i, Continuous (a i)) (n : ℕ) (x y : X) :
    0 ≤ slab μ a (2 * n + 1) x x ∧
    slab μ a (2 * n + 1) x y ^ 2 ≤ slab μ a (2 * n + 1) x x * slab μ a (2 * n + 1) y y := by
  rw [← gluing μ a ha, ← gluing μ a ha n x y, ← gluing μ a ha n y y]
  exact ⟨integral_nonneg fun _ ↦ mul_self_nonneg _,
    integral_mul_sq_le μ (continuous_comb a ha _) (continuous_comb a ha _)⟩

/-- The integral of the diagonal of the slab of `n + 1` layers is the trace of the
    `(n + 1)`-th power of the Gram matrix. -/
lemma slab_trace (ha : ∀ i, Continuous (a i)) (n : ℕ) :
    (∫ x, slab μ a n x x ∂μ) = (WeightedGramBlocks.gram μ a ^ (n + 1)).trace := by
  let T := WeightedGramBlocks.gram μ a ^ n
  have he : ∀ x, slab μ a n x x = ∑ i, ∑ j, T i j * (a j x * a i x) := by
    intro x
    change (∑ i, (∑ j, T i j * a j x) * a i x) = _
    simp only [Finset.sum_mul, mul_assoc]
  have hc : ∀ i j, Continuous fun x ↦ T i j * (a j x * a i x) :=
    fun i j ↦ continuous_const.mul ((ha j).mul (ha i))
  simp_rw [he]
  rw [integral_sum_cont μ (F := fun i x ↦ ∑ j, T i j * (a j x * a i x))
    (fun i ↦ continuous_finsetSum _ fun j _ ↦ hc i j), pow_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_cont μ (F := fun j x ↦ T i j * (a j x * a i x)) (hc i)]
  change _ = ∑ j, T i j * ∫ x, a j x * a i x ∂μ
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- The integral of the square of the slab of `n + 1` layers over both points is the trace of
    the `2 (n + 1)`-th power of the Gram matrix. -/
lemma square (ha : ∀ i, Continuous (a i)) (n : ℕ) :
    (∫ x, ∫ y, slab μ a n x y ^ 2 ∂μ ∂μ) =
      (WeightedGramBlocks.gram μ a ^ (2 * (n + 1))).trace := by
  simp_rw [sq, gluing μ a ha]
  rw [slab_trace μ a ha, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]

end Features

section Pair

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonSlabCluster4D Aperanton.TraceRung

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The product of the two diagonal values of a kernel at a pair of points. -/
def straight (k : X → X → ℝ) (p : X × X) : ℝ := k p.1 p.1 * k p.2 p.2

/-- The square of the value of a kernel at a pair of points. -/
def crossed (k : X → X → ℝ) (p : X × X) : ℝ := k p.1 p.2 ^ 2

/-- The pairs at which the square of the kernel is below `r` times the product of its two
    diagonal values. -/
def exceptional (k : X → X → ℝ) (r : ℝ) : Set (X × X) := {p | crossed k p < r * straight k p}

/-- The integral of the product of the diagonal values over the exceptional pairs. -/
def badWeight (k : X → X → ℝ) (r : ℝ) : ℝ :=
  ∫ p, (exceptional k r).indicator (straight k) p ∂μ.prod μ

set_option maxHeartbeats 1600000 in
-- the integrals over the product of two copies of the space are split and matched term by term
/-- `r` times the square of the integral of the diagonal, less the weight of the exceptional
    pairs, is at most the integral of the square of the kernel. -/
lemma pair_bound (k : X → X → ℝ) (hc : Continuous fun p : X × X ↦ k p.1 p.2) (r : ℝ) :
    r * ((∫ x, k x x ∂μ) ^ 2 - badWeight μ k r) ≤ ∫ x, ∫ y, k x y ^ 2 ∂μ ∂μ := by
  have hc1 : Continuous (straight k) :=
    (hc.comp (continuous_fst.prodMk continuous_fst)).mul
      (hc.comp (continuous_snd.prodMk continuous_snd))
  have hc2 : Continuous (crossed k) := hc.pow 2
  have hB : MeasurableSet (exceptional k r) :=
    (isOpen_lt hc2 (continuous_const.mul hc1)).measurableSet
  have h1 := integrable_of_continuous (μ.prod μ) hc1
  have h2 := integrable_of_continuous (μ.prod μ) hc2
  have hpt : ∀ p, r * (straight k p - (exceptional k r).indicator (straight k) p) ≤
      crossed k p := by
    intro p
    by_cases hp : p ∈ exceptional k r
    · rw [Set.indicator_of_mem hp, sub_self, mul_zero]
      exact sq_nonneg _
    · rw [Set.indicator_of_notMem hp, sub_zero]
      exact le_of_not_gt hp
  have h := integral_mono ((h1.sub (h1.indicator hB)).const_mul r) h2 hpt
  have he : (∫ p, straight k p ∂μ.prod μ) = (∫ x, k x x ∂μ) ^ 2 := by
    rw [sq]
    exact integral_prod_mul (fun x ↦ k x x) (fun x ↦ k x x)
  rw [integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub h1 (h1.indicator hB), he, integral_prod _ h2] at h
  exact h

end Pair

section Transfer

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonSlabCluster4D Aperanton.TraceRung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (R : ContUnitaryRep G d) (β : ℝ) (M : Fin 3 → ℕ) [∀ i, NeZero (M i)]

/-- **THE TRANSFER WEIGHT BETWEEN TWO SLICES.** At the truncation degree `K`: the slab of
    `n + 1` layers of the gauge-averaged features of the slice `M`, a function of the fields
    of two slices. -/
def transfer (K n : ℕ) : (Link3D M → G) → (Link3D M → G) → ℝ := by
  classical
  exact slab (sliceHaar3D G M) (fun i : SliceMode M d K ↦ avgSliceFeat G R β i) n

/-- The share of the exceptional pairs of slices: their weight over the square of the
    truncated partition function of `n + 1` layers. -/
def badShare (K n : ℕ) (r : ℝ) : ℝ :=
  badWeight (sliceHaar3D G M) (transfer R β M K n) r /
    (polyPartition4D G R β K (cons4 (n + 1) M)) ^ 2

omit [T2Space G] in
theorem even_CS (K n : ℕ) (x y : Link3D M → G) :
    0 ≤ transfer R β M K (2 * n + 1) x x ∧
    transfer R β M K (2 * n + 1) x y ^ 2 ≤
      transfer R β M K (2 * n + 1) x x * transfer R β M K (2 * n + 1) y y := by
  classical
  exact slice_CS (sliceHaar3D G M) (fun i : SliceMode M d K ↦ avgSliceFeat G R β i)
    (continuous_avgSliceFeat G R β) n x y

variable {β}

/-- **THE TWO TRUNCATED PARTITION FUNCTIONS FROM ONE TRANSFER WEIGHT.** For `β ≥ 0`: the
    integral of the diagonal of the transfer weight of `n + 1` layers is the truncated
    partition function of `n + 1` layers, and the integral of its square over both slices is
    the truncated partition function of `2 (n + 1)` layers. -/
theorem poly_gluing (hβ : 0 ≤ β) (K n : ℕ) :
    (∫ x, transfer R β M K n x x ∂sliceHaar3D G M) =
        polyPartition4D G R β K (cons4 (n + 1) M) ∧
    (∫ x, ∫ y, transfer R β M K n x y ^ 2 ∂sliceHaar3D G M ∂sliceHaar3D G M) =
        polyPartition4D G R β K (cons4 (2 * (n + 1)) M) := by
  classical
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  rw [polyPartition4D_eq_trace_pow' G R hβ, polyPartition4D_eq_trace_pow' G R hβ]
  exact ⟨slab_trace (sliceHaar3D G M) a ha n, square (sliceHaar3D G M) a ha n⟩

set_option maxHeartbeats 1600000 in
-- the two truncated partition functions are unfolded inside an exponential
theorem poly_bound (hβ : 0 ≤ β) (K n : ℕ) (r : ℝ) :
    r * (1 - badShare R β M K n r) ≤ Real.exp (-polyAxis0Defect G R β K (n + 1) M) := by
  classical
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  have h := pair_bound (sliceHaar3D G M) (transfer R β M K n)
    (slab_cont (sliceHaar3D G M) a ha n) r
  obtain ⟨h1, h2⟩ := poly_gluing R M hβ K n
  rw [h1, h2] at h
  have hp : 0 < polyPartition4D G R β K (cons4 (n + 1) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  have hq : 0 < polyPartition4D G R β K (cons4 (2 * (n + 1)) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  unfold polyAxis0Defect badShare
  rw [neg_sub, Real.exp_sub, Real.exp_log hq, two_mul (Real.log _), Real.exp_add,
    Real.exp_log hp, ← sq, one_sub_div (pow_ne_zero 2 hp.ne'), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem wilson_bound (hβ : 0 ≤ β) (n : ℕ) (r ε : ℝ) (hr : 0 ≤ r)
    (hb : ∃ᶠ K : ℕ in atTop, badShare R β M K n r ≤ ε) :
    r * (1 - ε) ≤ Real.exp (-exactAxis0Defect G R β (n + 1) M) := by
  by_contra! ht
  obtain ⟨K, hK, hlt⟩ := (hb.and_eventually
    ((Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_polyAxis0Defect G R hβ (n + 1) M).neg).eventually (gt_mem_nhds ht))).exists
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left hK 1) hr).trans
    (poly_bound R M hβ K n r))

/-- **THE TEST OF THE EXCEPTIONAL PAIRS.** For `β ≥ 0`: if at truncation degrees beyond every
    bound the pairs of slices at which the square of the transfer weight of `2 n + 2` layers
    is below `161 / 162` of the product of its diagonal values have a share of at most
    `1 / 161`, the box of the side `2 (n + 1)` is cold. -/
theorem cold_of_badShare (hβ : 0 ≤ β) (n : ℕ)
    (hb : ∃ᶠ K : ℕ in atTop,
      badShare R β (slice4 (n + 1)) K (2 * n + 1) (161 / 162) ≤ 1 / 161) :
    swapDefect4D G (charPlaq G R) β (2 * (n + 1)) ≤ 1 / 80 := by
  have h := wilson_bound R (slice4 (n + 1)) hβ (2 * n + 1) _ _
    (by norm_num : (0 : ℝ) ≤ 161 / 162) hb
  have e := (kernel_box_facts G R hβ (n + 1)).1
  rw [e]
  have de : exactAxis0Defect G R β (2 * (n + 1)) (slice4 (n + 1)) =
      exactAxis0Defect G R β (2 * n + 1 + 1) (slice4 (n + 1)) := by congr 1
  rw [de]
  let D := exactAxis0Defect G R β (2 * n + 1 + 1) (slice4 (n + 1))
  change (161 : ℝ) / 162 * (1 - 1 / 161) ≤ Real.exp (-D) at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  change D ≤ _
  linarith [Real.add_one_le_exp D]

end Transfer

section Overlap

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.TwoSliceVarianceCluster4D Aperanton.TraceRung

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]

private lemma flip (b : X → X → ℝ) (hb : Continuous fun p : X × X ↦ b p.1 p.2) :
    (∫ x, ∫ y, b x y ∂μ ∂μ) = ∫ y, ∫ x, b x y ∂μ ∂μ :=
  integral_integral_swap (integrable_of_continuous (μ.prod μ) hb)

/-- The overlap of a weight `w` of two points with the product of two functions. -/
def overlap (w : X → X → ℝ) (f g : X → ℝ) : ℝ :=
  ∫ p : X × X, w p.1 p.2 * (f p.1 * g p.2) ∂μ.prod μ

set_option maxHeartbeats 1600000 in
-- three interchanges of iterated integrals over the product space
/-- **THE FOURTH POWER OF AN OVERLAP.** If `k` is the weight `w` glued to itself and `f`, `g`
    have the integral of their square equal to `1`, the fourth power of the overlap of `w`
    with `f ⊗ g` is at most the integral of the square of `k`. -/
theorem overlap_fourth (w k : X → X → ℝ)
    (hw : Continuous fun p : X × X ↦ w p.1 p.2)
    (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (he : ∀ x y, (∫ z, w x z * w y z ∂μ) = k x y)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf1 : (∫ x, f x * f x ∂μ) = 1) (hg1 : (∫ z, g z * g z ∂μ) = 1) :
    overlap μ w f g ^ 4 ≤ ∫ x, ∫ y, k x y ^ 2 ∂μ ∂μ := by
  let b := fun z ↦ ∫ x, w x z * f x ∂μ
  have hb : Continuous b := continuous_integral_compact μ (fun z x ↦ w x z * f x)
    ((hw.comp (continuous_snd.prodMk continuous_fst)).mul (hf.comp continuous_snd))
  have hb1 : overlap μ w f g = ∫ z, b z * g z ∂μ := by
    have h := integrable_of_continuous (μ.prod μ)
      (hw.mul ((hf.comp continuous_fst).mul (hg.comp continuous_snd)))
    unfold overlap
    rw [integral_prod_symm (fun p : X × X ↦ w p.1 p.2 * (f p.1 * g p.2)) h]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (∫ x, w x z * (f x * g z) ∂μ) = (∫ x, w x z * f x ∂μ) * g z
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hb2 : (∫ z, b z * b z ∂μ) =
      ∫ p : X × X, k p.1 p.2 * (f p.1 * f p.2) ∂μ.prod μ := by
    have h := integrable_of_continuous (μ.prod μ)
      (hk.mul ((hf.comp continuous_fst).mul (hf.comp continuous_snd)))
    rw [integral_prod (fun p : X × X ↦ k p.1 p.2 * (f p.1 * f p.2)) h]
    calc
      _ = ∫ z, ∫ x, w x z * f x * b z ∂μ ∂μ := by
        simp_rw [integral_mul_const]
        rfl
      _ = ∫ x, ∫ z, w x z * f x * b z ∂μ ∂μ :=
        flip μ _ (((hw.comp (continuous_snd.prodMk continuous_fst)).mul
          (hf.comp continuous_snd)).mul (hb.comp continuous_fst))
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        calc
          _ = ∫ z, ∫ y, w x z * f x * (w y z * f y) ∂μ ∂μ := by
            simp_rw [integral_const_mul]
            rfl
          _ = ∫ y, ∫ z, w x z * f x * (w y z * f y) ∂μ ∂μ :=
            flip μ _ (((hw.comp (continuous_const.prodMk continuous_fst)).mul
              continuous_const).mul
              ((hw.comp (continuous_snd.prodMk continuous_fst)).mul (hf.comp continuous_snd)))
          _ = _ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            change _ = k x y * (f x * f y)
            rw [← he, ← integral_mul_const]
            exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  have hcs := integral_mul_sq_le μ hb hg
  rw [hg1, mul_one, ← hb1] at hcs
  have hcs2 := integral_mul_sq_le (μ.prod μ) hk
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd))
  have hn : (∫ p : X × X, f p.1 * f p.2 * (f p.1 * f p.2) ∂μ.prod μ) = 1 := by
    calc
      _ = ∫ p : X × X, f p.1 * f p.1 * (f p.2 * f p.2) ∂μ.prod μ :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
      _ = _ := by
        rw [integral_prod_mul (fun x ↦ f x * f x) (fun y ↦ f y * f y), hf1, one_mul]
  change (∫ p : X × X, k p.1 p.2 * (f p.1 * f p.2) ∂μ.prod μ) ^ 2 ≤
    (∫ p : X × X, k p.1 p.2 * k p.1 p.2 ∂μ.prod μ) *
    (∫ p : X × X, f p.1 * f p.2 * (f p.1 * f p.2) ∂μ.prod μ) at hcs2
  rw [hn, mul_one, ← hb2, integral_prod (fun p : X × X ↦ k p.1 p.2 * k p.1 p.2)
    (integrable_of_continuous (μ.prod μ) (hk.mul hk))] at hcs2
  have hh := (pow_le_pow_left₀ (sq_nonneg _) hcs 2).trans hcs2
  rw [← pow_mul] at hh
  simp_rw [sq]
  exact hh

/-- **THE SQUARED ERROR OF A PRODUCT.** For `f`, `g` with the integral of their square equal
    to `1` and every real `c`: the integral of `(w - c f ⊗ g) ^ 2` is the integral of `w ^ 2`
    less `2 c` times the overlap, plus `c ^ 2`. -/
theorem product_error (w : X → X → ℝ) (hw : Continuous fun p : X × X ↦ w p.1 p.2)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf1 : (∫ x, f x * f x ∂μ) = 1) (hg1 : (∫ y, g y * g y ∂μ) = 1) (c : ℝ) :
    (∫ p : X × X, (w p.1 p.2 - c * (f p.1 * g p.2)) ^ 2 ∂μ.prod μ) =
      (∫ x, ∫ y, w x y ^ 2 ∂μ ∂μ) - 2 * c * overlap μ w f g + c ^ 2 := by
  have ha : Integrable (fun p : X × X ↦ w p.1 p.2 ^ 2) (μ.prod μ) :=
    integrable_of_continuous _ (hw.pow 2)
  have hb : Integrable (fun p : X × X ↦ w p.1 p.2 * (f p.1 * g p.2)) (μ.prod μ) :=
    integrable_of_continuous _
      (hw.mul ((hf.comp continuous_fst).mul (hg.comp continuous_snd)))
  have hd : Integrable (fun p : X × X ↦ (f p.1 * f p.1) * (g p.2 * g p.2)) (μ.prod μ) :=
    integrable_of_continuous _
      (((hf.mul hf).comp continuous_fst).mul ((hg.mul hg).comp continuous_snd))
  calc
    _ = ∫ p : X × X, (w p.1 p.2 ^ 2 - 2 * c * (w p.1 p.2 * (f p.1 * g p.2))) +
          c ^ 2 * ((f p.1 * f p.1) * (g p.2 * g p.2)) ∂μ.prod μ :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
    _ = _ := by
      have hsub : Integrable
          (fun p : X × X ↦ w p.1 p.2 ^ 2 - 2 * c * (w p.1 p.2 * (f p.1 * g p.2)))
          (μ.prod μ) := ha.sub (hb.const_mul (2 * c))
      rw [integral_add hsub (hd.const_mul (c ^ 2)),
        integral_sub ha (hb.const_mul _), integral_const_mul, integral_const_mul,
        integral_prod _ ha, integral_prod_mul (fun x ↦ f x * f x) (fun y ↦ g y * g y),
        hf1, hg1]
      unfold overlap
      ring

/-- **THE SQUARED ERROR OF THE PROJECTION ON A PRODUCT.** With `c` the overlap of `w` with
    `f ⊗ g`, the integral of `(w - c f ⊗ g) ^ 2` is the integral of `w ^ 2` less `c ^ 2`. -/
theorem projection_error (w : X → X → ℝ) (hw : Continuous fun p : X × X ↦ w p.1 p.2)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf1 : (∫ x, f x * f x ∂μ) = 1) (hg1 : (∫ y, g y * g y ∂μ) = 1) :
    (∫ p : X × X, (w p.1 p.2 - overlap μ w f g * (f p.1 * g p.2)) ^ 2 ∂μ.prod μ) =
      (∫ x, ∫ y, w x y ^ 2 ∂μ ∂μ) - overlap μ w f g ^ 2 := by
  rw [product_error μ w hw f g hf hg hf1 hg1 (overlap μ w f g)]
  ring

set_option maxHeartbeats 1600000 in
-- the degenerate case and the normalised case each integrate over the product space
/-- **A REFERENCE PAIR GIVES THE TWO FACTORS.** Let `w` be a continuous weight of two points
    whose square has the integral `H > 0`, and `u`, `v` two points with `w u v > 0`. If the
    integral of the square of `w x z · w u v - w x v · w u z` is at most `H (w u v) ^ 2 / 162`,
    there are continuous `f`, `g` with the integral of their square equal to `1` whose overlap
    with `w` has a square of at least `(161 / 162) H`: the row of `w` through `v` and its
    column through `u`, each divided by its norm. -/
theorem factor_of_reference_pair (w : X → X → ℝ)
    (hw : Continuous fun p : X × X ↦ w p.1 p.2) (u v : X) {H : ℝ} (hH : 0 < H)
    (hHw : (∫ x, ∫ y, w x y ^ 2 ∂μ ∂μ) = H) (hpos : 0 < w u v)
    (hdet : (∫ p : X × X, (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2 ∂μ.prod μ) ≤
      H * w u v ^ 2 / 162) :
    ∃ f g : X → ℝ, Continuous f ∧ Continuous g ∧
      (∫ x, f x * f x ∂μ) = 1 ∧ (∫ y, g y * g y ∂μ) = 1 ∧
      (161 / 162) * H ≤ overlap μ w f g ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = w u v := ⟨_, rfl⟩
  rw [← hc] at hpos hdet
  have hφ : Continuous fun x : X ↦ w x v := hw.comp (continuous_id.prodMk continuous_const)
  have hγ : Continuous fun z : X ↦ w u z := hw.comp (continuous_const.prodMk continuous_id)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ x, w x v * w x v ∂μ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ z, w u z * w u z ∂μ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact integral_nonneg fun z ↦ mul_self_nonneg _
  have hwI : Integrable (fun p : X × X ↦ w p.1 p.2 ^ 2) (μ.prod μ) :=
    integrable_of_continuous _ (hw.pow 2)
  have hsc : Continuous fun p : X × X ↦ w p.1 v * w u p.2 / c :=
    ((hφ.comp continuous_fst).mul (hγ.comp continuous_snd)).div_const c
  have hEI : Integrable (fun p : X × X ↦ (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2)
      (μ.prod μ) := integrable_of_continuous _ ((hw.sub hsc).pow 2)
  have hE : (∫ p : X × X, (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 ∂μ.prod μ) ≤ H / 162 := by
    have heq : (∫ p : X × X, (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 ∂μ.prod μ) =
        (∫ p : X × X, (w p.1 p.2 * c - w p.1 v * w u p.2) ^ 2 ∂μ.prod μ) / c ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 =
        (w p.1 p.2 * c - w p.1 v * w u p.2) ^ 2 / c ^ 2
      field_simp
    rw [heq, div_le_iff₀ (by positivity)]
    calc _ ≤ H * c ^ 2 / 162 := hdet
      _ = H / 162 * c ^ 2 := by ring
  rcases hP0.eq_or_lt with hPz | hPpos
  · exfalso
    have hsI : Integrable
        (fun p : X × X ↦ (w p.1 v * w p.1 v) * (w u p.2 * w u p.2)) (μ.prod μ) :=
      integrable_of_continuous _
        (((hφ.mul hφ).comp continuous_fst).mul ((hγ.mul hγ).comp continuous_snd))
    have hPQ : (∫ p : X × X, (w p.1 v * w p.1 v) * (w u p.2 * w u p.2) ∂μ.prod μ) =
        P * Q := by
      rw [hP, hQ]
      exact integral_prod_mul (fun x ↦ w x v * w x v) (fun z ↦ w u z * w u z)
    have hmono := integral_mono hwI ((hEI.const_mul 2).add (hsI.const_mul (2 / c ^ 2)))
      (fun p ↦ by
        change w p.1 p.2 ^ 2 ≤ 2 * (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 +
          2 / c ^ 2 * ((w p.1 v * w p.1 v) * (w u p.2 * w u p.2))
        have h2 : 2 / c ^ 2 * ((w p.1 v * w p.1 v) * (w u p.2 * w u p.2)) =
            2 * (w p.1 v * w u p.2 / c) ^ 2 := by ring
        rw [h2]
        nlinarith [sq_nonneg (w p.1 p.2 - 2 * (w p.1 v * w u p.2 / c))])
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hEI.const_mul 2) (hsI.const_mul _), integral_const_mul,
      integral_const_mul, hPQ, integral_prod _ hwI, hHw, ← hPz, zero_mul, mul_zero,
      add_zero] at hmono
    linarith
  rcases hQ0.eq_or_lt with hQz | hQpos
  · exfalso
    have hsI : Integrable
        (fun p : X × X ↦ (w p.1 v * w p.1 v) * (w u p.2 * w u p.2)) (μ.prod μ) :=
      integrable_of_continuous _
        (((hφ.mul hφ).comp continuous_fst).mul ((hγ.mul hγ).comp continuous_snd))
    have hPQ : (∫ p : X × X, (w p.1 v * w p.1 v) * (w u p.2 * w u p.2) ∂μ.prod μ) =
        P * Q := by
      rw [hP, hQ]
      exact integral_prod_mul (fun x ↦ w x v * w x v) (fun z ↦ w u z * w u z)
    have hmono := integral_mono hwI ((hEI.const_mul 2).add (hsI.const_mul (2 / c ^ 2)))
      (fun p ↦ by
        change w p.1 p.2 ^ 2 ≤ 2 * (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 +
          2 / c ^ 2 * ((w p.1 v * w p.1 v) * (w u p.2 * w u p.2))
        have h2 : 2 / c ^ 2 * ((w p.1 v * w p.1 v) * (w u p.2 * w u p.2)) =
            2 * (w p.1 v * w u p.2 / c) ^ 2 := by ring
        rw [h2]
        nlinarith [sq_nonneg (w p.1 p.2 - 2 * (w p.1 v * w u p.2 / c))])
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hEI.const_mul 2) (hsI.const_mul _), integral_const_mul,
      integral_const_mul, hPQ, integral_prod _ hwI, hHw, ← hQz, mul_zero, mul_zero,
      add_zero] at hmono
    linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
  have hf : Continuous fun x : X ↦ w x v / Real.sqrt P := hφ.div_const _
  have hg : Continuous fun z : X ↦ w u z / Real.sqrt Q := hγ.div_const _
  have hf1 : (∫ x, (w x v / Real.sqrt P) * (w x v / Real.sqrt P) ∂μ) = 1 := by
    have h : ∀ x, (w x v / Real.sqrt P) * (w x v / Real.sqrt P) = (w x v * w x v) / P :=
      fun x ↦ by rw [div_mul_div_comm, Real.mul_self_sqrt hPpos.le]
    simp_rw [h]
    rw [integral_div, ← hP]
    exact div_self hPpos.ne'
  have hg1 : (∫ z, (w u z / Real.sqrt Q) * (w u z / Real.sqrt Q) ∂μ) = 1 := by
    have h : ∀ z, (w u z / Real.sqrt Q) * (w u z / Real.sqrt Q) = (w u z * w u z) / Q :=
      fun z ↦ by rw [div_mul_div_comm, Real.mul_self_sqrt hQpos.le]
    simp_rw [h]
    rw [integral_div, ← hQ]
    exact div_self hQpos.ne'
  refine ⟨fun x ↦ w x v / Real.sqrt P, fun z ↦ w u z / Real.sqrt Q, hf, hg, hf1, hg1, ?_⟩
  have herr := product_error μ w hw (fun x ↦ w x v / Real.sqrt P)
    (fun z ↦ w u z / Real.sqrt Q) hf hg hf1 hg1 (Real.sqrt P * Real.sqrt Q / c)
  have hsame : (∫ p : X × X, (w p.1 p.2 - Real.sqrt P * Real.sqrt Q / c *
        (w p.1 v / Real.sqrt P * (w u p.2 / Real.sqrt Q))) ^ 2 ∂μ.prod μ) =
      ∫ p : X × X, (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2 ∂μ.prod μ := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    change (w p.1 p.2 - Real.sqrt P * Real.sqrt Q / c *
        (w p.1 v / Real.sqrt P * (w u p.2 / Real.sqrt Q))) ^ 2 =
      (w p.1 p.2 - w p.1 v * w u p.2 / c) ^ 2
    congr 2
    field_simp
  rw [hsame, hHw] at herr
  rw [herr] at hE
  nlinarith [sq_nonneg (Real.sqrt P * Real.sqrt Q / c -
    overlap μ w (fun x ↦ w x v / Real.sqrt P) (fun z ↦ w u z / Real.sqrt Q))]

/-- For `a ≥ 0` and `0 ≤ η ≤ 1 / 27`: if `|a - b| ≤ η (a + b)` then
    `(a - b) ^ 2 ≤ a ^ 2 / 162`. -/
theorem sq_sub_le_of_share {a b η : ℝ} (ha : 0 ≤ a) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 27)
    (h : |a - b| ≤ η * (a + b)) : (a - b) ^ 2 ≤ a ^ 2 / 162 := by
  have ht : 0 ≤ |a - b| := abs_nonneg _
  have hb : b ≤ a + |a - b| := by linarith [neg_abs_le (a - b)]
  have h2 : |a - b| ≤ η * (2 * a + |a - b|) := by
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hb)]
  have h1 : |a - b| ≤ a / 13 := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hη), mul_nonneg ha (sub_nonneg.mpr hη)]
  have h3 : |a - b| ^ 2 ≤ (a / 13) ^ 2 := pow_le_pow_left₀ ht h1 2
  rw [← sq_abs (a - b)]
  nlinarith [sq_nonneg a]

/-- **A SHARE BOUND AT EVERY PAIR OF POINTS GIVES THE HYPOTHESIS OF THE REFERENCE PAIR.** For a
    continuous weight `w ≥ 0` of two points, a pair `u`, `v` with `w u v > 0` and
    `0 ≤ η ≤ 1 / 27`: if `|w x z · w u v - w x v · w u z| ≤ η (w x z · w u v + w x v · w u z)`
    at all `x`, `z`, the integral of the square of `w x z · w u v - w x v · w u z` is at most
    `H (w u v) ^ 2 / 162`, `H` the integral of the square of `w`. -/
theorem reference_of_pointwise_share (w : X → X → ℝ)
    (hw : Continuous fun p : X × X ↦ w p.1 p.2) (hw0 : ∀ x y, 0 ≤ w x y) (u v : X) {H η : ℝ}
    (hHw : (∫ x, ∫ y, w x y ^ 2 ∂μ ∂μ) = H) (hpos : 0 < w u v) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 27)
    (hpt : ∀ x z, |w x z * w u v - w x v * w u z| ≤ η * (w x z * w u v + w x v * w u z)) :
    (∫ p : X × X, (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2 ∂μ.prod μ) ≤
      H * w u v ^ 2 / 162 := by
  have hwI : Integrable (fun p : X × X ↦ w p.1 p.2 ^ 2) (μ.prod μ) :=
    integrable_of_continuous _ (hw.pow 2)
  have hφ : Continuous fun p : X × X ↦ w p.1 v :=
    hw.comp (continuous_fst.prodMk continuous_const)
  have hγ : Continuous fun p : X × X ↦ w u p.2 :=
    hw.comp (continuous_const.prodMk continuous_snd)
  have hdI : Integrable (fun p : X × X ↦ (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2)
      (μ.prod μ) :=
    integrable_of_continuous _ (((hw.mul continuous_const).sub (hφ.mul hγ)).pow 2)
  have hle : ∀ p : X × X, (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2 ≤
      w u v ^ 2 / 162 * w p.1 p.2 ^ 2 := by
    intro p
    have h := sq_sub_le_of_share (mul_nonneg (hw0 p.1 p.2) hpos.le) hη0 hη (hpt p.1 p.2)
    calc (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2
        ≤ (w p.1 p.2 * w u v) ^ 2 / 162 := h
      _ = w u v ^ 2 / 162 * w p.1 p.2 ^ 2 := by ring
  have hmono := integral_mono hdI (hwI.const_mul (w u v ^ 2 / 162)) hle
  rw [integral_const_mul, integral_prod _ hwI, hHw] at hmono
  calc (∫ p : X × X, (w p.1 p.2 * w u v - w p.1 v * w u p.2) ^ 2 ∂μ.prod μ)
      ≤ w u v ^ 2 / 162 * H := hmono
    _ = H * w u v ^ 2 / 162 := by ring

end Overlap

section Information

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.TwoSliceVarianceCluster4D Aperanton.TraceRung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

set_option maxHeartbeats 1600000 in
-- an induction over the layers with an integral over a slice at every step
/-- For `β ≥ 0` the transfer weight between two slices is not negative. -/
theorem transfer_nonneg (R : ContUnitaryRep G d) {β : ℝ} (M : Fin 3 → ℕ)
    [∀ i, NeZero (M i)] (hβ : 0 ≤ β) (K n : ℕ) (x y : Link3D M → G) :
    0 ≤ transfer R β M K n x y := by
  classical
  let μ := sliceHaar3D G M
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  have hz (v u) : 0 ≤ slab μ a 0 v u := by
    have h := kerD_avg_one_nonneg G (K := K) R hβ v u
    simpa only [slab, pow_zero, one_mulVec, comb, kerD, one_mul, a] using h
  change 0 ≤ slab μ a n x y
  induction n generalizing y with
  | zero => exact hz _ _
  | succ n ih =>
    have eq : slab μ a (n + 1) x y = ∫ z, slab μ a 0 y z * slab μ a n x z ∂μ := by
      unfold slab
      rw [← gram_dot μ a ha, pow_zero, one_mulVec, mulVec_mulVec, ← pow_succ',
        dotProduct_comm]
      rfl
    rw [eq]
    exact integral_nonneg fun z ↦ mul_nonneg (hz y z) (ih z)

/-- `H` times the integrand of the relative entropy of the density `w ^ 2 / H` against the
    density `q ^ 2`. -/
def cost (H w q : ℝ) : ℝ := w ^ 2 * Real.log (w ^ 2) - w ^ 2 * (Real.log H + 2 * Real.log q)

lemma tangent (H w q D : ℝ) (hw : 0 ≤ w) (hq : 0 < q) :
    (2 + D) * w ^ 2 ≤ cost H w q + (2 * Real.exp ((Real.log H + D) / 2)) * (w * q) := by
  rcases hw.eq_or_lt with e | hw
  · rw [← e]
    simp [cost]
  let c := Real.exp ((Real.log H + D) / 2)
  have hc : 0 < c := Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc hq) hw)
  rw [Real.log_div (mul_pos hc hq).ne' hw.ne', Real.log_mul hc.ne' hq.ne',
    show Real.log c = (Real.log H + D) / 2 by exact Real.log_exp _] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg w)
  rw [sub_mul (c * q / w) 1, div_mul_eq_mul_div, show c * q * w ^ 2 / w = c * q * w by
    field_simp] at h'
  unfold cost
  rw [Real.log_pow]
  push_cast
  unfold c at h'
  linarith

end Information

section Entropy

open MeasureTheory Matrix Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D
open Aperanton.TwoSliceVarianceCluster4D Aperanton.TraceRung

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The relative entropy of the density `w ^ 2 / H` of two points against the product
    density `f ^ 2 ⊗ g ^ 2`, in natural logarithms. -/
def entropy (H : ℝ) (w : X → X → ℝ) (f g : X → ℝ) : ℝ :=
  (∫ p : X × X, cost H (w p.1 p.2) (f p.1 * g p.2) ∂μ.prod μ) / H

set_option maxHeartbeats 1600000 in
-- the tangent inequality is integrated over the product space and joined to the fourth power
/-- **THE COMPARISON IS AT MOST TWICE A RELATIVE ENTROPY.** Let `w ≥ 0` be a continuous
    weight of two points, `k` the weight glued to itself, `H` the integral of `w ^ 2` and `F`
    the integral of `k ^ 2`, both positive. For continuous positive `f`, `g` with the integral
    of their square equal to `1`, `2 log H - log F` is at most twice the relative entropy of
    `w ^ 2 / H` against `f ^ 2 ⊗ g ^ 2`. -/
theorem defect_le_entropy {H F : ℝ} (hp : 0 < H) (hq : 0 < F) (w k : X → X → ℝ)
    (hw : Continuous fun p : X × X ↦ w p.1 p.2)
    (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (hwn : ∀ x y, 0 ≤ w x y)
    (he : ∀ x y, (∫ z, w x z * w y z ∂μ) = k x y)
    (h1 : (∫ x, ∫ y, w x y ^ 2 ∂μ ∂μ) = H)
    (h2 : (∫ x, ∫ y, k x y ^ 2 ∂μ ∂μ) = F)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 < f x) (hg0 : ∀ y, 0 < g y)
    (hf1 : (∫ x, f x * f x ∂μ) = 1) (hg1 : (∫ z, g z * g z ∂μ) = 1) :
    2 * Real.log H - Real.log F ≤ 2 * entropy μ H w f g := by
  let D := entropy μ H w f g
  let c := Real.exp ((Real.log H + D) / 2)
  have hc : 0 < c := Real.exp_pos _
  have hm : Continuous fun p : X × X ↦ f p.1 * g p.2 :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hm0 (p : X × X) : 0 < f p.1 * g p.2 := mul_pos (hf0 _) (hg0 _)
  have hu : Continuous fun p : X × X ↦ cost H (w p.1 p.2) (f p.1 * g p.2) :=
    (Real.continuous_mul_log.comp (hw.pow 2)).sub ((hw.pow 2).mul
      (continuous_const.add (continuous_const.mul (hm.log fun p ↦ (hm0 p).ne'))))
  have hI : Integrable (fun p : X × X ↦ w p.1 p.2 ^ 2) (μ.prod μ) :=
    integrable_of_continuous _ (hw.pow 2)
  have hU := integrable_of_continuous (μ.prod μ) hu
  have hV : Integrable (fun p : X × X ↦ w p.1 p.2 * (f p.1 * g p.2)) (μ.prod μ) :=
    integrable_of_continuous _ (hw.mul hm)
  have hu' : (∫ p : X × X, cost H (w p.1 p.2) (f p.1 * g p.2) ∂μ.prod μ) = D * H :=
    (div_mul_cancel₀ _ hp.ne').symm
  have h : (∫ p : X × X, (2 + D) * w p.1 p.2 ^ 2 ∂μ.prod μ) ≤
      ∫ p : X × X, cost H (w p.1 p.2) (f p.1 * g p.2) +
        (2 * c) * (w p.1 p.2 * (f p.1 * g p.2)) ∂μ.prod μ :=
    integral_mono (hI.const_mul _) (hU.add (hV.const_mul _))
      (fun p ↦ tangent _ _ _ _ (hwn _ _) (hm0 p))
  rw [integral_const_mul, integral_prod _ hI, h1, integral_add hU (hV.const_mul _),
    integral_const_mul, hu'] at h
  change (2 + D) * H ≤ D * H + 2 * c * overlap μ w f g at h
  have h3 : H ≤ c * overlap μ w f g := by linarith
  have h4 := overlap_fourth μ w k hw hk he f g hf hg hf1 hg1
  rw [h2] at h4
  have h5 := pow_le_pow_left₀ hp.le h3 4
  rw [mul_pow] at h5
  have h6 := Real.log_le_log (pow_pos hp _) (h5.trans
    (mul_le_mul_of_nonneg_left h4 (pow_pos hc 4).le))
  rw [Real.log_pow, Real.log_mul (pow_pos hc _).ne' hq.ne', Real.log_pow,
    show Real.log c = (Real.log H + D) / 2 by exact Real.log_exp _] at h6
  push_cast at h6
  change _ ≤ 2 * D
  linarith

end Entropy

section Tests

open MeasureTheory Filter Topology
open Aperanton.WeightedGramBlocks Aperanton.LatticeGaugeModel4D Aperanton.TraceRung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N]

/-- **THE ENTROPY TEST** at the truncation degree `K`: continuous positive `f`, `g` on the
    fields of the slice of the side `4 N`, with the integral of their square equal to `1`, such
    that the relative entropy of the two-slice density of the transfer weight of `N` layers
    against `f ^ 2 ⊗ g ^ 2` is at most `b`. -/
def productTest (K : ℕ) (b : ℝ) : Prop :=
  let M := slice4 N
  let μ := sliceHaar3D G M
  ∃ f g : (Link3D M → G) → ℝ, Continuous f ∧ Continuous g ∧
    (∀ x, 0 < f x) ∧ (∀ y, 0 < g y) ∧
    (∫ x, f x * f x ∂μ) = 1 ∧ (∫ y, g y * g y ∂μ) = 1 ∧
    entropy μ (polyPartition4D G R β K (cons4 (2 * N) M)) (transfer R β M K (N - 1)) f g ≤ b

/-- **THE FACTOR TEST** at the truncation degree `K`: continuous `f`, `g` on the fields of the
    slice of the side `4 N`, with the integral of their square equal to `1`, whose overlap with
    the transfer weight of `N` layers has a square of at least `161 / 162` of the truncated
    partition function of `2 N` layers; the squared error of the projection of the weight on
    `f ⊗ g` is then at most `1 / 162` of the integral of its square (`projection_error`). -/
def factorTest (K : ℕ) : Prop :=
  let M := slice4 N
  let μ := sliceHaar3D G M
  ∃ f g : (Link3D M → G) → ℝ, Continuous f ∧ Continuous g ∧
    (∫ x, f x * f x ∂μ) = 1 ∧ (∫ y, g y * g y ∂μ) = 1 ∧
    (161 / 162) * polyPartition4D G R β K (cons4 (2 * N) M) ≤
      overlap μ (transfer R β M K (N - 1)) f g ^ 2

/-- **THE REFERENCE TEST** at the truncation degree `K`: two fields `u`, `v` of the slice of
    the side `4 N` at which the transfer weight `w` of `N` layers is positive, with the integral
    of the square of `w x z · w u v - w x v · w u z` over the two slices at most `1 / 162` of
    the truncated partition function of `2 N` layers times `(w u v) ^ 2`. -/
def referenceTest (K : ℕ) : Prop :=
  let M := slice4 N
  let μ := sliceHaar3D G M
  ∃ u v : Link3D M → G, 0 < transfer R β M K (N - 1) u v ∧
    (∫ p : (Link3D M → G) × (Link3D M → G),
        (transfer R β M K (N - 1) p.1 p.2 * transfer R β M K (N - 1) u v -
          transfer R β M K (N - 1) p.1 v * transfer R β M K (N - 1) u p.2) ^ 2 ∂μ.prod μ) ≤
      polyPartition4D G R β K (cons4 (2 * N) M) * transfer R β M K (N - 1) u v ^ 2 / 162

variable {β}

set_option maxHeartbeats 1600000 in
-- the entropy bound is applied to the transfer weight on the fields of a slice
theorem poly_product (hβ : 0 ≤ β) {K : ℕ} {b : ℝ} (h : productTest R β N K b) :
    polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 2 * b := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  let M := slice4 (n + 1)
  let μ := sliceHaar3D G M
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  obtain ⟨f, g, hf, hg, hf0, hg0, hf1, hg1, hl⟩ := h
  have hp : 0 < polyPartition4D G R β K (cons4 (2 * (n + 1)) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  have hq : 0 < polyPartition4D G R β K (cons4 (2 * (2 * (n + 1))) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  have h2 := (poly_gluing R M hβ K (2 * n + 1)).2
  have he : polyPartition4D G R β K (cons4 (2 * (2 * n + 1 + 1)) M) =
      polyPartition4D G R β K (cons4 (2 * (2 * (n + 1))) M) := by
    have hn : 2 * (2 * n + 1 + 1) = 2 * (2 * (n + 1)) := by omega
    congr 2
  rw [he] at h2
  exact (defect_le_entropy μ hp hq (transfer R β M K n) (transfer R β M K (2 * n + 1))
    (slab_cont μ a ha _) (slab_cont μ a ha _) (transfer_nonneg R M hβ K n)
    (gluing μ a ha n) (poly_gluing R M hβ K n).2 h2 f g hf hg hf0 hg0 hf1 hg1).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))

/-- **THE ENTROPY TEST GIVES THE COMPARISON.** For `β ≥ 0`: if the entropy test with the
    bound `b` holds at truncation degrees beyond every bound, the comparison of the side
    `2 N` is at most `2 b`. -/
theorem wilson_product (hβ : 0 ≤ β) {b : ℝ}
    (h : ∃ᶠ K : ℕ in atTop, productTest R β N K b) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 2 * b := by
  rw [(kernel_box_facts G R hβ N).1]
  by_contra! ht
  obtain ⟨K, hK, hgt⟩ := (h.and_eventually
    ((tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)).eventually (lt_mem_nhds ht))).exists
  exact hgt.not_ge (poly_product R N hβ hK)

/-- Where the box of the side `2 N` is not cold, the entropy test with the bound `1 / 160`
    fails at every large truncation degree. -/
theorem hot_obstruction (hβ : 0 ≤ β)
    (hh : 1 / 80 < swapDefect4D G (charPlaq G R) β (2 * N)) :
    ∀ᶠ K : ℕ in atTop, ¬ productTest R β N K (1 / 160) := by
  by_contra h
  have he : ∃ᶠ K : ℕ in atTop, productTest R β N K (1 / 160) := h
  linarith [wilson_product R N hβ he]

private lemma factor_log {H F : ℝ} (hp : 0 < H) (hq : 0 < F)
    (h : ((161 / 162) * H) ^ 2 ≤ F) : 2 * Real.log H - Real.log F ≤ 323 / 25921 := by
  have hz : H ^ 2 / F ≤ 26244 / 25921 := by
    rw [div_le_iff₀ hq]
    nlinarith [sq_nonneg H]
  have he := Real.log_le_sub_one_of_pos (div_pos (pow_pos hp 2) hq)
  rw [Real.log_div (pow_pos hp _).ne' hq.ne', Real.log_pow] at he
  push_cast at he
  linarith

set_option maxHeartbeats 1600000 in
-- the fourth power of the overlap is applied to the transfer weight on the fields of a slice
theorem poly_factor (hβ : 0 ≤ β) {K : ℕ} (h : factorTest R β N K) :
    polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 323 / 25921 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  let M := slice4 (n + 1)
  let μ := sliceHaar3D G M
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  obtain ⟨f, g, hf, hg, hf1, hg1, hl⟩ := h
  have hp : 0 < polyPartition4D G R β K (cons4 (2 * (n + 1)) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  have hq : 0 < polyPartition4D G R β K (cons4 (2 * (2 * (n + 1))) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  have h2 := (poly_gluing R M hβ K (2 * n + 1)).2
  have he : polyPartition4D G R β K (cons4 (2 * (2 * n + 1 + 1)) M) =
      polyPartition4D G R β K (cons4 (2 * (2 * (n + 1))) M) := by
    have hn : 2 * (2 * n + 1 + 1) = 2 * (2 * (n + 1)) := by omega
    congr 2
  rw [he] at h2
  have h4 := overlap_fourth μ (transfer R β M K n) (transfer R β M K (2 * n + 1))
    (slab_cont μ a ha _) (slab_cont μ a ha _) (gluing μ a ha n) f g hf hg hf1 hg1
  rw [h2] at h4
  apply factor_log hp hq
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161 / 162) hp.le) hl 2
  rw [← pow_mul] at hs
  exact hs.trans h4

/-- **THE FACTOR TEST GIVES A COLD BOX.** For `β ≥ 0`: if the factor test holds at truncation
    degrees beyond every bound, the comparison of the side `2 N` is at most `323 / 25921`,
    which is below `1 / 80`. -/
theorem wilson_factor (hβ : 0 ≤ β)
    (h : ∃ᶠ K : ℕ in atTop, factorTest R β N K) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 323 / 25921 := by
  rw [(kernel_box_facts G R hβ N).1]
  by_contra! ht
  obtain ⟨K, hK, hgt⟩ := (h.and_eventually
    ((tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)).eventually (lt_mem_nhds ht))).exists
  exact hgt.not_ge (poly_factor R N hβ hK)

/-- **THE REFERENCE TEST GIVES THE FACTOR TEST.** For `β ≥ 0`, at every truncation degree. -/
theorem factorTest_of_referenceTest (hβ : 0 ≤ β) {K : ℕ} (h : referenceTest R β N K) :
    factorTest R β N K := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  let M := slice4 (n + 1)
  let μ := sliceHaar3D G M
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  obtain ⟨u, v, hpos, hdet⟩ := h
  have hp : 0 < polyPartition4D G R β K (cons4 (2 * (n + 1)) M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ _)
  exact factor_of_reference_pair μ (transfer R β M K n) (slab_cont μ a ha _) u v hp
    (poly_gluing R M hβ K n).2 hpos hdet

/-- **THE REFERENCE TEST GIVES A COLD BOX.** For `β ≥ 0`: if the reference test holds at
    truncation degrees beyond every bound, the comparison of the side `2 N` is at most
    `323 / 25921`. -/
theorem wilson_reference (hβ : 0 ≤ β)
    (h : ∃ᶠ K : ℕ in atTop, referenceTest R β N K) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 323 / 25921 :=
  wilson_factor R N hβ (h.mono fun _ hK ↦ factorTest_of_referenceTest R N hβ hK)

/-- **A SHARE BOUND AT EVERY PAIR OF SLICES GIVES THE REFERENCE TEST.** For `β ≥ 0` and
    `0 ≤ η ≤ 1 / 27`: if `u`, `v` are fields of the slice of the side `4 N` with the transfer
    weight `w` of `N` layers positive at `(u, v)` and
    `|w x z · w u v - w x v · w u z| ≤ η (w x z · w u v + w x v · w u z)` at all fields `x`, `z`
    of the slice, the reference test holds at that truncation degree. -/
theorem referenceTest_of_pointwise_share (hβ : 0 ≤ β) {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 27) (u v : Link3D (slice4 N) → G)
    (hpos : 0 < transfer R β (slice4 N) K (N - 1) u v)
    (hpt : ∀ x z : Link3D (slice4 N) → G,
      |transfer R β (slice4 N) K (N - 1) x z * transfer R β (slice4 N) K (N - 1) u v -
          transfer R β (slice4 N) K (N - 1) x v * transfer R β (slice4 N) K (N - 1) u z| ≤
        η * (transfer R β (slice4 N) K (N - 1) x z * transfer R β (slice4 N) K (N - 1) u v +
          transfer R β (slice4 N) K (N - 1) x v * transfer R β (slice4 N) K (N - 1) u z)) :
    referenceTest R β N K := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  let M := slice4 (n + 1)
  let μ := sliceHaar3D G M
  let a := fun i : SliceMode M d K ↦ avgSliceFeat G R β i
  have ha : ∀ i, Continuous (a i) := continuous_avgSliceFeat G R β
  exact ⟨u, v, hpos, reference_of_pointwise_share μ (transfer R β M K n) (slab_cont μ a ha _)
    (transfer_nonneg R M hβ K n) u v (poly_gluing R M hβ K n).2 hpos hη0 hη hpt⟩

/-- **THE SHARE BOUND GIVES A COLD BOX.** For `β ≥ 0` and `0 ≤ η ≤ 1 / 27`: if at truncation
    degrees beyond every bound there is a pair of fields of the slice of the side `4 N` at
    which the transfer weight of `N` layers is positive and the share bound of
    `referenceTest_of_pointwise_share` holds at all pairs of fields, the comparison of the side
    `2 N` is at most `323 / 25921`. -/
theorem wilson_pointwise_share (hβ : 0 ≤ β) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 27)
    (h : ∃ᶠ K : ℕ in atTop, ∃ u v : Link3D (slice4 N) → G,
      0 < transfer R β (slice4 N) K (N - 1) u v ∧
      ∀ x z : Link3D (slice4 N) → G,
        |transfer R β (slice4 N) K (N - 1) x z * transfer R β (slice4 N) K (N - 1) u v -
            transfer R β (slice4 N) K (N - 1) x v * transfer R β (slice4 N) K (N - 1) u z| ≤
          η * (transfer R β (slice4 N) K (N - 1) x z * transfer R β (slice4 N) K (N - 1) u v +
            transfer R β (slice4 N) K (N - 1) x v * transfer R β (slice4 N) K (N - 1) u z)) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 323 / 25921 :=
  wilson_reference R N hβ (h.mono fun _ hK ↦ by
    obtain ⟨u, v, hpos, hpt⟩ := hK
    exact referenceTest_of_pointwise_share R N hβ hη0 hη u v hpos hpt)

end Tests

section Schedule

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SurvivingZeros
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.ClayMillenniumSpec4D
open Aperanton.FiniteWilsonOrbit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE SLICE TEST** of a doubling to the side `2 N` at the coupling `β`, with the allowance
    `e`: at truncation degrees beyond every bound, the factor test, or the entropy test with
    the bound `1 / 160 + e / 2`, or the test of the exceptional pairs. -/
def sliceTest (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N] (e : ℝ) : Prop :=
  (∃ᶠ K : ℕ in atTop, factorTest R β N K) ∨
  (∃ᶠ K : ℕ in atTop, productTest R β N K (1 / 160 + e / 2)) ∨
  (∃ᶠ K : ℕ in atTop,
    badShare R β (Aperanton.TraceRung.slice4 N) K (2 * (N - 1) + 1) (161 / 162) ≤ 1 / 161)

/-- **A SLICE TEST GIVES THE DOUBLING.** For `β ≥ 0` and `e ≥ 0`: the slice test with the
    allowance `e` puts the comparison of the side `2 N` at most `1 / 80 + e`. -/
theorem step_of_sliceTest (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] {e : ℝ} (he : 0 ≤ e) (h : sliceTest R β N e) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 80 + e := by
  rcases h with h | h | h
  · exact (wilson_factor R N hβ h).trans (by linarith)
  · linarith [wilson_product R N hβ h]
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
    exact (cold_of_badShare R hβ n h).trans (le_add_of_nonneg_right he)

variable (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)

set_option maxHeartbeats 1600000 in
-- a strong induction along the rungs of one horizon
/-- **SLICE TESTS ALONG THE ORBIT GIVE THE COLD SEQUENCE.** On a base side `M ≥ 13728` and a
    compact set `S` of positive couplings below the ceiling of the entry box: suppose that
    for every horizon `m` there is a coupling `x` of `S` such that, at every rung `j < m` up
    to which the readings of `x` are at most `1 / 80 + 1 / (m + 1)`, the slice test of the
    doubling to the side `2 · 2 ^ j M` holds at the `(j + 1)`-th coupling of the orbit of
    `x`, with the allowance `1 / (m + 1)`. Then there is a cold sequence with summable
    two-loop steps on the base side `M`. The coupling may change with the horizon. -/
theorem sequence_of_sliceTests {M : ℕ} (hM : 13728 ≤ M) {S : Set ℝ}
    (hk : IsCompact S) (hp : S ⊆ Ioi 0)
    (hS : S ⊆ Iic (dobrushinColdCeiling L.repDim))
    (h : ∀ m : ℕ, ∃ x ∈ S, ∀ j < m,
        (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80 + 1 / ((m : ℝ) + 1)) →
        let _ : NeZero (dyadicConfBase M j) :=
          ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        sliceTest L.carrier.rep (orbit L hfaith x (j + 1)) (dyadicConfBase M j)
          (1 / ((m : ℝ) + 1))) :
    ColdSequenceWithSummableTwoLoopSteps (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  apply cold_sequence_of_finite L hfaith (by omega : 0 < M) hk hp
  intro m
  obtain ⟨x, hx, hh⟩ := h m
  have hx0 : 0 < x := hp hx
  refine ⟨x, hx, ?_⟩
  intro k hk'
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have hent := simple_entry_box_of_oneLink L hx0.le (hS hx) hM
      have hz : reading L hfaith M x 0 ≤ 1 / 80 := by
        simpa [reading, orbit, dyadicConfBase] using
          (show swapDefect4D G L.carrier.wilsonPlaq x M ≤ 1 / 80 by linarith)
      exact hz.trans (le_add_of_nonneg_right (by positivity))
    | succ j =>
      let _ : NeZero (dyadicConfBase M j) := ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
      have hj := hh j (by omega) (fun i hi ↦ ih i (by omega) (by omega))
      have hpos : 0 < orbit L hfaith x (j + 1) := iterate_carrierTwoLoopStep_pos _ hx0 _
      have hdy : dyadicConfBase M (j + 1) = 2 * dyadicConfBase M j := by
        unfold dyadicConfBase
        ring
      unfold reading
      rw [hdy]
      exact step_of_sliceTest L.carrier.rep hpos.le _ (by positivity) hj

/-- **REFERENCE TESTS ALONG THE ORBIT GIVE THE COLD SEQUENCE.** On a base side `M ≥ 13728` and
    a compact set `S` of positive couplings below the ceiling of the entry box: suppose that
    for every horizon `m` there is a coupling `x` of `S` such that, at every rung `j < m` up
    to which the readings of `x` are at most `1 / 80 + 1 / (m + 1)`, the reference test of
    the doubling to the side `2 · 2 ^ j M` holds at the `(j + 1)`-th coupling of the orbit of
    `x`, at truncation degrees beyond every bound. Then there is a cold sequence with summable
    two-loop steps on the base side `M`. -/
theorem sequence_of_referenceTests {M : ℕ} (hM : 13728 ≤ M) {S : Set ℝ}
    (hk : IsCompact S) (hp : S ⊆ Ioi 0)
    (hS : S ⊆ Iic (dobrushinColdCeiling L.repDim))
    (h : ∀ m : ℕ, ∃ x ∈ S, ∀ j < m,
        (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80 + 1 / ((m : ℝ) + 1)) →
        let _ : NeZero (dyadicConfBase M j) :=
          ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        ∃ᶠ K : ℕ in atTop,
          referenceTest L.carrier.rep (orbit L hfaith x (j + 1)) (dyadicConfBase M j) K) :
    ColdSequenceWithSummableTwoLoopSteps (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  refine sequence_of_sliceTests L hfaith hM hk hp hS fun m ↦ ?_
  obtain ⟨x, hx, hh⟩ := h m
  refine ⟨x, hx, fun j hj hcold ↦ ?_⟩
  let _ : NeZero (dyadicConfBase M j) := ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
  have hpos : 0 < orbit L hfaith x (j + 1) := iterate_carrierTwoLoopStep_pos _ (hp hx) _
  have hr := hh j hj hcold
  exact Or.inl (hr.mono fun K hK ↦ factorTest_of_referenceTest L.carrier.rep _ hpos.le hK)

/-- **THE SLICE TESTS AT THE FINISH LINE.** For a compact connected simple Lie group with a
    faithful carrier: FROM the slice tests along the orbit, as in `sequence_of_sliceTests`,
    and the four statements on the fields along cold two-loop schedules, a grounded theory
    whose gap is `log (20 / 17) / ℓ`. -/
theorem grounded_of_sliceTests
    {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (L : IsCompactConnectedSimpleLieGroup A)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 13728 ≤ M) {S : Set ℝ}
    (hk : IsCompact S) (hp : S ⊆ Ioi 0)
    (hS : S ⊆ Iic (dobrushinColdCeiling L.repDim))
    (h : ∀ m : ℕ, ∃ x ∈ S, ∀ j < m,
        (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80 + 1 / ((m : ℝ) + 1)) →
        letI : NeZero (dyadicConfBase M j) :=
          ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        sliceTest L.carrier.rep (orbit L hfaith x (j + 1)) (dyadicConfBase M j)
          (1 / ((m : ℝ) + 1)))
    (h3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ)
    (h4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ)
    (h5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ)
    (h6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ) :
    ∃ T : GroundedYangMills4D A L, T.Δ = Real.log (20 / 17) / ℓ :=
  groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ
    (sequence_of_sliceTests L hfaith hM hk hp hS h) h3 h4 h5 h6

end Schedule

section Control

open Filter Topology Matrix

/-- The symmetric matrix on two states with the diagonal `(1 + r) / 2` and the off-diagonal
    `(1 - r) / 2`. -/
def twoStep (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + r) / 2, (1 - r) / 2; (1 - r) / 2, (1 + r) / 2]

lemma twoStep_mul (r s : ℝ) : twoStep r * twoStep s = twoStep (r * s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoStep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma twoStep_pow (r : ℝ) (m : ℕ) : twoStep r ^ m = twoStep (r ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoStep, Matrix.one_apply]
  | succ m ih => rw [pow_succ, ih, twoStep_mul, pow_succ]

/-- The total of the two-state model after `m` steps: the trace of the `m`-th power. -/
def twoTotal (r : ℝ) (m : ℕ) : ℝ := (twoStep r ^ m).trace

/-- The comparison of the two-state model: twice the logarithm of the total after `m` steps
    less the logarithm of the total after `2 m` steps. -/
def twoDefect (r : ℝ) (m : ℕ) : ℝ :=
  2 * Real.log (twoTotal r m) - Real.log (twoTotal r (2 * m))

lemma twoTotal_eq (r : ℝ) (m : ℕ) : twoTotal r m = 1 + r ^ m := by
  unfold twoTotal
  rw [twoStep_pow]
  simp [twoStep, Matrix.trace, Fin.sum_univ_two]

/-- **THE CONTROL, AT A FIXED RATIO.** For `0 < r < 1` the two-state weight is positive and
    symmetric, its totals tend to `1`, and the excess of the total over `1` squares exactly
    when the number of steps is doubled. -/
theorem twoState_fixed (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    (∀ i j, 0 < twoStep r i j) ∧ (twoStep r)ᵀ = twoStep r ∧
    Tendsto (twoTotal r) atTop (𝓝 1) ∧
    (∀ m, twoTotal r (2 * m) - 1 = (twoTotal r m - 1) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twoStep] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoStep]
  · simp_rw [show twoTotal r = fun m ↦ 1 + r ^ m from funext (twoTotal_eq r)]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_add 1
  · intro m
    rw [twoTotal_eq, twoTotal_eq, mul_comm 2 m, pow_mul]
    ring

/-- The ratio of the control at the length `m`: `1 - 1 / (8 m)`. -/
def twoRate (m : ℕ) : ℝ := 1 - 1 / (8 * (m : ℝ))

/-- **THE CONTROL, ALONG GROWING LENGTHS.** At every length `m ≥ 1` the two-state model with
    the ratio `1 - 1 / (8 m)`, which lies in `(0, 1)`, has a comparison above `1 / 80` at the
    length `m`. Positivity, one limit and the exact squaring at every fixed ratio therefore
    hold together with a comparison above the bar along the lengths; a cold box of the Wilson
    weight at a growing side is a statement about the Wilson weight. -/
theorem twoState_moving (m : ℕ) (hm : 0 < m) :
    0 < twoRate m ∧ twoRate m < 1 ∧ 1 / 80 < twoDefect (twoRate m) m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by positivity
  have hh : 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h0 : 0 < twoRate m := by
    unfold twoRate
    linarith
  have h1 : twoRate m < 1 := sub_lt_self _ (by positivity)
  refine ⟨h0, h1, ?_⟩
  have hb : 7 / 8 ≤ twoRate m ^ m := by
    unfold twoRate
    rw [sub_eq_add_neg]
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (8 * (m : ℝ))) by linarith) m
    refine le_trans ?_ hb
    apply le_of_eq
    field_simp
    ring
  have hu := pow_le_one₀ h0.le h1.le (n := m)
  unfold twoDefect
  rw [twoTotal_eq, twoTotal_eq, mul_comm 2 m, pow_mul]
  let u := twoRate m ^ m
  change 7 / 8 ≤ u at hb
  change u ≤ 1 at hu
  have hc : (3 : ℝ) / 2 ≤ (1 + u) ^ 2 / (1 + u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith)]
  have hc' := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) hc
  rw [Real.log_div (x := (1 + u) ^ 2) (y := 1 + u ^ 2) (by positivity) (by positivity),
    Real.log_pow] at hc'
  push_cast at hc'
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < ((3 : ℝ) / 2)⁻¹)
  rw [Real.log_inv] at ht
  change 1 / 80 < 2 * Real.log (1 + u) - Real.log (1 + u ^ 2)
  linarith

end Control

end

end Aperanton.ClassicalGluing
