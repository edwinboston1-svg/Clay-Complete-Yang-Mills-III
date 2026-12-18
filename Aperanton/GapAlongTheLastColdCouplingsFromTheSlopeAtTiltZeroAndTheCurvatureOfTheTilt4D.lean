/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleUVRGBlockPolymerEngine4D
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
import Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

/-!
# The gap along the last cold couplings from the slope at tilt zero and the curvature of the tilt

Namespace `Aperanton.GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D`.

One block step of the stapled kernel carries the lattice of the side `2 N` at a coupling `β_f`
to the lattice of the side `N`; the logarithm of the ratio of the coarse Boltzmann weight to
Wilson's weight at a colder coupling `β_c` is the remainder `R` of the step, on the half box
and on the full box. Along the tilt `t ↦ exp (t R)` of Wilson's weight at `β_c`, the comparison
of the two boxes has the slope `2 ⟨R_h⟩_t - ⟨R_f⟩_t` and the curvature
`2 Var_t (R_h) - Var_t (R_f)`: both boxes enter with their own mean and their own variance, the
full box with the opposite sign. The comparison of the side `2 N` at `β_f` is therefore at most
the comparison of the side `N` at `β_c`, plus the slope at tilt `0`, a difference of two means
under Wilson's weight at `β_c`, plus half of a bound of the curvature on `[0, 1]`
(`swapDefect4D_le_of_tiltZeroSlopeBound`). This file carries that step, asked at any colder
coupling with the constant loss `131 / 6300`, to cold boxes at unbounded couplings, to the
divergence of the last cold couplings and to the mass gap of the time-slice datum along them;
and it proves the same step and the same conclusions after any numbers of stapled block steps
on the two sides.

* `tiltPairCurvature`, `hasDerivAt_tiltPairSlope`: for a pair of log-weights on the half and the
  full box and a direction on each, the slope of the tilted defect has the derivative
  `2 Var_t (R_h) - Var_t (R_f)`.
* `tiltPairSlope_le_zero_add_of_curvature`, `logPairDefect_tilt_le_of_curvature`: a bound `c` of
  that curvature on `[0, 1]` gives the defect of the pair moved by the whole direction at most
  the defect of the pair, plus the slope at tilt `0`, plus `c / 2`.
* `pairCurvatureAt`, `pairDefect_le_of_firstWeight_and_curvature`: the same for two pairs of
  positive weights and the geometric interpolation between them.
* `swapDefect4D_blocked_le_of_firstWeight_and_curvature`: Wilson's theory at `b` blocked along a
  list of sharpnesses and Wilson's theory at `b'` blocked along another, compared on one coarse
  side `M`: the comparison at `b'` on the side `2 ^ n₁ M` is at most the comparison at `b` on
  the side `2 ^ n₀ M`, plus the slope at the first blocked weight, plus half of a bound of the
  curvature.
* `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below`,
  `simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_curvature_below`: for every
  compact connected simple Lie group, cold boxes at unbounded couplings, the gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from
  `2 ⟨R_h⟩ - ⟨R_f⟩ + c / 2 ≤ 131 / 6300` at one colder coupling, `c` a bound of the curvature
  of the tilt of one stapled step.
* `simple_gap_along_lastCold_and_tendsto_of_blocked_slope_and_curvature_below`: the same after
  any numbers of stapled block steps on the two sides, compared on one coarser side.
-/

set_option autoImplicit false

namespace Aperanton.GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

noncomputable section

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMulTilt (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

section Pair

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The curvature of the tilted defect of a pair of log-weights -/

/-- The curvature of the tilted defect of a pair of log-weights: twice the variance of the half
    direction under the tilted half weight minus the variance of the full direction under the
    tilted full weight. -/
def tiltPairCurvature {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) (t : ℝ) : ℝ :=
  2 * expVar G (fun V ↦ Sh V + t * Rh V) Rh - expVar G (fun V ↦ Sf V + t * Rf V) Rf

/-- **The slope of the tilted defect has the curvature as its derivative.** -/
theorem hasDerivAt_tiltPairSlope {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    (t : ℝ) :
    HasDerivAt (tiltPairSlope G Sh Rh Sf Rf) (tiltPairCurvature G Sh Rh Sf Rf t) t := by
  have hmh : HasDerivAt (fun τ : ℝ ↦ expMean G (fun V ↦ Sh V + τ * Rh V) Rh)
      (expVar G (fun V ↦ Sh V + t * Rh V) Rh) t :=
    hasDerivAt_expMean_tilt G hSh hRh hRh t
  have hmf : HasDerivAt (fun τ : ℝ ↦ expMean G (fun V ↦ Sf V + τ * Rf V) Rf)
      (expVar G (fun V ↦ Sf V + t * Rf V) Rf) t :=
    hasDerivAt_expMean_tilt G hSf hRf hRf t
  have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * expMean G (fun V ↦ Sh V + τ * Rh V) Rh -
      expMean G (fun V ↦ Sf V + τ * Rf V) Rf)
      (2 * expVar G (fun V ↦ Sh V + t * Rh V) Rh -
        expVar G (fun V ↦ Sf V + t * Rf V) Rf) t :=
    (hmh.const_mul 2).sub hmf
  exact h2

/-- A bound `c` of the curvature on `[0, 1]` gives the slope at the tilt `t` of `[0, 1]` at
    most the slope at the tilt `0` plus `c t`. -/
theorem tiltPairSlope_le_zero_add_of_curvature {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {c : ℝ} (hc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltPairCurvature G Sh Rh Sf Rf τ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tiltPairSlope G Sh Rh Sf Rf t ≤ tiltPairSlope G Sh Rh Sf Rf 0 + c * t := by
  have h := sub_le_mul_of_deriv_le (f := tiltPairSlope G Sh Rh Sf Rf)
    (f' := tiltPairCurvature G Sh Rh Sf Rf)
    (fun x ↦ hasDerivAt_tiltPairSlope G hSh hRh hSf hRf x) hc ht
  linarith

/-- **The defect after the whole tilt, from the slope at tilt `0` and the curvature.** If the
    curvature of the tilted defect is at most `c` on `[0, 1]`, the defect of the pair moved by
    the whole direction is at most the defect of the pair, plus the slope at the tilt `0`,
    plus `c / 2`. Both boxes enter with their own mean and their own variance. -/
theorem logPairDefect_tilt_le_of_curvature {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {c : ℝ} (hc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltPairCurvature G Sh Rh Sf Rf τ ≤ c) :
    logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) ≤
      logPairDefect G Sh Sf + tiltPairSlope G Sh Rh Sf Rf 0 + (1 / 2 : ℝ) * c := by
  have h := le_add_of_deriv_le_affine (f := tiltPairDefect G Sh Rh Sf Rf)
    (f' := tiltPairSlope G Sh Rh Sf Rf) (a := tiltPairSlope G Sh Rh Sf Rf 0)
    (v := (1 / 2 : ℝ) * c)
    (fun x ↦ hasDerivAt_tiltPairDefect G hSh hRh hSf hRf x)
    (fun x hx ↦ by
      have h1 := tiltPairSlope_le_zero_add_of_curvature G hSh hRh hSf hRf hc hx
      linarith)
  rw [tiltPairDefect_one, tiltPairDefect_zero] at h
  exact h

/-! ## Section 2. Two pairs of positive weights, and blocked theories -/

/-- The curvature at the tilt `τ` of the geometric interpolation of two pairs of positive
    weights: twice the variance of `log Q.half - log P.half` minus the variance of
    `log Q.full - log P.full`, each under its interpolated weight. -/
def pairCurvatureAt {L : ℕ} [NeZero L] (P Q : BoxPair G L) (τ : ℝ) : ℝ :=
  tiltPairCurvature G (fun U ↦ Real.log (P.half U))
    (fun U ↦ Real.log (Q.half U) - Real.log (P.half U))
    (fun V ↦ Real.log (P.full V))
    (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) τ

/-- **For two pairs of positive weights on one side: the defect of `Q` is at most the defect
    of `P`, plus the slope at `P`, plus half of a bound of the curvature along the tilt.** -/
theorem pairDefect_le_of_firstWeight_and_curvature {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    (hQh : ∀ U, 0 < Q.half U) (hQf : ∀ V, 0 < Q.full V) {c : ℝ}
    (hc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairCurvatureAt G P Q τ ≤ c) :
    pairDefect G Q ≤ pairDefect G P + pairTiltSlopeAt G P Q 0 + (1 / 2 : ℝ) * c := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcPf : Continuous fun V ↦ Real.log (P.full V) :=
    P.full_cont.log fun V ↦ (hPf V).ne'
  have hcQh : Continuous fun U ↦ Real.log (Q.half U) :=
    Q.half_cont.log fun U ↦ (hQh U).ne'
  have hcQf : Continuous fun V ↦ Real.log (Q.full V) :=
    Q.full_cont.log fun V ↦ (hQf V).ne'
  have key : logPairDefect G
      (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U)))
      (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) ≤
      logPairDefect G (fun U ↦ Real.log (P.half U)) (fun V ↦ Real.log (P.full V)) +
        pairTiltSlopeAt G P Q 0 + (1 / 2 : ℝ) * c :=
    logPairDefect_tilt_le_of_curvature G hcPh (hcQh.sub hcPh) hcPf (hcQf.sub hcPf) hc
  have eh : (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U))) =
      fun U ↦ Real.log (Q.half U) := funext fun U ↦ by ring
  have ef : (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) =
      fun V ↦ Real.log (Q.full V) := funext fun V ↦ by ring
  rw [eh, ef, ← pairDefect_eq_logPairDefect G Q hQh hQf,
    ← pairDefect_eq_logPairDefect G P hPh hPf] at key
  exact key

/-- **One rung between two blocked theories, from the slope at the first blocked weight and
    the curvature.** Wilson's theory at `b` blocked along `as₀` and Wilson's theory at `b'`
    blocked along `as₁`, compared on the coarse side `M`: the comparison at `b'` on the side
    `2 ^ n₁ * M` is at most the comparison at `b` on the side `2 ^ n₀ * M`, plus the slope at
    the first blocked weight, plus half of a bound of the curvature along the tilt. -/
theorem swapDefect4D_blocked_le_of_firstWeight_and_curvature {s : G → ℝ} (hs : Continuous s)
    {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (M : ℕ) [NeZero M] (as₀ as₁ : List ℝ) {c : ℝ}
    (hc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      pairCurvatureAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
        (blockAlong G hs as₁ (wilsonTheory G hs b') M) τ ≤ c) :
    swapDefect4D G s b' (2 ^ as₁.length * M) ≤
      swapDefect4D G s b (2 ^ as₀.length * M) +
        pairTiltSlopeAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
          (blockAlong G hs as₁ (wilsonTheory G hs b') M) 0 + (1 / 2 : ℝ) * c := by
  have hP := posTheory_blockAlong G hs as₀ (posTheory_wilsonTheory G hs b) M
  have hQ := posTheory_blockAlong G hs as₁ (posTheory_wilsonTheory G hs b') M
  have e0 : pairDefect G (blockAlong G hs as₀ (wilsonTheory G hs b) M) =
      swapDefect4D G s b (2 ^ as₀.length * M) :=
    (theoryDefect_blockAlong G hs as₀ (wilsonTheory G hs b) M).trans
      (theoryDefect_wilsonTheory G hs hb (2 ^ as₀.length * M))
  have e1 : pairDefect G (blockAlong G hs as₁ (wilsonTheory G hs b') M) =
      swapDefect4D G s b' (2 ^ as₁.length * M) :=
    (theoryDefect_blockAlong G hs as₁ (wilsonTheory G hs b') M).trans
      (theoryDefect_wilsonTheory G hs hb' (2 ^ as₁.length * M))
  have h := pairDefect_le_of_firstWeight_and_curvature G _ _ hP.1 hP.2 hQ.1 hQ.2 hc
  rw [e0, e1] at h
  exact h

end Pair

/-! ## Section 3. Every compact connected simple Lie group -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the bound at tilt `0` of one stapled block step, at any colder coupling.**
    Let `(G, L)` be a compact connected simple Lie group, `s` its plaquette function, `M > 0` a
    base side, `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a colder coupling
    `β_c` of `[0, β_f - Δ]` with `TiltZeroSlopeBound G s β_c β_f (131 / 6300) N`. Then cold
    boxes exist at unbounded couplings, the datum of the time-slice fields along the last cold
    couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings
    tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        TiltZeroSlopeBound G L.carrier.wilsonPlaq β_c β_f (131 / 6300) N) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, hT⟩ := hstep β_f N hN hβ
    have hy' : 0 ≤ β_f := by linarith
    exact ⟨β_c, h1, h2,
      swapDefect4D_le_of_tiltZeroSlopeBound L.carrier.continuous_wilsonPlaq hy' h1 hT⟩
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The same, with the bound at tilt `0` written out.** Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, a sharpness `a` of the stapled kernel and a number `c`, of either
    sign, with

    `2 Var_τ (R_h) - Var_τ (R_f) ≤ c` at every tilt `τ` of `[0, 1]`,

    `2 ⟨R_h⟩ - ⟨R_f⟩ + c / 2 ≤ 131 / 6300`,

    where `R_h`, `R_f` are the remainders of the stapled step from the side `2 N` at `β_f` to
    the side `N` at `β_c` on the half box and on the full box, the two means are taken with
    Wilson's weight at `β_c`, and the variances with Wilson's weight at `β_c` times
    `exp (τ R)`. Then cold boxes exist at unbounded couplings, the datum of the time-slice
    fields along the last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`,
    and the last cold couplings tend to infinity. The first-order term is a difference of two
    means, and the second-order term is a difference of two variances. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_curvature_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ a c : ℝ,
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            tiltCurvature G L.carrier.wilsonPlaq a β_f β_c N τ ≤ c) ∧
          2 * ymExpect4D G L.carrier.wilsonPlaq β_c (boxHalf4D N)
                (remHalf G L.carrier.wilsonPlaq a β_f β_c N) -
              ymExpect4D G L.carrier.wilsonPlaq β_c (boxFull4D N)
                (remFull G L.carrier.wilsonPlaq a β_f β_c N) + (1 / 2 : ℝ) * c ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below L M ha hΔ ?_
  intro β_f N _ hN hβ
  obtain ⟨β_c, h1, h2, a, c, hcurv, hmean⟩ := hstep β_f N hN hβ
  exact ⟨β_c, h1, h2, a, c, hcurv, hmean⟩

/-- **The same after any numbers of stapled block steps on the two sides.** Suppose that for
    every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a
    colder coupling `β_c` of `[0, β_f - Δ]`, a coarse side `M'`, two lists of sharpnesses
    `as₀`, `as₁` with `2 ^ |as₀| M' = N` and `2 ^ |as₁| M' = 2 N`, and a number `c` with: the
    curvature of the tilt between Wilson's theory at `β_c` blocked along `as₀` and Wilson's
    theory at `β_f` blocked along `as₁`, both on the side `M'`, is at most `c` on `[0, 1]`, and
    the slope at the first blocked weight plus `c / 2` is at most `131 / 6300`. Then cold boxes
    exist at unbounded couplings, the datum of the time-slice fields along the last cold
    couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings
    tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_blocked_slope_and_curvature_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (M' : ℕ) (_ : NeZero M') (as₀ as₁ : List ℝ) (c : ℝ),
          2 ^ as₀.length * M' = N ∧ 2 ^ as₁.length * M' = 2 * N ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            pairCurvatureAt G
              (blockAlong G L.carrier.continuous_wilsonPlaq as₀
                (wilsonTheory G L.carrier.continuous_wilsonPlaq β_c) M')
              (blockAlong G L.carrier.continuous_wilsonPlaq as₁
                (wilsonTheory G L.carrier.continuous_wilsonPlaq β_f) M') τ ≤ c) ∧
          pairTiltSlopeAt G
              (blockAlong G L.carrier.continuous_wilsonPlaq as₀
                (wilsonTheory G L.carrier.continuous_wilsonPlaq β_c) M')
              (blockAlong G L.carrier.continuous_wilsonPlaq as₁
                (wilsonTheory G L.carrier.continuous_wilsonPlaq β_f) M') 0 +
            (1 / 2 : ℝ) * c ≤ 131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, M', iM', as₀, as₁, c, e0, e1, hc, hbud⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hy' : 0 ≤ β_f := by linarith
    have h := swapDefect4D_blocked_le_of_firstWeight_and_curvature G
      L.carrier.continuous_wilsonPlaq h1 hy' M' as₀ as₁ hc
    rw [e1, e0] at h
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end

end Aperanton.GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D
