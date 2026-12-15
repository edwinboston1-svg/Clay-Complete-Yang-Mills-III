/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedUniform

/-!
# The signed mean per unit volume, and a test of the step by the size of the box

Namespace `Aperanton.SignedWilson`.

## What it proves
* `cost_per_volume_zero`: `(areaCost F n + 1/80) / n⁴ → 0`.
* `uniform_bulk_cancellation`: for every `ε > 0`, for all large `n`, every `y ≥ 4 c` with
  `D y n ≤ 1/80` and every stiffness sequence:
  `|meanMatching F.wilsonPlaq aSeq (T y) y n 0| ≤ ε n⁴`.
* `signed_of_size`: for `y ≥ 4 c` with `D y n ≤ 1/80` and
  `160 stepSize F y (2 (2 n))⁴ perSite d y ≤ y`: `D (T y) (2 n) ≤ 1/80`, and for every stiffness
  sequence and every mesh `k > 0`,
  `D y n + signedSum … n 0 (T y) y k ≤ 1/80 + cost … / (2 k²)`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! What cancels uniformly, and what remains when the normalization is removed. -/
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

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem cost_per_volume_zero :
    Tendsto (fun n : ℕ ↦ (areaCost F n + 1/80) / (n:ℝ)^4) atTop (𝓝 0) := by
  let c := faithfulOneLoopSlope F
  let r := ((d*(d*2):ℕ) : ℝ)
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hi : Tendsto (fun n : ℕ ↦ 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * cut F n) / (n:ℝ)) atTop (𝓝 0) := by
    have h := (((hi.pow 2).const_mul 2).add (hi.const_mul (8*c))).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change Real.sqrt (2 * (1/(n:ℝ))^2 + 8*c*(1/(n:ℝ))) =
      Real.sqrt (2*(1+4*c*n)) / n
    rw [show 2*(1/(n:ℝ))^2+8*c*(1/(n:ℝ)) = 2*(1+4*c*n)/(n:ℝ)^2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hn'.le]
  have h := ((((hi.const_mul 96).add
    (((hs.const_mul (2*(d:ℝ))).add hi).const_mul (4*r))).const_mul 128).add
      ((hi.pow 4).const_mul (1/80:ℝ)))
  simp only [zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    have hpos := perSite_pos d (2*cut F n)
    unfold areaCost
    positivity
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let b := 2*cut F n
  have hb : 0 < b := by change 0 < 2*(1+4*c*n); positivity
  have hl : Real.log (cells d b) ≤ 2*(d:ℝ)*Real.sqrt b + 1 := by
    refine (Real.log_le_self (by positivity : (0:ℝ) ≤ cells d b)).trans ?_
    unfold cells
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hu : perSite d b ≤ 96 + 4*r*(2*(d:ℝ)*Real.sqrt b + 1) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))
  refine (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 128*(n:ℝ)^3)) le_rfl)
    (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
  dsimp only [b]
  exact le_of_eq (by field_simp)

/-- The signed half/full log means have no extensive contribution even when the
coupling varies with n. The conclusion is on the density. -/
theorem uniform_bulk_cancellation (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (y : ℝ), 4 * faithfulOneLoopSlope F ≤ y →
      swapDefect4D G F.wilsonPlaq y n ≤ 1/80 →
      ∀ aSeq : ℕ → ℝ, letI : NeZero n := ⟨hn.ne'⟩
        |meanMatching F.wilsonPlaq aSeq (carrierTwoLoopStep F y) y n 0| ≤ ε*(n:ℝ)^4 := by
  filter_upwards [(cost_per_volume_zero F).eventually (gt_mem_nhds he)] with n h
  intro hn y hy hc aSeq
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he' := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^4)).mp h
  have hnn (b : ℝ) (m : ℕ) : 0 ≤ swapDefect4D G F.wilsonPlaq b m :=
    (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg b m
  apply abs_le.mpr
  constructor
  · have hh := step_range F hy
    unfold stepSize at hh
    have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
    rw [← swapDefect4D_oneStep_sub_eq_meanMatching hs aSeq
      (by linarith : 0 ≤ carrierTwoLoopStep F y) (by linarith : 0 ≤ y) n 0,
      Nat.zero_add, pow_one, pow_zero, one_mul]
    have hp : 0 ≤ areaCost F n :=
      mul_nonneg (by positivity) (perSite_pos _ _).le
    linarith [hnn (carrierTwoLoopStep F y) (2*n)]
  · linarith [uniform_matching F n y hy hc aSeq, hnn y n]

/-- The exact two-loop coupling passes every mesh under this explicit arithmetic
size test. Whether this covers the UV cold boxes is a separate question. -/
theorem signed_of_size (n : ℕ) [NeZero n] (y : ℝ) (hy : 4 * faithfulOneLoopSlope F ≤ y)
    (hc : swapDefect4D G F.wilsonPlaq y n ≤ 1/80)
    (hsize : 160 * stepSize F y * ((2*((2*n : ℕ):ℝ))^4 * perSite d y) ≤ y) :
    let z := carrierTwoLoopStep F y
    swapDefect4D G F.wilsonPlaq z (2*n) ≤ 1/80 ∧
    ∀ (aSeq : ℕ → ℝ) (k : ℕ), 0 < k →
      swapDefect4D G F.wilsonPlaq y n + signedSum F.rep aSeq n 0 z y k ≤
        1/80 + cost F.rep aSeq n 0 z y / (2*(k:ℝ)^2) := by
  intro z
  have hh := step_range F hy
  have hp : 0 < y := by linarith
  have hz : y ≤ z := sub_nonneg.mp hh.1.le
  have h := increment_bound F (2*n) hp le_rfl hz
  have hu : (z-y)/y * ((2*((2*n : ℕ):ℝ))^4 * perSite d y) ≤ 1/160 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    change 160*(z-y)*_ ≤ _ at hsize
    linarith
  have hal := half_drop F y n hc
  have hcold : swapDefect4D G F.wilsonPlaq z (2*n) ≤ 1/80 := by linarith
  exact ⟨hcold, fun aSeq ↦ (cold_iff_moments F.rep aSeq n z y).mp hcold⟩

end
end Aperanton.SignedWilson
