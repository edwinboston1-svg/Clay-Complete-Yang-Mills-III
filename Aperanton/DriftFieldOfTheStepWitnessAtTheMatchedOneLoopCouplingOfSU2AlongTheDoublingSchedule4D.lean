/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D
import Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# The drift field of the step witness at the matched one-loop coupling of SU(2)

The step witness `ThreeZoneSmallFieldStepWitness` of `BalabanThreeZoneCutoffAndDressedAnnulus4D`
asks of the coarse coupling `β'_eff` the field

    hβ_drift : |β'_eff - (β_eff - faithfulOneLoopShift2 F
                  - ((51 / 121) * (faithfulOneLoopSlope F) ^ 2 * log 2) / β_eff)|
                 ≤ C_rem / β_eff ^ 2 .

`OneLoopCurvatureMatchingOfTheCentredWilsonStep4D` holds, for SU(2), the coupling
`coarseCoupling M a y` of the coarse lattice whose quadratic integral has the curvature of the
blocked fine one at the coupling `y`. This module reads that coupling against the field.

* `faithfulOneLoopSlope_su2F`, `faithfulOneLoopShift2_su2F`: for the carrier `su2F` the slope is
  `11 / (6 π²)` and the shift of one doubling is `su2OneLoopStep`.
* `coarseCoupling_sub_eq`: the difference `coarseCoupling M a y - y` is the same at every
  coupling `y` and every sharpness `a`.
* `drift_field_at_matched_coupling`: the inequality of `hβ_drift` holds at
  `β'_eff = coarseCoupling M a y`, `β_eff = y`, with
  `C_rem = y² · 608522355 / (2 √M) + (51 / 121) c₁² log 2 · y`.
* `coarseCoupling_dyadic_error`: on the sides `2^(j+1) M` the difference from `y - su2OneLoopStep`
  is at most `(608522355 / 2) (3/4)^j`.
* `sq_mul_three_quarters_pow_le`: `j² (3/4)^j ≤ 7` for every `j`.
* `drift_field_along_doubling_schedule`: along a schedule of couplings `y ≤ Y + s j` on the sides
  `2^(j+1) M`, the field without its two-loop term holds with the one constant
  `C_rem = (608522355 / 2) (2 Y² + 14 s²)`.
* `drift_field_along_doubling_schedule_with_two_loop`: the field as typed holds along the
  schedule with `C_rem / y²` replaced by `C_rem / y² + (51 / 121) c₁² log 2 / y`.
-/

set_option autoImplicit false

namespace Aperanton.MatchedDrift

open Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D
open Aperanton.Klitys (su2OneLoopStep)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CompactSimpleGaugeData4D

noncomputable section

/-- The one-loop slope of the carrier `su2F` is `11 / (6 π²)`. -/
theorem faithfulOneLoopSlope_su2F : faithfulOneLoopSlope su2F = 11 / (6 * Real.pi ^ 2) := by
  have hc : su2F.c_R = 4 := killingRatio_su2_eq_kappaFund.1
  unfold faithfulOneLoopSlope
  rw [hc]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The shift of one doubling of the carrier `su2F` is `su2OneLoopStep`. -/
theorem faithfulOneLoopShift2_su2F : faithfulOneLoopShift2 su2F = su2OneLoopStep := by
  rw [Aperanton.Klitys.su2OneLoopStep_eq]
  unfold faithfulOneLoopShift2
  rw [faithfulOneLoopSlope_su2F]
  ring

/-- **The matched coarse coupling is the fine coupling less a number of the side alone.** The
    difference `coarseCoupling M a y - y` is the same at every coupling and every sharpness. -/
theorem coarseCoupling_sub_eq (M : ℕ) (hM : 2 ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (y z : ℝ) : coarseCoupling M a y - y = coarseCoupling M b z - z := by
  have h1 := inverse_error M hM ha y 0
  have h2 := inverse_error M hM hb z 0
  linarith

/-- **The drift field at the matched coupling.** For SU(2), every side `M ≥ 2`, every sharpness
    `a > 0` and every coupling `y > 0`, the inequality of the field `hβ_drift` of the step
    witness holds at `β'_eff = coarseCoupling M a y`, `β_eff = y`, with the constant
    `C_rem = y² · 608522355 / (2 √M) + (51 / 121) c₁² log 2 · y`. -/
theorem drift_field_at_matched_coupling (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) {y : ℝ}
    (hy : 0 < y) :
    |coarseCoupling M a y - (y - faithfulOneLoopShift2 su2F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / y)| ≤
      (y ^ 2 * (608522355 / (2 * Real.sqrt M)) +
        (51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2 * y) / y ^ 2 := by
  have h := downward_one_loop M hM ha y
  rw [faithfulOneLoopShift2_su2F]
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = (51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 608522355 / (2 * Real.sqrt M) := ⟨_, rfl⟩
  have htl : 0 ≤ T := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hT]
    positivity
  rw [← hT, ← hE]
  rw [← hE] at h
  have hsplit : coarseCoupling M a y - (y - su2OneLoopStep - T / y) =
      (coarseCoupling M a y - y + su2OneLoopStep) + T / y := by ring
  have hrhs : (y ^ 2 * E + T * y) / y ^ 2 = E + T / y := by
    field_simp
  rw [hsplit, hrhs]
  calc |coarseCoupling M a y - y + su2OneLoopStep + T / y|
      ≤ |coarseCoupling M a y - y + su2OneLoopStep| + |T / y| := abs_add_le _ _
    _ ≤ E + T / y := by
        rw [abs_of_nonneg (div_nonneg htl hy.le)]
        exact add_le_add h le_rfl

/-- **The matched coupling on the doubled sides.** On the sides `2^(j+1) M`, `M ≥ 1`, the matched
    coarse coupling differs from `y - su2OneLoopStep` by at most `(608522355 / 2) (3/4)^j`. -/
theorem coarseCoupling_dyadic_error (M : ℕ) (hM : 1 ≤ M) (j : ℕ) {a : ℝ} (ha : 0 < a)
    (y : ℝ) :
    |coarseCoupling (2 ^ (j + 1) * M) a y - y + su2OneLoopStep| ≤
      608522355 / 2 * (3 / 4 : ℝ) ^ j := by
  have he : 2 ≤ 2 ^ (j + 1) * M := by
    have h : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using Nat.mul_le_mul h hM
  rw [inverse_error _ he ha y y, abs_neg]
  exact dyadic_error M hM j y

/-- `j² (3/4)^j ≤ 7` for every `j`. -/
theorem sq_mul_three_quarters_pow_le (j : ℕ) : (j : ℝ) ^ 2 * (3 / 4 : ℝ) ^ j ≤ 7 := by
  rcases Nat.lt_or_ge j 7 with hj | hj
  · interval_cases j <;> norm_num
  · induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
        have hpos : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
        have hq : ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4) ≤ (k : ℝ) ^ 2 := by
          push_cast
          nlinarith [mul_nonneg (sub_nonneg.mpr hk7) (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)]
        calc ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k + 1)
            = (((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4)) * (3 / 4 : ℝ) ^ k := by
              rw [pow_succ]
              ring
          _ ≤ (k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hq hpos
          _ ≤ 7 := ih

/-- **The drift field along the doubling schedule, at one-loop strength, with one constant.**
    For SU(2), a base side `M ≥ 1`, every `j`, every sharpness and every coupling `y > 0` with
    `y ≤ Y + s j`: on the side `2^(j+1) M` the matched coarse coupling differs from
    `y - faithfulOneLoopShift2 su2F` by at most `C_rem / y²` with
    `C_rem = (608522355 / 2) (2 Y² + 14 s²)`, the same at every `j`. -/
theorem drift_field_along_doubling_schedule (M : ℕ) (hM : 1 ≤ M) (j : ℕ) {a : ℝ} (ha : 0 < a)
    {Y s y : ℝ} (hy : 0 < y) (hys : y ≤ Y + s * j) :
    |coarseCoupling (2 ^ (j + 1) * M) a y - (y - faithfulOneLoopShift2 su2F)| ≤
      (608522355 / 2 * (2 * Y ^ 2 + 14 * s ^ 2)) / y ^ 2 := by
  have h := coarseCoupling_dyadic_error M hM j ha y
  rw [faithfulOneLoopShift2_su2F,
    show coarseCoupling (2 ^ (j + 1) * M) a y - (y - su2OneLoopStep) =
      coarseCoupling (2 ^ (j + 1) * M) a y - y + su2OneLoopStep by ring]
  refine h.trans ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < y ^ 2)]
  have hp : 0 ≤ (3 / 4 : ℝ) ^ j := by positivity
  have hp1 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h7 := sq_mul_three_quarters_pow_le j
  have hy2 : y ^ 2 ≤ 2 * Y ^ 2 + 2 * s ^ 2 * (j : ℝ) ^ 2 := by
    have hsq : y ^ 2 ≤ (Y + s * j) ^ 2 := pow_le_pow_left₀ hy.le hys 2
    nlinarith [sq_nonneg (Y - s * j)]
  have hmain : (3 / 4 : ℝ) ^ j * y ^ 2 ≤ 2 * Y ^ 2 + 14 * s ^ 2 := by
    have hY2 : 0 ≤ 2 * Y ^ 2 := by positivity
    have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
    calc (3 / 4 : ℝ) ^ j * y ^ 2
        ≤ (3 / 4 : ℝ) ^ j * (2 * Y ^ 2 + 2 * s ^ 2 * (j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hy2 hp
      _ = 2 * Y ^ 2 * (3 / 4 : ℝ) ^ j + 2 * s ^ 2 * ((j : ℝ) ^ 2 * (3 / 4 : ℝ) ^ j) := by ring
      _ ≤ 2 * Y ^ 2 * 1 + 2 * s ^ 2 * 7 :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hY2) (mul_le_mul_of_nonneg_left h7 hs2)
      _ = 2 * Y ^ 2 + 14 * s ^ 2 := by ring
  calc 608522355 / 2 * (3 / 4 : ℝ) ^ j * y ^ 2
      = 608522355 / 2 * ((3 / 4 : ℝ) ^ j * y ^ 2) := by ring
    _ ≤ 608522355 / 2 * (2 * Y ^ 2 + 14 * s ^ 2) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)

/-- **The drift field as typed, along the doubling schedule.** Under the hypotheses of
    `drift_field_along_doubling_schedule`, the left side of the field `hβ_drift`, with its
    two-loop term, is at most `C_rem / y² + (51 / 121) c₁² log 2 / y`. -/
theorem drift_field_along_doubling_schedule_with_two_loop (M : ℕ) (hM : 1 ≤ M) (j : ℕ)
    {a : ℝ} (ha : 0 < a) {Y s y : ℝ} (hy : 0 < y) (hys : y ≤ Y + s * j) :
    |coarseCoupling (2 ^ (j + 1) * M) a y - (y - faithfulOneLoopShift2 su2F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / y)| ≤
      (608522355 / 2 * (2 * Y ^ 2 + 14 * s ^ 2)) / y ^ 2 +
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / y := by
  have h := drift_field_along_doubling_schedule M hM j ha hy hys
  have htl : 0 ≤ (51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hsplit : coarseCoupling (2 ^ (j + 1) * M) a y - (y - faithfulOneLoopShift2 su2F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / y) =
      (coarseCoupling (2 ^ (j + 1) * M) a y - (y - faithfulOneLoopShift2 su2F)) +
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / y := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg htl hy.le)]
  exact add_le_add h le_rfl

end

end Aperanton.MatchedDrift
