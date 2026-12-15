/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedContact
import Aperanton.WilsonInduction
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# The comparison at the two-loop coupling: what a failure of the step forces

Namespace `Aperanton.SignedWilson`. `D β N = swapDefect4D G F.wilsonPlaq β N` for a faithful
carrier `F`, `c = faithfulOneLoopSlope F`, `T = carrierTwoLoopStep F`, `stepSize F y = T y - y`.

## What it proves
* `step_range`: for `y ≥ 4 c`, `0 < stepSize F y` and `2 stepSize F y < y`.
* `half_drop`: if `D y N ≤ 1/80` then `D y (2 N) ≤ D y N / 2`.
* `fixed_signed_drop`: at a fixed coupling `y` with `D y N ≤ 1/80`, for every mesh `k > 0`,
  `signedSum … N 0 y y k ≤ -D y N / 2 + cost … / (2 k²)`.
* `failure_contact`: for `h > 0`, `2 h < y`, `D y N ≤ 1/80` and `1/80 < D (y + h) (2 N)` there
  is a `t` in `(-2, 1)` such that at `x = y + h t`: `0 < x`, `D x (2 N) < 1/80`,
  `D x (2 N) ≤ (t + 2) (t + 3) / 960`, `h * defectSlope … x (2 N) = (2 t + 5) / 960` and
  `1/480 ≤ h² * defectCurvature … x (2 N)`.
* `twoLoop_signed_or_joint_excess`: for `y ≥ 4 c` and `D y N ≤ 1/80`, either for every mesh
  `k > 0`, `D y N + signedSum … N 0 (T y) y k ≤ 1/80 + cost … / (2 k²)`, or there is such a
  `t`, with the slope and the curvature written through the action of a site and the sum of
  its connected covariances.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Sharp restrictions at one strictly cold point if the two-loop test fails. -/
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

open Aperanton.DefectSlopeLocalShift4D Aperanton.DefectCurvatureSeamCovariance4D

def stepSize (y : ℝ) := carrierTwoLoopStep F y - y

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma step_range {y : ℝ} (hy : 4 * faithfulOneLoopSlope F ≤ y) :
    0 < stepSize F y ∧ 2 * stepSize F y < y := by
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := by unfold c faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  change 4 * c ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd : (51/121:ℝ)*c^2*Real.log 2 / y ≤ c/2 := by
    rw [div_le_iff₀ hy0]
    have h := mul_le_mul_of_nonneg_left hl1 (sq_nonneg c)
    nlinarith [mul_le_mul_of_nonneg_left hy hc.le]
  change 0 < y + c * Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/y - y ∧
    2 * (y + c * Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/y - y) < y
  constructor
  · linarith [show 0 < (51/121:ℝ)*c^2*Real.log 2/y by positivity, mul_pos hc hl]
  · linarith [mul_le_mul_of_nonneg_left hl1 hc.le]

theorem half_drop (y : ℝ) (N : ℕ) (hc : swapDefect4D G F.wilsonPlaq y N ≤ 1/80) :
    swapDefect4D G F.wilsonPlaq y (2*N) ≤ swapDefect4D G F.wilsonPlaq y N / 2 := by
  have hnn : 0 ≤ swapDefect4D G F.wilsonPlaq y N :=
    (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg y N
  refine (swapDefect4D_double_le_sq_of_le_one_sixtieth G F.rep y N (le_trans hc (by norm_num))).trans ?_
  change 40 * (swapDefect4D G F.wilsonPlaq y N)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hc hnn]

/-- At fixed coupling this sign is unconditional on the cold sublevel, at every mesh. -/
theorem fixed_signed_drop (aSeq : ℕ → ℝ) (N : ℕ) [NeZero N] (y : ℝ)
    (hc : swapDefect4D G F.wilsonPlaq y N ≤ 1/80) (k : ℕ) (hk : 0 < k) :
    signedSum F.rep aSeq N 0 y y k ≤
      -swapDefect4D G F.wilsonPlaq y N / 2 + cost F.rep aSeq N 0 y y / (2*(k:ℝ)^2) := by
  have h := signed_error F.rep aSeq N 0 y y k hk
  simp only [Nat.zero_add, pow_zero, pow_one, one_mul] at h
  have hh := half_drop F y N hc
  change swapDefect4D G (charPlaq G F.rep) y (2*N) ≤ swapDefect4D G (charPlaq G F.rep) y N / 2 at hh
  change _ ≤ -swapDefect4D G (charPlaq G F.rep) y N / 2 + _
  linarith [(abs_le.mp h).1]

/-- The comparison uses the actual Wilson defect. Neither a slope estimate nor a
curvature estimate enters as a premise. -/
theorem failure_contact (N : ℕ) (hN : 0 < N) (y h : ℝ) (hh : 0 < h) (hy : 2*h < y)
    (hc : swapDefect4D G F.wilsonPlaq y N ≤ 1/80)
    (hbad : 1/80 < swapDefect4D G F.wilsonPlaq (y+h) (2*N)) :
    ∃ t ∈ Ioo (-2:ℝ) 1,
      let x := y+h*t
      0 < x ∧ swapDefect4D G F.wilsonPlaq x (2*N) < 1/80 ∧
      swapDefect4D G F.wilsonPlaq x (2*N) ≤ (t+2)*(t+3)/960 ∧
      h * defectSlope F.wilsonPlaq x (2*N) = (2*t+5)/960 ∧
      1/480 ≤ h^2 * defectCurvature F.wilsonPlaq x (2*N) := by
  let x (t : ℝ) := y+h*t
  let A (t : ℝ) := swapDefect4D G F.wilsonPlaq (x t) (2*N)
  let p (t : ℝ) := h * defectSlope F.wilsonPlaq (x t) (2*N)
  let q (t : ℝ) := h^2 * defectCurvature F.wilsonPlaq (x t) (2*N)
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hx (t : ℝ) : HasDerivAt x h t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul h).const_add y)
  have hp (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 1) : 0 < x t := by
    unfold x
    linarith [mul_le_mul_of_nonneg_left ht.1 hh.le]
  have hA (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 1) : HasDerivAt A (p t) t := by
    exact ((hasDerivAt_swapDefect4D hs (hp t ht) (Nat.mul_pos two_pos hN)).comp t (hx t)).congr_deriv
      (mul_comm _ _)
  have hP (t : ℝ) (_ : t ∈ Icc (-2:ℝ) 1) : HasDerivAt p (q t) t := by
    refine (((hasDerivAt_defectSlope hs (x t) (2*N)).comp t (hx t)).const_mul h).congr_deriv ?_
    unfold q
    ring
  have ha : 0 ≤ A (-2) := (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg _ _
  have h0 : A 0 ≤ 1/160 := by
    simp only [A, x, mul_zero, add_zero]
    linarith [half_drop F y N hc]
  have h1 : 1/80 < A 1 := by simpa only [A, x, mul_one] using hbad
  obtain ⟨t, ht, hat, hl, he, hq⟩ := contact hA hP ha h0 h1
  exact ⟨t, ht, hp t (Ioo_subset_Icc_self ht), hat, hl, he, hq⟩

/-- The same point must exhibit a positive excess both of the site action and of
the sum of its connected covariances. All factors of volume are explicit. -/
theorem twoLoop_signed_or_joint_excess (N : ℕ) [NeZero N] (y : ℝ)
    (hy : 4 * faithfulOneLoopSlope F ≤ y) (hc : swapDefect4D G F.wilsonPlaq y N ≤ 1/80) :
    let z := carrierTwoLoopStep F y
    let h := stepSize F y
    let V := 16 * ((2*N : ℕ) : ℝ)^4
    (∀ (aSeq : ℕ → ℝ) (k : ℕ), 0 < k →
      swapDefect4D G F.wilsonPlaq y N + signedSum F.rep aSeq N 0 z y k ≤
        1/80 + cost F.rep aSeq N 0 z y / (2*(k:ℝ)^2)) ∨
    ∃ t ∈ Ioo (-2:ℝ) 1,
      let x := y+h*t
      0 < x ∧ swapDefect4D G F.wilsonPlaq x (2*N) < 1/80 ∧
      swapDefect4D G F.wilsonPlaq x (2*N) ≤ (t+2)*(t+3)/960 ∧
      h * (V * localShift F.wilsonPlaq x (2*N)) = (2*t+5)/960 ∧
      1/480 ≤ h^2 * (V * localCovShift G F.wilsonPlaq x (2*N)) := by
  intro z h V
  by_cases hz : swapDefect4D G F.wilsonPlaq z (2*N) ≤ 1/80
  · exact Or.inl fun aSeq ↦ (cold_iff_moments F.rep aSeq N z y).mp hz
  right
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have he : y+h = z := by unfold h stepSize z; ring
  obtain ⟨hh,hh'⟩ := step_range F hy
  obtain ⟨t,ht,hx,ha,hb,hp,hq⟩ :=
    failure_contact F N (NeZero.pos N) y h hh hh' hc (by rw [he]; exact lt_of_not_ge hz)
  rw [defectSlope_eq_localShift hs] at hp
  rw [defectCurvature_eq_localCovShift hs] at hq
  exact ⟨t,ht,hx,ha,hb,hp,hq⟩

end
end Aperanton.SignedWilson
