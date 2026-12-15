/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Cold boxes at unbounded couplings from the continuation of the comparison to complex couplings

The comparison of a box is a real analytic function of the coupling. This module proves that
cold boxes at unbounded couplings follow from one statement with no rate in it: on every
bounded range of couplings, the comparison of the doubled side continues from the real line
to a complex disc of one radius about a coupling at which the side is cold on the radius to
the left, and its modulus on that disc is at most one constant.

## The argument

* The two-constants theorem on a slit disc (CC3): a function analytic in the open disc of
  radius `R` about a real `β₀`, continuous on the closed disc, of modulus at most `M₁` there
  and at most `m` on the real radius `[β₀ - R, β₀]`, has modulus at most
  `m ^ (1 - s) * M₁ ^ s` at the real point `β₀ + R * tan (τ / 2) ^ 2`, `s = τ / (π / 2)`,
  for `0 ≤ τ ≤ π / 2`. The map `ζ ↦ β₀ + R * tan (ζ / 2) ^ 2` (CC2) sends the strip
  `0 ≤ Re ζ ≤ π / 2` into the closed disc, the line `Re ζ = 0` into the radius
  `[β₀ - R, β₀]`, the open strip into the open disc, and the real `τ` to the point; the bound
  is Hadamard's theorem of the three lines on the strip.
* One doubling (CC5): if the side `M` is cold on `[β₀ - R, β₀]`, the doubling law gives the
  comparison of the side `2 * M` at most `17 / 1600` there; with the continuation on the disc
  the side `2 * M` is cold on `[β₀ + g - R, β₀ + g]`, where the gain
  `g = R * tan (π / 4 * (3 / (1600 * M₁))) ^ 2` is positive and depends on `R` and `M₁`
  alone. The weighted inequality of the means,
  `m ^ (1 - s) * M₁ ^ s ≤ (1 - s) * m + s * M₁`, gives `17 / 1600 + 3 / 1600 = 1 / 80`.
* The chain (CC6): from one side cold on a segment, the sides `2 ^ k * N₀` are cold on
  segments that move by the gain at each doubling, so they pass every bound.

## The statements

* `ContinuesWithBoundedModulus A N₀ β₁ R₀`: for every bound `B` there are a radius
  `0 < R ≤ R₀` and a constant `M₁ ≥ 1` such that, at every `k` and every `β₀` in `[β₁, B]`
  with the side `2 ^ k * N₀` cold on `[β₀ - R, β₀]`, the comparison of the side
  `2 ^ (k + 1) * N₀` on `[β₀ - R, β₀ + R]` is the restriction of a function that is analytic
  in the open disc of radius `R` about `β₀`, continuous on the closed disc, and of modulus
  at most `M₁` there.
* **CC6** `unboundedCold_of_continuation`: for a comparison with the sign and the doubling
  law (`InterfaceICrit`), one side cold on `[β₁ - R₀, β₁]` and
  `ContinuesWithBoundedModulus` give cold boxes at unbounded couplings.
* **CC7** `unboundedCold_of_complex_continuation_of_the_comparison`: the same for the
  comparison of a compact connected simple Lie group, whose sign and doubling law are
  theorems of the library.
* **CC8** `su2_unboundedCold_of_continuation`: for SU(2) the window of the library
  (`su2_cold_window_le_241`: from some side on every box is cold on `[0, 241 / 2000]`) is
  the first cold segment, so the continuation with bounded modulus from
  `β₁ = R₀ = 241 / 2000`, at one base side beyond every given side, gives cold boxes at
  unbounded couplings with no hypothesis on a first cold box.

With `R₀ ≤ β₁` every disc of the statement has its real diameter in the nonnegative
couplings, where the comparison `2 log Z_half - log Z_full` is real analytic; the two
partition functions are entire functions of the coupling, and the comparison continues to
a disc exactly when neither vanishes there.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingContinuation

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold

/-! ## CC1. The tangent on the strip of half width `π / 4` -/

/-- **CC1.** `|cos w| ^ 2 - |sin w| ^ 2 = cos (2 * Re w)`. -/
theorem normSq_cos_sub_normSq_sin (w : ℂ) :
    Complex.normSq (Complex.cos w) - Complex.normSq (Complex.sin w) = Real.cos (2 * w.re) := by
  have h1 : Complex.cos w * (starRingEnd ℂ) (Complex.cos w) -
      Complex.sin w * (starRingEnd ℂ) (Complex.sin w) =
      Complex.cos (w + (starRingEnd ℂ) w) := by
    rw [Complex.cos_add, Complex.cos_conj, Complex.sin_conj]
  rw [Complex.mul_conj, Complex.mul_conj, Complex.add_conj, ← Complex.ofReal_cos] at h1
  exact_mod_cast h1

/-- **CC1.** On `|Re w| ≤ π / 4` the sine is at most the cosine in modulus. -/
theorem normSq_sin_le_normSq_cos {w : ℂ} (h : |w.re| ≤ Real.pi / 4) :
    Complex.normSq (Complex.sin w) ≤ Complex.normSq (Complex.cos w) := by
  have h1 := normSq_cos_sub_normSq_sin w
  obtain ⟨ha, hb⟩ := abs_le.mp h
  have h2 : 0 ≤ Real.cos (2 * w.re) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

/-- **CC1.** On `|Re w| < π / 4` the sine is below the cosine in modulus. -/
theorem normSq_sin_lt_normSq_cos {w : ℂ} (h : |w.re| < Real.pi / 4) :
    Complex.normSq (Complex.sin w) < Complex.normSq (Complex.cos w) := by
  have h1 := normSq_cos_sub_normSq_sin w
  obtain ⟨ha, hb⟩ := abs_lt.mp h
  have h2 : 0 < Real.cos (2 * w.re) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith

/-- **CC1.** On `|Re w| ≤ π / 4` the cosine does not vanish. -/
theorem cos_ne_zero_of_abs_re_le {w : ℂ} (h : |w.re| ≤ Real.pi / 4) : Complex.cos w ≠ 0 := by
  intro hc
  have h1 := normSq_sin_le_normSq_cos h
  rw [hc, map_zero] at h1
  have hs : Complex.sin w = 0 :=
    Complex.normSq_eq_zero.mp (le_antisymm h1 (Complex.normSq_nonneg _))
  have h2 := Complex.sin_sq_add_cos_sq w
  rw [hs, hc] at h2
  norm_num at h2

/-- **CC1.** On `|Re w| ≤ π / 4` the tangent has modulus at most `1`. -/
theorem norm_tan_le_one {w : ℂ} (h : |w.re| ≤ Real.pi / 4) : ‖Complex.tan w‖ ≤ 1 := by
  have hc := cos_ne_zero_of_abs_re_le h
  have h1 := normSq_sin_le_normSq_cos h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖Complex.sin w‖ ≤ ‖Complex.cos w‖ := by
    by_contra hlt
    have h3 := mul_self_lt_mul_self (norm_nonneg (Complex.cos w)) (not_le.mp hlt)
    nlinarith
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hc)).mpr h2

/-- **CC1.** On `|Re w| < π / 4` the tangent has modulus below `1`. -/
theorem norm_tan_lt_one {w : ℂ} (h : |w.re| < Real.pi / 4) : ‖Complex.tan w‖ < 1 := by
  have hc := cos_ne_zero_of_abs_re_le h.le
  have h1 := normSq_sin_lt_normSq_cos h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖Complex.sin w‖ < ‖Complex.cos w‖ := by
    by_contra hge
    have h3 := mul_self_le_mul_self (norm_nonneg (Complex.cos w)) (not_lt.mp hge)
    nlinarith
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hc)).mpr h2

/-! ## CC2. The map of the strip onto the slit disc -/

/-- **CC2.** The map `ζ ↦ β₀ + R * tan (ζ / 2) ^ 2`. -/
noncomputable def slitMap (β₀ R : ℝ) (ζ : ℂ) : ℂ :=
  (β₀ : ℂ) + (R : ℂ) * Complex.tan (ζ / 2) ^ 2

/-- **CC2.** The real part of half of a complex number. -/
theorem half_re (ζ : ℂ) : (ζ / 2).re = ζ.re / 2 := by
  have h : ζ / 2 = ζ * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **CC2.** The imaginary part of half of a complex number. -/
theorem half_im (ζ : ℂ) : (ζ / 2).im = ζ.im / 2 := by
  have h : ζ / 2 = ζ * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **CC2.** The map less its centre. -/
theorem slitMap_sub (β₀ R : ℝ) (ζ : ℂ) :
    slitMap β₀ R ζ - (β₀ : ℂ) = (R : ℂ) * Complex.tan (ζ / 2) ^ 2 := by
  unfold slitMap
  ring

/-- **CC2.** The closed strip `0 ≤ Re ζ ≤ π / 2` goes into the closed disc. -/
theorem slitMap_mem_closedBall {β₀ R : ℝ} (hR : 0 ≤ R) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ Real.pi / 2) :
    slitMap β₀ R ζ ∈ Metric.closedBall (β₀ : ℂ) R := by
  have habs : |(ζ / 2).re| ≤ Real.pi / 4 := by
    rw [half_re, abs_le]
    constructor <;> linarith [Real.pi_pos]
  have ht := norm_tan_le_one habs
  rw [Metric.mem_closedBall, dist_eq_norm, slitMap_sub, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hR]
  have h2 : ‖Complex.tan (ζ / 2)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (Complex.tan (ζ / 2))]
  nlinarith [mul_nonneg hR (sub_nonneg.mpr h2)]

/-- **CC2.** The open strip `0 < Re ζ < π / 2` goes into the open disc. -/
theorem slitMap_mem_ball {β₀ R : ℝ} (hR : 0 < R) {ζ : ℂ}
    (h0 : 0 < ζ.re) (h1 : ζ.re < Real.pi / 2) :
    slitMap β₀ R ζ ∈ Metric.ball (β₀ : ℂ) R := by
  have habs : |(ζ / 2).re| < Real.pi / 4 := by
    rw [half_re, abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have ht := norm_tan_lt_one habs
  rw [Metric.mem_ball, dist_eq_norm, slitMap_sub, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
  have h2 : ‖Complex.tan (ζ / 2)‖ ^ 2 < 1 := by
    nlinarith [mul_nonneg (norm_nonneg (Complex.tan (ζ / 2))) (sub_nonneg.mpr ht.le)]
  nlinarith [mul_pos hR (sub_pos.mpr h2)]

/-- **CC2.** The map is differentiable where the cosine of half the argument is not `0`. -/
theorem slitMap_differentiableAt (β₀ R : ℝ) {ζ : ℂ} (hc : Complex.cos (ζ / 2) ≠ 0) :
    DifferentiableAt ℂ (slitMap β₀ R) ζ := by
  have h0 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ / 2) ζ :=
    differentiableAt_id.div_const (2 : ℂ)
  have h1 : DifferentiableAt ℂ (Complex.tan ∘ fun ζ : ℂ ↦ ζ / 2) ζ :=
    DifferentiableAt.comp ζ (Complex.differentiableAt_tan.mpr hc) h0
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ Complex.tan (ζ / 2)) ζ := h1
  exact ((h2.pow 2).const_mul (R : ℂ)).const_add (β₀ : ℂ)

/-- **CC2.** On the line `Re ζ = 0` the map takes real values in the radius to the left. -/
theorem slitMap_of_re_eq_zero (β₀ R : ℝ) {ζ : ℂ} (h : ζ.re = 0) :
    slitMap β₀ R ζ = ((β₀ - R * Real.tanh (ζ.im / 2) ^ 2 : ℝ) : ℂ) := by
  have hζ : ζ / 2 = ((ζ.im / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [half_re, h]
      simp
    · rw [half_im]
      simp
  unfold slitMap
  rw [hζ, Complex.tan_mul_I, ← Complex.ofReal_tanh, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- **CC2.** At a real `τ` the map takes the real value `β₀ + R * tan (τ / 2) ^ 2`. -/
theorem slitMap_ofReal (β₀ R τ : ℝ) :
    slitMap β₀ R (τ : ℂ) = ((β₀ + R * Real.tan (τ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold slitMap
  push_cast
  ring

/-! ## CC3. The two constants on the slit disc -/

/-- **CC3.** THE TWO CONSTANTS ON THE SLIT DISC. A function analytic in the open disc of
    radius `R` about a real `β₀`, continuous on the closed disc, of modulus at most `M₁` on
    the closed disc and at most `m` on the real radius `[β₀ - R, β₀]`, has modulus at most
    `m ^ (1 - s) * M₁ ^ s` at the real point `β₀ + R * tan (τ / 2) ^ 2`, where
    `s = τ / (π / 2)` and `0 ≤ τ ≤ π / 2`. -/
theorem norm_le_of_slitDisc {F : ℂ → ℂ} {β₀ R m M₁ : ℝ} (hR : 0 < R)
    (hF : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R))
    (hM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁)
    (hm : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → ‖F (x : ℂ)‖ ≤ m)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ Real.pi / 2) :
    ‖F ((β₀ + R * Real.tan (τ / 2) ^ 2 : ℝ) : ℂ)‖ ≤
      m ^ (1 - τ / (Real.pi / 2)) * M₁ ^ (τ / (Real.pi / 2)) := by
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  have hcosC : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ Real.pi / 2 → Complex.cos (ζ / 2) ≠ 0 := by
    intro ζ h0 h1
    apply cos_ne_zero_of_abs_re_le
    rw [half_re, abs_le]
    constructor <;> linarith [Real.pi_pos]
  have hmapsC : ∀ ζ : ℂ, ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) →
      slitMap β₀ R ζ ∈ Metric.closedBall (β₀ : ℂ) R := by
    intro ζ hζ
    have hζ' : 0 ≤ ζ.re ∧ ζ.re ≤ Real.pi / 2 := hζ
    exact slitMap_mem_closedBall hR.le hζ'.1 hζ'.2
  have hmapsO : Set.MapsTo (slitMap β₀ R)
      (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) (Metric.ball (β₀ : ℂ) R) := by
    intro ζ hζ
    have hζ' : 0 < ζ.re ∧ ζ.re < Real.pi / 2 := hζ
    exact slitMap_mem_ball hR hζ'.1 hζ'.2
  have hcls : closure (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) =
      Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) := by
    rw [Complex.HadamardThreeLines.verticalStrip, Complex.closure_preimage_re,
      closure_Ioo hpi.ne, Complex.HadamardThreeLines.verticalClosedStrip]
  have hφd : DiffContOnCl ℂ (slitMap β₀ R)
      (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) := by
    refine ⟨fun ζ hζ ↦ ?_, ?_⟩
    · have hζ' : 0 < ζ.re ∧ ζ.re < Real.pi / 2 := hζ
      exact (slitMap_differentiableAt β₀ R
        (hcosC ζ hζ'.1.le hζ'.2.le)).differentiableWithinAt
    · rw [hcls]
      intro ζ hζ
      have hζ' : 0 ≤ ζ.re ∧ ζ.re ≤ Real.pi / 2 := hζ
      exact (slitMap_differentiableAt β₀ R
        (hcosC ζ hζ'.1 hζ'.2)).continuousAt.continuousWithinAt
  have hK : DiffContOnCl ℂ (F ∘ slitMap β₀ R)
      (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) := hF.comp hφd hmapsO
  have hB : BddAbove ((norm ∘ (F ∘ slitMap β₀ R)) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) := by
    refine ⟨M₁, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hM _ (hmapsC ζ hζ)
  have ha : ∀ ζ ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖(F ∘ slitMap β₀ R) ζ‖ ≤ m := by
    intro ζ hζ
    have hre : ζ.re = 0 := hζ
    rw [Function.comp_apply, slitMap_of_re_eq_zero β₀ R hre]
    have ht1 := Real.tanh_lt_one (ζ.im / 2)
    have ht2 := Real.neg_one_lt_tanh (ζ.im / 2)
    have ht3 : Real.tanh (ζ.im / 2) ^ 2 ≤ 1 := by nlinarith
    apply hm
    · nlinarith [mul_nonneg hR.le (sub_nonneg.mpr ht3)]
    · nlinarith [mul_nonneg hR.le (sq_nonneg (Real.tanh (ζ.im / 2)))]
  have hb : ∀ ζ ∈ Complex.re ⁻¹' {Real.pi / 2}, ‖(F ∘ slitMap β₀ R) ζ‖ ≤ M₁ := by
    intro ζ hζ
    have hre : ζ.re = Real.pi / 2 := hζ
    exact hM _ (slitMap_mem_closedBall hR.le (by rw [hre]; exact hpi.le) hre.le)
  have hz : (τ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) := by
    have h : 0 ≤ (τ : ℂ).re ∧ (τ : ℂ).re ≤ Real.pi / 2 := by
      rw [Complex.ofReal_re]
      exact ⟨hτ0, hτ⟩
    exact h
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F ∘ slitMap β₀ R) hpi hz hK hB ha hb
  rw [Complex.ofReal_re, sub_zero, sub_zero, Function.comp_apply, slitMap_ofReal] at key
  exact key

/-! ## CC4. The gain -/

/-- **CC4.** The angle of the gain. -/
noncomputable def gainAngle (M₁ : ℝ) : ℝ := Real.pi / 4 * (3 / (1600 * M₁))

/-- **CC4.** The gain of one doubling: a function of the radius and of the constant alone. -/
noncomputable def gain (R M₁ : ℝ) : ℝ := R * Real.tan (gainAngle M₁) ^ 2

/-- **CC4.** The angle of the gain is positive. -/
theorem gainAngle_pos {M₁ : ℝ} (hM₁ : 1 ≤ M₁) : 0 < gainAngle M₁ := by
  have hM : 0 < M₁ := by linarith
  have hpi := Real.pi_pos
  unfold gainAngle
  positivity

/-- **CC4.** The angle of the gain is below `π / 4`. -/
theorem gainAngle_lt {M₁ : ℝ} (hM₁ : 1 ≤ M₁) : gainAngle M₁ < Real.pi / 4 := by
  have hM : 0 < M₁ := by linarith
  have h1 : 3 / (1600 * M₁) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hpi : 0 < Real.pi / 4 := by positivity
  unfold gainAngle
  nlinarith [mul_pos hpi (sub_pos.mpr h1)]

/-- **CC4.** The tangent of the angle of the gain is positive. -/
theorem tan_gainAngle_pos {M₁ : ℝ} (hM₁ : 1 ≤ M₁) : 0 < Real.tan (gainAngle M₁) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (gainAngle_pos hM₁)
    (by linarith [gainAngle_lt hM₁, Real.pi_pos])

/-- **CC4.** The tangent of the angle of the gain is below `1`. -/
theorem tan_gainAngle_lt_one {M₁ : ℝ} (hM₁ : 1 ≤ M₁) : Real.tan (gainAngle M₁) < 1 := by
  have h1 := gainAngle_pos hM₁
  have h2 := gainAngle_lt hM₁
  have h3 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) < gainAngle M₁)
    (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2) h2
  rwa [Real.tan_pi_div_four] at h3

/-- **CC4.** The gain is positive. -/
theorem gain_pos {R M₁ : ℝ} (hR : 0 < R) (hM₁ : 1 ≤ M₁) : 0 < gain R M₁ := by
  have h := tan_gainAngle_pos hM₁
  unfold gain
  positivity

/-- **CC4.** The gain is at most the radius. -/
theorem gain_le {R M₁ : ℝ} (hR : 0 < R) (hM₁ : 1 ≤ M₁) : gain R M₁ ≤ R := by
  have h0 := tan_gainAngle_pos hM₁
  have h1 := tan_gainAngle_lt_one hM₁
  have h2 : Real.tan (gainAngle M₁) ^ 2 ≤ 1 := by nlinarith
  unfold gain
  nlinarith [mul_nonneg hR.le (sub_nonneg.mpr h2)]

/-! ## CC5. One doubling -/

/-- **CC5.** ONE DOUBLING. For a comparison with the sign and the doubling law: if the side
    `M` is cold on `[β₀ - R, β₀]`, and the comparison of the side `2 * M` on
    `[β₀ - R, β₀ + R]` is the restriction of a function analytic in the open disc of radius
    `R` about `β₀`, continuous on the closed disc and of modulus at most `M₁ ≥ 1` there, then
    the side `2 * M` is cold on `[β₀ + gain R M₁ - R, β₀ + gain R M₁]`. -/
theorem cold_on_shifted_segment {A : ℝ → ℕ → ℝ} (hI : InterfaceICrit A) {M : ℕ}
    {β₀ R M₁ : ℝ} (hR : 0 < R) (hM₁ : 1 ≤ M₁)
    (hcold : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → A x M ≤ 1 / 80)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R))
    (hFM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁)
    (hFA : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ + R → F (x : ℂ) = ((A x (2 * M) : ℝ) : ℂ))
    (x : ℝ) (hx1 : β₀ + gain R M₁ - R ≤ x) (hx2 : x ≤ β₀ + gain R M₁) :
    A x (2 * M) ≤ 1 / 80 := by
  have hM0 : 0 < M₁ := by linarith
  have hθ0 := gainAngle_pos hM₁
  have hθ1 := gainAngle_lt hM₁
  have htan0 := (tan_gainAngle_pos hM₁).le
  have hg0 := (gain_pos hR hM₁).le
  have hgR := gain_le hR hM₁
  have hleft : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → A y (2 * M) ≤ 17 / 1600 := by
    intro y hy1 hy2
    have h1 := hcold y hy1 hy2
    have h2 := hI.hdoub y M h1
    have h3 := hI.hA_nonneg y M
    have h4 : A y M ^ 2 ≤ 1 / 6400 := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr h1)]
    linarith
  rcases le_or_gt x β₀ with hxle | hxgt
  · have h := hleft x (by linarith) hxle
    linarith
  · have hδ0 : 0 < x - β₀ := by linarith
    have hδg : x - β₀ ≤ gain R M₁ := by linarith
    have hsq0 : 0 ≤ Real.sqrt ((x - β₀) / R) := Real.sqrt_nonneg _
    have ha0 : 0 ≤ Real.arctan (Real.sqrt ((x - β₀) / R)) := Real.arctan_nonneg.mpr hsq0
    have hale : Real.arctan (Real.sqrt ((x - β₀) / R)) ≤ gainAngle M₁ := by
      have h2 : (x - β₀) / R ≤ Real.tan (gainAngle M₁) ^ 2 := by
        rw [div_le_iff₀ hR]
        unfold gain at hδg
        linarith
      have h1 : Real.sqrt ((x - β₀) / R) ≤ Real.tan (gainAngle M₁) := by
        calc Real.sqrt ((x - β₀) / R) ≤ Real.sqrt (Real.tan (gainAngle M₁) ^ 2) :=
              Real.sqrt_le_sqrt h2
          _ = Real.tan (gainAngle M₁) := Real.sqrt_sq htan0
      have h3 := Real.arctan_le_arctan_iff.mpr h1
      rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h3
    have htana : Real.tan (Real.arctan (Real.sqrt ((x - β₀) / R))) =
        Real.sqrt ((x - β₀) / R) := Real.tan_arctan _
    have hpt : β₀ + R * Real.tan (2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / 2) ^ 2 = x := by
      have h2a : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / 2 =
          Real.arctan (Real.sqrt ((x - β₀) / R)) := by ring
      rw [h2a, htana, Real.sq_sqrt (div_nonneg hδ0.le hR.le)]
      have h5 : R * ((x - β₀) / R) = x - β₀ := by field_simp
      linarith
    have hτ0 : 0 ≤ 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) := by linarith
    have hτle : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) ≤ Real.pi / 2 := by linarith
    have hm : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → ‖F (y : ℂ)‖ ≤ 17 / 1600 := by
      intro y hy1 hy2
      rw [hFA y hy1 (by linarith), Complex.norm_real,
        Real.norm_of_nonneg (hI.hA_nonneg y (2 * M))]
      exact hleft y hy1 hy2
    have key := norm_le_of_slitDisc hR hF hFM hm hτ0 hτle
    rw [hpt, hFA x (by linarith) (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (hI.hA_nonneg x (2 * M))] at key
    have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
    have hs0 : 0 ≤ 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) :=
      div_nonneg hτ0 hpi.le
    have hsle : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) ≤
        3 / (1600 * M₁) := by
      rw [div_le_iff₀ hpi]
      unfold gainAngle at hale
      linarith
    have h31 : 3 / (1600 * M₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (sub_nonneg.mpr (hsle.trans h31)) hs0 (by norm_num : (0 : ℝ) ≤ 17 / 1600) hM0.le
      (by ring : 1 - 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) +
        2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) = 1)
    have hsM : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) * M₁ ≤
        3 / 1600 := by
      calc 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) * M₁
          ≤ 3 / (1600 * M₁) * M₁ := mul_le_mul_of_nonneg_right hsle hM0.le
        _ = 3 / 1600 := by field_simp
    nlinarith

/-! ## CC6, CC7. The chain and cold boxes at unbounded couplings -/

/-- **CC6.** THE CONTINUATION WITH BOUNDED MODULUS. For every bound `B` there are a radius
    `0 < R ≤ R₀` and a constant `M₁ ≥ 1` such that, at every `k` and every `β₀` in `[β₁, B]`
    with the side `2 ^ k * N₀` cold on `[β₀ - R, β₀]`, the comparison of the side
    `2 ^ (k + 1) * N₀` on `[β₀ - R, β₀ + R]` is the restriction of a function that is
    analytic in the open disc of radius `R` about `β₀`, continuous on the closed disc, and of
    modulus at most `M₁` there. No rate, no slope and no value of a gain is asked. -/
def ContinuesWithBoundedModulus (A : ℝ → ℕ → ℝ) (N₀ : ℕ) (β₁ R₀ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ R M₁ : ℝ, 0 < R ∧ R ≤ R₀ ∧ 1 ≤ M₁ ∧
    ∀ (k : ℕ) (β₀ : ℝ), β₁ ≤ β₀ → β₀ ≤ B →
      (∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → A x (2 ^ k * N₀) ≤ 1 / 80) →
      ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R) ∧
        (∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁) ∧
        ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ + R →
          F (x : ℂ) = ((A x (2 ^ (k + 1) * N₀) : ℝ) : ℂ)

/-- **CC6.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE CONTINUATION. For a comparison with
    the sign and the doubling law, one side `N₀` cold on `[β₁ - R₀, β₁]` and the continuation
    with bounded modulus give cold boxes at unbounded couplings: the sides `2 ^ k * N₀` are
    cold on segments of one length that move by one positive gain at each doubling. -/
theorem unboundedCold_of_continuation {A : ℝ → ℕ → ℝ} (hI : InterfaceICrit A) {N₀ : ℕ}
    (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → A x N₀ ≤ 1 / 80)
    (hcont : ContinuesWithBoundedModulus A N₀ β₁ R₀) : UnboundedCold A := by
  intro B
  obtain ⟨R, M₁, hR, hRR₀, hM₁, hF⟩ := hcont (max B β₁)
  have hδpos : 0 < gain R M₁ := gain_pos hR hM₁
  have hchain : ∀ j : ℕ, β₁ + (j : ℝ) * gain R M₁ ≤ max B β₁ + gain R M₁ →
      ∀ x : ℝ, β₁ + (j : ℝ) * gain R M₁ - R ≤ x → x ≤ β₁ + (j : ℝ) * gain R M₁ →
        A x (2 ^ j * N₀) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _ x hx1 hx2
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx1 hx2
      simp only [pow_zero, one_mul]
      exact hanchor x (by linarith) hx2
    | succ j ih =>
      intro hj x hx1 hx2
      have hcast : ((j + 1 : ℕ) : ℝ) * gain R M₁ = (j : ℝ) * gain R M₁ + gain R M₁ := by
        push_cast
        ring
      rw [hcast] at hj hx1 hx2
      have hj' : β₁ + (j : ℝ) * gain R M₁ ≤ max B β₁ + gain R M₁ := by linarith
      have hc : β₁ + (j : ℝ) * gain R M₁ ≤ max B β₁ := by linarith
      have hb1 : β₁ ≤ β₁ + (j : ℝ) * gain R M₁ := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδpos.le
        linarith
      obtain ⟨F, hFd, hFM, hFA⟩ := hF j (β₁ + (j : ℝ) * gain R M₁) hb1 hc (ih hj')
      have hpow : 2 ^ (j + 1) * N₀ = 2 * (2 ^ j * N₀) := by ring
      rw [hpow] at hFA ⊢
      exact cold_on_shifted_segment hI hR hM₁ (ih hj') hFd hFM hFA x (by linarith)
        (by linarith)
  have ha0 : 0 ≤ (max B β₁ - β₁) / gain R M₁ :=
    div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hδpos.le
  have hj1 : max B β₁ ≤ β₁ + (⌈(max B β₁ - β₁) / gain R M₁⌉₊ : ℝ) * gain R M₁ := by
    have h := Nat.le_ceil ((max B β₁ - β₁) / gain R M₁)
    have h' := (div_le_iff₀ hδpos).mp h
    linarith
  have hj2 : β₁ + (⌈(max B β₁ - β₁) / gain R M₁⌉₊ : ℝ) * gain R M₁ ≤
      max B β₁ + gain R M₁ := by
    have h := Nat.ceil_lt_add_one ha0
    have h' := mul_lt_mul_of_pos_right h hδpos
    have h'' : ((max B β₁ - β₁) / gain R M₁ + 1) * gain R M₁ =
        max B β₁ - β₁ + gain R M₁ := by
      field_simp
    linarith
  refine ⟨β₁ + (⌈(max B β₁ - β₁) / gain R M₁⌉₊ : ℝ) * gain R M₁,
    (le_max_left B β₁).trans hj1, 2 ^ ⌈(max B β₁ - β₁) / gain R M₁⌉₊ * N₀,
    Nat.mul_pos (pow_pos two_pos _) hN₀, ?_⟩
  exact hchain _ hj2 _ (by linarith) le_rfl

/-- **CC7.** THE SAME FOR THE COMPARISON OF A COMPACT CONNECTED SIMPLE LIE GROUP, whose sign
    and doubling law are theorems of the library: one side cold on a segment and the
    continuation of the comparison with bounded modulus give cold boxes at unbounded
    couplings. -/
theorem unboundedCold_of_complex_continuation_of_the_comparison
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ →
      swapDefect4D G L.carrier.wilsonPlaq x N₀ ≤ 1 / 80)
    (hcont : ContinuesWithBoundedModulus (swapDefect4D G L.carrier.wilsonPlaq) N₀ β₁ R₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_continuation L.carrier.interfaceICrit_swapDefect4D hN₀ hanchor hcont

/-! ## CC8. SU(2): the window of the library is the first cold segment -/

/-- **CC8.** SU(2): THE WINDOW OF THE LIBRARY IS THE FIRST COLD SEGMENT. From some side on
    every box of SU(2) with its fundamental character is cold at every coupling of
    `[0, 241 / 2000]` (`su2_cold_window_le_241`). So the continuation with bounded modulus
    from `β₁ = R₀ = 241 / 2000`, at one base side beyond every given side, gives cold boxes
    at unbounded couplings: no hypothesis on a first cold box is left. -/
theorem su2_unboundedCold_of_continuation
    (hcont : ∀ N₁ : ℕ, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ 0 < N₀ ∧
      ContinuesWithBoundedModulus (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))
        N₀ (241 / 2000) (241 / 2000)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  obtain ⟨N₁, hwin⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  obtain ⟨N₀, hN₁, hN₀, hc⟩ := hcont N₁
  have hI : InterfaceICrit (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.interfaceICrit_swapDefect4D
  exact unboundedCold_of_continuation hI hN₀
    (fun x hx1 hx2 ↦ hwin N₀ hN₁ x (by linarith) hx2) hc

end Aperanton.ComplexCouplingContinuation
