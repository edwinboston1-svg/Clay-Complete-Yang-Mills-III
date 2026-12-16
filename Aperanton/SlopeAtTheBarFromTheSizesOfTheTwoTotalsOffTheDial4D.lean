/-
  Aperanton/SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D.lean -- THE COMPARISON ABOVE A COLD
  SETTING FROM ONE INEQUALITY BETWEEN THE SIZES OF THE TWO TOTALS ON A DISC OF COMPLEX SETTINGS:
  A BOUND IN WHICH THE SIDE OF THE BOX DOES NOT APPEAR, THE GAIN OF THE LAST COLD SETTING UNDER A
  DOUBLING, AND COLD BOXES AT UNBOUNDED SETTINGS FROM RADII WHOSE SHARES HAVE A DIVERGENT SUM.

  `Z_h(z)` and `Z_f(z)` are the totals `wilsonPartition4DComplex G s z (boxHalf4D L)` and
  `wilsonPartition4DComplex G s z (boxFull4D L)` of the two boxes of the side `L` at a complex
  setting `z`; `P : ZeroFreeLogPairOnBall G s β₀ R L` is a pair of logarithms of them on the open
  disc of radius `R` about a real `β₀` (root `ComplexCouplingStripTwoConstants4D`; such a pair
  exists exactly when neither total has a zero in the disc); `P.complexDefect = 2 Λ_h - Λ_f` is
  the comparison continued into the disc; `A(β; L) = swapDefect4D G s β L`.

  Section 1, for every plaquette function `s`.
    `complexDefect_re`: the real part of the continued comparison is `2 Re Λ_h - Re Λ_f`.
    `re_complexDefect_ge_of_norm_le`: at a point `z` of the disc with
      `‖Z_f(z)‖ ≤ exp c * ‖Z_h(z)‖ ^ 2`
    the real part of the continued comparison is at least `-c`.
    `norm_complexDefect_sub_le_of_re_ge`: let `0 ≤ β₀`, `0 < R`, `0 < A(β₀; L) + c`, and let the
    real part of the continued comparison be at least `-c` on the disc.  Then at every `z` of the
    disc
      `‖P.complexDefect z - A(β₀; L)‖ ≤ 2 (A(β₀; L) + c) ‖z - β₀‖ / (R - ‖z - β₀‖)`.
    `swapDefect4D_le_of_re_ge`: under the same hypotheses, at every real `β₁` with
    `β₀ ≤ β₁ < β₀ + R`,
      `A(β₁; L) ≤ A(β₀; L) + 2 (A(β₀; L) + c) (β₁ - β₀) / (R - (β₁ - β₀))`.
    `swapDefect4D_le_seventy_five_of_re_ge`: if moreover `0 ≤ c`, `0 < A(β₀; L) ≤ 1/80`, `0 ≤ δ`
    and `δ (31 + 2400 c) ≤ R`, then `A(β₀ + δ; L) ≤ 1/75`.
  Section 2, for a compact connected simple Lie group `(G, L)`, its plaquette function
  `L.carrier.wilsonPlaq` and the last cold setting `lastColdOf G L N` of the side `N`.  The
  hypothesis, for a side `N`, a radius `R` and a number `c`: a pair of logarithms on the disc of
  radius `R` about `lastColdOf G L N`, and `‖Z_f(z)‖ ≤ exp c * ‖Z_h(z)‖ ^ 2` at every `z` of that
  disc.
    `swapDefect4D_le_bar_add_of_sizes`: under the hypothesis with `0 ≤ c` and `0 < w < R`, for
    every `β` with `lastColdOf G L N ≤ β ≤ lastColdOf G L N + w`,
      `A(β; N) ≤ 1/80 + (2 (1/80 + c) / (R - w)) (β - lastColdOf G L N)`.
    `lastColdOf_double_gain_of_sizes`: under the hypothesis with `0 < R`, `0 ≤ c`,
      `lastColdOf G L N + R / (31 + 2400 c) ≤ lastColdOf G L (2 N)`.
    `lastColdOf_dyadic_ge_sum_of_sizes`: if the hypothesis holds at every side `2 ^ k * M` with a
    radius `R k > 0` and a number `c k ≥ 0`, then for every `k`
      `lastColdOf G L M + ∑ j < k, R j / (31 + 2400 c j) ≤ lastColdOf G L (2 ^ k * M)`.
    `lastColdOf_dyadic_ge_of_sizes`: with one radius and one number at every side,
      `lastColdOf G L M + k (R / (31 + 2400 c)) ≤ lastColdOf G L (2 ^ k * M)`.
    `unboundedCold_of_sizes_divergent`: if the sums `∑ j < k, R j / (31 + 2400 c j)` tend to
    infinity, `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`.
    `unboundedCold_of_sizes`: the same with one radius and one number at every side.

  The proofs: the Borel-Caratheodory theorem of Mathlib (`Complex.borelCaratheodory_zero`) for
  the function `A(β₀; L) - P.complexDefect`, which vanishes at `β₀` and whose real part is at most
  `A(β₀; L) + c` on the disc; the value `1/80` of the comparison at the last cold setting
  (`lastColdOf_bar`); the doubling at the level `1/75` (`lastColdOf_add_le_double`).

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib
import Aperanton.ComplexCouplingStripTwoConstants4D
import Aperanton.SwapDefectSublevelSlopeAll4D
import Aperanton.UnboundedColdCouplings4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SlopeAtTheBarOffTheDial4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.Klitys Aperanton.UnboundedCold

/-! ## Section 1. Every plaquette function -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {β₀ R : ℝ} {L : ℕ} [NeZero L]

/-- The real part of the continued comparison. -/
theorem complexDefect_re (P : ZeroFreeLogPairOnBall G s β₀ R L) (z : ℂ) :
    (P.complexDefect z).re = 2 * (P.Lh z).re - (P.Lf z).re := by
  unfold ZeroFreeLogPairOnBall.complexDefect
  simp [Complex.sub_re, Complex.mul_re]

/-- **THE REAL PART OF THE CONTINUED COMPARISON FROM THE SIZES OF THE TWO TOTALS.**  Where the
total of the full box is at most `exp c` times the square of the total of the half box in size,
the real part of the continued comparison is at least `-c`. -/
theorem re_complexDefect_ge_of_norm_le (P : ZeroFreeLogPairOnBall G s β₀ R L) {c : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (β₀ : ℂ) R)
    (hsize : ‖wilsonPartition4DComplex G s z (boxFull4D L)‖ ≤
      Real.exp c * ‖wilsonPartition4DComplex G s z (boxHalf4D L)‖ ^ 2) :
    -c ≤ (P.complexDefect z).re := by
  rw [← P.exp_Lf z hz, ← P.exp_Lh z hz, Complex.norm_exp, Complex.norm_exp] at hsize
  have h2 : Real.exp (P.Lf z).re ≤ Real.exp (c + 2 * (P.Lh z).re) := by
    calc Real.exp (P.Lf z).re ≤ Real.exp c * Real.exp (P.Lh z).re ^ 2 := hsize
      _ = Real.exp (c + 2 * (P.Lh z).re) := by
          rw [Real.exp_add, two_mul, Real.exp_add, sq]
  have h3 := Real.exp_le_exp.mp h2
  rw [complexDefect_re]
  linarith

/-- **THE CONTINUED COMPARISON ON THE DISC, WITH NO SIDE IN THE BOUND.** -/
theorem norm_complexDefect_sub_le_of_re_ge (P : ZeroFreeLogPairOnBall G s β₀ R L)
    (hβ₀ : 0 ≤ β₀) (hR : 0 < R) {c : ℝ} (hpos : 0 < swapDefect4D G s β₀ L + c)
    (hre : ∀ z ∈ Metric.ball (β₀ : ℂ) R, -c ≤ (P.complexDefect z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (β₀ : ℂ) R) :
    ‖P.complexDefect z - (swapDefect4D G s β₀ L : ℂ)‖ ≤
      2 * (swapDefect4D G s β₀ L + c) * ‖z - (β₀ : ℂ)‖ / (R - ‖z - (β₀ : ℂ)‖) := by
  have hβ₀_mem : β₀ ∈ Ioo (β₀ - R) (β₀ + R) := ⟨by linarith, by linarith⟩
  have hdef0 := P.complexDefect_ofReal hβ₀_mem hβ₀
  have hDdiff : DifferentiableOn ℂ P.complexDefect (Metric.ball (β₀ : ℂ) R) :=
    ((differentiableOn_const (2 : ℂ)).mul P.diff_Lh).sub P.diff_Lf
  let g : ℂ → ℂ := fun w ↦ (swapDefect4D G s β₀ L : ℂ) - P.complexDefect ((β₀ : ℂ) + w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    refine (differentiableOn_const _).sub
      (hDdiff.comp (differentiable_id.const_add (β₀ : ℂ)).differentiableOn ?_)
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hg_re : Set.MapsTo g (Metric.ball 0 R) {w : ℂ | w.re ≤ swapDefect4D G s β₀ L + c} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hmem : (β₀ : ℂ) + w ∈ Metric.ball (β₀ : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw
    have h1 := hre _ hmem
    change ((swapDefect4D G s β₀ L : ℂ) - P.complexDefect ((β₀ : ℂ) + w)).re ≤ _
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hg0 : g 0 = 0 := by
    change (swapDefect4D G s β₀ L : ℂ) - P.complexDefect ((β₀ : ℂ) + 0) = 0
    rw [add_zero, hdef0, sub_self]
  have hw_ball : z - (β₀ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hz
  have hbc := Complex.borelCaratheodory_zero hpos hg_diff hg_re hR hw_ball hg0
  have hbw : (β₀ : ℂ) + (z - (β₀ : ℂ)) = z := add_sub_cancel (β₀ : ℂ) z
  have hgw : g (z - (β₀ : ℂ)) = -(P.complexDefect z - (swapDefect4D G s β₀ L : ℂ)) := by
    change (swapDefect4D G s β₀ L : ℂ) - P.complexDefect ((β₀ : ℂ) + (z - (β₀ : ℂ))) = _
    rw [hbw]
    ring
  rw [hgw, norm_neg] at hbc
  exact hbc

/-- **THE COMPARISON ABOVE A SETTING, WITH NO SIDE IN THE BOUND.** -/
theorem swapDefect4D_le_of_re_ge (P : ZeroFreeLogPairOnBall G s β₀ R L)
    (hβ₀ : 0 ≤ β₀) (hR : 0 < R) {c : ℝ} (hpos : 0 < swapDefect4D G s β₀ L + c)
    (hre : ∀ z ∈ Metric.ball (β₀ : ℂ) R, -c ≤ (P.complexDefect z).re)
    {β₁ : ℝ} (h0 : β₀ ≤ β₁) (h1 : β₁ < β₀ + R) :
    swapDefect4D G s β₁ L ≤ swapDefect4D G s β₀ L +
      2 * (swapDefect4D G s β₀ L + c) * (β₁ - β₀) / (R - (β₁ - β₀)) := by
  have hmem : β₁ ∈ Ioo (β₀ - R) (β₀ + R) := ⟨by linarith, h1⟩
  have hnorm : ‖((β₁ : ℂ) - (β₀ : ℂ))‖ = β₁ - β₀ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h0)]
  have hz : (β₁ : ℂ) ∈ Metric.ball (β₀ : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    linarith
  have hb := norm_complexDefect_sub_le_of_re_ge P hβ₀ hR hpos hre hz
  rw [P.complexDefect_ofReal hmem (le_trans hβ₀ h0), hnorm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  have h2 := le_abs_self (swapDefect4D G s β₁ L - swapDefect4D G s β₀ L)
  linarith

/-- **FROM THE BAR `1/80` TO THE LEVEL `1/75`.** -/
theorem swapDefect4D_le_seventy_five_of_re_ge (P : ZeroFreeLogPairOnBall G s β₀ R L)
    (hβ₀ : 0 ≤ β₀) (hR : 0 < R) {c : ℝ} (hc : 0 ≤ c)
    (hA0 : 0 < swapDefect4D G s β₀ L) (hA : swapDefect4D G s β₀ L ≤ 1 / 80)
    (hre : ∀ z ∈ Metric.ball (β₀ : ℂ) R, -c ≤ (P.complexDefect z).re)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ * (31 + 2400 * c) ≤ R) :
    swapDefect4D G s (β₀ + δ) L ≤ 1 / 75 := by
  have h31 : 31 * δ ≤ R := by nlinarith [mul_nonneg hδ0 hc]
  have hδR : δ < R := by linarith
  have hb := swapDefect4D_le_of_re_ge P hβ₀ hR (c := c) (by linarith) hre
    (β₁ := β₀ + δ) (by linarith) (by linarith)
  have e : β₀ + δ - β₀ = δ := by ring
  rw [e] at hb
  have hRδ : 0 < R - δ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hA hδ0
  have hfrac : 2 * (swapDefect4D G s β₀ L + c) * δ / (R - δ) ≤ 1 / 1200 := by
    rw [div_le_iff₀ hRδ]
    nlinarith [h1, hδ]
  linarith

end General

/-! ## Section 2. A compact connected simple Lie group and its last cold settings -/

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **THE COMPARISON ABOVE THE LAST COLD SETTING, IN THE FORM `1/80 + C (β - lastCold)`, WITH A
CONSTANT `C` IN WHICH THE SIDE DOES NOT APPEAR.** -/
theorem swapDefect4D_le_bar_add_of_sizes {N : ℕ} [NeZero N] {R c w : ℝ} (hc : 0 ≤ c)
    (hw0 : 0 < w) (hwR : w < R)
    (P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L N) R N)
    (hsize : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) R,
      ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D N)‖ ≤
        Real.exp c * ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D N)‖ ^ 2)
    {β : ℝ} (h0 : lastColdOf G L N ≤ β) (h1 : β ≤ lastColdOf G L N + w) :
    swapDefect4D G L.carrier.wilsonPlaq β N ≤
      1 / 80 + 2 * (1 / 80 + c) / (R - w) * (β - lastColdOf G L N) := by
  have hN : 0 < N := NeZero.pos N
  have hbar := lastColdOf_bar G L hN
  have hpos := lastColdOf_pos G L hN
  have hR : 0 < R := by linarith
  have hb := swapDefect4D_le_of_re_ge P hpos.le hR (c := c) (by rw [hbar]; positivity)
    (fun z hz ↦ re_complexDefect_ge_of_norm_le P hz (hsize z hz)) h0 (by linarith)
  rw [hbar] at hb
  have hx0 : 0 ≤ β - lastColdOf G L N := sub_nonneg.mpr h0
  have hden2 : 0 < R - w := by linarith
  have hk : 0 ≤ 2 * (1 / 80 + c) := by positivity
  have hfrac : 2 * (1 / 80 + c) * (β - lastColdOf G L N) / (R - (β - lastColdOf G L N)) ≤
      2 * (1 / 80 + c) / (R - w) * (β - lastColdOf G L N) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hk hx0) hden2 (by linarith)
  linarith

/-- **THE GAIN OF THE LAST COLD SETTING UNDER ONE DOUBLING.** -/
theorem lastColdOf_double_gain_of_sizes {N : ℕ} [NeZero N] {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L N) R N)
    (hsize : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) R,
      ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D N)‖ ≤
        Real.exp c * ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D N)‖ ^ 2) :
    lastColdOf G L N + R / (31 + 2400 * c) ≤ lastColdOf G L (2 * N) := by
  have hN : 0 < N := NeZero.pos N
  have hbar := lastColdOf_bar G L hN
  have hpos := lastColdOf_pos G L hN
  have hden : 0 < 31 + 2400 * c := by positivity
  refine lastColdOf_add_le_double G L hN ?_
  refine swapDefect4D_le_seventy_five_of_re_ge P hpos.le hR hc (by rw [hbar]; norm_num) hbar.le
    (fun z hz ↦ re_complexDefect_ge_of_norm_le P hz (hsize z hz)) (by positivity) ?_
  rw [div_mul_cancel₀ _ hden.ne']

/-- **THE LAST COLD SETTINGS ALONG THE DOUBLINGS OF A BASE SIDE.** -/
theorem lastColdOf_dyadic_ge_sum_of_sizes {M : ℕ} (hM : 0 < M) (R c : ℕ → ℝ)
    (hR : ∀ k, 0 < R k) (hc : ∀ k, 0 ≤ c k)
    (hdisc : ∀ k : ℕ, ∀ [NeZero (2 ^ k * M)],
      ∃ P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (R k)
          (2 ^ k * M),
        ∀ z ∈ Metric.ball ((lastColdOf G L (2 ^ k * M) : ℝ) : ℂ) (R k),
          ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D (2 ^ k * M))‖ ≤
            Real.exp (c k) *
              ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M))‖ ^ 2)
    (k : ℕ) :
    lastColdOf G L M + ∑ j ∈ Finset.range k, R j / (31 + 2400 * c j) ≤
      lastColdOf G L (2 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : NeZero (2 ^ k * M) := ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
    obtain ⟨P, hP⟩ := hdisc k
    have h := lastColdOf_double_gain_of_sizes G L (hR k) (hc k) P hP
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    rw [e, Finset.sum_range_succ]
    linarith

/-- The same with one radius and one number at every side. -/
theorem lastColdOf_dyadic_ge_of_sizes {M : ℕ} (hM : 0 < M) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (hdisc : ∀ k : ℕ, ∀ [NeZero (2 ^ k * M)],
      ∃ P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) R
          (2 ^ k * M),
        ∀ z ∈ Metric.ball ((lastColdOf G L (2 ^ k * M) : ℝ) : ℂ) R,
          ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D (2 ^ k * M))‖ ≤
            Real.exp c *
              ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M))‖ ^ 2)
    (k : ℕ) :
    lastColdOf G L M + (k : ℝ) * (R / (31 + 2400 * c)) ≤ lastColdOf G L (2 ^ k * M) := by
  have h := lastColdOf_dyadic_ge_sum_of_sizes G L hM (fun _ ↦ R) (fun _ ↦ c) (fun _ ↦ hR)
    (fun _ ↦ hc) hdisc k
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- **COLD BOXES AT UNBOUNDED SETTINGS FROM RADII WHOSE SHARES HAVE A DIVERGENT SUM.** -/
theorem unboundedCold_of_sizes_divergent {M : ℕ} (hM : 0 < M) (R c : ℕ → ℝ)
    (hR : ∀ k, 0 < R k) (hc : ∀ k, 0 ≤ c k)
    (hdisc : ∀ k : ℕ, ∀ [NeZero (2 ^ k * M)],
      ∃ P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (R k)
          (2 ^ k * M),
        ∀ z ∈ Metric.ball ((lastColdOf G L (2 ^ k * M) : ℝ) : ℂ) (R k),
          ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D (2 ^ k * M))‖ ≤
            Real.exp (c k) *
              ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M))‖ ^ 2)
    (hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, R j / (31 + 2400 * c j)) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  intro B
  obtain ⟨k, hk⟩ := (hdiv.eventually_ge_atTop (B - lastColdOf G L M)).exists
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h1 := lastColdOf_dyadic_ge_sum_of_sizes G L hM R c hR hc hdisc k
  exact ⟨lastColdOf G L (2 ^ k * M), by linarith, 2 ^ k * M, hpos, (lastColdOf_bar G L hpos).le⟩

/-- The same with one radius and one number at every side. -/
theorem unboundedCold_of_sizes {M : ℕ} (hM : 0 < M) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (hdisc : ∀ k : ℕ, ∀ [NeZero (2 ^ k * M)],
      ∃ P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) R
          (2 ^ k * M),
        ∀ z ∈ Metric.ball ((lastColdOf G L (2 ^ k * M) : ℝ) : ℂ) R,
          ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D (2 ^ k * M))‖ ≤
            Real.exp c *
              ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M))‖ ^ 2) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  intro B
  have hg : 0 < R / (31 + 2400 * c) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((B - lastColdOf G L M) / (R / (31 + 2400 * c)))
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h1 := lastColdOf_dyadic_ge_of_sizes G L hM hR hc hdisc k
  have h2 : B - lastColdOf G L M < (k : ℝ) * (R / (31 + 2400 * c)) := by
    rwa [div_lt_iff₀ hg] at hk
  exact ⟨lastColdOf G L (2 ^ k * M), by linarith, 2 ^ k * M, hpos, (lastColdOf_bar G L hpos).le⟩

end Simple

end Aperanton.SlopeAtTheBarOffTheDial4D
