/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D
import Aperanton.SwapDefectAnalytic4D

/-!
# The variance of the action keeps the zeros of the box totals off the real axis

## What it proves
For a compact group, a continuous plaquette function `s`, a box `N` and its action sum `S`:
* `AV1` (`re_wilsonPartition4DComplex_mul_exp`, `wilsonPartition4D_mul_le_norm`,
  `wilsonPartition4DComplex_ne_zero_of_sq_mul_lt_two`, `ymExpect4D_sq_sub_mean`,
  `wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two`,
  `two_le_sq_mul_actionVariance_of_zero`,
  `wilsonPartition4DComplex_ne_zero_of_im_sq_mul_actionVariance_lt_two`,
  `wilsonPartition4DComplex_ne_zero_on_ball`,
  `wilsonPartition4DComplex_ne_zero_of_sq_mul_card_lt_two`). The modulus of the box total at
  `β + i y` is at least the box total at `β` times `1 - (y² / 2) E_β[(S - m)²]`, for every real
  `m`. With `m` the mean of the action: if `y² Var_β(S) < 2` the box total does not vanish at
  `β + i y`; a zero at `β + i y` forces `2 ≤ y² Var_β(S)`. If the variance is at most `V` at the
  real couplings within `r` of `x` and `r² V < 2`, the open disc of radius `r` about `x` holds
  no zero. With `|s| ≤ B` and `P` plaquettes, `y² (P B)² < 2` suffices at every real `β`: every
  box has a strip free of zeros about the whole real axis. The variance is the derivative of
  the mean action in the coupling (`hasDerivAt_ymExpect4D_plaqSum`).
* `AV2` (`part_ne_zero_of_im_sq_mul_actionVariance_lt_two`, `boxes_ne_zero_on_ball`). The same
  for the partition functions of a carrier, and for the half box and the full box of a side
  on one disc.
* `AV3` (`wilsonPartition4DComplex_eq_integral_actionLaw`). The box total at `z` is the
  integral of `exp (z t)` against the law of the action sum under the invariant volume of the
  links: the measure whose density a window run reads.
* `AV4` (the tables `dr…`). The readings of the density-of-states runs of 2026-12-15, digit
  for digit, with their arithmetic: the eight known answers of the window readings, each
  within its allowance; the smallest slope of the microcanonical coupling, positive on the
  eight boxes of SU(2), between `0.7132` and `0.7190` on the five largest, negative on both
  boxes of the circle group; the heights to which the reader with no polynomial reads each box
  of SU(2), with no zero accepted below them; the zeros of the circle group on `4⁴` and on
  `6⁴`, each within the staked allowance of the zero of the reweighted histories. On every
  box the height `drStrip i` meets `y² σ² < 2` at the largest standard deviation read, and lies
  below the height to which the reader reads; the zeros of the circle group meet
  `2 ≤ y² σ²`, as `AV1` asks of a zero.

## What it binds
The three records of `sourceRecords`, each named with the identifier `git hash-object` gives
its bytes. The statements of `AV4` are arithmetic on the digits of those records; the records
are readings of sampled runs (`line_1215/dos/RESULTS.md`, `RESULTS-II.md`).
-/

set_option autoImplicit false

namespace Aperanton.ActionVarianceZeroFree

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D
open Aperanton.SurvivingZeros

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ### AV1. The box total at a complex coupling against the variance of the action -/

/-- The real part of the box total at `β + i y`, turned by the phase `exp (-i y m)`, is the
    integral of the weight of the coupling `β` times `cos (y (S - m))`, `S` the action sum. -/
theorem re_wilsonPartition4DComplex_mul_exp {s : G → ℝ} (hs : Continuous s) (β y m : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N *
        Complex.exp (((-(y * m) : ℝ) : ℂ) * Complex.I)).re =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * Real.cos (y * (plaqSum s U - m))
        ∂(linkHaar4D G N) := by
  have hS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hFc : Continuous (fun U : Link4D N → G ↦
      Complex.exp (((β : ℂ) + (y : ℂ) * Complex.I) * (plaqSum s U : ℂ)) *
        Complex.exp (((-(y * m) : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hS))).mul continuous_const
  have hpt : ∀ U : Link4D N → G,
      (Complex.exp (((β : ℂ) + (y : ℂ) * Complex.I) * (plaqSum s U : ℂ)) *
        Complex.exp (((-(y * m) : ℝ) : ℂ) * Complex.I)).re =
      wilsonBoltzmann4D s β U * Real.cos (y * (plaqSum s U - m)) := by
    intro U
    rw [← Complex.exp_add, Complex.exp_re, wilsonBoltzmann4D_eq_exp_plaqSum]
    have h1 : (((β : ℂ) + (y : ℂ) * Complex.I) * (plaqSum s U : ℂ) +
        ((-(y * m) : ℝ) : ℂ) * Complex.I).re = β * plaqSum s U := by
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h2 : (((β : ℂ) + (y : ℂ) * Complex.I) * (plaqSum s U : ℂ) +
        ((-(y * m) : ℝ) : ℂ) * Complex.I).im = y * (plaqSum s U - m) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h1, h2]
  unfold wilsonPartition4DComplex
  rw [← integral_mul_const]
  exact ((Complex.reCLM.integral_comp_comm (integrable_continuous_linkHaar4D G hFc)).symm).trans
    (integral_congr_ae (Filter.Eventually.of_forall hpt))

/-- **THE MODULUS OF THE BOX TOTAL OFF THE REAL AXIS.** For a continuous plaquette function,
    real `β`, `y` and any real `m`: the modulus of the box total at `β + i y` is at least the
    box total at `β` times `1 - (y² / 2) E_β[(S - m)²]`. -/
theorem wilsonPartition4D_mul_le_norm {s : G → ℝ} (hs : Continuous s) (β y m : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β N *
        (1 - y ^ 2 / 2 * ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2)) ≤
      ‖wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N‖ := by
  have hS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hB : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hZne : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have hlow : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U -
          y ^ 2 / 2 * (wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2) ≤
        wilsonBoltzmann4D s β U * Real.cos (y * (plaqSum s U - m)) := by
    intro U
    have hc : 1 - (y * (plaqSum s U - m)) ^ 2 / 2 ≤ Real.cos (y * (plaqSum s U - m)) :=
      Real.one_sub_sq_div_two_le_cos
    have h := mul_le_mul_of_nonneg_left hc (wilsonBoltzmann4D_pos s β U).le
    have e : wilsonBoltzmann4D s β U -
        y ^ 2 / 2 * (wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2) =
        wilsonBoltzmann4D s β U * (1 - (y * (plaqSum s U - m)) ^ 2 / 2) := by ring
    rw [e]
    exact h
  have i0 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G hB
  have i1 : Integrable (fun U : Link4D N → G ↦
      y ^ 2 / 2 * (wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (continuous_const.mul (hB.mul ((hS.sub continuous_const).pow 2)))
  have i01 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U -
      y ^ 2 / 2 * (wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (hB.sub (continuous_const.mul (hB.mul ((hS.sub continuous_const).pow 2))))
  have i2 : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * Real.cos (y * (plaqSum s U - m))) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (hB.mul (Real.continuous_cos.comp (continuous_const.mul (hS.sub continuous_const))))
  have hmono := integral_mono i01 i2 hlow
  rw [integral_sub i0 i1, integral_const_mul] at hmono
  have hZdef : (∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N)) =
      wilsonPartition4D G s β N := rfl
  rw [hZdef] at hmono
  have hE : ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2) * wilsonPartition4D G s β N =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2
        ∂(linkHaar4D G N) := by
    unfold ymExpect4D
    exact div_mul_cancel₀ _ hZne
  have hsplit : wilsonPartition4D G s β N *
      (1 - y ^ 2 / 2 * ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2)) =
      wilsonPartition4D G s β N - y ^ 2 / 2 *
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2
          ∂(linkHaar4D G N) := by
    rw [← hE]
    ring
  have hnorm : ‖wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N *
      Complex.exp (((-(y * m) : ℝ) : ℂ) * Complex.I)‖ =
      ‖wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hle : (wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N *
      Complex.exp (((-(y * m) : ℝ) : ℂ) * Complex.I)).re ≤
      ‖wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N‖ := by
    rw [← hnorm]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [hsplit]
  exact (hmono.trans_eq (re_wilsonPartition4DComplex_mul_exp hs β y m N).symm).trans hle

/-- If `y² E_β[(S - m)²] < 2` for some real `m`, the box total does not vanish at `β + i y`. -/
theorem wilsonPartition4DComplex_ne_zero_of_sq_mul_lt_two {s : G → ℝ} (hs : Continuous s)
    (β y m : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h : y ^ 2 * ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2) < 2) :
    wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N ≠ 0 := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hge := wilsonPartition4D_mul_le_norm hs β y m N
  have hpos : 0 < wilsonPartition4D G s β N *
      (1 - y ^ 2 / 2 * ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2)) :=
    mul_pos hZ (by linarith)
  exact norm_pos_iff.mp (hpos.trans_le hge)

/-- The mean of the square of the action about its mean is the variance of the action. -/
theorem ymExpect4D_sq_sub_mean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (fun U ↦ (plaqSum s U - ymExpect4D G s β N (plaqSum s)) ^ 2) =
      actionVariance s β N := by
  have hZne : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have hS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hB : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N (plaqSum s) := ⟨_, rfl⟩
  rw [← hc]
  have hcZ : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * plaqSum s U ∂(linkHaar4D G N) =
      c * wilsonPartition4D G s β N := by
    rw [hc]
    unfold ymExpect4D
    exact (div_mul_cancel₀ _ hZne).symm
  have e : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U * (plaqSum s U - c) ^ 2 =
      wilsonBoltzmann4D s β U * plaqSum s U ^ 2 -
        2 * c * (wilsonBoltzmann4D s β U * plaqSum s U) + c ^ 2 * wilsonBoltzmann4D s β U :=
    fun U ↦ by ring
  have i1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * plaqSum s U ^ 2)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hB.mul (hS.pow 2))
  have i2 : Integrable (fun U : Link4D N → G ↦
      2 * c * (wilsonBoltzmann4D s β U * plaqSum s U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hB.mul hS))
  have i12 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * plaqSum s U ^ 2 -
      2 * c * (wilsonBoltzmann4D s β U * plaqSum s U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((hB.mul (hS.pow 2)).sub (continuous_const.mul (hB.mul hS)))
  have i3 : Integrable (fun U : Link4D N → G ↦ c ^ 2 * wilsonBoltzmann4D s β U)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (continuous_const.mul hB)
  have h1 : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (plaqSum s U - c) ^ 2
      ∂(linkHaar4D G N) =
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * plaqSum s U ^ 2 ∂(linkHaar4D G N)) -
        2 * c * (c * wilsonPartition4D G s β N) + c ^ 2 * wilsonPartition4D G s β N := by
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add i12 i3,
      integral_sub i1 i2, integral_const_mul, integral_const_mul, hcZ]
    rfl
  unfold actionVariance
  rw [← hc]
  unfold ymExpect4D
  rw [h1]
  field_simp
  ring

/-- **THE VARIANCE OF THE ACTION KEEPS THE ZEROS OFF THE REAL AXIS.** For a continuous
    plaquette function on a compact group and a box `N`: if `y² Var_β(S) < 2`, the box total
    does not vanish at `β + i y`. -/
theorem wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two {s : G → ℝ}
    (hs : Continuous s) (β y : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h : y ^ 2 * actionVariance s β N < 2) :
    wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N ≠ 0 := by
  rw [← ymExpect4D_sq_sub_mean hs β N] at h
  exact wilsonPartition4DComplex_ne_zero_of_sq_mul_lt_two hs β y _ N h

/-- **A ZERO OF THE BOX TOTAL PRICES THE VARIANCE.** A zero of the box total at `β + i y`
    forces `2 ≤ y² Var_β(S)`. -/
theorem two_le_sq_mul_actionVariance_of_zero {s : G → ℝ} (hs : Continuous s) (β y : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h0 : wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N = 0) :
    2 ≤ y ^ 2 * actionVariance s β N :=
  not_lt.mp fun h ↦
    wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two hs β y N h h0

/-- The same at a complex coupling `z`: if `(Im z)² Var_{Re z}(S) < 2`, the box total does not
    vanish at `z`. -/
theorem wilsonPartition4DComplex_ne_zero_of_im_sq_mul_actionVariance_lt_two {s : G → ℝ}
    (hs : Continuous s) (z : ℂ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h : z.im ^ 2 * actionVariance s z.re N < 2) :
    wilsonPartition4DComplex G s z N ≠ 0 := by
  have h' := wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two hs z.re z.im N h
  rwa [Complex.re_add_im] at h'

/-- **A DISC FREE OF ZEROS FROM A BOUND OF THE VARIANCE.** If the variance of the action of
    the box is at most `V` at the real couplings within `r` of `x`, and `r² V < 2`, the box
    total has no zero in the open disc of radius `r` about `x`. -/
theorem wilsonPartition4DComplex_ne_zero_on_ball {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {x r V : ℝ}
    (hV : ∀ b : ℝ, |b - x| < r → actionVariance s b N ≤ V) (hrV : r ^ 2 * V < 2) :
    ∀ z ∈ Metric.ball (x : ℂ) r, wilsonPartition4DComplex G s z N ≠ 0 := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hre : |z.re - x| < r := by
    have h := Complex.abs_re_le_norm (z - x)
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    exact h.trans_lt hz
  have him : |z.im| < r := by
    have h := Complex.abs_im_le_norm (z - x)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans_lt hz
  have hsq : z.im ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) him.le 2
  refine wilsonPartition4DComplex_ne_zero_of_im_sq_mul_actionVariance_lt_two hs z N ?_
  calc z.im ^ 2 * actionVariance s z.re N ≤ r ^ 2 * V :=
        mul_le_mul hsq (hV z.re hre) (actionVariance_nonneg G hs z.re N) (sq_nonneg r)
    _ < 2 := hrV

/-- **THE STRIP EVERY BOX HAS.** For a continuous plaquette function with `|s| ≤ B` and a box
    with `P = 6 ∏ N` plaquettes: if `y² (P B)² < 2`, the box total does not vanish at
    `β + i y`, at every real `β`. -/
theorem wilsonPartition4DComplex_ne_zero_of_sq_mul_card_lt_two {s : G → ℝ} (hs : Continuous s)
    {B : ℝ} (hB : ∀ g : G, |s g| ≤ B) (β y : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (h : y ^ 2 * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 < 2) :
    wilsonPartition4DComplex G s ((β : ℂ) + (y : ℂ) * Complex.I) N ≠ 0 := by
  have hS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hZ := wilsonPartition4D_pos G hs β N
  refine wilsonPartition4DComplex_ne_zero_of_sq_mul_lt_two hs β y 0 N (lt_of_le_of_lt ?_ h)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)
  unfold ymExpect4D
  rw [div_le_iff₀ hZ]
  have hpt : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U * (plaqSum s U - 0) ^ 2 ≤
      ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 * wilsonBoltzmann4D s β U := by
    intro U
    have h1 : (plaqSum s U - 0) ^ 2 ≤ ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 := by
      rw [sub_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_plaqSum_le hB U) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (wilsonBoltzmann4D_pos s β U).le
    rw [mul_comm (((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2)]
    exact h2
  have i1 : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * (plaqSum s U - 0) ^ 2) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hW.mul ((hS.sub continuous_const).pow 2))
  have i2 : Integrable (fun U : Link4D N → G ↦
      ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hW)
  have hc : ∫ U : Link4D N → G,
      ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) =
      ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) ^ 2 * wilsonPartition4D G s β N :=
    integral_const_mul _ _
  exact (integral_mono i1 i2 hpt).trans_eq hc

/-! ### AV2. The two boxes of a side -/

/-- If `(Im z)² Var_{Re z}(S) < 2` on a box, the partition function of the box does not vanish
    at `z`. -/
theorem part_ne_zero_of_im_sq_mul_actionVariance_lt_two {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : ℂ)
    (h : z.im ^ 2 * actionVariance C.wilsonPlaq z.re N < 2) : part C N z ≠ 0 :=
  wilsonPartition4DComplex_ne_zero_of_im_sq_mul_actionVariance_lt_two
    C.continuous_wilsonPlaq z N h

/-- **THE TWO BOXES OF A SIDE ON A DISC.** If the variances of the action of the half box and
    of the full box of the side `L` are at most `V` at the real couplings within `r` of `x`,
    and `r² V < 2`, neither partition function has a zero in the open disc of radius `r`
    about `x`. -/
theorem boxes_ne_zero_on_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {x r V : ℝ}
    (hh : ∀ b : ℝ, |b - x| < r → actionVariance C.wilsonPlaq b (boxHalf4D L) ≤ V)
    (hf : ∀ b : ℝ, |b - x| < r → actionVariance C.wilsonPlaq b (boxFull4D L) ≤ V)
    (hrV : r ^ 2 * V < 2) :
    ∀ z ∈ Metric.ball (x : ℂ) r,
      part C (boxHalf4D L) z ≠ 0 ∧ part C (boxFull4D L) z ≠ 0 := fun z hz ↦
  ⟨wilsonPartition4DComplex_ne_zero_on_ball C.continuous_wilsonPlaq (boxHalf4D L) hh hrV z hz,
    wilsonPartition4DComplex_ne_zero_on_ball C.continuous_wilsonPlaq (boxFull4D L) hf hrV z hz⟩

/-! ### AV3. The law of the action -/

/-- **THE BOX TOTAL IS THE TRANSFORM OF THE LAW OF THE ACTION.** With `ν` the law of the
    action sum under the invariant volume of the links (the measure whose density a window
    run reads), the box total at `z` is the integral of `exp (z t)` against `ν`. -/
theorem wilsonPartition4DComplex_eq_integral_actionLaw {s : G → ℝ} (hs : Continuous s) (z : ℂ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4DComplex G s z N =
      ∫ t : ℝ, Complex.exp (z * (t : ℂ))
        ∂(Measure.map (plaqSum s : (Link4D N → G) → ℝ) (linkHaar4D G N)) :=
  (integral_map (continuous_plaqSum hs).aemeasurable
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).symm

end

/-! ### AV4. The readings of the density-of-states runs, digit for digit

The boxes of SU(2), in the order `2 × 4³`, `4⁴`, `3 × 6³`, `6⁴`, `4 × 8³`, `8⁴`, `5 × 10³`,
`10⁴`. Every number below is a value printed in a record of `sourceRecords`. -/

/-- The records the tables are read from, each with the identifier `git hash-object` gives
    its bytes. -/
def sourceRecords : List (String × String) :=
  [("STDLIB/build/aperanton/exothen2/unify/hand_20261210b/line_1215/dos/dos_read.out",
    "c71f5f77394114b925b79b8e39803f1aec0d3178"),
   ("STDLIB/build/aperanton/exothen2/unify/hand_20261210b/line_1215/dos/dos_direct.out",
    "1bbdf014f86e63d5071854909407745f5ecf0a2d"),
   ("STDLIB/build/aperanton/exothen2/unify/hand_20261210b/line_1215/dos/dos_direct_ext.out",
    "6b5e0261a2b50ec305327db5f08f73dd8438551f")]

/-- The number of plaquettes of the box `i`. -/
def drPlaq : ℕ → ℕ
  | 0 => 768
  | 1 => 1536
  | 2 => 3888
  | 3 => 7776
  | 4 => 12288
  | 5 => 24576
  | 6 => 30000
  | 7 => 60000
  | _ => 0

/-- The smallest of the three printed smallest slopes of the microcanonical coupling of the
    box `i`. -/
def drSlopeMin : ℕ → ℚ
  | 0 => 5512 / 10000
  | 1 => 5947 / 10000
  | 2 => 6019 / 10000
  | 3 => 7181 / 10000
  | 4 => 7132 / 10000
  | 5 => 7157 / 10000
  | 6 => 7174 / 10000
  | 7 => 7182 / 10000
  | _ => 0

/-- The largest of the three printed smallest slopes of the box `i`. -/
def drSlopeMax : ℕ → ℚ
  | 0 => 5527 / 10000
  | 1 => 5986 / 10000
  | 2 => 6073 / 10000
  | 3 => 7190 / 10000
  | 4 => 7168 / 10000
  | 5 => 7163 / 10000
  | 6 => 7182 / 10000
  | 7 => 7185 / 10000
  | _ => 0

/-- The three printed smallest slopes of the circle group on `4⁴` (`j < 3`) and on `6⁴`
    (`3 ≤ j < 6`). -/
def drCircleSlope : ℕ → ℚ
  | 0 => -1468 / 10000
  | 1 => -1520 / 10000
  | 2 => -1649 / 10000
  | 3 => -560 / 10000
  | 4 => -1301 / 10000
  | 5 => -1281 / 10000
  | _ => 0

/-- The height at which the reader with no polynomial stops reading the box `i`. -/
def drSea : ℕ → ℚ
  | 0 => 11290 / 100000
  | 1 => 6501 / 100000
  | 2 => 4301 / 100000
  | 3 => 3344 / 100000
  | 4 => 2379 / 100000
  | 5 => 1776 / 100000
  | 6 => 1478 / 100000
  | 7 => 1103 / 100000
  | _ => 0

/-- The smallest standard deviation of the action over the admitted couplings of the box
    `i`. -/
def drSdMin : ℕ → ℚ
  | 0 => 3100 / 100
  | 1 => 4469 / 100
  | 2 => 6185 / 100
  | 3 => 8583 / 100
  | 4 => 10298 / 100
  | 5 => 14388 / 100
  | 6 => 15625 / 100
  | 7 => 21894 / 100
  | _ => 0

/-- The largest standard deviation of the action over the admitted couplings of the box
    `i`. -/
def drSdMax : ℕ → ℚ
  | 0 => 3349 / 100
  | 1 => 4954 / 100
  | 2 => 7943 / 100
  | 3 => 10411 / 100
  | 4 => 13120 / 100
  | 5 => 18556 / 100
  | 6 => 20429 / 100
  | 7 => 28946 / 100
  | _ => 0

/-- The first and the last admitted coupling of the box `i`. -/
def drAdmitted : ℕ → ℚ × ℚ
  | 0 => (10214 / 10000, 10612 / 10000)
  | 1 => (9973 / 10000, 11255 / 10000)
  | 2 => (9546 / 10000, 11765 / 10000)
  | 3 => (9327 / 10000, 12047 / 10000)
  | 4 => (9221 / 10000, 12175 / 10000)
  | 5 => (9105 / 10000, 12340 / 10000)
  | 6 => (9075 / 10000, 12368 / 10000)
  | 7 => (8997 / 10000, 12472 / 10000)
  | _ => (0, 0)

/-- A height below `√2` over the largest standard deviation of the box `i`. -/
def drStrip : ℕ → ℚ
  | 0 => 4222 / 100000
  | 1 => 2854 / 100000
  | 2 => 1780 / 100000
  | 3 => 1358 / 100000
  | 4 => 1077 / 100000
  | 5 => 762 / 100000
  | 6 => 692 / 100000
  | 7 => 488 / 100000
  | _ => 0

/-- The eight known answers of the window readings: the reading, its standard error, the
    staked value and the tolerance. -/
def drKnown : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (-41605 / 1000000, 196 / 1000000, -1 / 24, 2 / 10000)
  | 1 => (-206 / 1000000, 131 / 1000000, 0, 2 / 10000)
  | 2 => (41427 / 1000000, 132 / 1000000, 1 / 24, 2 / 10000)
  | 3 => (560026 / 1000000, 46 / 1000000, 5600 / 10000, 3 / 10000)
  | 4 => (1000418 / 1000000, 33 / 1000000, 10005 / 10000, 3 / 10000)
  | 5 => (1099584 / 1000000, 33 / 1000000, 10996 / 10000, 3 / 10000)
  | 6 => (1198513 / 1000000, 27 / 1000000, 11984 / 10000, 3 / 10000)
  | 7 => (500058 / 1000000, 28 / 1000000, 5000 / 10000, 3 / 10000)
  | _ => (0, 0, 0, 0)

/-- Every known answer of the window readings is within three of its errors and its tolerance
    of the staked value. -/
theorem drKnown_held : ∀ i < 8,
    |(drKnown i).1 - (drKnown i).2.2.1| ≤ 3 * (drKnown i).2.1 + (drKnown i).2.2.2 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, drKnown]

/-- On every box of SU(2) the smallest slope of the microcanonical coupling is positive, and
    the three printed degrees agree within `54 / 10⁴`. -/
theorem drSlope_pos : ∀ i < 8,
    0 < drSlopeMin i ∧ drSlopeMin i ≤ drSlopeMax i ∧
      drSlopeMax i - drSlopeMin i ≤ 54 / 10000 := by
  intro i hi
  interval_cases i <;> norm_num [drSlopeMin, drSlopeMax]

/-- On the five boxes with every period at least 4 and a period at least 6 the smallest slope
    lies between `0.7132` and `0.7190`. -/
theorem drSlope_large : ∀ i, 3 ≤ i → i < 8 →
    7132 / 10000 ≤ drSlopeMin i ∧ drSlopeMax i ≤ 7190 / 10000 := by
  intro i h3 hi
  interval_cases i <;> norm_num [drSlopeMin, drSlopeMax]

/-- On both boxes of the circle group every printed smallest slope is negative. -/
theorem drCircleSlope_neg : ∀ j < 6, drCircleSlope j < 0 := by
  intro j hj
  interval_cases j <;> norm_num [drCircleSlope]

/-- On every box of SU(2) the height at which the reader stops, times the smallest standard
    deviation of the action, lies between `2.30` and `3.50`. -/
theorem drSea_mul_sdMin : ∀ i < 8,
    230 / 100 ≤ drSea i * drSdMin i ∧ drSea i * drSdMin i ≤ 350 / 100 := by
  intro i hi
  interval_cases i <;> norm_num [drSea, drSdMin]

/-- On three boxes that product is below `2.5`. -/
theorem drSea_mul_sdMin_lt :
    drSea 4 * drSdMin 4 < 5 / 2 ∧ drSea 6 * drSdMin 6 < 5 / 2 ∧ drSea 7 * drSdMin 7 < 5 / 2 := by
  norm_num [drSea, drSdMin]

/-- The height `drStrip i` satisfies `y² σ² < 2` at the largest standard deviation `σ` of the
    box `i`, and lies below the height at which the reader stops. -/
theorem drStrip_lt : ∀ i < 8,
    drStrip i ^ 2 * drSdMax i ^ 2 < 2 ∧ drStrip i < drSea i ∧
      2 < drSea i ^ 2 * drSdMax i ^ 2 := by
  intro i hi
  interval_cases i <;> norm_num [drStrip, drSdMax, drSea]

/-- The first admitted coupling of every box is below its last, and the eight intervals have
    the couplings from `1.0214` to `1.0612` in common. -/
theorem drAdmitted_common : ∀ i < 8,
    (drAdmitted i).1 ≤ 10214 / 10000 ∧ 10612 / 10000 ≤ (drAdmitted i).2 := by
  intro i hi
  interval_cases i <;> norm_num [drAdmitted]

/-- The zero of the circle group on `6⁴` accepted by the reader with no polynomial, its two
    errors, and the zero of the reweighted histories with its two errors. -/
def drCircleSix : (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) :=
  ((100184 / 100000, 757 / 100000), (5 / 100000, 2 / 100000),
    (100183 / 100000, 758 / 100000), (9 / 100000, 4 / 100000))

/-- The two readings of the zero of the circle group on `6⁴` agree within the staked
    allowance, and the accepted height satisfies `2 ≤ y² σ²` at the largest standard deviation
    `242.02` of that box. -/
theorem drCircleSix_held :
    |drCircleSix.1.1 - drCircleSix.2.2.1.1| ≤
        3 * drCircleSix.2.1.1 + 3 * drCircleSix.2.2.2.1 + 5 / 10000 ∧
      |drCircleSix.1.2 - drCircleSix.2.2.1.2| ≤
        3 * drCircleSix.2.1.2 + 3 * drCircleSix.2.2.2.2 + 3 / 100 * drCircleSix.2.2.1.2 ∧
      (2 : ℚ) ≤ drCircleSix.1.2 ^ 2 * (24202 / 100) ^ 2 := by
  norm_num [abs_le, drCircleSix]

/-- The three zeros of the circle group on `4⁴` accepted by the reader with no polynomial on
    the curve of 41 windows (coupling, height), each with its two errors. -/
def drCircleFour : ℕ → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((97908 / 100000, 2600 / 100000), (2 / 100000, 2 / 100000))
  | 1 => ((97774 / 100000, 5721 / 100000), (5 / 100000, 5 / 100000))
  | 2 => ((97608 / 100000, 8331 / 100000), (27 / 100000, 36 / 100000))
  | _ => ((0, 0), (0, 0))

/-- The first zero of the circle group on `4⁴` agrees with the zero of the reweighted
    histories, `(0.97913 ± 0.00011, 0.02592 ± 0.00001)`, within the staked allowance; the
    three heights rise; and each satisfies `2 ≤ y² σ²` at the largest standard deviation
    `74.83` of that box. -/
theorem drCircleFour_held :
    |(drCircleFour 0).1.1 - 97913 / 100000| ≤
        3 * (drCircleFour 0).2.1 + 33 / 100000 + 5 / 10000 ∧
      |(drCircleFour 0).1.2 - 2592 / 100000| ≤
        3 * (drCircleFour 0).2.2 + 3 / 100000 + 3 / 100 * (2592 / 100000) ∧
      (drCircleFour 0).1.2 < (drCircleFour 1).1.2 ∧
      (drCircleFour 1).1.2 < (drCircleFour 2).1.2 ∧
      ∀ j < 3, (2 : ℚ) ≤ (drCircleFour j).1.2 ^ 2 * (7483 / 100) ^ 2 := by
  refine ⟨by norm_num [abs_le, drCircleFour], by norm_num [abs_le, drCircleFour],
    by norm_num [drCircleFour], by norm_num [drCircleFour], ?_⟩
  intro j hj
  interval_cases j <;> norm_num [drCircleFour]

/-- The number of zeros the reader accepted on the box `i` of SU(2) below the height
    `drSea i`. -/
def drZeros : ℕ → ℕ := fun _ ↦ 0

/-- On none of the eight boxes of SU(2) is a zero accepted below the height at which the
    reading stops. -/
theorem drZeros_eq : ∀ i < 8, drZeros i = 0 := fun _ _ ↦ rfl

end Aperanton.ActionVarianceZeroFree
