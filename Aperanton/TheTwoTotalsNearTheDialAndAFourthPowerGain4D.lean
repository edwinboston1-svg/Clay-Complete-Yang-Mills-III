/-
  Aperanton/TheTwoTotalsNearTheDialAndAFourthPowerGain4D.lean -- NEAR THE DIAL THE TOTAL OF THE
  FULL BOX IS AT MOST `64/49` TIMES THE SQUARE OF THE TOTAL OF THE HALF BOX IN SIZE, AND NEITHER
  HAS A ZERO: THE HYPOTHESIS OF `SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D` HOLDS ON A
  DISC OF RADIUS `min (lastColdOf G L N) (1 / (96 d N⁴))`, AND THE LAST COLD SETTING OF THE DOUBLED
  BOX IS HIGHER BY THAT RADIUS DIVIDED BY `31 + 2400 log (64/49)`.

  `Z_h(z)` and `Z_f(z)` are the totals `wilsonPartition4DComplex G s z (boxHalf4D L)` and
  `wilsonPartition4DComplex G s z (boxFull4D L)`.

  `seven_eighths_mul_le_norm`: for a continuous `s`, a box `N`, a bound `C` of `|plaqSum s U|` on
  the box and a complex `z` with `|Im z| * C ≤ 1/2`,
    `(7/8) * wilsonPartition4D G s (Re z) N ≤ ‖wilsonPartition4DComplex G s z N‖`.
  `full_le_sq_half_of_nonneg`: for a continuous unitary representation `ρ` of dimension `d`, the
  function `charPlaq G ρ`, a side `L ≥ 1` and a real `b ≥ 0`,
    `Z_f(b) ≤ Z_h(b) ^ 2`.
  `norm_full_le_mul_sq_norm_half`: for the same function, a side `L ≥ 1` and a complex `z` with
  `0 ≤ Re z` and `|Im z| * (48 d L⁴) ≤ 1/2`,
    `‖Z_f(z)‖ ≤ (64/49) * ‖Z_h(z)‖ ^ 2`.
  `half_and_full_ne_zero`: for the same function and a complex `z` with `|Im z| * (96 d L⁴) ≤ 1`,
  neither total is zero at `z`.
  `sizes_hypothesis_near_the_dial`: for a compact connected simple Lie group `(G, L)` with carrier
  of dimension `d = L.repDim`, a side `N ≥ 1` and a radius `r > 0` with `r ≤ lastColdOf G L N` and
  `r * (96 d N⁴) ≤ 1`: there is a pair of logarithms on the disc of radius `r` about
  `lastColdOf G L N`, and at every `z` of that disc
    `‖Z_f(z)‖ ≤ exp (log (64/49)) * ‖Z_h(z)‖ ^ 2`.
  `lastColdOf_double_gain_fourth_power`: for the same group and side,
    `lastColdOf G L N + min (lastColdOf G L N) (1 / (96 d N⁴)) / (31 + 2400 log (64/49))
       ≤ lastColdOf G L (2 N)`.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib
import Aperanton.SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D
import Aperanton.ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TwoTotalsNearTheDial4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.SlopeAtTheBarOffTheDial4D

section Near

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A TOTAL NEAR THE DIAL IS AT LEAST SEVEN EIGHTHS OF THE TOTAL ON THE DIAL.** -/
theorem seven_eighths_mul_le_norm {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {C : ℝ} (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) {z : ℂ}
    (hz : |z.im| * C ≤ 1 / 2) :
    (7 / 8 : ℝ) * wilsonPartition4D G s z.re N ≤ ‖wilsonPartition4DComplex G s z N‖ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ ↦ 1)
  have hx0 : 0 ≤ |z.im| * C := mul_nonneg (abs_nonneg _) hC0
  have hpi : |z.im| * C ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h := Aperanton.ZeroFreeAlone.cos_mul_le_norm_complexPartition G hs N hC hpi
  have hx2 : (|z.im| * C) ^ 2 ≤ 1 / 4 := by nlinarith [hx0, hz]
  have hcos : (7 / 8 : ℝ) ≤ Real.cos (|z.im| * C) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := |z.im| * C)
    linarith
  have hZ := (wilsonPartition4D_pos G hs z.re N).le
  calc (7 / 8 : ℝ) * wilsonPartition4D G s z.re N
      ≤ Real.cos (|z.im| * C) * wilsonPartition4D G s z.re N :=
        mul_le_mul_of_nonneg_right hcos hZ
    _ ≤ ‖wilsonPartition4DComplex G s z N‖ := h

variable {d : ℕ} (ρ : ContUnitaryRep G d)

/-- On the dial the total of the full box is at most the square of the total of the half box. -/
theorem full_le_sq_half_of_nonneg (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 ≤ b) :
    wilsonPartition4D G (charPlaq G ρ) b (boxFull4D L) ≤
      wilsonPartition4D G (charPlaq G ρ) b (boxHalf4D L) ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  have hs := continuous_charPlaq G ρ
  have hA : 0 ≤ swapDefect4D G (charPlaq G ρ) b L :=
    (interfaceICrit_swapDefect4D_char G ρ).hA_nonneg b L
  rw [swapDefect4D_of_nonneg G (charPlaq G ρ) hb hL] at hA
  have hZh := wilsonPartition4D_pos G hs b (boxHalf4D L)
  have hZf := wilsonPartition4D_pos G hs b (boxFull4D L)
  have hlog : Real.log (wilsonPartition4D G (charPlaq G ρ) b (boxFull4D L)) ≤
      Real.log (wilsonPartition4D G (charPlaq G ρ) b (boxHalf4D L) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  exact (Real.log_le_log_iff hZf (pow_pos hZh 2)).mp hlog

/-- **NEAR THE DIAL THE INEQUALITY OF THE TWO TOTALS PERSISTS UP TO THE FACTOR `64/49`.** -/
theorem norm_full_le_mul_sq_norm_half (L : ℕ) [NeZero L] {z : ℂ} (hre : 0 ≤ z.re)
    (hz : |z.im| * (48 * (d : ℝ) * (L : ℝ) ^ 4) ≤ 1 / 2) :
    ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxFull4D L)‖ ≤
      (64 / 49 : ℝ) * ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L)‖ ^ 2 := by
  have hs := continuous_charPlaq G ρ
  have hB : ∀ g : G, |charPlaq G ρ g| ≤ (d : ℝ) := abs_charPlaq_le_dim G ρ
  have h1 := (norm_wilsonPartition4DComplex_le hs hB z (boxFull4D L)).1
  have h2 := full_le_sq_half_of_nonneg ρ L hre
  have hC : ∀ U : Link4D (boxHalf4D L) → G, |plaqSum (charPlaq G ρ) U| ≤
      48 * (d : ℝ) * (L : ℝ) ^ 4 := by
    intro U
    have h := abs_plaqSum_le hB U
    rw [boxHalf4D_prod] at h
    linarith
  have h3 := seven_eighths_mul_le_norm hs (boxHalf4D L) hC hz
  have hZh := (wilsonPartition4D_pos G hs z.re (boxHalf4D L)).le
  have h4 : wilsonPartition4D G (charPlaq G ρ) z.re (boxHalf4D L) ≤
      (8 / 7 : ℝ) * ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L)‖ := by linarith
  have h5 : wilsonPartition4D G (charPlaq G ρ) z.re (boxHalf4D L) ^ 2 ≤
      ((8 / 7 : ℝ) * ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L)‖) ^ 2 :=
    pow_le_pow_left₀ hZh h4 2
  calc ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxFull4D L)‖
      ≤ wilsonPartition4D G (charPlaq G ρ) z.re (boxFull4D L) := h1
    _ ≤ wilsonPartition4D G (charPlaq G ρ) z.re (boxHalf4D L) ^ 2 := h2
    _ ≤ ((8 / 7 : ℝ) * ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L)‖) ^ 2 := h5
    _ = (64 / 49 : ℝ) * ‖wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L)‖ ^ 2 := by
        ring

/-- Near the dial neither total has a zero. -/
theorem half_and_full_ne_zero (L : ℕ) [NeZero L] {z : ℂ}
    (hz : |z.im| * (96 * (d : ℝ) * (L : ℝ) ^ 4) ≤ 1) :
    wilsonPartition4DComplex G (charPlaq G ρ) z (boxHalf4D L) ≠ 0 ∧
      wilsonPartition4DComplex G (charPlaq G ρ) z (boxFull4D L) ≠ 0 := by
  have hs := continuous_charPlaq G ρ
  have hB : ∀ g : G, |charPlaq G ρ g| ≤ (d : ℝ) := abs_charPlaq_le_dim G ρ
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  have hCh : ∀ U : Link4D (boxHalf4D L) → G, |plaqSum (charPlaq G ρ) U| ≤
      48 * (d : ℝ) * (L : ℝ) ^ 4 := by
    intro U
    have h := abs_plaqSum_le hB U
    rw [boxHalf4D_prod] at h
    linarith
  have hCf : ∀ U : Link4D (boxFull4D L) → G, |plaqSum (charPlaq G ρ) U| ≤
      96 * (d : ℝ) * (L : ℝ) ^ 4 := by
    intro U
    have h := abs_plaqSum_le hB U
    rw [boxFull4D_prod] at h
    linarith
  have hprod : 0 ≤ |z.im| * ((d : ℝ) * (L : ℝ) ^ 4) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hd0 hL0)
  have hzf : |z.im| * (96 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2 := by
    linarith [Real.pi_gt_three]
  have hzh : |z.im| * (48 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2 := by
    nlinarith [Real.pi_gt_three, hprod]
  exact ⟨Aperanton.ZeroFreeAlone.complexPartition_ne_zero_of_abs_im_mul_lt G hs (boxHalf4D L)
      hCh hzh,
    Aperanton.ZeroFreeAlone.complexPartition_ne_zero_of_abs_im_mul_lt G hs (boxFull4D L)
      hCf hzf⟩

end Near

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **THE HYPOTHESIS HOLDS ON A DISC ABOUT THE LAST COLD SETTING.** -/
theorem sizes_hypothesis_near_the_dial {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (hrb : r ≤ lastColdOf G L N)
    (hrN : r * (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4) ≤ 1) :
    ∃ P : ZeroFreeLogPairOnBall G L.carrier.wilsonPlaq (lastColdOf G L N) r N,
      ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) r,
        ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D N)‖ ≤
          Real.exp (Real.log (64 / 49)) *
            ‖wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D N)‖ ^ 2 := by
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  have hd0 : (0 : ℝ) ≤ (L.repDim : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
  have hK0 : (0 : ℝ) ≤ (L.repDim : ℝ) * (N : ℝ) ^ 4 := mul_nonneg hd0 hN0
  have him : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) r, |z.im| ≤ r := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := Complex.abs_im_le_norm (z - ((lastColdOf G L N : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact (h.trans hz.le)
  have hre : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) r, 0 ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := Complex.abs_re_le_norm (z - ((lastColdOf G L N : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    have h2 := (abs_le.mp (h.trans hz.le)).1
    linarith
  have hfull : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) r,
      |z.im| * (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4) ≤ 1 := by
    intro z hz
    have h1 := him z hz
    nlinarith [mul_le_mul_of_nonneg_right h1 hK0]
  have hne : ∀ z ∈ Metric.ball ((lastColdOf G L N : ℝ) : ℂ) r,
      wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D N) ≠ 0 ∧
        wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D N) ≠ 0 :=
    fun z hz ↦ half_and_full_ne_zero L.carrier.rep N (hfull z hz)
  obtain ⟨P⟩ := Aperanton.ZerosAccumulate.nonempty_zeroFreeLogPairOnBall_of_ne_zero G hs
    (β₀ := lastColdOf G L N) (R := r) N
    (fun z hz ↦ (hne z hz).1) (fun z hz ↦ (hne z hz).2)
  refine ⟨P, fun z hz ↦ ?_⟩
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 64 / 49)]
  refine norm_full_le_mul_sq_norm_half L.carrier.rep N (hre z hz) ?_
  have h1 := hfull z hz
  linarith

/-- **A GAIN OF THE LAST COLD SETTING UNDER ONE DOUBLING, OF THE ORDER OF THE FOURTH POWER OF
THE SIDE.** -/
theorem lastColdOf_double_gain_fourth_power {N : ℕ} [NeZero N] :
    lastColdOf G L N +
        min (lastColdOf G L N) (1 / (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4)) /
          (31 + 2400 * Real.log (64 / 49)) ≤ lastColdOf G L (2 * N) := by
  have hN : 0 < N := NeZero.pos N
  have hb := lastColdOf_pos G L hN
  have hd : (0 : ℝ) < (L.repDim : ℝ) := by
    have := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK : (0 : ℝ) < 96 * (L.repDim : ℝ) * (N : ℝ) ^ 4 := by positivity
  have hr : 0 < min (lastColdOf G L N) (1 / (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4)) :=
    lt_min hb (one_div_pos.mpr hK)
  have hrN : min (lastColdOf G L N) (1 / (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4)) *
      (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4) ≤ 1 := by
    calc min (lastColdOf G L N) (1 / (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4)) *
          (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4)
        ≤ 1 / (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4) * (96 * (L.repDim : ℝ) * (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = 1 := one_div_mul_cancel hK.ne'
  obtain ⟨P, hP⟩ := sizes_hypothesis_near_the_dial G L hr (min_le_left _ _) hrN
  exact lastColdOf_double_gain_of_sizes G L hr
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64 / 49)) P hP

end Simple

end Aperanton.TwoTotalsNearTheDial4D
