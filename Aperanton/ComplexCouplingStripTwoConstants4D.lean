/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSetStructure4D
import Aperanton.SwapDefectTraceRung4D
import Aperanton.RungOrbitUnboundedCold4D

/-!
# Complex-Coupling Partition Function, Borel-Carathéodory Disc Bounds, and Hadamard Two-Constants
  Strip Interpolation for `swapDefect4D` and `normTrace`
  (`Aperanton.ComplexCouplingStripTwoConstants4D`)

Realizes Campaign Proposition Z (`DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md`, §69.31)
and Row 20 of `HCOMP_ROWS_2026-11-30.md` in Lean 4.35, together with the Hadamard three-lines strip
interpolation bridge to `SwapDefectTraceRung4D.swapDefect4D_rung_of_trace_comparison` (`D30`).

`W = 0`: complex differentiation under the Haar integral, `Complex.borelCaratheodory_zero`
(bounding holomorphic log-partition branches from the upper bound on `‖Z(z)‖` alone, with NO lower
bound hypothesis on `‖Z_full(z)‖`), `Complex.HadamardThreeLines` on vertical strips and composed
with the explicit Möbius-square slit-disc map `Φ(u) = β₀ - r * ((e^{i π u / 2} - 1) /
(e^{i π u / 2} + 1))^2`, and doubly exponential dyadic decay (`Psychrotes.dyadic_decay`,
`SwapDefectEnlargement.carrier_far`).

## What this file proves

* `CCZ1` (`wilsonPartition4DComplex`, `wilsonPartition4DComplex_zero`,
  `wilsonPartition4DComplex_ofReal`, `norm_wilsonPartition4DComplex_le`,
  `differentiable_wilsonPartition4DComplex`): complexified 4D Wilson partition function on `ℂ`,
  entire on `ℂ`, agreeing with `wilsonPartition4D` on `ℝ`, and bounded in modulus by
  `wilsonPartition4D G s z.re N ≤ exp(|z.re| * B * 6 * ∏ N_μ)`.
* `CCZ2` (`ZeroFreeLogPairOnBall`, `borelCaratheodory_complexDefect_ball`): Proposition Z Step 1 —
  if `Z_half` and `Z_full` admit holomorphic log branches `Lh, Lf` on `Metric.ball (β₀ : ℂ) R`
  (`0 ≤ β₀`, `0 < R`), then `Complex.borelCaratheodory_zero` bounds
  `‖(2 * Lh z - Lf z) - swapDefect4D G C.wilsonPlaq β₀ L‖ ≤ 384 * d * L^4 * (β₀ + R) * r / (R - r)`
  on `Metric.closedBall (β₀ : ℂ) r` (`0 ≤ r < R`) with NO lower-bound hypothesis on `‖Z_full‖`.
* `CCZ3` (`hadamard_verticalStrip_twoConstants_real`,
  `swapDefect4D_cold_of_hadamard_excitedTrace`, `slitDiscMap`, `slitDiscMap_mem_closedBall`,
  `slitDiscMap_leftEdge_real`, `slitDiscMap_real_hit`, `complexDefect_slitDisc_twoConstants`):
  Hadamard three-lines interpolation on vertical strips (yielding `hcomp` and `swapDefect4D ≤ 1/80`
  via `SwapDefectTraceRung4D.D30`) and on slit discs `closedBall β₀ r` (bounding `swapDefect4D` at
  every `β₁ ∈ (β₀, β₀ + r)` by `ε ^ (1 - θ) * M_BC ^ θ` from anchor bound `ε` on `[β₀ - r, β₀]`).
* `CCZ4` (`unboundedCold_of_frequent_zeroFree_discs`): Row 20 — if every positive real coupling
  `β* > 0` lies inside `(β₀, β₀ + r)` (`0 ≤ β₀ - r`, `0 < r < R`) of a ball `Metric.ball (β₀ : ℂ) R`
  on which `Z_half` and `Z_full` of side `2^k * M` admit `ZeroFreeLogPairOnBall` for infinitely
  many `k : ℕ`, then `UnboundedCold (swapDefect4D G C.wilsonPlaq)` holds.

## What this file does not prove

No Fisher-zero-free disc or strip is proved for any compact gauge group at intermediate coupling:
every two-constants and `(UNB)` theorem here takes `ZeroFreeLogPairOnBall` or the holomorphic
excited-trace strip bound as an explicit hypothesis. `(UNB)` is not proved; `hoffB` is not proved;
`hseq` and `hmgf` are not proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.UnboundedCold

noncomputable section

/-! ## Section 1 (`CCZ1`). Entire complex-coupling 4D Wilson partition function -/

/-- **`CCZ1` (`wilsonPartition4DComplex`).** Complex-coupling 4D Wilson partition function
    `Z_N(z) = ∫ exp(z * plaqSum s U) dμ_Haar` for `z ∈ ℂ`. -/
def wilsonPartition4DComplex (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (z : ℂ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℂ :=
  ∫ U : Link4D N → G, Complex.exp (z * (plaqSum s U : ℂ)) ∂(linkHaar4D G N)

/-- **`CCZ1` (`wilsonPartition4DComplex_zero`).** At `z = 0`, `Z_N(0) = 1`. -/
theorem wilsonPartition4DComplex_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4DComplex G s 0 N = 1 := by
  unfold wilsonPartition4DComplex
  simp

/-- **`CCZ1` (`wilsonPartition4DComplex_ofReal`).** On the real coupling axis `z = (β : ℂ)`,
    `wilsonPartition4DComplex` coincides with `wilsonPartition4D`. -/
theorem wilsonPartition4DComplex_ofReal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4DComplex G s (β : ℂ) N = (wilsonPartition4D G s β N : ℂ) := by
  unfold wilsonPartition4DComplex wilsonPartition4D
  have hpt : (fun U : Link4D N → G ↦ Complex.exp ((β : ℂ) * (plaqSum s U : ℂ))) =
      fun U ↦ (wilsonBoltzmann4D s β U : ℂ) := by
    funext U
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, wilsonBoltzmann4D_eq_exp_plaqSum]
  rw [hpt]
  exact integral_ofReal

/-- **`CCZ1` (`norm_wilsonPartition4DComplex_le`).** For every `z ∈ ℂ`, the modulus of `Z_N(z)` is
    bounded by the real partition function `Z_N(Re z)` and by `exp(|Re z| * B * 6 * ∏ N_μ)`. -/
theorem norm_wilsonPartition4DComplex_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ g : G, |s g| ≤ B)
    (z : ℂ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ‖wilsonPartition4DComplex G s z N‖ ≤ wilsonPartition4D G s z.re N ∧
    ‖wilsonPartition4DComplex G s z N‖ ≤
      Real.exp (|z.re| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) := by
  have hnorm_pt : ∀ U : Link4D N → G,
      ‖Complex.exp (z * (plaqSum s U : ℂ))‖ = wilsonBoltzmann4D s z.re U := by
    intro U
    rw [Complex.norm_exp, wilsonBoltzmann4D_eq_exp_plaqSum]
    congr 1
    simp [Complex.mul_re]
  have h1 : ‖wilsonPartition4DComplex G s z N‖ ≤ wilsonPartition4D G s z.re N := by
    unfold wilsonPartition4DComplex wilsonPartition4D
    calc ‖∫ U : Link4D N → G, Complex.exp (z * (plaqSum s U : ℂ)) ∂(linkHaar4D G N)‖
        ≤ ∫ U : Link4D N → G, ‖Complex.exp (z * (plaqSum s U : ℂ))‖ ∂(linkHaar4D G N) :=
          norm_integral_le_integral_norm _
      _ = ∫ U : Link4D N → G, wilsonBoltzmann4D s z.re U ∂(linkHaar4D G N) :=
          integral_congr_ae (Eventually.of_forall hnorm_pt)
  have hZ0 : wilsonPartition4D G s 0 N = 1 := by
    unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
    simp
  have h2 := wilsonPartition4D_le_exp_mul hs hB 0 z.re N
  rw [sub_zero, hZ0, mul_one] at h2
  exact ⟨h1, h1.trans h2⟩

/-- **`CCZ1` (`differentiable_wilsonPartition4DComplex`).** `z ↦ wilsonPartition4DComplex G s z N`
    is an entire holomorphic function on `ℂ`. -/
theorem differentiable_wilsonPartition4DComplex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ g : G, |s g| ≤ B)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Differentiable ℂ (fun z : ℂ ↦ wilsonPartition4DComplex G s z N) := by
  intro z₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  set P : ℝ := (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B
  have hP0 : 0 ≤ P := by positivity
  have hcard : (Fintype.card (Plaquette4D N) : ℝ) = 6 * ∏ μ : Fin 4, (N μ : ℝ) := by
    rw [card_plaquette4D]
    push_cast
    rfl
  have hS_bd : ∀ U : Link4D N → G, |plaqSum s U| ≤ P := by
    intro U
    unfold plaqSum
    calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hB _
      _ = P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hS_cont : Continuous (plaqSum (N := N) s) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  set M_bd : ℝ := Real.exp ((‖z₀‖ + 1) * P) * P
  have h_meas : ∀ z : ℂ,
      AEStronglyMeasurable (fun U : Link4D N → G ↦ Complex.exp (z * (plaqSum s U : ℂ)))
        (linkHaar4D G N) :=
    fun z ↦ (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hS_cont))).aestronglyMeasurable
  have h_int0 :
      Integrable (fun U : Link4D N → G ↦ Complex.exp (z₀ * (plaqSum s U : ℂ)))
        (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hS_cont)))
  have h_meas' :
      AEStronglyMeasurable
        (fun U : Link4D N → G ↦
          Complex.exp (z₀ * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ))
        (linkHaar4D G N) :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hS_cont))).mul
        (Complex.continuous_ofReal.comp hS_cont)).aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ z ∈ Metric.ball z₀ 1,
      ‖Complex.exp (z * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ)‖ ≤ M_bd := by
    refine Eventually.of_forall fun U z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by linarith [norm_sub_norm_le z z₀]
    have hre : (z * (plaqSum s U : ℂ)).re ≤ (‖z₀‖ + 1) * P := by
      calc (z * (plaqSum s U : ℂ)).re
          ≤ ‖z * (plaqSum s U : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |plaqSum s U| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * P :=
            mul_le_mul hzn (hS_bd U) (abs_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.mpr hre) (hS_bd U) (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (plaqSum s U : ℂ)))
        (Complex.exp (z * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ)) z := by
    refine Eventually.of_forall fun U z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ w * (plaqSum s U : ℂ)) (plaqSum s U : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (plaqSum s U : ℂ)
    exact hlin.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall h_meas) h_int0 h_meas'
    h_bound (integrable_const M_bd) h_diff).2.differentiableAt

/-! ## Section 2 (`CCZ2`). Borel-Carathéodory zero-free disc bound (Proposition Z Step 1) -/

/-- **`CCZ2` (`ZeroFreeLogPairOnBall`).** Witness that on `Metric.ball (β₀ : ℂ) R`, the half-box
    and full-box complex Wilson partition functions of side `L` admit holomorphic logarithm
    branches `Lh, Lf` normalized to the real `Real.log` along the positive real diameter. -/
structure ZeroFreeLogPairOnBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ R : ℝ) (L : ℕ) [NeZero L] where
  Lh : ℂ → ℂ
  Lf : ℂ → ℂ
  diff_Lh : DifferentiableOn ℂ Lh (Metric.ball (β₀ : ℂ) R)
  diff_Lf : DifferentiableOn ℂ Lf (Metric.ball (β₀ : ℂ) R)
  exp_Lh : ∀ z ∈ Metric.ball (β₀ : ℂ) R,
    Complex.exp (Lh z) = wilsonPartition4DComplex G s z (boxHalf4D L)
  exp_Lf : ∀ z ∈ Metric.ball (β₀ : ℂ) R,
    Complex.exp (Lf z) = wilsonPartition4DComplex G s z (boxFull4D L)
  real_Lh : ∀ b ∈ Ioo (β₀ - R) (β₀ + R), 0 ≤ b →
    Lh (b : ℂ) = (Real.log (wilsonPartition4D G s b (boxHalf4D L)) : ℂ)
  real_Lf : ∀ b ∈ Ioo (β₀ - R) (β₀ + R), 0 ≤ b →
    Lf (b : ℂ) = (Real.log (wilsonPartition4D G s b (boxFull4D L)) : ℂ)

/-- Holomorphic complex swap defect `2 Lh(z) - Lf(z)` associated to `ZeroFreeLogPairOnBall`. -/
def ZeroFreeLogPairOnBall.complexDefect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} {β₀ R : ℝ} {L : ℕ} [NeZero L]
    (P : ZeroFreeLogPairOnBall G s β₀ R L) (z : ℂ) : ℂ :=
  2 * P.Lh z - P.Lf z

theorem ZeroFreeLogPairOnBall.complexDefect_ofReal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} {β₀ R : ℝ} {L : ℕ} [NeZero L]
    (P : ZeroFreeLogPairOnBall G s β₀ R L)
    {b : ℝ} (hb_mem : b ∈ Ioo (β₀ - R) (β₀ + R)) (hb0 : 0 ≤ b) :
    P.complexDefect (b : ℂ) = (swapDefect4D G s b L : ℂ) := by
  have hL : 0 < L := NeZero.pos L
  unfold ZeroFreeLogPairOnBall.complexDefect
  rw [P.real_Lh b hb_mem hb0, P.real_Lf b hb_mem hb0, swapDefect4D_of_nonneg G s hb0 hL]
  push_cast
  ring

/-- **`CCZ2` (`borelCaratheodory_complexDefect_ball`).** Proposition Z Step 1: on any concentric
    closed ball `Metric.closedBall (β₀ : ℂ) r` (`0 ≤ r < R`), `Complex.borelCaratheodory_zero`
    bounds `‖(2 Lh z - Lf z) - swapDefect4D β₀ L‖ ≤ 384 * d * L^4 * (β₀ + R) * r / (R - r)` using
    ONLY the unconditional upper bound on `‖Z_half‖` and `‖Z_full‖` (no lower bound on `‖Z_full‖`
    is needed). -/
theorem borelCaratheodory_complexDefect_ball
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r : ℝ} (hβ₀ : 0 ≤ β₀) (hR : 0 < R) (_hr0 : 0 ≤ r) (hrR : r < R)
    (L : ℕ) [NeZero L]
    (P : ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R L) :
    ∀ z ∈ Metric.closedBall (β₀ : ℂ) r,
      ‖P.complexDefect z - (swapDefect4D G C.wilsonPlaq β₀ L : ℂ)‖ ≤
        384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
  have hL : 0 < L := NeZero.pos L
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hB : ∀ g : G, |C.wilsonPlaq g| ≤ (d : ℝ) := abs_charPlaq_le_dim G C.rep
  have hprod_h : (6 * ∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 48 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have hprod_f : (6 * ∏ μ : Fin 4, (boxFull4D L μ : ℝ)) = 96 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  set Mh : ℝ := 48 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R)
  set Mf : ℝ := 96 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R)
  have hMh_pos : 0 < Mh := by positivity
  have hMf_pos : 0 < Mf := by positivity
  have hβ₀_mem : β₀ ∈ Ioo (β₀ - R) (β₀ + R) := ⟨by linarith, by linarith⟩
  have hZh_ge1 : 1 ≤ wilsonPartition4D G C.wilsonPlaq β₀ (boxHalf4D L) :=
    one_le_wilsonPartition4D_of_mean_zero hs (boxHalf4D L)
      (fun p ↦ carrier_plaquette_mean_zero C p (boxHalf4D_snd_gt_one hL p.2)) β₀
  have hZf_ge1 : 1 ≤ wilsonPartition4D G C.wilsonPlaq β₀ (boxFull4D L) :=
    one_le_wilsonPartition4D_of_mean_zero hs (boxFull4D L)
      (fun p ↦ carrier_plaquette_mean_zero C p (boxFull4D_snd_gt_one hL p.2)) β₀
  have hLh0_nn : 0 ≤ (P.Lh (β₀ : ℂ)).re := by
    rw [P.real_Lh β₀ hβ₀_mem hβ₀, Complex.ofReal_re]
    exact Real.log_nonneg hZh_ge1
  have hLf0_nn : 0 ≤ (P.Lf (β₀ : ℂ)).re := by
    rw [P.real_Lf β₀ hβ₀_mem hβ₀, Complex.ofReal_re]
    exact Real.log_nonneg hZf_ge1
  let gh : ℂ → ℂ := fun w ↦ P.Lh ((β₀ : ℂ) + w) - P.Lh (β₀ : ℂ)
  let gf : ℂ → ℂ := fun w ↦ P.Lf ((β₀ : ℂ) + w) - P.Lf (β₀ : ℂ)
  have hgh_diff : DifferentiableOn ℂ gh (Metric.ball 0 R) := by
    refine (P.diff_Lh.comp (differentiable_id.const_add (β₀ : ℂ)).differentiableOn ?_).sub
      (differentiableOn_const _)
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hgf_diff : DifferentiableOn ℂ gf (Metric.ball 0 R) := by
    refine (P.diff_Lf.comp (differentiable_id.const_add (β₀ : ℂ)).differentiableOn ?_).sub
      (differentiableOn_const _)
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hgh_re : Set.MapsTo gh (Metric.ball 0 R) {w : ℂ | w.re ≤ Mh} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hmem : (β₀ : ℂ) + w ∈ Metric.ball (β₀ : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw
    have hexp := P.exp_Lh ((β₀ : ℂ) + w) hmem
    have hnorm := (norm_wilsonPartition4DComplex_le hs hB ((β₀ : ℂ) + w) (boxHalf4D L)).2
    rw [← hexp, Complex.norm_exp, hprod_h] at hnorm
    have hle_exp : (P.Lh ((β₀ : ℂ) + w)).re ≤ |((β₀ : ℂ) + w).re| * (d : ℝ) * (48 * (L : ℝ) ^ 4) :=
      Real.exp_le_exp.mp hnorm
    have habs_re : |((β₀ : ℂ) + w).re| ≤ β₀ + R := by
      rw [Complex.add_re, Complex.ofReal_re]
      have hw_re : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h1 : β₀ + w.re ≤ β₀ + R := by linarith [le_abs_self w.re, hw_re]
      have h2 : -(β₀ + R) ≤ β₀ + w.re := by linarith [neg_abs_le w.re, hw_re]
      exact abs_le.mpr ⟨h2, h1⟩
    have hLh_le : (P.Lh ((β₀ : ℂ) + w)).re ≤ Mh := by
      calc (P.Lh ((β₀ : ℂ) + w)).re
          ≤ |((β₀ : ℂ) + w).re| * (d : ℝ) * (48 * (L : ℝ) ^ 4) := hle_exp
        _ ≤ (β₀ + R) * (d : ℝ) * (48 * (L : ℝ) ^ 4) := by
            gcongr
        _ = Mh := by dsimp [Mh]; ring
    change (P.Lh ((β₀ : ℂ) + w) - P.Lh (β₀ : ℂ)).re ≤ Mh
    rw [Complex.sub_re]
    linarith
  have hgf_re : Set.MapsTo gf (Metric.ball 0 R) {w : ℂ | w.re ≤ Mf} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hmem : (β₀ : ℂ) + w ∈ Metric.ball (β₀ : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw
    have hexp := P.exp_Lf ((β₀ : ℂ) + w) hmem
    have hnorm := (norm_wilsonPartition4DComplex_le hs hB ((β₀ : ℂ) + w) (boxFull4D L)).2
    rw [← hexp, Complex.norm_exp, hprod_f] at hnorm
    have hle_exp : (P.Lf ((β₀ : ℂ) + w)).re ≤ |((β₀ : ℂ) + w).re| * (d : ℝ) * (96 * (L : ℝ) ^ 4) :=
      Real.exp_le_exp.mp hnorm
    have habs_re : |((β₀ : ℂ) + w).re| ≤ β₀ + R := by
      rw [Complex.add_re, Complex.ofReal_re]
      have hw_re : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h1 : β₀ + w.re ≤ β₀ + R := by linarith [le_abs_self w.re, hw_re]
      have h2 : -(β₀ + R) ≤ β₀ + w.re := by linarith [neg_abs_le w.re, hw_re]
      exact abs_le.mpr ⟨h2, h1⟩
    have hLf_le : (P.Lf ((β₀ : ℂ) + w)).re ≤ Mf := by
      calc (P.Lf ((β₀ : ℂ) + w)).re
          ≤ |((β₀ : ℂ) + w).re| * (d : ℝ) * (96 * (L : ℝ) ^ 4) := hle_exp
        _ ≤ (β₀ + R) * (d : ℝ) * (96 * (L : ℝ) ^ 4) := by
            gcongr
        _ = Mf := by dsimp [Mf]; ring
    change (P.Lf ((β₀ : ℂ) + w) - P.Lf (β₀ : ℂ)).re ≤ Mf
    rw [Complex.sub_re]
    linarith
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set w : ℂ := z - (β₀ : ℂ)
  have hw_le : ‖w‖ ≤ r := hz
  have hw_ball : w ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw_le hrR
  have hbch := Complex.borelCaratheodory_zero hMh_pos hgh_diff hgh_re hR hw_ball
    (by simp [gh])
  have hbcf := Complex.borelCaratheodory_zero hMf_pos hgf_diff hgf_re hR hw_ball
    (by simp [gf])
  have hquo_mono : ‖w‖ / (R - ‖w‖) ≤ r / (R - r) := by
    have hRr : 0 < R - r := sub_pos.mpr hrR
    have hRw : 0 < R - ‖w‖ := by linarith
    rw [div_le_div_iff₀ hRw hRr]
    nlinarith [norm_nonneg w]
  have hbch' : ‖gh w‖ ≤ 2 * Mh * r / (R - r) := by
    calc ‖gh w‖ ≤ 2 * Mh * ‖w‖ / (R - ‖w‖) := hbch
      _ = 2 * Mh * (‖w‖ / (R - ‖w‖)) := by ring
      _ ≤ 2 * Mh * (r / (R - r)) := mul_le_mul_of_nonneg_left hquo_mono (by positivity)
      _ = 2 * Mh * r / (R - r) := by ring
  have hbcf' : ‖gf w‖ ≤ 2 * Mf * r / (R - r) := by
    calc ‖gf w‖ ≤ 2 * Mf * ‖w‖ / (R - ‖w‖) := hbcf
      _ = 2 * Mf * (‖w‖ / (R - ‖w‖)) := by ring
      _ ≤ 2 * Mf * (r / (R - r)) := mul_le_mul_of_nonneg_left hquo_mono (by positivity)
      _ = 2 * Mf * r / (R - r) := by ring
  have hbw : (β₀ : ℂ) + w = z := add_sub_cancel (β₀ : ℂ) z
  have hdef0 := P.complexDefect_ofReal hβ₀_mem hβ₀
  have hdecomp : P.complexDefect z - (swapDefect4D G C.wilsonPlaq β₀ L : ℂ) =
      2 * gh w - gf w := by
    rw [← hdef0]
    unfold ZeroFreeLogPairOnBall.complexDefect
    dsimp only [gh, gf]
    rw [hbw]
    ring
  rw [hdecomp]
  calc ‖2 * gh w - gf w‖
      ≤ ‖2 * gh w‖ + ‖gf w‖ := norm_sub_le _ _
    _ = 2 * ‖gh w‖ + ‖gf w‖ := by rw [norm_mul, Complex.norm_ofNat]
    _ ≤ 2 * (2 * Mh * r / (R - r)) + 2 * Mf * r / (R - r) := by linarith
    _ = 384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
        dsimp [Mh, Mf]
        ring

/-! ## Section 3 (`CCZ3`). Hadamard vertical-strip & Möbius-square slit-disc two-constants -/

/-- **`CCZ3` (`hadamard_verticalStrip_twoConstants_real`).** Real-axis specialization of
    `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`. -/
theorem hadamard_verticalStrip_twoConstants_real {f : ℂ → ℂ} {a b l u β₁ : ℝ}
    (hul : l < u) (hβ₁ : β₁ ∈ Icc l u)
    (hd : DiffContOnCl ℂ f (Complex.HadamardThreeLines.verticalStrip l u))
    (hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip l u))
    (ha : ∀ z ∈ Complex.re ⁻¹' {l}, ‖f z‖ ≤ a)
    (hb : ∀ z ∈ Complex.re ⁻¹' {u}, ‖f z‖ ≤ b) :
    ‖f (β₁ : ℂ)‖ ≤ a ^ (1 - (β₁ - l) / (u - l)) * b ^ ((β₁ - l) / (u - l)) := by
  have hz : (β₁ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
    simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hβ₁
  simpa using Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hul hz hd hB ha hb

/-- **`CCZ3` (`swapDefect4D_cold_of_hadamard_excitedTrace`).** Hadamard vertical-strip bridge to
    `SwapDefectTraceRung4D.swapDefect4D_rung_of_trace_comparison` (`D30` / `hcomp`): if at each
    large truncation `K` the excited trace `normTrace G (slice4 N) R · K (2 * N) - 1` extends to a
    bounded holomorphic function on `verticalStrip β₀ β₂` (`0 ≤ β₀ ≤ β' ≤ β₂`, `β₀ < β₂`) whose
    two-constants bound `a_K ^ (1 - θ) * b_K ^ θ` is at most `normTrace G (slice4 N) R β K N - 1`,
    then `A(β, N) ≤ 1 / 900` implies `A(β', 2 * N) ≤ 1 / 80`. -/
theorem swapDefect4D_cold_of_hadamard_excitedTrace
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {β β₀ β' β₂ : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (h02 : β₀ < β₂) (hβ'mem : β' ∈ Icc β₀ β₂)
    (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (E : ℕ → ℂ → ℂ) (a_bd b_bd : ℕ → ℝ)
    (hstrip : ∀ᶠ K : ℕ in atTop,
      DiffContOnCl ℂ (E K) (Complex.HadamardThreeLines.verticalStrip β₀ β₂) ∧
      BddAbove ((norm ∘ E K) '' Complex.HadamardThreeLines.verticalClosedStrip β₀ β₂) ∧
      E K (β' : ℂ) = ((normTrace G (slice4 N) R β' K (2 * N) - 1 : ℝ) : ℂ) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₀}, ‖E K z‖ ≤ a_bd K) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₂}, ‖E K z‖ ≤ b_bd K) ∧
      a_bd K ^ (1 - (β' - β₀) / (β₂ - β₀)) * b_bd K ^ ((β' - β₀) / (β₂ - β₀)) ≤
        normTrace G (slice4 N) R β K N - 1) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  refine swapDefect4D_rung_of_trace_comparison G R hβ hβ' N hA ?_
  filter_upwards [hstrip] with K ⟨hd, hB, hval, ha, hb, hinterp⟩
  have hnorm := hadamard_verticalStrip_twoConstants_real h02 hβ'mem hd hB ha hb
  rw [hval, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hle : normTrace G (slice4 N) R β' K (2 * N) - 1 ≤
      normTrace G (slice4 N) R β K N - 1 :=
    (le_abs_self _).trans (hnorm.trans hinterp)
  linarith

/-- First-quadrant exponential `exp(i (π / 2) u)` mapping `verticalClosedStrip 0 1` into
    `{ζ : ℂ | 0 ≤ ζ.re}`. -/
def stripQuad (u : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * u)

/-- Cayley transform `(stripQuad u - 1) / (stripQuad u + 1)` mapping `verticalClosedStrip 0 1`
    into the closed unit disc `‖w‖ ≤ 1`. -/
def stripMobius (u : ℂ) : ℂ :=
  (stripQuad u - 1) / (stripQuad u + 1)

/-- **`CCZ3` (`slitDiscMap`).** Explicit Möbius-square conformal map
    `Φ(u) = β₀ - r * (stripMobius u)^2` sending `verticalClosedStrip 0 1` into
    `Metric.closedBall (β₀ : ℂ) r`, the left edge `Re u = 0` into `[β₀ - r, β₀]`, and real
    `θ ∈ (0, 1)` onto `(β₀, β₀ + r)`. -/
def slitDiscMap (β₀ r : ℝ) (u : ℂ) : ℂ :=
  (β₀ : ℂ) - (r : ℂ) * stripMobius u ^ 2

theorem stripQuad_re_nonneg {u : ℂ} (hu : u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    0 ≤ (stripQuad u).re := by
  simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hu
  unfold stripQuad
  rw [Complex.exp_re]
  have him : (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * u).im = Real.pi / 2 * u.re := by
    simp [Complex.mul_im]
  rw [him]
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 2 * u.re) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, hu.1, hu.2]
  exact mul_nonneg (Real.exp_pos _).le hcos_nn

theorem stripQuad_add_one_ne_zero {u : ℂ}
    (hu : u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    stripQuad u + 1 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [stripQuad_re_nonneg hu]

theorem norm_stripMobius_le_one {u : ℂ}
    (hu : u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖stripMobius u‖ ≤ 1 := by
  have hre := stripQuad_re_nonneg hu
  have hne := stripQuad_add_one_ne_zero hu
  have hpos_den : 0 < ‖stripQuad u + 1‖ := norm_pos_iff.mpr hne
  unfold stripMobius
  rw [norm_div, div_le_one hpos_den]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith

/-- **`CCZ3` (`slitDiscMap_mem_closedBall`).** `slitDiscMap β₀ r` maps all of
    `verticalClosedStrip 0 1` into `Metric.closedBall (β₀ : ℂ) r` (`0 ≤ r`). -/
theorem slitDiscMap_mem_closedBall (β₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) {u : ℂ}
    (hu : u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    slitDiscMap β₀ r u ∈ Metric.closedBall (β₀ : ℂ) r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  unfold slitDiscMap
  have heq : (β₀ : ℂ) - (r : ℂ) * stripMobius u ^ 2 - (β₀ : ℂ) =
      -((r : ℂ) * stripMobius u ^ 2) := by ring
  rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_pow]
  have hm := norm_stripMobius_le_one hu
  have hm2 : ‖stripMobius u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (stripMobius u)]
  nlinarith

/-- **`CCZ3` (`slitDiscMap_leftEdge_real`).** On the left boundary `Re u = 0`, `slitDiscMap β₀ r u`
    is a real coupling in the anchor interval `Icc (β₀ - r) β₀` (`0 ≤ r`). -/
theorem slitDiscMap_leftEdge_real (β₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) {u : ℂ}
    (hu : u ∈ Complex.re ⁻¹' {(0 : ℝ)}) :
    ∃ b ∈ Icc (β₀ - r) β₀, slitDiscMap β₀ r u = (b : ℂ) := by
  have hu0 : u.re = 0 := hu
  set t : ℝ := Real.exp (-(Real.pi / 2 * u.im))
  have ht : 0 < t := Real.exp_pos _
  have hquad : stripQuad u = (t : ℂ) := by
    unfold stripQuad
    have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * u =
        ((-(Real.pi / 2 * u.im) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hu0]
    rw [harg, ← Complex.ofReal_exp]
  have ht1_pos : 0 < t + 1 := by linarith
  set q : ℝ := (t - 1) / (t + 1)
  have hmob : stripMobius u = (q : ℂ) := by
    unfold stripMobius
    rw [hquad]
    dsimp [q]
    push_cast
    rfl
  have hq2_le1 : q ^ 2 ≤ 1 := by
    have hsub : (t - 1) ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
    have hdiv : ((t - 1) / (t + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (pow_pos ht1_pos 2)]
      exact hsub
    exact hdiv
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  refine ⟨β₀ - r * q ^ 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  unfold slitDiscMap
  rw [hmob]
  push_cast
  ring

/-- **`CCZ3` (`slitDiscMap_real_hit`).** Every real coupling `β₁ ∈ Ioo β₀ (β₀ + r)` (`0 < r`) is
    achieved at the explicit real parameter
    `θ = (4 / π) * arctan (sqrt ((β₁ - β₀) / r)) ∈ Ioo 0 1` as `slitDiscMap β₀ r (θ : ℂ) = β₁`. -/
theorem slitDiscMap_real_hit (β₀ : ℝ) {r β₁ : ℝ} (hr : 0 < r) (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r)) :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
    θ ∈ Ioo 0 1 ∧ slitDiscMap β₀ r (θ : ℂ) = (β₁ : ℂ) := by
  intro θ
  have hsub_pos : 0 < β₁ - β₀ := sub_pos.mpr hβ₁.1
  have hsub_lt : β₁ - β₀ < r := by linarith [hβ₁.2]
  have hq_pos : 0 < (β₁ - β₀) / r := div_pos hsub_pos hr
  have hq_lt1 : (β₁ - β₀) / r < 1 := (div_lt_one hr).mpr hsub_lt
  set s : ℝ := Real.sqrt ((β₁ - β₀) / r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_pos.le hq_lt1
  set α : ℝ := Real.arctan s
  have hα_pos : 0 < α := Real.arctan_pos.mpr hs_pos
  have harc_mono : StrictMono Real.arctan := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    rw [(Real.hasDerivAt_arctan x).deriv]
    positivity
  have hα_lt : α < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact harc_mono hs_lt1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := mul_pos (div_pos (by norm_num) hpi_pos) hα_pos
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    have h1 : (4 / Real.pi) * α < (4 / Real.pi) * (Real.pi / 4) :=
      mul_lt_mul_of_pos_left hα_lt (div_pos (by norm_num) hpi_pos)
    have h2 : (4 / Real.pi) * (Real.pi / 4) = 1 := by
      have hne : Real.pi ≠ 0 := hpi_pos.ne'
      field_simp
    linarith
  refine ⟨⟨hθ_pos, hθ_lt1⟩, ?_⟩
  have hangle : Real.pi / 2 * θ = 2 * α := by
    dsimp only [θ]
    have hne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
    ring
  have hquad : stripQuad (θ : ℂ) = (Real.cos (2 * α) : ℂ) + (Real.sin (2 * α) : ℂ) * Complex.I := by
    unfold stripQuad
    have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (θ : ℂ) =
        ((2 * α : ℝ) : ℂ) * Complex.I := by
      rw [← hangle]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_pos : 0 < Real.cos α := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hden_ne : stripQuad (θ : ℂ) + 1 ≠ 0 :=
    stripQuad_add_one_ne_zero ⟨hθ_pos.le, hθ_lt1.le⟩
  have hmob : stripMobius (θ : ℂ) = Complex.I * (s : ℂ) := by
    have htan : Real.tan α = s := Real.tan_arctan s
    have hs_mul_r : s * Real.cos α = Real.sin α := by
      rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
    have hs_mul : (s : ℂ) * (Real.cos α : ℂ) = (Real.sin α : ℂ) := by
      exact_mod_cast hs_mul_r
    have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq α
    have hc_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    unfold stripMobius
    rw [div_eq_iff hden_ne, hquad, Real.cos_two_mul', Real.sin_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    apply mul_right_cancel₀ hc_ne
    calc ((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 +
            2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.I - 1) * (Real.cos α : ℂ)
        = ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) *
            (((Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2) - 1) -
          2 * (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ) * (Complex.I ^ 2 + 1) +
          Complex.I * (Real.sin α : ℂ) *
            ((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 +
              2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.I + 1) := by ring
      _ = Complex.I * ((s : ℂ) * (Real.cos α : ℂ)) *
            ((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 +
              2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.I + 1) := by
          rw [hsc, Complex.I_sq, hs_mul]
          ring
      _ = Complex.I * (s : ℂ) *
            ((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 +
              2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) * Complex.I + 1) * (Real.cos α : ℂ) := by
          ring
  have hs2 : r * s ^ 2 = β₁ - β₀ := by
    dsimp [s]
    rw [Real.sq_sqrt hq_pos.le, mul_div_cancel₀ _ hr.ne']
  unfold slitDiscMap
  rw [hmob, mul_pow, Complex.I_sq]
  have hcalc : (β₀ : ℂ) - (r : ℂ) * (-1 * (s : ℂ) ^ 2) = ((β₀ + r * s ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcalc]
  congr 1
  linarith [hs2]

theorem diffContOnCl_slitDiscMap (β₀ r : ℝ) :
    DiffContOnCl ℂ (slitDiscMap β₀ r) (Complex.HadamardThreeLines.verticalStrip 0 1) := by
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    closure_minimal
      (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hdiff_quad : Differentiable ℂ stripQuad := by
    unfold stripQuad
    exact ((differentiable_id.const_mul (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))).cexp
  have hdiff_at : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      DifferentiableAt ℂ (slitDiscMap β₀ r) z := by
    intro z hz
    unfold slitDiscMap stripMobius
    have hmob_d : DifferentiableAt ℂ
        (fun w ↦ (stripQuad w - 1) / (stripQuad w + 1)) z :=
      ((hdiff_quad z).sub (differentiableAt_const 1)).div
        ((hdiff_quad z).add (differentiableAt_const 1))
        (stripQuad_add_one_ne_zero hz)
    exact (differentiableAt_const (β₀ : ℂ)).sub ((hmob_d.pow 2).const_mul (r : ℂ))
  refine ⟨fun z hz ↦ (hdiff_at z ⟨hz.1.le, hz.2.le⟩).differentiableWithinAt,
    fun z hz ↦ (hdiff_at z (hcl_sub hz)).continuousAt.continuousWithinAt⟩

/-- **`CCZ3` (`complexDefect_slitDisc_twoConstants`).** Proposition Z Step 2: if `Z_half` and
    `Z_full` admit `ZeroFreeLogPairOnBall` on `Metric.ball (β₀ : ℂ) R` (`0 < r < R`, `0 ≤ β₀ - r`)
    and `swapDefect4D G C.wilsonPlaq b L ≤ ε` on the real anchor `Icc (β₀ - r) β₀`, then for every
    `β₁ ∈ Ioo β₀ (β₀ + r)` we have
    `swapDefect4D G C.wilsonPlaq β₁ L ≤ ε ^ (1 - θ) * M_BC ^ θ`
    with `θ = (4 / π) * arctan (sqrt ((β₁ - β₀) / r)) ∈ Ioo 0 1`. -/
theorem complexDefect_slitDisc_twoConstants
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r β₁ ε : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R)
    (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r)) (L : ℕ) [NeZero L]
    (P : ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R L)
    (hanchor : ∀ b ∈ Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b L ≤ ε) :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
    let M_BC := swapDefect4D G C.wilsonPlaq β₀ L +
      384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r)
    θ ∈ Ioo 0 1 ∧
      swapDefect4D G C.wilsonPlaq β₁ L ≤ ε ^ (1 - θ) * M_BC ^ θ := by
  intro θ M_BC
  have hβ₀ : 0 ≤ β₀ := by linarith
  have hR : 0 < R := lt_trans hr hrR
  have hIC := C.interfaceICrit_swapDefect4D
  obtain ⟨hθ, hhit⟩ := slitDiscMap_real_hit β₀ hr hβ₁
  refine ⟨hθ, ?_⟩
  let g : ℂ → ℂ := fun u ↦ P.complexDefect (slitDiscMap β₀ r u)
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    closure_minimal
      (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hmaps_ball : ∀ u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      slitDiscMap β₀ r u ∈ Metric.ball (β₀ : ℂ) R := fun u hu ↦
    Metric.closedBall_subset_ball hrR (slitDiscMap_mem_closedBall β₀ hr.le hu)
  have hA_diff : DifferentiableOn ℂ P.complexDefect (Metric.ball (β₀ : ℂ) R) :=
    (P.diff_Lh.const_mul 2).sub P.diff_Lf
  have hg_dc : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hdc_map := diffContOnCl_slitDiscMap β₀ r
    refine ⟨hA_diff.comp hdc_map.differentiableOn fun u hu ↦ hmaps_ball u ⟨hu.1.le, hu.2.le⟩, ?_⟩
    intro u hu
    have hpt_ball := hmaps_ball u (hcl_sub hu)
    have hA_cont := (hA_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hpt_ball)).continuousAt
    exact hA_cont.comp_continuousWithinAt (hdc_map.continuousOn u hu)
  have hBC_all : ∀ u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖g u‖ ≤ M_BC := by
    intro u hu
    have hbc := borelCaratheodory_complexDefect_ball C hβ₀ hR hr.le hrR L P
      (slitDiscMap β₀ r u) (slitDiscMap_mem_closedBall β₀ hr.le hu)
    have hA0_nn : 0 ≤ swapDefect4D G C.wilsonPlaq β₀ L := hIC.hA_nonneg β₀ L
    have htri : ‖g u‖ ≤
        ‖P.complexDefect (slitDiscMap β₀ r u) - (swapDefect4D G C.wilsonPlaq β₀ L : ℂ)‖ +
          ‖(swapDefect4D G C.wilsonPlaq β₀ L : ℂ)‖ :=
      norm_le_norm_sub_add _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0_nn] at htri
    dsimp [M_BC]
    linarith
  have hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨M_BC, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hBC_all u hu
  have hg_left : ∀ u ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖g u‖ ≤ ε := by
    intro u hu
    obtain ⟨b, hb_mem, hmap_eq⟩ := slitDiscMap_leftEdge_real β₀ hr.le hu
    have hb0 : 0 ≤ b := by linarith [hb_mem.1]
    have hb_open : b ∈ Ioo (β₀ - R) (β₀ + R) := ⟨by linarith [hb_mem.1], by linarith [hb_mem.2]⟩
    dsimp [g]
    rw [hmap_eq, P.complexDefect_ofReal hb_open hb0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hIC.hA_nonneg b L)]
    exact hanchor b hb_mem
  have hg_right : ∀ u ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖g u‖ ≤ M_BC := by
    intro u hu
    have hu_mem : u ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
      have h1 : u.re = 1 := hu
      simp [Complex.HadamardThreeLines.verticalClosedStrip, h1]
    exact hBC_all u hu_mem
  have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, Complex.ofReal_re,
      mem_Icc]
    exact ⟨hθ.1.le, hθ.2.le⟩
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    g hθ_mem hg_dc hg_bdd hg_left hg_right
  simp only [Complex.ofReal_re] at hhad
  have hβ₁0 : 0 ≤ β₁ := by linarith [hβ₁.1]
  have hβ₁_open : β₁ ∈ Ioo (β₀ - R) (β₀ + R) := ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩
  have hgθ : g (θ : ℂ) = (swapDefect4D G C.wilsonPlaq β₁ L : ℂ) := by
    dsimp [g]
    rw [hhit]
    exact P.complexDefect_ofReal hβ₁_open hβ₁0
  rw [hgθ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hIC.hA_nonneg β₁ L)] at hhad
  exact hhad

/-! ## Section 4 (`CCZ4`). `(UNB)` from zero-free discs on infinitely many dyadic sides (Row 20) -/

/-- Auxiliary doubly-exponential vs polynomial limit: for `0 < q < 1`, `0 < α`, `0 < θ`, `0 ≤ C₀`,
    `0 ≤ C₁`, `(C₀ * q ^ (2 ^ n)) ^ α * (1 + C₁ * 16 ^ n) ^ θ → 0` as `n → ∞`. -/
lemma tendsto_doublyExp_mul_exp_zero {q α θ C₀ C₁ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α) (hθ : 0 < θ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    Tendsto (fun n : ℕ ↦ (C₀ * q ^ (2 ^ n)) ^ α * (1 + C₁ * (16 : ℝ) ^ n) ^ θ)
      atTop (𝓝 0) := by
  set c : ℝ := -Real.log q * α
  have hc : 0 < c := mul_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hα
  set K : ℝ := (1 + C₁) * 16
  have hK1 : 1 ≤ K := by nlinarith
  have hK_pos : 0 < K := by positivity
  have hlin_le : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ']
      push_cast
      linarith
  have hquad_le : ∀ m : ℕ, (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hlin_le m
      rw [pow_succ']
      push_cast
      linarith
  have hdom : Tendsto
      (fun n : ℕ ↦ C₀ ^ α * K ^ θ * Real.exp ((n : ℝ) * (θ * Real.log K) - c * (2 : ℝ) ^ n))
      atTop (𝓝 0) := by
    set B : ℝ := θ * Real.log K
    have hexp_bot : Tendsto (fun n : ℕ ↦ (n : ℝ) * B - c * (2 : ℝ) ^ n) atTop atBot := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (|B| / c + 1) + 1)
      have hlin_bot : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      refine tendsto_atBot_mono' _ ?_ hlin_bot
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hn_gt : 2 * (|B| / c + 1) + 1 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
      have hn1_ge : 2 * (|B| / c + 1) ≤ (n : ℝ) - 1 := by linarith
      have hc_mul : |B| + c ≤ c * (((n : ℝ) - 1) / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hn1_ge hc.le
        have hkey : c * (2 * (|B| / c + 1)) = 2 * (|B| + c) := by
          have hc_ne : c ≠ 0 := hc.ne'
          field_simp
        linarith
      have hcn : (|B| + c) * (n : ℝ) ≤ c * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
        have hm := mul_le_mul_of_nonneg_right hc_mul (Nat.cast_nonneg n)
        linarith
      have hc2 : c * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ c * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (hquad_le n) hc.le
      have hBn : (n : ℝ) * B ≤ |B| * (n : ℝ) := by
        rw [mul_comm (n : ℝ) B]
        exact mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : (0 : ℝ) ≤ (n : ℝ))
      linarith
    have h0 := Real.tendsto_exp_atBot.comp hexp_bot
    simpa using h0.const_mul (C₀ ^ α * K ^ θ)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hdom
  have h16_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hbase_bd : 1 + C₁ * (16 : ℝ) ^ n ≤ K * (16 : ℝ) ^ n := by
    dsimp [K]
    nlinarith
  have hKn : K * (16 : ℝ) ^ n ≤ K ^ (n + 1) := by
    have h16K : (16 : ℝ) ≤ K := by dsimp [K]; nlinarith
    have hp : (16 : ℝ) ^ n ≤ K ^ n := pow_le_pow_left₀ (by norm_num) h16K n
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hp hK_pos.le
  have hpow2 : (1 + C₁ * (16 : ℝ) ^ n) ^ θ ≤ K ^ θ * Real.exp ((n : ℝ) * (θ * Real.log K)) := by
    calc (1 + C₁ * (16 : ℝ) ^ n) ^ θ
        ≤ (K ^ (n + 1)) ^ θ :=
          Real.rpow_le_rpow (by positivity) (hbase_bd.trans hKn) hθ.le
      _ = K ^ (((n + 1 : ℕ) : ℝ) * θ) := by
          rw [← Real.rpow_natCast K (n + 1), ← Real.rpow_mul hK_pos.le]
      _ = K ^ θ * K ^ ((n : ℝ) * θ) := by
          push_cast
          rw [add_mul, one_mul, add_comm, Real.rpow_add hK_pos]
      _ = K ^ θ * Real.exp ((n : ℝ) * (θ * Real.log K)) := by
          congr 1
          rw [Real.rpow_def_of_pos hK_pos]
          congr 1
          ring
  have hpow1 : (C₀ * q ^ (2 ^ n)) ^ α = C₀ ^ α * Real.exp (-(c * (2 : ℝ) ^ n)) := by
    rw [Real.mul_rpow hC₀ (pow_pos hq0 _).le, ← Real.rpow_natCast q (2 ^ n),
      ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
    congr 1
    push_cast
    dsimp [c]
    ring
  calc (C₀ * q ^ (2 ^ n)) ^ α * (1 + C₁ * (16 : ℝ) ^ n) ^ θ
      ≤ (C₀ ^ α * Real.exp (-(c * (2 : ℝ) ^ n))) *
          (K ^ θ * Real.exp ((n : ℝ) * (θ * Real.log K))) := by
        rw [hpow1]
        exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = C₀ ^ α * K ^ θ *
          (Real.exp (-(c * (2 : ℝ) ^ n)) * Real.exp ((n : ℝ) * (θ * Real.log K))) := by ring
    _ = C₀ ^ α * K ^ θ * Real.exp ((n : ℝ) * (θ * Real.log K) - c * (2 : ℝ) ^ n) := by
        rw [← Real.exp_add]
        ring_nf

/-- **`CCZ4` (`unboundedCold_of_frequent_zeroFree_discs`).** Row 20 (`HCOMP_ROWS_2026-11-30.md`):
    for ANY `CompactNonAbelianGaugeCarrier G d`, if every positive real coupling `β_star > 0` lies
    in `(β₀, β₀ + r)` (`0 ≤ β₀ - r`, `0 < r < R`) of a ball `Metric.ball (β₀ : ℂ) R` on which
    `Z_half` and `Z_full` of side `2^k * M` admit `ZeroFreeLogPairOnBall` for infinitely many
    `k ∈ J`, then `UnboundedCold (swapDefect4D G C.wilsonPlaq)` holds. -/
theorem unboundedCold_of_frequent_zeroFree_discs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Ioo β₀ (β₀ + r) ∧
        J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  by_contra hnot
  unfold UnboundedCold at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hnot_cold : B + 1 ∉ coldSet C := by
    rintro ⟨N, hN, hcold⟩
    exact not_le.mpr (hB (B + 1) (by linarith) N hN) hcold
  obtain ⟨βc, _, hβc_lo, _, hbelow, hhot_all, _⟩ := carrier_first_noncold C hnot_cold
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hβc_pos : 0 < βc := lt_trans (by positivity) hβc_lo
  obtain ⟨β₀, R, r, M, hM, J, hβ₀r, hr, hrR, hβc_in, hJ_inf, hlogJ⟩ := hdisc βc hβc_pos
  have hall_below : ∀ b : ℝ, b ≤ β₀ → b ∈ coldSet C :=
    fun b hb ↦ hbelow b (lt_of_le_of_lt hb hβc_in.1)
  obtain ⟨Nmax, hNmax⟩ := (carrier_cold_on_Iic_iff_bounded_side C β₀).mp hall_below
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 32 * Nmax ≤ 2 ^ k₀ * M := by
    obtain ⟨k₀, hk⟩ := exists_nat_gt (32 * Nmax : ℝ)
    refine ⟨k₀, ?_⟩
    have h1 : 32 * Nmax ≤ k₀ := by exact_mod_cast hk.le
    have h2 : k₀ ≤ 2 ^ k₀ := (Nat.lt_two_pow_self (n := k₀)).le
    have h3 : 2 ^ k₀ ≤ 2 ^ k₀ * M := Nat.le_mul_of_pos_right (2 ^ k₀) hM
    omega
  set M_base : ℕ := 2 ^ k₀ * M
  have hM_base_pos : 0 < M_base := Nat.mul_pos (pow_pos two_pos k₀) hM
  have hcold_base : ∀ b ≤ β₀, swapDefect4D G C.wilsonPlaq b M_base ≤ 1 / 80 := by
    intro b hb
    obtain ⟨Nb, hNb_pos, hNb_le, hNb_cold⟩ := hNmax b hb
    have hfar : 32 * Nb ≤ M_base := by
      dsimp [M_base]
      omega
    exact (carrier_far C b hNb_pos hNb_cold hfar).2.trans (by norm_num)
  set θ : ℝ := (4 / Real.pi) * Real.arctan (Real.sqrt ((βc - β₀) / r))
  have hθ_in : θ ∈ Ioo 0 1 := (slitDiscMap_real_hit β₀ hr hβc_in).1
  have hα_pos : 0 < 1 - θ := sub_pos.mpr hθ_in.2
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  have hβ₀_nn : 0 ≤ β₀ := by linarith
  have hR_pos : 0 < R := lt_trans hr hrR
  set C₁ : ℝ := 80 * (384 * (d : ℝ) * (M_base : ℝ) ^ 4 * (β₀ + R) * r / (R - r))
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (by positivity) hRr_pos.le |> mul_nonneg (by norm_num)
  have hlim := tendsto_doublyExp_mul_exp_zero (q := 17 / 20) (α := 1 - θ) (θ := θ)
    (C₀ := 1 / 68) (C₁ := C₁) (by norm_num) (by norm_num) hα_pos hθ_in.1 (by norm_num) hC₁_nn
  have h80_pos : (0 : ℝ) < (1 / 80 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have hsmall_target : (0 : ℝ) < (1 / 80 : ℝ) / ((1 / 80 : ℝ) ^ θ) :=
    div_pos (by norm_num) h80_pos
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hsmall_target))
  obtain ⟨k, hkJ, hkn⟩ : ∃ k ∈ J, k₀ + n₁ ≤ k := by
    by_contra hall_lt
    push Not at hall_lt
    refine hJ_inf (Set.Finite.subset (Finset.finite_toSet (Finset.range (k₀ + n₁))) ?_)
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hall_lt k hk))
  set n : ℕ := k - k₀
  have hnk : k = n + k₀ := by omega
  have hn_ge : n₁ ≤ n := by omega
  have hNk_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have : NeZero (2 ^ k * M) := ⟨hNk_pos.ne'⟩
  obtain ⟨P⟩ := hlogJ k hkJ
  have hNk_eq : 2 ^ k * M = 2 ^ n * M_base := by
    dsimp [M_base]
    rw [hnk, pow_add]
    ring
  have hanchor_n : ∀ b ∈ Icc (β₀ - r) β₀,
      swapDefect4D G C.wilsonPlaq b (2 ^ k * M) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n) := by
    intro b hb
    rw [hNk_eq]
    have hdec := dyadic_decay C.interfaceICrit_swapDefect4D (hcold_base b hb.2) n
    linarith
  have htwo := (complexDefect_slitDisc_twoConstants C hβ₀r hr hrR hβc_in (2 ^ k * M) P
    hanchor_n).2
  have hA0_le : swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) ≤ 1 / 80 := by
    have h0 := hanchor_n β₀ ⟨by linarith, le_rfl⟩
    have hp1 : (17 / 20 : ℝ) ^ (2 ^ n) ≤ 17 / 20 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero n two_ne_zero)
    linarith
  have hterm_nn :
      0 ≤ 384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) :=
    div_nonneg (by positivity) hRr_pos.le
  have hMBC_le :
      swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
          384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) ≤
        (1 / 80 : ℝ) * (1 + C₁ * (16 : ℝ) ^ n) := by
    have hcast : ((2 ^ k * M : ℕ) : ℝ) ^ 4 = (16 : ℝ) ^ n * (M_base : ℝ) ^ 4 := by
      rw [hNk_eq]
      push_cast
      have h24 : ((2 : ℝ) ^ n) ^ 4 = (16 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc ((2 : ℝ) ^ n * (M_base : ℝ)) ^ 4 = ((2 : ℝ) ^ n) ^ 4 * (M_base : ℝ) ^ 4 := by ring
        _ = (16 : ℝ) ^ n * (M_base : ℝ) ^ 4 := by rw [h24]
    have hmul_eq :
        384 * (d : ℝ) * ((16 : ℝ) ^ n * (M_base : ℝ) ^ 4) * (β₀ + R) * r / (R - r) =
          (1 / 80 : ℝ) * (C₁ * (16 : ℝ) ^ n) := by
      dsimp [C₁]
      ring
    rw [hcast, hmul_eq]
    linarith
  have hMBC_nn : 0 ≤ swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
      384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
    have h0 := C.interfaceICrit_swapDefect4D.hA_nonneg β₀ (2 ^ k * M)
    linarith
  have hpow_MBC :
      (swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
          384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r)) ^ θ ≤
        (1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ := by
    calc _ ≤ ((1 / 80 : ℝ) * (1 + C₁ * (16 : ℝ) ^ n)) ^ θ :=
          Real.rpow_le_rpow hMBC_nn hMBC_le hθ_in.1.le
      _ = (1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ :=
          Real.mul_rpow (by norm_num) (by positivity)
  have hn_lt := hn₁ n hn_ge
  have hprod_lt :
      ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n)) ^ (1 - θ) *
          ((1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ) < 1 / 80 := by
    have hm := (lt_div_iff₀ h80_pos).mp hn_lt
    linarith
  have hβc_cold : swapDefect4D G C.wilsonPlaq βc (2 ^ k * M) ≤ 1 / 80 := by
    have h1 := mul_le_mul_of_nonneg_left hpow_MBC (by positivity :
      0 ≤ ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n)) ^ (1 - θ))
    linarith [htwo]
  exact not_lt_of_ge hβc_cold (hhot_all (2 ^ k * M) hNk_pos)

end


end Aperanton.ComplexCouplingStripTwoConstants4D
