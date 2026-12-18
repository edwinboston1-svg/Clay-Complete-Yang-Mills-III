/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
import Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D

/-!
# The step of the comparison from relative bounds of the two coarse weights and two means

Namespace `Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D`.

On each of the two coarser boxes write `P` for the coarse weight that the lattice of the side
`2N` at `y'` leaves there and `C` for the one that the lattice of the side `N` at `y` leaves.
The step of the comparison follows from two one-sided bounds, each relative to an energy of the
coarser configurations, and the means of the two energies. No cut-off, no bound of the ratio
at single pairs of configurations and no periodic image is used:

    P_half ≤ exp (κ_half + ε_half E_half) C_half,   exp (κ_full - ε_full E_full) C_full ≤ P_full

give

    A (y'; 2N) ≤ A (y; N) + 2 κ_half - κ_full + 2 ε_half ⟨E_half⟩_P + ε_full ⟨E_full⟩_C,

`⟨E_half⟩_P` the mean of `E_half` under `P_half` and `⟨E_full⟩_C` the mean of `E_full` under
`C_full`. With one bulk constant `k` for the two boxes, `κ_half = k v + ε_half v` and
`κ_full = 2 k v - 2 ε_full v`, the constant `k` drops out of the loss.

* `integral_mul_le_of_le_add`, `sub_le_integral_mul_of_sub_le`: the mean of a function bounded
  by a constant plus a multiple of an energy, from above and from below.
* `comparison_step_le_of_relative_bounds_of_ratio`: the step, for the ratios `ρ` of the two
  coarse weights after further common kernels, from `log ρ_half ≤ κ_half + ε_half E_half` and
  `κ_full - ε_full E_full ≤ log ρ_full`.
* `comparison_step_le_of_relative_bounds`: the same from the two inequalities between the
  weights themselves.
* `comparison_step_le_of_relative_bounds_of_bounded_energies`: for `ε ≥ 0` and energies
  bounded by `B_half`, `B_full`, the loss is at most `2 κ_half - κ_full + 2 ε_half B_half +
  ε_full B_full`; a deficit of squares is such an energy.
* `comparison_step_le_of_one_bulk_constant`: the form with one bulk constant.
* `comparison_step_le_of_relative_bounds_of_decoration`: the step with no further kernel, for
  the two decorations.
-/

set_option autoImplicit false

namespace Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D

noncomputable section

/-! ## Section 1. The mean of a function bounded relative to an energy -/

section Means

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- For a weight `P ≥ 0` and `L ≤ κ + ε E`: `∫ P L ≤ κ ∫ P + ε ∫ P E`. -/
theorem integral_mul_le_of_le_add (μ : Measure Ξ) {P E L : Ξ → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hPi : Integrable P μ) (hPE : Integrable (fun x ↦ P x * E x) μ)
    (hPL : Integrable (fun x ↦ P x * L x) μ) {κ ε : ℝ} (h : ∀ x, L x ≤ κ + ε * E x) :
    ∫ x, P x * L x ∂μ ≤ κ * ∫ x, P x ∂μ + ε * ∫ x, P x * E x ∂μ := by
  have hpt : ∀ x, P x * L x ≤ κ * P x + ε * (P x * E x) := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (h x) (hP x)
    calc P x * L x ≤ P x * (κ + ε * E x) := h1
      _ = κ * P x + ε * (P x * E x) := by ring
  calc ∫ x, P x * L x ∂μ
      ≤ ∫ x, (κ * P x + ε * (P x * E x)) ∂μ :=
        integral_mono hPL ((hPi.const_mul κ).add (hPE.const_mul ε)) hpt
    _ = κ * ∫ x, P x ∂μ + ε * ∫ x, P x * E x ∂μ := by
        rw [integral_add (hPi.const_mul κ) (hPE.const_mul ε), integral_const_mul,
          integral_const_mul]

/-- For a weight `P ≥ 0` and `κ - ε E ≤ L`: `κ ∫ P - ε ∫ P E ≤ ∫ P L`. -/
theorem sub_le_integral_mul_of_sub_le (μ : Measure Ξ) {P E L : Ξ → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hPi : Integrable P μ) (hPE : Integrable (fun x ↦ P x * E x) μ)
    (hPL : Integrable (fun x ↦ P x * L x) μ) {κ ε : ℝ} (h : ∀ x, κ - ε * E x ≤ L x) :
    κ * ∫ x, P x ∂μ - ε * ∫ x, P x * E x ∂μ ≤ ∫ x, P x * L x ∂μ := by
  have hpt : ∀ x, κ * P x - ε * (P x * E x) ≤ P x * L x := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (h x) (hP x)
    calc κ * P x - ε * (P x * E x) = P x * (κ - ε * E x) := by ring
      _ ≤ P x * L x := h1
  calc κ * ∫ x, P x ∂μ - ε * ∫ x, P x * E x ∂μ
      = ∫ x, (κ * P x - ε * (P x * E x)) ∂μ := by
        rw [integral_sub (hPi.const_mul κ) (hPE.const_mul ε), integral_const_mul,
          integral_const_mul]
    _ ≤ ∫ x, P x * L x ∂μ :=
        integral_mono ((hPi.const_mul κ).sub (hPE.const_mul ε)) hPL hpt

end Means

/-! ## Section 2. The step -/

section Step

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison from relative bounds of the ratio of the two coarse weights.**
    Let `K_h, K_f` be continuous block kernels of unit integral from the two boxes of the side
    `2N` to those of the side `N`, `K_h ≥ 0`, `Q_h, Q_f ≥ 0` continuous kernels of unit integral
    from the two boxes of the side `N` to two coarser boxes, and `ρ_h, ρ_f > 0` continuous with
    `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ` on each coarser
    box. Let `E_h, E_f` be continuous energies of the coarser configurations. If
    `log ρ_h ≤ κ_h + ε_h E_h` at every configuration of the coarser half box and
    `κ_f - ε_f E_f ≤ log ρ_f` at every configuration of the coarser full box, then the
    comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩`, the first mean taken with the coarse weight of the
    side `2N` at `y'`, the second with the coarse weight of the side `N` at `y`. -/
theorem comparison_step_le_of_relative_bounds_of_ratio {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρhc : Continuous ρh) (hρfc : Continuous ρf)
    (hρh0 : ∀ V, 0 < ρh V) (hρf0 : ∀ V, 0 < ρf V)
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf : ℝ}
    (hup : ∀ V, Real.log (ρh V) ≤ κh + εh * Eh V)
    (hlo : ∀ V, κf - εf * Ef V ≤ Real.log (ρf V)) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * (εh * ((∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Eh V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y' (boxHalf4D (2 * N)))) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have h := comparison_step_le_of_means_of_log_of_common_kernel hs hy hy' N hKh hKhn hKf hKfn
    hQh hQhn hQh0 hQf hQfn hQf0 hρhc hρfc hρh0 hρf0 hρh hρf
  have hZh : 0 < wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have hZf : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have hPhc : Continuous (pushWeight Qh (coarseBoltzmann4D G Kh s y')) :=
    continuous_pushWeight hQh hCKh
  have hPh0 : ∀ V, 0 ≤ pushWeight Qh (coarseBoltzmann4D G Kh s y') V :=
    pushWeight_nonneg hQh0 (coarseBoltzmann4D_nonneg hKh0 s y')
  have hIPh : ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [integral_pushWeight hQh hQhn hCKh]
    exact wilsonPartition4D_soft_block_eq G hKh hKhn hs y'
  have hICf : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have h1 := integral_mul_le_of_le_add (linkHaar4D G Mh)
    (P := pushWeight Qh (coarseBoltzmann4D G Kh s y')) (E := Eh)
    (L := fun V ↦ Real.log (ρh V)) hPh0
    (hPhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hPhc.mul hEhc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hPhc.mul (hρhc.log fun V ↦ (hρh0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hup
  have h2 := sub_le_integral_mul_of_sub_le (linkHaar4D G Mf)
    (P := coarseBoltzmann4D G Qf s y) (E := Ef) (L := fun V ↦ Real.log (ρf V))
    (coarseBoltzmann4D_nonneg hQf0 s y)
    (hCQf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCQf.mul hEfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCQf.mul (hρfc.log fun V ↦ (hρf0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hlo
  rw [hIPh] at h1
  rw [hICf] at h2
  have h1' : (∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Real.log (ρh V)
      ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y' (boxHalf4D (2 * N)) ≤
      κh + εh * ((∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Eh V
        ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y' (boxHalf4D (2 * N))) := by
    rw [div_le_iff₀ hZh, add_mul, mul_assoc, div_mul_cancel₀ _ hZh.ne']
    exact h1
  have h2' : κf - εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
      wilsonPartition4D G s y (boxFull4D N)) ≤
      (∫ V, coarseBoltzmann4D G Qf s y V * Real.log (ρf V) ∂(linkHaar4D G Mf)) /
        wilsonPartition4D G s y (boxFull4D N) := by
    rw [le_div_iff₀ hZf, sub_mul, mul_assoc, div_mul_cancel₀ _ hZf.ne']
    exact h2
  linarith

/-- **The step of the comparison from relative bounds of the two coarse weights.** With the
    kernels as before, `P = pushWeight Q (coarseBoltzmann4D G K s y')` and
    `C = coarseBoltzmann4D G Q s y` on each coarser box, `C_h, C_f, P_h > 0`: if
    `P_h ≤ exp (κ_h + ε_h E_h) C_h` at every configuration of the coarser half box and
    `exp (κ_f - ε_f E_f) C_f ≤ P_f` at every configuration of the coarser full box, then the
    comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩`. -/
theorem comparison_step_le_of_relative_bounds {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    (hCh : ∀ V, 0 < coarseBoltzmann4D G Qh s y V)
    (hCf : ∀ V, 0 < coarseBoltzmann4D G Qf s y V)
    (hPh : ∀ V, 0 < pushWeight Qh (coarseBoltzmann4D G Kh s y') V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * (εh * ((∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Eh V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y' (boxHalf4D (2 * N)))) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCKf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have hPhc : Continuous (pushWeight Qh (coarseBoltzmann4D G Kh s y')) :=
    continuous_pushWeight hQh hCKh
  have hPfc : Continuous (pushWeight Qf (coarseBoltzmann4D G Kf s y')) :=
    continuous_pushWeight hQf hCKf
  have hPf : ∀ V, 0 < pushWeight Qf (coarseBoltzmann4D G Kf s y') V := fun V ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hCf V)) (hlo V)
  refine comparison_step_le_of_relative_bounds_of_ratio hs hy hy' N hKh hKhn hKh0 hKf hKfn
    hQh hQhn hQh0 hQf hQfn hQf0
    (ρh := fun V ↦ pushWeight Qh (coarseBoltzmann4D G Kh s y') V /
      coarseBoltzmann4D G Qh s y V)
    (ρf := fun V ↦ pushWeight Qf (coarseBoltzmann4D G Kf s y') V /
      coarseBoltzmann4D G Qf s y V)
    (hPhc.div hCQh fun V ↦ (hCh V).ne') (hPfc.div hCQf fun V ↦ (hCf V).ne')
    (fun V ↦ div_pos (hPh V) (hCh V)) (fun V ↦ div_pos (hPf V) (hCf V))
    (fun V ↦ ?_) (fun V ↦ ?_) hEhc hEfc (fun V ↦ ?_) (fun V ↦ ?_)
  · rw [mul_div_assoc', mul_div_cancel_left₀ _ (hCh V).ne']
  · rw [mul_div_assoc', mul_div_cancel_left₀ _ (hCf V).ne']
  · rw [Real.log_le_iff_le_exp (div_pos (hPh V) (hCh V)), div_le_iff₀ (hCh V)]
    exact hup V
  · rw [Real.le_log_iff_exp_le (div_pos (hPf V) (hCf V)), le_div_iff₀ (hCf V)]
    exact hlo V

/-- **The step of the comparison from relative bounds with bounded energies.** If moreover
    `ε_h, ε_f ≥ 0`, `E_h ≤ B_h` and `E_f ≤ B_f` everywhere, the comparison of the side `2N` at
    `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 ε_h B_h + ε_f B_f`. -/
theorem comparison_step_le_of_relative_bounds_of_bounded_energies {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    (hCh : ∀ V, 0 < coarseBoltzmann4D G Qh s y V)
    (hCf : ∀ V, 0 < coarseBoltzmann4D G Qf s y V)
    (hPh : ∀ V, 0 < pushWeight Qh (coarseBoltzmann4D G Kh s y') V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf Bh Bf : ℝ} (hεh : 0 ≤ εh) (hεf : 0 ≤ εf)
    (hEhB : ∀ V, Eh V ≤ Bh) (hEfB : ∀ V, Ef V ≤ Bf)
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf + 2 * (εh * Bh) + εf * Bf) := by
  have hup' : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * Bh + 0 * Eh V) * coarseBoltzmann4D G Qh s y V := fun V ↦ by
    have h1 : κh + εh * Eh V ≤ κh + εh * Bh + 0 * Eh V := by
      have h2 := mul_le_mul_of_nonneg_left (hEhB V) hεh
      linarith
    exact (hup V).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hCh V).le)
  have hlo' : ∀ V, Real.exp (κf - εf * Bf - 0 * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V := fun V ↦ by
    have h1 : κf - εf * Bf - 0 * Ef V ≤ κf - εf * Ef V := by
      have h2 := mul_le_mul_of_nonneg_left (hEfB V) hεf
      linarith
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hCf V).le).trans (hlo V)
  have h := comparison_step_le_of_relative_bounds hs hy hy' N hKh hKhn hKh0 hKf hKfn hQh hQhn
    hQh0 hQf hQfn hQf0 hCh hCf hPh hEhc hEfc (κh := κh + εh * Bh) (κf := κf - εf * Bf)
    (εh := 0) (εf := 0) hup' hlo'
  linarith

/-- **The step of the comparison with one bulk constant.** If, with a constant `k` and a
    number `v`, `P_h ≤ exp (k v + ε_h v + ε_h E_h) C_h` on the coarser half box and
    `exp (2 k v - 2 ε_f v - ε_f E_f) C_f ≤ P_f` on the coarser full box, then the comparison of
    the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
    `2 ε_h v + 2 ε_f v + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩`: the constant `k` drops out. -/
theorem comparison_step_le_of_one_bulk_constant {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    (hCh : ∀ V, 0 < coarseBoltzmann4D G Qh s y V)
    (hCf : ∀ V, 0 < coarseBoltzmann4D G Qf s y V)
    (hPh : ∀ V, 0 < pushWeight Qh (coarseBoltzmann4D G Kh s y') V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {k v εh εf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (k * v + εh * v + εh * Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (2 * (k * v) - 2 * (εf * v) - εf * Ef V) *
      coarseBoltzmann4D G Qf s y V ≤ pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * (εh * v) + 2 * (εf * v) +
        2 * (εh * ((∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Eh V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y' (boxHalf4D (2 * N)))) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have h := comparison_step_le_of_relative_bounds hs hy hy' N hKh hKhn hKh0 hKf hKfn hQh hQhn
    hQh0 hQf hQfn hQf0 hCh hCf hPh hEhc hEfc (κh := k * v + εh * v)
    (κf := 2 * (k * v) - 2 * (εf * v)) hup hlo
  linarith

/-- **The step of the comparison with no further kernel, from relative bounds of the two
    decorations.** For continuous block kernels `K_h ≥ 0`, `K_f` of unit integral with positive
    decorations `D_h, D_f` and continuous energies `E_h, E_f` of the configurations of the two
    boxes of the side `N`: if `log D_h ≤ κ_h + ε_h E_h` and `κ_f - ε_f E_f ≤ log D_f`
    everywhere, then the comparison of the side `2N` at `y'` is at most the comparison of the
    side `N` at `y` plus `2 κ_h - κ_f + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩`, the first mean taken with the
    coarse weight of the half box at `y'`, the second with Wilson's weight of the full box at
    `y`. -/
theorem comparison_step_le_of_relative_bounds_of_decoration {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    (hposh : ∀ V, 0 < decoration G Kh s y' y V)
    (hposf : ∀ V, 0 < decoration G Kf s y' y V)
    {Eh : (Link4D (boxHalf4D N) → G) → ℝ} {Ef : (Link4D (boxFull4D N) → G) → ℝ}
    (hEhc : Continuous Eh) (hEfc : Continuous Ef) {κh κf εh εf : ℝ}
    (hup : ∀ V, Real.log (decoration G Kh s y' y V) ≤ κh + εh * Eh V)
    (hlo : ∀ V, κf - εf * Ef V ≤ Real.log (decoration G Kf s y' y V)) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * (εh * ((∫ V, coarseBoltzmann4D G Kh s y' V * Eh V
              ∂(linkHaar4D G (boxHalf4D N))) / wilsonPartition4D G s y' (boxHalf4D (2 * N)))) +
        εf * ((∫ V, wilsonBoltzmann4D s y V * Ef V ∂(linkHaar4D G (boxFull4D N))) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have h := comparison_step_le_of_means_of_log_decoration hs hy hy' N hKh hKhn hKf hKfn hposh
    hposf
  have hZh : 0 < wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have hZf : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hcWh : Continuous (wilsonBoltzmann4D s y : (Link4D (boxHalf4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hcWf : Continuous (wilsonBoltzmann4D s y : (Link4D (boxFull4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hCh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hdh : Continuous (decoration G Kh s y' y) :=
    hCh.div hcWh fun V ↦ (wilsonBoltzmann4D_pos s y V).ne'
  have hdf : Continuous (decoration G Kf s y' y) :=
    (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y').div hcWf
      fun V ↦ (wilsonBoltzmann4D_pos s y V).ne'
  have hICh : ∫ V, coarseBoltzmann4D G Kh s y' V ∂(linkHaar4D G (boxHalf4D N)) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    wilsonPartition4D_soft_block_eq G hKh hKhn hs y'
  have hIWf : ∫ V, wilsonBoltzmann4D s y V ∂(linkHaar4D G (boxFull4D N)) =
      wilsonPartition4D G s y (boxFull4D N) := rfl
  have h1 := integral_mul_le_of_le_add (linkHaar4D G (boxHalf4D N))
    (P := coarseBoltzmann4D G Kh s y') (E := Eh)
    (L := fun V ↦ Real.log (decoration G Kh s y' y V)) (coarseBoltzmann4D_nonneg hKh0 s y')
    (hCh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCh.mul hEhc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCh.mul (hdh.log fun V ↦ (hposh V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hup
  have h2 := sub_le_integral_mul_of_sub_le (linkHaar4D G (boxFull4D N))
    (P := (wilsonBoltzmann4D s y : (Link4D (boxFull4D N) → G) → ℝ)) (E := Ef)
    (L := fun V ↦ Real.log (decoration G Kf s y' y V))
    (fun V ↦ (wilsonBoltzmann4D_pos s y V).le)
    (hcWf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hcWf.mul hEfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hcWf.mul (hdf.log fun V ↦ (hposf V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hlo
  rw [hICh] at h1
  rw [hIWf] at h2
  have h1' : (∫ V, coarseBoltzmann4D G Kh s y' V * Real.log (decoration G Kh s y' y V)
      ∂(linkHaar4D G (boxHalf4D N))) / wilsonPartition4D G s y' (boxHalf4D (2 * N)) ≤
      κh + εh * ((∫ V, coarseBoltzmann4D G Kh s y' V * Eh V
        ∂(linkHaar4D G (boxHalf4D N))) / wilsonPartition4D G s y' (boxHalf4D (2 * N))) := by
    rw [div_le_iff₀ hZh, add_mul, mul_assoc, div_mul_cancel₀ _ hZh.ne']
    exact h1
  have h2' : κf - εf * ((∫ V, wilsonBoltzmann4D s y V * Ef V
      ∂(linkHaar4D G (boxFull4D N))) / wilsonPartition4D G s y (boxFull4D N)) ≤
      (∫ V, wilsonBoltzmann4D s y V * Real.log (decoration G Kf s y' y V)
        ∂(linkHaar4D G (boxFull4D N))) / wilsonPartition4D G s y (boxFull4D N) := by
    rw [le_div_iff₀ hZf, sub_mul, mul_assoc, div_mul_cancel₀ _ hZf.ne']
    exact h2
  linarith

end Step

end

end Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D
