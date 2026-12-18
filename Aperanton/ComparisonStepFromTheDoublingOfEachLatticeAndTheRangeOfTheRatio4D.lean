/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D

/-!
# The step of the comparison from the doubling of each lattice and the range of the ratio

Namespace `Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D`.

After a common kernel `Q` the two lattices of the step leave two coarse weights on each of the
two coarser boxes: `P = pushWeight Q (coarseBoltzmann4D G K s y')`, from the box of the side
`2N` at `y'`, and `C = coarseBoltzmann4D G Q s y`, from the box of the side `N` at `y`. With a
map `lift` from the coarser configurations of the half box to those of the full box, the bound
of the ratio `P / C` that the step with cut-offs asks is split into three conditions on the
configurations the cut-offs keep:

* the doubling of the first lattice from above, `P_h V ^ 2 ≤ exp ω₁ * P_f (lift V)`;
* the doubling of the second lattice from below, `C_f (lift V) ≤ exp ω₂ * C_h V ^ 2`;
* the range of the ratio on the full box,
  `P_f (lift V) * C_f V' ≤ exp o * (P_f V' * C_f (lift V))`.

The first two concern one lattice each.

* `sq_ratio_le_of_doubling`: the inequality of six numbers behind the split.
* `pushWeight_nonneg`: the pushforward of a function `≥ 0` by a kernel `≥ 0` is `≥ 0`.
* `comparison_step_le_of_doubling_of_each_lattice`: with the two cut-off conditions of the step
  with cut-offs and the three conditions above,
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (ω₁ + ω₂ + o + 2 log c_h - log (1 - ε_f))`.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D

noncomputable section

/-- **Six numbers.** With `C_h, C_f, C_f' > 0` and `P_f' ≥ 0`: from
    `P_h ^ 2 ≤ exp ω₁ * P_f`, `C_f ≤ exp ω₂ * C_h ^ 2` and
    `P_f * C_f' ≤ exp o * (P_f' * C_f)`:
    `(P_h / C_h) ^ 2 ≤ exp (ω₁ + ω₂ + o) * (P_f' / C_f')`. -/
theorem sq_ratio_le_of_doubling {Ph Ch Pf Cf Pf' Cf' ω₁ ω₂ o : ℝ}
    (hCh : 0 < Ch) (hCf' : 0 < Cf') (hPf' : 0 ≤ Pf')
    (h1 : Ph ^ 2 ≤ Real.exp ω₁ * Pf) (h2 : Cf ≤ Real.exp ω₂ * Ch ^ 2)
    (h3 : Pf * Cf' ≤ Real.exp o * (Pf' * Cf)) :
    (Ph / Ch) ^ 2 ≤ Real.exp (ω₁ + ω₂ + o) * (Pf' / Cf') := by
  have ha : 0 < Real.exp ω₁ := Real.exp_pos ω₁
  have hg : 0 < Real.exp o := Real.exp_pos o
  have s1 : Ph ^ 2 * Cf' ≤ Real.exp ω₁ * Pf * Cf' := mul_le_mul_of_nonneg_right h1 hCf'.le
  have s2 : Real.exp ω₁ * (Pf * Cf') ≤ Real.exp ω₁ * (Real.exp o * (Pf' * Cf)) :=
    mul_le_mul_of_nonneg_left h3 ha.le
  have s3 : Real.exp ω₁ * Real.exp o * Pf' * Cf ≤
      Real.exp ω₁ * Real.exp o * Pf' * (Real.exp ω₂ * Ch ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg ha.le hg.le) hPf')
  have hmain : Ph ^ 2 * Cf' ≤ Real.exp ω₁ * Real.exp ω₂ * Real.exp o * Pf' * Ch ^ 2 := by
    calc Ph ^ 2 * Cf' ≤ Real.exp ω₁ * Pf * Cf' := s1
      _ = Real.exp ω₁ * (Pf * Cf') := by ring
      _ ≤ Real.exp ω₁ * (Real.exp o * (Pf' * Cf)) := s2
      _ = Real.exp ω₁ * Real.exp o * Pf' * Cf := by ring
      _ ≤ Real.exp ω₁ * Real.exp o * Pf' * (Real.exp ω₂ * Ch ^ 2) := s3
      _ = Real.exp ω₁ * Real.exp ω₂ * Real.exp o * Pf' * Ch ^ 2 := by ring
  rw [Real.exp_add, Real.exp_add, div_pow, div_le_iff₀ (pow_pos hCh 2), ← mul_div_assoc,
    div_mul_eq_mul_div, le_div_iff₀ hCf']
  exact hmain

section Step

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The pushforward of a function `≥ 0` by a kernel `≥ 0` is `≥ 0`. -/
theorem pushWeight_nonneg {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {Q : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hQ0 : ∀ U V, 0 ≤ Q U V)
    {F : (Link4D Nf → G) → ℝ} (hF0 : ∀ U, 0 ≤ F U) (V : Link4D Nc → G) :
    0 ≤ pushWeight Q F V := by
  unfold pushWeight
  exact integral_nonneg fun U ↦ mul_nonneg (hQ0 U V) (hF0 U)

/-- **The step of the comparison from the doubling of each lattice and the range of the
    ratio.** Let `K_h, K_f ≥ 0` be continuous block kernels of unit integral from the two boxes
    of the side `2N` to those of the side `N`, and `Q_h, Q_f ≥ 0` continuous kernels of unit
    integral from the two boxes of the side `N` to two coarser boxes, with the coarse weights
    `C_h, C_f` of `Q` at `y` positive. Write `P_h, P_f` for the pushforwards by `Q` of the coarse
    weights of `K` at `y'`. Let `χ_h, χ_f` be continuous cut-offs with values in `[0, 1]`, with
    `∫ P_h ≤ c_h ∫ χ_h P_h` and `(1 - ε_f) ∫ C_f ≤ ∫ χ_f C_f`, and `lift` a map from the coarser
    configurations of the half box to those of the full box. If, for every `V` with
    `χ_h V ≠ 0` and every `V'` with `χ_f V' ≠ 0`,
    `P_h V ^ 2 ≤ exp ω₁ * P_f (lift V)`, `C_f (lift V) ≤ exp ω₂ * C_h V ^ 2` and
    `P_f (lift V) * C_f V' ≤ exp o * (P_f V' * C_f (lift V))`, then
    `swapDefect4D G s y' (2 N) ≤
      swapDefect4D G s y N + (ω₁ + ω₂ + o + 2 log c_h - log (1 - ε_f))`. -/
theorem comparison_step_le_of_doubling_of_each_lattice {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) (hKf0 : ∀ U V, 0 ≤ Kf U V)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    (hCh : ∀ V, 0 < coarseBoltzmann4D G Qh s y V)
    (hCf : ∀ V, 0 < coarseBoltzmann4D G Qf s y V)
    {χh : (Link4D Mh → G) → ℝ} {χf : (Link4D Mf → G) → ℝ}
    (hχhc : Continuous χh) (hχh0 : ∀ V, 0 ≤ χh V) (hχh1 : ∀ V, χh V ≤ 1)
    (hχfc : Continuous χf) (hχf0 : ∀ V, 0 ≤ χf V) (hχf1 : ∀ V, χf V ≤ 1)
    {ch εf : ℝ} (hch : 0 < ch) (hεf : εf < 1)
    (hbadh : ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) ≤
      ch * ∫ V, χh V * pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh))
    (hbadf : (1 - εf) * ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) ≤
      ∫ V, χf V * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf))
    (lift : (Link4D Mh → G) → (Link4D Mf → G)) {ω₁ ω₂ o : ℝ}
    (hdbl1 : ∀ V, χh V ≠ 0 → pushWeight Qh (coarseBoltzmann4D G Kh s y') V ^ 2 ≤
      Real.exp ω₁ * pushWeight Qf (coarseBoltzmann4D G Kf s y') (lift V))
    (hdbl2 : ∀ V, χh V ≠ 0 → coarseBoltzmann4D G Qf s y (lift V) ≤
      Real.exp ω₂ * coarseBoltzmann4D G Qh s y V ^ 2)
    (hrange : ∀ V V', χh V ≠ 0 → χf V' ≠ 0 →
      pushWeight Qf (coarseBoltzmann4D G Kf s y') (lift V) * coarseBoltzmann4D G Qf s y V' ≤
        Real.exp o * (pushWeight Qf (coarseBoltzmann4D G Kf s y') V' *
          coarseBoltzmann4D G Qf s y (lift V))) :
    swapDefect4D G s y' (2 * N) ≤
      swapDefect4D G s y N + (ω₁ + ω₂ + o + 2 * Real.log ch - Real.log (1 - εf)) := by
  have hPf0 : ∀ V, 0 ≤ pushWeight Qf (coarseBoltzmann4D G Kf s y') V :=
    pushWeight_nonneg hQf0 (coarseBoltzmann4D_nonneg hKf0 s y')
  have hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V *
        (pushWeight Qh (coarseBoltzmann4D G Kh s y') V / coarseBoltzmann4D G Qh s y V) :=
    fun V ↦ by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hCh V).ne']
  have hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V *
        (pushWeight Qf (coarseBoltzmann4D G Kf s y') V / coarseBoltzmann4D G Qf s y V) :=
    fun V ↦ by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hCf V).ne']
  exact comparison_step_le_of_common_kernel_of_cutoffs hs hy hy' N hKh hKhn hKf hKfn
    hQh hQhn hQh0 hQf hQfn hQf0 hρh hρf (fun V ↦ div_nonneg (hPf0 V) (hCf V).le)
    hχhc hχh0 hχh1 hχfc hχf0 hχf1 hch hεf hbadh hbadf
    (fun V V' hV hV' ↦ sq_ratio_le_of_doubling (hCh V) (hCf V') (hPf0 V')
      (hdbl1 V hV) (hdbl2 V hV) (hrange V V' hV hV'))

end Step

end

end Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D
