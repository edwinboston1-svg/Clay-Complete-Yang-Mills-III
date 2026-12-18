/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D

/-!
# The step of the comparison after a common block kernel

Namespace `Aperanton.ComparisonStepAfterACommonBlockKernel4D`.

Two lattices are compared: Wilson's lattice at `y` on the two boxes of the side `N`, and the
coarse weight at `y'` of a block kernel `K` from the two boxes of the side `2 N`. A second
kernel `Q`, from the configurations of the box of the side `N` to those of any coarser box,
is applied to both: it carries Wilson's weight at `y` to `coarseBoltzmann4D G Q s y`, and the
coarse weight of `K` to its pushforward `pushWeight Q (coarseBoltzmann4D G K s y')`.

* `pushWeight Q F V`: the integral of `Q U V * F U` over the configurations `U`.
* `integral_pushWeight`: a continuous kernel of unit integral preserves the integral of a
  continuous function.
* `coarseBoltzmann4D_nonneg`: the coarse weight of a kernel `Q ≥ 0` is `≥ 0`.
* `comparison_step_le_of_common_kernel`: let `K_h, K_f` and `Q_h, Q_f` be continuous kernels
  of unit integral, `Q_h, Q_f ≥ 0`, and `ρ_h, ρ_f` functions on the coarser configurations
  with `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ` on each box.
  If `ρ_h V ^ 2 ≤ exp ω * ρ_f (lift V)` and `ρ_f (lift V) ≤ exp o * ρ_f V'` for every `V` and
  `V'`, then `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (o + ω)`.
* `abs_comparison_step_le_of_common_kernel`: with `ρ_h > 0` and the reverse inequalities as
  well, `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ o + ω`.

The function `ρ` is the ratio of the two coarse weights after the common kernel. A composite
of block kernels is a kernel `Q` of this statement, so the statement holds after any number of
further common block steps of the two lattices, with the ratio of the two coarse weights at
that depth for `ρ`.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepAfterACommonBlockKernel4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The pushforward of a function by a kernel -/

/-- The pushforward of a function `F` of the fine configurations by a kernel `Q`: the integral
    of `Q U V * F U` over the fine configurations `U`. -/
def pushWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (Q : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (F : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G, Q U V * F U ∂(linkHaar4D G Nf)

omit [T2Space G] in
/-- A continuous kernel of unit integral preserves the integral of a continuous function. -/
theorem integral_pushWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {Q : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQn : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, Q U V ∂(linkHaar4D G Nc) = 1)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    ∫ V : Link4D Nc → G, pushWeight Q F V ∂(linkHaar4D G Nc) =
      ∫ U : Link4D Nf → G, F U ∂(linkHaar4D G Nf) := by
  unfold pushWeight
  have hjoint : Continuous (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      Q U V * F U) := hQ.mul (hF.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      Q U V * F U) ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_integral_swap hInt]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change (∫ V, Q U V * F U ∂(linkHaar4D G Nc)) = F U
  rw [MeasureTheory.integral_mul_const, hQn U, one_mul]

omit [T2Space G] [SecondCountableTopology G] in
/-- The coarse weight of a kernel `Q ≥ 0` is `≥ 0`. -/
theorem coarseBoltzmann4D_nonneg {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {Q : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hQ0 : ∀ U V, 0 ≤ Q U V) (s : G → ℝ)
    (β : ℝ) (V : Link4D Nc → G) : 0 ≤ coarseBoltzmann4D G Q s β V := by
  unfold coarseBoltzmann4D
  exact integral_nonneg fun U ↦ mul_nonneg (hQ0 U V) (wilsonBoltzmann4D_pos s β U).le

/-! ## Section 2. The comparison after a common kernel -/

/-- **The comparison under one step, read after a common kernel.** Let `K_h, K_f` be
    continuous kernels of unit integral from the two boxes of the side `2 N` to the two boxes
    of the side `N`, and `Q_h, Q_f ≥ 0` continuous kernels of unit integral from the two boxes
    of the side `N` to two coarser boxes. Let `ρ_h, ρ_f` be functions on the coarser
    configurations with `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ`
    on each box. If `ρ_h V ^ 2 ≤ exp ω * ρ_f (lift V)` and `ρ_f (lift V) ≤ exp o * ρ_f V'` for
    every `V` and `V'`, the comparison of the side `2 N` at `y'` is at most the comparison of
    the side `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_common_kernel {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V)
    (lift : (Link4D Mh → G) → (Link4D Mf → G)) {o ω : ℝ}
    (hlo : ∀ V, ρh V ^ 2 ≤ Real.exp ω * ρf (lift V))
    (hosc : ∀ V V', ρf (lift V) ≤ Real.exp o * ρf V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) := by
  have hIh : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKh hKhn hs y',
      ← integral_pushWeight hQh hQhn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρh V).symm)
  have hIf : ∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKf hKfn hs y',
      ← integral_pushWeight hQf hQfn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρf V).symm)
  exact comparison_step_le_of_blockField_means hs hy hy' N (linkHaar4D G Mh) (linkHaar4D G Mf)
    (coarseBoltzmann4D_nonneg hQh0 s y) (coarseBoltzmann4D_nonneg hQf0 s y)
    (wilsonPartition4D_soft_block_eq G hQh hQhn hs y)
    (wilsonPartition4D_soft_block_eq G hQf hQfn hs y) hIh hIf lift hlo hosc

/-- **The comparison under one step, read after a common kernel, on both sides.** With the
    kernels and the functions `ρ_h, ρ_f` of `comparison_step_le_of_common_kernel`: if
    `ρ_h > 0`, `ρ_f (lift V)` is within the factor `exp ω` of `ρ_h V ^ 2`, and `ρ_f (lift V)` is
    within the factor `exp o` of `ρ_f V'` for every `V` and `V'`, the comparison of the side
    `2 N` at `y'` is within `o + ω` of the comparison of the side `N` at `y`. -/
theorem abs_comparison_step_le_of_common_kernel {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V)
    (hρpos : ∀ V, 0 < ρh V)
    (lift : (Link4D Mh → G) → (Link4D Mf → G)) {o ω : ℝ}
    (hlo : ∀ V, ρh V ^ 2 ≤ Real.exp ω * ρf (lift V))
    (hup : ∀ V, ρf (lift V) ≤ Real.exp ω * ρh V ^ 2)
    (hoscL : ∀ V V', ρf (lift V) ≤ Real.exp o * ρf V')
    (hoscR : ∀ V V', ρf V' ≤ Real.exp o * ρf (lift V)) :
    |swapDefect4D G s y' (2 * N) - swapDefect4D G s y N| ≤ o + ω := by
  have hIh : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKh hKhn hs y',
      ← integral_pushWeight hQh hQhn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρh V).symm)
  have hIf : ∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKf hKfn hs y',
      ← integral_pushWeight hQf hQfn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρf V).symm)
  exact abs_comparison_step_le_of_blockField_means hs hy hy' N (linkHaar4D G Mh)
    (linkHaar4D G Mf) (coarseBoltzmann4D_nonneg hQh0 s y) (coarseBoltzmann4D_nonneg hQf0 s y)
    (wilsonPartition4D_soft_block_eq G hQh hQhn hs y)
    (wilsonPartition4D_soft_block_eq G hQf hQfn hs y) hIh hIf hρpos lift hlo hup hoscL hoscR

end

end Aperanton.ComparisonStepAfterACommonBlockKernel4D
