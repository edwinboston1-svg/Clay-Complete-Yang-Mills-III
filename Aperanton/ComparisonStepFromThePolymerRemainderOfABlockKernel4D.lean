/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D

/-!
# The step of the comparison from the polymer remainder of a block kernel

Namespace `Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D`.

A block kernel `K` from the configurations of a fine box to those of a coarse box carries
Wilson's weight at `β` to the coarse weight `coarseBoltzmann4D G K s β`; its decoration at the
coupling `b` is the coarse weight over Wilson's weight at `b` (`decoration`), and the polymer
remainder is the logarithm of the decoration (`polymerRem`). Here the fine boxes are the two
boxes of the side `2 N`, the coarse boxes the two boxes of the side `N`, `β = y'` and `b = y`.

* `integral_wilson_mul_decoration`: for a continuous kernel of unit integral, the integral of
  Wilson's weight at `b` times the decoration is the total of the fine box at `β`.
* `comparison_step_le_of_decoration`: for continuous kernels of unit integral on the two
  boxes and a map `lift` from the configurations of the half box of the side `N` to those of
  the full box: if the square of the decoration of the half box at `V` is at most `exp ω`
  times the decoration of the full box at `lift V`, and the decoration of the full box at
  `lift V` is at most `exp o` times its value at every `V'`, then
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (o + ω)`.
* `exp_sq_eq_exp_two_mul`, `exp_le_exp_mul_exp_of_le_add`: two facts on the exponential.
* `comparison_step_le_of_polymerRem`: for the soft block kernels of two continuous block maps:
  if `2 polymerRem_h V ≤ ω + polymerRem_f (lift V)` and
  `polymerRem_f (lift V) ≤ o + polymerRem_f V'` for every `V` and `V'`, then
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (o + ω)`.
* `abs_comparison_step_le_of_polymerRem`: if `|2 polymerRem_h V - polymerRem_f (lift V)| ≤ ω`
  and `|polymerRem_f (lift V) - polymerRem_f V'| ≤ o` for every `V` and `V'`, then
  `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ o + ω`.

The step of the comparison is read from the polymer remainder alone: from its doubling at the
lifted configurations and from its range on the full box.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The decoration of a kernel of unit integral -/

omit [T2Space G] in
/-- For a continuous block kernel of unit integral, the integral of Wilson's weight at `b`
    times the decoration at `b` is the total of the fine box at `β`. -/
theorem integral_wilson_mul_decoration {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hKn : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, K U V ∂(linkHaar4D G Nc) = 1)
    {s : G → ℝ} (hs : Continuous s) (β b : ℝ) :
    ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * decoration G K s β b V
        ∂(linkHaar4D G Nc) = wilsonPartition4D G s β Nf := by
  rw [← wilsonPartition4D_soft_block_eq G hK hKn hs β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  exact wilson_mul_decoration G K s β b V

/-- **The comparison under one step with a block kernel on each box.** For continuous block
    kernels of unit integral from the two boxes of the side `2 N` to the two boxes of the side
    `N`: if the square of the decoration of the half box at `V` is at most `exp ω` times the
    decoration of the full box at `lift V`, and the decoration of the full box at `lift V` is
    at most `exp o` times its value at every `V'`, the comparison of the side `2 N` at `y'` is
    at most the comparison of the side `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_decoration {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o ω : ℝ}
    (hlo : ∀ V, decoration G Kh s y' y V ^ 2 ≤
      Real.exp ω * decoration G Kf s y' y (lift V))
    (hosc : ∀ V V', decoration G Kf s y' y (lift V) ≤
      Real.exp o * decoration G Kf s y' y V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) :=
  comparison_step_le_of_remainder hs hy hy' N
    (integral_wilson_mul_decoration hKh hKhn hs y' y)
    (integral_wilson_mul_decoration hKf hKfn hs y' y) lift hlo hosc

/-! ## Section 2. The polymer remainder of a soft block kernel -/

/-- `exp p ^ 2 = exp (2 p)`. -/
theorem exp_sq_eq_exp_two_mul (p : ℝ) : Real.exp p ^ 2 = Real.exp (2 * p) := by
  rw [← Real.exp_nat_mul]
  norm_num

/-- `p ≤ c + q` gives `exp p ≤ exp c * exp q`. -/
theorem exp_le_exp_mul_exp_of_le_add {p q c : ℝ} (h : p ≤ c + q) :
    Real.exp p ≤ Real.exp c * Real.exp q := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr h

/-- **The comparison under one step from the polymer remainder.** For the soft block kernels
    of two continuous block maps, from the two boxes of the side `2 N` to the two boxes of the
    side `N`: if twice the polymer remainder of the half box at `V` is at most `ω` plus the
    polymer remainder of the full box at `lift V`, and the polymer remainder of the full box at
    `lift V` is at most `o` plus its value at every `V'`, the comparison of the side `2 N` at
    `y'` is at most the comparison of the side `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_polymerRem {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] (a : ℝ)
    {Bh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G)}
    {Bf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G)}
    (hBh : Continuous Bh) (hBf : Continuous Bf)
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o ω : ℝ}
    (hlo : ∀ V, 2 * polymerRem G (softBlockKer G s a Bh) s y' y V ≤
      ω + polymerRem G (softBlockKer G s a Bf) s y' y (lift V))
    (hosc : ∀ V V', polymerRem G (softBlockKer G s a Bf) s y' y (lift V) ≤
      o + polymerRem G (softBlockKer G s a Bf) s y' y V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) := by
  obtain ⟨-, hh⟩ := exp_polymerRem_softBlockKer G hs a y' y hBh
  obtain ⟨-, hf⟩ := exp_polymerRem_softBlockKer G hs a y' y hBf
  refine comparison_step_le_of_decoration hs hy hy' N
    (continuous_softBlockKer G hs a hBh) (integral_softBlockKer G hs a Bh)
    (continuous_softBlockKer G hs a hBf) (integral_softBlockKer G hs a Bf) lift
    (fun V ↦ ?_) (fun V V' ↦ ?_)
  · rw [← (hh V).1, ← (hf (lift V)).1, exp_sq_eq_exp_two_mul]
    exact exp_le_exp_mul_exp_of_le_add (hlo V)
  · rw [← (hf (lift V)).1, ← (hf V').1]
    exact exp_le_exp_mul_exp_of_le_add (hosc V V')

/-- **The comparison under one step from the polymer remainder, on both sides.** For the soft
    block kernels of two continuous block maps: if twice the polymer remainder of the half box
    at `V` is within `ω` of the polymer remainder of the full box at `lift V`, and the polymer
    remainder of the full box at `lift V` is within `o` of its value at every `V'`, the
    comparison of the side `2 N` at `y'` is within `o + ω` of the comparison of the side `N`
    at `y`. -/
theorem abs_comparison_step_le_of_polymerRem {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] (a : ℝ)
    {Bh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G)}
    {Bf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G)}
    (hBh : Continuous Bh) (hBf : Continuous Bf)
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o ω : ℝ}
    (hω : ∀ V, |2 * polymerRem G (softBlockKer G s a Bh) s y' y V -
      polymerRem G (softBlockKer G s a Bf) s y' y (lift V)| ≤ ω)
    (ho : ∀ V V', |polymerRem G (softBlockKer G s a Bf) s y' y (lift V) -
      polymerRem G (softBlockKer G s a Bf) s y' y V'| ≤ o) :
    |swapDefect4D G s y' (2 * N) - swapDefect4D G s y N| ≤ o + ω := by
  obtain ⟨-, hh⟩ := exp_polymerRem_softBlockKer G hs a y' y hBh
  obtain ⟨-, hf⟩ := exp_polymerRem_softBlockKer G hs a y' y hBf
  refine abs_comparison_step_le_of_remainder hs hy hy' N
    (integral_wilson_mul_decoration (continuous_softBlockKer G hs a hBh)
      (integral_softBlockKer G hs a Bh) hs y' y)
    (integral_wilson_mul_decoration (continuous_softBlockKer G hs a hBf)
      (integral_softBlockKer G hs a Bf) hs y' y)
    (decoration_softBlockKer_pos G hs a y' y hBh).1 lift
    (fun V ↦ ?_) (fun V ↦ ?_) (fun V V' ↦ ?_) (fun V V' ↦ ?_)
  · rw [← (hh V).1, ← (hf (lift V)).1, exp_sq_eq_exp_two_mul]
    exact exp_le_exp_mul_exp_of_le_add (by linarith [(abs_le.mp (hω V)).2])
  · rw [← (hh V).1, ← (hf (lift V)).1, exp_sq_eq_exp_two_mul]
    exact exp_le_exp_mul_exp_of_le_add (by linarith [(abs_le.mp (hω V)).1])
  · rw [← (hf (lift V)).1, ← (hf V').1]
    exact exp_le_exp_mul_exp_of_le_add (by linarith [(abs_le.mp (ho V V')).2])
  · rw [← (hf (lift V)).1, ← (hf V').1]
    exact exp_le_exp_mul_exp_of_le_add (by linarith [(abs_le.mp (ho V V')).1])

end

end Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
