/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D
import Aperanton.SmallFieldBrascampLiebFibre4D

/-!
# The step of the comparison at pulled-back configurations

Namespace `Aperanton.ComparisonStepAtPulledBackConfigurations4D`.

The library holds the covering of the half box by the full box (`coverSite4D`), the pull-back
of a configuration of the half box to the full box (`pullbackConfig4D`), and the square of
Wilson's weight there: `wilsonBoltzmann4D s β (pullbackConfig4D V) = wilsonBoltzmann4D s β V ^ 2`
(`coverSite4D_wilsonAction4D_eq_two_mul`). Here the pull-back is the map of the step of the
comparison.

* `decoration_pullback_mul_sq`: at a pulled-back configuration the decoration of the full box
  times the square of the coarse weight of the half box is the coarse weight of the full box
  times the square of the decoration of the half box. Wilson's weight leaves the doubling of
  the decoration.
* `decoration_sq_le_of_coarse_sq_le`: `C_h V ^ 2 ≤ exp ω * C_f (pullbackConfig4D V)` for the
  coarse weights gives the same inequality for the decorations.
* `comparison_step_le_of_coarse_doubling_at_pullbacks`: for continuous block kernels of unit
  integral from the two boxes of the side `2N` to those of the side `N`: if the coarse weight
  of the half box at `y'`, squared, is at most `exp ω` times the coarse weight of the full box
  at the pull-back, and the decoration of the full box at a pull-back is at most `exp o` times
  its value at every configuration, then
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (o + ω)`.
* `comparison_step_le_of_doubling_at_pullbacks`: after a common kernel to the boxes of a side
  `M`, with the pull-back as the map and no cut-off: from the doubling of each lattice at the
  pull-backs and the range of the ratio on the full box,
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (ω₁ + ω₂ + o)`.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepAtPulledBackConfigurations4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Wilson's weight leaves the doubling of the decoration.** At a pulled-back configuration
    the decoration of the full box times the square of the coarse weight of the half box is the
    coarse weight of the full box times the square of the decoration of the half box. -/
theorem decoration_pullback_mul_sq {M : ℕ} [NeZero M] {Nh Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nh μ)] [∀ μ, NeZero (Nf μ)]
    (Kh : (Link4D Nh → G) → (Link4D (boxHalf4D M) → G) → ℝ)
    (Kf : (Link4D Nf → G) → (Link4D (boxFull4D M) → G) → ℝ)
    (s : G → ℝ) (β b : ℝ) (V : Link4D (boxHalf4D M) → G) :
    decoration G Kf s β b (pullbackConfig4D V) * coarseBoltzmann4D G Kh s β V ^ 2 =
      coarseBoltzmann4D G Kf s β (pullbackConfig4D V) * decoration G Kh s β b V ^ 2 := by
  have hsq : wilsonBoltzmann4D s b (pullbackConfig4D V) = wilsonBoltzmann4D s b V ^ 2 :=
    (coverSite4D_wilsonAction4D_eq_two_mul s b V).2.2
  unfold decoration
  rw [hsq, div_pow]
  ring

omit [T2Space G] [SecondCountableTopology G] in
/-- The doubling of the coarse weight from above gives the doubling of the decoration from
    above. -/
theorem decoration_sq_le_of_coarse_sq_le {M : ℕ} [NeZero M] {Nh Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nh μ)] [∀ μ, NeZero (Nf μ)]
    (Kh : (Link4D Nh → G) → (Link4D (boxHalf4D M) → G) → ℝ)
    (Kf : (Link4D Nf → G) → (Link4D (boxFull4D M) → G) → ℝ)
    (s : G → ℝ) (β b : ℝ) (V : Link4D (boxHalf4D M) → G) {ω : ℝ}
    (h : coarseBoltzmann4D G Kh s β V ^ 2 ≤
      Real.exp ω * coarseBoltzmann4D G Kf s β (pullbackConfig4D V)) :
    decoration G Kh s β b V ^ 2 ≤ Real.exp ω * decoration G Kf s β b (pullbackConfig4D V) := by
  have hW : 0 < wilsonBoltzmann4D s b V := wilsonBoltzmann4D_pos s b V
  have hsq : wilsonBoltzmann4D s b (pullbackConfig4D V) = wilsonBoltzmann4D s b V ^ 2 :=
    (coverSite4D_wilsonAction4D_eq_two_mul s b V).2.2
  unfold decoration
  rw [hsq, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (pow_pos hW 2).le)

/-- **The step of the comparison at pulled-back configurations.** For continuous block kernels
    of unit integral from the two boxes of the side `2N` to those of the side `N`: if the
    coarse weight of the half box at `y'`, squared, is at most `exp ω` times the coarse weight
    of the full box at the pull-back, and the decoration of the full box at a pull-back is at
    most `exp o` times its value at every configuration, then the comparison of the side `2N`
    at `y'` is at most the comparison of the side `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_coarse_doubling_at_pullbacks {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) {o ω : ℝ}
    (hdbl : ∀ V, coarseBoltzmann4D G Kh s y' V ^ 2 ≤
      Real.exp ω * coarseBoltzmann4D G Kf s y' (pullbackConfig4D V))
    (hosc : ∀ V V', decoration G Kf s y' y (pullbackConfig4D V) ≤
      Real.exp o * decoration G Kf s y' y V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) :=
  comparison_step_le_of_decoration hs hy hy' N hKh hKhn hKf hKfn pullbackConfig4D
    (fun V ↦ decoration_sq_le_of_coarse_sq_le Kh Kf s y' y V (hdbl V)) hosc

/-- **The step of the comparison after a common kernel, at pulled-back configurations and with
    no cut-off.** Let `K_h, K_f` be continuous block kernels of unit integral from the two boxes
    of the side `2N` to those of the side `N`, `K_f ≥ 0`, and `Q_h, Q_f ≥ 0` continuous kernels
    of unit integral from the two boxes of the side `N` to the two boxes of a side `M`, with
    the coarse weights `C_h, C_f` of `Q` at `y` positive. Write `P_h, P_f` for the pushforwards
    by `Q` of the coarse weights of `K` at `y'`. If for every `V` and `V'`
    `P_h V ^ 2 ≤ exp ω₁ * P_f (pullbackConfig4D V)`,
    `C_f (pullbackConfig4D V) ≤ exp ω₂ * C_h V ^ 2` and
    `P_f (pullbackConfig4D V) * C_f V' ≤ exp o * (P_f V' * C_f (pullbackConfig4D V))`, then
    `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (ω₁ + ω₂ + o)`. -/
theorem comparison_step_le_of_doubling_at_pullbacks {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N M : ℕ) [NeZero N] [NeZero M]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) (hKf0 : ∀ U V, 0 ≤ Kf U V)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D (boxHalf4D M) → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D (boxFull4D M) → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G (boxHalf4D M)) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G (boxFull4D M)) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    (hCh : ∀ V, 0 < coarseBoltzmann4D G Qh s y V)
    (hCf : ∀ V, 0 < coarseBoltzmann4D G Qf s y V) {ω₁ ω₂ o : ℝ}
    (hdbl1 : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ^ 2 ≤
      Real.exp ω₁ * pushWeight Qf (coarseBoltzmann4D G Kf s y') (pullbackConfig4D V))
    (hdbl2 : ∀ V, coarseBoltzmann4D G Qf s y (pullbackConfig4D V) ≤
      Real.exp ω₂ * coarseBoltzmann4D G Qh s y V ^ 2)
    (hrange : ∀ V V',
      pushWeight Qf (coarseBoltzmann4D G Kf s y') (pullbackConfig4D V) *
          coarseBoltzmann4D G Qf s y V' ≤
        Real.exp o * (pushWeight Qf (coarseBoltzmann4D G Kf s y') V' *
          coarseBoltzmann4D G Qf s y (pullbackConfig4D V))) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (ω₁ + ω₂ + o) := by
  have h := comparison_step_le_of_doubling_of_each_lattice hs hy hy' N hKh hKhn hKf hKfn hKf0
    hQh hQhn hQh0 hQf hQfn hQf0 hCh hCf
    (χh := fun _ ↦ 1) (χf := fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_refl 1)
    continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_refl 1)
    (ch := 1) (εf := 0) one_pos zero_lt_one (by simp) (by simp) pullbackConfig4D
    (fun V _ ↦ hdbl1 V) (fun V _ ↦ hdbl2 V) (fun V V' _ _ ↦ hrange V V')
  simp only [Real.log_one, sub_zero, mul_zero, add_zero] at h
  exact h

end

end Aperanton.ComparisonStepAtPulledBackConfigurations4D
