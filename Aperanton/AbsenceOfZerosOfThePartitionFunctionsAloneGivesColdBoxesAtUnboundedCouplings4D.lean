/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PartitionFunctionsFreeOfZerosNearTheRealCouplingsGiveColdBoxesAtUnboundedCouplings4D
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# The absence of zeros of the partition functions alone gives cold boxes at unbounded couplings

The comparison of a side is `2 log Z_half - log Z_full`. Where neither partition function has
a zero on a disc, each has a logarithm there, and the comparison continues to the disc as an
analytic function. This module proves that no bound of that continuation has to be asked:

* the logarithm of a partition function free of zeros on the disc of radius `2 R` has modulus
  at most `4 (|β₀| + R) C` on the disc of radius `R`, with `C` a bound of the action of the box
  (the Borel–Carathéodory theorem; the real part of the logarithm is at most `2 (|β₀| + R) C`
  because the modulus of the partition function at `z` is at most its value at `Re z`); so the
  continuation of the comparison of the side `M` has modulus at most
  `1 / 80 + 768 (β₀ + R) M ^ 4 B` there, `B` a bound of the plaquette function;
* on a segment where a side `L` is cold, `r` doublings make the comparison of the side
  `2 ^ r L` at most `(1 / 68) (17 / 20) ^ (2 ^ r)`;
* the two constants of root 1328 at the exponent `1 / 2` bound the comparison to the right of
  the segment by the geometric mean of the two numbers, and that mean is below `1 / 80` from
  some `r` on, because a fourth power is smaller than an exponential.

## The step

`exists_stage_cold_on_extended_segment`: if a side `L` is cold on `[β₀ - R, β₀]`, `0 < R ≤ β₀`,
there is `r₀` such that for every `r ≥ r₀`: if neither partition function of the side `2 ^ r L`
has a zero in the open disc of radius `2 R` about `β₀`, the side `2 ^ r L` is cold on
`[β₀ - R, β₀ + R tan (π / 8) ^ 2]`.

## The statements on the zeros, and cold boxes at unbounded couplings

* `ZeroFreeNearRealCouplings G s N₀ β₁ R₀`: for every bound `B` there is a radius
  `0 < R ≤ R₀` such that, at every side `M = 2 ^ k N₀` and every `β₀` of `[β₁, B]` with the
  side `M` cold on `[β₀ - R, β₀]`, neither partition function of the side `M` has a zero in
  the open disc of radius `2 R` about `β₀`.
* `unboundedCold_of_zeroFreeNearRealCouplings`: a continuous plaquette function whose
  comparison has the sign and the doubling law, one side cold on `[β₁ - R₀, β₁]` with
  `R₀ ≤ β₁`, and `ZeroFreeNearRealCouplings`, give cold boxes at unbounded couplings.
  `unboundedCold_of_absence_of_zeros`: the same for a compact connected simple Lie group.
  `su2_unboundedCold_of_zeroFreeNearRealCouplings`: for SU(2) the first cold segment is the
  window of the library.
* `ZeroFreeAlongRadii G s N₀ β₁ R`: the same along one chain of couplings, with a radius `R j`
  at the stage `j`; the coupling of the stage `j` is `β₁` plus `tan (π / 8) ^ 2` times the sum
  of the earlier radii. `unboundedCold_of_zeroFreeAlongRadii`: radii that do not increase and
  whose sum is unbounded give cold boxes at unbounded couplings.
  `su2_unboundedCold_of_zeroFree_with_radii_over_stage`: for SU(2), the radii `c / (j + 1)`.

## One box, and the characteristic function of the action

* `complexPartition_ne_zero_of_abs_im_mul_lt`: the partition function of one box, with the
  action bounded by `C` in absolute value, has no zero at a coupling with
  `|Im z| * C < π / 2`. So at each side the clause on the zeros holds with a radius that
  depends on the side; the statements above ask one radius for every side.
* `actionCharFn G s N x y`: the partition function at `x + i y` over the partition function at
  `x`. `complexPartition_ne_zero_iff_actionCharFn_ne_zero`: the partition function has a zero
  at `x + i y` exactly when this function vanishes.
-/

set_option autoImplicit false

namespace Aperanton.ZeroFreeAlone

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.ComplexCouplingContinuation
open Aperanton.ZeroFreePartition

/-! ## AZ1. The action is at most the number of plaquettes times the bound of the function -/

/-- **AZ1.** With the plaquette function bounded by `Bs` in absolute value, the action at the
    coupling `1` is at most the number of plaquettes times `Bs`. -/
theorem abs_plaqSum_le_card_mul {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} {Bs : ℝ} (hB : ∀ u : G, |s u| ≤ Bs) (U : Link4D N → G) :
    |plaqSum s U| ≤ (Fintype.card (Plaquette4D N) : ℝ) * Bs := by
  unfold plaqSum
  calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
      ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D N, Bs := Finset.sum_le_sum fun p _ ↦ hB _
    _ = (Fintype.card (Plaquette4D N) : ℝ) * Bs := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **AZ1.** On the half box of the side `M` the action is at most `48 M ^ 4 Bs`. -/
theorem abs_plaqSum_half_le {G : Type*} [Group G] {s : G → ℝ} {Bs : ℝ}
    (hB : ∀ u : G, |s u| ≤ Bs) (M : ℕ) [NeZero M] (U : Link4D (boxHalf4D M) → G) :
    |plaqSum s U| ≤ 48 * (M : ℝ) ^ 4 * Bs := by
  have h := abs_plaqSum_le_card_mul hB U
  rw [card_plaquette4D_half] at h
  push_cast at h
  exact h

/-- **AZ1.** On the full box of the side `M` the action is at most `96 M ^ 4 Bs`. -/
theorem abs_plaqSum_full_le {G : Type*} [Group G] {s : G → ℝ} {Bs : ℝ}
    (hB : ∀ u : G, |s u| ≤ Bs) (M : ℕ) [NeZero M] (U : Link4D (boxFull4D M) → G) :
    |plaqSum s U| ≤ 96 * (M : ℝ) ^ 4 * Bs := by
  have h := abs_plaqSum_le_card_mul hB U
  rw [card_plaquette4D_full] at h
  push_cast at h
  exact h

/-! ## AZ2. The modulus of the partition function at a complex coupling -/

/-- **AZ2.** With the action bounded by `C` in absolute value, the partition function at a real
    coupling `x` is at most `exp (|x| * C)`. -/
theorem wilsonPartition4D_le_exp_of_abs_plaqSum_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {C : ℝ} (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) (x : ℝ) :
    wilsonPartition4D G s x N ≤ Real.exp (|x| * C) := by
  have h1 : ∫ U : Link4D N → G, wilsonBoltzmann4D s x U ∂(linkHaar4D G N) ≤
      ∫ _U : Link4D N → G, Real.exp (|x| * C) ∂(linkHaar4D G N) := by
    refine integral_mono
      (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs x))
      (integrable_const _) fun U ↦ ?_
    change wilsonBoltzmann4D s x U ≤ Real.exp (|x| * C)
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_exp.mpr ?_
    calc x * plaqSum s U ≤ |x * plaqSum s U| := le_abs_self _
      _ = |x| * |plaqSum s U| := abs_mul _ _
      _ ≤ |x| * C := mul_le_mul_of_nonneg_left (hC U) (abs_nonneg _)
  have h2 : ∫ _U : Link4D N → G, Real.exp (|x| * C) ∂(linkHaar4D G N) =
      Real.exp (|x| * C) := by simp
  unfold wilsonPartition4D
  exact h1.trans_eq h2

/-- **AZ2.** With the action bounded by `C` in absolute value, the partition function at a real
    coupling `x` is at least `exp (-(|x| * C))`. -/
theorem exp_neg_le_wilsonPartition4D_of_abs_plaqSum_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {C : ℝ}
    (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) (x : ℝ) :
    Real.exp (-(|x| * C)) ≤ wilsonPartition4D G s x N := by
  have h1 : ∫ _U : Link4D N → G, Real.exp (-(|x| * C)) ∂(linkHaar4D G N) ≤
      ∫ U : Link4D N → G, wilsonBoltzmann4D s x U ∂(linkHaar4D G N) := by
    refine integral_mono (integrable_const _)
      (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs x))
      fun U ↦ ?_
    change Real.exp (-(|x| * C)) ≤ wilsonBoltzmann4D s x U
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_exp.mpr ?_
    have h3 : |x * plaqSum s U| ≤ |x| * C := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC U) (abs_nonneg _)
    linarith [neg_abs_le (x * plaqSum s U)]
  have h2 : ∫ _U : Link4D N → G, Real.exp (-(|x| * C)) ∂(linkHaar4D G N) =
      Real.exp (-(|x| * C)) := by simp
  unfold wilsonPartition4D
  exact h2.symm.le.trans h1

/-- **AZ2.** The modulus of the partition function at a complex coupling is at most the
    partition function at the real part of the coupling. -/
theorem norm_complexPartition_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : ℂ) :
    ‖complexPartition G s N z‖ ≤ wilsonPartition4D G s z.re N := by
  unfold complexPartition wilsonPartition4D
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ‖Complex.exp (z * (plaqSum s U : ℂ))‖ = wilsonBoltzmann4D s z.re U
  rw [Complex.norm_exp, wilsonBoltzmann4D_eq_exp_plaqSum]
  congr 1
  simp [Complex.mul_re]

/-! ## AZ3. The logarithm of an entire function on a disc where it has no zero -/

/-- **AZ3.** An entire function with no zero in the open disc of radius `ρ` about `c` is
    `f c * exp g` there, with `g c = 0` and `g' = f' / f` on the disc. The function `g` is a
    primitive of `f' / f` on the disc. -/
theorem exists_log_on_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {ρ : ℝ}
    (hne : ∀ z ∈ Metric.ball c ρ, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ (∀ z ∈ Metric.ball c ρ, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ Metric.ball c ρ, f z = f c * Complex.exp (g z) := by
  have hq : DifferentiableOn ℂ (fun z : ℂ ↦ deriv f z / f z) (Metric.ball c ρ) := fun z hz ↦
    ((hf.deriv z).div (hf z) (hne z hz)).differentiableWithinAt
  obtain ⟨g, hgc, hg⟩ := hq.isExactOn_ball.with_val_at c 0
  refine ⟨g, hgc, hg, fun z hz ↦ ?_⟩
  have hc : c ∈ Metric.ball c ρ :=
    Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hz))
  have hu : ∀ w ∈ Metric.ball c ρ,
      HasDerivAt (fun w : ℂ ↦ f w * Complex.exp (-(g w))) 0 w := by
    intro w hw
    have h1 : HasDerivAt f (deriv f w) w := (hf w).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(g w)))
        (Complex.exp (-(g w)) * (-(deriv f w / f w))) w := ((hg w hw).neg).cexp
    have hinv : f w * (f w)⁻¹ = 1 := mul_inv_cancel₀ (hne w hw)
    have h4 : deriv f w * Complex.exp (-(g w)) +
        f w * (Complex.exp (-(g w)) * (-(deriv f w / f w))) = 0 := by
      calc deriv f w * Complex.exp (-(g w)) +
            f w * (Complex.exp (-(g w)) * (-(deriv f w / f w)))
          = deriv f w * Complex.exp (-(g w)) -
              deriv f w * Complex.exp (-(g w)) * (f w * (f w)⁻¹) := by
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by
            rw [hinv]
            ring
    exact (h1.mul h2).congr_deriv h4
  have hconst : f z * Complex.exp (-(g z)) = f c * Complex.exp (-(g c)) :=
    IsOpen.is_const_of_deriv_eq_zero (f := fun w : ℂ ↦ f w * Complex.exp (-(g w)))
      Metric.isOpen_ball (convex_ball c ρ).isPreconnected
      (fun w hw ↦ (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hu w hw).deriv) hz hc
  rw [hgc, neg_zero, Complex.exp_zero, mul_one] at hconst
  calc f z = f z * Complex.exp (-(g z)) * Complex.exp (g z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f c * Complex.exp (g z) := by rw [hconst]

/-- **AZ3.** ON THE REAL DIAMETER THE LOGARITHM IS THE REAL LOGARITHM. Let `f` be entire and
    equal to a positive real function `fr` on the real axis, and let `g` be its logarithm on
    the disc of radius `ρ` about the real point `β₀`. Then at every real `x` of the disc
    `g x = log (fr x) - log (fr β₀)`: the imaginary part of `g` has derivative zero along the
    real diameter and vanishes at `β₀`. -/
theorem log_on_ball_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) {fr : ℝ → ℝ}
    (hfr : ∀ x : ℝ, f (x : ℂ) = ((fr x : ℝ) : ℂ)) (hpos : ∀ x : ℝ, 0 < fr x) {β₀ ρ : ℝ}
    {g : ℂ → ℂ} (hg0 : g (β₀ : ℂ) = 0)
    (hg : ∀ z ∈ Metric.ball (β₀ : ℂ) ρ, HasDerivAt g (deriv f z / f z) z)
    (hexp : ∀ z ∈ Metric.ball (β₀ : ℂ) ρ, f z = f (β₀ : ℂ) * Complex.exp (g z))
    {x : ℝ} (hx : |x - β₀| < ρ) :
    g (x : ℂ) = ((Real.log (fr x) - Real.log (fr β₀) : ℝ) : ℂ) := by
  have hball : ∀ y : ℝ, |y - β₀| < ρ → (y : ℂ) ∈ Metric.ball (β₀ : ℂ) ρ := by
    intro y hy
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hy
  have hDim : ∀ y : ℝ, (deriv f (y : ℂ)).im = 0 := by
    intro y
    have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * f w) (-Complex.I * deriv f (y : ℂ))
        (y : ℂ) := ((hf (y : ℂ)).hasDerivAt).const_mul (-Complex.I)
    have h2 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * f (t : ℂ)).re)
        ((-Complex.I * deriv f (y : ℂ)).re) y := h1.real_of_complex
    have h3 : (fun t : ℝ ↦ (-Complex.I * f (t : ℂ)).re) = fun _ ↦ (0 : ℝ) := by
      funext t
      rw [hfr t]
      simp
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const y (0 : ℝ))
    simpa using h4
  have hι : ∀ y : ℝ, |y - β₀| < ρ →
      HasDerivAt (fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re) 0 y := by
    intro y hy
    have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * g w)
        (-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))) (y : ℂ) :=
      (hg (y : ℂ) (hball y hy)).const_mul (-Complex.I)
    have h2 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re)
        ((-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))).re) y := h1.real_of_complex
    have hD : deriv f (y : ℂ) = (((deriv f (y : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hDim y]
    have h3 : (-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))).re = 0 := by
      rw [hfr y, hD, ← Complex.ofReal_div]
      simp
    exact h2.congr_deriv h3
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hx
  have hmem : ∀ y : ℝ, y ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ) → |y - β₀| < ρ := by
    intro y hy
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hxmem : x ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ) := by
    rw [abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβmem : β₀ ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ) := ⟨by linarith, by linarith⟩
  have hconst : (-Complex.I * g (x : ℂ)).re = (-Complex.I * g (β₀ : ℂ)).re :=
    IsOpen.is_const_of_deriv_eq_zero (f := fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re)
      isOpen_Ioo isPreconnected_Ioo
      (fun y hy ↦ (hι y (hmem y hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hι y (hmem y hy)).deriv) hxmem hβmem
  have him : (g (x : ℂ)).im = 0 := by
    rw [hg0] at hconst
    simpa using hconst
  have hgx : g (x : ℂ) = (((g (x : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have h5 := hexp (x : ℂ) (hball x hx)
  rw [hfr x, hfr β₀, hgx, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h5
  have h6 : fr x = fr β₀ * Real.exp ((g (x : ℂ)).re) := Complex.ofReal_injective h5
  have h7 : Real.log (fr x) = Real.log (fr β₀) + (g (x : ℂ)).re := by
    rw [h6, Real.log_mul (hpos β₀).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h8 : (g (x : ℂ)).re = Real.log (fr x) - Real.log (fr β₀) := by linarith
  rw [hgx, h8]

/-- **AZ3.** THE MODULUS FROM THE REAL PART. A function analytic in the open disc of radius
    `2 ρ` about `c`, zero at `c`, with real part at most `Λ` in the disc, has modulus at most
    `2 Λ` on the closed disc of radius `ρ` (the Borel–Carathéodory theorem at half the
    radius). -/
theorem norm_le_two_mul_of_re_le_on_double_ball {g : ℂ → ℂ} {c : ℂ} {ρ Λ : ℝ} (hρ : 0 < ρ)
    (hΛ : 0 ≤ Λ) (hg : DifferentiableOn ℂ g (Metric.ball c (2 * ρ))) (hgc : g c = 0)
    (hre : ∀ z ∈ Metric.ball c (2 * ρ), (g z).re ≤ Λ) {z : ℂ}
    (hz : z ∈ Metric.closedBall c ρ) :
    ‖g z‖ ≤ 2 * Λ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) (2 * ρ) → c + w ∈ Metric.ball c (2 * ρ) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hsh : DifferentiableOn ℂ (fun w : ℂ ↦ g (c + w)) (Metric.ball (0 : ℂ) (2 * ρ)) := by
    intro w hw
    have h1 : DifferentiableAt ℂ g (c + w) :=
      (hg (c + w) (hmem w hw)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmem w hw))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ c + w) w := differentiableAt_id.const_add c
    exact (h1.comp w h2).differentiableWithinAt
  have hmaps : Set.MapsTo (fun w : ℂ ↦ g (c + w)) (Metric.ball (0 : ℂ) (2 * ρ))
      {u : ℂ | u.re ≤ Λ + ε / 2} := by
    intro w hw
    have h := hre (c + w) (hmem w hw)
    change (g (c + w)).re ≤ Λ + ε / 2
    linarith
  have hn : ‖z - c‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hz
  have hzw : z - c ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
    rw [mem_ball_zero_iff]
    linarith
  have key : ‖g (c + (z - c))‖ ≤ 2 * (Λ + ε / 2) * ‖z - c‖ / (2 * ρ - ‖z - c‖) :=
    Complex.borelCaratheodory_zero (by linarith) hsh hmaps (by linarith) hzw (by simp [hgc])
  have h3 : 2 * (Λ + ε / 2) * ‖z - c‖ / (2 * ρ - ‖z - c‖) ≤ 2 * (Λ + ε / 2) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Λ + ε / 2)
      (by linarith : (0 : ℝ) ≤ ρ - ‖z - c‖)]
  have h4 : c + (z - c) = z := by ring
  rw [h4] at key
  linarith

/-! ## AZ4. The logarithm of a partition function free of zeros on a disc -/

/-- **AZ4.** THE LOGARITHM OF THE PARTITION FUNCTION. Let the action of a box be bounded by `C`
    in absolute value and let its partition function have no zero in the open disc of radius
    `2 R` about a real `β₀`. Then there is `g`, analytic in that disc, with modulus at most
    `4 (|β₀| + R) C` on the closed disc of radius `R`, and equal to
    `log Z (x) - log Z (β₀)` at every real `x` of the disc of radius `2 R`. -/
theorem exists_log_complexPartition (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {C : ℝ} (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) {β₀ R : ℝ}
    (hR : 0 < R)
    (hne : ∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R), complexPartition G s N z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (β₀ : ℂ) (2 * R)) ∧
      (∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖g z‖ ≤ 4 * (|β₀| + R) * C) ∧
      ∀ x : ℝ, |x - β₀| < 2 * R →
        g (x : ℂ) = ((Real.log (wilsonPartition4D G s x N) -
          Real.log (wilsonPartition4D G s β₀ N) : ℝ) : ℂ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ ↦ 1)
  have hZd := differentiable_complexPartition G hs N
  have hZ0 := wilsonPartition4D_pos G hs β₀ N
  obtain ⟨g, hg0, hgd, hgexp⟩ := exists_log_on_ball hZd hne
  have hgdiff : DifferentiableOn ℂ g (Metric.ball (β₀ : ℂ) (2 * R)) := fun z hz ↦
    (hgd z hz).differentiableAt.differentiableWithinAt
  have hre : ∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R), (g z).re ≤ 2 * (|β₀| + R) * C := by
    intro z hz
    have h2 : ‖complexPartition G s N z‖ =
        wilsonPartition4D G s β₀ N * Real.exp ((g z).re) := by
      rw [hgexp z hz, norm_mul, Complex.norm_exp, complexPartition_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hZ0.le]
    have h3 := norm_complexPartition_le G (s := s) N z
    have h4 := wilsonPartition4D_le_exp_of_abs_plaqSum_le G hs N hC z.re
    have h5 := exp_neg_le_wilsonPartition4D_of_abs_plaqSum_le G hs N hC β₀
    have h6 : Real.exp (-(|β₀| * C) + (g z).re) ≤ Real.exp (|z.re| * C) := by
      rw [Real.exp_add]
      calc Real.exp (-(|β₀| * C)) * Real.exp ((g z).re)
          ≤ wilsonPartition4D G s β₀ N * Real.exp ((g z).re) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = ‖complexPartition G s N z‖ := h2.symm
        _ ≤ Real.exp (|z.re| * C) := h3.trans h4
    have h7 := Real.exp_le_exp.mp h6
    have h8 : |z.re| ≤ |β₀| + 2 * R := by
      have ha := Complex.abs_re_le_norm (z - (β₀ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at ha
      have hb : ‖z - (β₀ : ℂ)‖ < 2 * R := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have hc := abs_sub_abs_le_abs_sub z.re β₀
      linarith
    have h9 := mul_le_mul_of_nonneg_right h8 hC0
    linarith
  refine ⟨g, hgdiff, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · have h := norm_le_two_mul_of_re_le_on_double_ball hR (by positivity) hgdiff hg0 hre hz
    linarith
  · exact log_on_ball_real (fr := fun y ↦ wilsonPartition4D G s y N) hZd
      (fun y ↦ complexPartition_ofReal G s N y) (fun y ↦ wilsonPartition4D_pos G hs y N)
      hg0 hgd hgexp hx

/-! ## AZ5. The two constants at the exponent one half -/

/-- **AZ5.** `tan (π / 8)` is positive. -/
theorem tan_pi_div_eight_pos : 0 < Real.tan (Real.pi / 8) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])

/-- **AZ5.** `tan (π / 8)` is below `1`. -/
theorem tan_pi_div_eight_lt_one : Real.tan (Real.pi / 8) < 1 := by
  have h := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 8)
    (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)
    (by linarith [Real.pi_pos] : Real.pi / 8 < Real.pi / 4)
  rwa [Real.tan_pi_div_four] at h

/-- **AZ5.** THE EXPONENT OF THE TWO CONSTANTS. For a function analytic in the open disc of
    radius `R` about a real `β₀`, continuous on the closed disc, of modulus at most `M₁` there
    and at most `m` on the real radius `[β₀ - R, β₀]`: at every real `x` of
    `(β₀, β₀ + R tan θ ^ 2]`, `0 < θ ≤ π / 4`, the modulus is at most `m ^ (1 - t) * M₁ ^ t`
    for some `t ≥ 0` with `t * (π / 4) ≤ θ`. -/
theorem exists_exponent_of_slitDisc {F : ℂ → ℂ} {β₀ R M₁ m θ : ℝ} (hR : 0 < R)
    (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 4)
    (hF : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R))
    (hFM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁)
    (hleft : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → ‖F (y : ℂ)‖ ≤ m)
    {x : ℝ} (hx1 : β₀ < x) (hx2 : x ≤ β₀ + R * Real.tan θ ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t * (Real.pi / 4) ≤ θ ∧ ‖F (x : ℂ)‖ ≤ m ^ (1 - t) * M₁ ^ t := by
  have htan0 : 0 ≤ Real.tan θ :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 (by linarith [Real.pi_pos])).le
  have hδ0 : 0 < x - β₀ := by linarith
  have hsq0 : 0 ≤ Real.sqrt ((x - β₀) / R) := Real.sqrt_nonneg _
  have ha0 : 0 ≤ Real.arctan (Real.sqrt ((x - β₀) / R)) := Real.arctan_nonneg.mpr hsq0
  have hale : Real.arctan (Real.sqrt ((x - β₀) / R)) ≤ θ := by
    have h2 : (x - β₀) / R ≤ Real.tan θ ^ 2 := by
      rw [div_le_iff₀ hR]
      linarith
    have h1 : Real.sqrt ((x - β₀) / R) ≤ Real.tan θ := by
      calc Real.sqrt ((x - β₀) / R) ≤ Real.sqrt (Real.tan θ ^ 2) := Real.sqrt_le_sqrt h2
        _ = Real.tan θ := Real.sqrt_sq htan0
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
  have key := norm_le_of_slitDisc hR hF hFM hleft hτ0 hτle
  rw [hpt] at key
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  refine ⟨2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2),
    div_nonneg hτ0 hpi.le, ?_, key⟩
  have h : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) * (Real.pi / 4) =
      Real.arctan (Real.sqrt ((x - β₀) / R)) := by
    rw [div_mul_eq_mul_div, div_eq_iff hpi.ne']
    ring
  rw [h]
  exact hale

/-- **AZ5.** THE GEOMETRIC MEAN BELOW THE BAR. For `0 ≤ m ≤ c`, `0 ≤ M₁`, `m * M₁ ≤ c ^ 2`
    and `0 ≤ t ≤ 1 / 2`, `m ^ (1 - t) * M₁ ^ t ≤ c`. -/
theorem rpow_mul_rpow_le_of_mul_le_sq {m M₁ t c : ℝ} (hm0 : 0 ≤ m) (hM0 : 0 ≤ M₁)
    (hc : 0 < c) (hmc : m ≤ c) (hmM : m * M₁ ≤ c ^ 2) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    m ^ (1 - t) * M₁ ^ t ≤ c := by
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]
    exact hc.le
  · have h1 : m ^ (1 - t) = m ^ (1 - 2 * t) * m ^ t := by
      rw [← Real.rpow_add hm]
      congr 1
      ring
    have h2 : m ^ t * M₁ ^ t = (m * M₁) ^ t := (Real.mul_rpow hm.le hM0).symm
    have h3 : m ^ (1 - 2 * t) ≤ c ^ (1 - 2 * t) := Real.rpow_le_rpow hm.le hmc (by linarith)
    have h4 : (m * M₁) ^ t ≤ (c ^ 2) ^ t :=
      Real.rpow_le_rpow (mul_nonneg hm.le hM0) hmM ht0
    have h5 : (c ^ 2) ^ t = c ^ (2 * t) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hc.le]
    have h6 : c ^ (1 - 2 * t) * c ^ (2 * t) = c := by
      rw [← Real.rpow_add hc]
      have h : 1 - 2 * t + 2 * t = 1 := by ring
      rw [h, Real.rpow_one]
    calc m ^ (1 - t) * M₁ ^ t = m ^ (1 - 2 * t) * (m ^ t * M₁ ^ t) := by
          rw [h1]
          ring
      _ = m ^ (1 - 2 * t) * (m * M₁) ^ t := by rw [h2]
      _ ≤ c ^ (1 - 2 * t) * (c ^ 2) ^ t :=
          mul_le_mul h3 h4 (Real.rpow_nonneg (mul_nonneg hm.le hM0) _)
            (Real.rpow_nonneg hc.le _)
      _ = c ^ (1 - 2 * t) * c ^ (2 * t) := by rw [h5]
      _ = c := h6

/-! ## AZ6. Repeated doubling on a cold segment, and the stage from which the product is small -/

/-- **AZ6.** `(1 / 68) (17 / 20) ^ (2 ^ r) ≤ 1 / 80`. -/
theorem small_left_le (r : ℕ) : 1 / 68 * (17 / 20 : ℝ) ^ (2 ^ r) ≤ 1 / 80 := by
  have hq : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 17 / 20 := by
    calc (17 / 20 : ℝ) ^ (2 ^ r) ≤ (17 / 20 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
      _ = 17 / 20 := pow_one _
  linarith

/-- **AZ6.** REPEATED DOUBLING. For a comparison with the sign and the doubling law, a side
    `L` cold at a coupling has, after `r` doublings, comparison at most
    `(1 / 68) (17 / 20) ^ (2 ^ r)` at that coupling. -/
theorem iterated_doubling {A : ℝ → ℕ → ℝ} (hI : InterfaceICrit A) {L : ℕ} {y : ℝ}
    (hcold : A y L ≤ 1 / 80) (r : ℕ) :
    A y (2 ^ r * L) ≤ 1 / 68 * (17 / 20 : ℝ) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    linarith
  | succ r ih =>
    have h80 : A y (2 ^ r * L) ≤ 1 / 80 := ih.trans (small_left_le r)
    have hd := hI.hdoub y (2 ^ r * L) h80
    have hnn := hI.hA_nonneg y (2 ^ r * L)
    have hpow : 2 ^ (r + 1) * L = 2 * (2 ^ r * L) := by ring
    have hsq : (17 / 20 : ℝ) ^ (2 ^ (r + 1)) = ((17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h2 : (A y (2 ^ r * L)) ^ 2 ≤ (1 / 68 * (17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 :=
      pow_le_pow_left₀ hnn ih 2
    rw [hpow, hsq]
    nlinarith

/-- **AZ6.** THE STAGE FROM WHICH THE PRODUCT IS SMALL. For `K ≥ 0` there is `r₀` such that for
    every `r ≥ r₀`,
    `(1 / 68) (17 / 20) ^ (2 ^ r) * (1 / 80 + K (2 ^ r) ^ 4) ≤ 1 / 6400`: a fourth power over
    an exponential tends to zero. -/
theorem exists_stage_small_product {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      1 / 68 * (17 / 20 : ℝ) ^ (2 ^ r) * (1 / 80 + K * ((2 : ℝ) ^ r) ^ 4) ≤ 1 / 6400 := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / (20 / 17 : ℝ) ^ n) Filter.atTop
      (nhds 0) := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num)
  have h2 : Filter.Tendsto (fun r : ℕ ↦ 2 ^ r) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hK1 : (0 : ℝ) < 1 / 80 + K := by positivity
  have hε : (0 : ℝ) < 68 / (6400 * (1 / 80 + K)) := by positivity
  obtain ⟨r₀, hr₀⟩ :=
    Filter.eventually_atTop.mp ((h1.comp h2).eventually (gt_mem_nhds hε))
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have h5 : ((2 ^ r : ℕ) : ℝ) ^ 4 / (20 / 17 : ℝ) ^ (2 ^ r) <
      68 / (6400 * (1 / 80 + K)) := hr₀ r hr
  push_cast at h5
  have hP : (0 : ℝ) < (20 / 17 : ℝ) ^ (2 ^ r) := by positivity
  have hw1 : (1 : ℝ) ≤ ((2 : ℝ) ^ r) ^ 4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hq : (17 / 20 : ℝ) ^ (2 ^ r) = ((20 / 17 : ℝ) ^ (2 ^ r))⁻¹ := by
    rw [← inv_pow]
    norm_num
  have h6a : ((2 : ℝ) ^ r) ^ 4 < 68 / (6400 * (1 / 80 + K)) * (20 / 17 : ℝ) ^ (2 ^ r) :=
    (div_lt_iff₀ hP).mp h5
  have h6 : ((2 : ℝ) ^ r) ^ 4 * (6400 * (1 / 80 + K)) < 68 * (20 / 17 : ℝ) ^ (2 ^ r) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h6a
    exact h6a
  have hPi : (0 : ℝ) < ((20 / 17 : ℝ) ^ (2 ^ r))⁻¹ := inv_pos.mpr hP
  have hmul : (20 / 17 : ℝ) ^ (2 ^ r) * ((20 / 17 : ℝ) ^ (2 ^ r))⁻¹ = 1 :=
    mul_inv_cancel₀ hP.ne'
  have h7 : ((2 : ℝ) ^ r) ^ 4 * (6400 * (1 / 80 + K)) * ((20 / 17 : ℝ) ^ (2 ^ r))⁻¹ <
      68 := by
    have h := mul_lt_mul_of_pos_right h6 hPi
    rw [mul_assoc 68, hmul, mul_one] at h
    exact h
  rw [hq]
  have h8 := mul_nonneg hPi.le (sub_nonneg.mpr hw1)
  have h9 := mul_nonneg (mul_nonneg hK hPi.le) (sub_nonneg.mpr hw1)
  nlinarith

/-! ## AZ7. The step -/

/-- **AZ7.** THE STEP FOR A SIDE WITH A SMALL COMPARISON ON THE LEFT RADIUS. Let the plaquette
    function be continuous and bounded by `Bs`. For a side `M`, a coupling `β₀` and a radius
    `0 < R ≤ β₀`: if the comparison of the side `M` is nonnegative, at most `m ≤ 1 / 80` on
    `[β₀ - R, β₀]`, with `m * (1 / 80 + 768 (β₀ + R) M ^ 4 Bs) ≤ 1 / 6400`, and neither
    partition function of the side `M` has a zero in the open disc of radius `2 R` about
    `β₀`, then the side `M` is cold on `[β₀ - R, β₀ + R tan (π / 8) ^ 2]`. -/
theorem cold_on_extended_segment_of_small_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {Bs : ℝ}
    (hB : ∀ u : G, |s u| ≤ Bs) (M : ℕ) [NeZero M] {β₀ R m : ℝ} (hR : 0 < R)
    (hRβ : R ≤ β₀) (hnn : ∀ y : ℝ, 0 ≤ swapDefect4D G s y M)
    (hleft : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → swapDefect4D G s y M ≤ m)
    (hm80 : m ≤ 1 / 80)
    (hmM : m * (1 / 80 + 768 * (β₀ + R) * (M : ℝ) ^ 4 * Bs) ≤ 1 / 6400)
    (hzh : ∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R), complexPartition G s (boxHalf4D M) z ≠ 0)
    (hzf : ∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R), complexPartition G s (boxFull4D M) z ≠ 0)
    (x : ℝ) (hx1 : β₀ - R ≤ x) (hx2 : x ≤ β₀ + R * Real.tan (Real.pi / 8) ^ 2) :
    swapDefect4D G s x M ≤ 1 / 80 := by
  have hM0 : 0 < M := NeZero.pos M
  have hβ0 : 0 < β₀ := by linarith
  have hBs : 0 ≤ Bs := (abs_nonneg _).trans (hB 1)
  rcases le_or_gt x β₀ with hxle | hxgt
  · exact (hleft x hx1 hxle).trans hm80
  obtain ⟨gh, hghd, hghb, hghr⟩ := exists_log_complexPartition G hs (boxHalf4D M)
    (abs_plaqSum_half_le hB M) hR hzh
  obtain ⟨gf, hgfd, hgfb, hgfr⟩ := exists_log_complexPartition G hs (boxFull4D M)
    (abs_plaqSum_full_le hB M) hR hzf
  have ha0 : 0 ≤ swapDefect4D G s β₀ M := hnn β₀
  have ham : swapDefect4D G s β₀ M ≤ m := hleft β₀ (by linarith) le_rfl
  have hm0 : 0 ≤ m := ha0.trans ham
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ,
      ∀ z, F z = ((swapDefect4D G s β₀ M : ℝ) : ℂ) + gh z + gh z - gf z := ⟨_, fun _ ↦ rfl⟩
  have hDβ : swapDefect4D G s β₀ M =
      2 * Real.log (wilsonPartition4D G s β₀ (boxHalf4D M)) -
        Real.log (wilsonPartition4D G s β₀ (boxFull4D M)) :=
    swapDefect4D_of_nonneg G s hβ0.le hM0
  have hFreal : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ + R →
      F (y : ℂ) = ((swapDefect4D G s y M : ℝ) : ℂ) := by
    intro y hy1 hy2
    have hy : |y - β₀| < 2 * R := by
      rw [abs_lt]
      constructor <;> linarith
    have hDy : swapDefect4D G s y M =
        2 * Real.log (wilsonPartition4D G s y (boxHalf4D M)) -
          Real.log (wilsonPartition4D G s y (boxFull4D M)) :=
      swapDefect4D_of_nonneg G s (by linarith) hM0
    rw [hF, hghr y hy, hgfr y hy, hDy, hDβ]
    push_cast
    ring
  have hFd : DifferentiableOn ℂ F (Metric.ball (β₀ : ℂ) (2 * R)) := by
    have h1 : DifferentiableOn ℂ
        (fun z : ℂ ↦ ((swapDefect4D G s β₀ M : ℝ) : ℂ) + gh z + gh z - gf z)
        (Metric.ball (β₀ : ℂ) (2 * R)) :=
      (((differentiableOn_const _).add hghd).add hghd).sub hgfd
    exact h1.congr fun z _ ↦ hF z
  have hFdc : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R) :=
    hFd.diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))
  have hFM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R,
      ‖F z‖ ≤ 1 / 80 + 768 * (β₀ + R) * (M : ℝ) ^ 4 * Bs := by
    intro z hz
    have h1 := hghb z hz
    have h2 := hgfb z hz
    rw [abs_of_pos hβ0] at h1 h2
    rw [hF z]
    have e1 := norm_sub_le (((swapDefect4D G s β₀ M : ℝ) : ℂ) + gh z + gh z) (gf z)
    have e2 := norm_add_le (((swapDefect4D G s β₀ M : ℝ) : ℂ) + gh z) (gh z)
    have e3 := norm_add_le ((swapDefect4D G s β₀ M : ℝ) : ℂ) (gh z)
    have e4 : ‖((swapDefect4D G s β₀ M : ℝ) : ℂ)‖ = swapDefect4D G s β₀ M := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    linarith
  have hleftF : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → ‖F (y : ℂ)‖ ≤ m := by
    intro y hy1 hy2
    rw [hFreal y hy1 (by linarith), Complex.norm_real, Real.norm_of_nonneg (hnn y)]
    exact hleft y hy1 hy2
  have hτ0 := tan_pi_div_eight_pos
  have hτ1 := tan_pi_div_eight_lt_one
  have hxR : x ≤ β₀ + R := by
    have h : Real.tan (Real.pi / 8) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr h)]
  obtain ⟨t, ht0, htθ, hbound⟩ := exists_exponent_of_slitDisc hR
    (by positivity : (0 : ℝ) < Real.pi / 8) (by linarith [Real.pi_pos]) hFdc hFM hleftF hxgt hx2
  have ht : t ≤ 1 / 2 := by nlinarith [Real.pi_pos]
  rw [hFreal x hx1 hxR, Complex.norm_real, Real.norm_of_nonneg (hnn x)] at hbound
  have hM1 : 0 ≤ 1 / 80 + 768 * (β₀ + R) * (M : ℝ) ^ 4 * Bs := by positivity
  have hsq : m * (1 / 80 + 768 * (β₀ + R) * (M : ℝ) ^ 4 * Bs) ≤ (1 / 80 : ℝ) ^ 2 := by
    have h : ((1 : ℝ) / 80) ^ 2 = 1 / 6400 := by norm_num
    rw [h]
    exact hmM
  exact hbound.trans
    (rpow_mul_rpow_le_of_mul_le_sq hm0 hM1 (by norm_num) hm80 hsq ht0 ht)

/-- **AZ7.** THE STEP. Let the plaquette function be continuous and let its comparison have the
    sign and the doubling law. If a side `L` is cold on `[β₀ - R, β₀]`, `0 < R ≤ β₀`, there is
    `r₀` such that for every `r ≥ r₀`: if neither partition function of the side `2 ^ r * L`
    has a zero in the open disc of radius `2 R` about `β₀`, then the side `2 ^ r * L` is cold
    on `[β₀ - R, β₀ + R tan (π / 8) ^ 2]`. No bound of a continuation is asked. -/
theorem exists_stage_cold_on_extended_segment (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hI : InterfaceICrit (swapDefect4D G s)) {L : ℕ} {β₀ R : ℝ} (hR : 0 < R) (hRβ : R ≤ β₀)
    (hcold : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → swapDefect4D G s x L ≤ 1 / 80) :
    ∃ r₀ : ℕ, ∀ (r : ℕ) [NeZero (2 ^ r * L)], r₀ ≤ r →
      (∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R),
        complexPartition G s (boxHalf4D (2 ^ r * L)) z ≠ 0 ∧
          complexPartition G s (boxFull4D (2 ^ r * L)) z ≠ 0) →
      ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ + R * Real.tan (Real.pi / 8) ^ 2 →
        swapDefect4D G s x (2 ^ r * L) ≤ 1 / 80 := by
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, ∀ u : G, |s u| ≤ Bs := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
    exact ⟨C, fun u ↦ by simpa [Real.norm_eq_abs] using hC u (Set.mem_univ u)⟩
  have hBs0 : 0 ≤ Bs := (abs_nonneg _).trans (hBs 1)
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨r₀, hr₀⟩ := exists_stage_small_product
    (K := 768 * (β₀ + R) * (L : ℝ) ^ 4 * Bs) (by positivity)
  refine ⟨r₀, fun r inst hr hz x hx1 hx2 ↦ ?_⟩
  have hm := hr₀ r hr
  refine cold_on_extended_segment_of_small_left G hs hBs (2 ^ r * L) hR hRβ
    (fun y ↦ hI.hA_nonneg y _) (fun y hy1 hy2 ↦ iterated_doubling hI (hcold y hy1 hy2) r)
    (small_left_le r) ?_ (fun z hz' ↦ (hz z hz').1) (fun z hz' ↦ (hz z hz').2) x hx1 hx2
  have hcast : ((2 ^ r * L : ℕ) : ℝ) ^ 4 = ((2 : ℝ) ^ r) ^ 4 * (L : ℝ) ^ 4 := by
    push_cast
    ring
  have e : 768 * (β₀ + R) * (((2 : ℝ) ^ r) ^ 4 * (L : ℝ) ^ 4) * Bs =
      768 * (β₀ + R) * (L : ℝ) ^ 4 * Bs * ((2 : ℝ) ^ r) ^ 4 := by ring
  rw [hcast, e]
  exact hm

/-! ## AZ8. One radius on every bounded range of couplings -/

/-- **AZ8.** THE SLIDING COLD SEGMENT, AT SOME SIDE OF THE CHAIN. If one side `N₀` is cold on
    `[β₁ - R₀, β₁]`, and for every bound `B` there are a length `0 < R ≤ R₀` and a gain
    `g > 0` such that, at every `k` and every `β₀` in `[β₁, B]`, the side `2 ^ k * N₀` cold on
    `[β₀ - R, β₀]` makes some side `2 ^ k' * N₀` cold on `[β₀ + g - R, β₀ + g]`, then there are
    cold boxes at unbounded couplings. -/
theorem unboundedCold_of_sliding_segments_at_some_side {A : ℝ → ℕ → ℝ} {N₀ : ℕ}
    (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → A x N₀ ≤ 1 / 80)
    (hstep : ∀ B : ℝ, ∃ R g : ℝ, 0 < R ∧ R ≤ R₀ ∧ 0 < g ∧
      ∀ (k : ℕ) (β₀ : ℝ), β₁ ≤ β₀ → β₀ ≤ B →
        (∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → A x (2 ^ k * N₀) ≤ 1 / 80) →
        ∃ k' : ℕ, ∀ x : ℝ, β₀ + g - R ≤ x → x ≤ β₀ + g → A x (2 ^ k' * N₀) ≤ 1 / 80) :
    UnboundedCold A := by
  intro B
  obtain ⟨R, g, hR, hRR₀, hg, hS⟩ := hstep (max B β₁)
  have hchain : ∀ j : ℕ, β₁ + (j : ℝ) * g ≤ max B β₁ + g →
      ∃ k : ℕ, ∀ x : ℝ, β₁ + (j : ℝ) * g - R ≤ x → x ≤ β₁ + (j : ℝ) * g →
        A x (2 ^ k * N₀) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, fun x hx1 hx2 ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx1 hx2
      simp only [pow_zero, one_mul]
      exact hanchor x (by linarith) hx2
    | succ j ih =>
      intro hj
      have hcast : ((j + 1 : ℕ) : ℝ) * g = (j : ℝ) * g + g := by
        push_cast
        ring
      rw [hcast] at hj
      have hj' : β₁ + (j : ℝ) * g ≤ max B β₁ + g := by linarith
      have hc : β₁ + (j : ℝ) * g ≤ max B β₁ := by linarith
      have hb1 : β₁ ≤ β₁ + (j : ℝ) * g := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hg.le
        linarith
      obtain ⟨k, hk⟩ := ih hj'
      obtain ⟨k', hk'⟩ := hS k (β₁ + (j : ℝ) * g) hb1 hc hk
      refine ⟨k', fun x hx1 hx2 ↦ ?_⟩
      rw [hcast] at hx1 hx2
      exact hk' x (by linarith) (by linarith)
  have ha0 : 0 ≤ (max B β₁ - β₁) / g :=
    div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hg.le
  have hj1 : max B β₁ ≤ β₁ + (⌈(max B β₁ - β₁) / g⌉₊ : ℝ) * g := by
    have h := Nat.le_ceil ((max B β₁ - β₁) / g)
    have h' := (div_le_iff₀ hg).mp h
    linarith
  have hj2 : β₁ + (⌈(max B β₁ - β₁) / g⌉₊ : ℝ) * g ≤ max B β₁ + g := by
    have h := Nat.ceil_lt_add_one ha0
    have h' := mul_lt_mul_of_pos_right h hg
    have h'' : ((max B β₁ - β₁) / g + 1) * g = max B β₁ - β₁ + g := by
      field_simp
    linarith
  obtain ⟨k, hk⟩ := hchain _ hj2
  exact ⟨β₁ + (⌈(max B β₁ - β₁) / g⌉₊ : ℝ) * g, (le_max_left B β₁).trans hj1,
    2 ^ k * N₀, Nat.mul_pos (pow_pos two_pos _) hN₀, hk _ (by linarith) le_rfl⟩

/-- **AZ8.** THE PARTITION FUNCTIONS FREE OF ZEROS NEAR THE REAL COUPLINGS. For every bound `B`
    there is a radius `0 < R ≤ R₀` such that, at every side `M = 2 ^ k * N₀` and every `β₀` of
    `[β₁, B]` with the side `M` cold on `[β₀ - R, β₀]`, neither the partition function of the
    half box nor that of the full box of the side `M` has a zero in the open disc of radius
    `2 R` about `β₀`. No bound of a modulus is asked. -/
def ZeroFreeNearRealCouplings (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N₀ : ℕ) (β₁ R₀ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ R ≤ R₀ ∧
    ∀ (k M : ℕ) [NeZero M] (β₀ : ℝ), M = 2 ^ k * N₀ → β₁ ≤ β₀ → β₀ ≤ B →
      (∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → swapDefect4D G s x M ≤ 1 / 80) →
      ∀ z ∈ Metric.ball (β₀ : ℂ) (2 * R),
        complexPartition G s (boxHalf4D M) z ≠ 0 ∧ complexPartition G s (boxFull4D M) z ≠ 0

/-- **AZ8.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE ABSENCE OF ZEROS ALONE. For a continuous
    plaquette function whose comparison has the sign and the doubling law, one side `N₀` cold
    on `[β₁ - R₀, β₁]` with `R₀ ≤ β₁`, and `ZeroFreeNearRealCouplings`, give cold boxes at
    unbounded couplings. -/
theorem unboundedCold_of_zeroFreeNearRealCouplings (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hI : InterfaceICrit (swapDefect4D G s)) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hR₀ : R₀ ≤ β₁)
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → swapDefect4D G s x N₀ ≤ 1 / 80)
    (hzf : ZeroFreeNearRealCouplings G s N₀ β₁ R₀) :
    UnboundedCold (swapDefect4D G s) := by
  refine unboundedCold_of_sliding_segments_at_some_side hN₀ hanchor fun B ↦ ?_
  obtain ⟨R, hR, hRR₀, hZ⟩ := hzf B
  have hτ := tan_pi_div_eight_pos
  have hgpos : 0 < R * Real.tan (Real.pi / 8) ^ 2 := mul_pos hR (pow_pos hτ 2)
  refine ⟨R, R * Real.tan (Real.pi / 8) ^ 2, hR, hRR₀, hgpos, fun k β₀ hb1 hb2 hcold ↦ ?_⟩
  have hLpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos _) hN₀
  obtain ⟨r₀, hr₀⟩ :=
    exists_stage_cold_on_extended_segment G hs hI hR (by linarith) hcold
  have hpos : 0 < 2 ^ r₀ * (2 ^ k * N₀) := Nat.mul_pos (pow_pos two_pos _) hLpos
  have : NeZero (2 ^ r₀ * (2 ^ k * N₀)) := ⟨hpos.ne'⟩
  have hcold' : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ →
      swapDefect4D G s x (2 ^ r₀ * (2 ^ k * N₀)) ≤ 1 / 80 := fun x hx1 hx2 ↦
    (iterated_doubling hI (hcold x hx1 hx2) r₀).trans (small_left_le r₀)
  have hz := hZ (r₀ + k) (2 ^ r₀ * (2 ^ k * N₀)) β₀ (by rw [pow_add, mul_assoc]) hb1 hb2
    hcold'
  refine ⟨r₀ + k, fun x hx1 hx2 ↦ ?_⟩
  have h := hr₀ r₀ le_rfl hz x (by linarith) (by linarith)
  rwa [pow_add, mul_assoc]

/-- **AZ8.** THE SAME FOR A COMPACT CONNECTED SIMPLE LIE GROUP, whose plaquette function is
    continuous and whose comparison has the sign and the doubling law by theorems of the
    library: one side cold on a segment and the absence of zeros of the partition functions
    near the real couplings give cold boxes at unbounded couplings. -/
theorem unboundedCold_of_absence_of_zeros
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hR₀ : R₀ ≤ β₁)
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ →
      swapDefect4D G L.carrier.wilsonPlaq x N₀ ≤ 1 / 80)
    (hzf : ZeroFreeNearRealCouplings G L.carrier.wilsonPlaq N₀ β₁ R₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_zeroFreeNearRealCouplings G L.carrier.continuous_wilsonPlaq
    L.carrier.interfaceICrit_swapDefect4D hN₀ hR₀ hanchor hzf

/-- **AZ8.** SU(2): THE WINDOW OF THE LIBRARY IS THE FIRST COLD SEGMENT. From some side on every
    box of SU(2) with its fundamental character is cold at every coupling of
    `[0, 241 / 2000]`. So the absence of zeros near the real couplings from
    `β₁ = R₀ = 241 / 2000`, at one base side beyond every given side, gives cold boxes at
    unbounded couplings. -/
theorem su2_unboundedCold_of_zeroFreeNearRealCouplings
    (hzf : ∀ N₁ : ℕ, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ 0 < N₀ ∧
      ZeroFreeNearRealCouplings SU2Group (charPlaq SU2Group su2FundRep) N₀
        (241 / 2000) (241 / 2000)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  obtain ⟨N₁, hwin⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  obtain ⟨N₀, hN₁, hN₀, hc⟩ := hzf N₁
  have hI : InterfaceICrit (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.interfaceICrit_swapDefect4D
  have hs : Continuous (charPlaq SU2Group su2FundRep) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  exact unboundedCold_of_zeroFreeNearRealCouplings SU2Group hs hI hN₀ le_rfl
    (fun x hx1 hx2 ↦ hwin N₀ hN₁ x (by linarith) hx2) hc

/-! ## AZ9. One chain of couplings, with a radius at each stage -/

/-- **AZ9.** The coupling of the stage `j` of the chain with the radii `R`: the first coupling
    plus `tan (π / 8) ^ 2` times the sum of the earlier radii. -/
noncomputable def radiiCoupling (β₁ : ℝ) (R : ℕ → ℝ) (j : ℕ) : ℝ :=
  β₁ + Real.tan (Real.pi / 8) ^ 2 * ∑ i ∈ Finset.range j, R i

/-- **AZ9.** The chain starts at the first coupling. -/
theorem radiiCoupling_zero (β₁ : ℝ) (R : ℕ → ℝ) : radiiCoupling β₁ R 0 = β₁ := by
  simp [radiiCoupling]

/-- **AZ9.** Each stage adds its radius times `tan (π / 8) ^ 2`. -/
theorem radiiCoupling_succ (β₁ : ℝ) (R : ℕ → ℝ) (j : ℕ) :
    radiiCoupling β₁ R (j + 1) =
      radiiCoupling β₁ R j + R j * Real.tan (Real.pi / 8) ^ 2 := by
  unfold radiiCoupling
  rw [Finset.sum_range_succ]
  ring

/-- **AZ9.** The couplings of the chain are at least the first coupling. -/
theorem le_radiiCoupling {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (β₁ : ℝ) (j : ℕ) :
    β₁ ≤ radiiCoupling β₁ R j := by
  unfold radiiCoupling
  have h1 : 0 ≤ ∑ i ∈ Finset.range j, R i := Finset.sum_nonneg fun i _ ↦ (hR i).le
  have h2 : 0 ≤ Real.tan (Real.pi / 8) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h2 h1]

/-- **AZ9.** THE PARTITION FUNCTIONS FREE OF ZEROS ALONG THE CHAIN. At every stage `j` and every
    side `M = 2 ^ k * N₀` that is cold on the segment of length `R j` ending at the coupling
    of the stage `j`, neither partition function of the side `M` has a zero in the open disc
    of radius `2 R j` about that coupling. -/
def ZeroFreeAlongRadii (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N₀ : ℕ) (β₁ : ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ (j k M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
    (∀ x : ℝ, radiiCoupling β₁ R j - R j ≤ x → x ≤ radiiCoupling β₁ R j →
      swapDefect4D G s x M ≤ 1 / 80) →
    ∀ z ∈ Metric.ball ((radiiCoupling β₁ R j : ℝ) : ℂ) (2 * R j),
      complexPartition G s (boxHalf4D M) z ≠ 0 ∧ complexPartition G s (boxFull4D M) z ≠ 0

/-- **AZ9.** COLD ALONG THE CHAIN. For a continuous plaquette function whose comparison has the
    sign and the doubling law, radii `R j > 0` that do not increase with `R 0 ≤ R₀ ≤ β₁`, one
    side `N₀` cold on `[β₁ - R₀, β₁]`, and `ZeroFreeAlongRadii`: at every stage `j` some side
    `2 ^ k * N₀` is cold on the segment of length `R j` that ends at the coupling of the stage
    `j`. -/
theorem exists_side_cold_along_radii (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hI : InterfaceICrit (swapDefect4D G s)) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hR₀ : R₀ ≤ β₁) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hRanti : Antitone R)
    (hR0 : R 0 ≤ R₀)
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → swapDefect4D G s x N₀ ≤ 1 / 80)
    (hzf : ZeroFreeAlongRadii G s N₀ β₁ R) (j : ℕ) :
    ∃ k : ℕ, ∀ x : ℝ, radiiCoupling β₁ R j - R j ≤ x → x ≤ radiiCoupling β₁ R j →
      swapDefect4D G s x (2 ^ k * N₀) ≤ 1 / 80 := by
  induction j with
  | zero =>
    refine ⟨0, fun x hx1 hx2 ↦ ?_⟩
    rw [radiiCoupling_zero] at hx1 hx2
    simp only [pow_zero, one_mul]
    exact hanchor x (by linarith) hx2
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    have hτ := tan_pi_div_eight_pos
    have hb1 : β₁ ≤ radiiCoupling β₁ R j := le_radiiCoupling hR β₁ j
    have hRj : R j ≤ R₀ := (hRanti (Nat.zero_le j)).trans hR0
    have hRj1 : R (j + 1) ≤ R j := hRanti (Nat.le_succ j)
    have hLpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos _) hN₀
    obtain ⟨r₀, hr₀⟩ :=
      exists_stage_cold_on_extended_segment G hs hI (hR j) (by linarith) hk
    have hpos : 0 < 2 ^ r₀ * (2 ^ k * N₀) := Nat.mul_pos (pow_pos two_pos _) hLpos
    have : NeZero (2 ^ r₀ * (2 ^ k * N₀)) := ⟨hpos.ne'⟩
    have hcold' : ∀ x : ℝ, radiiCoupling β₁ R j - R j ≤ x → x ≤ radiiCoupling β₁ R j →
        swapDefect4D G s x (2 ^ r₀ * (2 ^ k * N₀)) ≤ 1 / 80 := fun x hx1 hx2 ↦
      (iterated_doubling hI (hk x hx1 hx2) r₀).trans (small_left_le r₀)
    have hz := hzf j (r₀ + k) (2 ^ r₀ * (2 ^ k * N₀)) (by rw [pow_add, mul_assoc]) hcold'
    refine ⟨r₀ + k, fun x hx1 hx2 ↦ ?_⟩
    rw [radiiCoupling_succ] at hx1 hx2
    have hprod : 0 < R j * Real.tan (Real.pi / 8) ^ 2 := mul_pos (hR j) (pow_pos hτ 2)
    have h := hr₀ r₀ le_rfl hz x (by linarith) hx2
    rwa [pow_add, mul_assoc]

/-- **AZ9.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE CHAIN. Under the hypotheses of
    `exists_side_cold_along_radii`, if the couplings of the chain are unbounded (the radii have
    an unbounded sum) there are cold boxes at unbounded couplings. -/
theorem unboundedCold_of_zeroFreeAlongRadii (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hI : InterfaceICrit (swapDefect4D G s)) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hR₀ : R₀ ≤ β₁) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (hRanti : Antitone R)
    (hR0 : R 0 ≤ R₀)
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → swapDefect4D G s x N₀ ≤ 1 / 80)
    (hzf : ZeroFreeAlongRadii G s N₀ β₁ R)
    (hdiv : ∀ B : ℝ, ∃ j : ℕ, B ≤ radiiCoupling β₁ R j) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨j, hj⟩ := hdiv B
  obtain ⟨k, hk⟩ :=
    exists_side_cold_along_radii G hs hI hN₀ hR₀ hR hRanti hR0 hanchor hzf j
  exact ⟨radiiCoupling β₁ R j, hj, 2 ^ k * N₀, Nat.mul_pos (pow_pos two_pos _) hN₀,
    hk _ (by linarith [hR j]) le_rfl⟩

/-- **AZ9.** THE RADII `c / (j + 1)`. With these radii the couplings of the chain are unbounded:
    the harmonic series has unbounded partial sums. -/
theorem radiiCoupling_unbounded_of_radii_over_stage {c : ℝ} (hc : 0 < c) (β₁ : ℝ) :
    ∀ B : ℝ, ∃ j : ℕ, B ≤ radiiCoupling β₁ (fun j ↦ c / ((j : ℝ) + 1)) j := by
  intro B
  have hτ : 0 < Real.tan (Real.pi / 8) ^ 2 := pow_pos tan_pi_div_eight_pos 2
  have hsum : ∀ j : ℕ, radiiCoupling β₁ (fun j ↦ c / ((j : ℝ) + 1)) j =
      β₁ + Real.tan (Real.pi / 8) ^ 2 * c * ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) := by
    intro j
    unfold radiiCoupling
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpos : 0 < Real.tan (Real.pi / 8) ^ 2 * c := mul_pos hτ hc
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    ((B - β₁) / (Real.tan (Real.pi / 8) ^ 2 * c))).exists
  refine ⟨j, ?_⟩
  rw [hsum]
  have h := (div_le_iff₀ hpos).mp hj
  linarith

/-- **AZ9.** SU(2) ALONG THE CHAIN. The window of the library is the first cold segment. So
    radii that do not increase, the absence of zeros along the chain from `β₁ = 241 / 2000`,
    and unbounded couplings of the chain, at one base side beyond every given side, give cold
    boxes at unbounded couplings. -/
theorem su2_unboundedCold_of_zeroFreeAlongRadii
    (hzf : ∀ N₁ : ℕ, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ 0 < N₀ ∧ ∃ R : ℕ → ℝ,
      (∀ j, 0 < R j) ∧ Antitone R ∧ R 0 ≤ 241 / 2000 ∧
      ZeroFreeAlongRadii SU2Group (charPlaq SU2Group su2FundRep) N₀ (241 / 2000) R ∧
      ∀ B : ℝ, ∃ j : ℕ, B ≤ radiiCoupling (241 / 2000) R j) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  obtain ⟨N₁, hwin⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  obtain ⟨N₀, hN₁, hN₀, R, hR, hRanti, hR0, hc, hdiv⟩ := hzf N₁
  have hI : InterfaceICrit (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.interfaceICrit_swapDefect4D
  have hs : Continuous (charPlaq SU2Group su2FundRep) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  exact unboundedCold_of_zeroFreeAlongRadii SU2Group hs hI hN₀ le_rfl hR hRanti hR0
    (fun x hx1 hx2 ↦ hwin N₀ hN₁ x (by linarith) hx2) hc hdiv

/-- **AZ9.** SU(2) WITH THE RADII `c / (j + 1)`. The absence of zeros of the partition functions
    in the discs of radius `2 c / (j + 1)` along the chain from `β₁ = 241 / 2000`, at one base
    side beyond every given side, gives cold boxes at unbounded couplings. -/
theorem su2_unboundedCold_of_zeroFree_with_radii_over_stage
    (hzf : ∀ N₁ : ℕ, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ 0 < N₀ ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 241 / 2000 ∧
      ZeroFreeAlongRadii SU2Group (charPlaq SU2Group su2FundRep) N₀ (241 / 2000)
        (fun j ↦ c / ((j : ℝ) + 1))) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  refine su2_unboundedCold_of_zeroFreeAlongRadii fun N₁ ↦ ?_
  obtain ⟨N₀, hN₁, hN₀, c, hc, hcle, hz⟩ := hzf N₁
  refine ⟨N₀, hN₁, hN₀, fun j ↦ c / ((j : ℝ) + 1), fun j ↦ by positivity, ?_, ?_, hz,
    radiiCoupling_unbounded_of_radii_over_stage hc _⟩
  · intro a b hab
    have h1 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  · simpa using hcle

/-! ## AZ10. One box, and the characteristic function of the action -/

/-- **AZ10.** THE MODULUS FROM BELOW. With the action bounded by `C` in absolute value and
    `|Im z| * C ≤ π / 2`, the modulus of the partition function at `z` is at least
    `cos (|Im z| * C)` times the partition function at `Re z`: the real part of the integrand
    is `exp (Re z * S) * cos (Im z * S)`. -/
theorem cos_mul_le_norm_complexPartition (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {C : ℝ} (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) {z : ℂ}
    (hz : |z.im| * C ≤ Real.pi / 2) :
    Real.cos (|z.im| * C) * wilsonPartition4D G s z.re N ≤ ‖complexPartition G s N z‖ := by
  have hpc : Continuous (fun U : Link4D N → G ↦ (plaqSum s U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_plaqSum G hs)
  have hcz : Continuous (fun U : Link4D N → G ↦ Complex.exp (z * (plaqSum s U : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul hpc)
  have hint := integrable_continuous_linkHaar4D G hcz
  have hre : (complexPartition G s N z).re =
      ∫ U : Link4D N → G, (Complex.exp (z * (plaqSum s U : ℂ))).re ∂(linkHaar4D G N) := by
    have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    exact h.symm
  have hpt : ∀ U : Link4D N → G, wilsonBoltzmann4D s z.re U * Real.cos (|z.im| * C) ≤
      (Complex.exp (z * (plaqSum s U : ℂ))).re := by
    intro U
    have h1 : (z * (plaqSum s U : ℂ)).re = z.re * plaqSum s U := by simp [Complex.mul_re]
    have h2 : (z * (plaqSum s U : ℂ)).im = z.im * plaqSum s U := by simp [Complex.mul_im]
    rw [Complex.exp_re, h1, h2, wilsonBoltzmann4D_eq_exp_plaqSum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.cos_abs (z.im * plaqSum s U), abs_mul]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left (hC U) (abs_nonneg _))
  calc Real.cos (|z.im| * C) * wilsonPartition4D G s z.re N
      = wilsonPartition4D G s z.re N * Real.cos (|z.im| * C) := mul_comm _ _
    _ = ∫ U : Link4D N → G, wilsonBoltzmann4D s z.re U * Real.cos (|z.im| * C)
          ∂(linkHaar4D G N) := by
        unfold wilsonPartition4D
        rw [integral_mul_const]
    _ ≤ ∫ U : Link4D N → G, (Complex.exp (z * (plaqSum s U : ℂ))).re ∂(linkHaar4D G N) :=
        integral_mono
          ((integrable_continuous_linkHaar4D G
            (continuous_wilsonBoltzmann4D G (N := N) hs z.re)).mul_const _)
          (integrable_continuous_linkHaar4D G (Complex.continuous_re.comp hcz)) hpt
    _ = (complexPartition G s N z).re := hre.symm
    _ ≤ ‖complexPartition G s N z‖ := Complex.re_le_norm _

/-- **AZ10.** THE STRIP FREE OF ZEROS AT ONE BOX. With the action bounded by `C` in absolute
    value, the partition function has no zero at a coupling with `|Im z| * C < π / 2`. -/
theorem complexPartition_ne_zero_of_abs_im_mul_lt (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {C : ℝ} (hC : ∀ U : Link4D N → G, |plaqSum s U| ≤ C) {z : ℂ}
    (hz : |z.im| * C < Real.pi / 2) :
    complexPartition G s N z ≠ 0 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ ↦ 1)
  have h := cos_mul_le_norm_complexPartition G hs N hC hz.le
  have hcos : 0 < Real.cos (|z.im| * C) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [mul_nonneg (abs_nonneg z.im) hC0, Real.pi_pos], hz⟩
  have hZ := wilsonPartition4D_pos G hs z.re N
  intro h0
  rw [h0, norm_zero] at h
  linarith [mul_pos hcos hZ]

/-- **AZ10.** The characteristic function of the action at the real coupling `x`: the partition
    function at `x + i y` over the partition function at `x`, which is the mean of
    `exp (i y S)` under the weight at `x`. -/
noncomputable def actionCharFn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x y : ℝ) : ℂ :=
  complexPartition G s N ((x : ℂ) + (y : ℂ) * Complex.I) /
    ((wilsonPartition4D G s x N : ℝ) : ℂ)

/-- **AZ10.** The partition function at `x + i y` is the partition function at `x` times the
    characteristic function of the action. -/
theorem complexPartition_eq_mul_actionCharFn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (x y : ℝ) :
    complexPartition G s N ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((wilsonPartition4D G s x N : ℝ) : ℂ) * actionCharFn G s N x y := by
  have h : ((wilsonPartition4D G s x N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (wilsonPartition4D_pos G hs x N).ne'
  unfold actionCharFn
  exact (div_mul_cancel₀ _ h).symm.trans (mul_comm _ _)

/-- **AZ10.** The characteristic function of the action has modulus at most `1`. -/
theorem norm_actionCharFn_le_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (x y : ℝ) :
    ‖actionCharFn G s N x y‖ ≤ 1 := by
  have hZ := wilsonPartition4D_pos G hs x N
  have h := norm_complexPartition_le G (s := s) N ((x : ℂ) + (y : ℂ) * Complex.I)
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  rw [hre] at h
  unfold actionCharFn
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
  exact h

/-- **AZ10.** The characteristic function of the action is `1` at `y = 0`. -/
theorem actionCharFn_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (x : ℝ) :
    actionCharFn G s N x 0 = 1 := by
  have h : ((wilsonPartition4D G s x N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (wilsonPartition4D_pos G hs x N).ne'
  unfold actionCharFn
  rw [Complex.ofReal_zero, zero_mul, add_zero, complexPartition_ofReal, div_self h]

/-- **AZ10.** THE ZEROS ARE THE ZEROS OF THE CHARACTERISTIC FUNCTION. The partition function has
    a zero at `x + i y` exactly when the characteristic function of the action at `x` vanishes
    at `y`. -/
theorem complexPartition_ne_zero_iff_actionCharFn_ne_zero (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x y : ℝ) :
    complexPartition G s N ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ↔
      actionCharFn G s N x y ≠ 0 := by
  have h : ((wilsonPartition4D G s x N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (wilsonPartition4D_pos G hs x N).ne'
  rw [complexPartition_eq_mul_actionCharFn G hs N x y, mul_ne_zero_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩

end Aperanton.ZeroFreeAlone
