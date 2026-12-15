/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonContinuedToComplexCouplingsGivesColdBoxesAtUnboundedCouplings4D
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Partition functions free of zeros near the real couplings give cold boxes at unbounded couplings

The partition function of a box is an entire function of the coupling. This module defines it
at a complex coupling, proves that, and proves that cold boxes at unbounded couplings follow
from a statement on the partition functions themselves: on every bounded range of couplings,
the partition function of the doubled full box has no zero on a closed disc of one radius
about a coupling at which the side is cold on the radius to the left, and the ratio of the
square of the partition function of the doubled half box to it, less `1`, has modulus at most
one constant there.

## The objects

* `plaqSum s U`: the sum of the plaquette function over the plaquettes, the action at the
  coupling `1`; continuous and bounded.
* `complexPartition G s N z`: the integral of `exp (z * plaqSum s U)` over the links.
  `complexPartition_ofReal`: at a real coupling it is `wilsonPartition4D`.
  `differentiable_complexPartition`: it is entire.
* `swapRatio G s L z`: `Z_half (z) ^ 2 / Z_full (z) - 1`. `swapRatio_ofReal`: at a real
  coupling `x ≥ 0` it is `exp (swapDefect4D G s x L) - 1`. `diffContOnCl_swapRatio`: where
  `Z_full` has no zero on a closed disc it is analytic in the open disc and continuous on
  the closed one.

## The argument

* `norm_le_add_of_slitDisc` (ZF4): with the two constants of root 1328, a function of modulus
  at most `M₁ ≥ 1` on the closed disc and at most `m` on the left radius has modulus at most
  `m + μ` on `(β₀, β₀ + gainOf μ R M₁]`, `gainOf μ R M₁ = R * tan (π / 4 * (μ / M₁)) ^ 2`.
* `cold_on_shifted_segment_of_exp` (ZF5): one doubling for a function that is
  `exp (A) - 1` on the real diameter: `exp (17 / 1600) - 1 ≤ 43 / 4000` on the left radius,
  `43 / 4000 + 7 / 4000 = 1 / 80`, and `A ≤ exp (A) - 1`.
* `unboundedCold_of_sliding_segments` (ZF6): the chain of cold segments that move by one
  positive gain at each doubling.

## The statements

* `ZeroFreeWithBoundedRatio G s N₀ β₁ R₀`: for every bound `B` there are a radius
  `0 < R ≤ R₀` and a constant `M₁ ≥ 1` such that, at every `k` and every `β₀` in `[β₁, B]`
  with the side `2 ^ k * N₀` cold on `[β₀ - R, β₀]`, at every `z` of the closed disc of radius
  `R` about `β₀`: the partition function of the full box of the side `2 ^ (k + 1) * N₀` is
  not `0`, and `swapRatio` of that side has modulus at most `M₁`.
* **ZF7** `unboundedCold_of_zeroFree`: for a continuous plaquette function whose comparison
  has the sign and the doubling law, one side cold on `[β₁ - R₀, β₁]` with `R₀ ≤ β₁`, and
  `ZeroFreeWithBoundedRatio`, give cold boxes at unbounded couplings.
* **ZF8** `su2_unboundedCold_of_zeroFree`: for SU(2) the first cold segment is the window of
  the library, so `ZeroFreeWithBoundedRatio` from `β₁ = R₀ = 241 / 2000`, at one base side
  beyond every given side, is the one hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.ZeroFreePartition

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.ComplexCouplingContinuation

/-! ## ZF1. The action at the coupling 1 -/

/-- **ZF1.** The sum of the plaquette function over the plaquettes: the action at the
    coupling `1`. -/
def plaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)

/-- **ZF1.** The weight of the library is the exponential of the coupling times `plaqSum`. -/
theorem wilsonBoltzmann4D_eq_exp_plaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U = Real.exp (β * plaqSum s U) := rfl

/-- **ZF1.** `plaqSum` is continuous in the links. -/
theorem continuous_plaqSum (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) :
    Continuous (plaqSum s : (Link4D N → G) → ℝ) := by
  unfold plaqSum
  exact continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)

/-- **ZF1.** `plaqSum` is bounded on the links of a compact group. -/
theorem exists_abs_plaqSum_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Link4D N → G, |plaqSum s U| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_plaqSum G (N := N) hs).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun U ↦ ?_⟩
  have h := hC U (Set.mem_univ U)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-! ## ZF2. The partition function at a complex coupling -/

/-- **ZF2.** The partition function of a box at a complex coupling. -/
noncomputable def complexPartition (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : ℂ) : ℂ :=
  ∫ U : Link4D N → G, Complex.exp (z * (plaqSum s U : ℂ)) ∂(linkHaar4D G N)

/-- **ZF2.** At a real coupling it is the partition function of the library. -/
theorem complexPartition_ofReal (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (β : ℝ) :
    complexPartition G s N (β : ℂ) = ((wilsonPartition4D G s β N : ℝ) : ℂ) := by
  unfold complexPartition wilsonPartition4D
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change Complex.exp ((β : ℂ) * (plaqSum s U : ℂ)) = ((wilsonBoltzmann4D s β U : ℝ) : ℂ)
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, Complex.ofReal_exp, Complex.ofReal_mul]

/-- **ZF2.** THE PARTITION FUNCTION IS ENTIRE in the coupling: the integrand is entire, and on
    the disc of radius `1` about a coupling its derivative is bounded by one constant. -/
theorem differentiable_complexPartition (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    Differentiable ℂ (complexPartition G s N) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_plaqSum_le G (N := N) hs
  intro z₀
  have hpc : Continuous (fun U : Link4D N → G ↦ (plaqSum s U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_plaqSum G hs)
  have hcont : ∀ z : ℂ,
      Continuous (fun U : Link4D N → G ↦ Complex.exp (z * (plaqSum s U : ℂ))) := fun z ↦
    Complex.continuous_exp.comp (continuous_const.mul hpc)
  have hcont' : Continuous
      (fun U : Link4D N → G ↦ Complex.exp (z₀ * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ)) :=
    (hcont z₀).mul hpc
  have hbound : ∀ (U : Link4D N → G) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      ‖Complex.exp (z * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ)‖ ≤
        Real.exp ((‖z₀‖ + 1) * C) * C := by
    intro U z hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by
        rw [← dist_eq_norm]
        exact hz
      have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        have h3 : z = z₀ + (z - z₀) := by ring
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [← h3]
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      linarith
    have hre : (z * (plaqSum s U : ℂ)).re ≤ (‖z₀‖ + 1) * C := by
      have h1 : (z * (plaqSum s U : ℂ)).re = z.re * plaqSum s U := by
        simp [Complex.mul_re]
      rw [h1]
      have h2 : z.re * plaqSum s U ≤ |z.re| * |plaqSum s U| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h3 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h4 : |z.re| * |plaqSum s U| ≤ (‖z₀‖ + 1) * C :=
        mul_le_mul (h3.trans hzn) (hC U) (abs_nonneg _) (by positivity)
      linarith
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.mpr hre) (hC U) (abs_nonneg _) (Real.exp_pos _).le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (z : ℂ) (U : Link4D N → G) ↦ Complex.exp (z * (plaqSum s U : ℂ)))
    (F' := fun (z : ℂ) (U : Link4D N → G) ↦
      Complex.exp (z * (plaqSum s U : ℂ)) * (plaqSum s U : ℂ))
    (x₀ := z₀) (s := Metric.ball z₀ 1)
    (bound := fun _ ↦ Real.exp ((‖z₀‖ + 1) * C) * C)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_continuous_linkHaar4D G (hcont z)).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G (hcont z₀))
    (integrable_continuous_linkHaar4D G hcont').aestronglyMeasurable
    (Filter.Eventually.of_forall fun U z hz ↦ hbound U z hz)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U z _ ↦
      (hasDerivAt_mul_const (plaqSum s U : ℂ)).cexp)
  exact key.2.differentiableAt

/-! ## ZF3. The ratio of the two partition functions -/

/-- **ZF3.** The square of the partition function of the half box over the partition
    function of the full box, less `1`, at a complex coupling. -/
noncomputable def swapRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (L : ℕ) [NeZero L] (z : ℂ) : ℂ :=
  complexPartition G s (boxHalf4D L) z ^ 2 / complexPartition G s (boxFull4D L) z - 1

/-- **ZF3.** At a real coupling `x ≥ 0` the ratio is `exp (swapDefect4D) - 1`. -/
theorem swapRatio_ofReal (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (L : ℕ) [NeZero L]
    {x : ℝ} (hx : 0 ≤ x) :
    swapRatio G s L (x : ℂ) = ((Real.exp (swapDefect4D G s x L) - 1 : ℝ) : ℂ) := by
  have hL : 0 < L := NeZero.pos L
  have hh := wilsonPartition4D_pos G hs x (boxHalf4D L)
  have hf := wilsonPartition4D_pos G hs x (boxFull4D L)
  have hD : swapDefect4D G s x L =
      2 * Real.log (wilsonPartition4D G s x (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s x (boxFull4D L)) := swapDefect4D_of_nonneg G s hx hL
  have h2 : Real.exp (2 * Real.log (wilsonPartition4D G s x (boxHalf4D L))) =
      wilsonPartition4D G s x (boxHalf4D L) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hh]
    ring
  have hexp : Real.exp (swapDefect4D G s x L) =
      wilsonPartition4D G s x (boxHalf4D L) ^ 2 / wilsonPartition4D G s x (boxFull4D L) := by
    rw [hD, Real.exp_sub, h2, Real.exp_log hf]
  unfold swapRatio
  rw [complexPartition_ofReal, complexPartition_ofReal, hexp]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one]

/-- **ZF3.** Where the partition function of the full box has no zero on a closed disc, the
    ratio is analytic in the open disc and continuous on the closed disc. -/
theorem diffContOnCl_swapRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (L : ℕ) [NeZero L]
    {β₀ R : ℝ}
    (hne : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, complexPartition G s (boxFull4D L) z ≠ 0) :
    DiffContOnCl ℂ (swapRatio G s L) (Metric.ball (β₀ : ℂ) R) := by
  have hd : DifferentiableOn ℂ (swapRatio G s L) (Metric.closedBall (β₀ : ℂ) R) := by
    intro z hz
    have h1 := differentiable_complexPartition G hs (boxHalf4D L) z
    have h2 := differentiable_complexPartition G hs (boxFull4D L) z
    have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ complexPartition G s (boxHalf4D L) z ^ 2 /
        complexPartition G s (boxFull4D L) z - 1) z :=
      ((h1.pow 2).div h2 (hne z hz)).sub_const 1
    exact h3.differentiableWithinAt
  exact hd.diffContOnCl_ball (subset_refl _)

/-! ## ZF4. The gain and the two constants with a margin -/

/-- **ZF4.** The gain of one doubling for the margin `μ`, the radius `R` and the constant
    `M₁`. -/
noncomputable def gainOf (μ R M₁ : ℝ) : ℝ := R * Real.tan (Real.pi / 4 * (μ / M₁)) ^ 2

/-- **ZF4.** The angle of the gain lies in `(0, π / 4)`. -/
theorem gainOf_angle {μ M₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM₁ : 1 ≤ M₁) :
    0 < Real.pi / 4 * (μ / M₁) ∧ Real.pi / 4 * (μ / M₁) < Real.pi / 4 := by
  have hM : 0 < M₁ := by linarith
  have hpi : 0 < Real.pi / 4 := by positivity
  have h0 : 0 < μ / M₁ := div_pos hμ0 hM
  have h1 : μ / M₁ < 1 := by
    rw [div_lt_one hM]
    linarith
  exact ⟨mul_pos hpi h0, by nlinarith [mul_pos hpi (sub_pos.mpr h1)]⟩

/-- **ZF4.** The tangent of the angle of the gain lies in `(0, 1)`. -/
theorem gainOf_tan {μ M₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM₁ : 1 ≤ M₁) :
    0 < Real.tan (Real.pi / 4 * (μ / M₁)) ∧ Real.tan (Real.pi / 4 * (μ / M₁)) < 1 := by
  obtain ⟨h0, h1⟩ := gainOf_angle hμ0 hμ1 hM₁
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_pos]), ?_⟩
  have h3 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 4 * (μ / M₁))
    (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2) h1
  rwa [Real.tan_pi_div_four] at h3

/-- **ZF4.** The gain is positive. -/
theorem gainOf_pos {μ R M₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R) (hM₁ : 1 ≤ M₁) :
    0 < gainOf μ R M₁ := by
  have h := (gainOf_tan hμ0 hμ1 hM₁).1
  unfold gainOf
  positivity

/-- **ZF4.** The gain is at most the radius. -/
theorem gainOf_le {μ R M₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hR : 0 < R) (hM₁ : 1 ≤ M₁) :
    gainOf μ R M₁ ≤ R := by
  obtain ⟨h0, h1⟩ := gainOf_tan hμ0 hμ1 hM₁
  have h2 : Real.tan (Real.pi / 4 * (μ / M₁)) ^ 2 ≤ 1 := by nlinarith
  unfold gainOf
  nlinarith [mul_nonneg hR.le (sub_nonneg.mpr h2)]

/-- **ZF4.** THE TWO CONSTANTS WITH A MARGIN. A function analytic in the open disc of radius
    `R` about a real `β₀`, continuous on the closed disc, of modulus at most `M₁ ≥ 1` there
    and at most `m ≥ 0` on the real radius `[β₀ - R, β₀]`, has modulus at most `m + μ` at
    every real point of `(β₀, β₀ + gainOf μ R M₁]`. -/
theorem norm_le_add_of_slitDisc {F : ℂ → ℂ} {β₀ R M₁ m μ : ℝ} (hR : 0 < R) (hM₁ : 1 ≤ M₁)
    (hm0 : 0 ≤ m) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hF : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R))
    (hFM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁)
    (hleft : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → ‖F (y : ℂ)‖ ≤ m)
    {x : ℝ} (hx1 : β₀ < x) (hx2 : x ≤ β₀ + gainOf μ R M₁) :
    ‖F (x : ℂ)‖ ≤ m + μ := by
  have hM0 : 0 < M₁ := by linarith
  obtain ⟨hθ0, hθ1⟩ := gainOf_angle hμ0 hμ1 hM₁
  have htan0 := (gainOf_tan hμ0 hμ1 hM₁).1.le
  have hδ0 : 0 < x - β₀ := by linarith
  have hsq0 : 0 ≤ Real.sqrt ((x - β₀) / R) := Real.sqrt_nonneg _
  have ha0 : 0 ≤ Real.arctan (Real.sqrt ((x - β₀) / R)) := Real.arctan_nonneg.mpr hsq0
  have hale : Real.arctan (Real.sqrt ((x - β₀) / R)) ≤ Real.pi / 4 * (μ / M₁) := by
    have h2 : (x - β₀) / R ≤ Real.tan (Real.pi / 4 * (μ / M₁)) ^ 2 := by
      rw [div_le_iff₀ hR]
      unfold gainOf at hx2
      linarith
    have h1 : Real.sqrt ((x - β₀) / R) ≤ Real.tan (Real.pi / 4 * (μ / M₁)) := by
      calc Real.sqrt ((x - β₀) / R) ≤ Real.sqrt (Real.tan (Real.pi / 4 * (μ / M₁)) ^ 2) :=
            Real.sqrt_le_sqrt h2
        _ = Real.tan (Real.pi / 4 * (μ / M₁)) := Real.sqrt_sq htan0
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
  have hs0 : 0 ≤ 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) :=
    div_nonneg hτ0 hpi.le
  have hsle : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) ≤ μ / M₁ := by
    rw [div_le_iff₀ hpi]
    linarith
  have hq1 : μ / M₁ ≤ 1 := by
    rw [div_le_one hM0]
    linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr (hsle.trans hq1)) hs0 hm0 hM0.le
    (by ring : 1 - 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) +
      2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) = 1)
  have hsM : 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) * M₁ ≤ μ := by
    calc 2 * Real.arctan (Real.sqrt ((x - β₀) / R)) / (Real.pi / 2) * M₁
        ≤ μ / M₁ * M₁ := mul_le_mul_of_nonneg_right hsle hM0.le
      _ = μ := by field_simp
  nlinarith [mul_nonneg hs0 hm0]

/-! ## ZF5. One doubling for a function that is `exp (A) - 1` on the real diameter -/

/-- **ZF5.** `exp (17 / 1600) - 1 ≤ 43 / 4000`. -/
theorem exp_seventeen_sixteenhundredths_le : Real.exp (17 / 1600) - 1 ≤ 43 / 4000 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 17 / 1600) (by
    rw [abs_of_nonneg (by norm_num)]
    norm_num)
  have h2 := (abs_le.mp h).2
  norm_num at h2 ⊢
  linarith

/-- **ZF5.** ONE DOUBLING. Let `A` be nonnegative at the side `M'` and obey the doubling law
    from the side `M` to the side `M'`. If the side `M` is cold on `[β₀ - R, β₀]`, and a
    function analytic in the open disc of radius `R` about `β₀`, continuous on the closed
    disc and of modulus at most `M₁ ≥ 1` there, is `exp (A x M') - 1` at every real `x` of
    `[β₀ - R, β₀ + R]`, then the side `M'` is cold on
    `[β₀ + g - R, β₀ + g]`, `g = gainOf (7 / 4000) R M₁`. -/
theorem cold_on_shifted_segment_of_exp {A : ℝ → ℕ → ℝ} {M M' : ℕ}
    (hnnM : ∀ y : ℝ, 0 ≤ A y M) (hnn : ∀ y : ℝ, 0 ≤ A y M')
    (hdoub : ∀ y : ℝ, A y M ≤ 1 / 80 → A y M' ≤ 68 * (A y M) ^ 2)
    {β₀ R M₁ : ℝ} (hR : 0 < R) (hM₁ : 1 ≤ M₁)
    (hcold : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → A x M ≤ 1 / 80)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball (β₀ : ℂ) R))
    (hFM : ∀ z ∈ Metric.closedBall (β₀ : ℂ) R, ‖F z‖ ≤ M₁)
    (hFA : ∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ + R →
      F (x : ℂ) = ((Real.exp (A x M') - 1 : ℝ) : ℂ))
    (x : ℝ) (hx1 : β₀ + gainOf (7 / 4000) R M₁ - R ≤ x)
    (hx2 : x ≤ β₀ + gainOf (7 / 4000) R M₁) :
    A x M' ≤ 1 / 80 := by
  have hμ0 : (0 : ℝ) < 7 / 4000 := by norm_num
  have hμ1 : (7 / 4000 : ℝ) < 1 := by norm_num
  have hg0 := (gainOf_pos hμ0 hμ1 hR hM₁).le
  have hgR := gainOf_le hμ0 hμ1 hR hM₁
  have hleft : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → A y M' ≤ 17 / 1600 := by
    intro y hy1 hy2
    have h1 := hcold y hy1 hy2
    have h2 := hdoub y h1
    have h3 := hnnM y
    have h4 : A y M ^ 2 ≤ 1 / 6400 := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr h1)]
    linarith
  rcases le_or_gt x β₀ with hxle | hxgt
  · have h := hleft x (by linarith) hxle
    linarith
  · have hnorm : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ + R →
        ‖F (y : ℂ)‖ = Real.exp (A y M') - 1 := by
      intro y hy1 hy2
      have h0 : 0 ≤ Real.exp (A y M') - 1 := by
        have := Real.add_one_le_exp (A y M')
        linarith [hnn y]
      rw [hFA y hy1 hy2, Complex.norm_real, Real.norm_of_nonneg h0]
    have hm : ∀ y : ℝ, β₀ - R ≤ y → y ≤ β₀ → ‖F (y : ℂ)‖ ≤ 43 / 4000 := by
      intro y hy1 hy2
      rw [hnorm y hy1 (by linarith)]
      have h1 := Real.exp_le_exp.mpr (hleft y hy1 hy2)
      linarith [exp_seventeen_sixteenhundredths_le]
    have key := norm_le_add_of_slitDisc hR hM₁ (by norm_num : (0 : ℝ) ≤ 43 / 4000) hμ0 hμ1
      hF hFM hm hxgt hx2
    rw [hnorm x (by linarith) (by linarith)] at key
    have h1 := Real.add_one_le_exp (A x M')
    norm_num at key
    linarith

/-! ## ZF6. The chain of cold segments -/

/-- **ZF6.** THE SLIDING COLD SEGMENT. If one side `N₀` is cold on `[β₁ - R₀, β₁]`, and for
    every bound `B` there are a length `0 < R ≤ R₀` and a gain `g > 0` such that, at every
    `k` and every `β₀` in `[β₁, B]`, the side `2 ^ k * N₀` cold on `[β₀ - R, β₀]` makes the
    side `2 ^ (k + 1) * N₀` cold on `[β₀ + g - R, β₀ + g]`, then there are cold boxes at
    unbounded couplings. -/
theorem unboundedCold_of_sliding_segments {A : ℝ → ℕ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    {β₁ R₀ : ℝ} (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → A x N₀ ≤ 1 / 80)
    (hstep : ∀ B : ℝ, ∃ R g : ℝ, 0 < R ∧ R ≤ R₀ ∧ 0 < g ∧
      ∀ (k : ℕ) (β₀ : ℝ), β₁ ≤ β₀ → β₀ ≤ B →
        (∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → A x (2 ^ k * N₀) ≤ 1 / 80) →
        ∀ x : ℝ, β₀ + g - R ≤ x → x ≤ β₀ + g → A x (2 ^ (k + 1) * N₀) ≤ 1 / 80) :
    UnboundedCold A := by
  intro B
  obtain ⟨R, g, hR, hRR₀, hg, hS⟩ := hstep (max B β₁)
  have hchain : ∀ j : ℕ, β₁ + (j : ℝ) * g ≤ max B β₁ + g →
      ∀ x : ℝ, β₁ + (j : ℝ) * g - R ≤ x → x ≤ β₁ + (j : ℝ) * g →
        A x (2 ^ j * N₀) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _ x hx1 hx2
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx1 hx2
      simp only [pow_zero, one_mul]
      exact hanchor x (by linarith) hx2
    | succ j ih =>
      intro hj x hx1 hx2
      have hcast : ((j + 1 : ℕ) : ℝ) * g = (j : ℝ) * g + g := by
        push_cast
        ring
      rw [hcast] at hj hx1 hx2
      have hj' : β₁ + (j : ℝ) * g ≤ max B β₁ + g := by linarith
      have hc : β₁ + (j : ℝ) * g ≤ max B β₁ := by linarith
      have hb1 : β₁ ≤ β₁ + (j : ℝ) * g := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hg.le
        linarith
      exact hS j (β₁ + (j : ℝ) * g) hb1 hc (ih hj') x (by linarith) (by linarith)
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
  refine ⟨β₁ + (⌈(max B β₁ - β₁) / g⌉₊ : ℝ) * g, (le_max_left B β₁).trans hj1,
    2 ^ ⌈(max B β₁ - β₁) / g⌉₊ * N₀, Nat.mul_pos (pow_pos two_pos _) hN₀, ?_⟩
  exact hchain _ hj2 _ (by linarith) le_rfl

/-! ## ZF7, ZF8. The statement on the zeros and cold boxes at unbounded couplings -/

/-- **ZF7.** THE PARTITION FUNCTIONS FREE OF ZEROS NEAR THE REAL COUPLINGS, WITH A BOUNDED
    RATIO. For every bound `B` there are a radius `0 < R ≤ R₀` and a constant `M₁ ≥ 1` such
    that, at every `k` and every `β₀` in `[β₁, B]` with the side `2 ^ k * N₀` cold on
    `[β₀ - R, β₀]`, at every `z` of the closed disc of radius `R` about `β₀`: the partition
    function of the full box of the side `2 ^ (k + 1) * N₀` is not `0`, and the ratio of the
    two partition functions of that side, less `1`, has modulus at most `M₁`. -/
def ZeroFreeWithBoundedRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (N₀ : ℕ) (β₁ R₀ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ R M₁ : ℝ, 0 < R ∧ R ≤ R₀ ∧ 1 ≤ M₁ ∧
    ∀ (k : ℕ) [NeZero (2 ^ (k + 1) * N₀)] (β₀ : ℝ), β₁ ≤ β₀ → β₀ ≤ B →
      (∀ x : ℝ, β₀ - R ≤ x → x ≤ β₀ → swapDefect4D G s x (2 ^ k * N₀) ≤ 1 / 80) →
      ∀ z ∈ Metric.closedBall (β₀ : ℂ) R,
        complexPartition G s (boxFull4D (2 ^ (k + 1) * N₀)) z ≠ 0 ∧
          ‖swapRatio G s (2 ^ (k + 1) * N₀) z‖ ≤ M₁

/-- **ZF7.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE ABSENCE OF ZEROS. For a continuous
    plaquette function whose comparison has the sign and the doubling law, one side `N₀`
    cold on `[β₁ - R₀, β₁]` with `R₀ ≤ β₁`, and `ZeroFreeWithBoundedRatio`, give cold boxes
    at unbounded couplings. -/
theorem unboundedCold_of_zeroFree (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hI : InterfaceICrit (swapDefect4D G s)) {N₀ : ℕ} (hN₀ : 0 < N₀) {β₁ R₀ : ℝ}
    (hR₀ : R₀ ≤ β₁)
    (hanchor : ∀ x : ℝ, β₁ - R₀ ≤ x → x ≤ β₁ → swapDefect4D G s x N₀ ≤ 1 / 80)
    (hzf : ZeroFreeWithBoundedRatio G s N₀ β₁ R₀) :
    UnboundedCold (swapDefect4D G s) := by
  refine unboundedCold_of_sliding_segments hN₀ hanchor fun B ↦ ?_
  obtain ⟨R, M₁, hR, hRR₀, hM₁, hZ⟩ := hzf B
  refine ⟨R, gainOf (7 / 4000) R M₁, hR, hRR₀,
    gainOf_pos (by norm_num) (by norm_num) hR hM₁, fun k β₀ hb1 hb2 hcold ↦ ?_⟩
  have hpos : 0 < 2 ^ (k + 1) * N₀ := Nat.mul_pos (pow_pos two_pos _) hN₀
  have hne : NeZero (2 ^ (k + 1) * N₀) := ⟨hpos.ne'⟩
  have hz := hZ k β₀ hb1 hb2 hcold
  have hpow : 2 ^ (k + 1) * N₀ = 2 * (2 ^ k * N₀) := by ring
  have hdoub : ∀ y : ℝ, swapDefect4D G s y (2 ^ k * N₀) ≤ 1 / 80 →
      swapDefect4D G s y (2 ^ (k + 1) * N₀) ≤ 68 * (swapDefect4D G s y (2 ^ k * N₀)) ^ 2 := by
    intro y hy
    have h := hI.hdoub y (2 ^ k * N₀) hy
    rwa [← hpow] at h
  exact cold_on_shifted_segment_of_exp (fun y ↦ hI.hA_nonneg y _) (fun y ↦ hI.hA_nonneg y _)
    hdoub hR hM₁ hcold
    (diffContOnCl_swapRatio G hs (2 ^ (k + 1) * N₀) fun z hz' ↦ (hz z hz').1)
    (fun z hz' ↦ (hz z hz').2)
    (fun x hx1 _ ↦ swapRatio_ofReal G hs (2 ^ (k + 1) * N₀) (by linarith))

/-- **ZF8.** SU(2): THE WINDOW OF THE LIBRARY IS THE FIRST COLD SEGMENT. From some side on
    every box of SU(2) with its fundamental character is cold at every coupling of
    `[0, 241 / 2000]`. So the absence of zeros with a bounded ratio from
    `β₁ = R₀ = 241 / 2000`, at one base side beyond every given side, gives cold boxes at
    unbounded couplings. -/
theorem su2_unboundedCold_of_zeroFree
    (hzf : ∀ N₁ : ℕ, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧ 0 < N₀ ∧
      ZeroFreeWithBoundedRatio SU2Group (charPlaq SU2Group su2FundRep) N₀
        (241 / 2000) (241 / 2000)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  obtain ⟨N₁, hwin⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  obtain ⟨N₀, hN₁, hN₀, hc⟩ := hzf N₁
  have hI : InterfaceICrit (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.interfaceICrit_swapDefect4D
  have hs : Continuous (charPlaq SU2Group su2FundRep) :=
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  exact unboundedCold_of_zeroFree SU2Group hs hI hN₀ le_rfl
    (fun x hx1 hx2 ↦ hwin N₀ hN₁ x (by linarith) hx2) hc

end Aperanton.ZeroFreePartition
