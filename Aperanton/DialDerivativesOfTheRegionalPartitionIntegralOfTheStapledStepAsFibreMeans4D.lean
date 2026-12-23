/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalFourPointInnerSideStep4D
import Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.SwapDefectSlope4D

/-!
# Dial derivatives of the regional partition integral of the stapled step as fibre means

Namespace
`Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The partition integral of a region in the tree gauge `regTreeGaugePartition` and the
conditional mean of the region `regTreeGaugeCondExpect` (root 898), the stapled block kernel
(root 469) at a sharpness `a`, Wilson's weight at a coupling `β`, on every compact group.

## What it proves

A LINE in the plane of (sharpness, coupling) is `τ ↦ (a₀ + p τ, β₀ + q τ)`. The observable of
the line is `p kernelDial + q plaqSum`: `kernelDial G s a V U` is the derivative in the
sharpness of the logarithm of the block kernel at the fine field `U` and the coarse field `V`
(root 2244), `plaqSum s U` the sum of the plaquette function over the plaquettes of `U`.

1. `hasDerivAt_regNumerator_line`: for a bounded measurable `F` of the fine field, the
   integral of kernel times weight times `F` over the region has along the line the derivative
   the integral of kernel times weight times (the observable of the line times `F`).
2. `hasDerivAt_regTreeGaugePartition_line`, `regTreeGaugePartition_pos`: the case `F = 1`, and
   the partition integral of a region is positive.
3. `hasDerivAt_regTreeGaugeCondExpect_line`: THE DIAL IDENTITY OF A CONDITIONAL MEAN OF A
   REGION. The conditional mean of a bounded measurable `F` has along the line the derivative
   the conditional covariance of `F` with the observable of the line.
4. `hasDerivAt_neg_log_regTreeGaugePartition_line`, and its three cases
   `hasDerivAt_neg_log_regTreeGaugePartition_ray` (the ray `(a_ker x, x)`),
   `hasDerivAt_neg_log_regTreeGaugePartition_sharpness`,
   `hasDerivAt_neg_log_regTreeGaugePartition_coupling`: minus the logarithm of the partition
   integral has the derivative minus `p` times the conditional mean of `kernelDial` minus `q`
   times the conditional mean of `plaqSum`.
5. `regFreeSecondDiff`, `regMeanSecondDiff`: the second difference over three coarse fields at
   one exterior of minus the logarithm of the partition integral, and of the conditional means
   of three observables. `hasDerivAt_regFreeSecondDiff_ray`,
   `hasDerivAt_regFreeSecondDiff_coupling`, `hasDerivAt_regFreeSecondDiff_sharpness`.
6. `ray_slope_sub_coupling_slope`: THE IDENTITY OF THE TWO DIALS. The slope of the second
   difference along the ray, less its slope in the coupling at a fixed sharpness, is minus
   `a_ker` times the second difference of the conditional means of `kernelDial`.
   `coupling_slope_le_ray_slope_of_kernel_mean_concave`: if that second difference is not
   positive, the slope in the coupling at a fixed sharpness (minus the second difference of the
   conditional mean of the plaquette sum) is at most the slope along the ray.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the upper bound of the answer of the plaquette sum of a region to the coarse
field at a fixed width of the kernel (part (b) of the rung theorem; the dial of roots 981 and
1132): by statement 6 that answer is at most the slope along the ray, which the law in the dial
of roots 2228 to 2240 holds, whenever the conditional mean of `kernelDial` has a second
difference that is not positive.

## Domain of the theorems

Every compact Hausdorff second countable group with its Borel sigma algebra, every continuous
plaquette function `s`, every pair of lattices `Nf = 2 Nc`, every region, every coarse field,
every exterior, every sharpness and every coupling (of either sign).
-/

set_option autoImplicit false

namespace Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.Klitys (plaqSum continuous_plaqSum abs_plaqSum_le)
open Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D (stapledBlockKer_two_sided
  abs_stapledLinkAct_le)
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
  (continuous_stapledPathHolonomy)

/-! ## Section 1. Two identities of real numbers -/

/-- The value of the derivative of a quotient. -/
theorem quotient_rule (a b c z : ℝ) (hz : z ≠ 0) :
    (a * z - b * c) / z ^ 2 = a / z - b / z * (c / z) := by
  rw [div_mul_div_comm, div_sub_div _ _ hz (mul_ne_zero hz hz),
    div_eq_div_iff (pow_ne_zero 2 hz) (mul_ne_zero hz (mul_ne_zero hz hz))]
  ring

/-- A positive number times a number bounded by `C` in absolute value. -/
theorem abs_pos_mul_le {x y C : ℝ} (hx : 0 < x) (hy : |y| ≤ C) : |x * y| ≤ x * C := by
  rw [abs_mul, abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left hy hx.le

/-- A ratio of integrals is linear in the function under a common weight. -/
theorem ratio_integral_linear {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w g₁ g₂ : α → ℝ} (h₁ : Integrable (fun x ↦ w x * g₁ x) μ)
    (h₂ : Integrable (fun x ↦ w x * g₂ x) μ) (c₁ c₂ Z : ℝ) :
    (∫ x, w x * (c₁ * g₁ x + c₂ * g₂ x) ∂μ) / Z =
      c₁ * ((∫ x, w x * g₁ x ∂μ) / Z) + c₂ * ((∫ x, w x * g₂ x ∂μ) / Z) := by
  have h := integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)
  rw [integral_const_mul, integral_const_mul] at h
  have e : (∫ x, w x * (c₁ * g₁ x + c₂ * g₂ x) ∂μ) =
      ∫ x, (c₁ * (w x * g₁ x) + c₂ * (w x * g₂ x)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [e, h]
  ring

/-! ## Section 2. The dial observable of the kernel -/

/-- **The dial observable of the kernel.** At a fine field `U` and a coarse field `V`: the sum
    over the coarse links of the link action at the sharpness one at the coarse value, less its
    mean under the link kernel of the sharpness `a`. It is the derivative in the sharpness of
    the logarithm of the block kernel (`hasDerivAt_log_stapledBlockKer`, root 2244). -/
def kernelDial (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc, (stapledLinkAct s 1 U ℓ (V ℓ) -
    ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G))

/-- The block kernel has in the sharpness the derivative the kernel times its dial
    observable. -/
theorem hasDerivAt_stapledBlockKer (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    HasDerivAt (fun b : ℝ ↦ stapledBlockKer G s b U V)
      (stapledBlockKer G s a U V * kernelDial G s a V U) a := by
  have hexp := (hasDerivAt_log_stapledBlockKer G hs a U V).exp
  have e : (fun b : ℝ ↦ Real.exp (Real.log (stapledBlockKer G s b U V))) =
      fun b : ℝ ↦ stapledBlockKer G s b U V := by
    funext b
    exact Real.exp_log (stapledBlockKer_pos G hs b U V)
  rw [e, Real.exp_log (stapledBlockKer_pos G hs a U V)] at hexp
  exact hexp

/-- The link action is continuous in the pair of the fine field and the coarse value. -/
theorem continuous_stapledLinkAct_pair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (ℓ : Link4D Nc) :
    Continuous fun x : (Link4D Nf → G) × G ↦ stapledLinkAct s a x.1 ℓ x.2 := by
  simp_rw [stapledLinkAct_def]
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ ?_)
  exact hs.comp (((continuous_stapledPathHolonomy G ℓ η σ).comp continuous_fst).inv.mul
    continuous_snd)

/-- The link kernel is continuous in the pair of the fine field and the coarse value. -/
theorem continuous_stapledLinkKer_valuePair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun x : (Link4D Nf → G) × G ↦ stapledLinkKer G s a x.1 ℓ x.2 := by
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp (continuous_stapledLinkAct_pair G hs a ℓ)).div
    ((continuous_stapledLinkNorm G Nf Nc hs a ℓ).comp continuous_fst)
    fun x ↦ (stapledLinkNorm_pos G hs a x.1 ℓ).ne'

/-- The mean of the link action at the sharpness one under the link kernel is continuous in
    the fine field. -/
theorem continuous_stapledLinkKerMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → G ↦
      ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G) :=
  continuous_integral_compact (probHaar G)
    (fun (U : Link4D Nf → G) (w : G) ↦
      stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w)
    ((continuous_stapledLinkAct_pair G hs 1 ℓ).mul
      (continuous_stapledLinkKer_valuePair G hs a ℓ))

/-- The dial observable of the kernel is continuous in the fine field. -/
theorem continuous_kernelDial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (V : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ kernelDial G s a V U := by
  unfold kernelDial
  refine continuous_finsetSum _ fun ℓ _ ↦ ?_
  have h1 : Continuous fun U : Link4D Nf → G ↦ stapledLinkAct s 1 U ℓ (V ℓ) :=
    (continuous_stapledLinkAct_pair G hs 1 ℓ).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : Link4D Nf → G ↦ V ℓ))
  exact h1.sub (continuous_stapledLinkKerMean G hs a ℓ)

/-- The dial observable of the kernel is at most twice the bound of the plaquette function
    times the number of the coarse links. -/
theorem abs_kernelDial_le (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g : G, |s g| ≤ b) (a : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) :
    |kernelDial G s a V U| ≤ (Fintype.card (Link4D Nc) : ℝ) * (2 * b) := by
  unfold kernelDial
  have hterm : ∀ ℓ : Link4D Nc, |stapledLinkAct s 1 U ℓ (V ℓ) -
      ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G)| ≤
        2 * b := by
    intro ℓ
    have hX : ∀ w : G, |stapledLinkAct s 1 U ℓ w| ≤ b := fun w ↦ by
      have h := abs_stapledLinkAct_le hb 1 U ℓ w
      rwa [abs_one, one_mul] at h
    have hkc : Continuous fun w : G ↦ stapledLinkKer G s a U ℓ w :=
      (continuous_stapledLinkKer_valuePair G hs a ℓ).comp
        ((continuous_const : Continuous fun _ : G ↦ U).prodMk continuous_id)
    have hki : Integrable (fun w : G ↦ stapledLinkKer G s a U ℓ w) (probHaar G) :=
      hkc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : |∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w
        ∂(probHaar G)| ≤ ∫ w : G, b * stapledLinkKer G s a U ℓ w ∂(probHaar G) := by
      refine abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦ abs_nonneg _)
          (hki.const_mul b) (Filter.Eventually.of_forall fun w ↦ ?_))
      have h2 := abs_pos_mul_le (stapledLinkKer_pos G hs a U ℓ w) (hX w)
      have e2 : stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w =
          stapledLinkKer G s a U ℓ w * stapledLinkAct s 1 U ℓ w := mul_comm _ _
      have e3 : b * stapledLinkKer G s a U ℓ w = stapledLinkKer G s a U ℓ w * b :=
        mul_comm _ _
      change |stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w| ≤
        b * stapledLinkKer G s a U ℓ w
      rw [e2, e3]
      exact h2
    rw [integral_const_mul, integral_stapledLinkKer G hs a U ℓ, mul_one] at h1
    have hA := abs_le.mp (hX (V ℓ))
    have hB := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
  calc |∑ ℓ : Link4D Nc, (stapledLinkAct s 1 U ℓ (V ℓ) -
        ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G))|
      ≤ ∑ ℓ : Link4D Nc, |stapledLinkAct s 1 U ℓ (V ℓ) -
        ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ℓ : Link4D Nc, 2 * b := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
    _ = (Fintype.card (Link4D Nc) : ℝ) * (2 * b) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Section 3. The integrand along a line of (sharpness, coupling) -/

/-- **The kernel times the weight along a line.** At a fine field and a coarse field, with a
    constant factor `c`: the derivative is the kernel times the weight times (the observable of
    the line times `c`). -/
theorem hasDerivAt_blockKer_mul_boltzmann_line (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a₀ p β₀ q : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) (c t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        stapledBlockKer G s (a₀ + p * τ) U V * wilsonBoltzmann4D s (β₀ + q * τ) U * c)
      (stapledBlockKer G s (a₀ + p * t) U V * wilsonBoltzmann4D s (β₀ + q * t) U *
        ((p * kernelDial G s (a₀ + p * t) V U + q * plaqSum s U) * c)) t := by
  have hla : HasDerivAt (fun τ : ℝ ↦ a₀ + p * τ) p t := by
    have h := ((hasDerivAt_id' t).const_mul p).const_add a₀
    rwa [mul_one] at h
  have hlb : HasDerivAt (fun τ : ℝ ↦ β₀ + q * τ) q t := by
    have h := ((hasDerivAt_id' t).const_mul q).const_add β₀
    rwa [mul_one] at h
  have hk : HasDerivAt (fun τ : ℝ ↦ stapledBlockKer G s (a₀ + p * τ) U V)
      (stapledBlockKer G s (a₀ + p * t) U V * kernelDial G s (a₀ + p * t) V U * p) t := by
    have h0 := hasDerivAt_stapledBlockKer G hs (a₀ + p * t) U V
    have h1 := HasDerivAt.comp t h0 hla
    exact h1
  have hb : HasDerivAt (fun τ : ℝ ↦ wilsonBoltzmann4D s (β₀ + q * τ) U)
      (wilsonBoltzmann4D s (β₀ + q * t) U * (q * plaqSum s U)) t :=
    (hlb.mul_const (plaqSum s U)).exp
  have h := (hk.mul hb).mul_const c
  refine h.congr_deriv ?_
  ring

/-- The observable of a line is bounded. -/
theorem abs_lineObservable_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g : G, |s g| ≤ b)
    (p q a : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    |p * kernelDial G s a V U + q * plaqSum s U| ≤
      |p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) +
        |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b) := by
  have h1 : |p * kernelDial G s a V U| ≤ |p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_kernelDial_le G hs hb a V U) (abs_nonneg _)
  have h2 : |q * plaqSum s U| ≤ |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_plaqSum_le hb U) (abs_nonneg _)
  have hA := abs_le.mp h1
  have hB := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith [hA.1, hB.1], by linarith [hA.2, hB.2]⟩

/-- **The bound of the derivative of the integrand on a unit interval of the line.** -/
theorem abs_line_integrand_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g : G, |s g| ≤ b)
    (a₀ p β₀ q : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) {c C : ℝ} (hc : |c| ≤ C)
    {t τ : ℝ} (hτ : |τ - t| < 1) :
    |stapledBlockKer G s (a₀ + p * τ) U V * wilsonBoltzmann4D s (β₀ + q * τ) U *
        ((p * kernelDial G s (a₀ + p * τ) V U + q * plaqSum s U) * c)| ≤
      Real.exp (2 * ((|a₀| + |p| * (|t| + 1)) * b) * (Fintype.card (Link4D Nc) : ℝ)) *
          Real.exp ((|β₀| + |q| * (|t| + 1)) * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) *
        ((|p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) +
            |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) * C) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hn0 : (0 : ℝ) ≤ (Fintype.card (Link4D Nc) : ℝ) := Nat.cast_nonneg _
  have hBp := abs_plaqSum_le hb U
  have hτ1 : |τ| ≤ |t| + 1 := by
    have h := abs_sub_abs_le_abs_sub τ t
    linarith
  have ha : |a₀ + p * τ| ≤ |a₀| + |p| * (|t| + 1) := by
    have h1 : |a₀ + p * τ| ≤ |a₀| + |p * τ| :=
      abs_le.mpr ⟨by linarith [neg_abs_le a₀, neg_abs_le (p * τ)],
        by linarith [le_abs_self a₀, le_abs_self (p * τ)]⟩
    have h2 := mul_le_mul_of_nonneg_left hτ1 (abs_nonneg p)
    rw [abs_mul] at h1
    linarith
  have hβ : |β₀ + q * τ| ≤ |β₀| + |q| * (|t| + 1) := by
    have h1 : |β₀ + q * τ| ≤ |β₀| + |q * τ| :=
      abs_le.mpr ⟨by linarith [neg_abs_le β₀, neg_abs_le (q * τ)],
        by linarith [le_abs_self β₀, le_abs_self (q * τ)]⟩
    have h2 := mul_le_mul_of_nonneg_left hτ1 (abs_nonneg q)
    rw [abs_mul] at h1
    linarith
  have hkpos := stapledBlockKer_pos G hs (a₀ + p * τ) U V
  have hbpos := wilsonBoltzmann4D_pos s (β₀ + q * τ) U
  have hker : stapledBlockKer G s (a₀ + p * τ) U V ≤
      Real.exp (2 * ((|a₀| + |p| * (|t| + 1)) * b) * (Fintype.card (Link4D Nc) : ℝ)) := by
    refine (stapledBlockKer_two_sided G hs hb (a₀ + p * τ) U V).2.trans
      (Real.exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right ha hb0
    have h2 := mul_le_mul_of_nonneg_right h1 hn0
    linarith
  have hbz : wilsonBoltzmann4D s (β₀ + q * τ) U ≤
      Real.exp ((|β₀| + |q| * (|t| + 1)) * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) := by
    change Real.exp ((β₀ + q * τ) * plaqSum s U) ≤ _
    refine Real.exp_le_exp.mpr ?_
    calc (β₀ + q * τ) * plaqSum s U ≤ |(β₀ + q * τ) * plaqSum s U| := le_abs_self _
      _ = |β₀ + q * τ| * |plaqSum s U| := abs_mul _ _
      _ ≤ (|β₀| + |q| * (|t| + 1)) * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b) :=
          mul_le_mul hβ hBp (abs_nonneg _) (le_trans (abs_nonneg _) hβ)
  have hobs := abs_lineObservable_le G hs hb p q (a₀ + p * τ) V U
  have hobs0 := le_trans (abs_nonneg _) hobs
  have hoc : |(p * kernelDial G s (a₀ + p * τ) V U + q * plaqSum s U) * c| ≤
      (|p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) +
        |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) * C := by
    rw [abs_mul]
    exact mul_le_mul hobs hc (abs_nonneg _) hobs0
  exact (abs_pos_mul_le (mul_pos hkpos hbpos) hoc).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hker hbz hbpos.le (Real.exp_pos _).le)
      (le_trans (abs_nonneg _) hoc))

/-! ## Section 4. The integrals of a region along a line -/

/-- The fine field of the tree gauge is continuous in the interior non-tree values. -/
theorem continuous_regFineField (G : Type*) [Group G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      extendTreeOne (patchNonTree hNf Λ W_in W_out) :=
  (continuous_extendTreeOne_field G).comp
    ((continuous_patchNonTree_pair G hNf Λ).comp
      (continuous_id.prodMk
        (continuous_const : Continuous fun _ : NonTreeIn4D Nc Nf hNf Λ → G ↦ W_out)))

/-- **THE INTEGRAL OF KERNEL TIMES WEIGHT TIMES A BOUNDED MEASURABLE FUNCTION, ALONG A LINE.**
    Its derivative is the integral of kernel times weight times (the observable of the line
    times the function). -/
theorem hasDerivAt_regNumerator_line (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a₀ p β₀ q : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hFm : Measurable F) {CF : ℝ}
    (hFb : ∀ U : Link4D Nf → G, |F U| ≤ CF)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ))
      (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * t)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * t) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          ((p * kernelDial G s (a₀ + p * t) Vc
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
              q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
            F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) t := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D
    infer_instance
  have hext := continuous_regFineField G hNf Λ W_out
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ g : G, |s g| ≤ b := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn hs.continuousOn
    exact ⟨C, fun g ↦ by simpa using hC g (Set.mem_univ g)⟩
  have hw : ∀ τ : ℝ, Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    fun τ ↦ ((continuous_stapledBlockKer_left G hs (a₀ + p * τ) Vc).comp hext).mul
      ((continuous_wilsonBoltzmann4D G hs (β₀ + q * τ)).comp hext)
  have hFe : Measurable fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      F (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := hFm.comp hext.measurable
  have hobs : Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      p * kernelDial G s (a₀ + p * t) Vc (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
        q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    (continuous_const.mul ((continuous_kernelDial G hs (a₀ + p * t) Vc).comp hext)).add
      (continuous_const.mul ((continuous_plaqSum hs).comp hext))
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    fun τ ↦ (hw τ).aestronglyMeasurable.mul hFe.aestronglyMeasurable
  have hF_int : Integrable
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * t)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * t) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    refine Integrable.mono'
      (((hw t).mul
        (continuous_const : Continuous fun _ : NonTreeIn4D Nc Nf hNf Λ → G ↦ CF)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hF_meas t) (Filter.Eventually.of_forall fun W_in ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_pos_mul_le
      (mul_pos (stapledBlockKer_pos G hs _ _ Vc) (wilsonBoltzmann4D_pos s _ _)) (hFb _)
  have hF'_meas : AEStronglyMeasurable
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * t)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * t) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          ((p * kernelDial G s (a₀ + p * t) Vc
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
              q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
            F (extendTreeOne (patchNonTree hNf Λ W_in W_out))))
      (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    (hw t).aestronglyMeasurable.mul
      (hobs.aestronglyMeasurable.mul hFe.aestronglyMeasurable)
  have h_bound : ∀ᵐ W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ), ∀ τ ∈ Metric.ball t 1,
      ‖stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          ((p * kernelDial G s (a₀ + p * τ) Vc
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
              q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
            F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))‖ ≤
        Real.exp (2 * ((|a₀| + |p| * (|t| + 1)) * b) * (Fintype.card (Link4D Nc) : ℝ)) *
            Real.exp ((|β₀| + |q| * (|t| + 1)) * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) *
          ((|p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) +
              |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) * CF) := by
    refine Filter.Eventually.of_forall fun W_in τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    rw [Real.norm_eq_abs]
    exact abs_line_integrand_le G hs hb a₀ p β₀ q Vc _ (hFb _) hτ
  have h_diff : ∀ᵐ W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ), ∀ τ ∈ Metric.ball t 1,
      HasDerivAt
        (fun τ' : ℝ ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ')
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s (β₀ + q * τ')
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s (β₀ + q * τ)
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            ((p * kernelDial G s (a₀ + p * τ) Vc
                  (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
                q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
              F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))) τ :=
    Filter.Eventually.of_forall fun W_in τ _ ↦
      hasDerivAt_blockKer_mul_boltzmann_line G hs a₀ p β₀ q _ Vc _ τ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
    (F := fun (τ : ℝ) (W_in : NonTreeIn4D Nc Nf hNf Λ → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        F (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
    (F' := fun (τ : ℝ) (W_in : NonTreeIn4D Nc Nf hNf Λ → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * τ)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s (β₀ + q * τ) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        ((p * kernelDial G s (a₀ + p * τ) Vc
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
            q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out))))
    (x₀ := t)
    (bound := fun _ ↦
      Real.exp (2 * ((|a₀| + |p| * (|t| + 1)) * b) * (Fintype.card (Link4D Nc) : ℝ)) *
          Real.exp ((|β₀| + |q| * (|t| + 1)) * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) *
        ((|p| * ((Fintype.card (Link4D Nc) : ℝ) * (2 * b)) +
            |q| * ((6 * ∏ μ : Fin 4, (Nf μ : ℝ)) * b)) * CF))
    (Metric.ball_mem_nhds t one_pos) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound (integrable_const _) h_diff
  exact key.2

/-- **The partition integral of a region along a line.** -/
theorem hasDerivAt_regTreeGaugePartition_line (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a₀ p β₀ q : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ regTreeGaugePartition G hNf Λ s (a₀ + p * τ) (β₀ + q * τ) Vc W_out)
      (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a₀ + p * t)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D s (β₀ + q * t) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (p * kernelDial G s (a₀ + p * t) Vc
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
            q * plaqSum s (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) t := by
  have h := hasDerivAt_regNumerator_line G hNf Λ hs a₀ p β₀ q
    (F := fun _ : Link4D Nf → G ↦ (1 : ℝ)) measurable_const (CF := 1)
    (fun _ ↦ by simp) Vc W_out t
  simp only [mul_one] at h
  exact h

/-- **The partition integral of a region is positive.** -/
theorem regTreeGaugePartition_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    0 < regTreeGaugePartition G hNf Λ s a β Vc W_out := by
  unfold regTreeGaugePartition
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D
    infer_instance
  have hext := continuous_regFineField G hNf Λ W_out
  have hw_c : Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    ((continuous_stapledBlockKer_left G hs a Vc).comp hext).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hext)
  have hne : (Set.univ : Set (NonTreeIn4D Nc Nf hNf Λ → G)).Nonempty :=
    ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨W_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hw_c.continuousOn
  have hpos_min : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
      (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
      wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out)) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  have hconst_int : (∫ _ : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out))
      ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out)) := by
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  refine hpos_min.trans_le ?_
  rw [← hconst_int]
  exact MeasureTheory.integral_mono (integrable_const _)
    (hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun W_in ↦ hmin (Set.mem_univ W_in)

/-- **THE DIAL IDENTITY OF A CONDITIONAL MEAN OF A REGION.** The conditional mean of a bounded
    measurable function of the fine field has along a line the derivative its conditional
    covariance with the observable of the line. -/
theorem hasDerivAt_regTreeGaugeCondExpect_line (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a₀ p β₀ q : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hFm : Measurable F) {CF : ℝ}
    (hFb : ∀ U : Link4D Nf → G, |F U| ≤ CF)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ regTreeGaugeCondExpect G hNf Λ s (a₀ + p * τ) (β₀ + q * τ) F Vc W_out)
      (regTreeGaugeCondExpect G hNf Λ s (a₀ + p * t) (β₀ + q * t)
          (fun U : Link4D Nf → G ↦
            (p * kernelDial G s (a₀ + p * t) Vc U + q * plaqSum s U) * F U) Vc W_out -
        regTreeGaugeCondExpect G hNf Λ s (a₀ + p * t) (β₀ + q * t) F Vc W_out *
          regTreeGaugeCondExpect G hNf Λ s (a₀ + p * t) (β₀ + q * t)
            (fun U : Link4D Nf → G ↦
              p * kernelDial G s (a₀ + p * t) Vc U + q * plaqSum s U) Vc W_out) t := by
  have hN := hasDerivAt_regNumerator_line G hNf Λ hs a₀ p β₀ q hFm hFb Vc W_out t
  have hZ := hasDerivAt_regTreeGaugePartition_line G hNf Λ hs a₀ p β₀ q Vc W_out t
  have hne : regTreeGaugePartition G hNf Λ s (a₀ + p * t) (β₀ + q * t) Vc W_out ≠ 0 :=
    (regTreeGaugePartition_pos G hNf Λ hs _ _ Vc W_out).ne'
  have h := hN.div hZ hne
  unfold regTreeGaugeCondExpect
  refine h.congr_deriv ?_
  exact quotient_rule _ _ _ _ hne

/-- The conditional mean of a region is linear on two continuous functions. -/
theorem regTreeGaugeCondExpect_add_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β c₁ c₂ : ℝ)
    {F₁ F₂ : (Link4D Nf → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β (fun U ↦ c₁ * F₁ U + c₂ * F₂ U) Vc W_out =
      c₁ * regTreeGaugeCondExpect G hNf Λ s a β F₁ Vc W_out +
        c₂ * regTreeGaugeCondExpect G hNf Λ s a β F₂ Vc W_out := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D
    infer_instance
  have hext := continuous_regFineField G hNf Λ W_out
  have hw : Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    ((continuous_stapledBlockKer_left G hs a Vc).comp hext).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hext)
  unfold regTreeGaugeCondExpect
  exact ratio_integral_linear (nonTreeInHaar4D G Nc Nf hNf Λ)
    (w := fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
    (g₁ := fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      F₁ (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
    (g₂ := fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      F₂ (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
    ((hw.mul (hF₁.comp hext)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hw.mul (hF₂.comp hext)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) c₁ c₂ _

/-! ## Section 5. Minus the logarithm of the partition integral -/

/-- **Minus the logarithm of the partition integral of a region along a line**: the derivative
    is minus `p` times the conditional mean of the dial observable of the kernel, minus `q`
    times the conditional mean of the plaquette sum. -/
theorem hasDerivAt_neg_log_regTreeGaugePartition_line (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a₀ p β₀ q : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        -Real.log (regTreeGaugePartition G hNf Λ s (a₀ + p * τ) (β₀ + q * τ) Vc W_out))
      (-(p * regTreeGaugeCondExpect G hNf Λ s (a₀ + p * t) (β₀ + q * t)
            (kernelDial G s (a₀ + p * t) Vc) Vc W_out +
          q * regTreeGaugeCondExpect G hNf Λ s (a₀ + p * t) (β₀ + q * t) (plaqSum s)
            Vc W_out)) t := by
  have hZ := hasDerivAt_regTreeGaugePartition_line G hNf Λ hs a₀ p β₀ q Vc W_out t
  have hne : regTreeGaugePartition G hNf Λ s (a₀ + p * t) (β₀ + q * t) Vc W_out ≠ 0 :=
    (regTreeGaugePartition_pos G hNf Λ hs _ _ Vc W_out).ne'
  have h := (hZ.log hne).neg
  have e := regTreeGaugeCondExpect_add_mul G hNf Λ hs (a₀ + p * t) (β₀ + q * t) p q
    (continuous_kernelDial G hs (a₀ + p * t) Vc) (continuous_plaqSum hs) Vc W_out
  rw [← e]
  exact h

/-- **Along the ray** `x ↦ (a_ker x, x)`. -/
theorem hasDerivAt_neg_log_regTreeGaugePartition_ray (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a_ker : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (κ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ -Real.log (regTreeGaugePartition G hNf Λ s (a_ker * x) x Vc W_out))
      (-(a_ker * regTreeGaugeCondExpect G hNf Λ s (a_ker * κ) κ
            (kernelDial G s (a_ker * κ) Vc) Vc W_out +
          regTreeGaugeCondExpect G hNf Λ s (a_ker * κ) κ (plaqSum s) Vc W_out)) κ := by
  have h := hasDerivAt_neg_log_regTreeGaugePartition_line G hNf Λ hs 0 a_ker 0 1 Vc W_out κ
  simp only [zero_add, one_mul] at h
  exact h

/-- **In the sharpness, at a fixed coupling.** -/
theorem hasDerivAt_neg_log_regTreeGaugePartition_sharpness (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    HasDerivAt
      (fun x : ℝ ↦ -Real.log (regTreeGaugePartition G hNf Λ s x β Vc W_out))
      (-(regTreeGaugeCondExpect G hNf Λ s a β (kernelDial G s a Vc) Vc W_out)) a := by
  have h := hasDerivAt_neg_log_regTreeGaugePartition_line G hNf Λ hs 0 1 β 0 Vc W_out a
  simp only [zero_add, one_mul, zero_mul, add_zero] at h
  exact h

/-- **In the coupling, at a fixed sharpness.** -/
theorem hasDerivAt_neg_log_regTreeGaugePartition_coupling (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    HasDerivAt
      (fun x : ℝ ↦ -Real.log (regTreeGaugePartition G hNf Λ s a x Vc W_out))
      (-(regTreeGaugeCondExpect G hNf Λ s a β (plaqSum s) Vc W_out)) β := by
  have h := hasDerivAt_neg_log_regTreeGaugePartition_line G hNf Λ hs a 0 0 1 Vc W_out β
  simp only [zero_add, one_mul, zero_mul, add_zero] at h
  exact h

/-! ## Section 6. Second differences over three coarse fields -/

/-- The second difference over three coarse fields, at one exterior, of minus the logarithm of
    the partition integral of a region. -/
def regFreeSecondDiff (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (s : G → ℝ) (a β : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  -Real.log (regTreeGaugePartition G hNf Λ s a β Vp W_out) +
      -Real.log (regTreeGaugePartition G hNf Λ s a β Vm W_out) -
    2 * -Real.log (regTreeGaugePartition G hNf Λ s a β V₀ W_out)

/-- The second difference over three coarse fields, at one exterior, of the conditional means
    of three observables of the fine field. -/
def regMeanSecondDiff (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (s : G → ℝ) (a β : ℝ)
    (Fm F₀ Fp : (Link4D Nf → G) → ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  regTreeGaugeCondExpect G hNf Λ s a β Fp Vp W_out +
      regTreeGaugeCondExpect G hNf Λ s a β Fm Vm W_out -
    2 * regTreeGaugeCondExpect G hNf Λ s a β F₀ V₀ W_out

/-- **The second difference along the ray.** -/
theorem hasDerivAt_regFreeSecondDiff_ray (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a_ker : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (κ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * x) x Vm V₀ Vp W_out)
      (-(a_ker * regMeanSecondDiff G hNf Λ s (a_ker * κ) κ (kernelDial G s (a_ker * κ) Vm)
            (kernelDial G s (a_ker * κ) V₀) (kernelDial G s (a_ker * κ) Vp) Vm V₀ Vp W_out) -
        regMeanSecondDiff G hNf Λ s (a_ker * κ) κ (plaqSum s) (plaqSum s) (plaqSum s)
          Vm V₀ Vp W_out) κ := by
  have hp := hasDerivAt_neg_log_regTreeGaugePartition_ray G hNf Λ hs a_ker Vp W_out κ
  have hm := hasDerivAt_neg_log_regTreeGaugePartition_ray G hNf Λ hs a_ker Vm W_out κ
  have h0 := hasDerivAt_neg_log_regTreeGaugePartition_ray G hNf Λ hs a_ker V₀ W_out κ
  have h := (hp.add hm).sub (h0.const_mul 2)
  unfold regFreeSecondDiff
  refine h.congr_deriv ?_
  unfold regMeanSecondDiff
  ring

/-- **The second difference in the coupling, at a fixed sharpness.** -/
theorem hasDerivAt_regFreeSecondDiff_coupling (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    HasDerivAt
      (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s a x Vm V₀ Vp W_out)
      (-(regMeanSecondDiff G hNf Λ s a β (plaqSum s) (plaqSum s) (plaqSum s)
          Vm V₀ Vp W_out)) β := by
  have hp := hasDerivAt_neg_log_regTreeGaugePartition_coupling G hNf Λ hs a β Vp W_out
  have hm := hasDerivAt_neg_log_regTreeGaugePartition_coupling G hNf Λ hs a β Vm W_out
  have h0 := hasDerivAt_neg_log_regTreeGaugePartition_coupling G hNf Λ hs a β V₀ W_out
  have h := (hp.add hm).sub (h0.const_mul 2)
  unfold regFreeSecondDiff
  refine h.congr_deriv ?_
  unfold regMeanSecondDiff
  ring

/-- **The second difference in the sharpness, at a fixed coupling.** -/
theorem hasDerivAt_regFreeSecondDiff_sharpness (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    HasDerivAt
      (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s x β Vm V₀ Vp W_out)
      (-(regMeanSecondDiff G hNf Λ s a β (kernelDial G s a Vm) (kernelDial G s a V₀)
          (kernelDial G s a Vp) Vm V₀ Vp W_out)) a := by
  have hp := hasDerivAt_neg_log_regTreeGaugePartition_sharpness G hNf Λ hs a β Vp W_out
  have hm := hasDerivAt_neg_log_regTreeGaugePartition_sharpness G hNf Λ hs a β Vm W_out
  have h0 := hasDerivAt_neg_log_regTreeGaugePartition_sharpness G hNf Λ hs a β V₀ W_out
  have h := (hp.add hm).sub (h0.const_mul 2)
  unfold regFreeSecondDiff
  refine h.congr_deriv ?_
  unfold regMeanSecondDiff
  ring

/-- **THE IDENTITY OF THE TWO DIALS.** The slope along the ray of the second difference, less
    its slope in the coupling at a fixed sharpness, is minus `a_ker` times the second
    difference of the conditional means of the dial observable of the kernel. -/
theorem ray_slope_sub_coupling_slope (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a_ker : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (κ : ℝ) :
    deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * x) x Vm V₀ Vp W_out) κ -
        deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * κ) x Vm V₀ Vp W_out) κ =
      -(a_ker * regMeanSecondDiff G hNf Λ s (a_ker * κ) κ (kernelDial G s (a_ker * κ) Vm)
          (kernelDial G s (a_ker * κ) V₀) (kernelDial G s (a_ker * κ) Vp) Vm V₀ Vp W_out) := by
  rw [(hasDerivAt_regFreeSecondDiff_ray G hNf Λ hs a_ker Vm V₀ Vp W_out κ).deriv,
    (hasDerivAt_regFreeSecondDiff_coupling G hNf Λ hs (a_ker * κ) κ Vm V₀ Vp W_out).deriv]
  ring

/-- **The slope along the ray is the slope in the coupling plus `a_ker` times the slope in the
    sharpness.** -/
theorem ray_slope_eq_coupling_slope_add_sharpness_slope (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a_ker : ℝ)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (κ : ℝ) :
    deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * x) x Vm V₀ Vp W_out) κ =
      deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * κ) x Vm V₀ Vp W_out) κ +
        a_ker *
          deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s x κ Vm V₀ Vp W_out) (a_ker * κ) := by
  rw [(hasDerivAt_regFreeSecondDiff_ray G hNf Λ hs a_ker Vm V₀ Vp W_out κ).deriv,
    (hasDerivAt_regFreeSecondDiff_coupling G hNf Λ hs (a_ker * κ) κ Vm V₀ Vp W_out).deriv,
    (hasDerivAt_regFreeSecondDiff_sharpness G hNf Λ hs (a_ker * κ) κ Vm V₀ Vp W_out).deriv]
  ring

/-- **THE ANSWER OF THE PLAQUETTE SUM AT A FIXED WIDTH OF THE KERNEL IS AT MOST THE SLOPE ALONG
    THE RAY**, whenever the conditional means of the dial observable of the kernel have a
    second difference over the three coarse fields that is not positive. The left side is
    minus the second difference of the conditional means of the plaquette sum
    (`hasDerivAt_regFreeSecondDiff_coupling`). -/
theorem coupling_slope_le_ray_slope_of_kernel_mean_concave (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) {a_ker : ℝ} (ha : 0 ≤ a_ker)
    (Vm V₀ Vp : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (κ : ℝ)
    (hk : regMeanSecondDiff G hNf Λ s (a_ker * κ) κ (kernelDial G s (a_ker * κ) Vm)
      (kernelDial G s (a_ker * κ) V₀) (kernelDial G s (a_ker * κ) Vp) Vm V₀ Vp W_out ≤ 0) :
    -(regMeanSecondDiff G hNf Λ s (a_ker * κ) κ (plaqSum s) (plaqSum s) (plaqSum s)
        Vm V₀ Vp W_out) ≤
      deriv (fun x : ℝ ↦ regFreeSecondDiff G hNf Λ s (a_ker * x) x Vm V₀ Vp W_out) κ := by
  rw [(hasDerivAt_regFreeSecondDiff_ray G hNf Λ hs a_ker Vm V₀ Vp W_out κ).deriv]
  nlinarith [mul_nonneg ha (neg_nonneg.mpr hk)]

end

end Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
