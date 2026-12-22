/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D

/-!
# The trial wave projected out of the Wilson slice at the time two, carried to every large
truncation

Namespace `Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D`.

For a weight of the planes `w` on a slice `M`, with `h` the square root of the weight of the
slice and `T(x, z)` the kernel of the transfer operator of the slice (`halfOf`, `kernelOf` of
root 1969), `q = ∫ h²` (`halfTotal`), `t = ∫∫ h T h` (`kernelForm w h`) and
`kernelSq w = ∫∫ T²` (root 1970):

* `halfImageSq w = ∫ (∫ T(x, z) h(z) dz)² dx`, the total of three slices joined by two layers.
* `projectedTotals w = kernelSq w (q / t)² - 2 halfImageSq w q / t² + 1`: the sum of the squares
  of the transfer operator with the trial wave `h` projected out on both sides, times
  `(q / t)²`.
* `trialBound_zeroModeVec_eq`: at a truncation the bound `trialBound` of root 1967 at the zero
  mode is `projectedTotals` of the truncated weight (`image_form_eq_halfImageSq`,
  `liftWave_image_zeroModeVec`).
* `excited_le_of_exact_projected`: THE EXCITED TRACE AT ONE TRUNCATION. For `β ≥ 0` and a
  truncation with gap below one, `normTrace 2 - 1` is at most
  `kernelSq S (q / (ϑ_K t))² - 2 ι_K halfImageSq S q / t² + 1` on the exact weight `S` of the
  truncations, with `ϑ_K = formFactor` and `ι_K = imageFactor`, which tend to one
  (`tendsto_imageFactor`; `halfImageSq_ge`, `halfTotal_ge`, `kernelForm_half_le`).
* `eventually_excited_le_of_shifted`, `eventually_excited_le_of_wilson`: THE BRIDGE. For every
  compact group, continuous unitary representation, `β ≥ 0` and slice: if
  `projectedTotals w < ε` at the exact weight (the shifted one, or Wilson's `exp (β χ)`), then
  `normTrace 2 - 1 ≤ ε` at every large truncation. `projectedTotals_scale`: a constant factor
  of the weight leaves it unchanged.
* `projectedTotals_lt_of_centred`: IN THE UNITS OF THE LAW OF THE SLICE. For a weight with a
  kernel of positive type (`PosLayer` of root 1971) and `ε > 0`:
  `kernelSq w q² - 2 halfImageSq w q + t² < ε (vacLevel w q²)²` gives `projectedTotals w < ε`.
  With `k = L / vacLevel w` and `ψ(x)` the mean of `k(x, z)` over `z` under the law of the
  slice, the left side over `(vacLevel w q²)²` is `Var(k) - 2 Var(ψ)`, the mean of the square
  of `k(x, z) - ψ(x) - ψ(z) + E[k]` over two independent slices.
* `swapDefect4D_two_le_of_projected_totals`, `su2_first_rung_of_projected_totals`,
  `su2_first_rung_of_centred`, `su2_first_rung_from_tenth_of_centred`: the box of the side two
  reads at most `2 ε`; the first rung of SU(2) from `projectedTotals w < exp (1 / 90) - 1`,
  from the form in the units of the law of the slice, and from that form at every coupling of
  `[0.32956, 0.32957]` for the start `1/10`.

The field it supplies: `hev` of `su2_first_rung_of_normTrace` (root 1966).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D
open Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)

noncomputable section

/-! ## Section 1. Real lemmas -/

private lemma ratio_compare {s₁ s₂ q₁ q₂ t₁ t₂ ϑ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hϑ : 0 < ϑ) (ht₂ : 0 < t₂) (ht : ϑ * t₂ ≤ t₁) :
    s₁ * (q₁ / t₁) ^ 2 ≤ s₂ * (q₂ / (ϑ * t₂)) ^ 2 := by
  have hϑt : 0 < ϑ * t₂ := mul_pos hϑ ht₂
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hϑt ht
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  have h2 : q₁ / t₁ ≤ q₂ / (ϑ * t₂) := div_le_div₀ hq₂.le hq hϑt ht
  have h3 : (q₁ / t₁) ^ 2 ≤ (q₂ / (ϑ * t₂)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hq₁.le ht₁.le) h2 2
  exact mul_le_mul hs h3 (sq_nonneg _) (le_trans hs₁ hs)

private lemma image_compare {H₁ H₂ q₁ q₂ t₁ t₂ a b : ℝ} (hH₂ : 0 ≤ H₂) (hH : a * H₂ ≤ H₁)
    (hq₂ : 0 ≤ q₂) (hq : b * q₂ ≤ q₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t₂) : a * b * (H₂ * q₂ / t₂ ^ 2) ≤ H₁ * q₁ / t₁ ^ 2 := by
  have hH₁ : 0 ≤ H₁ := le_trans (mul_nonneg ha hH₂) hH
  have hq₁ : 0 ≤ q₁ := le_trans (mul_nonneg hb hq₂) hq
  have h1 : a * H₂ * (b * q₂) ≤ H₁ * q₁ := mul_le_mul hH hq (mul_nonneg hb hq₂) hH₁
  have h2 : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ ht₁.le ht 2
  have h3 : a * H₂ * (b * q₂) / t₂ ^ 2 ≤ H₁ * q₁ / t₁ ^ 2 :=
    div_le_div₀ (mul_nonneg hH₁ hq₁) h1 (pow_pos ht₁ 2) h2
  have e : a * b * (H₂ * q₂ / t₂ ^ 2) = a * H₂ * (b * q₂) / t₂ ^ 2 := by ring
  rw [e]
  exact h3

private lemma trial_eq {s H q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0) :
    (s - 2 * H / q + (t / q) ^ 2) * (q / t) ^ 2 =
      s * (q / t) ^ 2 - 2 * (H * q / t ^ 2) + 1 := by
  have e1 : (t / q) ^ 2 * (q / t) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm t q, div_self (mul_ne_zero hq ht), one_pow]
  have e2 : 2 * H / q * (q / t) ^ 2 = 2 * (H * q / t ^ 2) := by
    rw [div_pow]
    field_simp
  calc (s - 2 * H / q + (t / q) ^ 2) * (q / t) ^ 2
      = s * (q / t) ^ 2 - 2 * H / q * (q / t) ^ 2 + (t / q) ^ 2 * (q / t) ^ 2 := by ring
    _ = s * (q / t) ^ 2 - 2 * (H * q / t ^ 2) + 1 := by rw [e1, e2]

private lemma image_scale {A P H q t : ℝ} (hA : 0 < A) (hP : 0 < P) :
    A ^ 2 * P * H * (P * q) / (A * (P * t)) ^ 2 = H * q / t ^ 2 := by
  have e1 : A ^ 2 * P * H * (P * q) = A ^ 2 * P ^ 2 * (H * q) := by ring
  have e2 : (A * (P * t)) ^ 2 = A ^ 2 * P ^ 2 * t ^ 2 := by ring
  rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hA.ne') (pow_ne_zero 2 hP.ne'))]

private lemma proj_lt {s H q t c ε : ℝ} (hq : 0 < q) (hc : 0 < c) (ht : c * q ^ 2 ≤ t)
    (hε : 0 < ε) (h : s * q ^ 2 - 2 * (H * q) + t ^ 2 < ε * (c * q ^ 2) ^ 2) :
    s * (q / t) ^ 2 - 2 * (H * q / t ^ 2) + 1 < ε := by
  have hcq : 0 < c * q ^ 2 := mul_pos hc (pow_pos hq 2)
  have htpos : 0 < t := lt_of_lt_of_le hcq ht
  have h1 : (c * q ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hcq.le ht 2
  have h2 : ε * (c * q ^ 2) ^ 2 ≤ ε * t ^ 2 := mul_le_mul_of_nonneg_left h1 hε.le
  have e : s * (q / t) ^ 2 - 2 * (H * q / t ^ 2) + 1 =
      (s * q ^ 2 - 2 * (H * q) + t ^ 2) / t ^ 2 := by
    rw [div_pow]
    field_simp
  rw [e, div_lt_iff₀ (pow_pos htpos 2)]
  linarith

private lemma cInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 2. The total of three slices joined by two layers -/

section Defs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The square of the image of the square root of the weight of the slice under the transfer
operator: `∫ (∫ T(x, z) h(z) dz)² dx`, the total of three slices joined by two layers. -/
def halfImageSq (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  ∫ V, (∫ W, kernelOf G M w V W * halfOf G w W ∂(sliceHaar3D G M)) ^ 2 ∂(sliceHaar3D G M)

/-- The sum of the squares of the transfer operator of the slice with the trial wave `h`
projected out on both sides, times `(q / t)²`:
`kernelSq w (q / t)² - 2 halfImageSq w q / t² + 1`. -/
def projectedTotals (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  kernelSq G M w * (halfTotal G M w / kernelForm G M w (halfOf G w)) ^ 2 -
    2 * (halfImageSq G M w * halfTotal G M w / kernelForm G M w (halfOf G w) ^ 2) + 1

end Defs

/-- The factor of the total of three slices times the total of the slice at the truncation
`K`. -/
def imageFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  (kernelFactor M d β K * halfFactor M d β K) ^ 2 * halfFactor M d β K ^ 2

section Layer

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "nP" => Fintype.card (Plaquette3D M)
local notation "nL" => Fintype.card (Link3D M)
local notation "μS" => sliceHaar3D G M

/-- The total of three slices of the smaller weight is at least a power of `θ` times the one
of the larger weight. -/
theorem halfImageSq_ge {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    (θ ^ nP * θ ^ nP * θ ^ nL * θ ^ nP) ^ 2 * halfImageSq G M w₂ ≤ halfImageSq G M w₁ := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hκ0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL := mul_nonneg (mul_nonneg hσ0 hσ0) hlam0
  have hw2 : ∀ p g, 0 ≤ w₂ p g := fun p g ↦ le_trans zero_le_one (h.one_le p g)
  have c₁ : Continuous fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS :=
    continuous_kernel_integral G h.cont₁ (continuous_halfOf G h.cont₁)
  have c₂ : Continuous fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS :=
    continuous_kernel_integral G h.cont₂ (continuous_halfOf G h.cont₂)
  have hpt : ∀ V : Link3D M → G,
      (θ ^ nP * θ ^ nP * θ ^ nL * θ ^ nP) ^ 2 *
          (∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS) ^ 2 ≤
        (∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS) ^ 2 := fun V ↦ by
    have i₁ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₁ V W * halfOf G w₁ W) μS :=
      cInt _ ((continuous_kernelOf_left G h.cont₁ V).mul (continuous_halfOf G h.cont₁))
    have i₂ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₂ V W * halfOf G w₂ W) μS :=
      cInt _ ((continuous_kernelOf_left G h.cont₂ V).mul (continuous_halfOf G h.cont₂))
    have hI2 : 0 ≤ ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS :=
      integral_nonneg fun W ↦ mul_nonneg
        (le_trans zero_le_one (kernelOf_bounds G h V W).1) (Real.sqrt_nonneg _)
    have hle : θ ^ nP * θ ^ nP * θ ^ nL * θ ^ nP *
          (∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS) ≤
        ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS := by
      rw [← integral_const_mul]
      refine integral_mono (i₂.const_mul _) i₁ fun W ↦ ?_
      have hk := (kernelOf_sandwich G h V W).1
      have hh := (halfOf_sandwich h.theta_nonneg h.theta_le_one hw2 h.lower h.upper W).1
      have hh2 : 0 ≤ halfOf G w₂ W := Real.sqrt_nonneg _
      have hk1 : 0 ≤ kernelOf G M w₁ V W :=
        le_trans (mul_nonneg hκ0 (le_trans zero_le_one (kernelOf_bounds G h V W).1)) hk
      calc θ ^ nP * θ ^ nP * θ ^ nL * θ ^ nP * (kernelOf G M w₂ V W * halfOf G w₂ W)
          = θ ^ nP * θ ^ nP * θ ^ nL * kernelOf G M w₂ V W * (θ ^ nP * halfOf G w₂ W) := by
            ring
        _ ≤ kernelOf G M w₁ V W * halfOf G w₁ W :=
            mul_le_mul hk hh (mul_nonneg hσ0 hh2) hk1
    have h0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL * θ ^ nP *
        (∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS) := mul_nonneg (mul_nonneg hκ0 hσ0) hI2
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 hle 2
  unfold halfImageSq
  rw [← integral_const_mul]
  exact integral_mono ((cInt _ (c₂.pow 2)).const_mul _) (cInt _ (c₁.pow 2)) hpt

omit [T2Space G] in
/-- The total of the slice of the smaller weight is at least a power of `θ` times the one of
the larger weight. -/
theorem halfTotal_ge {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    (θ ^ nP) ^ 2 * halfTotal G M w₂ ≤ halfTotal G M w₁ := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hw2 : ∀ p g, 0 ≤ w₂ p g := fun p g ↦ le_trans zero_le_one (h.one_le p g)
  have c₁ : Continuous (halfOf G w₁ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₁
  have c₂ : Continuous (halfOf G w₂ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₂
  have j₁ : Integrable (fun V : Link3D M → G ↦ halfOf G w₁ V * halfOf G w₁ V) μS :=
    cInt _ (c₁.mul c₁)
  have j₂ : Integrable (fun V : Link3D M → G ↦ halfOf G w₂ V * halfOf G w₂ V) μS :=
    cInt _ (c₂.mul c₂)
  unfold halfTotal
  rw [← integral_const_mul]
  refine integral_mono (j₂.const_mul _) j₁ fun V ↦ ?_
  have hh := (halfOf_sandwich h.theta_nonneg h.theta_le_one hw2 h.lower h.upper V).1
  have hh2 : 0 ≤ halfOf G w₂ V := Real.sqrt_nonneg _
  have hh1 : 0 ≤ halfOf G w₁ V := Real.sqrt_nonneg _
  calc (θ ^ nP) ^ 2 * (halfOf G w₂ V * halfOf G w₂ V)
      = θ ^ nP * halfOf G w₂ V * (θ ^ nP * halfOf G w₂ V) := by ring
    _ ≤ halfOf G w₁ V * halfOf G w₁ V := mul_le_mul hh hh (mul_nonneg hσ0 hh2) hh1

/-- The form of the kernel at the square root of the weight of the slice grows with the
weight. -/
theorem kernelForm_half_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    kernelForm G M w₁ (halfOf G w₁) ≤ kernelForm G M w₂ (halfOf G w₂) := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hκ0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL := mul_nonneg (mul_nonneg hσ0 hσ0) hlam0
  have hw2 : ∀ p g, 0 ≤ w₂ p g := fun p g ↦ le_trans zero_le_one (h.one_le p g)
  have ch₁ : Continuous (halfOf G w₁ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₁
  have ch₂ : Continuous (halfOf G w₂ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₂
  have c₁ : Continuous fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS :=
    continuous_kernel_integral G h.cont₁ ch₁
  have c₂ : Continuous fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS :=
    continuous_kernel_integral G h.cont₂ ch₂
  have j₁ : Integrable (fun V : Link3D M → G ↦
      halfOf G w₁ V * ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS) μS := cInt _ (ch₁.mul c₁)
  have j₂ : Integrable (fun V : Link3D M → G ↦
      halfOf G w₂ V * ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS) μS := cInt _ (ch₂.mul c₂)
  unfold kernelForm
  refine integral_mono j₁ j₂ fun V ↦ ?_
  have i₁ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₁ V W * halfOf G w₁ W) μS :=
    cInt _ ((continuous_kernelOf_left G h.cont₁ V).mul ch₁)
  have i₂ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₂ V W * halfOf G w₂ W) μS :=
    cInt _ ((continuous_kernelOf_left G h.cont₂ V).mul ch₂)
  have hk1 : ∀ W : Link3D M → G, 0 ≤ kernelOf G M w₁ V W := fun W ↦
    le_trans (mul_nonneg hκ0 (le_trans zero_le_one (kernelOf_bounds G h V W).1))
      (kernelOf_sandwich G h V W).1
  have hin : ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS ≤
      ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂μS := by
    refine integral_mono i₁ i₂ fun W ↦ ?_
    exact mul_le_mul (kernelOf_sandwich G h V W).2
      (halfOf_sandwich h.theta_nonneg h.theta_le_one hw2 h.lower h.upper W).2
      (Real.sqrt_nonneg _) (le_trans zero_le_one (kernelOf_bounds G h V W).1)
  have hI1 : 0 ≤ ∫ W, kernelOf G M w₁ V W * halfOf G w₁ W ∂μS :=
    integral_nonneg fun W ↦ mul_nonneg (hk1 W) (Real.sqrt_nonneg _)
  exact mul_le_mul (halfOf_sandwich h.theta_nonneg h.theta_le_one hw2 h.lower h.upper V).2
    hin hI1 (Real.sqrt_nonneg _)

omit [T2Space G] [SecondCountableTopology G] in
theorem halfImageSq_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) :
    halfImageSq G M (fun p g ↦ c * w p g) =
      (c ^ nP * c ^ nL) ^ 2 * c ^ nP * halfImageSq G M w := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc _)
  unfold halfImageSq
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  have e : ∫ W, kernelOf G M (fun p g ↦ c * w p g) V W *
        halfOf G (fun p g ↦ c * w p g) W ∂μS =
      c ^ nP * c ^ nL * Real.sqrt (c ^ nP) * ∫ W, kernelOf G M w V W * halfOf G w W ∂μS := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
    change kernelOf G M (fun p g ↦ c * w p g) V W * halfOf G (fun p g ↦ c * w p g) W =
      c ^ nP * c ^ nL * Real.sqrt (c ^ nP) * (kernelOf G M w V W * halfOf G w W)
    rw [kernelOf_scale G hc w V W, halfOf_scale hc w W]
    ring
  change (∫ W, kernelOf G M (fun p g ↦ c * w p g) V W *
      halfOf G (fun p g ↦ c * w p g) W ∂μS) ^ 2 =
    (c ^ nP * c ^ nL) ^ 2 * c ^ nP * (∫ W, kernelOf G M w V W * halfOf G w W ∂μS) ^ 2
  rw [e]
  linear_combination
    ((c ^ nP * c ^ nL) ^ 2 * (∫ W, kernelOf G M w V W * halfOf G w W ∂μS) ^ 2) * hs

omit [T2Space G] [SecondCountableTopology G] in
/-- **The projected totals do not see a constant factor of the weight.** -/
theorem projectedTotals_scale {c : ℝ} (hc : 0 < c) (w : Plane4 → G → ℝ) :
    projectedTotals G M (fun p g ↦ c * w p g) = projectedTotals G M w := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc.le _)
  have hh : halfOf G (fun p g ↦ c * w p g) =
      fun V : Link3D M → G ↦ Real.sqrt (c ^ nP) * halfOf G w V :=
    funext fun V ↦ halfOf_scale hc.le w V
  have e : kernelForm G M (fun p g ↦ c * w p g) (halfOf G (fun p g ↦ c * w p g)) =
      c ^ nP * c ^ nL * (c ^ nP * kernelForm G M w (halfOf G w)) := by
    rw [hh, kernelForm_scale G hc.le, kernelForm_smul, hs]
  have e3 := threeTotals_scale G (M := M) hc w
  unfold threeTotals at e3
  unfold projectedTotals
  rw [e3, e, halfImageSq_scale G hc.le, halfTotal_scale G hc.le,
    image_scale (mul_pos (pow_pos hc _) (pow_pos hc _)) (pow_pos hc _)]

/-- **The projected totals in the units of the law of the slice.** For a weight with a kernel
of positive type and `ε > 0`: if
`kernelSq w q² - 2 halfImageSq w q + t² < ε (vacLevel w q²)²`, then `projectedTotals w < ε`. -/
theorem projectedTotals_lt_of_centred {w : Plane4 → G → ℝ} (hP : PosLayer G M w) {ε : ℝ}
    (hε : 0 < ε)
    (h : kernelSq G M w * halfTotal G M w ^ 2 -
          2 * (halfImageSq G M w * halfTotal G M w) +
        kernelForm G M w (halfOf G w) ^ 2 <
      ε * (vacLevel G M w * halfTotal G M w ^ 2) ^ 2) :
    projectedTotals G M w < ε :=
  proj_lt (halfTotal_pos G (M := M) hP.cont hP.pos) (vacLevel_pos G (M := M) hP.cont hP.pos)
    (vacLevel_mul_sq_le_kernelForm_half G hP) hε h

end Layer

/-! ## Section 3. The truncations and the bridge -/

section Truncated

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- The lifted wave of the image of the zero mode under the Gram slice is the image of the
square root of the truncated weight of the slice under the truncated transfer operator. -/
theorem liftWave_image_zeroModeVec {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (V : Link3D M → G) :
    liftWave G M R β (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) V =
      ∫ W, kernelOf G M (polyP G R β K) V W * halfOf G (polyP G R β K) W
        ∂(sliceHaar3D G M) := by
  have hJ : ∀ Γ : SliceMode M d K, Integrable (fun W : Link3D M → G ↦
      avgSliceFeat G R β Γ V * (avgSliceFeat G R β Γ W * halfSpat3D G R β K W))
      (sliceHaar3D G M) := fun Γ ↦
    cInt _ (continuous_const.mul
      ((continuous_avgSliceFeat G R β Γ).mul (continuous_halfSpat3D G R β K)))
  unfold liftWave
  simp only [gramSlice_mulVec_zeroModeVec]
  calc ∑ Γ : SliceMode M d K,
        (∫ W, avgSliceFeat G R β Γ W * halfSpat3D G R β K W ∂(sliceHaar3D G M)) *
          avgSliceFeat G R β Γ V
      = ∑ Γ : SliceMode M d K, ∫ W, avgSliceFeat G R β Γ V *
          (avgSliceFeat G R β Γ W * halfSpat3D G R β K W) ∂(sliceHaar3D G M) :=
        Finset.sum_congr rfl fun Γ _ ↦
          ((integral_const_mul _ _).trans (mul_comm _ _)).symm
    _ = ∫ W, ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
          (avgSliceFeat G R β Γ W * halfSpat3D G R β K W) ∂(sliceHaar3D G M) :=
        (integral_finsetSum _ fun Γ _ ↦ hJ Γ).symm
    _ = ∫ W, kernelOf G M (polyP G R β K) V W * halfOf G (polyP G R β K) W
          ∂(sliceHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
        change ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
            (avgSliceFeat G R β Γ W * halfSpat3D G R β K W) =
          kernelOf G M (polyP G R β K) V W * halfSpat3D G R β K W
        rw [← sum_avgSliceFeat_mul G R hβ M V W, Finset.sum_mul]
        exact Finset.sum_congr rfl fun Γ _ ↦ by ring

/-- The form of the Gram slice at the image of the zero mode is the total of three slices of
the truncated weight. -/
theorem image_form_eq_halfImageSq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) ⬝ᵥ
        gramSlice G M R β (K := K) *ᵥ (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) =
      halfImageSq G M (polyP G R β K) := by
  rw [dotProduct_gramSlice_mulVec]
  unfold halfImageSq
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  change liftWave G M R β (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) V *
      liftWave G M R β (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) V =
    (∫ W, kernelOf G M (polyP G R β K) V W * halfOf G (polyP G R β K) W
      ∂(sliceHaar3D G M)) ^ 2
  rw [liftWave_image_zeroModeVec G R hβ M K V, sq]

/-- **The trial bound at the zero mode is the projected totals of the truncated weight.** -/
theorem trialBound_zeroModeVec_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    trialBound (gramSlice G M R β (K := K)) (zeroModeVec M d K) =
      projectedTotals G M (polyP G R β K) := by
  have hq := zeroModeVec_form_pos G R hβ M K
  have ht := dotProduct_mulVec_self_pos hq
  have e1 := zeroModeVec_form_eq_halfTotal G R β M K
  have e2 := zeroModeVec_image_sq_eq_kernelForm G R hβ M K
  have e3 := image_form_eq_halfImageSq G R hβ M K
  have e4 : (gramSlice G M R β (K := K) * gramSlice G M R β (K := K)).trace =
      kernelSq G M (polyP G R β K) := by
    rw [← polyPartition4D_two_eq_kernelSq G R hβ M K,
      trace_mul_self_eq_sum_gramEig_sq G M R β K]
    exact (polyPartition4D_eq_sum_gramEig G R (K := K) hβ M 2 (by norm_num)).symm
  rw [e1] at hq
  rw [e2] at ht
  unfold trialBound deflatedSq projectedTotals
  rw [e4, e3, e2, e1]
  exact trial_eq hq.ne' ht.ne'

/-- The factor of the total of three slices tends to one. -/
theorem tendsto_imageFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) :
    Tendsto (fun K : ℕ ↦ imageFactor M d β K) atTop (nhds 1) := by
  have c1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hθ : Tendsto (fun K : ℕ ↦ 1 - truncGap d β K) atTop (nhds 1) := by
    have h := c1.sub (tendsto_truncGap d β)
    rw [sub_zero] at h
    exact h
  have hσ : Tendsto (fun K : ℕ ↦ halfFactor M d β K) atTop (nhds 1) := by
    have h := hθ.pow (Fintype.card (Plaquette3D M))
    rw [one_pow] at h
    exact h
  have hlam : Tendsto (fun K : ℕ ↦ layerFactor M d β K) atTop (nhds 1) := by
    have h := hθ.pow (Fintype.card (Link3D M))
    rw [one_pow] at h
    exact h
  have hκ : Tendsto (fun K : ℕ ↦ kernelFactor M d β K) atTop (nhds 1) := by
    have h := (hσ.mul hσ).mul hlam
    rw [mul_one, mul_one] at h
    exact h
  have h := ((hκ.mul hσ).pow 2).mul (hσ.pow 2)
  have e : ((1 : ℝ) * 1) ^ 2 * 1 ^ 2 = 1 := by norm_num
  rw [e] at h
  exact h

/-- **The excited trace at the time two at one truncation from the exact projected totals.**
For `β ≥ 0` and a truncation with gap below one: `normTrace 2 - 1` is at most
`kernelSq S (q / (ϑ_K t))² - 2 ι_K (halfImageSq S q / t²) + 1`, with `S` the exact weight of
the truncations, `ϑ_K = formFactor` and `ι_K = imageFactor`. -/
theorem excited_le_of_exact_projected {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (hgap : truncGap d β K < 1) :
    normTrace G M R β K 2 - 1 ≤
      kernelSq G M (shiftedP G R β) *
            (halfTotal G M (shiftedP G R β) /
              (formFactor M d β K *
                kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)))) ^ 2 -
          2 * (imageFactor M d β K *
            (halfImageSq G M (shiftedP G R β) * halfTotal G M (shiftedP G R β) /
              kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ^ 2)) + 1 := by
  have hSW := sandwich_polyP_shiftedP (G := G) R hβ K hgap.le
  have hq := zeroModeVec_form_pos G R hβ M K
  have h := normTrace_two_sub_one_le_trialBound G R hβ M K (zeroModeVec M d K) hq
  rw [trialBound_zeroModeVec_eq G R hβ M K] at h
  rw [zeroModeVec_form_eq_halfTotal G R β M K] at hq
  refine le_trans h ?_
  have hθ : 0 < 1 - truncGap d β K := sub_pos.mpr hgap
  have hσ : 0 < (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) := pow_pos hθ _
  have hlam : 0 < (1 - truncGap d β K) ^ Fintype.card (Link3D M) := pow_pos hθ _
  have hϑ : 0 < formFactor M d β K :=
    mul_pos (mul_pos hσ (mul_pos (mul_pos hσ hσ) hlam)) hσ
  have ht2 : 0 < kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) :=
    lt_of_lt_of_le zero_lt_one (kernelForm_half_one_le G hSW)
  have hge : formFactor M d β K *
      kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ≤
      kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K)) := kernelForm_half_ge G hSW
  have ht1 : 0 < kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K)) :=
    lt_of_lt_of_le (mul_pos hϑ ht2) hge
  have A1 : kernelSq G M (polyP G R β K) *
        (halfTotal G M (polyP G R β K) /
          kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K))) ^ 2 ≤
      kernelSq G M (shiftedP G R β) *
        (halfTotal G M (shiftedP G R β) /
          (formFactor M d β K *
            kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)))) ^ 2 :=
    ratio_compare (integral_nonneg fun V ↦ integral_nonneg fun W ↦ sq_nonneg _)
      (kernelSq_le G hSW) hq (halfTotal_le G hSW) hϑ ht2 hge
  have A2 : imageFactor M d β K *
        (halfImageSq G M (shiftedP G R β) * halfTotal G M (shiftedP G R β) /
          kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ^ 2) ≤
      halfImageSq G M (polyP G R β K) * halfTotal G M (polyP G R β K) /
        kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K)) ^ 2 :=
    image_compare (integral_nonneg fun V ↦ sq_nonneg _) (halfImageSq_ge G hSW)
      (le_trans zero_le_one (halfTotal_one_le G hSW)) (halfTotal_ge G hSW) (sq_nonneg _)
      (sq_nonneg _) ht1 (kernelForm_half_le G hSW)
  unfold projectedTotals
  linarith

/-- **The bridge with the trial wave projected out, from the exact weight of the
truncations.** For `β ≥ 0` and a slice `M`: if `projectedTotals S < ε` with
`S = exp (β (d + 1 + χ))`, then `normTrace 2 - 1 ≤ ε` at every large truncation. -/
theorem eventually_excited_le_of_shifted {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ε : ℝ}
    (hlt : projectedTotals G M (shiftedP G R β) < ε) :
    ∀ᶠ K : ℕ in atTop, normTrace G M R β K 2 - 1 ≤ ε := by
  have hS := sandwich_shiftedP_self (G := G) R hβ
  have ht1 : 1 ≤ kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) :=
    kernelForm_half_one_le G hS
  have ht0 : kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one ht1).ne'
  have hϑ := tendsto_formFactor M d β
  have hC : Tendsto (fun K : ℕ ↦ halfTotal G M (shiftedP G R β) /
      (formFactor M d β K * kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β))))
      atTop (nhds (halfTotal G M (shiftedP G R β) /
        (1 * kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β))))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ halfTotal G M (shiftedP G R β)) atTop
      (nhds (halfTotal G M (shiftedP G R β)))).div (hϑ.mul_const _)
      (by rw [one_mul]; exact ht0)
  have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ kernelSq G M (shiftedP G R β)) atTop
    (nhds (kernelSq G M (shiftedP G R β)))).mul (hC.pow 2)
  have h2 := ((tendsto_imageFactor M d β).mul_const
    (halfImageSq G M (shiftedP G R β) * halfTotal G M (shiftedP G R β) /
      kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ^ 2)).const_mul 2
  have h := (h1.sub h2).add_const 1
  rw [one_mul, one_mul] at h
  have hev1 := h.eventually (gt_mem_nhds hlt)
  have hev2 := (tendsto_truncGap d β).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev1, hev2] with K hK1 hK2
  exact le_trans (excited_le_of_exact_projected G R hβ M K hK2) hK1.le

/-- **The bridge with the trial wave projected out, from Wilson's weight.** For `β ≥ 0` and a
slice `M`: if `projectedTotals w < ε` at Wilson's weight `w = exp (β χ)`, then
`normTrace 2 - 1 ≤ ε` at every large truncation. -/
theorem eventually_excited_le_of_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ε : ℝ}
    (hlt : projectedTotals G M (wilsonP (charPlaq G R) β) < ε) :
    ∀ᶠ K : ℕ in atTop, normTrace G M R β K 2 - 1 ≤ ε := by
  have hc : 0 < Real.exp (β * ((d : ℝ) + 1)) := Real.exp_pos _
  refine eventually_excited_le_of_shifted G R hβ M ?_
  rw [shiftedP_eq_mul_wilsonP G R β, projectedTotals_scale G hc]
  exact hlt

/-- **The box of the side two from the projected totals of the slice `4³`.** For the plaquette
function of a representation and `β ≥ 0`: if `projectedTotals w < ε` on the slice `4³` at
Wilson's weight `w = exp (β χ)`, the box of the side two reads at most `2 ε`. -/
theorem swapDefect4D_two_le_of_projected_totals {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {ε : ℝ}
    (hlt : projectedTotals G (fun _ : Fin 3 ↦ 2 * 2) (wilsonP (charPlaq G R) β) < ε) :
    swapDefect4D G (charPlaq G R) β 2 ≤ 2 * ε :=
  swapDefect4D_le_two_mul_of_eventually_excited_le G R hβ 2
    (eventually_excited_le_of_wilson G R hβ (fun _ : Fin 3 ↦ 2 * 2) hlt)

end Truncated

/-! ## Section 4. The first rung of SU(2) with the trial wave projected out -/

/-- **The first rung of SU(2) from the projected totals of the slice `4³`.** For
`0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight `exp (x₁ χ)`: if on
the slice `4³` `projectedTotals w < exp (1 / 90) - 1`, then the coupling `x₁` has a cold box,
and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at
`x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_projected_totals {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < Real.exp (1 / 90) - 1) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  subst hw
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  refine su2_first_rung_of_normTrace hx₀ hx₀' ?_
  filter_upwards [eventually_excited_le_of_wilson SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) hlt]
    with K hK
  linarith

/-- **The first rung of SU(2) from the doubly centred layer on the slice `4³`.** For
`0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight `exp (x₁ χ)`: if on
the slice `4³` `kernelSq w q² - 2 halfImageSq w q + t² < (exp (1 / 90) - 1) (vacLevel w q²)²`
(under the law of the slice, the mean over two independent slices of the square of the layer
over its level at the constant function, with its two means over one slice taken out, is below
`exp (1 / 90) - 1`), then the conclusion of `su2_first_rung_of_projected_totals` holds. -/
theorem su2_first_rung_of_centred {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (h :
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      (Real.exp (1 / 90) - 1) *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have hε : 0 < Real.exp (1 / 90) - 1 := by
    have h1 := Real.add_one_le_exp (1 / 90 : ℝ)
    linarith
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < Real.exp (1 / 90) - 1 := by
    subst hw
    exact projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hx1 _) hε h
  exact su2_first_rung_of_projected_totals hx₀ hx₀' hw hlt

/-- **The first rung of SU(2) from the start `1/10`, from the doubly centred layer on an
interval of couplings.** If on the slice `4³`, at Wilson's weight `w = exp (β χ)` for every
`β` between `0.32956` and `0.32957`,
`kernelSq w q² - 2 halfImageSq w q + t² < (exp (1 / 90) - 1) (vacLevel w q²)²`, then the
coupling `x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0`
such that for every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_centred
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ,
        w = wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        (Real.exp (1 / 90) - 1) *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_of_centred (by norm_num) (by norm_num) rfl
    (h _ su2_carrierTwoLoopStep_tenth_bounds.1 su2_carrierTwoLoopStep_tenth_bounds.2 _ rfl)

end

end Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
