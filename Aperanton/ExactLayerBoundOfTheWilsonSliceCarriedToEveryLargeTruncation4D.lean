/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D
import Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

/-!
# The exact layer bound of the Wilson slice carried to every large truncation

Namespace `Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D`.

A weight of the planes `w` (a function of the plane and of the group element) gives, on a slice
`M`: the square root of the weight of the slice, `h_w = sqrt (∏ w)` over the spatial squares
(`halfOf`); the layer `L_w(x, z)`, the mean over the time-like links of the product of `w` over
the time-like squares between the slices `x` and `z` (`layerOf`); and the kernel of the transfer
operator of the slice, `T_w(x, z) = h_w(x) h_w(z) L_w(x, z)` (`kernelOf`). For Wilson's weight
`exp (β χ)` of a carrier this kernel is `wilsonLayer` (`kernelOf_wilsonP`). With it:

* `kernelForm w f = ∫∫ f(x) T_w(x, z) f(z)`, `kernelTrace w = ∫ T_w(x, x)`,
  `halfTotal w = ∫ h_w²`;
* `LayerBound w ρ`: every continuous `f` of the slice with `∫ f h_w = 0` has
  `kernelForm w f ≤ ρ ∫ f²`;
* `exactTopTraceBound w ρ = ρ (τ - R) / R²` written as `ρ (τ - t / q) (q / t)²`, with
  `τ = kernelTrace w`, `t = kernelForm w h_w`, `q = halfTotal w` and `R = t / q`.

The statements:

* `polyP_sandwich`, `tendsto_truncGap`: THE TRUNCATED WEIGHT BETWEEN TWO MULTIPLES OF THE EXACT
  WEIGHT. For `β ≥ 0`, at every element of the group,
  `(1 - δ_K) exp (β (d + 1 + χ)) ≤ wPoly_K ≤ exp (β (d + 1 + χ))`, with
  `δ_K = exp (4 β (2 d + 1)) / 4 ^ (K + 1)` (`truncGap`), which tends to zero.
* `sum_avgSliceFeat_mul`, `sum_sq_avgSliceFeat_eq`, `polyPartition4D_one_eq_kernelTrace`,
  `zeroModeVec_form_eq_halfTotal`, `zeroModeVec_image_sq_eq_kernelForm`: THE GRAM SLICE OF A
  TRUNCATION IN THE SAME TERMS. With `P` the truncated weight (`polyP`):
  `∑_Γ φ_Γ(x) φ_Γ(z) = T_P(x, z)`; `∑_Γ (∫ φ_Γ f)² = kernelForm P f` for continuous `f`;
  `Z_K(1 × M) = kernelTrace P`; at the zero mode `e₀`, `e₀ · T e₀ = halfTotal P` and
  `(T e₀) · (T e₀) = kernelForm P h_P`.
* `layer_bound_of_exact`: THE LAYER BOUND AT ONE TRUNCATION. For `β ≥ 0`, `δ_K ≤ 1`, `ρ ≥ 0`
  with `LayerBound S ρ`, `S` the exact weight `exp (β (d + 1 + χ))` (`shiftedP`), and `s > 0`:
  every continuous `f` with `∫ f h_P = 0` has `∑_Γ (∫ φ_Γ f)² ≤ carriedTop · ∫ f²`, with
  `carriedTop = (1 + s) (ρ + (1 - κ_K) B) + (1 + 1 / s) (1 - σ_K)² R`, where `σ_K`, `κ_K` are
  powers of `1 - δ_K` (`halfFactor`, `kernelFactor`) and `B` is a ceiling of the exact kernel
  (`kernelCeil`).
* `topTraceBound_le_of_exact`: THE BOUND OF ROOT 1968 AT ONE TRUNCATION. For `δ_K < 1` and a
  layer bound `ρ'` of the truncation: `topTraceBound T e₀ ρ' Z_K(1 × M)` is at most
  `ρ' (τ - ϑ_K R) (q / (ϑ_K t))²`, with the exact `τ`, `t`, `q`, `R` and `ϑ_K` a power of
  `1 - δ_K` (`formFactor`).
* `eventually_layer_bound_of_shifted`, `eventually_layer_bound_of_wilson`: THE BRIDGE. For
  `β ≥ 0`, a slice `M`, `ρ ≥ 0` with `LayerBound w ρ` and `exactTopTraceBound w ρ < ε` for the
  exact weight `w` (the shifted one, or Wilson's `exp (β χ)`): for every large truncation `K`
  there is `ρ' ≥ 0` such that every continuous `f` with `∫ f h_K = 0` has
  `∑_Γ (∫ φ_Γ f)² ≤ ρ' ∫ f²`, and `topTraceBound T e₀ ρ' Z_K(1 × M) ≤ ε`.
* `layerBound_scale`, `exactTopTraceBound_scale`: both hypotheses do not see a constant factor
  of the weight.
* `swapDefect4D_two_le_of_exact_layer_bound`, `su2_first_rung_of_exact_layer_bound`: for every
  group and representation the box of the side two reads at most `2 ε` from the two hypotheses
  on the slice `4³` at Wilson's weight; for SU(2), `0 < x₀ ≤ 241 / 2000` and
  `x₁ = carrierTwoLoopStep x₀`, with `ε = exp (1 / 90) - 1` at `x₁`, the coupling `x₁` has a
  cold box and for every large `M`, `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700` with `A(x₀; M) ≤ 1 / 700`.

The field it supplies: `hev` of `su2_first_rung_of_layer_bound` (root 1968).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D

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
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_tempW_comp continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LayerReflectionForm4D (tempW_gauge_lower)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (wilsonLayer)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
  (sum_avg_mul_raw_eq_integral sum_rawSliceFeat_mul)

noncomputable section

/-! ## Section 1. Real lemmas -/

/-- The remainder of the exponential series after the degree `K`, tilted by four. -/
private lemma exp_sub_partial_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Real.exp x - ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ) ≤
      Real.exp (4 * x) / 4 ^ (K + 1) := by
  have hhas : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hlim : Tendsto (fun l : ℕ ↦ ∑ n ∈ Finset.range (l + 1), x ^ n / (n.factorial : ℝ))
      atTop (nhds (Real.exp x)) := hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_tendsto ((hlim.sub_const _).mul_const (4 ^ (K + 1))) ?_
  filter_upwards [eventually_ge_atTop K] with l hl
  let f := fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)
  let h := fun n : ℕ ↦ (4 * x) ^ n / (n.factorial : ℝ)
  change ((∑ n ∈ Finset.range (l + 1), f n) - ∑ n ∈ Finset.range (K + 1), f n) *
    4 ^ (K + 1) ≤ _
  rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hl), add_sub_cancel_left,
    Finset.sum_mul]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (K + 1) (l + 1), h n := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Finset.mem_Ico.mp hn).1
      calc
        _ ≤ f n * 4 ^ n := mul_le_mul_of_nonneg_left hp (by unfold f; positivity)
        _ = h n := by unfold h f; rw [mul_pow]; ring
    _ ≤ ∑ n ∈ Finset.range (l + 1), h n := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
      (fun _ _ _ ↦ by unfold h; positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

/-- A product between two products, factor by factor. -/
private lemma prod_sandwich {ι : Type*} [Fintype ι] {a b : ι → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, θ * b i ≤ a i) (hu : ∀ i, a i ≤ b i) :
    θ ^ Fintype.card ι * ∏ i, b i ≤ ∏ i, a i ∧ ∏ i, a i ≤ ∏ i, b i := by
  constructor
  · calc θ ^ Fintype.card ι * ∏ i, b i = ∏ i, θ * b i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i, a i := prod_le_prod_real Finset.univ _ _
          (fun i _ ↦ mul_nonneg hθ (hb i)) (fun i _ ↦ hl i)
  · exact prod_le_prod_real Finset.univ _ _
      (fun i _ ↦ le_trans (mul_nonneg hθ (hb i)) (hl i)) (fun i _ ↦ hu i)

/-- A product of factors between one and `m`. -/
private lemma prod_bounds {ι : Type*} [Fintype ι] {a : ι → ℝ} {m : ℝ} (h1 : ∀ i, 1 ≤ a i)
    (hm : ∀ i, a i ≤ m) : 1 ≤ ∏ i, a i ∧ ∏ i, a i ≤ m ^ Fintype.card ι := by
  constructor
  · calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
      _ ≤ ∏ i, a i := prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ zero_le_one)
          (fun i _ ↦ h1 i)
  · calc ∏ i, a i ≤ ∏ _i : ι, m := prod_le_prod_real Finset.univ _ _
          (fun i _ ↦ le_trans zero_le_one (h1 i)) (fun i _ ↦ hm i)
      _ = m ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

private lemma sqrt_sandwich {a b σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hb : 0 ≤ b)
    (hl : σ * b ≤ a) (hu : a ≤ b) :
    σ * Real.sqrt b ≤ Real.sqrt a ∧ Real.sqrt a ≤ Real.sqrt b := by
  refine ⟨?_, Real.sqrt_le_sqrt hu⟩
  have h1 : σ * Real.sqrt b = Real.sqrt (σ * σ * b) := by
    rw [Real.sqrt_mul (mul_self_nonneg σ), Real.sqrt_mul_self hσ0]
  rw [h1]
  refine Real.sqrt_le_sqrt ?_
  calc σ * σ * b = σ * (σ * b) := by ring
    _ ≤ 1 * (σ * b) := mul_le_mul_of_nonneg_right hσ1 (mul_nonneg hσ0 hb)
    _ = σ * b := one_mul _
    _ ≤ a := hl

private lemma sq_add_le {t x y : ℝ} (ht : 0 < t) :
    (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + t⁻¹) * y ^ 2 := by
  have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h1 : 0 ≤ t * (x - t⁻¹ * y) ^ 2 := mul_nonneg ht.le (sq_nonneg _)
  have h2 : t * (x - t⁻¹ * y) ^ 2 = t * x ^ 2 - 2 * x * y + t⁻¹ * y ^ 2 := by
    calc t * (x - t⁻¹ * y) ^ 2
        = t * x ^ 2 - 2 * (t * t⁻¹) * x * y + t * t⁻¹ * t⁻¹ * y ^ 2 := by ring
      _ = t * x ^ 2 - 2 * x * y + t⁻¹ * y ^ 2 := by rw [e]; ring
  nlinarith [h1, h2]

private lemma mul_mul_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : a * a * b ≤ 1 := by
  have h1 : a * a ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb0]

private lemma abs_sub_le_of_sandwich {t₁ t₂ κ B : ℝ} (hκ1 : κ ≤ 1) (hl : κ * t₂ ≤ t₁)
    (hu : t₁ ≤ t₂) (hB : t₂ ≤ B) (hB0 : 0 ≤ B) : |t₁ - t₂| ≤ (1 - κ) * B := by
  have h3 : (1 - κ) * t₂ ≤ (1 - κ) * B :=
    mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hκ1)
  have h4 : 0 ≤ (1 - κ) * B := mul_nonneg (sub_nonneg.mpr hκ1) hB0
  rw [abs_le]
  constructor <;> linarith

private lemma topTrace_compare {ρ τ₁ τ₂ q₁ q₂ t₁ t₂ ϑ : ℝ} (hρ : 0 ≤ ρ) (hτ : τ₁ ≤ τ₂)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hϑ : 0 < ϑ) (ht₂ : 0 < t₂) (ht : ϑ * t₂ ≤ t₁)
    (h0 : 0 ≤ ρ * (τ₁ - t₁ / q₁)) :
    ρ * (τ₁ - t₁ / q₁) * (q₁ / t₁) ^ 2 ≤
      ρ * (τ₂ - ϑ * (t₂ / q₂)) * (q₂ / (ϑ * t₂)) ^ 2 := by
  have hϑt : 0 < ϑ * t₂ := mul_pos hϑ ht₂
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hϑt ht
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  have h1 : ϑ * (t₂ / q₂) ≤ t₁ / q₁ := by
    calc ϑ * (t₂ / q₂) = ϑ * t₂ / q₂ := (mul_div_assoc _ _ _).symm
      _ ≤ t₁ / q₁ := div_le_div₀ ht₁.le ht hq₁ hq
  have h2 : q₁ / t₁ ≤ q₂ / (ϑ * t₂) := div_le_div₀ hq₂.le hq hϑt ht
  have h3 : (q₁ / t₁) ^ 2 ≤ (q₂ / (ϑ * t₂)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hq₁.le ht₁.le) h2 2
  have h4 : ρ * (τ₁ - t₁ / q₁) ≤ ρ * (τ₂ - ϑ * (t₂ / q₂)) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ
  exact mul_le_mul h4 h3 (sq_nonneg _) (le_trans h0 h4)

private lemma scale_invariant {A P ρ τ t q : ℝ} (hA : 0 < A) (hP : 0 < P) :
    A * ρ * (A * τ - A * (P * t) / (P * q)) * (P * q / (A * (P * t))) ^ 2 =
      ρ * (τ - t / q) * (q / t) ^ 2 := by
  have e1 : A * (P * t) / (P * q) = A * (t / q) := by
    rw [mul_div_assoc, mul_div_mul_left _ _ hP.ne']
  have e2 : P * q / (A * (P * t)) = q / t / A := by
    rw [mul_left_comm A P t, mul_div_mul_left _ _ hP.ne', div_mul_eq_div_div_swap]
  rw [e1, e2]
  have e3 : A * ρ * (A * τ - A * (t / q)) * (q / t / A) ^ 2 =
      ρ * (τ - t / q) * (q / t) ^ 2 * (A * A / (A * A)) := by ring
  rw [e3, div_self (mul_ne_zero hA.ne' hA.ne'), mul_one]

private lemma exists_margin {X ε : ℝ} (h : X < ε) : ∃ s : ℝ, 0 < s ∧ (1 + s) * X < ε := by
  have hpos : (0 : ℝ) < 2 * (|X| + 1) := by positivity
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (ε - X) / (2 * (|X| + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ div_pos (sub_pos.mpr h) hpos
  have hs2 : s * (2 * (|X| + 1)) = ε - X := by
    rw [hsdef]
    exact div_mul_cancel₀ _ hpos.ne'
  refine ⟨s, hs0, ?_⟩
  have h3 : s * X ≤ s * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) hs0.le
  nlinarith [hs2, h3, hs0, h]

/-! ## Section 2. Forms of a kernel on a compact space -/

section Scalar

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private lemma kernel_form_smul (a b : ℝ) (D : X → X → ℝ) (f : X → ℝ) :
    ∫ x, (a * f x) * ∫ y, (b * D x y) * (a * f y) ∂μ ∂μ =
      a * b * a * ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ := by
  have hin : ∀ x, ∫ y, (b * D x y) * (a * f y) ∂μ = b * a * ∫ y, D x y * f y ∂μ := by
    intro x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change a * f x * ∫ y, b * D x y * (a * f y) ∂μ =
    a * b * a * (f x * ∫ y, D x y * f y ∂μ)
  rw [hin x]
  ring

end Scalar

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private lemma cInt {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_sub_mul_sq {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) :
    ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ =
      (∫ x, f x * f x ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) + t * t * ∫ x, g x * g x ∂μ := by
  have h1 : Integrable (fun x ↦ f x * f x) μ := cInt μ (hf.mul hf)
  have h2 : Integrable (fun x ↦ 2 * t * (f x * g x)) μ :=
    cInt μ (continuous_const.mul (hf.mul hg))
  have h3 : Integrable (fun x ↦ t * t * (g x * g x)) μ :=
    cInt μ (continuous_const.mul (hg.mul hg))
  have h12 : Integrable (fun x ↦ f x * f x - 2 * t * (f x * g x)) μ :=
    cInt μ ((hf.mul hf).sub (continuous_const.mul (hf.mul hg)))
  calc ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ
      = ∫ x, (f x * f x - 2 * t * (f x * g x)) + t * t * (g x * g x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    _ = (∫ x, f x * f x - 2 * t * (f x * g x) ∂μ) + ∫ x, t * t * (g x * g x) ∂μ :=
        integral_add h12 h3
    _ = (∫ x, f x * f x ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) +
          t * t * ∫ x, g x * g x ∂μ := by
        rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]

/-- The Cauchy-Schwarz inequality of two continuous functions. -/
private lemma integral_mul_sq_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, g x * g x ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ :=
      integral_nonneg fun x ↦ mul_self_nonneg _
    rw [integral_sub_mul_sq μ hf hg t] at h0
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [hd]

private lemma integral_abs_sq_le {f : X → ℝ} (hf : Continuous f) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x * f x ∂μ := by
  have h := integral_mul_sq_le μ hf.abs (continuous_const : Continuous fun _ : X ↦ (1 : ℝ))
  simpa [abs_mul_abs_self] using h

/-- The sum of the squares of the integrals of a function against finitely many continuous
functions is the form of their kernel. -/
private lemma sum_sq_integral_eq {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {f : X → ℝ} (hf : Continuous f) :
    ∑ i, (∫ x, φ i x * f x ∂μ) ^ 2 =
      ∫ x, f x * ∫ y, (∑ i, φ i x * φ i y) * f y ∂μ ∂μ := by
  have hin : ∀ x, ∫ y, (∑ i, φ i x * φ i y) * f y ∂μ =
      ∑ i, φ i x * ∫ y, φ i y * f y ∂μ := by
    intro x
    calc ∫ y, (∑ i, φ i x * φ i y) * f y ∂μ
        = ∫ y, ∑ i, φ i x * (φ i y * f y) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          change (∑ i, φ i x * φ i y) * f y = ∑ i, φ i x * (φ i y * f y)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      _ = ∑ i, ∫ y, φ i x * (φ i y * f y) ∂μ :=
          integral_finsetSum _ fun i _ ↦ cInt μ (continuous_const.mul ((hφ i).mul hf))
      _ = ∑ i, φ i x * ∫ y, φ i y * f y ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  calc ∑ i, (∫ x, φ i x * f x ∂μ) ^ 2
      = ∑ i, ∫ x, (∫ y, φ i y * f y ∂μ) * (φ i x * f x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, sq]
    _ = ∫ x, ∑ i, (∫ y, φ i y * f y ∂μ) * (φ i x * f x) ∂μ :=
        (integral_finsetSum _ fun i _ ↦
          cInt μ (continuous_const.mul ((hφ i).mul hf))).symm
    _ = ∫ x, f x * ∫ y, (∑ i, φ i x * φ i y) * f y ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change ∑ i, (∫ y, φ i y * f y ∂μ) * (φ i x * f x) =
          f x * ∫ y, (∑ i, φ i x * φ i y) * f y ∂μ
        rw [hin x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A kernel with absolute value at most `c` has a form at most `c` times the square mean. -/
private lemma kernel_form_le [FirstCountableTopology X] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x y, |D x y| ≤ c) {f : X → ℝ} (hf : Continuous f) :
    ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ ≤ c * ∫ x, f x * f x ∂μ := by
  have hI : Continuous fun x ↦ ∫ y, D x y * f y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ D x y * f y) (hD.mul (hf.comp continuous_snd))
  have hin : ∀ x, f x * ∫ y, D x y * f y ∂μ ≤ c * (∫ y, |f y| ∂μ) * |f x| := by
    intro x
    have hDx : Continuous fun y : X ↦ D x y :=
      hD.comp (continuous_const.prodMk continuous_id)
    have i1 : Integrable (fun y ↦ |D x y * f y|) μ := cInt μ (hDx.mul hf).abs
    have i2 : Integrable (fun y ↦ c * |f y|) μ := cInt μ (continuous_const.mul hf.abs)
    have h1 : |∫ y, D x y * f y ∂μ| ≤ ∫ y, |D x y * f y| ∂μ := abs_integral_le_integral_abs
    have h2 : ∫ y, |D x y * f y| ∂μ ≤ ∫ y, c * |f y| ∂μ := by
      refine integral_mono i1 i2 fun y ↦ ?_
      change |D x y * f y| ≤ c * |f y|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc x y) (abs_nonneg _)
    rw [integral_const_mul] at h2
    calc f x * ∫ y, D x y * f y ∂μ ≤ |f x * ∫ y, D x y * f y ∂μ| := le_abs_self _
      _ = |f x| * |∫ y, D x y * f y ∂μ| := abs_mul _ _
      _ ≤ |f x| * (c * ∫ y, |f y| ∂μ) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
      _ = c * (∫ y, |f y| ∂μ) * |f x| := by ring
  have j1 : Integrable (fun x ↦ f x * ∫ y, D x y * f y ∂μ) μ := cInt μ (hf.mul hI)
  have j2 : Integrable (fun x ↦ c * (∫ y, |f y| ∂μ) * |f x|) μ :=
    cInt μ (continuous_const.mul hf.abs)
  have h3 : ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ ≤ ∫ x, c * (∫ y, |f y| ∂μ) * |f x| ∂μ :=
    integral_mono j1 j2 hin
  rw [integral_const_mul] at h3
  have h4 := integral_abs_sq_le μ hf
  calc ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ ≤ c * (∫ y, |f y| ∂μ) * ∫ x, |f x| ∂μ := h3
    _ = c * (∫ x, |f x| ∂μ) ^ 2 := by ring
    _ ≤ c * ∫ x, f x * f x ∂μ := mul_le_mul_of_nonneg_left h4 hc0

/-- The difference of the forms of two kernels is the form of their difference. -/
private lemma kernel_form_sub [FirstCountableTopology X] {D₁ D₂ : X → X → ℝ}
    (hD₁ : Continuous fun p : X × X ↦ D₁ p.1 p.2)
    (hD₂ : Continuous fun p : X × X ↦ D₂ p.1 p.2) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x * ∫ y, D₁ x y * f y ∂μ ∂μ) - ∫ x, f x * ∫ y, D₂ x y * f y ∂μ ∂μ =
      ∫ x, f x * ∫ y, (D₁ x y - D₂ x y) * f y ∂μ ∂μ := by
  have c₁ : Continuous fun x ↦ ∫ y, D₁ x y * f y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ D₁ x y * f y)
      (hD₁.mul (hf.comp continuous_snd))
  have c₂ : Continuous fun x ↦ ∫ y, D₂ x y * f y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ D₂ x y * f y)
      (hD₂.mul (hf.comp continuous_snd))
  have j₁ : Integrable (fun x ↦ f x * ∫ y, D₁ x y * f y ∂μ) μ := cInt μ (hf.mul c₁)
  have j₂ : Integrable (fun x ↦ f x * ∫ y, D₂ x y * f y ∂μ) μ := cInt μ (hf.mul c₂)
  rw [← integral_sub j₁ j₂]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change f x * ∫ y, D₁ x y * f y ∂μ - f x * ∫ y, D₂ x y * f y ∂μ =
    f x * ∫ y, (D₁ x y - D₂ x y) * f y ∂μ
  have hD₁x : Continuous fun y : X ↦ D₁ x y :=
    hD₁.comp (continuous_const.prodMk continuous_id)
  have hD₂x : Continuous fun y : X ↦ D₂ x y :=
    hD₂.comp (continuous_const.prodMk continuous_id)
  have i₁ : Integrable (fun y ↦ D₁ x y * f y) μ := cInt μ (hD₁x.mul hf)
  have i₂ : Integrable (fun y ↦ D₂ x y * f y) μ := cInt μ (hD₂x.mul hf)
  rw [← mul_sub, ← integral_sub i₁ i₂]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

/-- The form of a kernel that is not negative grows with the kernel and with the function. -/
private lemma kernel_form_mono [FirstCountableTopology X] {D₁ D₂ : X → X → ℝ}
    (hD₁ : Continuous fun p : X × X ↦ D₁ p.1 p.2)
    (hD₂ : Continuous fun p : X × X ↦ D₂ p.1 p.2) {f₁ f₂ : X → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hD : ∀ x y, 0 ≤ D₁ x y ∧ D₁ x y ≤ D₂ x y)
    (hf : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ f₂ x) :
    ∫ x, f₁ x * ∫ y, D₁ x y * f₁ y ∂μ ∂μ ≤ ∫ x, f₂ x * ∫ y, D₂ x y * f₂ y ∂μ ∂μ := by
  have c₁ : Continuous fun x ↦ ∫ y, D₁ x y * f₁ y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ D₁ x y * f₁ y)
      (hD₁.mul (hf₁.comp continuous_snd))
  have c₂ : Continuous fun x ↦ ∫ y, D₂ x y * f₂ y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ D₂ x y * f₂ y)
      (hD₂.mul (hf₂.comp continuous_snd))
  have hin : ∀ x, 0 ≤ ∫ y, D₁ x y * f₁ y ∂μ ∧
      ∫ y, D₁ x y * f₁ y ∂μ ≤ ∫ y, D₂ x y * f₂ y ∂μ := by
    intro x
    have hD₁x : Continuous fun y : X ↦ D₁ x y :=
      hD₁.comp (continuous_const.prodMk continuous_id)
    have hD₂x : Continuous fun y : X ↦ D₂ x y :=
      hD₂.comp (continuous_const.prodMk continuous_id)
    have i₁ : Integrable (fun y ↦ D₁ x y * f₁ y) μ := cInt μ (hD₁x.mul hf₁)
    have i₂ : Integrable (fun y ↦ D₂ x y * f₂ y) μ := cInt μ (hD₂x.mul hf₂)
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hD x y).1 (hf y).1, ?_⟩
    exact integral_mono i₁ i₂ fun y ↦
      mul_le_mul (hD x y).2 (hf y).2 (hf y).1 (le_trans (hD x y).1 (hD x y).2)
  have j₁ : Integrable (fun x ↦ f₁ x * ∫ y, D₁ x y * f₁ y ∂μ) μ := cInt μ (hf₁.mul c₁)
  have j₂ : Integrable (fun x ↦ f₂ x * ∫ y, D₂ x y * f₂ y ∂μ) μ := cInt μ (hf₂.mul c₂)
  exact integral_mono j₁ j₂ fun x ↦
    mul_le_mul (hf x).2 (hin x).2 (hin x).1 (le_trans (hf x).1 (hf x).2)

end Compact

/-! ## Section 3. The truncated weight between two multiples of the exact weight -/

/-- The gap of the truncation of the degree `K`: `exp (4 β (2 d + 1)) / 4 ^ (K + 1)`. -/
def truncGap (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  Real.exp (4 * (β * (2 * (d : ℝ) + 1))) / 4 ^ (K + 1)

theorem truncGap_nonneg (d : ℕ) (β : ℝ) (K : ℕ) : 0 ≤ truncGap d β K := by
  unfold truncGap
  positivity

/-- The gap of the truncation tends to zero. -/
theorem tendsto_truncGap (d : ℕ) (β : ℝ) :
    Tendsto (fun K : ℕ ↦ truncGap d β K) atTop (nhds 0) := by
  unfold truncGap
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1))

section Weights

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The truncated weight of a plaquette, the same on every plane. -/
def polyP {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) : Plane4 → G → ℝ :=
  fun _ ↦ wPoly G R β K

/-- Wilson's weight times the constant `exp (β (d + 1))`, the same on every plane:
`exp (β (d + 1 + χ))`, the limit of the truncated weights. -/
def shiftedP {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) : Plane4 → G → ℝ :=
  fun _ g ↦ Real.exp (β * shiftedChar G R g)

/-- **The truncated weight between two multiples of the exact weight.** For `β ≥ 0`:
`(1 - δ_K) exp (β (d + 1 + χ)) ≤ wPoly_K ≤ exp (β (d + 1 + χ))`, `δ_K = truncGap`. -/
theorem polyP_sandwich {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (p : Plane4) (g : G) :
    (1 - truncGap d β K) * shiftedP G R β p g ≤ polyP G R β K p g ∧
      polyP G R β K p g ≤ shiftedP G R β p g := by
  change (1 - truncGap d β K) * Real.exp (β * shiftedChar G R g) ≤ wPoly G R β K g ∧
    wPoly G R β K g ≤ Real.exp (β * shiftedChar G R g)
  obtain ⟨hlow, hhigh⟩ := shiftedChar_bounds G R g
  have hx0 : 0 ≤ β * shiftedChar G R g := mul_nonneg hβ (by linarith)
  have hxh : β * shiftedChar G R g ≤ β * (2 * (d : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hhigh hβ
  have hup : wPoly G R β K g ≤ Real.exp (β * shiftedChar G R g) :=
    Real.sum_le_exp_of_nonneg hx0 (K + 1)
  refine ⟨?_, hup⟩
  have h1 : Real.exp (β * shiftedChar G R g) - wPoly G R β K g ≤
      Real.exp (4 * (β * shiftedChar G R g)) / 4 ^ (K + 1) := exp_sub_partial_le hx0 K
  have h2 : Real.exp (4 * (β * shiftedChar G R g)) / 4 ^ (K + 1) ≤ truncGap d β K := by
    unfold truncGap
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have h3 : (1 : ℝ) ≤ Real.exp (β * shiftedChar G R g) := Real.one_le_exp hx0
  have h4 : 0 ≤ truncGap d β K := truncGap_nonneg d β K
  nlinarith [mul_le_mul_of_nonneg_left h3 h4, h1, h2]

/-- For `β ≥ 0` the exact weight is between one and `exp (β (2 d + 1))`. -/
theorem shiftedP_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (p : Plane4)
    (g : G) :
    1 ≤ shiftedP G R β p g ∧ shiftedP G R β p g ≤ Real.exp (β * (2 * (d : ℝ) + 1)) := by
  change 1 ≤ Real.exp (β * shiftedChar G R g) ∧
    Real.exp (β * shiftedChar G R g) ≤ Real.exp (β * (2 * (d : ℝ) + 1))
  obtain ⟨hlow, hhigh⟩ := shiftedChar_bounds G R g
  exact ⟨Real.one_le_exp (mul_nonneg hβ (by linarith)),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhigh hβ)⟩

theorem continuous_shiftedP {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (p : Plane4) :
    Continuous (shiftedP G R β p) := by
  change Continuous fun g : G ↦ Real.exp (β * ((d : ℝ) + 1 + charPlaq G R g))
  exact Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.add (continuous_charPlaq G R)))

/-- The exact weight of the truncations is Wilson's weight times a constant. -/
theorem shiftedP_eq_mul_wilsonP {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) :
    shiftedP G R β =
      fun p g ↦ Real.exp (β * ((d : ℝ) + 1)) * wilsonP (charPlaq G R) β p g := by
  funext p g
  change Real.exp (β * ((d : ℝ) + 1 + charPlaq G R g)) =
    Real.exp (β * ((d : ℝ) + 1)) * Real.exp (β * charPlaq G R g)
  rw [← Real.exp_add]
  congr 1
  ring

end Weights

/-- A weight of the planes `w₁` between `θ w₂` and `w₂`, with `w₂` between one and `m`. -/
structure Sandwich {G : Type*} [TopologicalSpace G] (w₁ w₂ : Plane4 → G → ℝ) (θ m : ℝ) :
    Prop where
  cont₁ : ∀ p, Continuous (w₁ p)
  cont₂ : ∀ p, Continuous (w₂ p)
  theta_nonneg : 0 ≤ θ
  theta_le_one : θ ≤ 1
  one_le : ∀ p g, 1 ≤ w₂ p g
  le_ceil : ∀ p g, w₂ p g ≤ m
  lower : ∀ p g, θ * w₂ p g ≤ w₁ p g
  upper : ∀ p g, w₁ p g ≤ w₂ p g

theorem sandwich_nonneg {G : Type*} [TopologicalSpace G] {w₁ w₂ : Plane4 → G → ℝ}
    {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) (p : Plane4) (g : G) : 0 ≤ w₂ p g :=
  le_trans zero_le_one (h.one_le p g)

/-- The truncated weight and the exact weight, for `β ≥ 0` and a gap at most one. -/
theorem sandwich_polyP_shiftedP {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (hgap : truncGap d β K ≤ 1) :
    Sandwich (polyP G R β K) (shiftedP G R β) (1 - truncGap d β K)
      (Real.exp (β * (2 * (d : ℝ) + 1))) where
  cont₁ := fun _ ↦ continuous_wPoly G R β K
  cont₂ := continuous_shiftedP G R β
  theta_nonneg := sub_nonneg.mpr hgap
  theta_le_one := by linarith [truncGap_nonneg d β K]
  one_le := fun p g ↦ (shiftedP_bounds G R hβ p g).1
  le_ceil := fun p g ↦ (shiftedP_bounds G R hβ p g).2
  lower := fun p g ↦ (polyP_sandwich G R hβ K p g).1
  upper := fun p g ↦ (polyP_sandwich G R hβ K p g).2

/-- The exact weight against itself. -/
theorem sandwich_shiftedP_self {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) :
    Sandwich (shiftedP G R β) (shiftedP G R β) 1 (Real.exp (β * (2 * (d : ℝ) + 1))) where
  cont₁ := continuous_shiftedP G R β
  cont₂ := continuous_shiftedP G R β
  theta_nonneg := zero_le_one
  theta_le_one := le_rfl
  one_le := fun p g ↦ (shiftedP_bounds G R hβ p g).1
  le_ceil := fun p g ↦ (shiftedP_bounds G R hβ p g).2
  lower := fun p g ↦ (one_mul (shiftedP G R β p g)).le
  upper := fun _ _ ↦ le_rfl

/-! ## Section 4. The layer, the kernel and the forms of a weight of the planes -/

section Defs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The square root of the weight of a slice. -/
def halfOf {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) (V : Link3D M → G) : ℝ :=
  Real.sqrt (spatW G w V)

/-- The layer between two slices: the mean over the time-like links of the product of the
weights of the time-like plaquettes. -/
def layerOf (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ)
    (V W : Link3D M → G) : ℝ :=
  ∫ τ, tempW G w τ V W ∂(siteHaar3D G M)

/-- The kernel of the transfer operator of the slice. -/
def kernelOf (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ)
    (V W : Link3D M → G) : ℝ :=
  halfOf G w V * halfOf G w W * layerOf G M w V W

/-- The form of the transfer operator of the slice at a function: `∫∫ f(x) T(x, z) f(z)`. -/
def kernelForm (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ)
    (f : (Link3D M → G) → ℝ) : ℝ :=
  ∫ V, f V * ∫ W, kernelOf G M w V W * f W ∂(sliceHaar3D G M) ∂(sliceHaar3D G M)

/-- The trace of the transfer operator of the slice: `∫ T(x, x)`. -/
def kernelTrace (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  ∫ V, kernelOf G M w V V ∂(sliceHaar3D G M)

/-- The total of the slice: the integral of the weight of the slice, `∫ h²`. -/
def halfTotal (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  ∫ V, halfOf G w V * halfOf G w V ∂(sliceHaar3D G M)

/-- The bound of the excited trace at the time two for the exact transfer operator of the slice
with the trial wave `h`: `ρ (τ - t / q) (q / t)²`, with `τ` the trace, `t` the form at `h` and
`q` the total of the slice. -/
def exactTopTraceBound (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ)
    (ρ : ℝ) : ℝ :=
  ρ * (kernelTrace G M w - kernelForm G M w (halfOf G w) / halfTotal G M w) *
    (halfTotal G M w / kernelForm G M w (halfOf G w)) ^ 2

/-- The bound `ρ` of the layer on the continuous functions orthogonal to the square root of the
weight of the slice. -/
def LayerBound (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) (ρ : ℝ) : Prop :=
  ∀ f : (Link3D M → G) → ℝ, Continuous f →
    ∫ V, f V * halfOf G w V ∂(sliceHaar3D G M) = 0 →
      kernelForm G M w f ≤ ρ * ∫ V, f V * f V ∂(sliceHaar3D G M)

end Defs

/-- The factor of the square root of the weight of the slice at the truncation `K`. -/
def halfFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M)

/-- The factor of the layer at the truncation `K`. -/
def layerFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  (1 - truncGap d β K) ^ Fintype.card (Link3D M)

/-- The factor of the kernel at the truncation `K`. -/
def kernelFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  halfFactor M d β K * halfFactor M d β K * layerFactor M d β K

/-- The factor of the form of the kernel at the square root of the weight, at the truncation
`K`. -/
def formFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  halfFactor M d β K * kernelFactor M d β K * halfFactor M d β K

/-- A ceiling of the exact kernel of the slice. -/
def kernelCeil (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) : ℝ :=
  Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Plaquette3D M) *
    Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Link3D M)

/-- The bound of the layer at the truncation `K` carried from the exact bound `ρ`, with `r` the
exact Rayleigh quotient at the square root of the weight and `s > 0` free. -/
def carriedTop (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ)
    (ρ r s : ℝ) : ℝ :=
  (1 + s) * (ρ + (1 - kernelFactor M d β K) * kernelCeil M d β) +
    (1 + s⁻¹) * (1 - halfFactor M d β K) ^ 2 * r

/-! ## Section 5. Two weights of the planes, factor by factor -/

section Compare

variable {G : Type*} [Group G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "nP" => Fintype.card (Plaquette3D M)
local notation "nL" => Fintype.card (Link3D M)

theorem tempW_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h2 : ∀ p g, 0 ≤ w₂ p g) (hl : ∀ p g, θ * w₂ p g ≤ w₁ p g)
    (hu : ∀ p g, w₁ p g ≤ w₂ p g) (τ : Site3D M → G) (V W : Link3D M → G) :
    θ ^ nL * tempW G w₂ τ V W ≤ tempW G w₁ τ V W ∧
      tempW G w₁ τ V W ≤ tempW G w₂ τ V W := by
  unfold tempW
  exact prod_sandwich hθ (fun _ ↦ h2 _ _) (fun _ ↦ hl _ _) (fun _ ↦ hu _ _)

theorem spatW_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h2 : ∀ p g, 0 ≤ w₂ p g) (hl : ∀ p g, θ * w₂ p g ≤ w₁ p g)
    (hu : ∀ p g, w₁ p g ≤ w₂ p g) (V : Link3D M → G) :
    θ ^ nP * spatW G w₂ V ≤ spatW G w₁ V ∧ spatW G w₁ V ≤ spatW G w₂ V := by
  unfold spatW
  exact prod_sandwich hθ (fun _ ↦ h2 _ _) (fun _ ↦ hl _ _) (fun _ ↦ hu _ _)

theorem tempW_bounds {w : Plane4 → G → ℝ} {m : ℝ} (h1 : ∀ p g, 1 ≤ w p g)
    (hm : ∀ p g, w p g ≤ m) (τ : Site3D M → G) (V W : Link3D M → G) :
    1 ≤ tempW G w τ V W ∧ tempW G w τ V W ≤ m ^ nL := by
  unfold tempW
  exact prod_bounds (fun _ ↦ h1 _ _) (fun _ ↦ hm _ _)

theorem spatW_bounds {w : Plane4 → G → ℝ} {m : ℝ} (h1 : ∀ p g, 1 ≤ w p g)
    (hm : ∀ p g, w p g ≤ m) (V : Link3D M → G) :
    1 ≤ spatW G w V ∧ spatW G w V ≤ m ^ nP := by
  unfold spatW
  exact prod_bounds (fun _ ↦ h1 _ _) (fun _ ↦ hm _ _)

theorem tempW_scale (c : ℝ) (w : Plane4 → G → ℝ) (τ : Site3D M → G) (V W : Link3D M → G) :
    tempW G (fun p g ↦ c * w p g) τ V W = c ^ nL * tempW G w τ V W := by
  simp only [tempW, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem spatW_scale (c : ℝ) (w : Plane4 → G → ℝ) (V : Link3D M → G) :
    spatW G (fun p g ↦ c * w p g) V = c ^ nP * spatW G w V := by
  simp only [spatW, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem halfOf_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h2 : ∀ p g, 0 ≤ w₂ p g) (hl : ∀ p g, θ * w₂ p g ≤ w₁ p g)
    (hu : ∀ p g, w₁ p g ≤ w₂ p g) (V : Link3D M → G) :
    θ ^ nP * halfOf G w₂ V ≤ halfOf G w₁ V ∧ halfOf G w₁ V ≤ halfOf G w₂ V := by
  obtain ⟨hl', hu'⟩ := spatW_sandwich hθ0 h2 hl hu V
  have hb : 0 ≤ spatW G w₂ V := by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ h2 _ _
  exact sqrt_sandwich (pow_nonneg hθ0 _) (pow_le_one₀ hθ0 hθ1) hb hl' hu'

theorem halfOf_bounds {w : Plane4 → G → ℝ} {m : ℝ} (h1 : ∀ p g, 1 ≤ w p g)
    (hm : ∀ p g, w p g ≤ m) (V W : Link3D M → G) :
    1 ≤ halfOf G w V ∧ halfOf G w V * halfOf G w W ≤ m ^ nP := by
  have hV := spatW_bounds h1 hm V
  have hW := spatW_bounds h1 hm W
  have hm0 : (0 : ℝ) ≤ m ^ nP := le_trans zero_le_one (le_trans hV.1 hV.2)
  refine ⟨?_, ?_⟩
  · have h := Real.sqrt_le_sqrt hV.1
    rw [Real.sqrt_one] at h
    exact h
  · calc halfOf G w V * halfOf G w W
        ≤ Real.sqrt (m ^ nP) * Real.sqrt (m ^ nP) :=
          mul_le_mul (Real.sqrt_le_sqrt hV.2) (Real.sqrt_le_sqrt hW.2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = m ^ nP := Real.mul_self_sqrt hm0

theorem halfOf_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) (V : Link3D M → G) :
    halfOf G (fun p g ↦ c * w p g) V = Real.sqrt (c ^ nP) * halfOf G w V := by
  unfold halfOf
  rw [spatW_scale, Real.sqrt_mul (pow_nonneg hc _)]

end Compare

/-! ## Section 6. The layer and the kernel of two weights -/

section Layer

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "nP" => Fintype.card (Plaquette3D M)
local notation "nL" => Fintype.card (Link3D M)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_halfOf {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    Continuous (halfOf G w : (Link3D M → G) → ℝ) :=
  (continuous_spatW G hw).sqrt

theorem continuous_layerOf {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    Continuous fun q : (Link3D M → G) × (Link3D M → G) ↦ layerOf G M w q.1 q.2 :=
  continuous_integral_compact (siteHaar3D G M)
    (fun (q : (Link3D M → G) × (Link3D M → G)) (τ : Site3D M → G) ↦ tempW G w τ q.1 q.2)
    (continuous_tempW_comp G hw continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst))

theorem continuous_kernelOf {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    Continuous fun q : (Link3D M → G) × (Link3D M → G) ↦ kernelOf G M w q.1 q.2 :=
  (((continuous_halfOf G hw).comp continuous_fst).mul
    ((continuous_halfOf G hw).comp continuous_snd)).mul (continuous_layerOf G hw)

theorem continuous_kernelOf_left {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (V : Link3D M → G) : Continuous fun W : Link3D M → G ↦ kernelOf G M w V W :=
  (continuous_kernelOf G hw).comp (continuous_const.prodMk continuous_id)

theorem continuous_kernelOf_diag {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    Continuous fun V : Link3D M → G ↦ kernelOf G M w V V :=
  (continuous_kernelOf G hw).comp (continuous_id.prodMk continuous_id)

theorem continuous_kernel_integral {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    Continuous fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w V W * f W ∂(sliceHaar3D G M) :=
  continuous_integral_compact (sliceHaar3D G M)
    (fun V W : Link3D M → G ↦ kernelOf G M w V W * f W)
    ((continuous_kernelOf G hw).mul (hf.comp continuous_snd))

omit [T2Space G] [SecondCountableTopology G] in
/-- The layer of a class function does not see a gauge transformation of its first slice. -/
theorem layerOf_gauge_left {w : Plane4 → G → ℝ}
    (hconj : ∀ (p : Plane4) (a u : G), w p (a * u * a⁻¹) = w p u)
    (g : Site3D M → G) (V W : Link3D M → G) :
    layerOf G M w (gauge3D g V) W = layerOf G M w V W := by
  let _inst : Measure.IsMulLeftInvariant (siteHaar3D G M) := by
    unfold siteHaar3D; infer_instance
  unfold layerOf
  calc ∫ τ, tempW G w τ (gauge3D g V) W ∂(siteHaar3D G M)
      = ∫ τ, tempW G w (g * τ) (gauge3D g V) W ∂(siteHaar3D G M) :=
        (integral_mul_left_eq_self
          (fun τ : Site3D M → G ↦ tempW G w τ (gauge3D g V) W) g).symm
    _ = ∫ τ, tempW G w τ V W ∂(siteHaar3D G M) :=
        integral_congr_ae (Eventually.of_forall fun τ ↦ tempW_gauge_lower hconj τ g V W)

omit [T2Space G] in
theorem layerOf_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    (V W : Link3D M → G) :
    θ ^ nL * layerOf G M w₂ V W ≤ layerOf G M w₁ V W ∧
      layerOf G M w₁ V W ≤ layerOf G M w₂ V W := by
  have i₁ : Integrable (fun τ : Site3D M → G ↦ tempW G w₁ τ V W) (siteHaar3D G M) :=
    cInt _ (continuous_tempW_comp G h.cont₁ continuous_id continuous_const continuous_const)
  have i₂ : Integrable (fun τ : Site3D M → G ↦ tempW G w₂ τ V W) (siteHaar3D G M) :=
    cInt _ (continuous_tempW_comp G h.cont₂ continuous_id continuous_const continuous_const)
  unfold layerOf
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (i₂.const_mul _) i₁ fun τ ↦
      (tempW_sandwich h.theta_nonneg (sandwich_nonneg h) h.lower h.upper τ V W).1
  · exact integral_mono i₁ i₂ fun τ ↦
      (tempW_sandwich h.theta_nonneg (sandwich_nonneg h) h.lower h.upper τ V W).2

omit [T2Space G] in
theorem layerOf_bounds {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    (V W : Link3D M → G) :
    1 ≤ layerOf G M w₂ V W ∧ layerOf G M w₂ V W ≤ m ^ nL := by
  have i : Integrable (fun τ : Site3D M → G ↦ tempW G w₂ τ V W) (siteHaar3D G M) :=
    cInt _ (continuous_tempW_comp G h.cont₂ continuous_id continuous_const continuous_const)
  have hb := fun τ : Site3D M → G ↦ tempW_bounds h.one_le h.le_ceil τ V W
  unfold layerOf
  constructor
  · calc (1 : ℝ) = ∫ _τ : Site3D M → G, (1 : ℝ) ∂(siteHaar3D G M) := by simp
      _ ≤ _ := integral_mono (integrable_const 1) i fun τ ↦ (hb τ).1
  · calc ∫ τ, tempW G w₂ τ V W ∂(siteHaar3D G M)
        ≤ ∫ _τ : Site3D M → G, m ^ nL ∂(siteHaar3D G M) :=
          integral_mono i (integrable_const _) fun τ ↦ (hb τ).2
      _ = m ^ nL := by simp

omit [T2Space G] in
theorem kernelOf_bounds {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    (V W : Link3D M → G) :
    1 ≤ kernelOf G M w₂ V W ∧ kernelOf G M w₂ V W ≤ m ^ nP * m ^ nL := by
  have hV := halfOf_bounds h.one_le h.le_ceil V W
  have hW := halfOf_bounds h.one_le h.le_ceil W V
  have hL := layerOf_bounds G h V W
  unfold kernelOf
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hV.1 hW.1) hL.1
  · exact mul_le_mul hV.2 hL.2 (le_trans zero_le_one hL.1)
      (le_trans zero_le_one (le_trans (one_le_mul_of_one_le_of_one_le hV.1 hW.1) hV.2))

omit [T2Space G] in
theorem kernelOf_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    (V W : Link3D M → G) :
    θ ^ nP * θ ^ nP * θ ^ nL * kernelOf G M w₂ V W ≤ kernelOf G M w₁ V W ∧
      kernelOf G M w₁ V W ≤ kernelOf G M w₂ V W := by
  have hV := halfOf_sandwich h.theta_nonneg h.theta_le_one (sandwich_nonneg h) h.lower h.upper V
  have hW := halfOf_sandwich h.theta_nonneg h.theta_le_one (sandwich_nonneg h) h.lower h.upper W
  have hL := layerOf_sandwich G h V W
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have h2V : 0 ≤ halfOf G w₂ V := Real.sqrt_nonneg _
  have h2W : 0 ≤ halfOf G w₂ W := Real.sqrt_nonneg _
  have h1V : 0 ≤ halfOf G w₁ V := Real.sqrt_nonneg _
  have h1W : 0 ≤ halfOf G w₁ W := Real.sqrt_nonneg _
  have hL2 : 0 ≤ layerOf G M w₂ V W := le_trans zero_le_one (layerOf_bounds G h V W).1
  have hL1 : 0 ≤ layerOf G M w₁ V W := le_trans (mul_nonneg hlam0 hL2) hL.1
  unfold kernelOf
  constructor
  · calc θ ^ nP * θ ^ nP * θ ^ nL * (halfOf G w₂ V * halfOf G w₂ W * layerOf G M w₂ V W)
        = θ ^ nP * halfOf G w₂ V * (θ ^ nP * halfOf G w₂ W) *
            (θ ^ nL * layerOf G M w₂ V W) := by ring
      _ ≤ halfOf G w₁ V * halfOf G w₁ W * layerOf G M w₁ V W :=
          mul_le_mul (mul_le_mul hV.1 hW.1 (mul_nonneg hσ0 h2W) h1V) hL.1
            (mul_nonneg hlam0 hL2) (mul_nonneg h1V h1W)
  · exact mul_le_mul (mul_le_mul hV.2 hW.2 h1W h2V) hL.2 hL1 (mul_nonneg h2V h2W)

theorem kernelTrace_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    kernelTrace G M w₁ ≤ kernelTrace G M w₂ := by
  unfold kernelTrace
  exact integral_mono (cInt (sliceHaar3D G M) (continuous_kernelOf_diag G h.cont₁))
    (cInt (sliceHaar3D G M) (continuous_kernelOf_diag G h.cont₂)) fun V ↦
      (kernelOf_sandwich G h V V).2

omit [T2Space G] in
theorem halfTotal_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    halfTotal G M w₁ ≤ halfTotal G M w₂ := by
  have i₁ : Integrable (fun V : Link3D M → G ↦ halfOf G w₁ V * halfOf G w₁ V)
      (sliceHaar3D G M) :=
    cInt _ ((continuous_halfOf G h.cont₁).mul (continuous_halfOf G h.cont₁))
  have i₂ : Integrable (fun V : Link3D M → G ↦ halfOf G w₂ V * halfOf G w₂ V)
      (sliceHaar3D G M) :=
    cInt _ ((continuous_halfOf G h.cont₂).mul (continuous_halfOf G h.cont₂))
  unfold halfTotal
  refine integral_mono i₁ i₂ fun V ↦ ?_
  have hV := halfOf_sandwich h.theta_nonneg h.theta_le_one (sandwich_nonneg h) h.lower h.upper V
  exact mul_le_mul hV.2 hV.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

omit [T2Space G] in
theorem halfTotal_one_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    1 ≤ halfTotal G M w₂ := by
  have hpt : ∀ V : Link3D M → G, (1 : ℝ) ≤ halfOf G w₂ V * halfOf G w₂ V := fun V ↦
    one_le_mul_of_one_le_of_one_le (halfOf_bounds h.one_le h.le_ceil V V).1
      (halfOf_bounds h.one_le h.le_ceil V V).1
  have hI : Integrable (fun V : Link3D M → G ↦ halfOf G w₂ V * halfOf G w₂ V)
      (sliceHaar3D G M) :=
    cInt _ ((continuous_halfOf G h.cont₂).mul (continuous_halfOf G h.cont₂))
  unfold halfTotal
  calc (1 : ℝ) = ∫ _V : Link3D M → G, (1 : ℝ) ∂(sliceHaar3D G M) := by simp
    _ ≤ _ := integral_mono (integrable_const 1) hI hpt

theorem kernelForm_half_one_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ}
    (h : Sandwich w₁ w₂ θ m) : 1 ≤ kernelForm G M w₂ (halfOf G w₂) := by
  have ch : Continuous (halfOf G w₂ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₂
  have hh : ∀ V : Link3D M → G, (1 : ℝ) ≤ halfOf G w₂ V := fun V ↦
    (halfOf_bounds h.one_le h.le_ceil V V).1
  have hin : ∀ V : Link3D M → G,
      (1 : ℝ) ≤ ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂(sliceHaar3D G M) := by
    intro V
    have hI : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₂ V W * halfOf G w₂ W)
        (sliceHaar3D G M) := cInt _ ((continuous_kernelOf_left G h.cont₂ V).mul ch)
    calc (1 : ℝ) = ∫ _W : Link3D M → G, (1 : ℝ) ∂(sliceHaar3D G M) := by simp
      _ ≤ _ := integral_mono (integrable_const 1) hI fun W ↦
          one_le_mul_of_one_le_of_one_le (kernelOf_bounds G h V W).1 (hh W)
  have hI : Integrable (fun V : Link3D M → G ↦
      halfOf G w₂ V * ∫ W, kernelOf G M w₂ V W * halfOf G w₂ W ∂(sliceHaar3D G M))
      (sliceHaar3D G M) := cInt _ (ch.mul (continuous_kernel_integral G h.cont₂ ch))
  unfold kernelForm
  calc (1 : ℝ) = ∫ _V : Link3D M → G, (1 : ℝ) ∂(sliceHaar3D G M) := by simp
    _ ≤ _ := integral_mono (integrable_const 1) hI fun V ↦
        one_le_mul_of_one_le_of_one_le (hh V) (hin V)

/-- The form at the square root of the weight, from below. -/
theorem kernelForm_half_ge {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    θ ^ nP * (θ ^ nP * θ ^ nP * θ ^ nL) * θ ^ nP * kernelForm G M w₂ (halfOf G w₂) ≤
      kernelForm G M w₁ (halfOf G w₁) := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hκ0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL := mul_nonneg (mul_nonneg hσ0 hσ0) hlam0
  have hmono := kernel_form_mono (sliceHaar3D G M)
    (D₁ := fun V W : Link3D M → G ↦ θ ^ nP * θ ^ nP * θ ^ nL * kernelOf G M w₂ V W)
    (D₂ := kernelOf G M w₁)
    (f₁ := fun V : Link3D M → G ↦ θ ^ nP * halfOf G w₂ V) (f₂ := halfOf G w₁)
    (continuous_const.mul (continuous_kernelOf G h.cont₂)) (continuous_kernelOf G h.cont₁)
    (continuous_const.mul (continuous_halfOf G h.cont₂)) (continuous_halfOf G h.cont₁)
    (fun V W ↦ ⟨mul_nonneg hκ0 (le_trans zero_le_one (kernelOf_bounds G h V W).1),
      (kernelOf_sandwich G h V W).1⟩)
    (fun V ↦ ⟨mul_nonneg hσ0 (Real.sqrt_nonneg _),
      (halfOf_sandwich h.theta_nonneg h.theta_le_one (sandwich_nonneg h) h.lower h.upper V).1⟩)
  rw [kernel_form_smul] at hmono
  exact hmono

/-- The form of a function that is not negative grows with the weight. -/
theorem kernelForm_le_of_nonneg {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ}
    (h : Sandwich w₁ w₂ θ m) {f : (Link3D M → G) → ℝ} (hf : Continuous f)
    (hf0 : ∀ V, 0 ≤ f V) : kernelForm G M w₁ f ≤ kernelForm G M w₂ f := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hκ0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL := mul_nonneg (mul_nonneg hσ0 hσ0) hlam0
  exact kernel_form_mono (sliceHaar3D G M) (D₁ := kernelOf G M w₁) (D₂ := kernelOf G M w₂)
    (f₁ := f) (f₂ := f) (continuous_kernelOf G h.cont₁) (continuous_kernelOf G h.cont₂) hf hf
    (fun V W ↦ ⟨le_trans (mul_nonneg hκ0 (le_trans zero_le_one (kernelOf_bounds G h V W).1))
      (kernelOf_sandwich G h V W).1, (kernelOf_sandwich G h V W).2⟩)
    (fun V ↦ ⟨hf0 V, le_rfl⟩)

/-- The form of the smaller weight at any continuous function: at most the form of the larger
weight plus the ceiling of the difference of the kernels times the square mean. -/
theorem kernelForm_le_add {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    kernelForm G M w₁ f ≤ kernelForm G M w₂ f +
      (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL) *
        ∫ V, f V * f V ∂(sliceHaar3D G M) := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hσ1 : θ ^ nP ≤ 1 := pow_le_one₀ h.theta_nonneg h.theta_le_one
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hlam1 : θ ^ nL ≤ 1 := pow_le_one₀ h.theta_nonneg h.theta_le_one
  have hκ1 : θ ^ nP * θ ^ nP * θ ^ nL ≤ 1 := mul_mul_le_one hσ0 hσ1 hlam0 hlam1
  have hB0 : 0 ≤ m ^ nP * m ^ nL :=
    le_trans zero_le_one (le_trans (kernelOf_bounds G (M := M) h (fun _ ↦ 1) (fun _ ↦ 1)).1
      (kernelOf_bounds G (M := M) h (fun _ ↦ 1) (fun _ ↦ 1)).2)
  have habs : ∀ V W : Link3D M → G, |kernelOf G M w₁ V W - kernelOf G M w₂ V W| ≤
      (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL) := fun V W ↦
    abs_sub_le_of_sandwich hκ1 (kernelOf_sandwich G h V W).1 (kernelOf_sandwich G h V W).2
      (kernelOf_bounds G h V W).2 hB0
  have hsub := kernel_form_sub (sliceHaar3D G M) (D₁ := kernelOf G M w₁)
    (D₂ := kernelOf G M w₂) (continuous_kernelOf G h.cont₁) (continuous_kernelOf G h.cont₂) hf
  have hle := kernel_form_le (sliceHaar3D G M)
    (D := fun V W : Link3D M → G ↦ kernelOf G M w₁ V W - kernelOf G M w₂ V W)
    ((continuous_kernelOf G h.cont₁).sub (continuous_kernelOf G h.cont₂))
    (mul_nonneg (sub_nonneg.mpr hκ1) hB0) habs hf
  unfold kernelForm
  linarith

omit [T2Space G] in
/-- A function orthogonal to the square root of the smaller weight is nearly orthogonal to the
square root of the larger weight. -/
theorem inner_half_sq_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    {f : (Link3D M → G) → ℝ} (hf : Continuous f)
    (hf0 : ∫ V, f V * halfOf G w₁ V ∂(sliceHaar3D G M) = 0) :
    (∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2 ≤
      (1 - θ ^ nP) ^ 2 * halfTotal G M w₂ * ∫ V, f V * f V ∂(sliceHaar3D G M) := by
  have c₁ : Continuous (halfOf G w₁ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₁
  have c₂ : Continuous (halfOf G w₂ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₂
  have cg : Continuous fun V : Link3D M → G ↦ halfOf G w₂ V - halfOf G w₁ V := c₂.sub c₁
  have i₁ : Integrable (fun V : Link3D M → G ↦ f V * halfOf G w₁ V) (sliceHaar3D G M) :=
    cInt _ (hf.mul c₁)
  have i₂ : Integrable (fun V : Link3D M → G ↦ f V * halfOf G w₂ V) (sliceHaar3D G M) :=
    cInt _ (hf.mul c₂)
  have e : ∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M) =
      ∫ V, f V * (halfOf G w₂ V - halfOf G w₁ V) ∂(sliceHaar3D G M) := by
    calc ∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M)
        = (∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M)) -
            ∫ V, f V * halfOf G w₁ V ∂(sliceHaar3D G M) := by rw [hf0, sub_zero]
      _ = ∫ V, f V * halfOf G w₂ V - f V * halfOf G w₁ V ∂(sliceHaar3D G M) :=
          (integral_sub i₂ i₁).symm
      _ = ∫ V, f V * (halfOf G w₂ V - halfOf G w₁ V) ∂(sliceHaar3D G M) :=
          integral_congr_ae (Eventually.of_forall fun V ↦ by ring)
  have hcs := integral_mul_sq_le (sliceHaar3D G M) hf cg
  have hgg : ∫ V, (halfOf G w₂ V - halfOf G w₁ V) * (halfOf G w₂ V - halfOf G w₁ V)
      ∂(sliceHaar3D G M) ≤ (1 - θ ^ nP) ^ 2 * halfTotal G M w₂ := by
    have j₁ : Integrable (fun V : Link3D M → G ↦
        (halfOf G w₂ V - halfOf G w₁ V) * (halfOf G w₂ V - halfOf G w₁ V))
        (sliceHaar3D G M) := cInt _ (cg.mul cg)
    have j₂ : Integrable (fun V : Link3D M → G ↦
        (1 - θ ^ nP) ^ 2 * (halfOf G w₂ V * halfOf G w₂ V)) (sliceHaar3D G M) :=
      cInt _ (continuous_const.mul (c₂.mul c₂))
    unfold halfTotal
    rw [← integral_const_mul]
    refine integral_mono j₁ j₂ fun V ↦ ?_
    have hV := halfOf_sandwich h.theta_nonneg h.theta_le_one (sandwich_nonneg h) h.lower h.upper V
    have h0 : 0 ≤ halfOf G w₂ V - halfOf G w₁ V := sub_nonneg.mpr hV.2
    have h1 : halfOf G w₂ V - halfOf G w₁ V ≤ (1 - θ ^ nP) * halfOf G w₂ V := by
      linarith [hV.1]
    calc (halfOf G w₂ V - halfOf G w₁ V) * (halfOf G w₂ V - halfOf G w₁ V)
        ≤ (1 - θ ^ nP) * halfOf G w₂ V * ((1 - θ ^ nP) * halfOf G w₂ V) :=
          mul_self_le_mul_self h0 h1
      _ = (1 - θ ^ nP) ^ 2 * (halfOf G w₂ V * halfOf G w₂ V) := by ring
  rw [e]
  calc (∫ V, f V * (halfOf G w₂ V - halfOf G w₁ V) ∂(sliceHaar3D G M)) ^ 2
      ≤ (∫ V, f V * f V ∂(sliceHaar3D G M)) *
          ∫ V, (halfOf G w₂ V - halfOf G w₁ V) * (halfOf G w₂ V - halfOf G w₁ V)
            ∂(sliceHaar3D G M) := hcs
    _ ≤ (∫ V, f V * f V ∂(sliceHaar3D G M)) * ((1 - θ ^ nP) ^ 2 * halfTotal G M w₂) :=
        mul_le_mul_of_nonneg_left hgg (integral_nonneg fun V ↦ mul_self_nonneg _)
    _ = (1 - θ ^ nP) ^ 2 * halfTotal G M w₂ * ∫ V, f V * f V ∂(sliceHaar3D G M) := by ring

/-- **The layer bound of the smaller weight from the layer bound of the larger weight.** Let
`φ_i` be finitely many continuous functions of the slice whose kernel is the kernel of `w₁`,
and `ρ ≥ 0` with `LayerBound w₂ ρ`. For `s > 0` and every continuous `f` with `∫ f h₁ = 0`:
`∑ (∫ φ_i f)² ≤ ((1 + s) (ρ + (1 - κ) B) + (1 + 1 / s) (1 - σ)² R₂) ∫ f²`. -/
theorem sum_sq_le_of_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m)
    {ι : Type*} [Fintype ι] {φ : ι → (Link3D M → G) → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hQ : ∀ g : (Link3D M → G) → ℝ, Continuous g →
      ∑ i, (∫ V, φ i V * g V ∂(sliceHaar3D G M)) ^ 2 = kernelForm G M w₁ g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hE : LayerBound G M w₂ ρ) {s : ℝ} (hs : 0 < s)
    {f : (Link3D M → G) → ℝ} (hf : Continuous f)
    (hf0 : ∫ V, f V * halfOf G w₁ V ∂(sliceHaar3D G M) = 0) :
    ∑ i, (∫ V, φ i V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
      ((1 + s) * (ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) +
        (1 + s⁻¹) * (1 - θ ^ nP) ^ 2 *
          (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂)) *
        ∫ V, f V * f V ∂(sliceHaar3D G M) := by
  have ch₂ : Continuous (halfOf G w₂ : (Link3D M → G) → ℝ) := continuous_halfOf G h.cont₂
  have hq1 : 1 ≤ halfTotal G M w₂ := halfTotal_one_le G h
  have hq0 : 0 < halfTotal G M w₂ := lt_of_lt_of_le zero_lt_one hq1
  have ht1 : 1 ≤ kernelForm G M w₂ (halfOf G w₂) := kernelForm_half_one_le G h
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hσ1 : θ ^ nP ≤ 1 := pow_le_one₀ h.theta_nonneg h.theta_le_one
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hlam1 : θ ^ nL ≤ 1 := pow_le_one₀ h.theta_nonneg h.theta_le_one
  have hκ1 : θ ^ nP * θ ^ nP * θ ^ nL ≤ 1 := mul_mul_le_one hσ0 hσ1 hlam0 hlam1
  have hB0 : 0 ≤ m ^ nP * m ^ nL :=
    le_trans zero_le_one (le_trans (kernelOf_bounds G (M := M) h (fun _ ↦ 1) (fun _ ↦ 1)).1
      (kernelOf_bounds G (M := M) h (fun _ ↦ 1) (fun _ ↦ 1)).2)
  -- the part of `f` along the square root of the larger weight
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * halfTotal G M w₂ =
      ∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M) := ⟨_, div_mul_cancel₀ _ hq0.ne'⟩
  obtain ⟨f', hf'⟩ : ∃ f' : (Link3D M → G) → ℝ, ∀ V, f' V = f V - a * halfOf G w₂ V :=
    ⟨_, fun _ ↦ rfl⟩
  have cf' : Continuous f' := by
    have e : f' = fun V ↦ f V - a * halfOf G w₂ V := funext hf'
    rw [e]
    exact hf.sub (continuous_const.mul ch₂)
  have hsq' : ∫ V, f' V * f' V ∂(sliceHaar3D G M) =
      (∫ V, f V * f V ∂(sliceHaar3D G M)) - a * a * halfTotal G M w₂ := by
    have h1 := integral_sub_mul_sq (sliceHaar3D G M) hf ch₂ a
    simp only [← hf'] at h1
    rw [h1, ← ha]
    unfold halfTotal
    ring
  have hsq'le : ∫ V, f' V * f' V ∂(sliceHaar3D G M) ≤
      ∫ V, f V * f V ∂(sliceHaar3D G M) := by
    rw [hsq']
    linarith [mul_nonneg (mul_self_nonneg a) hq0.le]
  have horth : ∫ V, f' V * halfOf G w₂ V ∂(sliceHaar3D G M) = 0 := by
    have i1 : Integrable (fun V : Link3D M → G ↦ f V * halfOf G w₂ V) (sliceHaar3D G M) :=
      cInt _ (hf.mul ch₂)
    have i2 : Integrable (fun V : Link3D M → G ↦ a * (halfOf G w₂ V * halfOf G w₂ V))
        (sliceHaar3D G M) := cInt _ (continuous_const.mul (ch₂.mul ch₂))
    calc ∫ V, f' V * halfOf G w₂ V ∂(sliceHaar3D G M)
        = ∫ V, f V * halfOf G w₂ V - a * (halfOf G w₂ V * halfOf G w₂ V)
            ∂(sliceHaar3D G M) := by
          refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
          change f' V * halfOf G w₂ V =
            f V * halfOf G w₂ V - a * (halfOf G w₂ V * halfOf G w₂ V)
          rw [hf' V]
          ring
      _ = (∫ V, f V * halfOf G w₂ V ∂(sliceHaar3D G M)) - a * halfTotal G M w₂ := by
          unfold halfTotal
          rw [integral_sub i1 i2, integral_const_mul]
      _ = 0 := by rw [ha, sub_self]
  have ha2 : a * a * halfTotal G M w₂ ≤
      (1 - θ ^ nP) ^ 2 * ∫ V, f V * f V ∂(sliceHaar3D G M) := by
    have h1 := inner_half_sq_le G h hf hf0
    rw [← ha] at h1
    have h2 : a * a * halfTotal G M w₂ * halfTotal G M w₂ ≤
        (1 - θ ^ nP) ^ 2 * (∫ V, f V * f V ∂(sliceHaar3D G M)) * halfTotal G M w₂ := by
      calc a * a * halfTotal G M w₂ * halfTotal G M w₂
          = (a * halfTotal G M w₂) ^ 2 := by ring
        _ ≤ (1 - θ ^ nP) ^ 2 * halfTotal G M w₂ * ∫ V, f V * f V ∂(sliceHaar3D G M) := h1
        _ = (1 - θ ^ nP) ^ 2 * (∫ V, f V * f V ∂(sliceHaar3D G M)) *
              halfTotal G M w₂ := by ring
    exact le_of_mul_le_mul_right h2 hq0
  -- the integrals against the functions `φ_i`
  have hdec : ∀ i, ∫ V, φ i V * f V ∂(sliceHaar3D G M) =
      (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) +
        a * ∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M) := by
    intro i
    have i1 : Integrable (fun V : Link3D M → G ↦ φ i V * f' V) (sliceHaar3D G M) :=
      cInt _ ((hφ i).mul cf')
    have i2 : Integrable (fun V : Link3D M → G ↦ a * (φ i V * halfOf G w₂ V))
        (sliceHaar3D G M) := cInt _ (continuous_const.mul ((hφ i).mul ch₂))
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    change φ i V * f V = φ i V * f' V + a * (φ i V * halfOf G w₂ V)
    rw [hf' V]
    ring
  have hstep : ∑ i, (∫ V, φ i V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
      (1 + s) * ∑ i, (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
        (1 + s⁻¹) *
          (a * a * ∑ i, (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2) := by
    calc ∑ i, (∫ V, φ i V * f V ∂(sliceHaar3D G M)) ^ 2
        ≤ ∑ i, ((1 + s) * (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
            (1 + s⁻¹) *
              (a * a * (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hdec i]
          calc ((∫ V, φ i V * f' V ∂(sliceHaar3D G M)) +
                a * ∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2
              ≤ (1 + s) * (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
                (1 + s⁻¹) * (a * ∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2 :=
                sq_add_le hs
            _ = (1 + s) * (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
                (1 + s⁻¹) *
                  (a * a * (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2) := by
                ring
      _ = (1 + s) * ∑ i, (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
            (1 + s⁻¹) *
              (a * a * ∑ i, (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hu : ∑ i, (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 ≤
      (ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) *
        ∫ V, f V * f V ∂(sliceHaar3D G M) := by
    rw [hQ f' cf']
    have h1 := kernelForm_le_add G h cf'
    have h2 := hE f' cf' horth
    have hc0 : 0 ≤ ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL) :=
      add_nonneg hρ0 (mul_nonneg (sub_nonneg.mpr hκ1) hB0)
    calc kernelForm G M w₁ f'
        ≤ kernelForm G M w₂ f' + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL) *
            ∫ V, f' V * f' V ∂(sliceHaar3D G M) := h1
      _ ≤ ρ * (∫ V, f' V * f' V ∂(sliceHaar3D G M)) +
            (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL) *
              ∫ V, f' V * f' V ∂(sliceHaar3D G M) := by linarith
      _ = (ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) *
            ∫ V, f' V * f' V ∂(sliceHaar3D G M) := by ring
      _ ≤ (ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) *
            ∫ V, f V * f V ∂(sliceHaar3D G M) := mul_le_mul_of_nonneg_left hsq'le hc0
  have hv : a * a * ∑ i, (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2 ≤
      (1 - θ ^ nP) ^ 2 * (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) *
        ∫ V, f V * f V ∂(sliceHaar3D G M) := by
    rw [hQ _ ch₂]
    have h1 : kernelForm G M w₁ (halfOf G w₂) ≤ kernelForm G M w₂ (halfOf G w₂) :=
      kernelForm_le_of_nonneg G h ch₂ fun V ↦ Real.sqrt_nonneg _
    have hr0 : 0 ≤ kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂ :=
      div_nonneg (le_trans zero_le_one ht1) hq0.le
    have e : halfTotal G M w₂ * (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) =
        kernelForm G M w₂ (halfOf G w₂) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne']
    calc a * a * kernelForm G M w₁ (halfOf G w₂)
        ≤ a * a * kernelForm G M w₂ (halfOf G w₂) :=
          mul_le_mul_of_nonneg_left h1 (mul_self_nonneg a)
      _ = a * a * (halfTotal G M w₂ *
            (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂)) := by rw [e]
      _ = a * a * halfTotal G M w₂ *
            (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) := by ring
      _ ≤ (1 - θ ^ nP) ^ 2 * (∫ V, f V * f V ∂(sliceHaar3D G M)) *
            (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) :=
          mul_le_mul_of_nonneg_right ha2 hr0
      _ = (1 - θ ^ nP) ^ 2 * (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) *
            ∫ V, f V * f V ∂(sliceHaar3D G M) := by ring
  have h1s : 0 ≤ 1 + s := by linarith
  have h1s' : 0 ≤ 1 + s⁻¹ := by
    have h := inv_pos.mpr hs
    linarith
  calc ∑ i, (∫ V, φ i V * f V ∂(sliceHaar3D G M)) ^ 2
      ≤ (1 + s) * ∑ i, (∫ V, φ i V * f' V ∂(sliceHaar3D G M)) ^ 2 +
        (1 + s⁻¹) *
          (a * a * ∑ i, (∫ V, φ i V * halfOf G w₂ V ∂(sliceHaar3D G M)) ^ 2) := hstep
    _ ≤ (1 + s) * ((ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) *
          ∫ V, f V * f V ∂(sliceHaar3D G M)) +
        (1 + s⁻¹) * ((1 - θ ^ nP) ^ 2 *
          (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂) *
            ∫ V, f V * f V ∂(sliceHaar3D G M)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu h1s) (mul_le_mul_of_nonneg_left hv h1s')
    _ = ((1 + s) * (ρ + (1 - θ ^ nP * θ ^ nP * θ ^ nL) * (m ^ nP * m ^ nL)) +
          (1 + s⁻¹) * (1 - θ ^ nP) ^ 2 *
            (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂)) *
          ∫ V, f V * f V ∂(sliceHaar3D G M) := by ring

/-- **The bound of the excited trace of the smaller weight from the totals of the larger
weight.** -/
theorem exactTopTraceBound_le_of_sandwich {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ}
    (h : Sandwich w₁ w₂ θ m) (hθ : 0 < θ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hq₁ : 0 < halfTotal G M w₁)
    (h0 : 0 ≤ ρ * (kernelTrace G M w₁ -
      kernelForm G M w₁ (halfOf G w₁) / halfTotal G M w₁)) :
    exactTopTraceBound G M w₁ ρ ≤
      ρ * (kernelTrace G M w₂ - θ ^ nP * (θ ^ nP * θ ^ nP * θ ^ nL) * θ ^ nP *
          (kernelForm G M w₂ (halfOf G w₂) / halfTotal G M w₂)) *
        (halfTotal G M w₂ / (θ ^ nP * (θ ^ nP * θ ^ nP * θ ^ nL) * θ ^ nP *
          kernelForm G M w₂ (halfOf G w₂))) ^ 2 := by
  have hσ : 0 < θ ^ nP := pow_pos hθ _
  have hlam : 0 < θ ^ nL := pow_pos hθ _
  have hϑ : 0 < θ ^ nP * (θ ^ nP * θ ^ nP * θ ^ nL) * θ ^ nP :=
    mul_pos (mul_pos hσ (mul_pos (mul_pos hσ hσ) hlam)) hσ
  exact topTrace_compare hρ0 (kernelTrace_le G h) hq₁ (halfTotal_le G h) hϑ
    (lt_of_lt_of_le zero_lt_one (kernelForm_half_one_le G h)) (kernelForm_half_ge G h) h0

/-! ### A constant factor of the weight -/

omit [T2Space G] [SecondCountableTopology G] in
theorem layerOf_scale (c : ℝ) (w : Plane4 → G → ℝ) (V W : Link3D M → G) :
    layerOf G M (fun p g ↦ c * w p g) V W = c ^ nL * layerOf G M w V W := by
  unfold layerOf
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun τ ↦ tempW_scale c w τ V W)

omit [T2Space G] [SecondCountableTopology G] in
theorem kernelOf_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) (V W : Link3D M → G) :
    kernelOf G M (fun p g ↦ c * w p g) V W = c ^ nP * c ^ nL * kernelOf G M w V W := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc _)
  unfold kernelOf
  rw [halfOf_scale hc w V, halfOf_scale hc w W, layerOf_scale]
  calc Real.sqrt (c ^ nP) * halfOf G w V * (Real.sqrt (c ^ nP) * halfOf G w W) *
        (c ^ nL * layerOf G M w V W)
      = Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) * c ^ nL *
          (halfOf G w V * halfOf G w W * layerOf G M w V W) := by ring
    _ = c ^ nP * c ^ nL * (halfOf G w V * halfOf G w W * layerOf G M w V W) := by rw [hs]

omit [T2Space G] [SecondCountableTopology G] in
theorem kernelForm_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ)
    (f : (Link3D M → G) → ℝ) :
    kernelForm G M (fun p g ↦ c * w p g) f = c ^ nP * c ^ nL * kernelForm G M w f := by
  have h := kernel_form_smul (sliceHaar3D G M) 1 (c ^ nP * c ^ nL) (kernelOf G M w) f
  simp only [one_mul, mul_one] at h
  unfold kernelForm
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  change f V * ∫ W, kernelOf G M (fun p g ↦ c * w p g) V W * f W ∂(sliceHaar3D G M) =
    f V * ∫ W, c ^ nP * c ^ nL * kernelOf G M w V W * f W ∂(sliceHaar3D G M)
  simp only [kernelOf_scale G hc]

omit [T2Space G] [SecondCountableTopology G] in
theorem kernelForm_smul (a : ℝ) (w : Plane4 → G → ℝ) (f : (Link3D M → G) → ℝ) :
    kernelForm G M w (fun V ↦ a * f V) = a * a * kernelForm G M w f := by
  have h := kernel_form_smul (sliceHaar3D G M) a 1 (kernelOf G M w) f
  simp only [one_mul, mul_one] at h
  exact h

omit [T2Space G] [SecondCountableTopology G] in
theorem kernelTrace_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) :
    kernelTrace G M (fun p g ↦ c * w p g) = c ^ nP * c ^ nL * kernelTrace G M w := by
  unfold kernelTrace
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun V ↦ kernelOf_scale G hc w V V)

omit [T2Space G] [SecondCountableTopology G] in
theorem halfTotal_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) :
    halfTotal G M (fun p g ↦ c * w p g) = c ^ nP * halfTotal G M w := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc _)
  unfold halfTotal
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  change halfOf G (fun p g ↦ c * w p g) V * halfOf G (fun p g ↦ c * w p g) V =
    c ^ nP * (halfOf G w V * halfOf G w V)
  calc halfOf G (fun p g ↦ c * w p g) V * halfOf G (fun p g ↦ c * w p g) V
      = Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) * (halfOf G w V * halfOf G w V) := by
        rw [halfOf_scale hc w V]
        ring
    _ = c ^ nP * (halfOf G w V * halfOf G w V) := by rw [hs]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The layer bound does not see a constant factor of the weight.** -/
theorem layerBound_scale {c : ℝ} (hc : 0 < c) {w : Plane4 → G → ℝ} {ρ : ℝ}
    (h : LayerBound G M w ρ) :
    LayerBound G M (fun p g ↦ c * w p g) (c ^ nP * c ^ nL * ρ) := by
  intro f hf hf0
  have hs0 : 0 < Real.sqrt (c ^ nP) := Real.sqrt_pos.mpr (pow_pos hc _)
  have e : ∫ V, f V * halfOf G (fun p g ↦ c * w p g) V ∂(sliceHaar3D G M) =
      Real.sqrt (c ^ nP) * ∫ V, f V * halfOf G w V ∂(sliceHaar3D G M) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    change f V * halfOf G (fun p g ↦ c * w p g) V =
      Real.sqrt (c ^ nP) * (f V * halfOf G w V)
    rw [halfOf_scale hc.le w V]
    ring
  rw [e] at hf0
  have hf0' : ∫ V, f V * halfOf G w V ∂(sliceHaar3D G M) = 0 := by
    rcases mul_eq_zero.mp hf0 with h0 | h0
    · exact absurd h0 hs0.ne'
    · exact h0
  have h1 := h f hf hf0'
  calc kernelForm G M (fun p g ↦ c * w p g) f
      = c ^ nP * c ^ nL * kernelForm G M w f := kernelForm_scale G hc.le w f
    _ ≤ c ^ nP * c ^ nL * (ρ * ∫ V, f V * f V ∂(sliceHaar3D G M)) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg hc.le _))
    _ = c ^ nP * c ^ nL * ρ * ∫ V, f V * f V ∂(sliceHaar3D G M) := by ring

omit [T2Space G] [SecondCountableTopology G] in
/-- **The bound of the excited trace does not see a constant factor of the weight.** -/
theorem exactTopTraceBound_scale {c : ℝ} (hc : 0 < c) (w : Plane4 → G → ℝ) (ρ : ℝ) :
    exactTopTraceBound G M (fun p g ↦ c * w p g) (c ^ nP * c ^ nL * ρ) =
      exactTopTraceBound G M w ρ := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc.le _)
  have hh : halfOf G (fun p g ↦ c * w p g) =
      fun V : Link3D M → G ↦ Real.sqrt (c ^ nP) * halfOf G w V :=
    funext fun V ↦ halfOf_scale hc.le w V
  have e : kernelForm G M (fun p g ↦ c * w p g) (halfOf G (fun p g ↦ c * w p g)) =
      c ^ nP * c ^ nL * (c ^ nP * kernelForm G M w (halfOf G w)) := by
    rw [hh, kernelForm_scale G hc.le, kernelForm_smul, hs]
  unfold exactTopTraceBound
  rw [e, kernelTrace_scale G hc.le, halfTotal_scale G hc.le]
  exact scale_invariant (mul_pos (pow_pos hc _) (pow_pos hc _)) (pow_pos hc _)

end Layer

/-! ## Section 7. The Gram slice of a truncation and the bridge -/

section Truncated

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **The kernel of the features of a truncation is the kernel of the truncated weight**:
`∑_Γ φ_Γ(x) φ_Γ(z) = h_K(x) h_K(z) L_K(x, z)`. -/
theorem sum_avgSliceFeat_mul {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (V W : Link3D M → G) :
    ∑ Θ : SliceMode M d K, avgSliceFeat G R β Θ V * avgSliceFeat G R β Θ W =
      kernelOf G M (polyP G R β K) V W := by
  have hmix : ∀ A Z : Link3D M → G,
      ∑ Θ : SliceMode M d K, avgSliceFeat G R β Θ A * rawSliceFeat G R β Θ Z =
        halfSpat3D G R β K A * halfSpat3D G R β K Z *
          layerOf G M (polyP G R β K) Z A := by
    intro A Z
    rw [sum_avg_mul_raw_eq_integral]
    unfold layerOf
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change ∑ Θ : SliceMode M d K,
        rawSliceFeat G R β Θ (gauge3D g A) * rawSliceFeat G R β Θ Z =
      halfSpat3D G R β K A * halfSpat3D G R β K Z * tempW G (polyP G R β K) g Z A
    rw [sum_rawSliceFeat_mul G R hβ, halfSpat3D_gauge3D]
    rfl
  have hconj : ∀ (p : Plane4) (a u : G),
      polyP G R β K p (a * u * a⁻¹) = polyP G R β K p u := fun _ a u ↦
    wPoly_conj G R β K a u
  have hint : ∀ Θ : SliceMode M d K, Integrable (fun g : Site3D M → G ↦
      avgSliceFeat G R β Θ W * rawSliceFeat G R β Θ (gauge3D g V)) (siteHaar3D G M) :=
    fun Θ ↦ cInt _ (continuous_const.mul ((continuous_rawSliceFeat G R β Θ).comp
      ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const))))
  calc ∑ Θ : SliceMode M d K, avgSliceFeat G R β Θ V * avgSliceFeat G R β Θ W
      = ∑ Θ : SliceMode M d K, ∫ g, avgSliceFeat G R β Θ W *
          rawSliceFeat G R β Θ (gauge3D g V) ∂(siteHaar3D G M) := by
        refine Finset.sum_congr rfl fun Θ _ ↦ ?_
        rw [integral_const_mul, mul_comm (avgSliceFeat G R β Θ V)]
        rfl
    _ = ∫ g, ∑ Θ : SliceMode M d K, avgSliceFeat G R β Θ W *
          rawSliceFeat G R β Θ (gauge3D g V) ∂(siteHaar3D G M) :=
        (integral_finsetSum _ fun Θ _ ↦ hint Θ).symm
    _ = ∫ _g : Site3D M → G, kernelOf G M (polyP G R β K) V W ∂(siteHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        change ∑ Θ : SliceMode M d K, avgSliceFeat G R β Θ W *
            rawSliceFeat G R β Θ (gauge3D g V) =
          halfSpat3D G R β K V * halfSpat3D G R β K W * layerOf G M (polyP G R β K) V W
        rw [hmix W (gauge3D g V), halfSpat3D_gauge3D, layerOf_gauge_left G hconj g V W]
        ring
    _ = kernelOf G M (polyP G R β K) V W := by simp

omit [T2Space G] in
/-- The sum of the squares of the integrals of a continuous function against the features of a
truncation is the form of the kernel of the truncated weight. -/
theorem sum_sq_avgSliceFeat_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) {f : (Link3D M → G) → ℝ}
    (hf : Continuous f) :
    ∑ Γ : SliceMode M d K, (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 =
      kernelForm G M (polyP G R β K) f := by
  rw [sum_sq_integral_eq (sliceHaar3D G M) (fun Γ ↦ continuous_avgSliceFeat G R β Γ) hf]
  simp only [sum_avgSliceFeat_mul G R hβ M]
  rfl

/-- The truncated partition function of the time one over the slice is the trace of the kernel
of the truncated weight. -/
theorem polyPartition4D_one_eq_kernelTrace {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    polyPartition4D G R β K (cons4 1 M) = kernelTrace G M (polyP G R β K) := by
  have hi : ∀ Γ : SliceMode M d K, Integrable (fun V : Link3D M → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Γ V) (sliceHaar3D G M) := fun Γ ↦
    cInt _ ((continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Γ))
  calc polyPartition4D G R β K (cons4 1 M)
      = (gramSlice G M R β (K := K)).trace :=
        (trace_gramSlice_eq_polyPartition4D G R hβ M K).symm
    _ = ∑ Γ : SliceMode M d K, ∫ V, avgSliceFeat G R β Γ V * avgSliceFeat G R β Γ V
          ∂(sliceHaar3D G M) := rfl
    _ = ∫ V, ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V * avgSliceFeat G R β Γ V
          ∂(sliceHaar3D G M) := (integral_finsetSum _ fun Γ _ ↦ hi Γ).symm
    _ = kernelTrace G M (polyP G R β K) := by
        unfold kernelTrace
        simp only [sum_avgSliceFeat_mul G R hβ M]

/-- The form of the Gram slice at the zero mode is the total of the slice of the truncated
weight. -/
theorem zeroModeVec_form_eq_halfTotal {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    zeroModeVec M d K ⬝ᵥ gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K =
      halfTotal G M (polyP G R β K) := by
  rw [dotProduct_gramSlice_mulVec]
  simp only [liftWave_zeroModeVec]
  rfl

omit [T2Space G] in
/-- The square of the image of the zero mode under the Gram slice is the form of the kernel of
the truncated weight at the square root of the weight of the slice. -/
theorem zeroModeVec_image_sq_eq_kernelForm {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) ⬝ᵥ
        (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) =
      kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K)) := by
  have h := sum_sq_avgSliceFeat_eq G R hβ M K (continuous_halfSpat3D G R β K)
  calc (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) ⬝ᵥ
        (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K)
      = ∑ Γ : SliceMode M d K,
          (∫ V, avgSliceFeat G R β Γ V * halfSpat3D G R β K V ∂(sliceHaar3D G M)) ^ 2 := by
        simp only [dotProduct, gramSlice_mulVec_zeroModeVec, sq]
    _ = kernelForm G M (polyP G R β K) (halfOf G (polyP G R β K)) := h

/-- **The layer bound at one truncation from the exact layer bound.** For `β ≥ 0`, a truncation
with gap at most one, `ρ ≥ 0` with `LayerBound S ρ` for the exact weight `S`, and `s > 0`: every
continuous `f` of the slice with `∫ f h_K = 0` has `∑_Γ (∫ φ_Γ f)² ≤ carriedTop · ∫ f²`. -/
theorem layer_bound_of_exact {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (hgap : truncGap d β K ≤ 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hE : LayerBound G M (shiftedP G R β) ρ) {s : ℝ} (hs : 0 < s)
    {f : (Link3D M → G) → ℝ} (hf : Continuous f)
    (hf0 : ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0) :
    ∑ Γ : SliceMode M d K, (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
      carriedTop M d β K ρ
          (kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) /
            halfTotal G M (shiftedP G R β)) s *
        ∫ V, f V * f V ∂(sliceHaar3D G M) :=
  sum_sq_le_of_sandwich G (sandwich_polyP_shiftedP R hβ K hgap)
    (fun Γ ↦ continuous_avgSliceFeat G R β Γ)
    (fun _ hg ↦ sum_sq_avgSliceFeat_eq G R hβ M K hg) hρ0 hE hs hf hf0

/-- **The bound of root 1968 at one truncation from the exact totals.** For `β ≥ 0`, a
truncation with gap below one and a layer bound `ρ` of the truncation: `topTraceBound` at the
zero mode is at most `ρ (τ - ϑ_K R) (q / (ϑ_K t))²`, with `τ`, `t`, `q`, `R` of the exact
weight and `ϑ_K = formFactor`. -/
theorem topTraceBound_le_of_exact {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (hgap : truncGap d β K < 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hL : ∀ f : (Link3D M → G) → ℝ, Continuous f →
      ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0 →
      ∑ Γ : SliceMode M d K, (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
        ρ * ∫ V, f V * f V ∂(sliceHaar3D G M)) :
    topTraceBound (gramSlice G M R β (K := K)) (zeroModeVec M d K) ρ
        (polyPartition4D G R β K (cons4 1 M)) ≤
      ρ * (kernelTrace G M (shiftedP G R β) - formFactor M d β K *
          (kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) /
            halfTotal G M (shiftedP G R β))) *
        (halfTotal G M (shiftedP G R β) / (formFactor M d β K *
          kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)))) ^ 2 := by
  have hSW := sandwich_polyP_shiftedP R hβ K hgap.le
  have hq := zeroModeVec_form_pos G R hβ M K
  have hfun : liftWave G M R β (zeroModeVec M d K) = halfSpat3D G R β K :=
    funext (liftWave_zeroModeVec G M R β)
  have hform := deflate_form_le_of_layer_bound G M R β hq hρ0 fun f hf h0 ↦
    hL f hf (by rw [hfun] at h0; exact h0)
  have hd0 := deflatedSq_nonneg (gramSlice_isHermitian G M R β (K := K)) (zeroModeVec M d K)
  have hd1 := deflatedSq_le_top_mul_trace (gramSlice_isHermitian G M R β (K := K))
    (gramSlice_form_nonneg G M R β) hq hform
  have h0 := le_trans hd0 hd1
  have e1 := zeroModeVec_form_eq_halfTotal G R β M K
  have e2 := zeroModeVec_image_sq_eq_kernelForm G R hβ M K
  have e3 := polyPartition4D_one_eq_kernelTrace G R hβ M K
  rw [trace_gramSlice_eq_polyPartition4D G R hβ M K, e1, e2, e3] at h0
  rw [e1] at hq
  unfold topTraceBound
  rw [e1, e2, e3]
  exact exactTopTraceBound_le_of_sandwich G hSW (sub_pos.mpr hgap) hρ0 hq h0

theorem carriedTop_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) (K : ℕ)
    (hgap : truncGap d β K ≤ 1) {ρ r s : ℝ} (hρ0 : 0 ≤ ρ) (hr : 0 ≤ r) (hs : 0 < s) :
    0 ≤ carriedTop M d β K ρ r s := by
  have hθ0 : 0 ≤ 1 - truncGap d β K := sub_nonneg.mpr hgap
  have hθ1 : 1 - truncGap d β K ≤ 1 := by linarith [truncGap_nonneg d β K]
  have hκ1 : kernelFactor M d β K ≤ 1 :=
    mul_mul_le_one (pow_nonneg hθ0 _) (pow_le_one₀ hθ0 hθ1) (pow_nonneg hθ0 _)
      (pow_le_one₀ hθ0 hθ1)
  have hB0 : 0 ≤ kernelCeil M d β := by
    unfold kernelCeil
    positivity
  have hs' : 0 < s⁻¹ := inv_pos.mpr hs
  have h1 : 0 ≤ (1 - kernelFactor M d β K) * kernelCeil M d β :=
    mul_nonneg (sub_nonneg.mpr hκ1) hB0
  have h2 : 0 ≤ (1 + s⁻¹) * (1 - halfFactor M d β K) ^ 2 * r :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hr
  have h3 : 0 ≤ (1 + s) * (ρ + (1 - kernelFactor M d β K) * kernelCeil M d β) :=
    mul_nonneg (by linarith) (by linarith)
  unfold carriedTop
  linarith

/-- The bound at the truncation `K` tends to `(1 + s)` times the exact bound. -/
theorem tendsto_carried_bound (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ)
    {ρ τ t q s : ℝ} (ht : t ≠ 0) :
    Tendsto (fun K : ℕ ↦ carriedTop M d β K ρ (t / q) s *
        (τ - formFactor M d β K * (t / q)) * (q / (formFactor M d β K * t)) ^ 2) atTop
      (nhds ((1 + s) * (ρ * (τ - t / q) * (q / t) ^ 2))) := by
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
  have hϑ : Tendsto (fun K : ℕ ↦ formFactor M d β K) atTop (nhds 1) := by
    have h := (hσ.mul hκ).mul hσ
    rw [mul_one, mul_one] at h
    exact h
  have hA : Tendsto (fun K : ℕ ↦ carriedTop M d β K ρ (t / q) s) atTop
      (nhds ((1 + s) * ρ)) := by
    have h := (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ) atTop (nhds ρ)).add
      ((c1.sub hκ).mul_const (kernelCeil M d β))).const_mul (1 + s)).add
      ((((c1.sub hσ).pow 2).const_mul (1 + s⁻¹)).mul_const (t / q))
    have e : (1 + s) * (ρ + (1 - 1) * kernelCeil M d β) +
        (1 + s⁻¹) * (1 - 1) ^ 2 * (t / q) = (1 + s) * ρ := by ring
    rw [e] at h
    exact h
  have hB : Tendsto (fun K : ℕ ↦ τ - formFactor M d β K * (t / q)) atTop
      (nhds (τ - 1 * (t / q))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ τ) atTop (nhds τ)).sub
      (hϑ.mul_const (t / q))
  have hC : Tendsto (fun K : ℕ ↦ q / (formFactor M d β K * t)) atTop
      (nhds (q / (1 * t))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ q) atTop (nhds q)).div (hϑ.mul_const t)
      (by rw [one_mul]; exact ht)
  have h := (hA.mul hB).mul (hC.pow 2)
  have e : (1 + s) * ρ * (τ - 1 * (t / q)) * (q / (1 * t)) ^ 2 =
      (1 + s) * (ρ * (τ - t / q) * (q / t) ^ 2) := by
    rw [one_mul, one_mul]
    ring
  rw [e] at h
  exact h

/-- **The bridge from the exact weight of the truncations.** For `β ≥ 0`, a slice `M` and
`ρ ≥ 0` with `LayerBound S ρ` and `exactTopTraceBound S ρ < ε`, `S = exp (β (d + 1 + χ))`: for
every large truncation `K` there is `ρ' ≥ 0` such that every continuous `f` of the slice with
`∫ f h_K = 0` has `∑_Γ (∫ φ_Γ f)² ≤ ρ' ∫ f²`, and `topTraceBound T e₀ ρ' Z_K(1 × M) ≤ ε`. -/
theorem eventually_layer_bound_of_shifted {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ)
    (hE : LayerBound G M (shiftedP G R β) ρ)
    (hlt : exactTopTraceBound G M (shiftedP G R β) ρ < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ ρ' : ℝ, 0 ≤ ρ' ∧
      (∀ f : (Link3D M → G) → ℝ, Continuous f →
        ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0 →
        ∑ Γ : SliceMode M d K,
            (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
          ρ' * ∫ V, f V * f V ∂(sliceHaar3D G M)) ∧
      topTraceBound (gramSlice G M R β (K := K)) (zeroModeVec M d K) ρ'
        (polyPartition4D G R β K (cons4 1 M)) ≤ ε := by
  have hS := sandwich_shiftedP_self (G := G) R hβ
  have ht1 : 1 ≤ kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) :=
    kernelForm_half_one_le G hS
  have ht0 : kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one ht1).ne'
  have hq1 : 1 ≤ halfTotal G M (shiftedP G R β) := halfTotal_one_le G hS
  have hr0 : 0 ≤ kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) /
      halfTotal G M (shiftedP G R β) :=
    div_nonneg (le_trans zero_le_one ht1) (le_trans zero_le_one hq1)
  obtain ⟨s, hs, hsX⟩ := exists_margin hlt
  have hlim := tendsto_carried_bound M d β (ρ := ρ)
    (τ := kernelTrace G M (shiftedP G R β)) (q := halfTotal G M (shiftedP G R β))
    (s := s) ht0
  have hev1 := hlim.eventually (gt_mem_nhds hsX)
  have hev2 := (tendsto_truncGap d β).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev1, hev2] with K hK1 hK2
  have hρ' := carriedTop_nonneg M d β K hK2.le hρ0 hr0 hs
  have hL : ∀ f : (Link3D M → G) → ℝ, Continuous f →
      ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0 →
      ∑ Γ : SliceMode M d K,
          (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
        carriedTop M d β K ρ
            (kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) /
              halfTotal G M (shiftedP G R β)) s *
          ∫ V, f V * f V ∂(sliceHaar3D G M) := fun f hf hf0 ↦
    layer_bound_of_exact G R hβ M K hK2.le hρ0 hE hs hf hf0
  exact ⟨_, hρ', hL,
    le_trans (topTraceBound_le_of_exact G R hβ M K hK2 hρ' hL) hK1.le⟩

/-- **The bridge from Wilson's weight.** For `β ≥ 0`, a slice `M` and `ρ ≥ 0` with
`LayerBound w ρ` and `exactTopTraceBound w ρ < ε` at Wilson's weight `w = exp (β χ)`: for every
large truncation `K` there is `ρ' ≥ 0` such that every continuous `f` of the slice with
`∫ f h_K = 0` has `∑_Γ (∫ φ_Γ f)² ≤ ρ' ∫ f²`, and `topTraceBound T e₀ ρ' Z_K(1 × M) ≤ ε`. -/
theorem eventually_layer_bound_of_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ)
    (hE : LayerBound G M (wilsonP (charPlaq G R) β) ρ)
    (hlt : exactTopTraceBound G M (wilsonP (charPlaq G R) β) ρ < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ ρ' : ℝ, 0 ≤ ρ' ∧
      (∀ f : (Link3D M → G) → ℝ, Continuous f →
        ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0 →
        ∑ Γ : SliceMode M d K,
            (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
          ρ' * ∫ V, f V * f V ∂(sliceHaar3D G M)) ∧
      topTraceBound (gramSlice G M R β (K := K)) (zeroModeVec M d K) ρ'
        (polyPartition4D G R β K (cons4 1 M)) ≤ ε := by
  have hc : 0 < Real.exp (β * ((d : ℝ) + 1)) := Real.exp_pos _
  have hS := shiftedP_eq_mul_wilsonP G R β
  have hE' := layerBound_scale G hc hE
  rw [← hS] at hE'
  refine eventually_layer_bound_of_shifted G R hβ M ?_ hE' ?_
  · exact mul_nonneg (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg hc.le _)) hρ0
  · rw [hS, exactTopTraceBound_scale G hc]
    exact hlt

omit [T2Space G] [SecondCountableTopology G] in
/-- For Wilson's weight of a carrier the kernel of the slice is `wilsonLayer`. -/
theorem kernelOf_wilsonP {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (x z : Link3D M → G) :
    kernelOf G M (wilsonP C.wilsonPlaq β) x z = wilsonLayer C β M x z := by
  unfold kernelOf halfOf layerOf wilsonLayer
  ring

/-- **The box of the side two from the exact layer of the slice `4³`.** For the plaquette
function of a representation and a coupling `β ≥ 0`: if `ρ ≥ 0` has `LayerBound w ρ` and
`exactTopTraceBound w ρ < ε` on the slice `4³` at Wilson's weight `w = exp (β χ)`, the box of
the side two reads at most `2 ε`. -/
theorem swapDefect4D_two_le_of_exact_layer_bound {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {ρ ε : ℝ} (hρ0 : 0 ≤ ρ)
    (hE : LayerBound G (fun _ : Fin 3 ↦ 2 * 2) (wilsonP (charPlaq G R) β) ρ)
    (hlt : exactTopTraceBound G (fun _ : Fin 3 ↦ 2 * 2) (wilsonP (charPlaq G R) β) ρ < ε) :
    swapDefect4D G (charPlaq G R) β 2 ≤ 2 * ε := by
  refine swapDefect4D_le_two_mul_of_eventually_excited_le G R hβ 2 ?_
  filter_upwards [eventually_layer_bound_of_wilson G R hβ (fun _ : Fin 3 ↦ 2 * 2) hρ0 hE hlt]
    with K hK
  obtain ⟨ρ', hρ', hL, hle⟩ := hK
  exact le_trans
    (normTrace_two_sub_one_le_of_layer_bound G R hβ (fun _ : Fin 3 ↦ 2 * 2) K hρ' hL) hle

end Truncated

/-- **The first rung of SU(2) from the exact layer of the slice `4³`.** For
`0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if at Wilson's weight `w = exp (x₁ χ)`
on the slice `4³` a number `ρ ≥ 0` has `LayerBound w ρ` and
`exactTopTraceBound w ρ < exp (1 / 90) - 1`, then the coupling `x₁` has a cold box, and there
is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀` reads at
most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_exact_layer_bound {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀' : x₀ ≤ 241 / 2000) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hE : LayerBound SU2Group (fun _ : Fin 3 ↦ 2 * 2)
      (wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀)) ρ)
    (hlt : exactTopTraceBound SU2Group (fun _ : Fin 3 ↦ 2 * 2)
      (wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀)) ρ <
      Real.exp (1 / 90) - 1) :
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
  exact su2_first_rung_of_layer_bound hx₀ hx₀'
    (eventually_layer_bound_of_wilson SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) hρ0 hE hlt)

end

end Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
