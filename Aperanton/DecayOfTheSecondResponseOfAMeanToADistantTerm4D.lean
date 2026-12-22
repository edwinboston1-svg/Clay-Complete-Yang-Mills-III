/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-!
# The second response of a mean to a distant term decays with the fading of the mean

Namespace `Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D`.

## What it binds

The tilted mean `tiltedMean`, the ratio `tiltRatio` and its Taylor coefficients `tiltCoeff` of
root 1975; the box mean `boxProbExpect`, the box law `boxLaw` and the coefficients `boxCoeff`
of root 1977; the flat chain of layers `flatDim`, `flatHead`, the midpoint convexity
`MidConvexOn`, the couplings `ExpLayerCrossLipOn`, `ExpLayerForceLipOn` and the fading
`expCoupledFlatBox_twoExteriors_lipschitzPickup_fading` of root 925.

## What it proves

* `tiltRatio_ofReal`: at a real tilt `s` the ratio is the mean under `exp (s V) dμ` normalised.
* `tiltedMean_smul_sub_coeffs_le`: THE EXPANSION AT EVERY REAL POINT OF THE DISC. For
  `|A| ≤ a`, `|V| ≤ b`, `0 < R`, `R b ≤ 1/4`, `2 |s| ≤ R` and every `K`:
  `|tiltedMean μ A (s V) − ∑ k < K, tiltCoeff μ A V k * s ^ k| ≤ 6 a (|s| / R) ^ K`.
* `tiltCoeff_two`: the coefficient of the order `2` is half of
  `E[A V²] − 2 E[A V] E[V] − E[A] E[V²] + 2 E[A] E[V]²`.
* `coeffs_le_of_values`: two values of a function at `s` and `-s`, each within `m` of a
  quadratic polynomial and within `ε` of its constant term, bound the two other coefficients:
  `|c₁| ≤ (ε + m) / s` and `|c₂| ≤ (ε + m) / s ^ 2`.
* `coeff_one_two_le_of_fading`: THE RESPONSES FROM THE FADING. If the means under the tilts
  `s V` and `-s V` are within `ε` of the mean of `A`, then
  `|tiltCoeff μ A V 1| ≤ (ε + 6 a (s/R)³) / s` and
  `|tiltCoeff μ A V 2| ≤ (ε + 6 a (s/R)³) / s²`.
* `boxCoeff_one_two_le_of_fading`, `abs_boxCov_le_of_fading`: the same for the box means of
  the potentials `Q - s V` and `Q + s V` against the box mean of `Q`; the first coefficient is
  the covariance of `φ` and `V` under the box law of `Q`.
* `expLayerForceLipOn_tilt`: the difference of the potentials `Q - σ V` and `Q` has the layer
  force constant `|σ| Λ₀`.
* `flatLayered_second_response_decay`: ON A FLAT CHAIN OF `M + 1` LAYERS. For a density `Q`
  and its two tilts by `± s V`, midpoint convex with the modulus `κ` and coupled with the
  constants `ℓ₀`, `γ`, a term `V` with the layer force constant `Λ₀` and `|V| ≤ b` on the box,
  and an `L_G`-Lipschitz pickup `G` of the innermost layer with `|G| ≤ a`: with
  `E = 2 L_G Λ₀ / (√(1 - γ²) κ) ρ ^ M`, `ρ = (1/2) ^ (1 / expLayerMacroStep (ℓ₀/κ) γ)`,
  the covariance of the pickup and `V` is at most `E + 6 a s² / R³` and the coefficient of
  the order `2` is at most `E / s + 6 a s / R³`. Neither bound holds a dimension of a layer.

## How it is used

The second variation of the pinned block of a rung in a coarse link is
`a Cov(φ, p₂) + a² (E[φ p₁²] − 2 E[φ p₁] E[p₁] − E[φ] E[p₁²] + 2 E[φ] E[p₁]²)` (root 1010,
`oneRung_dialShare_coarseLink_first_and_second_response`); the bracket is twice the
coefficient of the order `2` of the mean of `φ` in the tilt `p₁` (`tiltCoeff_two`). For a sum
`φ` of local terms over a region, the terms at the distance `M` from the coarse link enter
with the bounds of `flatLayered_second_response_decay`, so the sum over the region converges
with a bound that does not hold the size of the region.

## Its strength

Part 1 holds for every probability measure and bounded measurable `A`, `V`; part 2 for every
box and continuous `Q`, `V`, `φ`; part 3 for every sequence of layer dimensions.
-/

namespace Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D

open MeasureTheory Set Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

set_option autoImplicit false

noncomputable section

/-! ## Part 1. A probability measure -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- At a real tilt `s` the ratio is the mean under the law `exp (s V) dμ` normalised. -/
theorem tiltRatio_ofReal {A V : Ω → ℝ} (s : ℝ) :
    tiltRatio μ A V (s : ℂ) = ((tiltedMean μ A (fun ω ↦ s * V ω) : ℝ) : ℂ) := by
  have h1 : tiltInt μ (fun ω ↦ (A ω : ℂ)) V (s : ℂ) =
      ((∫ ω, A ω * Real.exp (s * V ω) ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Complex.ofReal_exp]
  have h2 : tiltInt μ (fun _ ↦ (1 : ℂ)) V (s : ℂ) =
      ((∫ ω, Real.exp (s * V ω) ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Complex.ofReal_exp]
  rw [tiltRatio, h1, h2, tiltedMean, Complex.ofReal_div]

/-- **The expansion at every real point of the disc.** -/
theorem tiltedMean_smul_sub_coeffs_le {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R s : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hR : 0 < R)
    (hRb : R * b ≤ 1 / 4) (hs : 2 * |s| ≤ R) (K : ℕ) :
    |tiltedMean μ A (fun ω ↦ s * V ω) - ∑ k ∈ Finset.range K, tiltCoeff μ A V k * s ^ k| ≤
      6 * a * (|s| / R) ^ K := by
  set q : ℝ := |s| / R with hq
  set f := tiltRatio μ A V with hf
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg s) hR.le
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hR]
    linarith
  have hq1 : q < 1 := by linarith
  have hd := differentiableOn_tiltRatio μ hA hV ha hb hRb
  have hsmem : (s : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have := abs_nonneg s
    linarith
  have hs' := Complex.hasSum_taylorSeries_on_ball (f := f) (c := 0) (r := R)
    (hd.mono ball_subset_closedBall) hsmem
  have ht : ∀ k : ℕ, (k ! : ℂ)⁻¹ • ((s : ℂ) - 0) ^ k • iteratedDeriv k f 0 =
      (k ! : ℂ)⁻¹ * iteratedDeriv k f 0 * (s : ℂ) ^ k := by
    intro k
    simp only [sub_zero, smul_eq_mul]
    ring
  simp only [ht] at hs'
  have h0a : 0 ≤ 3 * a := by
    have := norm_tiltRatio_le μ (A := A) (V := V) (z := 0) hV ha hb (by simp)
    exact (norm_nonneg _).trans this
  have hbd : ∀ k : ℕ, ‖(k ! : ℂ)⁻¹ * iteratedDeriv k f 0 * (s : ℂ) ^ k‖ ≤ 3 * a * q ^ k := by
    intro k
    have hc := norm_iteratedDeriv_tiltRatio_le μ hA hV ha hb hR hRb k
    have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : ((k ! : ℝ))⁻¹ * ‖iteratedDeriv k f 0‖ ≤ 3 * a / R ^ k := by
      calc ((k ! : ℝ))⁻¹ * ‖iteratedDeriv k f 0‖
          ≤ ((k ! : ℝ))⁻¹ * (k ! * (3 * a) / R ^ k) :=
            mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hk.le)
        _ = 3 * a / R ^ k := by
            field_simp
    calc ((k ! : ℝ))⁻¹ * ‖iteratedDeriv k f 0‖ * |s| ^ k
        ≤ 3 * a / R ^ k * |s| ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg s) k)
      _ = 3 * a * q ^ k := by
          rw [hq, div_pow]
          ring
  have htail := (hasSum_nat_add_iff' K).mpr hs'
  have hgeo : HasSum (fun k : ℕ ↦ 3 * a * q ^ K * q ^ k) (3 * a * q ^ K * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hle : ‖f (s : ℂ) -
      ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0 * (s : ℂ) ^ i‖ ≤
      3 * a * q ^ K * (1 - q)⁻¹ := by
    refine htail.norm_le_of_bounded hgeo fun k ↦ ?_
    refine (hbd (k + K)).trans_eq ?_
    rw [pow_add]
    ring
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    have h3 : (1 : ℝ) / 2 ≤ 1 - q := by linarith
    calc (1 - q)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 := by norm_num
  have hpow : 0 ≤ 3 * a * q ^ K := mul_nonneg h0a (pow_nonneg hq0 K)
  have hre : tiltedMean μ A (fun ω ↦ s * V ω) -
        ∑ k ∈ Finset.range K, tiltCoeff μ A V k * s ^ k =
      (f (s : ℂ) -
        ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0 * (s : ℂ) ^ i).re := by
    rw [Complex.sub_re, Complex.re_sum, hf, tiltRatio_ofReal, Complex.ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rfl
  rw [hre]
  calc |(f (s : ℂ) -
        ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0 * (s : ℂ) ^ i).re|
      ≤ ‖f (s : ℂ) -
          ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0 * (s : ℂ) ^ i‖ :=
        Complex.abs_re_le_norm _
    _ ≤ 3 * a * q ^ K * (1 - q)⁻¹ := hle
    _ ≤ 3 * a * q ^ K * 2 := mul_le_mul_of_nonneg_left hinv hpow
    _ = 6 * a * q ^ K := by ring

/-- The coefficient of the order `2` in the moments of `A` and `V`. -/
theorem tiltCoeff_two {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V) {a b : ℝ}
    (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) :
    tiltCoeff μ A V 2 =
      ((∫ ω, A ω * V ω * V ω ∂μ) - 2 * (∫ ω, A ω * V ω ∂μ) * (∫ ω, V ω ∂μ) -
        (∫ ω, A ω ∂μ) * (∫ ω, V ω * V ω ∂μ) +
        2 * (∫ ω, A ω ∂μ) * (∫ ω, V ω ∂μ) ^ 2) / 2 := by
  have hVc : Measurable (fun ω ↦ (V ω : ℂ)) := Complex.measurable_ofReal.comp hV
  have hAc : Measurable (fun ω ↦ (A ω : ℂ)) := Complex.measurable_ofReal.comp hA
  have hVb : ∀ ω, ‖(V ω : ℂ)‖ ≤ b := fun ω ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb ω
  have hAb : ∀ ω, ‖(A ω : ℂ)‖ ≤ a := fun ω ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact ha ω
  have hAVb : ∀ ω, ‖(A ω : ℂ) * (V ω : ℂ)‖ ≤ a * b := fun ω ↦ by
    rw [norm_mul]
    exact mul_le_mul (hAb ω) (hVb ω) (norm_nonneg _) ((norm_nonneg _).trans (hAb ω))
  have h1Vb : ∀ ω, ‖(1 : ℂ) * (V ω : ℂ)‖ ≤ b := fun ω ↦ by rw [one_mul]; exact hVb ω
  set N := tiltInt μ (fun ω ↦ (A ω : ℂ)) V with hNdef
  set D := tiltInt μ (fun _ ↦ (1 : ℂ)) V with hDdef
  set N1 := tiltInt μ (fun ω ↦ (A ω : ℂ) * (V ω : ℂ)) V with hN1def
  set D1 := tiltInt μ (fun ω ↦ (1 : ℂ) * (V ω : ℂ)) V with hD1def
  have hN : ∀ z, HasDerivAt N (N1 z) z := fun z ↦ hasDerivAt_tiltInt μ hAc hV hAb hb z
  have hD : ∀ z, HasDerivAt D (D1 z) z := fun z ↦
    hasDerivAt_tiltInt μ (g := fun _ ↦ (1 : ℂ)) measurable_const hV (a := 1)
      (fun _ ↦ by simp) hb z
  have hN1 : HasDerivAt N1
      (tiltInt μ (fun ω ↦ (A ω : ℂ) * (V ω : ℂ) * (V ω : ℂ)) V 0) 0 :=
    hasDerivAt_tiltInt μ (hAc.mul hVc) hV hAVb hb 0
  have hD1 : HasDerivAt D1
      (tiltInt μ (fun ω ↦ (1 : ℂ) * (V ω : ℂ) * (V ω : ℂ)) V 0) 0 :=
    hasDerivAt_tiltInt μ (g := fun ω ↦ (1 : ℂ) * (V ω : ℂ))
      (measurable_const.mul hVc) hV h1Vb hb 0
  have hD0 : D 0 = 1 := by simp [hDdef, tiltInt]
  have hN0 : N 0 = ((∫ ω, A ω ∂μ : ℝ) : ℂ) := by
    rw [hNdef, tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hN10 : N1 0 = ((∫ ω, A ω * V ω ∂μ : ℝ) : ℂ) := by
    rw [hN1def, tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hD10 : D1 0 = ((∫ ω, V ω ∂μ : ℝ) : ℂ) := by
    rw [hD1def, tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hN20 : tiltInt μ (fun ω ↦ (A ω : ℂ) * (V ω : ℂ) * (V ω : ℂ)) V 0 =
      ((∫ ω, A ω * V ω * V ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hD20 : tiltInt μ (fun ω ↦ (1 : ℂ) * (V ω : ℂ) * (V ω : ℂ)) V 0 =
      ((∫ ω, V ω * V ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hDne : ∀ᶠ z in 𝓝 (0 : ℂ), D z ≠ 0 :=
    (hD 0).continuousAt.eventually_ne (by rw [hD0]; exact one_ne_zero)
  have hderiv : deriv (tiltRatio μ A V) =ᶠ[𝓝 0]
      fun z ↦ (N1 z * D z - N z * D1 z) / (D z * D z) := by
    filter_upwards [hDne] with z hz
    have hq : HasDerivAt (tiltRatio μ A V) _ z := (hN z).fun_div (hD z) hz
    rw [hq.deriv, pow_two]
  have hnum := (hN1.fun_mul (hD 0)).fun_sub ((hN 0).fun_mul hD1)
  have hden := (hD 0).fun_mul (hD 0)
  have hne2 : D 0 * D 0 ≠ 0 := by rw [hD0]; norm_num
  have hq2 := hnum.fun_div hden hne2
  have hsec : deriv (deriv (tiltRatio μ A V)) 0 =
      (((∫ ω, A ω * V ω * V ω ∂μ) - 2 * (∫ ω, A ω * V ω ∂μ) * (∫ ω, V ω ∂μ) -
        (∫ ω, A ω ∂μ) * (∫ ω, V ω * V ω ∂μ) +
        2 * (∫ ω, A ω ∂μ) * (∫ ω, V ω ∂μ) ^ 2 : ℝ) : ℂ) := by
    rw [hderiv.deriv_eq, hq2.deriv, hN20, hD20, hD0, hN0, hN10, hD10]
    push_cast
    ring
  have key : ∀ r : ℝ, ((2 : ℂ)⁻¹ * (r : ℂ)).re = r / 2 := fun r ↦ by
    rw [show (2 : ℂ)⁻¹ * (r : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have h2f : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [tiltCoeff, iteratedDeriv_succ, iteratedDeriv_one, hsec, h2f]
  exact key _

/-- Two values of a function at `s` and `-s`, each within `m` of a quadratic polynomial and
    within `ε` of its constant term, bound the two other coefficients. -/
theorem coeffs_le_of_values {gp gm c₀ c₁ c₂ m ε s : ℝ} (hs : 0 < s)
    (hp : |gp - (c₀ + c₁ * s + c₂ * s ^ 2)| ≤ m)
    (hm : |gm - (c₀ - c₁ * s + c₂ * s ^ 2)| ≤ m)
    (hpe : |gp - c₀| ≤ ε) (hme : |gm - c₀| ≤ ε) :
    |c₁| ≤ (ε + m) / s ∧ |c₂| ≤ (ε + m) / s ^ 2 := by
  rw [abs_le] at hp hm hpe hme
  have h1 : |c₁ * s| ≤ ε + m := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |c₂ * s ^ 2| ≤ ε + m := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hs] at h1
  rw [abs_mul, abs_of_pos (pow_pos hs 2)] at h2
  exact ⟨(le_div_iff₀ hs).mpr h1, (le_div_iff₀ (pow_pos hs 2)).mpr h2⟩

/-- **The responses from the fading.** If the means under the tilts `s V` and `-s V` are
    within `ε` of the mean of `A`, the covariance and the coefficient of the order `2` are
    small. -/
theorem coeff_one_two_le_of_fading {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R s ε : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hR : 0 < R)
    (hRb : R * b ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R)
    (hp : |tiltedMean μ A (fun ω ↦ s * V ω) - ∫ ω, A ω ∂μ| ≤ ε)
    (hm : |tiltedMean μ A (fun ω ↦ -s * V ω) - ∫ ω, A ω ∂μ| ≤ ε) :
    |tiltCoeff μ A V 1| ≤ (ε + 6 * a * (s / R) ^ 3) / s ∧
      |tiltCoeff μ A V 2| ≤ (ε + 6 * a * (s / R) ^ 3) / s ^ 2 := by
  have h0 : tiltCoeff μ A V 0 = ∫ ω, A ω ∂μ := tiltCoeff_zero μ
  have ep := tiltedMean_smul_sub_coeffs_le μ hA hV ha hb hR hRb (s := s)
    (by rw [abs_of_pos hs]; exact hsR) 3
  have em := tiltedMean_smul_sub_coeffs_le μ hA hV ha hb hR hRb (s := -s)
    (by rw [abs_neg, abs_of_pos hs]; exact hsR) 3
  rw [abs_of_pos hs] at ep
  rw [abs_neg, abs_of_pos hs] at em
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, h0] at ep em
  have em' : |tiltedMean μ A (fun ω ↦ -s * V ω) -
      ((∫ ω, A ω ∂μ) - tiltCoeff μ A V 1 * s + tiltCoeff μ A V 2 * s ^ 2)| ≤
      6 * a * (s / R) ^ 3 := by
    have e : (∫ ω, A ω ∂μ) - tiltCoeff μ A V 1 * s + tiltCoeff μ A V 2 * s ^ 2 =
        (∫ ω, A ω ∂μ) + tiltCoeff μ A V 1 * -s + tiltCoeff μ A V 2 * (-s) ^ 2 := by ring
    rw [e]
    exact em
  exact coeffs_le_of_values hs ep em' hp hm

end Measure

/-! ## Part 2. A box -/

section Box

variable {D : ℕ} {lo hi : ℝ}

/-- The box mean of the potential `Q - s V` is the mean under the box law of `Q` tilted by
    `s V`. -/
theorem boxProbExpect_tilt_eq (h : lo < hi) {Q V u : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hV : Continuous V) (hu : Continuous u) (s : ℝ) :
    boxProbExpect D lo hi (fun x ↦ Q x - s * V x) u =
      tiltedMean (boxLaw D lo hi Q) ((boxSet D lo hi).indicator u)
        (fun x ↦ s * (boxSet D lo hi).indicator V x) := by
  have hind : (boxSet D lo hi).indicator (fun x ↦ s * V x) =
      fun x ↦ s * (boxSet D lo hi).indicator V x := by
    funext x
    by_cases hx : x ∈ boxSet D lo hi
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]
  exact (tiltedMean_boxLaw_eq (V := fun x ↦ s * V x) h hQ (continuous_const.mul hV) hu).symm.trans
    (congrArg (tiltedMean (boxLaw D lo hi Q) ((boxSet D lo hi).indicator u)) hind)

/-- **The responses of a box mean from its fading.** -/
theorem boxCoeff_one_two_le_of_fading (h : lo < hi) {Q V u : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hu : Continuous u) {a b R s ε : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |u x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (hR : 0 < R) (hRb : R * b ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R)
    (hp : |boxProbExpect D lo hi (fun x ↦ Q x - s * V x) u - boxProbExpect D lo hi Q u| ≤ ε)
    (hm : |boxProbExpect D lo hi (fun x ↦ Q x - -s * V x) u - boxProbExpect D lo hi Q u| ≤
      ε) :
    |boxCoeff D lo hi Q u V 1| ≤ (ε + 6 * a * (s / R) ^ 3) / s ∧
      |boxCoeff D lo hi Q u V 2| ≤ (ε + 6 * a * (s / R) ^ 3) / s ^ 2 := by
  have := isProbabilityMeasure_boxLaw (D := D) h hQ
  have h0 : ∫ x, (boxSet D lo hi).indicator u x ∂(boxLaw D lo hi Q) =
      boxProbExpect D lo hi Q u := by
    rw [integral_boxLaw h.le hQ hu (G := (boxSet D lo hi).indicator u)
      (fun x hx ↦ indicator_of_mem hx u)]
    rfl
  rw [boxProbExpect_tilt_eq h hQ hV hu s, ← h0] at hp
  rw [boxProbExpect_tilt_eq h hQ hV hu (-s), ← h0] at hm
  exact coeff_one_two_le_of_fading (boxLaw D lo hi Q)
    (hu.measurable.indicator (measurableSet_boxSet D lo hi))
    (hV.measurable.indicator (measurableSet_boxSet D lo hi))
    (abs_indicator_le h.le ha) (abs_indicator_le h.le hb) hR hRb hs hsR hp hm

/-- The covariance of `u` and `V` under the box law of `Q` from the fading of the mean of
    `u` under the tilts `± s V`. -/
theorem abs_boxCov_le_of_fading (h : lo < hi) {Q V u : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hu : Continuous u) {a b R s ε : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |u x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (hR : 0 < R) (hRb : R * b ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R)
    (hp : |boxProbExpect D lo hi (fun x ↦ Q x - s * V x) u - boxProbExpect D lo hi Q u| ≤ ε)
    (hm : |boxProbExpect D lo hi (fun x ↦ Q x - -s * V x) u - boxProbExpect D lo hi Q u| ≤
      ε) :
    |boxProbExpect D lo hi Q (fun x ↦ u x * V x) -
        boxProbExpect D lo hi Q u * boxProbExpect D lo hi Q V| ≤
      (ε + 6 * a * (s / R) ^ 3) / s := by
  rw [← boxCoeff_one h hQ hV hu ha hb]
  exact (boxCoeff_one_two_le_of_fading h hQ hV hu ha hb hR hRb hs hsR hp hm).1

end Box

/-! ## Part 3. A flat chain of layers -/

/-- The difference of the potentials `Q - σ V` and `Q` has the layer force constant
    `|σ| Λ₀`. -/
theorem expLayerForceLipOn_tilt {D : ℕ → ℕ} {lo hi Λ₀ γ : ℝ} {M : ℕ}
    {Q V : (Fin (flatDim D M) → ℝ) → ℝ} (hF : ExpLayerForceLipOn D lo hi Λ₀ γ M V) (σ : ℝ) :
    ExpLayerForceLipOn D lo hi (|σ| * Λ₀) γ M (fun z ↦ (Q z - σ * V z) - Q z) := by
  intro k hk z hz v v' hv hv'
  have h := hF k hk z hz v v' hv hv'
  have e : ((Q (flatLayerSet D M k z v') - σ * V (flatLayerSet D M k z v')) -
        Q (flatLayerSet D M k z v')) -
      ((Q (flatLayerSet D M k z v) - σ * V (flatLayerSet D M k z v)) -
        Q (flatLayerSet D M k z v)) =
      -σ * (V (flatLayerSet D M k z v') - V (flatLayerSet D M k z v)) := by ring
  beta_reduce
  rw [e, abs_mul, abs_neg]
  calc |σ| * |V (flatLayerSet D M k z v') - V (flatLayerSet D M k z v)|
      ≤ |σ| * (Λ₀ * γ ^ k * Real.sqrt (∑ q : Fin (D k), (v' q - v q) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg σ)
    _ = |σ| * Λ₀ * γ ^ k * Real.sqrt (∑ q : Fin (D k), (v' q - v q) ^ 2) := by ring

/-- **The decay of the covariance and of the second response on a flat chain of layers.** -/
theorem flatLayered_second_response_decay
    {D : ℕ → ℕ} {lo hi κ ℓ₀ Λ₀ γ L_G a b R s : ℝ}
    (hlt : lo < hi) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hLG : 0 ≤ L_G) (M : ℕ)
    {Q V : (Fin (flatDim D M) → ℝ) → ℝ} (hQ : Continuous Q) (hV : Continuous V)
    (hQ_sc : MidConvexOn (flatDim D M) lo hi Q κ)
    (hP_sc : MidConvexOn (flatDim D M) lo hi (fun z ↦ Q z - s * V z) κ)
    (hM_sc : MidConvexOn (flatDim D M) lo hi (fun z ↦ Q z - -s * V z) κ)
    (hQ_X : ExpLayerCrossLipOn D lo hi ℓ₀ γ M Q)
    (hP_X : ExpLayerCrossLipOn D lo hi ℓ₀ γ M (fun z ↦ Q z - s * V z))
    (hM_X : ExpLayerCrossLipOn D lo hi ℓ₀ γ M (fun z ↦ Q z - -s * V z))
    (hF : ExpLayerForceLipOn D lo hi Λ₀ γ M V)
    {G : (Fin (D M) → ℝ) → ℝ} (hG : Continuous G)
    (hG_lip : ∀ x y : Fin (D M) → ℝ,
      (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, y i ∈ Set.Icc lo hi) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D M), (x i - y i) ^ 2))
    (hGa : ∀ y, |G y| ≤ a)
    (hb : ∀ x ∈ boxSet (flatDim D M) lo hi, |V x| ≤ b)
    (hR : 0 < R) (hRb : R * b ≤ 1 / 4) (hs : 0 < s) (hsR : 2 * s ≤ R) :
    |boxCoeff (flatDim D M) lo hi Q (fun z ↦ G (flatHead D M z)) V 1| ≤
        2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ) *
            ((1 / 2 : ℝ) ^ (1 / (expLayerMacroStep (ℓ₀ / κ) γ : ℝ))) ^ M +
          6 * a * s ^ 2 / R ^ 3 ∧
      |boxCoeff (flatDim D M) lo hi Q (fun z ↦ G (flatHead D M z)) V 2| ≤
        2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ) *
            ((1 / 2 : ℝ) ^ (1 / (expLayerMacroStep (ℓ₀ / κ) γ : ℝ))) ^ M / s +
          6 * a * s / R ^ 3 := by
  set E := 2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ) *
    ((1 / 2 : ℝ) ^ (1 / (expLayerMacroStep (ℓ₀ / κ) γ : ℝ))) ^ M with hE
  have hu : Continuous fun z ↦ G (flatHead D M z) := hG.comp (continuous_flatHead D M)
  have hfP := expCoupledFlatBox_twoExteriors_lipschitzPickup_fading hlt hκ hℓ
    (mul_nonneg (abs_nonneg s) hΛ) hγ0 hγ1 hLG M hQ (hQ.sub (continuous_const.mul hV))
    hQ_sc hP_sc hQ_X hP_X (expLayerForceLipOn_tilt hF s) hG hG_lip
  have hfM := expCoupledFlatBox_twoExteriors_lipschitzPickup_fading hlt hκ hℓ
    (mul_nonneg (abs_nonneg (-s)) hΛ) hγ0 hγ1 hLG M hQ (hQ.sub (continuous_const.mul hV))
    hQ_sc hM_sc hQ_X hM_X (expLayerForceLipOn_tilt hF (-s)) hG hG_lip
  dsimp only at hfP hfM
  obtain ⟨-, -, -, hP4⟩ := hfP
  obtain ⟨-, -, -, hM4⟩ := hfM
  have hεP : |boxProbExpect (flatDim D M) lo hi (fun z ↦ Q z - s * V z)
        (fun z ↦ G (flatHead D M z)) -
      boxProbExpect (flatDim D M) lo hi Q (fun z ↦ G (flatHead D M z))| ≤ E * s := by
    refine hP4.trans_eq ?_
    rw [hE, abs_of_pos hs]
    ring
  have hεM : |boxProbExpect (flatDim D M) lo hi (fun z ↦ Q z - -s * V z)
        (fun z ↦ G (flatHead D M z)) -
      boxProbExpect (flatDim D M) lo hi Q (fun z ↦ G (flatHead D M z))| ≤ E * s := by
    refine hM4.trans_eq ?_
    rw [hE, abs_neg, abs_of_pos hs]
    ring
  obtain ⟨h1, h2⟩ := boxCoeff_one_two_le_of_fading hlt hQ hV hu (fun x _ ↦ hGa _) hb hR hRb hs
    hsR hεP hεM
  have hs0 : s ≠ 0 := hs.ne'
  have hR0 : R ≠ 0 := hR.ne'
  constructor
  · refine h1.trans_eq ?_
    rw [div_pow]
    field_simp
  · refine h2.trans_eq ?_
    rw [div_pow]
    field_simp

end

end Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
