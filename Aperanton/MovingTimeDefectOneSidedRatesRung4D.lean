/-
  Aperanton/MovingTimeDefectOneSidedRatesRung4D.lean -- THE DEFECT AT A MOVING REAL TIME DOES NOT
  RISE ALONG A PATH OF REAL SYMMETRIC MATRICES WITH THE ONE-SIDED RATES (C3,
  `pathDefect_one_le_zero`).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 28; the design is unify/klein/DESIGN.md.  Step 1.0 of the plan of record.

  (UNB) is NOT proved and (A) is NOT proved; this file proves neither.

  Part B: the scalar side (real powers).  Part C1: the derivative of the power sum with a moving
  real exponent (KS3 of the first module).  Part C2: the sign of the derivative of the moving-time
  defect, as an inequality between finite sums.  Part C3: the path theorem
  `pathDefect_one_le_zero`: with the one-sided rates along the path, a constant `g`, `2 g ≤ 1`,
  and a start below `log (3/2)`, the defect at the moving time `N (1 + s)` is at the end of the
  path at most its value at the start.  No bound at the half time is asked and no level is
  followed.
-/
import Aperanton.KleinSandwichAndSpectralSumDerivative4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D

namespace Aperanton.MovingTimeDefectOneSidedRatesRung4D

noncomputable section

/-! ## Part B. The scalar side -/

/-- For `1 ≤ p` and `0 ≤ x ≤ y ≤ Λ`: `0 ≤ y^p - x^p ≤ p Λ^(p-1) (y - x)`. -/
lemma rpow_sub_le {p Λ x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Λ) :
    0 ≤ y ^ p - x ^ p ∧ y ^ p - x ^ p ≤ p * Λ ^ (p - 1) * (y - x) := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hp0), ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ p)
      (fun z : ℝ ↦ p * z ^ (p - 1)) hlt
      (Real.continuous_rpow_const hp0).continuousOn
      (fun z _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp))
    have hceq' : p * c ^ (p - 1) = (y ^ p - x ^ p) / (y - x) := hceq
    have hc0 : 0 ≤ c := hx.trans hc.1.le
    have hcΛ : c ≤ Λ := hc.2.le.trans hy
    have hpow : c ^ (p - 1) ≤ Λ ^ (p - 1) := Real.rpow_le_rpow hc0 hcΛ (by linarith)
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have heq : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
      rw [hceq', div_mul_cancel₀ _ hyx.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0) hyx.le

/-- **The scalar second-order sandwich of a real power.** -/
lemma rpow_taylor2 {τ Λ a b : ℝ} (hτ : 2 ≤ τ) (ha : 0 ≤ a) (haΛ : a ≤ Λ) (hb : 0 ≤ b)
    (hbΛ : b ≤ Λ) :
    |a ^ τ - b ^ τ - (a - b) * (τ * b ^ (τ - 1))| ≤ τ * (τ - 1) * Λ ^ (τ - 2) * (a - b) ^ 2 := by
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hp1 : 1 ≤ τ - 1 := by linarith
  have hΛ0 : 0 ≤ Λ := ha.trans haΛ
  have hΛpow : 0 ≤ Λ ^ (τ - 2) := Real.rpow_nonneg hΛ0 _
  have hexp : τ - 1 - 1 = τ - 2 := by ring
  have hcoef : 0 ≤ (τ - 1) * Λ ^ (τ - 2) := mul_nonneg (by linarith) hΛpow
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ τ)
      (fun z : ℝ ↦ τ * z ^ (τ - 1)) hlt
      (Real.continuous_rpow_const hτ0).continuousOn
      (fun z _ ↦ Real.hasDerivAt_rpow_const (Or.inr hτ1))
    have hceq' : τ * c ^ (τ - 1) = (b ^ τ - a ^ τ) / (b - a) := hceq
    have hba : 0 < b - a := sub_pos.mpr hlt
    have h1 : b ^ τ - a ^ τ = τ * c ^ (τ - 1) * (b - a) := by
      rw [hceq', div_mul_cancel₀ _ hba.ne']
    have hc0 : 0 ≤ c := ha.trans hc.1.le
    obtain ⟨h2, h3⟩ := rpow_sub_le (p := τ - 1) (Λ := Λ) hp1 hc0 hc.2.le hbΛ
    rw [hexp] at h3
    have hbc : b - c ≤ b - a := by linarith [hc.1]
    have h4 : b ^ (τ - 1) - c ^ (τ - 1) ≤ (τ - 1) * Λ ^ (τ - 2) * (b - a) :=
      h3.trans (mul_le_mul_of_nonneg_left hbc hcoef)
    have key : a ^ τ - b ^ τ - (a - b) * (τ * b ^ (τ - 1)) =
        (b - a) * τ * (b ^ (τ - 1) - c ^ (τ - 1)) := by
      have h5 : a ^ τ - b ^ τ = -(τ * c ^ (τ - 1) * (b - a)) := by linarith
      rw [h5]
      ring
    rw [key, abs_of_nonneg (mul_nonneg (mul_nonneg hba.le hτ0) h2)]
    calc (b - a) * τ * (b ^ (τ - 1) - c ^ (τ - 1))
        ≤ (b - a) * τ * ((τ - 1) * Λ ^ (τ - 2) * (b - a)) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hba.le hτ0)
      _ = τ * (τ - 1) * Λ ^ (τ - 2) * (a - b) ^ 2 := by ring
  · simp
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ τ)
      (fun z : ℝ ↦ τ * z ^ (τ - 1)) hgt
      (Real.continuous_rpow_const hτ0).continuousOn
      (fun z _ ↦ Real.hasDerivAt_rpow_const (Or.inr hτ1))
    have hceq' : τ * c ^ (τ - 1) = (a ^ τ - b ^ τ) / (a - b) := hceq
    have hab : 0 < a - b := sub_pos.mpr hgt
    have h1 : a ^ τ - b ^ τ = τ * c ^ (τ - 1) * (a - b) := by
      rw [hceq', div_mul_cancel₀ _ hab.ne']
    obtain ⟨h2, h3⟩ := rpow_sub_le (p := τ - 1) (Λ := Λ) hp1 hb hc.1.le (hc.2.le.trans haΛ)
    rw [hexp] at h3
    have hcb : c - b ≤ a - b := by linarith [hc.2]
    have h4 : c ^ (τ - 1) - b ^ (τ - 1) ≤ (τ - 1) * Λ ^ (τ - 2) * (a - b) :=
      h3.trans (mul_le_mul_of_nonneg_left hcb hcoef)
    have key : a ^ τ - b ^ τ - (a - b) * (τ * b ^ (τ - 1)) =
        (a - b) * τ * (c ^ (τ - 1) - b ^ (τ - 1)) := by
      rw [h1]
      ring
    rw [key, abs_of_nonneg (mul_nonneg (mul_nonneg hab.le hτ0) h2)]
    calc (a - b) * τ * (c ^ (τ - 1) - b ^ (τ - 1))
        ≤ (a - b) * τ * ((τ - 1) * Λ ^ (τ - 2) * (a - b)) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hab.le hτ0)
      _ = τ * (τ - 1) * Λ ^ (τ - 2) * (a - b) ^ 2 := by ring

/-- The sandwich with one constant for every exponent in `[2, τ₁]`. -/
lemma rpow_taylor2_uniform {τ τ₁ Λ a b : ℝ} (hτ : 2 ≤ τ) (hτ₁ : τ ≤ τ₁) (ha : 0 ≤ a)
    (haΛ : a ≤ Λ) (hb : 0 ≤ b) (hbΛ : b ≤ Λ) :
    |a ^ τ - b ^ τ - (a - b) * (τ * b ^ (τ - 1))| ≤ τ₁ * τ₁ * (1 + Λ) ^ τ₁ * (a - b) ^ 2 := by
  refine (rpow_taylor2 hτ ha haΛ hb hbΛ).trans ?_
  have hΛ0 : 0 ≤ Λ := ha.trans haΛ
  have h1 : Λ ^ (τ - 2) ≤ (1 + Λ) ^ τ₁ :=
    (Real.rpow_le_rpow hΛ0 (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h0 : τ * τ ≤ τ₁ * τ₁ := mul_le_mul hτ₁ hτ₁ (by linarith) (by linarith)
  have h2 : τ * (τ - 1) ≤ τ₁ * τ₁ := by nlinarith
  have h4 : 0 ≤ Λ ^ (τ - 2) := Real.rpow_nonneg hΛ0 _
  have h5 : τ * (τ - 1) * Λ ^ (τ - 2) ≤ τ₁ * τ₁ * (1 + Λ) ^ τ₁ :=
    mul_le_mul h2 h1 h4 (by nlinarith)
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- The derivative in the exponent's parameter, at a fixed base `x ≥ 0`. -/
lemma hasDerivAt_rpow_param {x c s₀ : ℝ} (hx : 0 ≤ x) (hpos : 0 < c * (1 + s₀)) :
    HasDerivAt (fun s : ℝ ↦ x ^ (c * (1 + s))) (c * x ^ (c * (1 + s₀)) * Real.log x) s₀ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (1 + s)) c s₀ := by
    simpa using ((hasDerivAt_id s₀).const_add 1).const_mul c
  rcases hx.eq_or_lt with rfl | hxpos
  · have hne : ∀ᶠ s in 𝓝 s₀, c * (1 + s) ≠ 0 := hlin.continuousAt.eventually_ne hpos.ne'
    have hev : (fun s : ℝ ↦ (0 : ℝ) ^ (c * (1 + s))) =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hne] with s hs
      exact Real.zero_rpow hs
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 s₀ := hasDerivAt_const s₀ 0
    simpa [Real.zero_rpow hpos.ne'] using h0.congr_of_eventuallyEq hev
  · have h := (hlin.const_mul (Real.log x)).exp
    have hfun : (fun s : ℝ ↦ x ^ (c * (1 + s))) =
        fun s ↦ Real.exp (Real.log x * (c * (1 + s))) := by
      funext s
      rw [Real.rpow_def_of_pos hxpos]
    rw [hfun]
    convert h using 1
    rw [Real.rpow_def_of_pos hxpos]
    ring

/-- The continuity in the parameter of the derivative of the power, at a fixed base `x ≥ 0`. -/
lemma continuousAt_rpow_param {x c s₀ : ℝ} (hx : 0 ≤ x) (hpos : 1 < c * (1 + s₀)) :
    ContinuousAt (fun s : ℝ ↦ c * (1 + s) * x ^ (c * (1 + s) - 1)) s₀ := by
  have hlin : ContinuousAt (fun s : ℝ ↦ c * (1 + s)) s₀ := by fun_prop
  have hlin1 : ContinuousAt (fun s : ℝ ↦ c * (1 + s) - 1) s₀ := hlin.sub continuousAt_const
  rcases hx.eq_or_lt with rfl | hxpos
  · have hne : ∀ᶠ s in 𝓝 s₀, c * (1 + s) - 1 ≠ 0 := hlin1.eventually_ne (sub_pos.mpr hpos).ne'
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s₀]
        fun s : ℝ ↦ c * (1 + s) * (0 : ℝ) ^ (c * (1 + s) - 1) := by
      filter_upwards [hne] with s hs
      rw [Real.zero_rpow hs, mul_zero]
    exact continuousAt_const.congr hev
  · exact hlin.mul ((Real.continuousAt_const_rpow hxpos.ne').comp hlin1)

/-! ## Part C1. The derivative of the power sum with a moving real exponent -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **C1.** The power sum `Σ_k λ_k(s)^(c(1+s))` of an entrywise differentiable family of real
    symmetric matrices with non-negative eigenvalues has a derivative at `s₀` when the exponent
    there is at least `3`. -/
theorem hasDerivAt_rpowSum {S : ℝ → Matrix I I ℝ} {S' : Matrix I I ℝ} {s₀ : ℝ}
    (hS : ∀ i j, HasDerivAt (fun s ↦ S s i j) (S' i j) s₀)
    (hH : ∀ s, (S s).IsHermitian)
    (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {c : ℝ} (hc : 3 ≤ c * (1 + s₀)) :
    HasDerivAt (fun s ↦ ∑ k, ((hH s).eigenvalues k) ^ (c * (1 + s)))
      (∑ l, c * ((hH s₀).eigenvalues l) ^ (c * (1 + s₀)) * Real.log ((hH s₀).eigenvalues l) +
        ∑ l, c * (1 + s₀) * ((hH s₀).eigenvalues l) ^ (c * (1 + s₀) - 1) *
          rayleighDiag (hH s₀) S' l) s₀ := by
  -- the eigenvalues stay below one bound near `s₀`
  have htr : ContinuousAt (fun s ↦ (S s ^ 2).trace) s₀ :=
    (hasDerivAt_matrix_pow_trace_eq_nsmul hS 2).continuousAt
  have hev1 : ∀ᶠ s in 𝓝 s₀, (S s ^ 2).trace < (S s₀ ^ 2).trace + 1 :=
    htr.eventually (eventually_lt_nhds (lt_add_one _))
  set Λ : ℝ := 2 + (S s₀ ^ 2).trace with hΛ
  have hbound : ∀ s, (S s ^ 2).trace < (S s₀ ^ 2).trace + 1 → ∀ k, (hH s).eigenvalues k ≤ Λ := by
    intro s hs k
    have hsum : (S s ^ 2).trace = ∑ j, (hH s).eigenvalues j ^ 2 :=
      Aperanton.trace_pow_eq_sum_eigenvalues_pow (S s) (hH s) 2
    have hk : (hH s).eigenvalues k ^ 2 ≤ ∑ j, (hH s).eigenvalues j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (hH s).eigenvalues j ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    nlinarith [sq_nonneg ((hH s).eigenvalues k - 1), sq_nonneg ((hH s).eigenvalues k), hΛ]
  have hbound0 : ∀ l, (hH s₀).eigenvalues l ≤ Λ := hbound s₀ (lt_add_one _)
  -- the exponent stays in `[2, c (1 + s₀) + 1]` near `s₀`
  have hlin : ContinuousAt (fun s : ℝ ↦ c * (1 + s)) s₀ := by fun_prop
  have hev2 : ∀ᶠ s in 𝓝 s₀, 2 ≤ c * (1 + s) ∧ c * (1 + s) ≤ c * (1 + s₀) + 1 := by
    have h1 : ∀ᶠ s in 𝓝 s₀, c * (1 + s₀) - 1 < c * (1 + s) :=
      hlin.eventually (eventually_gt_nhds (sub_one_lt _))
    have h2 : ∀ᶠ s in 𝓝 s₀, c * (1 + s) < c * (1 + s₀) + 1 :=
      hlin.eventually (eventually_lt_nhds (lt_add_one _))
    filter_upwards [h1, h2] with s hs1 hs2
    exact ⟨by linarith, hs2.le⟩
  have hsc : ∀ᶠ s in 𝓝 s₀, ∀ k l,
      |(fun s x : ℝ ↦ x ^ (c * (1 + s))) s ((hH s).eigenvalues k) -
          (fun s x : ℝ ↦ x ^ (c * (1 + s))) s ((hH s₀).eigenvalues l) -
          ((hH s).eigenvalues k - (hH s₀).eigenvalues l) *
            (fun s x : ℝ ↦ c * (1 + s) * x ^ (c * (1 + s) - 1)) s ((hH s₀).eigenvalues l)| ≤
        ((c * (1 + s₀) + 1) * (c * (1 + s₀) + 1) * (1 + Λ) ^ (c * (1 + s₀) + 1)) *
          ((hH s).eigenvalues k - (hH s₀).eigenvalues l) ^ 2 := by
    filter_upwards [hev1, hev2] with s hs1 hs2 k l
    exact rpow_taylor2_uniform hs2.1 hs2.2 (hpsd s k) (hbound s hs1 k) (hpsd s₀ l) (hbound0 l)
  exact hasDerivAt_spectralSum_param hS hH (fun s x : ℝ ↦ x ^ (c * (1 + s)))
    (fun s x : ℝ ↦ c * (1 + s) * x ^ (c * (1 + s) - 1))
    (fun l ↦ c * ((hH s₀).eigenvalues l) ^ (c * (1 + s₀)) * Real.log ((hH s₀).eigenvalues l))
    _ hsc
    (fun l ↦ hasDerivAt_rpow_param (hpsd s₀ l) (by linarith))
    (fun l ↦ continuousAt_rpow_param (hpsd s₀ l) (by linarith))

/-! ## Part C2. The sign, as an inequality between finite sums -/

omit [DecidableEq I] in
/-- **C2.** With non-negative levels `lam`, a positive top level `lam i₀`, the one-sided rates
    with the constant `g` on the positive excited levels, `t g ≤ N`, and the cold condition
    `(Σ lam^t)² ≤ (3/2) Σ lam^(2t)`: the derivative of `2 log Σ lam^t − log Σ lam^(2t)` along the
    moving time is not positive, in the cross-multiplied form. -/
theorem moving_defect_slope_nonpos (lam mu : I → ℝ) (i₀ : I) {N t g : ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (htop : ∀ l, lam l ≤ lam i₀) (h0 : 0 < lam i₀)
    (ht : 1 < t) (htg : t * g ≤ N)
    (hrate : ∀ l, l ≠ i₀ → 0 < lam l →
      mu l / lam l - mu i₀ / lam i₀ ≤ g * Real.log (lam i₀ / lam l))
    (hcold : (∑ l, lam l ^ t) ^ 2 ≤ 3 / 2 * ∑ l, lam l ^ (2 * t)) :
    2 * (∑ l, N * lam l ^ t * Real.log (lam l) + ∑ l, t * lam l ^ (t - 1) * mu l) *
        (∑ l, lam l ^ (2 * t)) ≤
      (∑ l, 2 * N * lam l ^ (2 * t) * Real.log (lam l) +
        ∑ l, 2 * t * lam l ^ (2 * t - 1) * mu l) * (∑ l, lam l ^ t) := by
  classical
  have ht0 : 0 ≤ t := by linarith
  have htne : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have ht1ne : t - 1 ≠ 0 := (by linarith : (0 : ℝ) < t - 1).ne'
  have h2tne : 2 * t ≠ 0 := (by linarith : (0 : ℝ) < 2 * t).ne'
  have h2t1ne : 2 * t - 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 * t - 1).ne'
  obtain ⟨p, hp⟩ : ∃ p : I → ℝ, ∀ l, p l = lam l ^ t := ⟨fun l ↦ lam l ^ t, fun _ ↦ rfl⟩
  have hp0 : ∀ l, 0 ≤ p l := fun l ↦ by
    rw [hp]
    exact Real.rpow_nonneg (hlam l) _
  have hple : ∀ l, p l ≤ p i₀ := fun l ↦ by
    rw [hp, hp]
    exact Real.rpow_le_rpow (hlam l) (htop l) ht0
  have hpi₀ : 0 < p i₀ := by
    rw [hp]
    exact Real.rpow_pos_of_pos h0 _
  have h2t : ∀ l, lam l ^ (2 * t) = p l ^ 2 := fun l ↦ by
    rw [hp, mul_comm 2 t, Real.rpow_mul (hlam l), Real.rpow_two]
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, u₁ = ∑ l, p l := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℝ, u₂ = ∑ l, p l ^ 2 := ⟨_, rfl⟩
  have hB : ∑ l, lam l ^ t = u₁ := by
    rw [hu₁]
    exact Finset.sum_congr rfl fun l _ ↦ (hp l).symm
  have hA : ∑ l, lam l ^ (2 * t) = u₂ := by
    rw [hu₂]
    exact Finset.sum_congr rfl fun l _ ↦ h2t l
  have hu₁pos : 0 < u₁ := by
    rw [hu₁]
    exact lt_of_lt_of_le hpi₀ (Finset.single_le_sum (fun l _ ↦ hp0 l) (Finset.mem_univ i₀))
  have hu₂nn : 0 ≤ u₂ := by
    rw [hu₂]
    exact Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hcold' : u₁ ^ 2 ≤ 3 / 2 * u₂ := by
    rw [← hA, ← hB]
    exact hcold
  have hu₂le : u₂ ≤ p i₀ * u₁ := by
    rw [hu₂, hu₁, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hple l) (hp0 l)
  have hu₁le : u₁ ≤ 3 / 2 * p i₀ := by nlinarith [hcold', hu₂le, hu₁pos]
  have hW : ∀ l, l ≠ i₀ → 0 ≤ u₂ - u₁ * p l := by
    intro l hl
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (Finset.subset_univ ({l, i₀} : Finset I)) (fun j _ _ ↦ hp0 j)
    rw [Finset.sum_pair hl, ← hu₁] at h
    have h3 : p l ≤ u₁ / 3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hu₁pos.le, hcold', hu₂nn]
  have hsum0 : ∑ l, p l * (u₂ - u₁ * p l) = 0 := by
    have h : ∀ l, p l * (u₂ - u₁ * p l) = u₂ * p l - u₁ * p l ^ 2 := fun l ↦ by ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hu₁, ← hu₂]
    ring
  obtain ⟨R, hR⟩ : ∃ R : I → ℝ, ∀ l, R l = N * Real.log (lam l) + t * (mu l / lam l) :=
    ⟨fun l ↦ N * Real.log (lam l) + t * (mu l / lam l), fun _ ↦ rfl⟩
  -- each level's contribution
  have hterm : ∀ l,
      2 * (N * lam l ^ t * Real.log (lam l) + t * lam l ^ (t - 1) * mu l) * u₂ -
        (2 * N * lam l ^ (2 * t) * Real.log (lam l) + 2 * t * lam l ^ (2 * t - 1) * mu l) * u₁ =
      2 * (p l * (u₂ - u₁ * p l) * (R l - R i₀)) + 2 * R i₀ * (p l * (u₂ - u₁ * p l)) := by
    intro l
    rcases (hlam l).eq_or_lt with hz | hpos
    · have hz' : lam l = 0 := hz.symm
      have e1 : lam l ^ t = 0 := by rw [hz']; exact Real.zero_rpow htne
      have e2 : lam l ^ (t - 1) = 0 := by rw [hz']; exact Real.zero_rpow ht1ne
      have e3 : lam l ^ (2 * t) = 0 := by rw [hz']; exact Real.zero_rpow h2tne
      have e4 : lam l ^ (2 * t - 1) = 0 := by rw [hz']; exact Real.zero_rpow h2t1ne
      have e5 : p l = 0 := by rw [hp, e1]
      rw [e1, e2, e3, e4, e5]
      ring
    · have e1 : lam l ^ t = p l := (hp l).symm
      have e2 : lam l ^ (t - 1) = p l / lam l := by
        rw [hp]
        exact Real.rpow_sub_one hpos.ne' t
      have e4 : lam l ^ (2 * t - 1) = p l ^ 2 / lam l := by
        rw [Real.rpow_sub_one hpos.ne' (2 * t), h2t l]
      rw [e2, e4, h2t l, e1, hR l]
      have hne : lam l ≠ 0 := hpos.ne'
      field_simp
      ring
  -- the two sides differ by twice the weighted sum of the rates
  have h12 : ∑ l, N * lam l ^ t * Real.log (lam l) + ∑ l, t * lam l ^ (t - 1) * mu l =
      ∑ l, (N * lam l ^ t * Real.log (lam l) + t * lam l ^ (t - 1) * mu l) :=
    Finset.sum_add_distrib.symm
  have h34 : ∑ l, 2 * N * lam l ^ (2 * t) * Real.log (lam l) +
        ∑ l, 2 * t * lam l ^ (2 * t - 1) * mu l =
      ∑ l, (2 * N * lam l ^ (2 * t) * Real.log (lam l) + 2 * t * lam l ^ (2 * t - 1) * mu l) :=
    Finset.sum_add_distrib.symm
  have hL : 2 * (∑ l, (N * lam l ^ t * Real.log (lam l) + t * lam l ^ (t - 1) * mu l)) * u₂ =
      ∑ l, 2 * (N * lam l ^ t * Real.log (lam l) + t * lam l ^ (t - 1) * mu l) * u₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have hRt : (∑ l, (2 * N * lam l ^ (2 * t) * Real.log (lam l) +
        2 * t * lam l ^ (2 * t - 1) * mu l)) * u₁ =
      ∑ l, (2 * N * lam l ^ (2 * t) * Real.log (lam l) +
        2 * t * lam l ^ (2 * t - 1) * mu l) * u₁ :=
    Finset.sum_mul _ _ _
  have hmain : 2 * (∑ l, N * lam l ^ t * Real.log (lam l) + ∑ l, t * lam l ^ (t - 1) * mu l) *
        (∑ l, lam l ^ (2 * t)) -
      (∑ l, 2 * N * lam l ^ (2 * t) * Real.log (lam l) +
        ∑ l, 2 * t * lam l ^ (2 * t - 1) * mu l) * (∑ l, lam l ^ t) =
      2 * ∑ l, p l * (u₂ - u₁ * p l) * (R l - R i₀) := by
    rw [hA, hB, h12, h34, hL, hRt, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib,
      ← Finset.mul_sum (a := 2 * R i₀), hsum0, mul_zero, add_zero, ← Finset.mul_sum]
  have hneg : ∑ l, p l * (u₂ - u₁ * p l) * (R l - R i₀) ≤ 0 := by
    refine Finset.sum_nonpos fun l _ ↦ ?_
    by_cases hl : l = i₀
    · rw [hl, sub_self, mul_zero]
    · rcases (hlam l).eq_or_lt with hz | hpos
      · have e1 : p l = 0 := by
          rw [hp, ← hz]
          exact Real.zero_rpow htne
        rw [e1, zero_mul, zero_mul]
      · have hWl : 0 ≤ p l * (u₂ - u₁ * p l) := mul_nonneg (hp0 l) (hW l hl)
        have hlog : 0 ≤ Real.log (lam i₀ / lam l) :=
          Real.log_nonneg ((one_le_div hpos).mpr (htop l))
        have hlogdiv : Real.log (lam i₀ / lam l) = Real.log (lam i₀) - Real.log (lam l) :=
          Real.log_div h0.ne' hpos.ne'
        have h1 := hrate l hl hpos
        have h2 : R l - R i₀ = -(N * Real.log (lam i₀ / lam l)) +
            t * (mu l / lam l - mu i₀ / lam i₀) := by
          rw [hR l, hR i₀, hlogdiv]
          ring
        have h3 : t * (mu l / lam l - mu i₀ / lam i₀) ≤ t * (g * Real.log (lam i₀ / lam l)) :=
          mul_le_mul_of_nonneg_left h1 ht0
        have h4 := mul_le_mul_of_nonneg_right htg hlog
        have hRdiff : R l - R i₀ ≤ 0 := by
          rw [h2]
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hWl hRdiff
  linarith [hmain, hneg]

/-! ## Part C3. The defect at the moving time does not rise -/

/-- The power sum of the family at the path parameter `s`, with the real exponent `c (1 + s)`. -/
def pathPowSum {S : ℝ → Matrix I I ℝ} (hH : ∀ s, (S s).IsHermitian) (c s : ℝ) : ℝ :=
  ∑ k, ((hH s).eigenvalues k) ^ (c * (1 + s))

/-- The slope of the power sum along the path. -/
def pathPowSumSlope {S : ℝ → Matrix I I ℝ} (hH : ∀ s, (S s).IsHermitian) (S' : Matrix I I ℝ)
    (c s : ℝ) : ℝ :=
  ∑ l, c * ((hH s).eigenvalues l) ^ (c * (1 + s)) * Real.log ((hH s).eigenvalues l) +
    ∑ l, c * (1 + s) * ((hH s).eigenvalues l) ^ (c * (1 + s) - 1) * rayleighDiag (hH s) S' l

/-- The defect at the moving time: `2 log Σ λ^t − log Σ λ^(2t)` at `t = N (1 + s)`. -/
def pathDefect {S : ℝ → Matrix I I ℝ} (hH : ∀ s, (S s).IsHermitian) (N s : ℝ) : ℝ :=
  2 * Real.log (pathPowSum hH N s) - Real.log (pathPowSum hH (2 * N) s)

lemma pathPowSum_pos {S : ℝ → Matrix I I ℝ} (hH : ∀ s, (S s).IsHermitian)
    (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k) {s : ℝ} {i₀ : I}
    (h0 : 0 < (hH s).eigenvalues i₀) (c : ℝ) : 0 < pathPowSum hH c s :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _)
    (Finset.single_le_sum (f := fun k ↦ ((hH s).eigenvalues k) ^ (c * (1 + s)))
      (fun k _ ↦ Real.rpow_nonneg (hpsd s k) _) (Finset.mem_univ i₀))

lemma hasDerivAt_pathDefect {S : ℝ → Matrix I I ℝ} {S' : Matrix I I ℝ} {s₀ : ℝ}
    (hS : ∀ i j, HasDerivAt (fun s ↦ S s i j) (S' i j) s₀)
    (hH : ∀ s, (S s).IsHermitian) (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N : ℝ} (hc : 3 ≤ N * (1 + s₀)) (hc2 : 3 ≤ 2 * N * (1 + s₀)) {i₀ : I}
    (h0 : 0 < (hH s₀).eigenvalues i₀) :
    HasDerivAt (pathDefect hH N)
      (2 * (pathPowSumSlope hH S' N s₀ / pathPowSum hH N s₀) -
        pathPowSumSlope hH S' (2 * N) s₀ / pathPowSum hH (2 * N) s₀) s₀ := by
  have h1 : HasDerivAt (pathPowSum hH N) (pathPowSumSlope hH S' N s₀) s₀ :=
    hasDerivAt_rpowSum (c := N) hS hH hpsd hc
  have h2 : HasDerivAt (pathPowSum hH (2 * N)) (pathPowSumSlope hH S' (2 * N) s₀) s₀ :=
    hasDerivAt_rpowSum (c := 2 * N) hS hH hpsd hc2
  have hp1 := pathPowSum_pos hH hpsd h0 N
  have hp2 := pathPowSum_pos hH hpsd h0 (2 * N)
  exact ((h1.log hp1.ne').const_mul 2).sub (h2.log hp2.ne')

lemma pathDefect_slope_nonpos {S : ℝ → Matrix I I ℝ} {S' : Matrix I I ℝ} {s₀ : ℝ}
    (hH : ∀ s, (S s).IsHermitian) (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N g : ℝ} (hN : 1 < N * (1 + s₀)) (htg : N * (1 + s₀) * g ≤ N) {i₀ : I}
    (h0 : 0 < (hH s₀).eigenvalues i₀)
    (htop : ∀ l, (hH s₀).eigenvalues l ≤ (hH s₀).eigenvalues i₀)
    (hrate : ∀ l, l ≠ i₀ → 0 < (hH s₀).eigenvalues l →
      rayleighDiag (hH s₀) S' l / (hH s₀).eigenvalues l -
        rayleighDiag (hH s₀) S' i₀ / (hH s₀).eigenvalues i₀ ≤
        g * Real.log ((hH s₀).eigenvalues i₀ / (hH s₀).eigenvalues l))
    (hcold : pathDefect hH N s₀ ≤ Real.log (3 / 2)) :
    2 * (pathPowSumSlope hH S' N s₀ / pathPowSum hH N s₀) -
        pathPowSumSlope hH S' (2 * N) s₀ / pathPowSum hH (2 * N) s₀ ≤ 0 := by
  have hu₁ := pathPowSum_pos hH hpsd h0 N
  have hu₂ := pathPowSum_pos hH hpsd h0 (2 * N)
  have he : 2 * N * (1 + s₀) = 2 * (N * (1 + s₀)) := by ring
  -- the cold condition without logarithms
  have hcold' : pathPowSum hH N s₀ ^ 2 ≤ 3 / 2 * pathPowSum hH (2 * N) s₀ := by
    have h1 : Real.log (pathPowSum hH N s₀ ^ 2) ≤
        Real.log (3 / 2 * pathPowSum hH (2 * N) s₀) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hu₂.ne']
      unfold pathDefect at hcold
      push_cast
      linarith
    exact (Real.log_le_log_iff (pow_pos hu₁ 2) (mul_pos (by norm_num) hu₂)).mp h1
  have hC2 := moving_defect_slope_nonpos (fun l ↦ (hH s₀).eigenvalues l)
    (fun l ↦ rayleighDiag (hH s₀) S' l) i₀ (N := N) (t := N * (1 + s₀)) (g := g)
    (hpsd s₀) htop h0 hN htg hrate
    (by
      have h := hcold'
      unfold pathPowSum at h
      rw [he] at h
      exact h)
  have hkey : 2 * pathPowSumSlope hH S' N s₀ * pathPowSum hH (2 * N) s₀ ≤
      pathPowSumSlope hH S' (2 * N) s₀ * pathPowSum hH N s₀ := by
    unfold pathPowSumSlope pathPowSum
    rw [he]
    exact hC2
  have hform : 2 * (pathPowSumSlope hH S' N s₀ / pathPowSum hH N s₀) -
      pathPowSumSlope hH S' (2 * N) s₀ / pathPowSum hH (2 * N) s₀ =
      (2 * pathPowSumSlope hH S' N s₀ * pathPowSum hH (2 * N) s₀ -
        pathPowSumSlope hH S' (2 * N) s₀ * pathPowSum hH N s₀) /
        (pathPowSum hH N s₀ * pathPowSum hH (2 * N) s₀) := by
    field_simp
  rw [hform]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hu₁ hu₂).le

/-- **C3 (`pathDefect_one_le_zero`).** Along a path of real symmetric matrices with non-negative
    eigenvalues, entrywise differentiable on `[0, 1]`, with the one-sided rates of constant `g`,
    `2 g ≤ 1`, and a start below `log (3/2)`: the defect at the moving time `N (1 + s)` is at the
    end of the path at most its value at the start.  No bound of the defect at the half time is
    asked, and no level is followed. -/
theorem pathDefect_one_le_zero {S S' : ℝ → Matrix I I ℝ}
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun x ↦ S x i j) (S' s i j) s)
    (hH : ∀ s, (S s).IsHermitian) (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N g : ℝ} (hN : 3 ≤ N) (hg : 2 * g ≤ 1)
    (hrates : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : I, 0 < (hH s).eigenvalues i₀ ∧
      (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
      ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
        rayleighDiag (hH s) (S' s) l / (hH s).eigenvalues l -
          rayleighDiag (hH s) (S' s) i₀ / (hH s).eigenvalues i₀ ≤
          g * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l))
    (hcold0 : pathDefect hH N 0 < Real.log (3 / 2)) :
    pathDefect hH N 1 ≤ pathDefect hH N 0 := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (pathDefect hH N)
      (2 * (pathPowSumSlope hH (S' s) N s / pathPowSum hH N s) -
        pathPowSumSlope hH (S' s) (2 * N) s / pathPowSum hH (2 * N) s) s := by
    intro s hs
    obtain ⟨i₀, h0, -, -⟩ := hrates s hs
    have hNs : 0 ≤ N * s := mul_nonneg hN0 hs.1
    exact hasDerivAt_pathDefect (hS s hs) hH hpsd (by linarith) (by linarith) h0
  have key : ∀ ε : ℝ, 0 < ε → pathDefect hH N 0 + ε ≤ Real.log (3 / 2) →
      pathDefect hH N 1 ≤ pathDefect hH N 0 + ε := by
    intro ε hε hεle
    have hBd : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ pathDefect hH N 0 + ε * s) ε x := fun x ↦ by
      simpa using ((hasDerivAt_id x).const_mul ε).const_add (pathDefect hH N 0)
    have h := image_le_of_deriv_right_lt_deriv_boundary'
      (f := pathDefect hH N)
      (f' := fun s ↦ 2 * (pathPowSumSlope hH (S' s) N s / pathPowSum hH N s) -
        pathPowSumSlope hH (S' s) (2 * N) s / pathPowSum hH (2 * N) s)
      (a := 0) (b := 1)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (B := fun s : ℝ ↦ pathDefect hH N 0 + ε * s) (B' := fun _ ↦ ε)
      (by simp)
      (fun s _ ↦ (hBd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hBd s).hasDerivWithinAt)
      (by
        intro x hx heq
        obtain ⟨i₀, h0, htop, hrate⟩ := hrates x ⟨hx.1, hx.2.le⟩
        have hNx : 0 ≤ N * x := mul_nonneg hN0 hx.1
        have hcoldx : pathDefect hH N x ≤ Real.log (3 / 2) := by
          have hεx : ε * x ≤ ε := by nlinarith [hx.2, hx.1]
          linarith
        have htg : N * (1 + x) * g ≤ N := by
          rcases le_or_gt 0 g with hg0 | hg0
          · have h1 : N * g * (1 + x) ≤ N * g * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hN0 hg0)
            have h2 : N * (2 * g) ≤ N * 1 := mul_le_mul_of_nonneg_left hg hN0
            linarith
          · have h1 : N * (1 + x) * g ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN0 (by linarith [hx.1])) hg0.le
            linarith
        have hslope := pathDefect_slope_nonpos (S' := S' x) hH hpsd (by linarith) htg h0 htop
          hrate hcoldx
        linarith)
    have h1 := h (Set.right_mem_Icc.mpr zero_le_one)
    simpa using h1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgap : 0 < Real.log (3 / 2) - pathDefect hH N 0 := sub_pos.mpr hcold0
  have hmin : 0 < min ε (Real.log (3 / 2) - pathDefect hH N 0) := lt_min hε hgap
  have h := key _ hmin (by linarith [min_le_right ε (Real.log (3 / 2) - pathDefect hH N 0)])
  linarith [min_le_left ε (Real.log (3 / 2) - pathDefect hH N 0)]

end

end Aperanton.MovingTimeDefectOneSidedRatesRung4D
