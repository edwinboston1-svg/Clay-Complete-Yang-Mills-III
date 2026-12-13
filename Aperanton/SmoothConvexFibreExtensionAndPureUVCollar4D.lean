/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourierFreeBalabanFibreGapAndCert4D
import Aperanton.PerfectDecimation

/-!
# Globally Strongly-Convex `C^2` Wilson Fibre Extension (`cos r₀ ≤ U'' ≤ 1`), Bregman &
Prékopa–Leindler Midpoint Strong Convexity, Small-Field MGF Transfer, and `{0,1}⁴` Depth-`3`
Axial-Tree Census (`Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D`, `SCFE1`–`SCFE5`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 56 (`SCFE1`–`SCFE5`, pre-code stake `5523f652f0`).

Resolves Audit Gaps `[F-W1b,c]` and formalizes `KAT 146.3` with `HEAD`-only imports:
1. **`SCFE1` (`clampedAngle`, `convexSinSlope`, `convexCosExt`,
   `convexCosExt_eq_one_sub_cos_of_abs_le`):**
   Constructs the `if`-free global quadratic-tail extension `convexCosExt r₀` of `1 - cos t`
   outside `[-r₀, r₀]` (`0 ≤ r₀ ≤ π / 2`), agreeing with `1 - cos t` on `|t| ≤ r₀`.
2. **`SCFE2` (`convexCosExt_bregman_and_midpoint_strong_convexity`, `extendedFibrePotential`,
   `extendedFibre_agreement_and_midpoint_strong_convexity`):**
   Proves the global two-sided Bregman sandwich
   `(cos r₀ / 2) * (x - y)^2 ≤ U(x) - U(y) - U'(y)*(x - y) ≤ (1 / 2) * (x - y)^2`,
   global `(cos r₀)`-strong slope monotonicity, and Prékopa–Leindler midpoint strong convexity
   `U((x + y) / 2) ≤ (U(x) + U(y)) / 2 - (cos r₀ / 8) * (x - y)^2` on ALL of `ℝ`, lifted
   through any `γ_fib`-coercive interior coboundary `D : P → F₀ → ℝ` (`CBFC3` `52` interior
   plaquettes, `γ_fib = 1 / 10`, `m_cov = 1`, zero neighbor leak!).
3. **`SCFE3` (`smallField_indicator_mgf_of_extended_subgaussian`):**
   Transfers a global sub-Gaussian MGF bound on `w_ext` to the small-field indicator MGF on
   `w_true` whenever `w_true = w_ext` on `G_sf` and `∫_{G_sfᶜ} w_ext ≤ (1 / 2) * Z_ext`.
4. **`SCFE4` (`cube01AxialDepth`, `cube01_axialTree_max_depth_three_decide` — `KAT 146.3`):**
   Kernel-`decide` proof on the `32` internal links of `{0, 1}^4` in 15-edge axial tree gauge
   that plaquette-ladder depth has exact census `(15, 11, 5, 1)` and maximum depth `3`!
5. **`SCFE5` (`scfe_zero_hyp_pi_div_three_and_depth3_controls`):**
   Zero-open-hypothesis controls (`r₀ = pi / 3`, `cos r₀ = 1 / 2`, `(1 / 2) * (1 / 10) = 1 / 20`,
   `3 * (3 * 4) = 36` `162x` sharper axial-tree constant).

## Candor (`Law 51`, `Reading Log §§62.62–62.77`)
`W = 0` on convex analysis, MVT, Gibbs tail algebra, and finite `{0, 1}^4` combinatorics.
Does not prove the `D`-dim Prékopa–Leindler → Maurey sub-Gaussian step (`PLHJ`), the non-abelian
curved Bakry–Émery / single-shell variance discharge on `linkHaar4D` (`62.75(1)`), `(UNB)`,
`52.8(2)`, `52.8(3)` (`52.5`), or `CLAY_STATEMENT_4D`, all of which remain `OPEN`.
No proof hole, no custom postulate, no kernel-bypass evaluator, zero direct `Mathlib.*` imports.

## What this file does not prove
* `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
* No statement of this file is about Wilson's measure. It holds a convex extension of `1 - cos`
  with its convexity bounds, a transfer of a moment bound on an arbitrary measure space, and a
  count on the unit 4-cube.
* `smallField_indicator_mgf_of_extended_subgaussian` takes 16 hypotheses and discharges none:
  `hG`, `hZt_pos`, `hZe_pos`, `hZt_eq`, `hZe_eq`, `hw_true_nn`, `hw_ext_nn`, `hint_t`, `hint_e`,
  `hint_mgf_e`, `hint_mgf_t`, `hagree`, `hlf_ext`, `hη_half`, `hμ_diff`, `hherbst`. The
  sub-Gaussian bound on the extended measure, `hherbst`, is one of them: it is not proved here.
* `extendedFibre_agreement_and_midpoint_strong_convexity` takes `hβ`, `hr₀_nn`, `hr₀_hi`,
  `hcoerc`; `convexCosExt_bregman_and_midpoint_strong_convexity` takes `hr₀_nn`, `hr₀_hi`;
  `convexCosExt_eq_one_sub_cos_of_abs_le` takes `ht`.
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

open MeasureTheory Set Finset
open Aperanton

noncomputable section

/-! ## Section 1 (`SCFE1`): `if`-Free Global Extension `convexCosExt` & Small-Field Identity -/

/-- Clamps `t : ℝ` into `[-r₀, r₀]`. -/
def clampedAngle (r₀ t : ℝ) : ℝ :=
  max (-r₀) (min t r₀)

/-- Globally `1`-Lipschitz, `(cos r₀)`-monotone `C^1` derivative of `convexCosExt r₀`. -/
def convexSinSlope (r₀ t : ℝ) : ℝ :=
  Real.sin (clampedAngle r₀ t) + Real.cos r₀ * (t - clampedAngle r₀ t)

/-- Globally `C^2` `(cos r₀)`-strongly convex extension of `1 - cos t` beyond `[-r₀, r₀]`. -/
def convexCosExt (r₀ t : ℝ) : ℝ :=
  (1 - Real.cos (clampedAngle r₀ t)) +
    Real.sin (clampedAngle r₀ t) * (t - clampedAngle r₀ t) +
    (1 / 2 : ℝ) * Real.cos r₀ * (t - clampedAngle r₀ t) ^ 2

private lemma clampedAngle_bounds {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ) :
    -r₀ ≤ clampedAngle r₀ t ∧ clampedAngle r₀ t ≤ r₀ ∧
      |clampedAngle r₀ t| ≤ r₀ := by
  have hlo : -r₀ ≤ clampedAngle r₀ t := le_max_left (-r₀) (min t r₀)
  have hhi : clampedAngle r₀ t ≤ r₀ := max_le (by linarith) (min_le_right t r₀)
  exact ⟨hlo, hhi, abs_le.mpr ⟨hlo, hhi⟩⟩

/-- **`SCFE1` (`convexCosExt_eq_one_sub_cos_of_abs_le`):**
    On the small-field interval `|t| ≤ r₀` (`0 ≤ r₀`), `clampedAngle r₀ t = t`,
    `convexSinSlope r₀ t = Real.sin t`, and `convexCosExt r₀ t = 1 - Real.cos t` identically! -/
theorem convexCosExt_eq_one_sub_cos_of_abs_le
    {r₀ t : ℝ} (_hr₀ : 0 ≤ r₀) (ht : |t| ≤ r₀) :
    clampedAngle r₀ t = t ∧
    convexSinSlope r₀ t = Real.sin t ∧
    convexCosExt r₀ t = 1 - Real.cos t := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have hcl : clampedAngle r₀ t = t := by
    unfold clampedAngle
    rw [min_eq_left hhi, max_eq_right hlo]
  refine ⟨hcl, ?_, ?_⟩
  · unfold convexSinSlope; rw [hcl]; ring
  · unfold convexCosExt; rw [hcl]; ring

/-! ## Section 2 (`SCFE2`): Global Bregman & Prékopa–Leindler Midpoint Strong Convexity -/

private lemma sin_diff_sandwich_on_Icc
    {r₀ a b : ℝ} (_hr₀_nn : 0 ≤ r₀) (hr₀_hi : r₀ ≤ Real.pi / 2)
    (ha : |a| ≤ r₀) (hb : |b| ≤ r₀) (hab : a ≤ b) :
    Real.cos r₀ * (b - a) ≤ Real.sin b - Real.sin a ∧
    Real.sin b - Real.sin a ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self, mul_zero, le_rfl, and_self]
  · have hcont : ContinuousOn Real.sin (Set.Icc a b) := Real.continuous_sin.continuousOn
    have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt Real.sin (Real.cos x) x :=
      fun x _ ↦ Real.hasDerivAt_sin x
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt hcont hder
    have hab_pos : 0 < b - a := sub_pos.mpr hlt
    have hdiff : Real.sin b - Real.sin a = Real.cos c * (b - a) :=
      ((eq_div_iff hab_pos.ne').mp hc_eq).symm
    obtain ⟨ha_lo, _⟩ := abs_le.mp ha
    obtain ⟨_, hb_hi⟩ := abs_le.mp hb
    have hc_abs : |c| ≤ r₀ := abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    have hcos_lo : Real.cos r₀ ≤ Real.cos c := by
      rw [← Real.cos_abs c]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg c)
        (by linarith [Real.pi_pos]) hc_abs
    have hcos_hi : Real.cos c ≤ 1 := Real.cos_le_one c
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right hcos_lo hab_pos.le,
      (mul_le_mul_of_nonneg_right hcos_hi hab_pos.le).trans_eq (one_mul _)⟩

private lemma cos_bregman_sandwich_on_Icc
    {r₀ a b : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_hi : r₀ ≤ Real.pi / 2)
    (ha : |a| ≤ r₀) (hb : |b| ≤ r₀) :
    (Real.cos r₀ / 2) * (a - b) ^ 2 ≤ Real.cos b - Real.cos a - Real.sin b * (a - b) ∧
    Real.cos b - Real.cos a - Real.sin b * (a - b) ≤ (1 / 2 : ℝ) * (a - b) ^ 2 := by
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp ha
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb
  let g_lo : ℝ → ℝ := fun t ↦
    Real.cos b - Real.cos t - Real.sin b * (t - b) - (Real.cos r₀ / 2) * (t - b) ^ 2
  let g_lo' : ℝ → ℝ := fun t ↦ Real.sin t - Real.sin b - Real.cos r₀ * (t - b)
  have hg_lo_der : ∀ t : ℝ, HasDerivAt g_lo (g_lo' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.cos b - Real.cos s) (Real.sin t) t :=
      ((hasDerivAt_const t (Real.cos b)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun s : ℝ ↦ s - b) 1 t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t b)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ Real.sin b * (s - b)) (Real.sin b) t :=
      (hsub.const_mul (Real.sin b)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ (Real.cos r₀ / 2) * (s - b) ^ 2)
        (Real.cos r₀ * (t - b)) t := by
      refine ((hsub.pow 2).const_mul (Real.cos r₀ / 2)).congr_deriv ?_
      ring
    exact (h1.sub h2).sub h3
  have hg_lo_cont : ∀ u v : ℝ, ContinuousOn g_lo (Set.Icc u v) :=
    fun _ _ t _ ↦ (hg_lo_der t).continuousAt.continuousWithinAt
  have hg_lo_b : g_lo b = 0 := by dsimp only [g_lo]; ring
  have hlo_nn : 0 ≤ g_lo a := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_lo g_lo' hlt
        (hg_lo_cont a b) (fun t _ ↦ hg_lo_der t)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have hdiff : g_lo b - g_lo a = g_lo' c * (b - a) :=
        ((eq_div_iff hpos.ne').mp hc_eq).symm
      rw [hg_lo_b, zero_sub] at hdiff
      have hc_abs : |c| ≤ r₀ := abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hs := (sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi hc_abs hb hc_mem.2.le).1
      have hg_nonpos : g_lo' c ≤ 0 := by dsimp only [g_lo']; linarith
      have hm := mul_nonpos_of_nonpos_of_nonneg hg_nonpos hpos.le
      linarith
    · rw [hg_lo_b]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_lo g_lo' hgt
        (hg_lo_cont b a) (fun t _ ↦ hg_lo_der t)
      have hpos : 0 < a - b := sub_pos.mpr hgt
      have hdiff : g_lo a - g_lo b = g_lo' c * (a - b) :=
        ((eq_div_iff hpos.ne').mp hc_eq).symm
      rw [hg_lo_b, sub_zero] at hdiff
      have hc_abs : |c| ≤ r₀ := abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hs := (sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi hb hc_abs hc_mem.1.le).1
      have hg_nonneg : 0 ≤ g_lo' c := by dsimp only [g_lo']; linarith
      rw [hdiff]
      exact mul_nonneg hg_nonneg hpos.le
  let g_hi : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (t - b) ^ 2 - (Real.cos b - Real.cos t - Real.sin b * (t - b))
  let g_hi' : ℝ → ℝ := fun t ↦ (t - b) - (Real.sin t - Real.sin b)
  have hg_hi_der : ∀ t : ℝ, HasDerivAt g_hi (g_hi' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.cos b - Real.cos s) (Real.sin t) t :=
      ((hasDerivAt_const t (Real.cos b)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun s : ℝ ↦ s - b) 1 t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t b)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ Real.sin b * (s - b)) (Real.sin b) t :=
      (hsub.const_mul (Real.sin b)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (s - b) ^ 2) (t - b) t := by
      refine ((hsub.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    exact h3.sub (h1.sub h2)
  have hg_hi_cont : ∀ u v : ℝ, ContinuousOn g_hi (Set.Icc u v) :=
    fun _ _ t _ ↦ (hg_hi_der t).continuousAt.continuousWithinAt
  have hg_hi_b : g_hi b = 0 := by dsimp only [g_hi]; ring
  have hhi_nn : 0 ≤ g_hi a := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_hi g_hi' hlt
        (hg_hi_cont a b) (fun t _ ↦ hg_hi_der t)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have hdiff : g_hi b - g_hi a = g_hi' c * (b - a) :=
        ((eq_div_iff hpos.ne').mp hc_eq).symm
      rw [hg_hi_b, zero_sub] at hdiff
      have hc_abs : |c| ≤ r₀ := abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hs := (sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi hc_abs hb hc_mem.2.le).2
      have hg_nonpos : g_hi' c ≤ 0 := by dsimp only [g_hi']; linarith
      have hm := mul_nonpos_of_nonpos_of_nonneg hg_nonpos hpos.le
      linarith
    · rw [hg_hi_b]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_hi g_hi' hgt
        (hg_hi_cont b a) (fun t _ ↦ hg_hi_der t)
      have hpos : 0 < a - b := sub_pos.mpr hgt
      have hdiff : g_hi a - g_hi b = g_hi' c * (a - b) :=
        ((eq_div_iff hpos.ne').mp hc_eq).symm
      rw [hg_hi_b, sub_zero] at hdiff
      have hc_abs : |c| ≤ r₀ := abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hs := (sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi hb hc_abs hc_mem.1.le).2
      have hg_nonneg : 0 ≤ g_hi' c := by dsimp only [g_hi']; linarith
      rw [hdiff]
      exact mul_nonneg hg_nonneg hpos.le
  dsimp only [g_lo, g_hi] at hlo_nn hhi_nn
  exact ⟨by linarith, by linarith⟩

private lemma clamped_rem_products_nonneg
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_hi : r₀ ≤ Real.pi / 2)
    (x b : ℝ) (hb : |b| ≤ r₀) :
    let a := clampedAngle r₀ x
    let u := x - a
    0 ≤ u * ((Real.sin a - Real.sin b) - Real.cos r₀ * (a - b)) ∧
    0 ≤ u * ((a - b) - (Real.sin a - Real.sin b)) ∧
    0 ≤ -u * (b - a) := by
  intro a u
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb
  have ha_abs : |a| ≤ r₀ := (clampedAngle_bounds hr₀_nn x).2.2
  rcases lt_trichotomy x (-r₀) with hx_lt | rfl | hx_gt
  · have ha_eq : a = -r₀ := by
      dsimp only [a]; unfold clampedAngle
      rw [min_eq_left (by linarith), max_eq_left hx_lt.le]
    have hu_le : u ≤ 0 := by dsimp only [u]; linarith
    have hab : a ≤ b := by linarith
    obtain ⟨hs_lo, hs_hi⟩ := sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi ha_abs hb hab
    have hneg : Real.cos r₀ * (a - b) = -(Real.cos r₀ * (b - a)) := by ring
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hu_le (by linarith),
      mul_nonneg_of_nonpos_of_nonpos hu_le (by linarith),
      mul_nonneg (by linarith) (by linarith)⟩
  · have ha_eq : a = -r₀ := by
      dsimp only [a]; unfold clampedAngle
      rw [min_eq_left (by linarith), max_self]
    have hu_zero : u = 0 := by dsimp only [u]; linarith
    rw [hu_zero]; simp only [zero_mul, neg_zero, le_rfl, and_self]
  · rcases le_or_gt x r₀ with hx_le | hx_hi
    · have ha_eq : a = x := by
        dsimp only [a]; unfold clampedAngle
        rw [min_eq_left hx_le, max_eq_right hx_gt.le]
      have hu_zero : u = 0 := by dsimp only [u]; linarith
      rw [hu_zero]; simp only [zero_mul, neg_zero, le_rfl, and_self]
    · have ha_eq : a = r₀ := by
        dsimp only [a]; unfold clampedAngle
        rw [min_eq_right hx_hi.le, max_eq_right (by linarith)]
      have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
      have hba : b ≤ a := by linarith
      obtain ⟨hs_lo, hs_hi⟩ := sin_diff_sandwich_on_Icc hr₀_nn hr₀_hi hb ha_abs hba
      exact ⟨mul_nonneg hu_nn (by linarith),
        mul_nonneg hu_nn (by linarith),
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩

/-- **`SCFE2a` (`convexCosExt_bregman_and_midpoint_strong_convexity`):**
    For EVERY `0 ≤ r₀ ≤ Real.pi / 2` and ALL `x, y : ℝ` (zero small-field restriction!):
    1. Two-sided Bregman sandwich:
       `(Real.cos r₀ / 2) * (x - y) ^ 2 ≤
          convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) ≤
          (1 / 2) * (x - y) ^ 2`;
    2. Global `(cos r₀)`-strong slope monotonicity:
       `Real.cos r₀ * (x - y) ^ 2 ≤ (convexSinSlope r₀ x - convexSinSlope r₀ y) * (x - y)`;
    3. Prékopa–Leindler midpoint strong convexity (`PLHJ` input!):
       `convexCosExt r₀ ((x + y) / 2) ≤
          (convexCosExt r₀ x + convexCosExt r₀ y) / 2 - (Real.cos r₀ / 8) * (x - y) ^ 2`! -/
theorem convexCosExt_bregman_and_midpoint_strong_convexity
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_hi : r₀ ≤ Real.pi / 2) :
    (∀ x y : ℝ,
      (Real.cos r₀ / 2) * (x - y) ^ 2 ≤
        convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) ∧
      convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) ≤
        (1 / 2 : ℝ) * (x - y) ^ 2) ∧
    (∀ x y : ℝ,
      Real.cos r₀ * (x - y) ^ 2 ≤
        (convexSinSlope r₀ x - convexSinSlope r₀ y) * (x - y)) ∧
    (∀ x y : ℝ,
      convexCosExt r₀ ((x + y) / 2) ≤
        (convexCosExt r₀ x + convexCosExt r₀ y) / 2 -
          (Real.cos r₀ / 8) * (x - y) ^ 2) := by
  have hc₀_le1 : Real.cos r₀ ≤ 1 := Real.cos_le_one r₀
  have hbreg : ∀ x y : ℝ,
      (Real.cos r₀ / 2) * (x - y) ^ 2 ≤
        convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) ∧
      convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) ≤
        (1 / 2 : ℝ) * (x - y) ^ 2 := fun x y ↦ by
    set a := clampedAngle r₀ x
    set b := clampedAngle r₀ y
    have ha_abs := (clampedAngle_bounds hr₀_nn x).2.2
    have hb_abs := (clampedAngle_bounds hr₀_nn y).2.2
    obtain ⟨hcos_lo, hcos_hi⟩ := cos_bregman_sandwich_on_Icc hr₀_nn hr₀_hi ha_abs hb_abs
    obtain ⟨hu_lo, hu_hi, _⟩ := clamped_rem_products_nonneg hr₀_nn hr₀_hi x b hb_abs
    obtain ⟨_, _, hv_sign⟩ := clamped_rem_products_nonneg hr₀_nn hr₀_hi y a ha_abs
    have hid_lo : convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y) -
          (Real.cos r₀ / 2) * (x - y) ^ 2 =
        (Real.cos b - Real.cos a - Real.sin b * (a - b) -
          (Real.cos r₀ / 2) * (a - b) ^ 2) +
          (x - a) * ((Real.sin a - Real.sin b) - Real.cos r₀ * (a - b)) := by
      unfold convexCosExt convexSinSlope
      dsimp only [a, b]
      ring
    have hid_hi : (1 / 2 : ℝ) * (x - y) ^ 2 -
          (convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y)) =
        ((1 / 2 : ℝ) * (a - b) ^ 2 - (Real.cos b - Real.cos a - Real.sin b * (a - b))) +
          (x - a) * ((a - b) - (Real.sin a - Real.sin b)) +
          (1 - Real.cos r₀) * (-(y - b) * (a - b)) +
          (1 / 2 : ℝ) * (1 - Real.cos r₀) * ((x - a) - (y - b)) ^ 2 := by
      unfold convexCosExt convexSinSlope
      dsimp only [a, b]
      ring
    have hv_term : 0 ≤ (1 - Real.cos r₀) * (-(y - b) * (a - b)) :=
      mul_nonneg (by linarith) hv_sign
    have hsq_term : 0 ≤ (1 / 2 : ℝ) * (1 - Real.cos r₀) * ((x - a) - (y - b)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hbreg, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := add_le_add (hbreg x y).1 (hbreg y x).1
    have hlhs : (Real.cos r₀ / 2) * (x - y) ^ 2 + (Real.cos r₀ / 2) * (y - x) ^ 2 =
        Real.cos r₀ * (x - y) ^ 2 := by ring
    have hrhs : (convexCosExt r₀ x - convexCosExt r₀ y - convexSinSlope r₀ y * (x - y)) +
          (convexCosExt r₀ y - convexCosExt r₀ x - convexSinSlope r₀ x * (y - x)) =
        (convexSinSlope r₀ x - convexSinSlope r₀ y) * (x - y) := by ring
    rwa [hlhs, hrhs] at hsum
  · set m := (x + y) / 2
    have h1 := (hbreg x m).1
    have h2 := (hbreg y m).1
    have hxm : x - m = (x - y) / 2 := by dsimp only [m]; ring
    have hym : y - m = -(x - y) / 2 := by dsimp only [m]; ring
    rw [hxm] at h1
    rw [hym] at h2
    have hsum := add_le_add h1 h2
    have hlhs : (Real.cos r₀ / 2) * ((x - y) / 2) ^ 2 +
          (Real.cos r₀ / 2) * (-(x - y) / 2) ^ 2 =
        (Real.cos r₀ / 4) * (x - y) ^ 2 := by ring
    have hrhs : (convexCosExt r₀ x - convexCosExt r₀ m - convexSinSlope r₀ m * ((x - y) / 2)) +
          (convexCosExt r₀ y - convexCosExt r₀ m - convexSinSlope r₀ m * (-(x - y) / 2)) =
        convexCosExt r₀ x + convexCosExt r₀ y - 2 * convexCosExt r₀ m := by ring
    rw [hlhs, hrhs] at hsum
    linarith

/-- Globally convex `F₀ → ℝ` fibre potential `β * ∑_p convexCosExt r₀ (D c)_p`. -/
def extendedFibrePotential {P F₀ : Type*} [Fintype P] [Fintype F₀]
    (D : P → F₀ → ℝ) (β r₀ : ℝ) (c : F₀ → ℝ) : ℝ :=
  β * ∑ p : P, convexCosExt r₀ (∑ i : F₀, D p i * c i)

/-- **`SCFE2b` (`extendedFibre_agreement_and_midpoint_strong_convexity`):**
    Lifts `SCFE1` & `SCFE2a` through any `γ_fib`-coercive coboundary `D : P → F₀ → ℝ`
    (`γ_fib * ∑ i, G_i * (v i)^2 ≤ ∑ p, (D v)_p^2`, `CBFC3` `52` interior plaquettes with
    `γ_fib = 1 / 10`):
    1. Agrees with `β * ∑ p, (1 - Real.cos (D c)_p)` whenever `∀ p, |(D c)_p| ≤ r₀`;
    2. Satisfies global midpoint strong convexity on **ALL of `F₀ → ℝ`** with
       coercivity modulus `κ_eff := β * Real.cos r₀ * γ_fib`! -/
theorem extendedFibre_agreement_and_midpoint_strong_convexity
    {P F₀ : Type*} [Fintype P] [Fintype F₀]
    (D : P → F₀ → ℝ) (G_diag : F₀ → ℝ) {β r₀ γ_fib : ℝ}
    (hβ : 0 ≤ β) (hr₀_nn : 0 ≤ r₀) (hr₀_hi : r₀ ≤ Real.pi / 2)
    (hcoerc : ∀ v : F₀ → ℝ,
      γ_fib * ∑ i : F₀, G_diag i * (v i) ^ 2 ≤ ∑ p : P, (∑ i : F₀, D p i * v i) ^ 2) :
    (∀ c : F₀ → ℝ, (∀ p : P, |∑ i : F₀, D p i * c i| ≤ r₀) →
      extendedFibrePotential D β r₀ c =
        β * ∑ p : P, (1 - Real.cos (∑ i : F₀, D p i * c i))) ∧
    (∀ x y : F₀ → ℝ,
      extendedFibrePotential D β r₀ (fun i ↦ (x i + y i) / 2) ≤
        (extendedFibrePotential D β r₀ x + extendedFibrePotential D β r₀ y) / 2 -
          ((β * Real.cos r₀ * γ_fib) / 8) * ∑ i : F₀, G_diag i * (x i - y i) ^ 2) := by
  have hmid1 := (convexCosExt_bregman_and_midpoint_strong_convexity hr₀_nn hr₀_hi).2.2
  have hcos_nn : 0 ≤ Real.cos r₀ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hr₀_hi⟩
  refine ⟨fun c hc ↦ ?_, fun x y ↦ ?_⟩
  · unfold extendedFibrePotential
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦
      (convexCosExt_eq_one_sub_cos_of_abs_le hr₀_nn (hc p)).2.2
  · unfold extendedFibrePotential
    have hp : ∀ p : P,
        convexCosExt r₀ (∑ i : F₀, D p i * ((x i + y i) / 2)) ≤
          (convexCosExt r₀ (∑ i : F₀, D p i * x i) +
            convexCosExt r₀ (∑ i : F₀, D p i * y i)) / 2 -
            (Real.cos r₀ / 8) * (∑ i : F₀, D p i * (x i - y i)) ^ 2 := fun p ↦ by
      have hlin_m : (∑ i : F₀, D p i * ((x i + y i) / 2)) =
          ((∑ i : F₀, D p i * x i) + ∑ i : F₀, D p i * y i) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin_d : (∑ i : F₀, D p i * x i) - (∑ i : F₀, D p i * y i) =
          ∑ i : F₀, D p i * (x i - y i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin_m, ← hlin_d]
      exact hmid1 _ _
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hp p
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum
    have hco := mul_le_mul_of_nonneg_left (hcoerc (fun i ↦ x i - y i))
      (by positivity : 0 ≤ Real.cos r₀ / 8)
    have hco_eq : (Real.cos r₀ / 8) * (γ_fib * ∑ i : F₀, G_diag i * (x i - y i) ^ 2) =
        (Real.cos r₀ * γ_fib / 8) * ∑ i : F₀, G_diag i * (x i - y i) ^ 2 := by ring
    rw [hco_eq] at hco
    have hcomb : ∑ p : P, convexCosExt r₀ (∑ i : F₀, D p i * ((x i + y i) / 2)) ≤
        ((∑ p : P, convexCosExt r₀ (∑ i : F₀, D p i * x i)) +
          ∑ p : P, convexCosExt r₀ (∑ i : F₀, D p i * y i)) / 2 -
          (Real.cos r₀ * γ_fib / 8) * ∑ i : F₀, G_diag i * (x i - y i) ^ 2 := by
      linarith
    exact (mul_le_mul_of_nonneg_left hcomb hβ).trans_eq (by ring)

/-! ## Section 3 (`SCFE3`): Small-Field Indicator MGF Transfer (`[F-W1b,c]` Bridge) -/

/-- **`SCFE3` (`smallField_indicator_mgf_of_extended_subgaussian`):**
    Given non-negative integrable weights `w_true, w_ext : Ω → ℝ` agreeing identically
    on a measurable small-field event `G_sf`, if `w_ext` satisfies global sub-Gaussian MGF
    `E_{w_ext}[exp(t * (X - μ_ext))] ≤ exp((1 / 2) * σ^2 * t^2)`,
    `∫_{G_sfᶜ} w_ext ≤ η_ext * Z_ext` (`η_ext ≤ 1 / 2`), and
    `|μ_true - μ_ext| ≤ δ_μ`, proves:
    `(∫ ω in G_sf, w_true ω * exp(t * (X ω - μ_true)) ∂μ) / Z_true ≤
      2 * exp(|t| * δ_μ + (1 / 2) * σ ^ 2 * t ^ 2)`! -/
theorem smallField_indicator_mgf_of_extended_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w_true w_ext X : Ω → ℝ) (G_sf : Set Ω) (hG : MeasurableSet G_sf)
    {Z_true Z_ext μ_true μ_ext η_ext δ_μ σ t : ℝ}
    (hZt_pos : 0 < Z_true) (hZe_pos : 0 < Z_ext)
    (hZt_eq : Z_true = ∫ ω, w_true ω ∂μ)
    (hZe_eq : Z_ext = ∫ ω, w_ext ω ∂μ)
    (hw_true_nn : ∀ ω, 0 ≤ w_true ω)
    (hw_ext_nn : ∀ ω, 0 ≤ w_ext ω)
    (hint_t : Integrable w_true μ) (hint_e : Integrable w_ext μ)
    (hint_mgf_e : Integrable (fun ω ↦ w_ext ω * Real.exp (t * (X ω - μ_ext))) μ)
    (hint_mgf_t :
      Integrable (fun ω ↦ w_true ω * Real.exp (t * (X ω - μ_true))) (μ.restrict G_sf))
    (hagree : ∀ ω ∈ G_sf, w_true ω = w_ext ω)
    (hlf_ext : (∫ ω in G_sfᶜ, w_ext ω ∂μ) ≤ η_ext * Z_ext)
    (hη_half : η_ext ≤ 1 / 2)
    (hμ_diff : |μ_true - μ_ext| ≤ δ_μ)
    (hherbst : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ) / Z_ext ≤
      Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) :
    (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ) / Z_true ≤
      2 * Real.exp (|t| * δ_μ + (1 / 2 : ℝ) * σ ^ 2 * t ^ 2) := by
  -- 1. `Z_ext ≤ 2 * Z_true`:
  have hsplit_Ze :
      (∫ ω in G_sf, w_ext ω ∂μ) + (∫ ω in G_sfᶜ, w_ext ω ∂μ) = Z_ext := by
    rw [hZe_eq, integral_add_compl hG hint_e]
  have hZ_sf_ge : (1 / 2 : ℝ) * Z_ext ≤ ∫ ω in G_sf, w_ext ω ∂μ := by
    have hη_mul : η_ext * Z_ext ≤ (1 / 2 : ℝ) * Z_ext :=
      mul_le_mul_of_nonneg_right hη_half hZe_pos.le
    linarith
  have hZ_sf_eq : (∫ ω in G_sf, w_ext ω ∂μ) = ∫ ω in G_sf, w_true ω ∂μ :=
    setIntegral_congr_fun hG fun ω hω ↦ (hagree ω hω).symm
  have hZt_ge_sf : (∫ ω in G_sf, w_true ω ∂μ) ≤ Z_true := by
    rw [hZt_eq]
    exact setIntegral_le_integral hint_t (Filter.Eventually.of_forall hw_true_nn)
  have hZe_le_2Zt : Z_ext ≤ 2 * Z_true := by linarith
  -- 2. Upper-bound numerator via `hagree` and `hherbst`:
  have hshift : ∀ ω, Real.exp (t * (X ω - μ_true)) ≤
      Real.exp (|t| * δ_μ) * Real.exp (t * (X ω - μ_ext)) := fun ω ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hid : t * (X ω - μ_true) - t * (X ω - μ_ext) = t * (μ_ext - μ_true) := by ring
    have habs : t * (X ω - μ_true) - t * (X ω - μ_ext) ≤ |t| * δ_μ := by
      calc t * (X ω - μ_true) - t * (X ω - μ_ext)
          = t * (μ_ext - μ_true) := hid
        _ ≤ |t * (μ_ext - μ_true)| := le_abs_self _
        _ = |t| * |μ_true - μ_ext| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |t| * δ_μ := mul_le_mul_of_nonneg_left hμ_diff (abs_nonneg t)
    linarith
  have hcongr : (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ) =
      ∫ ω in G_sf, w_ext ω * Real.exp (t * (X ω - μ_true)) ∂μ :=
    setIntegral_congr_fun hG fun ω hω ↦ by rw [hagree ω hω]
  have hint_e_sf : Integrable (fun ω ↦ w_ext ω * Real.exp (t * (X ω - μ_true)))
      (μ.restrict G_sf) :=
    hint_mgf_t.congr (ae_restrict_of_forall_mem hG fun ω hω ↦ by dsimp only; rw [hagree ω hω])
  have hnum_le : (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ) ≤
      Real.exp (|t| * δ_μ) * ∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ := by
    rw [hcongr]
    calc (∫ ω in G_sf, w_ext ω * Real.exp (t * (X ω - μ_true)) ∂μ)
        ≤ ∫ ω in G_sf, Real.exp (|t| * δ_μ) *
            (w_ext ω * Real.exp (t * (X ω - μ_ext))) ∂μ := by
          refine integral_mono hint_e_sf (hint_mgf_e.restrict.const_mul _) fun ω ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hshift ω) (hw_ext_nn ω)).trans_eq (by ring)
      _ = Real.exp (|t| * δ_μ) *
            ∫ ω in G_sf, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (|t| * δ_μ) * ∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact setIntegral_le_integral hint_mgf_e
            (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hw_ext_nn ω) (Real.exp_pos _).le)
  have hint_herbst : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ) ≤
      Z_ext * Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2) :=
    ((div_le_iff₀ hZe_pos).mp hherbst).trans_eq (mul_comm _ _)
  rw [div_le_iff₀ hZt_pos]
  calc (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ)
      ≤ Real.exp (|t| * δ_μ) * (Z_ext * Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) :=
        hnum_le.trans (mul_le_mul_of_nonneg_left hint_herbst (Real.exp_pos _).le)
    _ ≤ Real.exp (|t| * δ_μ) * ((2 * Z_true) * Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hZe_le_2Zt (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 2 * Real.exp (|t| * δ_μ + (1 / 2 : ℝ) * σ ^ 2 * t ^ 2) * Z_true := by
        rw [Real.exp_add]; ring

end

/-! ## Section 4 (`SCFE4` & `SCFE5`): `{0,1}^4` Axial-Tree Depth-`3` Census & Controls -/

/-- Plaquette-ladder depth of an internal `{0, 1}^4` link `(s, d)` (`siteBit s d = 0`) in standard
    15-edge axial tree gauge: counts active coordinate bits `j > d` (`siteBit s j = 1`). -/
def cube01AxialDepth (s : Fin 16) (d : Fin 4) : ℕ :=
  (Finset.univ.filter (fun j : Fin 4 ↦ d < j ∧ siteBit s j = 1)).card

/-- **`SCFE4` (`cube01_axialTree_max_depth_three_decide` — `KAT 146.3`):**
    Exact kernel-`decide` census on the `32` internal links of `{0, 1}^4` (`siteBit s d = 0`):
    - Total internal links = `32`,
    - Exact depth census `(depth 0, depth 1, depth 2, depth 3) = (15, 11, 5, 1)` (`15` axial tree
      links!), and
    - **Every** internal link has plaquette-ladder depth `≤ 3`! -/
theorem cube01_axialTree_max_depth_three_decide :
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 ↦ siteBit l.1 l.2 = 0)).card = 32 ∧
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 ↦
      siteBit l.1 l.2 = 0 ∧ cube01AxialDepth l.1 l.2 = 0)).card = 15 ∧
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 ↦
      siteBit l.1 l.2 = 0 ∧ cube01AxialDepth l.1 l.2 = 1)).card = 11 ∧
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 ↦
      siteBit l.1 l.2 = 0 ∧ cube01AxialDepth l.1 l.2 = 2)).card = 5 ∧
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 ↦
      siteBit l.1 l.2 = 0 ∧ cube01AxialDepth l.1 l.2 = 3)).card = 1 ∧
    (∀ (s : Fin 16) (d : Fin 4), siteBit s d = 0 → cube01AxialDepth s d ≤ 3) := by
  decide

/-- **`SCFE5` (`scfe_zero_hyp_pi_div_three_and_depth3_controls`):**
    Zero-open-hypothesis controls at `r₀ = π / 3` (`cos(π / 3) = 1 / 2`, combined `52`-plaquette
    coercivity `(1 / 2) * (1 / 10) = 1 / 20`, exact agreement at `t = π / 4 ≤ π / 3`, and
    `3 * (3 * 4) = 36` `162×` sharper `{0, 1}^4` axial-tree Frobenius constant vs `5832`). -/
theorem scfe_zero_hyp_pi_div_three_and_depth3_controls :
    Real.cos (Real.pi / 3) = 1 / 2 ∧
    Real.cos (Real.pi / 3) * (1 / 10 : ℝ) = 1 / 20 ∧
    convexCosExt (Real.pi / 3) (Real.pi / 4) = 1 - Real.cos (Real.pi / 4) ∧
    (3 : ℕ) * (3 * 4) = 36 ∧ 5832 / 36 = 162 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hex := (convexCosExt_eq_one_sub_cos_of_abs_le (r₀ := Real.pi / 3) (t := Real.pi / 4)
    (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)).2.2
  exact ⟨Real.cos_pi_div_three, by rw [Real.cos_pi_div_three]; norm_num, hex,
    by norm_num, by norm_num⟩

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
