/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PerfectDecimation

/-!
# Metric-Lipschitz Dobrushin Comparison and `S³` Meridian `W₁` Constants
(`Aperanton.MetricLipschitzDobrushinAndS3Meridian4D`, `MLDM1`–`MLDM4`)

Establishes the metric / Kantorovich-Lipschitz Dobrushin comparison and covariance theorem over a
probability space `(G, μ)` (`Dobrushin 1970`, `W = 0`) and the algebraic, combinatorial, and
Wallis-series certificates underlying the `S³` geodesic Wasserstein-1 (`W₁`) analysis of
`PerfectDecimation`'s kept-link model (`Passes 171–174b`).

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## What this file proves (`18` public declarations, `0` cold-box hypotheses)

1. **`MLDM1` (`LipSite`, `LipInterdep`, `oscBound_of_lipSite`, `lipSite_condExp`, `lipSite_sweep`,
   `comparison_level_lip`, `cov_le_lip`):**
   Upgrades `DobrushinMeasure` from discrete oscillation (`OscBound` + `Interdep`) to a bounded
   pseudo-metric `distG : G → G → ℝ` (`0 ≤ distG x y ≤ D_max`): under `LipInterdep distG μ W C`
   with row sums `≤ α < 1` and `RangeOne C φ`, any observable `f` with `LipSite distG f d`
   supported at levels `≤ a` and any positive bounded weight `g` reading only levels `≥ a + R`
   satisfy
   `|gibbs μ W (f * g) - gibbs μ W f * gibbs μ W g| ≤
     gibbs μ W g * (D_max * ((∑_t 1_{reads t}) * (∑_t d_t) * α^R / (1 - α)))`.
2. **`MLDM2` (`meridWallisRatio`, `meridWallisRatio_zero_one_two`,
   `meridWallisRatio_pos_strictAnti_le_one`, `sphere_w1_constant_hierarchy`):**
   Proves the Wallis-to-Bessel meridian transport ratio `R_0 = 1`, `R_1 = 16 / 25`,
   `R_2 = 576 / 1225`, `0 < R_{k+1} < R_k ≤ 1` (`R_{k+1}/R_k = ((2k+4)/(2k+5))²`), and the
   `S³` vs `S¹` vs `ℤ₂` sensitivity hierarchy
   `8 / (9 * π) < 29 / 100 < 3 / 8 < 4 / (3 * π) < 2 / π < 1`.
3. **`MLDM3` (`quat_imag_tangent_orth_and_normSq`, `rotScale2NormSq_eq`,
   `keptLink_w1_polynomial_row_lt_one_at_0305`):**
   Proves for `Y ∈ Im ℍ` (`Y 0 = 0`) that `⟨n, q Y⟩₄ = -⟨n Y, q⟩₄`, `⟨n, n Y⟩₄ = 0`, and
   `‖n Y‖₄² = ‖n‖₄² * ‖Y‖₄²`, the `2 × 2` rotation-scaling norm identity
   `(a u₁ + s u₂)² + (-s u₁ + a u₂)² = (a² + s²)(u₁² + u₂²)` for the direct-plaquette `3 × 3`
   mixed Hessian SVD, and at `2t = 0.305` (`t = 61 / 400`) that
   `(8 / (9 * π)) * (150 * (61 / 400)²) = 3721 / (1200 * π) < 99 / 100 < 1`, whereas `U(1)`
   gives `> 2` and `ℤ₂` gives `> 3`.
4. **`MLDM4` (`su2_partition_pos_and_5d_creutz_foil`):**
   Pairs `0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) (61/400) (cube4 4)` with
   the `5D SU(2)` Creutz (`2t = 1.64`) deconfinement foil
   `8 < 18 * (164 / 100) * (8 / (9 * π))` (the same row bound fails by a factor `> 8` in `5D`).
   The `2⁴` cover-star incidence counts (`15` / `5` vs `18` / `6`) live in the sibling module
   `S3MeridianW1AndKeptDobrushinRow4D` and are not restated here.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `MetricLipschitzDobrushinAndS3Meridian4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.MetricLipschitzDobrushinAndS3Meridian4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 1 (`MLDM1`): Metric-Lipschitz Dobrushin Comparison over a Probability Space -/

section MetricDobrushin

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [MeasurableSpace G]

/-- Sitewise Lipschitz seminorm bound with respect to `distG : G → G → ℝ`. -/
def LipSite (distG : G → G → ℝ) (f : (S → G) → ℝ) (d : S → ℝ) : Prop :=
  ∀ s ω g g', |f (Function.update ω s g) - f (Function.update ω s g')| ≤ d s * distG g g'

/-- Kantorovich dual `W₁` interdependence bound for the one-site conditionals of `W`:
moving site `t` from `g` to `g'` shifts the conditional expectation at `s ≠ t` of any
`L`-Lipschitz function `h : G → ℝ` (`0 ≤ L`) by at most `C s t * L * distG g g'`. -/
def LipInterdep (distG : G → G → ℝ) (μ : Measure G) (W : (S → G) → ℝ)
    (C : S → S → ℝ) : Prop :=
  ∀ s t, s ≠ t → ∀ (ω : S → G) (g g' : G) (h : G → ℝ) (L : ℝ),
    Measurable h → 0 ≤ L → (∀ x x', |h x - h x'| ≤ L * distG x x') →
      |∫ x, (Measure.cond μ W s (Function.update ω t g) x -
          Measure.cond μ W s (Function.update ω t g') x) * h x ∂μ| ≤
        C s t * L * distG g g'

omit [Fintype S] [MeasurableSpace G] in
/-- If `distG x y ≤ D_max` on `G`, any `LipSite distG f d` (`d ≥ 0`) induces the discrete
oscillation bound `Measure.OscBound f (fun s ↦ D_max * d s)`. -/
theorem oscBound_of_lipSite {distG : G → G → ℝ} {D_max : ℝ}
    (hd_bd : ∀ x y, distG x y ≤ D_max) {f : (S → G) → ℝ} {d : S → ℝ}
    (hd_nn : ∀ s, 0 ≤ d s) (hfd : LipSite distG f d) :
    Measure.OscBound f (fun s ↦ D_max * d s) := by
  intro s ω g g'
  calc |f (Function.update ω s g) - f (Function.update ω s g')|
      ≤ d s * distG g g' := hfd s ω g g'
    _ ≤ d s * D_max := mul_le_mul_of_nonneg_left (hd_bd g g') (hd_nn s)
    _ = D_max * d s := mul_comm _ _

set_option linter.unusedFintypeInType false in
/-- **Lemma A (`Metric-Lipschitz One-Step Conditional Contraction`):**
Under `LipInterdep distG μ W C`, `Measure.condExp μ W s f` satisfies `LipSite distG` with
`Dobrushin.lean`'s exact stepped bound vector `stepB C s d`. -/
theorem lipSite_condExp {μ : Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {distG : G → G → ℝ} (hd0_G : ∀ x y, 0 ≤ distG x y)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hCW : LipInterdep distG μ W C)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hfd : LipSite distG f d) (s : S) :
    LipSite distG (Measure.condExp μ W s f) (stepB C s d) := by
  intro t ω g g'
  by_cases hts : t = s
  · subst hts
    rw [Measure.condExp_update, Measure.condExp_update, sub_self, abs_zero, stepB_self, zero_mul]
  · rw [stepB_of_ne C s d hts]
    set ω₁ := Function.update ω t g with hω₁
    set ω₂ := Function.update ω t g' with hω₂
    have hmeas1 : Measurable (fun x ↦ f (Function.update ω₁ s x)) :=
      hf.meas.comp (Measure.measurable_update_spin ω₁ s)
    have hmeas2 : Measurable (fun x ↦ f (Function.update ω₂ s x)) :=
      hf.meas.comp (Measure.measurable_update_spin ω₂ s)
    have hi1 : Integrable (fun x ↦ Measure.cond μ W s ω₁ x * f (Function.update ω₁ s x)) μ :=
      (Measure.cond_integrable hW s ω₁).mul_bdd hmeas1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
    have hi2 : Integrable (fun x ↦ Measure.cond μ W s ω₂ x * f (Function.update ω₁ s x)) μ :=
      (Measure.cond_integrable hW s ω₂).mul_bdd hmeas1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
    have hi3 : Integrable (fun x ↦ Measure.cond μ W s ω₂ x * f (Function.update ω₂ s x)) μ :=
      (Measure.cond_integrable hW s ω₂).mul_bdd hmeas2.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
    have hsplit : Measure.condExp μ W s f ω₁ - Measure.condExp μ W s f ω₂ =
        ∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
          f (Function.update ω₁ s x) ∂μ +
        ∫ x, Measure.cond μ W s ω₂ x *
          (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ := by
      unfold Measure.condExp
      have hA : Integrable (fun x ↦
          (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
            f (Function.update ω₁ s x)) μ :=
        (hi1.sub hi2).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply]; ring)
      have hB : Integrable (fun x ↦
          Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))) μ :=
        (hi2.sub hi3).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply]; ring)
      rw [← integral_sub hi1 hi3, ← integral_add hA hB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    rw [hsplit]
    have hst : s ≠ t := fun h ↦ hts h.symm
    have h1 : |∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
        f (Function.update ω₁ s x) ∂μ| ≤ C s t * d s * distG g g' := by
      rw [hω₁, hω₂]
      exact hCW s t hst ω g g' (fun x ↦ f (Function.update (Function.update ω t g) s x))
        (d s) hmeas1 (hd_nn s) (fun x x' ↦ hfd s _ x x')
    have h2 : |∫ x, Measure.cond μ W s ω₂ x *
        (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ| ≤
          d t * distG g g' := by
      have hi23 : Integrable (fun x ↦
          Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))) μ :=
        (hi2.sub hi3).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply]; ring)
      calc |∫ x, Measure.cond μ W s ω₂ x *
              (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ|
          ≤ ∫ x, |Measure.cond μ W s ω₂ x *
              (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, Measure.cond μ W s ω₂ x * (d t * distG g g') ∂μ := by
            refine integral_mono hi23.abs ((Measure.cond_integrable hW s ω₂).mul_const _) ?_
            intro x
            dsimp only
            rw [abs_mul, abs_of_nonneg (Measure.cond_nonneg hW s ω₂ x)]
            refine mul_le_mul_of_nonneg_left ?_ (Measure.cond_nonneg hW s ω₂ x)
            have e1 : Function.update ω₁ s x =
                Function.update (Function.update ω s x) t g := by
              rw [hω₁, Function.update_comm hts]
            have e2 : Function.update ω₂ s x =
                Function.update (Function.update ω s x) t g' := by
              rw [hω₂, Function.update_comm hts]
            rw [e1, e2]
            exact hfd t _ g g'
        _ = d t * distG g g' := by
            rw [integral_mul_const, Measure.cond_integral hW s ω₂, one_mul]
    have _ := hd0_G g g'
    calc |∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
            f (Function.update ω₁ s x) ∂μ +
          ∫ x, Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ|
        ≤ |∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
            f (Function.update ω₁ s x) ∂μ| +
          |∫ x, Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ| := abs_add_le _ _
      _ ≤ C s t * d s * distG g g' + d t * distG g g' := add_le_add h1 h2
      _ = (d t + C s t * d s) * distG g g' := by ring

set_option linter.unusedFintypeInType false in
/-- Iterated sweep preservation of `LipSite` along any list `L : List S`. -/
theorem lipSite_sweep {μ : Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {distG : G → G → ℝ} (hd0_G : ∀ x y, 0 ≤ distG x y)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : LipInterdep distG μ W C) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Measure.Obs f K → ∀ (d : S → ℝ), (∀ s, 0 ≤ d s) →
      LipSite distG f d → LipSite distG (Measure.sweep μ W L f) (applyB C L d) := by
  induction L with
  | nil =>
    intro f _ _ d _ hfd
    exact hfd
  | cons s L ih =>
    intro f K hf d hd_nn hfd
    exact ih (Measure.condExp_obs hW s hf) (stepB C s d) (stepB_nonneg C hC s d hd_nn)
      (lipSite_condExp hd0_G hW C hCW hf d hd_nn hfd s)

private theorem abs_gibbs'_sweep_sub_le_lip {μ : Measure G} [IsProbabilityMeasure μ]
    [Nonempty G] {distG : G → G → ℝ} {D_max : ℝ}
    (hd0_G : ∀ x y, 0 ≤ distG x y) (hd_bd : ∀ x y, distG x y ≤ D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : LipInterdep distG μ W C)
    (b : S → ℝ) (hb : Measure.Discrep μ W W' b) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Measure.Obs f K → ∀ (d : S → ℝ), (∀ s, 0 ≤ d s) →
      LipSite distG f d →
      |Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.sweep μ W L f)| ≤
        D_max * ∑ t, b t * removed C L d t := by
  induction L with
  | nil =>
    intro f _ _ d _ _
    simp [Measure.sweep, removed]
  | cons s L ih =>
    intro f K hf d hd_nn hfd
    have hosc : Measure.OscBound f (fun t ↦ D_max * d t) := oscBound_of_lipSite hd_bd hd_nn hfd
    have h1 := Measure.abs_gibbs_condExp_sub_le hW hW' b hb hf (fun t ↦ D_max * d t) hosc s
    have h2 := ih (Measure.condExp_obs hW s hf) (stepB C s d) (stepB_nonneg C hC s d hd_nn)
      (lipSite_condExp hd0_G hW C hCW hf d hd_nn hfd s)
    have hsum : D_max * ∑ t, b t * removed C (s :: L) d t =
        b s * (D_max * d s) + D_max * ∑ t, b t * removed C L (stepB C s d) t := by
      have hs0 : ∑ t, b t * removed C (s :: L) d t =
          b s * d s + ∑ t, b t * removed C L (stepB C s d) t := by
        simp only [removed, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hs0]
      ring
    rw [hsum, Measure.sweep]
    calc |Measure.gibbs μ W' f -
            Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f))|
        = |(Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.condExp μ W s f)) +
            (Measure.gibbs μ W' (Measure.condExp μ W s f) -
              Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.condExp μ W s f)| +
            |Measure.gibbs μ W' (Measure.condExp μ W s f) -
              Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f))| :=
          abs_add_le _ _
      _ ≤ b s * (D_max * d s) + D_max * ∑ t, b t * removed C L (stepB C s d) t := by
          rw [abs_sub_comm] at h1
          exact add_le_add h1 h2

/-- **Metric-Lipschitz Dobrushin Comparison Theorem with Levels (`comparison_level_lip`):**
Under `LipInterdep distG μ W C` with row sums `≤ α < 1` and `RangeOne C φ`, two Gibbs weights
`W, W'` with discrepancy `b` supported at levels `≥ a + R` give expectations on `f` (`LipSite`
with `d` supported at levels `≤ a`) differing by at most
`D_max * ((∑_t b_t) * (∑_t d_t) * α^R / (1 - α))`. -/
theorem comparison_level_lip {μ : Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {distG : G → G → ℝ} {D_max : ℝ}
    (hd0_G : ∀ x y, 0 ≤ distG x y) (hd_bd : ∀ x y, distG x y ≤ D_max) (hD0 : 0 ≤ D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : LipInterdep distG μ W C)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    (b : S → ℝ) (hb0 : ∀ t, 0 ≤ b t) (hb : Measure.Discrep μ W W' b)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hfd : LipSite distG f d)
    (a R : ℕ) (hd_supp : ∀ t, a < φ t → d t = 0) (hbR : ∀ t, φ t < a + R → b t = 0) :
    |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      D_max * ((∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) := by
  have hrem : ∀ (L : List S) (t : S), a + R ≤ φ t →
      removed C L d t ≤ α ^ R * (∑ t, d t) / (1 - α) := by
    intro L t ht
    have hr := removed_nonneg C hC L d hd_nn
    have hinv : ∀ t, removed C L d t ≤ d t + CT C (removed C L d) t := fun t ↦
      le_trans (le_add_of_nonneg_right (applyB_nonneg C hC L d hd_nn t))
        (removed_invariant C hC L d hd_nn t)
    have hneu := neumann_le C hC d (removed C L d) hinv R t
    have hzero : ∑ k ∈ Finset.range R, CTpow C k d t = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      exact CTpow_level C φ hφ k d a hd_supp t (by omega)
    rw [hzero, zero_add] at hneu
    calc removed C L d t ≤ CTpow C R (removed C L d) t := hneu
      _ ≤ ∑ s, CTpow C R (removed C L d) s := single_le_sum' _ (CTpow_nonneg C hC R _ hr) t
      _ ≤ α ^ R * ∑ s, removed C L d s := sum_CTpow_le C hC α hα0 hrow R _ hr
      _ ≤ α ^ R * ((∑ t, d t) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (sum_removed_le C hC α hα1 hrow L d hd_nn)
            (pow_nonneg hα0 R)
      _ = α ^ R * (∑ t, d t) / (1 - α) := by ring
  have hm : ∀ n : ℕ, |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      D_max * ((∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) +
        α ^ n * (D_max * ∑ t, d t) := by
    intro n
    have hA := abs_gibbs'_sweep_sub_le_lip hd0_G hd_bd hW hW' C hC hCW b hb
      (fullSweeps S n) hf d hd_nn hfd
    have hB : |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
        Measure.gibbs μ W (Measure.sweep μ W (fullSweeps S n) f)| ≤
          α ^ n * (D_max * ∑ t, d t) := by
      have hlip_n := lipSite_sweep hd0_G hW C hC hCW (fullSweeps S n) hf d hd_nn hfd
      have hnn_n := applyB_nonneg C hC (fullSweeps S n) d hd_nn
      have hosc_n := oscBound_of_lipSite hd_bd hnn_n hlip_n
      have hglob := fun ω ω' ↦ Measure.abs_sub_le_sum_osc _ _ hosc_n ω ω'
      have h1 := Measure.abs_gibbs_sub_gibbs_le (μ := μ) hW hW'
        (Measure.sweep_obs hW (fullSweeps S n) hf) _ hglob
      have h1' : |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
          Measure.gibbs μ W (Measure.sweep μ W (fullSweeps S n) f)| ≤
            D_max * ∑ t, applyB C (fullSweeps S n) d t :=
        le_trans h1 (le_of_eq (Finset.mul_sum _ _ _).symm)
      have hiter := mul_le_mul_of_nonneg_left
        (applyB_iter_le C hC α hα0 hα1.le hrow n d hd_nn) hD0
      calc |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W (Measure.sweep μ W (fullSweeps S n) f)|
          ≤ D_max * ∑ t, applyB C (fullSweeps S n) d t := h1'
        _ ≤ D_max * (α ^ n * ∑ t, d t) := hiter
        _ = α ^ n * (D_max * ∑ t, d t) := by ring
    have hremsum : ∑ t, b t * removed C (fullSweeps S n) d t ≤
        (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by
      calc ∑ t, b t * removed C (fullSweeps S n) d t
          ≤ ∑ t, b t * (α ^ R * (∑ t, d t) / (1 - α)) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            by_cases ht : a + R ≤ φ t
            · exact mul_le_mul_of_nonneg_left (hrem _ t ht) (hb0 t)
            · simp [hbR t (by omega)]
        _ = (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by rw [← Finset.sum_mul]; ring
    have hA' : |Measure.gibbs μ W' f -
        Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)| ≤
          D_max * ((∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) :=
      le_trans hA (mul_le_mul_of_nonneg_left hremsum hD0)
    rw [Measure.gibbs_sweep hW (fullSweeps S n) hf] at hB
    calc |Measure.gibbs μ W' f - Measure.gibbs μ W f|
        = |(Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)) +
            (Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f)| := by rw [sub_add_sub_cancel]
      _ ≤ |Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)| +
            |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f| := abs_add_le _ _
      _ ≤ D_max * ((∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) +
            α ^ n * (D_max * ∑ t, d t) := add_le_add hA' hB
  by_contra hcon
  push Not at hcon
  have hDd0 : 0 ≤ D_max * ∑ t, d t := mul_nonneg hD0 (Finset.sum_nonneg fun t _ ↦ hd_nn t)
  rcases hDd0.lt_or_eq with hdpos | hdzero
  · have hεpos : 0 < (|Measure.gibbs μ W' f - Measure.gibbs μ W f| -
        D_max * ((∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α))) / (D_max * ∑ t, d t) :=
      div_pos (by linarith) hdpos
    obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hεpos hα1
    have h2 := mul_lt_mul_of_pos_right hnε hdpos
    rw [div_mul_cancel₀ _ hdpos.ne'] at h2
    linarith [hm n]
  · have h0 := hm 0
    rw [← hdzero] at h0
    simp only [pow_zero, mul_zero, add_zero] at h0
    linarith

/-- **Metric-Lipschitz Dobrushin Covariance Theorem (`cov_le_lip`):**
For `f` satisfying `LipSite distG f d` at levels `≤ a` and positive bounded `g` reading only
levels `≥ a + R`, the Gibbs covariance decays as `α^R / (1 - α)` at the `W₁` rate `α < 1`. -/
theorem cov_le_lip {μ : Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {distG : G → G → ℝ} {D_max : ℝ}
    (hd0_G : ∀ x y, 0 ≤ distG x y) (hd_bd : ∀ x y, distG x y ≤ D_max) (hD0 : 0 ≤ D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : LipInterdep distG μ W C)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hfd : LipSite distG f d)
    (a R : ℕ) (hd_supp : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs μ W (fun ω ↦ f ω * g ω) - Measure.gibbs μ W f * Measure.gibbs μ W g| ≤
      Measure.gibbs μ W g *
        (D_max * ((∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, d t) * α ^ R / (1 - α))) := by
  have hW' : Measure.Weight (fun ω ↦ g ω * W ω) (mg * m) (Mg * M) :=
    ⟨hg.meas.mul hW.meas, mul_pos hg.mpos hW.mpos,
      fun ω ↦ mul_le_mul (hg.lo ω) (hW.lo ω) hW.mpos.le (hg.pos ω).le,
      fun ω ↦ mul_le_mul (hg.hi ω) (hW.hi ω) (hW.pos ω).le
        (le_trans (hg.pos ω).le (hg.hi ω))⟩
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hZ := Measure.integral_W_pos (μ := μ) hW
  have hgpos : 0 < Measure.gibbs μ W g :=
    lt_of_lt_of_le hg.mpos (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  have hne := hgpos.ne'
  have htilt : Measure.gibbs μ (fun ω ↦ g ω * W ω) f =
      Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g := by
    simp only [Measure.gibbs]
    have hnum : ∫ ω, g ω * W ω * f ω ∂(Measure.conf μ) =
        ∫ ω, W ω * (f ω * g ω) ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    have hden : ∫ ω, g ω * W ω ∂(Measure.conf μ) =
        ∫ ω, W ω * g ω ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']
  have hcomp := comparison_level_lip hd0_G hd_bd hD0 hW hW' C hC hCW hα0 hα1 hrow φ hφ
    (fun s ↦ if reads s then 1 else 0) (fun t ↦ by split_ifs <;> norm_num)
    (Measure.discrep_tilt hW hg reads hfree) hf d hd_nn hfd a R hd_supp
    (fun t ht ↦ by simp [hreads t ht])
  rw [htilt] at hcomp
  have hkey : Measure.gibbs μ W (fun ω ↦ f ω * g ω) -
      Measure.gibbs μ W f * Measure.gibbs μ W g =
    Measure.gibbs μ W g *
      (Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g -
        Measure.gibbs μ W f) := by
    rw [mul_sub, mul_div_cancel₀ _ hne]
    ring
  rw [hkey, abs_mul, abs_of_pos hgpos]
  exact mul_le_mul_of_nonneg_left hcomp hgpos.le

end MetricDobrushin

/-! ## Section 2 (`MLDM2`): Wallis-to-Bessel Meridian Ratio and `S³` `W₁` Constant Hierarchy -/

/-- Ratio `R_k` of the `k`-th series coefficient of the `S³` `e₁`-meridian transport cost to
`(8 / (9 * π)) * (π * I₁(r))`, governed by `R_0 = 1` and `R_{k+1} = R_k * ((2k+4)/(2k+5))²`. -/
def meridWallisRatio : ℕ → ℝ
  | 0 => 1
  | k + 1 => meridWallisRatio k * (((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2)

/-- Explicit rational values `R_0 = 1`, `R_1 = 16 / 25`, and `R_2 = 576 / 1225`. -/
theorem meridWallisRatio_zero_one_two :
    meridWallisRatio 0 = 1 ∧
      meridWallisRatio 1 = 16 / 25 ∧
      meridWallisRatio 2 = 576 / 1225 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [meridWallisRatio]

private lemma meridWallisRatio_pos (k : ℕ) : 0 < meridWallisRatio k := by
  induction k with
  | zero => simp [meridWallisRatio]
  | succ k ih =>
    simp only [meridWallisRatio]
    have hden : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
    have hnum : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
    exact mul_pos ih (pow_pos (div_pos hnum hden) 2)

/-- For every `k : ℕ`, `0 < R_{k+1} < R_k ≤ 1`: every higher-order vMF concentration term on `S³`
is strictly dominated by the Haar constant `8 / (9 * π)`. -/
theorem meridWallisRatio_pos_strictAnti_le_one :
    ∀ k : ℕ, 0 < meridWallisRatio (k + 1) ∧
      meridWallisRatio (k + 1) < meridWallisRatio k ∧
      meridWallisRatio k ≤ 1 := by
  have hanti : ∀ k : ℕ, meridWallisRatio (k + 1) < meridWallisRatio k := fun k ↦ by
    simp only [meridWallisRatio]
    have hkpos := meridWallisRatio_pos k
    have hden : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
    have hnum0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 4 := by positivity
    have hfrac1 : (2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5) < 1 := by
      rw [div_lt_one hden]
      linarith
    have hfrac0 : 0 ≤ (2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5) := div_nonneg hnum0 hden.le
    have hsq1 : ((2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 5)) ^ 2 < 1 := by
      nlinarith
    nlinarith
  have hle1 : ∀ k : ℕ, meridWallisRatio k ≤ 1 := by
    intro k
    induction k with
    | zero => simp [meridWallisRatio]
    | succ k ih => exact (hanti k).le.trans ih
  exact fun k ↦ ⟨meridWallisRatio_pos (k + 1), hanti k, hle1 k⟩

/-- Strict separation between `SU(2) ≅ S³` geodesic `W₁` (`8 / (9 * π)`), `SU(2)` total variation
(`4 / (3 * π)`), `U(1) ≅ S¹` geodesic `W₁` (`2 / π`), and discrete `ℤ₂` (`1`). -/
theorem sphere_w1_constant_hierarchy :
    8 / (9 * Real.pi) < 29 / 100 ∧
      (29 / 100 : ℝ) < 3 / 8 ∧
      (3 / 8 : ℝ) < 4 / (3 * Real.pi) ∧
      4 / (3 * Real.pi) < 2 / Real.pi ∧
      2 / Real.pi < 1 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) hpi_pos]
    linarith
  · rw [div_lt_one hpi_pos]
    linarith

/-! ## Section 3 (`MLDM3`): Quaternion Tangent Orthogonality, `2 × 2` SVD, & `0.305` Certificate -/

/-- Quaternion multiplication on `Fin 4 → ℝ` (`(1, i, j, k)` basis). -/
def mldmQmul4 (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦
    if i = 0 then p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
    else if i = 1 then p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2
    else if i = 2 then p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1
    else p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0

/-- Euclidean dot product on `Fin 4 → ℝ`. -/
def mldmQdot4 (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- Squared Euclidean norm on `Fin 4 → ℝ`. -/
def mldmQnormSq4 (p : Fin 4 → ℝ) : ℝ :=
  mldmQdot4 p p

/-- For any pure-imaginary quaternion `Y ∈ Im ℍ` (`Y 0 = 0`), right multiplication by `Y` is
skew-adjoint (`⟨n, q Y⟩₄ = -⟨n Y, q⟩₄`), orthogonal to `n` (`⟨n, n Y⟩₄ = 0`), and
norm-multiplicative (`‖n Y‖₄² = ‖n‖₄² * ‖Y‖₄²`). -/
theorem quat_imag_tangent_orth_and_normSq (n q Y : Fin 4 → ℝ) (hY : Y 0 = 0) :
    mldmQdot4 n (mldmQmul4 q Y) = -mldmQdot4 (mldmQmul4 n Y) q ∧
      mldmQdot4 n (mldmQmul4 n Y) = 0 ∧
      mldmQnormSq4 (mldmQmul4 n Y) = mldmQnormSq4 n * mldmQnormSq4 Y := by
  unfold mldmQnormSq4 mldmQdot4 mldmQmul4
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, hY]
  refine ⟨by ring, by ring, by ring⟩

/-- Exact `2 × 2` rotation-scaling block norm identity underlying the closed-form `3 × 3` SVD of
the direct-plaquette mixed Hessian (`Pass 173`, `sig23 = (f₁(r)/r) * ‖B‖`). -/
theorem rotScale2NormSq_eq (a s u1 u2 : ℝ) :
    (a * u1 + s * u2) ^ 2 + (-s * u1 + a * u2) ^ 2 = (a ^ 2 + s ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
  ring

/-- At `2t = 0.305` (`t = 61 / 400`), the quadratic `KeptLink` `W₁` bound on `S³` equals
`3721 / (1200 * π) < 99 / 100 < 1`, whereas `U(1) ≅ S¹` (`2 / π`) exceeds `2` and `ℤ₂` (`1`)
exceeds `3`. -/
theorem keptLink_w1_polynomial_row_lt_one_at_0305 :
    (8 / (9 * Real.pi)) * (150 * (61 / 400 : ℝ) ^ 2) = 3721 / (1200 * Real.pi) ∧
      (8 / (9 * Real.pi)) * (150 * (61 / 400 : ℝ) ^ 2) < 99 / 100 ∧
      2 < (2 / Real.pi) * (150 * (61 / 400 : ℝ) ^ 2) ∧
      3 < (150 * (61 / 400 : ℝ) ^ 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have heq : (8 / (9 * Real.pi)) * (150 * (61 / 400 : ℝ) ^ 2) = 3721 / (1200 * Real.pi) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine ⟨heq, ?_, ?_, by norm_num⟩
  · rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hpi_pos]
    linarith

/-! ## Section 4 (`MLDM4`): `SU(2)` Partition Positivity and the `5D` Creutz Foil -/

/-- Positive `4D SU(2)` partition function on `linkHaar4D` at `t = 61 / 400` (`2t = 0.305`) on
`cube4 4`, paired with the `5D SU(2)` Creutz (`2t = 1.64`) `18`-link Dobrushin foil `> 8`. -/
theorem su2_partition_pos_and_5d_creutz_foil :
    0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) (61 / 400)
        (Peristrophe.cube4 4) ∧
      8 < 18 * (164 / 100 : ℝ) * (8 / (9 * Real.pi)) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨wilsonPartition4D_pos SU2Group Su2OneLinkSharpRow4D.continuous_chi (61 / 400)
    (Peristrophe.cube4 4), ?_⟩
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

end

end Aperanton.MetricLipschitzDobrushinAndS3Meridian4D
