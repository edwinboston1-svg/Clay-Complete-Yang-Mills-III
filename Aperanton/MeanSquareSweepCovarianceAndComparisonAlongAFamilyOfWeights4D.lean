/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D

/-!
# The sweep in mean square: the covariance of two observables with weighted rows, and the
comparison of the two ends of a family of weights
(`Aperanton.MeanSquareSweepCovarianceAndComparisonAlongAFamilyOfWeights4D`, `MSC1` to `MSC9`)

The operator's order of 2026-12-10 for S2: restate the two fibre hypotheses of roots 1049 and
1058 in mean-square form and redo root 1055's comparison in that form. Root 1055's comparison
is Dobrushin's: it reads the supremum over every field of the oscillation of an observable at a
site, and the supremum over every field and every pair of values of the distance of two one-site
conditionals. This module is the comparison with every one of those suprema replaced by a mean
square under the weight itself.

## What it binds

`Aperanton.Measure.Weight`, `Obs`, `gibbs`, `cond`, `condExp`, `sweep`, `gibbs_condExp`,
`gibbs_sweep`, `oscBound_sweep`, `abs_sub_le_sum_osc`; the sweep matrices `Aperanton.stepB`,
`applyB`, `removed` with `sum_removed_le` and `applyB_total_le`; root 1055's `rescaleC` with
`sum_rescaleC_le` and `removed_rescaleC`.

## What it proves

1. **`MSC1` (`obs_sub_of_obs`, `obs_mul_of_obs`, `obs_sq_of_obs`, `obs_const_mul_of_obs`,
   `obs_const_fun`, `weight_one`, `tiltW`, `weight_tiltW`, `obs_log_ratio`).** The algebra of
   bounded observables, and the tilt `W * exp (lam * h)` of a weight by a bounded observable.
2. **`MSC2` (`sq_gibbs_mul_le`).** THE SCHWARZ INEQUALITY OF THE MEAN UNDER A WEIGHT.
3. **`MSC3` (`condExp_sub_obs`, `condExp_const_sub_obs`, `condExp_mul_indep`,
   `condExp_condExp_obs`, `condExp_mono_obs`, `sweep_mono_obs`, `sweep_add_const_obs`,
   `sweep_const_sub_obs`).** The one-site conditional mean is linear, monotone, idempotent, and
   takes out a factor that does not read the site; the sweep inherits the first two.
4. **`MSC4` (`const_mul_condExp_one_le_condExp`, `pow_mul_sweep_one_le_sweep`,
   `sweep_one_univ_const`, `exists_range_sweep_univ`, `abs_sweep_fullSweeps_sub_gibbs_le`).** THE
   SWEEP FORGETS ITS START, WITH NO HYPOTHESIS ON THE WEIGHT. One sweep of every site under a
   weight between `m` and `M` is at least `(m / M) ^ |S|` times the sweep under the constant
   weight, which is a constant; so `n` full sweeps of an observable bounded by `K` are within
   `(1 - (m / M) ^ |S|) ^ n * (2 K)` of its mean, at every configuration.
5. **`MSC5` (`msDev`, `MSOscBound`, `MSInterdep`, `msDev_nonneg`, `msDev_condExp_self`,
   `gibbs_dev_mul_indep_eq_zero`, `abs_gibbs_dev_mul_le`).** THE MEAN-SQUARE DEVIATION AT A SITE:
   `msDev s f` is the mean under the weight of `(f - condExp s f) ^ 2`, the mean conditional
   variance of `f` at `s`. The deviation of `f` at `s` is orthogonal to every observable that
   does not read `s`, and its mean against `g` is at most the product of the two root mean
   square deviations at `s`. THE MEAN-SQUARE FORM OF THE PAIR HYPOTHESIS, `MSInterdep W C`: for
   every bounded observable and `s ≠ t`,
   `√msDev t (condExp s f) ≤ √msDev t f + C s t * √msDev s f`. It reads no supremum over fields
   and no supremum over values.
6. **`MSC6` (`msOscBound_condExp`, `msOscBound_sweep`, `abs_gibbs_mul_sub_gibbs_sweep_mul_le`,
   `msOscBound_of_oscBound`).** The root mean square deviations of a swept observable follow the
   sweep matrices of `C`; the mean of `f * g` moves along a sweep of `f` by at most
   `Σ_t e t * removed t`, `e` the deviations of `g`; an oscillation bound is a deviation bound
   under every weight.
7. **`MSC7` (`cov_meanSquare_weighted`).** THE COVARIANCE IN MEAN SQUARE WITH WEIGHTED ROWS. FROM
   `MSInterdep W C` with `Σ_t C s t * w t ≤ α * w s`, `α < 1`: for `f` of deviations `d` and `g`
   of deviations `e t ≤ B * w t`, the covariance of `f` and `g` under `W` is at most
   `B * (Σ_t w t * d t) / (1 - α)` in absolute value.
8. **`MSC8` (`comparison_meanSquare_family`).** THE TWO ENDS OF A FAMILY OF WEIGHTS. For a family
   `Wf lam`, `lam` in `[0, 1]`, along which the mean of `f` has the derivative
   `mean (f * hfam lam) - mean f * mean (hfam lam)`: FROM `MSInterdep (Wf lam) C` with weighted
   rows at most `α < 1`, deviations `d` of `f` and deviations `b t ≤ B * w t` of `hfam lam`, at
   every `lam`, the means of `f` at the two ends differ by at most
   `B * (Σ_t w t * d t) / (1 - α)`.
9. **`MSC9` (`hasDerivAt_gibbs_tiltW`, `comparison_meanSquare_tilt`,
   `comparison_meanSquare_segment`).** THE SEGMENT OF TWO WEIGHTS. The mean of `f` under
   `W * exp (lam * h)` has the derivative `mean (f * h) - mean f * mean h`; so `MSC8` holds on
   the segment `W ^ (1 - lam) * W' ^ lam` between any two weights, with `h = log (W' / W)`:
   root 1055's comparison in mean-square form.

## Its strength

`MSC1` to `MSC6` have no hypothesis beyond the ones they name. `MSC7`, `MSC8` and `MSC9` hold
FROM the mean-square sweep inequality `MSInterdep` with weighted rows below 1; they ask no
range, no level function and no bound at a worst field. The mean-square discrepancy of two
weights is the deviation of the logarithm of their ratio; the comparison passes along the
segment between the two weights because a single ratio of two weights that differ at a seam has
a mean square that grows with the seam. THE ACTS AFTER IT, BY NAME: the two fibre hypotheses of
roots 1049 and 1058 restated on the ladder as `MSInterdep` and as the deviation of the
logarithm of the ratio of the split and the full ladder weights, with the half box against the
full box read from `MSC9`; the sufficient form of `MSInterdep` in the chi-square distance of
the one-link conditionals, the mean over the two links' values at each field. The count read
from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

/-! ## Section 1 (`MSC1`). Observables, the constant weight, the tilt -/

section TiltDef

variable {S : Type*} {G : Type*}

/-- **`MSC1` (`tiltW`).** The tilt of a weight by `exp (lam * h)`. -/
noncomputable def tiltW (W h : (S → G) → ℝ) (lam : ℝ) : (S → G) → ℝ :=
  fun ω ↦ W ω * Real.exp (lam * h ω)

/-- **`MSC1` (`tiltW_zero`).** -/
theorem tiltW_zero (W h : (S → G) → ℝ) : tiltW W h 0 = W := by
  funext ω
  simp [tiltW]

/-- **`MSC1` (`tiltW_one_log`).** The tilt by the logarithm of the ratio, at `1`, is the second
    weight. -/
theorem tiltW_one_log {W W' : (S → G) → ℝ} (hW : ∀ ω, 0 < W ω) (hW' : ∀ ω, 0 < W' ω) :
    tiltW W (fun ω ↦ Real.log (W' ω / W ω)) 1 = W' := by
  funext ω
  have hne : W ω ≠ 0 := (hW ω).ne'
  change W ω * Real.exp (1 * Real.log (W' ω / W ω)) = W' ω
  rw [one_mul, Real.exp_log (div_pos (hW' ω) (hW ω)), mul_comm, div_mul_cancel₀ _ hne]

end TiltDef

section ObsAlgebra

variable {S : Type*} {G : Type*} [MeasurableSpace G]

/-- **`MSC1` (`obs_sub_of_obs`).** -/
theorem obs_sub_of_obs {f h : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hh : Obs h L) :
    Obs (fun ω ↦ f ω - h ω) (K + L) :=
  ⟨hf.meas.sub hh.meas, fun ω ↦ le_trans (abs_sub _ _) (add_le_add (hf.bd ω) (hh.bd ω))⟩

/-- **`MSC1` (`obs_mul_of_obs`).** -/
theorem obs_mul_of_obs {f h : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hh : Obs h L) :
    Obs (fun ω ↦ f ω * h ω) (K * L) :=
  ⟨hf.meas.mul hh.meas, fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hf.bd ω) (hh.bd ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hf.bd ω))⟩

/-- **`MSC1` (`obs_sq_of_obs`).** -/
theorem obs_sq_of_obs {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) :
    Obs (fun ω ↦ f ω ^ 2) (K ^ 2) :=
  ⟨hf.meas.pow_const 2, fun ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf.bd ω) 2⟩

/-- **`MSC1` (`obs_const_mul_of_obs`).** -/
theorem obs_const_mul_of_obs {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (c : ℝ) :
    Obs (fun ω ↦ c * f ω) (|c| * K) :=
  ⟨hf.meas.const_mul c, fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bd ω) (abs_nonneg c)⟩

/-- **`MSC1` (`obs_const_fun`).** -/
theorem obs_const_fun (c : ℝ) : Obs (fun _ : S → G ↦ c) |c| :=
  ⟨measurable_const, fun _ ↦ le_rfl⟩

/-- **`MSC1` (`weight_one`).** The constant weight. -/
theorem weight_one : Weight (fun _ : S → G ↦ (1 : ℝ)) 1 1 :=
  ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- **`MSC1` (`weight_tiltW`).** The tilt of a weight by a bounded observable is a weight. -/
theorem weight_tiltW {W h : (S → G) → ℝ} {m M Kh : ℝ} (hW : Weight W m M) (hh : Obs h Kh)
    (lam : ℝ) :
    Weight (tiltW W h lam) (m * Real.exp (-(|lam| * Kh))) (M * Real.exp (|lam| * Kh)) := by
  have hbd : ∀ ω, |lam * h ω| ≤ |lam| * Kh := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh.bd ω) (abs_nonneg lam)
  have hpos : ∀ ω, 0 < W ω := fun ω ↦ lt_of_lt_of_le hW.mpos (hW.lo ω)
  refine ⟨hW.meas.mul (Real.measurable_exp.comp (measurable_const.mul hh.meas)),
    mul_pos hW.mpos (Real.exp_pos _), fun ω ↦ ?_, fun ω ↦ ?_⟩
  · exact mul_le_mul (hW.lo ω) (Real.exp_le_exp.mpr (neg_le_of_abs_le (hbd ω)))
      (Real.exp_pos _).le (hpos ω).le
  · exact mul_le_mul (hW.hi ω) (Real.exp_le_exp.mpr (le_of_abs_le (hbd ω)))
      (Real.exp_pos _).le (le_trans (hpos ω).le (hW.hi ω))

/-- **`MSC1` (`obs_log_ratio`).** The logarithm of the ratio of two weights is a bounded
    observable. -/
theorem obs_log_ratio {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') :
    Obs (fun ω ↦ Real.log (W' ω / W ω)) (|Real.log (M' / m)| + |Real.log (m' / M)|) := by
  refine ⟨Real.measurable_log.comp (hW'.meas.div hW.meas), fun ω ↦ ?_⟩
  have hWp : 0 < W ω := lt_of_lt_of_le hW.mpos (hW.lo ω)
  have hWp' : 0 < W' ω := lt_of_lt_of_le hW'.mpos (hW'.lo ω)
  have hMp : 0 < M := lt_of_lt_of_le hWp (hW.hi ω)
  have hMp' : 0 < M' := lt_of_lt_of_le hWp' (hW'.hi ω)
  have hlo : m' / M ≤ W' ω / W ω := by
    rw [div_le_div_iff₀ hMp hWp]
    exact mul_le_mul (hW'.lo ω) (hW.hi ω) hWp.le hWp'.le
  have hhi : W' ω / W ω ≤ M' / m := by
    rw [div_le_div_iff₀ hWp hW.mpos]
    exact mul_le_mul (hW'.hi ω) (hW.lo ω) hW.mpos.le hMp'.le
  have h1 : Real.log (m' / M) ≤ Real.log (W' ω / W ω) :=
    Real.log_le_log (div_pos hW'.mpos hMp) hlo
  have h2 : Real.log (W' ω / W ω) ≤ Real.log (M' / m) :=
    Real.log_le_log (div_pos hWp' hWp) hhi
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (m' / M)), abs_nonneg (Real.log (M' / m))]
  · linarith [le_abs_self (Real.log (M' / m)), abs_nonneg (Real.log (m' / M))]

end ObsAlgebra

/-! ## Section 2 (`MSC2`). The mean under a weight: scalars, and the Schwarz inequality -/

section MeanAlgebra

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G] {μ : MeasureTheory.Measure G}

/-- **`MSC2` (`gibbs_zero_fun`).** -/
theorem gibbs_zero_fun (W : (S → G) → ℝ) : gibbs μ W (fun _ ↦ 0) = 0 := by
  simp [gibbs]

/-- **`MSC2` (`gibbs_const_mul_fun`).** -/
theorem gibbs_const_mul_fun (W f : (S → G) → ℝ) (c : ℝ) :
    gibbs μ W (fun ω ↦ c * f ω) = c * gibbs μ W f := by
  simp only [gibbs]
  have e : (fun ω ↦ W ω * (c * f ω)) = fun ω ↦ c * (W ω * f ω) := by
    funext ω
    ring
  rw [e, integral_const_mul, mul_div_assoc]

/-- **`MSC2` (`sq_gibbs_mul_le`).** THE SCHWARZ INEQUALITY OF THE MEAN UNDER A WEIGHT. -/
theorem sq_gibbs_mul_le [IsProbabilityMeasure μ] [Nonempty G] {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Weight W m M) {a b : (S → G) → ℝ} {Ka Kb : ℝ} (ha : Obs a Ka) (hb : Obs b Kb) :
    gibbs μ W (fun ω ↦ a ω * b ω) ^ 2 ≤
      gibbs μ W (fun ω ↦ a ω ^ 2) * gibbs μ W (fun ω ↦ b ω ^ 2) := by
  classical
  have hquad : ∀ x : ℝ, 0 ≤ gibbs μ W (fun ω ↦ a ω ^ 2) * (x * x) +
      (-2 * gibbs μ W (fun ω ↦ a ω * b ω)) * x + gibbs μ W (fun ω ↦ b ω ^ 2) := by
    intro x
    have hobs : Obs (fun ω ↦ (x * a ω - b ω) ^ 2) ((|x| * Ka + Kb) ^ 2) :=
      obs_sq_of_obs (obs_sub_of_obs (obs_const_mul_of_obs ha x) hb)
    have h0 : 0 ≤ gibbs μ W (fun ω ↦ (x * a ω - b ω) ^ 2) :=
      le_gibbs_of_le hW hobs 0 (fun ω ↦ sq_nonneg _)
    have i1 := integrable_W_mul (μ := μ) hW (obs_sq_of_obs ha)
    have i2 := integrable_W_mul (μ := μ) hW (obs_mul_of_obs ha hb)
    have i3 := integrable_W_mul (μ := μ) hW (obs_sq_of_obs hb)
    have hsub : Integrable
        (fun ω ↦ x * x * (W ω * a ω ^ 2) - 2 * x * (W ω * (a ω * b ω))) (conf μ) :=
      (i1.const_mul (x * x)).sub (i2.const_mul (2 * x))
    have hexp : gibbs μ W (fun ω ↦ (x * a ω - b ω) ^ 2) =
        gibbs μ W (fun ω ↦ a ω ^ 2) * (x * x) +
          (-2 * gibbs μ W (fun ω ↦ a ω * b ω)) * x + gibbs μ W (fun ω ↦ b ω ^ 2) := by
      simp only [gibbs]
      have e : (fun ω ↦ W ω * (x * a ω - b ω) ^ 2) =
          fun ω ↦ (x * x * (W ω * a ω ^ 2) - 2 * x * (W ω * (a ω * b ω))) +
            W ω * b ω ^ 2 := by
        funext ω
        ring
      rw [e, integral_add hsub i3, integral_sub (i1.const_mul (x * x)) (i2.const_mul (2 * x)),
        integral_const_mul, integral_const_mul]
      ring
    rw [hexp] at h0
    exact h0
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have h4 : (-2 * gibbs μ W (fun ω ↦ a ω * b ω)) ^ 2 =
      4 * gibbs μ W (fun ω ↦ a ω * b ω) ^ 2 := by ring
  rw [h4] at hdisc
  linarith

end MeanAlgebra

/-! ## Section 3 (`MSC3`). The one-site conditional mean and the sweep: the algebra -/

section CondAlgebra

variable {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G}

/-- **`MSC3` (`condExp_const_mul_fun`).** -/
theorem condExp_const_mul_fun (W f : (S → G) → ℝ) (s : S) (c : ℝ) (ω : S → G) :
    condExp μ W s (fun ω' ↦ c * f ω') ω = c * condExp μ W s f ω := by
  simp only [condExp]
  have e : (fun g ↦ cond μ W s ω g * (c * f (Function.update ω s g))) =
      fun g ↦ c * (cond μ W s ω g * f (Function.update ω s g)) := by
    funext g
    ring
  rw [e, integral_const_mul]

/-- **`MSC3` (`condExp_mul_indep`).** A factor that does not read the site comes out of the
    conditional mean at the site. -/
theorem condExp_mul_indep (W a b : (S → G) → ℝ) (s : S)
    (hb : ∀ ω g, b (Function.update ω s g) = b ω) (ω : S → G) :
    condExp μ W s (fun ω' ↦ a ω' * b ω') ω = condExp μ W s a ω * b ω := by
  simp only [condExp, hb]
  have e : (fun g ↦ cond μ W s ω g * (a (Function.update ω s g) * b ω)) =
      fun g ↦ cond μ W s ω g * a (Function.update ω s g) * b ω := by
    funext g
    ring
  rw [e, integral_mul_const]

/-- **`MSC3` (`sweep_append_lists`).** -/
theorem sweep_append_lists (W : (S → G) → ℝ) (L₁ L₂ : List S) (f : (S → G) → ℝ) :
    sweep μ W (L₁ ++ L₂) f = sweep μ W L₂ (sweep μ W L₁ f) := by
  induction L₁ generalizing f with
  | nil => rfl
  | cons s L ih =>
    simp only [List.cons_append, sweep]
    exact ih _

/-- **`MSC3` (`sweep_const_mul_fun`).** -/
theorem sweep_const_mul_fun (W : (S → G) → ℝ) (c : ℝ) (L : List S) :
    ∀ f : (S → G) → ℝ, sweep μ W L (fun ω ↦ c * f ω) = fun ω ↦ c * sweep μ W L f ω := by
  induction L with
  | nil =>
    intro f
    rfl
  | cons s L ih =>
    intro f
    have e : condExp μ W s (fun ω ↦ c * f ω) = fun ω ↦ c * condExp μ W s f ω := by
      funext ω
      exact condExp_const_mul_fun W f s c ω
    change sweep μ W L (condExp μ W s (fun ω ↦ c * f ω)) =
      fun ω ↦ c * sweep μ W L (condExp μ W s f) ω
    rw [e]
    exact ih _

end CondAlgebra

section TrivialWeight

variable {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ]

/-- **`MSC3` (`cond_one_eq`).** The one-site conditional of the constant weight is `1`. -/
theorem cond_one_eq (s : S) (ω : S → G) (g : G) :
    cond μ (fun _ : S → G ↦ (1 : ℝ)) s ω g = 1 := by
  simp [cond, zsite]

/-- **`MSC3` (`interdep_one`).** The constant weight has no dependence between sites. -/
theorem interdep_one : Interdep μ (fun _ : S → G ↦ (1 : ℝ)) (fun _ _ ↦ 0) := by
  intro s t _ ω h
  have e : cond μ (fun _ : S → G ↦ (1 : ℝ)) s (Function.update ω t h) =
      cond μ (fun _ : S → G ↦ (1 : ℝ)) s ω := by
    funext g
    rw [cond_one_eq, cond_one_eq]
  exact le_of_eq (by rw [e, tv_self])

end TrivialWeight

section CondObs

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`MSC3` (`integrable_cond_mul_obs`).** -/
theorem integrable_cond_mul_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (ω : S → G) :
    Integrable (fun g ↦ cond μ W s ω g * f (Function.update ω s g)) μ := by
  have : Fintype S := Fintype.ofFinite S
  exact (cond_integrable hW s ω).mul_bdd
    (hf.meas.comp (measurable_update_spin ω s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)

/-- **`MSC3` (`condExp_sub_obs`).** -/
theorem condExp_sub_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f h : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hh : Obs h L) (ω : S → G) :
    condExp μ W s (fun ω' ↦ f ω' - h ω') ω = condExp μ W s f ω - condExp μ W s h ω := by
  simp only [condExp]
  rw [← integral_sub (integrable_cond_mul_obs hW s hf ω) (integrable_cond_mul_obs hW s hh ω)]
  apply integral_congr_ae
  filter_upwards with g
  ring

/-- **`MSC3` (`condExp_const_sub_obs`).** -/
theorem condExp_const_sub_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (c : ℝ) (ω : S → G) :
    condExp μ W s (fun ω' ↦ c - f ω') ω = c - condExp μ W s f ω := by
  have : Fintype S := Fintype.ofFinite S
  simp only [condExp]
  have e : (fun g ↦ cond μ W s ω g * (c - f (Function.update ω s g))) =
      fun g ↦ cond μ W s ω g * c - cond μ W s ω g * f (Function.update ω s g) := by
    funext g
    ring
  rw [e, integral_sub ((cond_integrable hW s ω).mul_const c)
    (integrable_cond_mul_obs hW s hf ω), integral_mul_const, cond_integral hW s ω, one_mul]

/-- **`MSC3` (`condExp_condExp_obs`).** The conditional mean at a site is idempotent. -/
theorem condExp_condExp_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    (f : (S → G) → ℝ) (ω : S → G) :
    condExp μ W s (condExp μ W s f) ω = condExp μ W s f ω := by
  have : Fintype S := Fintype.ofFinite S
  have h1 : condExp μ W s (condExp μ W s f) ω =
      ∫ g, cond μ W s ω g * condExp μ W s f (Function.update ω s g) ∂μ := rfl
  rw [h1]
  simp only [condExp_update]
  rw [integral_mul_const, cond_integral hW s ω, one_mul]

/-- **`MSC3` (`condExp_mono_obs`).** -/
theorem condExp_mono_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f h : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hh : Obs h L) (hle : ∀ ω, f ω ≤ h ω)
    (ω : S → G) : condExp μ W s f ω ≤ condExp μ W s h ω := by
  have : Fintype S := Fintype.ofFinite S
  exact integral_mono (integrable_cond_mul_obs hW s hf ω) (integrable_cond_mul_obs hW s hh ω)
    (fun g ↦ mul_le_mul_of_nonneg_left (hle _) (cond_nonneg hW s ω g))

/-- **`MSC5` (`obs_dev_sq`).** The squared deviation of a bounded observable at a site is a
    bounded observable. -/
theorem obs_dev_sq {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) :
    Obs (fun ω ↦ (f ω - condExp μ W s f ω) ^ 2) ((K + K) ^ 2) := by
  have : Fintype S := Fintype.ofFinite S
  exact obs_sq_of_obs (obs_sub_of_obs hf (condExp_obs hW s hf))

/-- **`MSC3` (`sweep_mono_obs`).** -/
theorem sweep_mono_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (L : List S) :
    ∀ {f h : (S → G) → ℝ} {K K' : ℝ}, Obs f K → Obs h K' → (∀ ω, f ω ≤ h ω) →
      ∀ ω, sweep μ W L f ω ≤ sweep μ W L h ω := by
  have : Fintype S := Fintype.ofFinite S
  induction L with
  | nil =>
    intro f h K K' _ _ hle ω
    exact hle ω
  | cons s L ih =>
    intro f h K K' hf hh hle ω
    exact ih (condExp_obs hW s hf) (condExp_obs hW s hh) (condExp_mono_obs hW s hf hh hle) ω

/-- **`MSC3` (`sweep_add_const_obs`).** -/
theorem sweep_add_const_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (c : ℝ)
    (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Obs f K →
      sweep μ W L (fun ω ↦ f ω + c) = fun ω ↦ sweep μ W L f ω + c := by
  have : Fintype S := Fintype.ofFinite S
  induction L with
  | nil =>
    intro f K _
    rfl
  | cons s L ih =>
    intro f K hf
    have e : condExp μ W s (fun ω ↦ f ω + c) = fun ω ↦ condExp μ W s f ω + c := by
      funext ω
      exact condExp_add_const hW s hf c ω
    change sweep μ W L (condExp μ W s (fun ω ↦ f ω + c)) =
      fun ω ↦ sweep μ W L (condExp μ W s f) ω + c
    rw [e]
    exact ih (condExp_obs hW s hf)

/-- **`MSC3` (`sweep_const_sub_obs`).** -/
theorem sweep_const_sub_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (c : ℝ)
    (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Obs f K →
      sweep μ W L (fun ω ↦ c - f ω) = fun ω ↦ c - sweep μ W L f ω := by
  have : Fintype S := Fintype.ofFinite S
  induction L with
  | nil =>
    intro f K _
    rfl
  | cons s L ih =>
    intro f K hf
    have e : condExp μ W s (fun ω ↦ c - f ω) = fun ω ↦ c - condExp μ W s f ω := by
      funext ω
      exact condExp_const_sub_obs hW s hf c ω
    change sweep μ W L (condExp μ W s (fun ω ↦ c - f ω)) =
      fun ω ↦ c - sweep μ W L (condExp μ W s f) ω
    rw [e]
    exact ih (condExp_obs hW s hf)

/-! ## Section 4 (`MSC4`). The sweep forgets its start -/

/-- **`MSC4` (`const_mul_condExp_one_le_condExp`).** The conditional mean of a nonnegative
    observable under a weight between `m` and `M` is at least `m / M` times its conditional mean
    under the constant weight. -/
theorem const_mul_condExp_one_le_condExp {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (s : S) {v : (S → G) → ℝ} {K : ℝ} (hv : Obs v K) (hv0 : ∀ ω, 0 ≤ v ω) (ω : S → G) :
    m / M * condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v ω ≤ condExp μ W s v ω := by
  have : Fintype S := Fintype.ofFinite S
  have hM : 0 < M := lt_of_lt_of_le (hW.pos ω) (hW.hi ω)
  have hz : zsite μ W s ω ≤ M := by
    have h := integral_mono (integrable_W_update (μ := μ) hW s ω) (integrable_const M)
      (fun g ↦ hW.hi _)
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h
  have hvint : Integrable (fun g ↦ v (Function.update ω s g)) μ :=
    integrable_of_abs_le μ _ (hv.meas.comp (measurable_update_spin ω s)).aestronglyMeasurable K
      (fun g ↦ hv.bd _)
  have h1 : condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v ω = ∫ g, v (Function.update ω s g) ∂μ := by
    simp only [condExp, cond_one_eq, one_mul]
  rw [h1, ← integral_const_mul]
  refine integral_mono (hvint.const_mul _) (integrable_cond_mul_obs hW s hv ω) fun g ↦ ?_
  have hc : m / M ≤ cond μ W s ω g := by
    unfold cond
    rw [div_le_div_iff₀ hM (zsite_pos hW s ω)]
    exact mul_le_mul (hW.lo _) hz (zsite_pos hW s ω).le (hW.pos _).le
  exact mul_le_mul_of_nonneg_right hc (hv0 _)

/-- **`MSC4` (`pow_mul_sweep_one_le_sweep`).** A sweep of a nonnegative observable under a weight
    between `m` and `M` is at least `(m / M) ^ length` times its sweep under the constant
    weight. -/
theorem pow_mul_sweep_one_le_sweep {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (L : List S) :
    ∀ {v : (S → G) → ℝ} {K : ℝ}, Obs v K → (∀ ω, 0 ≤ v ω) →
      ∀ ω, (m / M) ^ L.length * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L v ω ≤ sweep μ W L v ω := by
  have : Fintype S := Fintype.ofFinite S
  have h1 : Weight (fun _ : S → G ↦ (1 : ℝ)) 1 1 := weight_one
  induction L with
  | nil =>
    intro v K _ _ ω
    simp [sweep]
  | cons s L ih =>
    intro v K hv hv0 ω
    have hq0 : 0 ≤ m / M :=
      div_nonneg hW.mpos.le (le_trans hW.mpos.le (le_trans (hW.lo ω) (hW.hi ω)))
    have hv1 : Obs (condExp μ W s v) K := condExp_obs hW s hv
    have ha1 : Obs (condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v) K := condExp_obs h1 s hv
    have hv10 : ∀ ω, 0 ≤ condExp μ W s v ω := fun ω ↦
      integral_nonneg fun g ↦ mul_nonneg (cond_nonneg hW s ω g) (hv0 _)
    have hstep : ∀ ω, m / M * condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v ω ≤ condExp μ W s v ω :=
      fun ω ↦ const_mul_condExp_one_le_condExp hW s hv hv0 ω
    have hih := ih hv1 hv10 ω
    have hmono : m / M * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L
        (condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v) ω ≤
        sweep μ (fun _ : S → G ↦ (1 : ℝ)) L (condExp μ W s v) ω := by
      have h := sweep_mono_obs (μ := μ) h1 L (obs_const_mul_of_obs ha1 (m / M)) hv1 hstep ω
      rw [sweep_const_mul_fun] at h
      exact h
    change (m / M) ^ (L.length + 1) * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L
        (condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v) ω ≤ sweep μ W L (condExp μ W s v) ω
    calc (m / M) ^ (L.length + 1) * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L
          (condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v) ω
        = (m / M) ^ L.length * (m / M * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L
            (condExp μ (fun _ : S → G ↦ (1 : ℝ)) s v) ω) := by ring
      _ ≤ (m / M) ^ L.length * sweep μ (fun _ : S → G ↦ (1 : ℝ)) L (condExp μ W s v) ω :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hq0 _)
      _ ≤ sweep μ W L (condExp μ W s v) ω := hih

end CondObs

section Doeblin

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`MSC4` (`sweep_one_univ_const`).** One sweep of every site under the constant weight is a
    constant. -/
theorem sweep_one_univ_const {v : (S → G) → ℝ} {K : ℝ} (hv : Obs v K) (ω ω' : S → G) :
    sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList v ω =
      sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList v ω' := by
  have h1 : Weight (fun _ : S → G ↦ (1 : ℝ)) 1 1 := weight_one
  have hK : 0 ≤ K := hv.nonneg_K
  have hosc0 : OscBound v (fun _ ↦ 2 * K) := by
    intro s ω g g'
    have h := abs_sub (v (Function.update ω s g)) (v (Function.update ω s g'))
    linarith [hv.bd (Function.update ω s g), hv.bd (Function.update ω s g')]
  have hosc := oscBound_sweep (μ := μ) h1 (fun _ _ ↦ (0 : ℝ)) interdep_one
    (univ : Finset S).toList hv (fun _ ↦ 2 * K) hosc0
  have hglob := abs_sub_le_sum_osc _ _ hosc ω ω'
  have htot := applyB_total_le (fun _ _ : S ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl) 0 zero_le_one
    (fun _ ↦ by simp) (univ : Finset S).toList (Finset.nodup_toList _) (fun _ ↦ 2 * K)
    (fun _ ↦ by linarith)
  rw [Finset.toList_toFinset] at htot
  have hzero : ∑ t, applyB (fun _ _ : S ↦ (0 : ℝ)) (univ : Finset S).toList
      (fun _ ↦ 2 * K) t ≤ 0 := by
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans hglob hzero))

/-- **`MSC4` (`exists_range_sweep_univ`).** ONE SWEEP OF EVERY SITE SHRINKS THE RANGE. An
    observable with values in `[lo, hi]` has, after one sweep of every site under a weight
    between `m` and `M`, values in an interval of the length
    `(1 - (m / M) ^ |S|) * (hi - lo)`. -/
theorem exists_range_sweep_univ {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {u : (S → G) → ℝ} {K : ℝ} (hu : Obs u K) (lo hi : ℝ) (hlo : ∀ ω, lo ≤ u ω)
    (hhi : ∀ ω, u ω ≤ hi) :
    ∃ lo' hi' : ℝ,
      hi' - lo' = (1 - (m / M) ^ (univ : Finset S).toList.length) * (hi - lo) ∧
      ∀ ω, lo' ≤ sweep μ W (univ : Finset S).toList u ω ∧
        sweep μ W (univ : Finset S).toList u ω ≤ hi' := by
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have h1 : Weight (fun _ : S → G ↦ (1 : ℝ)) 1 1 := weight_one
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList u ω₀ :=
    ⟨_, rfl⟩
  have hconst : ∀ ω, sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList u ω = c :=
    fun ω ↦ by rw [hc]; exact sweep_one_univ_const hu ω ω₀
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (m / M) ^ (univ : Finset S).toList.length := ⟨_, rfl⟩
  refine ⟨lo + ε * (c - lo), hi - ε * (hi - c), by rw [hε]; ring, fun ω ↦ ⟨?_, ?_⟩⟩
  · have hv : Obs (fun ω ↦ u ω + -lo) (K + |-lo|) := obs_add_const hu (-lo)
    have hv0 : ∀ ω, 0 ≤ u ω + -lo := fun ω ↦ by linarith [hlo ω]
    have h := pow_mul_sweep_one_le_sweep (μ := μ) hW (univ : Finset S).toList hv hv0 ω
    have e1 : sweep μ W (univ : Finset S).toList (fun ω ↦ u ω + -lo) ω =
        sweep μ W (univ : Finset S).toList u ω + -lo :=
      congrFun (sweep_add_const_obs hW (-lo) (univ : Finset S).toList hu) ω
    have e2 : sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList
        (fun ω ↦ u ω + -lo) ω = c + -lo := by
      rw [← hconst ω]
      exact congrFun (sweep_add_const_obs (μ := μ) h1 (-lo) (univ : Finset S).toList hu) ω
    rw [e1, e2, ← hε] at h
    linarith
  · have hv : Obs (fun ω ↦ hi - u ω) (|hi| + K) := obs_sub_of_obs (obs_const_fun hi) hu
    have hv0 : ∀ ω, 0 ≤ hi - u ω := fun ω ↦ by linarith [hhi ω]
    have h := pow_mul_sweep_one_le_sweep (μ := μ) hW (univ : Finset S).toList hv hv0 ω
    have e1 : sweep μ W (univ : Finset S).toList (fun ω ↦ hi - u ω) ω =
        hi - sweep μ W (univ : Finset S).toList u ω :=
      congrFun (sweep_const_sub_obs hW hi (univ : Finset S).toList hu) ω
    have e2 : sweep μ (fun _ : S → G ↦ (1 : ℝ)) (univ : Finset S).toList
        (fun ω ↦ hi - u ω) ω = hi - c := by
      rw [← hconst ω]
      exact congrFun (sweep_const_sub_obs (μ := μ) h1 hi (univ : Finset S).toList hu) ω
    rw [e1, e2, ← hε] at h
    linarith

/-- **`MSC4` (`exists_range_sweep_fullSweeps`).** `n` full sweeps shrink the range by the `n`-th
    power. -/
theorem exists_range_sweep_fullSweeps {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (n : ℕ) :
    ∀ {u : (S → G) → ℝ} {K : ℝ}, Obs u K → ∀ lo hi : ℝ, (∀ ω, lo ≤ u ω) → (∀ ω, u ω ≤ hi) →
      ∃ lo' hi' : ℝ,
        hi' - lo' ≤ (1 - (m / M) ^ (univ : Finset S).toList.length) ^ n * (hi - lo) ∧
        ∀ ω, lo' ≤ sweep μ W (fullSweeps S n) u ω ∧ sweep μ W (fullSweeps S n) u ω ≤ hi' := by
  induction n with
  | zero =>
    intro u K _ lo hi hlo hhi
    refine ⟨lo, hi, by simp, fun ω ↦ ?_⟩
    simpa [fullSweeps, sweep] using And.intro (hlo ω) (hhi ω)
  | succ n ih =>
    intro u K hu lo hi hlo hhi
    obtain ⟨lo₁, hi₁, hlen₁, hr₁⟩ := exists_range_sweep_univ (μ := μ) hW hu lo hi hlo hhi
    obtain ⟨lo', hi', hlen', hr'⟩ := ih (sweep_obs hW (univ : Finset S).toList hu) lo₁ hi₁
      (fun ω ↦ (hr₁ ω).1) (fun ω ↦ (hr₁ ω).2)
    refine ⟨lo', hi', ?_, fun ω ↦ ?_⟩
    · rw [hlen₁] at hlen'
      calc hi' - lo'
          ≤ (1 - (m / M) ^ (univ : Finset S).toList.length) ^ n *
              ((1 - (m / M) ^ (univ : Finset S).toList.length) * (hi - lo)) := hlen'
        _ = (1 - (m / M) ^ (univ : Finset S).toList.length) ^ (n + 1) * (hi - lo) := by ring
    · have e : sweep μ W (fullSweeps S (n + 1)) u =
          sweep μ W (fullSweeps S n) (sweep μ W (univ : Finset S).toList u) := by
        change sweep μ W ((univ : Finset S).toList ++ fullSweeps S n) u = _
        exact sweep_append_lists W _ _ u
      rw [e]
      exact hr' ω

/-- **`MSC4` (`abs_sweep_fullSweeps_sub_gibbs_le`).** THE SWEEP FORGETS ITS START. Under a weight
    between `m` and `M`, `n` full sweeps of an observable bounded by `K` are within
    `(1 - (m / M) ^ |S|) ^ n * (2 * K)` of its mean, at every configuration. -/
theorem abs_sweep_fullSweeps_sub_gibbs_le {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (n : ℕ) (ω : S → G) :
    |sweep μ W (fullSweeps S n) f ω - gibbs μ W f| ≤
      (1 - (m / M) ^ (univ : Finset S).toList.length) ^ n * (2 * K) := by
  obtain ⟨lo', hi', hlen, hr⟩ := exists_range_sweep_fullSweeps (μ := μ) hW n hf (-K) K
    (fun ω ↦ neg_le_of_abs_le (hf.bd ω)) (fun ω ↦ le_of_abs_le (hf.bd ω))
  have hobs := sweep_obs (μ := μ) hW (fullSweeps S n) hf
  have h1 := le_gibbs_of_le (μ := μ) hW hobs lo' (fun ω ↦ (hr ω).1)
  have h2 := gibbs_le_of_le (μ := μ) hW hobs hi' (fun ω ↦ (hr ω).2)
  rw [gibbs_sweep hW (fullSweeps S n) hf] at h1 h2
  have h3 := hr ω
  have h4 : hi' - lo' ≤ (1 - (m / M) ^ (univ : Finset S).toList.length) ^ n * (2 * K) := by
    have e : K - -K = 2 * K := by ring
    rw [e] at hlen
    exact hlen
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

end Doeblin

/-! ## Section 5 (`MSC5`). The mean-square deviation at a site -/

section MeanSquareDefs

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]

/-- **`MSC5` (`msDev`).** THE MEAN-SQUARE DEVIATION AT A SITE: the mean under the weight of
    `(f - condExp s f) ^ 2`, the mean conditional variance of `f` at `s`. -/
noncomputable def msDev (μ : MeasureTheory.Measure G) (W : (S → G) → ℝ) (s : S)
    (f : (S → G) → ℝ) : ℝ :=
  gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) ^ 2)

/-- **`MSC5` (`MSOscBound`).** A bound of the root mean square deviations of an observable. -/
def MSOscBound (μ : MeasureTheory.Measure G) (W f : (S → G) → ℝ) (d : S → ℝ) : Prop :=
  ∀ t, Real.sqrt (msDev μ W t f) ≤ d t

/-- **`MSC5` (`MSInterdep`).** THE MEAN-SQUARE FORM OF THE PAIR HYPOTHESIS. Conditioning at `s`
    raises the root mean square deviation at `t ≠ s` by at most `C s t` times the root mean
    square deviation at `s`, for every bounded observable. -/
def MSInterdep (μ : MeasureTheory.Measure G) (W : (S → G) → ℝ) (C : S → S → ℝ) : Prop :=
  ∀ s t, s ≠ t → ∀ (f : (S → G) → ℝ) (K : ℝ), Obs f K →
    Real.sqrt (msDev μ W t (condExp μ W s f)) ≤
      Real.sqrt (msDev μ W t f) + C s t * Real.sqrt (msDev μ W s f)

/-- **`MSC5` (`msOscBound_nonneg`).** -/
theorem msOscBound_nonneg {μ : MeasureTheory.Measure G} {W f : (S → G) → ℝ} {d : S → ℝ}
    (h : MSOscBound μ W f d) (t : S) : 0 ≤ d t :=
  le_trans (Real.sqrt_nonneg _) (h t)

end MeanSquareDefs

section MeanSquare

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`MSC5` (`msDev_nonneg`).** -/
theorem msDev_nonneg {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) : 0 ≤ msDev μ W s f :=
  le_gibbs_of_le hW (obs_dev_sq hW s hf) 0 (fun _ ↦ sq_nonneg _)

/-- **`MSC5` (`msDev_condExp_self`).** A conditional mean at `s` has no deviation at `s`. -/
theorem msDev_condExp_self {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    (f : (S → G) → ℝ) : msDev μ W s (condExp μ W s f) = 0 := by
  have e : (fun ω ↦ (condExp μ W s f ω - condExp μ W s (condExp μ W s f) ω) ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    funext ω
    rw [condExp_condExp_obs hW s f ω, sub_self]
    norm_num
  change gibbs μ W (fun ω ↦ (condExp μ W s f ω - condExp μ W s (condExp μ W s f) ω) ^ 2) = 0
  rw [e]
  exact gibbs_zero_fun W

/-- **`MSC5` (`gibbs_dev_mul_indep_eq_zero`).** THE DEVIATION AT A SITE IS ORTHOGONAL TO WHAT
    DOES NOT READ THE SITE. -/
theorem gibbs_dev_mul_indep_eq_zero {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f b : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hb : Obs b L)
    (hbs : ∀ ω g, b (Function.update ω s g) = b ω) :
    gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * b ω) = 0 := by
  have hdev : Obs (fun ω ↦ f ω - condExp μ W s f ω) (K + K) :=
    obs_sub_of_obs hf (condExp_obs hW s hf)
  have hobs : Obs (fun ω ↦ (f ω - condExp μ W s f ω) * b ω) ((K + K) * L) :=
    obs_mul_of_obs hdev hb
  rw [← gibbs_condExp hW s hobs]
  have e : condExp μ W s (fun ω ↦ (f ω - condExp μ W s f ω) * b ω) = fun _ ↦ (0 : ℝ) := by
    funext ω
    rw [condExp_mul_indep W (fun ω ↦ f ω - condExp μ W s f ω) b s hbs ω,
      condExp_sub_obs hW s hf (condExp_obs hW s hf) ω, condExp_condExp_obs hW s f ω, sub_self,
      zero_mul]
  rw [e]
  exact gibbs_zero_fun W

/-- **`MSC5` (`abs_gibbs_dev_mul_le`).** The mean of the deviation of `f` at `s` against `g` is
    at most the product of the root mean square deviations of `f` and of `g` at `s`. -/
theorem abs_gibbs_dev_mul_le {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f g : (S → G) → ℝ} {K Kg : ℝ} (hf : Obs f K) (hg : Obs g Kg) :
    |gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * g ω)| ≤
      Real.sqrt (msDev μ W s f) * Real.sqrt (msDev μ W s g) := by
  have hdf : Obs (fun ω ↦ f ω - condExp μ W s f ω) (K + K) :=
    obs_sub_of_obs hf (condExp_obs hW s hf)
  have hdg : Obs (fun ω ↦ g ω - condExp μ W s g ω) (Kg + Kg) :=
    obs_sub_of_obs hg (condExp_obs hW s hg)
  have hEg : Obs (condExp μ W s g) Kg := condExp_obs hW s hg
  have h0 := gibbs_dev_mul_indep_eq_zero (μ := μ) hW s hf hEg
    (fun ω x ↦ condExp_update W s g ω x)
  have e : (fun ω ↦ (f ω - condExp μ W s f ω) * (g ω - condExp μ W s g ω)) =
      fun ω ↦ (f ω - condExp μ W s f ω) * g ω -
        (f ω - condExp μ W s f ω) * condExp μ W s g ω := by
    funext ω
    ring
  have hfg : gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * (g ω - condExp μ W s g ω)) =
      gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * g ω) := by
    rw [e, gibbs_sub hW (obs_mul_of_obs hdf hg) (obs_mul_of_obs hdf hEg), h0, sub_zero]
  rw [← hfg]
  have hcs := sq_gibbs_mul_le (μ := μ) hW hdf hdg
  have hA := msDev_nonneg (μ := μ) hW s hf
  calc |gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * (g ω - condExp μ W s g ω))|
      ≤ Real.sqrt (msDev μ W s f * msDev μ W s g) := Real.abs_le_sqrt hcs
    _ = Real.sqrt (msDev μ W s f) * Real.sqrt (msDev μ W s g) := Real.sqrt_mul hA _

/-! ## Section 6 (`MSC6`). The sweep in mean square -/

/-- **`MSC6` (`msOscBound_condExp`).** One conditioning moves the deviation bounds by one step
    of the sweep matrix. -/
theorem msOscBound_condExp {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (C : S → S → ℝ)
    (hC0 : ∀ s t, 0 ≤ C s t) (hC : MSInterdep μ W C) {f : (S → G) → ℝ} {K : ℝ}
    (hf : Obs f K) (d : S → ℝ) (hfd : MSOscBound μ W f d) (s : S) :
    MSOscBound μ W (condExp μ W s f) (stepB C s d) := by
  intro t
  by_cases h : t = s
  · rw [h, stepB_self, msDev_condExp_self hW s f, Real.sqrt_zero]
  · rw [stepB_of_ne C s d h]
    calc Real.sqrt (msDev μ W t (condExp μ W s f))
        ≤ Real.sqrt (msDev μ W t f) + C s t * Real.sqrt (msDev μ W s f) :=
          hC s t (Ne.symm h) f K hf
      _ ≤ d t + C s t * d s :=
          add_le_add (hfd t) (mul_le_mul_of_nonneg_left (hfd s) (hC0 s t))

/-- **`MSC6` (`msOscBound_sweep`).** The deviation bounds follow the sweep. -/
theorem msOscBound_sweep {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (C : S → S → ℝ)
    (hC0 : ∀ s t, 0 ≤ C s t) (hC : MSInterdep μ W C) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Obs f K → ∀ d : S → ℝ, MSOscBound μ W f d →
      MSOscBound μ W (sweep μ W L f) (applyB C L d) := by
  induction L with
  | nil =>
    intro f K _ d hfd
    exact hfd
  | cons s L ih =>
    intro f K hf d hfd
    exact ih (condExp_obs hW s hf) _ (msOscBound_condExp hW C hC0 hC hf d hfd s)

/-- **`MSC6` (`abs_gibbs_mul_sub_gibbs_sweep_mul_le`).** THE TELESCOPING IN MEAN SQUARE: a sweep
    of `f` moves the mean of `f * g` by at most `Σ_t e t * removed t`, `e` the deviations of
    `g`. -/
theorem abs_gibbs_mul_sub_gibbs_sweep_mul_le {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hC : MSInterdep μ W C) {g : (S → G) → ℝ}
    {Kg : ℝ} (hg : Obs g Kg) (e : S → ℝ) (hge : MSOscBound μ W g e) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Obs f K → ∀ d : S → ℝ, MSOscBound μ W f d →
      |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W (fun ω ↦ sweep μ W L f ω * g ω)| ≤
        ∑ t, e t * removed C L d t := by
  induction L with
  | nil =>
    intro f K _ d _
    simp [sweep, removed]
  | cons s L ih =>
    intro f K hf d hfd
    have hE : Obs (condExp μ W s f) K := condExp_obs hW s hf
    have h1 : |gibbs μ W (fun ω ↦ f ω * g ω) -
        gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω)| ≤ e s * d s := by
      have e1 : (fun ω ↦ (f ω - condExp μ W s f ω) * g ω) =
          fun ω ↦ f ω * g ω - condExp μ W s f ω * g ω := by
        funext ω
        ring
      have h := abs_gibbs_dev_mul_le (μ := μ) hW s hf hg
      rw [e1, gibbs_sub hW (obs_mul_of_obs hf hg) (obs_mul_of_obs hE hg)] at h
      calc |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω)|
          ≤ Real.sqrt (msDev μ W s f) * Real.sqrt (msDev μ W s g) := h
        _ ≤ d s * e s :=
            mul_le_mul (hfd s) (hge s) (Real.sqrt_nonneg _) (msOscBound_nonneg hfd s)
        _ = e s * d s := mul_comm _ _
    have h2 := ih hE (stepB C s d) (msOscBound_condExp hW C hC0 hC hf d hfd s)
    have hsum : ∑ t, e t * removed C (s :: L) d t =
        e s * d s + ∑ t, e t * removed C L (stepB C s d) t := by
      simp only [removed, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    change |gibbs μ W (fun ω ↦ f ω * g ω) -
        gibbs μ W (fun ω ↦ sweep μ W L (condExp μ W s f) ω * g ω)| ≤
      e s * d s + ∑ t, e t * removed C L (stepB C s d) t
    calc |gibbs μ W (fun ω ↦ f ω * g ω) -
          gibbs μ W (fun ω ↦ sweep μ W L (condExp μ W s f) ω * g ω)|
        = |(gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω)) +
            (gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω) -
              gibbs μ W (fun ω ↦ sweep μ W L (condExp μ W s f) ω * g ω))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω)| +
            |gibbs μ W (fun ω ↦ condExp μ W s f ω * g ω) -
              gibbs μ W (fun ω ↦ sweep μ W L (condExp μ W s f) ω * g ω)| := abs_add_le _ _
      _ ≤ e s * d s + ∑ t, e t * removed C L (stepB C s d) t := add_le_add h1 h2

/-- **`MSC6` (`msOscBound_of_oscBound`).** An oscillation bound is a bound of the root mean
    square deviations, under every weight. -/
theorem msOscBound_of_oscBound {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (d : S → ℝ) (hfd : OscBound f d) :
    MSOscBound μ W f d := by
  intro t
  have hd0 : 0 ≤ d t := oscBound_nonneg hfd t
  have hpt : ∀ ω, |f ω - condExp μ W t f ω| ≤ d t := by
    intro ω
    have hosc : ∀ g, |f ω - f (Function.update ω t g)| ≤ d t := by
      intro g
      have h := hfd t ω (ω t) g
      rwa [Function.update_eq_self] at h
    have hobs : Obs (fun ω' ↦ f ω - f ω') (|f ω| + K) :=
      obs_sub_of_obs (obs_const_fun (f ω)) hf
    have hint := integrable_cond_mul_obs (μ := μ) hW t hobs ω
    rw [← condExp_const_sub_obs hW t hf (f ω) ω]
    change |∫ g, cond μ W t ω g * (f ω - f (Function.update ω t g)) ∂μ| ≤ d t
    calc |∫ g, cond μ W t ω g * (f ω - f (Function.update ω t g)) ∂μ|
        ≤ ∫ g, |cond μ W t ω g * (f ω - f (Function.update ω t g))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, cond μ W t ω g * d t ∂μ := by
          refine integral_mono hint.abs ((cond_integrable hW t ω).mul_const (d t)) fun g ↦ ?_
          have hc := cond_nonneg (μ := μ) hW t ω g
          calc |cond μ W t ω g * (f ω - f (Function.update ω t g))|
              = cond μ W t ω g * |f ω - f (Function.update ω t g)| := by
                rw [abs_mul, abs_of_nonneg hc]
            _ ≤ cond μ W t ω g * d t := mul_le_mul_of_nonneg_left (hosc g) hc
      _ = d t := by rw [integral_mul_const, cond_integral hW t ω, one_mul]
  have hsq : msDev μ W t f ≤ d t ^ 2 :=
    gibbs_le_of_le hW (obs_dev_sq hW t hf) (d t ^ 2) fun ω ↦
      sq_le_sq' (abs_le.mp (hpt ω)).1 (abs_le.mp (hpt ω)).2
  calc Real.sqrt (msDev μ W t f) ≤ Real.sqrt (d t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = d t := Real.sqrt_sq hd0

/-! ## Section 7 (`MSC7`). The covariance in mean square with weighted rows -/

/-- **`MSC7` (`cov_meanSquare_weighted`).** THE COVARIANCE IN MEAN SQUARE WITH WEIGHTED ROWS.
    FROM the mean-square sweep inequality `MSInterdep W C` with rows in the positive weights `w`
    at most `α < 1`: for an observable `f` of root mean square deviations `d` and an observable
    `g` of root mean square deviations `e t ≤ B * w t`, the covariance of `f` and `g` under `W`
    is at most `B * (Σ_t w t * d t) / (1 - α)` in absolute value. -/
theorem cov_meanSquare_weighted {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hC : MSInterdep μ W C) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (α : ℝ) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (d : S → ℝ) (hfd : MSOscBound μ W f d)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Obs g Kg) (e : S → ℝ) (hge : MSOscBound μ W g e)
    (B : ℝ) (hB0 : 0 ≤ B) (heB : ∀ t, e t ≤ B * w t) :
    |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g| ≤
      B * (∑ t, w t * d t) / (1 - α) := by
  have hd0 : ∀ t, 0 ≤ d t := msOscBound_nonneg hfd
  have hwd0 : ∀ t, 0 ≤ w t * d t := fun t ↦ mul_nonneg (hw t).le (hd0 t)
  have hC' : ∀ s t, 0 ≤ rescaleC C w s t := rescaleC_nonneg C hC0 w hw
  have hrow' : ∀ s, ∑ t, rescaleC C w s t ≤ α := sum_rescaleC_le C w hw α hrow
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have hM : 0 < M := lt_of_lt_of_le (hW.pos ω₀) (hW.hi ω₀)
  have hq0 : 0 ≤ m / M := div_nonneg hW.mpos.le hM.le
  have hq1 : m / M ≤ 1 := (div_le_one hM).mpr (le_trans (hW.lo ω₀) (hW.hi ω₀))
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - (m / M) ^ (univ : Finset S).toList.length := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    have h := pow_le_one₀ (n := (univ : Finset S).toList.length) hq0 hq1
    rw [hθ]
    linarith
  have hθ1 : θ < 1 := by
    have h := pow_pos (div_pos hW.mpos hM) (univ : Finset S).toList.length
    rw [hθ]
    linarith
  have hclose : ∀ (n : ℕ) (ω : S → G),
      |sweep μ W (fullSweeps S n) f ω - gibbs μ W f| ≤ θ ^ n * (2 * K) := by
    intro n ω
    rw [hθ]
    exact abs_sweep_fullSweeps_sub_gibbs_le hW hf n ω
  have hK0 : 0 ≤ K := hf.nonneg_K
  have hKg0 : 0 ≤ Kg := hg.nonneg_K
  have hm : ∀ n : ℕ, |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g| ≤
      B * (∑ t, w t * d t) / (1 - α) + θ ^ n * (2 * K * Kg) := by
    intro n
    have hA := abs_gibbs_mul_sub_gibbs_sweep_mul_le hW C hC0 hC hg e hge (fullSweeps S n) hf d
      hfd
    have hrem0 := removed_nonneg C hC0 (fullSweeps S n) d hd0
    have hremsum : ∑ t, e t * removed C (fullSweeps S n) d t ≤
        B * (∑ t, w t * d t) / (1 - α) := by
      calc ∑ t, e t * removed C (fullSweeps S n) d t
          ≤ ∑ t, B * removed (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) t := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [removed_rescaleC C w hw (fullSweeps S n) d t]
            calc e t * removed C (fullSweeps S n) d t
                ≤ B * w t * removed C (fullSweeps S n) d t :=
                  mul_le_mul_of_nonneg_right (heB t) (hrem0 t)
              _ = B * (w t * removed C (fullSweeps S n) d t) := by ring
        _ = B * ∑ t, removed (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) t := by
            rw [Finset.mul_sum]
        _ ≤ B * ((∑ t, w t * d t) / (1 - α)) :=
            mul_le_mul_of_nonneg_left
              (sum_removed_le (rescaleC C w) hC' α hα1 hrow' (fullSweeps S n) _ hwd0) hB0
        _ = B * (∑ t, w t * d t) / (1 - α) := by ring
    have hobs : Obs (sweep μ W (fullSweeps S n) f) K := sweep_obs hW (fullSweeps S n) hf
    have hBn : |gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω) -
        gibbs μ W f * gibbs μ W g| ≤ θ ^ n * (2 * K * Kg) := by
      have e1 : (fun ω ↦ (sweep μ W (fullSweeps S n) f ω - gibbs μ W f) * g ω) =
          fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω - gibbs μ W f * g ω := by
        funext ω
        ring
      have hval : gibbs μ W (fun ω ↦ (sweep μ W (fullSweeps S n) f ω - gibbs μ W f) * g ω) =
          gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω) -
            gibbs μ W f * gibbs μ W g := by
        rw [e1, gibbs_sub hW (obs_mul_of_obs hobs hg)
          (obs_const_mul_of_obs hg (gibbs μ W f)), gibbs_const_mul_fun]
      rw [← hval]
      have hobs2 : Obs (fun ω ↦ (sweep μ W (fullSweeps S n) f ω - gibbs μ W f) * g ω)
          ((K + |gibbs μ W f|) * Kg) :=
        obs_mul_of_obs (obs_sub_of_obs hobs (obs_const_fun (gibbs μ W f))) hg
      refine abs_gibbs_le hW hobs2 (θ ^ n * (2 * K * Kg)) fun ω ↦ ?_
      calc |(sweep μ W (fullSweeps S n) f ω - gibbs μ W f) * g ω|
          = |sweep μ W (fullSweeps S n) f ω - gibbs μ W f| * |g ω| := abs_mul _ _
        _ ≤ θ ^ n * (2 * K) * Kg :=
            mul_le_mul (hclose n ω) (hg.bd ω) (abs_nonneg _)
              (mul_nonneg (pow_nonneg hθ0 n) (by linarith))
        _ = θ ^ n * (2 * K * Kg) := by ring
    calc |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g|
        = |(gibbs μ W (fun ω ↦ f ω * g ω) -
              gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω)) +
            (gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω) -
              gibbs μ W f * gibbs μ W g)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |gibbs μ W (fun ω ↦ f ω * g ω) -
              gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω)| +
            |gibbs μ W (fun ω ↦ sweep μ W (fullSweeps S n) f ω * g ω) -
              gibbs μ W f * gibbs μ W g| := abs_add_le _ _
      _ ≤ B * (∑ t, w t * d t) / (1 - α) + θ ^ n * (2 * K * Kg) :=
          add_le_add (le_trans hA hremsum) hBn
  by_contra hcon
  rw [not_le] at hcon
  have hKK0 : 0 ≤ 2 * K * Kg := mul_nonneg (mul_nonneg (by norm_num) hK0) hKg0
  rcases hKK0.lt_or_eq with hpos | hzero
  · have hεpos : 0 < (|gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g| -
        B * (∑ t, w t * d t) / (1 - α)) / (2 * K * Kg) := div_pos (by linarith) hpos
    obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hεpos hθ1
    have h2 := mul_lt_mul_of_pos_right hnε hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at h2
    linarith [hm n]
  · have h0 := hm 0
    rw [← hzero, mul_zero, add_zero] at h0
    linarith

/-! ## Section 8 (`MSC8`). The two ends of a family of weights -/

/-- **`MSC8` (`comparison_meanSquare_family`).** THE TWO ENDS OF A FAMILY OF WEIGHTS. For a
    family `Wf lam` of weights, `lam` in `[0, 1]`, along which the mean of `f` has the
    derivative `mean (f * hfam lam) - mean f * mean (hfam lam)`: FROM the mean-square sweep
    inequality of every `Wf lam` with one matrix `C` of weighted rows at most `α < 1`, root mean
    square deviations `d` of `f` and `b t ≤ B * w t` of `hfam lam` under every `Wf lam`, the
    means of `f` at the two ends differ by at most `B * (Σ_t w t * d t) / (1 - α)`. -/
theorem comparison_meanSquare_family (Wf hfam : ℝ → (S → G) → ℝ)
    (hWf : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ m M : ℝ, Weight (Wf lam) m M)
    (hho : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ Kh : ℝ, Obs (hfam lam) Kh)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K)
    (hder : ∀ lam ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun x ↦ gibbs μ (Wf x) f)
      (gibbs μ (Wf lam) (fun ω ↦ f ω * hfam lam ω) -
        gibbs μ (Wf lam) f * gibbs μ (Wf lam) (hfam lam)) (Set.Icc (0 : ℝ) 1) lam)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t)
    (hC : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSInterdep μ (Wf lam) C) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (α : ℝ) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s)
    (d : S → ℝ) (hfd : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSOscBound μ (Wf lam) f d) (b : S → ℝ)
    (hhb : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSOscBound μ (Wf lam) (hfam lam) b) (B : ℝ)
    (hB0 : 0 ≤ B) (hbB : ∀ t, b t ≤ B * w t) :
    |gibbs μ (Wf 1) f - gibbs μ (Wf 0) f| ≤ B * (∑ t, w t * d t) / (1 - α) := by
  have hbound : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ‖gibbs μ (Wf lam) (fun ω ↦ f ω * hfam lam ω) -
        gibbs μ (Wf lam) f * gibbs μ (Wf lam) (hfam lam)‖ ≤
        B * (∑ t, w t * d t) / (1 - α) := by
    intro lam hlam
    obtain ⟨m, M, hW⟩ := hWf lam hlam
    obtain ⟨Kh, hh⟩ := hho lam hlam
    rw [Real.norm_eq_abs]
    exact cov_meanSquare_weighted hW C hC0 (hC lam hlam) w hw α hα1 hrow hf d (hfd lam hlam)
      hh b (hhb lam hlam) B hB0 hbB
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  exact h

end MeanSquare

/-! ## Section 9 (`MSC9`). The segment of two weights -/

section TiltDerivative

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G] {μ : MeasureTheory.Measure G}
  [IsProbabilityMeasure μ] [Nonempty G]

/-- The quotient rule, in the form the tilt reads. -/
theorem quot_deriv_alg (N N' D D' : ℝ) (hD : D ≠ 0) :
    (N' * D - N * D') / D ^ 2 = N' / D - N / D * (D' / D) := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  rw [div_eq_iff hD2]
  have e1 : N' / D * D ^ 2 = N' * D := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD]
  have e2 : N / D * (D' / D) * D ^ 2 = N * D' := by
    calc N / D * (D' / D) * D ^ 2 = N / D * D * (D' / D * D) := by ring
      _ = N * D' := by rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
  rw [sub_mul, e1, e2]

/-- **`MSC9` (`hasDerivAt_integral_tiltW_mul`).** The integral of `f` against the tilted weight
    has the integral of `f * h` against it as its derivative in the tilt. -/
theorem hasDerivAt_integral_tiltW_mul {W h : (S → G) → ℝ} {m M Kh : ℝ} (hW : Weight W m M)
    (hh : Obs h Kh) {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ ω, W ω * Real.exp (x * h ω) * f ω ∂(conf μ))
      (∫ ω, W ω * Real.exp (x₀ * h ω) * (f ω * h ω) ∂(conf μ)) x₀ := by
  classical
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hf.bd ω₀)
  have hM0 : 0 ≤ M := le_trans hW.mpos.le (le_trans (hW.lo ω₀) (hW.hi ω₀))
  have hmeasE : ∀ x : ℝ, Measurable fun ω : S → G ↦ Real.exp (x * h ω) := fun x ↦
    Real.measurable_exp.comp (measurable_const.mul hh.meas)
  have h_bound : ∀ᵐ ω ∂(conf μ), ∀ x ∈ Metric.ball x₀ 1,
      ‖W ω * Real.exp (x * h ω) * (f ω * h ω)‖ ≤
        M * Real.exp ((|x₀| + 1) * Kh) * (K * Kh) := by
    refine Filter.Eventually.of_forall fun ω x hx ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx1 : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
    have hexp : Real.exp (x * h ω) ≤ Real.exp ((|x₀| + 1) * Kh) := by
      apply Real.exp_le_exp.mpr
      calc x * h ω ≤ |x * h ω| := le_abs_self _
        _ = |x| * |h ω| := abs_mul _ _
        _ ≤ (|x₀| + 1) * Kh := mul_le_mul hx1 (hh.bd ω) (abs_nonneg _) (by positivity)
    have hWpos : 0 < W ω := lt_of_lt_of_le hW.mpos (hW.lo ω)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hWpos, abs_of_pos (Real.exp_pos _),
      abs_mul]
    exact mul_le_mul (mul_le_mul (hW.hi ω) hexp (Real.exp_pos _).le hM0)
      (mul_le_mul (hf.bd ω) (hh.bd ω) (abs_nonneg _) hK0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hM0 (Real.exp_pos _).le)
  have h_diff : ∀ᵐ ω ∂(conf μ), ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun y : ℝ ↦ W ω * Real.exp (y * h ω) * f ω)
        (W ω * Real.exp (x * h ω) * (f ω * h ω)) x := by
    refine Filter.Eventually.of_forall fun ω x _ ↦ ?_
    have hm : HasDerivAt (fun y : ℝ ↦ y * h ω) (1 * h ω) x :=
      (hasDerivAt_id x).mul_const (h ω)
    have h2 : HasDerivAt (fun y : ℝ ↦ W ω * Real.exp (y * h ω) * f ω)
        (W ω * (Real.exp (x * h ω) * (1 * h ω)) * f ω) x :=
      ((hm.exp).const_mul (W ω)).mul_const (f ω)
    exact h2.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := conf μ)
    (F := fun (x : ℝ) (ω : S → G) ↦ W ω * Real.exp (x * h ω) * f ω)
    (F' := fun (x : ℝ) (ω : S → G) ↦ W ω * Real.exp (x * h ω) * (f ω * h ω))
    (x₀ := x₀) (bound := fun _ ↦ M * Real.exp ((|x₀| + 1) * Kh) * (K * Kh))
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x ↦
      ((hW.meas.mul (hmeasE x)).mul hf.meas).aestronglyMeasurable)
    (integrable_W_mul (μ := μ) (weight_tiltW hW hh x₀) hf)
    ((hW.meas.mul (hmeasE x₀)).mul (hf.meas.mul hh.meas)).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2

/-- **`MSC9` (`hasDerivAt_gibbs_tiltW`).** THE DERIVATIVE OF A MEAN IN THE TILT IS A COVARIANCE:
    the mean of `f` under `W * exp (x * h)` has at `x₀` the derivative
    `mean (f * h) - mean f * mean h`, the means under the weight at `x₀`. -/
theorem hasDerivAt_gibbs_tiltW {W h : (S → G) → ℝ} {m M Kh : ℝ} (hW : Weight W m M)
    (hh : Obs h Kh) {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ gibbs μ (tiltW W h x) f)
      (gibbs μ (tiltW W h x₀) (fun ω ↦ f ω * h ω) -
        gibbs μ (tiltW W h x₀) f * gibbs μ (tiltW W h x₀) h) x₀ := by
  classical
  have hN := hasDerivAt_integral_tiltW_mul (μ := μ) hW hh hf x₀
  have hD1 := hasDerivAt_integral_tiltW_mul (μ := μ) hW hh (obs_const_fun (S := S) (G := G) 1) x₀
  have hD : HasDerivAt (fun x : ℝ ↦ ∫ ω, W ω * Real.exp (x * h ω) ∂(conf μ))
      (∫ ω, W ω * Real.exp (x₀ * h ω) * h ω ∂(conf μ)) x₀ := by
    simpa only [mul_one, one_mul] using hD1
  have hDpos : 0 < ∫ ω, W ω * Real.exp (x₀ * h ω) ∂(conf μ) :=
    integral_W_pos (μ := μ) (weight_tiltW hW hh x₀)
  have hq := hN.div hD hDpos.ne'
  have hfun : (fun x : ℝ ↦ gibbs μ (tiltW W h x) f) =
      fun x : ℝ ↦ (∫ ω, W ω * Real.exp (x * h ω) * f ω ∂(conf μ)) /
        ∫ ω, W ω * Real.exp (x * h ω) ∂(conf μ) := rfl
  rw [hfun]
  exact hq.congr_deriv (quot_deriv_alg _ _ _ _ hDpos.ne')

end TiltDerivative

section Segment

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`MSC9` (`comparison_meanSquare_tilt`).** THE COMPARISON IN MEAN SQUARE ALONG A TILT. FROM
    the mean-square sweep inequality of every weight `W * exp (lam * h)`, `lam` in `[0, 1]`,
    with one matrix of weighted rows at most `α < 1`, root mean square deviations `d` of `f` and
    `b t ≤ B * w t` of `h` under each of them: the means of `f` under `W * exp h` and under `W`
    differ by at most `B * (Σ_t w t * d t) / (1 - α)`. -/
theorem comparison_meanSquare_tilt {W h : (S → G) → ℝ} {m M Kh : ℝ} (hW : Weight W m M)
    (hh : Obs h Kh) {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (C : S → S → ℝ)
    (hC0 : ∀ s t, 0 ≤ C s t)
    (hC : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSInterdep μ (tiltW W h lam) C) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (α : ℝ) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s)
    (d : S → ℝ) (hfd : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSOscBound μ (tiltW W h lam) f d)
    (b : S → ℝ) (hhb : ∀ lam ∈ Set.Icc (0 : ℝ) 1, MSOscBound μ (tiltW W h lam) h b) (B : ℝ)
    (hB0 : 0 ≤ B) (hbB : ∀ t, b t ≤ B * w t) :
    |gibbs μ (tiltW W h 1) f - gibbs μ W f| ≤ B * (∑ t, w t * d t) / (1 - α) := by
  have hmain := comparison_meanSquare_family (μ := μ) (tiltW W h) (fun _ ↦ h)
    (fun lam _ ↦ ⟨_, _, weight_tiltW hW hh lam⟩) (fun _ _ ↦ ⟨Kh, hh⟩) hf
    (fun lam _ ↦ (hasDerivAt_gibbs_tiltW hW hh hf lam).hasDerivWithinAt)
    C hC0 hC w hw α hα1 hrow d hfd b hhb B hB0 hbB
  rw [tiltW_zero] at hmain
  exact hmain

/-- **`MSC9` (`comparison_meanSquare_segment`).** ROOT 1055'S COMPARISON IN MEAN-SQUARE FORM. Two
    weights `W`, `W'`; `h = log (W' / W)`; the segment `W * exp (lam * h)` between them. FROM
    the mean-square sweep inequality of every weight of the segment with one matrix of weighted
    rows at most `α < 1`, root mean square deviations `d` of `f` and `b t ≤ B * w t` of the
    logarithm of the ratio under each of them: the two means of `f` differ by at most
    `B * (Σ_t w t * d t) / (1 - α)`. -/
theorem comparison_meanSquare_segment {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t)
    (hC : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      MSInterdep μ (tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam) C)
    (w : S → ℝ) (hw : ∀ s, 0 < w s) (α : ℝ) (hα1 : α < 1)
    (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s) (d : S → ℝ)
    (hfd : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      MSOscBound μ (tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam) f d)
    (b : S → ℝ)
    (hhb : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      MSOscBound μ (tiltW W (fun ω ↦ Real.log (W' ω / W ω)) lam)
        (fun ω ↦ Real.log (W' ω / W ω)) b)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ t, b t ≤ B * w t) :
    |gibbs μ W' f - gibbs μ W f| ≤ B * (∑ t, w t * d t) / (1 - α) := by
  have hmain := comparison_meanSquare_tilt (μ := μ) hW (obs_log_ratio hW hW') hf C hC0 hC w hw
    α hα1 hrow d hfd b hhb B hB0 hbB
  rw [tiltW_one_log (fun ω ↦ hW.pos ω) (fun ω ↦ hW'.pos ω)] at hmain
  exact hmain

end Segment

end Aperanton.Measure
