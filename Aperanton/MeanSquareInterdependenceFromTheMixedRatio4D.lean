/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D

/-!
# Mean-square interdependence from the mixed ratio of the weight
(`Aperanton.MeanSquareInterdependenceFromTheMixedRatio4D`, `MSI1` to `MSI5`)

Item 1 of S2 on the mean-square route (root 1066's act (ii)): the mean-square pair hypothesis
`MSInterdep` (root 1064), and with it `KernelRatioCovBoundMS` (root 1066), from the mixed ratio of
the weight, the hypothesis of root 1042's `interdep_of_mixedRatio` in the same shape. The mixed
second difference of the integrated slice in two coarse links is a normalised fibre covariance of
their kernel ratios (root 1039): the quantity the beds read.

## What it proves

1. **`MSI1` (`gibbs_add_msi`, `gibbs_le_gibbs_msi`, `sq_condExp_abs_le`).** The Gibbs mean is
   additive and monotone on observables; Jensen for one site: the square of the conditional
   mean of `|g|` is at most the conditional mean of `g ^ 2`.
2. **`MSI2` (`msInterdep_of_influence`).** THE PROJECTION ARGUMENT. Write `F = E_s f` and
   `D = f - F`. Then `⟨(1 - E_t) F, (1 - E_t) D⟩ = -⟨(1 - E_s) E_t F, D⟩`, so `MSInterdep` holds
   with the coefficient exactly `1` on the deviation at `t` and the matrix `C`, FROM the L²
   influence `√msDev_s (E_t F) ≤ C s t · √msDev_t F` for every `s`-independent `F`.
3. **`MSI3` (`abs_condExp_update_sub_le_of_mixedRatio`,
   `sqrt_msDev_condExp_le_of_mixedRatio`).** THE INFLUENCE FROM THE MIXED RATIO. For an
   `s`-independent `F`, a change of the site `s` moves `E_t F` by at most `c` times the root of
   the conditional variance of `F` at `t` (pointwise, by the two-sided bound of root 1042's
   `cond_le_mul_cond_of_mixedRatio` and Jensen for one site); so `√msDev_s (E_t F) ≤
   c · √msDev_t F`.
4. **`MSI4` (`msInterdep_of_mixedRatio_add`).** THE MEAN-SQUARE PAIR HYPOTHESIS FROM THE MIXED
   RATIO: FROM `W(ω[s↦g][t↦h]) W(ω) ≤ (1 + c s t) W(ω[s↦g]) W(ω[t↦h])` at every base and pair of
   values, `0 ≤ c`: `MSInterdep μ W (fun s t ↦ c t s)`.
5. **`MSI5` (`kernelRatioCovBoundMS_of_mixedRatio`).** ROOT 1066'S `KernelRatioCovBoundMS` FROM
   THE MIXED RATIO OF EVERY WEIGHT OF THE SEAM SEGMENT.

## Its strength

`MSI1` to `MSI4` have no hypothesis beyond the ones they name: the coefficient on the deviation
at `t` is exactly `1`, the form root 1064's comparison asks. `MSI5` holds FROM the mixed ratio of
the weights of the segment between the full box's ladder weight and the split weight. THE ACTS
AFTER IT, BY NAME: the mixed ratio of the segment from the mixed ratios of its two ends (the
segment is the geometric mean `W_full ^ (1 - λ) split ^ λ`; the split weight has mixed ratio `1`
between the two halves); the mixed ratio of the coarsest ladder weight at the base of a cold box,
bounded with weighted rows below one (root 1039 reads it as the fibre covariance of two kernel
ratios). The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section MSIObs

variable {S : Type*} {G : Type*} [MeasurableSpace G]

/-- An observable's absolute value is an observable. -/
theorem obs_abs_msi {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) : Obs (fun ω ↦ |f ω|) K :=
  ⟨continuous_abs.measurable.comp hf.meas, fun ω ↦ by rw [abs_abs]; exact hf.bd ω⟩

/-- A sum of observables is an observable. -/
theorem obs_add_msi {f h : (S → G) → ℝ} {K L : ℝ} (hf : Obs f K) (hh : Obs h L) :
    Obs (fun ω ↦ f ω + h ω) (K + L) :=
  ⟨hf.meas.add hh.meas, fun ω ↦ le_trans (abs_add_le _ _) (add_le_add (hf.bd ω) (hh.bd ω))⟩

end MSIObs

section MSIGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-! ## Section 1 (`MSI1`). Additivity, monotonicity, and Jensen for one site -/

omit [DecidableEq S] in
/-- **`MSI1` (`gibbs_add_msi`).** The Gibbs mean is additive on observables. -/
theorem gibbs_add_msi {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) {f h : (S → G) → ℝ}
    {K L : ℝ} (hf : Obs f K) (hh : Obs h L) :
    gibbs μ W (fun ω ↦ f ω + h ω) = gibbs μ W f + gibbs μ W h := by
  classical
  unfold Aperanton.Measure.gibbs
  rw [← add_div]
  congr 1
  rw [← integral_add (integrable_W_mul hW hf) (integrable_W_mul hW hh)]
  apply integral_congr_ae
  filter_upwards with ω
  ring

omit [DecidableEq S] in
/-- **`MSI1` (`gibbs_le_gibbs_msi`).** The Gibbs mean is monotone on observables. -/
theorem gibbs_le_gibbs_msi {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) {f h : (S → G) → ℝ}
    {K L : ℝ} (hf : Obs f K) (hh : Obs h L) (hle : ∀ ω, f ω ≤ h ω) :
    gibbs μ W f ≤ gibbs μ W h := by
  classical
  have h0 : 0 ≤ gibbs μ W (fun ω ↦ h ω - f ω) :=
    le_gibbs_of_le hW (obs_sub_of_obs hh hf) 0 (fun ω ↦ sub_nonneg.mpr (hle ω))
  rw [gibbs_sub hW hh hf] at h0
  linarith

omit [Fintype S] in
/-- **`MSI1` (`sq_condExp_abs_le`).** JENSEN FOR ONE SITE: the square of the conditional mean of
    `|g|` at `t` is at most the conditional mean of `g ^ 2` at `t`. -/
theorem sq_condExp_abs_le [Finite S] {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (t : S)
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) (ω : S → G) :
    condExp μ W t (fun ω' ↦ |g ω'|) ω ^ 2 ≤ condExp μ W t (fun ω' ↦ g ω' ^ 2) ω := by
  have : Fintype S := Fintype.ofFinite S
  have hI1 : Integrable (fun h ↦ cond μ W t ω h * |g (Function.update ω t h)|) μ :=
    integrable_cond_mul_obs (μ := μ) hW t (obs_abs_msi hg) ω
  have hI2 : Integrable (fun h ↦ cond μ W t ω h * g (Function.update ω t h) ^ 2) μ :=
    integrable_cond_mul_obs (μ := μ) hW t (obs_sq_of_obs hg) ω
  have hIc : Integrable (fun h ↦ cond μ W t ω h) μ := cond_integrable (μ := μ) hW t ω
  have hA : condExp μ W t (fun ω' ↦ |g ω'|) ω =
      ∫ h, cond μ W t ω h * |g (Function.update ω t h)| ∂μ := rfl
  have hB : condExp μ W t (fun ω' ↦ g ω' ^ 2) ω =
      ∫ h, cond μ W t ω h * g (Function.update ω t h) ^ 2 ∂μ := rfl
  rw [hA, hB]
  set A := ∫ h, cond μ W t ω h * |g (Function.update ω t h)| ∂μ with hAdef
  set B := ∫ h, cond μ W t ω h * g (Function.update ω t h) ^ 2 ∂μ with hBdef
  have h0 : 0 ≤ ∫ h, cond μ W t ω h * (|g (Function.update ω t h)| - A) ^ 2 ∂μ :=
    integral_nonneg fun h ↦ mul_nonneg (cond_nonneg (μ := μ) hW t ω h) (sq_nonneg _)
  have hpt : ∀ h, cond μ W t ω h * (|g (Function.update ω t h)| - A) ^ 2 =
      (cond μ W t ω h * g (Function.update ω t h) ^ 2 -
        2 * A * (cond μ W t ω h * |g (Function.update ω t h)|)) + A ^ 2 * cond μ W t ω h := by
    intro h
    rw [sub_sq, sq_abs]
    ring
  have e0 : ∫ h, cond μ W t ω h * (|g (Function.update ω t h)| - A) ^ 2 ∂μ =
      ∫ h, ((cond μ W t ω h * g (Function.update ω t h) ^ 2 -
        2 * A * (cond μ W t ω h * |g (Function.update ω t h)|)) + A ^ 2 * cond μ W t ω h) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  have e1 : ∫ h, ((cond μ W t ω h * g (Function.update ω t h) ^ 2 -
        2 * A * (cond μ W t ω h * |g (Function.update ω t h)|)) + A ^ 2 * cond μ W t ω h) ∂μ =
      ∫ h, (cond μ W t ω h * g (Function.update ω t h) ^ 2 -
        2 * A * (cond μ W t ω h * |g (Function.update ω t h)|)) ∂μ +
      ∫ h, A ^ 2 * cond μ W t ω h ∂μ :=
    integral_add (hI2.sub (hI1.const_mul (2 * A))) (hIc.const_mul (A ^ 2))
  have e2 : ∫ h, (cond μ W t ω h * g (Function.update ω t h) ^ 2 -
        2 * A * (cond μ W t ω h * |g (Function.update ω t h)|)) ∂μ =
      B - ∫ h, 2 * A * (cond μ W t ω h * |g (Function.update ω t h)|) ∂μ :=
    integral_sub hI2 (hI1.const_mul (2 * A))
  have e3 : ∫ h, 2 * A * (cond μ W t ω h * |g (Function.update ω t h)|) ∂μ = 2 * A * A :=
    integral_const_mul (2 * A) _
  have e4 : ∫ h, A ^ 2 * cond μ W t ω h ∂μ = A ^ 2 * 1 := by
    rw [integral_const_mul, cond_integral (μ := μ) hW t ω]
  rw [e0, e1, e2, e3, e4] at h0
  nlinarith [h0]

/-! ## Section 2 (`MSI2`). The projection argument -/

/-- **`MSI2` (`msInterdep_of_influence`).** THE MEAN-SQUARE PAIR HYPOTHESIS FROM THE L² INFLUENCE.
    FROM `√msDev_s (E_t F) ≤ C s t · √msDev_t F` for every `s`-independent observable `F` and
    every `s ≠ t`, with `0 ≤ C`: `MSInterdep μ W C`, the coefficient on the deviation at `t`
    exactly `1`. -/
theorem msInterdep_of_influence {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t)
    (hinf : ∀ s t, s ≠ t → ∀ (F : (S → G) → ℝ) (K : ℝ), Obs F K →
      (∀ ω g, F (Function.update ω s g) = F ω) →
      Real.sqrt (msDev μ W s (condExp μ W t F)) ≤ C s t * Real.sqrt (msDev μ W t F)) :
    MSInterdep μ W C := by
  intro s t hst f K hf
  -- `F` the conditional mean at `s`, `E` its conditional mean at `t`
  set F : (S → G) → ℝ := condExp μ W s f with hFdef
  have hF : Obs F K := condExp_obs hW s hf
  have hFs : ∀ ω g, F (Function.update ω s g) = F ω := fun ω g ↦ condExp_update W s f ω g
  set E : (S → G) → ℝ := condExp μ W t F with hEdef
  have hE : Obs E K := condExp_obs hW t hF
  have hEt : ∀ ω h, E (Function.update ω t h) = E ω := fun ω h ↦ condExp_update W t F ω h
  have hEf : Obs (condExp μ W t f) K := condExp_obs hW t hf
  have hEft : ∀ ω h, condExp μ W t f (Function.update ω t h) = condExp μ W t f ω :=
    fun ω h ↦ condExp_update W t f ω h
  have hD : Obs (fun ω ↦ f ω - F ω) (K + K) := obs_sub_of_obs hf hF
  have hx : Obs (fun ω ↦ F ω - E ω) (K + K) := obs_sub_of_obs hF hE
  have hv : Obs (fun ω ↦ f ω - condExp μ W t f ω) (K + K) := obs_sub_of_obs hf hEf
  -- the three mean squares
  have ha0 : 0 ≤ msDev μ W t F := msDev_nonneg hW t hF
  have hc0 : 0 ≤ msDev μ W t f := msDev_nonneg hW t hf
  have hd0 : 0 ≤ msDev μ W s f := msDev_nonneg hW s hf
  have hEs0 : 0 ≤ msDev μ W s E := msDev_nonneg hW s hE
  -- the cross term: gibbs (x * v) = a - gibbs (D * E)
  have hzE : gibbs μ W (fun ω ↦ (F ω - condExp μ W t F ω) * E ω) = 0 :=
    gibbs_dev_mul_indep_eq_zero hW t hF hE hEt
  have hzEf : gibbs μ W (fun ω ↦ (F ω - condExp μ W t F ω) * condExp μ W t f ω) = 0 :=
    gibbs_dev_mul_indep_eq_zero hW t hF hEf hEft
  have hzF : gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * F ω) = 0 :=
    gibbs_dev_mul_indep_eq_zero hW s hf hF hFs
  have hCS1 : |gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * E ω)| ≤
      Real.sqrt (msDev μ W s f) * Real.sqrt (msDev μ W s E) :=
    abs_gibbs_dev_mul_le hW s hf hE
  have hsq : Obs (fun ω ↦ (F ω - E ω) ^ 2) ((K + K) ^ 2) := obs_sq_of_obs hx
  have h1 : Obs (fun ω ↦ (F ω - condExp μ W t F ω) * E ω) ((K + K) * K) :=
    obs_mul_of_obs hx hE
  have h2 : Obs (fun ω ↦ (f ω - condExp μ W s f ω) * F ω) ((K + K) * K) :=
    obs_mul_of_obs hD hF
  have h3 : Obs (fun ω ↦ (f ω - condExp μ W s f ω) * E ω) ((K + K) * K) :=
    obs_mul_of_obs hD hE
  have h4 : Obs (fun ω ↦ (F ω - condExp μ W t F ω) * condExp μ W t f ω) ((K + K) * K) :=
    obs_mul_of_obs hx hEf
  have hcross : gibbs μ W (fun ω ↦ (F ω - E ω) * (f ω - condExp μ W t f ω)) =
      msDev μ W t F - gibbs μ W (fun ω ↦ (f ω - condExp μ W s f ω) * E ω) := by
    have e : (fun ω ↦ (F ω - E ω) * (f ω - condExp μ W t f ω)) =
        fun ω ↦ ((F ω - E ω) ^ 2 + (F ω - condExp μ W t F ω) * E ω +
          ((f ω - condExp μ W s f ω) * F ω - (f ω - condExp μ W s f ω) * E ω)) -
          (F ω - condExp μ W t F ω) * condExp μ W t f ω := by
      funext ω
      simp only [hFdef, hEdef]
      ring
    rw [e, gibbs_sub hW ((obs_add_msi (obs_add_msi hsq h1) (obs_sub_of_obs h2 h3))) h4,
      gibbs_add_msi hW (obs_add_msi hsq h1) (obs_sub_of_obs h2 h3),
      gibbs_add_msi hW hsq h1, gibbs_sub hW h2 h3, hzE, hzEf, hzF]
    have ha : gibbs μ W (fun ω ↦ (F ω - E ω) ^ 2) = msDev μ W t F := rfl
    rw [ha]
    ring
  -- Cauchy-Schwarz on the cross term
  have hCS2 : gibbs μ W (fun ω ↦ (F ω - E ω) * (f ω - condExp μ W t f ω)) ≤
      Real.sqrt (msDev μ W t F) * Real.sqrt (msDev μ W t f) := by
    have hq := sq_gibbs_mul_le (μ := μ) hW hx hv
    have ha : gibbs μ W (fun ω ↦ (F ω - E ω) ^ 2) = msDev μ W t F := rfl
    have hc : gibbs μ W (fun ω ↦ (f ω - condExp μ W t f ω) ^ 2) = msDev μ W t f := rfl
    rw [ha, hc] at hq
    rw [← Real.sqrt_mul ha0]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hq)
  -- the influence
  have hI : Real.sqrt (msDev μ W s E) ≤ C s t * Real.sqrt (msDev μ W t F) :=
    hinf s t hst F K hF hFs
  have hlow : msDev μ W t F - C s t * Real.sqrt (msDev μ W t F) * Real.sqrt (msDev μ W s f) ≤
      Real.sqrt (msDev μ W t F) * Real.sqrt (msDev μ W t f) := by
    have hb := (abs_le.mp hCS1).2
    have hmul : Real.sqrt (msDev μ W s f) * Real.sqrt (msDev μ W s E) ≤
        Real.sqrt (msDev μ W s f) * (C s t * Real.sqrt (msDev μ W t F)) :=
      mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _)
    linarith
  -- conclusion
  have hsa := Real.sqrt_nonneg (msDev μ W t F)
  have hsc := Real.sqrt_nonneg (msDev μ W t f)
  have hsd := Real.sqrt_nonneg (msDev μ W s f)
  have hCd : 0 ≤ C s t * Real.sqrt (msDev μ W s f) := mul_nonneg (hC0 s t) hsd
  rcases eq_or_lt_of_le hsa with h0 | hpos
  · rw [← h0]
    exact add_nonneg hsc hCd
  · have hsq_a : msDev μ W t F = Real.sqrt (msDev μ W t F) * Real.sqrt (msDev μ W t F) :=
      (Real.mul_self_sqrt ha0).symm
    have key : Real.sqrt (msDev μ W t F) * (Real.sqrt (msDev μ W t F) -
        C s t * Real.sqrt (msDev μ W s f)) ≤
        Real.sqrt (msDev μ W t F) * Real.sqrt (msDev μ W t f) := by
      nlinarith [hlow, hsq_a]
    have := le_of_mul_le_mul_left key hpos
    linarith

/-! ## Section 3 (`MSI3`). The influence from the mixed ratio -/

omit [Fintype S] in
/-- **`MSI3` (`abs_condExp_update_sub_le_of_mixedRatio`).** For an `s`-independent observable
    `F`, a change of the site `s` moves the conditional mean of `F` at `t` by at most `c` times
    the root of the conditional variance of `F` at `t`, FROM the mixed ratio of the pair `(t, s)`
    with the constant `1 + c`. -/
theorem abs_condExp_update_sub_le_of_mixedRatio [Finite S] {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Weight W m M) {s t : S} (hst : s ≠ t) {c : ℝ} (hc : 0 ≤ c)
    (hmix : ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω t g) s h) * W ω ≤
        (1 + c) * (W (Function.update ω t g) * W (Function.update ω s h)))
    {F : (S → G) → ℝ} {K : ℝ} (hF : Obs F K) (hFs : ∀ ω g, F (Function.update ω s g) = F ω)
    (ω : S → G) (g : G) :
    |condExp μ W t F (Function.update ω s g) - condExp μ W t F ω| ≤
      c * Real.sqrt (condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω') ^ 2) ω) := by
  have : Fintype S := Fintype.ofFinite S
  have hts : t ≠ s := fun h ↦ hst h.symm
  -- the two-sided bound of the conditional densities at `t`
  have hup : ∀ h, cond μ W t (Function.update ω s g) h ≤ (1 + c) * cond μ W t ω h := by
    intro h
    have := Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D.cond_le_mul_cond_of_mixedRatio
      μ hW hts hmix (Function.update ω s g) (ω s) h
    rwa [Function.update_idem, Function.update_eq_self] at this
  have hlo : ∀ h, cond μ W t ω h ≤ (1 + c) * cond μ W t (Function.update ω s g) h := fun h ↦
    Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D.cond_le_mul_cond_of_mixedRatio
      μ hW hts hmix ω g h
  have hdiff : ∀ h, |cond μ W t (Function.update ω s g) h - cond μ W t ω h| ≤
      c * cond μ W t ω h := by
    intro h
    have hp0 := cond_nonneg (μ := μ) hW t ω h
    have hp1 := cond_nonneg (μ := μ) hW t (Function.update ω s g) h
    have hu := hup h
    have hl := hlo h
    have h1c : 0 < 1 + c := by linarith
    have hkey : 0 ≤ (1 + c) * (cond μ W t (Function.update ω s g) h -
        (1 - c) * cond μ W t ω h) := by
      nlinarith [hl, mul_nonneg (mul_nonneg hc hc) hp0]
    have hkey' : 0 ≤ cond μ W t (Function.update ω s g) h - (1 - c) * cond μ W t ω h :=
      (mul_nonneg_iff_of_pos_left h1c).mp hkey
    rw [abs_le]
    constructor <;> nlinarith [hu, hkey']
  -- the s-independence of `F` under the integral
  have hFt : ∀ h, F (Function.update (Function.update ω s g) t h) =
      F (Function.update ω t h) := by
    intro h
    rw [Function.update_comm hst g h ω, hFs]
  have hEc : Obs (fun _ : S → G ↦ condExp μ W t F ω) |condExp μ W t F ω| :=
    ⟨measurable_const, fun _ ↦ le_refl _⟩
  have hgo : Obs (fun ω' ↦ F ω' - condExp μ W t F ω) (K + |condExp μ W t F ω|) :=
    obs_sub_of_obs hF hEc
  have hIu : Integrable (fun h ↦ cond μ W t ω h *
      |F (Function.update ω t h) - condExp μ W t F ω|) μ :=
    integrable_cond_mul_obs (μ := μ) hW t (obs_abs_msi hgo) ω
  have hI1 : Integrable (fun h ↦ cond μ W t (Function.update ω s g) h *
      F (Function.update ω t h)) μ := by
    have := integrable_cond_mul_obs (μ := μ) hW t hF (Function.update ω s g)
    refine this.congr (Filter.Eventually.of_forall fun h ↦ ?_)
    simp only [hFt h]
  have hI0 : Integrable (fun h ↦ cond μ W t ω h * F (Function.update ω t h)) μ :=
    integrable_cond_mul_obs (μ := μ) hW t hF ω
  have hIc1 := cond_integrable (μ := μ) hW t (Function.update ω s g)
  have hIc0 := cond_integrable (μ := μ) hW t ω
  have hE1 : condExp μ W t F (Function.update ω s g) =
      ∫ h, cond μ W t (Function.update ω s g) h * F (Function.update ω t h) ∂μ := by
    change ∫ h, cond μ W t (Function.update ω s g) h *
        F (Function.update (Function.update ω s g) t h) ∂μ = _
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by simp only [hFt h])
  have hE0 : condExp μ W t F ω = ∫ h, cond μ W t ω h * F (Function.update ω t h) ∂μ := rfl
  -- the difference as one integral against the difference of the densities
  have hInt : Integrable (fun h ↦ (cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
      (F (Function.update ω t h) - condExp μ W t F ω)) μ := by
    refine ((hI1.sub hI0).sub ((hIc1.const_mul (condExp μ W t F ω)).sub
      (hIc0.const_mul (condExp μ W t F ω)))).congr ?_
    filter_upwards with h
    simp only [Pi.sub_apply]
    ring
  have hrep : condExp μ W t F (Function.update ω s g) - condExp μ W t F ω =
      ∫ h, (cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
        (F (Function.update ω t h) - condExp μ W t F ω) ∂μ := by
    have hc1 : ∫ h, cond μ W t (Function.update ω s g) h ∂μ = 1 :=
      cond_integral (μ := μ) hW t (Function.update ω s g)
    have hc0 : ∫ h, cond μ W t ω h ∂μ = 1 := cond_integral (μ := μ) hW t ω
    have hpt : ∀ h, (cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
        (F (Function.update ω t h) - condExp μ W t F ω) =
        (cond μ W t (Function.update ω s g) h * F (Function.update ω t h) -
          cond μ W t ω h * F (Function.update ω t h)) -
        (condExp μ W t F ω * cond μ W t (Function.update ω s g) h -
          condExp μ W t F ω * cond μ W t ω h) := by
      intro h
      ring
    have e0 : ∫ h, (cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
          (F (Function.update ω t h) - condExp μ W t F ω) ∂μ =
        ∫ h, ((cond μ W t (Function.update ω s g) h * F (Function.update ω t h) -
          cond μ W t ω h * F (Function.update ω t h)) -
        (condExp μ W t F ω * cond μ W t (Function.update ω s g) h -
          condExp μ W t F ω * cond μ W t ω h)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    have e1 : ∫ h, ((cond μ W t (Function.update ω s g) h * F (Function.update ω t h) -
          cond μ W t ω h * F (Function.update ω t h)) -
        (condExp μ W t F ω * cond μ W t (Function.update ω s g) h -
          condExp μ W t F ω * cond μ W t ω h)) ∂μ =
        ∫ h, (cond μ W t (Function.update ω s g) h * F (Function.update ω t h) -
          cond μ W t ω h * F (Function.update ω t h)) ∂μ -
        ∫ h, (condExp μ W t F ω * cond μ W t (Function.update ω s g) h -
          condExp μ W t F ω * cond μ W t ω h) ∂μ :=
      integral_sub (hI1.sub hI0) ((hIc1.const_mul _).sub (hIc0.const_mul _))
    have e2 : ∫ h, (cond μ W t (Function.update ω s g) h * F (Function.update ω t h) -
          cond μ W t ω h * F (Function.update ω t h)) ∂μ =
        ∫ h, cond μ W t (Function.update ω s g) h * F (Function.update ω t h) ∂μ -
          ∫ h, cond μ W t ω h * F (Function.update ω t h) ∂μ :=
      integral_sub hI1 hI0
    have e3 : ∫ h, (condExp μ W t F ω * cond μ W t (Function.update ω s g) h -
          condExp μ W t F ω * cond μ W t ω h) ∂μ =
        ∫ h, condExp μ W t F ω * cond μ W t (Function.update ω s g) h ∂μ -
          ∫ h, condExp μ W t F ω * cond μ W t ω h ∂μ :=
      integral_sub (hIc1.const_mul _) (hIc0.const_mul _)
    have e4 : ∫ h, condExp μ W t F ω * cond μ W t (Function.update ω s g) h ∂μ =
        condExp μ W t F ω * 1 := by
      rw [integral_const_mul, hc1]
    have e5 : ∫ h, condExp μ W t F ω * cond μ W t ω h ∂μ = condExp μ W t F ω * 1 := by
      rw [integral_const_mul, hc0]
    rw [e0, e1, e2, e3, e4, e5, ← hE1, ← hE0]
    ring
  -- the bound by the conditional mean of the absolute deviation
  have hbound : |condExp μ W t F (Function.update ω s g) - condExp μ W t F ω| ≤
      c * ∫ h, cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω| ∂μ := by
    rw [hrep]
    calc |∫ h, (cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
            (F (Function.update ω t h) - condExp μ W t F ω) ∂μ|
        ≤ ∫ h, |(cond μ W t (Function.update ω s g) h - cond μ W t ω h) *
            (F (Function.update ω t h) - condExp μ W t F ω)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ h, c * (cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω|) ∂μ := by
          refine integral_mono hInt.abs (hIu.const_mul c) fun h ↦ ?_
          dsimp only
          rw [abs_mul]
          calc |cond μ W t (Function.update ω s g) h - cond μ W t ω h| *
                |F (Function.update ω t h) - condExp μ W t F ω|
              ≤ (c * cond μ W t ω h) * |F (Function.update ω t h) - condExp μ W t F ω| :=
                mul_le_mul_of_nonneg_right (hdiff h) (abs_nonneg _)
            _ = c * (cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω|) := by
                ring
      _ = c * ∫ h, cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω| ∂μ :=
          integral_const_mul c _
  -- Jensen for one site, and the conditional variance
  have hJ := sq_condExp_abs_le (μ := μ) hW t hgo ω
  have hA : condExp μ W t (fun ω' ↦ |F ω' - condExp μ W t F ω|) ω =
      ∫ h, cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω| ∂μ := rfl
  have hV : condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω) ^ 2) ω =
      condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω') ^ 2) ω := by
    apply integral_congr_ae
    filter_upwards with h
    rw [condExp_update W t F ω h]
  rw [hA, hV] at hJ
  have hsqrt : ∫ h, cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω| ∂μ ≤
      Real.sqrt (condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω') ^ 2) ω) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hJ)
  calc |condExp μ W t F (Function.update ω s g) - condExp μ W t F ω|
      ≤ c * ∫ h, cond μ W t ω h * |F (Function.update ω t h) - condExp μ W t F ω| ∂μ := hbound
    _ ≤ c * Real.sqrt (condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω') ^ 2) ω) :=
        mul_le_mul_of_nonneg_left hsqrt hc

/-- **`MSI3` (`sqrt_msDev_condExp_le_of_mixedRatio`).** THE L² INFLUENCE FROM THE MIXED RATIO:
    for an `s`-independent observable `F`, `√msDev_s (E_t F) ≤ c · √msDev_t F`. -/
theorem sqrt_msDev_condExp_le_of_mixedRatio {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Weight W m M) {s t : S} (hst : s ≠ t) {c : ℝ} (hc : 0 ≤ c)
    (hmix : ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω t g) s h) * W ω ≤
        (1 + c) * (W (Function.update ω t g) * W (Function.update ω s h)))
    {F : (S → G) → ℝ} {K : ℝ} (hF : Obs F K) (hFs : ∀ ω g, F (Function.update ω s g) = F ω) :
    Real.sqrt (msDev μ W s (condExp μ W t F)) ≤ c * Real.sqrt (msDev μ W t F) := by
  set E : (S → G) → ℝ := condExp μ W t F with hEdef
  have hE : Obs E K := condExp_obs hW t hF
  set V : (S → G) → ℝ := condExp μ W t (fun ω' ↦ (F ω' - condExp μ W t F ω') ^ 2) with hVdef
  have hVobs : Obs V ((K + K) ^ 2) := condExp_obs hW t (obs_dev_sq hW t hF)
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω ↦
    integral_nonneg fun h ↦ mul_nonneg (cond_nonneg hW t ω h) (sq_nonneg _)
  -- pointwise: the deviation of `E` at `s` is at most `c √V`
  have hpt : ∀ ω, (E ω - condExp μ W s E ω) ^ 2 ≤ c ^ 2 * V ω := by
    intro ω
    have hrep : E ω - condExp μ W s E ω =
        ∫ g, cond μ W s ω g * (E ω - E (Function.update ω s g)) ∂μ := by
      have hc1 := cond_integral (μ := μ) hW s ω
      have hIE := integrable_cond_mul_obs (μ := μ) hW s hE ω
      rw [show (fun g ↦ cond μ W s ω g * (E ω - E (Function.update ω s g))) =
          fun g ↦ E ω * cond μ W s ω g - cond μ W s ω g * E (Function.update ω s g) by
        funext g; ring]
      rw [integral_sub ((cond_integrable hW s ω).const_mul _) hIE, integral_const_mul, hc1]
      simp only [mul_one]
      rfl
    have hb : |E ω - condExp μ W s E ω| ≤ c * Real.sqrt (V ω) := by
      rw [hrep]
      have hIE := integrable_cond_mul_obs (μ := μ) hW s hE ω
      have hInt : Integrable (fun g ↦ cond μ W s ω g * (E ω - E (Function.update ω s g))) μ := by
        refine (((cond_integrable hW s ω).const_mul (E ω)).sub hIE).congr ?_
        filter_upwards with g
        simp only [Pi.sub_apply]
        ring
      calc |∫ g, cond μ W s ω g * (E ω - E (Function.update ω s g)) ∂μ|
          ≤ ∫ g, |cond μ W s ω g * (E ω - E (Function.update ω s g))| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ g, cond μ W s ω g * (c * Real.sqrt (V ω)) ∂μ := by
            refine integral_mono hInt.abs ((cond_integrable hW s ω).mul_const _) fun g ↦ ?_
            dsimp only
            rw [abs_mul, abs_of_nonneg (cond_nonneg hW s ω g)]
            refine mul_le_mul_of_nonneg_left ?_ (cond_nonneg hW s ω g)
            rw [abs_sub_comm]
            exact abs_condExp_update_sub_le_of_mixedRatio hW hst hc hmix hF hFs ω g
        _ = c * Real.sqrt (V ω) := by
            rw [integral_mul_const, cond_integral hW s ω, one_mul]
    have hsq := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    calc (E ω - condExp μ W s E ω) ^ 2 ≤ (c * Real.sqrt (V ω)) ^ 2 := hsq
      _ = c ^ 2 * V ω := by rw [mul_pow, Real.sq_sqrt (hV0 ω)]
  -- the Gibbs mean
  have hmono : msDev μ W s E ≤ gibbs μ W (fun ω ↦ c ^ 2 * V ω) :=
    gibbs_le_gibbs_msi hW (obs_dev_sq hW s hE) (obs_const_mul_of_obs hVobs (c ^ 2)) hpt
  have hgV : gibbs μ W (fun ω ↦ c ^ 2 * V ω) = c ^ 2 * msDev μ W t F := by
    rw [gibbs_const_mul_fun]
    congr 1
    exact gibbs_condExp hW t (obs_dev_sq hW t hF)
  rw [hgV] at hmono
  have h0 : 0 ≤ msDev μ W t F := msDev_nonneg hW t hF
  calc Real.sqrt (msDev μ W s E) ≤ Real.sqrt (c ^ 2 * msDev μ W t F) := Real.sqrt_le_sqrt hmono
    _ = c * Real.sqrt (msDev μ W t F) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-! ## Section 4 (`MSI4`). The mean-square pair hypothesis from the mixed ratio -/

/-- **`MSI4` (`msInterdep_of_mixedRatio_add`).** FROM the mixed ratio of the weight in the shape
    of root 1042's `interdep_of_mixedRatio_add`, `W(ω[s↦g][t↦h]) W(ω) ≤ (1 + c s t) W(ω[s↦g])
    W(ω[t↦h])` at every base and pair of values with `0 ≤ c`: the mean-square pair hypothesis
    with the matrix `fun s t ↦ c t s`. -/
theorem msInterdep_of_mixedRatio_add {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    (c : S → S → ℝ) (hc : ∀ s t, 0 ≤ c s t)
    (hmix : ∀ s t, s ≠ t → ∀ (ω : S → G) (g h : G),
      W (Function.update (Function.update ω s g) t h) * W ω ≤
        (1 + c s t) * (W (Function.update ω s g) * W (Function.update ω t h))) :
    MSInterdep μ W (fun s t ↦ c t s) := by
  refine msInterdep_of_influence hW (fun s t ↦ c t s) (fun s t ↦ hc t s) ?_
  intro s t hst F K hF hFs
  exact sqrt_msDev_condExp_le_of_mixedRatio hW hst (hc t s) (hmix t s (fun h ↦ hst h.symm))
    hF hFs

end MSIGeneral

end

end Aperanton.Measure

namespace Aperanton.MeanSquareInterdependenceFromTheMixedRatio4D

open MeasureTheory Finset
open scoped BigOperators
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D

noncomputable section

/-! ## Section 5 (`MSI5`). Root 1066's pair hypothesis from the mixed ratio of the segment -/

/-- **`MSI5` (`kernelRatioCovBoundMS_of_mixedRatio`).** ROOT 1066'S `KernelRatioCovBoundMS` FROM
    THE MIXED RATIO OF EVERY WEIGHT OF THE SEAM SEGMENT: if every weight of the segment between
    the full box's ladder weight and the split weight is a `Weight` with the mixed ratio
    `1 + c ℓ ℓ'` at every base and pair of values, `0 ≤ c`, then `KernelRatioCovBoundMS` holds
    with the matrix `fun ℓ ℓ' ↦ c ℓ' ℓ`. -/
theorem kernelRatioCovBoundMS_of_mixedRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) (c : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ)
    (hc : ∀ ℓ ℓ', 0 ≤ c ℓ ℓ')
    (hseg : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ m M : ℝ,
      Aperanton.Measure.Weight (seamSegment G s aSeq β₀ L_c r lam) m M ∧
      ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ (V : Link4D (boxFull4D L_c) → G) (g h : G),
        seamSegment G s aSeq β₀ L_c r lam (Function.update (Function.update V ℓ g) ℓ' h) *
            seamSegment G s aSeq β₀ L_c r lam V ≤
          (1 + c ℓ ℓ') * (seamSegment G s aSeq β₀ L_c r lam (Function.update V ℓ g) *
            seamSegment G s aSeq β₀ L_c r lam (Function.update V ℓ' h))) :
    KernelRatioCovBoundMS G s aSeq β₀ L_c r (fun ℓ ℓ' ↦ c ℓ' ℓ) := by
  intro lam hlam
  obtain ⟨m, M, hW, hmix⟩ := hseg lam hlam
  exact Aperanton.Measure.msInterdep_of_mixedRatio_add hW c hc hmix

end

end Aperanton.MeanSquareInterdependenceFromTheMixedRatio4D
