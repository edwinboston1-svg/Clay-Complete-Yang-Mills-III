/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

/-!
# The comparison of two weights by forgetting the sites one at a time, and the width flow of
# the slope
(`Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D`, `WFL1` to `WFL8`)

Item 6 of the operator's plan of 2026-12-10 (the fourth of its five inventions, the width flow):
the slope form of the paper's Theorem 8.21 at a sharp bottom rung, by splitting the rung into
sub-rungs whose errors are of second order. A sharp kernel is not a composition of soft ones, so
the sub-rungs run from the sharp rung towards the soft one: each forgets one link of the
coarsest field. Forgetting has the semigroup law (a set and then another set is their union),
it replaces a weight by its one-site average and an observable by its one-site conditional mean,
and each step is exact.

## What it binds

`gibbs`, `zsite`, `cond`, `condExp`, `tv`, `OscBound`, `gibbs_condExp` (the tower rule),
`abs_integral_sub_mul_le`, `abs_sub_le_sum_osc`; root 1064's `weight_one`; root 1085's
`gibbs_const_sbr`; `splitWeight`, `gibbs_splitWeight_fst`, `gibbs_splitWeight_snd`,
`iterStapledBoltzmann4D`, `pinnedBlock`, `defectSlope`, root 1094's
`defectSlope_eq_brackets_add_mismatch`.

## What it proves

1. **`WFL1` (`SiteIndep`, `weight_zsite`, `siteIndep_zsite`, `siteIndep_condExp`).** The one-site
   average of a weight is a weight with the same bounds; a one-site average or conditional mean
   at any site keeps the independence of another site.
2. **`WFL2` (`integral_zsite`, `gibbs_zsite_of_siteIndep`).** A one-site average keeps the
   integral; for `u` that does not depend on the site `s`, the mean of `u` under the one-site
   average of `W` at `s` is its mean under `W`.
3. **`WFL3` (`gibbs_zsite_condExp_sub`, `gibbs_zsite_condExp_self`).** ONE STEP, EXACT. Forgetting
   the site `s` in the weight `W` and in the pair (`W'`, `g`) moves the mean by
   `E_W[condExp_{W'} s g - condExp_W s g]`; forgetting it in `W'` and in (`W'`, `g`) moves
   nothing.
4. **`WFL4` (`forgetW`, `forgetObs`, `forgetSum`, `gibbs_forget_eq_add_forgetSum`,
   `gibbs_forget_self`, `forgetObs_const`).** The steps along a list of sites; after every site
   is forgotten the observable is a constant.
5. **`WFL5` (`gibbs_sub_gibbs_eq_forgetSum`).** THE COMPARISON BY FORGETTING, AN IDENTITY WITH NO
   HYPOTHESIS ON THE WEIGHTS: for any two weights, any observable and any list that holds every
   site, `E_{W'}[g] - E_W[g] = forgetSum l W W' g`, one term for each site of the list.
6. **`WFL6` (`abs_condExp_sub_condExp_le_tv`, `abs_gibbs_condExp_sub_condExp_le`).** One term
   is at most (the distance in total variation of the two one-site laws) times (the oscillation
   of the observable at the site): the product of second order.
7. **`WFL7` (`gibbs_ladder_half_sub_full_eq_forgetSum`, `…_snd`).** The half box's mean of `g₀`
   minus the full box's mean of `g₀` read on a half IS the forgetting sum of the full box's
   coarsest weight against the split weight.
8. **`WFL8` (`defectSlope_eq_forgetSum_add_mismatch`).** THE SLOPE FORM AT EVERY BOTTOM RUNG, AN
   IDENTITY: the slope of the swap defect on the side `2 ^ (r + 1) L_c` is the forgetting sum of
   the pinned block read on the first half, plus the one read on the second half, plus the
   mismatch (d).

## Its strength

Every statement holds with no hypothesis beyond continuity. `WFL8` has no interdependence
matrix and no condition on the width of the bottom rung: hypotheses (a), (b), (c) of Theorem
8.21 are replaced by the terms of two finite sums, each a mean of a difference of two one-link
conditional means of the pinned block with some links forgotten. A desk remark, not a statement
of this module: the plan's sentence "their
errors are of second order in the width, so they sum to nothing" holds for the part of each
step beyond its first-order term; the first-order terms are the forgetting sums and they do not
vanish in general (at the sharpest rung, the coarsest field equal to the fine field, the slope
minus the mismatch is the difference of the two laws' means of the split action). The count
read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section WFLObs

variable {S : Type*} {G : Type*} [MeasurableSpace G]

/-- A weight is an observable. -/
theorem obs_of_weight {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) : Obs W M :=
  ⟨hW.meas, fun ω ↦ abs_le.mpr ⟨by linarith [hW.lo ω, hW.mpos, hW.hi ω], hW.hi ω⟩⟩

end WFLObs

section WFLSites

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-! ## Section 1 (`WFL1`). Site averages of weights; independence of a site -/

/-- **`WFL1` (`SiteIndep`).** A function of the configuration that does not depend on the site
    `s`. -/
def SiteIndep (s : S) (f : (S → G) → ℝ) : Prop := ∀ ω g, f (Function.update ω s g) = f ω

/-- **`WFL1` (`weight_zsite`).** The one-site average of a weight is a weight with the same
    bounds. -/
theorem weight_zsite {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S) :
    Weight (zsite μ W s) m M := by
  have : Fintype S := Fintype.ofFinite S
  refine ⟨measurable_zsite hW s, hW.mpos, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · have h := integral_mono (integrable_const (μ := μ) m)
      (integrable_W_update (μ := μ) hW s ω) (fun g ↦ hW.lo _)
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h
  · have h := integral_mono (integrable_W_update (μ := μ) hW s ω)
      (integrable_const (μ := μ) M) (fun g ↦ hW.hi _)
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h

/-- **`WFL1` (`siteIndep_zsite_self`).** The one-site average at `s` does not depend on `s`. -/
theorem siteIndep_zsite_self (W : (S → G) → ℝ) (s : S) : SiteIndep s (zsite μ W s) := by
  have : Fintype S := Fintype.ofFinite S
  exact fun ω g ↦ zsite_update W s ω g

/-- **`WFL1` (`siteIndep_condExp_self`).** The one-site conditional mean at `s` does not depend
    on `s`. -/
theorem siteIndep_condExp_self (W f : (S → G) → ℝ) (s : S) :
    SiteIndep s (condExp μ W s f) := by
  have : Fintype S := Fintype.ofFinite S
  exact fun ω g ↦ condExp_update W s f ω g

/-- **`WFL1` (`siteIndep_zsite`).** A one-site average at any site keeps the independence of
    the site `s`. -/
theorem siteIndep_zsite {W : (S → G) → ℝ} {s : S} (hW : SiteIndep s W) (t : S) :
    SiteIndep s (zsite μ W t) := by
  have : Fintype S := Fintype.ofFinite S
  intro ω g
  by_cases hst : t = s
  · subst hst
    exact zsite_update W t ω g
  · unfold zsite
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    change W (Function.update (Function.update ω s g) t h) = W (Function.update ω t h)
    rw [Function.update_comm (fun e ↦ hst e.symm) g h ω]
    exact hW _ g

/-- **`WFL1` (`siteIndep_condExp`).** A one-site conditional mean at any site, under a weight
    that does not depend on `s`, of an observable that does not depend on `s`, does not depend
    on `s`. -/
theorem siteIndep_condExp {W f : (S → G) → ℝ} {s : S} (hW : SiteIndep s W)
    (hf : SiteIndep s f) (t : S) : SiteIndep s (condExp μ W t f) := by
  have : Fintype S := Fintype.ofFinite S
  intro ω g
  by_cases hst : t = s
  · subst hst
    exact condExp_update W t f ω g
  · have hz := siteIndep_zsite (μ := μ) hW t ω g
    unfold condExp cond
    rw [hz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    change W (Function.update (Function.update ω s g) t h) / zsite μ W t ω *
        f (Function.update (Function.update ω s g) t h) =
      W (Function.update ω t h) / zsite μ W t ω * f (Function.update ω t h)
    rw [Function.update_comm (fun e ↦ hst e.symm) g h ω, hW _ g, hf _ g]

omit [Finite S] [Nonempty G] in
/-- The conditional mean under the constant weight is the one-site average. -/
theorem condExp_one (s : S) (f : (S → G) → ℝ) (ω : S → G) :
    condExp μ (fun _ : S → G ↦ (1 : ℝ)) s f ω = zsite μ f s ω := by
  simp only [condExp, cond, zsite, integral_const, probReal_univ, one_smul, div_one, one_mul]

omit [Finite S] [IsProbabilityMeasure μ] [Nonempty G] in
/-- The one-site average at `s` of a product with a factor that does not depend on `s`. -/
theorem zsite_mul_of_siteIndep (W : (S → G) → ℝ) {u : (S → G) → ℝ} {s : S}
    (hu : SiteIndep s u) (ω : S → G) :
    zsite μ (fun ω ↦ W ω * u ω) s ω = zsite μ W s ω * u ω := by
  unfold zsite
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change W (Function.update ω s g) * u (Function.update ω s g) =
    W (Function.update ω s g) * u ω
  rw [hu ω g]

/-! ## Section 4a (`WFL4`). Forgetting along a list of sites: the weight and the observable -/

/-- **`WFL4` (`forgetW`).** The weight after the sites of a list are forgotten, the head
    first. -/
def forgetW (μ : MeasureTheory.Measure G) : List S → ((S → G) → ℝ) → ((S → G) → ℝ)
  | [], W => W
  | s :: l, W => forgetW μ l (zsite μ W s)

/-- **`WFL4` (`forgetObs`).** The observable `g`, carried by the weight `W'`, after the sites of
    a list are forgotten: at each step the one-site conditional mean under the weight of that
    step. -/
def forgetObs (μ : MeasureTheory.Measure G) :
    List S → ((S → G) → ℝ) → ((S → G) → ℝ) → ((S → G) → ℝ)
  | [], _, g => g
  | s :: l, W', g => forgetObs μ l (zsite μ W' s) (condExp μ W' s g)

/-- **`WFL4` (`weight_forgetW`).** The weight after forgetting is a weight with the same
    bounds. -/
theorem weight_forgetW {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (l : List S) :
    Weight (forgetW μ l W) m M := by
  induction l generalizing W with
  | nil => exact hW
  | cons s l ih => exact ih (weight_zsite hW s)

/-- Forgetting a list keeps the independence of a site, of the observable. -/
theorem siteIndep_forgetObs {W' g : (S → G) → ℝ} {s : S} (hW' : SiteIndep s W')
    (hg : SiteIndep s g) (l : List S) : SiteIndep s (forgetObs μ l W' g) := by
  induction l generalizing W' g with
  | nil => exact hg
  | cons t l ih => exact ih (siteIndep_zsite hW' t) (siteIndep_condExp hW' hg t)

/-- After a list is forgotten the observable does not depend on a site of the list. -/
theorem siteIndep_forgetObs_of_mem (W' g : (S → G) → ℝ) {s : S} {l : List S} (hs : s ∈ l) :
    SiteIndep s (forgetObs μ l W' g) := by
  induction l generalizing W' g with
  | nil => cases hs
  | cons t l ih =>
    rcases List.mem_cons.mp hs with hst | hmem
    · subst hst
      exact siteIndep_forgetObs (siteIndep_zsite_self W' s) (siteIndep_condExp_self W' g s) l
    · exact ih _ _ hmem

/-- **`WFL4` (`forgetObs_const`).** After every site is forgotten the observable is a
    constant. -/
theorem forgetObs_const (W' g : (S → G) → ℝ) {l : List S} (hl : ∀ s, s ∈ l) (ω ω' : S → G) :
    forgetObs μ l W' g ω = forgetObs μ l W' g ω' := by
  have : Fintype S := Fintype.ofFinite S
  have hosc : OscBound (forgetObs μ l W' g) (fun _ ↦ 0) := by
    intro s ω₁ g₁ g₂
    have e : forgetObs μ l W' g (Function.update ω₁ s g₁) =
        forgetObs μ l W' g (Function.update ω₁ s g₂) := by
      rw [siteIndep_forgetObs_of_mem W' g (hl s) ω₁ g₁,
        siteIndep_forgetObs_of_mem W' g (hl s) ω₁ g₂]
    have h0 : |forgetObs μ l W' g (Function.update ω₁ s g₁) -
        forgetObs μ l W' g (Function.update ω₁ s g₂)| = 0 := by
      rw [e, sub_self, abs_zero]
    exact h0.le
  have h := abs_sub_le_sum_osc (forgetObs μ l W' g) (fun _ ↦ 0) hosc ω ω'
  simp only [Finset.sum_const_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **`WFL6` (`abs_condExp_sub_condExp_le_tv`).** At a configuration: the two one-site
    conditional means of `f` differ by at most the distance in total variation of the two
    one-site laws times the oscillation of `f` at the site. -/
theorem abs_condExp_sub_condExp_le_tv {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') (s : S) {f : (S → G) → ℝ} {K : ℝ}
    (hf : Obs f K) (ω : S → G) {D : ℝ}
    (hD : ∀ x x', |f (Function.update ω s x) - f (Function.update ω s x')| ≤ D) :
    |condExp μ W' s f ω - condExp μ W s f ω| ≤
      tv μ (cond μ W' s ω) (cond μ W s ω) * D := by
  have : Fintype S := Fintype.ofFinite S
  have hmeas : Measurable (fun x ↦ f (Function.update ω s x)) :=
    hf.meas.comp (measurable_update_spin ω s)
  have hpt : condExp μ W' s f ω - condExp μ W s f ω =
      ∫ g, (cond μ W' s ω g - cond μ W s ω g) * f (Function.update ω s g) ∂μ := by
    unfold condExp
    rw [← integral_sub ((cond_integrable hW' s ω).mul_bdd hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hf.bd _))
      ((cond_integrable hW s ω).mul_bdd hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hf.bd _))]
    apply integral_congr_ae
    filter_upwards with g
    ring
  rw [hpt]
  exact abs_integral_sub_mul_le μ _ _ _ (cond_integrable hW' s ω) (cond_integrable hW s ω)
    hmeas (by rw [cond_integral hW' s ω, cond_integral hW s ω]) D hD

end WFLSites

section WFLGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-! ## Section 2 (`WFL2`). A one-site average keeps the integral -/

omit [DecidableEq S] [Nonempty G] in
/-- The mean under the constant weight is the integral. -/
theorem gibbs_one (F : (S → G) → ℝ) :
    gibbs μ (fun _ : S → G ↦ (1 : ℝ)) F = ∫ ω, F ω ∂(conf μ) := by
  simp only [gibbs, one_mul, integral_const, probReal_univ, one_smul, div_one]

/-- **`WFL2` (`integral_zsite`).** A one-site average keeps the integral. -/
theorem integral_zsite {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (s : S) :
    ∫ ω, zsite μ f s ω ∂(conf μ) = ∫ ω, f ω ∂(conf μ) := by
  have h := gibbs_condExp (μ := μ) (weight_one (S := S) (G := G)) s hf
  simp only [gibbs_one, condExp_one] at h
  exact h

/-- **`WFL2` (`gibbs_zsite_of_siteIndep`).** For `u` that does not depend on the site `s`, the
    mean of `u` under the one-site average of `W` at `s` is its mean under `W`. -/
theorem gibbs_zsite_of_siteIndep {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {u : (S → G) → ℝ} {K : ℝ} (hu : Obs u K) (hui : SiteIndep s u) :
    gibbs μ (zsite μ W s) u = gibbs μ W u := by
  have h1 := integral_zsite (μ := μ) (obs_mul_of_obs (obs_of_weight hW) hu) s
  simp only [zsite_mul_of_siteIndep (μ := μ) W hui] at h1
  have h2 := integral_zsite (μ := μ) (obs_of_weight hW) s
  simp only [gibbs]
  rw [h1, h2]

/-! ## Section 3 (`WFL3`). One step of forgetting -/

/-- **`WFL3` (`gibbs_zsite_condExp_sub`).** ONE STEP, EXACT. Forgetting the site `s` in the
    weight `W` and in the pair (`W'`, `g`) moves the mean by the mean under `W` of the
    difference of the two one-site conditional means of `g`. -/
theorem gibbs_zsite_condExp_sub {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') (s : S) {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) :
    gibbs μ (zsite μ W s) (condExp μ W' s g) - gibbs μ W g =
      gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) := by
  rw [gibbs_zsite_of_siteIndep hW s (condExp_obs hW' s hg) (siteIndep_condExp_self W' g s),
    gibbs_sub hW (condExp_obs hW' s hg) (condExp_obs hW s hg), gibbs_condExp hW s hg]

/-- **`WFL3` (`gibbs_zsite_condExp_self`).** Forgetting the site `s` in `W'` and in the pair
    (`W'`, `g`) keeps the mean. -/
theorem gibbs_zsite_condExp_self {W' : (S → G) → ℝ} {m' M' : ℝ} (hW' : Weight W' m' M')
    (s : S) {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) :
    gibbs μ (zsite μ W' s) (condExp μ W' s g) = gibbs μ W' g := by
  rw [gibbs_zsite_of_siteIndep hW' s (condExp_obs hW' s hg) (siteIndep_condExp_self W' g s),
    gibbs_condExp hW' s hg]

/-! ## Section 4b (`WFL4`). The sum of the steps -/

/-- **`WFL4` (`forgetSum`).** The sum of the steps: at each site of the list, the mean under the
    weight of that step of the difference of the two one-site conditional means of the
    observable of that step. -/
def forgetSum (μ : MeasureTheory.Measure G) :
    List S → ((S → G) → ℝ) → ((S → G) → ℝ) → ((S → G) → ℝ) → ℝ
  | [], _, _, _ => 0
  | s :: l, W, W', g =>
      gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
        forgetSum μ l (zsite μ W s) (zsite μ W' s) (condExp μ W' s g)

/-- **`WFL4` (`gibbs_forget_eq_add_forgetSum`).** The mean after forgetting a list is the mean
    before plus the sum of the steps. -/
theorem gibbs_forget_eq_add_forgetSum {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K)
    (l : List S) :
    gibbs μ (forgetW μ l W) (forgetObs μ l W' g) = gibbs μ W g + forgetSum μ l W W' g := by
  induction l generalizing W W' g with
  | nil =>
    have h0 : forgetSum μ ([] : List S) W W' g = 0 := rfl
    have h1 : gibbs μ (forgetW μ ([] : List S) W) (forgetObs μ ([] : List S) W' g) =
        gibbs μ W g := rfl
    rw [h0, h1, add_zero]
  | cons s l ih =>
    have h1 := ih (weight_zsite (μ := μ) hW s) (weight_zsite (μ := μ) hW' s)
      (condExp_obs (μ := μ) hW' s hg)
    have h2 := gibbs_zsite_condExp_sub (μ := μ) hW hW' s hg
    have h3 : gibbs μ (forgetW μ (s :: l) W) (forgetObs μ (s :: l) W' g) =
        gibbs μ (forgetW μ l (zsite μ W s))
          (forgetObs μ l (zsite μ W' s) (condExp μ W' s g)) := rfl
    have h4 : forgetSum μ (s :: l) W W' g =
        gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
          forgetSum μ l (zsite μ W s) (zsite μ W' s) (condExp μ W' s g) := rfl
    rw [h3, h4, h1]
    linarith

/-- **`WFL4` (`gibbs_forget_self`).** Forgetting a list in `W'` and in the pair (`W'`, `g`)
    keeps the mean. -/
theorem gibbs_forget_self {W' : (S → G) → ℝ} {m' M' : ℝ} (hW' : Weight W' m' M')
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) (l : List S) :
    gibbs μ (forgetW μ l W') (forgetObs μ l W' g) = gibbs μ W' g := by
  induction l generalizing W' g with
  | nil => rfl
  | cons s l ih =>
    have h1 := ih (weight_zsite (μ := μ) hW' s) (condExp_obs (μ := μ) hW' s hg)
    have h3 : gibbs μ (forgetW μ (s :: l) W') (forgetObs μ (s :: l) W' g) =
        gibbs μ (forgetW μ l (zsite μ W' s))
          (forgetObs μ l (zsite μ W' s) (condExp μ W' s g)) := rfl
    rw [h3, h1, gibbs_zsite_condExp_self hW' s hg]

/-! ## Section 5 (`WFL5`). The comparison by forgetting -/

/-- **`WFL5` (`gibbs_sub_gibbs_eq_forgetSum`).** THE COMPARISON OF TWO WEIGHTS BY FORGETTING
    THE SITES ONE AT A TIME. For any two weights, any observable and any list that holds every
    site: `E_{W'}[g] - E_W[g] = forgetSum l W W' g`. No hypothesis on the weights. -/
theorem gibbs_sub_gibbs_eq_forgetSum {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K)
    {l : List S} (hl : ∀ s, s ∈ l) :
    gibbs μ W' g - gibbs μ W g = forgetSum μ l W W' g := by
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have hconst : forgetObs μ l W' g = fun _ ↦ forgetObs μ l W' g ω₀ :=
    funext fun ω ↦ forgetObs_const W' g hl ω ω₀
  have h1 := gibbs_forget_eq_add_forgetSum (μ := μ) hW hW' hg l
  have h2 := gibbs_forget_self (μ := μ) hW' hg l
  rw [hconst, gibbs_const_sbr (μ := μ) (weight_forgetW hW l) (forgetObs μ l W' g ω₀)] at h1
  rw [hconst, gibbs_const_sbr (μ := μ) (weight_forgetW hW' l) (forgetObs μ l W' g ω₀)] at h2
  linarith

/-! ## Section 6 (`WFL6`). One term is a product of second order -/

/-- **`WFL6` (`abs_gibbs_condExp_sub_condExp_le`).** One term of the forgetting sum is at most a
    bound `B` of the distance of the two one-site laws times a bound `D` of the oscillation of
    the observable at the site. -/
theorem abs_gibbs_condExp_sub_condExp_le {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') (s : S) {g : (S → G) → ℝ} {K : ℝ}
    (hg : Obs g K) {B D : ℝ} (hB : ∀ ω, tv μ (cond μ W' s ω) (cond μ W s ω) ≤ B)
    (hD : ∀ ω x x', |g (Function.update ω s x) - g (Function.update ω s x')| ≤ D) :
    |gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω)| ≤ B * D := by
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD ω₀ g₀ g₀)
  refine abs_gibbs_le hW (obs_sub_of_obs (condExp_obs hW' s hg) (condExp_obs hW s hg))
    (B * D) fun ω ↦ ?_
  exact (abs_condExp_sub_condExp_le_tv hW hW' s hg ω (hD ω)).trans
    (mul_le_mul_of_nonneg_right (hB ω) hD0)

end WFLGeneral

end

end Aperanton.Measure

namespace Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

noncomputable section

/-! ## Section 7 (`WFL7`). The half box against the full box, by forgetting the base links -/

/-- **`WFL7` (`gibbs_ladder_half_sub_full_eq_forgetSum`).** The half box's mean of `g₀` minus
    the full box's mean of `g₀` read on the first half IS the forgetting sum of the full box's
    coarsest weight against the split weight, along any list that holds every link of the full
    base box. -/
theorem gibbs_ladder_half_sub_full_eq_forgetSum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    {l : List (Link4D (boxFull4D L_c))} (hl : ∀ ℓ, ℓ ∈ l) :
    Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V)) =
      Aperanton.Measure.forgetSum (probHaar G) l
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
        (fun V ↦ g₀ (halfProj0 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [← gibbs_splitWeight_fst hWh hg₀]
  exact Aperanton.Measure.gibbs_sub_gibbs_eq_forgetSum (μ := probHaar G) hWf hWs
    (obs_comp_halfProj0 G L_c hg₀) hl

/-- **`WFL7` (`gibbs_ladder_half_sub_full_eq_forgetSum_snd`).** The same on the second half. -/
theorem gibbs_ladder_half_sub_full_eq_forgetSum_snd (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    {l : List (Link4D (boxFull4D L_c))} (hl : ∀ ℓ, ℓ ∈ l) :
    Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V)) =
      Aperanton.Measure.forgetSum (probHaar G) l
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
        (fun V ↦ g₀ (halfProj1 G L_c V)) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  rw [← gibbs_splitWeight_snd hWh hg₀]
  exact Aperanton.Measure.gibbs_sub_gibbs_eq_forgetSum (μ := probHaar G) hWf hWs
    (obs_comp_halfProj1 G L_c hg₀) hl

/-! ## Section 8 (`WFL8`). The slope form at every bottom rung -/

/-- **`WFL8` (`defectSlope_eq_forgetSum_add_mismatch`).** THE SLOPE FORM AT EVERY BOTTOM RUNG,
    AN IDENTITY WITH NO HYPOTHESIS. On the side `2 ^ (r + 1) L_c`, along any list that holds
    every link of the full base box: the slope of the swap defect is the forgetting sum, of the
    full box's coarsest weight against the split weight, of the half box's pinned block of the
    plaquette sum read on the first half, plus the one read on the second half, plus the
    mismatch of the pinned blocks under the full box's coarsest law. -/
theorem defectSlope_eq_forgetSum_add_mismatch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {l : List (Link4D (boxFull4D L_c))} (hl : ∀ ℓ, ℓ ∈ l) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.forgetSum (probHaar G) l
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.forgetSum (probHaar G) l
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) +
        (Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj0 G L_c V)) +
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj1 G L_c V)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))) := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r,
    gibbs_ladder_half_sub_full_eq_forgetSum G hs aSeq β₀ L_c r hK hl,
    gibbs_ladder_half_sub_full_eq_forgetSum_snd G hs aSeq β₀ L_c r hK hl]

end

end Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D
