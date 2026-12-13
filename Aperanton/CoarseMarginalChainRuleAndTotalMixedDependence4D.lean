/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseTimeSeamDefectComparison4D

/-!
# The density of the coarse marginal at a reference field: the chain rule of the one-link
# conditionals and the total mixed dependence
(`Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D`, `CMD0` to `CMD5`)

The route to statement S2 of the operator's plan of 2026-12-10 (Stage 1, the third bridge, its
second half): Piece 2 of root 1043's split read through the interdependence of root 1042. The
plan's sentence (Piece 2 discharged by a row sum of the interdependence matrix below `1`) is
replaced by the statement that holds: THE DENSITY OF A GIBBS LAW AT ONE CONFIGURATION IS THE
PRODUCT OF ITS ONE-SITE CONDITIONALS THERE, up to the product over the ordered pairs of sites of
the factors by which a conditional moves under a change of another site. Independent sites have
every factor `1` and the density is the product of the one-site densities, which no row sum
reads; so Piece 2 is the one-link terms of the two boxes up to the TOTAL mixed dependence.

## What it binds

`Aperanton.Measure.Weight`, `Measure.cond`, `Measure.condExp`, `Measure.gibbs`, `Measure.conf`
with `Measure.gibbs_condExp` (detailed balance) and `Measure.condExp_mul_zsite`; root 1042's
`cond_le_mul_cond_of_mixedRatio`, `stepFibreMean`, `ladderUpperWeight`; root 1043's
`ladderMarginalRatio`, `seamDefect`, `marginalDefect` and its split of `swapDefect4D`.

## What it proves

1. **`CMD0` (`pinTo`, `measurable_pinTo`, `weight_comp_pinTo`, `cond_comp_pinTo`).** The
   configuration with a set of sites set to their reference values; the pinned weight is a weight
   and its one-site conditional at a free site is the conditional of the weight at the pinned
   configuration.
2. **`CMD1` (`integral_update_bounds_of_cond_bounds`).** Pinning one site: FROM
   `lo ≤ cond s ω g₀ ≤ hi` at every `ω`, `lo ∫ W ≤ ∫ W(ω[s↦g₀]) ≤ hi ∫ W`, by detailed balance.
3. **`CMD2` (`cond_le_prod_mul_cond_of_agree`).** A one-site conditional at two configurations
   that agree off a set `B` of other sites: at most the product over `B` of the factors `ρ s t`.
4. **`CMD3` (`pinned_integral_bounds`, `weight_point_bounds`,
   `abs_log_weight_div_integral_sub_sum_log_cond_le`).** THE CHAIN RULE: for a weight whose
   conditional at `s` moves by at most the factor `ρ s t` under a change of `t`,
   `|log (W ω₀ / ∫ W) - Σ_s log cond s ω₀ (ω₀ s)| ≤ Σ_s Σ_{t ≠ s} log ρ s t`.
5. **`CMD4` (`KernelRatioMeanBound`, `cond_le_mul_cond_iterStapledBoltzmann4D`, `oneLinkTerm`,
   `abs_log_ladderMarginalRatio_add_oneLinkTerm_le`).** On the lattice, for the coarsest weight
   of the ladder of depth `r + 1`: FROM `E_V[r r'] ≤ ρ ℓ ℓ' E_V[r] E_V[r']` for the kernel ratios
   of the bottom rung (root 1042's hypothesis), the logarithm of the marginal ratio at a
   reference field is minus the sum of the logarithms of the one-link conditionals there, within
   `Σ_ℓ Σ_{ℓ' ≠ ℓ} log ρ ℓ ℓ'`.
6. **`CMD5` (`abs_marginalDefect_add_oneLinkTerms_le`,
   `abs_swapDefect4D_sub_conditioned_le`).** PIECE 2 THROUGH THE MIXED DEPENDENCE: the defect of
   the coarse marginals is `-2 (one-link term of the half box) + (one-link term of the full
   box)` within `2 R_half + R_full`, `R` the total of `log ρ`; so the swap defect at the side
   `2 ^ (r + 1) * L_c` is the seam defect minus twice the one-link term of the half box plus the
   one-link term of the full box, within `2 R_half + R_full`. Every term of that expression
   reads the ladder's weight at the reference field or with one coarse link integrated.

## Its strength

Items 1 to 4 take no hypothesis beyond the stated bound of the conditionals. Items 5 and 6 hold
FROM root 1042's bound of the fibre means of the kernel ratios; no such bound is proved here.

## The domain of the theorems

Items 1 to 4: every finite index set, every probability space, every weight. Items 5, 6: every
compact second countable Hausdorff group, every continuous plaquette function, every base side,
every depth `r + 1`, every sharpness sequence, every `0 ≤ β₀`, every pair of reference fields.

## The control

The chain rule claimed with no correction (the density equal to the product of the one-site
conditionals for every weight), rejected at the claim.
-/

set_option autoImplicit false

namespace Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D

noncomputable section

/-! ## Section 0 (`CMD0`). Pinning a set of sites -/

/-- **`CMD0` (`pinTo`).** The configuration `ω` with the sites of `A` set to their values in the
    reference configuration `ω₀`. -/
def pinTo {S : Type*} [DecidableEq S] {G : Type*} (ω₀ : S → G) (A : Finset S) (ω : S → G) :
    S → G :=
  fun s ↦ if s ∈ A then ω₀ s else ω s

theorem pinTo_apply_of_mem {S : Type*} [DecidableEq S] {G : Type*} (ω₀ ω : S → G)
    {A : Finset S} {s : S} (h : s ∈ A) : pinTo ω₀ A ω s = ω₀ s :=
  ite_eq_left h

theorem pinTo_apply_of_notMem {S : Type*} [DecidableEq S] {G : Type*} (ω₀ ω : S → G)
    {A : Finset S} {s : S} (h : s ∉ A) : pinTo ω₀ A ω s = ω s :=
  ite_eq_right h

theorem pinTo_empty {S : Type*} [DecidableEq S] {G : Type*} (ω₀ ω : S → G) :
    pinTo ω₀ ∅ ω = ω := by
  funext s
  exact pinTo_apply_of_notMem ω₀ ω (by simp)

theorem pinTo_univ {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} (ω₀ ω : S → G) :
    pinTo ω₀ Finset.univ ω = ω₀ := by
  funext s
  exact pinTo_apply_of_mem ω₀ ω (Finset.mem_univ s)

/-- **`CMD0` (`pinTo_insert`).** Pinning one more site is an update of the pinned
    configuration. -/
theorem pinTo_insert {S : Type*} [DecidableEq S] {G : Type*} (ω₀ ω : S → G) (A : Finset S)
    (s : S) : pinTo ω₀ (insert s A) ω = Function.update (pinTo ω₀ A ω) s (ω₀ s) := by
  funext t
  by_cases h : t = s
  · rw [h, pinTo_apply_of_mem ω₀ ω (Finset.mem_insert_self s A), Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases hA : t ∈ A
    · rw [pinTo_apply_of_mem ω₀ ω (Finset.mem_insert_of_mem hA), pinTo_apply_of_mem ω₀ ω hA]
    · rw [pinTo_apply_of_notMem ω₀ ω (fun hm ↦ (Finset.mem_insert.mp hm).elim h hA),
        pinTo_apply_of_notMem ω₀ ω hA]

/-- **`CMD0` (`pinTo_update`).** At a free site the pinning commutes with an update. -/
theorem pinTo_update {S : Type*} [DecidableEq S] {G : Type*} (ω₀ ω : S → G) {A : Finset S}
    {s : S} (hs : s ∉ A) (g : G) :
    pinTo ω₀ A (Function.update ω s g) = Function.update (pinTo ω₀ A ω) s g := by
  funext t
  by_cases h : t = s
  · rw [h, pinTo_apply_of_notMem ω₀ _ hs, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases hA : t ∈ A
    · rw [pinTo_apply_of_mem ω₀ _ hA, pinTo_apply_of_mem ω₀ ω hA]
    · rw [pinTo_apply_of_notMem ω₀ _ hA, pinTo_apply_of_notMem ω₀ ω hA,
        Function.update_of_ne h]

/-- **`CMD0` (`measurable_pinTo`).** -/
theorem measurable_pinTo {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (ω₀ : S → G) (A : Finset S) : Measurable (pinTo ω₀ A) := by
  refine Measurable.of_eval fun s ↦ ?_
  by_cases h : s ∈ A
  · have he : (fun ω : S → G ↦ pinTo ω₀ A ω s) = fun _ ↦ ω₀ s :=
      funext fun ω ↦ pinTo_apply_of_mem ω₀ ω h
    exact he ▸ measurable_const
  · have he : (fun ω : S → G ↦ pinTo ω₀ A ω s) = fun ω ↦ ω s :=
      funext fun ω ↦ pinTo_apply_of_notMem ω₀ ω h
    exact he ▸ measurable_pi_apply s

/-- **`CMD0` (`measurable_update_config`).** The update of one site is a measurable map of the
    configuration. -/
theorem measurable_update_config {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (s : S) (g₀ : G) : Measurable fun ω : S → G ↦ Function.update ω s g₀ := by
  refine Measurable.of_eval fun t ↦ ?_
  by_cases h : t = s
  · have he : (fun ω : S → G ↦ Function.update ω s g₀ t) = fun _ ↦ g₀ := by
      funext ω
      rw [h, Function.update_self]
    exact he ▸ measurable_const
  · have he : (fun ω : S → G ↦ Function.update ω s g₀ t) = fun ω ↦ ω t := by
      funext ω
      exact Function.update_of_ne h _ _
    exact he ▸ measurable_pi_apply t

/-- **`CMD0` (`weight_comp_pinTo`).** The pinned weight is a weight with the same bounds. -/
theorem weight_comp_pinTo {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (ω₀ : S → G)
    (A : Finset S) : Aperanton.Measure.Weight (fun ω ↦ W (pinTo ω₀ A ω)) m M :=
  ⟨hW.meas.comp (measurable_pinTo ω₀ A), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩

/-- **`CMD0` (`cond_comp_pinTo`).** At a free site the one-site conditional of the pinned
    weight is the conditional of the weight at the pinned configuration. -/
theorem cond_comp_pinTo {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (W : (S → G) → ℝ) (ω₀ : S → G) {A : Finset S} {s : S}
    (hs : s ∉ A) (ω : S → G) (g : G) :
    Aperanton.Measure.cond μ (fun ω ↦ W (pinTo ω₀ A ω)) s ω g =
      Aperanton.Measure.cond μ W s (pinTo ω₀ A ω) g := by
  unfold Aperanton.Measure.cond Aperanton.Measure.zsite
  simp only [pinTo_update ω₀ ω hs]

/-! ## Section 1 (`CMD1`). Pinning one site, by detailed balance -/

/-- **`CMD1` (`integral_update_bounds_of_cond_bounds`).** PINNING ONE SITE. FROM
    `lo ≤ cond s ω g₀ ≤ hi` at every configuration: the integral of the weight with the site `s`
    set to `g₀` lies between `lo ∫ W` and `hi ∫ W`. The ratio of the two integrals is the Gibbs
    mean of the one-site conditional density at `g₀` (detailed balance). -/
theorem integral_update_bounds_of_cond_bounds {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ]
    [Nonempty G] {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (s : S)
    (g₀ : G) {lo hi : ℝ} (hlo : ∀ ω, lo ≤ Aperanton.Measure.cond μ W s ω g₀)
    (hhi : ∀ ω, Aperanton.Measure.cond μ W s ω g₀ ≤ hi) :
    lo * (∫ ω, W ω ∂(Aperanton.Measure.conf μ)) ≤
        ∫ ω, W (Function.update ω s g₀) ∂(Aperanton.Measure.conf μ) ∧
      (∫ ω, W (Function.update ω s g₀) ∂(Aperanton.Measure.conf μ)) ≤
        hi * ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by
  have hZ : 0 < ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := Aperanton.Measure.integral_W_pos hW
  have hf : Aperanton.Measure.Obs (fun ω ↦ W (Function.update ω s g₀) / W ω) (M / m) := by
    refine ⟨(hW.meas.comp (measurable_update_config s g₀)).div hW.meas, fun ω ↦ ?_⟩
    rw [abs_div, abs_of_pos (hW.pos _), abs_of_pos (hW.pos ω), div_le_iff₀ (hW.pos ω)]
    have h1 : 1 ≤ W ω / m := (one_le_div hW.mpos).mpr (hW.lo ω)
    have hM : 0 ≤ M := le_trans (hW.pos ω).le (hW.hi ω)
    calc W (Function.update ω s g₀) ≤ M := hW.hi _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (W ω / m) := mul_le_mul_of_nonneg_left h1 hM
      _ = M / m * W ω := by ring
  have hce : ∀ ω, Aperanton.Measure.condExp μ W s
        (fun ω ↦ W (Function.update ω s g₀) / W ω) ω =
      Aperanton.Measure.cond μ W s ω g₀ := by
    intro ω
    have hz : 0 < Aperanton.Measure.zsite μ W s ω := Aperanton.Measure.zsite_pos hW s ω
    have hmul : Aperanton.Measure.condExp μ W s
          (fun ω ↦ W (Function.update ω s g₀) / W ω) ω * Aperanton.Measure.zsite μ W s ω =
        ∫ g, W (Function.update ω s g) *
          (W (Function.update (Function.update ω s g) s g₀) / W (Function.update ω s g)) ∂μ :=
      Aperanton.Measure.condExp_mul_zsite (μ := μ) hW s _ ω
    have hpt : ∀ g : G, W (Function.update ω s g) *
          (W (Function.update (Function.update ω s g) s g₀) / W (Function.update ω s g)) =
        W (Function.update ω s g₀) := by
      intro g
      have hne : W (Function.update ω s g) ≠ 0 := (hW.pos _).ne'
      rw [Function.update_idem]
      field_simp
    simp only [hpt, integral_const, probReal_univ, one_smul] at hmul
    unfold Aperanton.Measure.cond
    rw [eq_div_iff hz.ne']
    exact hmul
  have hg : Aperanton.Measure.gibbs μ W (fun ω ↦ W (Function.update ω s g₀) / W ω) =
      (∫ ω, W (Function.update ω s g₀) ∂(Aperanton.Measure.conf μ)) /
        ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by
    unfold Aperanton.Measure.gibbs
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hne : W ω ≠ 0 := (hW.pos ω).ne'
    field_simp
  have hstat := Aperanton.Measure.gibbs_condExp (μ := μ) hW s hf
  have hobs := Aperanton.Measure.condExp_obs (μ := μ) hW s hf
  have h1 := Aperanton.Measure.le_gibbs_of_le (μ := μ) hW hobs lo
    (fun ω ↦ by rw [hce ω]; exact hlo ω)
  have h2 := Aperanton.Measure.gibbs_le_of_le (μ := μ) hW hobs hi
    (fun ω ↦ by rw [hce ω]; exact hhi ω)
  rw [hstat, hg] at h1 h2
  exact ⟨(le_div_iff₀ hZ).mp h1, (div_le_iff₀ hZ).mp h2⟩

/-! ## Section 2 (`CMD2`). A conditional at two configurations that agree off a set -/

/-- **`CMD2` (`cond_le_prod_mul_cond_of_agree`).** For a weight whose one-site conditional at
    `s` moves by at most the factor `ρ s t` under a change of the site `t`: at two
    configurations that agree off a set `B` of sites other than `s`, the conditional at `s`
    moves by at most the product over `B` of the factors. -/
theorem cond_le_prod_mul_cond_of_agree {S : Type*} [DecidableEq S] {G : Type*}
    [MeasurableSpace G] (μ : MeasureTheory.Measure G) {W : (S → G) → ℝ} (ρ : S → S → ℝ)
    (hρ : ∀ s t, 1 ≤ ρ s t)
    (hstab : ∀ s t, s ≠ t → ∀ (ω : S → G) (h g : G),
      Aperanton.Measure.cond μ W s ω g ≤
        ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t h) g)
    (s : S) (g : G) :
    ∀ B : Finset S, s ∉ B → ∀ ω ω' : S → G, (∀ u, u ∉ B → ω u = ω' u) →
      Aperanton.Measure.cond μ W s ω g ≤
        (∏ t ∈ B, ρ s t) * Aperanton.Measure.cond μ W s ω' g := by
  intro B
  refine Finset.induction_on B ?_ ?_
  · intro _ ω ω' hag
    have he : ω = ω' := funext fun u ↦ hag u (by simp)
    rw [he, Finset.prod_empty, one_mul]
  · intro t B ht ih hs ω ω' hag
    have hst : s ≠ t := fun h ↦ hs (by rw [h]; exact Finset.mem_insert_self t B)
    have hsB : s ∉ B := fun h ↦ hs (Finset.mem_insert_of_mem h)
    have h1 := hstab s t hst ω (ω' t) g
    have h2 := ih hsB (Function.update ω t (ω' t)) ω' (fun u hu ↦ by
      by_cases hut : u = t
      · rw [hut, Function.update_self]
      · rw [Function.update_of_ne hut]
        exact hag u (fun hm ↦ (Finset.mem_insert.mp hm).elim hut hu))
    have hρpos : 0 ≤ ρ s t := le_trans zero_le_one (hρ s t)
    rw [Finset.prod_insert ht]
    calc Aperanton.Measure.cond μ W s ω g
        ≤ ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t (ω' t)) g := h1
      _ ≤ ρ s t * ((∏ t ∈ B, ρ s t) * Aperanton.Measure.cond μ W s ω' g) :=
          mul_le_mul_of_nonneg_left h2 hρpos
      _ = ρ s t * (∏ t ∈ B, ρ s t) * Aperanton.Measure.cond μ W s ω' g := by ring

/-! ## Section 3 (`CMD3`). The chain rule -/

/-- **`CMD3` (`pinned_integral_bounds`).** THE CHAIN RULE AT A SET OF PINNED SITES: the integral
    of the weight with the sites of `A` pinned to the reference configuration lies between the
    products over `A` of `cond s ω₀ (ω₀ s) / P s` and of `cond s ω₀ (ω₀ s) · P s`, times the
    integral of the weight, `P s` the product over the other sites `t` of `ρ s t`. -/
theorem pinned_integral_bounds {S : Type*} [Fintype S] [DecidableEq S] {G : Type*}
    [MeasurableSpace G] (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ)
    (hρ : ∀ s t, 1 ≤ ρ s t)
    (hstab : ∀ s t, s ≠ t → ∀ (ω : S → G) (h g : G),
      Aperanton.Measure.cond μ W s ω g ≤
        ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t h) g)
    (ω₀ : S → G) (A : Finset S) :
    (∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
          ∏ t ∈ Finset.univ.erase s, ρ s t)) * (∫ ω, W ω ∂(Aperanton.Measure.conf μ)) ≤
        ∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ) ∧
      (∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ)) ≤
        (∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
          ∏ t ∈ Finset.univ.erase s, ρ s t)) * ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by
  refine Finset.induction_on A ?_ ?_
  · simp only [Finset.prod_empty, one_mul, pinTo_empty]
    exact ⟨le_refl _, le_refl _⟩
  · intro s A hsA ih
    have hWA := weight_comp_pinTo hW ω₀ A
    have hc : 0 ≤ Aperanton.Measure.cond μ W s ω₀ (ω₀ s) :=
      Aperanton.Measure.cond_nonneg hW s ω₀ (ω₀ s)
    have hP : 0 < ∏ t ∈ Finset.univ.erase s, ρ s t :=
      Finset.prod_pos fun t _ ↦ lt_of_lt_of_le zero_lt_one (hρ s t)
    have hsE : s ∉ Finset.univ.erase s := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hmulti := cond_le_prod_mul_cond_of_agree μ ρ hρ hstab s (ω₀ s)
      (Finset.univ.erase s) hsE
    have hagree : ∀ ω : S → G, ∀ u, u ∉ Finset.univ.erase s →
        Function.update (pinTo ω₀ A ω) s (ω₀ s) u = ω₀ u := by
      intro ω u hu
      have hus : u = s := by
        by_contra hne
        exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
      rw [hus, Function.update_self]
    have hcondeq : ∀ ω : S → G,
        Aperanton.Measure.cond μ (fun ω ↦ W (pinTo ω₀ A ω)) s ω (ω₀ s) =
          Aperanton.Measure.cond μ W s (Function.update (pinTo ω₀ A ω) s (ω₀ s)) (ω₀ s) := by
      intro ω
      rw [cond_comp_pinTo μ W ω₀ hsA ω (ω₀ s),
        Aperanton.Measure.cond_update (μ := μ) W s (pinTo ω₀ A ω) (ω₀ s)]
    have hlo : ∀ ω : S → G,
        Aperanton.Measure.cond μ W s ω₀ (ω₀ s) / ∏ t ∈ Finset.univ.erase s, ρ s t ≤
          Aperanton.Measure.cond μ (fun ω ↦ W (pinTo ω₀ A ω)) s ω (ω₀ s) := by
      intro ω
      rw [hcondeq ω, div_le_iff₀ hP, mul_comm]
      exact hmulti ω₀ (Function.update (pinTo ω₀ A ω) s (ω₀ s))
        (fun u hu ↦ (hagree ω u hu).symm)
    have hhi : ∀ ω : S → G,
        Aperanton.Measure.cond μ (fun ω ↦ W (pinTo ω₀ A ω)) s ω (ω₀ s) ≤
          Aperanton.Measure.cond μ W s ω₀ (ω₀ s) * ∏ t ∈ Finset.univ.erase s, ρ s t := by
      intro ω
      rw [hcondeq ω, mul_comm]
      exact hmulti (Function.update (pinTo ω₀ A ω) s (ω₀ s)) ω₀ (hagree ω)
    have hstep : (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
            ∏ t ∈ Finset.univ.erase s, ρ s t) *
          (∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ)) ≤
          ∫ ω, W (pinTo ω₀ A (Function.update ω s (ω₀ s))) ∂(Aperanton.Measure.conf μ) ∧
        (∫ ω, W (pinTo ω₀ A (Function.update ω s (ω₀ s))) ∂(Aperanton.Measure.conf μ)) ≤
          (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) * ∏ t ∈ Finset.univ.erase s, ρ s t) *
            ∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ) :=
      integral_update_bounds_of_cond_bounds μ hWA s (ω₀ s) hlo hhi
    have hins : ∀ ω : S → G,
        pinTo ω₀ (insert s A) ω = pinTo ω₀ A (Function.update ω s (ω₀ s)) :=
      fun ω ↦ by rw [pinTo_insert, pinTo_update ω₀ ω hsA]
    simp only [hins]
    rw [Finset.prod_insert hsA, Finset.prod_insert hsA]
    refine ⟨?_, ?_⟩
    · calc Aperanton.Measure.cond μ W s ω₀ (ω₀ s) / (∏ t ∈ Finset.univ.erase s, ρ s t) *
            (∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
              ∏ t ∈ Finset.univ.erase s, ρ s t)) *
            (∫ ω, W ω ∂(Aperanton.Measure.conf μ))
          = Aperanton.Measure.cond μ W s ω₀ (ω₀ s) / (∏ t ∈ Finset.univ.erase s, ρ s t) *
              ((∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
                ∏ t ∈ Finset.univ.erase s, ρ s t)) *
                ∫ ω, W ω ∂(Aperanton.Measure.conf μ)) := by ring
        _ ≤ Aperanton.Measure.cond μ W s ω₀ (ω₀ s) / (∏ t ∈ Finset.univ.erase s, ρ s t) *
              ∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ) :=
            mul_le_mul_of_nonneg_left ih.1 (div_nonneg hc hP.le)
        _ ≤ ∫ ω, W (pinTo ω₀ A (Function.update ω s (ω₀ s))) ∂(Aperanton.Measure.conf μ) :=
            hstep.1
    · calc (∫ ω, W (pinTo ω₀ A (Function.update ω s (ω₀ s))) ∂(Aperanton.Measure.conf μ))
          ≤ (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) * ∏ t ∈ Finset.univ.erase s, ρ s t) *
              ∫ ω, W (pinTo ω₀ A ω) ∂(Aperanton.Measure.conf μ) := hstep.2
        _ ≤ (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) * ∏ t ∈ Finset.univ.erase s, ρ s t) *
              ((∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
                ∏ t ∈ Finset.univ.erase s, ρ s t)) *
                ∫ ω, W ω ∂(Aperanton.Measure.conf μ)) :=
            mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hP.le)
        _ = Aperanton.Measure.cond μ W s ω₀ (ω₀ s) * (∏ t ∈ Finset.univ.erase s, ρ s t) *
              (∏ s ∈ A, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
                ∏ t ∈ Finset.univ.erase s, ρ s t)) *
              ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by ring

/-- **`CMD3` (`weight_point_bounds`).** THE CHAIN RULE AT THE REFERENCE CONFIGURATION: the weight
    at `ω₀` lies between the two products over all sites times the integral of the weight. -/
theorem weight_point_bounds {S : Type*} [Fintype S] [DecidableEq S] {G : Type*}
    [MeasurableSpace G] (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ)
    (hρ : ∀ s t, 1 ≤ ρ s t)
    (hstab : ∀ s t, s ≠ t → ∀ (ω : S → G) (h g : G),
      Aperanton.Measure.cond μ W s ω g ≤
        ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t h) g)
    (ω₀ : S → G) :
    (∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
          ∏ t ∈ Finset.univ.erase s, ρ s t)) * (∫ ω, W ω ∂(Aperanton.Measure.conf μ)) ≤
        W ω₀ ∧
      W ω₀ ≤ (∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
          ∏ t ∈ Finset.univ.erase s, ρ s t)) * ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := by
  have h := pinned_integral_bounds μ hW ρ hρ hstab ω₀ Finset.univ
  simp only [pinTo_univ, integral_const, probReal_univ, one_smul] at h
  exact h

/-- **`CMD3` (`abs_log_weight_div_integral_sub_sum_log_cond_le`).** THE CHAIN RULE IN LOGARITHMS:
    the logarithm of the density of the Gibbs law at `ω₀` is the sum over the sites of the
    logarithms of the one-site conditional densities at `ω₀`, within the total over the ordered
    pairs of distinct sites of `log ρ s t`. -/
theorem abs_log_weight_div_integral_sub_sum_log_cond_le {S : Type*} [Fintype S]
    [DecidableEq S] {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G] {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W m M) (ρ : S → S → ℝ) (hρ : ∀ s t, 1 ≤ ρ s t)
    (hstab : ∀ s t, s ≠ t → ∀ (ω : S → G) (h g : G),
      Aperanton.Measure.cond μ W s ω g ≤
        ρ s t * Aperanton.Measure.cond μ W s (Function.update ω t h) g)
    (ω₀ : S → G) :
    |Real.log (W ω₀ / ∫ ω, W ω ∂(Aperanton.Measure.conf μ)) -
        ∑ s : S, Real.log (Aperanton.Measure.cond μ W s ω₀ (ω₀ s))| ≤
      ∑ s : S, ∑ t ∈ Finset.univ.erase s, Real.log (ρ s t) := by
  have hZ : 0 < ∫ ω, W ω ∂(Aperanton.Measure.conf μ) := Aperanton.Measure.integral_W_pos hW
  obtain ⟨hlo, hhi⟩ := weight_point_bounds μ hW ρ hρ hstab ω₀
  have hc : ∀ s : S, 0 < Aperanton.Measure.cond μ W s ω₀ (ω₀ s) :=
    fun s ↦ div_pos (hW.pos _) (Aperanton.Measure.zsite_pos hW s ω₀)
  have hρ0 : ∀ s t : S, ρ s t ≠ 0 := fun s t ↦ (lt_of_lt_of_le zero_lt_one (hρ s t)).ne'
  have hP : ∀ s : S, 0 < ∏ t ∈ Finset.univ.erase s, ρ s t :=
    fun s ↦ Finset.prod_pos fun t _ ↦ lt_of_lt_of_le zero_lt_one (hρ s t)
  have hA1 : 0 < ∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
      ∏ t ∈ Finset.univ.erase s, ρ s t) :=
    Finset.prod_pos fun s _ ↦ div_pos (hc s) (hP s)
  have h1 : (∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
      ∏ t ∈ Finset.univ.erase s, ρ s t)) ≤ W ω₀ / ∫ ω, W ω ∂(Aperanton.Measure.conf μ) :=
    (le_div_iff₀ hZ).mpr hlo
  have h2 : W ω₀ / ∫ ω, W ω ∂(Aperanton.Measure.conf μ) ≤
      ∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
        ∏ t ∈ Finset.univ.erase s, ρ s t) :=
    (div_le_iff₀ hZ).mpr hhi
  have hl1 := Real.log_le_log hA1 h1
  have hl2 := Real.log_le_log (lt_of_lt_of_le hA1 h1) h2
  have e1 : Real.log (∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) /
        ∏ t ∈ Finset.univ.erase s, ρ s t)) =
      ∑ s : S, Real.log (Aperanton.Measure.cond μ W s ω₀ (ω₀ s)) -
        ∑ s : S, ∑ t ∈ Finset.univ.erase s, Real.log (ρ s t) := by
    rw [Real.log_prod (fun s _ ↦ (div_pos (hc s) (hP s)).ne'), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.log_div (hc s).ne' (hP s).ne', Real.log_prod (fun t _ ↦ hρ0 s t)]
  have e2 : Real.log (∏ s : S, (Aperanton.Measure.cond μ W s ω₀ (ω₀ s) *
        ∏ t ∈ Finset.univ.erase s, ρ s t)) =
      ∑ s : S, Real.log (Aperanton.Measure.cond μ W s ω₀ (ω₀ s)) +
        ∑ s : S, ∑ t ∈ Finset.univ.erase s, Real.log (ρ s t) := by
    rw [Real.log_prod (fun s _ ↦ (mul_pos (hc s) (hP s)).ne'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.log_mul (hc s).ne' (hP s).ne', Real.log_prod (fun t _ ↦ hρ0 s t)]
  rw [e1] at hl1
  rw [e2] at hl2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 4 (`CMD4`). The coarsest weight of the ladder -/

/-- **`CMD4` (`KernelRatioMeanBound`).** Root 1042's bound of the fibre means of the kernel
    ratios of the bottom rung of the ladder of depth `r + 1`: `E_V[r r'] ≤ ρ ℓ ℓ' E_V[r] E_V[r']`
    at every coarsest field `V`, every pair of distinct coarse links and every pair of
    values. -/
def KernelRatioMeanBound (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (ρ : Link4D Nc → Link4D Nc → ℝ) : Prop :=
  ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
    stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
        (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U *
          linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) ≤
      ρ ℓ ℓ' *
        (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
            (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
          stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
            (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U))

/-- **`CMD4` (`cond_le_mul_cond_iterStapledBoltzmann4D`).** FROM the bound of the fibre means:
    the one-link conditional of the coarsest weight of the ladder at `ℓ` moves by at most the
    factor `ρ ℓ ℓ'` under a change of the link `ℓ'`. -/
theorem cond_le_mul_cond_iterStapledBoltzmann4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ : Link4D Nc → Link4D Nc → ℝ} (hcov : KernelRatioMeanBound G s aSeq β₀ Nc r ρ)
    {ℓ ℓ' : Link4D Nc} (hne : ℓ ≠ ℓ') (V : Link4D Nc → G) (h g : G) :
    Aperanton.Measure.cond (probHaar G) (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)) ℓ V g ≤
      ρ ℓ ℓ' * Aperanton.Measure.cond (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)) ℓ (Function.update V ℓ' h) g := by
  have hω := continuous_ladderUpperWeight G hs aSeq β₀ Nc r
  have hωpos : ∀ U, 0 < ladderUpperWeight G s aSeq β₀ Nc r U :=
    fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  obtain ⟨m, M, hWt⟩ := weight_of_continuous_pos
    (continuous_stepStapledWeight G (Nf := scaleBox4D 1 Nc) (Nc := Nc) hs (aSeq 0) hω)
    (fun V' ↦ stepStapledWeight_pos G hs (aSeq 0) hω hωpos V')
  exact cond_le_mul_cond_of_mixedRatio (probHaar G) hWt hne
    (fun V' g' h' ↦ stepStapledWeight_mixedRatio_of_fibreMean_le G hs (aSeq 0) hω hωpos V'
      hne.symm g' h' (hcov ℓ ℓ' hne V' g' h')) V h g

/-- **`CMD4` (`oneLinkTerm`).** THE ONE-LINK TERM of the ladder at a reference coarsest field
    `V₀`: the sum over the coarse links of the logarithm of the one-link conditional density of
    the coarsest weight at `V₀` (the weight at `V₀` over the weight with that link
    integrated). -/
def oneLinkTerm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₀ : Link4D Nc → G) : ℝ :=
  ∑ ℓ : Link4D Nc, Real.log (Aperanton.Measure.cond (probHaar G)
    (iterStapledBoltzmann4D G s aSeq β₀ Nc r) ℓ V₀ (V₀ ℓ))

/-- **`CMD4` (`abs_log_ladderMarginalRatio_add_oneLinkTerm_le`).** THE MARGINAL RATIO THROUGH THE
    ONE-LINK CONDITIONALS: FROM the bound of the fibre means with `1 ≤ ρ`, at the depth `r + 1`
    and every reference field, `log (marginal ratio) = -(one-link term)` within the total over
    the ordered pairs of distinct coarse links of `log ρ ℓ ℓ'`. -/
theorem abs_log_ladderMarginalRatio_add_oneLinkTerm_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {ρ : Link4D Nc → Link4D Nc → ℝ} (hρ : ∀ ℓ ℓ', 1 ≤ ρ ℓ ℓ')
    (hcov : KernelRatioMeanBound G s aSeq β₀ Nc r ρ) (V₀ : Link4D Nc → G) :
    |Real.log (ladderMarginalRatio G s aSeq β₀ Nc (r + 1) V₀) +
        oneLinkTerm G s aSeq β₀ Nc (r + 1) V₀| ≤
      ∑ ℓ : Link4D Nc, ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρ ℓ ℓ') := by
  have hWc := continuous_iterStapledBoltzmann4D' G hs aSeq β₀ Nc (r + 1)
  have hWpos : ∀ V, 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V :=
    fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc (r + 1) V
  obtain ⟨m, M, hWt⟩ := weight_of_continuous_pos hWc hWpos
  have hZ : 0 < ∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V
      ∂(Aperanton.Measure.conf (probHaar G)) := Aperanton.Measure.integral_W_pos hWt
  have h := abs_log_weight_div_integral_sub_sum_log_cond_le (probHaar G) hWt ρ hρ
    (fun ℓ ℓ' hne V h g ↦
      cond_le_mul_cond_iterStapledBoltzmann4D G hs aSeq β₀ Nc r hcov hne V h g) V₀
  have hr : Real.log (ladderMarginalRatio G s aSeq β₀ Nc (r + 1) V₀) =
      -Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V₀ /
        ∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V
          ∂(Aperanton.Measure.conf (probHaar G))) := by
    have hconf : ladderMarginalRatio G s aSeq β₀ Nc (r + 1) V₀ =
        (∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V
          ∂(Aperanton.Measure.conf (probHaar G))) /
          iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V₀ := by
      unfold ladderMarginalRatio
      rw [integral_div]
      rfl
    rw [hconf, Real.log_div hZ.ne' (hWpos V₀).ne', Real.log_div (hWpos V₀).ne' hZ.ne']
    ring
  have he : Real.log (ladderMarginalRatio G s aSeq β₀ Nc (r + 1) V₀) +
      oneLinkTerm G s aSeq β₀ Nc (r + 1) V₀ =
      -(Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V₀ /
          ∫ V, iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V
            ∂(Aperanton.Measure.conf (probHaar G))) -
        ∑ ℓ : Link4D Nc, Real.log (Aperanton.Measure.cond (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)) ℓ V₀ (V₀ ℓ))) := by
    rw [hr]
    unfold oneLinkTerm
    ring
  rw [he, abs_neg]
  exact h

/-! ## Section 5 (`CMD5`). Piece 2 and the swap defect through the mixed dependence -/

/-- **`CMD5` (`abs_marginalDefect_add_oneLinkTerms_le`).** PIECE 2 THROUGH THE MIXED DEPENDENCE:
    FROM the bounds of the fibre means on the two boxes, at the depth `r + 1`, the defect of the
    coarse marginals is `-2 (one-link term of the half box) + (one-link term of the full box)`
    within `2 R_half + R_full`, `R` the total of `log ρ` over the ordered pairs of distinct
    coarse links of the box. -/
theorem abs_marginalDefect_add_oneLinkTerms_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ρh : Link4D (boxHalf4D L_c) → Link4D (boxHalf4D L_c) → ℝ} (hρh : ∀ ℓ ℓ', 1 ≤ ρh ℓ ℓ')
    (hcovh : KernelRatioMeanBound G s aSeq β₀ (boxHalf4D L_c) r ρh)
    {ρf : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hρf : ∀ ℓ ℓ', 1 ≤ ρf ℓ ℓ')
    (hcovf : KernelRatioMeanBound G s aSeq β₀ (boxFull4D L_c) r ρf)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |marginalDefect G s aSeq β₀ L_c (r + 1) V_h V_f +
        2 * oneLinkTerm G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h -
        oneLinkTerm G s aSeq β₀ (boxFull4D L_c) (r + 1) V_f| ≤
      2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρh ℓ ℓ')) +
        ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρf ℓ ℓ') := by
  have hh := abs_le.mp (abs_log_ladderMarginalRatio_add_oneLinkTerm_le G hs aSeq β₀
    (boxHalf4D L_c) r hρh hcovh V_h)
  have hf := abs_le.mp (abs_log_ladderMarginalRatio_add_oneLinkTerm_le G hs aSeq β₀
    (boxFull4D L_c) r hρf hcovf V_f)
  unfold marginalDefect
  rw [abs_le]
  exact ⟨by linarith [hh.1, hf.2], by linarith [hh.2, hf.1]⟩

/-- **`CMD5` (`abs_swapDefect4D_sub_conditioned_le`).** THE SWAP DEFECT THROUGH THE REFERENCE
    FIELDS AND THEIR ONE-LINK NEIGHBOURS: FROM the bounds of the fibre means on the two boxes,
    for `0 ≤ β₀`, the swap defect at the side `2 ^ (r + 1) * L_c` is
    `seamDefect - 2 (one-link term of the half box) + (one-link term of the full box)` within
    `2 R_half + R_full`. -/
theorem abs_swapDefect4D_sub_conditioned_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ρh : Link4D (boxHalf4D L_c) → Link4D (boxHalf4D L_c) → ℝ} (hρh : ∀ ℓ ℓ', 1 ≤ ρh ℓ ℓ')
    (hcovh : KernelRatioMeanBound G s aSeq β₀ (boxHalf4D L_c) r ρh)
    {ρf : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hρf : ∀ ℓ ℓ', 1 ≤ ρf ℓ ℓ')
    (hcovf : KernelRatioMeanBound G s aSeq β₀ (boxFull4D L_c) r ρf)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) -
        (seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f -
          2 * oneLinkTerm G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h +
          oneLinkTerm G s aSeq β₀ (boxFull4D L_c) (r + 1) V_f)| ≤
      2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρh ℓ ℓ')) +
        ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, Real.log (ρf ℓ ℓ') := by
  have hsplit := swapDefect4D_eq_seamDefect_add_marginalDefect G hs aSeq hβ₀ L_c (r + 1)
    V_h V_f
  have hm := abs_marginalDefect_add_oneLinkTerms_le G hs aSeq β₀ L_c r hρh hcovh hρf hcovf
    V_h V_f
  have he : swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) -
      (seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f -
        2 * oneLinkTerm G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h +
        oneLinkTerm G s aSeq β₀ (boxFull4D L_c) (r + 1) V_f) =
      marginalDefect G s aSeq β₀ L_c (r + 1) V_h V_f +
        2 * oneLinkTerm G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h -
        oneLinkTerm G s aSeq β₀ (boxFull4D L_c) (r + 1) V_f := by
    rw [hsplit]
    ring
  rw [he]
  exact hm

end

end Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D
