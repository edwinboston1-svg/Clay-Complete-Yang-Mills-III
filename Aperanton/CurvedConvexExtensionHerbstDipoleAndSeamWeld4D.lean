/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
import Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D
import Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

/-!
# Global Majorization of `1 - cos` by `convexCosExt`, Zero-Tail Small-Field Herbst LSI Transfer,
and Pure-UV Curved Tent-Annulus Dipole Collar Discharge
(`CurvedConvexExtensionHerbstDipoleAndSeamWeld4D`, `CCEH1`–`CCEH4`)

Staked prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §14
(`2026-12-06 22:39 EST`, `HEAD = 3541d2f682`).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
This module eliminates the large-field extension-tail (`hlf_ext`), factor-`2` (`hη_half`),
and unproved Herbst (`hherbst`) hypotheses noted in
`SmoothConvexFibreExtensionAndPureUVCollar4D` (`SCFE3`) by proving global majorization
`1 - cos t ≤ convexCosExt r₀ t` across all `t : ℝ` and `r₀ ∈ [0, π / 2]`, and welds
the
resulting prefactor-`1` small-field Herbst LSI transfer to `CSHM2`, `PUCF1a` (`kappaPureUVBE`),
`MLTD4a` (`tentAnnulus_curl_link_l2`), and `SGDC2` across all compact connected simple Lie groups
`(G, L)` and all `β ≥ 0`. Multiscale chart disintegration on `linkHaar4D` remains open.

## Attribution (`W = 0`)

- Trigonometric convexity, Mean Value Theorem monotonicity, Radon–Nikodym `withDensity` lifting of
  Herbst's Log-Sobolev MGF bound, Bakry–Émery Ricci-enhanced curvature floors, and
  Hubbard–Stratonovich quadratic MGF integration carry classical credit `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, no auto-implicit binders, and zero
  linter suppressions.

## What this file proves

1. **`CCEH1` (`convexCosExt_even`, `one_sub_cos_le_convexCosExt`,
   `exp_neg_convexCosExt_le_wilson_and_eq_on_smallField`):**
   - Proves `convexCosExt r₀ (-t) = convexCosExt r₀ t` and proves unconditionally for every
     `0 ≤ r₀ ≤ π / 2` and **every `t : ℝ` (`(-∞, +∞)`)**:
     `0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ convexCosExt r₀ t`.
   - Deduces for every `0 ≤ β` and every multi-plaquette angle tuple `θ : P → Ω → ℝ` that
     `w_ext ω := exp(-β * ∑_p convexCosExt r₀ (θ p ω))` satisfies
     `0 < w_ext ω ≤ w_true ω`
     everywhere (`Z_ext ≤ Z_true`, prefactor `1`, zero large-field tail hypothesis!) with exact
     agreement `w_ext ω = w_true ω` whenever `∀ p, |θ p ω| ≤ r₀`.
2. **`CCEH2` (`probGibbs_smallField_mgf_le_of_majorized_herbst_lsi`):**
   - Lifts any majorized positive continuous convex extension weight `0 < w_ext ≤ w_true`
     (`w_ext = w_true` on `G_sf`) on `(Ω, μ)` via `μ.withDensity` into `CSHM2`
     (`herbst_lsi_subgaussian_mgf_le`) to prove with prefactor `1` across all `t : ℝ`:
     `probGibbsExpect μ w_true (G_sf.indicator fun ω ↦ exp(t * X ω)) ≤
       exp((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2)`.
3. **`CCEH3` (`pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le`):**
   - Welds `CCEH2` + `PUCF1a` (`kappaPureUVBE L a β ≥ killingRatio L / 48 > 0` for `β ≥ 0`)
     +
     `MLTD4a` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`) + `SGDC2`
     (`probGibbsExpect_exp_sq_le_two_of_linear_subGaussian`) to yield both the prefactor-`1`
     linear dipole MGF bound `≤ exp(((c_dip * R⁻⁴) / 2) * t ^ 2)` of
     `SubGaussianDipoleCollarLayer2AHyp` (`SGDC3a`) and the quadratic MGF bound `≤ 2` for all
     `1 ≤ R` and all `β ≥ β_min ≥ 0`.
4. **`CCEH4` (`convexCosExt_gt_pi_div_two_fails_majorization_foil`):**
   - Two-sided foil: at `r₀ = 2 * π / 3 > π / 2` (`cos r₀ = -1 / 2 < 0`),
     `convexCosExt (2 * π / 3) (4 * π) < 0 = 1 - cos (4 * π)`, strictly violating `CCEH1`.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the import lines are changed and this section is added, nothing else. GRADE: `CCEH1` and `CCEH4`
are statements on real numbers; `CCEH2` is a transfer on a general probability space; `CCEH3` is
a weld on a general probability space whose logarithmic Sobolev inequality (`hlsi_ext`), weights
and observable are supplied by the caller. Nothing here is proved for `linkHaar4D`: the
disintegration of the lattice measure into charts is open, so
`SubGaussianDipoleCollarLayer2AHyp` is not established by this file.
-/

set_option autoImplicit false

namespace Aperanton.CurvedConvexExtensionHerbstDipoleAndSeamWeld4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D
open Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D

noncomputable section

/-! ## Section 1 (`CCEH1`): Global Majorization `1 - cos t ≤ convexCosExt r₀ t` on `ℝ` -/

private lemma le_of_hasDerivAt_nonneg_cceh
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (Set.Ioo_subset_Icc_self ht)))
    have hc_nn : 0 ≤ g' c := hnn c (Set.Ioo_subset_Icc_self hc_mem)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc_eq
    nlinarith

private lemma clampedAngle_neg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ) :
    clampedAngle r₀ (-t) = -clampedAngle r₀ t := by
  rcases lt_trichotomy t (-r₀) with hlt | rfl | hgt
  · have h1 : clampedAngle r₀ t = -r₀ := by
      unfold clampedAngle
      rw [min_eq_left (by linarith), max_eq_left hlt.le]
    have h2 : clampedAngle r₀ (-t) = r₀ := by
      unfold clampedAngle
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [h1, h2, neg_neg]
  · unfold clampedAngle
    rw [neg_neg, min_self, max_eq_right (by linarith),
      min_eq_left (by linarith), max_self, neg_neg]
  · rcases le_or_gt t r₀ with hle | hhi
    · have h1 : clampedAngle r₀ t = t := by
        unfold clampedAngle
        rw [min_eq_left hle, max_eq_right hgt.le]
      have h2 : clampedAngle r₀ (-t) = -t := by
        unfold clampedAngle
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [h1, h2]
    · have h1 : clampedAngle r₀ t = r₀ := by
        unfold clampedAngle
        rw [min_eq_right hhi.le, max_eq_right (by linarith)]
      have h2 : clampedAngle r₀ (-t) = -r₀ := by
        unfold clampedAngle
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [h1, h2]

/-- Even symmetry `convexCosExt r₀ (-t) = convexCosExt r₀ t` for `0 ≤ r₀`. -/
theorem convexCosExt_even {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ) :
    convexCosExt r₀ (-t) = convexCosExt r₀ t := by
  unfold convexCosExt
  rw [clampedAngle_neg hr₀ t, Real.cos_neg, Real.sin_neg]
  ring

/-- **`CCEH1a` (`one_sub_cos_le_convexCosExt`):**
    For every `0 ≤ r₀ ≤ π / 2` and **every** `t : ℝ` (`(-∞, +∞)`):
    `0 ≤ 1 - Real.cos t` and `1 - Real.cos t ≤ convexCosExt r₀ t`. -/
theorem one_sub_cos_le_convexCosExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2)
    (t : ℝ) :
    0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ convexCosExt r₀ t := by
  have hnn : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  refine ⟨hnn, ?_⟩
  -- Reduce to `u = |t| ≥ 0` by evenness of `cos` and `convexCosExt`.
  have hev_cos : 1 - Real.cos t = 1 - Real.cos |t| := by rw [Real.cos_abs]
  have hev_ext : convexCosExt r₀ t = convexCosExt r₀ |t| := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, convexCosExt_even hr₀ t]
  rw [hev_cos, hev_ext]
  set u : ℝ := |t|
  have hu_nn : 0 ≤ u := abs_nonneg t
  rcases le_or_gt u r₀ with hsf | htail
  · have heq := (convexCosExt_eq_one_sub_cos_of_abs_le hr₀ (by rwa [abs_of_nonneg hu_nn])).2.2
    linarith
  · have hcl_ge : ∀ x : ℝ, r₀ ≤ x →
        convexCosExt r₀ x =
          (1 - Real.cos r₀) + Real.sin r₀ * (x - r₀) +
            (1 / 2 : ℝ) * Real.cos r₀ * (x - r₀) ^ 2 := fun x hx ↦ by
      unfold convexCosExt clampedAngle
      rw [min_eq_right hx, max_eq_right (by linarith)]
    have hcos_r0_nn : 0 ≤ Real.cos r₀ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
    have hsin_r0_nn : 0 ≤ Real.sin r₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hr₀ (by linarith [Real.pi_pos])
    -- Prove `1 - cos x ≤ convexCosExt r₀ x` on `[r₀, π]` by two MVT steps!
    let Q : ℝ → ℝ := fun x ↦
      ((1 - Real.cos r₀) + Real.sin r₀ * (x - r₀) +
        (1 / 2 : ℝ) * Real.cos r₀ * (x - r₀) ^ 2) - (1 - Real.cos x)
    let Q' : ℝ → ℝ := fun x ↦ Real.sin r₀ + Real.cos r₀ * (x - r₀) - Real.sin x
    let Q'' : ℝ → ℝ := fun x ↦ Real.cos r₀ - Real.cos x
    have hdQ' : ∀ x : ℝ, HasDerivAt Q' (Q'' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun z ↦ Real.sin r₀ + Real.cos r₀ * (z - r₀))
          (Real.cos r₀) x := by
        have hlin := (((hasDerivAt_id x).sub_const r₀).const_mul (Real.cos r₀)).congr_deriv
          (by ring)
        exact ((hasDerivAt_const x (Real.sin r₀)).add hlin).congr_deriv (by ring)
      exact h1.sub (Real.hasDerivAt_sin x)
    have hdQ : ∀ x : ℝ, HasDerivAt Q (Q' x) x := fun x ↦ by
      have hlin : HasDerivAt (fun z ↦ Real.sin r₀ * (z - r₀)) (Real.sin r₀) x :=
        (((hasDerivAt_id x).sub_const r₀).const_mul (Real.sin r₀)).congr_deriv
          (by ring)
      have hquad : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.cos r₀ * (z - r₀) ^ 2)
          (Real.cos r₀ * (x - r₀)) x :=
        ((((hasDerivAt_id x).sub_const r₀).pow 2).const_mul
          ((1 / 2 : ℝ) * Real.cos r₀)).congr_deriv (by dsimp only [id]; ring)
      have h1mc : HasDerivAt (fun z ↦ 1 - Real.cos z) (Real.sin x) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
      exact ((((hasDerivAt_const x (1 - Real.cos r₀)).add hlin).add hquad).sub h1mc).congr_deriv
        (by dsimp only [Q']; ring)
    have hQ_on_Icc : ∀ x : ℝ, r₀ ≤ x → x ≤ Real.pi → 0 ≤ Q x :=
        fun x hrx hxpi ↦ by
      have hQ'0 : Q' r₀ = 0 := by dsimp only [Q']; ring
      have hQ0 : Q r₀ = 0 := by dsimp only [Q]; ring
      have hQ'_nn : ∀ y ∈ Set.Icc r₀ x, 0 ≤ Q' y := fun y hy ↦ by
        have h1 := le_of_hasDerivAt_nonneg_cceh hy.1 (fun z _ ↦ hdQ' z) fun z hz ↦ by
          dsimp only [Q'']
          have hcos_anti := Real.strictAntiOn_cos.antitoneOn
            ⟨hr₀, by linarith [Real.pi_pos]⟩
            ⟨le_trans hr₀ hz.1, le_trans hz.2 (le_trans hy.2 hxpi)⟩ hz.1
          linarith
        linarith [hQ'0]
      have h2 := le_of_hasDerivAt_nonneg_cceh hrx (fun z _ ↦ hdQ z) hQ'_nn
      linarith [hQ0]
    rcases le_or_gt u Real.pi with hupi | hgt_pi
    · have hQu := hQ_on_Icc u htail.le hupi
      rw [hcl_ge u htail.le]
      dsimp only [Q] at hQu
      linarith
    · -- For `u > π`, `convexCosExt r₀ π ≥ 2 ≥ 1 - cos u` and `convexCosExt r₀` grows!
      have hr0_le_pi : r₀ ≤ Real.pi := by linarith [Real.pi_pos]
      have hQpi := hQ_on_Icc Real.pi hr0_le_pi le_rfl
      dsimp only [Q] at hQpi
      rw [Real.cos_pi] at hQpi
      have hpi_ge2 : 2 ≤ convexCosExt r₀ Real.pi := by
        rw [hcl_ge Real.pi hr0_le_pi]
        linarith
      have hmono_u : convexCosExt r₀ Real.pi ≤ convexCosExt r₀ u := by
        rw [hcl_ge Real.pi hr0_le_pi, hcl_ge u htail.le]
        have hd1 : 0 ≤ Real.pi - r₀ := by linarith
        have hd2 : Real.pi - r₀ ≤ u - r₀ := by linarith
        have hlin_le : Real.sin r₀ * (Real.pi - r₀) ≤ Real.sin r₀ * (u - r₀) :=
          mul_le_mul_of_nonneg_left hd2 hsin_r0_nn
        have hsq_le : (Real.pi - r₀) ^ 2 ≤ (u - r₀) ^ 2 :=
          pow_le_pow_left₀ hd1 hd2 2
        have hquad_le : (1 / 2 : ℝ) * Real.cos r₀ * (Real.pi - r₀) ^ 2 ≤
            (1 / 2 : ℝ) * Real.cos r₀ * (u - r₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith
      have h1mc_le2 : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
      linarith

/-- **`CCEH1b` (`exp_neg_convexCosExt_le_wilson_and_eq_on_smallField`):**
    Multi-plaquette global Boltzmann majorization and exact small-field agreement:
    for `0 ≤ r₀ ≤ π / 2`, `0 ≤ β`, and any finite set `P` of angles `θ : P → ℝ`,
    `w_ext := exp(-β * ∑_p convexCosExt r₀ (θ p))` satisfies
    `0 < w_ext ≤ exp(-β * ∑_p (1 - cos(θ p)))` everywhere and exact equality whenever
    `∀ p, |θ p| ≤ r₀`. -/
theorem exp_neg_convexCosExt_le_wilson_and_eq_on_smallField
    {P : Type*} [Fintype P] {r₀ β : ℝ} (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2)
    (hβ : 0 ≤ β) (θ : P → ℝ) :
    let w_ext := Real.exp (-β * ∑ p : P, convexCosExt r₀ (θ p))
    let w_true := Real.exp (-β * ∑ p : P, (1 - Real.cos (θ p)))
    0 < w_ext ∧
    w_ext ≤ w_true ∧
    ((∀ p : P, |θ p| ≤ r₀) → w_ext = w_true) := by
  intro w_ext w_true
  refine ⟨Real.exp_pos _, ?_, fun hsf ↦ ?_⟩
  · refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ p : P, (1 - Real.cos (θ p)) ≤ ∑ p : P, convexCosExt r₀ (θ p) :=
      Finset.sum_le_sum fun p _ ↦ (one_sub_cos_le_convexCosExt hr₀ hhi (θ p)).2
    nlinarith
  · dsimp only [w_ext, w_true]
    congr 2
    exact Finset.sum_congr rfl fun p _ ↦
      (convexCosExt_eq_one_sub_cos_of_abs_le hr₀ (hsf p)).2.2

/-! ## Section 2 (`CCEH2`): Zero-Tail Small-Field Indicator Herbst LSI MGF Transfer -/

/-- **`CCEH2` (`probGibbs_smallField_mgf_le_of_majorized_herbst_lsi`):**
    Transfers Herbst's Log-Sobolev MGF bound (`CSHM2`) on a majorized convex extension weight
    `0 < w_ext ≤ w_true` (`w_ext = w_true` on `G_sf`) directly to `probGibbsExpect μ w_true` on
    `G_sf.indicator (exp(t * X))` **with prefactor `1` and zero large-field tail hypothesis**. -/
theorem probGibbs_smallField_mgf_le_of_majorized_herbst_lsi
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w_true w_ext : Ω → ℝ}
    (hwt_c : Continuous w_true) (hwt_pos : ∀ ω, 0 < w_true ω)
    (hwe_c : Continuous w_ext) (hwe_pos : ∀ ω, 0 < w_ext ω)
    (hmaj : ∀ ω, w_ext ω ≤ w_true ω)
    {G_sf : Set Ω} (hG_sf : MeasurableSet G_sf)
    (hagree : ∀ ω ∈ G_sf, w_ext ω = w_true ω)
    {X : Ω → ℝ} (hX_c : Continuous X)
    {κ_lsi L_lip : ℝ} (hκ : 0 < κ_lsi)
    (hmean_ext : ∫ ω, w_ext ω * X ω ∂μ = 0)
    (hlsi_ext : ∀ s : ℝ,
      let Z_e := probGibbsZ μ w_ext
      s * ((∫ ω, w_ext ω * (X ω * Real.exp (s * X ω)) ∂μ) / Z_e) -
        ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e) *
          Real.log ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 *
        ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e))
    (t : ℝ) :
    probGibbsExpect μ w_true (G_sf.indicator fun ω ↦ Real.exp (t * X ω)) ≤
      Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := by
  have hZt_pos : 0 < probGibbsZ μ w_true := probGibbsZ_pos μ hwt_c hwt_pos
  have hZe_pos : 0 < probGibbsZ μ w_ext := probGibbsZ_pos μ hwe_c hwe_pos
  have hZe_le_Zt : probGibbsZ μ w_ext ≤ probGibbsZ μ w_true :=
    integral_mono
      (hwe_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hwt_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hmaj
  -- Construct the normalized `w_ext` probability measure via `μ.withDensity`.
  set Z_e : ℝ := probGibbsZ μ w_ext
  let ρ : Ω → ENNReal := fun ω ↦ ENNReal.ofReal (w_ext ω / Z_e)
  set ν_ext : Measure Ω := μ.withDensity ρ
  have hρ_meas : Measurable ρ := (hwe_c.measurable.div_const Z_e).ennreal_ofReal
  have hwe_int : Integrable (fun ω ↦ w_ext ω / Z_e) μ :=
    (hwe_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).div_const Z_e
  have hρ_univ : ∫⁻ ω, ρ ω ∂μ = 1 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwe_int
      (Eventually.of_forall fun ω ↦ div_nonneg (hwe_pos ω).le hZe_pos.le),
      MeasureTheory.integral_div]
    change ENNReal.ofReal (Z_e / Z_e) = 1
    rw [div_self hZe_pos.ne', ENNReal.ofReal_one]
  have hprob_ν : IsProbabilityMeasure ν_ext := ⟨by
    dsimp only [ν_ext]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hρ_univ⟩
  have hint_ν_eq : ∀ f : Ω → ℝ,
      (∫ ω, f ω ∂ν_ext) = (∫ ω, w_ext ω * f ω ∂μ) / Z_e := fun f ↦ by
    dsimp only [ν_ext]
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun ω ↦ (ρ ω).toReal • f ω) = fun ω ↦ (w_ext ω * f ω) / Z_e :=
      funext fun ω ↦ by
        dsimp only [ρ]
        rw [ENNReal.toReal_ofReal (div_nonneg (hwe_pos ω).le hZe_pos.le)]
        ring
    rw [hpt, MeasureTheory.integral_div]
  -- Bound `|X|` on compact `Ω` and invoke `CSHM2` (`herbst_lsi_subgaussian_mgf_le`) on `ν_ext`.
  obtain ⟨B_X, hB_X⟩ := isCompact_univ.exists_bound_of_continuousOn hX_c.continuousOn
  have hX_abs : ∀ ω, |X ω| ≤ B_X := fun ω ↦ by
    have h := hB_X ω (Set.mem_univ ω)
    rwa [Real.norm_eq_abs] at h
  have hmean_ν : ∫ ω, X ω ∂ν_ext = 0 := by
    rw [hint_ν_eq X, hmean_ext, zero_div]
  have hherbst_ν : ∫ ω, Real.exp (t * X ω) ∂ν_ext ≤
      Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) :=
    herbst_lsi_subgaussian_mgf_le ν_ext hX_c.aestronglyMeasurable hκ hX_abs hmean_ν
      (fun s ↦ by
        rw [hint_ν_eq (fun ω ↦ X ω * Real.exp (s * X ω)),
          hint_ν_eq (fun ω ↦ Real.exp (s * X ω))]
        exact hlsi_ext s) t
  -- Compare small-field indicator expectation under `w_true` vs `∫ exp(t * X) ∂ν_ext`.
  have hexp_c : Continuous (fun ω ↦ Real.exp (t * X ω)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_c)
  have hint_R : Integrable (fun ω ↦ w_ext ω * Real.exp (t * X ω)) μ :=
    (hwe_c.mul hexp_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_cap : Integrable (fun ω ↦ w_true ω * Real.exp (|t| * max B_X 0)) μ :=
    (hwt_c.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_L : Integrable
      (fun ω ↦ w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω) μ := by
    refine hint_cap.mono'
      (hwt_c.aestronglyMeasurable.mul (hexp_c.measurable.indicator hG_sf).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwt_pos ω)]
    by_cases hω : ω ∈ G_sf
    · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hwt_pos ω).le
      exact (le_abs_self _).trans ((abs_mul t (X ω)).trans_le
        (mul_le_mul_of_nonneg_left ((hX_abs ω).trans (le_max_left B_X 0)) (abs_nonneg t)))
    · rw [Set.indicator_of_notMem hω, abs_zero, mul_zero]
      exact mul_nonneg (hwt_pos ω).le (Real.exp_pos _).le
  have hnum_le :
      (∫ ω, w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω ∂μ) ≤
      ∫ ω, w_ext ω * Real.exp (t * X ω) ∂μ := by
    refine integral_mono hint_L hint_R fun ω ↦ ?_
    by_cases hω : ω ∈ G_sf
    · rw [Set.indicator_of_mem hω, ← hagree ω hω]
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact mul_nonneg (hwe_pos ω).le (Real.exp_pos _).le
  have hnum_nn :
      0 ≤ ∫ ω, w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω ∂μ :=
    integral_nonneg fun ω ↦ by
      change 0 ≤ w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω
      by_cases hω : ω ∈ G_sf
      · rw [Set.indicator_of_mem hω]; exact mul_nonneg (hwt_pos ω).le (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hω, mul_zero]
  unfold probGibbsExpect
  calc (∫ ω, w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω ∂μ) /
          probGibbsZ μ w_true
      ≤ (∫ ω, w_true ω * G_sf.indicator (fun ω' ↦ Real.exp (t * X ω')) ω ∂μ) / Z_e :=
        div_le_div_of_nonneg_left hnum_nn hZe_pos hZe_le_Zt
    _ ≤ (∫ ω, w_ext ω * Real.exp (t * X ω) ∂μ) / Z_e :=
        div_le_div_of_nonneg_right hnum_le hZe_pos.le
    _ = ∫ ω, Real.exp (t * X ω) ∂ν_ext := (hint_ν_eq _).symm
    _ ≤ Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := hherbst_ν

/-! ## Section 3 (`CCEH3`): Pure-UV Curved Tent-Annulus Dipole Linear & Quadratic MGF Weld -/

/-- **`CCEH3` (`pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le`):**
    Welds `CCEH2` + `PUCF1a` (`kappaPureUVBE L a β ≥ kappaPureUVBE L a β_min > 0` for all
    `0 ≤ β_min ≤ β`, including `β_min = 0` via the intrinsic Killing Ricci floor
    `killingRatio L / 48 > 0`!) + `MLTD4a` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`) +
    `SGDC2` (`probGibbsExpect_exp_sq_le_two_of_linear_subGaussian`) to prove **both** the
    prefactor-`1` linear sub-Gaussian dipole MGF bound of `SubGaussianDipoleCollarLayer2AHyp`
    (`SGDC3a`) **and** the quadratic Hubbard–Stratonovich MGF bound `≤ 2`. -/
theorem pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a β_min β C_dW : ℝ} (ha : 0 < a) (hβ_min : 0 ≤ β_min) (hβ : β_min ≤ β)
    (hC : 0 < C_dW) {R : ℕ} (hR : 1 ≤ R)
    (W_tent : SiteZ4 → ℝ) (μ_ax ν_ax : Fin 4)
    (hgrad : ∀ x ∈ boxZ4 (2 * R + 1),
      |bwdDiffZ4 μ_ax W_tent x| ≤ C_dW / (R : ℝ) ^ 5 ∧
      |bwdDiffZ4 ν_ax W_tent x| ≤ C_dW / (R : ℝ) ^ 5)
    {w_true w_ext X : Ω → ℝ}
    (hwt_c : Continuous w_true) (hwt_pos : ∀ ω, 0 < w_true ω)
    (hwe_c : Continuous w_ext) (hwe_pos : ∀ ω, 0 < w_ext ω)
    (hmaj : ∀ ω, w_ext ω ≤ w_true ω)
    {G_sf : Set Ω} (hG_sf : MeasurableSet G_sf)
    (hagree : ∀ ω ∈ G_sf, w_ext ω = w_true ω)
    (hX_c : Continuous X)
    (hmean_ext : ∫ ω, w_ext ω * X ω ∂μ = 0)
    {L_lip : ℝ}
    (hL_sq : L_lip ^ 2 ≤ ∑ x ∈ boxZ4 (2 * R + 1),
      ((-(bwdDiffZ4 μ_ax W_tent x)) ^ 2 + (bwdDiffZ4 ν_ax W_tent x) ^ 2))
    (hlsi_ext : ∀ s : ℝ,
      let Z_e := probGibbsZ μ w_ext
      s * ((∫ ω, w_ext ω * (X ω * Real.exp (s * X ω)) ∂μ) / Z_e) -
        ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e) *
          Real.log ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / kappaPureUVBE L a β)) * s ^ 2 *
        ((∫ ω, w_ext ω * Real.exp (s * X ω) ∂μ) / Z_e)) :
    let c_dip := 4802 * C_dW ^ 2 / kappaPureUVBE L a β_min
    0 < c_dip ∧
    (∀ t : ℝ,
      probGibbsExpect μ w_true (G_sf.indicator fun ω ↦ Real.exp (t * X ω)) ≤
        Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2)) ∧
    probGibbsExpect μ w_true
      (G_sf.indicator fun ω ↦
        Real.exp (((4 * (c_dip * ((R : ℝ)⁻¹) ^ 4))⁻¹) * (X ω) ^ 2)) ≤ 2 := by
  intro c_dip
  obtain ⟨hκ_pos, _, hκ_mono⟩ := kappaPureUVBE_pos_and_mono L ha hβ_min hβ
  have hκ_min_pos : 0 < kappaPureUVBE L a β_min :=
    (kappaPureUVBE_pos_and_mono L ha hβ_min le_rfl).1
  have hcdip_pos : 0 < c_dip := by
    dsimp only [c_dip]
    exact div_pos (by positivity) hκ_min_pos
  have hl2 := (tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4 hR W_tent μ_ax ν_ax hC.le hgrad).2
  have hL_le4 : L_lip ^ 2 ≤ (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4 := hL_sq.trans hl2
  have hlin : ∀ t : ℝ,
      probGibbsExpect μ w_true (G_sf.indicator fun ω ↦ Real.exp (t * X ω)) ≤
        Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := fun t ↦ by
    have h1 := probGibbs_smallField_mgf_le_of_majorized_herbst_lsi μ hwt_c hwt_pos hwe_c hwe_pos
      hmaj hG_sf hagree hX_c hκ_pos hmean_ext hlsi_ext t
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hq1 : L_lip ^ 2 / kappaPureUVBE L a β ≤
        ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L a β :=
      div_le_div_of_nonneg_right hL_le4 hκ_pos.le
    have hq2 : ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L a β ≤
        ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L a β_min :=
      div_le_div_of_nonneg_left (by positivity) hκ_min_pos hκ_mono
    have hq_eq : (1 / 2 : ℝ) * (((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) /
        kappaPureUVBE L a β_min) = (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by
      dsimp only [c_dip]
      field_simp [hκ_min_pos.ne']
    have hnn_t : 0 ≤ t ^ 2 := sq_nonneg t
    have hcoef : (1 / 2 : ℝ) * (L_lip ^ 2 / kappaPureUVBE L a β) ≤
        (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by linarith [hq1, hq2, hq_eq]
    exact mul_le_mul_of_nonneg_right hcoef hnn_t
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hσ_pos : 0 < c_dip * ((R : ℝ)⁻¹) ^ 4 :=
    mul_pos hcdip_pos (pow_pos (inv_pos.mpr hR_pos) 4)
  have hquad := probGibbsExpect_exp_sq_le_two_of_linear_subGaussian hwt_c hwt_pos hG_sf hX_c
    hσ_pos hlin
  exact ⟨hcdip_pos, hlin, hquad⟩

/-! ## Section 4 (`CCEH4`): Sharp `r₀ > π / 2` Negative-Curvature Foil -/

/-- **`CCEH4` (`convexCosExt_gt_pi_div_two_fails_majorization_foil`):**
    Beyond `π / 2` (`r₀ = 2 * π / 3`, `cos(2 * π / 3) = -1 / 2 < 0`), `convexCosExt` bends
    downward at large angles: at `t = 4 * π`,
    `convexCosExt (2 * π / 3) (4 * π) < 0 = 1 - cos(4 * π)`,
    strictly violating `CCEH1a`. -/
theorem convexCosExt_gt_pi_div_two_fails_majorization_foil :
    1 - Real.cos (4 * Real.pi) = 0 ∧
    convexCosExt (2 * Real.pi / 3) (4 * Real.pi) < 1 - Real.cos (4 * Real.pi) := by
  have hcos4pi : Real.cos (4 * Real.pi) = 1 := by
    have h : 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_nat_mul_two_pi]
  have h1mc : 1 - Real.cos (4 * Real.pi) = 0 := by linarith
  refine ⟨h1mc, ?_⟩
  rw [h1mc]
  unfold convexCosExt clampedAngle
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hmin : min (4 * Real.pi) (2 * Real.pi / 3) = 2 * Real.pi / 3 :=
    min_eq_right (by linarith)
  have hmax : max (-(2 * Real.pi / 3)) (2 * Real.pi / 3) = 2 * Real.pi / 3 :=
    max_eq_right (by linarith)
  rw [hmin, hmax]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hcos23]
  have hsin_le1 : Real.sin (2 * Real.pi / 3) ≤ 1 := Real.sin_le_one _
  have hd_eq : 4 * Real.pi - 2 * Real.pi / 3 = 10 * Real.pi / 3 := by ring
  rw [hd_eq]
  have hd_gt10 : (10 : ℝ) < 10 * Real.pi / 3 := by linarith
  have hsin_mul : Real.sin (2 * Real.pi / 3) * (10 * Real.pi / 3) ≤ 10 * Real.pi / 3 := by
    nlinarith
  nlinarith

end

end Aperanton.CurvedConvexExtensionHerbstDipoleAndSeamWeld4D
