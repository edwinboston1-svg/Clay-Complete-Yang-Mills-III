/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentCouplingRadii4D
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Hubbard–Stratonovich Quadratic Sub-Gaussian Concentration, Ambient-Dimension-Free Multi-Component
# Convex Lift, and Exact `R^4 * R^{-4}` Cancellation for Cold-Pair `hoffB`
# (`Aperanton.HubbardStratonovichQuadShellMGF4D`, `HSQM1`–`HSQM4`)

Manual Wave-7 `HEAD`-only investigation of `hoffB` (`ColdPairSpanningCutSetMGFHyp`), resolving the
quadratic-observable box-radius (`r_sf`) and ambient shell-dimension (`D ~ R^3`) bottlenecks on top
of `CCBL4` (`AllSUNConvexCubeEvenBrascampLiebMGF4D`) and `C4`
(`SpanningCutSetMomentCouplingRadii4D`):
1. **Exact Hubbard–Stratonovich Gaussian identity & scalar square MGF (`HSQM1`):**
   Proves `exp (a * y^2) = (√π)⁻¹ * ∫ z : ℝ, exp (-z^2 + (2 * √a * z) * y)` (`0 ≤ a`) via
   translation invariance and `integral_gaussian`, and deduces on any probability space `(Ω, μ)`
   that any measurable `Z` with `K_sf`-indicator sub-Gaussian MGF `≤ exp (σ^2 * s^2)` satisfies
   `∫ ω, K_sf.indicator (exp (a * (Z ω)^2)) ∂μ ≤ 1 / √(1 - 4 * a * σ^2)` whenever `4 * a * σ^2 < 1`,
   with **zero** dependence on the sup-bound `B_Z`.
2. **Independence-free, `D`-free multi-component convex lift (`HSQM2`):**
   Using elementary logarithmic Jensen weights `w_j = L_j^2 / ∑_i L_i^2` (requiring **zero**
   statistical independence among `Z_0, ..., Z_{m-1}`), proves for any `m`-component vector `Z`
   with component sub-Gaussian parameters `L_j^2 / κ` that for `4 * t * (∑_j L_j^2) < κ`,
   `∫ ω, K_sf.indicator (exp (t * ∑_j (Z_j ω)^2)) ∂μ ≤ 1 / √(1 - 4 * t * (∑_j L_j^2) / κ)`.
3. **Zero-extension convex-cube quadratic-response MGF weld (`HSQM3`):**
   Welds `(zero_extension_cube_mgf_discharges_single_shell_hoffB ...).1` (`CCBL4`) directly with
   `HSQM2`: on `[-r_sf, r_sf]^D` (`D` completely arbitrary!) under `κ`-strong midpoint convexity of
   `W`, any observable `Φ` dominated on `K_sf` by `C_0 + ∑_{j < m} (H_j - μ_{K, j})^2` for
   `L_j`-Lipschitz origin-response maps `h_j` has `K_sf`-indicator MGF bounded by
   `exp (t * C_0) / √(1 - 4 * t * (∑_j L_j^2) / κ)`, completely independent of `r_sf` and `D`.
4. **Exact 4D `R^4 * R^{-4} = 1` cancellation for `ColdPairSpanningCutSetMGFHyp` (`HSQM4`):**
   Specializes `HSQM2` to `ymExpect4D` on `spanningCutSetGoodEvent4D`: when `|annulusCondCentred|`
   is bounded on `G_span` by `c_off * R^{-4} + ∑_{j < m} (Z_j U)^2` with harmonic decay
   `∑_j L_j^2 ≤ C_harm * R^{-4}` and stiffness `κ = c_0 * β`, `(R^4) * (R^{-4}) = 1` cancels
   identically at **every** radius `R ≥ 1`, bounding the exponential moment by
   `2 * exp ((c_R * C_ann₀)⁻¹ * c_off)` for all `β ≥ 16 * (c_R * C_ann₀)⁻¹ * C_harm / c_0`.

`W = 0` on Hubbard–Stratonovich Gaussian integration, Fubini's theorem, and discrete convexity.

## What this file proves

- `HSQM1` (`hubbard_stratonovich_exp_sq_eq`, `indicator_subgaussian_sq_mgf_le`):
  Exact Hubbard–Stratonovich identity and sup-bound-free scalar sub-Gaussian square MGF bound
  `≤ 1 / √(1 - 4 * a * σ^2)`.
- `HSQM2` (`discrete_exp_weighted_sum_le`, `multiComp_indicator_subgaussian_sq_mgf_le`):
  Logarithmic proof of discrete exponential convexity and independence-free `m`-component quadratic
  sub-Gaussian MGF bound.
- `HSQM3` (`cubeChart_quadratic_response_mgf_le`):
  Ambient-dimension-free (`D`-free, `r_sf`-free) quadratic-response MGF weld over strongly
  midpoint-convex `[-r_sf, r_sf]^D` charts.
- `HSQM4` (`coldPair_mgf_of_quadratic_harmonic_response`):
  Exact `R^4 * R^{-4} = 1` cancellation on 4D `ymExpect4D` over `spanningCutSetGoodEvent4D` at all
  radii `R ≥ 1` above `β_star = max 1 (16 * (F.c_R * C_ann₀)⁻¹ * C_harm / c_0)`.

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `cubeChart_quadratic_response_mgf_le` and `coldPair_mgf_of_quadratic_harmonic_response` take the
  chart pull-back / quadratic harmonic domination and `∑_j L_j^2 ≤ C_harm * R^{-4}` bounds as
  explicit hypotheses and do not discharge them unconditionally from bare `wilsonAction4D` here.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

noncomputable section

/-! ## Section 1 (`HSQM1`): Hubbard–Stratonovich Identity & Scalar Sub-Gaussian Square MGF -/

/-- **`HSQM1a` (`hubbard_stratonovich_exp_sq_eq`).**
    For every `0 ≤ a` and `y : ℝ`,
    `exp (a * y^2) = (√π)⁻¹ * ∫ z : ℝ, exp (-z^2 + (2 * √a * z) * y)`. -/
theorem hubbard_stratonovich_exp_sq_eq {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Real.exp (a * y ^ 2) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ z : ℝ, Real.exp (-(z ^ 2) + (2 * Real.sqrt a * z) * y) := by
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hpt : (fun z : ℝ ↦ Real.exp (-(z ^ 2) + (2 * Real.sqrt a * z) * y)) =
      fun z : ℝ ↦ Real.exp (a * y ^ 2) *
        Real.exp (-((1 : ℝ) * (z - Real.sqrt a * y) ^ 2)) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    calc -(z ^ 2) + (2 * Real.sqrt a * z) * y
        = (Real.sqrt a) ^ 2 * y ^ 2 - (z - Real.sqrt a * y) ^ 2 := by ring
      _ = a * y ^ 2 + -((1 : ℝ) * (z - Real.sqrt a * y) ^ 2) := by rw [hsq]; ring
  have htrans : (∫ z : ℝ, Real.exp (-((1 : ℝ) * (z - Real.sqrt a * y) ^ 2))) =
      Real.sqrt Real.pi := by
    have hsub := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun z : ℝ ↦ Real.exp (-(1 : ℝ) * z ^ 2)) (Real.sqrt a * y)
    have heq_f : (fun z : ℝ ↦ Real.exp (-((1 : ℝ) * (z - Real.sqrt a * y) ^ 2))) =
        fun z ↦ Real.exp (-(1 : ℝ) * (z - Real.sqrt a * y) ^ 2) :=
      funext fun _ ↦ by congr 1; ring
    rw [heq_f, hsub, integral_gaussian (1 : ℝ), div_one]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpt, integral_const_mul, htrans]
  field_simp [hpi_ne]

/-- **`HSQM1b` (`indicator_subgaussian_sq_mgf_le`).**
    On any probability space `(Ω, μ)`, if `Z : Ω → ℝ` is measurable, bounded by `B_Z` on
    `K_sf` (`MeasurableSet K_sf`), and satisfies for all `s : ℝ`
    `∫ ω, K_sf.indicator (exp (s * Z ω)) ∂μ ≤ exp (σ^2 * s^2)`,
    then for every `0 ≤ a` with `4 * a * σ^2 < 1`,
    `∫ ω, K_sf.indicator (exp (a * (Z ω)^2)) ∂μ ≤ 1 / √(1 - 4 * a * σ^2)` (with **zero**
    dependence on `B_Z` in the RHS). -/
theorem indicator_subgaussian_sq_mgf_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K_sf : Set Ω} (hK : MeasurableSet K_sf)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    {B_Z : ℝ} (hZ_bd : ∀ ω ∈ K_sf, |Z ω| ≤ B_Z)
    {σ : ℝ}
    (hsubg : ∀ s : ℝ,
      ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (s * Z ω)) ω ∂μ ≤ Real.exp (σ ^ 2 * s ^ 2))
    {a : ℝ} (ha : 0 ≤ a) (hpole : 4 * a * σ ^ 2 < 1) :
    ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (a * (Z ω) ^ 2)) ω ∂μ ≤
      1 / Real.sqrt (1 - 4 * a * σ ^ 2) := by
  let F : Ω → ℝ → ℝ := fun ω z ↦
    Real.exp (-(z ^ 2)) * K_sf.indicator (fun ω' ↦ Real.exp ((2 * Real.sqrt a * z) * Z ω')) ω
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : Ω × ℝ ↦ Real.exp (-(p.2 ^ 2))) :=
      Real.continuous_exp.measurable.comp ((measurable_snd.pow_const 2).neg)
    have h2 : Measurable (fun p : Ω × ℝ ↦
        K_sf.indicator (fun ω' ↦ Real.exp ((2 * Real.sqrt a * p.2) * Z ω')) p.1) := by
      have hexp : Measurable (fun p : Ω × ℝ ↦
          Real.exp ((2 * Real.sqrt a * p.2) * Z p.1)) :=
        Real.continuous_exp.measurable.comp
          (((measurable_const.mul measurable_snd)).mul (hZ_meas.comp measurable_fst))
      have heq_ind : (fun p : Ω × ℝ ↦
          K_sf.indicator (fun ω' ↦ Real.exp ((2 * Real.sqrt a * p.2) * Z ω')) p.1) =
          (K_sf ×ˢ (Set.univ : Set ℝ)).indicator
            (fun p : Ω × ℝ ↦ Real.exp ((2 * Real.sqrt a * p.2) * Z p.1)) := by
        funext ⟨ω, z⟩
        by_cases hω : ω ∈ K_sf <;> simp [hω]
      rw [heq_ind]
      exact hexp.indicator (hK.prod MeasurableSet.univ)
    exact h1.mul h2
  have hdom_int : Integrable
      (fun p : Ω × ℝ ↦ Real.exp (2 * a * B_Z ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))
      (μ.prod (volume : Measure ℝ)) :=
    (integrable_const (Real.exp (2 * a * B_Z ^ 2))).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
  have hF_bound : ∀ p : Ω × ℝ,
      ‖Function.uncurry F p‖ ≤
        Real.exp (2 * a * B_Z ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
    rintro ⟨ω, z⟩
    dsimp only [Function.uncurry, F]
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
        ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hz_sq : (Z ω) ^ 2 ≤ B_Z ^ 2 :=
        sq_le_sq.mpr ((hZ_bd ω hω).trans (le_abs_self _))
      have ha_sq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
      have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcomp : 0 ≤ (z / Real.sqrt 2 - Real.sqrt 2 * Real.sqrt a * Z ω) ^ 2 := sq_nonneg _
      have hexp_alg : (z / Real.sqrt 2 - Real.sqrt 2 * Real.sqrt a * Z ω) ^ 2 =
          (1 / 2 : ℝ) * z ^ 2 - (2 * Real.sqrt a * z) * Z ω + 2 * a * (Z ω) ^ 2 := by
        calc (z / Real.sqrt 2 - Real.sqrt 2 * Real.sqrt a * Z ω) ^ 2
            = z ^ 2 / (Real.sqrt 2) ^ 2 -
                2 * (z / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt a * Z ω) +
                (Real.sqrt 2) ^ 2 * (Real.sqrt a) ^ 2 * (Z ω) ^ 2 := by ring
          _ = (1 / 2 : ℝ) * z ^ 2 - (2 * Real.sqrt a * z) * Z ω + 2 * a * (Z ω) ^ 2 := by
                have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
                rw [h2_sq, ha_sq]
                field_simp [hs2]
      have haz : 2 * a * (Z ω) ^ 2 ≤ 2 * a * B_Z ^ 2 :=
        mul_le_mul_of_nonneg_left hz_sq (by positivity)
      linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero, norm_zero]
      exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hF_int : Integrable (Function.uncurry F) (μ.prod (volume : Measure ℝ)) :=
    hdom_int.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall hF_bound)
  have hpt_hs : ∀ ω : Ω,
      K_sf.indicator (fun ω' ↦ Real.exp (a * (Z ω') ^ 2)) ω =
        (Real.sqrt Real.pi)⁻¹ * ∫ z : ℝ, F ω z := fun ω ↦ by
    by_cases hω : ω ∈ K_sf
    · simp only [F, Set.indicator_of_mem hω, ← Real.exp_add]
      exact hubbard_stratonovich_exp_sq_eq ha (Z ω)
    · simp [F, Set.indicator_of_notMem hω]
  have hlhs_eq : (∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (a * (Z ω') ^ 2)) ω ∂μ) =
      (Real.sqrt Real.pi)⁻¹ * ∫ z : ℝ, ∫ ω, F ω z ∂μ := by
    simp_rw [hpt_hs, integral_const_mul]
    rw [MeasureTheory.integral_integral_swap hF_int]
  rw [hlhs_eq]
  have hc_pos : 0 < 1 - 4 * a * σ ^ 2 := by linarith
  have hz_le : ∀ z : ℝ, (∫ ω, F ω z ∂μ) ≤ Real.exp (-(1 - 4 * a * σ ^ 2) * z ^ 2) := fun z ↦ by
    dsimp only [F]
    rw [integral_const_mul]
    have hs := hsubg (2 * Real.sqrt a * z)
    have hmul := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-(z ^ 2))).le
    have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have halg : Real.exp (-(z ^ 2)) * Real.exp (σ ^ 2 * (2 * Real.sqrt a * z) ^ 2) =
        Real.exp (-(1 - 4 * a * σ ^ 2) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      calc -(z ^ 2) + σ ^ 2 * (2 * Real.sqrt a * z) ^ 2
          = -(z ^ 2) + 4 * (Real.sqrt a) ^ 2 * σ ^ 2 * z ^ 2 := by ring
        _ = -(1 - 4 * a * σ ^ 2) * z ^ 2 := by rw [hsq]; ring
    rwa [halg] at hmul
  have hint_lhs_z : Integrable (fun z : ℝ ↦ ∫ ω, F ω z ∂μ) (volume : Measure ℝ) :=
    hF_int.integral_prod_right
  have hint_rhs_z : Integrable
      (fun z : ℝ ↦ Real.exp (-(1 - 4 * a * σ ^ 2) * z ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq hc_pos
  have hint_mono := integral_mono hint_lhs_z hint_rhs_z hz_le
  rw [integral_gaussian (1 - 4 * a * σ ^ 2)] at hint_mono
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hpi_pos.le)
  have hrhs_eq : (Real.sqrt Real.pi)⁻¹ * Real.sqrt (Real.pi / (1 - 4 * a * σ ^ 2)) =
      1 / Real.sqrt (1 - 4 * a * σ ^ 2) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
  rwa [hrhs_eq] at h1

/-! ## Section 2 (`HSQM2`): Independence-Free Multi-Component Convex Lift -/

/-- **`HSQM2a` (`discrete_exp_weighted_sum_le`).**
    Elementary logarithmic proof of discrete exponential convexity: for `0 < m`, `w : Fin m → ℝ`
    (`∀ j, 0 ≤ w j`, `∑ j, w j = 1`), and any `u : Fin m → ℝ`,
    `exp (∑ j, w j * u j) ≤ ∑ j, w j * exp (u j)`. -/
theorem discrete_exp_weighted_sum_le {m : ℕ} (_hm : 0 < m)
    {w u : Fin m → ℝ} (hw_nn : ∀ j : Fin m, 0 ≤ w j) (hw_sum : ∑ j : Fin m, w j = 1) :
    Real.exp (∑ j : Fin m, w j * u j) ≤ ∑ j : Fin m, w j * Real.exp (u j) := by
  set S : ℝ := ∑ j : Fin m, w j * Real.exp (u j)
  have hS_pos : 0 < S := by
    by_contra hle
    have h0 : ∀ j : Fin m, w j * Real.exp (u j) = 0 := fun j ↦ by
      have hall_nn : ∀ i ∈ Finset.univ, 0 ≤ w i * Real.exp (u i) :=
        fun i _ ↦ mul_nonneg (hw_nn i) (Real.exp_pos _).le
      have hsum_le : S ≤ 0 := not_lt.mp hle
      have hsum_nn : 0 ≤ S := Finset.sum_nonneg hall_nn
      exact (Finset.sum_eq_zero_iff_of_nonneg hall_nn).mp (le_antisymm hsum_le hsum_nn) j
        (Finset.mem_univ j)
    have hw0 : ∀ j : Fin m, w j = 0 := fun j ↦
      (mul_eq_zero.mp (h0 j)).resolve_right (Real.exp_pos (u j)).ne'
    have h1 : (∑ j : Fin m, w j) = 0 := Finset.sum_eq_zero fun j _ ↦ hw0 j
    linarith [hw_sum]
  have hterm : ∀ j : Fin m,
      w j * (1 + u j - Real.log S) ≤ w j * (Real.exp (u j) / S) := fun j ↦ by
    have h1 := Real.add_one_le_exp (u j - Real.log S)
    rw [Real.exp_sub, Real.exp_log hS_pos] at h1
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn j)
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hlhs : (∑ j : Fin m, w j * (1 + u j - Real.log S)) =
      1 + (∑ j : Fin m, w j * u j) - Real.log S := by
    calc (∑ j : Fin m, w j * (1 + u j - Real.log S))
        = ∑ j : Fin m, (w j + w j * u j - w j * Real.log S) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin m, w j) + (∑ j : Fin m, w j * u j) -
            (∑ j : Fin m, w j) * Real.log S := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ = 1 + (∑ j : Fin m, w j * u j) - Real.log S := by rw [hw_sum]; ring
  have hrhs : (∑ j : Fin m, w j * (Real.exp (u j) / S)) = 1 := by
    have hdiv : (∑ j : Fin m, w j * (Real.exp (u j) / S)) = S / S := by
      dsimp only [S]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
    rw [hdiv, div_self hS_pos.ne']
  rw [hlhs, hrhs] at hsum
  have hlog : (∑ j : Fin m, w j * u j) ≤ Real.log S := by linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hS_pos)

/-- **`HSQM2b` (`multiComp_indicator_subgaussian_sq_mgf_le`).**
    **Independence-Free Multi-Component Quadratic Sub-Gaussian MGF:**
    For `0 < m`, measurable `Z : Fin m → Ω → ℝ` bounded on `K_sf`, `L : Fin m → ℝ` (`0 < L j`), and
    `0 < κ`, if each `Z j` satisfies
    `∫ ω, K_sf.indicator (exp (s * Z j ω)) ∂μ ≤ exp ((L j)^2 * s^2 / κ)` for all `s : ℝ`, then for
    every `0 ≤ t` with `4 * t * (∑ j : Fin m, (L j)^2) < κ`,
    `∫ ω, K_sf.indicator (exp (t * ∑ j, (Z j ω)^2)) ∂μ ≤ 1 / √(1 - 4 * t * (∑ j, (L j)^2) / κ)`. -/
theorem multiComp_indicator_subgaussian_sq_mgf_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K_sf : Set Ω} (hK : MeasurableSet K_sf)
    {m : ℕ} (hm : 0 < m)
    {Z : Fin m → Ω → ℝ} (hZ_meas : ∀ j : Fin m, Measurable (Z j))
    {B_Z : ℝ} (hZ_bd : ∀ (j : Fin m) (ω : Ω), ω ∈ K_sf → |Z j ω| ≤ B_Z)
    {L : Fin m → ℝ} (hL_pos : ∀ j : Fin m, 0 < L j)
    {κ : ℝ} (hκ : 0 < κ)
    (hsubg : ∀ (j : Fin m) (s : ℝ),
      ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (s * Z j ω')) ω ∂μ ≤
        Real.exp ((L j) ^ 2 * s ^ 2 / κ))
    {t : ℝ} (ht : 0 ≤ t) (hpole : 4 * t * (∑ j : Fin m, (L j) ^ 2) < κ) :
    ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω ∂μ ≤
      1 / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / κ) := by
  set S_L : ℝ := ∑ j : Fin m, (L j) ^ 2
  have j₀ : Fin m := ⟨0, hm⟩
  have hSL_pos : 0 < S_L := lt_of_lt_of_le (sq_pos_of_pos (hL_pos j₀))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ j₀))
  let w : Fin m → ℝ := fun j ↦ (L j) ^ 2 / S_L
  have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j ↦ div_nonneg (sq_nonneg _) hSL_pos.le
  have hw_sum : ∑ j : Fin m, w j = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, div_self hSL_pos.ne']
  have hpt : ∀ ω : Ω,
      K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω ≤
        ∑ j : Fin m, w j *
          K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω := by
    intro ω
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      have halg : t * (∑ j : Fin m, (Z j ω) ^ 2) =
          ∑ j : Fin m, w j * ((t * S_L / (L j) ^ 2) * (Z j ω) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hLj0 : L j ≠ 0 := (hL_pos j).ne'
        dsimp only [w]
        field_simp [hSL_pos.ne', hLj0]
      rw [halg]
      exact discrete_exp_weighted_sum_le hm hw_nn hw_sum
    · simp [Set.indicator_of_notMem hω]
  have hint_lhs : Integrable
      (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω) μ := by
    have hmeas : Measurable
        (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ
          fun j _ ↦ (hZ_meas j).pow_const 2))).indicator hK
    refine (integrable_const (Real.exp (t * (m : ℝ) * B_Z ^ 2))).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hsum_le : (∑ j : Fin m, (Z j ω) ^ 2) ≤ (m : ℝ) * B_Z ^ 2 := by
        calc (∑ j : Fin m, (Z j ω) ^ 2)
            ≤ ∑ _j : Fin m, B_Z ^ 2 := Finset.sum_le_sum fun j _ ↦
              sq_le_sq.mpr ((hZ_bd j ω hω).trans (le_abs_self _))
          _ = (m : ℝ) * B_Z ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      calc t * (∑ j : Fin m, (Z j ω) ^ 2)
          ≤ t * ((m : ℝ) * B_Z ^ 2) := mul_le_mul_of_nonneg_left hsum_le ht
        _ = t * (m : ℝ) * B_Z ^ 2 := by ring
    · simp only [Set.indicator_of_notMem hω, norm_zero]
      exact (Real.exp_pos _).le
  have hint_j : ∀ j : Fin m, Integrable
      (fun ω : Ω ↦
        K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω) μ := by
    intro j
    have haj : 0 ≤ t * S_L / (L j) ^ 2 := div_nonneg (mul_nonneg ht hSL_pos.le) (sq_nonneg _)
    have hmeas : Measurable (fun ω : Ω ↦
        K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hZ_meas j).pow_const 2))).indicator hK
    refine (integrable_const (Real.exp ((t * S_L / (L j) ^ 2) * B_Z ^ 2))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((hZ_bd j ω hω).trans (le_abs_self _))) haj)
    · simp only [Set.indicator_of_notMem hω, norm_zero]
      exact (Real.exp_pos _).le
  have hint_rhs : Integrable (fun ω : Ω ↦ ∑ j : Fin m, w j *
      K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_j j).const_mul (w j)
  have hm_int := integral_mono hint_lhs hint_rhs hpt
  rw [integral_finsetSum Finset.univ (fun j _ ↦ (hint_j j).const_mul (w j))] at hm_int
  have hj_bound : ∀ j : Fin m,
      ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω ∂μ ≤
        1 / Real.sqrt (1 - 4 * t * S_L / κ) := fun j ↦ by
    set σ_j : ℝ := L j / Real.sqrt κ
    have hσ_sq : σ_j ^ 2 = (L j) ^ 2 / κ := by
      dsimp only [σ_j]; rw [div_pow, Real.sq_sqrt hκ.le]
    have ha_j : 0 ≤ t * S_L / (L j) ^ 2 := div_nonneg (mul_nonneg ht hSL_pos.le) (sq_nonneg _)
    have hprod_j : 4 * (t * S_L / (L j) ^ 2) * σ_j ^ 2 = 4 * t * S_L / κ := by
      rw [hσ_sq]
      have hLj0 : L j ≠ 0 := (hL_pos j).ne'
      field_simp [hLj0, hκ.ne']
    have hpole_j : 4 * (t * S_L / (L j) ^ 2) * σ_j ^ 2 < 1 := by
      rw [hprod_j, div_lt_one hκ]
      exact hpole
    have hsubg_j : ∀ s : ℝ,
        ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (s * Z j ω')) ω ∂μ ≤ Real.exp (σ_j ^ 2 * s ^ 2) := by
      intro s
      rw [hσ_sq, div_mul_eq_mul_div]
      exact hsubg j s
    have hres := indicator_subgaussian_sq_mgf_le μ hK (hZ_meas j) (hZ_bd j) hsubg_j ha_j hpole_j
    rwa [hprod_j] at hres
  have hsum_le : (∑ j : Fin m, ∫ ω, w j *
      K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω ∂μ) ≤
      1 / Real.sqrt (1 - 4 * t * S_L / κ) := by
    calc (∑ j : Fin m, ∫ ω, w j *
            K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω ∂μ)
        = ∑ j : Fin m, w j * ∫ ω,
            K_sf.indicator (fun ω' ↦ Real.exp ((t * S_L / (L j) ^ 2) * (Z j ω') ^ 2)) ω ∂μ :=
          Finset.sum_congr rfl fun j _ ↦ integral_const_mul (w j) _
      _ ≤ ∑ j : Fin m, w j * (1 / Real.sqrt (1 - 4 * t * S_L / κ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj_bound j) (hw_nn j)
      _ = (∑ j : Fin m, w j) * (1 / Real.sqrt (1 - 4 * t * S_L / κ)) := (Finset.sum_mul ..).symm
      _ = 1 / Real.sqrt (1 - 4 * t * S_L / κ) := by rw [hw_sum, one_mul]
  exact hm_int.trans hsum_le

/-! ## Section 3 (`HSQM3`): Zero-Extension Convex-Cube Quadratic-Response MGF Weld -/

/-- **`HSQM3` (`cubeChart_quadratic_response_mgf_le`).**
    Welds `CCBL4` (`zero_extension_cube_mgf_discharges_single_shell_hoffB`) with `HSQM2`:
    on `[-r_sf, r_sf]^D` (`D` completely arbitrary!) with `κ`-strongly midpoint-convex `W` and
    `m` `L_j`-Lipschitz origin-response maps `h j`, any measurable `Φ` bounded on `K_sf` by
    `C_0 + ∑_j (H j ω - μ_K j)^2` satisfies
    `∫ ω, K_sf.indicator (exp (t * |Φ ω|)) ∂μ_full ≤
      exp (t * C_0) / √(1 - 4 * t * (∑_j L_j^2) / κ)`,
    with **zero** dependence on `D`, `r_sf`, or `B_H`. -/
theorem cubeChart_quadratic_response_mgf_le
    (D : ℕ) {r_sf κ : ℝ} (hr_sf : 0 < r_sf) (hκ : 0 < κ)
    {W : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    {m : ℕ} (hm : 0 < m)
    {h : Fin m → (Fin D → ℝ) → ℝ} (hh_cont : ∀ j : Fin m, Continuous (h j))
    {L : Fin m → ℝ} (hL_pos : ∀ j : Fin m, 0 < L j)
    (hh_lip : ∀ (j : Fin m) (x y : Fin D → ℝ),
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |h j x - h j y| ≤ L j * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ_full : Measure Ω) [IsProbabilityMeasure μ_full]
    {K_sf : Set Ω} (hK : MeasurableSet K_sf)
    {p_K : ℝ} (hp0 : 0 ≤ p_K) (hp1 : p_K ≤ 1)
    {H : Fin m → Ω → ℝ} (hH_meas : ∀ j : Fin m, Measurable (H j))
    {B_H : ℝ} (hH_bd : ∀ (j : Fin m) (ω : Ω), ω ∈ K_sf →
      |H j ω - cubeBoltzmannExpect D (-r_sf) r_sf W (h j)| ≤ B_H)
    (hchart : ∀ (j : Fin m) (s : ℝ),
      ∫ ω, K_sf.indicator
          (fun ω' ↦ Real.exp (s * (H j ω' - cubeBoltzmannExpect D (-r_sf) r_sf W (h j)))) ω
          ∂μ_full =
        p_K * cubeBoltzmannExpect D (-r_sf) r_sf W
          (fun x ↦ Real.exp (s * (h j x - cubeBoltzmannExpect D (-r_sf) r_sf W (h j)))))
    {Φ : Ω → ℝ} (hΦ_meas : Measurable Φ) {B_Φ C_0 : ℝ}
    (hΦ_bd : ∀ ω ∈ K_sf, |Φ ω| ≤ B_Φ)
    (hΦ_quad : ∀ ω ∈ K_sf,
      |Φ ω| ≤ C_0 + ∑ j : Fin m, (H j ω - cubeBoltzmannExpect D (-r_sf) r_sf W (h j)) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (hpole : 4 * t * (∑ j : Fin m, (L j) ^ 2) < κ) :
    ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (t * |Φ ω'|)) ω ∂μ_full ≤
      Real.exp (t * C_0) / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / κ) := by
  let Z : Fin m → Ω → ℝ := fun j ω ↦ H j ω - cubeBoltzmannExpect D (-r_sf) r_sf W (h j)
  have hZ_meas : ∀ j : Fin m, Measurable (Z j) := fun j ↦ (hH_meas j).sub measurable_const
  have hsubg : ∀ (j : Fin m) (s : ℝ),
      ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (s * Z j ω')) ω ∂μ_full ≤
        Real.exp ((L j) ^ 2 * s ^ 2 / κ) := fun j s ↦
    (zero_extension_cube_mgf_discharges_single_shell_hoffB.{_, 0} D hr_sf hκ hW_cont (hh_cont j)
      hW_sc (hh_lip j)).1 μ_full K_sf hp0 hp1 (hchart j) s
  have hquad_mgf := multiComp_indicator_subgaussian_sq_mgf_le μ_full hK hm hZ_meas hH_bd
    hL_pos hκ hsubg ht hpole
  have hpt : ∀ ω : Ω,
      K_sf.indicator (fun ω' ↦ Real.exp (t * |Φ ω'|)) ω ≤
        Real.exp (t * C_0) *
          K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω := fun ω ↦ by
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have hq := mul_le_mul_of_nonneg_left (hΦ_quad ω hω) ht
        linarith)
    · simp [Set.indicator_of_notMem hω]
  have hint_lhs : Integrable
      (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * |Φ ω'|)) ω) μ_full := by
    have hm_lhs : Measurable
        (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * |Φ ω'|)) ω) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hΦ_meas.abs)).indicator hK
    refine (integrable_const (Real.exp (t * max 0 B_Φ))).mono' hm_lhs.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((hΦ_bd ω hω).trans (le_max_right 0 B_Φ)) ht)
    · simp only [Set.indicator_of_notMem hω, norm_zero]
      exact (Real.exp_pos _).le
  have hint_rhs_inner : Integrable
      (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω)
      μ_full := by
    have hm_r : Measurable
        (fun ω : Ω ↦ K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ
          fun j _ ↦ (hZ_meas j).pow_const 2))).indicator hK
    refine (integrable_const (Real.exp (t * (m : ℝ) * B_H ^ 2))).mono' hm_r.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ K_sf
    · simp only [Set.indicator_of_mem hω]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hs_le : (∑ j : Fin m, (Z j ω) ^ 2) ≤ (m : ℝ) * B_H ^ 2 := by
        calc (∑ j : Fin m, (Z j ω) ^ 2)
            ≤ ∑ _j : Fin m, B_H ^ 2 := Finset.sum_le_sum fun j _ ↦
              sq_le_sq.mpr ((hH_bd j ω hω).trans (le_abs_self _))
          _ = (m : ℝ) * B_H ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      calc t * (∑ j : Fin m, (Z j ω) ^ 2)
          ≤ t * ((m : ℝ) * B_H ^ 2) := mul_le_mul_of_nonneg_left hs_le ht
        _ = t * (m : ℝ) * B_H ^ 2 := by ring
    · simp only [Set.indicator_of_notMem hω, norm_zero]
      exact (Real.exp_pos _).le
  have hm_int := integral_mono hint_lhs (hint_rhs_inner.const_mul (Real.exp (t * C_0))) hpt
  rw [integral_const_mul] at hm_int
  calc ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (t * |Φ ω'|)) ω ∂μ_full
      ≤ Real.exp (t * C_0) *
          ∫ ω, K_sf.indicator (fun ω' ↦ Real.exp (t * ∑ j : Fin m, (Z j ω') ^ 2)) ω ∂μ_full :=
        hm_int
    _ ≤ Real.exp (t * C_0) * (1 / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / κ)) :=
        mul_le_mul_of_nonneg_left hquad_mgf (Real.exp_pos _).le
    _ = Real.exp (t * C_0) / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / κ) :=
        mul_one_div _ _

/-! ## Section 4 (`HSQM4`): Exact 4D `R^4 * R^{-4} = 1` Cancellation on `ymExpect4D` -/

/-- **`HSQM4` (`coldPair_mgf_of_quadratic_harmonic_response`).**
    On 4D `ymExpect4D G F.wilsonPlaq β (cube4 M)`, whenever `|annulusCondCentred ... U|` is
    dominated on `G_span = spanningCutSetGoodEvent4D F ε₀ M R` (`1 ≤ R`) by
    `c_off * (R⁻¹)^4 + ∑_{j < m} (Z j U)^2` with component `G_span`-sub-Gaussian parameters
    `(L j)^2 / (c_0 * β)` and 4D harmonic sum `∑_j (L j)^2 ≤ C_harm * (R⁻¹)^4`, `(R^4) * (R⁻¹)^4`
    cancels identically at **every** radius `R ≥ 1`, giving for all
    `β ≥ max 1 (16 * (F.c_R * C_ann₀)⁻¹ * C_harm / (3 * c_0))`:
    `ymExpect4D ... (G_span.indicator (exp (((F.c_R * C_ann₀)⁻¹ * R^4) * |annulusCondCentred|)))
      ≤ 2 * exp ((F.c_R * C_ann₀)⁻¹ * c_off)`. -/
theorem coldPair_mgf_of_quadratic_harmonic_response
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ)
    {C_ann₀ c_0 c_off C_harm : ℝ}
    (hC₀ : 0 < C_ann₀) (hc₀ : 0 < c_0) (_hCh : 0 ≤ C_harm)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {β : ℝ} (hβ_lo : max 1 (16 * (F.c_R * C_ann₀)⁻¹ * C_harm / (3 * c_0)) ≤ β)
    (hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F ε₀ M R))
    {m : ℕ} (hm : 0 < m)
    {Z : Fin m → (Link4D (cube4 M) → G) → ℝ} (hZ_cont : ∀ j : Fin m, Continuous (Z j))
    {L : Fin m → ℝ} (hL_pos : ∀ j : Fin m, 0 < L j)
    (hL_harm : ∑ j : Fin m, (L j) ^ 2 ≤ C_harm * ((R : ℝ)⁻¹) ^ 4)
    (hZ_subg : ∀ (j : Fin m) (s : ℝ),
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
          (fun U ↦ Real.exp (s * Z j U))) ≤
        Real.exp ((L j) ^ 2 * s ^ 2 / (c_0 * β)))
    (hdom : ∀ U ∈ spanningCutSetGoodEvent4D F ε₀ M R,
      |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
        c_off * ((R : ℝ)⁻¹) ^ 4 + ∑ j : Fin m, (Z j U) ^ 2) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
      ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      2 * Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hβ_lo)
  have hκ_pos : 0 < c_0 * β := mul_pos hc₀ hβ_pos
  have hcR_pos : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR)
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos hR_pos 4
  have hR_cancel : (R : ℝ) ^ 4 * ((R : ℝ)⁻¹) ^ 4 = 1 := by
    rw [inv_pow, mul_inv_cancel₀ hR4_pos.ne']
  set t : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have ht_nn : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hcR_pos.le) hR4_pos.le
  let w_ym : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    wilsonBoltzmann4D F.wilsonPlaq β U / wilsonPartition4D G F.wilsonPlaq β (cube4 M)
  have hZpart_pos : 0 < wilsonPartition4D G F.wilsonPlaq β (cube4 M) :=
    wilsonPartition4D_pos G F.continuous_wilsonPlaq β (cube4 M)
  let μ_ym : Measure (Link4D (cube4 M) → G) :=
    (linkHaar4D G (cube4 M)).withDensity (fun U ↦ ENNReal.ofReal (w_ym U))
  have hw_cont : Continuous w_ym :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β).div_const _
  have hw_nn : ∀ U, 0 ≤ w_ym U := fun U ↦ div_nonneg (Real.exp_pos _).le hZpart_pos.le
  have hμ_prob : IsProbabilityMeasure μ_ym := by
    refine ⟨?_⟩
    dsimp only [μ_ym]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hw_nn)]
    have hint1 : (∫ U, w_ym U ∂(linkHaar4D G (cube4 M))) = 1 := by
      dsimp only [w_ym]
      rw [integral_div]
      exact div_self hZpart_pos.ne'
    rw [hint1, ENNReal.ofReal_one]
  have hym_eq : ∀ (g : (Link4D (cube4 M) → G) → ℝ),
      Measurable g → (∃ B_g, ∀ U, |g U| ≤ B_g) →
      (∫ U, g U ∂μ_ym) = ymExpect4D G F.wilsonPlaq β (cube4 M) g := by
    intro g _ _
    dsimp only [μ_ym]
    rw [integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    unfold ymExpect4D
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn U), smul_eq_mul]
    dsimp only [w_ym]
    ring
  obtain ⟨B_Z, hBZ⟩ : ∃ B_Z : ℝ, ∀ (j : Fin m) (U : Link4D (cube4 M) → G), |Z j U| ≤ B_Z := by
    have hcont_sup : Continuous (fun U : Link4D (cube4 M) → G ↦ ∑ j : Fin m, |Z j U|) :=
      continuous_finsetSum Finset.univ fun j _ ↦ (hZ_cont j).abs
    obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_sup.continuousOn
    refine ⟨B₀, fun j U ↦ ?_⟩
    have h1 : |Z j U| ≤ ∑ i : Fin m, |Z i U| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Z i U)) (Finset.mem_univ j)
    have h2 := hB₀ U (Set.mem_univ U)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)] at h2
    exact h1.trans h2
  have hsubg_μ : ∀ (j : Fin m) (s : ℝ),
      ∫ U, (spanningCutSetGoodEvent4D F ε₀ M R).indicator
          (fun U' ↦ Real.exp (s * Z j U')) U ∂μ_ym ≤
        Real.exp ((L j) ^ 2 * s ^ 2 / (c_0 * β)) := by
    intro j s
    have hm_ind : Measurable ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
        (fun U' ↦ Real.exp (s * Z j U'))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hZ_cont j).measurable)).indicator
        hG_meas
    have hbd_ind : ∃ B_g, ∀ U, |(spanningCutSetGoodEvent4D F ε₀ M R).indicator
        (fun U' ↦ Real.exp (s * Z j U')) U| ≤ B_g := by
      refine ⟨Real.exp (|s| * max 0 B_Z), fun U ↦ ?_⟩
      by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ M R
      · simp only [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc s * Z j U ≤ |s * Z j U| := le_abs_self _
          _ = |s| * |Z j U| := abs_mul s (Z j U)
          _ ≤ |s| * max 0 B_Z := mul_le_mul_of_nonneg_left
              ((hBZ j U).trans (le_max_right 0 B_Z)) (abs_nonneg s)
      · simp only [Set.indicator_of_notMem hU, abs_zero]
        exact (Real.exp_pos _).le
    rw [hym_eq _ hm_ind hbd_ind]
    exact hZ_subg j s
  have hpole_34 : 4 * t * (∑ j : Fin m, (L j) ^ 2) ≤ (3 / 4 : ℝ) * (c_0 * β) := by
    have hβ_ch : 16 * (F.c_R * C_ann₀)⁻¹ * C_harm / (3 * c_0) ≤ β :=
      (le_max_right _ _).trans hβ_lo
    have h3c0 : 0 < 3 * c_0 := by positivity
    have h16 : 16 * (F.c_R * C_ann₀)⁻¹ * C_harm ≤ β * (3 * c_0) :=
      (div_le_iff₀ h3c0).mp hβ_ch
    calc 4 * t * (∑ j : Fin m, (L j) ^ 2)
        ≤ 4 * t * (C_harm * ((R : ℝ)⁻¹) ^ 4) :=
          mul_le_mul_of_nonneg_left hL_harm (mul_nonneg (by norm_num) ht_nn)
      _ = 4 * (F.c_R * C_ann₀)⁻¹ * C_harm * ((R : ℝ) ^ 4 * ((R : ℝ)⁻¹) ^ 4) := by
          dsimp only [t]; ring
      _ = 4 * (F.c_R * C_ann₀)⁻¹ * C_harm := by rw [hR_cancel, mul_one]
      _ ≤ (3 / 4 : ℝ) * (c_0 * β) := by linarith
  have hpole_lt : 4 * t * (∑ j : Fin m, (L j) ^ 2) < c_0 * β := by linarith
  have hmc := multiComp_indicator_subgaussian_sq_mgf_le μ_ym hG_meas hm
    (fun j ↦ (hZ_cont j).measurable) (fun j U _ ↦ hBZ j U) hL_pos hκ_pos hsubg_μ ht_nn hpole_lt
  let ann : (Link4D (cube4 M) → G) → ℝ :=
    annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0
  have hann_cont : Continuous ann :=
    continuous_annulusCondCentred G F.continuous_wilsonPlaq β
      (fun z ↦ continuous_plaqCubeCellField F.continuous_wilsonPlaq z) 0
  obtain ⟨B_ann, hB_ann⟩ := isCompact_univ.exists_bound_of_continuousOn hann_cont.continuousOn
  have hm_lhs : Measurable ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
      (fun U ↦ Real.exp (t * |ann U|))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hann_cont.abs.measurable)).indicator
      hG_meas
  have hbd_lhs : ∃ B_g, ∀ U, |(spanningCutSetGoodEvent4D F ε₀ M R).indicator
      (fun U ↦ Real.exp (t * |ann U|)) U| ≤ B_g := by
    refine ⟨Real.exp (t * max 0 B_ann), fun U ↦ ?_⟩
    by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ M R
    · simp only [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
      have h1 := hB_ann U (Set.mem_univ U)
      rw [Real.norm_eq_abs] at h1
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans (le_max_right 0 B_ann)) ht_nn)
    · simp only [Set.indicator_of_notMem hU, abs_zero]
      exact (Real.exp_pos _).le
  rw [← hym_eq _ hm_lhs hbd_lhs]
  have hpt : ∀ U : Link4D (cube4 M) → G,
      (spanningCutSetGoodEvent4D F ε₀ M R).indicator (fun U' ↦ Real.exp (t * |ann U'|)) U ≤
        Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) *
          (spanningCutSetGoodEvent4D F ε₀ M R).indicator
            (fun U' ↦ Real.exp (t * ∑ j : Fin m, (Z j U') ^ 2)) U := fun U ↦ by
    by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ M R
    · simp only [Set.indicator_of_mem hU, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd := mul_le_mul_of_nonneg_left (hdom U hU) ht_nn
      have htc : t * (c_off * ((R : ℝ)⁻¹) ^ 4) = (F.c_R * C_ann₀)⁻¹ * c_off := by
        calc t * (c_off * ((R : ℝ)⁻¹) ^ 4)
            = (F.c_R * C_ann₀)⁻¹ * c_off * ((R : ℝ) ^ 4 * ((R : ℝ)⁻¹) ^ 4) := by
              dsimp only [t]; ring
          _ = (F.c_R * C_ann₀)⁻¹ * c_off := by rw [hR_cancel, mul_one]
      linarith
    · simp [Set.indicator_of_notMem hU]
  obtain ⟨B_g1, hBg1⟩ := hbd_lhs
  have hint_1 : Integrable ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
      (fun U ↦ Real.exp (t * |ann U|))) μ_ym :=
    (integrable_const B_g1).mono' hm_lhs.aestronglyMeasurable
      (Eventually.of_forall fun U ↦ by rw [Real.norm_eq_abs]; exact hBg1 U)
  have hm_rhs : Measurable ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
      (fun U' ↦ Real.exp (t * ∑ j : Fin m, (Z j U') ^ 2))) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ
        fun j _ ↦ ((hZ_cont j).measurable).pow_const 2))).indicator hG_meas
  have hint_2 : Integrable ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
      (fun U' ↦ Real.exp (t * ∑ j : Fin m, (Z j U') ^ 2))) μ_ym := by
    refine (integrable_const (Real.exp (t * (m : ℝ) * (max 0 B_Z) ^ 2))).mono'
      hm_rhs.aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ M R
    · simp only [Set.indicator_of_mem hU]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hs : (∑ j : Fin m, (Z j U) ^ 2) ≤ (m : ℝ) * (max 0 B_Z) ^ 2 := by
        calc (∑ j : Fin m, (Z j U) ^ 2)
            ≤ ∑ _j : Fin m, (max 0 B_Z) ^ 2 := Finset.sum_le_sum fun j _ ↦
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (le_max_left 0 B_Z)]
                exact (hBZ j U).trans (le_max_right 0 B_Z))
          _ = (m : ℝ) * (max 0 B_Z) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc t * (∑ j : Fin m, (Z j U) ^ 2)
          ≤ t * ((m : ℝ) * (max 0 B_Z) ^ 2) := mul_le_mul_of_nonneg_left hs ht_nn
        _ = t * (m : ℝ) * (max 0 B_Z) ^ 2 := by ring
    · simp only [Set.indicator_of_notMem hU, norm_zero]
      exact (Real.exp_pos _).le
  have hm_int := integral_mono hint_1 (hint_2.const_mul (Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off)))
    hpt
  rw [integral_const_mul] at hm_int
  have hsqrt_ge_half : (1 / 2 : ℝ) ≤
      Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / (c_0 * β)) := by
    have hdiv_34 : 4 * t * (∑ j : Fin m, (L j) ^ 2) / (c_0 * β) ≤ 3 / 4 :=
      (div_le_iff₀ hκ_pos).mpr hpole_34
    have hquarter : (1 / 4 : ℝ) ≤ 1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / (c_0 * β) := by linarith
    have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      have hsq4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [hsq4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← hs4]
    exact Real.sqrt_le_sqrt hquarter
  have hinv_le_two : 1 / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / (c_0 * β)) ≤ 2 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hsqrt_ge_half
    norm_num at h1
    rwa [one_div]
  calc ∫ U, (spanningCutSetGoodEvent4D F ε₀ M R).indicator (fun U' ↦ Real.exp (t * |ann U'|)) U
          ∂μ_ym
      ≤ Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) *
          (1 / Real.sqrt (1 - 4 * t * (∑ j : Fin m, (L j) ^ 2) / (c_0 * β))) :=
        hm_int.trans (mul_le_mul_of_nonneg_left hmc (Real.exp_pos _).le)
    _ ≤ Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) * 2 :=
        mul_le_mul_of_nonneg_left hinv_le_two (Real.exp_pos _).le
    _ = 2 * Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) := mul_comm _ _

end

end Aperanton.HubbardStratonovichQuadShellMGF4D
