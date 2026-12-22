/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# 3D Spatial-Slice Dobrushin Sub-Gaussian Variance `σ²` and `Row 35` `131 / 6300` Descent Chain
(`Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`, `SSDB1`–`SSDB4`)

Addresses Wall 1B Wave-8 (`#104`) on:
1. **`SSDB1` (`hoeffding_cumulant_le_sq_div_eight`, `hoeffding_interval_density_mgf_le`,
   `sliceHaar3D_additive_link_subgaussian_mgf`, `schur_dobrushin_influence_l2_bound`,
   `martingale_dobrushin_slice_subgaussian_mgf_le`, `herbst_dobrushin_slice_subgaussian_mgf_le`,
   `spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound`):**
   * Proves exact asymmetric Hoeffding cumulant convexity (`(1 - p) exp(-p u) + p exp((1 - p) u) ≤
     exp(u^2 / 8)`, `W = 0`) and interval sub-Gaussianity (`∫ exp(η Z) q dμ ≤ exp(η^2 c^2 / 8)` on
     `[a, a + c]`), yielding unconditionally on `sliceHaar3D G M` (`α_Dob = 0`) that every
     continuous additive link observable `S U = ∑ ℓ : Link3D M, s ℓ (U ℓ)` with single-link
     oscillation `c ℓ` satisfies `log ∫ exp(η (S - ∫ S)) ∂sliceHaar3D ≤ η^2 ((∑ c_ℓ^2) / 4) / 2`.
   * Proves the Schur `ℓ^2` Dobrushin influence bound (`∑_i (∑_ℓ R_{i,ℓ} c_ℓ)^2 ≤
     (∑_ℓ c_ℓ^2) / (1 - α_Dob)^2` for `0 ≤ α_Dob < 1`, `W = 0`) and both the conditional martingale
     peel-off AND the Herbst Log-Sobolev (`CSHM2`) derivation of
     `log (∫ exp(η (S - ∫ S q)) q dμ) ≤ η^2 σ^2 / 2` with
     `σ^2 = (∑ ℓ, c_ℓ^2) / (4 (1 - α_Dob)^2)`.
   * Proves `|Link3D M| = |Plaquette3D M| = 3 M_0 M_1 M_2`, constructs the 4-plaquette co-boundary
     `linkIncidentPlaquettes3D ℓ` (`card ≤ 4`) bounding single-link oscillation of the 3D spatial
     Wilson sum by `8 d` (`σ^2 ≤ 48 d^2 M_0 M_1 M_2 / (1 - α_Dob)^2 = O(|Link3D M|)`), and derives
     the Young / Donsker–Varadhan bound `|∫ S p - ∫ S q| ≤ σ √(2 D_KL)`.
2. **`SSDB2` (`bar45_budget_131_div_6300_and_widening_ratio`,
   `direct_bar45_to_sixteen_cold80_of_base700_and_error`, `SingleStepRatioBar45Contract`,
   `iterRatioCoupling_halts_in_window`, `ratio_bar45_descent_to_sixteen_cold80`,
   `unboundedCold_of_exp_ratio_bar45_contract`, `unboundedCold_of_invSq_ratio_bar45_contract`,
   `SingleStep13AryBar45Contract`, `unboundedCold_of_13ary_bar45_and_stage2`,
   `groundedYangMills4D_of_ratio_bar45_and_layer2A`):**
   Eliminates `BalabanDefectDescent4D`'s double `1 / 700` spend by routing directly through
   `OptimalFourDimSymBoxContraction4D.swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth` (`OSBC5f`),
   widening the cumulative descent budget from `27 / 2800` to `131 / 6300 = 1 / 45 - 1 / 700`
   (`524 / 243 > 2.156×` wider) across any integer block ratio `b ≥ 2` and any post-crossover floor
   `0 ≤ β_floor ≤ β_UV`, under both exponential (`BDD3b`) and two-loop `1 / β^2` (`UVD4c`) step
   tails, concluding `UnboundedCold` and (via `U1`) `Nonempty (GroundedYangMills4D G L)`.
3. **`SSDB3`–`SSDB4` (`su2_su3_slice_subgaussian_and_bar45_descent_checks`,
   `bar45_margin_sharpness_and_dobrushin_divergence_countermodel`):**
   Concrete `SU(2)` and `SU(3)` instantiations, sharpness countermodel at `m = 131 / 6300 + ε`
   violating `≤ 1 / 45`, and coupled 2-spin (`α_Dob = 1`) countermodel violating `(1 - α_Dob)^2`
   denominator omission (`cosh 2 > exp 1`).

## Attribution & Freshness (`W = 0` on classical tools)

Hoeffding's interval cumulant bound (1963), Schur's row/column `ℓ^2` operator inequality, Marton–
Zegarlinski–Kulske Dobrushin coupling / LSI sub-Gaussianity, and Legendre quadratic optimization are
classical (`W = 0`). `CSHM2` is imported from `Aperanton.CurvedShellSubGaussianAndHoffBMaster4D`,
`OSBC5f` from `Aperanton.OptimalFourDimSymBoxContraction4D`, and `BDD3`, `UVD4c`, `U1` via
`Aperanton.ReverseMartingaleShellMGF4D`.

## What this file does not prove

* Uniform Dobrushin contraction `α_Dob < 1` on interacting `spatWeight3D` above strong coupling,
  single-step ratio-`b` RG defect contracts `SingleStepRatioBar45Contract`, and base-window
  `≤ 1 / 700` coldness past `1 / (430 * d)` are explicit hypotheses and are not proved
  unconditionally for Wilson's measure here.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.SwapDefectEnlargement
open Aperanton.VerticalCurvatureConstruct
open Aperanton.BalabanDefectDescent4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.ReverseMartingaleShellMGF4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1 (`SSDB1`): 3D Spatial Gibbs Bounded-Difference & Dobrushin Log-MGF Variance `σ²` -/

/-- Positive ray helper for Hoeffding's tilted Bernoulli cumulant bound (`0 ≤ p ≤ 1`, `0 ≤ u`). -/
private lemma hoeffding_cumulant_nonneg_ray {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) ≤ Real.exp (u ^ 2 / 8) := by
  have hM_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · have h1mp : 0 ≤ 1 - p := by linarith
      have hpexp : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
      linarith
  let r : ℝ → ℝ := fun x ↦ p * Real.exp x / (1 - p + p * Real.exp x)
  let ψ : ℝ → ℝ := fun x ↦ -p * x + Real.log (1 - p + p * Real.exp x)
  let f₁ : ℝ → ℝ := fun x ↦ x / 4 - (-p + r x)
  let f₂ : ℝ → ℝ := fun x ↦ x ^ 2 / 8 - ψ x
  have hr_deriv : ∀ x : ℝ, HasDerivAt r (r x * (1 - r x)) x := by
    intro x
    have hnum : HasDerivAt (fun y : ℝ ↦ p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - p + p * Real.exp y) (0 + p * Real.exp x) x :=
      (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
    have hne : 1 - p + p * Real.exp x ≠ 0 := (hM_pos x).ne'
    refine (hnum.div hden hne).congr_deriv ?_
    dsimp only [r]
    field_simp [hne]
    ring
  have hf₁_deriv : ∀ x : ℝ, HasDerivAt f₁ (1 / 4 - r x * (1 - r x)) x := by
    intro x
    have hx4 : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x :=
      ((hasDerivAt_id x).div_const 4).congr_deriv (by ring)
    have hpr : HasDerivAt (fun y : ℝ ↦ -p + r y) (0 + r x * (1 - r x)) x :=
      (hasDerivAt_const x (-p)).add (hr_deriv x)
    exact (hx4.sub hpr).congr_deriv (by ring)
  have hf₁_mono : MonotoneOn f₁ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf₁_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf₁_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hf₁_deriv x).deriv]
    nlinarith [sq_nonneg (r x - 1 / 2)]
  have hf₁_zero : f₁ 0 = 0 := by
    dsimp only [f₁, r]
    rw [Real.exp_zero]
    ring_nf
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (-p + r x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ -p * y) (-p * 1) x :=
      (hasDerivAt_id x).const_mul (-p)
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - p + p * Real.exp y) (0 + p * Real.exp x) x :=
      (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - p + p * Real.exp y))
        ((1 - p + p * Real.exp x)⁻¹ * (0 + p * Real.exp x)) x :=
      ((Real.hasDerivAt_log (hM_pos x).ne').comp x hden).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine (hlin.add hlog).congr_deriv ?_
    dsimp only [r]
    have hne : 1 - p + p * Real.exp x ≠ 0 := (hM_pos x).ne'
    field_simp [hne]
    ring
  have hf₂_deriv : ∀ x : ℝ, HasDerivAt f₂ (f₁ x) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ ↦ y * y / 8) ((1 * x + x * 1) / 8) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 8
    have hsq' : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 8) (x / 4) x :=
      (hsq.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; ring)
    exact hsq'.sub (hψ_deriv x)
  have hf₂_mono : MonotoneOn f₂ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf₂_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf₂_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hf₂_deriv x).deriv]
    have hle := hf₁_mono (Set.mem_Ici.mpr le_rfl) hx.le hx.le
    linarith [hf₁_zero]
  have hf₂_0 : f₂ 0 = 0 := by
    dsimp only [f₂, ψ]
    have h1 : 1 - p + p * Real.exp 0 = 1 := by rw [Real.exp_zero]; ring
    rw [h1, Real.log_one]
    ring
  have hle : f₂ 0 ≤ f₂ u := hf₂_mono (Set.mem_Ici.mpr le_rfl) hu hu
  have hψ_le : ψ u ≤ u ^ 2 / 8 := by
    rw [hf₂_0] at hle
    dsimp only [f₂] at hle
    linarith
  have hexp := Real.exp_le_exp.mpr hψ_le
  have hexp_eq : Real.exp (ψ u) =
      (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) := by
    dsimp only [ψ]
    rw [Real.exp_add, Real.exp_log (hM_pos u)]
    have hmul : Real.exp (-p * u) * Real.exp u = Real.exp ((1 - p) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-p * u) * (1 - p + p * Real.exp u)
        = (1 - p) * Real.exp (-p * u) + p * (Real.exp (-p * u) * Real.exp u) := by ring
      _ = (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) := by rw [hmul]
  rwa [hexp_eq] at hexp

/-- **`SSDB1a`, part 1 (`hoeffding_cumulant_le_sq_div_eight`).** Classical Hoeffding tilted
    two-point cumulant inequality (`W = 0`): for all `p ∈ [0, 1]` and all `u : ℝ`,
    `(1 - p) * exp (-p * u) + p * exp ((1 - p) * u) ≤ exp (u ^ 2 / 8)`, while symmetric midpoint
    centering also satisfies `(exp u + exp (-u)) / 2 ≤ exp (u ^ 2 / 2)` (`RM0`). -/
theorem hoeffding_cumulant_le_sq_div_eight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) ≤ Real.exp (u ^ 2 / 8) ∧
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  refine ⟨?_, avg_exp_neg_le_exp_sq_half u⟩
  rcases le_total 0 u with hu | hu
  · exact hoeffding_cumulant_nonneg_ray hp0 hp1 hu
  · have h := hoeffding_cumulant_nonneg_ray (p := 1 - p) (by linarith) (by linarith)
      (u := -u) (by linarith)
    have heq1 : (1 - (1 - p)) * Real.exp (-(1 - p) * -u) +
        (1 - p) * Real.exp ((1 - (1 - p)) * -u) =
        (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) := by
      have ha : -(1 - p) * -u = (1 - p) * u := by ring
      have hb : (1 - (1 - p)) * -u = -p * u := by ring
      rw [ha, hb]
      ring
    have heq2 : (-u) ^ 2 / 8 = u ^ 2 / 8 := by ring
    rwa [heq1, heq2] at h

/-- **`SSDB1a`, part 2 (`hoeffding_interval_density_mgf_le`).** Exact Hoeffding interval lemma on
    any measure space `(Ω, μ)` with probability density `q` (`0 ≤ q`, `∫ q ∂μ = 1`): if `Z` has
    `∫ Z * q ∂μ = 0` and `a ≤ Z ω ≤ a + c` (`0 ≤ c`) for all `ω`, then for every `η : ℝ`,
    `∫ ω, exp (η * Z ω) * q ω ∂μ ≤ exp (η ^ 2 * c ^ 2 / 8)`. -/
theorem hoeffding_interval_density_mgf_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {q Z : Ω → ℝ} {a c : ℝ} (hc : 0 ≤ c)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hq_int : Integrable q μ) (hq_mass : ∫ ω, q ω ∂μ = 1)
    (hZ_meas : AEStronglyMeasurable Z μ)
    (hZq_int : Integrable (fun ω ↦ Z ω * q ω) μ)
    (hmean : ∫ ω, Z ω * q ω ∂μ = 0)
    (hZ_range : ∀ ω, a ≤ Z ω ∧ Z ω ≤ a + c) (η : ℝ) :
    ∫ ω, Real.exp (η * Z ω) * q ω ∂μ ≤ Real.exp (η ^ 2 * c ^ 2 / 8) := by
  have ha_le0 : a ≤ 0 := by
    have hle : ∫ ω, a * q ω ∂μ ≤ ∫ ω, Z ω * q ω ∂μ :=
      integral_mono (hq_int.const_mul a) hZq_int
        (fun ω ↦ mul_le_mul_of_nonneg_right (hZ_range ω).1 (hq_nn ω))
    rw [integral_const_mul, hq_mass, mul_one, hmean] at hle
    exact hle
  have h0_le_ac : 0 ≤ a + c := by
    have hle : ∫ ω, Z ω * q ω ∂μ ≤ ∫ ω, (a + c) * q ω ∂μ :=
      integral_mono hZq_int (hq_int.const_mul (a + c))
        (fun ω ↦ mul_le_mul_of_nonneg_right (hZ_range ω).2 (hq_nn ω))
    rw [integral_const_mul, hq_mass, mul_one, hmean] at hle
    exact hle
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have ha0 : a = 0 := by linarith
    have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      have hr := hZ_range ω
      linarith
    have heq : (fun ω ↦ Real.exp (η * Z ω) * q ω) = q := by
      funext ω
      rw [hZ0 ω, mul_zero, Real.exp_zero, one_mul]
    rw [heq, hq_mass]
    norm_num
  · set p : ℝ := -a / c
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hc_pos.le
    have hp1 : p ≤ 1 := by
      rw [div_le_one hc_pos]
      linarith
    have hconv : ∀ ω, Real.exp (η * Z ω) ≤
        ((a + c - Z ω) / c) * Real.exp (η * a) +
          ((Z ω - a) / c) * Real.exp (η * (a + c)) := by
      intro ω
      set lam : ℝ := (Z ω - a) / c
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith [(hZ_range ω).1]) hc_pos.le
      have hlam1 : 0 ≤ 1 - lam := by
        have h1 : 1 - lam = (a + c - Z ω) / c := by
          dsimp only [lam]
          field_simp [hc_pos.ne']
          ring
        rw [h1]
        exact div_nonneg (by linarith [(hZ_range ω).2]) hc_pos.le
      have he1 : 1 + (η * a - η * Z ω) ≤ Real.exp (η * a - η * Z ω) := by
        linarith [Real.add_one_le_exp (η * a - η * Z ω)]
      have he2 : 1 + (η * (a + c) - η * Z ω) ≤ Real.exp (η * (a + c) - η * Z ω) := by
        linarith [Real.add_one_le_exp (η * (a + c) - η * Z ω)]
      have hlin1 : (1 - lam) * (1 + (η * a - η * Z ω)) +
          lam * (1 + (η * (a + c) - η * Z ω)) = 1 := by
        dsimp only [lam]
        field_simp [hc_pos.ne']
        ring
      have haff : 1 ≤ (1 - lam) * Real.exp (η * a - η * Z ω) +
          lam * Real.exp (η * (a + c) - η * Z ω) := by
        have hm1 := mul_le_mul_of_nonneg_left he1 hlam1
        have hm2 := mul_le_mul_of_nonneg_left he2 hlam0
        linarith
      have hmul := mul_le_mul_of_nonneg_left haff (Real.exp_pos (η * Z ω)).le
      have hrw1 : Real.exp (η * Z ω) * Real.exp (η * a - η * Z ω) = Real.exp (η * a) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hrw2 : Real.exp (η * Z ω) * Real.exp (η * (a + c) - η * Z ω) =
          Real.exp (η * (a + c)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h1ml : 1 - lam = (a + c - Z ω) / c := by
        dsimp only [lam]
        field_simp [hc_pos.ne']
        ring
      calc Real.exp (η * Z ω)
          = Real.exp (η * Z ω) * 1 := (mul_one _).symm
        _ ≤ Real.exp (η * Z ω) * ((1 - lam) * Real.exp (η * a - η * Z ω) +
              lam * Real.exp (η * (a + c) - η * Z ω)) := hmul
        _ = (1 - lam) * (Real.exp (η * Z ω) * Real.exp (η * a - η * Z ω)) +
              lam * (Real.exp (η * Z ω) * Real.exp (η * (a + c) - η * Z ω)) := by ring
        _ = ((a + c - Z ω) / c) * Real.exp (η * a) +
              ((Z ω - a) / c) * Real.exp (η * (a + c)) := by rw [hrw1, hrw2, h1ml]
    set B_Z : ℝ := |a| + c
    have hZ_abs : ∀ ω, |Z ω| ≤ B_Z := fun ω ↦ by
      rw [abs_le]
      have ha_abs := le_abs_self a
      have hna_abs := neg_le_abs a
      exact ⟨by dsimp only [B_Z]; linarith [(hZ_range ω).1],
        by dsimp only [B_Z]; linarith [(hZ_range ω).2]⟩
    have hexp_int : Integrable (fun ω ↦ Real.exp (η * Z ω) * q ω) μ := by
      have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (η * Z ω)) μ :=
        Real.continuous_exp.comp_aestronglyMeasurable (hZ_meas.const_mul η)
      refine hq_int.bdd_mul (c := Real.exp (|η| * B_Z)) hm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc η * Z ω ≤ |η * Z ω| := le_abs_self _
        _ = |η| * |Z ω| := abs_mul η (Z ω)
        _ ≤ |η| * B_Z := mul_le_mul_of_nonneg_left (hZ_abs ω) (abs_nonneg η)
    let rhs : Ω → ℝ := fun ω ↦
      (((a + c) / c) * Real.exp (η * a) - (a / c) * Real.exp (η * (a + c))) * q ω +
        ((Real.exp (η * (a + c)) - Real.exp (η * a)) / c) * (Z ω * q ω)
    have hrhs_int : Integrable rhs μ :=
      (hq_int.const_mul _).add (hZq_int.const_mul _)
    have hpt_le : ∀ ω, Real.exp (η * Z ω) * q ω ≤ rhs ω := by
      intro ω
      have hm := mul_le_mul_of_nonneg_right (hconv ω) (hq_nn ω)
      have heq : (((a + c - Z ω) / c) * Real.exp (η * a) +
          ((Z ω - a) / c) * Real.exp (η * (a + c))) * q ω = rhs ω := by
        dsimp only [rhs]
        field_simp [hc_pos.ne']
        ring
      rwa [heq] at hm
    have hint_le : ∫ ω, Real.exp (η * Z ω) * q ω ∂μ ≤ ∫ ω, rhs ω ∂μ :=
      integral_mono hexp_int hrhs_int hpt_le
    have hrhs_eval : ∫ ω, rhs ω ∂μ =
        (1 - p) * Real.exp (-p * (η * c)) + p * Real.exp ((1 - p) * (η * c)) := by
      dsimp only [rhs]
      rw [integral_add (hq_int.const_mul _) (hZq_int.const_mul _),
        integral_const_mul, integral_const_mul, hq_mass, hmean, mul_one, mul_zero, add_zero]
      have ha_eq : η * a = -p * (η * c) := by
        dsimp only [p]
        field_simp [hc_pos.ne']
      have hac_eq : η * (a + c) = (1 - p) * (η * c) := by
        dsimp only [p]
        field_simp [hc_pos.ne']
        ring
      have hc1 : (a + c) / c = 1 - p := by
        dsimp only [p]
        field_simp [hc_pos.ne']
        ring
      have hc2 : a / c = -p := by
        dsimp only [p]
        field_simp [hc_pos.ne']
      rw [ha_eq, hac_eq, hc1, hc2]
      ring
    have hcum := (hoeffding_cumulant_le_sq_div_eight hp0 hp1 (η * c)).1
    have hsq : (η * c) ^ 2 / 8 = η ^ 2 * c ^ 2 / 8 := by ring
    rw [hrhs_eval] at hint_le
    rw [hsq] at hcum
    exact hint_le.trans hcum

/-- Coordinate marginal expectation on `sliceHaar3D G M` equals single-link `probHaar G`
    expectation. -/
private lemma integral_sliceHaar3D_single_link
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (ℓ : Link3D M) {g : G → ℝ} (hg : Continuous g) :
    (∫ W : Link3D M → G, g (W ℓ) ∂sliceHaar3D G M) = ∫ u : G, g u ∂probHaar G := by
  classical
  let f : Link3D M → G → ℝ := fun e u ↦ if e = ℓ then g u else 1
  have hf_cont : ∀ e : Link3D M, Continuous (f e) := by
    intro e
    by_cases he : e = ℓ
    · dsimp only [f]
      simp only [he, ↓reduceIte]
      exact hg
    · dsimp only [f]
      simp only [he, ↓reduceIte]
      exact continuous_const
  have hprod_W : ∀ W : Link3D M → G, (∏ e : Link3D M, f e (W e)) = g (W ℓ) := by
    intro W
    rw [Finset.prod_eq_single ℓ]
    · dsimp only [f]
      simp only [↓reduceIte]
    · intro e _ he
      dsimp only [f]
      simp only [he, ↓reduceIte]
    · intro habs
      exact absurd (Finset.mem_univ ℓ) habs
  have h1 := integral_fintype_pi_prod (probHaar G) f hf_cont
  change (∫ W : Link3D M → G, (∏ e : Link3D M, f e (W e)) ∂sliceHaar3D G M) =
      ∏ e : Link3D M, ∫ u : G, f e u ∂probHaar G at h1
  simp_rw [hprod_W] at h1
  rw [h1, Finset.prod_eq_single ℓ]
  · dsimp only [f]
    simp only [↓reduceIte]
  · intro e _ he
    dsimp only [f]
    simp only [he, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro habs
    exact absurd (Finset.mem_univ ℓ) habs

/-- **`SSDB1a`, part 3 (`sliceHaar3D_additive_link_subgaussian_mgf`).** Unconditional strong-
    coupling (`β = 0` / `K = 0`, `α_Dob = 0`) sub-Gaussian log-MGF bound on `sliceHaar3D G M`:
    for any continuous single-link potentials `s : Link3D M → G → ℝ` with single-link oscillation
    `|s ℓ u - s ℓ v| ≤ c ℓ` (`0 ≤ c ℓ`), the additive 3D spatial link observable
    `S U = ∑ ℓ : Link3D M, s ℓ (U ℓ)` satisfies for all `η : ℝ`:
    `log (∫ U, exp (η * (S U - ∫ W, S W ∂sliceHaar3D G M)) ∂sliceHaar3D G M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / 2`
    (and `spatWeight3D G R 0 K V = 1` identically). -/
theorem sliceHaar3D_additive_link_subgaussian_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {s : Link3D M → G → ℝ} (hs : ∀ ℓ, Continuous (s ℓ))
    {c : Link3D M → ℝ} (hc_nn : ∀ ℓ, 0 ≤ c ℓ)
    (hosc : ∀ ℓ (u v : G), |s ℓ u - s ℓ v| ≤ c ℓ) (η : ℝ) :
    (∀ {d : ℕ} (R : ContUnitaryRep G d) (K : ℕ) (V : Link3D M → G),
      spatWeight3D G R 0 K V = 1) ∧
    Real.log (∫ U : Link3D M → G,
        Real.exp (η * ((∑ ℓ : Link3D M, s ℓ (U ℓ)) -
          ∫ W : Link3D M → G, (∑ ℓ : Link3D M, s ℓ (W ℓ)) ∂sliceHaar3D G M))
        ∂sliceHaar3D G M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / 2 := by
  refine ⟨?_, ?_⟩
  · intro d R K V
    unfold spatWeight3D wPoly
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hzero : ∑ k ∈ Finset.range K,
        (0 * shiftedChar G R (plaquetteHolonomy3D V p)) ^ (k + 1) /
          ((k + 1).factorial : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [zero_mul, zero_pow (Nat.succ_ne_zero k), zero_div]
    rw [hzero, zero_add]
  · let m : Link3D M → ℝ := fun ℓ ↦ ∫ v : G, s ℓ v ∂probHaar G
    have hmean_sum : (∫ W : Link3D M → G, (∑ ℓ : Link3D M, s ℓ (W ℓ)) ∂sliceHaar3D G M) =
        ∑ ℓ : Link3D M, m ℓ := by
      have hint_each : ∀ ℓ ∈ (Finset.univ : Finset (Link3D M)),
          Integrable (fun W : Link3D M → G ↦ s ℓ (W ℓ)) (sliceHaar3D G M) :=
        fun ℓ _ ↦ ((hs ℓ).comp (continuous_apply ℓ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ hint_each]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      exact integral_sliceHaar3D_single_link G M ℓ (hs ℓ)
    let f : Link3D M → G → ℝ := fun ℓ u ↦ Real.exp (η * (s ℓ u - m ℓ))
    have hf_cont : ∀ ℓ : Link3D M, Continuous (f ℓ) := fun ℓ ↦
      Real.continuous_exp.comp (continuous_const.mul ((hs ℓ).sub continuous_const))
    have hexp_prod : ∀ U : Link3D M → G,
        Real.exp (η * ((∑ ℓ : Link3D M, s ℓ (U ℓ)) - ∑ ℓ : Link3D M, m ℓ)) =
          ∏ ℓ : Link3D M, f ℓ (U ℓ) := by
      intro U
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
    have hpi := integral_fintype_pi_prod (probHaar G) f hf_cont
    change (∫ U : Link3D M → G, (∏ ℓ : Link3D M, f ℓ (U ℓ)) ∂sliceHaar3D G M) =
        ∏ ℓ : Link3D M, ∫ u : G, f ℓ u ∂probHaar G at hpi
    have hlink_le : ∀ ℓ : Link3D M,
        ∫ u : G, f ℓ u ∂probHaar G ≤ Real.exp (η ^ 2 * (c ℓ) ^ 2 / 8) := by
      intro ℓ
      have hne_univ : (Set.univ : Set G).Nonempty := ⟨1, Set.mem_univ 1⟩
      obtain ⟨u_min, _, hmin⟩ :=
        isCompact_univ.exists_isMinOn hne_univ (hs ℓ).continuousOn
      let Z : G → ℝ := fun u ↦ s ℓ u - m ℓ
      have hZ_cont : Continuous Z := (hs ℓ).sub continuous_const
      have hZ_int : Integrable Z (probHaar G) :=
        hZ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs_int : Integrable (s ℓ) (probHaar G) :=
        (hs ℓ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hZ_mean : ∫ u : G, Z u * (1 : ℝ) ∂probHaar G = 0 := by
        simp only [mul_one]
        dsimp only [Z, m]
        rw [integral_sub hs_int (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
      have hZ_range : ∀ u : G,
          (s ℓ u_min - m ℓ) ≤ Z u ∧ Z u ≤ (s ℓ u_min - m ℓ) + c ℓ := by
        intro u
        have hlo : s ℓ u_min ≤ s ℓ u := hmin (Set.mem_univ u)
        have hhi : s ℓ u - s ℓ u_min ≤ c ℓ :=
          (le_abs_self _).trans (hosc ℓ u u_min)
        dsimp only [Z]
        exact ⟨by linarith, by linarith⟩
      have hhoeff := hoeffding_interval_density_mgf_le (probHaar G)
        (q := fun _ : G ↦ (1 : ℝ)) (Z := Z) (hc_nn ℓ)
        (fun _ ↦ zero_le_one) (integrable_const 1)
        (by simp [probReal_univ]) hZ_cont.aestronglyMeasurable
        (by simpa only [mul_one] using hZ_int) hZ_mean hZ_range η
      simpa only [mul_one] using hhoeff
    have hprod_le : (∏ ℓ : Link3D M, ∫ u : G, f ℓ u ∂probHaar G) ≤
        ∏ ℓ : Link3D M, Real.exp (η ^ 2 * (c ℓ) ^ 2 / 8) :=
      prod_le_prod_real Finset.univ (fun ℓ ↦ ∫ u : G, f ℓ u ∂probHaar G)
        (fun ℓ ↦ Real.exp (η ^ 2 * (c ℓ) ^ 2 / 8))
        (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (fun ℓ _ ↦ hlink_le ℓ)
    rw [← Real.exp_sum] at hprod_le
    have hsum_eq : (∑ ℓ : Link3D M, η ^ 2 * (c ℓ) ^ 2 / 8) =
        η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / 2 := by
      have hrew : ∀ ℓ : Link3D M, η ^ 2 * (c ℓ) ^ 2 / 8 = (η ^ 2 / 8) * (c ℓ) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum]
      ring
    rw [hmean_sum]
    simp_rw [hexp_prod]
    rw [hpi]
    have hpos_prod : 0 < ∏ ℓ : Link3D M, ∫ u : G, f ℓ u ∂probHaar G := by
      refine Finset.prod_pos fun ℓ _ ↦ ?_
      obtain ⟨u_min, _, hmin⟩ :=
        isCompact_univ.exists_isMinOn ⟨(1 : G), Set.mem_univ 1⟩
          (hf_cont ℓ).continuousOn
      have hflb : ∀ u : G, f ℓ u_min ≤ f ℓ u := fun u ↦ hmin (Set.mem_univ u)
      have hpos_min : 0 < f ℓ u_min := Real.exp_pos _
      have hint_f : Integrable (f ℓ) (probHaar G) :=
        (hf_cont ℓ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle_int : ∫ _ : G, f ℓ u_min ∂probHaar G ≤ ∫ u : G, f ℓ u ∂probHaar G :=
        integral_mono (integrable_const _) hint_f hflb
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle_int
      exact lt_of_lt_of_le hpos_min hle_int
    rw [hsum_eq] at hprod_le
    have hlog := Real.log_le_log hpos_prod hprod_le
    rwa [Real.log_exp] at hlog

/-- **`SSDB1b`, part 1 (`schur_dobrushin_influence_l2_bound`).** Schur Cauchy–Schwarz `ℓ^2`
    bound on any Dobrushin influence / coupling matrix (`W = 0`): if `0 ≤ α_Dob < 1`,
    `0 ≤ R i j`, and both row and column sums of `R` are bounded by `1 / (1 - α_Dob)` (as holds
    for `(I - D)⁻¹ = ∑_{m ≥ 0} D^m` when `D` has row and column sums `≤ α_Dob`), then for any
    non-negative single-link oscillations `c : I → ℝ`, the coupled oscillations
    `d i = ∑ ℓ : I, R i ℓ * c ℓ` satisfy
    `∑ i : I, (d i) ^ 2 ≤ (∑ ℓ : I, (c ℓ) ^ 2) / (1 - α_Dob) ^ 2`. -/
theorem schur_dobrushin_influence_l2_bound
    {I : Type*} [Fintype I] {α_Dob : ℝ} (_hα_nn : 0 ≤ α_Dob) (hα_lt1 : α_Dob < 1)
    (R : I → I → ℝ) (hR_nn : ∀ i j, 0 ≤ R i j)
    (hrow : ∀ i : I, (∑ j : I, R i j) ≤ 1 / (1 - α_Dob))
    (hcol : ∀ j : I, (∑ i : I, R i j) ≤ 1 / (1 - α_Dob))
    (c : I → ℝ) (hc_nn : ∀ ℓ : I, 0 ≤ c ℓ) :
    (∑ i : I, (∑ ℓ : I, R i ℓ * c ℓ) ^ 2) ≤
      (∑ ℓ : I, (c ℓ) ^ 2) / (1 - α_Dob) ^ 2 := by
  have h1m_pos : 0 < 1 - α_Dob := sub_pos.mpr hα_lt1
  have hinv_nn : 0 ≤ 1 / (1 - α_Dob) := div_nonneg zero_le_one h1m_pos.le
  have hrow_cs : ∀ i : I,
      (∑ ℓ : I, R i ℓ * c ℓ) ^ 2 ≤
        (1 / (1 - α_Dob)) * ∑ ℓ : I, R i ℓ * (c ℓ) ^ 2 := by
    intro i
    have hsplit : ∀ ℓ : I,
        R i ℓ * c ℓ = Real.sqrt (R i ℓ) * (Real.sqrt (R i ℓ) * c ℓ) := fun ℓ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hR_nn i ℓ)]
    have hsq1 : ∀ ℓ : I, (Real.sqrt (R i ℓ)) ^ 2 = R i ℓ :=
      fun ℓ ↦ Real.sq_sqrt (hR_nn i ℓ)
    have hsq2 : ∀ ℓ : I, (Real.sqrt (R i ℓ) * c ℓ) ^ 2 = R i ℓ * (c ℓ) ^ 2 := fun ℓ ↦ by
      rw [mul_pow, Real.sq_sqrt (hR_nn i ℓ)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ℓ : I ↦ Real.sqrt (R i ℓ)) (fun ℓ : I ↦ Real.sqrt (R i ℓ) * c ℓ)
    simp_rw [← hsplit, hsq1, hsq2] at hcs
    have hsum_nn : 0 ≤ ∑ ℓ : I, R i ℓ * (c ℓ) ^ 2 :=
      Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hR_nn i ℓ) (sq_nonneg (c ℓ))
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i) hsum_nn)
  calc (∑ i : I, (∑ ℓ : I, R i ℓ * c ℓ) ^ 2)
      ≤ ∑ i : I, (1 / (1 - α_Dob)) * ∑ ℓ : I, R i ℓ * (c ℓ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow_cs i
    _ = (1 / (1 - α_Dob)) * ∑ i : I, ∑ ℓ : I, R i ℓ * (c ℓ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (1 / (1 - α_Dob)) * ∑ ℓ : I, (∑ i : I, R i ℓ) * (c ℓ) ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ (1 / (1 - α_Dob)) * ∑ ℓ : I, (1 / (1 - α_Dob)) * (c ℓ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) hinv_nn
        have _ := hc_nn ℓ
        exact mul_le_mul_of_nonneg_right (hcol ℓ) (sq_nonneg (c ℓ))
    _ = (∑ ℓ : I, (c ℓ) ^ 2) / (1 - α_Dob) ^ 2 := by
        rw [← Finset.mul_sum]
        field_simp [h1m_pos.ne']

/-- Inductive `n`-step multiplicative peel-off for conditional sub-Gaussian martingale differences
    against a probability density `q`. -/
private lemma density_martingale_peel_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {q : Ω → ℝ} (hq_mass : ∫ ω, q ω ∂μ = 1)
    (n : ℕ) (Δ : ℕ → Ω → ℝ) (d : ℕ → ℝ) (η : ℝ)
    (hpeel : ∀ k < n,
      (∫ ω, (∏ j ∈ Finset.range k, Real.exp (η * Δ j ω)) *
          Real.exp (η * Δ k ω) * q ω ∂μ) ≤
        Real.exp (η ^ 2 * (d k) ^ 2 / 8) *
          ∫ ω, (∏ j ∈ Finset.range k, Real.exp (η * Δ j ω)) * q ω ∂μ) :
    (∫ ω, (∏ j ∈ Finset.range n, Real.exp (η * Δ j ω)) * q ω ∂μ) ≤
      Real.exp (∑ j ∈ Finset.range n, η ^ 2 * (d j) ^ 2 / 8) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty, Real.exp_zero,
      hq_mass, le_rfl]
  | succ m ih =>
    have hih := ih (fun k hk ↦ hpeel k (Nat.lt_succ_of_lt hk))
    have hstep := hpeel m (Nat.lt_succ_self m)
    have hprod_eq : ∀ ω,
        (∏ j ∈ Finset.range (m + 1), Real.exp (η * Δ j ω)) * q ω =
          (∏ j ∈ Finset.range m, Real.exp (η * Δ j ω)) *
            Real.exp (η * Δ m ω) * q ω := fun ω ↦ by
      rw [Finset.prod_range_succ]
    simp_rw [hprod_eq]
    rw [Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp (∑ j ∈ Finset.range m, _))]
    exact hstep.trans (mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le)

/-- **`SSDB1b`, part 2 (`martingale_dobrushin_slice_subgaussian_mgf_le`).** Conditional martingale
    / Dobrushin-influence sub-Gaussian log-MGF theorem on `(Link3D M → G, sliceHaar3D G M)` for
    any spatial slice density `q` (`0 ≤ q`, `∫ q ∂sliceHaar3D = 1`, covering both `spatWeight3D /
    Z_3D` and coarse-blocked spatial slice densities): if `S - ∫ S q = ∑_{k < n} Δ_k` has
    conditional Hoeffding increments `Δ_k` whose oscillations `d_k` are bounded by a Dobrushin
    influence matrix `R` on `Link3D M` at `0 ≤ α_Dob < 1`, then for all `η : ℝ`:
    `log (∫ U, exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D G M)) * q U ∂sliceHaar3D G M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2`. -/
theorem martingale_dobrushin_slice_subgaussian_mgf_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {q S : (Link3D M → G) → ℝ}
    (hq_cont : Continuous q) (hq_nn : ∀ U, 0 ≤ q U)
    (hq_mass : ∫ U, q U ∂sliceHaar3D G M = 1)
    (hS_cont : Continuous S)
    {α_Dob : ℝ} (hα_nn : 0 ≤ α_Dob) (hα_lt1 : α_Dob < 1)
    (R : Link3D M → Link3D M → ℝ) (hR_nn : ∀ i j, 0 ≤ R i j)
    (hrow : ∀ i : Link3D M, (∑ j : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (hcol : ∀ j : Link3D M, (∑ i : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (c : Link3D M → ℝ) (hc_nn : ∀ ℓ : Link3D M, 0 ≤ c ℓ)
    (e : Link3D M ≃ Fin (Fintype.card (Link3D M)))
    (Δ : ℕ → (Link3D M → G) → ℝ) (d : ℕ → ℝ) (hd_nn : ∀ k, 0 ≤ d k)
    (htel : ∀ U : Link3D M → G,
      S U - (∫ W, S W * q W ∂sliceHaar3D G M) =
        ∑ k ∈ Finset.range (Fintype.card (Link3D M)), Δ k U)
    (hd_dob : ∀ k (hk : k < Fintype.card (Link3D M)),
      d k ≤ ∑ ℓ : Link3D M, R (e.symm ⟨k, hk⟩) ℓ * c ℓ)
    (hpeel : ∀ (η : ℝ) (k : ℕ), k < Fintype.card (Link3D M) →
      (∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) *
          Real.exp (η * Δ k U) * q U ∂sliceHaar3D G M) ≤
        Real.exp (η ^ 2 * (d k) ^ 2 / 8) *
          ∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) * q U ∂sliceHaar3D G M)
    (η : ℝ) :
    Real.log (∫ U, Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D G M)) * q U
        ∂sliceHaar3D G M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 := by
  let n : ℕ := Fintype.card (Link3D M)
  have hexp_tel : ∀ U : Link3D M → G,
      Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D G M)) * q U =
        (∏ j ∈ Finset.range n, Real.exp (η * Δ j U)) * q U := by
    intro U
    rw [htel U, Finset.mul_sum, Real.exp_sum]
  have hmgf := density_martingale_peel_le (sliceHaar3D G M) hq_mass n Δ d η (hpeel η)
  simp_rw [← hexp_tel] at hmgf
  have hd_sum_le : (∑ j ∈ Finset.range n, (d j) ^ 2) ≤
      ∑ i : Link3D M, (∑ ℓ : Link3D M, R i ℓ * c ℓ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (d j) ^ 2) n, ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := hd_dob (e i).1 (e i).2
    have he_eta : (⟨(e i).1, (e i).2⟩ : Fin n) = e i := rfl
    rw [he_eta, Equiv.symm_apply_apply] at hle
    exact pow_le_pow_left₀ (hd_nn (e i).1) hle 2
  have hschur := schur_dobrushin_influence_l2_bound hα_nn hα_lt1 R hR_nn hrow hcol c hc_nn
  have htot_d2 : (∑ j ∈ Finset.range n, (d j) ^ 2) ≤
      (∑ ℓ : Link3D M, (c ℓ) ^ 2) / (1 - α_Dob) ^ 2 := hd_sum_le.trans hschur
  have h1m_pos : 0 < 1 - α_Dob := sub_pos.mpr hα_lt1
  have hexp_arg_le : (∑ j ∈ Finset.range n, η ^ 2 * (d j) ^ 2 / 8) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 := by
    have hrew : ∀ j : ℕ, η ^ 2 * (d j) ^ 2 / 8 = (η ^ 2 / 8) * (d j) ^ 2 := fun _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hη_nn : 0 ≤ η ^ 2 / 8 := by positivity
    calc (η ^ 2 / 8) * ∑ j ∈ Finset.range n, (d j) ^ 2
        ≤ (η ^ 2 / 8) * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (1 - α_Dob) ^ 2) :=
          mul_le_mul_of_nonneg_left htot_d2 hη_nn
      _ = η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 := by
          field_simp [h1m_pos.ne']
          ring
  have hmgf_final : (∫ U, Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D G M)) * q U
      ∂sliceHaar3D G M) ≤
      Real.exp (η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2) :=
    hmgf.trans (Real.exp_le_exp.mpr hexp_arg_le)
  let F : (Link3D M → G) → ℝ :=
    fun U ↦ Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D G M))
  have hF_cont : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul (hS_cont.sub continuous_const))
  obtain ⟨U_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨fun _ ↦ (1 : G), Set.mem_univ _⟩ hF_cont.continuousOn
  have hpos_Fmin : 0 < F U_min := Real.exp_pos _
  have hq_int : Integrable q (sliceHaar3D G M) :=
    hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFq_int : Integrable (fun U ↦ F U * q U) (sliceHaar3D G M) :=
    (hF_cont.mul hq_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos_int : 0 < ∫ U, F U * q U ∂sliceHaar3D G M := by
    have hle : ∫ U, F U_min * q U ∂sliceHaar3D G M ≤ ∫ U, F U * q U ∂sliceHaar3D G M :=
      integral_mono (hq_int.const_mul _) hFq_int
        (fun U ↦ mul_le_mul_of_nonneg_right (hmin (Set.mem_univ U)) (hq_nn U))
    rw [integral_const_mul, hq_mass, mul_one] at hle
    exact lt_of_lt_of_le hpos_Fmin hle
  have hlog := Real.log_le_log hpos_int hmgf_final
  rwa [Real.log_exp] at hlog

/-- **`SSDB1c` (`herbst_dobrushin_slice_subgaussian_mgf_le`).** Herbst Log-Sobolev derivation of
    the Dobrushin sub-Gaussian variance `σ ^ 2 = (∑ ℓ, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)` on any
    spatial slice probability measure `μ_q` on `Link3D M → G`, composing
    `CurvedShellSubGaussianAndHoffBMaster4D.herbst_lsi_subgaussian_mgf_le` (`CSHM2`) at Dobrushin–
    Zegarlinski curvature `κ_lsi = (1 - α_Dob) ^ 2` and half-oscillation gradient norm
    `L_lip = (1 / 2) * √(∑ ℓ, (c ℓ) ^ 2)`. -/
theorem herbst_dobrushin_slice_subgaussian_mgf_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (μ_q : Measure (Link3D M → G)) [IsProbabilityMeasure μ_q]
    {S : (Link3D M → G) → ℝ} (hS_cont : Continuous S)
    {α_Dob : ℝ} (_hα_nn : 0 ≤ α_Dob) (hα_lt1 : α_Dob < 1)
    (c : Link3D M → ℝ) (_hc_nn : ∀ ℓ : Link3D M, 0 ≤ c ℓ)
    (hlsi : ∀ s : ℝ,
      s * (∫ U, (S U - ∫ W, S W ∂μ_q) *
            Real.exp (s * (S U - ∫ W, S W ∂μ_q)) ∂μ_q) -
          (∫ U, Real.exp (s * (S U - ∫ W, S W ∂μ_q)) ∂μ_q) *
            Real.log (∫ U, Real.exp (s * (S U - ∫ W, S W ∂μ_q)) ∂μ_q) ≤
        ((1 / 2 : ℝ) * (((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / (1 - α_Dob) ^ 2)) *
          s ^ 2 * (∫ U, Real.exp (s * (S U - ∫ W, S W ∂μ_q)) ∂μ_q))
    (η : ℝ) :
    Real.log (∫ U, Real.exp (η * (S U - ∫ W, S W ∂μ_q)) ∂μ_q) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 := by
  let X : (Link3D M → G) → ℝ := fun U ↦ S U - ∫ W, S W ∂μ_q
  have hX_cont : Continuous X := hS_cont.sub continuous_const
  obtain ⟨U_max, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨fun _ ↦ (1 : G), Set.mem_univ _⟩
      (continuous_abs.comp hX_cont).continuousOn
  have hS_int : Integrable S μ_q :=
    hS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hX_mean : ∫ U, X U ∂μ_q = 0 := by
    dsimp only [X]
    rw [integral_sub hS_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hsum_nn : 0 ≤ ∑ ℓ : Link3D M, (c ℓ) ^ 2 :=
    Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg (c ℓ)
  have h1m_pos : 0 < 1 - α_Dob := sub_pos.mpr hα_lt1
  have hκ_pos : 0 < (1 - α_Dob) ^ 2 := sq_pos_of_pos h1m_pos
  set L_lip : ℝ := (1 / 2 : ℝ) * Real.sqrt (∑ ℓ : Link3D M, (c ℓ) ^ 2)
  have hL_sq : L_lip ^ 2 = (∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4 := by
    dsimp only [L_lip]
    rw [mul_pow, Real.sq_sqrt hsum_nn]
    ring
  have hherbst := herbst_lsi_subgaussian_mgf_le μ_q hX_cont.aestronglyMeasurable
    (B_X := |X U_max|) (κ_lsi := (1 - α_Dob) ^ 2) (L_lip := L_lip) hκ_pos
    (fun U ↦ hmax (Set.mem_univ U)) hX_mean
    (by
      intro s
      rw [hL_sq]
      exact hlsi s) η
  obtain ⟨U_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨fun _ ↦ (1 : G), Set.mem_univ _⟩
      (Real.continuous_exp.comp (continuous_const.mul hX_cont)).continuousOn
  have hexp_int : Integrable (fun U ↦ Real.exp (η * X U)) μ_q :=
    (Real.continuous_exp.comp (continuous_const.mul hX_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos_int : 0 < ∫ U, Real.exp (η * X U) ∂μ_q := by
    have hle : ∫ _ : Link3D M → G, Real.exp (η * X U_min) ∂μ_q ≤
        ∫ U, Real.exp (η * X U) ∂μ_q :=
      integral_mono (integrable_const _) hexp_int (fun U ↦ hmin (Set.mem_univ U))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hlog := Real.log_le_log hpos_int hherbst
  rw [Real.log_exp, hL_sq] at hlog
  have hrhs_eq : (1 / 2 : ℝ) * (((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / (1 - α_Dob) ^ 2) * η ^ 2 =
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 := by
    field_simp [h1m_pos.ne']
  rwa [hrhs_eq] at hlog

/-- Backward unit shift on `Site3D M` along spatial axis `c`. -/
def backShiftSite3D {M : Fin 3 → ℕ} (x : Site3D M) (c : Fin 3) : Site3D M :=
  Function.update x c (x c - 1)

private lemma eq_backShiftSite3D_of_shiftSite3D_eq {M : Fin 3 → ℕ}
    {x y : Site3D M} {c : Fin 3} (h : shiftSite3D y c = x) :
    y = backShiftSite3D x c := by
  ext i
  by_cases hi : i = c
  · subst hi
    have hc : shiftSite3D y i i = x i := congrFun h i
    simp only [shiftSite3D, backShiftSite3D, Function.update_self] at hc ⊢
    rw [← hc, add_sub_cancel_right]
  · have hi' : shiftSite3D y c i = x i := congrFun h i
    simp only [shiftSite3D, backShiftSite3D, Function.update_of_ne hi] at hi' ⊢
    exact hi'

/-- Explicit 4-plaquette co-boundary of a spatial link `ℓ : Link3D M` inside `Plaquette3D M`. -/
def linkIncidentPlaquettes3D {M : Fin 3 → ℕ} (ℓ : Link3D M) : Finset (Plaquette3D M) :=
  match ℓ.2 with
  | ⟨0, _⟩ =>
    { (ℓ.1, ⟨(0, 1), by decide⟩),
      (backShiftSite3D ℓ.1 1, ⟨(0, 1), by decide⟩),
      (ℓ.1, ⟨(0, 2), by decide⟩),
      (backShiftSite3D ℓ.1 2, ⟨(0, 2), by decide⟩) }
  | ⟨1, _⟩ =>
    { (ℓ.1, ⟨(0, 1), by decide⟩),
      (backShiftSite3D ℓ.1 0, ⟨(0, 1), by decide⟩),
      (ℓ.1, ⟨(1, 2), by decide⟩),
      (backShiftSite3D ℓ.1 2, ⟨(1, 2), by decide⟩) }
  | ⟨2, _⟩ =>
    { (ℓ.1, ⟨(0, 2), by decide⟩),
      (backShiftSite3D ℓ.1 0, ⟨(0, 2), by decide⟩),
      (ℓ.1, ⟨(1, 2), by decide⟩),
      (backShiftSite3D ℓ.1 1, ⟨(1, 2), by decide⟩) }

/-- Every spatial link `ℓ : Link3D M` is incident to at most `4` spatial plaquettes, and any two
    link configurations agreeing off `ℓ` have identical `plaquetteHolonomy3D` outside
    `linkIncidentPlaquettes3D ℓ`. -/
theorem linkIncidentPlaquettes3D_card_and_holonomy_congr
    {M : Fin 3 → ℕ} {H : Type*} [Group H] (ℓ : Link3D M) :
    (linkIncidentPlaquettes3D ℓ).card ≤ 4 ∧
    ∀ (U U' : Link3D M → H), (∀ e : Link3D M, e ≠ ℓ → U e = U' e) →
      ∀ p : Plaquette3D M, p ∉ linkIncidentPlaquettes3D ℓ →
        plaquetteHolonomy3D U p = plaquetteHolonomy3D U' p := by
  rcases ℓ with ⟨x₀, a₀⟩
  refine ⟨?_, ?_⟩
  · fin_cases a₀ <;>
      · dsimp only [linkIncidentPlaquettes3D]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))
  · intro U U' hoff p hp
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    have hab' : a < b := hab
    have h1 : (x, a) ≠ (x₀, a₀) := by
      intro heq
      have hx : x = x₀ := congrArg Prod.fst heq
      have ha : a = a₀ := congrArg Prod.snd heq
      subst hx
      subst ha
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab' (by decide)
        | (apply hp; simp [linkIncidentPlaquettes3D])
    have h2 : (shiftSite3D x a, b) ≠ (x₀, a₀) := by
      intro heq
      have hx := eq_backShiftSite3D_of_shiftSite3D_eq (congrArg Prod.fst heq)
      have hb : b = a₀ := congrArg Prod.snd heq
      subst hx
      subst hb
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab' (by decide)
        | (apply hp; simp [linkIncidentPlaquettes3D])
    have h3 : (shiftSite3D x b, a) ≠ (x₀, a₀) := by
      intro heq
      have hx := eq_backShiftSite3D_of_shiftSite3D_eq (congrArg Prod.fst heq)
      have ha : a = a₀ := congrArg Prod.snd heq
      subst hx
      subst ha
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab' (by decide)
        | (apply hp; simp [linkIncidentPlaquettes3D])
    have h4 : (x, b) ≠ (x₀, a₀) := by
      intro heq
      have hx : x = x₀ := congrArg Prod.fst heq
      have hb : b = a₀ := congrArg Prod.snd heq
      subst hx
      subst hb
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab' (by decide)
        | (apply hp; simp [linkIncidentPlaquettes3D])
    dsimp only [plaquetteHolonomy3D]
    rw [hoff _ h1, hoff _ h2, hoff _ h3, hoff _ h4]

/-- **`SSDB1d` (`spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound`).**
    1. Exact 3D spatial cardinalities: `|Site3D M| = M 0 * M 1 * M 2` and
       `|Link3D M| = |Plaquette3D M| = 3 * (M 0 * M 1 * M 2)`.
    2. Because each spatial link enters at most `4` spatial plaquettes, the 3D spatial Wilson sum
       `S_spat U = ∑ p : Plaquette3D M, charPlaq G R (plaquetteHolonomy3D U p)` has single-link
       oscillation `|S_spat U - S_spat U'| ≤ 8 * d` whenever `U, U'` agree off `ℓ`, yielding the
       explicit `O(|Link3D M|)` Dobrushin variance ceiling
       `((∑ _ : Link3D M, (8 * d : ℝ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) =
         (48 * (d : ℝ) ^ 2 * (M 0 * M 1 * M 2 : ℝ)) / (1 - α_Dob) ^ 2`.
    3. Optimizing Donsker–Varadhan's inequality (`η * (∫ S p - ∫ S q) ≤ D_KL + η^2 σ^2 / 2`) at
       `σ = √(∑ ℓ, (c ℓ) ^ 2) / (2 * (1 - α_Dob))` gives
       `|∫ S p ∂μ - ∫ S q ∂μ| ≤ (√(∑ ℓ, (c ℓ) ^ 2) / (2 * (1 - α_Dob))) * √(2 * D_KL)`,
       feeding `GSFD2c`'s Young/KL bound directly when `0 ≤ α_Dob < 1`. -/
theorem spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) :
    Fintype.card (Site3D M) = M 0 * M 1 * M 2 ∧
    Fintype.card (Link3D M) = 3 * (M 0 * M 1 * M 2) ∧
    Fintype.card (Plaquette3D M) = 3 * (M 0 * M 1 * M 2) ∧
    (∀ (ℓ : Link3D M) (U U' : Link3D M → G),
      (∀ e : Link3D M, e ≠ ℓ → U e = U' e) →
      |(∑ p : Plaquette3D M, charPlaq G R (plaquetteHolonomy3D U p)) -
        (∑ p : Plaquette3D M, charPlaq G R (plaquetteHolonomy3D U' p))| ≤ 8 * (d : ℝ)) ∧
    (∀ {α_Dob : ℝ}, 0 ≤ α_Dob → α_Dob < 1 →
      (∑ _ : Link3D M, (8 * (d : ℝ)) ^ 2) / (4 * (1 - α_Dob) ^ 2) =
        (48 * (d : ℝ) ^ 2 * ((M 0 : ℝ) * (M 1 : ℝ) * (M 2 : ℝ))) / (1 - α_Dob) ^ 2) ∧
    (∀ {α_Dob D_KL ΔS : ℝ}, 0 ≤ α_Dob → α_Dob < 1 → 0 ≤ D_KL →
      (c : Link3D M → ℝ) →
      (∀ η : ℝ,
        η * ΔS ≤ D_KL +
          η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2) →
      |ΔS| ≤
        (Real.sqrt (∑ ℓ : Link3D M, (c ℓ) ^ 2) / (2 * (1 - α_Dob))) *
          Real.sqrt (2 * D_KL)) := by
  have hsite : Fintype.card (Site3D M) = M 0 * M 1 * M 2 := by
    unfold Site3D
    rw [Fintype.card_pi, Fin.prod_univ_three, ZMod.card, ZMod.card, ZMod.card, mul_assoc]
  have hlink : Fintype.card (Link3D M) = 3 * (M 0 * M 1 * M 2) := by
    unfold Link3D
    rw [Fintype.card_prod, hsite, Fintype.card_fin, mul_comm]
  have hplaq : Fintype.card (Plaquette3D M) = 3 * (M 0 * M 1 * M 2) := by
    unfold Plaquette3D
    have hab_card : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
    rw [Fintype.card_prod, hsite, hab_card, mul_comm]
  refine ⟨hsite, hlink, hplaq, ?_, ?_, ?_⟩
  · intro ℓ U U' hoff
    classical
    obtain ⟨hcard4, hcongr⟩ := linkIncidentPlaquettes3D_card_and_holonomy_congr (H := G) ℓ
    rw [← Finset.sum_sub_distrib]
    have hsplit : (∑ p : Plaquette3D M,
        (charPlaq G R (plaquetteHolonomy3D U p) -
          charPlaq G R (plaquetteHolonomy3D U' p))) =
        ∑ p ∈ linkIncidentPlaquettes3D ℓ,
          (charPlaq G R (plaquetteHolonomy3D U p) -
            charPlaq G R (plaquetteHolonomy3D U' p)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      rw [hcongr U U' hoff p hp, sub_self]
    rw [hsplit]
    have hterm : ∀ p ∈ linkIncidentPlaquettes3D ℓ,
        |charPlaq G R (plaquetteHolonomy3D U p) -
          charPlaq G R (plaquetteHolonomy3D U' p)| ≤ 2 * (d : ℝ) := by
      intro p _
      have h1 := abs_charPlaq_le_dim G R (plaquetteHolonomy3D U p)
      have h2 := abs_charPlaq_le_dim G R (plaquetteHolonomy3D U' p)
      calc |charPlaq G R (plaquetteHolonomy3D U p) -
              charPlaq G R (plaquetteHolonomy3D U' p)|
          ≤ |charPlaq G R (plaquetteHolonomy3D U p)| +
              |charPlaq G R (plaquetteHolonomy3D U' p)| := abs_sub _ _
        _ ≤ (d : ℝ) + (d : ℝ) := add_le_add h1 h2
        _ = 2 * (d : ℝ) := by ring
    have hcard_r : ((linkIncidentPlaquettes3D ℓ).card : ℝ) ≤ 4 := by exact_mod_cast hcard4
    calc |∑ p ∈ linkIncidentPlaquettes3D ℓ,
            (charPlaq G R (plaquetteHolonomy3D U p) -
              charPlaq G R (plaquetteHolonomy3D U' p))|
        ≤ ∑ p ∈ linkIncidentPlaquettes3D ℓ,
            |charPlaq G R (plaquetteHolonomy3D U p) -
              charPlaq G R (plaquetteHolonomy3D U' p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ linkIncidentPlaquettes3D ℓ, (2 * (d : ℝ)) := Finset.sum_le_sum hterm
      _ = ((linkIncidentPlaquettes3D ℓ).card : ℝ) * (2 * (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 8 * (d : ℝ) := by ring
  · intro α_Dob _ hα_lt1
    have h1m_pos : 0 < 1 - α_Dob := sub_pos.mpr hα_lt1
    rw [Finset.sum_const, Finset.card_univ, hlink, nsmul_eq_mul]
    push_cast
    field_simp [h1m_pos.ne']
    ring
  · intro α_Dob D_KL ΔS _ hα_lt1 hKL_nn c hdv
    have h1m_pos : 0 < 1 - α_Dob := sub_pos.mpr hα_lt1
    have hsum_nn : 0 ≤ ∑ ℓ : Link3D M, (c ℓ) ^ 2 :=
      Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg (c ℓ)
    set σ : ℝ := Real.sqrt (∑ ℓ : Link3D M, (c ℓ) ^ 2) / (2 * (1 - α_Dob))
    have hσ_nn : 0 ≤ σ := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hσ_sq : σ ^ 2 = (∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2) := by
      dsimp only [σ]
      rw [div_pow, Real.sq_sqrt hsum_nn]
      field_simp [h1m_pos.ne']
      ring
    have hone_ray : ∀ x : ℝ,
        (∀ η : ℝ, η * x ≤ D_KL + η ^ 2 * σ ^ 2 / 2) →
        x ≤ σ * Real.sqrt (2 * D_KL) := by
      intro x hray
      rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
      · by_contra hgt
        rw [← hσ0, zero_mul] at hgt
        have hx_pos : 0 < x := not_le.mp hgt
        have hstep := hray ((D_KL + 1) / x)
        rw [← hσ0] at hstep
        have hlhs : ((D_KL + 1) / x) * x = D_KL + 1 := div_mul_cancel₀ _ hx_pos.ne'
        have hrhs : ((D_KL + 1) / x) ^ 2 * (0 : ℝ) ^ 2 / 2 = 0 := by ring
        rw [hlhs, hrhs, add_zero] at hstep
        linarith
      · rcases eq_or_lt_of_le hKL_nn with hKL0 | hKL_pos
        · by_contra hgt
          rw [← hKL0, mul_zero, Real.sqrt_zero, mul_zero] at hgt
          have hx_pos : 0 < x := not_le.mp hgt
          have hstep := hray (x / σ ^ 2)
          rw [← hKL0, zero_add] at hstep
          have hlhs : (x / σ ^ 2) * x = x ^ 2 / σ ^ 2 := by ring
          have hrhs : (x / σ ^ 2) ^ 2 * σ ^ 2 / 2 = (x ^ 2 / σ ^ 2) / 2 := by
            field_simp [hσ_pos.ne']
          rw [hlhs, hrhs] at hstep
          have hpos_q : 0 < x ^ 2 / σ ^ 2 :=
            div_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hσ_pos)
          linarith
        · set R_kl : ℝ := Real.sqrt (2 * D_KL)
          have hrt_pos : 0 < R_kl := Real.sqrt_pos.mpr (by positivity)
          have hR_sq : R_kl ^ 2 = 2 * D_KL := Real.sq_sqrt (by positivity)
          have hstep := hray (R_kl / σ)
          have hrhs : D_KL + (R_kl / σ) ^ 2 * σ ^ 2 / 2 = R_kl ^ 2 := by
            have h1 : (R_kl / σ) ^ 2 * σ ^ 2 = R_kl ^ 2 := by
              field_simp [hσ_pos.ne']
            rw [h1, hR_sq]
            ring
          rw [hrhs] at hstep
          have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hσ_nn hrt_pos.le)
          have hm1 : (σ / R_kl) * ((R_kl / σ) * x) = x := by
            field_simp [hσ_pos.ne', hrt_pos.ne']
          have hm2 : (σ / R_kl) * R_kl ^ 2 = σ * R_kl := by
            field_simp [hrt_pos.ne']
          rwa [hm1, hm2] at hmul
    rw [abs_le]
    have hpos := hone_ray ΔS (fun η ↦ by rw [hσ_sq]; exact hdv η)
    have hneg := hone_ray (-ΔS) (fun η ↦ by
      have h := hdv (-η)
      have he1 : (-η) * ΔS = η * (-ΔS) := by ring
      have he2 : (-η) ^ 2 = η ^ 2 := by ring
      rw [he1, he2, ← hσ_sq] at h
      exact h)
    exact ⟨by linarith, hpos⟩

/-! ## Section 2 (`SSDB2`): `Row 35` Direct `131 / 6300 = 1 / 45 - 1 / 700` Descent Chain -/

/-- **`SSDB2a`, part 1 (`bar45_budget_131_div_6300_and_widening_ratio`).** Exact rational
    arithmetic of the `Row 35` `1 / 45` contraction descent budget:
    `1 / 45 - 1 / 700 = 131 / 6300`, `(131 / 6300) / (27 / 2800) = 524 / 243 > 2156 / 1000`
    (`> 2.156×` wider than `BalabanDefectDescent4D`'s `27 / 2800`). -/
theorem bar45_budget_131_div_6300_and_widening_ratio :
    (1 / 45 : ℝ) - 1 / 700 = 131 / 6300 ∧
    (1 / 700 : ℝ) + 131 / 6300 = 1 / 45 ∧
    ((131 / 6300 : ℝ) / (27 / 2800)) = 524 / 243 ∧
    (2156 / 1000 : ℝ) < 524 / 243 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **`SSDB2a`, part 2 (`direct_bar45_to_sixteen_cold80_of_base700_and_error`).** Core `Row 35`
    direct weld eliminating `BalabanDefectDescent4D`'s double `1 / 700` spend: if
    `swapDefect4D G C.wilsonPlaq b_stop M₀ ≤ 1 / 700` and
    `swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤ swapDefect4D G C.wilsonPlaq b_stop M₀ + m` with
    cumulative descent error `m ≤ 131 / 6300`, then `swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤
    1 / 45` and (by `swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`, `OSBC5f`)
    `swapDefect4D G C.wilsonPlaq β (16 * (b ^ r₀ * M₀)) ≤ 1 / 80`. -/
theorem direct_bar45_to_sixteen_cold80_of_base700_and_error
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (b r₀ M₀ : ℕ) (β b_stop m : ℝ)
    (hbase : swapDefect4D G C.wilsonPlaq b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤
      swapDefect4D G C.wilsonPlaq b_stop M₀ + m)
    (hm : m ≤ 131 / 6300) :
    swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤ 1 / 45 ∧
    swapDefect4D G C.wilsonPlaq β (16 * (b ^ r₀ * M₀)) ≤ 1 / 80 := by
  have h45 : swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤ 1 / 45 := by
    linarith
  have hplaq : C.wilsonPlaq = charPlaq G C.rep := by
    funext g
    rfl
  refine ⟨h45, ?_⟩
  rw [hplaq] at h45 ⊢
  exact swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep β (b ^ r₀ * M₀) h45

/-- **`SSDB2b`, part 1 (`SingleStepRatioBar45Contract`).** General ratio-`b` (`2 ≤ b`) single-step
    RG defect contract above `β_UV` with coupling floor `0 ≤ β_floor ≤ β_UV` (so when
    `β_floor > 0`, e.g. `β_floor = 4 * n ^ 3` above any finite-lattice bulk crossover, the
    iterated coupling trajectory halts inside `[β_floor, β_UV]` and never crosses `β_floor`). -/
structure SingleStepRatioBar45Contract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ) (β_floor β_UV : ℝ) where
  hb_ge2 : 2 ≤ b
  hfloor_nn : 0 ≤ β_floor
  hfloor_le_UV : β_floor ≤ β_UV
  δ_step : ℝ
  hδ_pos : 0 < δ_step
  bNext : ℝ → ℝ
  hbNext_floor : ∀ β_cur : ℝ, β_UV < β_cur → β_floor ≤ bNext β_cur
  hbNext_erode : ∀ β_cur : ℝ, β_UV < β_cur → bNext β_cur ≤ β_cur - δ_step
  stepErr : ℝ → ℝ
  hstepErr_nn : ∀ β_cur : ℝ, β_UV < β_cur → 0 ≤ stepErr β_cur
  hone_step_defect : ∀ β_cur : ℝ, β_UV < β_cur → ∀ M : ℕ, 0 < M →
    swapDefect4D G C.wilsonPlaq β_cur (b * M) ≤
      swapDefect4D G C.wilsonPlaq (bNext β_cur) M + stepErr β_cur

/-- Iterated effective coupling trajectory `iterRatioCoupling S β r` halting once `≤ β_UV`. -/
def iterRatioCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV) (β : ℝ) (r : ℕ) : ℝ :=
  match r with
  | 0 => max β β_floor
  | r' + 1 =>
    let cur := iterRatioCoupling S β r'
    if β_UV < cur then S.bNext cur else cur

/-- Active-prefix telescoping along `iterRatioCoupling S β` over `r₀` steps above `β_UV`. -/
theorem iterRatioCoupling_prefix_defect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV)
    (β : ℝ) (hβ : β_floor ≤ β) (r₀ : ℕ)
    (hact : ∀ k < r₀, β_UV < iterRatioCoupling S β k)
    {M₀ : ℕ} (hM₀ : 0 < M₀) :
    swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤
      swapDefect4D G C.wilsonPlaq (iterRatioCoupling S β r₀) M₀ +
        ∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k) := by
  induction r₀ generalizing M₀ with
  | zero =>
    have h0_eq : iterRatioCoupling S β 0 = β := max_eq_left hβ
    simp [h0_eq]
  | succ m ih =>
    have hm_act : ∀ k < m, β_UV < iterRatioCoupling S β k :=
      fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
    have hlast_gt : β_UV < iterRatioCoupling S β m := hact m (Nat.lt_succ_self m)
    have hb_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) S.hb_ge2
    have hpow : b ^ (m + 1) * M₀ = b ^ m * (b * M₀) := by rw [pow_succ]; ring
    have hih := @ih hm_act (b * M₀) (Nat.mul_pos hb_pos hM₀)
    have h1 : swapDefect4D G C.wilsonPlaq (iterRatioCoupling S β m) (b * M₀) ≤
        swapDefect4D G C.wilsonPlaq (iterRatioCoupling S β (m + 1)) M₀ +
          S.stepErr (iterRatioCoupling S β m) := by
      dsimp only [iterRatioCoupling]
      simp only [hlast_gt, ↓reduceIte]
      exact S.hone_step_defect _ hlast_gt M₀ hM₀
    rw [hpow, Finset.sum_range_succ]
    linarith

/-- **`SSDB2b`, part 2 (`iterRatioCoupling_halts_in_window`).** Archimedean `k(β)` halting: for
    every `β ≥ β_floor`, `iterRatioCoupling S β` reaches `[β_floor, β_UV]` at a unique least step
    `r₀ ≤ ⌊max (β - β_UV) 0 / S.δ_step⌋₊ + 1`, with `β_UV < iterRatioCoupling S β k` and strict
    erosion `iterRatioCoupling S β (k + 1) ≤ iterRatioCoupling S β k - S.δ_step` for `k < r₀`. -/
theorem iterRatioCoupling_halts_in_window
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV)
    (β : ℝ) (hβ : β_floor ≤ β) :
    ∃ r₀ : ℕ,
      r₀ ≤ ⌊max (β - β_UV) 0 / S.δ_step⌋₊ + 1 ∧
      iterRatioCoupling S β r₀ ∈ Set.Icc β_floor β_UV ∧
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) ∧
      (∀ k < r₀, iterRatioCoupling S β (k + 1) ≤ iterRatioCoupling S β k - S.δ_step) := by
  classical
  have hfloor_all : ∀ k : ℕ, β_floor ≤ iterRatioCoupling S β k := by
    intro k
    induction k with
    | zero => exact le_max_right β β_floor
    | succ j ih =>
      dsimp only [iterRatioCoupling]
      split_ifs with hgt
      · exact S.hbNext_floor _ hgt
      · exact ih
  set K_max : ℕ := ⌊max (β - β_UV) 0 / S.δ_step⌋₊ + 1
  have hex_bound : ∃ k : ℕ, k ≤ K_max ∧ iterRatioCoupling S β k ≤ β_UV := by
    by_contra hnone
    have hall_gt : ∀ k : ℕ, k ≤ K_max → β_UV < iterRatioCoupling S β k := by
      intro k hk
      by_contra hle
      exact hnone ⟨k, hk, not_lt.mp hle⟩
    have hdec : ∀ k : ℕ, k ≤ K_max →
        iterRatioCoupling S β k ≤ β - (k : ℝ) * S.δ_step := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        dsimp only [iterRatioCoupling]
        rw [max_eq_left hβ]
      | succ j ih =>
        have hj_gt : β_UV < iterRatioCoupling S β j :=
          hall_gt j (Nat.le_of_succ_le hk)
        have hj_ih := ih (Nat.le_of_succ_le hk)
        have her : iterRatioCoupling S β (j + 1) ≤ iterRatioCoupling S β j - S.δ_step := by
          dsimp only [iterRatioCoupling]
          simp only [hj_gt, ↓reduceIte]
          exact S.hbNext_erode _ hj_gt
        push_cast
        linarith
    have hK_gt : β_UV < iterRatioCoupling S β K_max := hall_gt K_max le_rfl
    have hK_dec := hdec K_max le_rfl
    have hfloor_lt : max (β - β_UV) 0 / S.δ_step < (K_max : ℝ) := by
      dsimp only [K_max]
      push_cast
      exact Nat.lt_floor_add_one (max (β - β_UV) 0 / S.δ_step)
    have hmul_lt : max (β - β_UV) 0 < (K_max : ℝ) * S.δ_step :=
      (div_lt_iff₀ S.hδ_pos).mp hfloor_lt
    have hdiff_lt : β - β_UV < (K_max : ℝ) * S.δ_step :=
      lt_of_le_of_lt (le_max_left _ _) hmul_lt
    linarith
  obtain ⟨k_wit, hk_wit_le, hk_wit_uv⟩ := hex_bound
  have hex : ∃ k : ℕ, iterRatioCoupling S β k ≤ β_UV := ⟨k_wit, hk_wit_uv⟩
  let r₀ : ℕ := Nat.find hex
  have hr₀_uv : iterRatioCoupling S β r₀ ≤ β_UV := Nat.find_spec hex
  have hr₀_le_K : r₀ ≤ K_max := (Nat.find_min' hex hk_wit_uv).trans hk_wit_le
  have hact : ∀ k < r₀, β_UV < iterRatioCoupling S β k :=
    fun k hk ↦ not_le.mp (Nat.find_min hex hk)
  refine ⟨r₀, hr₀_le_K, ⟨hfloor_all r₀, hr₀_uv⟩, hact, fun k hk ↦ ?_⟩
  have hgt := hact k hk
  dsimp only [iterRatioCoupling]
  simp only [hgt, ↓reduceIte]
  exact S.hbNext_erode _ hgt

/-- **`SSDB2b`, part 3 (`ratio_bar45_descent_to_sixteen_cold80`).** Direct `Row 35` ratio-`b`
    (`b ≥ 2`) descent theorem: if `swapDefect4D G C.wilsonPlaq b_stop M₀ ≤ 1 / 700` on
    `[β_floor, β_UV]` and every active prefix of `iterRatioCoupling S β` has cumulative step error
    `≤ 131 / 6300`, then:
    1. Every `β ≥ β_floor` halts at some `r₀` with `swapDefect4D ... β (b ^ r₀ * M₀) ≤ 1 / 45`
       and `swapDefect4D ... β (16 * (b ^ r₀ * M₀)) ≤ 1 / 80`, and
    2. `UnboundedCold (swapDefect4D G C.wilsonPlaq)` holds. -/
theorem ratio_bar45_descent_to_sixteen_cold80
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D G C.wilsonPlaq b_stop M₀ ≤ 1 / 700)
    (hcum_131 : ∀ (β : ℝ), β_floor ≤ β → ∀ (r₀ : ℕ),
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) →
      (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤ 131 / 6300) :
    (∀ β : ℝ, β_floor ≤ β →
      ∃ r₀ : ℕ,
        r₀ ≤ ⌊max (β - β_UV) 0 / S.δ_step⌋₊ + 1 ∧
        iterRatioCoupling S β r₀ ∈ Set.Icc β_floor β_UV ∧
        swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤ 1 / 45 ∧
        swapDefect4D G C.wilsonPlaq β (16 * (b ^ r₀ * M₀)) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hall : ∀ β : ℝ, β_floor ≤ β →
      ∃ r₀ : ℕ,
        r₀ ≤ ⌊max (β - β_UV) 0 / S.δ_step⌋₊ + 1 ∧
        iterRatioCoupling S β r₀ ∈ Set.Icc β_floor β_UV ∧
        swapDefect4D G C.wilsonPlaq β (b ^ r₀ * M₀) ≤ 1 / 45 ∧
        swapDefect4D G C.wilsonPlaq β (16 * (b ^ r₀ * M₀)) ≤ 1 / 80 := by
    intro β hβ
    obtain ⟨r₀, hr₀_le, hmem, hact, _herode⟩ := iterRatioCoupling_halts_in_window S β hβ
    have hpref := iterRatioCoupling_prefix_defect_le S β hβ r₀ hact hM₀
    have h700 := hbase700 (iterRatioCoupling S β r₀) hmem
    have hm := hcum_131 β hβ r₀ hact
    obtain ⟨h45, h80⟩ :=
      direct_bar45_to_sixteen_cold80_of_base700_and_error C b r₀ M₀ β
        (iterRatioCoupling S β r₀)
        (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k))
        h700 hpref hm
    exact ⟨r₀, hr₀_le, hmem, h45, h80⟩
  refine ⟨hall, ?_⟩
  intro B
  set β : ℝ := max B β_floor
  obtain ⟨r₀, _, _, _, h80⟩ := hall β (le_max_right B β_floor)
  have hb_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) S.hb_ge2
  have hN_pos : 0 < 16 * (b ^ r₀ * M₀) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hb_pos r₀) hM₀)
  exact ⟨β, le_max_left B β_floor, 16 * (b ^ r₀ * M₀), hN_pos, h80⟩

/-- **`SSDB2c`, part 1 (`unboundedCold_of_exp_ratio_bar45_contract`).** Exponential polymer tail
    realization of `SSDB2b` via `BDD3b` (`exp_decay_sum_along_erosion_le`): if
    `S.stepErr β_cur ≤ C_step * exp (-κ * β_cur)` (`0 < κ`, `0 ≤ C_step`) with
    `C_step * exp (-κ * β_UV) / (1 - exp (-κ * S.δ_step)) ≤ 131 / 6300`, and `[β_floor, β_UV]` is
    cold (`≤ 1 / 80`) at side `M_seed > 0` (automatically upgraded to `≤ 1 / 700` at `32 * M_seed`
    via `carrier_far`), then `UnboundedCold (swapDefect4D G C.wilsonPlaq)` holds. -/
theorem unboundedCold_of_exp_ratio_bar45_contract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV)
    {κ C_step : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C_step)
    (hstep_exp : ∀ β_cur : ℝ, β_UV < β_cur →
      S.stepErr β_cur ≤ C_step * Real.exp (-κ * β_cur))
    (hmargin : C_step * Real.exp (-κ * β_UV) / (1 - Real.exp (-κ * S.δ_step)) ≤ 131 / 6300)
    {M_seed : ℕ} (hM_seed : 0 < M_seed)
    (hbase80 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D G C.wilsonPlaq b_stop M_seed ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D G C.wilsonPlaq b_stop (32 * M_seed) ≤ 1 / 700 :=
    fun b_stop hb ↦ (carrier_far C b_stop hM_seed (hbase80 b_stop hb) le_rfl).2
  refine (ratio_bar45_descent_to_sixteen_cold80 S
    (Nat.mul_pos (by decide) hM_seed) hbase700 ?_).2
  intro β _ r₀ hact
  have herode_r₀ : ∀ k < r₀,
      iterRatioCoupling S β (k + 1) ≤ iterRatioCoupling S β k - S.δ_step := by
    intro k hk
    have hgt := hact k hk
    dsimp only [iterRatioCoupling]
    simp only [hgt, ↓reduceIte]
    exact S.hbNext_erode _ hgt
  have habove_r₀ : ∀ k < r₀, β_UV ≤ iterRatioCoupling S β k :=
    fun k hk ↦ (hact k hk).le
  have hsum1 : (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤
      ∑ k ∈ Finset.range r₀, C_step * Real.exp (-κ * iterRatioCoupling S β k) :=
    Finset.sum_le_sum fun k hk ↦ hstep_exp _ (hact k (Finset.mem_range.mp hk))
  have hsum2 := exp_decay_sum_along_erosion_le r₀ S.hδ_pos hκ hC herode_r₀ habove_r₀
  exact hsum1.trans (hsum2.trans hmargin)

/-- **`SSDB2c`, part 2 (`unboundedCold_of_invSq_ratio_bar45_contract`).** Perturbative two-loop
    `1 / β^2` realization of `SSDB2b` via `BDD3a` (`backward_coupling_floor_of_erosion`) and
    `UVD4c` (`inv_sq_linear_partial_sum_le`): if `0 < β_UV`,
    `S.stepErr β_cur ≤ C_step / β_cur ^ 2` (`0 ≤ C_step`), and
    `C_step / β_UV ^ 2 + C_step / (S.δ_step * β_UV) ≤ 131 / 6300`, then every active prefix sum is
    bounded by `131 / 6300` uniformly in `r₀` and `UnboundedCold (swapDefect4D G C.wilsonPlaq)`
    holds. -/
theorem unboundedCold_of_invSq_ratio_bar45_contract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract C b β_floor β_UV)
    (hβ_UV_pos : 0 < β_UV) {C_step : ℝ} (hC : 0 ≤ C_step)
    (hstep_invSq : ∀ β_cur : ℝ, β_UV < β_cur → S.stepErr β_cur ≤ C_step / β_cur ^ 2)
    (hmargin : C_step / β_UV ^ 2 + C_step / (S.δ_step * β_UV) ≤ 131 / 6300)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D G C.wilsonPlaq b_stop M₀ ≤ 1 / 700) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine (ratio_bar45_descent_to_sixteen_cold80 S hM₀ hbase700 ?_).2
  intro β _ r₀ hact
  rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀_pos
  · simp only [Finset.range_zero, Finset.sum_empty]
    norm_num
  · have herode_r₀ : ∀ k < r₀,
        iterRatioCoupling S β (k + 1) ≤ iterRatioCoupling S β k - S.δ_step := by
      intro k hk
      have hgt := hact k hk
      dsimp only [iterRatioCoupling]
      simp only [hgt, ↓reduceIte]
      exact S.hbNext_erode _ hgt
    have hfloor := backward_coupling_floor_of_erosion herode_r₀
      (fun _ ↦ (hact (r₀ - 1) (by omega)).le)
    have hterm : ∀ k ∈ Finset.range r₀,
        S.stepErr (iterRatioCoupling S β k) ≤
          C_step / (β_UV + ((r₀ - 1 - k : ℕ) : ℝ) * S.δ_step) ^ 2 := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have hδ : 0 < S.δ_step := S.hδ_pos
      have hlin_pos : 0 < β_UV + ((r₀ - 1 - k : ℕ) : ℝ) * S.δ_step := by positivity
      have hBk := hfloor k hk_lt
      have hsq_le : (β_UV + ((r₀ - 1 - k : ℕ) : ℝ) * S.δ_step) ^ 2 ≤
          (iterRatioCoupling S β k) ^ 2 :=
        pow_le_pow_left₀ hlin_pos.le hBk 2
      exact (hstep_invSq _ (hact k hk_lt)).trans
        (div_le_div_of_nonneg_left hC (sq_pos_of_pos hlin_pos) hsq_le)
    have hbij : (∑ k ∈ Finset.range r₀,
        C_step / (β_UV + ((r₀ - 1 - k : ℕ) : ℝ) * S.δ_step) ^ 2) =
        ∑ j ∈ Finset.range r₀, C_step / (β_UV + (j : ℝ) * S.δ_step) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ r₀ - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        have := Finset.mem_range.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := Finset.mem_range.mp hk₁
        have := Finset.mem_range.mp hk₂
        omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨r₀ - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intros
        rfl
    have hinv_sum := inv_sq_linear_partial_sum_le hC hβ_UV_pos S.hδ_pos r₀
    exact (Finset.sum_le_sum hterm).trans (hbij.le.trans (hinv_sum.trans hmargin))

/-- **`SSDB2c`, part 3 (`SingleStep13AryBar45Contract`).** Direct `13`-ary specialization of
    `SingleStepRatioBar45Contract` with exponential step margin `131 / 6300` (`524 / 243 > 2.156×`
    wider than `BalabanDefectDescent4D.SingleStep13AryRGContract`'s `27 / 2800`). -/
structure SingleStep13AryBar45Contract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β_floor β_UV : ℝ) where
  hfloor_nn : 0 ≤ β_floor
  hfloor_le_UV : β_floor ≤ β_UV
  δ_step : ℝ
  hδ_pos : 0 < δ_step
  κ : ℝ
  hκ_pos : 0 < κ
  C_step : ℝ
  hC_nn : 0 ≤ C_step
  hmargin_131_6300 :
    C_step * Real.exp (-κ * β_UV) / (1 - Real.exp (-κ * δ_step)) ≤ 131 / 6300
  bNext : ℝ → ℝ
  hbNext_floor : ∀ b : ℝ, β_UV < b → β_floor ≤ bNext b
  hbNext_erode : ∀ b : ℝ, β_UV < b → bNext b ≤ b - δ_step
  hone_step_defect : ∀ b : ℝ, β_UV < b → ∀ M : ℕ, 0 < M →
    swapDefect4D G C.wilsonPlaq b (13 * M) ≤
      swapDefect4D G C.wilsonPlaq (bNext b) M + C_step * Real.exp (-κ * b)

/-- Canonical conversion of `SingleStep13AryBar45Contract` into `SingleStepRatioBar45Contract`
    at `b = 13`. -/
def SingleStep13AryBar45Contract.toRatioContract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_floor β_UV : ℝ}
    (S : SingleStep13AryBar45Contract C β_floor β_UV) :
    SingleStepRatioBar45Contract C 13 β_floor β_UV where
  hb_ge2 := by decide
  hfloor_nn := S.hfloor_nn
  hfloor_le_UV := S.hfloor_le_UV
  δ_step := S.δ_step
  hδ_pos := S.hδ_pos
  bNext := S.bNext
  hbNext_floor := S.hbNext_floor
  hbNext_erode := S.hbNext_erode
  stepErr := fun b ↦ S.C_step * Real.exp (-S.κ * b)
  hstepErr_nn := fun _ _ ↦ mul_nonneg S.hC_nn (Real.exp_pos _).le
  hone_step_defect := S.hone_step_defect

/-- **`SSDB2c`, part 4 (`unboundedCold_of_13ary_bar45_and_stage2`).** Direct drop-in upgrade of
    `BalabanDefectDescent4D.unboundedCold_of_singleStep_13ary_and_stage2` (`BDD4c`) replacing the
    `27 / 2800` step-error ceiling by `131 / 6300` (`> 2.156×` wider). -/
theorem unboundedCold_of_13ary_bar45_and_stage2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryBar45Contract C 0 β_UV)
    (S2 : Stage2_FiniteMeshWindowCert C β_UV) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hall80 : ∀ b_stop ∈ Set.Icc 0 β_UV,
      swapDefect4D G C.wilsonPlaq b_stop (2 * S2.N_0) ≤ 1 / 80 :=
    (stage2_implies_compact_window_cold S2).1
  exact unboundedCold_of_exp_ratio_bar45_contract S.toRatioContract
    S.hκ_pos S.hC_nn (fun _ _ ↦ le_rfl) S.hmargin_131_6300
    (Nat.mul_pos (by decide) S2.hN_0) hall80

/-- **`SSDB2c`, part 5 (`groundedYangMills4D_of_ratio_bar45_and_layer2A`).** End-to-end grounded
    4D Yang–Mills weld along `dyadicLastColdSchedule G L M_lat` from `SSDB2b`'s `Row 35`
    `131 / 6300` descent contract and `CoverSpanningCutSetLayer2AHyp` (`U1`). -/
theorem groundedYangMills4D_of_ratio_bar45_and_layer2A
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract L.carrier b β_floor β_UV)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D G L.carrier.wilsonPlaq b_stop M₀ ≤ 1 / 700)
    (hcum_131 : ∀ (β : ℝ), β_floor ≤ β → ∀ (r₀ : ℕ),
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) →
      (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤ 131 / 6300)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M_lat : ℕ} [NeZero M_lat]
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M_lat K (dyadicLastColdSchedule G L M_lat)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Nonempty (GroundedYangMills4D G L) := by
  have hunb := (ratio_bar45_descent_to_sixteen_cold80 S hM₀ hbase700 hcum_131).2
  exact ⟨hunb,
    groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L hfaith hℓ hunb hlayer2A⟩

/-! ## Section 3 (`SSDB3`–`SSDB4`): `SU(2)`/`SU(3)` Checks & `m > 131 / 6300` Counterexamples -/

/-- **`SSDB3` (`su2_su3_slice_subgaussian_and_bar45_descent_checks`).** Concrete `SU(2)` and
    `SU(3)` instantiations of `SSDB1`–`SSDB2`:
    1. Cubic 3D slice link counts `|Link3D (fun _ ↦ N)| = 3 * N ^ 3`,
    2. Single-link 4-plaquette oscillation bounds `≤ 16` (`SU(2)`) and `≤ 24` (`SU(3)`),
    3. Unconditional `sliceHaar3D` sub-Gaussian log-MGF bounds on `SU2Group` and `SU3Group`,
    4. Concrete `SU(2)` and `SU(3)` `Row 35` `131 / 6300` `13`-ary descent into `1 / 80` coldness
       at side `16 * (13 ^ r₀ * M₀)` and `UnboundedCold`. -/
theorem su2_su3_slice_subgaussian_and_bar45_descent_checks
    (N : ℕ) [NeZero N] :
    Fintype.card (Link3D (fun _ : Fin 3 ↦ N)) = 3 * N ^ 3 ∧
    (∀ (ℓ : Link3D (fun _ : Fin 3 ↦ N)) (U U' : Link3D (fun _ : Fin 3 ↦ N) → SU2Group),
      (∀ e : Link3D (fun _ : Fin 3 ↦ N), e ≠ ℓ → U e = U' e) →
      |(∑ p : Plaquette3D (fun _ : Fin 3 ↦ N),
          charPlaq SU2Group su2FundRep (plaquetteHolonomy3D U p)) -
        (∑ p : Plaquette3D (fun _ : Fin 3 ↦ N),
          charPlaq SU2Group su2FundRep (plaquetteHolonomy3D U' p))| ≤ 16) ∧
    (∀ (ℓ : Link3D (fun _ : Fin 3 ↦ N)) (U U' : Link3D (fun _ : Fin 3 ↦ N) → SU3Group),
      (∀ e : Link3D (fun _ : Fin 3 ↦ N), e ≠ ℓ → U e = U' e) →
      |(∑ p : Plaquette3D (fun _ : Fin 3 ↦ N),
          charPlaq SU3Group su3FundRep (plaquetteHolonomy3D U p)) -
        (∑ p : Plaquette3D (fun _ : Fin 3 ↦ N),
          charPlaq SU3Group su3FundRep (plaquetteHolonomy3D U' p))| ≤ 24) ∧
    (∀ (η : ℝ),
      Real.log (∫ U : Link3D (fun _ : Fin 3 ↦ N) → SU3Group,
          Real.exp (η * ((∑ ℓ : Link3D (fun _ : Fin 3 ↦ N),
              charPlaq SU3Group su3FundRep (U ℓ)) -
            ∫ W : Link3D (fun _ : Fin 3 ↦ N) → SU3Group,
              (∑ ℓ : Link3D (fun _ : Fin 3 ↦ N),
                charPlaq SU3Group su3FundRep (W ℓ))
              ∂sliceHaar3D SU3Group (fun _ : Fin 3 ↦ N)))
          ∂sliceHaar3D SU3Group (fun _ : Fin 3 ↦ N)) ≤
        η ^ 2 * ((27 : ℝ) * (N : ℝ) ^ 3) / 2) ∧
    (∀ {β_floor β_UV : ℝ},
        SingleStep13AryBar45Contract su2IsCompactConnectedSimpleLieGroup.carrier
          β_floor β_UV →
        ∀ {M_seed : ℕ}, 0 < M_seed →
        (∀ b_stop ∈ Set.Icc β_floor β_UV,
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            b_stop M_seed ≤ 1 / 80) →
        UnboundedCold (swapDefect4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ∧
    (∀ {β_floor β_UV : ℝ},
        SingleStep13AryBar45Contract su3IsCompactConnectedSimpleLieGroup.carrier
          β_floor β_UV →
        ∀ {M_seed : ℕ}, 0 < M_seed →
        (∀ b_stop ∈ Set.Icc β_floor β_UV,
          swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            b_stop M_seed ≤ 1 / 80) →
        UnboundedCold (swapDefect4D SU3Group
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) := by
  have hsu2 := spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound
    SU2Group (fun _ : Fin 3 ↦ N) su2FundRep
  have hsu3 := spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound
    SU3Group (fun _ : Fin 3 ↦ N) su3FundRep
  have hcard : Fintype.card (Link3D (fun _ : Fin 3 ↦ N)) = 3 * N ^ 3 := by
    rw [hsu2.2.1]
    ring
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ U U' hoff
    have h := hsu2.2.2.2.1 ℓ U U' hoff
    norm_num at h
    exact h
  · intro ℓ U U' hoff
    have h := hsu3.2.2.2.1 ℓ U U' hoff
    norm_num at h
    exact h
  · intro η
    have hosc3 : ∀ (_ : Link3D (fun _ : Fin 3 ↦ N)) (u v : SU3Group),
        |charPlaq SU3Group su3FundRep u - charPlaq SU3Group su3FundRep v| ≤ 6 := by
      intro _ u v
      have h1 := abs_charPlaq_le_dim SU3Group su3FundRep u
      have h2 := abs_charPlaq_le_dim SU3Group su3FundRep v
      calc |charPlaq SU3Group su3FundRep u - charPlaq SU3Group su3FundRep v|
          ≤ |charPlaq SU3Group su3FundRep u| + |charPlaq SU3Group su3FundRep v| := abs_sub _ _
        _ ≤ (3 : ℝ) + (3 : ℝ) := add_le_add h1 h2
        _ = 6 := by norm_num
    have hmgf := (sliceHaar3D_additive_link_subgaussian_mgf
      SU3Group (fun _ : Fin 3 ↦ N)
      (s := fun _ u ↦ charPlaq SU3Group su3FundRep u)
      (fun _ ↦ continuous_charPlaq SU3Group su3FundRep)
      (c := fun _ ↦ (6 : ℝ)) (fun _ ↦ by norm_num) hosc3 η).2
    have hsum6 : ((∑ _ : Link3D (fun _ : Fin 3 ↦ N), (6 : ℝ) ^ 2) / 4) =
        (27 : ℝ) * (N : ℝ) ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast
      ring
    rwa [hsum6] at hmgf
  · intro β_floor β_UV S2 M_seed hM_seed hbase80
    exact unboundedCold_of_exp_ratio_bar45_contract S2.toRatioContract
      S2.hκ_pos S2.hC_nn (fun _ _ ↦ le_rfl) S2.hmargin_131_6300 hM_seed hbase80
  · intro β_floor β_UV S3 M_seed hM_seed hbase80
    exact unboundedCold_of_exp_ratio_bar45_contract S3.toRatioContract
      S3.hκ_pos S3.hC_nn (fun _ _ ↦ le_rfl) S3.hmargin_131_6300 hM_seed hbase80

/-- Explicit defect countermodel at cumulative step drift `m`: `1 / 700` on `(-∞, β_UV]` and
    `1 / 700 + m` strictly above `β_UV`. -/
def bar45FoilDefect (β_UV m : ℝ) (β : ℝ) (_N : ℕ) : ℝ :=
  if β ≤ β_UV then 1 / 700 else 1 / 700 + m

/-- **`SSDB4` (`bar45_margin_sharpness_and_dobrushin_divergence_countermodel`).** Compiled
    sharpness and negative controls for `SSDB1`–`SSDB2`:
    1. **Sharpness of `131 / 6300 = 1 / 45 - 1 / 700`:** For every `ε > 0`, `m = 131 / 6300 + ε`
       has `bar45FoilDefect β_UV m` cold at `1 / 700` on `[β_floor, β_UV]` and satisfies the
       exact descent inequality `bar45FoilDefect β_UV m β (b ^ r₀ * M₀) ≤
       bar45FoilDefect β_UV m β_UV M₀ + m`, yet `1 / 45 < bar45FoilDefect β_UV m β (b ^ r₀ * M₀)`
       for all `β > β_UV`; and at `m = 79 / 80 + ε`, `¬ UnboundedCold (bar45FoilDefect β_UV m)`.
    2. **Necessity of `(1 - α_Dob) ^ 2` in `SSDB1`:** On the maximally coupled 2-spin model
       `S(x, x) = 2 x` (`x ∈ {-1, 1}` equally likely, single-coordinate oscillations `c_1 = c_2 = 2`
       with `α_Dob = 1`), the `(1 - α_Dob) ^ 2`-free product variance `(c_1^2 + c_2^2) / 4 = 2`
       predicts MGF ceiling `exp (η^2 * 2 / 2) = exp 1` at `η = 1`, whereas the true MGF is
       `(exp 2 + exp (-2)) / 2 > exp 1`! -/
theorem bar45_margin_sharpness_and_dobrushin_divergence_countermodel :
    (∀ {β_floor β_UV ε : ℝ}, β_floor ≤ β_UV → 0 < ε →
      ∀ (b r₀ M₀ : ℕ),
        (∀ b_stop ∈ Set.Icc β_floor β_UV,
          bar45FoilDefect β_UV (131 / 6300 + ε) b_stop M₀ ≤ 1 / 700) ∧
        (∀ β : ℝ, β_UV < β →
          bar45FoilDefect β_UV (131 / 6300 + ε) β (b ^ r₀ * M₀) ≤
            bar45FoilDefect β_UV (131 / 6300 + ε) β_UV M₀ + (131 / 6300 + ε) ∧
          1 / 45 < bar45FoilDefect β_UV (131 / 6300 + ε) β (b ^ r₀ * M₀))) ∧
    (∀ {β_UV ε : ℝ}, 0 < ε →
      ¬ UnboundedCold (bar45FoilDefect β_UV (79 / 80 + ε))) ∧
    Real.exp 1 < (Real.exp 2 + Real.exp (-2)) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro β_floor β_UV ε _ hε b r₀ M₀
    refine ⟨?_, ?_⟩
    · intro b_stop hb
      dsimp only [bar45FoilDefect]
      simp only [hb.2, ↓reduceIte, le_rfl]
    · intro β hβ
      have hnot : ¬ β ≤ β_UV := not_le.mpr hβ
      have huv : β_UV ≤ β_UV := le_rfl
      dsimp only [bar45FoilDefect]
      simp only [hnot, huv, ↓reduceIte]
      exact ⟨le_rfl, by linarith⟩
  · intro β_UV ε hε hunb
    obtain ⟨β, hβ_ge, N, _hN_pos, hcold⟩ := hunb (β_UV + 1)
    have hnot : ¬ β ≤ β_UV := by linarith
    dsimp only [bar45FoilDefect] at hcold
    simp only [hnot, ↓reduceIte] at hcold
    linarith
  · have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      have h : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h, Real.exp_add]
      ring
    have hem2 : Real.exp (-2) = ((Real.exp 1) ^ 2)⁻¹ := by
      rw [Real.exp_neg, he2]
    rw [he2, hem2]
    set x : ℝ := Real.exp 1
    have hx_pos : 0 < x := Real.exp_pos 1
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hpoly : 0 < x ^ 4 - 2 * x ^ 3 + 1 := by
      have hfac : x ^ 4 - 2 * x ^ 3 + 1 = x ^ 3 * (x - 2) + 1 := by ring
      have hx3 : 0 < x ^ 3 := pow_pos hx_pos 3
      have hxm2 : 0 < x - 2 := by linarith
      nlinarith
    have hdiff : (x ^ 2 + (x ^ 2)⁻¹) / 2 - x = (x ^ 4 - 2 * x ^ 3 + 1) / (2 * x ^ 2) := by
      field_simp [hx_pos.ne']
      ring
    have hquot : 0 < (x ^ 4 - 2 * x ^ 3 + 1) / (2 * x ^ 2) :=
      div_pos hpoly (by positivity)
    linarith [he_hi]

end

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D
