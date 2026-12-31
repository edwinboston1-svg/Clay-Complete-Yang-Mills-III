/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
import Aperanton.AnnulusMeanIncrementDecomposition4D
import Aperanton.BallConditionalJensenAndAllOrderMoments4D

/-!
# Signed Affine Carré-du-Champ Log-Sobolev Sub-Gamma Bounds, Self-Bounding Plaquette-Deficit Shell
# Increments, `(1/18) I` Curved Fibre Weld, and 4D `r⁻⁹` Cumulant Telescoping
# (`Aperanton.CurvedShellAffineLSISubGamma4D`, `CSALS1`–`CSALS5`)

Manual Wave-5 `HEAD`-only bridge on the `hoffB` (`ColdPairSpanningCutSetMGFHyp`) route, resolving
three analytical obstacles between curved single-shell Log-Sobolev coercivity (`CSHM1`, `SCFE2`,
`SCFE3`) and quadratic field-strength observable MGFs (`plaqCubeCellField`):
1. **Two-sided sign barrier for affine carré-du-champ bounds (`CSALS1`, `CSALS2`):**
   Pointwise for **every** real `u : ℝ` (both `u ≥ 0` and `u ≤ 0`), `u ≤ u * exp u`. Integrating
   `u = s * X x` for any zero-mean observable `X` yields `0 ≤ s * ∫ X exp(s X) ∂μ_f` across **all**
   `s : ℝ` without differentiating `Λ`, so any signed linear gradient drift `b₁ * s² * ∫ X exp(s X)`
   (`b₁ : ℝ` positive, zero, or negative) is bounded by `|b₁| * |s| * (s * ∫ X exp(s X))`, yielding
   an exact zero-PDE sub-Gamma Bernstein MGF bound for `(|b₁| / (2 * κ_lsi)) * |t| < 1`.
2. **Self-bounding non-negative deficit shift on `ballCondExpect` (`CSALS3`):**
   Writing `plaqCubeCellField s z = 1 - (1 - plaqCubeCellField s z)` turns the shell increment into
   `μ_Y - Y` for the **non-negative** conditional deficit `Y = ballCondExpect_r(1 - ψ_z) ∈ [0, 2]`.
   Any Boucheron–Lugosi–Massart self-bounding gradient inequality `|∇Y|² ≤ σ_base² + b_r * Y`
   (`b_r ≥ 0`) becomes the **exact affine** bound `|∇X|² ≤ (σ_base² + b_r * μ_Y) + (-b_r) * X` with
   no `|X|` absolute value, simultaneously controlling both upper and lower exponential tails!
3. **`(1/18) I` curved fibre + small-field sub-Gamma transfer + 4D `r⁻⁹` sum (`CSALS4`, `CSALS5`):**
   Welds `CSHM1b`'s `(1 / 18) * β_eff` curved single-shell floor onto `CSALS2`, upgrades `SCFE3`
   (`smallField_indicator_mgf_of_extended_subgaussian`) from pure Gaussian to sub-Gamma Bernstein
   extended measures, and proves the exact binomial telescoping bound
   `R ^ 8 * ∑_{k < N_shells} (R + k)⁻⁹ ≤ 9 / 8` uniformly in `R ≥ 1` and `N_shells : ℕ`.

`W = 0` on Boucheron–Lugosi–Massart self-bounding Log-Sobolev calculus (2000, 2013), Herbst
differential inequalities, Gibbs small-field indicator algebra, and `r⁻⁹` binomial telescoping.

## What this file proves

- `CSALS1` (`mul_le_mul_exp_self`, `mgf_tilt_cov_mul_nonneg`, `signed_linear_tilt_le_abs_mul`):
  Pointwise `u ≤ u * exp u` for all `u : ℝ`, non-negativity `0 ≤ s * ∫ X exp(s X) ∂μ_f` for every
  bounded zero-mean `X` and every `s : ℝ`, and the signed slope majorant
  `b₁ * s ^ 2 * ∫ X exp(s X) ≤ |b₁| * |s| * (s * ∫ X exp(s X))` for every signed `b₁ : ℝ`.
- `CSALS2` (`affine_carre_du_champ_lsi_subgamma_mgf_le`):
  Zero-PDE signed affine carré-du-champ Log-Sobolev theorem proving
  `∫ exp(t * X) ∂μ_f ≤ exp(((σ₀_sq / (2 * κ_lsi)) * t ^ 2) / (1 - (|b₁| / (2 * κ_lsi)) * |t|))`
  for all `t : ℝ` with `(|b₁| / (2 * κ_lsi)) * |t| < 1`.
- `CSALS3` (`nonneg_deficit_selfBounding_lsi_subgamma_mgf_le`,
  `ballCondExpect_plaqCubeCellField_deficit_bounds_and_increment`):
  Two-sided sub-Gamma Bernstein MGF bound for any non-negative `[0, B_Y]` self-bounding observable
  `Y`, plus exact `[0, 2]` conditional bounds and shell-increment negation on `plaqCubeCellField`.
- `CSALS4` (`curved_fibre_one_eighteenth_affine_subgamma_mgf`,
  `smallField_indicator_mgf_of_extended_subgamma`):
  `(1 / 18) * β_eff` curved-fibre specialization of `CSALS2` (`c = 9 * σ₀_sq / β_eff`,
  `θ = 9 * |b₁| / β_eff`) and sub-Gamma Bernstein upgrade of `SCFE3` small-field indicator transfer.
- `CSALS5` (`fourD_shell_inv_pow_nine_sum_le_nine_eighths`,
  `fourD_shell_bernstein_pole_and_cumulant_sum_le`):
  Exact uniform telescoping bound `R ^ 8 * ∑_{k < N_shells} (R + k)⁻⁹ ≤ 9 / 8` and `R`-uniform,
  `N_shells`-uniform discharge of the `1 / 2` Bernstein pole and `log (5 / 4)` cumulant sum bounds
  above explicit `β_*`.

## Candor (`Law 51`)

`CSALS1`–`CSALS5` are proved unconditionally from their typed hypotheses with `HEAD`-only imports,
zero proof holes, zero custom postulates, and zero direct `Mathlib.*` imports.

## What this file does not prove

This file does not prove the curved non-abelian single-shell affine Log-Sobolev inequality on
`ballCondExpect` unconditionally from `wilsonAction4D`, nor does it prove coldness of
`dyadicConfBase M₁ m`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

noncomputable section

/-! ## Section 1 (`CSALS1`). Pointwise `u ≤ u * exp u` & Signed Tilt Covariance Non-Negativity -/

/-- **`CSALS1a` (`mul_le_mul_exp_self`).**
    For **every** real `u : ℝ` (positive, zero, or negative), `u ≤ u * Real.exp u` because `u` and
    `Real.exp u - 1` have the same sign. -/
theorem mul_le_mul_exp_self (u : ℝ) : u ≤ u * Real.exp u := by
  rcases le_total 0 u with hu | hu
  · have hexp : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hm := mul_le_mul_of_nonneg_left hexp hu
    linarith
  · have hexp : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have hsub : Real.exp u - 1 ≤ 0 := by linarith
    have hm : 0 ≤ u * (Real.exp u - 1) := mul_nonneg_of_nonpos_of_nonpos hu hsub
    linarith

private lemma integrable_bounded_prob_csals
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (s : ℝ) :
    Integrable X μ_f ∧
    Integrable (fun x ↦ Real.exp (s * X x)) μ_f ∧
    Integrable (fun x ↦ X x * Real.exp (s * X x)) μ_f := by
  obtain ⟨x₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ_f) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X x₀)).trans (hX_b x₀)
  have hX_int : Integrable X μ_f :=
    (integrable_const B_X).mono' hX_m
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hX_b x)
  have hE_int : Integrable (fun x ↦ Real.exp (s * X x)) μ_f := by
    refine (integrable_const (Real.exp (|s| * B_X))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul s))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((abs_mul s (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s))))
  have hXE_int : Integrable (fun x ↦ X x * Real.exp (s * X x)) μ_f := by
    refine (integrable_const (B_X * Real.exp (|s| * B_X))).mono'
      (hX_m.mul hE_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (s * X x) ≤ Real.exp (|s| * B_X) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_mul s (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s))))
    exact mul_le_mul (hX_b x) hexp_le (Real.exp_pos _).le hBX_nn
  exact ⟨hX_int, hE_int, hXE_int⟩

/-- **`CSALS1b` (`mgf_tilt_cov_mul_nonneg`).**
    For any bounded zero-mean observable `X` on a probability space `(Ω_f, μ_f)` and **every**
    `s : ℝ` (positive, zero, or negative), `0 ≤ s * ∫ x, X x * Real.exp (s * X x) ∂μ_f`. -/
theorem mgf_tilt_cov_mul_nonneg
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0) (s : ℝ) :
    0 ≤ s * ∫ x, X x * Real.exp (s * X x) ∂μ_f := by
  obtain ⟨hX_int, _, hXE_int⟩ := integrable_bounded_prob_csals μ_f hX_m hX_b s
  have h0 : ∫ x, s * X x ∂μ_f = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hrw : s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) =
      ∫ x, (s * X x) * Real.exp (s * X x) ∂μ_f := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [hrw, ← h0]
  exact integral_mono (hX_int.const_mul s)
    ((hXE_int.const_mul s).congr (Eventually.of_forall fun x ↦ by dsimp only; ring))
    fun x ↦ mul_le_mul_exp_self (s * X x)

/-- **`CSALS1c` (`signed_linear_tilt_le_abs_mul`).**
    For any bounded zero-mean observable `X`, **any signed real constant `b₁ : ℝ`** (positive,
    zero, or negative), and **every** `s : ℝ`:
    `b₁ * s ^ 2 * ∫ x, X x * exp(s * X x) ∂μ_f ≤ |b₁| * |s| * (s * ∫ x, X x * exp(s * X x) ∂μ_f)`.
-/
theorem signed_linear_tilt_le_abs_mul
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (b₁ s : ℝ) :
    b₁ * s ^ 2 * (∫ x, X x * Real.exp (s * X x) ∂μ_f) ≤
      |b₁| * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f) := by
  have hcov := mgf_tilt_cov_mul_nonneg μ_f hX_m hX_b hmean s
  have hbs : b₁ * s ≤ |b₁| * |s| := (le_abs_self (b₁ * s)).trans_eq (abs_mul b₁ s)
  have hm := mul_le_mul_of_nonneg_right hbs hcov
  linarith

/-! ## Section 2 (`CSALS2`). Signed Affine Carré-du-Champ Log-Sobolev Sub-Gamma Theorem -/

private lemma hasDerivAt_mgf_bounded_csals
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (s₀ : ℝ) :
    0 < ∫ x, Real.exp (s₀ * X x) ∂μ_f ∧
    HasDerivAt (fun s : ℝ ↦ ∫ x, Real.exp (s * X x) ∂μ_f)
      (∫ x, X x * Real.exp (s₀ * X x) ∂μ_f) s₀ := by
  obtain ⟨x₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ_f) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X x₀)).trans (hX_b x₀)
  have hint : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * X x)) μ_f :=
    fun s ↦ (integrable_bounded_prob_csals μ_f hX_m hX_b s).2.1
  have hpos : 0 < ∫ x, Real.exp (s₀ * X x) ∂μ_f := by
    have hlo : ∀ x : Ω_f, Real.exp (-(|s₀| * B_X)) ≤ Real.exp (s₀ * X x) := fun x ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(s₀ * X x) ≤ |s₀ * X x| := neg_le_abs _
      have h2 : |s₀ * X x| ≤ |s₀| * B_X :=
        (abs_mul s₀ (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s₀))
      linarith
    have hm := integral_mono (integrable_const _) (hint s₀) hlo
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  refine ⟨hpos, ?_⟩
  set C_dom : ℝ := B_X * Real.exp ((|s₀| + 1) * B_X)
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 s₀, AEStronglyMeasurable (fun x ↦ Real.exp (s * X x)) μ_f :=
    Eventually.of_forall fun s ↦ (hint s).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun x ↦ X x * Real.exp (s₀ * X x)) μ_f :=
    hX_m.mul (hint s₀).aestronglyMeasurable
  have h_bound : ∀ᵐ x : Ω_f ∂μ_f, ∀ s ∈ Metric.ball s₀ 1,
      ‖X x * Real.exp (s * X x)‖ ≤ C_dom := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |s₀| + 1 := by linarith [abs_sub_abs_le_abs_sub s s₀]
    have harg : s * X x ≤ (|s₀| + 1) * B_X :=
      (le_abs_self _).trans ((abs_mul s (X x)).trans_le
        (mul_le_mul hs_abs (hX_b x) (abs_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hX_b x) (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le hBX_nn
  have h_diff : ∀ᵐ x : Ω_f ∂μ_f, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun r : ℝ ↦ Real.exp (r * X x)) (X x * Real.exp (s * X x)) s := by
    refine Eventually.of_forall fun x s _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ r * X x) (X x) s :=
      ((hasDerivAt_id s).mul_const (X x)).congr_deriv (one_mul _)
    exact hlin.exp.congr_deriv (mul_comm _ _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ_f) (F := fun (s : ℝ) (x : Ω_f) ↦ Real.exp (s * X x))
    (F' := fun (s : ℝ) (x : Ω_f) ↦ X x * Real.exp (s * X x))
    (x₀ := s₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds s₀ one_pos)
    hF_meas (hint s₀) hF'_meas h_bound (integrable_const C_dom) h_diff).2

private lemma subgamma_herbst_pos_ray_csals
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c θ : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_pos : ∀ s : ℝ, 0 < s →
      s * (1 - θ * s) * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (ht : 0 < t) (hθt : θ * t < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2 / (1 - θ * t)) := by
  let Λ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * X x) ∂μ_f
  let Λ' : ℝ → ℝ := fun s ↦ ∫ x, X x * Real.exp (s * X x) ∂μ_f
  have hΛ := fun s ↦ hasDerivAt_mgf_bounded_csals μ_f hX_m hX_b s
  have hΛ0 : Λ 0 = 1 := by
    dsimp only [Λ]
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul]
  have hΛ'0 : Λ' 0 = 0 := by
    dsimp only [Λ']
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact hmean
  let G : ℝ → ℝ := fun s ↦ (1 - θ * s) * Real.log (Λ s) - c * s ^ 2
  let G' : ℝ → ℝ := fun s ↦ -θ * Real.log (Λ s) + (1 - θ * s) * (Λ' s / Λ s) - 2 * c * s
  have hdG : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 - θ * r) (-θ) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul θ)
      exact h1.congr_deriv (by ring)
    have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (Λ r)) (Λ' s / Λ s) s :=
      ((hΛ s).2).log ((hΛ s).1).ne'
    have hprod : HasDerivAt (fun r : ℝ ↦ (1 - θ * r) * Real.log (Λ r))
        (-θ * Real.log (Λ s) + (1 - θ * s) * (Λ' s / Λ s)) s := hlin.mul hlog
    have hquad : HasDerivAt (fun r : ℝ ↦ c * r ^ 2) (2 * c * s) s := by
      have h1 := ((hasDerivAt_id s).pow 2).const_mul c
      exact h1.congr_deriv (by dsimp only [id]; ring)
    exact hprod.sub hquad
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [hΛ0, Real.log_one]; ring
  have hG'0 : G' 0 = 0 := by dsimp only [G']; rw [hΛ'0, hΛ0, Real.log_one]; ring
  let Q : ℝ → ℝ := fun s ↦ G s / s
  have hdQ : ∀ s : ℝ, 0 < s → HasDerivAt Q ((G' s * s - G s) / s ^ 2) s := fun s hs ↦ by
    have h1 := (hdG s).div (hasDerivAt_id s) hs.ne'
    exact h1.congr_deriv (by dsimp only [id]; ring)
  have hQ_anti : AntitoneOn Q (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs ↦ ((hdQ s hs).continuousAt).continuousWithinAt
    · exact fun s hs ↦
        ((hdQ s (by rwa [interior_Ioi] at hs)).differentiableAt).differentiableWithinAt
    · intro s hs
      rw [interior_Ioi, Set.mem_Ioi] at hs
      rw [(hdQ s hs).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg s)
      have hΛ_pos : 0 < Λ s := (hΛ s).1
      have hlsi_s := hlsi_pos s hs
      change s * (1 - θ * s) * Λ' s - Λ s * Real.log (Λ s) ≤ c * s ^ 2 * Λ s at hlsi_s
      have hmul : (G' s * s - G s) * Λ s =
          (s * (1 - θ * s) * Λ' s - Λ s * Real.log (Λ s)) - c * s ^ 2 * Λ s := by
        dsimp only [G', G]
        field_simp [hΛ_pos.ne']
        ring
      have hnp : (G' s * s - G s) * Λ s ≤ 0 := by linarith
      nlinarith
  have hsl : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hdG 0).tendsto_slope_zero_right
    rw [hG'0] at h1
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_)
    simp only [zero_add, hG0, sub_zero, smul_eq_mul]
    dsimp only [Q]
    ring
  have hQt_le : ∀ᶠ s : ℝ in 𝓝[>] 0, Q t ≤ Q s := by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact hQ_anti hs.1 ht hs.2
  have hQt_np : Q t ≤ 0 := ge_of_tendsto hsl hQt_le
  have hGt_np : G t ≤ 0 := by
    dsimp only [Q] at hQt_np
    have hm := mul_nonpos_of_nonpos_of_nonneg hQt_np ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at hm
  have h1θ_pos : 0 < 1 - θ * t := by linarith
  have hlog_le : Real.log (Λ t) ≤ c * t ^ 2 / (1 - θ * t) := by
    rw [le_div_iff₀ h1θ_pos]
    dsimp only [G] at hGt_np
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log ((hΛ t).1)] at hexp

private lemma herbst_subgamma_all_t_csals
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c θ : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f) +
        θ * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (hθt : θ * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2 / (1 - θ * |t|)) := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have ht_pos : 0 < -t := neg_pos.mpr hneg
    have habs_t : |t| = -t := abs_of_neg hneg
    rw [habs_t] at hθt ⊢
    have hY_b : ∀ x, |-X x| ≤ B_X := fun x ↦ by rw [abs_neg]; exact hX_b x
    have hY_mean : ∫ x, -X x ∂μ_f = 0 := by rw [integral_neg, hmean, neg_zero]
    have hY_lsi : ∀ s : ℝ, 0 < s →
        s * (1 - θ * s) * (∫ x, -X x * Real.exp (s * -X x) ∂μ_f) -
          (∫ x, Real.exp (s * -X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * -X x) ∂μ_f) ≤
        c * s ^ 2 * (∫ x, Real.exp (s * -X x) ∂μ_f) := fun s hs ↦ by
      have hraw := hlsi (-s)
      have habs_s : |-s| = s := by rw [abs_neg, abs_of_pos hs]
      have he1 : (fun x : Ω_f ↦ Real.exp (-s * X x)) = fun x ↦ Real.exp (s * -X x) := by
        funext x; congr 1; ring
      have he2 : -s * (∫ x, X x * Real.exp (-s * X x) ∂μ_f) =
          s * (∫ x, -X x * Real.exp (s * -X x) ∂μ_f) := by
        have hfun : (fun x : Ω_f ↦ -X x * Real.exp (s * -X x)) =
            fun x ↦ -(X x * Real.exp (-s * X x)) := by
          funext x
          have hx : Real.exp (s * -X x) = Real.exp (-s * X x) := by congr 1; ring
          rw [hx]; ring
        rw [hfun, integral_neg]
        ring
      rw [habs_s, he2, he1] at hraw
      have hsq : (-s) ^ 2 = s ^ 2 := by ring
      rw [hsq] at hraw
      linarith
    have h1 := subgamma_herbst_pos_ray_csals μ_f hX_m.neg hY_b hY_mean hY_lsi ht_pos hθt
    have hfun : (fun x : Ω_f ↦ Real.exp (-t * (-X) x)) = fun x ↦ Real.exp (t * X x) := by
      funext x; simp only [Pi.neg_apply]; congr 1; ring
    have hsq : (-t) ^ 2 = t ^ 2 := by ring
    rwa [hfun, hsq] at h1
  · simp
  · have habs_t : |t| = t := abs_of_pos hpos
    rw [habs_t] at hθt ⊢
    refine subgamma_herbst_pos_ray_csals μ_f hX_m hX_b hmean (fun s hs ↦ ?_) hpos hθt
    have hraw := hlsi s
    rw [abs_of_pos hs] at hraw
    linarith

/-- **`CSALS2` (`affine_carre_du_champ_lsi_subgamma_mgf_le`).**
    **Signed Affine Carré-du-Champ Log-Sobolev Sub-Gamma Theorem (Zero PDEs, Signed `b₁ : ℝ`):**
    On any probability space `(Ω_f, μ_f)`, if a bounded zero-mean observable `X` (`|X x| ≤ B_X`,
    `∫ X ∂μ_f = 0`) satisfies the Log-Sobolev entropy inequality at curvature `0 < κ_lsi` with
    signed affine squared-gradient proxy `σ₀_sq + b₁ * X x` (`b₁ : ℝ` arbitrary signed),
      `s * ∫ X exp(s X) - (∫ exp(s X)) * log(∫ exp(s X)) ≤
        (s ^ 2 / (2 * κ_lsi)) * ∫ x, (σ₀_sq + b₁ * X x) * exp(s * X x) ∂μ_f`,
    then for **every** `t : ℝ` with `(|b₁| / (2 * κ_lsi)) * |t| < 1`:
      `∫ x, exp(t * X x) ∂μ_f ≤
        exp(((σ₀_sq / (2 * κ_lsi)) * t ^ 2) / (1 - (|b₁| / (2 * κ_lsi)) * |t|))`. -/
theorem affine_carre_du_champ_lsi_subgamma_mgf_le
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X κ_lsi σ₀_sq b₁ : ℝ} (hκ : 0 < κ_lsi)
    (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_aff : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      (s ^ 2 / (2 * κ_lsi)) * ∫ x, (σ₀_sq + b₁ * X x) * Real.exp (s * X x) ∂μ_f)
    {t : ℝ} (hθt : (|b₁| / (2 * κ_lsi)) * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤
      Real.exp (((σ₀_sq / (2 * κ_lsi)) * t ^ 2) / (1 - (|b₁| / (2 * κ_lsi)) * |t|)) := by
  refine herbst_subgamma_all_t_csals μ_f hX_m hX_b hmean (fun s ↦ ?_) hθt
  obtain ⟨_, hE_int, hXE_int⟩ := integrable_bounded_prob_csals μ_f hX_m hX_b s
  have hsplit : ∫ x, (σ₀_sq + b₁ * X x) * Real.exp (s * X x) ∂μ_f =
      σ₀_sq * (∫ x, Real.exp (s * X x) ∂μ_f) +
        b₁ * (∫ x, X x * Real.exp (s * X x) ∂μ_f) := by
    have hfun : (fun x : Ω_f ↦ (σ₀_sq + b₁ * X x) * Real.exp (s * X x)) =
        fun x ↦ σ₀_sq * Real.exp (s * X x) + b₁ * (X x * Real.exp (s * X x)) := by
      funext x; ring
    rw [hfun, integral_add (hE_int.const_mul σ₀_sq) (hXE_int.const_mul b₁),
      integral_const_mul, integral_const_mul]
  have hraw := hlsi_aff s
  rw [hsplit] at hraw
  have hexp_rhs : (s ^ 2 / (2 * κ_lsi)) *
        (σ₀_sq * (∫ x, Real.exp (s * X x) ∂μ_f) +
          b₁ * (∫ x, X x * Real.exp (s * X x) ∂μ_f)) =
      (σ₀_sq / (2 * κ_lsi)) * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f) +
        (b₁ / (2 * κ_lsi)) * s ^ 2 * (∫ x, X x * Real.exp (s * X x) ∂μ_f) := by ring
  rw [hexp_rhs] at hraw
  have hsigned := signed_linear_tilt_le_abs_mul μ_f hX_m hX_b hmean (b₁ / (2 * κ_lsi)) s
  have habs_div : |b₁ / (2 * κ_lsi)| = |b₁| / (2 * κ_lsi) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ_lsi)]
  rw [habs_div] at hsigned
  linarith

/-! ## Section 3 (`CSALS3`). Self-Bounding Non-Negative Deficit Shift & `plaqCubeCellField` -/

/-- **`CSALS3a` (`nonneg_deficit_selfBounding_lsi_subgamma_mgf_le`).**
    **Boucheron–Lugosi–Massart Self-Bounding Deficit Theorem (Two-Sided MGF, Zero `|X|`):**
    For any non-negative bounded observable `Y : Ω_f → ℝ` (`0 ≤ Y x ≤ B_Y`) with mean
    `μ_Y := ∫ x, Y x ∂μ_f`, if `Y - μ_Y` satisfies the Log-Sobolev inequality at curvature
    `0 < κ_lsi` with self-bounding squared-gradient proxy `σ_base_sq + b_r * Y x` (`0 ≤ b_r`),
    then for **every** `t : ℝ` (both positive and negative!) with `(b_r / (2 * κ_lsi)) * |t| < 1`:
      `∫ x, exp(t * (Y x - μ_Y)) ∂μ_f ≤
        exp((((σ_base_sq + b_r * μ_Y) / (2 * κ_lsi)) * t ^ 2) /
          (1 - (b_r / (2 * κ_lsi)) * |t|))`
    AND identically for the negated shell increment `μ_Y - Y x`! -/
theorem nonneg_deficit_selfBounding_lsi_subgamma_mgf_le
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {Y : Ω_f → ℝ} (hY_m : AEStronglyMeasurable Y μ_f)
    {B_Y κ_lsi σ_base_sq b_r : ℝ} (hκ : 0 < κ_lsi) (hb_nn : 0 ≤ b_r)
    (hY_nn : ∀ x, 0 ≤ Y x) (hY_hi : ∀ x, Y x ≤ B_Y)
    (hlsi_sb : ∀ s : ℝ,
      s * (∫ x, (Y x - ∫ y, Y y ∂μ_f) * Real.exp (s * (Y x - ∫ y, Y y ∂μ_f)) ∂μ_f) -
        (∫ x, Real.exp (s * (Y x - ∫ y, Y y ∂μ_f)) ∂μ_f) *
          Real.log (∫ x, Real.exp (s * (Y x - ∫ y, Y y ∂μ_f)) ∂μ_f) ≤
      (s ^ 2 / (2 * κ_lsi)) *
        ∫ x, (σ_base_sq + b_r * Y x) * Real.exp (s * (Y x - ∫ y, Y y ∂μ_f)) ∂μ_f)
    {t : ℝ} (hθt : (b_r / (2 * κ_lsi)) * |t| < 1) :
    (∫ x, Real.exp (t * (Y x - ∫ y, Y y ∂μ_f)) ∂μ_f ≤
      Real.exp ((((σ_base_sq + b_r * (∫ y, Y y ∂μ_f)) / (2 * κ_lsi)) * t ^ 2) /
        (1 - (b_r / (2 * κ_lsi)) * |t|))) ∧
    (∫ x, Real.exp (t * ((∫ y, Y y ∂μ_f) - Y x)) ∂μ_f ≤
      Real.exp ((((σ_base_sq + b_r * (∫ y, Y y ∂μ_f)) / (2 * κ_lsi)) * t ^ 2) /
        (1 - (b_r / (2 * κ_lsi)) * |t|))) := by
  set μ_Y : ℝ := ∫ y, Y y ∂μ_f
  have hY_abs : ∀ x, |Y x| ≤ B_Y := fun x ↦ by
    rw [abs_of_nonneg (hY_nn x)]
    exact hY_hi x
  have hY_int : Integrable Y μ_f := (integrable_bounded_prob_csals μ_f hY_m hY_abs 0).1
  have hμ_nn : 0 ≤ μ_Y := integral_nonneg hY_nn
  have hμ_hi : μ_Y ≤ B_Y := by
    have hm := integral_mono hY_int (integrable_const B_Y) hY_hi
    rwa [integral_const, probReal_univ, one_smul] at hm
  let X : Ω_f → ℝ := fun x ↦ Y x - μ_Y
  have hX_m : AEStronglyMeasurable X μ_f := hY_m.sub aestronglyMeasurable_const
  have hX_b : ∀ x, |X x| ≤ B_Y := fun x ↦ by
    dsimp only [X]
    exact abs_le.mpr ⟨by linarith [hY_nn x], by linarith [hY_hi x]⟩
  have hX_mean : ∫ x, X x ∂μ_f = 0 := by
    dsimp only [X]
    rw [integral_sub hY_int (integrable_const μ_Y), integral_const, probReal_univ, one_smul]
    dsimp only [μ_Y]
    ring
  have habs_br : |b_r| = b_r := abs_of_nonneg hb_nn
  have hθt_abs : (|b_r| / (2 * κ_lsi)) * |t| < 1 := by rwa [habs_br]
  have hlsi_aff : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      (s ^ 2 / (2 * κ_lsi)) *
        ∫ x, ((σ_base_sq + b_r * μ_Y) + b_r * X x) * Real.exp (s * X x) ∂μ_f := fun s ↦ by
    have hpt : (fun x : Ω_f ↦ ((σ_base_sq + b_r * μ_Y) + b_r * X x) * Real.exp (s * X x)) =
        fun x ↦ (σ_base_sq + b_r * Y x) * Real.exp (s * X x) := by
      funext x; dsimp only [X]; ring
    rw [hpt]
    exact hlsi_sb s
  have h1 := affine_carre_du_champ_lsi_subgamma_mgf_le μ_f hX_m hκ hX_b hX_mean hlsi_aff hθt_abs
  rw [habs_br] at h1
  have hθ_neg : (|b_r| / (2 * κ_lsi)) * |-t| < 1 := by rw [abs_neg]; exact hθt_abs
  have h2 := affine_carre_du_champ_lsi_subgamma_mgf_le μ_f hX_m hκ hX_b hX_mean hlsi_aff hθ_neg
  have hfun_neg : (fun x : Ω_f ↦ Real.exp (-t * X x)) = fun x ↦ Real.exp (t * (μ_Y - Y x)) := by
    funext x; dsimp only [X]; congr 1; ring
  have hsq_neg : (-t) ^ 2 = t ^ 2 := by ring
  rw [hfun_neg, habs_br, abs_neg, hsq_neg] at h2
  exact ⟨h1, h2⟩

/-- **`CSALS3b` (`ballCondExpect_plaqCubeCellField_deficit_bounds_and_increment`).**
    Directly on `LatticeGaugeModel4D`, for any continuous class-like plaquette observable `s` with
    `0 < s 1` and `∀ u, |s u| ≤ s 1`:
    1. Pointwise plaquette-cube deficit `1 - plaqCubeCellField s z U` lies in `[0, 2]`;
    2. Conditional deficit `ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U`
       equals `1 - ballCondExpect G s β M r z (plaqCubeCellField s z) U` and lies in `[0, 2]`;
    3. Every shell increment `ballCondExpect_r(ψ_z)(U) - ballCondExpect_{r+1}(ψ_z)(W)` equals the
       negated deficit increment `ballCondExpect_{r+1}(1 - ψ_z)(W) - ballCondExpect_r(1 - ψ_z)(U)`.
-/
theorem ballCondExpect_plaqCubeCellField_deficit_bounds_and_increment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_abs : ∀ u : G, |s u| ≤ s 1) (hs1_pos : 0 < s 1)
    (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ) (z : Site4D (cube4 M))
    (U W : Link4D (cube4 M) → G) :
    (0 ≤ 1 - plaqCubeCellField s z U ∧ 1 - plaqCubeCellField s z U ≤ 2) ∧
    (ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U =
      1 - ballCondExpect G s β M r z (plaqCubeCellField s z) U ∧
      0 ≤ ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U ∧
      ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U ≤ 2) ∧
    (ballCondExpect G s β M r z (plaqCubeCellField s z) U -
      ballCondExpect G s β M (r + 1) z (plaqCubeCellField s z) W =
        ballCondExpect G s β M (r + 1) z (fun U' ↦ 1 - plaqCubeCellField s z U') W -
          ballCondExpect G s β M r z (fun U' ↦ 1 - plaqCubeCellField s z U') U) := by
  have hψ_cont : Continuous (plaqCubeCellField s z) := continuous_plaqCubeCellField hs z
  have hψ_le1 : ∀ V : Link4D (cube4 M) → G, |plaqCubeCellField s z V| ≤ 1 :=
    fun V ↦ abs_plaqCubeCellField_le s hs_abs hs1_pos z V
  have haff_eq : ∀ (k : ℕ) (V : Link4D (cube4 M) → G),
      ballCondExpect G s β M k z (fun U' ↦ 1 - plaqCubeCellField s z U') V =
        1 - ballCondExpect G s β M k z (plaqCubeCellField s z) V := fun k V ↦ by
    have hfun : (fun U' : Link4D (cube4 M) → G ↦ 1 - plaqCubeCellField s z U') =
        fun U' ↦ 1 + (-1 : ℝ) * plaqCubeCellField s z U' := by
      funext U'; ring
    rw [hfun, ballCondExpect_affine G hs β z hψ_cont 1 (-1) V]
    ring
  have hb_abs1 : |ballCondExpect G s β M r z (plaqCubeCellField s z) U| ≤ 1 :=
    abs_ballCondExpect_le G hs β M r z hψ_cont hψ_le1 U
  obtain ⟨hU_lo, hU_hi⟩ := abs_le.mp (hψ_le1 U)
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb_abs1
  refine ⟨⟨by linarith, by linarith⟩, ⟨haff_eq r U, ?_, ?_⟩, ?_⟩
  · rw [haff_eq r U]; linarith
  · rw [haff_eq r U]; linarith
  · rw [haff_eq (r + 1) W, haff_eq r U]; ring

/-! ## Section 4 (`CSALS4`). `(1/18) I` Curved Fibre Weld & Small-Field Sub-Gamma Transfer -/

/-- **`CSALS4a` (`curved_fibre_one_eighteenth_affine_subgamma_mgf`).**
    At `CSHM1b`'s curved single-shell fibre floor `κ_lsi = (1 / 18) * β_eff` (`0 < β_eff`), an
    affine carré-du-champ Log-Sobolev inequality with proxy `σ₀_sq + b₁ * X` yields
    `∫ exp(t * X) ∂μ_f ≤ exp(((9 * σ₀_sq / β_eff) * t ^ 2) / (1 - (9 * |b₁| / β_eff) * |t|))`
    whenever `(9 * |b₁| / β_eff) * |t| < 1`. -/
theorem curved_fibre_one_eighteenth_affine_subgamma_mgf
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X β_eff σ₀_sq b₁ : ℝ} (hβ : 0 < β_eff)
    (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_18 : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      (9 * s ^ 2 / β_eff) * ∫ x, (σ₀_sq + b₁ * X x) * Real.exp (s * X x) ∂μ_f)
    {t : ℝ} (hθt : (9 * |b₁| / β_eff) * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤
      Real.exp (((9 * σ₀_sq / β_eff) * t ^ 2) / (1 - (9 * |b₁| / β_eff) * |t|)) := by
  have hκ : 0 < (1 / 18 : ℝ) * β_eff := by positivity
  have hrw_c : σ₀_sq / (2 * ((1 / 18 : ℝ) * β_eff)) = 9 * σ₀_sq / β_eff := by
    field_simp [hβ.ne']; ring
  have hrw_θ : |b₁| / (2 * ((1 / 18 : ℝ) * β_eff)) = 9 * |b₁| / β_eff := by
    field_simp [hβ.ne']; ring
  have h1 := affine_carre_du_champ_lsi_subgamma_mgf_le μ_f hX_m (κ_lsi := (1 / 18 : ℝ) * β_eff)
    hκ hX_b hmean (fun s ↦ by
      have hs_eq : s ^ 2 / (2 * ((1 / 18 : ℝ) * β_eff)) = 9 * s ^ 2 / β_eff := by
        field_simp [hβ.ne']; ring
      rw [hs_eq]
      exact hlsi_18 s)
    (by rwa [hrw_θ])
  rwa [hrw_c, hrw_θ] at h1

/-- **`CSALS4b` (`smallField_indicator_mgf_of_extended_subgamma`).**
    **Sub-Gamma Bernstein Upgrade of `SCFE3` (`smallField_indicator_mgf_of_extended_subgaussian`):**
    Transfers a global **sub-Gamma Bernstein** MGF bound `exp(c * t ^ 2 / (1 - θ * |t|))` on a
    strongly-convex extended weight `w_ext` (`SCFE2`) to the small-field indicator MGF on the true
    weight `w_true` whenever `w_true = w_ext` on `G_sf`, `∫_{G_sfᶜ} w_ext ≤ η_ext * Z_ext`
    (`η_ext ≤ 1 / 2`), and `|μ_true - μ_ext| ≤ δ_μ`. -/
theorem smallField_indicator_mgf_of_extended_subgamma
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w_true w_ext X : Ω → ℝ) (G_sf : Set Ω) (hG : MeasurableSet G_sf)
    {Z_true Z_ext μ_true μ_ext η_ext δ_μ c θ t : ℝ}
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
    (hsubgamma : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ) / Z_ext ≤
      Real.exp (c * t ^ 2 / (1 - θ * |t|))) :
    (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ) / Z_true ≤
      2 * Real.exp (|t| * δ_μ + c * t ^ 2 / (1 - θ * |t|)) := by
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
  have hint_sg : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ) ≤
      Z_ext * Real.exp (c * t ^ 2 / (1 - θ * |t|)) :=
    ((div_le_iff₀ hZe_pos).mp hsubgamma).trans_eq (mul_comm _ _)
  rw [div_le_iff₀ hZt_pos]
  calc (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ)
      ≤ Real.exp (|t| * δ_μ) * (Z_ext * Real.exp (c * t ^ 2 / (1 - θ * |t|))) :=
        hnum_le.trans (mul_le_mul_of_nonneg_left hint_sg (Real.exp_pos _).le)
    _ ≤ Real.exp (|t| * δ_μ) * ((2 * Z_true) * Real.exp (c * t ^ 2 / (1 - θ * |t|))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hZe_le_2Zt (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 2 * Real.exp (|t| * δ_μ + c * t ^ 2 / (1 - θ * |t|)) * Z_true := by
        rw [Real.exp_add]; ring

/-! ## Section 5 (`CSALS5`). Exact 4D `r⁻⁹` Shell Cumulant Telescoping & Bernstein Pole Bounds -/

private lemma inv_succ_pow_nine_le_eight_inv_sub {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ^ 9 ≤ (1 / 8 : ℝ) * (1 / u ^ 8 - 1 / (u + 1) ^ 8) := by
  have hu1 : 0 < u + 1 := by linarith
  have hden : 0 < u ^ 8 * (u + 1) ^ 9 := by positivity
  have hbin : 8 * u ^ 8 ≤ ((u + 1) ^ 8 - u ^ 8) * (u + 1) := by
    have hid : ((u + 1) ^ 8 - u ^ 8) * (u + 1) - 8 * u ^ 8 =
        36 * u ^ 7 + 84 * u ^ 6 + 126 * u ^ 5 + 126 * u ^ 4 +
          84 * u ^ 3 + 36 * u ^ 2 + 9 * u + 1 := by ring
    have hpos : 0 ≤ 36 * u ^ 7 + 84 * u ^ 6 + 126 * u ^ 5 + 126 * u ^ 4 +
        84 * u ^ 3 + 36 * u ^ 2 + 9 * u + 1 := by positivity
    linarith
  have hdiff : (1 / 8 : ℝ) * (1 / u ^ 8 - 1 / (u + 1) ^ 8) - 1 / (u + 1) ^ 9 =
      (((u + 1) ^ 8 - u ^ 8) * (u + 1) - 8 * u ^ 8) / (8 * u ^ 8 * (u + 1) ^ 9) := by
    field_simp [hu.ne', hu1.ne']
  have hnn : 0 ≤ (((u + 1) ^ 8 - u ^ 8) * (u + 1) - 8 * u ^ 8) /
      (8 * u ^ 8 * (u + 1) ^ 9) :=
    div_nonneg (by linarith) (by positivity)
  linarith

private lemma tail_inv_pow_nine_sum_le {R : ℕ} (hR : 1 ≤ R) (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 / ((R + (j + 1) : ℝ)) ^ 9) ≤ (1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR)
  have htelesc : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        ((1 / ((R + j : ℝ)) ^ 8) - (1 / ((R + (j + 1) : ℝ)) ^ 8)) =
      1 / (R : ℝ) ^ 8 - 1 / ((R + m : ℝ)) ^ 8 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc ∑ j ∈ Finset.range M, (1 / ((R + (j + 1) : ℝ)) ^ 9)
      ≤ ∑ j ∈ Finset.range M,
          (1 / 8 : ℝ) * ((1 / ((R + j : ℝ)) ^ 8) - (1 / ((R + (j + 1) : ℝ)) ^ 8)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : (R + (j + 1) : ℝ) = (R + j : ℝ) + 1 := by ring
        rw [h1]
        exact inv_succ_pow_nine_le_eight_inv_sub (by positivity)
    _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range M,
          ((1 / ((R + j : ℝ)) ^ 8) - (1 / ((R + (j + 1) : ℝ)) ^ 8)) := by
        rw [← Finset.mul_sum]
    _ = (1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8 - 1 / ((R + M : ℝ)) ^ 8) := by rw [htelesc M]
    _ ≤ (1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8) := by
        have hpos : 0 ≤ 1 / ((R + M : ℝ)) ^ 8 := by positivity
        linarith

/-- **`CSALS5a` (`fourD_shell_inv_pow_nine_sum_le_nine_eighths`).**
    **Horizon-Uniform & Radius-Uniform 4D `r⁻⁹` Shell Sum Bound:** for **every** `1 ≤ R` and
    **every** shell horizon `N_shells : ℕ`,
    `(R : ℝ) ^ 8 * ∑ k ∈ Finset.range N_shells, (1 / ((R + k : ℝ)) ^ 9) ≤ 9 / 8`. -/
theorem fourD_shell_inv_pow_nine_sum_le_nine_eighths
    {R : ℕ} (hR : 1 ≤ R) (N_shells : ℕ) :
    (R : ℝ) ^ 8 * ∑ k ∈ Finset.range N_shells, (1 / ((R + k : ℝ)) ^ 9) ≤ 9 / 8 := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR)
  have hR_ge1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  cases N_shells with
  | zero => simp; norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have htail := tail_inv_pow_nine_sum_le hR M
    have hcast : (∑ k ∈ Finset.range M, 1 / ((R : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 9) =
        ∑ j ∈ Finset.range M, (1 / ((R + (j + 1) : ℝ)) ^ 9) :=
      Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    rw [hcast]
    have h0 : (R : ℝ) ^ 8 * (1 / (R : ℝ) ^ 9) = 1 / (R : ℝ) := by
      field_simp [hR_pos.ne']
    have h0_le1 : 1 / (R : ℝ) ≤ 1 := div_le_one_of_le₀ hR_ge1 hR_pos.le
    have h1 : (R : ℝ) ^ 8 * ((1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8)) = 1 / 8 := by
      field_simp [hR_pos.ne']
    calc (R : ℝ) ^ 8 *
            ((∑ j ∈ Finset.range M, 1 / ((R + (j + 1) : ℝ)) ^ 9) + 1 / (R : ℝ) ^ 9)
        ≤ (R : ℝ) ^ 8 * ((1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8) + 1 / (R : ℝ) ^ 9) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (R : ℝ) ^ 8 * ((1 / 8 : ℝ) * (1 / (R : ℝ) ^ 8)) +
            (R : ℝ) ^ 8 * (1 / (R : ℝ) ^ 9) := by ring
      _ = 1 / 8 + 1 / (R : ℝ) := by rw [h1, h0]
      _ ≤ 9 / 8 := by linarith

/-- **`CSALS5b` (`fourD_shell_bernstein_pole_and_cumulant_sum_le`).**
    Under 4D shell scaling `c_sh k ≤ C_var / (β * (R + k) ^ 9)` and
    `θ_sh k ≤ C_pole / (β * (R + k) ^ 4)`, there exists an explicit `β_pole_var ≥ 1` (independent
    of `R` and `N_shells`) such that for **every** `β ≥ β_pole_var`, **every** `1 ≤ R`, **every**
    `N_shells : ℕ`, and **every** `[0, 1]`-valued shell weight `w_sh : ℕ → ℝ`:
    1. `∀ k < N_shells, θ_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ≤ 1 / 2` (uniform Bernstein pole);
    2. `∑ k ∈ Finset.range N_shells, 2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 ≤ log (5 / 4)`
       (uniform sub-Gamma cumulant budget). -/
theorem fourD_shell_bernstein_pole_and_cumulant_sum_le
    {C_pole C_var c_mgf : ℝ} (hCp : 0 ≤ C_pole) (hCv : 0 ≤ C_var) (hcm : 0 ≤ c_mgf) :
    ∃ β_pv : ℝ, 1 ≤ β_pv ∧
      ∀ {β : ℝ}, β_pv ≤ β →
      ∀ {R : ℕ}, 1 ≤ R →
      ∀ (N_shells : ℕ) (w_sh c_sh θ_sh : ℕ → ℝ),
      (∀ k < N_shells, 0 ≤ w_sh k ∧ w_sh k ≤ 1) →
      (∀ k < N_shells, c_sh k ≤ C_var / (β * ((R + k : ℝ)) ^ 9)) →
      (∀ k < N_shells, θ_sh k ≤ C_pole / (β * ((R + k : ℝ)) ^ 4)) →
      (∀ k < N_shells, θ_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ≤ 1 / 2) ∧
      (∑ k ∈ Finset.range N_shells,
          2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 ≤
        Real.log (5 / 4)) := by
  have hlog_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  refine ⟨max 1 (max (2 * C_pole * c_mgf)
    (9 * C_var * c_mgf ^ 2 / (4 * Real.log (5 / 4)))), le_max_left _ _,
    fun {β} hβ {R} hR N_shells w_sh c_sh θ_sh hw hc hθ ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_pole : 2 * C_pole * c_mgf ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ_var : 9 * C_var * c_mgf ^ 2 / (4 * Real.log (5 / 4)) ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR)
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hw0, hw1⟩ := hw k hk
    have hr_ge : (R : ℝ) ≤ R + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hpow4 : (R : ℝ) ^ 4 ≤ ((R + k : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hR_pos.le hr_ge 4
    have hr4_pos : 0 < ((R + k : ℝ)) ^ 4 := by positivity
    have hw_le : c_mgf * (R : ℝ) ^ 4 * w_sh k ≤ c_mgf * ((R + k : ℝ)) ^ 4 := by
      calc c_mgf * (R : ℝ) ^ 4 * w_sh k
          ≤ c_mgf * (R : ℝ) ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = c_mgf * (R : ℝ) ^ 4 := mul_one _
        _ ≤ c_mgf * ((R + k : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow4 hcm
    calc θ_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k)
        ≤ (C_pole / (β * ((R + k : ℝ)) ^ 4)) * (c_mgf * (R : ℝ) ^ 4 * w_sh k) :=
          mul_le_mul_of_nonneg_right (hθ k hk) (by positivity)
      _ ≤ (C_pole / (β * ((R + k : ℝ)) ^ 4)) * (c_mgf * ((R + k : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = C_pole * c_mgf / β := by
          field_simp [hβ_pos.ne', hr4_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hβ_pos]
          linarith
  · have hsum_le : ∑ k ∈ Finset.range N_shells,
        2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 ≤
        (2 * C_var * c_mgf ^ 2 / β) *
          ((R : ℝ) ^ 8 * ∑ k ∈ Finset.range N_shells, (1 / ((R + k : ℝ)) ^ 9)) := by
      have hrhs_eq : (2 * C_var * c_mgf ^ 2 / β) *
          ((R : ℝ) ^ 8 * ∑ k ∈ Finset.range N_shells, (1 / ((R + k : ℝ)) ^ 9)) =
          ∑ k ∈ Finset.range N_shells,
            (2 * C_var * c_mgf ^ 2 / β) * ((R : ℝ) ^ 8 * (1 / ((R + k : ℝ)) ^ 9)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hrhs_eq]
      refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      have hk : k < N_shells := Finset.mem_range.mp hk_mem
      obtain ⟨hw0, hw1⟩ := hw k hk
      have hsq_w : (w_sh k) ^ 2 ≤ 1 := by nlinarith
      have hsq_le : (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 ≤ c_mgf ^ 2 * (R : ℝ) ^ 8 := by
        calc (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2
            = c_mgf ^ 2 * (R : ℝ) ^ 8 * (w_sh k) ^ 2 := by ring
          _ ≤ c_mgf ^ 2 * (R : ℝ) ^ 8 * 1 :=
              mul_le_mul_of_nonneg_left hsq_w (by positivity)
          _ = c_mgf ^ 2 * (R : ℝ) ^ 8 := mul_one _
      set D_k : ℝ := ((R + k : ℝ)) ^ 9
      have hDk : D_k ≠ 0 :=
        (pow_pos (add_pos_of_pos_of_nonneg hR_pos (Nat.cast_nonneg k)) 9).ne'
      calc 2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2
          ≤ 2 * (C_var / (β * D_k)) *
              (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hc k hk) zero_le_two) (sq_nonneg _)
        _ ≤ 2 * (C_var / (β * D_k)) * (c_mgf ^ 2 * (R : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (2 * C_var * c_mgf ^ 2 / β) * ((R : ℝ) ^ 8 * (1 / D_k)) := by
            field_simp [hβ_pos.ne', hDk]
    have h98 := fourD_shell_inv_pow_nine_sum_le_nine_eighths hR N_shells
    have hcoef_le : (2 * C_var * c_mgf ^ 2 / β) * (9 / 8) ≤ Real.log (5 / 4) := by
      have hrw : (2 * C_var * c_mgf ^ 2 / β) * (9 / 8) =
          (9 * C_var * c_mgf ^ 2) / (4 * β) := by ring
      rw [hrw, div_le_iff₀ (by positivity : 0 < 4 * β)]
      have hmul := (div_le_iff₀ (by positivity : 0 < 4 * Real.log (5 / 4))).mp hβ_var
      nlinarith
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left h98 (by positivity)).trans hcoef_le)

end

end Aperanton.CurvedShellAffineLSISubGamma4D
