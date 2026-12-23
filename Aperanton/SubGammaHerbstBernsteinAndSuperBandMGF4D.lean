/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Sub-Gamma Quadratic Herbst Log-Sobolev Bernstein Bounds, Infinite-Horizon Super-Band Cutoffs,
# and Torus-Volume-Independent Outer-Variance `hoffB` Reduction
# (`Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D`)

Manual Wave-4 attack on `hoffB` (`ColdPairSpanningCutSetMGFHyp`), resolving the two structural
barriers remaining after `ReverseMartingaleShellMGF4D` (`RM0`–`RM7`) and
`ExteriorBandChessboardCutoff4D` (`EBC1`–`EBC5`):
1. **Free 4D Maxwell `χ²` finite-pole barrier (`Trap B-Foil-1`):** `CSHM2`
   (`herbst_lsi_subgaussian_mgf_le`) requires bounded gradient `|∇X|² ≤ L_lip²`, which fails on
   quadratic field-strength observables `X = F_{μν}² - E[F_{μν}²]` where `|∇X|² ≤ σ₀² + b₁ |X|`.
   Here we prove the exact zero-PDE **Sub-Gamma / Bernstein Quadratic Herbst Log-Sobolev Theorem
   (`SGHB1`)**, yielding `∫ exp(t * X) ∂μ_f ≤ exp(c * t² / (1 - θ * |t|))` for all `θ * |t| < 1`.
   Because the 4D shell-to-origin coupling gives `θ_r = O((β * r⁴)⁻¹)` while `|w_k| ≤ c_mgf * R⁴`,
   the pole ratio `θ_r * |w_k| ≤ C / β ≤ 1 / 2` holds **uniformly for all `R ≥ 1` and `r ≥ R`**!
2. **Torus-volume `K(m)` independence barrier:** `EBC5` capped the shell sum at `k < R`, whereas
   `ColdPairSpanningCutSetMGFHyp` quantifies over arbitrary torus schedules `K : ℕ → ℕ`. Here we
   construct the **expanding exterior band cutoff `superBandCutoff` (`SGHB2`)** with
   `6 * (R + k + 1)⁴` plaquettes, proving
   `exp(2 * c_mgf * R⁴) * ∑_{k < N_shells} ymExpect4D (1 - χ_exp k) ≤ 1`
   **uniformly across ALL `R ≥ 1` AND ALL horizons `N_shells`** (`4 * (R + N_shells + 1) ≤ M`),
   prove `ballCondExpect = ymExpect4D` already at half-torus radius `M / 2 ≤ r` (`SGHB3c`),
   and decouple the outer torus remainder via zero-mean Taylor-variance peel-off (`SGHB3`, `SGHB4`).

`W = 0`: Boucheron–Lugosi–Massart sub-Gamma Log-Sobolev differential inequality (2013), FILS
multi-plaquette chessboard (`SCHF1c`), and reverse-martingale conditional tower law.

## What this file proves

- `SGHB1` (`herbst_lsi_subgamma_bernstein_mgf_le`):
  On any probability space `(Ω_f, μ_f)`, if a bounded zero-mean observable `X` (`|X x| ≤ B_X`,
  `∫ X ∂μ_f = 0`) satisfies the quadratic Log-Sobolev inequality
  `s * ∫ X exp(s X) - (∫ exp(s X)) * log(∫ exp(s X)) ≤ c * s² * ∫ exp(s X) +
  θ * |s| * (s * ∫ X exp(s X))` (`0 ≤ c`, `0 ≤ θ`), then for every `t : ℝ` with `θ * |t| < 1`,
  `∫ x, exp(t * X x) ∂μ_f ≤ exp(c * t ^ 2 / (1 - θ * |t|))`.
- `SGHB2` (`superBandCutoff`, `superBandCutoff_sum_mul_exp_two_a_le_one_evenBox`):
  Continuous `[0, 1]` expanding exterior shell cutoff `superBandCutoff F ε_sf η₀ M R k` outside
  `ballLinkPred M (R + k + 1) 0` satisfying
  `exp(2 * (c_mgf * R ^ 4)) * ∑ k ∈ range N_shells, ymExpect4D (1 - superBandCutoff ... k) ≤ 1`
  at `β ≥ β_*` **uniformly in BOTH `R ≥ 1` AND `N_shells : ℕ`** whenever
  `4 * (R + N_shells + 1) ≤ M` on an even torus `M = 2 * n`.
- `SGHB3` (`exp_le_one_add_id_add_half_sq_exp_abs`,
  `annulusCondCentred_cutoff_mgf_with_outer_var_le`):
  For any finite shell horizon `n_cut : ℕ` (`1 ≤ R`), bounds
  `ymExpect4D (exp (a * |annulusCondCentred R (plaqCubeCellField s) 0|))` by
  `(1 + (a ^ 2 / 2) * exp (2 * a) * ymExpect4D (Δ_out ^ 2)) * (exp (∑ φ_pos) + exp (∑ φ_neg)) +
  exp (2 * a) * ∑_{k < R + n_cut} ymExpect4D (1 - χ k)` with **zero `M ≤ 2 R + n_cut` restriction**.
- `SGHB4` (`annulusCondCentred_superBand_mgf_le_five_of_subgamma`,
  `coldPair_mgf_above_beta_star_of_subgamma`):
  All-20-family master MGF bound (`≤ 5`) and `ColdPair` synthesis above `β_*` from single-shell
  Bernstein bounds `(c_r / (1 - θ_r * |t|))` on `{superBandCutoff > 0}` up to a mesoscopic cutoff
  `n_cut` plus outer conditional variance decay at `2 * R + n_cut`.

## What this file does not prove

It does not discharge the curved non-abelian single-shell quadratic Log-Sobolev hypothesis on
`ballCondExpect` from `wilsonAction4D` unconditionally, nor does it prove coldness of
`dyadicConfBase M₁ m`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CarrierSmallBallRate4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
open Aperanton.ReverseMartingaleShellMGF4D
open Aperanton.ExteriorBandChessboardCutoff4D

noncomputable section

/-! ## Section 1 (`SGHB1`). Sub-Gamma / Bernstein Quadratic Herbst Log-Sobolev Engine -/

private lemma hasDerivAt_mgf_bounded_sghb
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (s₀ : ℝ) :
    0 < ∫ x, Real.exp (s₀ * X x) ∂μ_f ∧
    HasDerivAt (fun s : ℝ ↦ ∫ x, Real.exp (s * X x) ∂μ_f)
      (∫ x, X x * Real.exp (s₀ * X x) ∂μ_f) s₀ := by
  obtain ⟨x₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ_f) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X x₀)).trans (hX_b x₀)
  have hint : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * X x)) μ_f := fun s ↦ by
    refine (integrable_const (Real.exp (|s| * B_X))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul s))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    exact (le_abs_self _).trans
      ((abs_mul s (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s)))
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

private lemma subgamma_herbst_pos_ray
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
  have hΛ := fun s ↦ hasDerivAt_mgf_bounded_sghb μ_f hX_m hX_b s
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

/-- **`SGHB1` (`herbst_lsi_subgamma_bernstein_mgf_le`).**
    **Sub-Gamma / Bernstein Quadratic Herbst Log-Sobolev Theorem (Zero PDEs, Finite Pole):**
    On any probability space `(Ω_f, μ_f)`, if a bounded zero-mean observable `X` (`|X x| ≤ B_X`,
    `∫ X ∂μ_f = 0`) satisfies the quadratic Log-Sobolev entropy inequality (`0 ≤ c`, `0 ≤ θ`)
      `s * ∫ X exp(s X) - (∫ exp(s X)) * log(∫ exp(s X)) ≤
        c * s² * ∫ exp(s X) + θ * |s| * (s * ∫ X exp(s X))`,
    then for every `t : ℝ` with `θ * |t| < 1`:
      `∫ x, exp(t * X x) ∂μ_f ≤ exp(c * t ^ 2 / (1 - θ * |t|))`. -/
theorem herbst_lsi_subgamma_bernstein_mgf_le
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
          have hx : s * -X x = -s * X x := by ring
          rw [hx]; ring
        rw [hfun, integral_neg]
        ring
      rw [habs_s, he2, he1] at hraw
      have hsq : (-s) ^ 2 = s ^ 2 := by ring
      rw [hsq] at hraw
      linarith
    have h1 := subgamma_herbst_pos_ray μ_f hX_m.neg hY_b hY_mean hY_lsi ht_pos hθt
    have hfun : (fun x : Ω_f ↦ Real.exp (-t * (-X) x)) = fun x ↦ Real.exp (t * X x) := by
      funext x; simp only [Pi.neg_apply]; congr 1; ring
    have hsq : (-t) ^ 2 = t ^ 2 := by ring
    rwa [hfun, hsq] at h1
  · simp
  · have habs_t : |t| = t := abs_of_pos hpos
    rw [habs_t] at hθt ⊢
    refine subgamma_herbst_pos_ray μ_f hX_m hX_b hmean (fun s hs ↦ ?_) hpos hθt
    have hraw := hlsi s
    rw [abs_of_pos hs] at hraw
    linarith

/-! ## Section 2 (`SGHB2`). Infinite-Horizon Expanding Exterior Band Cutoff (`6 * (R + k + 1)⁴`) -/

/-- Expanding continuous `[0, 1]` exterior band cutoff at shell `k` around radius `R`: reads only
    plaquettes in `[R + k + 3, 2 * R + 2 * k + 3]`, strictly outside `ballLinkPred M (R + k + 1) 0`,
    with cardinality at least `6 * (R + k + 1) ^ 4` whenever `4 * (R + k + 2) ≤ M`. -/
def superBandCutoff {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) (M R k : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) : ℝ :=
  extBandCutoff F ε_sf η₀ M (R + k + 1) (2 * R + 2 * k + 3) U

theorem continuous_superBandCutoff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ)
    (M R k : ℕ) [NeZero M] :
    Continuous (superBandCutoff F ε_sf η₀ M R k) :=
  continuous_extBandCutoff F ε_sf η₀ M (R + k + 1) (2 * R + 2 * k + 3)

theorem superBandCutoff_bounds {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) (M R k : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) :
    0 ≤ superBandCutoff F ε_sf η₀ M R k U ∧ superBandCutoff F ε_sf η₀ M R k U ≤ 1 :=
  extBandCutoff_bounds F ε_sf η₀ M (R + k + 1) (2 * R + 2 * k + 3) U

theorem superBandCutoff_congr_exterior {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε_sf η₀ : ℝ) {M R k : ℕ} [NeZero M]
    {U₁ U₂ : Link4D (cube4 M) → G}
    (hU : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + k + 1) 0 e → U₁ e = U₂ e) :
    superBandCutoff F ε_sf η₀ M R k U₁ = superBandCutoff F ε_sf η₀ M R k U₂ :=
  extBandCutoff_congr_exterior F ε_sf η₀ hU

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  have hid : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

/-- **`SGHB2` (`superBandCutoff_sum_mul_exp_two_a_le_one_evenBox`).**
    **Horizon-Uniform All-20-Family Exterior Band Tail Bound:** for every
    `FaithfulGaugeCarrier G d`, `0 < ε_sf`, `0 < η₀`, and `0 ≤ c_mgf`, there exists `β_* ≥ 1`
    (independent of `R`, `N_shells`, and `M`) such that for ALL `β ≥ β_*`, ALL `R ≥ 1`, ALL
    `N_shells : ℕ`, and ALL even `M = 2 * n` with `4 * (R + N_shells + 1) ≤ M`,
    `exp (2 * (c_mgf * R ^ 4)) * ∑ k ∈ range N_shells, ymExpect4D (1 - superBandCutoff .. k) ≤ 1`.
-/
theorem superBandCutoff_sum_mul_exp_two_a_le_one_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε_sf η₀ c_mgf : ℝ} (hε : 0 < ε_sf) (hη : 0 < η₀) (hc_mgf : 0 ≤ c_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ {β : ℝ}, β_star ≤ β →
      ∀ {n M R N_shells : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      4 * (R + N_shells + 1) ≤ M →
        Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
          (∑ k ∈ Finset.range N_shells, ymExpect4D G F.wilsonPlaq β (cube4 M)
            (fun U ↦ 1 - superBandCutoff F ε_sf η₀ M R k U)) ≤ 1 := by
  obtain ⟨C_rate, hCr1, hEBC4⟩ := extBandCutoff_one_sub_expect_le_evenBox F
  set c_exp : ℝ := η₀ * ε_sf / 48
  have hc_exp_pos : 0 < c_exp := by positivity
  set p_pow : ℕ := 8 * Module.finrank ℝ F.lieAlg
  have hlim : Tendsto (fun β : ℝ ↦
      (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 5) / β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ ↦ (Real.log C_rate + c_mgf + 5) / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun β : ℝ ↦ (p_pow : ℝ) * (Real.log β / β)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (p_pow : ℝ)
    have heq : (fun β : ℝ ↦ (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 5) / β) =ᶠ[atTop]
        fun β : ℝ ↦ (Real.log C_rate + c_mgf + 5) / β + (p_pow : ℝ) * (Real.log β / β) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ0
      field_simp [hβ0.ne']
      ring
    simpa using (h1.add h2).congr' heq.symm
  have hev := (hlim.eventually (gt_mem_nhds hc_exp_pos)).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨β_star, hβ_all⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max β_star 1, le_max_right β_star 1,
    fun {β} hβ_ge {n M R N_shells} _ hMn _hR1 hM_big ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_right β_star 1).trans hβ_ge
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hdiv_lt : (Real.log C_rate + (p_pow : ℝ) * Real.log β + c_mgf + 5) / β < c_exp :=
    (hβ_all β ((le_max_left β_star 1).trans hβ_ge)).1
  have hrate : Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp ≤ -(c_mgf + 5) := by
    have := (div_lt_iff₀ hβ_pos).mp hdiv_lt
    linarith
  have hbase_pos : 0 < C_rate * β ^ p_pow :=
    mul_pos (lt_of_lt_of_le zero_lt_one hCr1) (pow_pos hβ_pos _)
  have hlog_base : Real.log (C_rate * β ^ p_pow) = Real.log C_rate + (p_pow : ℝ) * Real.log β := by
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hCr1).ne' (pow_pos hβ_pos _).ne', Real.log_pow]
  have hterm : ∀ k ∈ Finset.range N_shells,
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ 1 - superBandCutoff F ε_sf η₀ M R k U) ≤
      Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
        (24 * Real.exp (-30) * (Real.exp (-30)) ^ k) := by
    intro k hk
    have hk_lt : k < N_shells := Finset.mem_range.mp hk
    have h2M : 2 * ((R + k + 1) + 2 + (R + k + 1)) ≤ M := by omega
    have hcard6 : 6 * (R + k + 1) ^ 4 ≤
        (extBandPlaqs M (R + k + 1) (2 * R + 2 * k + 3)).card := by
      have heq_out : (R + k + 1) + 1 + (R + k + 1) = 2 * R + 2 * k + 3 := by omega
      rw [← heq_out]
      exact six_mul_pow_four_le_card_extBandPlaqs (by omega : 1 ≤ R + k + 1) h2M
    set K := (extBandPlaqs M (R + k + 1) (2 * R + 2 * k + 3)).card
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hcard6
    have hE := hEBC4 hMn hβ1 hε hη hK_pos
    have hrew : (C_rate * β ^ p_pow) ^ K * Real.exp (-β * c_exp * (K : ℝ)) =
        Real.exp ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) := by
      have hp : (C_rate * β ^ p_pow) ^ K = Real.exp ((K : ℝ) * Real.log (C_rate * β ^ p_pow)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      rw [hp, hlog_base, ← Real.exp_add]
      congr 1; ring
    have hK_split : 6 * (R : ℝ) ^ 4 + 6 * ((k : ℝ) + 1) ≤ (K : ℝ) := by
      have hcast : 6 * ((R : ℝ) + (k : ℝ) + 1) ^ 4 ≤ (K : ℝ) := by exact_mod_cast hcard6
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hk_pow : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 4 := by
        calc (k : ℝ) + 1 = ((k : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hk1_ge1 (by omega)
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      have hbinom : (R : ℝ) ^ 4 + ((k : ℝ) + 1) ^ 4 ≤ ((R : ℝ) + (k : ℝ) + 1) ^ 4 := by
        have hd : ((R : ℝ) + (k : ℝ) + 1) ^ 4 - ((R : ℝ) ^ 4 + ((k : ℝ) + 1) ^ 4) =
            4 * (R : ℝ) ^ 3 * ((k : ℝ) + 1) + 6 * (R : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 +
              4 * (R : ℝ) * ((k : ℝ) + 1) ^ 3 := by ring
        have hpos_rhs : 0 ≤ 4 * (R : ℝ) ^ 3 * ((k : ℝ) + 1) +
            6 * (R : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 +
              4 * (R : ℝ) * ((k : ℝ) + 1) ^ 3 := by positivity
        linarith
      linarith
    have hexp_K : Real.exp ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) ≤
        Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4)) + (-30 * ((k : ℝ) + 1))) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ) ≤
          -(c_mgf + 5) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg K)
      have h2 : -(c_mgf + 5) * (K : ℝ) ≤
          -(c_mgf + 5) * (6 * (R : ℝ) ^ 4 + 6 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonpos_left hK_split (by linarith)
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) ^ 4 := by positivity
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith
    have hexp_k : Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4)) + (-30 * ((k : ℝ) + 1))) =
        Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
          (Real.exp (-30) * (Real.exp (-30)) ^ k) := by
      rw [Real.exp_add, mul_add, Real.exp_add, mul_one,
        show -30 * (k : ℝ) = (k : ℝ) * (-30) by ring, Real.exp_nat_mul]
      ring
    calc ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ 1 - superBandCutoff F ε_sf η₀ M R k U)
        ≤ 24 * (C_rate * β ^ p_pow) ^ K * Real.exp (-β * c_exp * (K : ℝ)) := hE
      _ = 24 * Real.exp
            ((Real.log C_rate + (p_pow : ℝ) * Real.log β - β * c_exp) * (K : ℝ)) := by
          rw [mul_assoc, hrew]
      _ ≤ 24 * Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4)) + (-30 * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hexp_K (by norm_num)
      _ = Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
            (24 * Real.exp (-30) * (Real.exp (-30)) ^ k) := by
          rw [hexp_k]; ring
  have hsum_le : (∑ k ∈ Finset.range N_shells, ymExpect4D G F.wilsonPlaq β (cube4 M)
      (fun U ↦ 1 - superBandCutoff F ε_sf η₀ M R k U)) ≤
      Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
        ((24 * Real.exp (-30)) * ∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k) := by
    calc _ ≤ ∑ k ∈ Finset.range N_shells,
            Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
              (24 * Real.exp (-30) * (Real.exp (-30)) ^ k) := Finset.sum_le_sum hterm
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have he30_le : Real.exp (-30) ≤ 1 / 31 := by
    have h31 : (31 : ℝ) ≤ Real.exp 30 := by linarith [Real.add_one_le_exp (30 : ℝ)]
    have hprod : Real.exp (-30 : ℝ) * Real.exp 30 = 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h31 (Real.exp_pos (-30 : ℝ)).le
    rw [hprod] at hmul
    linarith
  have hgeom := geom_sum_le_inv_one_sub (Real.exp_pos (-30)).le (by linarith) N_shells
  have htail_le_one : (24 * Real.exp (-30)) *
      (∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k) ≤ 1 := by
    have h1_sub : (30 : ℝ) / 31 ≤ 1 - Real.exp (-30) := by linarith
    have hinv_le : 1 / (1 - Real.exp (-30)) ≤ 31 / 30 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-30))]
      linarith
    calc (24 * Real.exp (-30)) * (∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k)
        ≤ (24 * (1 / 31)) * (31 / 30) :=
          mul_le_mul (by linarith) (hgeom.trans hinv_le)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _) (by norm_num)
      _ = 4 / 5 := by norm_num
      _ ≤ 1 := by norm_num
  have hmul_all := mul_le_mul_of_nonneg_left hsum_le
    (Real.exp_pos (2 * (c_mgf * (R : ℝ) ^ 4))).le
  have hcancel : Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
      Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
        (∑ k ∈ Finset.range N_shells, ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ 1 - superBandCutoff F ε_sf η₀ M R k U))
      ≤ Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
          (Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4))) *
            ((24 * Real.exp (-30)) *
              ∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k)) := hmul_all
    _ = (Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
          Real.exp (-(2 * (c_mgf * (R : ℝ) ^ 4)))) *
          ((24 * Real.exp (-30)) *
            ∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k) := by ring
    _ = (24 * Real.exp (-30)) *
          ∑ k ∈ Finset.range N_shells, (Real.exp (-30)) ^ k := by rw [hcancel, one_mul]
    _ ≤ 1 := htail_le_one

/-! ## Section 3 (`SGHB3`, `SGHB4`). Finite-Horizon Shell + Outer-Variance MGF & `ColdPair` Weld -/

/-- **`SGHB3a` (`exp_le_one_add_id_add_half_sq_exp_abs`).**
    Second-order exponential Taylor bound valid on all of `ℝ`:
    `exp u ≤ 1 + u + (u ^ 2 / 2) * exp |u|`. -/
theorem exp_le_one_add_id_add_half_sq_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let h : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 * Real.exp x - Real.exp x
    have hh_deriv : ∀ x : ℝ,
        HasDerivAt h ((1 - Real.exp x + x * Real.exp x) + x ^ 2 / 2 * Real.exp x) x := by
      intro x
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have h1 := ((hasDerivAt_id x).pow 2).div_const 2
        exact h1.congr_deriv (by dsimp only [id]; ring)
      have hprod : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 * Real.exp y)
          (x * Real.exp x + x ^ 2 / 2 * Real.exp x) x := hsq.mul (Real.hasDerivAt_exp x)
      have h1x : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (zero_add 1)
      exact ((h1x.add hprod).sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hh_deriv x).deriv]
      have h1 := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      have hprod : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hprod, add_mul] at hmul
      have hterm1 : 0 ≤ 1 - Real.exp x + x * Real.exp x := by linarith
      have hterm2 : 0 ≤ x ^ 2 / 2 * Real.exp x :=
        mul_nonneg (div_nonneg (sq_nonneg x) zero_le_two) (Real.exp_pos x).le
      linarith
    have h0 : h 0 ≤ h u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    dsimp only [h] at h0
    simp only [Real.exp_zero, zero_pow two_ne_zero, zero_div, zero_mul, add_zero, sub_self] at h0
    linarith
  · set y : ℝ := -u
    have hy : 0 ≤ y := by dsimp only [y]; linarith
    let k : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hk_deriv : ∀ x : ℝ, HasDerivAt k (-1 + x + Real.exp (-x)) x := by
      intro x
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) x x := by
        have h1 := ((hasDerivAt_id x).pow 2).div_const 2
        exact h1.congr_deriv (by dsimp only [id]; ring)
      have h1x : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hexp_neg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-x)) x := by
        have hc := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
        exact (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact ((h1x.add hsq).sub hexp_neg).congr_deriv (by ring)
    have hmono : MonotoneOn k (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hk_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hk_deriv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
    have h0 : k 0 ≤ k y := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp only [k, y] at h0
    simp only [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div, sub_zero, add_zero,
      sub_self, neg_neg] at h0
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have hsq_le : u ^ 2 / 2 * 1 ≤ u ^ 2 / 2 * Real.exp |u| :=
      mul_le_mul_of_nonneg_left hexp_ge1 (div_nonneg (sq_nonneg u) zero_le_two)
    have hy2 : (-u) ^ 2 = u ^ 2 := by ring
    rw [hy2] at h0
    linarith

private lemma annulusCondCentred_eq_shells_add_outer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R n_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (U : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R ψ 0 U =
      (ballCondExpect G s β M (R + (R + n_cut)) 0 (ψ 0) U -
        ymExpect4D G s β (cube4 M) (ψ 0)) +
      ∑ k ∈ Finset.range (R + n_cut), annShellWeight R k *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U) := by
  rw [annulusCondCentred_eq_outer_add_weighted_increments G s β hR ψ 0 U]
  have htel : ∀ m : ℕ,
      ballCondExpect G s β M (R + R) 0 (ψ 0) U -
        ballCondExpect G s β M (R + R + m) 0 (ψ 0) U =
      ∑ j ∈ Finset.range m,
        (ballCondExpect G s β M (R + R + j) 0 (ψ 0) U -
          ballCondExpect G s β M (R + R + j + 1) 0 (ψ 0) U) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hsplit : ballCondExpect G s β M (R + R) 0 (ψ 0) U - fieldMean s β (cube4 M) ψ =
      (ballCondExpect G s β M (R + (R + n_cut)) 0 (ψ 0) U -
        ymExpect4D G s β (cube4 M) (ψ 0)) +
      ∑ j ∈ Finset.range n_cut,
        (ballCondExpect G s β M (R + R + j) 0 (ψ 0) U -
          ballCondExpect G s β M (R + R + j + 1) 0 (ψ 0) U) := by
    have hm : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ 0) := rfl
    have he : R + (R + n_cut) = R + R + n_cut := by omega
    rw [hm, he, ← htel n_cut]
    ring
  rw [hsplit, Finset.sum_range_add]
  have h1 : (∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) *
      (ballCondExpect G s β M (R + i.1) 0 (ψ 0) U -
        ballCondExpect G s β M (R + (i.1 + 1)) 0 (ψ 0) U)) =
      ∑ k ∈ Finset.range R, annShellWeight R k *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ ((k : ℝ) + 1) / (R : ℝ) *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + (k + 1)) 0 (ψ 0) U)) R]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < R := Finset.mem_range.mp hk
    simp only [annShellWeight, hlt, ↓reduceIte]
    have e : R + (k + 1) = R + k + 1 := by omega
    rw [e]
  have h2 : (∑ j ∈ Finset.range n_cut,
      (ballCondExpect G s β M (R + R + j) 0 (ψ 0) U -
        ballCondExpect G s β M (R + R + j + 1) 0 (ψ 0) U)) =
      ∑ j ∈ Finset.range n_cut, annShellWeight R (R + j) *
        (ballCondExpect G s β M (R + (R + j)) 0 (ψ 0) U -
          ballCondExpect G s β M (R + (R + j) + 1) 0 (ψ 0) U) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge : ¬ (R + j < R) := by omega
    simp only [annShellWeight, hge, ↓reduceIte, one_mul]
    have e : R + R + j = R + (R + j) := by omega
    rw [e]
  rw [h1, h2]
  ring

private lemma one_sub_prod_le_sum_sghb {m : ℕ} (χ : ℕ → ℝ)
    (h0 : ∀ k < m, 0 ≤ χ k) (h1 : ∀ k < m, χ k ≤ 1) :
    1 - (∏ k ∈ Finset.range m, χ k) ≤ ∑ k ∈ Finset.range m, (1 - χ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hih := ih (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ h1 k (Nat.lt_succ_of_lt hk))
    have hprod_le1 : ∏ k ∈ Finset.range m, χ k ≤ 1 :=
      Finset.prod_le_one₀
        (fun k hk ↦ h0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        (fun k hk ↦ h1 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hxm1 : χ m ≤ 1 := h1 m (Nat.lt_succ_self m)
    have hnonneg : 0 ≤ (1 - ∏ k ∈ Finset.range m, χ k) * (1 - χ m) :=
      mul_nonneg (sub_nonneg.mpr hprod_le1) (sub_nonneg.mpr hxm1)
    linarith

/-- **`SGHB3b` (`annulusCondCentred_cutoff_mgf_with_outer_var_le`).**
    Torus-volume-independent shell + outer-variance MGF bound at any finite horizon `n_cut : ℕ`
    (with NO `M ≤ 2 * R + n_cut` hypothesis). -/
theorem annulusCondCentred_cutoff_mgf_with_outer_var_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) {M R n_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (φ_pos φ_neg : ℕ → ℝ) (χ : ℕ → (Link4D (cube4 M) → G) → ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (hχ_cont : ∀ k < R + n_cut, Continuous (χ k))
    (hχ_nn : ∀ k < R + n_cut, ∀ U, 0 ≤ χ k U)
    (hχ_le1 : ∀ k < R + n_cut, ∀ U, χ k U ≤ 1)
    (hχ_ext : ∀ k < R + n_cut, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + k + 1) 0 e → U₁ e = U₂ e) →
        χ k U₁ = χ k U₂)
    (hcond_pos : ∀ k < R + n_cut, ∀ W : Link4D (cube4 M) → G,
      χ k W * ballCondExpect G s β M (R + k + 1) 0
        (fun U ↦ Real.exp ((a * annShellWeight R k) *
          (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) W ≤
        χ k W * Real.exp (φ_pos k))
    (hcond_neg : ∀ k < R + n_cut, ∀ W : Link4D (cube4 M) → G,
      χ k W * ballCondExpect G s β M (R + k + 1) 0
        (fun U ↦ Real.exp ((-(a * annShellWeight R k)) *
          (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) W ≤
        χ k W * Real.exp (φ_neg k)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) ≤
      (1 + a ^ 2 / 2 * Real.exp (2 * a) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U -
            ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)) ^ 2)) *
        (Real.exp (∑ k ∈ Finset.range (R + n_cut), φ_pos k) +
          Real.exp (∑ k ∈ Finset.range (R + n_cut), φ_neg k)) +
      Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut),
        ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ k U) := by
  have hψ : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField s z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hann_cont : Continuous (annulusCondCentred G s β M R (plaqCubeCellField s) 0) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hX2 : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G hs β M R 0 0 (plaqCubeCellField s) hψ
      (fun x v W ↦ plaqCubeCellField_shift s x v W) U).2.2.2 habs hs1
  let Δ_out : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U -
      ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)
  have hΔ_cont : Continuous Δ_out :=
    ((continuous_ballCondExpect G hs β M (R + (R + n_cut)) 0 (hψ 0)).2).sub continuous_const
  have hΔ_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + (R + n_cut)) 0 e → U₁ e = U₂ e) →
        Δ_out U₁ = Δ_out U₂ := fun U₁ U₂ hU ↦ by
    dsimp only [Δ_out]
    rw [ballCondExpect_congr_exterior G s β 0 (plaqCubeCellField s 0) hU]
  have hΔ_mean : ymExpect4D G s β (cube4 M) Δ_out = 0 := by
    have hsub : Δ_out = fun U ↦
        ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U +
          (-ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)) := by
      funext U; dsimp only [Δ_out]; ring
    rw [hsub,
      ymExpect4D_add G hs β (cube4 M)
        (F := ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0))
        (F' := fun _ ↦ -ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0))
        ((continuous_ballCondExpect G hs β M (R + (R + n_cut)) 0 (hψ 0)).2) continuous_const,
      ymExpect4D_ballCondExpect_eq G hs β 0 (hψ 0),
      ymExpect4D_const G hs β (cube4 M)]
    ring
  have hψ_le1 : ∀ U : Link4D (cube4 M) → G, |plaqCubeCellField s 0 U| ≤ 1 :=
    fun U ↦ abs_plaqCubeCellField_le s habs hs1 0 U
  have hΔ_abs2 : ∀ U : Link4D (cube4 M) → G, |Δ_out U| ≤ 2 := fun U ↦ by
    have hb1 : |ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U| ≤ 1 :=
      abs_ballCondExpect_le G hs β M (R + (R + n_cut)) 0 (hψ 0) hψ_le1 U
    have hm1 : |ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)| ≤ 1 := by
      have hlo := ymExpect4D_mono G hs β (cube4 M)
        (F := fun _ ↦ (-1 : ℝ)) (F' := plaqCubeCellField s 0)
        continuous_const (hψ 0) (fun V ↦ (abs_le.mp (hψ_le1 V)).1)
      have hhi := ymExpect4D_mono G hs β (cube4 M)
        (F := plaqCubeCellField s 0) (F' := fun _ ↦ (1 : ℝ))
        (hψ 0) continuous_const (fun V ↦ (abs_le.mp (hψ_le1 V)).2)
      rw [ymExpect4D_const G hs β (cube4 M) (-1)] at hlo
      rw [ymExpect4D_const G hs β (cube4 M) 1] at hhi
      exact abs_le.mpr ⟨hlo, hhi⟩
    dsimp only [Δ_out]
    linarith [abs_sub (ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U)
      (ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0))]
  have houter_mgf : ∀ b : ℝ, |b| ≤ a →
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (b * Δ_out U)) ≤
        1 + a ^ 2 / 2 * Real.exp (2 * a) *
          ymExpect4D G s β (cube4 M) (fun U ↦ Δ_out U ^ 2) := fun b hb ↦ by
    have hpt_b : ∀ U : Link4D (cube4 M) → G,
        Real.exp (b * Δ_out U) ≤
          (1 + b * Δ_out U) + (a ^ 2 / 2 * Real.exp (2 * a)) * Δ_out U ^ 2 := fun U ↦ by
      have h1 := exp_le_one_add_id_add_half_sq_exp_abs (b * Δ_out U)
      have habs_bu : |b * Δ_out U| ≤ 2 * a := by
        rw [abs_mul]
        calc |b| * |Δ_out U| ≤ a * 2 :=
              mul_le_mul hb (hΔ_abs2 U) (abs_nonneg _) ha
          _ = 2 * a := mul_comm _ _
      have hb_sq : (b * Δ_out U) ^ 2 / 2 * Real.exp |b * Δ_out U| ≤
          (a ^ 2 / 2 * Real.exp (2 * a)) * Δ_out U ^ 2 := by
        have hsq_le : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (hb.trans_eq (abs_of_nonneg ha).symm)
        have hexp_le : Real.exp |b * Δ_out U| ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr habs_bu
        have hrw : (b * Δ_out U) ^ 2 / 2 * Real.exp |b * Δ_out U| =
            (b ^ 2 / 2 * Real.exp |b * Δ_out U|) * Δ_out U ^ 2 := by ring
        rw [hrw]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hsq_le zero_le_two) hexp_le
            (Real.exp_pos _).le (div_nonneg (sq_nonneg a) zero_le_two))
          (sq_nonneg _)
      linarith
    have hc_lhs : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (b * Δ_out U)) :=
      Real.continuous_exp.comp (continuous_const.mul hΔ_cont)
    have hc_1 : Continuous (fun U : Link4D (cube4 M) → G ↦ 1 + b * Δ_out U) :=
      continuous_const.add (continuous_const.mul hΔ_cont)
    have hc_2 : Continuous (fun U : Link4D (cube4 M) → G ↦
        (a ^ 2 / 2 * Real.exp (2 * a)) * Δ_out U ^ 2) :=
      continuous_const.mul (hΔ_cont.pow 2)
    have hm := ymExpect4D_mono G hs β (cube4 M)
      (F := fun U ↦ Real.exp (b * Δ_out U))
      (F' := fun U ↦ (1 + b * Δ_out U) + (a ^ 2 / 2 * Real.exp (2 * a)) * Δ_out U ^ 2)
      hc_lhs (hc_1.add hc_2) hpt_b
    rw [ymExpect4D_add G hs β (cube4 M)
        (F := fun U ↦ 1 + b * Δ_out U)
        (F' := fun U ↦ (a ^ 2 / 2 * Real.exp (2 * a)) * Δ_out U ^ 2) hc_1 hc_2,
      ymExpect4D_add G hs β (cube4 M)
        (F := fun _ ↦ (1 : ℝ)) (F' := fun U ↦ b * Δ_out U)
        continuous_const (continuous_const.mul hΔ_cont),
      ymExpect4D_const G hs β (cube4 M) 1,
      ymExpect4D_const_mul G s β (cube4 M) b Δ_out,
      ymExpect4D_const_mul G s β (cube4 M) (a ^ 2 / 2 * Real.exp (2 * a)) (fun U ↦ Δ_out U ^ 2),
      hΔ_mean, mul_zero, add_zero] at hm
    exact hm
  let P_all : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ∏ k ∈ Finset.range (R + n_cut), χ k U
  have hpos_cut : ymExpect4D G s β (cube4 M)
      (fun U ↦ P_all U *
        Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) ≤
      (1 + a ^ 2 / 2 * Real.exp (2 * a) * ymExpect4D G s β (cube4 M) (fun U ↦ Δ_out U ^ 2)) *
        Real.exp (∑ k ∈ Finset.range (R + n_cut), φ_pos k) := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) =
        fun U ↦ Real.exp (a * Δ_out U) * P_all U *
          Real.exp (∑ k ∈ Finset.range (R + n_cut), (a * annShellWeight R k) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U)) := by
      funext U
      dsimp only [P_all, Δ_out]
      rw [annulusCondCentred_eq_shells_add_outer G s β (n_cut := n_cut) hR (plaqCubeCellField s) U,
        mul_add, Real.exp_add, Finset.mul_sum]
      have hs_eq : (∑ x ∈ Finset.range (R + n_cut), a * (annShellWeight R x *
          (ballCondExpect G s β M (R + x) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + x + 1) 0 (plaqCubeCellField s 0) U))) =
          ∑ k ∈ Finset.range (R + n_cut), (a * annShellWeight R k) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs_eq]
      ring
    rw [hfun]
    have hrm5 := ymExpect4D_exp_cutoff_shell_increments_le G hs β 0 (hψ 0)
      (fun k ↦ a * annShellWeight R k) φ_pos χ R (R + n_cut)
      (G_out := fun U ↦ Real.exp (a * Δ_out U))
      (Real.continuous_exp.comp (continuous_const.mul hΔ_cont))
      (fun _ ↦ (Real.exp_pos _).le)
      (fun U₁ U₂ hU ↦ by rw [hΔ_ext U₁ U₂ hU])
      hχ_cont hχ_nn hχ_le1 hχ_ext hcond_pos
    exact hrm5.trans (mul_le_mul_of_nonneg_right
      (houter_mgf a (abs_of_nonneg ha).le) (Real.exp_pos _).le)
  have hneg_cut : ymExpect4D G s β (cube4 M)
      (fun U ↦ P_all U *
        Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) ≤
      (1 + a ^ 2 / 2 * Real.exp (2 * a) * ymExpect4D G s β (cube4 M) (fun U ↦ Δ_out U ^ 2)) *
        Real.exp (∑ k ∈ Finset.range (R + n_cut), φ_neg k) := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) =
        fun U ↦ Real.exp ((-a) * Δ_out U) * P_all U *
          Real.exp (∑ k ∈ Finset.range (R + n_cut), (-(a * annShellWeight R k)) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U)) := by
      funext U
      dsimp only [P_all, Δ_out]
      rw [annulusCondCentred_eq_shells_add_outer G s β (n_cut := n_cut) hR (plaqCubeCellField s) U]
      have hneg_add : -(a * ((ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U -
          ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)) +
          ∑ k ∈ Finset.range (R + n_cut), annShellWeight R k *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) =
          (-a) * (ballCondExpect G s β M (R + (R + n_cut)) 0 (plaqCubeCellField s 0) U -
            ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0)) +
          (-(a * ∑ k ∈ Finset.range (R + n_cut), annShellWeight R k *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) := by ring
      rw [hneg_add, Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hs_eq : (∑ x ∈ Finset.range (R + n_cut), -(a * (annShellWeight R x *
          (ballCondExpect G s β M (R + x) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + x + 1) 0 (plaqCubeCellField s 0) U)))) =
          ∑ k ∈ Finset.range (R + n_cut), -(a * annShellWeight R k) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs_eq]
      ring
    rw [hfun]
    have hrm5 := ymExpect4D_exp_cutoff_shell_increments_le G hs β 0 (hψ 0)
      (fun k ↦ -(a * annShellWeight R k)) φ_neg χ R (R + n_cut)
      (G_out := fun U ↦ Real.exp ((-a) * Δ_out U))
      (Real.continuous_exp.comp (continuous_const.mul hΔ_cont))
      (fun _ ↦ (Real.exp_pos _).le)
      (fun U₁ U₂ hU ↦ by rw [hΔ_ext U₁ U₂ hU])
      hχ_cont hχ_nn hχ_le1 hχ_ext hcond_neg
    have habs_na : |-a| ≤ a := by rw [abs_neg, abs_of_nonneg ha]
    exact hrm5.trans (mul_le_mul_of_nonneg_right (houter_mgf (-a) habs_na) (Real.exp_pos _).le)
  have hP_cont : Continuous P_all :=
    continuous_finsetProd _ fun k hk ↦ hχ_cont k (Finset.mem_range.mp hk)
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        (P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
          P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) +
        Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U) := by
    intro U
    have hP_nn : 0 ≤ P_all U :=
      Finset.prod_nonneg fun k hk ↦ hχ_nn k (Finset.mem_range.mp hk) U
    have h1P_nn : 0 ≤ 1 - P_all U := by
      have hle1 : P_all U ≤ 1 := Finset.prod_le_one₀
        (fun k hk ↦ hχ_nn k (Finset.mem_range.mp hk) U)
        (fun k hk ↦ hχ_le1 k (Finset.mem_range.mp hk) U)
      linarith
    have h1_sub : 1 - P_all U ≤ ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U) :=
      one_sub_prod_le_sum_sghb (fun k ↦ χ k U) (fun k hk ↦ hχ_nn k hk U)
        (fun k hk ↦ hχ_le1 k hk U)
    have hexp_2a : Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (2 * a) :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (hX2 U) ha; linarith)
    have habs_split : Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
          Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) := by
      rcases le_total 0 (annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        linarith [Real.exp_pos (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))]
      · rw [abs_of_nonpos hnp]
        have heq : a * -annulusCondCentred G s β M R (plaqCubeCellField s) 0 U =
            -(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) := by ring
        rw [heq]
        linarith [Real.exp_pos (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)]
    have hp1 := mul_le_mul_of_nonneg_left habs_split hP_nn
    have hp2 : (1 - P_all U) *
        Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U) := by
      calc (1 - P_all U) *
            Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)
          ≤ (1 - P_all U) * Real.exp (2 * a) := mul_le_mul_of_nonneg_left hexp_2a h1P_nn
        _ = Real.exp (2 * a) * (1 - P_all U) := mul_comm _ _
        _ ≤ Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U) :=
            mul_le_mul_of_nonneg_left h1_sub (Real.exp_pos _).le
    linarith
  have hcL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
  have hc1 : Continuous (fun U : Link4D (cube4 M) → G ↦
      P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) :=
    hP_cont.mul (Real.continuous_exp.comp (continuous_const.mul hann_cont))
  have hc2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) :=
    hP_cont.mul (Real.continuous_exp.comp (continuous_const.mul hann_cont).neg)
  have hc3 : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U)) :=
    continuous_const.mul
      (continuous_finsetSum _ fun k hk ↦ continuous_const.sub (hχ_cont k (Finset.mem_range.mp hk)))
  have hmono := ymExpect4D_mono G hs β (cube4 M)
    (F := fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|))
    (F' := fun U ↦
      (P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
        P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) +
      Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U))
    hcL ((hc1.add hc2).add hc3) hpt
  rw [ymExpect4D_add G hs β (cube4 M)
      (F := fun U ↦
        P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
          P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)))
      (F' := fun U ↦ Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n_cut), (1 - χ k U))
      (hc1.add hc2) hc3,
    ymExpect4D_add G hs β (cube4 M)
      (F := fun U ↦ P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))
      (F' := fun U ↦
        P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)))
      hc1 hc2,
    ymExpect4D_const_mul G s β (cube4 M) (Real.exp (2 * a)),
    ymExpect4D_sum (G := G) hs β (N := cube4 M) (Finset.range (R + n_cut))
      (fun (k : ℕ) (U : Link4D (cube4 M) → G) ↦ 1 - χ k U)
      (fun k hk ↦ continuous_const.sub (hχ_cont k (Finset.mem_range.mp hk)))] at hmono
  dsimp only [Δ_out] at hpos_cut hneg_cut
  linarith

/-- **`SGHB3c` (`ballCondExpect_eq_ymExpect4D_of_div_two_le`).**
    Already at half-torus radius `M / 2 ≤ r`, every site on `cube4 M` has
    `torusInfDist ≤ M / 2 ≤ r`, so `ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ`
    identically (`Δ_out = 0` whenever `M / 2 ≤ R + (R + n_cut)`). -/
theorem ballCondExpect_eq_ymExpect4D_of_div_two_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr : M / 2 ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ := by
  have hall : ∀ e : Link4D (cube4 M), ballLinkPred M r z e := fun e ↦ by
    unfold ballLinkPred torusInfDist
    refine (Finset.sup_le fun μ _ ↦ ?_).trans hr
    unfold torusCoordDist
    let u0 : ZMod M := z μ
    let u1 : ZMod M := e.1 μ
    change min (u0 - u1).val (u1 - u0).val ≤ M / 2
    set w : ZMod M := u0 - u1
    have hw_neg : u1 - u0 = -w := by dsimp only [w]; ring
    rw [hw_neg]
    by_cases hw0 : w.val = 0
    · rw [hw0]; simp
    · have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
      have hw_lt : w.val < M := ZMod.val_lt w
      have hneg_val : (-w).val = M - w.val := by
        have heq : (-w : ZMod M) = ((M - w.val : ℕ) : ZMod M) := by
          have hsum : ((M - w.val : ℕ) : ZMod M) + w = 0 := by
            have h1 : (((M - w.val) + w.val : ℕ) : ZMod M) =
                ((M - w.val : ℕ) : ZMod M) + (w.val : ZMod M) := Nat.cast_add _ _
            rw [ZMod.natCast_zmod_val] at h1
            have hm_eq : M - w.val + w.val = M := by omega
            rw [← h1, hm_eq, ZMod.natCast_self]
          linear_combination -hsum
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      rw [hneg_val]
      omega
  have hconst : ∀ U : Link4D (cube4 M) → G,
      ballCondExpect G s β M r z Φ U = ballCondExpect G s β M r z Φ W :=
    fun U ↦ ballCondExpect_congr_exterior G s β z Φ fun e he ↦ absurd (hall e) he
  have hexp := ymExpect4D_ballCondExpect_eq G hs β (M := M) (r := r) z hΦ
  have hfun : ballCondExpect G s β M r z Φ = fun _ ↦ ballCondExpect G s β M r z Φ W :=
    funext hconst
  rw [hfun, ymExpect4D_const G hs β (cube4 M)] at hexp
  exact hexp

/-- **`SGHB4` (`annulusCondCentred_superBand_mgf_le_five_of_subgamma`).**
    All-20-family master `annulusCondCentred` MGF bound (`≤ 5`) combining `SGHB2` and `SGHB3b`
    under Bernstein shell cumulants `c_sh k * w_k ^ 2 / (1 - θ_sh k * |w_k|)` with
    `θ_sh k * |w_k| ≤ 1 / 2` (`∑ 2 * c_sh k * w_k ^ 2 ≤ log (5 / 4)`) and outer variance bound
    `(a ^ 2 / 2) * exp (2 * a) * E[Δ_out ^ 2] ≤ 3 / 5` at `2 * R + n_cut`. -/
theorem annulusCondCentred_superBand_mgf_le_five_of_subgamma
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε_sf η₀ c_mgf : ℝ} (hε : 0 < ε_sf) (hη : 0 < η₀) (hc_mgf : 0 ≤ c_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ {β : ℝ}, β_star ≤ β →
      ∀ {n M R n_cut : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      4 * (2 * R + n_cut + 1) ≤ M →
      ∀ (c_sh θ_sh : ℕ → ℝ),
      (∀ k < R + n_cut, 0 ≤ c_sh k) →
      (∀ k < R + n_cut, θ_sh k * (c_mgf * (R : ℝ) ^ 4 * annShellWeight R k) ≤ 1 / 2) →
      (∑ k ∈ Finset.range (R + n_cut),
          2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * annShellWeight R k) ^ 2 ≤
        Real.log (5 / 4)) →
      (∀ k < R + n_cut, ∀ (w : ℝ), |w| = c_mgf * (R : ℝ) ^ 4 * annShellWeight R k →
        ∀ W : Link4D (cube4 M) → G,
          superBandCutoff F ε_sf η₀ M R k W * ballCondExpect G F.wilsonPlaq β M (R + k + 1) 0
            (fun U ↦ Real.exp (w *
              (ballCondExpect G F.wilsonPlaq β M (R + k) 0 (plaqCubeCellField F.wilsonPlaq 0) U -
                ballCondExpect G F.wilsonPlaq β M (R + k + 1) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
            superBandCutoff F ε_sf η₀ M R k W *
              Real.exp (c_sh k * w ^ 2 / (1 - θ_sh k * |w|))) →
      (c_mgf * (R : ℝ) ^ 4) ^ 2 / 2 * Real.exp (2 * (c_mgf * (R : ℝ) ^ 4)) *
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ (ballCondExpect G F.wilsonPlaq β M (R + (R + n_cut)) 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
              ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq 0)) ^ 2) ≤
        3 / 5 →
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp ((c_mgf * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U|)) ≤ 5 := by
  obtain ⟨β_star, hβ1, hSGHB2⟩ :=
    superBandCutoff_sum_mul_exp_two_a_le_one_evenBox F hε hη hc_mgf
  refine ⟨β_star, hβ1, fun {β} hβ_ge {n M R n_cut} _ hMn hR1 hM_big c_sh θ_sh
    hc_nn hθ_half hsum_sh hcond_sh hvar_out ↦ ?_⟩
  set a : ℝ := c_mgf * (R : ℝ) ^ 4
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_eq : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    rw [hs1_eq]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs_s : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    rw [hs1_eq]
    exact abs_charPlaq_le_dim G F.rep u
  let φ : ℕ → ℝ := fun k ↦ 2 * c_sh k * (a * annShellWeight R k) ^ 2
  have hw_nn : ∀ k : ℕ, 0 ≤ a * annShellWeight R k := fun k ↦ by
    unfold annShellWeight
    split_ifs
    · exact mul_nonneg ha_nn (by positivity)
    · exact mul_nonneg ha_nn zero_le_one
  have hber_le_φ : ∀ k < R + n_cut,
      c_sh k * (a * annShellWeight R k) ^ 2 /
        (1 - θ_sh k * (a * annShellWeight R k)) ≤ φ k := fun k hk ↦ by
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - θ_sh k * (a * annShellWeight R k) := by
      linarith [hθ_half k hk]
    have hnum_nn : 0 ≤ c_sh k * (a * annShellWeight R k) ^ 2 :=
      mul_nonneg (hc_nn k hk) (sq_nonneg _)
    rw [div_le_iff₀ (by linarith)]
    dsimp only [φ]
    nlinarith
  have hmain := annulusCondCentred_cutoff_mgf_with_outer_var_le G hs_cont habs_s hs1_pos β hR1
    φ φ (fun k ↦ superBandCutoff F ε_sf η₀ M R k) ha_nn
    (fun k _ ↦ continuous_superBandCutoff F ε_sf η₀ M R k)
    (fun k _ U ↦ (superBandCutoff_bounds F ε_sf η₀ M R k U).1)
    (fun k _ U ↦ (superBandCutoff_bounds F ε_sf η₀ M R k U).2)
    (fun k _ _ _ hU ↦ superBandCutoff_congr_exterior F ε_sf η₀ hU)
    (fun k hk W ↦ by
      have habs_w : |a * annShellWeight R k| = a * annShellWeight R k := abs_of_nonneg (hw_nn k)
      have hc := hcond_sh k hk (a * annShellWeight R k) habs_w W
      rw [habs_w] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hber_le_φ k hk))
        (superBandCutoff_bounds F ε_sf η₀ M R k W).1))
    (fun k hk W ↦ by
      have habs_w : |-(a * annShellWeight R k)| = a * annShellWeight R k := by
        rw [abs_neg, abs_of_nonneg (hw_nn k)]
      have hc := hcond_sh k hk (-(a * annShellWeight R k)) habs_w W
      have hsq : (-(a * annShellWeight R k)) ^ 2 = (a * annShellWeight R k) ^ 2 := by ring
      rw [habs_w, hsq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hber_le_φ k hk))
        (superBandCutoff_bounds F ε_sf η₀ M R k W).1))
  have hexp_φ : Real.exp (∑ k ∈ Finset.range (R + n_cut), φ k) ≤ 5 / 4 := by
    calc Real.exp (∑ k ∈ Finset.range (R + n_cut), φ k)
        ≤ Real.exp (Real.log (5 / 4)) := Real.exp_le_exp.mpr hsum_sh
      _ = 5 / 4 := Real.exp_log (by norm_num)
  have htail := hSGHB2 hβ_ge hMn hR1 (N_shells := R + n_cut) (by omega)
  have hout_le : 1 + a ^ 2 / 2 * Real.exp (2 * a) *
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ (ballCondExpect G F.wilsonPlaq β M (R + (R + n_cut)) 0
          (plaqCubeCellField F.wilsonPlaq 0) U -
            ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq 0)) ^ 2) ≤
      8 / 5 := by linarith
  have hprod_le : (1 + a ^ 2 / 2 * Real.exp (2 * a) *
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ (ballCondExpect G F.wilsonPlaq β M (R + (R + n_cut)) 0
          (plaqCubeCellField F.wilsonPlaq 0) U -
            ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq 0)) ^ 2)) *
      (Real.exp (∑ k ∈ Finset.range (R + n_cut), φ k) +
        Real.exp (∑ k ∈ Finset.range (R + n_cut), φ k)) ≤ 4 := by
    calc _ ≤ (8 / 5) * (5 / 4 + 5 / 4) :=
          mul_le_mul hout_le (by linarith)
            (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
      _ = 4 := by norm_num
  linarith

/-- **`SGHB4b` (`coldPair_mgf_above_beta_star_of_subgamma`).**
    Welds `SGHB4` onto `spanningCutSetGoodEvent4D` on `twoLoopTorusSide M₁ K m` (`5 ≤ M_mgf`):
    because `twoLoopTorusSide M₁ K m = 2 * (2 ^ K m * dyadicConfBase M₁ m)` is ALWAYS even, any
    cold pair above `β_star` satisfying the sub-Gamma shell + outer-variance bounds at `n_cut`
    has spanning-cut-set indicator MGF at most `M_mgf`. -/
theorem coldPair_mgf_above_beta_star_of_subgamma
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε_sf η₀ C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hε : 0 < ε_sf) (hη : 0 < η₀) (hC₀ : 0 < C_ann₀) (hM5 : 5 ≤ M_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) {β : ℝ},
      β_star ≤ β →
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ {R n_cut : ℕ}, 1 ≤ R →
      4 * (2 * R + n_cut + 1) ≤ twoLoopTorusSide M₁ K m →
      ∀ (c_sh θ_sh : ℕ → ℝ),
      (∀ k < R + n_cut, 0 ≤ c_sh k) →
      (∀ k < R + n_cut,
        θ_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ≤ 1 / 2) →
      (∑ k ∈ Finset.range (R + n_cut),
          2 * c_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ^ 2 ≤
        Real.log (5 / 4)) →
      (∀ k < R + n_cut, ∀ (w : ℝ),
        |w| = (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k →
        ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
            ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
              (fun U ↦ Real.exp (w *
                (ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                  ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
            superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
              Real.exp (c_sh k * w ^ 2 / (1 - θ_sh k * |w|))) →
      ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ 2 / 2 *
        Real.exp (2 * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ (ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + (R + n_cut)) 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
              ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F.wilsonPlaq 0)) ^ 2) ≤ 3 / 5 →
      ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have hc_mgf : 0 ≤ (F.c_R * C_ann₀)⁻¹ := inv_nonneg.mpr (mul_pos F.hc_R_pos hC₀).le
  obtain ⟨β_star, hβ1, hSGHB4⟩ :=
    annulusCondCentred_superBand_mgf_le_five_of_subgamma F hε hη hc_mgf
  refine ⟨β_star, hβ1, fun M₁ _ K m {β} hβ_ge _hcold {R n_cut} hR1 hM_big c_sh θ_sh
    hc_nn hθ_half hsum_sh hcond_sh hvar_out ↦ ?_⟩
  set M := twoLoopTorusSide M₁ K m
  have hMn : M = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have h5 := hSGHB4 hβ_ge hMn hR1 hM_big c_sh θ_sh hc_nn hθ_half hsum_sh hcond_sh hvar_out
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hf_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_annulusCondCentred G hs_cont β
        (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0).abs)
  have hf_int : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq β U *
        Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U|))
      (linkHaar4D G (cube4 M)) :=
    ((continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β).mul
      hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  have hind_le : ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R
            (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
      hf_int (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left ?_
        (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le)
    by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ M R
    · rw [Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
  exact (hind_le.trans h5).trans hM5

end

end Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D
