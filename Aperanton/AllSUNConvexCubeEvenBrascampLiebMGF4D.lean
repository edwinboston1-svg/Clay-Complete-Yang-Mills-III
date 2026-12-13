/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.LieExpHaarJacobian4D
import Aperanton.LatticeSchwingerO4

/-!
# All-`SU(N)` Alcove Haar Log-Jacobian Convexity, Non-Abelian `L^∞`-Cube BCH Hessian Floor,
# Cordero-Erausquin–Livshyts–Rotem `2×` Even-Observable Rotation Inequality, and Zero-Extension
# Convex-Cube Single-Shell MGF Weld
# (`Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D`, `CCBL1`–`CCBL4`)

Advances Wall I (`Move W1-A` — single-shell small-field sub-Gaussian MGF toward `hoffB` across all
`SU(N)`, `N ≥ 2`) using strictly `HEAD`-committed imports and `0%` symbol collision with `PLHJ`
(`PrekopaLeindlerAndHaarJacobianLogConcavity4D`) and `CSHM`
(`CurvedShellSubGaussianAndHoffBMaster4D`).

## Classical Attribution (`W = 0`)

Weyl/Harish-Chandra `SU(N)` exponential Jacobian formulas, Baker–Campbell–Hausdorff cubic
perturbation bounds, Cordero-Erausquin–Livshyts–Rotem's `45°` product-measure rotation trick
(`arXiv:2610.34289v1`, Theorem 1.7), and Barthe–Prékopa–Leindler–Maurey box concentration
carry `W = 0`.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## Summary of Proved Results (`CCBL1`–`CCBL4`, `9` public declarations)

1. **`CCBL1` (`negLogSincSq`, `sunRootHaarNegLogJac`,
   `sun_haar_log_jacobian_concave_on_alcove_cube`):**
   * Proves via elementary 5-step MVT (`Real.sin u ≤ u - u^3/6 + u^5/120`, zero infinite series)
     that `negLogSincSq u := -log (sin^2 u / u^2)` (`0` at `u = 0`) is continuous and even on
     `(-π, π)`, `C^2` on `(-π, π) \ {0}` with second derivative
     `2 * (1 / sin^2 u - 1 / u^2) ≥ 2 / 3 > 0`, and globally `(2 / 3)`-strongly midpoint-convex on
     `(-π, π)`:
     `negLogSincSq ((u + v) / 2) ≤ (negLogSincSq u + negLogSincSq v) / 2 - (1 / 12) * (u - v)^2`.
   * Lifts to the all-`SU(N)` (`N ≥ 2`) positive-root Haar negative log-Jacobian
     `sunRootHaarNegLogJac N H = ∑_{i < j} negLogSincSq ((H_i - H_j) / 2)` on the alcove cube
     `∀ i : Fin N, |H i| < π` (`|H_i - H_j| / 2 < π`), proving continuity, evenness,
     non-negativity, midpoint convexity, AND exact `(N / 48) * ∑_i (H₁_i - H₂_i)^2` strong
     midpoint convexity on traceless `𝔰𝔲(N)` Cartan vectors (`∑_i H_i = 0`), plus midpoint
     convexity (`Hess ⪰ 0`) of arbitrary root-functional sums on `[-r_sf, r_sf]^D`.

2. **`CCBL2` (`nonabelian_plaquette_bch_hessian_floor_on_cube`):**
   * On the convex `L^∞` cube `[-r_sf, r_sf]^D` (`∀ i : Fin D, |x i| ≤ r_sf`), proves whenever
     `0 < β`, `0 < C_BCH`, and `r_sf ≤ 1 / (36 * C_BCH)` (strictly `> β / 36` when
     `r_sf < 1 / (36 * C_BCH)`), cubic BCH commutator perturbations bounded by
     `C_BCH * r_sf * ∑_i v_i^2` perturb `CSHM1`'s `(1 / 18) * ∑_i v_i^2` floor by `≤ 1 / 36`,
     leaving `β * (Q_flat x v + R_bch x v) ≥ (β / 36) * ∑_i v_i^2`.
   * Lifts directional second-derivative coercivity along line segments in `[-r_sf, r_sf]^D` plus
     midpoint-convex `J_negLog` (`CCBL1`) directly to zero-PDE midpoint `(β / 36)`-strong
     convexity.
   * **Sharp `Pass 133.3` Sum-Ball Refusal (`CCBLForged1` Contrast):** Exhibits on `Fin 96` at
     `r_sf = 1 / 72 < 1 / 36`, `C_BCH = 1` an explicit configuration `x_spike` inside the
     `96`-plaquette sum ball `∑_p |x_spike p| ≤ 96 * r_sf` whose perturbed quadratic form is
     `-23 / 18 < 0`.

3. **`CCBL3` (`clrRotFwd`, `even_cube_rotation_variance_and_mgf_half_constant`):**
   * Formalizes Cordero-Erausquin–Livshyts–Rotem (`arXiv:2610.34289v1`, Theorem 1.7): under the
     self-inverse isometric rotation `clrRotFwd (x, y) = ((x + y) / √2, (x - y) / √2)`, evenness
     `f (-x) = f x` and oddness of `∇f` annihilate the cross-expectation `∫ g_i ∂μ = 0`,
     sharpening Poincaré variance by `2x` to `Var_μ(f) ≤ (1 / (2 * c_min)) * E_μ[|∇f|^2]`
     and preserving `κ`-strong midpoint convexity on rotated slices.
   * **Sharp Odd-Observable Refusal (`CCBLForged2` Contrast):** Proves via exact FTC on `[-2, 2]`
     at `c_min = 1` (`W(x) = x^2 / 2`) that `f_odd(x) = x` satisfies `Var(f_odd) > 1 / 2 =
     (1 / (2 * c_min)) * E[|f'_odd|^2]`.

4. **`CCBL4` (`cubeIterIntegral`, `cubeBoltzmannExpect`,
   `zero_extension_cube_mgf_discharges_single_shell_hoffB`):**
   * Proves the `Z_K / Z_full ≤ 1` zero-extension convex-cube MGF bound (`KAT 152.3`, valid at all
     `β > 0` and `t : ℝ` with zero outer `C^2` extension outside `[-r_sf, r_sf]^D`), bounds the
     full-space mean shift `|E_full[F] - μ_K| ≤ 2 * B_F * ε_lf`, welds the Peierls tail
     `μ_full(K_sfᶜ) ≤ ε_lf` into the full-space centered MGF, and specializes directly to 4D
     `ymExpect4D (SUNGroup N)` for **all** `N ≥ 2`.

## Law 51 & Reading Log `§§62.62–62.85` Candor — What This File Does NOT Prove

* `CCBL2` and `CCBL4` take the explicit chart pull-back / BCH constant `C_BCH` and Peierls
  complement tail `ε_lf` on a single UV collar shell as typed inputs; deriving the multiscale
  curved non-Abelian chart disintegration `hsplit_uv` unconditionally on bare 4D `wilsonAction4D`
  remains open.
* Per `Reading Log §§62.62–62.85`, `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain
  `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.Peristrophe

noncomputable section

/-! ## Section 1 (`CCBL1`): All-`SU(N)` Root-Pair Haar Log-Jacobian Smoothness, `2 / 3` Curvature
    Floor, and `(N / 48)` Traceless Cartan Strong Midpoint Convexity -/

/-- Root-pair negative log-squared-sinc function `-log (sin^2 u / u^2)` (`0` at `u = 0`). -/
def negLogSincSq (u : ℝ) : ℝ :=
  if u = 0 then 0 else -Real.log (Real.sin u ^ 2 / u ^ 2)

/-- All-`SU(N)` positive-root Haar negative log-Jacobian on Cartan coordinates `H : Fin N → ℝ`:
    `∑_{0 ≤ i < j < N} negLogSincSq ((H i - H j) / 2)`. -/
def sunRootHaarNegLogJac (N : ℕ) (H : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
    negLogSincSq ((H i - H j) / 2)

private lemma negLogSincSq_zero : negLogSincSq 0 = 0 := by
  simp only [negLogSincSq, ↓reduceIte]

private lemma negLogSincSq_of_ne {u : ℝ} (hu : u ≠ 0) :
    negLogSincSq u = -Real.log (Real.sin u ^ 2 / u ^ 2) := by
  simp only [negLogSincSq, hu, ↓reduceIte]

private lemma negLogSincSq_even (u : ℝ) : negLogSincSq (-u) = negLogSincSq u := by
  by_cases hu : u = 0
  · rw [hu, neg_zero]
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    rw [negLogSincSq_of_ne hnu, negLogSincSq_of_ne hu, Real.sin_neg, neg_sq, neg_sq]

private lemma mvt_nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hf0 : f 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hnn : ∀ t : ℝ, 0 ≤ t → t ≤ u → 0 ≤ f' t) :
    0 ≤ f u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [hf0]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    rw [hf0, sub_zero, sub_zero] at hslope
    have hfc : 0 ≤ f' c := hnn c hc.1.le hc.2.le
    have hdiv : 0 ≤ f u / u := hslope ▸ hfc
    exact (div_nonneg_iff.mp hdiv).resolve_right
      (fun h ↦ absurd h.2 (not_le_of_gt hpos)) |>.1

/-- Elementary 5-step MVT Taylor bounds on `[0, ∞)` with zero power-series machinery:
    `t - t^3 / 6 ≤ sin t ≤ t - t^3 / 6 + t^5 / 120` and
    `1 - t^2 / 2 ≤ cos t ≤ 1 - t^2 / 2 + t^4 / 24`. -/
private lemma sin_cos_taylor_five_step {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u ∧
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 ∧
    1 - u ^ 2 / 2 ≤ Real.cos u ∧
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ x - Real.sin x) (1 - Real.cos s) s := fun s ↦
      (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have h := mvt_nonneg_of_deriv_nonneg ht (by simp) hd
      (fun s _ _ ↦ sub_nonneg.mpr (Real.cos_le_one s))
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
        (s - Real.sin s) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-s) s := by
        have hsq := (hasDerivAt_pow 2 s).div_const 2
        have hc := (hasDerivAt_const s (1 : ℝ)).sub hsq
        exact hc.congr_deriv (by ring)
      exact ((Real.hasDerivAt_cos s).sub hp).congr_deriv (by ring)
    have h := mvt_nonneg_of_deriv_nonneg ht (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h1 s hs))
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
        (Real.cos s - (1 - s ^ 2 / 2)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        have hcb := (hasDerivAt_pow 3 s).div_const 6
        exact ((hasDerivAt_id s).sub hcb).congr_deriv (by ring)
      exact (Real.hasDerivAt_sin s).sub hp
    have h := mvt_nonneg_of_deriv_nonneg ht (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h2 s hs))
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
        (Real.sin s - (s - s ^ 3 / 6)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24)
          (-(s - s ^ 3 / 6)) s := by
        have h2p := (hasDerivAt_pow 2 s).div_const 2
        have h4p := (hasDerivAt_pow 4 s).div_const 24
        exact (((hasDerivAt_const s (1 : ℝ)).sub h2p).add h4p).congr_deriv (by ring)
      exact (hp.sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have h := mvt_nonneg_of_deriv_nonneg ht (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h3 s hs))
    linarith
  have h5 : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
        ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
        have h3p := (hasDerivAt_pow 3 s).div_const 6
        have h5p := (hasDerivAt_pow 5 s).div_const 120
        exact (((hasDerivAt_id s).sub h3p).add h5p).congr_deriv (by ring)
      exact hp.sub (Real.hasDerivAt_sin s)
    have h := mvt_nonneg_of_deriv_nonneg hu (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h4 s hs))
    linarith
  exact ⟨h3 u hu, h5, h2 u hu, h4 u hu⟩

/-- Global curvature floor `2 / 3 ≤ 2 * (1 / sin^2 u - 1 / u^2)` across all `0 < |u| < π`. -/
private lemma two_div_three_le_negLogSincSq_d2 {u : ℝ} (hu0 : u ≠ 0) (hupi : |u| < Real.pi) :
    (2 / 3 : ℝ) ≤ 2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) := by
  have hwlog : ∀ {w : ℝ}, 0 < w → w < Real.pi →
      (1 / 3 : ℝ) ≤ 1 / Real.sin w ^ 2 - 1 / w ^ 2 := by
    intro w hw_pos hw_pi
    have hsin_pos : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_pi
    have hsin2_pos : 0 < Real.sin w ^ 2 := sq_pos_of_pos hsin_pos
    have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos hw_pos
    rcases le_total (w ^ 2) 2 with hw2_le | hw2_ge
    · obtain ⟨-, hsin_up, -, -⟩ := sin_cos_taylor_five_step hw_pos.le
      set s : ℝ := w ^ 2
      have hs_nn : 0 ≤ s := hw2_pos.le
      have hpoly_eq : w - w ^ 3 / 6 + w ^ 5 / 120 = w * (1 - s / 6 + s ^ 2 / 120) := by
        dsimp only [s]; ring
      have hfac_nn : 0 ≤ 1 - s / 6 + s ^ 2 / 120 := by
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        linarith
      have hsin_sq_le : Real.sin w ^ 2 ≤ s * (1 - s / 6 + s ^ 2 / 120) ^ 2 := by
        have hup : Real.sin w ≤ w * (1 - s / 6 + s ^ 2 / 120) := hsin_up.trans_eq hpoly_eq
        have hsq := pow_le_pow_left₀ hsin_pos.le hup 2
        exact hsq.trans_eq (by dsimp only [s]; ring)
      have h3s_pos : 0 < 3 + s := by linarith
      have hrem_nn : (3 + s) * (1 - s / 6 + s ^ 2 / 120) ^ 2 ≤ 3 := by
        have hid : 3 - (3 + s) * (1 - s / 6 + s ^ 2 / 120) ^ 2 =
            s ^ 2 * ((2880 - 520 * s) + s ^ 2 * (37 - s)) / 14400 := by ring
        have hA : 0 ≤ 2880 - 520 * s := by linarith
        have hB : 0 ≤ 37 - s := by linarith
        have hC : 0 ≤ s ^ 2 * (37 - s) := mul_nonneg (sq_nonneg s) hB
        have hD : 0 ≤ s ^ 2 * ((2880 - 520 * s) + s ^ 2 * (37 - s)) / 14400 :=
          div_nonneg (mul_nonneg (sq_nonneg s) (add_nonneg hA hC)) (by norm_num)
        linarith
      have hprod_le : (3 + s) * Real.sin w ^ 2 ≤ 3 * s := by
        calc (3 + s) * Real.sin w ^ 2
            ≤ (3 + s) * (s * (1 - s / 6 + s ^ 2 / 120) ^ 2) :=
              mul_le_mul_of_nonneg_left hsin_sq_le h3s_pos.le
          _ = s * ((3 + s) * (1 - s / 6 + s ^ 2 / 120) ^ 2) := by ring
          _ ≤ s * 3 := mul_le_mul_of_nonneg_left hrem_nn hs_nn
          _ = 3 * s := by ring
      rw [div_sub_div _ _ hsin2_pos.ne' hw2_pos.ne',
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (mul_pos hsin2_pos hw2_pos)]
      dsimp only [s] at hprod_le
      have hexp1 : 1 * (Real.sin w ^ 2 * w ^ 2) = w ^ 2 * Real.sin w ^ 2 := by ring
      have hexp2 : (1 * w ^ 2 - Real.sin w ^ 2 * 1) * 3 =
          3 * w ^ 2 - 3 * Real.sin w ^ 2 := by ring
      have hexp3 : (3 + w ^ 2) * Real.sin w ^ 2 =
          3 * Real.sin w ^ 2 + w ^ 2 * Real.sin w ^ 2 := by ring
      linarith
    · have hsin_le1 : Real.sin w ^ 2 ≤ 1 := Real.sin_sq_le_one w
      have h1_le : (1 : ℝ) ≤ 1 / Real.sin w ^ 2 :=
        (one_le_div hsin2_pos).mpr hsin_le1
      have hw_inv : 1 / w ^ 2 ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two hw2_ge
      linarith
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  have h := hwlog habs_pos hupi
  have hsin_abs : Real.sin |u| ^ 2 = Real.sin u ^ 2 := by
    rcases le_or_gt 0 u with hnn | hneg
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg, Real.sin_neg, neg_sq]
  rw [hsin_abs, sq_abs] at h
  linarith

/-- Quartic bound `|negLogSincSq t - (1 / 3) * t^2| ≤ (1 / 6) * t^4` on `|t| ≤ 1`, giving
    both `ContinuousAt negLogSincSq 0` and `HasDerivAt` at `0` without L'Hôpital. -/
private lemma abs_negLogSincSq_sub_third_sq_le {t : ℝ} (ht1 : |t| ≤ 1) :
    |negLogSincSq t - (1 / 3 : ℝ) * t ^ 2| ≤ (1 / 6 : ℝ) * t ^ 4 := by
  by_cases ht0 : t = 0
  · rw [ht0, negLogSincSq_zero]; norm_num
  · have hwlog : ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        |negLogSincSq u - (1 / 3 : ℝ) * u ^ 2| ≤ (1 / 6 : ℝ) * u ^ 4 := by
      intro u hu0 hu1
      have hupi : u < Real.pi := lt_of_le_of_lt hu1 (by linarith [Real.pi_gt_three])
      have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
      obtain ⟨hsin_lo, -, -, -⟩ := sin_cos_taylor_five_step hu0.le
      set s : ℝ := u ^ 2
      have hs_pos : 0 < s := sq_pos_of_pos hu0
      have hs_le1 : s ≤ 1 := pow_le_one₀ hu0.le hu1
      -- Lower bound on `sin^2 u / u^2 ≥ 1 - s / 3`:
      have hlo_u : u * (1 - s / 6) ≤ Real.sin u := by
        have heq : u * (1 - s / 6) = u - u ^ 3 / 6 := by dsimp only [s]; ring
        exact heq.trans_le hsin_lo
      have h1s6_pos : 0 < 1 - s / 6 := by linarith
      have hsq_lo : u ^ 2 * (1 - s / 6) ^ 2 ≤ Real.sin u ^ 2 := by
        have h := pow_le_pow_left₀ (mul_pos hu0 h1s6_pos).le hlo_u 2
        exact (by ring : u ^ 2 * (1 - s / 6) ^ 2 = (u * (1 - s / 6)) ^ 2).trans_le h
      have hq_lo : 1 - s / 3 ≤ Real.sin u ^ 2 / u ^ 2 := by
        have hdiv : (1 - s / 6) ^ 2 ≤ Real.sin u ^ 2 / u ^ 2 :=
          (le_div_iff₀ hs_pos).mpr (by rw [mul_comm]; exact hsq_lo)
        have h13 : 1 - s / 3 ≤ (1 - s / 6) ^ 2 := by
          have hnn : 0 ≤ s ^ 2 / 36 := by positivity
          have hexp : (1 - s / 6) ^ 2 = 1 - s / 3 + s ^ 2 / 36 := by ring
          linarith
        exact h13.trans hdiv
      -- Upper bound on `sin^2 u / u^2 ≤ 1 / (1 + s / 3)`:
      have h23 := two_div_three_le_negLogSincSq_d2 hu0.ne'
        (by rw [abs_of_pos hu0]; exact hupi)
      have hsin2_pos : 0 < Real.sin u ^ 2 := sq_pos_of_pos hsin_pos
      have hq_hi : Real.sin u ^ 2 / u ^ 2 ≤ 1 / (1 + s / 3) := by
        have h13 : 1 / 3 + 1 / s ≤ 1 / Real.sin u ^ 2 := by dsimp only [s]; linarith
        have hsum : (1 + s / 3) / s = 1 / 3 + 1 / s := by field_simp [hs_pos.ne']; ring
        rw [← hsum] at h13
        have hmul := (div_le_div_iff₀ hs_pos hsin2_pos).mp h13
        rw [div_le_div_iff₀ hs_pos (by linarith : 0 < 1 + s / 3)]
        linarith
      -- Bound `negLogSincSq u - s / 3` above and below via `Real.add_one_le_exp`:
      rw [negLogSincSq_of_ne hu0.ne']
      have h1s3_pos : 0 < 1 - s / 3 := by linarith
      have hq_pos : 0 < Real.sin u ^ 2 / u ^ 2 := div_pos hsin2_pos hs_pos
      have hup_log : -Real.log (Real.sin u ^ 2 / u ^ 2) ≤ s / (3 - s) := by
        have hle1 : -Real.log (Real.sin u ^ 2 / u ^ 2) ≤ -Real.log (1 - s / 3) :=
          neg_le_neg (Real.log_le_log h1s3_pos hq_lo)
        have h3s_pos : 0 < 3 - s := by linarith
        have hinv_eq : (1 - s / 3)⁻¹ = 1 + s / (3 - s) := by
          field_simp [h1s3_pos.ne', h3s_pos.ne']; ring
        have hexp := Real.add_one_le_exp (Real.log ((1 - s / 3)⁻¹))
        rw [Real.exp_log (inv_pos.mpr h1s3_pos), Real.log_inv, hinv_eq] at hexp
        linarith
      have hup_diff : -Real.log (Real.sin u ^ 2 / u ^ 2) - (1 / 3 : ℝ) * s ≤
          (1 / 6 : ℝ) * s ^ 2 := by
        have h3s_pos : 0 < 3 - s := by linarith
        have h1 : s / (3 - s) - (1 / 3 : ℝ) * s = s ^ 2 / (3 * (3 - s)) := by
          field_simp [h3s_pos.ne']; ring
        have h2 : s ^ 2 / (3 * (3 - s)) ≤ s ^ 2 / 6 :=
          div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
        linarith
      have hlo_log : (s / 3) / (1 + s / 3) ≤ -Real.log (Real.sin u ^ 2 / u ^ 2) := by
        have h1p_pos : 0 < 1 + s / 3 := by linarith
        have hle1 : Real.log (1 + s / 3) ≤ -Real.log (Real.sin u ^ 2 / u ^ 2) := by
          have h := Real.log_le_log hq_pos hq_hi
          rw [one_div, Real.log_inv] at h
          linarith
        have hexp := Real.add_one_le_exp (-Real.log (1 + s / 3))
        rw [Real.exp_neg, Real.exp_log h1p_pos] at hexp
        have halg : 1 - (1 + s / 3)⁻¹ = (s / 3) / (1 + s / 3) := by
          field_simp [h1p_pos.ne']; ring
        linarith
      have hlo_diff : -((1 / 6 : ℝ) * s ^ 2) ≤
          -Real.log (Real.sin u ^ 2 / u ^ 2) - (1 / 3 : ℝ) * s := by
        have h1p_pos : 0 < 1 + s / 3 := by linarith
        have h1 : (s / 3) / (1 + s / 3) - (1 / 3 : ℝ) * s = -(s ^ 2 / (9 * (1 + s / 3))) := by
          field_simp [h1p_pos.ne']; ring
        have h2 : s ^ 2 / (9 * (1 + s / 3)) ≤ s ^ 2 / 6 :=
          div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
        linarith
      have hs2_eq : s ^ 2 = u ^ 4 := by dsimp only [s]; ring
      rw [← hs2_eq]
      exact abs_le.mpr ⟨hlo_diff, hup_diff⟩
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have h := hwlog habs_pos ht1
    have hev : negLogSincSq |t| = negLogSincSq t := by
      rcases le_or_gt 0 t with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg, negLogSincSq_even]
    have hp4 : |t| ^ 4 = t ^ 4 := by
      have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [h2]
        _ = t ^ 4 := by ring
    rwa [hev, sq_abs, hp4] at h

private def d1NegLogSincSq (u : ℝ) : ℝ :=
  if u = 0 then 0 else 2 * (1 / u - Real.cos u / Real.sin u)

private lemma hasDerivAt_negLogSincSq_on_alcove {u : ℝ} (hupi : |u| < Real.pi) :
    HasDerivAt negLogSincSq (d1NegLogSincSq u) u := by
  by_cases hu0 : u = 0
  · subst hu0
    dsimp only [d1NegLogSincSq]
    simp only [↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set δ : ℝ := min 1 ε
    have hδ_pos : 0 < δ := lt_min zero_lt_one hε
    refine ⟨δ, hδ_pos, fun t ht_ne ht_dist ↦ ?_⟩
    have ht0 : t ≠ 0 := ht_ne
    rw [dist_zero_right, Real.norm_eq_abs] at ht_dist
    have ht1 : |t| ≤ 1 := ht_dist.le.trans (min_le_left _ _)
    have ht_lt : |t| < ε := ht_dist.trans_le (min_le_right _ _)
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
    rw [zero_add, negLogSincSq_zero, sub_zero, smul_eq_mul, Real.dist_eq, sub_zero]
    have hq := abs_negLogSincSq_sub_third_sq_le ht1
    have hbd : |negLogSincSq t| ≤ (1 / 2 : ℝ) * |t| ^ 2 := by
      have htri : |negLogSincSq t| ≤
          |negLogSincSq t - (1 / 3 : ℝ) * t ^ 2| + |(1 / 3 : ℝ) * t ^ 2| := by
        have heq : negLogSincSq t =
            (negLogSincSq t - (1 / 3 : ℝ) * t ^ 2) + (1 / 3 : ℝ) * t ^ 2 := by ring
        conv_lhs => rw [heq]
        exact abs_add_le _ _
      have ht4_le : t ^ 4 ≤ |t| ^ 2 := by
        have hsq1 : t ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg t) ht1
        calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
          _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg t)
          _ = |t| ^ 2 := by rw [mul_one, sq_abs]
      have h2_eq : |(1 / 3 : ℝ) * t ^ 2| = (1 / 3 : ℝ) * |t| ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg t), sq_abs]
      linarith
    rw [abs_mul, abs_inv]
    calc |t|⁻¹ * |negLogSincSq t|
        ≤ |t|⁻¹ * ((1 / 2 : ℝ) * |t| ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg t))
      _ = (1 / 2 : ℝ) * |t| := by field_simp [ht_abs_pos.ne']
      _ < ε := by linarith
  · have habs_pos : 0 < |u| := abs_pos.mpr hu0
    have hsin_abs : 0 < Real.sin |u| := Real.sin_pos_of_pos_of_lt_pi habs_pos hupi
    have hsin_ne : Real.sin u ≠ 0 := by
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · rw [abs_of_neg hneg, Real.sin_neg] at hsin_abs; linarith
      · rw [abs_of_pos hpos] at hsin_abs; exact hsin_abs.ne'
    let q : ℝ → ℝ := fun s ↦ Real.sin s / s
    have hqu_ne : q u ≠ 0 := div_ne_zero hsin_ne hu0
    have hd_q : HasDerivAt q ((Real.cos u * u - Real.sin u * 1) / u ^ 2) u :=
      (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu0
    have hd_sq : HasDerivAt (fun s ↦ (q s) ^ 2)
        (2 * q u ^ (2 - 1) * ((Real.cos u * u - Real.sin u * 1) / u ^ 2)) u :=
      hd_q.pow 2
    have hd_log := (hd_sq.log (sq_pos_of_ne_zero hqu_ne).ne').neg
    have hval : -(2 * q u ^ (2 - 1) * ((Real.cos u * u - Real.sin u * 1) / u ^ 2) /
        (q u) ^ 2) = d1NegLogSincSq u := by
      change -(2 * q u ^ 1 * ((Real.cos u * u - Real.sin u * 1) / u ^ 2) /
        (q u) ^ 2) = d1NegLogSincSq u
      dsimp only [q, d1NegLogSincSq]
      simp only [hu0, ↓reduceIte, pow_one]
      field_simp [hu0, hsin_ne]
      ring
    have hd_smooth := hd_log.congr_deriv hval
    have hop : IsOpen {s : ℝ | s ≠ 0 ∧ |s| < Real.pi} :=
      isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
    have hev : (fun s ↦ -Real.log ((q s) ^ 2)) =ᶠ[𝓝 u] negLogSincSq := by
      filter_upwards [hop.mem_nhds ⟨hu0, hupi⟩] with s hs
      rw [negLogSincSq_of_ne hs.1]
      dsimp only [q]
      rw [div_pow]
    exact hd_smooth.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_d1NegLogSincSq_punctured {u : ℝ} (hu0 : u ≠ 0) (hupi : |u| < Real.pi) :
    HasDerivAt d1NegLogSincSq (2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2)) u := by
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  have hsin_abs : 0 < Real.sin |u| := Real.sin_pos_of_pos_of_lt_pi habs_pos hupi
  have hsin_ne : Real.sin u ≠ 0 := by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · rw [abs_of_neg hneg, Real.sin_neg] at hsin_abs; linarith
    · rw [abs_of_pos hpos] at hsin_abs; exact hsin_abs.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(u ^ 2)⁻¹) u := by
    have hi := hasDerivAt_inv hu0
    have hfn : (fun s : ℝ ↦ s⁻¹) = fun s : ℝ ↦ 1 / s := funext fun _ ↦ (one_div _).symm
    rwa [hfn] at hi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos s / Real.sin s)
      ((-(Real.sin u) * Real.sin u - Real.cos u * Real.cos u) / Real.sin u ^ 2) u :=
    (Real.hasDerivAt_cos u).div (Real.hasDerivAt_sin u) hsin_ne
  have hsub := (h1.sub h2).const_mul 2
  have hval : 2 * (-(u ^ 2)⁻¹ -
      ((-(Real.sin u) * Real.sin u - Real.cos u * Real.cos u) / Real.sin u ^ 2)) =
      2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) := by
    have hcs := Real.sin_sq_add_cos_sq u
    have hnum : -(Real.sin u) * Real.sin u - Real.cos u * Real.cos u =
        -(Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
    rw [hnum, hcs]
    field_simp [hu0, hsin_ne]
    ring
  have hd_sm := hsub.congr_deriv hval
  have hop : IsOpen {s : ℝ | s ≠ 0 ∧ |s| < Real.pi} :=
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
  have hev :
      (fun s : ℝ ↦ 2 * (1 / s - Real.cos s / Real.sin s)) =ᶠ[𝓝 u] d1NegLogSincSq := by
    filter_upwards [hop.mem_nhds ⟨hu0, hupi⟩] with s hs
    simp only [d1NegLogSincSq, hs.1, ↓reduceIte]
  exact hd_sm.congr_of_eventuallyEq hev.symm

private lemma negLogSincSq_strong_midpoint_convex {u v : ℝ}
    (hu : |u| < Real.pi) (hv : |v| < Real.pi) :
    negLogSincSq ((u + v) / 2) ≤
      (negLogSincSq u + negLogSincSq v) / 2 - (1 / 12 : ℝ) * (u - v) ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ negLogSincSq t - (1 / 3 : ℝ) * t ^ 2
  let dψ : ℝ → ℝ := fun t ↦ d1NegLogSincSq t - (2 / 3 : ℝ) * t
  have hψ_deriv : ∀ {t : ℝ}, |t| < Real.pi → HasDerivAt ψ (dψ t) t := by
    intro t ht
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2) ((2 / 3 : ℝ) * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
    exact (hasDerivAt_negLogSincSq_on_alcove ht).sub hd2
  have hdψ_mono_pos : MonotoneOn dψ (Set.Ioo 0 Real.pi) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hd2 : ∀ t ∈ Set.Ioo a b,
          HasDerivAt dψ (2 * (1 / Real.sin t ^ 2 - 1 / t ^ 2) - 2 / 3) t := by
        intro t ht
        have ht_pos : 0 < t := ha.1.trans ht.1
        have ht_pi : |t| < Real.pi := by rw [abs_of_pos ht_pos]; exact ht.2.trans hb.2
        have hlin : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s) (2 / 3 : ℝ) t :=
          ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
        exact (hasDerivAt_d1NegLogSincSq_punctured ht_pos.ne' ht_pi).sub hlin
      have hcont_ab : ContinuousOn dψ (Set.Icc a b) := by
        intro t ht
        have ht_pos : 0 < t := ha.1.trans_le ht.1
        have ht_pi : |t| < Real.pi := by rw [abs_of_pos ht_pos]; exact ht.2.trans_lt hb.2
        have hd_t : HasDerivAt dψ (2 * (1 / Real.sin t ^ 2 - 1 / t ^ 2) - 2 / 3) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s) (2 / 3 : ℝ) t :=
            ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
          exact (hasDerivAt_d1NegLogSincSq_punctured ht_pos.ne' ht_pi).sub hlin
        exact hd_t.continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope dψ
        (fun t ↦ 2 * (1 / Real.sin t ^ 2 - 1 / t ^ 2) - 2 / 3) hlt hcont_ab hd2
      have hc_pos : 0 < c := ha.1.trans hc.1
      have hc_pi : |c| < Real.pi := by rw [abs_of_pos hc_pos]; exact hc.2.trans hb.2
      have hge := two_div_three_le_negLogSincSq_d2 hc_pos.ne' hc_pi
      have hsub_pos : 0 < b - a := sub_pos.mpr hlt
      have hdiv_nn : 0 ≤ (dψ b - dψ a) / (b - a) := by linarith
      have hnum_nn : 0 ≤ dψ b - dψ a :=
        (div_nonneg_iff.mp hdiv_nn).resolve_right
          (fun h ↦ absurd h.2 (not_le_of_gt hsub_pos)) |>.1
      linarith
  have hdψ_nn_pos : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) Real.pi → 0 ≤ dψ t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    set ε : ℝ := min (t / 2) (min 1 (-dψ t))
    have hε_pos : 0 < ε := lt_min (half_pos ht.1) (lt_min zero_lt_one (by linarith))
    have hε_lt_t : ε < t := (min_le_left _ _).trans_lt (by linarith [ht.1])
    have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le_neg : ε ≤ -dψ t := (min_le_right _ _).trans (min_le_right _ _)
    have hε_pi : ε < Real.pi := hε_lt_t.trans ht.2
    obtain ⟨hsin_lo, -, -, hcos_hi⟩ := sin_cos_taylor_five_step hε_pos.le
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_pi
    have hsin_le : Real.sin ε ≤ ε := Real.sin_lt hε_pos |>.le
    have hnum_lo : ε ^ 3 / 3 - ε ^ 5 / 24 ≤ Real.sin ε - ε * Real.cos ε := by
      have hmul : ε * Real.cos ε ≤ ε * (1 - ε ^ 2 / 2 + ε ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hcos_hi hε_pos.le
      have hexp : ε * (1 - ε ^ 2 / 2 + ε ^ 4 / 24) = ε - ε ^ 3 / 2 + ε ^ 5 / 24 := by ring
      linarith
    have hnum_pos : 0 < ε ^ 3 / 3 - ε ^ 5 / 24 := by
      have h53 : ε ^ 5 ≤ ε ^ 3 := by
        have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
        calc ε ^ 5 = ε ^ 3 * ε ^ 2 := by ring
          _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hε_pos.le 3)
          _ = ε ^ 3 := mul_one _
      have h3p : 0 < ε ^ 3 := pow_pos hε_pos 3
      linarith
    have hd_lo : -(ε ^ 3 / 12) ≤ dψ ε := by
      dsimp only [dψ, d1NegLogSincSq]
      simp only [hε_pos.ne', ↓reduceIte]
      have hrew : 2 * (1 / ε - Real.cos ε / Real.sin ε) =
          2 * (Real.sin ε - ε * Real.cos ε) / (ε * Real.sin ε) := by
        field_simp [hε_pos.ne', hsin_pos.ne']
      rw [hrew]
      have hden_le : ε * Real.sin ε ≤ ε ^ 2 := by
        calc ε * Real.sin ε ≤ ε * ε := mul_le_mul_of_nonneg_left hsin_le hε_pos.le
          _ = ε ^ 2 := (sq ε).symm
      have hq1 : 2 * (ε ^ 3 / 3 - ε ^ 5 / 24) / ε ^ 2 ≤
          2 * (Real.sin ε - ε * Real.cos ε) / (ε * Real.sin ε) := by
        have ha : 2 * (ε ^ 3 / 3 - ε ^ 5 / 24) / ε ^ 2 ≤
            2 * (ε ^ 3 / 3 - ε ^ 5 / 24) / (ε * Real.sin ε) :=
          div_le_div_of_nonneg_left (by linarith) (mul_pos hε_pos hsin_pos) hden_le
        have hb : 2 * (ε ^ 3 / 3 - ε ^ 5 / 24) / (ε * Real.sin ε) ≤
            2 * (Real.sin ε - ε * Real.cos ε) / (ε * Real.sin ε) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hε_pos hsin_pos).le
        exact ha.trans hb
      have hsimp : 2 * (ε ^ 3 / 3 - ε ^ 5 / 24) / ε ^ 2 = (2 / 3 : ℝ) * ε - ε ^ 3 / 12 := by
        field_simp [hε_pos.ne']; ring
      linarith
    have hd_mon : dψ ε ≤ dψ t := hdψ_mono_pos ⟨hε_pos, hε_pi⟩ ht hε_lt_t.le
    have hε3_le : ε ^ 3 ≤ ε := by
      have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
      calc ε ^ 3 = ε * ε ^ 2 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h2 hε_pos.le
        _ = ε := mul_one _
    linarith
  have hdψ_odd : ∀ t : ℝ, dψ (-t) = -dψ t := fun t ↦ by
    dsimp only [dψ, d1NegLogSincSq]
    by_cases ht0 : t = 0
    · rw [ht0, neg_zero]; simp only [↓reduceIte]; ring
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht0
      simp only [ht0, hnt, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      ring
  have hdψ_zero : dψ 0 = 0 := by
    dsimp only [dψ, d1NegLogSincSq]; simp only [↓reduceIte]; ring
  have hdψ_mono_all : ∀ {a b : ℝ},
      |a| < Real.pi → |b| < Real.pi → a ≤ b → dψ a ≤ dψ b := by
    intro a b ha hb hab
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · have hna : -a ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨neg_pos.mpr ha_neg, by rwa [abs_of_neg ha_neg] at ha⟩
        have hnb : -b ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨neg_pos.mpr hb_neg, by rwa [abs_of_neg hb_neg] at hb⟩
        have hm := hdψ_mono_pos hnb hna (neg_le_neg hab)
        rw [hdψ_odd b, hdψ_odd a] at hm; linarith
      · have hna : -a ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨neg_pos.mpr ha_neg, by rwa [abs_of_neg ha_neg] at ha⟩
        have hnn := hdψ_nn_pos hna
        rw [hdψ_zero]; have ho := hdψ_odd a; linarith
      · have hna : -a ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨neg_pos.mpr ha_neg, by rwa [abs_of_neg ha_neg] at ha⟩
        have hpb : b ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨hb_pos, by rwa [abs_of_pos hb_pos] at hb⟩
        have h1 := hdψ_nn_pos hna
        have h2 := hdψ_nn_pos hpb
        have ho := hdψ_odd a
        linarith
    · rw [hdψ_zero]
      rcases eq_or_lt_of_le hab with rfl | hb_pos
      · rw [hdψ_zero]
      · exact hdψ_nn_pos ⟨hb_pos, by rwa [abs_of_pos hb_pos] at hb⟩
    · have hb_pos : 0 < b := ha_pos.trans_le hab
      exact hdψ_mono_pos ⟨ha_pos, by rwa [abs_of_pos ha_pos] at ha⟩
        ⟨hb_pos, by rwa [abs_of_pos hb_pos] at hb⟩ hab
  have hψ_mid : ψ ((u + v) / 2) ≤ (ψ u + ψ v) / 2 := by
    wlog huv_le : u ≤ v generalizing u v
    · have hsym := this hv hu (le_of_not_ge huv_le)
      rwa [add_comm v u, add_comm (ψ v) (ψ u)] at hsym
    rcases eq_or_lt_of_le huv_le with rfl | hlt
    · have hm : (u + u) / 2 = u := by ring
      rw [hm]; linarith
    · set m : ℝ := (u + v) / 2
      have hum : u < m := by dsimp only [m]; linarith
      have hmv : m < v := by dsimp only [m]; linarith
      have h_abs_seg : ∀ {t : ℝ}, u ≤ t → t ≤ v → |t| < Real.pi := fun {t} h1 h2 ↦ by
        rw [abs_lt] at hu hv ⊢
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c₁, hc₁, hsl₁⟩ := exists_hasDerivAt_eq_slope ψ dψ hum
        (fun t ht ↦
          (hψ_deriv (h_abs_seg ht.1 (ht.2.trans hmv.le))).continuousAt.continuousWithinAt)
        (fun t ht ↦ hψ_deriv (h_abs_seg ht.1.le (ht.2.le.trans hmv.le)))
      obtain ⟨c₂, hc₂, hsl₂⟩ := exists_hasDerivAt_eq_slope ψ dψ hmv
        (fun t ht ↦
          (hψ_deriv (h_abs_seg (hum.le.trans ht.1) ht.2)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hψ_deriv (h_abs_seg (hum.le.trans ht.1.le) ht.2.le))
      have hc12 : dψ c₁ ≤ dψ c₂ := hdψ_mono_all
        (h_abs_seg hc₁.1.le (hc₁.2.le.trans hmv.le))
        (h_abs_seg (hum.le.trans hc₂.1.le) hc₂.2.le)
        (hc₁.2.le.trans hc₂.1.le)
      have hstep : m - u = v - m := by dsimp only [m]; ring
      have hp : 0 < m - u := sub_pos.mpr hum
      have eq1 : ψ m - ψ u = dψ c₁ * (m - u) := (div_eq_iff hp.ne').mp hsl₁.symm
      have eq2 : ψ v - ψ m = dψ c₂ * (m - u) := by
        rw [← hstep] at hsl₂
        exact (div_eq_iff hp.ne').mp hsl₂.symm
      have hmul := mul_le_mul_of_nonneg_right hc12 hp.le
      linarith
  dsimp only [ψ] at hψ_mid
  have halg : (1 / 3 : ℝ) * ((u + v) / 2) ^ 2 =
      ((1 / 3 : ℝ) * u ^ 2 + (1 / 3 : ℝ) * v ^ 2) / 2 - (1 / 12 : ℝ) * (u - v) ^ 2 := by ring
  linarith

/-- Exact positive-root quadratic Casimir identity on `Fin N`: for traceless `Δ : Fin N → ℝ`
    (`∑ k, Δ k = 0`), `∑_{i < j} ((Δ i - Δ j) / 2)^2 = (N / 4) * ∑ k, (Δ k)^2`. -/
private lemma sun_traceless_rootPair_sum_sq {N : ℕ} (Δ : Fin N → ℝ)
    (htr : ∑ k : Fin N, Δ k = 0) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      ((Δ i - Δ j) / 2) ^ 2) =
    ((N : ℝ) / 4) * ∑ k : Fin N, (Δ k) ^ 2 := by
  let S_up : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
    (Δ i - Δ j) ^ 2
  let S_lo : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
    (Δ i - Δ j) ^ 2
  have hlo_eq_up : S_lo = S_up := by
    dsimp only [S_lo, S_up]
    have h1 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
        (Δ i - Δ j) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, if j < i then (Δ i - Δ j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    have h2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        (Δ i - Δ j) ^ 2) =
        ∑ j : Fin N, ∑ i : Fin N, if j < i then (Δ j - Δ i) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_filter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]; ring
    · simp only [hji, ↓reduceIte]
  have htot_eq : (∑ i : Fin N, ∑ j : Fin N, (Δ i - Δ j) ^ 2) = S_up + S_lo := by
    dsimp only [S_up, S_lo]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt_of_gt hij
      simp only [hij, hnot, ↓reduceIte, add_zero]
    · simp only [lt_irrefl, ↓reduceIte, sub_self, zero_pow two_ne_zero, add_zero]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp only [hnot, hji, ↓reduceIte, zero_add]
  have hexpand : (∑ i : Fin N, ∑ j : Fin N, (Δ i - Δ j) ^ 2) =
      2 * (N : ℝ) * ∑ k : Fin N, (Δ k) ^ 2 := by
    have hpt : ∀ i j : Fin N, (Δ i - Δ j) ^ 2 =
        (Δ i) ^ 2 + (Δ j) ^ 2 - 2 * (Δ i * Δ j) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin N, ∑ _j : Fin N, (Δ i) ^ 2) =
        (N : ℝ) * ∑ i : Fin N, (Δ i) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hs2 : (∑ _i : Fin N, ∑ j : Fin N, (Δ j) ^ 2) =
        (N : ℝ) * ∑ j : Fin N, (Δ j) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (Δ i * Δ j)) = 0 := by
      have hmul : (∑ i : Fin N, ∑ j : Fin N, 2 * (Δ i * Δ j)) =
          2 * ((∑ i : Fin N, Δ i) * (∑ j : Fin N, Δ j)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      rw [hmul, htr, zero_mul, mul_zero]
    rw [hs1, hs2, hs3, sub_zero]; ring
  have hS_up : S_up = (N : ℝ) * ∑ k : Fin N, (Δ k) ^ 2 := by
    rw [hlo_eq_up] at htot_eq
    have h2N : 2 * (N : ℝ) * ∑ k : Fin N, (Δ k) ^ 2 =
        (N : ℝ) * (∑ k : Fin N, (Δ k) ^ 2) + (N : ℝ) * (∑ k : Fin N, (Δ k) ^ 2) := by ring
    linarith [htot_eq, hexpand, h2N]
  have hquarter : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      ((Δ i - Δ j) / 2) ^ 2) = (1 / 4 : ℝ) * S_up := by
    dsimp only [S_up]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquarter, hS_up]; ring

/-- **CCBL1 (`sun_haar_log_jacobian_concave_on_alcove_cube`):**
    All-`SU(N)` (`N ≥ 2`) root-pair Haar negative log-Jacobian smoothness, `2 / 3` curvature
    floor, and `(N / 48)` traceless Cartan strong midpoint convexity:
    1. `negLogSincSq` is even, continuous on `{u | |u| < π}`, non-negative on `(-π, π)`, has
       second derivative `2 * (1 / sin^2 u - 1 / u^2) ≥ 2 / 3 > 0` for `0 < |u| < π`, and obeys
       `(2 / 3)`-strong midpoint convexity on `(-π, π)`;
    2. For every `N ≥ 2`, `sunRootHaarNegLogJac N` is continuous on the alcove cube
       `{H : Fin N → ℝ | ∀ i, |H i| < π}`, even, non-negative, and satisfies exact `(N / 48)`
       strong midpoint convexity on traceless Cartan vectors (`∑ H₁ = 0`, `∑ H₂ = 0`);
    3. For any finite root-functional family `α_root : Φ → Fin D → ℝ` on `[-r_sf, r_sf]^D`
       with `∑ k, |α_root r k| * r_sf < 2 * π`,
       `x ↦ ∑ r : Φ, negLogSincSq ((∑ k, α_root r k * x k) / 2)` is continuous, even,
       non-negative, and midpoint-convex (`Hess ⪰ 0`) on `[-r_sf, r_sf]^D`. -/
theorem sun_haar_log_jacobian_concave_on_alcove_cube :
    (∀ u : ℝ, negLogSincSq (-u) = negLogSincSq u) ∧
    ContinuousOn negLogSincSq {u : ℝ | |u| < Real.pi} ∧
    (∀ {u : ℝ}, |u| < Real.pi → 0 ≤ negLogSincSq u) ∧
    (∀ {u : ℝ}, u ≠ 0 → |u| < Real.pi →
      (2 / 3 : ℝ) ≤ 2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2)) ∧
    (∀ {u v : ℝ}, |u| < Real.pi → |v| < Real.pi →
      negLogSincSq ((u + v) / 2) ≤
        (negLogSincSq u + negLogSincSq v) / 2 - (1 / 12 : ℝ) * (u - v) ^ 2) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      ContinuousOn (sunRootHaarNegLogJac N) {H : Fin N → ℝ | ∀ i : Fin N, |H i| < Real.pi} ∧
      (∀ H : Fin N → ℝ, sunRootHaarNegLogJac N (-H) = sunRootHaarNegLogJac N H) ∧
      (∀ H : Fin N → ℝ,
        (∀ i : Fin N, |H i| < Real.pi) → 0 ≤ sunRootHaarNegLogJac N H) ∧
      (∀ H₁ H₂ : Fin N → ℝ,
        (∀ i : Fin N, |H₁ i| < Real.pi) → (∀ i : Fin N, |H₂ i| < Real.pi) →
        ∑ i : Fin N, H₁ i = 0 → ∑ i : Fin N, H₂ i = 0 →
        sunRootHaarNegLogJac N (fun i ↦ (H₁ i + H₂ i) / 2) ≤
          (sunRootHaarNegLogJac N H₁ + sunRootHaarNegLogJac N H₂) / 2 -
            ((N : ℝ) / 48) * ∑ i : Fin N, (H₁ i - H₂ i) ^ 2)) ∧
    (∀ {Φ : Type*} [Fintype Φ] {D : ℕ} {r_sf : ℝ} (_hr : 0 ≤ r_sf)
      (α_root : Φ → Fin D → ℝ),
      (∀ r : Φ, ∑ k : Fin D, |α_root r k| * r_sf < 2 * Real.pi) →
      let J_cube : (Fin D → ℝ) → ℝ := fun x ↦
        ∑ r : Φ, negLogSincSq ((∑ k : Fin D, α_root r k * x k) / 2)
      ContinuousOn J_cube {x : Fin D → ℝ | ∀ k : Fin D, |x k| ≤ r_sf} ∧
      (∀ x : Fin D → ℝ, J_cube (-x) = J_cube x) ∧
      (∀ x y : Fin D → ℝ,
        (∀ k : Fin D, |x k| ≤ r_sf) → (∀ k : Fin D, |y k| ≤ r_sf) →
        0 ≤ J_cube x ∧
        J_cube (fun k ↦ (x k + y k) / 2) ≤ (J_cube x + J_cube y) / 2)) := by
  have hcont_sinc : ContinuousOn negLogSincSq {u : ℝ | |u| < Real.pi} :=
    fun u hu ↦ (hasDerivAt_negLogSincSq_on_alcove hu).continuousAt.continuousWithinAt
  have hnn_sinc : ∀ {u : ℝ}, |u| < Real.pi → 0 ≤ negLogSincSq u := by
    intro u hu
    have hm := negLogSincSq_strong_midpoint_convex hu
      (by rw [abs_neg]; exact hu : |-u| < Real.pi)
    have havg : (u + -u) / 2 = 0 := by ring
    rw [havg, negLogSincSq_zero, negLogSincSq_even] at hm
    have hsq : 0 ≤ (1 / 12 : ℝ) * (u - -u) ^ 2 := by positivity
    linarith
  refine ⟨negLogSincSq_even, hcont_sinc, fun hu ↦ hnn_sinc hu,
    fun hu0 hupi ↦ two_div_three_le_negLogSincSq_d2 hu0 hupi,
    fun hu hv ↦ negLogSincSq_strong_midpoint_convex hu hv,
    fun {N} _hN ↦ ?_, fun {Φ} _ {D} {r_sf} _hr α_root hα_pi ↦ ?_⟩
  · have habs2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    have hdiff_pi : ∀ {H : Fin N → ℝ}, (∀ i : Fin N, |H i| < Real.pi) →
        ∀ i j : Fin N, |(H i - H j) / 2| < Real.pi := fun {H} hH i j ↦ by
      rw [abs_div, habs2]
      have ht := (abs_sub (H i) (H j)).trans_lt (add_lt_add (hH i) (hH j))
      linarith
    have hcont_N : ContinuousOn (sunRootHaarNegLogJac N)
        {H : Fin N → ℝ | ∀ i : Fin N, |H i| < Real.pi} := by
      unfold sunRootHaarNegLogJac
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hlin : Continuous (fun H : Fin N → ℝ ↦ (H i - H j) / 2) :=
        ((continuous_apply i).sub (continuous_apply j)).div_const 2
      exact hcont_sinc.comp hlin.continuousOn (fun H hH ↦ hdiff_pi hH i j)
    have heven_N : ∀ H : Fin N → ℝ,
        sunRootHaarNegLogJac N (-H) = sunRootHaarNegLogJac N H := fun H ↦ by
      unfold sunRootHaarNegLogJac
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : ((-H) i - (-H) j) / 2 = -((H i - H j) / 2) := by
        simp only [Pi.neg_apply]; ring
      rw [hneg, negLogSincSq_even]
    have hnn_N : ∀ H : Fin N → ℝ, (∀ i : Fin N, |H i| < Real.pi) →
        0 ≤ sunRootHaarNegLogJac N H := fun H hH ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn_sinc (hdiff_pi hH i j)
    refine ⟨hcont_N, heven_N, hnn_N, fun H₁ H₂ hH₁ hH₂ htr₁ htr₂ ↦ ?_⟩
    have hterm : ∀ i j : Fin N,
        negLogSincSq (((H₁ i + H₂ i) / 2 - (H₁ j + H₂ j) / 2) / 2) ≤
          (negLogSincSq ((H₁ i - H₁ j) / 2) + negLogSincSq ((H₂ i - H₂ j) / 2)) / 2 -
            (1 / 12 : ℝ) * (((H₁ i - H₂ i) - (H₁ j - H₂ j)) / 2) ^ 2 := fun i j ↦ by
      have hm := negLogSincSq_strong_midpoint_convex (hdiff_pi hH₁ i j) (hdiff_pi hH₂ i j)
      have ha1 : ((H₁ i + H₂ i) / 2 - (H₁ j + H₂ j) / 2) / 2 =
          ((H₁ i - H₁ j) / 2 + (H₂ i - H₂ j) / 2) / 2 := by ring
      have ha2 : (H₁ i - H₁ j) / 2 - (H₂ i - H₂ j) / 2 =
          ((H₁ i - H₂ i) - (H₁ j - H₂ j)) / 2 := by ring
      rwa [← ha1, ha2] at hm
    have hsum_le : sunRootHaarNegLogJac N (fun i ↦ (H₁ i + H₂ i) / 2) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          ((negLogSincSq ((H₁ i - H₁ j) / 2) + negLogSincSq ((H₂ i - H₂ j) / 2)) / 2 -
            (1 / 12 : ℝ) * (((H₁ i - H₂ i) - (H₁ j - H₂ j)) / 2) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    have hrhs_eq :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          ((negLogSincSq ((H₁ i - H₁ j) / 2) + negLogSincSq ((H₂ i - H₂ j) / 2)) / 2 -
            (1 / 12 : ℝ) * (((H₁ i - H₂ i) - (H₁ j - H₂ j)) / 2) ^ 2)) =
        (sunRootHaarNegLogJac N H₁ + sunRootHaarNegLogJac N H₂) / 2 -
          (1 / 12 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            (((H₁ i - H₂ i) - (H₁ j - H₂ j)) / 2) ^ 2 := by
      unfold sunRootHaarNegLogJac
      simp_rw [Finset.sum_sub_distrib, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum]
    have htr_diff : ∑ k : Fin N, (H₁ k - H₂ k) = 0 := by
      rw [Finset.sum_sub_distrib, htr₁, htr₂, sub_self]
    have hcas := sun_traceless_rootPair_sum_sq (fun k ↦ H₁ k - H₂ k) htr_diff
    rw [hrhs_eq, hcas] at hsum_le
    exact hsum_le.trans_eq (by ring)
  · intro J_cube
    have habs2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    have hlin_pi : ∀ {x : Fin D → ℝ}, (∀ k : Fin D, |x k| ≤ r_sf) →
        ∀ r : Φ, |(∑ k : Fin D, α_root r k * x k) / 2| < Real.pi := fun {x} hx r ↦ by
      rw [abs_div, habs2]
      have h1 : |∑ k : Fin D, α_root r k * x k| ≤ ∑ k : Fin D, |α_root r k| * r_sf := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
      have h2 := hα_pi r
      linarith
    have hc : ContinuousOn J_cube {x : Fin D → ℝ | ∀ k : Fin D, |x k| ≤ r_sf} := by
      dsimp only [J_cube]
      refine continuousOn_finsetSum _ fun r _ ↦ ?_
      have hl : Continuous (fun x : Fin D → ℝ ↦ (∑ k : Fin D, α_root r k * x k) / 2) :=
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k)).div_const 2
      exact hcont_sinc.comp hl.continuousOn (fun x hx ↦ hlin_pi hx r)
    have hev : ∀ x : Fin D → ℝ, J_cube (-x) = J_cube x := fun x ↦ by
      dsimp only [J_cube]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hn : (∑ k : Fin D, α_root r k * (-x) k) / 2 =
          -((∑ k : Fin D, α_root r k * x k) / 2) := by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]
      rw [hn, negLogSincSq_even]
    refine ⟨hc, hev, fun x y hx hy ↦ ⟨?_, ?_⟩⟩
    · exact Finset.sum_nonneg fun r _ ↦ hnn_sinc (hlin_pi hx r)
    · dsimp only [J_cube]
      have hstep : ∀ r : Φ,
          negLogSincSq ((∑ k : Fin D, α_root r k * ((x k + y k) / 2)) / 2) ≤
            (negLogSincSq ((∑ k : Fin D, α_root r k * x k) / 2) +
              negLogSincSq ((∑ k : Fin D, α_root r k * y k) / 2)) / 2 := fun r ↦ by
        have hm := negLogSincSq_strong_midpoint_convex (hlin_pi hx r) (hlin_pi hy r)
        have ha : (∑ k : Fin D, α_root r k * ((x k + y k) / 2)) / 2 =
            ((∑ k : Fin D, α_root r k * x k) / 2 +
              (∑ k : Fin D, α_root r k * y k) / 2) / 2 := by
          have hs : (∑ k : Fin D, α_root r k * ((x k + y k) / 2)) =
              ((∑ k : Fin D, α_root r k * x k) + (∑ k : Fin D, α_root r k * y k)) / 2 := by
            simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
          rw [hs]; ring
        rw [ha]
        have hsq : 0 ≤ (1 / 12 : ℝ) *
            ((∑ k : Fin D, α_root r k * x k) / 2 -
              (∑ k : Fin D, α_root r k * y k) / 2) ^ 2 := by positivity
        linarith
      refine (Finset.sum_le_sum fun r _ ↦ hstep r).trans_eq ?_
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]

/-! ## Section 2 (`CCBL2`): Non-Abelian Cubic BCH Hessian Perturbation Floor on `[-r_sf, r_sf]^D`
    vs `Pass 133.3` `96`-Plaquette Sum-Ball Indefinite Foil -/

/-- 1D MVT segment-curvature to midpoint strong convexity helper on `[-1, 1]`. -/
private lemma segment_d2_ge_implies_midpoint_strong_convex
    {γ γ' : ℝ → ℝ} {K_curv : ℝ}
    (hcont : ContinuousOn γ (Set.Icc (-1) 1))
    (hd1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hd2_mono : ∀ {a b : ℝ},
      a ∈ Set.Ioo (-1 : ℝ) 1 → b ∈ Set.Ioo (-1 : ℝ) 1 → a ≤ b →
      γ' a - K_curv * a ≤ γ' b - K_curv * b) :
    γ 0 ≤ (γ 1 + γ (-1)) / 2 - K_curv / 2 := by
  let ψ : ℝ → ℝ := fun t ↦ γ t - (K_curv / 2) * t ^ 2
  let dψ : ℝ → ℝ := fun t ↦ γ' t - K_curv * t
  have hψ_cont : ContinuousOn ψ (Set.Icc (-1) 1) :=
    hcont.sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
  have hψ_d : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ (dψ t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ (K_curv / 2) * s ^ 2) (K_curv * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (K_curv / 2)).congr_deriv (by ring)
    exact (hd1 t ht).sub hq
  obtain ⟨c₁, hc₁, hsl₁⟩ :=
    exists_hasDerivAt_eq_slope ψ dψ (by norm_num : (-1 : ℝ) < 0)
    (hψ_cont.mono (Set.Icc_subset_Icc_right zero_le_one))
    (fun t ht ↦ hψ_d t ⟨ht.1, ht.2.trans zero_lt_one⟩)
  obtain ⟨c₂, hc₂, hsl₂⟩ := exists_hasDerivAt_eq_slope ψ dψ zero_lt_one
    (hψ_cont.mono (Set.Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))
    (fun t ht ↦ hψ_d t ⟨(by norm_num : (-1 : ℝ) < 0).trans ht.1, ht.2⟩)
  have hc12 : dψ c₁ ≤ dψ c₂ := hd2_mono
    ⟨hc₁.1, hc₁.2.trans zero_lt_one⟩
    ⟨(by norm_num : (-1 : ℝ) < 0).trans hc₂.1, hc₂.2⟩
    (hc₁.2.le.trans hc₂.1.le)
  have eq1 : ψ 0 - ψ (-1) = dψ c₁ := by
    have h : (0 : ℝ) - (-1) = 1 := by norm_num
    rw [h, div_one] at hsl₁; exact hsl₁.symm
  have eq2 : ψ 1 - ψ 0 = dψ c₂ := by
    rw [sub_zero, div_one] at hsl₂; exact hsl₂.symm
  dsimp only [ψ] at eq1 eq2
  norm_num at eq1 eq2
  linarith

/-- **CCBL2 (`nonabelian_plaquette_bch_hessian_floor_on_cube`):**
    1. **Convex `L^∞` Cube BCH Hessian Floor (`∀ i : Fin D, |x i| ≤ r_sf`):** For `0 < β`,
       `0 < C_BCH`, and `r_sf ≤ 1 / (36 * C_BCH)`, `CSHM1`'s `(1 / 18) * ∑_i v_i^2 ≤ Q_flat`
       and cubic BCH commutator bound `|R_bch x v| ≤ C_BCH * r_sf * ∑_i v_i^2` yield
       `(β / 36) * ∑_i v_i^2 ≤ β * (Q_flat x v + R_bch x v)` everywhere on `[-r_sf, r_sf]^D`
       (and strictly `> (β / 36) * ∑_i v_i^2` for `v ≠ 0` when `r_sf < 1 / (36 * C_BCH)`);
    2. **Zero-PDE Segment-`C^2` + Haar Convexity to Midpoint `(β / 36)`-Strong Convexity:**
       Whenever `S_cell` is continuous on `[-r_sf, r_sf]^D` with directional second derivative
       `≥ (β / 36) * ∑_i h_i^2` along interior segments `m + t • h` and `J_negLog` is
       midpoint-convex on `[-r_sf, r_sf]^D` (`CCBL1`), `W_tot := S_cell + J_negLog` obeys
       `W_tot ((x + y) / 2) ≤ (W_tot x + W_tot y) / 2 - ((β / 36) / 8) * ∑_i (x_i - y_i)^2`;
    3. **Sharp `Pass 133.3` `96`-Plaquette `ℓ_1` Sum-Ball Refusal (`CCBLForged1` Contrast):**
       At `r_sf = 1 / 72 < 1 / 36`, `C_BCH = 1`, there exist `x_spike, v₀ : Fin 96 → ℝ` with
       `∑ p : Fin 96, |x_spike p| ≤ 96 * r_sf` and `∑ p : Fin 96, (v₀ p)^2 = 1` yet
       `(1 / 18) * ∑_p (v₀ p)^2 - C_BCH * (∑_p |x_spike p| * (v₀ p)^2) = -23 / 18 < 0`. -/
theorem nonabelian_plaquette_bch_hessian_floor_on_cube
    {D : ℕ} {β C_BCH r_sf : ℝ} (hβ : 0 < β) (hC : 0 < C_BCH)
    (hr_sf : r_sf ≤ 1 / (36 * C_BCH))
    (x : Fin D → ℝ) (hx_cube : ∀ i : Fin D, |x i| ≤ r_sf) :
    (∀ (Q_flat R_bch : (Fin D → ℝ) → (Fin D → ℝ) → ℝ) (v : Fin D → ℝ),
      (1 / 18 : ℝ) * (∑ i : Fin D, (v i) ^ 2) ≤ Q_flat x v →
      (∀ z : Fin D → ℝ, (∀ i : Fin D, |z i| ≤ r_sf) →
        |R_bch z v| ≤ C_BCH * r_sf * ∑ i : Fin D, (v i) ^ 2) →
      (β / 36) * (∑ i : Fin D, (v i) ^ 2) ≤ β * (Q_flat x v + R_bch x v)) ∧
    (∀ (S_cell J_negLog : (Fin D → ℝ) → ℝ) (dS_dir d2S_dir :
        (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ),
      ContinuousOn S_cell {z : Fin D → ℝ | ∀ i : Fin D, |z i| ≤ r_sf} →
      (∀ z₁ z₂ : Fin D → ℝ,
        (∀ i : Fin D, |z₁ i| ≤ r_sf) → (∀ i : Fin D, |z₂ i| ≤ r_sf) →
        J_negLog (fun i ↦ (z₁ i + z₂ i) / 2) ≤ (J_negLog z₁ + J_negLog z₂) / 2) →
      (∀ (m h : Fin D → ℝ),
        (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i : Fin D, |m i + t * h i| ≤ r_sf) →
        (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ S_cell (fun i ↦ m i + s * h i)) (dS_dir m h t) t ∧
          HasDerivAt (dS_dir m h) (d2S_dir m h t) t ∧
          (β / 36) * (∑ i : Fin D, (h i) ^ 2) ≤ d2S_dir m h t)) →
      ∀ y : Fin D → ℝ, (∀ i : Fin D, |y i| ≤ r_sf) →
        (S_cell (fun i ↦ (x i + y i) / 2) + J_negLog (fun i ↦ (x i + y i) / 2)) ≤
          ((S_cell x + J_negLog x) + (S_cell y + J_negLog y)) / 2 -
            ((β / 36) / 8) * ∑ i : Fin D, (x i - y i) ^ 2) ∧
    (∃ (x_spike v₀ : Fin 96 → ℝ),
      (∑ p : Fin 96, |x_spike p|) ≤ 96 * (1 / 72 : ℝ) ∧
      (∑ p : Fin 96, (v₀ p) ^ 2) = 1 ∧
      (1 / 18 : ℝ) * (∑ p : Fin 96, (v₀ p) ^ 2) -
        1 * (∑ p : Fin 96, |x_spike p| * (v₀ p) ^ 2) = -(23 / 18 : ℝ)) := by
  have hCr_le : C_BCH * r_sf ≤ 1 / 36 := by
    have hm := mul_le_mul_of_nonneg_left hr_sf hC.le
    have hrhs : C_BCH * (1 / (36 * C_BCH)) = 1 / 36 := by field_simp [hC.ne']
    rwa [hrhs] at hm
  refine ⟨fun Q_flat R_bch v hQ hR ↦ ?_,
    fun S_cell J_negLog dS_dir d2S_dir hS_cont hJ_mid hseg y hy_cube ↦ ?_, ?_⟩
  · have hRv : -(C_BCH * r_sf * ∑ i : Fin D, (v i) ^ 2) ≤ R_bch x v :=
      (abs_le.mp (hR x hx_cube)).1
    have hsum_nn : 0 ≤ ∑ i : Fin D, (v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcr_v : C_BCH * r_sf * (∑ i : Fin D, (v i) ^ 2) ≤
        (1 / 36 : ℝ) * (∑ i : Fin D, (v i) ^ 2) :=
      mul_le_mul_of_nonneg_right hCr_le hsum_nn
    have hcore : (1 / 36 : ℝ) * (∑ i : Fin D, (v i) ^ 2) ≤ Q_flat x v + R_bch x v := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hcore hβ.le
    exact (by ring : (β / 36) * (∑ i : Fin D, (v i) ^ 2) =
      β * ((1 / 36 : ℝ) * ∑ i : Fin D, (v i) ^ 2)).trans_le hm
  · let m : Fin D → ℝ := fun i ↦ (x i + y i) / 2
    let h : Fin D → ℝ := fun i ↦ (x i - y i) / 2
    have hconv_seg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i : Fin D, |m i + t * h i| ≤ r_sf := by
      intro t ht i
      have hrew : m i + t * h i = ((1 + t) / 2) * x i + ((1 - t) / 2) * y i := by
        dsimp only [m, h]; ring
      have hw1 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
      have hw2 : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
      rw [hrew]
      calc |((1 + t) / 2) * x i + ((1 - t) / 2) * y i|
          ≤ |((1 + t) / 2) * x i| + |((1 - t) / 2) * y i| := abs_add_le _ _
        _ = ((1 + t) / 2) * |x i| + ((1 - t) / 2) * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
        _ ≤ ((1 + t) / 2) * r_sf + ((1 - t) / 2) * r_sf :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_cube i) hw1)
              (mul_le_mul_of_nonneg_left (hy_cube i) hw2)
        _ = r_sf := by ring
    let γ : ℝ → ℝ := fun t ↦ S_cell (fun i ↦ m i + t * h i)
    set K_c : ℝ := (β / 36) * ∑ i : Fin D, (h i) ^ 2
    have hγ_cont : ContinuousOn γ (Set.Icc (-1) 1) := by
      have hl : Continuous (fun (t : ℝ) (i : Fin D) ↦ m i + t * h i) :=
        continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
      exact hS_cont.comp hl.continuousOn (fun t ht ↦ hconv_seg t ht)
    have hseg_mh := hseg m h hconv_seg
    have hd2_mono : ∀ {a b : ℝ}, a ∈ Set.Ioo (-1 : ℝ) 1 → b ∈ Set.Ioo (-1 : ℝ) 1 →
        a ≤ b → dS_dir m h a - K_c * a ≤ dS_dir m h b - K_c * b := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · let φ : ℝ → ℝ := fun s ↦ dS_dir m h s - K_c * s
        have hφ_d : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
            HasDerivAt φ (d2S_dir m h s - K_c) s := fun s hs ↦ by
          have hl : HasDerivAt (fun u : ℝ ↦ K_c * u) K_c s :=
            ((hasDerivAt_id s).const_mul K_c).congr_deriv (by ring)
          exact (hseg_mh s hs).2.1.sub hl
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope φ
          (fun s ↦ d2S_dir m h s - K_c) hlt
          (fun s hs ↦ (hφ_d s ⟨ha.1.trans_le hs.1,
            hs.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt)
          (fun s hs ↦ hφ_d s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
        have hge : 0 ≤ d2S_dir m h c - K_c :=
          sub_nonneg.mpr (hseg_mh c ⟨ha.1.trans hc.1, hc.2.trans hb.2⟩).2.2
        have hbp : 0 < b - a := sub_pos.mpr hlt
        have hdiv : 0 ≤ (φ b - φ a) / (b - a) := hsl ▸ hge
        have hnum : 0 ≤ φ b - φ a :=
          (div_nonneg_iff.mp hdiv).resolve_right
            (fun hn ↦ absurd hn.2 (not_le_of_gt hbp)) |>.1
        dsimp only [φ] at hnum; linarith
    have hmid_S := segment_d2_ge_implies_midpoint_strong_convex hγ_cont
      (fun t ht ↦ (hseg_mh t ht).1) hd2_mono
    have hγ0 : γ 0 = S_cell m := by
      dsimp only [γ]; congr 1; funext i; ring
    have hγ1 : γ 1 = S_cell x := by
      dsimp only [γ, m, h]; congr 1; funext i; ring
    have hγm1 : γ (-1) = S_cell y := by
      dsimp only [γ, m, h]; congr 1; funext i; ring
    have hK_eq : K_c / 2 = ((β / 36) / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
      dsimp only [K_c, h]
      have hsq : (∑ i : Fin D, ((x i - y i) / 2) ^ 2) =
          (1 / 4 : ℝ) * ∑ i : Fin D, (x i - y i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq]; ring
    rw [hγ0, hγ1, hγm1, hK_eq] at hmid_S
    have hmid_J := hJ_mid x y hx_cube hy_cube
    dsimp only [m] at hmid_S
    linarith
  · -- Part 3: Explicit `Pass 133.3` `Fin 96` sum-ball spike `x_spike = Pi.single 0 (4 / 3)`:
    let p₀ : Fin 96 := ⟨0, by decide⟩
    let x_spike : Fin 96 → ℝ := Pi.single p₀ (4 / 3 : ℝ)
    let v₀ : Fin 96 → ℝ := Pi.single p₀ (1 : ℝ)
    refine ⟨x_spike, v₀, ?_, ?_, ?_⟩
    · have hs : (∑ p : Fin 96, |x_spike p|) = |(4 / 3 : ℝ)| := by
        rw [Finset.sum_eq_single p₀]
        · simp only [x_spike, Pi.single_eq_same]
        · intro p _ hp; simp only [x_spike, Pi.single_eq_of_ne hp, abs_zero]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hs]; norm_num
    · rw [Finset.sum_eq_single p₀]
      · simp only [v₀, Pi.single_eq_same]; norm_num
      · intro p _ hp; simp only [v₀, Pi.single_eq_of_ne hp]; norm_num
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · have hv_sum : (∑ p : Fin 96, (v₀ p) ^ 2) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · simp only [v₀, Pi.single_eq_same]; norm_num
        · intro p _ hp; simp only [v₀, Pi.single_eq_of_ne hp]; norm_num
        · intro h; exact absurd (Finset.mem_univ p₀) h
      have hxv_sum : (∑ p : Fin 96, |x_spike p| * (v₀ p) ^ 2) = 4 / 3 := by
        rw [Finset.sum_eq_single p₀]
        · simp only [x_spike, v₀, Pi.single_eq_same]; norm_num
        · intro p _ hp; simp only [v₀, Pi.single_eq_of_ne hp]; norm_num
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hv_sum, hxv_sum]; norm_num


/-! ## Section 3 (`CCBL3`): Cordero-Erausquin–Livshyts–Rotem `2×` Even-Observable Rotation
    Inequality (`arXiv:2610.34289v1`, Theorem 1.7) and Compact-Cube Odd-Observable Refusal -/

/-- Orthogonal `45°` rotation `(x, y) ↦ ((x + y) / √2, (x - y) / √2)` on `(Fin D → ℝ)²`
    from Cordero-Erausquin–Livshyts–Rotem (`arXiv:2610.34289v1`, Theorem 1.7). -/
def clrRotFwd {D : ℕ} (p : (Fin D → ℝ) × (Fin D → ℝ)) :
    (Fin D → ℝ) × (Fin D → ℝ) :=
  (fun i ↦ (p.1 i + p.2 i) / Real.sqrt 2, fun i ↦ (p.1 i - p.2 i) / Real.sqrt 2)

private lemma integral_odd_eq_zero_of_invol {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) {neg : Ω₀ → Ω₀} (hmeas : Measurable neg)
    (hinv : ∀ x : Ω₀, neg (neg x) = x) (hmp : MeasurePreserving neg μ μ)
    {h : Ω₀ → ℝ} (_hint : Integrable h μ) (hodd : ∀ x : Ω₀, h (neg x) = -h x) :
    ∫ x, h x ∂μ = 0 := by
  let e_neg : Ω₀ ≃ᵐ Ω₀ :=
    { toFun := neg
      invFun := neg
      left_inv := hinv
      right_inv := hinv
      measurable_toFun := hmeas
      measurable_invFun := hmeas }
  have hcomp : ∫ x, h (e_neg x) ∂μ = ∫ x, h x ∂μ := hmp.integral_comp' h
  have hneg_eq : (fun x ↦ h (e_neg x)) = fun x ↦ -h x := funext hodd
  rw [hneg_eq, integral_neg] at hcomp
  linarith

/-- Exact compact-cube `[-2, 2]` integration-by-parts witness refuting `1 / (2 * c_min)` for the
    odd `1`-Lipschitz observable `f_odd(x) = x` under `W(x) = x^2 / 2` (`c_min = 1`). -/
private lemma odd_gaussian_cube_refutes_half_constant :
    (∫ x in (-2 : ℝ)..2, x * Real.exp (-(x ^ 2 / 2))) = 0 ∧
    0 < (∫ x in (-2 : ℝ)..2, Real.exp (-(x ^ 2 / 2))) ∧
    (1 / 2 : ℝ) <
      (∫ x in (-2 : ℝ)..2, x ^ 2 * Real.exp (-(x ^ 2 / 2))) /
        (∫ x in (-2 : ℝ)..2, Real.exp (-(x ^ 2 / 2))) := by
  let w : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (-x * w x) x := fun x ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-x) x := by
      have hp := ((hasDerivAt_pow 2 x).div_const 2).neg
      exact hp.congr_deriv (by ring)
    exact (hq.exp).congr_deriv (by dsimp only [w]; ring)
  -- 1. Zero mean of `x * exp(-x^2 / 2)` on `[-2, 2]`:
  have hmean0 : (∫ x in (-2 : ℝ)..2, x * w x) = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun s ↦ -w s) (x * w x) x := fun x ↦
      (hw_deriv x).neg.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -w s) (f' := fun x ↦ x * w x) (a := -2) (b := 2)
      (fun x _ ↦ hd x) ((continuous_id.mul hw_cont).intervalIntegrable (-2) 2)
    rw [hftc]
    dsimp only [w]
    have hsq : ((-2 : ℝ) ^ 2 / 2) = (2 : ℝ) ^ 2 / 2 := by norm_num
    rw [hsq]; ring
  -- 2. Exact FTC integration-by-parts for `∫_{-2}^2 (x^2 - 1) * w x`:
  have hibp : (∫ x in (-2 : ℝ)..2, (x ^ 2 * w x - w x)) = -4 * Real.exp (-2) := by
    let A : ℝ → ℝ := fun x ↦ -x * w x
    have hA_d : ∀ x : ℝ, HasDerivAt A (x ^ 2 * w x - w x) x := fun x ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) x := (hasDerivAt_id x).neg
      exact (h1.mul (hw_deriv x)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := A) (f' := fun x ↦ x ^ 2 * w x - w x) (a := -2) (b := 2)
      (fun x _ ↦ hA_d x)
      ((((continuous_pow 2).mul hw_cont).sub hw_cont).intervalIntegrable (-2) 2)
    rw [hftc]
    dsimp only [A, w]
    have hs1 : -((2 : ℝ) ^ 2 / 2) = -2 := by norm_num
    have hs2 : -(((-2 : ℝ)) ^ 2 / 2) = -2 := by norm_num
    rw [hs1, hs2]; ring
  set Z₂ : ℝ := ∫ x in (-2 : ℝ)..2, w x
  have hmom2 : (∫ x in (-2 : ℝ)..2, x ^ 2 * w x) = Z₂ - 4 * Real.exp (-2) := by
    have hsub := intervalIntegral.integral_sub (a := -2) (b := 2) (μ := volume)
      (f := fun x ↦ x ^ 2 * w x) (g := w)
      (((continuous_pow 2).mul hw_cont).intervalIntegrable (-2) 2)
      (hw_cont.intervalIntegrable (-2) 2)
    dsimp only [Z₂]
    linarith
  -- 3. Lower bound `2 * exp(-1 / 2) ≤ Z₂`:
  have hZ₂_lo : 2 * Real.exp (-(1 / 2 : ℝ)) ≤ Z₂ := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) (-2) (-1))
      (hw_cont.intervalIntegrable (μ := volume) (-1) 2)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) (-1) 1)
      (hw_cont.intervalIntegrable (μ := volume) 1 2)
    have h1 : 0 ≤ ∫ x in (-2 : ℝ)..(-1), w x :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ ↦ (Real.exp_pos _).le)
    have h3 : 0 ≤ ∫ x in (1 : ℝ)..2, w x :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ ↦ (Real.exp_pos _).le)
    have hmid_lo : 2 * Real.exp (-(1 / 2 : ℝ)) ≤ ∫ x in (-1 : ℝ)..1, w x := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        ((continuous_const : Continuous fun _ : ℝ ↦
          Real.exp (-(1 / 2 : ℝ))).intervalIntegrable (μ := volume) (-1) 1)
        (hw_cont.intervalIntegrable (-1) 1)
        (fun x hx ↦ by
          dsimp only [w]
          refine Real.exp_le_exp.mpr ?_
          have habs : |x| ≤ 1 := abs_le.mpr hx
          have hsq : x ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg x) habs
          linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    dsimp only [Z₂]
    linarith
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le (by positivity) hZ₂_lo
  -- 4. Show `8 * exp(-2) < 2 * exp(-1 / 2)` via `16 < exp 3`:
  have h8_lt_Z₂ : 8 * Real.exp (-2) < Z₂ := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3_gt16 : (16 : ℝ) < Real.exp 3 := by
      have hnum : (16 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
      have hp := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 3 ≠ 0)
      have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_sq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he32_gt4 : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
      by_contra hle
      push Not at hle
      have hp := pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      linarith
    have hmul := mul_lt_mul_of_pos_right he32_gt4 (mul_pos zero_lt_two (Real.exp_pos (-2)))
    have hrhs : Real.exp (3 / 2 : ℝ) * (2 * Real.exp (-2)) = 2 * Real.exp (-(1 / 2 : ℝ)) := by
      rw [mul_comm _ (2 * _), mul_assoc, ← Real.exp_add]; congr 1; norm_num
    have hlhs : 4 * (2 * Real.exp (-2)) = 8 * Real.exp (-2) := by ring
    rw [hrhs, hlhs] at hmul
    exact hmul.trans_le hZ₂_lo
  refine ⟨hmean0, hZ₂_pos, ?_⟩
  rw [hmom2, lt_div_iff₀ hZ₂_pos]
  linarith

/-- **CCBL3 (`even_cube_rotation_variance_and_mgf_half_constant`):**
    Cordero-Erausquin–Livshyts–Rotem (`arXiv:2610.34289v1`, Theorem 1.7) `2×` even-observable
    rotation inequality and odd-observable refusal:
    1. **Exact Involution, Norm Conservation, & Midpoint Strong-Convexity Invariance:**
       `clrRotFwd` is self-inverse (`clrRotFwd (clrRotFwd p) = p`), preserves `∑ u_i^2 + v_i^2`,
       makes `G_rot(u, v) = f((u+v)/√2) - f((u-v)/√2)` odd in **both** `u` and `v` whenever
       `f (-z) = f z`, and preserves `κ`-strong midpoint convexity in `v` for fixed `u`;
    2. **Exact `2×` Variance Sharpening (`1 / (2 * c_min)` vs `1 / c_min`):**
       On any probability space `(Ω₀, μ)` with measure-preserving involution `neg`,
       any `L^2` observable `f` that is **even** (`∀ x, f (neg x) = f x`) with `L^2` **odd**
       gradient coordinates `g : Fin D → Ω₀ → ℝ` (`g i (neg x) = -g i x`) obeying the
       rotated-slice Poincaré bound
       `∬ (f x - f y)^2 ≤ (1 / c_min) * ∬ ∑_i ((g_i x + g_i y) / √2)^2` (`0 < c_min`)
       satisfies `∫ g_i ∂μ = 0` (`∀ i`) AND the **`2×`-sharpened** variance bound
       `∫ (f x - ∫ f ∂μ)^2 ∂μ ≤ (1 / (2 * c_min)) * ∫ (∑_i (g_i x)^2) ∂μ`;
    3. **Compact-Cube `[-2, 2]` Odd-Observable Refusal (`CCBLForged2` Contrast):**
       Under `W(x) = x^2 / 2` (`c_min = 1`) on `[-2, 2]`, `f_odd(x) = x` (`|f'_odd| = 1`,
       mean `0`) strictly violates `1 / (2 * c_min) = 1 / 2`. -/
theorem even_cube_rotation_variance_and_mgf_half_constant :
    (∀ {D : ℕ} (p : (Fin D → ℝ) × (Fin D → ℝ)),
      clrRotFwd (clrRotFwd p) = p ∧
      (∑ i : Fin D, ((clrRotFwd p).1 i) ^ 2) + (∑ i : Fin D, ((clrRotFwd p).2 i) ^ 2) =
        (∑ i : Fin D, (p.1 i) ^ 2) + (∑ i : Fin D, (p.2 i) ^ 2)) ∧
    (∀ {D : ℕ} {f W : (Fin D → ℝ) → ℝ} {κ : ℝ},
      (∀ z : Fin D → ℝ, f (-z) = f z) →
      (∀ z : Fin D → ℝ, W (-z) = W z) →
      (∀ z₁ z₂ : Fin D → ℝ,
        W (fun i ↦ (z₁ i + z₂ i) / 2) ≤
          (W z₁ + W z₂) / 2 - (κ / 8) * ∑ i : Fin D, (z₁ i - z₂ i) ^ 2) →
      ∀ u v₁ v₂ : Fin D → ℝ,
        let G_rot := fun a b : Fin D → ℝ ↦
          f (clrRotFwd (a, b)).1 - f (clrRotFwd (a, b)).2
        let W_rot := fun a b : Fin D → ℝ ↦
          W (clrRotFwd (a, b)).1 + W (clrRotFwd (a, b)).2
        G_rot u (-v₁) = -G_rot u v₁ ∧
        G_rot (-u) v₁ = -G_rot u v₁ ∧
        W_rot u (-v₁) = W_rot u v₁ ∧
        W_rot u (fun i ↦ (v₁ i + v₂ i) / 2) ≤
          (W_rot u v₁ + W_rot u v₂) / 2 - (κ / 8) * ∑ i : Fin D, (v₁ i - v₂ i) ^ 2) ∧
    (∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
      {D : ℕ} {c_min : ℝ} (_hc : 0 < c_min)
      {neg : Ω₀ → Ω₀} (_hmeas : Measurable neg) (_hinv : ∀ x : Ω₀, neg (neg x) = x)
      (_hmp : MeasurePreserving neg μ μ)
      {f : Ω₀ → ℝ} {g : Fin D → Ω₀ → ℝ}
      (_hf_L2 : MemLp f 2 μ) (_hg_L2 : ∀ i : Fin D, MemLp (g i) 2 μ)
      (_hf_even : ∀ x : Ω₀, f (neg x) = f x)
      (_hg_odd : ∀ (i : Fin D) (x : Ω₀), g i (neg x) = -g i x),
      (∫ x, (∫ y, (f x - f y) ^ 2 ∂μ) ∂μ ≤
        (1 / c_min) * ∫ x, (∫ y,
          (∑ i : Fin D, ((g i x + g i y) / Real.sqrt 2) ^ 2) ∂μ) ∂μ) →
      (∀ i : Fin D, ∫ x, g i x ∂μ = 0) ∧
      ∫ x, (f x - ∫ z, f z ∂μ) ^ 2 ∂μ ≤
        (1 / (2 * c_min)) * ∫ x, (∑ i : Fin D, (g i x) ^ 2) ∂μ) ∧
    ((∫ x in (-2 : ℝ)..2, x * Real.exp (-(x ^ 2 / 2))) = 0 ∧
      0 < (∫ x in (-2 : ℝ)..2, Real.exp (-(x ^ 2 / 2))) ∧
      (1 / 2 : ℝ) <
        (∫ x in (-2 : ℝ)..2, x ^ 2 * Real.exp (-(x ^ 2 / 2))) /
          (∫ x in (-2 : ℝ)..2, Real.exp (-(x ^ 2 / 2)))) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨fun {D} p ↦ ⟨?_, ?_⟩,
    fun {D} {f W κ} hf_ev hW_ev hW_sc u v₁ v₂ ↦ ?_,
    fun {Ω₀} _ μ _ {D c_min} _hc_pos {neg} hmeas hinv hmp {f g}
      hf_L2 hg_L2 _hf_even hg_odd hrot_poinc ↦ ?_,
    odd_gaussian_cube_refutes_half_constant⟩
  · ext i <;>
    · dsimp only [clrRotFwd]
      field_simp [hs2_ne]
      rw [hsq2]; ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [clrRotFwd]
    field_simp [hs2_ne]
    rw [hsq2]; ring
  · dsimp only []
    have hc1 : (clrRotFwd (u, -v₁)).1 = (clrRotFwd (u, v₁)).2 := by
      funext i; dsimp only [clrRotFwd, Pi.neg_apply]; ring
    have hc2 : (clrRotFwd (u, -v₁)).2 = (clrRotFwd (u, v₁)).1 := by
      funext i; dsimp only [clrRotFwd, Pi.neg_apply]; ring
    have hc3 : (clrRotFwd (-u, v₁)).1 = -(clrRotFwd (u, v₁)).2 := by
      funext i; dsimp only [clrRotFwd, Pi.neg_apply]; ring
    have hc4 : (clrRotFwd (-u, v₁)).2 = -(clrRotFwd (u, v₁)).1 := by
      funext i; dsimp only [clrRotFwd, Pi.neg_apply]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1, hc2]; ring
    · rw [hc3, hc4, hf_ev, hf_ev]; ring
    · rw [hc1, hc2]; ring
    · have hm1 : (clrRotFwd (u, fun i ↦ (v₁ i + v₂ i) / 2)).1 =
          fun i ↦ ((clrRotFwd (u, v₁)).1 i + (clrRotFwd (u, v₂)).1 i) / 2 := by
        funext i; dsimp only [clrRotFwd]; ring
      have hm2 : (clrRotFwd (u, fun i ↦ (v₁ i + v₂ i) / 2)).2 =
          fun i ↦ ((clrRotFwd (u, v₁)).2 i + (clrRotFwd (u, v₂)).2 i) / 2 := by
        funext i; dsimp only [clrRotFwd]; ring
      rw [hm1, hm2]
      have hs1 := hW_sc (clrRotFwd (u, v₁)).1 (clrRotFwd (u, v₂)).1
      have hs2 := hW_sc (clrRotFwd (u, v₁)).2 (clrRotFwd (u, v₂)).2
      have hsum_diff :
          (∑ i : Fin D, ((clrRotFwd (u, v₁)).1 i - (clrRotFwd (u, v₂)).1 i) ^ 2) +
            (∑ i : Fin D, ((clrRotFwd (u, v₁)).2 i - (clrRotFwd (u, v₂)).2 i) ^ 2) =
          ∑ i : Fin D, (v₁ i - v₂ i) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [clrRotFwd]
        field_simp [hs2_ne]
        rw [hsq2]; ring
      have hlin : (κ / 8) *
            ((∑ i : Fin D, ((clrRotFwd (u, v₁)).1 i - (clrRotFwd (u, v₂)).1 i) ^ 2) +
              (∑ i : Fin D, ((clrRotFwd (u, v₁)).2 i - (clrRotFwd (u, v₂)).2 i) ^ 2)) =
          (κ / 8) * ∑ i : Fin D, (v₁ i - v₂ i) ^ 2 := by rw [hsum_diff]
      linarith
  · have hf_int : Integrable f μ := hf_L2.integrable one_le_two
    have hf2_int : Integrable (fun x ↦ (f x) ^ 2) μ := hf_L2.integrable_sq
    have hg_int : ∀ i : Fin D, Integrable (g i) μ :=
      fun i ↦ (hg_L2 i).integrable one_le_two
    have hg2_int : ∀ i : Fin D, Integrable (fun x ↦ (g i x) ^ 2) μ :=
      fun i ↦ (hg_L2 i).integrable_sq
    have hg_zero : ∀ i : Fin D, ∫ x, g i x ∂μ = 0 := fun i ↦
      integral_odd_eq_zero_of_invol μ hmeas hinv hmp (hg_int i) (hg_odd i)
    -- Double-integral variance identity `∬ (f x - f y)^2 = 2 * ∫ (f x - μ_f)^2`:
    set μ_f : ℝ := ∫ z, f z ∂μ
    have hsub_μ_int : Integrable (fun x ↦ (f x) ^ 2 - 2 * μ_f * f x) μ :=
      hf2_int.sub (hf_int.const_mul (2 * μ_f))
    have hvar_eq : ∫ x, (f x - μ_f) ^ 2 ∂μ = (∫ x, (f x) ^ 2 ∂μ) - μ_f ^ 2 := by
      have hpt : (fun x ↦ (f x - μ_f) ^ 2) =
          fun x ↦ ((f x) ^ 2 - 2 * μ_f * f x) + μ_f ^ 2 := by funext x; ring
      rw [hpt, integral_add hsub_μ_int (integrable_const _),
        integral_sub hf2_int (hf_int.const_mul (2 * μ_f)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [μ_f]; ring
    have hdbl_f : ∫ x, (∫ y, (f x - f y) ^ 2 ∂μ) ∂μ =
        2 * ∫ x, (f x - μ_f) ^ 2 ∂μ := by
      have hin : ∀ x : Ω₀, ∫ y, (f x - f y) ^ 2 ∂μ =
          (f x) ^ 2 - 2 * μ_f * f x + ∫ y, (f y) ^ 2 ∂μ := fun x ↦ by
        have hsub_x : Integrable (fun y ↦ (f x) ^ 2 - 2 * f x * f y) μ :=
          (integrable_const _).sub (hf_int.const_mul (2 * f x))
        have hpt : (fun y ↦ (f x - f y) ^ 2) =
            fun y ↦ ((f x) ^ 2 - 2 * f x * f y) + (f y) ^ 2 := by funext y; ring
        rw [hpt, integral_add hsub_x hf2_int,
          integral_sub (integrable_const _) (hf_int.const_mul (2 * f x)),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        dsimp only [μ_f]; ring
      simp_rw [hin]
      rw [integral_add hsub_μ_int (integrable_const _),
        integral_sub hf2_int (hf_int.const_mul (2 * μ_f)),
        integral_const_mul, integral_const, probReal_univ, one_smul, hvar_eq]
      dsimp only [μ_f]; ring
    -- Double-integral rotated gradient identity:
    have hdbl_g : ∫ x, (∫ y,
        (∑ i : Fin D, ((g i x + g i y) / Real.sqrt 2) ^ 2) ∂μ) ∂μ =
        ∫ x, (∑ i : Fin D, (g i x) ^ 2) ∂μ := by
      have hcoord_in : ∀ (x : Ω₀) (i : Fin D),
          Integrable (fun y ↦ ((g i x + g i y) / Real.sqrt 2) ^ 2) μ := fun x i ↦ by
        have hpt : (fun y ↦ ((g i x + g i y) / Real.sqrt 2) ^ 2) =
            fun y ↦ (1 / 2 : ℝ) * (((g i x) ^ 2 + 2 * g i x * g i y) + (g i y) ^ 2) := by
          funext y; field_simp [hs2_ne]; rw [hsq2]; ring
        rw [hpt]
        exact (((integrable_const _).add ((hg_int i).const_mul _)).add
          (hg2_int i)).const_mul (1 / 2 : ℝ)
      have hin_g : ∀ x : Ω₀,
          ∫ y, (∑ i : Fin D, ((g i x + g i y) / Real.sqrt 2) ^ 2) ∂μ =
          ∑ i : Fin D, ((1 / 2 : ℝ) * (g i x) ^ 2 +
            (1 / 2 : ℝ) * ∫ y, (g i y) ^ 2 ∂μ) := fun x ↦ by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hcoord_in x i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hadd_x : Integrable (fun y ↦ (g i x) ^ 2 + 2 * g i x * g i y) μ :=
          (integrable_const _).add ((hg_int i).const_mul _)
        have hpt : (fun y ↦ ((g i x + g i y) / Real.sqrt 2) ^ 2) =
            fun y ↦ (1 / 2 : ℝ) * (((g i x) ^ 2 + 2 * g i x * g i y) + (g i y) ^ 2) := by
          funext y; field_simp [hs2_ne]; rw [hsq2]; ring
        rw [hpt, integral_const_mul,
          integral_add hadd_x (hg2_int i),
          integral_add (integrable_const _) ((hg_int i).const_mul _),
          integral_const_mul, hg_zero i, mul_zero, add_zero,
          integral_const, probReal_univ, one_smul]
        ring
      simp_rw [hin_g]
      have hout_i : ∀ i : Fin D, Integrable
          (fun x ↦ (1 / 2 : ℝ) * (g i x) ^ 2 + (1 / 2 : ℝ) * ∫ y, (g i y) ^ 2 ∂μ) μ :=
        fun i ↦ ((hg2_int i).const_mul _).add (integrable_const _)
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hout_i i),
        integral_finsetSum Finset.univ (fun i _ ↦ hg2_int i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_add ((hg2_int i).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    rw [hdbl_f, hdbl_g] at hrot_poinc
    refine ⟨hg_zero, ?_⟩
    have hdiv := mul_le_mul_of_nonneg_left hrot_poinc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : (1 / 2 : ℝ) * (2 * ∫ x, (f x - μ_f) ^ 2 ∂μ) =
        ∫ x, (f x - μ_f) ^ 2 ∂μ := by ring
    have hrhs : (1 / 2 : ℝ) * ((1 / c_min) * ∫ x, (∑ i : Fin D, (g i x) ^ 2) ∂μ) =
        (1 / (2 * c_min)) * ∫ x, (∑ i : Fin D, (g i x) ^ 2) ∂μ := by ring
    rwa [hlhs, hrhs] at hdiv

/-! ## Section 4 (`CCBL4`): Zero-Extension Convex-Cube Sub-Gaussian MGF (`Z_K / Z_full ≤ 1`)
    and All-`SU(N)` Single-Shell Peierls Tail Weld -/

/-- Iterated interval integral on `[a, b]^D` (`Fin D → ℝ`) for cube Boltzmann measures. -/
def cubeIterIntegral : (D : ℕ) → ℝ → ℝ → ((Fin D → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | D + 1, a, b, f => ∫ x₀ in a..b, cubeIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))

/-- Normalized Boltzmann expectation on `[a, b]^D` with continuous potential `W`. -/
def cubeBoltzmannExpect (D : ℕ) (a b : ℝ) (W φ : (Fin D → ℝ) → ℝ) : ℝ :=
  cubeIterIntegral D a b (fun x ↦ φ x * Real.exp (-W x)) /
    cubeIterIntegral D a b (fun x ↦ Real.exp (-W x))

private lemma clamp_mem_ccbl {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clamp_eq_ccbl {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma prekopa_leindler_1d_ccbl {a b : ℝ} (hab : a ≤ b)
    {g₁ g₂ h : ℝ → ℝ}
    (hg₁_c : Continuous g₁) (hg₂_c : Continuous g₂) (hh_c : Continuous h)
    (hg₁_p : ∀ x ∈ Set.Icc a b, 0 < g₁ x)
    (hg₂_p : ∀ y ∈ Set.Icc a b, 0 < g₂ y)
    (hmid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      Real.sqrt (g₁ x * g₂ y) ≤ h ((x + y) / 2)) :
    Real.sqrt ((∫ x in a..b, g₁ x) * (∫ y in a..b, g₂ y)) ≤ ∫ u in a..b, h u := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero, Real.sqrt_zero, le_refl]
  · have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    obtain ⟨x_m, hx_m_in, hx_m⟩ := isCompact_Icc.exists_isMinOn hne hg₁_c.continuousOn
    obtain ⟨y_m, hy_m_in, hy_m⟩ := isCompact_Icc.exists_isMinOn hne hg₂_c.continuousOn
    set c₁ : ℝ := g₁ x_m
    set c₂ : ℝ := g₂ y_m
    have hc₁_p : 0 < c₁ := hg₁_p x_m hx_m_in
    have hc₂_p : 0 < c₂ := hg₂_p y_m hy_m_in
    let cl : ℝ → ℝ := fun x ↦ max a (min b x)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    let G₁ : ℝ → ℝ := fun x ↦ g₁ (cl x)
    let G₂ : ℝ → ℝ := fun x ↦ g₂ (cl x)
    have hG₁_c : Continuous G₁ := hg₁_c.comp hcl_c
    have hG₂_c : Continuous G₂ := hg₂_c.comp hcl_c
    have hG₁_ge : ∀ x : ℝ, c₁ ≤ G₁ x := fun x ↦ hx_m (clamp_mem_ccbl hab x)
    have hG₂_ge : ∀ x : ℝ, c₂ ≤ G₂ x := fun x ↦ hy_m (clamp_mem_ccbl hab x)
    have hI₁_eq : (∫ x in a..b, G₁ x) = ∫ x in a..b, g₁ x :=
      intervalIntegral.integral_congr fun x hx ↦
        congrArg g₁ (clamp_eq_ccbl (by rwa [Set.uIcc_of_le hab] at hx))
    have hI₂_eq : (∫ y in a..b, G₂ y) = ∫ y in a..b, g₂ y :=
      intervalIntegral.integral_congr fun y hy ↦
        congrArg g₂ (clamp_eq_ccbl (by rwa [Set.uIcc_of_le hab] at hy))
    set I₁ : ℝ := ∫ x in a..b, G₁ x
    set I₂ : ℝ := ∫ y in a..b, G₂ y
    have hI₁_p : 0 < I₁ := by
      have hlo := intervalIntegral.integral_mono_on hab
        ((continuous_const : Continuous fun _ : ℝ ↦ c₁).intervalIntegrable (μ := volume) a b)
        (hG₁_c.intervalIntegrable a b) (fun x _ ↦ hG₁_ge x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      linarith [mul_pos (sub_pos.mpr hlt) hc₁_p]
    have hI₂_p : 0 < I₂ := by
      have hlo := intervalIntegral.integral_mono_on hab
        ((continuous_const : Continuous fun _ : ℝ ↦ c₂).intervalIntegrable (μ := volume) a b)
        (hG₂_c.intervalIntegrable a b) (fun y _ ↦ hG₂_ge y)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      linarith [mul_pos (sub_pos.mpr hlt) hc₂_p]
    let F₁ : ℝ → ℝ := fun x ↦ (∫ t in a..x, G₁ t) / I₁
    let F₂ : ℝ → ℝ := fun y ↦ (∫ t in a..y, G₂ t) / I₂
    have hF₁_sd : ∀ x : ℝ, HasStrictDerivAt F₁ (G₁ x / I₁) x := fun x ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hG₁_c.intervalIntegrable a x)
        (hG₁_c.stronglyMeasurableAtFilter volume (𝓝 x)) hG₁_c.continuousAt).div_const I₁
    have hF₂_sd : ∀ y : ℝ, HasStrictDerivAt F₂ (G₂ y / I₂) y := fun y ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hG₂_c.intervalIntegrable a y)
        (hG₂_c.stronglyMeasurableAtFilter volume (𝓝 y)) hG₂_c.continuousAt).div_const I₂
    have hF_diff : ∀ {G : ℝ → ℝ} {c I : ℝ},
        Continuous G → 0 < I → (∀ x, c ≤ G x) →
        ∀ {x y : ℝ}, x ≤ y →
          (c / I) * (y - x) ≤ (∫ t in a..y, G t) / I - (∫ t in a..x, G t) / I := by
      intro G c I hGc hIp hGge x y hxy
      have hsp : (∫ t in a..y, G t) - (∫ t in a..x, G t) = ∫ t in x..y, G t := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hGc.intervalIntegrable (μ := volume) a x)
          (hGc.intervalIntegrable (μ := volume) x y)
        linarith
      have hlo := intervalIntegral.integral_mono_on hxy
        ((continuous_const : Continuous fun _ : ℝ ↦ c).intervalIntegrable (μ := volume) x y)
        (hGc.intervalIntegrable x y) (fun t _ ↦ hGge t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      rw [← sub_div, hsp]
      have hd := div_le_div_of_nonneg_right hlo hIp.le
      rwa [mul_comm (y - x) c, mul_div_right_comm] at hd
    have hF₁_mono : StrictMono F₁ := fun x y hxy ↦ by
      have hd := hF_diff hG₁_c hI₁_p hG₁_ge hxy.le
      have hp : 0 < (c₁ / I₁) * (y - x) := mul_pos (div_pos hc₁_p hI₁_p) (sub_pos.mpr hxy)
      dsimp only [F₁]; linarith
    have hF₂_mono : StrictMono F₂ := fun x y hxy ↦ by
      have hd := hF_diff hG₂_c hI₂_p hG₂_ge hxy.le
      have hp : 0 < (c₂ / I₂) * (y - x) := mul_pos (div_pos hc₂_p hI₂_p) (sub_pos.mpr hxy)
      dsimp only [F₂]; linarith
    have hF₁_a : F₁ a = 0 := by dsimp only [F₁]; rw [intervalIntegral.integral_same, zero_div]
    have hF₂_a : F₂ a = 0 := by dsimp only [F₂]; rw [intervalIntegral.integral_same, zero_div]
    have hF₁_b : F₁ b = 1 := div_self hI₁_p.ne'
    have hF₂_b : F₂ b = 1 := div_self hI₂_p.ne'
    have hF₁_c : Continuous F₁ :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF₁_sd x).hasDerivAt.continuousAt
    have hF₂_c : Continuous F₂ :=
      continuous_iff_continuousAt.mpr fun y ↦ (hF₂_sd y).hasDerivAt.continuousAt
    have hsurj_aux : ∀ {F G : ℝ → ℝ} {c I : ℝ},
        (∀ x, F x = (∫ t in a..x, G t) / I) → Continuous F → F a = 0 →
          0 < c → 0 < I → Continuous G → (∀ x, c ≤ G x) → Function.Surjective F := by
      intro F G c I hFdef hFc hFa hcp hIp hGc hGge p
      set R_hi : ℝ := a + max 0 p * (I / c)
      set R_lo : ℝ := a - max 0 (-p) * (I / c)
      have hlo_a : R_lo ≤ a := by
        dsimp only [R_lo]
        linarith [mul_nonneg (le_max_left 0 (-p)) (div_pos hIp hcp).le]
      have ha_hi : a ≤ R_hi := by
        dsimp only [R_hi]
        linarith [mul_nonneg (le_max_left 0 p) (div_pos hIp hcp).le]
      have h1 := hF_diff hGc hIp hGge hlo_a
      have h2 := hF_diff hGc hIp hGge ha_hi
      rw [← hFdef a, ← hFdef R_lo, hFa] at h1
      rw [← hFdef a, ← hFdef R_hi, hFa] at h2
      have he1 : (c / I) * (a - R_lo) = max 0 (-p) := by
        dsimp only [R_lo]; field_simp [hcp.ne', hIp.ne']; ring
      have he2 : (c / I) * (R_hi - a) = max 0 p := by
        dsimp only [R_hi]; field_simp [hcp.ne', hIp.ne']; ring
      rw [he1] at h1; rw [he2] at h2
      have hp_mem : p ∈ Set.Icc (F R_lo) (F R_hi) :=
        ⟨by linarith [le_max_right 0 (-p)], by linarith [le_max_right 0 p]⟩
      obtain ⟨x, -, hFx⟩ := intermediate_value_Icc (hlo_a.trans ha_hi) hFc.continuousOn hp_mem
      exact ⟨x, hFx⟩
    have hF₁_surj := hsurj_aux (fun _ ↦ rfl) hF₁_c hF₁_a hc₁_p hI₁_p hG₁_c hG₁_ge
    have hF₂_surj := hsurj_aux (fun _ ↦ rfl) hF₂_c hF₂_a hc₂_p hI₂_p hG₂_c hG₂_ge
    let e₁ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm
    let e₂ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm
    have he₁_c : Continuous e₁ := e₁.toHomeomorph.continuous
    have he₂_c : Continuous e₂ := e₂.toHomeomorph.continuous
    have he₁_r : ∀ p : ℝ, F₁ (e₁ p) = p :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).apply_symm_apply
    have he₂_r : ∀ p : ℝ, F₂ (e₂ p) = p :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).apply_symm_apply
    have he₁_l : ∀ x : ℝ, e₁ (F₁ x) = x :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm_apply_apply
    have he₂_l : ∀ y : ℝ, e₂ (F₂ y) = y :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm_apply_apply
    have he₁_0 : e₁ 0 = a := by rw [← hF₁_a, he₁_l]
    have he₁_1 : e₁ 1 = b := by rw [← hF₁_b, he₁_l]
    have he₂_0 : e₂ 0 = a := by rw [← hF₂_a, he₂_l]
    have he₂_1 : e₂ 1 = b := by rw [← hF₂_b, he₂_l]
    have he₁_d : ∀ p : ℝ, HasDerivAt e₁ (I₁ / G₁ (e₁ p)) p := fun p ↦ by
      have hp : 0 < G₁ (e₁ p) := lt_of_lt_of_le hc₁_p (hG₁_ge _)
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₁_c.continuousAt
        (hF₁_sd (e₁ p)) (div_pos hp hI₁_p).ne' (Eventually.of_forall he₁_r)).hasDerivAt
      rwa [inv_div] at hinv
    have he₂_d : ∀ p : ℝ, HasDerivAt e₂ (I₂ / G₂ (e₂ p)) p := fun p ↦ by
      have hp : 0 < G₂ (e₂ p) := lt_of_lt_of_le hc₂_p (hG₂_ge _)
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₂_c.continuousAt
        (hF₂_sd (e₂ p)) (div_pos hp hI₂_p).ne' (Eventually.of_forall he₂_r)).hasDerivAt
      rwa [inv_div] at hinv
    let φ : ℝ → ℝ := fun p ↦ (e₁ p + e₂ p) / 2
    let φ' : ℝ → ℝ := fun p ↦ (I₁ / G₁ (e₁ p) + I₂ / G₂ (e₂ p)) / 2
    have hφ_d : ∀ p : ℝ, HasDerivAt φ (φ' p) p := fun p ↦
      ((he₁_d p).add (he₂_d p)).div_const 2
    have hφ'_c : Continuous φ' :=
      ((continuous_const.div (hG₁_c.comp he₁_c)
          fun p ↦ (lt_of_lt_of_le hc₁_p (hG₁_ge (e₁ p))).ne').add
        (continuous_const.div (hG₂_c.comp he₂_c)
          fun p ↦ (lt_of_lt_of_le hc₂_p (hG₂_ge (e₂ p))).ne')).div_const 2
    have hφ0 : φ 0 = a := by dsimp only [φ]; rw [he₁_0, he₂_0]; ring
    have hφ1 : φ 1 = b := by dsimp only [φ]; rw [he₁_1, he₂_1]; ring
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := 1) (fun p _ ↦ hφ_d p) hφ'_c.continuousOn hh_c
    rw [hφ0, hφ1] at hsub
    rw [← hI₁_eq, ← hI₂_eq, ← hsub]
    have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (I₁ * I₂) ≤ (h ∘ φ) p * φ' p := by
      intro p hp
      have hm1 : e₁ p ∈ Set.Icc a b := by
        rw [← he₁_0, ← he₁_1]; exact ⟨e₁.monotone hp.1, e₁.monotone hp.2⟩
      have hm2 : e₂ p ∈ Set.Icc a b := by
        rw [← he₂_0, ← he₂_1]; exact ⟨e₂.monotone hp.1, e₂.monotone hp.2⟩
      have hG1 : G₁ (e₁ p) = g₁ (e₁ p) := congrArg g₁ (clamp_eq_ccbl hm1)
      have hG2 : G₂ (e₂ p) = g₂ (e₂ p) := congrArg g₂ (clamp_eq_ccbl hm2)
      have hp1 : 0 < g₁ (e₁ p) := hg₁_p (e₁ p) hm1
      have hp2 : 0 < g₂ (e₂ p) := hg₂_p (e₂ p) hm2
      have hd1 : 0 < I₁ / g₁ (e₁ p) := div_pos hI₁_p hp1
      have hd2 : 0 < I₂ / g₂ (e₂ p) := div_pos hI₂_p hp2
      have ham : Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) ≤ φ' p := by
        dsimp only [φ']; rw [hG1, hG2]
        have hsq : (Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p)))) ^ 2 ≤
            ((I₁ / g₁ (e₁ p) + I₂ / g₂ (e₂ p)) / 2) ^ 2 := by
          rw [Real.sq_sqrt (mul_pos hd1 hd2).le]
          have hd : 0 ≤ (I₁ / g₁ (e₁ p) - I₂ / g₂ (e₂ p)) ^ 2 := sq_nonneg _
          have hexp : ((I₁ / g₁ (e₁ p) + I₂ / g₂ (e₂ p)) / 2) ^ 2 -
              (I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p)) =
              (I₁ / g₁ (e₁ p) - I₂ / g₂ (e₂ p)) ^ 2 / 4 := by ring
          linarith
        exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
      have hmp_p := hmid (e₁ p) hm1 (e₂ p) hm2
      have hid : Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
          Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) =
            Real.sqrt (I₁ * I₂) := by
        rw [← Real.sqrt_mul (mul_pos hp1 hp2).le]
        congr 1; field_simp [hp1.ne', hp2.ne']
      calc Real.sqrt (I₁ * I₂)
          = Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
              Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) := hid.symm
        _ ≤ (h ∘ φ) p * φ' p :=
            mul_le_mul hmp_p ham (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hmp_p)
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const : Continuous fun _ : ℝ ↦
        Real.sqrt (I₁ * I₂)).intervalIntegrable (μ := volume) 0 1)
      (((hh_c.comp ((he₁_c.add he₂_c).div_const 2)).mul hφ'_c).intervalIntegrable 0 1) hpt
    rwa [intervalIntegral.integral_const, sub_zero, one_smul] at hmono

private lemma cont_finCons_prod_ccbl (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j; exact (continuous_apply j).comp continuous_snd

private lemma cont_finCons_const_ccbl (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j; exact continuous_apply j

private lemma cont_param_intervalIntegral_ccbl
    {α : Type*} [PseudoMetricSpace α] (a b : ℝ) {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) :
    Continuous (fun y : α ↦ ∫ x in a..b, F y x) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  rcases eq_or_ne a b with rfl | hne
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    simp only [intervalIntegral.integral_same, dist_self]; exact hε
  · have hlen : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    set δ_f : ℝ := ε / (2 * |b - a|)
    have hδ_f : 0 < δ_f := div_pos hε (mul_pos zero_lt_two hlen)
    have htube : ∀ x : ℝ, ∃ r > (0 : ℝ),
        ∀ y : α, dist y y₀ < r → ∀ x' : ℝ, dist x' x < r →
          |F y x' - F y₀ x'| < δ_f := fun x ↦ by
      obtain ⟨r, hr_p, hr⟩ := Metric.continuousAt_iff.mp
        (hF.continuousAt (x := (y₀, x))) (δ_f / 2) (half_pos hδ_f)
      refine ⟨r, hr_p, fun y hy x' hx' ↦ ?_⟩
      have d1 := hr (show dist (y, x') (y₀, x) < r by rw [Prod.dist_eq]; exact max_lt hy hx')
      have d2 := hr (show dist (y₀, x') (y₀, x) < r by
        rw [Prod.dist_eq, dist_self]; exact max_lt hr_p hx')
      rw [Real.dist_eq] at d1 d2
      linarith [abs_sub_le (F y x') (F y₀ x) (F y₀ x'), abs_sub_comm (F y₀ x') (F y₀ x)]
    choose rad hrad_p hrad_b using htube
    obtain ⟨t_fin, _, hcov⟩ := isCompact_uIcc (a := a) (b := b) |>.elim_nhds_subcover
      (fun x ↦ Metric.ball x (rad x)) (fun x _ ↦ Metric.ball_mem_nhds x (hrad_p x))
    rcases t_fin.eq_empty_or_nonempty with hemp | hne_t
    · exfalso
      have hc := hcov (Set.left_mem_uIcc (a := a) (b := b))
      rw [hemp] at hc
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false] at hc
    · set δ_y : ℝ := t_fin.inf' hne_t rad
      refine ⟨δ_y, (Finset.lt_inf'_iff hne_t).mpr fun x _ ↦ hrad_p x, fun y hy ↦ ?_⟩
      have hpt : ∀ x' ∈ Set.uIoc a b, ‖F y x' - F y₀ x'‖ ≤ δ_f := fun x' hx' ↦ by
        obtain ⟨x_c, hxc, hx'_b⟩ := Set.mem_iUnion₂.mp (hcov (Set.uIoc_subset_uIcc hx'))
        rw [Real.norm_eq_abs]
        exact (hrad_b x_c y (lt_of_lt_of_le hy (Finset.inf'_le rad hxc))
          x' (Metric.mem_ball.mp hx'_b)).le
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (a := a) (b := b) (μ := volume)
        (f := fun x ↦ F y x) (g := fun x ↦ F y₀ x)
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hn
      have hp : δ_f * |b - a| = ε / 2 := by dsimp only [δ_f]; field_simp [hlen.ne']
      linarith

private lemma cont_cubeIterIntegral_param_ccbl {α : Type*} [PseudoMetricSpace α] :
    ∀ (D : ℕ) (a b : ℝ) {F : α → (Fin D → ℝ) → ℝ},
      Continuous (fun p : α × (Fin D → ℝ) ↦ F p.1 p.2) →
      Continuous (fun y : α ↦ cubeIterIntegral D a b (F y))
  | 0, _, _, _, hF =>
      hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : α ↦ (@Fin.elim0 ℝ)))
  | D + 1, a, b, F, hF => by
      dsimp only [cubeIterIntegral]
      refine cont_param_intervalIntegral_ccbl a b ?_
      refine cont_cubeIterIntegral_param_ccbl D a b
        (F := fun (p : α × ℝ) xs ↦ F p.1 (Fin.cons p.2 xs)) ?_
      exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((cont_finCons_prod_ccbl D).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private lemma cubeIterIntegral_pos_ccbl {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ},
      Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < f x) →
      0 < cubeIterIntegral D a b f
  | 0, _, _, hp => hp Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, hf, hp => by
      dsimp only [cubeIterIntegral]
      let G : ℝ → ℝ := fun x₀ ↦ cubeIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hGc : Continuous G :=
        cont_cubeIterIntegral_param_ccbl D a b (hf.comp (cont_finCons_prod_ccbl D))
      have hGp : ∀ x₀ ∈ Set.Icc a b, 0 < G x₀ := fun x₀ hx₀ ↦
        cubeIterIntegral_pos_ccbl hlt D (hf.comp (cont_finCons_const_ccbl D x₀))
          (fun xs hxs ↦ hp (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      obtain ⟨x_m, hxm_in, hxm⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt.le) hGc.continuousOn
      have hlo := intervalIntegral.integral_mono_on hlt.le
        ((continuous_const : Continuous fun _ : ℝ ↦
          G x_m).intervalIntegrable (μ := volume) a b)
        (hGc.intervalIntegrable a b) (fun t ht ↦ hxm ht)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      linarith [mul_pos (sub_pos.mpr hlt) (hGp x_m hxm_in)]

private lemma prekopa_leindler_cube_ccbl {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {g₁ g₂ h : (Fin D → ℝ) → ℝ},
      Continuous g₁ → Continuous g₂ → Continuous h →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < g₁ x) →
      (∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → 0 < g₂ y) →
      (∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2)) →
      Real.sqrt (cubeIterIntegral D a b g₁ * cubeIterIntegral D a b g₂) ≤
        cubeIterIntegral D a b h
  | 0, _, _, h, _, _, _, _, _, hmid => by
      dsimp only [cubeIterIntegral]
      have hm := hmid Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      exact hm.trans_eq (congrArg h (funext fun i ↦ Fin.elim0 i))
  | D + 1, g₁, g₂, h, hg₁c, hg₂c, hhc, hg₁p, hg₂p, hmid => by
      dsimp only [cubeIterIntegral]
      let G₁ : ℝ → ℝ := fun x₀ ↦
        cubeIterIntegral D a b (fun xs ↦ g₁ (Fin.cons x₀ xs))
      let G₂ : ℝ → ℝ := fun y₀ ↦
        cubeIterIntegral D a b (fun ys ↦ g₂ (Fin.cons y₀ ys))
      let H : ℝ → ℝ := fun u₀ ↦ cubeIterIntegral D a b (fun us ↦ h (Fin.cons u₀ us))
      have hcc := cont_finCons_prod_ccbl D
      refine prekopa_leindler_1d_ccbl hlt.le
        (cont_cubeIterIntegral_param_ccbl D a b (hg₁c.comp hcc))
        (cont_cubeIterIntegral_param_ccbl D a b (hg₂c.comp hcc))
        (cont_cubeIterIntegral_param_ccbl D a b (hhc.comp hcc))
        (fun x₀ hx₀ ↦ cubeIterIntegral_pos_ccbl hlt D
          (hg₁c.comp (cont_finCons_const_ccbl D x₀))
          (fun xs hxs ↦ hg₁p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i)))
        (fun y₀ hy₀ ↦ cubeIterIntegral_pos_ccbl hlt D
          (hg₂c.comp (cont_finCons_const_ccbl D y₀))
          (fun ys hys ↦ hg₂p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i)))
        (fun x₀ hx₀ y₀ hy₀ ↦ ?_)
      refine prekopa_leindler_cube_ccbl hlt D
        (hg₁c.comp (cont_finCons_const_ccbl D x₀))
        (hg₂c.comp (cont_finCons_const_ccbl D y₀))
        (hhc.comp (cont_finCons_const_ccbl D ((x₀ + y₀) / 2)))
        (fun xs hxs ↦ hg₁p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
        (fun ys hys ↦ hg₂p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i))
        (fun xs ys hxs hys ↦ ?_)
      have hm := hmid (Fin.cons x₀ xs) (Fin.cons y₀ ys)
        (fun i ↦ Fin.cases hx₀ hxs i) (fun i ↦ Fin.cases hy₀ hys i)
      exact hm.trans_eq (congrArg h (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))

private lemma cubeIterIntegral_const_mul_ccbl
    (D : ℕ) (a b c : ℝ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    cubeIterIntegral D a b (fun x ↦ c * f x) = c * cubeIterIntegral D a b f := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [cubeIterIntegral]
    have hcongr : (fun x₀ ↦ cubeIterIntegral n a b fun xs ↦ c * f (Fin.cons x₀ xs)) =
        fun x₀ ↦ c * cubeIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
      funext fun x₀ ↦ ih (hf.comp (cont_finCons_const_ccbl n x₀))
    rw [hcongr]
    exact intervalIntegral.integral_const_mul c _

private lemma cubeIterIntegral_mono_ccbl {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {f g : (Fin D → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → f x ≤ g x) →
      cubeIterIntegral D a b f ≤ cubeIterIntegral D a b g
  | 0, _, _, _, _, hle => hle Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, g, hf, hg, hle => by
      dsimp only [cubeIterIntegral]
      have hcc := cont_finCons_prod_ccbl D
      refine intervalIntegral.integral_mono_on hab
        ((cont_cubeIterIntegral_param_ccbl D a b (hf.comp hcc)).intervalIntegrable a b)
        ((cont_cubeIterIntegral_param_ccbl D a b (hg.comp hcc)).intervalIntegrable a b)
        fun x₀ hx₀ ↦ cubeIterIntegral_mono_ccbl hab D
          (hf.comp (cont_finCons_const_ccbl D x₀))
          (hg.comp (cont_finCons_const_ccbl D x₀))
          (fun xs hxs ↦ hle (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))

private lemma cubeIterIntegral_add_ccbl
    (D : ℕ) (a b : ℝ) {f g : (Fin D → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIterIntegral D a b (fun x ↦ f x + g x) =
      cubeIterIntegral D a b f + cubeIterIntegral D a b g := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [cubeIterIntegral]
    have hcc := cont_finCons_prod_ccbl n
    have hcongr :
        (fun x₀ ↦ cubeIterIntegral n a b
          fun xs ↦ f (Fin.cons x₀ xs) + g (Fin.cons x₀ xs)) =
        fun x₀ ↦ cubeIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) +
          cubeIterIntegral n a b (fun xs ↦ g (Fin.cons x₀ xs)) :=
      funext fun x₀ ↦ ih (hf.comp (cont_finCons_const_ccbl n x₀))
        (hg.comp (cont_finCons_const_ccbl n x₀))
    rw [hcongr]
    exact intervalIntegral.integral_add
      ((cont_cubeIterIntegral_param_ccbl n a b (hf.comp hcc)).intervalIntegrable a b)
      ((cont_cubeIterIntegral_param_ccbl n a b (hg.comp hcc)).intervalIntegrable a b)

private lemma maurey_cube_mgf_ccbl
    (D : ℕ) {a b κ L_lip : ℝ} (hlt : a < b) (hκ : 0 < κ)
    {W f : (Fin D → ℝ) → ℝ} (hW_c : Continuous W) (hf_c : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (t : ℝ) :
    let E_K := cubeBoltzmannExpect D a b W
    E_K (fun x ↦ Real.exp (t * (f x - E_K f))) ≤ Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
  intro E_K
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_c.neg
  have hZ_p : 0 < cubeIterIntegral D a b w0 :=
    cubeIterIntegral_pos_ccbl hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (t * f x) * w0 x
  let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(t * f y)) * w0 y
  set C_t : ℝ := Real.exp (L_lip ^ 2 * t ^ 2 / (2 * κ))
  let h : (Fin D → ℝ) → ℝ := fun u ↦ C_t * w0 u
  have hg₁_c : Continuous g₁ := (Real.continuous_exp.comp (continuous_const.mul hf_c)).mul hw0_c
  have hg₂_c : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_c).neg).mul hw0_c
  have hh_c : Continuous h := continuous_const.mul hw0_c
  have hmid : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := by
    intro x y hx hy
    set r : ℝ := Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)
    have hr_sq : r ^ 2 = ∑ i : Fin D, (x i - y i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt : Real.sqrt (g₁ x * g₂ y) = Real.exp ((t * (f x - f y) - (W x + W y)) / 2) := by
      have hp : g₁ x * g₂ y = (Real.exp ((t * (f x - f y) - (W x + W y)) / 2)) ^ 2 := by
        dsimp only [g₁, g₂, w0]
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hp, Real.sqrt_sq (Real.exp_pos _).le]
    have hlip : t * (f x - f y) ≤ |t| * (L_lip * r) :=
      (le_abs_self _).trans ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left (hf_lip x y hx hy) (abs_nonneg t)))
    have hsc := hW_sc x y hx hy
    rw [← hr_sq] at hsc
    have hquad : (|t| * (L_lip * r)) / 2 - (κ / 8) * r ^ 2 ≤ L_lip ^ 2 * t ^ 2 / (2 * κ) := by
      have hdiv := div_nonneg (sq_nonneg (κ * r - 2 * |t| * L_lip))
        (mul_pos (by norm_num : (0 : ℝ) < 8) hκ).le
      have hexp : (κ * r - 2 * |t| * L_lip) ^ 2 / (8 * κ) =
          L_lip ^ 2 * |t| ^ 2 / (2 * κ) - ((|t| * (L_lip * r)) / 2 - (κ / 8) * r ^ 2) := by
        field_simp [hκ.ne']; ring
      rw [sq_abs] at hexp; linarith
    rw [hsqrt]; dsimp only [h, C_t, w0]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpl := prekopa_leindler_cube_ccbl hlt D hg₁_c hg₂_c hh_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  rw [cubeIterIntegral_const_mul_ccbl D a b C_t hw0_c] at hpl
  have hg₁_p := cubeIterIntegral_pos_ccbl hlt D hg₁_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hg₂_p := cubeIterIntegral_pos_ccbl hlt D hg₂_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
  rw [Real.sq_sqrt (mul_pos hg₁_p hg₂_p).le, mul_pow] at hsq
  have hCt2 : C_t ^ 2 = Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
    dsimp only [C_t]; rw [sq, ← Real.exp_add]; congr 1; field_simp [hκ.ne']; ring
  rw [hCt2] at hsq
  have hsym : E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
    dsimp only [E_K, cubeBoltzmannExpect]
    rw [div_mul_div_comm, ← sq]
    exact (div_le_iff₀ (sq_pos_of_pos hZ_p)).mpr hsq
  set μ_f : ℝ := E_K f
  let lin_f : (Fin D → ℝ) → ℝ := fun y ↦ (1 - t * (f y - μ_f)) * w0 y
  have hlin_c : Continuous lin_f :=
    (continuous_const.sub (continuous_const.mul (hf_c.sub continuous_const))).mul hw0_c
  have hj_pt : ∀ y : Fin D → ℝ, Real.exp (-(t * μ_f)) * lin_f y ≤ g₂ y := fun y ↦ by
    dsimp only [lin_f, g₂]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t * (f y - μ_f))))
      (Real.exp_pos (-(t * μ_f))).le
    rw [← Real.exp_add, show -(t * μ_f) + -(t * (f y - μ_f)) = -(t * f y) by ring] at hmul
    exact (by ring : Real.exp (-(t * μ_f)) * ((1 - t * (f y - μ_f)) * w0 y) =
      (Real.exp (-(t * μ_f)) * (-(t * (f y - μ_f)) + 1)) * w0 y).trans_le
      (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le)
  have hmj := cubeIterIntegral_mono_ccbl hlt.le D
    (f := fun y ↦ Real.exp (-(t * μ_f)) * lin_f y) (g := g₂)
    (continuous_const.mul hlin_c) hg₂_c (fun y _ ↦ hj_pt y)
  rw [cubeIterIntegral_const_mul_ccbl D a b (Real.exp (-(t * μ_f))) hlin_c] at hmj
  have hm0 : cubeIterIntegral D a b lin_f = cubeIterIntegral D a b w0 := by
    have heq : lin_f = fun y ↦ (1 + t * μ_f) * w0 y + (-t) * (f y * w0 y) := by
      funext y; dsimp only [lin_f]; ring
    rw [heq,
      cubeIterIntegral_add_ccbl D a b
        (f := fun y ↦ (1 + t * μ_f) * w0 y)
        (g := fun y ↦ (-t) * (f y * w0 y))
        (continuous_const.mul hw0_c)
        (continuous_const.mul (hf_c.mul hw0_c)),
      cubeIterIntegral_const_mul_ccbl D a b (1 + t * μ_f) hw0_c,
      cubeIterIntegral_const_mul_ccbl D a b (-t) (f := fun y ↦ f y * w0 y) (hf_c.mul hw0_c)]
    have hμ : cubeIterIntegral D a b (fun y ↦ f y * w0 y) =
        μ_f * cubeIterIntegral D a b w0 :=
      (div_mul_cancel₀ _ hZ_p.ne').symm
    rw [hμ]; ring
  rw [hm0] at hmj
  have hjensen : Real.exp (-(t * μ_f)) ≤ E_K (fun y ↦ Real.exp (-(t * f y))) :=
    (le_div_iff₀ hZ_p).mpr hmj
  have hpull : E_K (fun x ↦ Real.exp (t * (f x - μ_f))) =
      Real.exp (-(t * μ_f)) * E_K (fun x ↦ Real.exp (t * f x)) := by
    dsimp only [E_K, cubeBoltzmannExpect]
    have hpt : (fun x ↦ Real.exp (t * (f x - μ_f)) * w0 x) =
        fun x ↦ Real.exp (-(t * μ_f)) * (Real.exp (t * f x) * w0 x) := by
      funext x; dsimp only [w0]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hpt, cubeIterIntegral_const_mul_ccbl D a b (Real.exp (-(t * μ_f))) hg₁_c, mul_div_assoc]
  rw [hpull, mul_comm]
  exact (mul_le_mul_of_nonneg_left hjensen (div_nonneg hg₁_p.le hZ_p.le)).trans hsym

set_option linter.unusedVariables false in
/-- **CCBL4 (`zero_extension_cube_mgf_discharges_single_shell_hoffB`):**
    1. **Zero-Extension Convex-Cube Sub-Gaussian MGF (`Z_K / Z_full ≤ 1`, `KAT 152.3`):**
       On any probability space `(Ω, μ_full)` and measurable cube event `K_sf : Set Ω`
       whose chart pull-back to `[-r_sf, r_sf]^D` (`0 < r_sf`) has continuous `κ`-strongly
       midpoint-convex potential `W` (`0 < κ`), `L_lip`-Lipschitz observable `f`, and weight
       ratio `p_K = Z_K / Z_full ∈ [0, 1]`, proves across **all** `t : ℝ` (with zero outer `C^2`
       extension and zero smallness constraint on `1 - p_K`):
       `∫ ω, K_sf.indicator (exp (t * (F - μ_K))) ∂μ_full ≤ exp (L_lip^2 * t^2 / κ)`;
    2. **Full-Space Mean-Shift & Peierls Complement Tail MGF Weld (`Ω = K_sf ⊔ K_sfᶜ`):**
       Whenever `|F ω| ≤ B_F` on `Ω` and `μ_full.real K_sfᶜ ≤ ε_lf`
       (`p_K = μ_full.real K_sf`),
       proves `|∫ F ∂μ_full - μ_K| ≤ 2 * B_F * ε_lf` AND across **all** `t : ℝ`:
       `∫ ω, exp (t * (F ω - ∫ z, F z ∂μ_full)) ∂μ_full ≤
         exp (2 * B_F * ε_lf * |t| + L_lip^2 * t^2 / κ) + ε_lf * exp (2 * B_F * |t|)`;
    3. **All-`SU(N)` (`N ≥ 2`) 4D `ymExpect4D` Single-Shell Centered MGF Specialization:**
       Specializes directly to `ymExpect4D (SUNGroup N) s_N β (cube4 M)` across all `N ≥ 2`,
       `M ≥ 1`, `β : ℝ`, and `t : ℝ`. -/
theorem zero_extension_cube_mgf_discharges_single_shell_hoffB
    (D : ℕ) {r_sf κ L_lip : ℝ} (hr_sf : 0 < r_sf) (hκ : 0 < κ)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    let μ_K := cubeBoltzmannExpect D (-r_sf) r_sf W f
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ_full : Measure Ω) [IsProbabilityMeasure μ_full]
      (K_sf : Set Ω) {F : Ω → ℝ} {p_K : ℝ},
      0 ≤ p_K → p_K ≤ 1 →
      (∀ t : ℝ,
        ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full =
          p_K * cubeBoltzmannExpect D (-r_sf) r_sf W
            (fun x ↦ Real.exp (t * (f x - μ_K)))) →
      ∀ t : ℝ,
        ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full ≤
          Real.exp (L_lip ^ 2 * t ^ 2 / κ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ_full : Measure Ω) [IsProbabilityMeasure μ_full]
      (K_sf : Set Ω) (hK_meas : MeasurableSet K_sf)
      {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F μ_full)
      {B_F ε_lf : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ ω : Ω, |F ω| ≤ B_F)
      (hμK_bd : |μ_K| ≤ B_F)
      (hlf_prob : μ_full.real K_sfᶜ ≤ ε_lf)
      (hK_mean : ∫ ω, K_sf.indicator (fun ω ↦ F ω - μ_K) ω ∂μ_full = 0)
      (hK_mgf : ∀ t : ℝ,
        ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full =
          μ_full.real K_sf * cubeBoltzmannExpect D (-r_sf) r_sf W
            (fun x ↦ Real.exp (t * (f x - μ_K)))),
      |∫ ω, F ω ∂μ_full - μ_K| ≤ 2 * B_F * ε_lf ∧
      ∀ t : ℝ,
        ∫ ω, Real.exp (t * (F ω - ∫ z, F z ∂μ_full)) ∂μ_full ≤
          Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) +
            ε_lf * Real.exp (2 * B_F * |t|)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
      (K_sf : Set (Link4D (cube4 M) → SUNGroup N)) (hK_meas : MeasurableSet K_sf)
      {F : (Link4D (cube4 M) → SUNGroup N) → ℝ} (hF_cont : Continuous F)
      {B_F ε_lf : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
      (hμK_bd : |μ_K| ≤ B_F)
      (s_N := (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq),
      wilsonProb4D (SUNGroup N) s_N β (cube4 M) K_sfᶜ ≤ ε_lf →
      ymExpect4D (SUNGroup N) s_N β (cube4 M)
        (K_sf.indicator (fun U ↦ F U - μ_K)) = 0 →
      (∀ t : ℝ,
        ymExpect4D (SUNGroup N) s_N β (cube4 M)
          (K_sf.indicator (fun U ↦ Real.exp (t * (F U - μ_K)))) =
          wilsonProb4D (SUNGroup N) s_N β (cube4 M) K_sf *
            cubeBoltzmannExpect D (-r_sf) r_sf W
              (fun x ↦ Real.exp (t * (f x - μ_K)))) →
      ∀ t : ℝ,
        ymExpect4D (SUNGroup N) s_N β (cube4 M)
          (fun U ↦ Real.exp (t * (F U - ymExpect4D (SUNGroup N) s_N β (cube4 M) F))) ≤
          Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) +
            ε_lf * Real.exp (2 * B_F * |t|)) := by
  intro μ_K
  have hlt : -r_sf < r_sf := by linarith
  have hcube_mgf : ∀ t : ℝ,
      0 ≤ cubeBoltzmannExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (t * (f x - μ_K))) ∧
      cubeBoltzmannExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (t * (f x - μ_K))) ≤
        Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
    intro t
    have hw0_c : Continuous (fun x ↦ Real.exp (-W x)) := Real.continuous_exp.comp hW_cont.neg
    have hZ_p := cubeIterIntegral_pos_ccbl hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
    have hnum_c : Continuous (fun x ↦ Real.exp (t * (f x - μ_K)) * Real.exp (-W x)) :=
      (Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))).mul hw0_c
    have hnum_p := cubeIterIntegral_pos_ccbl hlt D hnum_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    exact ⟨div_nonneg hnum_p.le hZ_p.le,
      maurey_cube_mgf_ccbl D hlt hκ hW_cont hf_cont hW_sc hf_lip t⟩
  refine ⟨fun {Ω} _ μ_full _ K_sf {F p_K} _hp0 hp1 hpull t ↦ ?_,
    fun {Ω} _ μ_full _ K_sf hK_meas {F} hF_meas {B_F ε_lf} hBF_nn hF_bd hμK_bd hlf_prob
      hK_mean hK_mgf ↦ ?_,
    fun N hN M _ β K_sf hK_meas F hF_cont B_F ε_lf hBF_nn hF_bd hμK_bd s_N
      hlf_prob hK_mean hK_mgf t ↦ ?_⟩
  · rw [hpull t]
    exact (mul_le_of_le_one_left (hcube_mgf t).1 hp1).trans (hcube_mgf t).2
  · have hpK_le1 : μ_full.real K_sf ≤ 1 := by
      have hsub := measureReal_mono (Set.subset_univ K_sf) (measure_ne_top μ_full Set.univ)
      rwa [probReal_univ] at hsub
    have hF_int : Integrable F μ_full :=
      (integrable_const B_F).mono' hF_meas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hF_bd ω)
    have hdiff_int : Integrable (fun ω ↦ F ω - μ_K) μ_full :=
      hF_int.sub (integrable_const μ_K)
    -- 1. Mean shift `|E_full[F] - μ_K| ≤ 2 * B_F * ε_lf`:
    have hmean_shift : |∫ ω, F ω ∂μ_full - μ_K| ≤ 2 * B_F * ε_lf := by
      have h1 : ∫ ω, F ω ∂μ_full - μ_K = ∫ ω, (F ω - μ_K) ∂μ_full := by
        rw [integral_sub hF_int (integrable_const μ_K),
          integral_const, probReal_univ, one_smul]
      have hsplit_fn : (fun ω ↦ F ω - μ_K) =
          fun ω ↦ K_sf.indicator (fun ω ↦ F ω - μ_K) ω +
            K_sfᶜ.indicator (fun ω ↦ F ω - μ_K) ω := by
        funext ω
        by_cases hω : ω ∈ K_sf
        · have hωc : ω ∉ K_sfᶜ := fun hc ↦ hc hω
          rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hωc, add_zero]
        · have hωc : ω ∈ K_sfᶜ := hω
          rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hωc, zero_add]
      rw [h1, hsplit_fn,
        integral_add (hdiff_int.indicator hK_meas) (hdiff_int.indicator hK_meas.compl),
        hK_mean, zero_add]
      have hcap : Integrable (K_sfᶜ.indicator fun _ ↦ 2 * B_F) μ_full :=
        (integrable_const (2 * B_F)).indicator hK_meas.compl
      have hnorm := norm_integral_le_of_norm_le
        (f := fun ω ↦ K_sfᶜ.indicator (fun ω ↦ F ω - μ_K) ω) hcap
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ K_sfᶜ
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs]
            exact (abs_sub _ _).trans (by linarith [hF_bd ω, hμK_bd])
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero])
      rw [Real.norm_eq_abs, integral_indicator_const _ hK_meas.compl, smul_eq_mul] at hnorm
      exact hnorm.trans (by
        rw [mul_comm _ (2 * B_F)]
        exact mul_le_mul_of_nonneg_left hlf_prob (by positivity))
    refine ⟨hmean_shift, fun t ↦ ?_⟩
    set μ_full_F : ℝ := ∫ z, F z ∂μ_full
    have hμF_bd : |μ_full_F| ≤ B_F := by
      have hn := norm_integral_le_of_norm_le (μ := μ_full) (f := F) (integrable_const B_F)
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hF_bd z)
      rwa [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hn
    let E_exp : Ω → ℝ := fun ω ↦ Real.exp (t * (F ω - μ_full_F))
    have hE_int : Integrable E_exp μ_full := by
      refine (integrable_const (Real.exp (2 * B_F * |t|))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((hF_meas.sub aestronglyMeasurable_const).const_mul t))
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [E_exp]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have habs : |F ω - μ_full_F| ≤ 2 * B_F :=
        (abs_sub _ _).trans (by linarith [hF_bd ω, hμF_bd])
      calc t * (F ω - μ_full_F)
          ≤ |t * (F ω - μ_full_F)| := le_abs_self _
        _ = |t| * |F ω - μ_full_F| := abs_mul t _
        _ ≤ |t| * (2 * B_F) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
        _ = 2 * B_F * |t| := by ring
    have hsplit_E : E_exp =
        fun ω ↦ K_sf.indicator E_exp ω + K_sfᶜ.indicator E_exp ω := by
      funext ω
      by_cases hω : ω ∈ K_sf
      · have hωc : ω ∉ K_sfᶜ := fun hc ↦ hc hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hωc, add_zero]
      · have hωc : ω ∈ K_sfᶜ := hω
        rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hωc, zero_add]
    change ∫ ω, E_exp ω ∂μ_full ≤ _
    rw [hsplit_E, integral_add (hE_int.indicator hK_meas) (hE_int.indicator hK_meas.compl)]
    -- Bound on `K_sf`: factor out `exp (t * (μ_K - μ_full_F))`:
    have hK_fac : (fun ω ↦ K_sf.indicator E_exp ω) =
        fun ω ↦ Real.exp (t * (μ_K - μ_full_F)) *
          K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω := by
      funext ω
      by_cases hω : ω ∈ K_sf
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        dsimp only [E_exp]
        rw [← Real.exp_add]; congr 1; ring
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
    have hK_term : ∫ ω, K_sf.indicator E_exp ω ∂μ_full ≤
        Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) := by
      rw [hK_fac, integral_const_mul]
      have h1 : ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full ≤
          Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
        rw [hK_mgf t]
        exact (mul_le_of_le_one_left (hcube_mgf t).1 hpK_le1).trans (hcube_mgf t).2
      have hsh : t * (μ_K - μ_full_F) ≤ 2 * B_F * ε_lf * |t| := by
        have habs : |μ_K - μ_full_F| ≤ 2 * B_F * ε_lf := by
          rw [abs_sub_comm]; exact hmean_shift
        calc t * (μ_K - μ_full_F)
            ≤ |t * (μ_K - μ_full_F)| := le_abs_self _
          _ = |t| * |μ_K - μ_full_F| := abs_mul t _
          _ ≤ |t| * (2 * B_F * ε_lf) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
          _ = 2 * B_F * ε_lf * |t| := by ring
      calc Real.exp (t * (μ_K - μ_full_F)) *
              ∫ ω, K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full
          ≤ Real.exp (2 * B_F * ε_lf * |t|) * Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
            have hnn_int : 0 ≤ ∫ ω,
                K_sf.indicator (fun ω ↦ Real.exp (t * (F ω - μ_K))) ω ∂μ_full :=
              integral_nonneg fun ω ↦ by
                by_cases hω : ω ∈ K_sf
                · dsimp only [Pi.zero_apply]
                  rw [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
                · dsimp only [Pi.zero_apply]
                  rw [Set.indicator_of_notMem hω]
            exact mul_le_mul (Real.exp_le_exp.mpr hsh) h1 hnn_int (Real.exp_pos _).le
        _ = Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) :=
            (Real.exp_add _ _).symm
    -- Bound on `K_sfᶜ`:
    have hKc_term : ∫ ω, K_sfᶜ.indicator E_exp ω ∂μ_full ≤
        ε_lf * Real.exp (2 * B_F * |t|) := by
      have hcap : Integrable (K_sfᶜ.indicator fun _ ↦ Real.exp (2 * B_F * |t|)) μ_full :=
        (integrable_const _).indicator hK_meas.compl
      have hm := integral_mono (hE_int.indicator hK_meas.compl) hcap (fun ω ↦ by
        by_cases hω : ω ∈ K_sfᶜ
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          dsimp only [E_exp]
          refine Real.exp_le_exp.mpr ?_
          have habs : |F ω - μ_full_F| ≤ 2 * B_F :=
            (abs_sub _ _).trans (by linarith [hF_bd ω, hμF_bd])
          calc t * (F ω - μ_full_F)
              ≤ |t * (F ω - μ_full_F)| := le_abs_self _
            _ = |t| * |F ω - μ_full_F| := abs_mul t _
            _ ≤ |t| * (2 * B_F) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
            _ = 2 * B_F * |t| := by ring
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω])
      rw [integral_indicator_const _ hK_meas.compl, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hlf_prob (Real.exp_pos _).le)
    exact add_le_add hK_term hKc_term
  · let G_N := SUNGroup N
    let Λ := cube4 M
    let ν := linkHaar4D G_N Λ
    let wB : (Link4D Λ → G_N) → ℝ := wilsonBoltzmann4D (N := Λ) s_N β
    have hwB_pos : ∀ U : Link4D Λ → G_N, 0 < wB U := wilsonBoltzmann4D_pos (N := Λ) s_N β
    have hE_def : ∀ g : (Link4D Λ → G_N) → ℝ, ymExpect4D G_N s_N β Λ g =
        (∫ U, wB U * g U ∂ν) / wilsonPartition4D G_N s_N β Λ := fun _ ↦ rfl
    by_cases hwB_int : Integrable wB ν
    swap
    · -- The weight of an arbitrary `s_N` need not be integrable.  Then the partition function is
      -- zero, every expectation and every probability is zero, and the bound holds trivially.
      have hZ0 : wilsonPartition4D G_N s_N β Λ = 0 := integral_undef hwB_int
      have hP0 : wilsonProb4D G_N s_N β Λ K_sfᶜ = 0 := by
        unfold wilsonProb4D; rw [hZ0, div_zero]
      have hε_nn : 0 ≤ ε_lf := hP0.symm.trans_le hlf_prob
      rw [hE_def, hZ0, div_zero]
      positivity
    have : IsProbabilityMeasure ν := by dsimp only [ν]; unfold linkHaar4D; infer_instance
    set Z : ℝ := wilsonPartition4D G_N s_N β Λ
    have hZ_pos : 0 < Z :=
      (integral_pos_iff_support_of_nonneg (fun U ↦ (hwB_pos U).le) hwB_int).mpr (by
        have hsupp : Function.support wB = Set.univ :=
          Set.eq_univ_of_forall fun U ↦ (hwB_pos U).ne'
        rw [hsupp, measure_univ]; exact one_pos)
    have hbdd_int : ∀ g : (Link4D Λ → G_N) → ℝ, Continuous g →
        Integrable (fun U ↦ wB U * g U) ν := fun g hg ↦ by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
      refine (hwB_int.const_mul C).mono'
        (hwB_int.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ ?_)
      have hgU : |g U| ≤ C := by
        have h := hC U (Set.mem_univ U)
        rwa [Real.norm_eq_abs] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwB_pos U), mul_comm C]
      exact mul_le_mul_of_nonneg_left hgU (hwB_pos U).le
    have hpK_le1 : wilsonProb4D G_N s_N β Λ K_sf ≤ 1 := by
      unfold wilsonProb4D
      refine (div_le_one hZ_pos).mpr ?_
      exact integral_mono (hwB_int.indicator hK_meas) hwB_int fun U ↦ by
        by_cases hU : U ∈ K_sf
        · rw [Set.indicator_of_mem hU]
        · rw [Set.indicator_of_notMem hU]; exact (hwB_pos U).le
    set μ_full_F : ℝ := ymExpect4D G_N s_N β Λ F
    have hμF_bd : |μ_full_F| ≤ B_F := by
      dsimp only [μ_full_F]; unfold ymExpect4D
      rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have hn := norm_integral_le_of_norm_le (f := fun U ↦ wB U * F U)
        (hwB_int.const_mul B_F)
        (Eventually.of_forall fun U ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwB_pos U), mul_comm B_F]
          exact mul_le_mul_of_nonneg_left (hF_bd U) (hwB_pos U).le)
      rw [Real.norm_eq_abs, integral_const_mul] at hn
      exact hn
    have hmean_shift : |μ_full_F - μ_K| ≤ 2 * B_F * ε_lf := by
      have hdiff_int : Integrable (fun U ↦ wB U * (F U - μ_K)) ν :=
        hbdd_int (fun U ↦ F U - μ_K) (hF_cont.sub continuous_const)
      have hwF_int : Integrable (fun U ↦ wB U * F U) ν := hbdd_int F hF_cont
      have h1 : μ_full_F - μ_K = (∫ U, wB U * (F U - μ_K) ∂ν) / Z := by
        dsimp only [μ_full_F, Z]; unfold ymExpect4D
        have hZ_eq : wilsonPartition4D G_N s_N β Λ = ∫ U, wB U ∂ν := rfl
        have hsub : (∫ U, wB U * (F U - μ_K) ∂ν) =
            (∫ U, wB U * F U ∂ν) - μ_K * ∫ U, wB U ∂ν := by
          have hpt : (fun U ↦ wB U * (F U - μ_K)) =
              fun U ↦ wB U * F U - μ_K * wB U := by funext U; ring
          rw [hpt, integral_sub hwF_int (hwB_int.const_mul μ_K), integral_const_mul]
        rw [hsub, sub_div, ← hZ_eq, mul_div_assoc, div_self hZ_pos.ne', mul_one]
      have hsp : (fun U ↦ wB U * (F U - μ_K)) =
          fun U ↦ K_sf.indicator (fun U ↦ wB U * (F U - μ_K)) U +
            K_sfᶜ.indicator (fun U ↦ wB U * (F U - μ_K)) U := by
        funext U
        by_cases hU : U ∈ K_sf
        · have hUc : U ∉ K_sfᶜ := fun hc ↦ hc hU
          rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, add_zero]
        · have hUc : U ∈ K_sfᶜ := hU
          rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hUc, zero_add]
      have hK0 : (∫ U, K_sf.indicator (fun U ↦ wB U * (F U - μ_K)) U ∂ν) / Z = 0 := by
        have hind : K_sf.indicator (fun U ↦ wB U * (F U - μ_K)) =
            fun U ↦ wB U * K_sf.indicator (fun U ↦ F U - μ_K) U := by
          funext U
          by_cases hU : U ∈ K_sf
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
        rw [hind]; exact hK_mean
      rw [h1, hsp,
        integral_add (hdiff_int.indicator hK_meas) (hdiff_int.indicator hK_meas.compl),
        add_div, hK0, zero_add, abs_div, abs_of_pos hZ_pos]
      have hn := norm_integral_le_of_norm_le
        (f := fun U ↦ K_sfᶜ.indicator (fun U ↦ wB U * (F U - μ_K)) U)
        ((hwB_int.indicator hK_meas.compl).const_mul (2 * B_F))
        (Eventually.of_forall fun U ↦ by
          by_cases hU : U ∈ K_sfᶜ
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, Real.norm_eq_abs,
              abs_mul, abs_of_pos (hwB_pos U), mul_comm (2 * B_F)]
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (by linarith [hF_bd U, hμK_bd])) (hwB_pos U).le
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero, norm_zero])
      rw [Real.norm_eq_abs, integral_const_mul] at hn
      have hdiv := div_le_div_of_nonneg_right hn hZ_pos.le
      rw [mul_div_assoc] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_left hlf_prob (by positivity))
    let g_exp : (Link4D Λ → G_N) → ℝ :=
      fun U ↦ wB U * Real.exp (t * (F U - μ_full_F))
    have hg_int : Integrable g_exp ν :=
      hbdd_int (fun U ↦ Real.exp (t * (F U - μ_full_F)))
        (Real.continuous_exp.comp (continuous_const.mul (hF_cont.sub continuous_const)))
    have hsp_e : g_exp = fun U ↦ K_sf.indicator g_exp U + K_sfᶜ.indicator g_exp U := by
      funext U
      by_cases hU : U ∈ K_sf
      · have hUc : U ∉ K_sfᶜ := fun hc ↦ hc hU
        rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, add_zero]
      · have hUc : U ∈ K_sfᶜ := hU
        rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hUc, zero_add]
    change (∫ U, g_exp U ∂ν) / Z ≤ _
    rw [hsp_e, integral_add (hg_int.indicator hK_meas) (hg_int.indicator hK_meas.compl), add_div]
    have hK_term : (∫ U, K_sf.indicator g_exp U ∂ν) / Z ≤
        Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) := by
      have hfac : K_sf.indicator g_exp = fun U ↦ Real.exp (t * (μ_K - μ_full_F)) *
          (wB U * K_sf.indicator (fun U ↦ Real.exp (t * (F U - μ_K))) U) := by
        funext U
        by_cases hU : U ∈ K_sf
        · simp only [hU, Set.indicator_of_mem, g_exp]
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero, mul_zero]
      rw [hfac, integral_const_mul, mul_div_assoc]
      have hexp_eq :
          (∫ U, wB U * K_sf.indicator (fun U ↦ Real.exp (t * (F U - μ_K))) U ∂ν) / Z =
          wilsonProb4D G_N s_N β Λ K_sf *
            cubeBoltzmannExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (t * (f x - μ_K))) :=
        hK_mgf t
      rw [hexp_eq]
      have hpK_nn : 0 ≤ wilsonProb4D G_N s_N β Λ K_sf := by
        unfold wilsonProb4D
        refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
        by_cases hU : U ∈ K_sf
        · rw [Set.indicator_of_mem hU]; exact (hwB_pos U).le
        · rw [Set.indicator_of_notMem hU]; exact le_rfl
      have h1 : wilsonProb4D G_N s_N β Λ K_sf *
          cubeBoltzmannExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (t * (f x - μ_K))) ≤
          Real.exp (L_lip ^ 2 * t ^ 2 / κ) :=
        (mul_le_of_le_one_left (hcube_mgf t).1 hpK_le1).trans (hcube_mgf t).2
      have hsh : t * (μ_K - μ_full_F) ≤ 2 * B_F * ε_lf * |t| := by
        have habs : |μ_K - μ_full_F| ≤ 2 * B_F * ε_lf := by
          rw [abs_sub_comm]; exact hmean_shift
        calc t * (μ_K - μ_full_F)
            ≤ |t * (μ_K - μ_full_F)| := le_abs_self _
          _ = |t| * |μ_K - μ_full_F| := abs_mul t _
          _ ≤ |t| * (2 * B_F * ε_lf) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
          _ = 2 * B_F * ε_lf * |t| := by ring
      calc Real.exp (t * (μ_K - μ_full_F)) *
              (wilsonProb4D G_N s_N β Λ K_sf *
                cubeBoltzmannExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (t * (f x - μ_K))))
          ≤ Real.exp (2 * B_F * ε_lf * |t|) * Real.exp (L_lip ^ 2 * t ^ 2 / κ) :=
            mul_le_mul (Real.exp_le_exp.mpr hsh) h1
              (mul_nonneg hpK_nn (hcube_mgf t).1) (Real.exp_pos _).le
        _ = Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) :=
            (Real.exp_add _ _).symm
    have hKc_term : (∫ U, K_sfᶜ.indicator g_exp U ∂ν) / Z ≤
        ε_lf * Real.exp (2 * B_F * |t|) := by
      have hm := integral_mono (hg_int.indicator hK_meas.compl)
        ((hwB_int.indicator hK_meas.compl).const_mul (Real.exp (2 * B_F * |t|)))
        (fun U ↦ by
          by_cases hU : U ∈ K_sfᶜ
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
            dsimp only [g_exp]
            rw [mul_comm (Real.exp (2 * B_F * |t|))]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hwB_pos U).le
            have habs : |F U - μ_full_F| ≤ 2 * B_F :=
              (abs_sub _ _).trans (by linarith [hF_bd U, hμF_bd])
            calc t * (F U - μ_full_F)
                ≤ |t * (F U - μ_full_F)| := le_abs_self _
              _ = |t| * |F U - μ_full_F| := abs_mul t _
              _ ≤ |t| * (2 * B_F) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
              _ = 2 * B_F * |t| := by ring
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero])
      rw [integral_const_mul] at hm
      have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
      rw [mul_div_assoc, mul_comm (Real.exp (2 * B_F * |t|))] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right hlf_prob (Real.exp_pos _).le)
    exact add_le_add hK_term hKc_term

end

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
