/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.SuzukiEMTAndNonTrivial4D

/-!
# Hypercube Central-Difference Curvature Symbol `O(a_c²)` Bounds, `6 × 6` Two-Point Wick Trace
# Perturbation, `B₄` Cubic Torus-Image Dipole/Quadrupole Cancellation, and `K_ir ≥ 8` Continuum
# Box Weld (`Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` (`CBPB1`–
`CBPB4`, Task 3 Part B of `sieve/PLAN.md` Task 8).

## Classical Attribution (`W = 0`)

Symmetric central-difference Fourier symbols on hypercubic lattices (Wilson 1974; Symanzik 1983),
Jordan's sine inequality on the Brillouin zone, Frobenius/trace perturbation of `6 × 6` covariance
matrices, hyperoctahedral `B₄` multipole cancellation of periodic 4-torus images, and infinite-
volume filter exhaustion carry `W = 0`. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file proves (`CBPB1`–`CBPB4`)

1. **`CBPB1` (`centralDiffSinSym_parity_and_cubic_le`,
   `hypercubeCurvSymbol_resolvent_diff_le`):**
   * Proves exact vanishing of the real (even) part of the 24-face hypercube-averaged forward
     difference symbol `((1 + cos θ)/2) * ((cos θ - 1)/a_c) - (-sin θ / 2) * (sin θ / a_c) = 0`,
     exact reduction of its imaginary (odd) part to the symmetric central difference
     `sin(a_c u) / a_c` (eliminating all `O(a_c)` anisotropy), and the non-asymptotic cubic
     bound `|sin(a_c u) / a_c - u| ≤ (a_c ^ 2 / 6) * |u| ^ 3` (`a_c > 0`, `u ∈ ℝ`).
   * Proves across the punctured 4D Brillouin zone (`0 < |p|²`, `∀ τ, |p τ| ≤ π / a_c`) that
     every `6 × 6` curvature-covariance Fourier entry
     `(sin(a_c p_μ)/a_c)(sin(a_c p_ρ)/a_c) cos²(a_c p_ν / 2) / cbpbLatMomSq4D a_c p`
     approximates `(p_μ p_ρ) / |p|²` within `(π² / 6) * a_c² * |p|²`.

2. **`CBPB2` (`sixBySix_twoCycle_trace_perturb_le`,
   `contCurvCov_entry_bound_and_twoPoint_trace_perturb`):**
   * Proves the exact `6 × 6` two-point Wick trace perturbation inequality
     `|(M_lat * M_latᵀ).trace - (M_cont * M_contᵀ).trace| ≤`
     `36 * (2 * B_cov + η_cov) * η_cov`
     whenever `|M_cont α β| ≤ B_cov` and `|(M_lat - M_cont) α β| ≤ η_cov`.
   * Proves that every entry of the continuum curvature covariance
     `cbpbContCurvCovMat z := (1 / (π² |z|⁴)) • extSqMat (TraceAmplitude.inversion z)` is
     bounded in absolute value by `2 / (π² |z|⁴)` (`0 < euclidNormSq4 z`), yielding an explicit
     non-asymptotic error bound around `6 / (π⁴ |z|⁸)`.

3. **`CBPB3` (`b4_cubic_unitAxis_extSq_inversion_sum_eq_zero`,
   `torusImageShift_inv_fourth_le_of_kir`):**
   * Proves the exact 4D hyperoctahedral cancellation
     `∑ α : Fin 4, extSqMat (TraceAmplitude.inversion (cbpbUnitAxis4D α)) = 0`, explaining why
     the leading `O(K_ir⁻⁴)` periodic 4-torus wrap-around image shell cancels identically on a
     cubic torus (leaving the irreducible `O(K_ir⁻⁶)` hexadecapole measured in `Pass 157`).
   * Proves that for any non-zero wrap vector `n : Fin 4 → ℤ` (`∃ μ, 1 ≤ |n μ|`), under
     `8 ≤ K_ir`, `K_ir * r ≤ L_box`, and `euclidNorm4 z ≤ (3 / 2) * r`, the shifted image
     `z + L_box • n` satisfies `(1 / 2) * K_ir * r ≤ euclidNorm4 (z + L_box • n)` and
     `(r / euclidNorm4 (z + L_box • n)) ^ 4 ≤ 16 / K_ir ^ 4`.

4. **`CBPB4` (`kir_box_eventually_of_hIR_tendsto_atTop`,
   `coarseBall_kir_propagator_weld_to_hLat_af`):**
   * Discharges the `Pass 157` `K_ir ≥ 8` quantifier requirement from `USAA1`'s infinite-volume
     limit `Tendsto (fun m ↦ (N_lat m : ℝ) * a_lat m) atTop atTop`, welding any `K_ir`-equipped
     coarse-ball AF approximation along `m → ∞` directly into the `∀ᶠ m in atTop` `hLat_af`
     premise of `USAA1` (`shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`).

## Law 51 Candor — What this file does NOT prove

* Full nonlinear multiscale polymer remainder bounds (`AF-1`, `URS-1`) are not proved here
  (kept in scratch per `R6`).
* `(UNB)`, `52.8(1)`–`52.8(3)`, `CLAY_STATEMENT_4D`, and the 4D continuum Yang–Mills
  mass gap remain `OPEN`.
-/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D

noncomputable section

/-! ## Section 1 (`CBPB1`): Central-Difference Parity & `O(a_c²)` Curvature Symbol Bounds -/

/-- Discrete 4D Wilson Laplacian symbol `∑ μ, (4 / a_c²) * sin²(a_c p_μ / 2)`. -/
def cbpbLatMomSq4D (a_c : ℝ) (p : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, (4 / a_c ^ 2) * Real.sin (a_c * p μ / 2) ^ 2

/-- Continuum 6-plane curvature covariance `(1 / (π² |z|⁴)) • extSqMat (inversion z)`. -/
def cbpbContCurvCovMat (z : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / (Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)) •
    extSqMat (TraceAmplitude.inversion z)

/-- Standard unit basis vector `e_α : Spacetime4` (`1` at coordinate `α`, `0` elsewhere). -/
def cbpbUnitAxis4D (α : Fin 4) : Spacetime4 :=
  fun μ ↦ if μ = α then 1 else 0

private lemma mvt_nonneg_cbpb {f f' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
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

private lemma sin_cos_taylor_four_step_cbpb {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u ∧
    u - u ^ 3 / 6 ≤ Real.sin u ∧
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ x - Real.sin x) (1 - Real.cos s) s := fun s ↦
      (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have h := mvt_nonneg_cbpb ht (by simp) hd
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
    have h := mvt_nonneg_cbpb ht (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h1 s hs))
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
        (Real.cos s - (1 - s ^ 2 / 2)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        have hcb := (hasDerivAt_pow 3 s).div_const 6
        exact ((hasDerivAt_id s).sub hcb).congr_deriv (by ring)
      exact (Real.hasDerivAt_sin s).sub hp
    have h := mvt_nonneg_cbpb ht (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h2 s hs))
    linarith
  have h4 : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
        (Real.sin s - (s - s ^ 3 / 6)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24)
          (-(s - s ^ 3 / 6)) s := by
        have h2p := (hasDerivAt_pow 2 s).div_const 2
        have h4p := (hasDerivAt_pow 4 s).div_const 24
        exact (((hasDerivAt_const s (1 : ℝ)).sub h2p).add h4p).congr_deriv (by ring)
      exact (hp.sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have h := mvt_nonneg_cbpb hu (by norm_num) hd
      (fun s hs _ ↦ sub_nonneg.mpr (h3 s hs))
    linarith
  exact ⟨h1 u hu, h3 u hu, h4⟩

/-- **CBPB1a (`centralDiffSinSym_parity_and_cubic_le`):**
    Exact 24-face hypercube central-difference parity cancellation (zero real `O(a_c)` part)
    and non-asymptotic cubic remainder `|sin(a_c u) / a_c - u| ≤ (a_c² / 6) * |u|³`. -/
theorem centralDiffSinSym_parity_and_cubic_le {a_c : ℝ} (ha : 0 < a_c) (u : ℝ) :
    ((1 + Real.cos (a_c * u)) / 2) * ((Real.cos (a_c * u) - 1) / a_c) -
        (-Real.sin (a_c * u) / 2) * (Real.sin (a_c * u) / a_c) = 0 ∧
      ((1 + Real.cos (a_c * u)) / 2) * (Real.sin (a_c * u) / a_c) +
        (-Real.sin (a_c * u) / 2) * ((Real.cos (a_c * u) - 1) / a_c) =
        Real.sin (a_c * u) / a_c ∧
      |Real.sin (a_c * u) / a_c - u| ≤ (a_c ^ 2 / 6) * |u| ^ 3 := by
  set θ := a_c * u
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hre : ((1 + Real.cos θ) / 2) * ((Real.cos θ - 1) / a_c) -
      (-Real.sin θ / 2) * (Real.sin θ / a_c) = 0 := by
    field_simp [ha.ne']
    linarith [htrig]
  have him : ((1 + Real.cos θ) / 2) * (Real.sin θ / a_c) +
      (-Real.sin θ / 2) * ((Real.cos θ - 1) / a_c) = Real.sin θ / a_c := by
    field_simp [ha.ne']
    ring
  refine ⟨hre, him, ?_⟩
  have ht_nn : 0 ≤ a_c * |u| := mul_nonneg ha.le (abs_nonneg u)
  have ht3_nn : 0 ≤ (a_c * |u|) ^ 3 / 6 := by positivity
  obtain ⟨hsin_hi, hsin_lo, _⟩ := sin_cos_taylor_four_step_cbpb ht_nn
  have habs_t : |Real.sin (a_c * (|u|)) - a_c * (|u|)| ≤ (a_c * (|u|)) ^ 3 / 6 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hparity : |Real.sin (a_c * u) - a_c * u| = |Real.sin (a_c * (|u|)) - a_c * (|u|)| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, mul_neg, Real.sin_neg]
      have hneg : -Real.sin (a_c * u) - -(a_c * u) = -(Real.sin (a_c * u) - a_c * u) := by ring
      rw [hneg, abs_neg]
  have hrew : Real.sin (a_c * u) / a_c - u = (Real.sin (a_c * u) - a_c * u) / a_c := by
    field_simp [ha.ne']
  rw [hrew, abs_div, abs_of_pos ha, hparity, div_le_iff₀ ha]
  calc |Real.sin (a_c * (|u|)) - a_c * (|u|)|
      ≤ (a_c * |u|) ^ 3 / 6 := habs_t
    _ = (a_c ^ 2 / 6) * |u| ^ 3 * a_c := by ring

private lemma sin_sq_quartic_lower_cbpb (θ : ℝ) :
    θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 ≤ Real.sin θ ^ 2 := by
  have hu : 0 ≤ 2 * |θ| := by positivity
  have hcos_hi := (sin_cos_taylor_four_step_cbpb hu).2.2
  have hsin_abs : Real.sin θ ^ 2 = Real.sin |θ| ^ 2 := by
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_nonpos hθ, Real.sin_neg, neg_sq]
  have hhalf : Real.sin |θ| ^ 2 = 1 / 2 - Real.cos (2 * |θ|) / 2 := Real.sin_sq_eq_half_sub |θ|
  have habs2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have hp2 : (2 * |θ|) ^ 2 = 4 * θ ^ 2 := by rw [mul_pow, habs2]; ring
  have hp4 : (2 * |θ|) ^ 4 = 16 * θ ^ 4 := by
    calc (2 * |θ|) ^ 4 = ((2 * |θ|) ^ 2) ^ 2 := by ring
      _ = (4 * θ ^ 2) ^ 2 := by rw [hp2]
      _ = 16 * θ ^ 4 := by ring
  rw [hp2, hp4] at hcos_hi
  rw [hsin_abs, hhalf]
  linarith

private lemma cbpbLatMomSq4D_enclosure_and_coercive
    {a_c : ℝ} (ha : 0 < a_c) {p : Spacetime4}
    (hbz : ∀ τ : Fin 4, |p τ| ≤ Real.pi / a_c) :
    0 ≤ euclidNormSq4 p - cbpbLatMomSq4D a_c p ∧
      euclidNormSq4 p - cbpbLatMomSq4D a_c p ≤ (a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 2 ∧
      (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ cbpbLatMomSq4D a_c p := by
  have hup : cbpbLatMomSq4D a_c p ≤ euclidNormSq4 p := by
    unfold cbpbLatMomSq4D euclidNormSq4
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have hsq : Real.sin (a_c * p μ / 2) ^ 2 ≤ (a_c * p μ / 2) ^ 2 := Real.sin_sq_le_sq
    have hrhs : (4 / a_c ^ 2) * (a_c * p μ / 2) ^ 2 = (p μ) ^ 2 := by field_simp [ha.ne']; ring
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdiff_le : euclidNormSq4 p - cbpbLatMomSq4D a_c p ≤
      (a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 2 := by
    have hsum4 : euclidNormSq4 p - cbpbLatMomSq4D a_c p ≤
        (a_c ^ 2 / 12) * ∑ μ : Fin 4, (p μ) ^ 4 := by
      unfold euclidNormSq4 cbpbLatMomSq4D
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      have hlo := sin_sq_quartic_lower_cbpb (a_c * p μ / 2)
      have hm := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 4 / a_c ^ 2)
      have h1 : (4 / a_c ^ 2) *
          ((a_c * p μ / 2) ^ 2 - (1 / 3 : ℝ) * (a_c * p μ / 2) ^ 4) =
          (p μ) ^ 2 - (a_c ^ 2 / 12) * (p μ) ^ 4 := by field_simp [ha.ne']; ring
      linarith
    have hp4_le : (∑ μ : Fin 4, (p μ) ^ 4) ≤ (euclidNormSq4 p) ^ 2 := by
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (p 0 * p 1), sq_nonneg (p 0 * p 2), sq_nonneg (p 0 * p 3),
        sq_nonneg (p 1 * p 2), sq_nonneg (p 1 * p 3), sq_nonneg (p 2 * p 3)]
    exact hsum4.trans (mul_le_mul_of_nonneg_left hp4_le (by positivity))
  refine ⟨sub_nonneg.mpr hup, hdiff_le, ?_⟩
  unfold cbpbLatMomSq4D euclidNormSq4
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  have hθ_le : |a_c * p μ / 2| ≤ Real.pi / 2 := by
    have habs : |a_c * p μ / 2| = a_c * |p μ| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    have hm := mul_le_mul_of_nonneg_left (hbz μ) ha.le
    rw [mul_div_cancel₀ Real.pi ha.ne'] at hm
    linarith
  have hjord := Real.mul_abs_le_abs_sin hθ_le
  have hsq := pow_le_pow_left₀
    (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hjord 2
  rw [sq_abs] at hsq
  have hlhs_eq : (4 / a_c ^ 2) * (2 / Real.pi * |a_c * p μ / 2|) ^ 2 =
      (4 / Real.pi ^ 2) * (p μ) ^ 2 := by
    rw [mul_pow, sq_abs]
    field_simp [ha.ne', Real.pi_pos.ne']
  rw [← hlhs_eq]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma coord_abs_and_pow_le_norm (p : Spacetime4) (μ : Fin 4) :
    |p μ| ≤ euclidNorm4 p ∧
      |p μ| ^ 3 ≤ (euclidNorm4 p) ^ 3 := by
  have hsq : (p μ) ^ 2 ≤ euclidNormSq4 p :=
    Finset.single_le_sum (fun τ _ ↦ sq_nonneg (p τ)) (Finset.mem_univ μ)
  have h1 : |p μ| ≤ euclidNorm4 p := by
    unfold euclidNorm4
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨h1, pow_le_pow_left₀ (abs_nonneg _) h1 3⟩

/-- **CBPB1b (`hypercubeCurvSymbol_resolvent_diff_le`):**
    Across the punctured 4D Brillouin zone (`0 < euclidNormSq4 p`, `∀ τ, |p τ| ≤ π / a_c`),
    every `6 × 6` 24-face hypercube curvature-covariance Fourier entry satisfies:
    `|(sin(a_c p_μ)/a_c)(sin(a_c p_ρ)/a_c) cos²(a_c p_ν / 2) / cbpbLatMomSq4D a_c p -
      (p_μ p_ρ) / |p|²| ≤ (π² / 6) * a_c² * |p|²`. -/
theorem hypercubeCurvSymbol_resolvent_diff_le
    {a_c : ℝ} (ha : 0 < a_c) (μ ρ ν : Fin 4)
    {p : Spacetime4} (hp_pos : 0 < euclidNormSq4 p)
    (hbz : ∀ τ : Fin 4, |p τ| ≤ Real.pi / a_c) :
    |(Real.sin (a_c * p μ) / a_c) * (Real.sin (a_c * p ρ) / a_c) *
          Real.cos (a_c * p ν / 2) ^ 2 / cbpbLatMomSq4D a_c p -
        (p μ * p ρ) / euclidNormSq4 p| ≤
      (Real.pi ^ 2 / 6) * a_c ^ 2 * euclidNormSq4 p := by
  obtain ⟨hd_nn, hd_le, hcoerc⟩ := cbpbLatMomSq4D_enclosure_and_coercive ha hbz
  have hlat_pos : 0 < cbpbLatMomSq4D a_c p :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hp_pos) hcoerc
  set Np := euclidNorm4 p
  have hNp_sq : Np ^ 2 = euclidNormSq4 p := Real.sq_sqrt hp_pos.le
  have hNp4 : Np ^ 4 = (euclidNormSq4 p) ^ 2 := by
    calc Np ^ 4 = (Np ^ 2) ^ 2 := by ring
      _ = (euclidNormSq4 p) ^ 2 := by rw [hNp_sq]
  set A := Real.sin (a_c * p μ) / a_c
  set B := Real.sin (a_c * p ρ) / a_c
  set C := Real.cos (a_c * p ν / 2) ^ 2
  have hA_diff : |A - p μ| ≤ (a_c ^ 2 / 6) * Np ^ 3 :=
    (centralDiffSinSym_parity_and_cubic_le ha (p μ)).2.2.trans
      (mul_le_mul_of_nonneg_left (coord_abs_and_pow_le_norm p μ).2 (by positivity))
  have hB_diff : |B - p ρ| ≤ (a_c ^ 2 / 6) * Np ^ 3 :=
    (centralDiffSinSym_parity_and_cubic_le ha (p ρ)).2.2.trans
      (mul_le_mul_of_nonneg_left (coord_abs_and_pow_le_norm p ρ).2 (by positivity))
  have hB_abs : |B| ≤ Np := by
    dsimp only [B]
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    have hs : |Real.sin (a_c * p ρ)| ≤ |a_c * p ρ| := Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos ha] at hs
    exact hs.trans (by
      have hm := mul_le_mul_of_nonneg_left (coord_abs_and_pow_le_norm p ρ).1 ha.le
      linarith)
  have hC_nn : 0 ≤ C := sq_nonneg _
  have hC_le1 : C ≤ 1 := by
    dsimp only [C]
    linarith [Real.cos_sq_add_sin_sq (a_c * p ν / 2), sq_nonneg (Real.sin (a_c * p ν / 2))]
  have h1C_nn : 0 ≤ 1 - C := sub_nonneg.mpr hC_le1
  have h1C_le : 1 - C ≤ (a_c ^ 2 / 4) * Np ^ 2 := by
    have h1 : 1 - C = Real.sin (a_c * p ν / 2) ^ 2 := by
      dsimp only [C]; linarith [Real.cos_sq_add_sin_sq (a_c * p ν / 2)]
    rw [h1]
    have hs : Real.sin (a_c * p ν / 2) ^ 2 ≤ (a_c * p ν / 2) ^ 2 := Real.sin_sq_le_sq
    have hpν : (p ν) ^ 2 ≤ Np ^ 2 := by
      rw [hNp_sq]
      exact Finset.single_le_sum (fun τ _ ↦ sq_nonneg (p τ)) (Finset.mem_univ ν)
    nlinarith [sq_nonneg a_c]
  have hpμ_abs : |p μ| ≤ Np := (coord_abs_and_pow_le_norm p μ).1
  have hpρ_abs : |p ρ| ≤ Np := (coord_abs_and_pow_le_norm p ρ).1
  have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
  have hnum_le : |A * B * C - p μ * p ρ| ≤
      (7 / 12 : ℝ) * a_c ^ 2 * (euclidNormSq4 p) ^ 2 := by
    have htel : A * B * C - p μ * p ρ =
        (A - p μ) * (B * C) + (p μ * ((B - p ρ) * C) - (p μ * p ρ) * (1 - C)) := by ring
    rw [htel]
    have hBC_abs : |B * C| ≤ Np := by
      rw [abs_mul, abs_of_nonneg hC_nn]
      calc |B| * C ≤ Np * 1 := mul_le_mul hB_abs hC_le1 hC_nn hNp_nn
        _ = Np := mul_one Np
    have ht1 : |(A - p μ) * (B * C)| ≤ (1 / 6 : ℝ) * a_c ^ 2 * Np ^ 4 := by
      rw [abs_mul]
      calc |A - p μ| * |B * C|
          ≤ ((a_c ^ 2 / 6) * Np ^ 3) * Np :=
            mul_le_mul hA_diff hBC_abs (abs_nonneg _) (by positivity)
        _ = (1 / 6 : ℝ) * a_c ^ 2 * Np ^ 4 := by ring
    have ht2 : |p μ * ((B - p ρ) * C)| ≤ (1 / 6 : ℝ) * a_c ^ 2 * Np ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hC_nn]
      have hBC2 : |B - p ρ| * C ≤ (a_c ^ 2 / 6) * Np ^ 3 := by
        calc |B - p ρ| * C ≤ ((a_c ^ 2 / 6) * Np ^ 3) * 1 :=
              mul_le_mul hB_diff hC_le1 hC_nn (by positivity)
          _ = (a_c ^ 2 / 6) * Np ^ 3 := mul_one _
      calc |p μ| * (|B - p ρ| * C)
          ≤ Np * ((a_c ^ 2 / 6) * Np ^ 3) :=
            mul_le_mul hpμ_abs hBC2 (mul_nonneg (abs_nonneg _) hC_nn) hNp_nn
        _ = (1 / 6 : ℝ) * a_c ^ 2 * Np ^ 4 := by ring
    have ht3 : |(p μ * p ρ) * (1 - C)| ≤ (1 / 4 : ℝ) * a_c ^ 2 * Np ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1C_nn]
      have hpp : |p μ| * |p ρ| ≤ Np ^ 2 := by
        calc |p μ| * |p ρ| ≤ Np * Np := mul_le_mul hpμ_abs hpρ_abs (abs_nonneg _) hNp_nn
          _ = Np ^ 2 := (sq Np).symm
      calc (|p μ| * |p ρ|) * (1 - C)
          ≤ (Np ^ 2) * ((a_c ^ 2 / 4) * Np ^ 2) :=
            mul_le_mul hpp h1C_le h1C_nn (sq_nonneg Np)
        _ = (1 / 4 : ℝ) * a_c ^ 2 * Np ^ 4 := by ring
    have ha1 := abs_add_le ((A - p μ) * (B * C))
      (p μ * ((B - p ρ) * C) - (p μ * p ρ) * (1 - C))
    have ha2 := abs_sub (p μ * ((B - p ρ) * C)) ((p μ * p ρ) * (1 - C))
    rw [← hNp4]
    linarith
  have hsplit : A * B * C / cbpbLatMomSq4D a_c p - (p μ * p ρ) / euclidNormSq4 p =
      (A * B * C - p μ * p ρ) / cbpbLatMomSq4D a_c p +
        (p μ * p ρ) * (euclidNormSq4 p - cbpbLatMomSq4D a_c p) /
          (cbpbLatMomSq4D a_c p * euclidNormSq4 p) := by
    field_simp [hlat_pos.ne', hp_pos.ne']
    ring
  rw [hsplit]
  have hq1 : |(A * B * C - p μ * p ρ) / cbpbLatMomSq4D a_c p| ≤
      (7 * Real.pi ^ 2 / 48) * a_c ^ 2 * euclidNormSq4 p := by
    rw [abs_div, abs_of_pos hlat_pos]
    calc |A * B * C - p μ * p ρ| / cbpbLatMomSq4D a_c p
        ≤ ((7 / 12 : ℝ) * a_c ^ 2 * (euclidNormSq4 p) ^ 2) /
            ((4 / Real.pi ^ 2) * euclidNormSq4 p) :=
          div_le_div₀ (by positivity) hnum_le
            (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hp_pos) hcoerc
      _ = (7 * Real.pi ^ 2 / 48) * a_c ^ 2 * euclidNormSq4 p := by
          field_simp [hp_pos.ne', Real.pi_pos.ne']
          ring
  have hpp_le : |p μ * p ρ| ≤ euclidNormSq4 p := by
    rw [abs_mul, ← hNp_sq]
    calc |p μ| * |p ρ| ≤ Np * Np := mul_le_mul hpμ_abs hpρ_abs (abs_nonneg _) hNp_nn
      _ = Np ^ 2 := (sq Np).symm
  have hq2 : |(p μ * p ρ) * (euclidNormSq4 p - cbpbLatMomSq4D a_c p) /
        (cbpbLatMomSq4D a_c p * euclidNormSq4 p)| ≤
      (Real.pi ^ 2 / 48) * a_c ^ 2 * euclidNormSq4 p := by
    rw [abs_div, abs_mul, abs_of_nonneg hd_nn, abs_of_pos (mul_pos hlat_pos hp_pos)]
    have hnum2 : |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_c p) ≤
        (a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 3 := by
      calc |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_c p)
          ≤ euclidNormSq4 p * ((a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 2) :=
            mul_le_mul hpp_le hd_le hd_nn hp_pos.le
        _ = (a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 3 := by ring
    have hden2 : (4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2 ≤
        cbpbLatMomSq4D a_c p * euclidNormSq4 p := by
      have hm := mul_le_mul_of_nonneg_right hcoerc hp_pos.le
      linarith [show (4 / Real.pi ^ 2) * euclidNormSq4 p * euclidNormSq4 p =
        (4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2 by ring]
    calc |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_c p) /
            (cbpbLatMomSq4D a_c p * euclidNormSq4 p)
        ≤ ((a_c ^ 2 / 12) * (euclidNormSq4 p) ^ 3) /
            ((4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2) :=
          div_le_div₀ (by positivity) hnum2
            (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
              (sq_pos_of_pos hp_pos)) hden2
      _ = (Real.pi ^ 2 / 48) * a_c ^ 2 * euclidNormSq4 p := by
          field_simp [hp_pos.ne', Real.pi_pos.ne']
          ring
  exact (abs_add_le _ _).trans ((add_le_add hq1 hq2).trans_eq (by ring))

/-! ## Section 2 (`CBPB2`): `6 × 6` Two-Point Wick Trace Perturbation & Continuum Entry Bounds -/

/-- **CBPB2a (`sixBySix_twoCycle_trace_perturb_le`):**
    Entrywise perturbation bound for any `6 × 6` two-point Wick trace `(M * Mᵀ).trace`:
    if `|M_cont α β| ≤ B_cov` and `|(M_lat - M_cont) α β| ≤ η_cov`, then
    `|(M_lat * M_latᵀ).trace - (M_cont * M_contᵀ).trace| ≤`
    `36 * (2 * B_cov + η_cov) * η_cov`. -/
theorem sixBySix_twoCycle_trace_perturb_le
    {M_lat M_cont : Matrix (Fin 6) (Fin 6) ℝ} {B_cov η_cov : ℝ}
    (hB : 0 ≤ B_cov) (hη : 0 ≤ η_cov)
    (hMc : ∀ α β : Fin 6, |M_cont α β| ≤ B_cov)
    (hd : ∀ α β : Fin 6, |(M_lat - M_cont) α β| ≤ η_cov) :
    |(M_lat * M_lat.transpose).trace - (M_cont * M_cont.transpose).trace| ≤
      36 * (2 * B_cov + η_cov) * η_cov := by
  have htr_sq : ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
      (M * M.transpose).trace = ∑ α : Fin 6, ∑ β : Fin 6, (M α β) ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htr_sq M_lat, htr_sq M_cont, ← Finset.sum_sub_distrib]
  calc |∑ α : Fin 6, (∑ β : Fin 6, (M_lat α β) ^ 2 - ∑ β : Fin 6, (M_cont α β) ^ 2)|
      ≤ ∑ α : Fin 6, |∑ β : Fin 6, ((M_lat α β) ^ 2 - (M_cont α β) ^ 2)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ α : Fin 6, ∑ β : Fin 6, |(M_lat α β) ^ 2 - (M_cont α β) ^ 2| :=
        Finset.sum_le_sum fun α _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin 6, ∑ _β : Fin 6, ((2 * B_cov + η_cov) * η_cov) := by
        refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
        have hfac : (M_lat α β) ^ 2 - (M_cont α β) ^ 2 =
            (M_lat α β + M_cont α β) * (M_lat α β - M_cont α β) := by ring
        rw [hfac, abs_mul]
        have hd_ab : |M_lat α β - M_cont α β| ≤ η_cov := hd α β
        have hsum_ab : |M_lat α β + M_cont α β| ≤ 2 * B_cov + η_cov := by
          have hid : M_lat α β + M_cont α β =
              2 * M_cont α β + (M_lat α β - M_cont α β) := by ring
          rw [hid]
          have h2c : |2 * M_cont α β| ≤ 2 * B_cov := by
            rw [abs_mul, abs_of_pos zero_lt_two]
            exact mul_le_mul_of_nonneg_left (hMc α β) zero_le_two
          exact (abs_add_le _ _).trans (add_le_add h2c hd_ab)
        exact mul_le_mul hsum_ab hd_ab (abs_nonneg _) (by positivity)
    _ = 36 * (2 * B_cov + η_cov) * η_cov := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma orthogonal_entry_abs_le_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (horth : A.transpose * A = 1) (μ ρ : Fin 4) : |A μ ρ| ≤ 1 := by
  have hcol : ∑ τ : Fin 4, (A τ ρ) ^ 2 = 1 := by
    have h := congrFun (congrFun horth ρ) ρ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h
    exact (Finset.sum_congr rfl fun τ _ ↦ sq (A τ ρ)).trans h
  have hsq : (A μ ρ) ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun τ _ ↦ sq_nonneg (A τ ρ)) (Finset.mem_univ μ)
  have h1 : |A μ ρ| ≤ Real.sqrt 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_one] at h1

/-- **CBPB2b (`contCurvCov_entry_bound_and_twoPoint_trace_perturb`):**
    Every entry of `cbpbContCurvCovMat z` is bounded by `2 / (π² |z|⁴)` (`0 < euclidNormSq4 z`),
    and any symmetric `6 × 6` lattice curvature covariance `M_lat` within entrywise error `η_cov`
    of `cbpbContCurvCovMat z` matches `6 / (π⁴ |z|⁸)` within
    `36 * (4 / (π² |z|⁴) + η_cov) * η_cov`. -/
theorem contCurvCov_entry_bound_and_twoPoint_trace_perturb
    {z : Spacetime4} (hz : 0 < euclidNormSq4 z) :
    (∀ α β : Fin 6,
      |cbpbContCurvCovMat z α β| ≤ 2 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2)) ∧
      ∀ {M_lat : Matrix (Fin 6) (Fin 6) ℝ} {η_cov : ℝ},
        0 ≤ η_cov →
        (∀ α β : Fin 6, |(M_lat - cbpbContCurvCovMat z) α β| ≤ η_cov) →
        |(M_lat * M_lat.transpose).trace - 6 / (Real.pi ^ 4 * (euclidNorm4 z) ^ 8)| ≤
          36 * (4 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2) + η_cov) * η_cov := by
  have hns_eq : TraceAmplitude.normSq z = euclidNormSq4 z := by
    unfold TraceAmplitude.normSq euclidNormSq4
    exact Finset.sum_congr rfl fun i _ ↦ (sq (z i)).symm
  have hns_pos : 0 < TraceAmplitude.normSq z := by rwa [hns_eq]
  have horth := TraceAmplitude.inversion_orthogonal z hns_pos.ne'
  have hent : ∀ α β : Fin 6,
      |cbpbContCurvCovMat z α β| ≤ 2 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2) := by
    intro α β
    unfold cbpbContCurvCovMat
    rw [Matrix.smul_apply, smul_eq_mul, hns_eq]
    unfold extSqMat TraceAmplitude.wickTensor
    have hden_pos : 0 < Real.pi ^ 2 * (euclidNormSq4 z) ^ 2 := by positivity
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
    set I := TraceAmplitude.inversion z
    have h1 : |I (planePair4D α).1 (planePair4D β).1 *
        I (planePair4D α).2 (planePair4D β).2| ≤ 1 := by
      rw [abs_mul]
      calc |I _ _| * |I _ _| ≤ 1 * 1 :=
            mul_le_mul (orthogonal_entry_abs_le_one horth _ _)
              (orthogonal_entry_abs_le_one horth _ _) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have h2 : |I (planePair4D α).1 (planePair4D β).2 *
        I (planePair4D α).2 (planePair4D β).1| ≤ 1 := by
      rw [abs_mul]
      calc |I _ _| * |I _ _| ≤ 1 * 1 :=
            mul_le_mul (orthogonal_entry_abs_le_one horth _ _)
              (orthogonal_entry_abs_le_one horth _ _) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hsub : |I (planePair4D α).1 (planePair4D β).1 *
          I (planePair4D α).2 (planePair4D β).2 -
        I (planePair4D α).1 (planePair4D β).2 *
          I (planePair4D α).2 (planePair4D β).1| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
    calc (1 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2)) * |_ - _|
        ≤ (1 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2) := by ring
  refine ⟨hent, fun {M_lat η_cov} hη hd ↦ ?_⟩
  have htr_cont : (cbpbContCurvCovMat z * (cbpbContCurvCovMat z).transpose).trace =
      6 / (Real.pi ^ 4 * (euclidNorm4 z) ^ 8) := by
    unfold cbpbContCurvCovMat
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, extSqMat_trace_mul_transpose_of_orth _ horth, hns_eq]
    have hpow8 : (euclidNorm4 z) ^ 8 = (euclidNormSq4 z) ^ 4 := by
      unfold euclidNorm4
      calc (Real.sqrt (euclidNormSq4 z)) ^ 8
          = ((Real.sqrt (euclidNormSq4 z)) ^ 2) ^ 4 := by ring
        _ = (euclidNormSq4 z) ^ 4 := by rw [Real.sq_sqrt hz.le]
    rw [hpow8]
    field_simp [Real.pi_pos.ne', hz.ne']
  rw [← htr_cont]
  have hB_nn : 0 ≤ 2 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2) := by positivity
  exact (sixBySix_twoCycle_trace_perturb_le hB_nn hη hent hd).trans_eq (by ring)

/-! ## Section 3 (`CBPB3`): `B₄` Cubic Image Cancellation & `K_ir ≥ 8` Wrap-Around Decay -/

/-- **CBPB3a (`b4_cubic_unitAxis_extSq_inversion_sum_eq_zero`):**
    Exact 4D hyperoctahedral `B₄` multipole cancellation: summing the exterior-square inversion
    tensor `extSqMat (TraceAmplitude.inversion (cbpbUnitAxis4D α))` over all four coordinate axes
    `α ∈ Fin 4` vanishes identically in every entry of `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem b4_cubic_unitAxis_extSq_inversion_sum_eq_zero :
    (∑ α : Fin 4, extSqMat (TraceAmplitude.inversion (cbpbUnitAxis4D α))) = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp only [Matrix.sum_apply, Matrix.zero_apply, extSqMat, planePair4D,
      TraceAmplitude.wickTensor, TraceAmplitude.inversion, TraceAmplitude.normSq,
      cbpbUnitAxis4D, Fin.sum_univ_four, Fin.isValue, ↓reduceIte]
    norm_num

/-- **CBPB3b (`torusImageShift_inv_fourth_le_of_kir`):**
    For any non-zero wrap shift `n : Fin 4 → ℤ` (`∃ μ, 1 ≤ |n μ|`), when `8 ≤ K_ir`,
    `0 < r`, `K_ir * r ≤ L_box`, and `euclidNorm4 z ≤ (3 / 2) * r`, the shifted image vector
    `z_img μ := z μ + L_box * (n μ : ℝ)` satisfies `(1 / 2) * K_ir * r ≤ euclidNorm4 z_img`
    and `(r / euclidNorm4 z_img) ^ 4 ≤ 16 / K_ir ^ 4`. -/
theorem torusImageShift_inv_fourth_le_of_kir
    {K_ir r L_box : ℝ} (hK : 8 ≤ K_ir) (hr : 0 < r) (hL : K_ir * r ≤ L_box)
    {z : Spacetime4} (hz : euclidNorm4 z ≤ (3 / 2 : ℝ) * r)
    {n : Fin 4 → ℤ} (hn : ∃ μ : Fin 4, (1 : ℤ) ≤ |n μ|) :
    let z_img : Spacetime4 := fun μ ↦ z μ + L_box * (n μ : ℝ)
    (1 / 2 : ℝ) * K_ir * r ≤ euclidNorm4 z_img ∧
      (r / euclidNorm4 z_img) ^ 4 ≤ 16 / K_ir ^ 4 := by
  intro z_img
  obtain ⟨μ, hμ⟩ := hn
  have hK_pos : 0 < K_ir := by linarith
  have hL_nn : 0 ≤ L_box := le_trans (by positivity) hL
  have hn_cast : (1 : ℝ) ≤ |(n μ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hμ
  have hshift_ge : K_ir * r ≤ |L_box * (n μ : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hL_nn]
    calc K_ir * r ≤ L_box * 1 := by linarith
      _ ≤ L_box * |(n μ : ℝ)| := mul_le_mul_of_nonneg_left hn_cast hL_nn
  have hzμ_le : |z μ| ≤ (3 / 2 : ℝ) * r :=
    (coord_abs_and_pow_le_norm z μ).1.trans hz
  have hcoord_ge : (1 / 2 : ℝ) * K_ir * r ≤ |z_img μ| := by
    dsimp only [z_img]
    have hrev : |L_box * (n μ : ℝ)| - |z μ| ≤ |z μ + L_box * (n μ : ℝ)| := by
      have ht := abs_add_le (z μ + L_box * (n μ : ℝ)) (-z μ)
      have hsimp : z μ + L_box * (n μ : ℝ) + -z μ = L_box * (n μ : ℝ) := by ring
      rw [hsimp, abs_neg] at ht
      linarith
    have hK_half : (3 / 2 : ℝ) * r ≤ (1 / 2 : ℝ) * K_ir * r := by nlinarith
    linarith
  have hnorm_ge : (1 / 2 : ℝ) * K_ir * r ≤ euclidNorm4 z_img :=
    hcoord_ge.trans (coord_abs_and_pow_le_norm z_img μ).1
  have hnorm_pos : 0 < euclidNorm4 z_img := lt_of_lt_of_le (by positivity) hnorm_ge
  have hrat : r / euclidNorm4 z_img ≤ 2 / K_ir := by
    rw [div_le_div_iff₀ hnorm_pos hK_pos]
    linarith [show r * K_ir = 2 * ((1 / 2 : ℝ) * K_ir * r) by ring]
  refine ⟨hnorm_ge, ?_⟩
  calc (r / euclidNorm4 z_img) ^ 4
      ≤ (2 / K_ir) ^ 4 := pow_le_pow_left₀ (by positivity) hrat 4
    _ = 16 / K_ir ^ 4 := by ring

/-! ## Section 4 (`CBPB4`): `USAA1` `hIR_tendsto_atTop` Bridge for `K_ir ≥ 8` -/

/-- **CBPB4a (`kir_box_eventually_of_hIR_tendsto_atTop`):**
    Under `USAA1`'s infinite-volume limit `Tendsto (fun m ↦ (N_lat m : ℝ) * a_lat m) atTop
    atTop`, for every `8 ≤ K_ir` and `0 < r`, eventually `K_ir * r ≤ (N_lat m : ℝ) * a_lat m`
    AND `8 * r ≤ (N_lat m : ℝ) * a_lat m` hold simultaneously. -/
theorem kir_box_eventually_of_hIR_tendsto_atTop
    {N_lat : ℕ → ℕ} {a_lat : ℕ → ℝ}
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {K_ir r : ℝ} (hK : 8 ≤ K_ir) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      K_ir * r ≤ (N_lat m : ℝ) * a_lat m ∧ 8 * r ≤ (N_lat m : ℝ) * a_lat m := by
  filter_upwards [hIR.eventually (eventually_ge_atTop (K_ir * r))] with m hm
  exact ⟨hm, (mul_le_mul_of_nonneg_right hK hr.le).trans hm⟩

/-- **CBPB4b (`coarseBall_kir_propagator_weld_to_hLat_af`):**
    Turnkey sequence-level weld from a `K_ir`-equipped coarse-ball 2-point AF bound
    (`∃ q_uv K_ir r_max, 2 ≤ q_uv ∧ 8 ≤ K_ir ∧ 0 < r_max ∧ ...`) and `USAA1`'s schedule
    hypotheses (`a_lat m → 0`, `(N_lat m : ℝ) * a_lat m → ∞`) into the `∀ᶠ m in atTop`
    `hLat_af` format of `USAA1` (`shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`). -/
theorem coarseBall_kir_propagator_weld_to_hLat_af
    {N_lat : ℕ → ℕ} {a_lat : ℕ → ℝ}
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (C_seq : ℕ → SpacetimeN 2 → ℝ)
    {c_AF : ℝ}
    (hcoarse_kir : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (K_ir r_max : ℝ),
      2 ≤ q_uv ∧ 8 ≤ K_ir ∧ 0 < r_max ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r_max →
      ∀ {m : ℕ}, a_lat m ≤ 2 ^ (-(q_uv : ℤ)) * r →
        K_ir * r ≤ (N_lat m : ℝ) * a_lat m →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |C_seq m x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |C_seq m x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  intro ε hε
  obtain ⟨q_uv, K_ir, r_max, _, hK8, hr_max, hbd⟩ := hcoarse_kir ε hε
  refine ⟨r_max, hr_max, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
  have hscale_pos : 0 < (2 : ℝ) ^ (-(q_uv : ℤ)) * r := by positivity
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m ≤ (2 : ℝ) ^ (-(q_uv : ℤ)) * r := by
    have hlt := ha_zero.eventually (gt_mem_nhds hscale_pos)
    filter_upwards [hlt] with m hm
    exact hm.le
  filter_upwards [hev_a, kir_box_eventually_of_hIR_tendsto_atTop hIR hK8 hr] with m hma hmk
  intro x hx0 hx1
  exact hbd hr hr_le hma hmk.1 hδ h4δ x hx0 hx1

end

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
