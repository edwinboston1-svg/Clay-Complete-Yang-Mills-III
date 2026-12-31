/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-! # Probe of `CoarseBallPropagatorSumAndBetaBallWeld4D`: its eight theorems restated, each
proved by one application -/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DProbe

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

theorem probe_centralDiffSinSym_parity_and_cubic_le {a_c : ℝ} (ha : 0 < a_c) (u : ℝ) :
    ((1 + Real.cos (a_c * u)) / 2) * ((Real.cos (a_c * u) - 1) / a_c) -
        (-Real.sin (a_c * u) / 2) * (Real.sin (a_c * u) / a_c) = 0 ∧
      ((1 + Real.cos (a_c * u)) / 2) * (Real.sin (a_c * u) / a_c) +
        (-Real.sin (a_c * u) / 2) * ((Real.cos (a_c * u) - 1) / a_c) =
        Real.sin (a_c * u) / a_c ∧
      |Real.sin (a_c * u) / a_c - u| ≤ (a_c ^ 2 / 6) * |u| ^ 3
    :=
  centralDiffSinSym_parity_and_cubic_le ha u

theorem probe_hypercubeCurvSymbol_resolvent_diff_le
    {a_c : ℝ} (ha : 0 < a_c) (μ ρ ν : Fin 4)
    {p : Spacetime4} (hp_pos : 0 < euclidNormSq4 p)
    (hbz : ∀ τ : Fin 4, |p τ| ≤ Real.pi / a_c) :
    |(Real.sin (a_c * p μ) / a_c) * (Real.sin (a_c * p ρ) / a_c) *
          Real.cos (a_c * p ν / 2) ^ 2 / cbpbLatMomSq4D a_c p -
        (p μ * p ρ) / euclidNormSq4 p| ≤
      (Real.pi ^ 2 / 6) * a_c ^ 2 * euclidNormSq4 p
    :=
  hypercubeCurvSymbol_resolvent_diff_le ha μ ρ ν hp_pos hbz

theorem probe_sixBySix_twoCycle_trace_perturb_le
    {M_lat M_cont : Matrix (Fin 6) (Fin 6) ℝ} {B_cov η_cov : ℝ}
    (hB : 0 ≤ B_cov) (hη : 0 ≤ η_cov)
    (hMc : ∀ α β : Fin 6, |M_cont α β| ≤ B_cov)
    (hd : ∀ α β : Fin 6, |(M_lat - M_cont) α β| ≤ η_cov) :
    |(M_lat * M_lat.transpose).trace - (M_cont * M_cont.transpose).trace| ≤
      36 * (2 * B_cov + η_cov) * η_cov
    :=
  sixBySix_twoCycle_trace_perturb_le hB hη hMc hd

theorem probe_contCurvCov_entry_bound_and_twoPoint_trace_perturb
    {z : Spacetime4} (hz : 0 < euclidNormSq4 z) :
    (∀ α β : Fin 6,
      |cbpbContCurvCovMat z α β| ≤ 2 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2)) ∧
      ∀ {M_lat : Matrix (Fin 6) (Fin 6) ℝ} {η_cov : ℝ},
        0 ≤ η_cov →
        (∀ α β : Fin 6, |(M_lat - cbpbContCurvCovMat z) α β| ≤ η_cov) →
        |(M_lat * M_lat.transpose).trace - 6 / (Real.pi ^ 4 * (euclidNorm4 z) ^ 8)| ≤
          36 * (4 / (Real.pi ^ 2 * (euclidNormSq4 z) ^ 2) + η_cov) * η_cov
    :=
  contCurvCov_entry_bound_and_twoPoint_trace_perturb hz

theorem probe_b4_cubic_unitAxis_extSq_inversion_sum_eq_zero :
    (∑ α : Fin 4, extSqMat (TraceAmplitude.inversion (cbpbUnitAxis4D α))) = 0
    :=
  b4_cubic_unitAxis_extSq_inversion_sum_eq_zero

theorem probe_torusImageShift_inv_fourth_le_of_kir
    {K_ir r L_box : ℝ} (hK : 8 ≤ K_ir) (hr : 0 < r) (hL : K_ir * r ≤ L_box)
    {z : Spacetime4} (hz : euclidNorm4 z ≤ (3 / 2 : ℝ) * r)
    {n : Fin 4 → ℤ} (hn : ∃ μ : Fin 4, (1 : ℤ) ≤ |n μ|) :
    let z_img : Spacetime4 := fun μ ↦ z μ + L_box * (n μ : ℝ)
    (1 / 2 : ℝ) * K_ir * r ≤ euclidNorm4 z_img ∧
      (r / euclidNorm4 z_img) ^ 4 ≤ 16 / K_ir ^ 4
    :=
  torusImageShift_inv_fourth_le_of_kir hK hr hL hz hn

theorem probe_kir_box_eventually_of_hIR_tendsto_atTop
    {N_lat : ℕ → ℕ} {a_lat : ℕ → ℝ}
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {K_ir r : ℝ} (hK : 8 ≤ K_ir) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      K_ir * r ≤ (N_lat m : ℝ) * a_lat m ∧ 8 * r ≤ (N_lat m : ℝ) * a_lat m
    :=
  kir_box_eventually_of_hIR_tendsto_atTop hIR hK hr

theorem probe_coarseBall_kir_propagator_weld_to_hLat_af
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
          |C_seq m x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε
    :=
  coarseBall_kir_propagator_weld_to_hLat_af ha_zero hIR C_seq hcoarse_kir

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DProbe
