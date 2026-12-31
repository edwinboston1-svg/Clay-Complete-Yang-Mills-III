/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

set_option autoImplicit false

namespace Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
open Matrix Filter Topology

/-- Positive probe 1 (`KLWP1` + `KLWP2` on `SUNGroup 3`). -/
theorem probe_klwp_wick_and_lf_su3
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ a b c, T a b c = T b a c) (h23 : ∀ a b c, T a b c = T a c b)
    (B Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    {ε C_comb β : ℝ} (hε : 0 < ε) (hC : 0 < C_comb)
    (hβ : (Real.log (486 * Real.exp 225) + Real.log (9 * C_comb)) / ε ≤ β) :
    0 ≤ wickCubic1PRTerm T (Bᵀ * B) ∧
    0 ≤ wickCubic1PITerm T (Bᵀ * B) ∧
    l3CouplingFreeLargeFieldDefect (Real.exp 225) ε β ≤ 1 / (9 * C_comb) ∧
    linkHaar4D (SUNGroup 3) N Set.univ = 1 :=
  let hw := gaussian_cubicSunset_1PR_1PI_exact_decomp_4D T h12 h23 B
  let _ := (kline_twoLoop_orthogonal_gauge_invariance_4D T (Bᵀ * B) Q hQ).2
  let hlf := l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
    (Real.exp_pos 225) hε hC hβ
  ⟨hw.2.1, hw.2.2.1, hlf.2.2, linkHaar4D_univ (SUNGroup 3) N⟩

/-- Positive probe 2 (`KLWP3` Cauchy continuum-RP limit). -/
theorem probe_klwp_cauchy_rp
    (F : ℕ → ℝ) {C_diff : ℝ} (hC : 0 ≤ C_diff)
    (hstep : ∀ k : ℕ, |F (k + 1) - F k| ≤ C_diff * (1 / 9 : ℝ) ^ k)
    (hnn : ∀ m : ℕ, 0 ≤ F m) :
    ∃ L_inf : ℝ, Tendsto F atTop (𝓝 L_inf) ∧ 0 ≤ L_inf := by
  have h := l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D
    (fun _ ↦ 0) (fun _ ↦ 0) (R_loc := 0) (R_poly := 0) (A₀ := 0) (C_lp := 0) (C_pl := 0)
    (ρ_p := 0) (S_loc := 0) (S_poly := 0) le_rfl le_rfl le_rfl le_rfl
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    F hC hstep
  obtain ⟨L_inf, hLt, hLnn⟩ := h.2.2.2
  exact ⟨L_inf, hLt, hLnn hnn⟩

end Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
