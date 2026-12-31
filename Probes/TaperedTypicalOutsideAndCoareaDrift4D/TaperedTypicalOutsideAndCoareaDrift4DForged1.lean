/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged1

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

noncomputable section

/-- Lattice-measure control: weakens `(hrm : r₀ < m_patch)` to `(hrm_bad : r₀ ≤ m_patch)` in
    `window_dressedCutMid_poincare_of_fenced_roughSet_tb` on `dressedCutMidBoltzmann4D` /
    `probHaar (SUNGroup 3)`. Must be refused by Lean (`LEAN_RC=1`, 1 error). -/
theorem forged_window_patch_radius_le
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m_patch : ℕ} (hr₀ : 2 ≤ r₀) (hrm_bad : r₀ ≤ m_patch)
    (hmN : ∀ ρ : Fin 4, m_patch < N ρ)
    {s : SUNGroup 3 → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_floor β_target β : ℝ} (hβ_mem : β ∈ Set.Icc β_floor β_target)
    (c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → SUNGroup 3) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {σ_bar θ v : ℝ} (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (σ : Site4D N → (Link4D N → SUNGroup 3) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ x₀ : Site4D N, Measure.Obs (σ x₀) Kσ)
    (hσ_nn : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3), 0 ≤ σ x₀ ω)
    (hσ_out : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
      (τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3),
      σ x₀ (patchUpdate ω τ_p) = σ x₀ ω)
    (hpoinc_out : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
      {h : (cubeLinkPatch4D m_patch x₀ → SUNGroup 3) → ℝ} {Kh : ℝ},
      Measure.Obs h Kh →
      (σ x₀ ω) ^ 2 * gibbsVar (probHaar (SUNGroup 3))
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h ≤
        heatBathDirichlet (probHaar (SUNGroup 3))
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h)
    (V : Link4D N → (Link4D N → SUNGroup 3) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ e : Link4D N, Measure.Weight (V e) m_v M_v)
    (hdrift_R : ∀ (e : Link4D N) (ω : Link4D N → SUNGroup 3),
      taperedRootGapAvg (sineTaper4DTorus N m_patch)
        ((Real.cos ((Real.pi / ((m_patch : ℝ) + 1)) / 2) /
          Real.sin ((Real.pi / ((m_patch : ℝ) + 1)) / 2)) ^ 4) σ e ω < σ_bar →
      θ * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hdrift_all : ∀ (e : Link4D N) (ω : Link4D N → SUNGroup 3),
      -v * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hγ_pos : 0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ)))
    {f : (Link4D N → SUNGroup 3) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    ((((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))) *
      gibbsVar (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f :=
  window_dressedCutMid_poincare_of_fenced_roughSet_tb
    hr₀ hrm_bad hmN hs hb hβ_mem c_rect hΦ hΦb τ u hσ_pos hθ_pos hv_nn
    σ hσ_obs hσ_nn hσ_out hpoinc_out V hV hdrift_R hdrift_all hγ_pos hf

end

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged1
