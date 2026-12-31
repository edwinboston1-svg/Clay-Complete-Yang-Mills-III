/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

/-!
# Forged Control 2 for `GaugeInvariantKnabeAndLemmExitWeld4D`

Weakens the strict 4D Lemm/`KHIC` positivity condition
`0 < Γ_m - 4 * r₀ * (4 * (r₀ + 1)^8) / m` to `0 ≤ ...` in
`knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap`.
Real countermodel: when `Γ_m = 4 * r₀ * Δ_r / m` (`γ₀ = 0`), the global heat-bath step `T = I -
|S|⁻¹ H` need not contract `T^[k] u → 0` on a double-well / phase-coexistence sector (`#9 BC*`),
and `CSXD3c` cannot divide by a zero spectral gap.
Expected: `LEAN_RC=1`, single application type mismatch at `hγ₀_bad` with zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

theorem forged2_nonpositive_lemm_margin
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : SecondCountableTopology G] [inst6 : MeasurableSpace G]
    [inst7 : BorelSpace G] (N : Fin 4 → ℕ) [instN : ∀ ρ, NeZero (N ρ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    (hΦ_gi : IsPatchGaugeInvariant Φ) {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
      Γ_m * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g)
    (hγ₀_bad : 0 ≤ Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) (hf_gi : IsGaugeInvariantObs f) :
    (Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f :=
  @knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap
    G inst1 inst2 inst3 inst4 inst5 inst6 inst7 N instN L r₀ m hr₀ hrm hmN
    s hs hs_conj b hb β c_rect Φ hΦ hΦ_gi B_Φ hΦb τ u
    Γ_m hpatch_gi hγ₀_bad f Kf hf hf_gi

end Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D
