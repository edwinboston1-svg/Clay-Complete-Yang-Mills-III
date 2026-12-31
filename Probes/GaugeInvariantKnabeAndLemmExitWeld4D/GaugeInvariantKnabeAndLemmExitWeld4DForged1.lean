/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

/-!
# Forged Control 1 for `GaugeInvariantKnabeAndLemmExitWeld4D`

Weakens `hf_gi : IsGaugeInvariantObs f` to constant-gauge invariance (`∀ c : G, f (gaugeTransform4D
(fun _ ↦ c) U) = f U`) in `knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap`.
Real countermodel: longitudinal pure-gauge Rouse spin-waves `f(U) = ∑_z sin(π z_1 / M₀) div_z θ(U)`
are invariant under constant global conjugations `γ ≡ c` yet violate local `IsGaugeInvariantObs`
and relax diffusively with gap `O(M₀⁻²)`, refuting `N`-uniform `O(1)` Poincaré.
Expected: `LEAN_RC=1`, single application type mismatch at `hf_bad` with zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

theorem forged1_constant_gauge_not_local_gauge_invariant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ ρ, NeZero (N ρ)]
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
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (hf_bad : ∀ (c : G) (U : Link4D N → G), f (gaugeTransform4D (fun _ ↦ c) U) = f U) :
    (Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f :=
  knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap
    (G := G) (N := N) (L := L) (r₀ := r₀) (m := m) hr₀ hrm hmN
    (s := s) hs hs_conj (b := b) hb β c_rect (Φ := Φ) hΦ hΦ_gi (B_Φ := B_Φ) hΦb τ u
    (Γ_m := Γ_m) hpatch_gi hγ₀_pos (f := f) (Kf := Kf) hf hf_bad

end Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D
