/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-!
# Forged Control 2 (`18 / m` Threshold Relaxation) for
# `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`

Countermodel: relaxes `hΓ_ge : 36 / (m : ℝ) ≤ Γ_m` to `hΓ_forged : 18 / (m : ℝ) ≤ Γ_m` in
`knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m` (at `m = 36, Γ_m = 18 / 36 = 1 / 2`,
`Γ_m - 36 / 36 = -1 / 2 < 0` violates `0 < γ` in the Knabe–Lemm Cesàro convergence). Must fail
with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Forged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

theorem forged_relax_thirtySix_div_m_to_eighteen_div_m
    {N : Fin 4 → ℕ} [iN : ∀ ρ, NeZero (N ρ)] (hmN : ∀ ρ : Fin 4, 36 ≤ N ρ)
    (L : ℕ) (β τ u : ℝ) {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → SU3Group)
      {g : (dressedCubePatch4D 36 x₀ → SU3Group) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant 36 x₀ g →
      Γ_m * gibbsVar (probHaar SU3Group)
          (fun σ : dressedCubePatch4D 36 x₀ → SU3Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar SU3Group)
          (fun σ : dressedCubePatch4D 36 x₀ → SU3Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g)
    (hΓ_forged : 18 / ((36 : ℕ) : ℝ) ≤ Γ_m)
    {f : (Link4D N → SU3Group) → ℝ} {Kf : ℝ}
    (hf : Measure.Obs f Kf) (hf_gi : IsGaugeInvariantObs f) :
    (Γ_m - 18 * (2 * ((36 : ℕ) : ℝ) - 1) / ((36 : ℕ) : ℝ) ^ 2) *
      gibbsVar (probHaar SU3Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU3Group su3FundRep) β τ u) f ≤
      heatBathDirichlet (probHaar SU3Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU3Group su3FundRep) β τ u) f ∧
    (Γ_m - 36 / ((36 : ℕ) : ℝ)) *
      gibbsVar (probHaar SU3Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU3Group su3FundRep) β τ u) f ≤
      heatBathDirichlet (probHaar SU3Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU3Group su3FundRep) β τ u) f := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  let s0 : SU3Group → ℝ := charPlaq SU3Group su3FundRep
  have hs : Continuous s0 := continuous_charPlaq SU3Group su3FundRep
  have hs_conj : ∀ h x : SU3Group, s0 (h * x * h⁻¹) = s0 x := charPlaq_conj SU3Group su3FundRep
  have hb : ∀ g : SU3Group, |s0 g| ≤ ((3 : ℕ) : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g
  have hm36 : (2 : ℕ) ≤ 36 := Nat.le_add_left 2 34
  exact @knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
    SU3Group i1 i2 i3 i4 i6 i7 i8 N iN L 36 hm36 hmN s0 hs hs_conj ((3 : ℕ) : ℝ) hb
    β τ u Γ_m hpatch_gi hΓ_forged f Kf hf hf_gi

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Forged2
