/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-!
# Forged Control 4 for `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`

Weakens `hf_gi : IsGaugeInvariantObs f` to trivial-gauge invariance
`∀ U, f (gaugeTransform4D (fun _ ↦ 1) U) = f U` in
`knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m` on `SU2Group` (unbent copy in
`Probe.lean`). Must fail with `errors=1, warnings=0, mvars=0` at `hf_triv_gi`.
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

theorem forged_weaken_gauge_invariance_on_bare_knabe
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (hmN : ∀ ρ : Fin 4, 37 ≤ N ρ)
    (L : ℕ) (β τ u : ℝ) {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → SU2Group)
      {g : (dressedCubePatch4D 37 x₀ → SU2Group) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant 37 x₀ g →
      Γ_m * gibbsVar (probHaar SU2Group)
          (fun σ : dressedCubePatch4D 37 x₀ → SU2Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU2Group su2FundRep) β τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar SU2Group)
          (fun σ : dressedCubePatch4D 37 x₀ → SU2Group ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq SU2Group su2FundRep) β τ u (patchUpdate ω σ)) g)
    (hΓ_ge : 36 / ((37 : ℕ) : ℝ) ≤ Γ_m)
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ}
    (hf : Measure.Obs f Kf)
    (hf_triv_gi : ∀ U : Link4D N → SU2Group,
      f (gaugeTransform4D (fun _ ↦ (1 : SU2Group)) U) = f U) :
    (Γ_m - 18 * (2 * ((37 : ℕ) : ℝ) - 1) / ((37 : ℕ) : ℝ) ^ 2) *
      gibbsVar (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f ≤
      heatBathDirichlet (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f ∧
    (Γ_m - 36 / ((37 : ℕ) : ℝ)) *
      gibbsVar (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f ≤
      heatBathDirichlet (probHaar SU2Group)
        (cutMidSlabBoltzmann4D (N := N) L (charPlaq SU2Group su2FundRep) β τ u) f :=
  knabe_gaugeInv_bareCutMidSlab_poincare_thirtySix_div_m
    (Nat.le_add_left 2 35) hmN
    (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep)
    (fun g ↦ abs_charPlaq_le_dim SU2Group su2FundRep g)
    β τ u hpatch_gi hΓ_ge hf hf_triv_gi

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4DForged4
