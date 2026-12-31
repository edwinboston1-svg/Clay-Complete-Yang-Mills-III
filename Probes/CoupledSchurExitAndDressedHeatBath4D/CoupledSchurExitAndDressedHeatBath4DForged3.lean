/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-! # Negative Control `Forged3` for `Aperanton.CoupledSchurExitAndDressedHeatBath4D` -/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- `Forged3`: Passes weakened patch radius `(hr₀_bad : 1 ≤ r₀)` where `2 ≤ r₀` is
    required in `dressedCutMid_lazyHeatBath_cold_of_gap` (`1 × 2` rectangle support). -/
theorem forged_patch_radius_one
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    {L r₀ : ℕ} [iL : NeZero L]
    [ih : ∀ μ : Fin 4, NeZero (boxHalf4D L μ)]
    [ifull : ∀ μ : Fin 4, NeZero (boxFull4D L μ)]
    (hr₀_bad : 1 ≤ r₀)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ}
    (hΦ : Continuous Φ) (hΦ_gi : IsPatchGaugeInvariant Φ)
    {B_Φ γ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (hγ0 : 0 ≤ γ)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |β| + 12 * b * |c_rect| + B_Φ) * (L : ℝ) ^ 3) ≤ (L : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * b * |β| + 12 * b * |c_rect| + B_Φ) * (L : ℝ) ^ 3) /
          (L : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (@dressedCutMidBoltzmann4D (boxHalf4D L) ih r₀ G inst1 L s β c_rect Φ τ u) f ≤
          heatBathDirichlet (probHaar G)
            (@dressedCutMidBoltzmann4D (boxHalf4D L) ih r₀ G inst1 L s β c_rect Φ τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (@dressedCutMidBoltzmann4D (boxFull4D L) ifull r₀ G inst1 L s β c_rect Φ τ u) f ≤
          heatBathDirichlet (probHaar G)
            (@dressedCutMidBoltzmann4D (boxFull4D L) ifull r₀ G inst1 L s β c_rect Φ τ u) f) :
    |@dressedSwapDefect4D G inst1 inst2 inst3 inst4 inst7 inst8 s β c_rect L iL
      (@localPatchAction4D (boxHalf4D L) ih r₀ G Φ)
      (@localPatchAction4D (boxFull4D L) ifull r₀ G Φ)| ≤ 1 / 160 :=
  @dressedCutMid_lazyHeatBath_cold_of_gap G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8
    L r₀ iL hr₀_bad s hs hs_conj b hb β c_rect Φ hΦ hΦ_gi B_Φ γ hΦb hγ0
    hlen hgap_scale hpoinc_half hpoinc_full

end Aperanton.CoupledSchurExitAndDressedHeatBath4DForged3
