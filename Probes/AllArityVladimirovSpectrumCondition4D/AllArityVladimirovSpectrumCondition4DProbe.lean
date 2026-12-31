/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllArityVladimirovSpectrumCondition4D

set_option autoImplicit false

open scoped FourierTransform

namespace Aperanton.AllArityVladimirovSpectrumCondition4DProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.AllArityVladimirovSpectrumCondition4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.LorentzForwardTube4D
open Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D

theorem vsc_probe_K1 {m : ℕ}
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D) :
    boundedImBoundaryWightman T hT_holo
        (hasBoundedImTubePolyBound_of_hasTubePolyBound hT_poly) η hη =
      tubeBoundaryWightman T hT_holo hT_poly η hη :=
  boundedImBoundaryWightman_eq_tubeBoundaryWightman T hT_holo hT_poly η hη

theorem vsc_probe_K2 {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    (j₀ : Fin m) {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (stepShiftVec m j₀ η))) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 :=
  tubeBoundaryWightman_eq_zero_of_gapFourier_offCone hT_holo hT_poly hη j₀ hδ F hsupp

theorem vsc_probe_K3 :
    let T_exp : (Fin 1 → Fin 4 → ℂ) → ℂ := fun ζ ↦ Complex.exp (-Complex.I * ζ 0 0)
    ∃ (hHolo : DifferentiableOn ℂ T_exp (ForwardTubeSet 1))
      (hBdd : HasBoundedImTubePolyBound 1 T_exp)
      (F_bad : SchwartzMap (SpacetimeN 2) ℂ),
      (∀ q : EuclideanSpace ℝ (Fin 2 × Fin 4),
        𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN 2).symm F_bad) q ≠ 0 →
        (1 / 2 : ℝ) ≤ 2 * Real.pi * inner ℝ q (toEucN 2 (rampShiftVec 1 timeAxisEta))) ∧
      boundedImBoundaryWightman T_exp hHolo hBdd timeAxisEta timeAxisEta_mem_forwardCone4D
        F_bad = 1 :=
  exp_neg_I_violates_spectrum_condition_foil

theorem vsc_probe_K4
    {M : ℕ} [∀ μ : Fin 4, NeZero (cube4 M μ)] (hM : 2 ≤ M) (p₀ : Plaquette4D (cube4 M)) :
    let T_su2 : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ := fun m _ ↦
      ((ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) : ℝ) : ℂ)
    ∃ (hHolo : ∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m))
      (hPoly : ∀ m : ℕ, HasTubePolyBound m (T_su2 m)),
      (∀ (m : ℕ) (η : Spacetime4) (hη : η ∈ ForwardCone4D) (j₀ : Fin m) {δ : ℝ}, 0 < δ →
        ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
          (∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
            𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
            δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (stepShiftVec m j₀ η))) →
          tubeBoundaryWightman (T_su2 m) (hHolo m) (hPoly m) η hη F = 0) ∧
      (∀ F : SchwartzMap (SpacetimeN 1) ℂ,
        tubeBoundaryWightman (T_su2 0) (hHolo 0) (hPoly 0) timeAxisEta
          timeAxisEta_mem_forwardCone4D F = 0) ∧
      (∃ F₁ : SchwartzMap (SpacetimeN 2) ℂ,
        0 < (tubeBoundaryWightman (T_su2 1) (hHolo 1) (hPoly 1) timeAxisEta
          timeAxisEta_mem_forwardCone4D F₁).re) ∧
      (∃ F₃ : SchwartzMap (SpacetimeN 4) ℂ,
        0 < (tubeBoundaryWightman (T_su2 3) (hHolo 3) (hPoly 3) timeAxisEta
          timeAxisEta_mem_forwardCone4D F₃).re) :=
  su2_haar_ultralocal_spectrum_zero_momentum hM p₀

end Aperanton.AllArityVladimirovSpectrumCondition4DProbe
