/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllArityVladimirovSpectrumCondition4D

/-!
# Forged Control 3 (the support of the Fourier transform on the other side of the hyperplane)

`tubeBoundaryWightman_eq_zero_of_rampFourier_offCone` takes a test function whose Fourier
transform lives where `δ ≤ 2π ⟨q, s⟩`. Here the hypothesis is the reversed `2π ⟨q, s⟩ ≤ δ`,
a half-space that holds the whole spectrum a boundary value of the tube may have: the pairing
is then not zero in general. Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which wrote the numeral `= 0`
against the proved `= 1` in a conclusion; that text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

open scoped FourierTransform

namespace Aperanton.AllArityVladimirovSpectrumCondition4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.AllArityVladimirovSpectrumCondition4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.LorentzForwardTube4D

theorem forged3_ramp_support_on_the_other_side {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp_reversed : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      2 * Real.pi * inner ℝ q (toEucN (m + 1) (rampShiftVec m η)) ≤ δ) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 :=
  tubeBoundaryWightman_eq_zero_of_rampFourier_offCone hT_holo hT_poly hη hδ F hsupp_reversed

end Aperanton.AllArityVladimirovSpectrumCondition4DForged3
