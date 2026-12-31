/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllArityVladimirovSpectrumCondition4D

/-!
# Forged Control 2 (the support condition asked on one half-space only)

`tubeBoundaryWightman_eq_zero_of_rampFourier_offCone` takes a test function whose Fourier
transform lives where `δ ≤ 2π ⟨q, s⟩`, at EVERY `q` where it is not zero. Here the condition is
asked only of the `q` with `0 ≤ ⟨q, s⟩`, so the transform is free on the other half-space,
where the spectrum is. Countermodel: `m = 1`, `T ζ = Complex.exp (Complex.I * ζ 0 0)` (bounded
by `1` on the tube), and a test function whose Fourier transform is a bump at the one point
that carries the boundary value of `T`: that point has `⟨q, s⟩ < 0`, so the hypothesis holds
with nothing to check, and the pairing is not zero.
Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which weakened `0 < δ` to
`0 ≤ δ`: a transform that vanishes on an open half-space vanishes to every order on its
boundary, so that statement is true. That text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

open scoped FourierTransform

namespace Aperanton.AllArityVladimirovSpectrumCondition4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.AllArityVladimirovSpectrumCondition4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.LorentzForwardTube4D

theorem forged2_ramp_support_asked_on_a_half_space {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp_half : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      0 ≤ inner ℝ q (toEucN (m + 1) (rampShiftVec m η)) →
      δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (rampShiftVec m η))) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 :=
  tubeBoundaryWightman_eq_zero_of_rampFourier_offCone hT_holo hT_poly hη hδ F hsupp_half

end Aperanton.AllArityVladimirovSpectrumCondition4DForged2
