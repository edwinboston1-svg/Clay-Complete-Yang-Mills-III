/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllArityVladimirovSpectrumCondition4D

/-!
# Forged Control 1 (the support of the Fourier transform away from the hyperplane on BOTH sides)

`tubeBoundaryWightman_eq_zero_of_gapFourier_offCone` takes a test function whose Fourier
transform lives where `δ ≤ 2π ⟨q, s⟩`. Here the hypothesis is the two-sided
`δ ≤ 2π |⟨q, s⟩|`, which also admits the side `2π ⟨q, s⟩ ≤ -δ`, where the spectrum is.
Countermodel: `m = 1`, `T ζ = Complex.exp (Complex.I * ζ 0 0)` (bounded by `1` on the tube), and
a test function whose Fourier transform is a bump at the one point that carries its boundary
value: the pairing is not zero. Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which kept the true hypothesis
`HasTubePolyBound m T` and so stated the theorem itself; that text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

open scoped FourierTransform

namespace Aperanton.AllArityVladimirovSpectrumCondition4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.AllArityVladimirovSpectrumCondition4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.LorentzForwardTube4D

theorem forged1_gap_support_on_both_sides {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    (j₀ : Fin m) {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp_abs : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      δ ≤ 2 * Real.pi * |inner ℝ q (toEucN (m + 1) (stepShiftVec m j₀ η))|) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 :=
  tubeBoundaryWightman_eq_zero_of_gapFourier_offCone hT_holo hT_poly hη j₀ (δ := δ) hδ F
    hsupp_abs

end Aperanton.AllArityVladimirovSpectrumCondition4DForged1
