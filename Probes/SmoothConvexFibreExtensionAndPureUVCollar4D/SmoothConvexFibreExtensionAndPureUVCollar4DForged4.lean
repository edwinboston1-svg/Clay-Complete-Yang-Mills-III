/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

/-!
# Forged Control 4 (`linkHaar4D SU2Group (cube4 2)`: the two means compared on one side only)

`smallField_indicator_mgf_of_extended_subgaussian` takes `|μ_true - μ_ext| ≤ δ_μ`. Here the
hypothesis is the one-sided `μ_true - μ_ext ≤ δ_μ`: with `μ_ext` far above `μ_true` and `t > 0`
the factor `Real.exp (t * (μ_ext - μ_true))` is not bounded by `Real.exp (|t| * δ_μ)`.
Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which claimed the numeral `≤ 2`
against the proved `≤ 3` in a conclusion; that text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged4

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

theorem forged4_su2_linkHaar_one_sided_mean_gap
    (w_true w_ext X : (Link4D (cube4 2) → SU2Group) → ℝ)
    (G_sf : Set (Link4D (cube4 2) → SU2Group)) (hG : MeasurableSet G_sf)
    {Z_true Z_ext μ_true μ_ext η_ext δ_μ σ t : ℝ}
    (hZt_pos : 0 < Z_true) (hZe_pos : 0 < Z_ext)
    (hZt_eq : Z_true = ∫ ω, w_true ω ∂(linkHaar4D SU2Group (cube4 2)))
    (hZe_eq : Z_ext = ∫ ω, w_ext ω ∂(linkHaar4D SU2Group (cube4 2)))
    (hw_true_nn : ∀ ω, 0 ≤ w_true ω)
    (hw_ext_nn : ∀ ω, 0 ≤ w_ext ω)
    (hint_t : Integrable w_true (linkHaar4D SU2Group (cube4 2)))
    (hint_e : Integrable w_ext (linkHaar4D SU2Group (cube4 2)))
    (hint_mgf_e : Integrable (fun ω ↦ w_ext ω * Real.exp (t * (X ω - μ_ext)))
      (linkHaar4D SU2Group (cube4 2)))
    (hint_mgf_t : Integrable (fun ω ↦ w_true ω * Real.exp (t * (X ω - μ_true)))
      ((linkHaar4D SU2Group (cube4 2)).restrict G_sf))
    (hagree : ∀ ω ∈ G_sf, w_true ω = w_ext ω)
    (hlf_ext : (∫ ω in G_sfᶜ, w_ext ω ∂(linkHaar4D SU2Group (cube4 2))) ≤ η_ext * Z_ext)
    (hη_half : η_ext ≤ 1 / 2)
    (hμ_one_sided : μ_true - μ_ext ≤ δ_μ)
    (hherbst : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext))
        ∂(linkHaar4D SU2Group (cube4 2))) / Z_ext ≤
      Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) :
    (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true))
        ∂(linkHaar4D SU2Group (cube4 2))) / Z_true ≤
      2 * Real.exp (|t| * δ_μ + (1 / 2 : ℝ) * σ ^ 2 * t ^ 2) :=
  smallField_indicator_mgf_of_extended_subgaussian (linkHaar4D SU2Group (cube4 2))
    w_true w_ext X G_sf hG hZt_pos hZe_pos hZt_eq hZe_eq hw_true_nn hw_ext_nn hint_t hint_e
    hint_mgf_e hint_mgf_t hagree hlf_ext hη_half hμ_one_sided hherbst

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged4
