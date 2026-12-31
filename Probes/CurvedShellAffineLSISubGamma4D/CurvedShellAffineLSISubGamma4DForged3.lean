/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellAffineLSISubGamma4D

/-!
# Forged Control 3 for `Aperanton.CurvedShellAffineLSISubGamma4D`

**Bent hypothesis:** Replaces `hη_half : η_ext ≤ 1 / 2` with `hη_bad : η_ext ≤ 9 / 10` in
`smallField_indicator_mgf_of_extended_subgamma`.
**Countermodel:** Take `Ω = Bool`, counting measure `μ`, `G_sf = {true}`, `w_true true = 1`,
`w_true false = 0` (`Z_true = 1`), `w_ext true = 1`, `w_ext false = 9` (`Z_ext = 10`,
`η_ext = 9 / 10`), `X true = 2`, `X false = -2 / 9` (`μ_ext = 0`), `μ_true = 0`, `δ_μ = 0`,
`t = 1`, `θ = 0`, and `c = Real.log ((Real.exp 2 + 9 * Real.exp (-2 / 9)) / 10)`: then `hsubgamma`
holds with equality (`< 3 / 2`), whereas `(∫_{G_sf} w_true * exp X) / Z_true = exp 2 > 7 > 3`,
falsifying `≤ 2 * exp c`!

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4DForged3

open MeasureTheory
open Aperanton.CurvedShellAffineLSISubGamma4D

noncomputable section

theorem forged3_subgamma_transfer_past_half_tail
    (Ω : Type) [instM : MeasurableSpace Ω] (μ : Measure Ω)
    (w_true w_ext X : Ω → ℝ) (G_sf : Set Ω) (hG : MeasurableSet G_sf)
    {Z_true Z_ext μ_true μ_ext η_ext δ_μ c θ t : ℝ}
    (hZt_pos : 0 < Z_true) (hZe_pos : 0 < Z_ext)
    (hZt_eq : Z_true = ∫ ω, w_true ω ∂μ)
    (hZe_eq : Z_ext = ∫ ω, w_ext ω ∂μ)
    (hw_true_nn : ∀ ω, 0 ≤ w_true ω)
    (hw_ext_nn : ∀ ω, 0 ≤ w_ext ω)
    (hint_t : Integrable w_true μ) (hint_e : Integrable w_ext μ)
    (hint_mgf_e : Integrable (fun ω ↦ w_ext ω * Real.exp (t * (X ω - μ_ext))) μ)
    (hint_mgf_t :
      Integrable (fun ω ↦ w_true ω * Real.exp (t * (X ω - μ_true))) (μ.restrict G_sf))
    (hagree : ∀ ω ∈ G_sf, w_true ω = w_ext ω)
    (hlf_ext : (∫ ω in G_sfᶜ, w_ext ω ∂μ) ≤ η_ext * Z_ext)
    (hη_bad : η_ext ≤ 9 / 10)
    (hμ_diff : |μ_true - μ_ext| ≤ δ_μ)
    (hsubgamma : (∫ ω, w_ext ω * Real.exp (t * (X ω - μ_ext)) ∂μ) / Z_ext ≤
      Real.exp (c * t ^ 2 / (1 - θ * |t|))) :
    (∫ ω in G_sf, w_true ω * Real.exp (t * (X ω - μ_true)) ∂μ) / Z_true ≤
      2 * Real.exp (|t| * δ_μ + c * t ^ 2 / (1 - θ * |t|)) :=
  @smallField_indicator_mgf_of_extended_subgamma.{0} Ω instM μ w_true w_ext X G_sf hG
    Z_true Z_ext μ_true μ_ext η_ext δ_μ c θ t
    hZt_pos hZe_pos hZt_eq hZe_eq hw_true_nn hw_ext_nn hint_t hint_e
    hint_mgf_e hint_mgf_t hagree hlf_ext hη_bad hμ_diff hsubgamma

end

end Aperanton.CurvedShellAffineLSISubGamma4DForged3
