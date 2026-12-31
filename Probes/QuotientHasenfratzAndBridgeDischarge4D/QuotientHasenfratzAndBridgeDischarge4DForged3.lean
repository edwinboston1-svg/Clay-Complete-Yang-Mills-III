/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Control `Forged3` for `Aperanton.QuotientHasenfratzAndBridgeDischarge4D`

Bends the exterior-link independence hypothesis `∀ e, ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e` in
`ymExpect4D_mul_relBoxCondExpect_eq` to interior-link equality
`∀ e, relBoxLinkPred M L z₀ e → U₁ e = U₂ e`. Lean must refuse `hG_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged3

open MeasureTheory
open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D

theorem forged3_relBox_tower_with_interior_dependence_instead_of_exterior
    (G : Type) [iG : Group G] [tG : TopologicalSpace G] [tgG : IsTopologicalGroup G]
    [cG : CompactSpace G] [t2G : T2Space G] [scG : SecondCountableTopology G]
    [mG : MeasurableSpace G] [bG : BorelSpace G]
    (s : G → ℝ) (hs : Continuous s) (β : ℝ)
    (M L : ℕ) [iM : NeZero M] (z₀ : Site4D (cube4 M))
    (G_ext Φ : (Link4D (cube4 M) → G) → ℝ)
    (hG_cont : Continuous G_ext) (hΦ_cont : Continuous Φ)
    (hG_bad : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ G_ext U * relBoxCondExpect G s β M L z₀ Φ U) :=
  @ymExpect4D_mul_relBoxCondExpect_eq G iG tG tgG cG t2G scG mG bG s hs β M L iM z₀
    G_ext Φ hG_cont hΦ_cont hG_bad

end Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged3
