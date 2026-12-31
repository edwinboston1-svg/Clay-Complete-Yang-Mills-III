/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

/-!
# Forged Control 2 for `Spin4kAndQuotientBridgeIIDuhamelCollar4D`

Weakens `hr : 1 ≤ R` to `hr : 0 ≤ R` in `plaq_holonomy_local_in_ballLinkPred`. Must fail with
`errors = 1, warnings = 0, mvars = 0` (refuted in `Probe` `K4` at `M = 4, R = 0`, where edge `1` of
`originPlaq4D 4` lies outside `ballLinkPred 4 0 0`).
-/

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

theorem forged2_radius_zero_plaq_local_in_ballLinkPred
    {G : Type} [Group G] {M R : ℕ} [NeZero M] (hr : 0 ≤ R)
    (p : Plaquette4D (cube4 M)) :
    (∀ i : Fin 4, ballLinkPred M R p.1 (plaqEdgeLink4D p i)) ∧
    ∀ (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p :=
  plaq_holonomy_local_in_ballLinkPred (G := G) (M := M) (R := R) hr p

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged2
