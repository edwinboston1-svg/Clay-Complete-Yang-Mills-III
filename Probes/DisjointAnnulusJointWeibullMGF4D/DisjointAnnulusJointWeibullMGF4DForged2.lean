/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DisjointAnnulusJointWeibullMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged control 2: `DAJW2b` with the conditional bound REVERSED

`ymExpect4D_disjoint_balls_measurable_bdd_prod_le` asks `ballCondExpect … (Φ i) W ≤ M_mgf` at
every exterior configuration. Here the conditional expectation is only bounded BELOW by `1`: a
bent hypothesis on Wilson's conditional measure.

(The control found beside the module dropped the argument `hdisj`; it is kept as found under
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/s06/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.DisjointAnnulusJointWeibullMGF4DForged2

open Aperanton Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCompositeOperatorLocalization4D

theorem forged2_reversed_conditional_bound (β : ℝ) (σ : Fin 2 → Site4D (cube4 8))
    (hdisj : ∀ i j : Fin 2, i ≠ j → 1 + 1 < torusInfDist 8 (σ i) (σ j))
    (Φ : Fin 2 → (Link4D (cube4 8) → SU2Group) → ℝ)
    (hm : ∀ i, Measurable (Φ i)) (hnn : ∀ i U, 0 ≤ Φ i U)
    (hb : ∀ i U, Φ i U ≤ 2)
    (hloc : ∀ i U₁ U₂,
      (∀ e, ballLinkPred 8 1 (σ i) e → U₁ e = U₂ e) → Φ i U₁ = Φ i U₂)
    (hc_bad : ∀ i W, 1 ≤ ballCondExpect SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 1 (σ i) (Φ i) W) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
      (fun U ↦ ∏ i : Fin 2, Φ i U) ≤ (1 : ℝ) ^ 2 :=
  (ymExpect4D_disjoint_balls_measurable_bdd_prod_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β σ (fun _ ↦ 1) hdisj
    Φ hm hnn (fun _ ↦ 2) hb hloc (M_mgf := 1) zero_le_one hc_bad).2

end Aperanton.DisjointAnnulusJointWeibullMGF4DForged2
