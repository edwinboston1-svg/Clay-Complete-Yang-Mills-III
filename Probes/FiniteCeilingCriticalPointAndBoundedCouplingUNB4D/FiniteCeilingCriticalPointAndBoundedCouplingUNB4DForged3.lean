/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Forged Control 3 for `Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`

**Bent hypothesis:** Replaces `swapDefect4D ... ≤ 1 / 75` with `swapDefect4D ... ≤ 1 / 80` in
`unboundedCold_of_continuous_envelope_linear_slopes`.
**Countermodel:** `analyticControl` (`UnboundedColdCouplings4D`) has `SoftLaws` and fails
`UnboundedCold`; on `{β ≥ lastCold | A β N ≤ 1 / 80}`, only the single endpoint `β = lastCold`
exists when `A` is strictly increasing, where a bounded slope does not prevent arbitrary steepening
on `(1 / 80, 1 / 75]`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

theorem forged3_envelope_slope_only_at_bar_eighty
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {F_env : ℝ → ℝ} (hF : Continuous F_env)
    (hslope_bad : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ F_env β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  @unboundedCold_of_continuous_envelope_linear_slopes.{0} G instG instTop instTG instComp instT2
    instSC instMeas instBor L M hM F_env hF hslope_bad

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged3
