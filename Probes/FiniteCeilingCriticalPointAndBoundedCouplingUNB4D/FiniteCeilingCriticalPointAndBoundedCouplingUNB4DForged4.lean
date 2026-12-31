/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Forged Control 4 for `Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`

**Bent hypothesis:** Replaces `((k : ℝ) + 1)` with `((2 ^ k * M : ℕ) : ℝ) ^ 4` (`192 * N ^ 4`
volume-scaling slope bound, whose reciprocal series converges!) in
`unboundedCold_of_continuous_envelope_linear_slopes`.
**Countermodel:** By `SwapDefectSlope4D`, `|defectSlope| ≤ 192 * N ^ 4` holds unconditionally even
for `analyticControl` (`abs_analyticControl_sub_le_192`), which fails `UnboundedCold`!

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

theorem forged4_envelope_with_summable_fourth_power_side
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {F_env : ℝ → ℝ} (hF : Continuous F_env)
    (hslope_vol : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        F_env β * (((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  @unboundedCold_of_continuous_envelope_linear_slopes.{0} G instG instTop instTG instComp instT2
    instSC instMeas instBor L M hM F_env hF hslope_vol

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged4
