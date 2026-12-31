/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Forged Control 2 for `Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`

**Bent hypothesis:** Replaces `hnot : ¬ UnboundedCold ...` with `hunb : UnboundedCold ...` in
`sharp_critical_coupling_of_not_unboundedCold`.
**Countermodel:** In `logProfile_rate` (`UnboundedCold`), `lastColdOf` diverges to `+∞`, so no
finite `β_crit` can satisfy `∀ β ≥ β_crit, ∀ N > 0, 1 / 80 < swapDefect4D ... β N`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged2

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

theorem forged2_critical_coupling_under_unboundedCold
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hunb_bad : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    ∃ β_crit : ℝ,
      lastColdOf G L M < β_crit ∧
      StrictMono (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) ∧
      Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop (𝓝 β_crit) ∧
      (∀ (β : ℝ), β_crit ≤ β → ∀ (N : ℕ), 0 < N →
        (1 / 80 : ℝ) < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
      (∀ (β : ℝ), β < β_crit → ∃ b : ℝ, β < b ∧ b < β_crit ∧
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ 1 / 700) ∧
      (∃ c : ℕ → ℝ,
        Tendsto c atTop (𝓝 β_crit) ∧
        (∀ k : ℕ, lastColdOf G L (2 ^ k * M) ≤ c k ∧ c k < β_crit ∧
          swapDefect4D G L.carrier.wilsonPlaq (c k) (2 ^ k * M) ≤ 1 / 75 ∧
          0 < defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ∧
        (∀ m : ℕ, ∑ k ∈ Finset.range m,
          1 / (2400 * defectSlope L.carrier.wilsonPlaq (c k) (2 ^ k * M)) ≤
            β_crit - lastColdOf G L M)) :=
  @sharp_critical_coupling_of_not_unboundedCold.{0} G instG instTop instTG instComp instT2 instSC
    instMeas instBor L M hM hunb_bad

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged2
