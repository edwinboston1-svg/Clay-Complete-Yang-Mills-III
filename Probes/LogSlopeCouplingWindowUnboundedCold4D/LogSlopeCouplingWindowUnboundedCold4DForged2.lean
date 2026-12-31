/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogSlopeCouplingWindowUnboundedCold4D

/-!
# Forged control 2: `L2` with the two bars in the wrong order

`unboundedCold_of_compact_bounded_log_slopes` asks `a < a'`. Here `a' ≤ a`: no band.
-/
set_option autoImplicit false

namespace Aperanton.LogSlopeCouplingWindowUnboundedCold4DForged2

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.LogSlopeCouplingWindowUnboundedCold4D

noncomputable section

theorem forged2_unb_from_an_empty_band
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' : ℝ}
    (ha : 0 < a) (haa_bad : a' ≤ a) (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 0 ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc 0 B, C β ≤ c_B)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_bounded_log_slopes G L (a := a) (a' := a') hM ha haa_bad ha' h68
    (C := C) hC_bdd hslope

end

end Aperanton.LogSlopeCouplingWindowUnboundedCold4DForged2
