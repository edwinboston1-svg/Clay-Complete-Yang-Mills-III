/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogSlopeCouplingWindowUnboundedCold4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.LogSlopeCouplingWindowUnboundedCold4D`

- `K1`: `L1` at the bars `a = 1 / 6000`, `a' = 1 / 700`, the side `M = 1` and the constant `1`.
- `K2`: known answer: `L2` with a constant prefactor is `L1`'s statement.
- `K3`: `L2` with the prefactor `Real.exp` (unbounded on the half line, bounded on `[0, B]`).
- `K4`: `L2` with the prefactor `β ^ 2 + 1`.
-/

set_option autoImplicit false

namespace Aperanton.LogSlopeCouplingWindowUnboundedCold4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.LogSlopeCouplingWindowUnboundedCold4D

noncomputable section

/-- `K1`: `L1` at explicit bars. -/
theorem probe_k1_l1_explicit_bars
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L (1 / 6000) (2 ^ k * 1) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * 1) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * 1) ≤ 1 / 700 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * 1) ≤
        1 * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * 1) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * 1))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_log_slope G L (M := 1) one_pos (a := 1 / 6000) (a' := 1 / 700) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos hslope

/-- `K2`: with a constant prefactor, `L2` has `L1`'s hypotheses and conclusion. -/
theorem probe_k2_l2_constant_prefactor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' c : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_bounded_log_slopes G L hM ha haa ha' h68 (C := fun _ ↦ c)
    (fun _ _ ↦ ⟨c, hc, fun _ _ ↦ le_rfl⟩) hslope

/-- `K3`: the prefactor `Real.exp`. -/
theorem probe_k3_l2_exponential_prefactor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        Real.exp β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_bounded_log_slopes G L hM ha haa ha' h68 (C := Real.exp)
    (fun B _ ↦ ⟨Real.exp B, Real.exp_pos B, fun _ hβ ↦ Real.exp_le_exp.mpr hβ.2⟩) hslope

/-- `K4`: the prefactor `β ^ 2 + 1`. -/
theorem probe_k4_l2_quadratic_prefactor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        (β ^ 2 + 1) * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_bounded_log_slopes G L hM ha haa ha' h68 (C := fun β ↦ β ^ 2 + 1)
    (fun B _ ↦ ⟨B ^ 2 + 1, by positivity, fun β hβ ↦ by
      have h := pow_le_pow_left₀ hβ.1 hβ.2 2
      linarith⟩) hslope

end

end Aperanton.LogSlopeCouplingWindowUnboundedCold4DProbe
