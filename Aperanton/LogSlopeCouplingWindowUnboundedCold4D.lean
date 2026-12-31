/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectLogSlope4D
import Aperanton.UnboundedColdCouplings4D

/-!
# `(UNB)` from the log-slope contract with a prefactor that may depend on the coupling
  (`Aperanton.LogSlopeCouplingWindowUnboundedCold4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 5
(commit `898c5e3643`), rows `L1` and `L2`. It is the item `U-b` of the claim map's second plan
of 2026-11-26.

## What this file proves

- `L1` (`unboundedCold_of_log_slope`): for a compact connected simple group, two bars
  `a < a' ≤ 1 / 80` with `68 * a' ^ 2 ≤ a` and ONE constant `c > 0`: if on the band
  `0 < A ≤ a'`, at the couplings from the last coupling cold at `a` on, the slope of the swap
  defect at the sides `2 ^ k * M` is at most `c * A * log (1 / A)`, then `(UNB)`. The last cold
  coupling of the side `2 ^ k * M` grows by a fixed positive gain at each doubling
  (`lastColdOf_dyadic_ge_of_log_slope`), and it is itself a cold coupling.
- `L2` (`unboundedCold_of_compact_bounded_log_slopes`): the same with a prefactor `C β` in the
  place of `c`, where `C` is only bounded above on every interval `[0, B]`. If `(UNB)` failed,
  every cold coupling would lie under one bound; on the band the box is cold at `1 / 80`, so
  every coupling of the band lies under that bound and `L1` applies with one constant.

## What this file does not prove

The slope bound `hslope` is a hypothesis of both theorems. It is not proved for Wilson's measure
at any coupling above the strong-coupling window, with or without a constant that depends on the
coupling. `L2` removes one demand from it (uniformity in the coupling as it tends to infinity)
and no other: the bound is still asked at every side `2 ^ k * M`, with a prefactor that does not
grow with `k`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.LogSlopeCouplingWindowUnboundedCold4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold

noncomputable section

/-- **`L1` (`unboundedCold_of_log_slope`).** The log-slope contract between two bars, with one
    constant, gives `(UNB)`. -/
theorem unboundedCold_of_log_slope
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
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hg : 0 < (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) :=
    log_slope_gain_pos ha haa (lt_of_le_of_lt ha' (by norm_num)) hc
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((B - lastColdAt G L a M) / ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))))
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hgrow := lastColdOf_dyadic_ge_of_log_slope G L hM ha haa.le ha' h68 hc hslope k
  have hk' : B - lastColdAt G L a M <
      (k : ℝ) * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))) :=
    (div_lt_iff₀ hg).mp hk
  refine ⟨lastColdOf G L (2 ^ k * M), by linarith, 2 ^ k * M, hNk, lastColdOf_mem G L hNk⟩

/-- **`L2` (`unboundedCold_of_compact_bounded_log_slopes`).** The log-slope contract with a
    prefactor `C β` that is only bounded above on every interval `[0, B]` gives `(UNB)`. -/
theorem unboundedCold_of_compact_bounded_log_slopes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 0 ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc 0 B, C β ≤ c_B)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  by_contra hnot
  have hnot' := hnot
  unfold UnboundedCold at hnot'
  push Not at hnot'
  obtain ⟨B₀, hB₀⟩ := hnot'
  have ha80 : a ≤ 1 / 80 := haa.le.trans ha'
  obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd (max B₀ 0) (le_max_right B₀ 0)
  refine hnot (unboundedCold_of_log_slope G L hM ha haa ha' h68 hc_pos
    fun k β hlast hpos hband ↦ ?_)
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hβ_nn : 0 ≤ β := (lastColdAt_pos G L ha ha80 hNk).le.trans hlast
  have hβ_le : β ≤ max B₀ 0 := by
    by_contra hgt
    have hB₀_β : B₀ ≤ β := (le_max_left B₀ 0).trans (not_le.mp hgt).le
    have hwarm := hB₀ β hB₀_β (2 ^ k * M) hNk
    linarith
  have hC_le : C β ≤ c_B := hc_le β ⟨hβ_nn, hβ_le⟩
  have hA_le_one : swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :=
    Real.log_nonneg ((one_le_div hpos).mpr hA_le_one)
  have hprod_nn : 0 ≤ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
      Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :=
    mul_nonneg hpos.le hlog_nn
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M)
      ≤ C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :=
        hslope k β hlast hpos hband
    _ = C β * (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) := mul_assoc _ _ _
    _ ≤ c_B * (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :=
        mul_le_mul_of_nonneg_right hC_le hprod_nn
    _ = c_B * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :=
        (mul_assoc _ _ _).symm

end

end Aperanton.LogSlopeCouplingWindowUnboundedCold4D
