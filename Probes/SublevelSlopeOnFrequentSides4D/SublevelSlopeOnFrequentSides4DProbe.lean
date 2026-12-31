/-
Probe of the module SublevelSlopeOnFrequentSides4D (the Clay-synthesis page, section 9AP). 2026-11-30.
Rows at SU(2) in the letters of the kernel. No row proves a bound of the slope: each takes it as a
hypothesis, as the module does.
-/
import Aperanton.SublevelSlopeOnFrequentSides4D

set_option autoImplicit false

namespace Aperanton.SublevelSlopeOnFrequentSides4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

local notation "Ssu2" =>
  defectSlope su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

local notation "Lsu2" => lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup

/-- P1: FS5 at SU(2), the form on infinitely many sides. -/
theorem p1_su2_frequently {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k : ℕ in atTop, ∀ β : ℝ, Lsu2 (2 ^ k * M) ≤ β →
      Asu2 β (2 ^ k * M) ≤ 1 / 75 → Ssu2 β (2 ^ k * M) ≤ c) :
    UnboundedCold Asu2 :=
  unboundedCold_of_slope_frequently SU2Group su2IsCompactConnectedSimpleLieGroup hM hc hfreq

/-- P2: FS5 at SU(2), the series form. -/
theorem p2_su2_series {M : ℕ} (hM : 0 < M) (J : Set ℕ) (K : ℕ → ℝ) (hK : ∀ k ∈ J, 0 < K k)
    (hslope : ∀ k ∈ J, ∀ β : ℝ, Lsu2 (2 ^ k * M) ≤ β →
      Asu2 β (2 ^ k * M) ≤ 1 / 75 → Ssu2 β (2 ^ k * M) ≤ K k)
    (hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
      atTop atTop) :
    UnboundedCold Asu2 :=
  unboundedCold_of_slopes_on SU2Group su2IsCompactConnectedSimpleLieGroup hM J K hK hslope hdiv

/-- P3: FS6 at SU(2): without (UNB) the slope is above every constant at every large side. -/
theorem p3_su2_other_way {M : ℕ} (hM : 0 < M) (hnot : ¬ UnboundedCold Asu2) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ β : ℝ, Lsu2 (2 ^ k * M) ≤ β ∧
      Asu2 β (2 ^ k * M) ≤ 1 / 75 ∧ c < Ssu2 β (2 ^ k * M) :=
  eventually_slope_gt_of_not_unboundedCold SU2Group su2IsCompactConnectedSimpleLieGroup hM hnot hc

/-- P4: FS1 at SU(2). -/
theorem p4_su2_double {N : ℕ} (hN : 0 < N) : Lsu2 N ≤ Lsu2 (2 * N) :=
  lastColdOf_le_double SU2Group su2IsCompactConnectedSimpleLieGroup hN

/-- P5: one constant at EVERY side is a case of the form on infinitely many sides. -/
theorem p5_su2_all_sides {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hall : ∀ (k : ℕ) (β : ℝ), Lsu2 (2 ^ k * M) ≤ β →
      Asu2 β (2 ^ k * M) ≤ 1 / 75 → Ssu2 β (2 ^ k * M) ≤ c) :
    UnboundedCold Asu2 :=
  p1_su2_frequently hM hc (Frequently.of_forall hall)

end Aperanton.SublevelSlopeOnFrequentSides4DProbe
