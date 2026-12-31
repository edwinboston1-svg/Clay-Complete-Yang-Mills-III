/-
Probe of the module DefectCurvatureSlopeBound4D (the Clay-synthesis page, section 9AC). 2026-11-29.
Rows at SU(2) in the letters of the kernel (su2Slope, su2Curvature). No row proves a bound of the
curvature: each takes it as a hypothesis, as the module does.
-/
import Aperanton.DefectCurvatureSlopeBound4D

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSlopeBound4DProbe

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.DefectCurvatureSlopeBound4D

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- P1: CV1 at SU(2). -/
theorem p1_su2_window {N : ℕ} (hN : 0 < N) {β h M : ℝ} (hh : 0 < h) (hhβ : h < β)
    (hcurv : ∀ b ∈ Icc (β - h) β, su2Curvature b N ≤ M) :
    su2Slope β N ≤ Asu2 β N / h + M * h / 2 :=
  defectSlope_le_of_curvature_window SU2Group su2IsCompactConnectedSimpleLieGroup hN hh hhβ hcurv

/-- P2: CV2 at SU(2). -/
theorem p2_su2_ratio {N : ℕ} (hN : 0 < N) {β K : ℝ} (hK : 0 < K) (hKβ : 2 / K < β)
    (hcurv : ∀ b ∈ Icc (β - 2 / K) β, su2Curvature b N ≤ K ^ 2 / 2 * Asu2 β N) :
    su2Slope β N ≤ K * Asu2 β N :=
  defectSlope_le_ratio_of_curvature SU2Group su2IsCompactConnectedSimpleLieGroup hN hK hKβ hcurv

/-- P3: CV3 at SU(2): the unbounded cold statement of SU(2) from the curvature ratio. -/
theorem p3_su2_unboundedCold {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup M)
    (hcurv : ∀ (k : ℕ) (β : ℝ),
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
      Asu2 β (2 ^ k * M) ≤ 1 / 75 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        su2Curvature b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / 2 * Asu2 β (2 ^ k * M)) :
    UnboundedCold Asu2 :=
  unboundedCold_of_curvature_ratio SU2Group su2IsCompactConnectedSimpleLieGroup hM hc hc₀ hcurv

/-- P4: CV0 at SU(2). -/
theorem p4_su2_dyadic {M : ℕ} (hM : 0 < M) (k : ℕ) :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup M ≤
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) :=
  lastColdOf_le_dyadic SU2Group su2IsCompactConnectedSimpleLieGroup hM k

/-- P5: the numbers of the first window of CV3 at c = 1, k = 0: its length and its ratio. -/
theorem p5_numbers : (2 : ℝ) / (75 * 1 * (0 + 1)) = 2 / 75 ∧
    ((75 : ℝ) * 1 * (0 + 1)) ^ 2 / 2 = 5625 / 2 := by
  constructor <;> norm_num

end Aperanton.DefectCurvatureSlopeBound4DProbe
