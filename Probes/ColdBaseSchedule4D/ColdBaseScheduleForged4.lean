import Aperanton.ColdBaseSchedule4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.UnboundedCold Aperanton.VerticalCurvatureConstruct
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.SliceGapEveryVolume Aperanton.Peristrophe
open Aperanton.ColdBaseSchedule4D

-- Forged 4 (written 2026-12-01; on SU(2) since 2026-12-02): the HYPOTHESIS (UNB) of CS1 is bent
-- and handed to the module's own row. Cold boxes are assumed only at couplings up to a bound
-- `B₀`; CS1 asks them at couplings that are not bounded. The unbent copy is K-C4 of
-- `ColdBaseScheduleProbe2` (the same statement and the same call with (UNB)).
theorem forged_g_c4 {B₀ : ℝ}
    (hUb : ∀ B : ℝ, B ≤ B₀ → ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε) :
    ∃ (nb r : ℕ → ℕ) (N_lat : ℕ → ℕ) (hNe : ∀ m : ℕ, NeZero (N_lat m)) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, 0 < nb m) ∧
      (∀ m : ℕ, m < r m) ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      (∀ m : ℕ, (nb m : ℝ) * a_lat m = ℓ) ∧
      (∀ m : ℕ, 0 < a_lat m) ∧
      (∀ m : ℕ, (m : ℝ) + 1 < β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < @latVar SU2Group _ _ _ _ _ _ _ _
        su2GaugeCarrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField su2GaugeCarrier.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) :=
  @unboundedCold_cold_base_schedule SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 su2GaugeCarrier hUb ℓ hℓ x R t₀ hR ht₀ hbdd hpos hre htight
