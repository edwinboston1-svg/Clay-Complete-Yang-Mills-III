import Aperanton.ColdBaseSchedule4D

/-!
  ColdBaseScheduleProbe2.lean (written 2026-12-01).

  A second positive text for `ColdBaseSchedule4D`. The two controls of the landing each LEAVE
  OUT a hypothesis (another argument is handed in its place), which every row refuses. This
  text holds CS1 kept whole for every carrier (K-C3) and, at `SU(2)`, the unbent copy K-C4 of a
  control that BENDS the hypothesis (UNB) of CS1 (`ColdBaseScheduleForged4`; K-C4 added
  2026-12-02). The unbent copy of the other new control (`ColdBaseScheduleForged3`, a base at
  `1 / 79`) is `k_c_module` of the landing's probe.

  Nothing here proves (UNB): CS1 takes it as a hypothesis.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.UnboundedCold Aperanton.VerticalCurvatureConstruct
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.SliceGapEveryVolume Aperanton.Peristrophe
open Aperanton.ColdBaseSchedule4D

namespace Aperanton.ColdBaseScheduleProbe2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **K-C3:** CS1 kept whole for every carrier, with (UNB) as its hypothesis. -/
theorem k_c3_schedule_from_unb {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)) {ℓ : ℝ} (hℓ : 0 < ℓ)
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
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < @latVar G _ _ _ _ _ _ _ _
        C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) :=
  unboundedCold_cold_base_schedule C hU hℓ x hR ht₀ hbdd hpos hre htight

/-- **K-C4:** CS1 at `SU(2)` with its carrier `su2GaugeCarrier`, (UNB) as its hypothesis: the
unbent copy of `ColdBaseScheduleForged4` (the same statement and the same call). -/
theorem k_c4_schedule_from_unb_su2
    (hU : UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)) {ℓ : ℝ} (hℓ : 0 < ℓ)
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
    2 su2GaugeCarrier hU ℓ hℓ x R t₀ hR ht₀ hbdd hpos hre htight

end Aperanton.ColdBaseScheduleProbe2

#print axioms Aperanton.ColdBaseScheduleProbe2.k_c3_schedule_from_unb
#print axioms Aperanton.ColdBaseScheduleProbe2.k_c4_schedule_from_unb_su2
#print axioms Aperanton.ColdBaseSchedule4D.dyad_rate_of_cold_base
#print axioms Aperanton.ColdBaseSchedule4D.rate_of_base_shift
#print axioms Aperanton.ColdBaseSchedule4D.exp_neg_gap_mul
#print axioms Aperanton.ColdBaseSchedule4D.unboundedCold_cold_base_schedule
