/-
  Known answers of the module SparseWilsonCubeCorrelators4D.
  KA1: the slope of the schedule of a faithful carrier is positive, and the cost of the sparse
       event along the diagonal sequence is summable for every p > 0.
  KA2: at no insertion (n = 0) the scaled cost is the cost: Z ^ 0 * cost = cost.
  KA3: the floor of the four-point function of the cube field gives the floor of its sparse form
       (one direction of cube_floor_iff).
  KA4: the floor of the sparse form gives the floor of the four-point function (the other
       direction).
  KA5: the error of the moments of every order is not negative.
-/
import Aperanton.SparseWilsonCubeCorrelators4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecCellReflection4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.SparseWilsonCubeCorrelators4D

namespace Aperanton.SparseWilsonCubeCorrelatorsProbe

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- KA1. -/
theorem ka1 (M : ℕ) (ε : ℝ) {p : ℝ} (hp : 0 < p) :
    0 < slope F ∧ Summable (cost F M ε p) :=
  ⟨slope_pos F, cost_summable F M ε hp⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- KA2. -/
theorem ka2 (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (m : ℕ) :
    cost F M ε p m =
      (1 * ((2 * (M : ℝ)) ^ 4 * 486 ^ cutoff F ε p)) *
        Real.exp ((m : ℝ) * (4 * ((0 : ℕ) : ℝ) * Real.log 2 - 2 * rate p)) := by
  have h := scaled_cost F ℓ M ε p 0 m
  simpa using h

/-- KA3. -/
theorem ka3 (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ m, -faithfulOneLoopSlope F ≤ δ m)
    (h : CubeFieldFourPointFloorHyp F ℓ M (fun m ↦ m) (faithfulTwoLoopBetaSchedule F b δ)) :
    testFloor (fun m x ↦ sparseFour F ℓ M ε p (faithfulTwoLoopBetaSchedule F b δ m) m
      (fun i ↦ idxSite (box M m) (cellIdx (twoLoopSpacing ℓ M m) 4 x i))) :=
  (cube_floor_iff F ℓ M hε hp hb hδ).mp h

/-- KA4. -/
theorem ka4 (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ m, -faithfulOneLoopSlope F ≤ δ m)
    (h : testFloor (fun m x ↦ sparseFour F ℓ M ε p (faithfulTwoLoopBetaSchedule F b δ m) m
      (fun i ↦ idxSite (box M m) (cellIdx (twoLoopSpacing ℓ M m) 4 x i)))) :
    CubeFieldFourPointFloorHyp F ℓ M (fun m ↦ m) (faithfulTwoLoopBetaSchedule F b δ) :=
  (cube_floor_iff F ℓ M hε hp hb hδ).mpr h

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- KA5. -/
theorem ka5 (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (n m : ℕ) : 0 ≤ sourceError F ℓ M ε p n m :=
  sourceError_nonneg F ℓ M ε p n m

end Aperanton.SparseWilsonCubeCorrelatorsProbe

#print axioms Aperanton.SparseWilsonCubeCorrelatorsProbe.ka1
#print axioms Aperanton.SparseWilsonCubeCorrelatorsProbe.ka2
#print axioms Aperanton.SparseWilsonCubeCorrelatorsProbe.ka3
#print axioms Aperanton.SparseWilsonCubeCorrelatorsProbe.ka4
#print axioms Aperanton.SparseWilsonCubeCorrelatorsProbe.ka5
