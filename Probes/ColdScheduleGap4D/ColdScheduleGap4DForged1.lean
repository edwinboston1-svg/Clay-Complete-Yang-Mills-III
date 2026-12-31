/-
  ColdScheduleGap4DForged1.lean -- FORGERY G-1 of 63 of the slope page: CG1 called with `0 < V m`
  in the place of the floor `c m ≤ V m`.  It must fail to elaborate by a type mismatch at the
  forged call.
-/
import Aperanton.ColdScheduleGap4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh
open Aperanton.CubeMeshContraction4D Aperanton.ColdScheduleGap4D

theorem forged_1 {ρ V c : ℕ → ℝ} (hρ0 : ∀ m : ℕ, 0 ≤ ρ m) (hc : ∀ m : ℕ, 0 < c m)
    (hc1 : ∀ m : ℕ, c m ≤ 1) (hVpos : ∀ m : ℕ, 0 < V m)
    (hρ : ∀ m : ℕ, ρ m ≤ c m ^ m / ((m : ℝ) + 1)) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ ρ m * (V m)⁻¹ ^ p) atTop (𝓝 0) :=
  decay_of_floor hρ0 hc hc1 hVpos hρ p
