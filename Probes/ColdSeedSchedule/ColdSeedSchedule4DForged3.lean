/-
  ColdSeedSchedule4DForged3.lean -- FORGERY G-3 of 65 of the slope page: on a schedule above the
  last cold couplings of the seeds, the SEED box cold at the rung's coupling, proved by the
  statement on the base.  It must fail to elaborate by a type mismatch at the forged call.  (The
  forged statement is false: `seed_hot_of_simple` is its negation.)
-/
import Aperanton.ColdSeedSchedule4D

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
open Aperanton.CubeMeshContraction4D Aperanton.ColdScheduleGap4D Aperanton.ColdSeedSchedule4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_3 (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {nb : ℕ → ℕ} {β_lat : ℕ → ℝ}
    (hgt : ∀ m : ℕ, Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m < β_lat m)
    (hcold : ∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) (m : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (rungN M m) ≤ 1 / 80 :=
  hcold m
