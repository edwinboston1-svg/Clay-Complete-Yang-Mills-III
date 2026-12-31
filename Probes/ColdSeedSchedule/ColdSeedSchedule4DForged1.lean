/-
  ColdSeedSchedule4DForged1.lean -- FORGERY G-1 of 65 of the slope page: SS2 called with the
  doublings one short, `m + ⌈(R + 2t₀)/ℓ⌉₊ + 3 ≤ r m`.  It must fail to elaborate by a type
  mismatch at the forged call.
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

theorem forged_1 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β₀ : ℕ → ℝ) {N₀ : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hcold₀ : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β₀ m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    {κ r nb : ℕ → ℕ} (hr3 : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 3 ≤ r m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ m + 1) * N₀ m)
    (hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m))
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, β₀ m < β_lat m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos :=
  cold_seed_schedule C β₀ hN₀ hcold₀ hℓ x hR ht₀ hbdd hpos hre htight hr3 hnb hbig N_lat hNlat ha
