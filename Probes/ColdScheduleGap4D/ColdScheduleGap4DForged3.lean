/-
  ColdScheduleGap4DForged3.lean -- FORGERY G-3 of 63 of the slope page: CG5 called with the
  spacing `a_lat m = 2ℓ / N₀ m` (boxes of physical side `2ℓ`) for the rate `log(20/17)/ℓ`.  It
  must fail to elaborate by a type mismatch at the forged call.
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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_3 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (hβ : ∀ m : ℕ, 0 < β_lat m)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m) (hN₀_top : Tendsto N₀ atTop atTop)
    (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha2 : ∀ m : ℕ, a_lat m = 2 * ℓ / (N₀ m : ℝ))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
      (Real.log (20 / 17) / ℓ) ℓ :=
  cube_meshContraction_boxSchedule C N_lat a_lat β_lat hβ R hR t₀ ht₀ f hf_bdd hf_pos hV k N₀
    hN₀ hN₀_top hk_top hNlat hℓ ha2 hcold hdecay
