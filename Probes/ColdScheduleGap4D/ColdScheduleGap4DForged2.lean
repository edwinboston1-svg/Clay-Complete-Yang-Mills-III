/-
  ColdScheduleGap4DForged2.lean -- FORGERY G-2 of 63 of the slope page: CG6 called with a carrier
  `C` in the place of the simple group `L`.  It must fail to elaborate by a type mismatch at the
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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_2 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {M : ℕ} (hM : 0 < M) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (k : ℕ → ℕ) (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
      (Real.log (20 / 17) / ℓ) ℓ :=
  simple_cube_meshContraction_lastCold C hM N_lat a_lat R hR t₀ ht₀ f hf_bdd hf_pos hV k hk_top
    hNlat hℓ ha hdecay
