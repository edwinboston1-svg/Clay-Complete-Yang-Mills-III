/-
  ColdScheduleGap4DForged4.lean -- FORGERY G-4 of 63.4 of the slope page: CG8 called with cold
  boxes known only at couplings up to a bound, in the place of (UNB).  It must fail to elaborate
  by a type mismatch at the forged call.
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

theorem forged_4 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {B₀ : ℝ}
    (hUb : ∀ B : ℝ, B ≤ B₀ → ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε) :
    ∃ (nb r N_lat : ℕ → ℕ) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      (∀ m : ℕ, 0 < nb m) ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ x.1 hbdd hpos) ∧
        ((∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ r m) *
            (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ x.1 hbdd hpos)⁻¹ ^ p) atTop (𝓝 0)) →
          MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos)
            (Real.log (20 / 17) / ℓ) ℓ) :=
  unboundedCold_cube_meshContraction C hUb hℓ x hR ht₀ hbdd hpos hre htight
