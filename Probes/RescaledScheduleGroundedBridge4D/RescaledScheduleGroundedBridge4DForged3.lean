import Aperanton.RescaledScheduleGroundedBridge4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.ColdScheduleGap4D Aperanton.CubeFieldWindow4D
open Aperanton.LatticeChainForm4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LatticeGroup4D
open Aperanton.RescaledScheduleGroundedBridge4D

noncomputable section

-- Forged3 (variance-floor sign forgery on `rescaled_limit_variance_floor`):
-- Weakens `0 < v₀` to `0 ≤ v₀` while claiming strict positivity `0 < Re S_2 - ‖S_1‖^2`
-- (genuinely false at `v₀ = 0`, `Z_lat = 0`).
theorem forged3_rescaled_variance_floor_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀_forged : 0 ≤ v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (rescaledCubeField C (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        n F.1) atTop (𝓝 (S n F))) :
    0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 :=
  (rescaled_limit_variance_floor C N_lat a_lat β_lat Z_lat R hR t₀ ht₀ f hf_bdd hf_pos
    hv₀_forged hv_floor hν S hconv).2.2

end
