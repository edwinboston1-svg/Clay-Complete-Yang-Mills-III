import Aperanton.RescaledScheduleGroundedBridge4D

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.OffDiagGapMesh
open Aperanton.RescaledScheduleGroundedBridge4D

noncomputable section

-- Forged1 (anti-island cold-bar forgery on `swapDefect4D`):
-- Weakens `swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80` to `≤ 1 / 10`
-- (genuinely false above the quadratic reflection-positivity threshold `1 / 68`).
theorem forged1_rescaled_meshContraction_warm_bar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (Z_lat : ℕ → ℝ)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold_forged : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 10)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0)) :
    MeshContraction (rescaledCubeFam C N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ) δ :=
  rescaled_cube_meshContraction_of_cold C N_lat a_lat ha_pos ha_zero hIR β_lat hβ Z_lat
    k N₀ hN₀ hNlat hcold_forged hℓ hmesh hdecay

end
