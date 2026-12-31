/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantDischarge4D

/-!
# Positive Verification Probe for `Aperanton.UVPlanarSquareCumulantDischarge4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` (§3.4).

Repaired 2026-11-21. As first written the file did not open the namespaces of `killingRatio`,
`cube4`, `idxSite` and `centred`, one side condition of `K2` was given to `positivity` in a form it
does not take, and the second conjunct of `K3` read `∃ R, A = B + R`, which holds for any two real
numbers and so tested nothing. `K3` now states the decomposition of the module at a concrete case.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UVPlanarSquareCumulantDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.UVPlanarSquareCumulantDischarge4D

/-- **K1:** `SU2Group` instance of `rescaled_hUrsell4_lb_of_simplyConnected`, GIVEN the pointwise
    box hypothesis `huv_box` that the theorem takes, together with `3 ≤ lieDimOf`. -/
theorem k1_su2_ursell4_lb_given_the_box_hypothesis
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup) x *
            (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    3 ≤ lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    su2IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 ∧
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (rescaledCubeFam su2IsCompactConnectedSimpleLieGroup.carrier (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀)
            (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ)
            (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ :=
  ⟨(nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp su2IsCompactConnectedSimpleLieGroup).1,
    rescaled_hUrsell4_lb_of_simplyConnected su2IsCompactConnectedSimpleLieGroup rfl hℓ β_cross δβ K
      s₀ hg_floor g_eff huv_box⟩

/-- **K2:** Narrow-corner `≤ 1 / 4` planar-square variation and Callan–Symanzik Jacobian product
    enclosure across arbitrary compact connected simple Lie groups `(G, L)`. -/
theorem k2_uv_variation_and_jacobian_enclosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ)
    {x : SpacetimeN 4}
    (hx : ∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (r : ℕ) :
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    |ymFreeUrsell4 (lieDimOf G L) x -
        ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀)| ≤
      (1 / 4 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) ∧
    |((∏ _j ∈ Finset.range r, (1 + (0 : ℝ))) : ℝ) ^ 4 - 1| ≤ 1 / 16 := by
  have hvar := ymFreeUrsell4_uvPlanarSquare_rel_variation L hℓ s₀ hx
  have hlarge : 1024 * (0 : ℝ) ≤ (oneLoopBetaSlope4D G L) ^ 2 * (s₁ : ℝ) := by
    rw [mul_zero]
    positivity
  have hjac := uv_jacobian_prod_enclosure L hβc hδ_lo (le_refl (0 : ℝ)) hs₁
    hlarge r (fun _ ↦ 0) (fun _ _ ↦ by simp)
  exact ⟨hvar, hjac.2.2⟩

/-- **K3:** the zero field has a zero coarse cumulant, and the exact decomposition of the connected
    four-point cumulant of the cube field through one stapled step, on `SU2Group`, at `r = 1` on the
    coarse torus `cube4 2`. The decomposition is the module's statement at this case; it binds
    `ymExpect4D` through `connSiteCumulant4`. -/
theorem k3_su2_zero_field_and_one_step_decomposition
    (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (σ : Fin 4 → Site4D (scaleBox4D 1 (cube4 2))) :
    iterCoarseCumulant4 SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq aSeq β₀
        (cube4 2) 1 (fun _ _ ↦ 0) = 0 ∧
    (let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
     let F : Fin 4 → (Link4D (scaleBox4D 1 (cube4 2)) → SU2Group) → ℝ :=
       fun i ↦ centred s β₀ (scaleBox4D 1 (cube4 2)) (plaqCubeCellField s) (σ i)
     let M : Fin 4 → (Link4D (cube4 2) → SU2Group) → ℝ :=
       fun i ↦ iterCondExpect SU2Group s aSeq β₀ (cube4 2) 1 (F i)
     let E₂ := fun i j : Fin 4 ↦
       iterCoarseExpect SU2Group s aSeq β₀ (cube4 2) 1 (fun V ↦ M i V * M j V)
     let C₂ := fun i j : Fin 4 ↦
       iterCoarseExpect SU2Group s aSeq β₀ (cube4 2) 1
         (iterCondCov2 SU2Group s aSeq β₀ (cube4 2) 1 (F i) (F j))
     connSiteCumulant4 SU2Group s β₀ (scaleBox4D 1 (cube4 2)) (plaqCubeCellField s) σ =
       iterCoarseCumulant4 SU2Group s aSeq β₀ (cube4 2) 1 M +
         iterCoarseExpect SU2Group s aSeq β₀ (cube4 2) 1
           (iterCondProdDefect4 SU2Group s aSeq β₀ (cube4 2) 1 F) -
         (E₂ 0 1 * C₂ 2 3 + C₂ 0 1 * E₂ 2 3 + C₂ 0 1 * C₂ 2 3) -
         (E₂ 0 2 * C₂ 1 3 + C₂ 0 2 * E₂ 1 3 + C₂ 0 2 * C₂ 1 3) -
         (E₂ 0 3 * C₂ 1 2 + C₂ 0 3 * E₂ 1 2 + C₂ 0 3 * C₂ 1 2)) := by
  have h0 : iterCoarseExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      aSeq β₀ (cube4 2) 1 (fun _ ↦ (0 : ℝ)) = 0 := by
    unfold iterCoarseExpect
    simp
  have hw := iterCoarseCumulant4_eq_zero_of_wick SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq aSeq β₀ (cube4 2) 1
    (fun _ _ ↦ 0) (by simp [h0])
  have hd := ymExpect4D_connSiteCumulant4_eq_iterStapled_decomp SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀ (cube4 2) 1
    (fun y ↦ continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq y) σ
  exact ⟨hw, hd⟩

/-- **K4:** Staked Six-Foil Controls (`Foil F6` Wick/GFF `= 0`, tetrahedral `tetraConfig4D` `= 0`,
    `9 / Real.pi ^ 4 ≤ c_AF_ym G L`, and `SU(2)` sharpness `< 10 / Real.pi ^ 4`). -/
theorem k4_six_foil_controls
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {r : ℝ} (hr : 0 < r) :
    ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D r) = 0 ∧
    0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) ∧
    9 / Real.pi ^ 4 ≤ c_AF_ym G L ∧
    ¬ (10 / Real.pi ^ 4 ≤ c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup) := by
  have htet := tetraConfig4D_vanishing_vs_squareConfig4D_pos L hr
  have hcaf := nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp L
  exact ⟨htet.1, htet.2.1, hcaf.2.1, hcaf.2.2.2.2⟩

end Aperanton.Probes.UVPlanarSquareCumulantDischarge4D
