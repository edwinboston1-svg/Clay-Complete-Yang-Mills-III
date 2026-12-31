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
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.RescaledScheduleGroundedBridge4D

noncomputable section

/-- **K1:** At `Z = 0`, `rescaledCubeField` vanishes identically, and for general `Z` its `latVar` scales by `Z ^ 2`. -/
theorem k1_rescaled_zero_and_variance_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (Z β a : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    rescaledCubeField C 0 β (cube4 L) x U = 0 ∧
      latVar C.wilsonPlaq β (cube4 L) a (rescaledCubeField C Z β (cube4 L))
          R hR t₀ ht₀ f hf_bdd hf_pos =
        Z ^ 2 * latVar C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos := by
  refine ⟨?_, (carrier_cube_rescaled_laws_and_variance C Z β a L R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.2⟩
  unfold rescaledCubeField aff
  ring

/-- **K2:** At `c_R = 1` and `a_lat m = 1 / 2`, `canonicalCubeScale 1 a_lat m = 16` and `(Z_m)^2 * (3 * a_m^8) = 3`. -/
theorem k2_canonicalCubeScale_half :
    canonicalCubeScale 1 (fun _ ↦ (1 / 2 : ℝ)) 0 = 16 ∧
      (canonicalCubeScale 1 (fun _ ↦ (1 / 2 : ℝ)) 0) ^ 2 * (3 * (1 / 2 : ℝ) ^ 8) = 3 := by
  constructor
  · unfold canonicalCubeScale; norm_num
  · have h := (canonicalCubeScale_pos_and_scaling_algebra
      (c_R := 1) one_pos (a_lat := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)).2.1 3 0
    norm_num at h ⊢
    exact h

/-- **K3:** On `E8CompactGroup`, `simple_rescaled_cube_meshContraction_lastCold` yields `MeshContraction` with zero `latVar` input. -/
theorem k3_e8_rescaled_meshContraction_lastCold (Z_lat : ℕ → ℝ) :
    ∃ K₀ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₀ m ≤ k m) →
      ∀ (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ),
        (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN 1 m)) →
        (∀ m : ℕ, a_lat m = 1 / (rungN 1 m : ℝ)) →
        MeshContraction
          (rescaledCubeFam e8IsCompactConnectedSimpleLieGroup.carrier N_lat a_lat
            (lastColdScheduleOf E8CompactGroup e8IsCompactConnectedSimpleLieGroup 1) Z_lat)
          (Real.log (20 / 17) / 1) 1 :=
  simple_rescaled_cube_meshContraction_lastCold e8IsCompactConnectedSimpleLieGroup Nat.one_pos one_pos Z_lat

/-- **K4:** 1-point Schwinger pairing of `rescaledCubeField` on `oneOffDiag` equals `0` at every rung. -/
theorem k4_rescaled_onePoint_zero
    (Z β a : ℝ) (L : ℕ) [NeZero L]
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latticeSchwinger e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 L) a
      (rescaledCubeField e8IsCompactConnectedSimpleLieGroup.carrier Z β (cube4 L)) 1
      (oneOffDiag R hR f hf_bdd).1 = 0 :=
  (carrier_cube_rescaled_laws_and_variance e8IsCompactConnectedSimpleLieGroup.carrier
    Z β a L R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.1

/-- **K5:** Along `β_lat m = m + 1`, the 0-loop mirage scale `(β_m * a_m^{-4})^2 * a_m^8` diverges to `+∞`. -/
theorem k5_zeroLoop_mirage_diverges {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) :
    Tendsto (fun m : ℕ ↦
      (((m : ℝ) + 1) * (a_lat m)⁻¹ ^ 4) ^ 2 * (1 * (a_lat m) ^ 8)) atTop atTop := by
  have hβ : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact ((canonicalCubeScale_pos_and_scaling_algebra (c_R := 1) one_pos ha_pos).2.2
    one_pos hβ).1

/-- Exact statement of `Forged2` (`C₀ = -1` lower bound on `rescaled_limit_variance_floor`). -/
def Forged2BentStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (_hv₀ : 0 < v₀)
    (_hv_forged : ∀ᶠ m : ℕ in atTop,
      (-1 : ℝ) ≤ (Z_lat m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    {ν : ℕ → ℕ} (_hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (_hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (rescaledCubeField C (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        n F.1) atTop (𝓝 (S n F))),
    0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2

/-- **K6 (`k6_forged2_bent_statement_is_false`):**
    Kernel proof that `Forged2BentStatement` is genuinely FALSE (refuted at `Z_lat = 0`, `f = 0`). -/
theorem k6_forged2_bent_statement_is_false : ¬ Forged2BentStatement := by
  intro hforged
  let C := e8IsCompactConnectedSimpleLieGroup.carrier
  have hf_bdd : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → euclidNormSq4 v ≤ (1 : ℝ) ^ 2 :=
    fun _ hv ↦ False.elim (hv rfl)
  have hf_pos : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → (1 / 2 : ℝ) ≤ v 0 :=
    fun _ hv ↦ False.elim (hv rfl)
  have hv_forged : ∀ᶠ m : ℕ in atTop,
      (-1 : ℝ) ≤ ((fun _ : ℕ ↦ (0 : ℝ)) m) ^ 2 *
        latVar C.wilsonPlaq 1 (cube4 2) 1 (plaqCubeCellField C.wilsonPlaq)
          1 one_pos (1 / 2) (by norm_num) 0 hf_bdd hf_pos :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  let S := rescaledCubeFam C (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0
  have hpos := hforged E8CompactGroup C (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    1 one_pos (1 / 2) (by norm_num) 0 hf_bdd hf_pos (v₀ := 1) one_pos hv_forged
    strictMono_id S (fun _ _ ↦ tendsto_const_nhds)
  have hzero := (carrier_cube_rescaled_laws_and_variance C 0 1 1 2
    1 one_pos (1 / 2) (by norm_num) 0 hf_bdd hf_pos).2.2.2.2.2.2.2
  rw [zero_pow (by decide), zero_mul] at hzero
  change latVar C.wilsonPlaq 1 (cube4 2) 1 (rescaledCubeField C 0 1 (cube4 2))
      1 one_pos (1 / 2) (by norm_num) 0 hf_bdd hf_pos = 0 at hzero
  unfold latVar at hzero
  change 0 < (latticeSchwinger C.wilsonPlaq 1 (cube4 2) 1 (rescaledCubeField C 0 1 (cube4 2)) 2
        (reflPairOffDiag 1 one_pos (1 / 2) (by norm_num) 0 hf_bdd hf_pos).1).re -
      ‖latticeSchwinger C.wilsonPlaq 1 (cube4 2) 1 (rescaledCubeField C 0 1 (cube4 2)) 1
        (oneOffDiag 1 one_pos 0 hf_bdd).1‖ ^ 2 at hpos
  linarith

end

#print axioms k1_rescaled_zero_and_variance_sq
#print axioms k2_canonicalCubeScale_half
#print axioms k3_e8_rescaled_meshContraction_lastCold
#print axioms k4_rescaled_onePoint_zero
#print axioms k5_zeroLoop_mirage_diverges
#print axioms k6_forged2_bent_statement_is_false
