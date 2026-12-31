/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Known-Answer Verification Suite (`K1`–`K4`) for `Aperanton.QuotientCoverAndUVEquiv4D`

1. `K1` (`k1_su2_carrierRange_pushforward_exact`):
   Concrete `SU(2)` (`su2IsCompactConnectedSimpleLieGroup`) benchmark verifying `CQ1` across
   `wilsonPartition4D`, `plaqCubeCellField`, `plaqDualPseudoscalarField`, `plaqStressTensorField`,
   `latticeCurvQuadRaw`, `displacedPlaqCombo`, `closedLoopPolyCombo`, `rescaledCubeField`,
   `rescaledCubeFam`, `ursellCumulant4`, and `MeshContraction`.
2. `K2` (`k2_telegraph_perturbed_meshContraction_transfer`):
   Perturbs the exact massive telegraph Schwinger family `teleS Δ hΔ.le` by a decaying sequence
   `1 / (k + 1)` and verifies that `meshContraction_of_asymptotic_schwinger_diff` transfers both
   pointwise convergence and `MeshContraction` at the exact rate `Δ` and mesh `δ`, recovering
   `OSHasMassGap (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) Δ`.
3. `K3` (`k3_central_cover_bianchi_and_subbox_lift`):
   Verifies `cube3BianchiProd_eq_one` on `SU2Group` and instantiates `CQ2`
   (`exists_finite_ker_small_field_neighborhoods` + `cq2_cube_subBox_small_plaquette_lift`) on
   `carrierOnto L` for any `(G, L)` on any proper sub-box `[0, M)⁴` inside `cube4 N` (`M < N`).
4. `K4` (`k4_spin4k_dirac_and_sun_faithful_lieDim_equality`):
   Concrete `CP-9` benchmark verifying `CQ3` (`faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange`)
   both on `Spin4kGroup k` (`2 ≤ k`) with its reducible Dirac carrier `spin4kDiracFaithfulCarrier`
   (where no irreducible faithful representation exists) and on `SUNGroup N` (`2 ≤ N`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCoverAndUVEquiv4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.QuotientCoverAndUVEquiv4D

/-- **K1 (`k1_su2_carrierRange_pushforward_exact`):**
    Concrete `SU(2)` verification of exact `carrierOnto` equality across partition function,
    all six local/loop curvature channels, `rescaledCubeFam`, `ursellCumulant4`, and
    `MeshContraction`. -/
theorem k1_su2_carrierRange_pushforward_exact
    (β : ℝ) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D) (Δ δ : ℝ)
    (x : Site4D (cube4 2)) (U : Link4D (cube4 2) → SU2Group)
    (w : DisplacedPlaqMonomial4D) (wmix : List (ℝ × DisplacedPlaqMonomial4D))
    (lp : ClosedLoopPoly4D) (lmix : List (ℝ × ClosedLoopPoly4D)) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    wilsonPartition4D SU2Group L2.carrier.wilsonPlaq β (cube4 2) =
      wilsonPartition4D (carrierRange L2) (carrierRangeGaugeCarrier L2).wilsonPlaq β (cube4 2) ∧
    plaqCubeCellField (carrierRangeGaugeCarrier L2).wilsonPlaq x (fun e ↦ carrierOnto L2 (U e)) =
      plaqCubeCellField L2.carrier.wilsonPlaq x U ∧
    plaqDualPseudoscalarField (carrierRangeGaugeCarrier L2).wilsonPlaq x
        (fun e ↦ carrierOnto L2 (U e)) =
      plaqDualPseudoscalarField L2.carrier.wilsonPlaq x U ∧
    plaqStressTensorField (carrierRangeGaugeCarrier L2).wilsonPlaq 0 1 x
        (fun e ↦ carrierOnto L2 (U e)) =
      plaqStressTensorField L2.carrier.wilsonPlaq 0 1 x U ∧
    latticeCurvQuadRaw (carrierRangeRep L2) 0 1 2 3 x (fun e ↦ carrierOnto L2 (U e)) =
      latticeCurvQuadRaw L2.carrier.rep 0 1 2 3 x U ∧
    displacedPlaqCombo (carrierRangeGaugeCarrier L2).wilsonPlaq w wmix x
        (fun e ↦ carrierOnto L2 (U e)) =
      displacedPlaqCombo L2.carrier.wilsonPlaq w wmix x U ∧
    closedLoopPolyCombo (carrierRangeRep L2) lp lmix x (fun e ↦ carrierOnto L2 (U e)) =
      closedLoopPolyCombo L2.carrier.rep lp lmix x U ∧
    rescaledCubeFam L2.carrier N_lat a_lat β_lat Z_lat =
      rescaledCubeFam (carrierRangeGaugeCarrier L2) N_lat a_lat β_lat Z_lat ∧
    ursellCumulant4 (rescaledCubeFam L2.carrier N_lat a_lat β_lat Z_lat m) T =
      ursellCumulant4
        (rescaledCubeFam (carrierRangeGaugeCarrier L2) N_lat a_lat β_lat Z_lat m) T ∧
    (MeshContraction (rescaledCubeFam L2.carrier N_lat a_lat β_lat Z_lat) Δ δ ↔
      MeshContraction
        (rescaledCubeFam (carrierRangeGaugeCarrier L2) N_lat a_lat β_lat Z_lat) Δ δ) := by
  intro L2
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  exact ⟨wilsonPartition4D_eq_carrierRangeGaugeCarrier L2 β (cube4 2),
    plaqCubeCellField_carrierOnto L2 x U,
    plaqDualPseudoscalarField_carrierOnto L2 x U,
    plaqStressTensorField_carrierOnto L2 0 1 x U,
    latticeCurvQuadRaw_carrierOnto L2 0 1 2 3 x U,
    displacedPlaqCombo_carrierOnto L2 w wmix x U,
    closedLoopPolyCombo_carrierOnto L2 lp lmix x U,
    rescaledCubeFam_eq_carrierRange L2 N_lat a_lat β_lat Z_lat,
    ursellCumulant4_rescaledCubeFam_eq_carrierRange L2 N_lat a_lat β_lat Z_lat m T,
    meshContraction_rescaledCubeFam_iff_carrierRange L2 N_lat a_lat β_lat Z_lat Δ δ⟩

/-- **K2 (`k2_telegraph_perturbed_meshContraction_transfer`):**
    Perturbing `teleS Δ hΔ.le` by `((1 / (k + 1 : ℝ)) : ℂ) • teleS Δ hΔ.le` preserves both
    pointwise convergence and `MeshContraction` via `meshContraction_of_asymptotic_schwinger_diff`,
    recovering `OSHasMassGap` at the exact rate `Δ`. -/
theorem k2_telegraph_perturbed_meshContraction_transfer
    (Δ : ℝ) (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    let Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
      fun k n ↦ teleS Δ hΔ.le n + (((1 / ((k : ℝ) + 1)) : ℂ)) • teleS Δ hΔ.le n
    MeshContraction Sk₂ Δ δ ∧
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) Δ := by
  intro Sk₂
  let Sk₁ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun _ ↦ teleS Δ hΔ.le
  have hdiff : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 0) := by
    intro n F
    have hinv : Tendsto (fun k : ℕ ↦ (((1 / ((k : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun _ ↦ rfl
    have hm := (hinv.mul (tendsto_const_nhds (x := teleS Δ hΔ.le n F))).neg
    rw [zero_mul, neg_zero] at hm
    exact hm.congr fun k ↦ by
      simp only [Sk₁, Sk₂, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add]
      ring
  have hmesh₁ : MeshContraction Sk₁ Δ δ := by
    refine meshContraction_of_exact (fun x {t} ht ↦ Filter.Eventually.of_forall fun _ ↦ ?_) hδ.le
    have h := tele_contraction_eq Δ hΔ.le x ht
    have hv := tele_variance_eq Δ hΔ.le x
    have hnn : 0 ≤ Aperanton.OffDiagOSDatum.form (teleS Δ hΔ.le) x x -
        (Aperanton.OffDiagOSDatum.form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2 := by
      rw [hv]
      exact sq_nonneg _
    dsimp [Sk₁]
    rw [h, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), mul_comm]
  have htr := meshContraction_of_asymptotic_schwinger_diff hdiff
    (S := teleS Δ hΔ.le) (fun _ _ ↦ tendsto_const_nhds)
  have hmesh₂ : MeshContraction Sk₂ Δ δ := htr.2 hmesh₁
  exact ⟨hmesh₂, offDiag_hasMassGap_of_meshContraction (tele_osHyp Δ hΔ.le) htr.1 hΔ hδ hmesh₂⟩

/-- **K3 (`k3_central_cover_bianchi_and_subbox_lift`):**
    Verifies the 4D non-abelian 3-cube Bianchi identity on `SU2Group` and instantiates `CQ2`
    on `carrierOnto L : G →* carrierRange L` for any `(G, L)` and any proper sub-box `M < N`. -/
theorem k3_central_cover_bianchi_and_subbox_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M N : ℕ} [NeZero N] (hMN : M < N)
    (U_su2 : Link4D (cube4 N) → SU2Group) (x₀ : Site4D (cube4 N)) :
    cube3BianchiProd U_su2 x₀ 0 1 2 = 1 ∧
    ∃ (V₁ : Set G), IsOpen V₁ ∧ (1 : G) ∈ V₁ ∧ IsOpen (carrierOnto L '' V₁) ∧
      ∀ U : Link4D (cube4 N) → carrierRange L,
        (∀ (y : BoxSite (fun _ : Fin 4 ↦ M)) (μ ν : Fin 4),
          (y μ).val < M → (y ν).val < M →
          orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν ∈ carrierOnto L '' V₁) →
        ∃ U_lift : Link4D (cube4 N) → G,
          (∀ e : Link4D (cube4 N), carrierOnto L (U_lift e) = U e) ∧
          ∀ (y : Fin 4 → Fin M) (μ ν : Fin 4),
            orientedPlaqHolonomy4D U_lift
              (fun κ ↦ x₀ κ + ((y κ).val : ZMod (cube4 N κ))) μ ν ∈ V₁ := by
  refine ⟨cube3BianchiProd_eq_one U_su2 x₀ 0 1 2, ?_⟩
  obtain ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    _, _, _, hprod6, hV₆_ker, _, hπV₁_open, _, _, hloc_1, hloc_props⟩ :=
    exists_finite_ker_small_field_neighborhoods (carrierOnto L)
      (continuous_carrierOnto L) (surjective_carrierOnto L) (finite_ker_carrierOnto L)
  have hker1 : ∀ z ∈ (carrierOnto L).ker, z ∈ V₆ → z = 1 :=
    fun z hzK hzV ↦ Set.mem_singleton_iff.mp (hV₆_ker ▸ ⟨hzV, hzK⟩)
  refine ⟨V₁, hV₁_open, h1V₁, hπV₁_open, fun U hsmall ↦ ?_⟩
  obtain ⟨U_lift, hπ, hbox⟩ := cq2_cube_subBox_small_plaquette_lift
    (carrierOnto L) (surjective_carrierOnto L) (ker_carrierOnto_le_center L)
    h1V₁ hV₁_symm hV₁_conj hprod6 hker1 hloc_1
    (fun u hu ↦ (hloc_props u hu).2.2.1) hMN x₀ U hsmall
  exact ⟨U_lift, hπ, fun y μ ν ↦ (hbox y μ ν).1⟩

/-- **K4 (`k4_spin4k_dirac_and_sun_faithful_lieDim_equality`):**
    Concrete `CP-9` benchmark verifying `CQ3`
    (`faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange`) both on `Spin4kGroup k` (`2 ≤ k`) with
    its reducible Dirac carrier `spin4kDiracFaithfulCarrier k hk` and on `SUNGroup N` (`2 ≤ N`). -/
theorem k4_spin4k_dirac_and_sun_faithful_lieDim_equality
    (k : ℕ) (hk : 2 ≤ k) (N : ℕ) (hN : 2 ≤ N) :
    Module.finrank ℝ (spin4kDiracFaithfulCarrier k hk).lieAlg =
      Module.finrank ℝ (lieTangent (carrierRange (spin4kIsCompactConnectedSimpleLieGroup k hk))
        (isClosed_carrierRange (spin4kIsCompactConnectedSimpleLieGroup k hk))) ∧
    3 ≤ Module.finrank ℝ (spin4kDiracFaithfulCarrier k hk).lieAlg ∧
    Module.finrank ℝ (sunFaithfulGaugeCarrier N hN).lieAlg =
      Module.finrank ℝ (lieTangent (carrierRange (sunIsCompactConnectedSimpleLieGroup N hN))
        (isClosed_carrierRange (sunIsCompactConnectedSimpleLieGroup N hN))) := by
  have heq_spin := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange
    (spin4kIsCompactConnectedSimpleLieGroup k hk) (spin4kDiracFaithfulCarrier k hk)
  have heq_sun := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
  exact ⟨heq_spin, (spin4kDiracFaithfulCarrier k hk).hLie_dim, heq_sun⟩

end Aperanton.QuotientCoverAndUVEquiv4DProbe
