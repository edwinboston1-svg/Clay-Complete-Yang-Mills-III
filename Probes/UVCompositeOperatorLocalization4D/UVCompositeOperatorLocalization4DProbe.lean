/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.PathHomotopyUniversalCover4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVCompositeOperatorLocalization4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §3.2 and
§6.1.
-/

set_option autoImplicit false

namespace Aperanton.UVCompositeOperatorLocalization4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.GaugeInvCompositeOpRG4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantStapledHessianWeld4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.PathHomotopyUniversalCover4D
open Aperanton.BalabanMultiscaleDescent4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D

/-- `K1`: `SU2Group` thick-annulus Markov identity and single-origin moment bound on `ymExpect4D`
    at symbolic `{M R k : ℕ} [NeZero M]`. -/
theorem k1_su2_thick_annulus_markov_and_origin_bound
    {M R k : ℕ} [NeZero M] (hk : 1 ≤ k) (hR : 1 ≤ R) (β : ℝ)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j)) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let ψ := plaqCubeCellField s
    ymExpect4D SU2Group s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) ψ (σ i) U) =
      ymExpect4D SU2Group s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, annulusCondCentred SU2Group s β M R ψ (σ i) U) ∧
    |ymExpect4D SU2Group s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) ψ (σ i) U)| ≤
      ymExpect4D SU2Group s β (cube4 M)
        (fun U ↦ |annulusCondCentred SU2Group s β M R ψ 0 U| ^ k) := by
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  refine ⟨ymExpect4D_centred_prod_eq_annulusCondCentred_prod SU2Group hs β hR hR σ hsep
      (fun _ ↦ plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
      (fun _ z ↦ continuous_plaqCubeCellField hs z)
      (fun _ z U₁ U₂ h ↦ plaqCubeCellField_local _ z U₁ U₂ h),
    abs_ymExpect4D_centred_prod_le_annulus_moment SU2Group hs β hk hR hR σ hsep
      (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
      (fun z ↦ continuous_plaqCubeCellField hs z)
      (fun x v U ↦ plaqCubeCellField_shift _ x v U)
      (fun z U₁ U₂ h ↦ plaqCubeCellField_local _ z U₁ U₂ h)⟩

private lemma quadFormMat_one_fin2 (v : Fin 2 → ℝ) :
    quadFormMat (1 : Matrix (Fin 2) (Fin 2) ℝ) v = (v 0) ^ 2 + (v 1) ^ 2 := by
  unfold quadFormMat
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]
  ring

/-- `K2`: Concrete `2 × 2` identity-matrix Hanson–Wright bound `(≤ 48^k * k!)` for centered
    `|(v 0)^2 - 1|^k` on `Fin 2 → ℝ`. -/
theorem k2_diag2_hanson_wright_centred_moment_bound (k : ℕ) :
    (∫ v : Fin 2 → ℝ,
        |(v 0) ^ 2 - 1| ^ k *
          Real.exp (-(1 / 2 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2))) /
        multidimGaussZ (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (48 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ℓ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hQ : Q.IsHermitian := Matrix.isHermitian_one
  have hcoerc : ∀ v : Fin 2 → ℝ, 1 * (∑ i : Fin 2, (v i) ^ 2) ≤ quadFormMat Q v := fun v ↦ by
    rw [one_mul, Fin.sum_univ_two, quadFormMat_one_fin2]
  have hS : (∑ m : Fin 1, quadFormMat Q⁻¹ (ℓ m)) = 1 := by
    rw [Fin.sum_univ_one]
    change quadFormMat (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (![1, 0]) = 1
    rw [inv_one, quadFormMat_one_fin2]
    norm_num
  have hμ : |(1 : ℝ)| ≤ ∑ m : Fin 1, quadFormMat Q⁻¹ (ℓ m) := by
    rw [hS, abs_one]
  have hhw := gaussian_multidim_quadSum_centred_moment_linear_factorial Q hQ one_pos hcoerc ℓ hμ k
  have h48 : 48 * (∑ m : Fin 1, quadFormMat Q⁻¹ (ℓ m)) = 48 := by rw [hS, mul_one]
  rw [h48] at hhw
  have hint_eq : (fun v : Fin 2 → ℝ ↦
        |(v 0) ^ 2 - 1| ^ k * Real.exp (-(1 / 2 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2))) =
      fun v : Fin 2 → ℝ ↦
        |(∑ m : Fin 1, (dotProduct (ℓ m) v) ^ 2) - 1| ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
    funext v
    have hdp : (∑ m : Fin 1, (dotProduct (ℓ m) v) ^ 2) = (v 0) ^ 2 := by
      rw [Fin.sum_univ_one]
      unfold dotProduct ℓ
      rw [Fin.sum_univ_two]
      simp
    rw [hdp, quadFormMat_one_fin2]
  rwa [hint_eq]

/-- `K3`: `SU2Group` `localized_composite_op_dim4_pushforward` on `Nc = cube4 M`,
    `Nf = cube4 (2 * M)`. -/
theorem k3_su2_composite_op_dim4_pushforward
    {M : ℕ} [NeZero M] [NeZero (2 * M)] (Z a β : ℝ)
    (x : Site4D (cube4 (2 * M))) (v : Site4D (cube4 M)) (V : Link4D (cube4 M) → SU2Group) :
    let L := su2IsCompactConnectedSimpleLieGroup
    ymExpect4D SU2Group L.carrier.wilsonPlaq β (cube4 (2 * M))
        (rescaledCubeField L.carrier Z β (cube4 (2 * M)) x) = 0 ∧
    lieDerivedSubmodule L = lieTangent (carrierRange L) (isClosed_carrierRange L) ∧
    condFluctExpect SU2Group (Nf := cube4 (2 * M)) (Nc := cube4 M) L.carrier.wilsonPlaq a β
        (rescaledCubeField L.carrier Z β (cube4 (2 * M))
          (x + dblSite4D (Nf := cube4 (2 * M)) v))
        (shiftConfig v V) =
      condFluctExpect SU2Group (Nf := cube4 (2 * M)) (Nc := cube4 M) L.carrier.wilsonPlaq a β
        (rescaledCubeField L.carrier Z β (cube4 (2 * M)) x) V := by
  have hp := localized_composite_op_dim4_pushforward su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 M) (Nf := cube4 (2 * M)) Z a β x v V
  exact ⟨hp.1.1, hp.2.1.1, (hp.2.2.2.1 fun _ ↦ rfl).1⟩

/-- `K4`: `SU2Group` (`pi1Order = 1`), `E8CompactGroup` (`pi1Order = 1`), and topological
    `[SimplyConnectedSpace (UnivCover su2IsCompactConnectedSimpleLieGroup)]` instantiations of
    `rescaled_hoffB_linear_factorial_of_simplyConnected`, `rescaled_hoffB_of_simplyConnected`, and
    `faithful_rescaled_hoffB_linear_factorial_of_simplyConnected`. -/
theorem k4_su2_e8_and_univCover_hoffB
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    {d_cov : ℕ}
    (F_cov : FaithfulGaugeCarrier (UnivCover su2IsCompactConnectedSimpleLieGroup) d_cov)
    (hann_su2 : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio su2IsCompactConnectedSimpleLieGroup * C_ann) ^ k *
              (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hann_e8 : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D E8CompactGroup e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred E8CompactGroup
              e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio e8IsCompactConnectedSimpleLieGroup * C_ann) ^ k *
              (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hann_cov : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D (UnivCover su2IsCompactConnectedSimpleLieGroup) F_cov.wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred (UnivCover su2IsCompactConnectedSimpleLieGroup)
              F_cov.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F_cov.wilsonPlaq) 0 U| ^ k) ≤
          (F_cov.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    su2IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 ∧
    e8IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 ∧
    (∀ γ : Path (1 : UnivCover su2IsCompactConnectedSimpleLieGroup) 1,
      Path.Homotopic γ (Path.refl 1)) ∧
    1 ≤ C_lin ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
            (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField e8IsCompactConnectedSimpleLieGroup.carrier
            (canonicalCubeScale (killingRatio e8IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_cov.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_cov
            (canonicalCubeScale F_cov.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have h1 := rescaled_hoffB_linear_factorial_of_simplyConnected su2IsCompactConnectedSimpleLieGroup
    rfl hℓ hC_ann huv_pos huv_le1 hK_top β_lat hann_su2
  have h2 := rescaled_hoffB_of_simplyConnected e8IsCompactConnectedSimpleLieGroup
    rfl hℓ hC_ann huv_pos huv_le1 hK_top β_lat hann_e8
  have h3 := faithful_rescaled_hoffB_linear_factorial_of_simplyConnected F_cov
    hℓ hC_ann huv_pos huv_le1 hK_top β_lat hann_cov
  exact ⟨h1.1, h2.1, h3.1, h1.2.1, h1.2.2, h2.2.2, h3.2.2⟩

/-- `K5`: `SU2Group` foils (`UCOL4a`, `UCOL4b`) and the explicit 7-vertex non-disconnecting
    diagonal bypass path on `(ZMod 4)²` (`UCOL4c`). -/
theorem k5_foils_and_mod4_diagonal_path
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (x₁ : SpacetimeN 1) :
    let L := su2IsCompactConnectedSimpleLieGroup
    (∃ (Λ₁ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℝ) (X₀ : Matrix (Fin 1) (Fin 1) ℂ),
      X₀ᴴ = -X₀ ∧
      (∀ (u : Matrix.unitaryGroup (Fin 1) ℂ) (X : Matrix (Fin 1) (Fin 1) ℂ),
        Λ₁ (u.1 * X * u.1ᴴ) = Λ₁ X) ∧
      Λ₁ X₀ = 1) ∧
    (Tendsto
      (fun m : ℕ ↦
        siteCorr L.carrier.wilsonPlaq
          (twoLoopBetaSchedule SU2Group L (2 * oneLoopBetaSlope4D SU2Group L) (fun _ ↦ 0) m)
          (cube4 (N_lat m)) (twoLoopSpacing 1 1 m)
          (fun y U ↦ canonicalCubeScale 1 (twoLoopSpacing 1 1) m *
            plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁)
      atTop atTop) ∧
    mod4DiagBypassPath 0 = (1, 0) ∧
    mod4DiagBypassPath 6 = (0, 1) ∧
    (∀ i : Fin 7, (mod4DiagBypassPath i).1 ≠ (mod4DiagBypassPath i).2) := by
  have hf1 := foil1_u1_dim2_curvature_vs_simple_dim4_selection su2IsCompactConnectedSimpleLieGroup
  have hf2 := uncentered_and_coincident_hoffB_foils su2IsCompactConnectedSimpleLieGroup N_lat x₁
  have hd := cube4_diag_not_disconnecting_mod4
  exact ⟨hf1.1, hf2.1, hd.1, hd.2.1, hd.2.2.1⟩

/-- `K6`: `rfl` identity of exported constants with their home definitions (`UD1`–`UD2`). -/
theorem k6_home_exports_rfl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    UVCompositeOperatorLocalization4D.faithfulRescaledCubeField F Z β N =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
    UVCompositeOperatorLocalization4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
    UVCompositeOperatorLocalization4D.multidimGaussZ Q =
      Aperanton.DressedBlockedTheory4D.multidimGaussZ Q :=
  ⟨rfl, rfl, rfl⟩

end Aperanton.UVCompositeOperatorLocalization4DProbe

section AxiomChecks
open Aperanton.UVCompositeOperatorLocalization4DProbe

#print axioms k1_su2_thick_annulus_markov_and_origin_bound
#print axioms k2_diag2_hanson_wright_centred_moment_bound
#print axioms k3_su2_composite_op_dim4_pushforward
#print axioms k4_su2_e8_and_univCover_hoffB
#print axioms k5_foils_and_mod4_diagonal_path
#print axioms k6_home_exports_rfl

end AxiomChecks
