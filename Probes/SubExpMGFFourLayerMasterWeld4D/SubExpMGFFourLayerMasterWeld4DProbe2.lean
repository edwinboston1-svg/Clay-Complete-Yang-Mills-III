import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Probe 2 of `Aperanton.SubExpMGFFourLayerMasterWeld4D` (round R7; rows `K5`, `K6`)

- `K5`: `MGFW2a` as it was stated before round R7 (ONE bound `B_raw α` for all levels, the
  canonical exponent), proved from the theorem as it is now, at the bound `fun α _ ↦ B_raw α`
  and at `p_uv := fullChanDim4D`. The statement is the text the library held before that
  round. So rounds R7 and R9 lost nothing.
- `K6`: the hypothesis `hB_sub` at a bound that grows like a power of the inverse spacing.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D

namespace Aperanton.Probes.SubExpMGFFourLayerMasterWeld4D.Probe2

noncomputable section

/-- `K5`: the statement of `MGFW2a` before round R7, from `MGFW2a` and
    `const_le_exp_div_twoLoopSpacing_eventually`. -/
theorem k5_mgfw2a_at_a_level_independent_bound
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf)
    (hr_uv : 0 < r_UV)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (L_weib : FullChannelIdx4D → ℕ)
    (c_amp c_weib B_raw : FullChannelIdx4D → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_raw α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (fullChanDim4D α)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * C_loc α) * (max 1 r_UV⁻¹) ^ (fullChanDim4D α)
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) :=
  mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top β_sc r_max
    hr_zero L_weib fullChanDim4D c_amp c_weib (fun α _ ↦ B_raw α) hc_weib (fun α _ ↦ hB_nn α)
    (fun α _ hc ↦ const_le_exp_div_twoLoopSpacing_eventually hℓ (B_raw α) hc)
    ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc hweib_joint

/-- `K6`: a bound `C α * a_m⁻¹ ^ k α` satisfies the hypothesis `hB_sub` of `MGFW2a`. -/
theorem k6_hB_sub_at_a_power_of_the_inverse_spacing
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (C : FullChannelIdx4D → ℝ) (k : FullChannelIdx4D → ℕ) :
    ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop,
        C α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k α ≤
          Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
  fun α _ hc ↦ const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (C α) (k α) hc

end

end Aperanton.Probes.SubExpMGFFourLayerMasterWeld4D.Probe2
