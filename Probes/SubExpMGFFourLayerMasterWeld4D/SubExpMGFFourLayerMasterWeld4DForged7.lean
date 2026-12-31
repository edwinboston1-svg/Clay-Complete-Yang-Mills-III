import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Control `Forged7` for `Aperanton.SubExpMGFFourLayerMasterWeld4D`

Round R9; the stake page's 9M.5.

`MGFW2a` (`mcJointWeibull_shell_and_e0prime_of_annulus_mgf`)
with its moment clause `hweib_joint` bent: the annulus-conditioned field is bounded with the
canonical exponent `fullChanDim4D`, while the scale of the field and the shell bound carry the
per-channel exponent `p_uv`.

Where `p_uv` is above the canonical dimension the bent clause is the weaker one (the inverse
radius is at most `1`), and the scale then outgrows it by a power of the inverse spacing.

Lean must refuse `hweib_bad` with one type mismatch.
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

namespace Aperanton.Probes.SubExpMGFFourLayerMasterWeld4D.Forged7

noncomputable section

theorem forged7_mgfw2a_moment_clause_with_the_canonical_exponent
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
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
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
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_bad : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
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
    : True := by
  have _ := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc r_max hr_zero L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
    hψ_shift hψ_bdd hψ_loc hweib_bad
  trivial

end

end Aperanton.Probes.SubExpMGFFourLayerMasterWeld4D.Forged7
