import Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

/-! Control 3 of `SubExpMGFCoverCorrelatorScheduleWeld4D`:
the couplings offered as non-negative and not positive. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

noncomputable section

example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hbad : ∀ m : ℕ, 0 ≤ twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₁ K (ν₀ k) : ℝ) * twoLoopSpacing ℓ_conf M₁ (ν₀ k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
            (twoLoopSpacing ℓ_conf M₁ (ν₀ k)) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₁ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν' k)
      let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D renorm μ
      StrictMono ν' ∧
      (∀ k : ℕ, 0 < N'_lat k) ∧
      (∀ k : ℕ, Even (N'_lat k)) ∧
      (∀ k : ℕ, 0 < a'_lat k) ∧
      Tendsto a'_lat atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
      (∀ k : ℕ, 0 < β'_lat k) ∧
      Tendsto β'_lat atTop atTop ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ᶠ k : ℕ in atTop,
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
                y| ≤ M_shell n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F_s) = S_mix n αs F_s) ∧
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F_s = F_s.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F_s.1 x‖) :=
  layer3B_multichannel_subseq_along_schedule L F_faith hℓ hbad hβ_top K hK_top hν₀ S hconv_G renorm
    M_shell hM_shell

end
