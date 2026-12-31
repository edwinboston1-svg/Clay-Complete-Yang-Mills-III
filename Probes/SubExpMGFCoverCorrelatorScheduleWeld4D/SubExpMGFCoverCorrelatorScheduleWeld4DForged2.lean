import Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

/-! Control 2 of `SubExpMGFCoverCorrelatorScheduleWeld4D`:
the couplings offered as convergent to `1` and not divergent. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.ContinuumRungBridge4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4 (reflAxis reflAxis_perm)
open Aperanton.ClaySpecFieldAlgebra4D (timeVec)
open Aperanton.ClaySpecLatticeVariance4D (aff cont_aff cov_aff readsCell_aff fieldMean)
open Aperanton.OffDiagL1 (mem_shellS)
open Aperanton.L1Translates (trS)
open Aperanton.OSRealTime (osVacuumC osSemigroupC OSHilbertC)
open Aperanton.MellinGap (eucl)
open Aperanton.OffDiagGapMesh (osHasMassGap_of_mesh)
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

noncomputable section

example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hbad : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop (𝓝 1))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₀ K (ν k) : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun i ↦ latticeChannelObs4D L.carrier R_aux
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)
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
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
        (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_lat k x U) ∧
      (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k (x + v) (shiftConfig v U) = φ'_lat k x U) ∧
      Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
        (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
        φ'_lat k x U = φ'_lat k x V) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_lat k x)) ∧
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_lat k) n F_s.1)
          atTop (𝓝 (S n F_s))) ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier R_aux N'_lat φ'_lat renorm' (αs i) k) F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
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
  exists_cantor_mixed_limit_along_schedule_subseq L R_aux hℓ hβ_pos hbad K hK_top hν S hconv_G
    renorm M_shell hM_shell

end
