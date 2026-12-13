import Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D
import Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
import Aperanton.LatticeLimitTargetCorrelatorRoutes4D

/-!
# The spectral line of the identity cover at one lattice limit of any schedule, for the target on
  the correlators (`Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D`)

Staked before any library text of this file in section 13.23 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`ISL1` to `ISL8`. 2026-12-04.

## What this file proves

The library's second line of bundles at the identity cover ends at the weld `IC-S4b`
(`layer3B_clayComplete_of_identityCover_specSO4Reduced`): it takes the three hypotheses on the
two-loop schedule and builds the target with the lattice-typed clause on asymptotic freedom,
through a builder that is private to its module. Here the builder and the weld are re-cut by a
script on a schedule whose couplings are only positive and divergent, for the target on the
correlators; the private rows of the source that they use are copied word for word.

- `ISL1`
  (`clayCompleteCorrelator_of_rescaledLoop_tensor_system_and_ward_ope`):
  the library's builder with the loop channels rescaled, with `hβ_pos₀`, `hβ_top₀` in the place
  of the three schedule hypotheses and the two-loop matching `hLat_af2` of the site two-point
  functions (at a scale `Λ_YM > 0`, with a model `mdl₂`) in the place of the two-loop law of the
  schedule.
- `ISL2`
  (`clayCompleteCorrelator_of_identityCover_specSO4Reduced_at_latticeLimit`):
  the weld `IC-S4b` on such a schedule: the bundle `Layer3BIdentityCoverSpecSO4ReducedHyp` at
  one lattice limit, with the cold boxes and `m ≤ K m`, gives
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.
- `ISL3` (`specSO4Reduced_of_continuumSO4Master`): the two reductions of the spectral line
  composed at one lattice limit: `Layer3BIdentityCoverContinuumSO4MasterHyp` gives the bundle of
  `ISL2`.
- `ISL4` (`clayCompleteCorrelator_of_identityCover_continuumSO4Master_at_latticeLimit`): the
  form of `ICL3` for the master bundle of the spectral line.
- `ISL5a`, `ISL5b` (definitions), `ISL6`: the master bundle at every lattice limit of a schedule
  (`SpectralLayer3BAtScheduleLimitHyp`, `SpectralLayer3BAtLatticeLimitHyp`), and the target at
  every lattice limit from it (`latticeLimitTarget_of_spectralAtLatticeLimit`).
- `ISL7`, `ISL8`: from `(UNB)`, and from the step and the exit at one side, with the
  far-geometry bundle and the master bundle along the last cold couplings.

## The hypotheses its rows take

`ISL8` takes `StepS` and `ExitX`; along the last cold couplings, for every divergent number of
doublings with `m ≤ K m`: the bundle `SAF4a` and `ISL5b`. The group is simply connected and its
carrier of record is faithful.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D

noncomputable section

/-! ## Section 1. The private rows of the source that the builder and the weld use, word for word -/

private lemma integrable_schwartz_mul_mixedSiteCorr_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (n : ℕ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (g : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦
      g x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume := by
  have hml : AEStronglyMeasurable (fun x : SpacetimeN n ↦
      ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp
      (measurable_latticeMixedSiteCorr s β N a n φs)).aestronglyMeasurable
  exact (g.integrable.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs) hml
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s β N a n φs x)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private def fullLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ) : FullChannelIdx4D → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl p)) => α_loop p
  | .inr (.inr (.inr _)) => 1

private lemma fullLoopRescale_ics_pos {α_loop : ClosedLoopPoly4D → ℝ}
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) :
    ∀ α : FullChannelIdx4D, 0 < fullLoopRescale_ics α_loop α
  | .inl _ => one_pos
  | .inr (.inl _) => one_pos
  | .inr (.inr (.inl p)) => hα_pos p
  | .inr (.inr (.inr _)) => one_pos

private def cprodRescale_ics (α_loop : ClosedLoopPoly4D → ℝ) {n : ℕ}
    (αs : Fin n → FullChannelIdx4D) : ℝ :=
  ∏ i, fullLoopRescale_ics α_loop (αs i)

private lemma cprodRescale_ics_pos {α_loop : ClosedLoopPoly4D → ℝ}
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) {n : ℕ}
    (αs : Fin n → FullChannelIdx4D) :
    0 < cprodRescale_ics α_loop αs :=
  Finset.prod_pos fun i _ ↦ fullLoopRescale_ics_pos hα_pos (αs i)

private lemma cprodRescale_ics_tag (α_loop : ClosedLoopPoly4D → ℝ) {n : ℕ}
    (ts : Fin n → CurvatureChannelTag4D) :
    cprodRescale_ics α_loop (fun i ↦ embedTag4D (ts i)) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ rfl

private def renormLoopRescale_ics (renorm : CurvatureRenormTower4D)
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) :
    CurvatureRenormTower4D :=
  { renorm with
    Z_loopPoly := fun p k ↦ α_loop p * renorm.Z_loopPoly p k
    hZ_loopPoly_pos := fun p k ↦ mul_pos (hα_pos p) (renorm.hZ_loopPoly_pos p k) }

private def schwingerLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • S_mix n αs

private def tubeLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ)
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) (ζ : Fin m → Fin 4 → ℂ) : ℂ :=
  ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * tubeFn m αs ζ

private lemma latticeMixedSiteCorr_const_mul_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (y : SpacetimeN n) :
    latticeMixedSiteCorr s β N a n (fun i x U ↦ c i * φs i x U) y =
      (∏ i : Fin n, c i) * latticeMixedSiteCorr s β N a n φs y := by
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  have hprod : (fun U : Link4D N → G ↦ ∏ i : Fin n,
        c i * φs i (idxSite N (cellIdx a n y i)) U) =
      fun U ↦ (∏ i : Fin n, c i) * ∏ i : Fin n, φs i (idxSite N (cellIdx a n y i)) U :=
    funext fun _ ↦ Finset.prod_mul_distrib
  rw [hprod, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]

private lemma latticeMixedSchwinger_const_mul_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β N a n (fun i x U ↦ c i * φs i x U) F =
      ((∏ i : Fin n, c i : ℝ) : ℂ) * latticeMixedSchwinger s β N a n φs F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [latticeMixedSiteCorr_const_mul_ics, Complex.ofReal_mul]
  ring

private lemma rescaled_schwinger_and_tube_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub β_sub : ℕ → ℝ)
    (φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ)
    (renorm : CurvatureRenormTower4D)
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (a_sub k) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn m αs (wickDiff m x))
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0) :
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (a_sub k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
            (renormLoopRescale_ics renorm α_loop hα_pos) (αs i) k) F_s.1)
        atTop (𝓝 (schwingerLoopRescale_ics α_loop S_mix n αs F_s))) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) *
          schwingerLoopRescale_ics α_loop S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeLoopRescale_ics α_loop tubeFn m αs (wickDiff m x)) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeLoopRescale_ics α_loop tubeFn m αs) (ForwardTubeSet m)) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeLoopRescale_ics α_loop tubeFn m αs)) ∧
    (∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        schwingerLoopRescale_ics α_loop S_mix (m + 1)
          (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0) := by
  have hobs_sc_eq : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (U : Link4D (cube4 (N_sub k)) → G),
      latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
          (renormLoopRescale_ics renorm α_loop hα_pos) α k x U =
        fullLoopRescale_ics α_loop α *
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm α k x U := by
    intro α k x U
    rcases α with t | w | p | p
    · change latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
        (renormLoopRescale_ics renorm α_loop hα_pos) (embedTag4D t) k x U = 1 * _
      rw [one_mul]; cases t <;> rfl
    · change _ = 1 * _; rw [one_mul]; rfl
    · dsimp only [latticeChannelObs4D, renormLoopRescale_ics, fullLoopRescale_ics]
      rw [mul_assoc]
    · change _ = 1 * _; rw [one_mul]; rfl
  refine ⟨fun n αs F_s ↦ ?_, fun m αs F_s hord ↦ ?_, fun m αs ↦ (hHolo m αs).const_mul _,
    fun m αs R hR ↦ ?_, fun m ξ₀ i₀ ν_dir G_s hord ↦ ?_⟩
  · have ht := (hLat_mix n αs F_s).const_mul ((cprodRescale_ics α_loop αs : ℝ) : ℂ)
    simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    refine ht.congr fun k ↦ ?_
    have hfn : (fun i : Fin n ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
          (renormLoopRescale_ics renorm α_loop hα_pos) (αs i) k) =
        fun i x U ↦ fullLoopRescale_ics α_loop (αs i) *
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k x U :=
      funext fun i ↦ funext fun x ↦ funext fun U ↦ hobs_sc_eq (αs i) k x U
    rw [hfn]
    exact (latticeMixedSchwinger_const_mul_ics L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
      (a_sub k) n (fun i ↦ fullLoopRescale_ics α_loop (αs i))
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k) F_s.1).symm
  · simp only [schwingerLoopRescale_ics, tubeLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    have hmul : (fun x : SpacetimeN (m + 1) ↦
          F_s.1 x * (((cprodRescale_ics α_loop αs : ℝ) : ℂ) * tubeFn m αs (wickDiff m x))) =
        fun x ↦ ((cprodRescale_ics α_loop αs : ℝ) : ℂ) *
          (F_s.1 x * tubeFn m αs (wickDiff m x)) :=
      funext fun _ ↦ by ring
    rw [hmul, integral_const_mul, ← hBridge m αs F_s hord]; ring
  · obtain ⟨C, M, p, hC, hB⟩ := hPoly m αs R hR
    have hpos := cprodRescale_ics_pos hα_pos αs
    refine ⟨cprodRescale_ics α_loop αs * C, M, p, mul_nonneg hpos.le hC, fun ζ hζ him ↦ ?_⟩
    dsimp [tubeLoopRescale_ics]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (mul_le_mul_of_nonneg_left (hB ζ hζ him) hpos.le).trans_eq (by ring)
  · let c_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, fullLoopRescale_ics α_loop (ξ₀ j)
    have hcp : ∀ μ : Fin 4,
        cprodRescale_ics α_loop (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir))) =
          c_rest := fun μ ↦ by
      dsimp [cprodRescale_ics, c_rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      change 1 * _ = _; rw [one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [hcp, ← Finset.mul_sum, hEuclid_ward m ξ₀ i₀ ν_dir G_s hord, mul_zero]

private lemma rescaled_wightman_and_gns_ics
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn m αs))
    (hHolo_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeLoopRescale_ics α_loop tubeFn m αs) (ForwardTubeSet m))
    (hPoly_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeLoopRescale_ics α_loop tubeFn m αs))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn hHolo hPoly)) :
    let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
    let W_sc := boundaryDistOfTubeMixed (tubeLoopRescale_ics α_loop tubeFn) hHolo_sc hPoly_sc
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sc n αs F = ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * W_sys n αs F) ∧
    Dense (Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
        Set.range (((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs)) :
      Set (mcSeparableHilbert W_sys hpos_W)) ∧
    (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
      (R : ℝ) (hR : 0 < R)
      (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      ⟪(((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W r αs)
          (schwartzProdOfCpt r R f hR hf),
        (((cprodRescale_ics α_loop βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs)
          (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
        W_sc (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
          (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))) := by
  intro W_sys W_sc
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  have hW_sc_eq : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sc n αs F = ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * W_sys n αs F := by
    intro n αs F
    rcases n with _ | m
    · dsimp [cprodRescale_ics]; rw [Fin.prod_univ_zero, Complex.ofReal_one, one_mul]; rfl
    · have hL := (boundaryDistOfTubeMixed_zero_and_shift (tubeLoopRescale_ics α_loop tubeFn)
        hHolo_sc hPoly_sc).2.1 m αs timeAxisEta timeAxisEta_mem_forwardCone4D F
      have hR := (hbdry.2.1 m αs timeAxisEta timeAxisEta_mem_forwardCone4D F).const_mul
        ((cprodRescale_ics α_loop αs : ℝ) : ℂ)
      refine tendsto_nhds_unique hL (hR.congr fun ε ↦ ?_)
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [tubeLoopRescale_ics]; ring)
  refine ⟨hW_sc_eq, ?_, fun r s αs βs R hR f g hf hg ↦ ?_⟩
  · have hsub : Submodule.span ℂ
          (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
            Set.range (mcGNSState W_sys hpos_W n αs)) ≤
        Submodule.span ℂ
          (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
            Set.range (((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs)) := by
      refine Submodule.span_le.mpr ?_
      rintro v hv
      rcases Set.mem_iUnion.mp hv with ⟨n, hv⟩
      rcases Set.mem_iUnion.mp hv with ⟨αs, hv⟩
      rcases hv with ⟨F, rfl⟩
      have hcne : ((cprodRescale_ics α_loop αs : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (cprodRescale_ics_pos hα_pos αs).ne'
      have heq : mcGNSState W_sys hpos_W n αs F =
          (((cprodRescale_ics α_loop αs : ℝ) : ℂ)⁻¹) •
            ((((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs) F) := by
        rw [_root_.smul_apply, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨αs, ⟨F, rfl⟩⟩⟩
    exact (mcGNSState_dense W_sys hpos_W).mono (SetLike.coe_subset_coe.mpr hsub)
  · simp only [_root_.smul_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      mcGNSState_inner W_sys hpos_W r s αs βs R hR f g hf hg, hW_sc_eq, ← mul_assoc]
    have hcp_app : cprodRescale_ics α_loop (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs) =
        cprodRescale_ics α_loop αs * cprodRescale_ics α_loop βs := by
      dsimp [cprodRescale_ics]; rw [Fin.prod_univ_add]; congr 1
      · simpa only [Fin.append_left, Fin.revPerm_apply] using
          Equiv.prod_comp (Fin.revPerm (n := r)) (fun k : Fin r ↦ fullLoopRescale_ics α_loop (αs k))
      · exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.append_right]
    rw [hcp_app, Complex.ofReal_mul]

private lemma rescaled_ope_bounds_ics
    {E_ope : OPERemainderExponent4D}
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (r_base : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (twoPointRad : ℝ → ℝ)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRad (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    let resc := fullLoopRescale_ics α_loop
    let wilsonC_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ := fun a b K_ord k z ↦
      (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z
    let ampBound_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → ℝ := fun a b K_ord k ↦
      (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k
    let remConst_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ :=
      fun a b K_ord n γs x₀ δ_spec g ↦
        cprodRescale_ics α_loop γs * remConst a b K_ord n γs x₀ δ_spec g
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC_sc a b K_ord k z‖ ≤
        ampBound_sc a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      let cid : Spacetime4 → ℂ :=
        if a = .scalar0pp ∧ b = .scalar0pp then
          fun w ↦ (twoPointRad (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a b
      ‖schwingerLoopRescale_ics α_loop S_mix (n + 2)
          (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix n γs F_spec +
          ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix (n + 1)
              (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
        remConst_sc a b K_ord n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (E_ope.M K_ord)) := by
  intro resc wilsonC_sc ampBound_sc remConst_sc
  refine ⟨fun a b K_ord k z hz0 hz_le ↦ ?_,
    fun a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center hδ hz0 hz_le hρ0 h4ρ
      hρ_pow hfl hfr hgj hgij hFab hFsp hFct ↦ ?_⟩
  · have hrp : 0 < resc (opeBasis a b K_ord k) :=
      fullLoopRescale_ics_pos hα_pos (opeBasis a b K_ord k)
    change ‖(((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le)]
    exact (mul_le_mul_of_nonneg_left (hWilsonC_power_log_bound a b K_ord k z hz0 hz_le)
      (inv_nonneg.mpr hrp.le)).trans_eq
      ((mul_assoc _ _ _).symm.trans (congrArg (fun t ↦ t * _) (mul_assoc _ _ _).symm))
  · intro cid
    have hrem := hOPE_remainder a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
      hδ hz0 hz_le hρ0 h4ρ hρ_pow hfl hfr hgj hgij hFab hFsp hFct
    have hcp2 : cprodRescale_ics α_loop (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) =
        cprodRescale_ics α_loop γs := by
      dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      change 1 * (1 * _) = _; rw [one_mul, one_mul]
    have hcp1 : ∀ k : Fin K_ord,
        (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
          ((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) =
          ((cprodRescale_ics α_loop γs : ℝ) : ℂ) := fun k ↦ by
      dsimp [cprodRescale_ics, resc]
      rw [Fin.prod_univ_succ, Fin.cons_zero, Complex.ofReal_mul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (fullLoopRescale_ics_pos hα_pos _).ne',
        Complex.ofReal_one, one_mul]
      simp_rw [Fin.cons_succ]
    have hdiff_eq :
        schwingerLoopRescale_ics α_loop S_mix (n + 2)
          (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix n γs F_spec +
          ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix (n + 1)
              (Fin.cons (opeBasis a b K_ord k) γs) F_center) =
        ((cprodRescale_ics α_loop γs : ℝ) : ℂ) *
          (S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
            (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
                S_mix n γs F_spec +
              ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) := by
      simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul, wilsonC_sc]
      rw [hcp2]
      have hsum : (∑ k : Fin K_ord,
            ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) =
          ((cprodRescale_ics α_loop γs : ℝ) : ℂ) * ∑ k : Fin K_ord, wilsonC a b K_ord k z *
            (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)
            = ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
                ((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ)) *
              (wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center) := by ring
          _ = _ := by rw [hcp1 k]
      rw [hsum]; ring
    have hcpos := cprodRescale_ics_pos hα_pos γs
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    dsimp [remConst_sc]
    exact (mul_le_mul_of_nonneg_left hrem hcpos.le).trans_eq (by ring)

/-! ## Section 2 (`ISL1`). The builder on any schedule, for the target on the correlators -/

set_option maxHeartbeats 400000 in
-- This one construction takes 211,673 heartbeats (counted with `#count_heartbeats` on 2026-12-04),
-- over the default 200,000: it is the builder of the library (750 lines, at the default budget)
-- with the correlator clause of asymptotic freedom and the operator-product clause at a constant.
/-- **`ISL1`.** The library's builder with the loop channels rescaled, on a schedule whose
    couplings are positive and divergent, with the two-loop matching of the site two-point
    functions; it ends at the Clay-complete target on the correlators. -/
theorem clayCompleteCorrelator_of_rescaledLoop_tensor_system_and_ward_ope
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos₀ : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top₀ : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₀ K (ν k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₀ K (ν k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
        (twoLoopBetaSchedule G L β_cross δβ (ν k))
        (cube4 (twoLoopTorusSide M₀ K (ν k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      renorm.curvQuadMix j i k l m b a c d' = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix i j l k m a b d' c = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix k l i j m c d' a b = renorm.curvQuadMix i j k l m a b c d')
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.c_curvQuad_sub j i k l k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub i j l k k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub k l i j k_idx = renorm.c_curvQuad_sub i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExcited_curvQuad_weyl :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExcited_pseudoscalar0mp :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (hLoopPoly_norm_upper :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hLocal_noether_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
        ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν_dir : Fin 4),
          let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
          let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
          Tendsto (fun R_idx : ℕ ↦
            ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
            atTop
            (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
              (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
                (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G)
              (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have : ∀ k : ℕ, NeZero (N_sub k) := fun k ↦ ⟨(hN_pos k).ne'⟩
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k := fun k ↦ hβ_pos₀ (ν k)
  have hβ_top : Tendsto β_sub atTop atTop := hβ_top₀.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun _ _ _ _ ↦ by unfold φ_sub rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun _ x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_c := correlatorAFClause_of_offDiag_lattice_twoLoopMatch L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hLat_af
    mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
  let wickPhase_inr := canonicalWickPhaseInr θ_sign
  have hWick_norm := canonicalWickPhaseInr_norm θ_sign
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  let resc : FullChannelIdx4D → ℝ := fullLoopRescale_ics α_loop
  have hresc_tag : ∀ t : CurvatureChannelTag4D, resc (embedTag4D t) = 1 := fun _ ↦ rfl
  have hresc_poly : ∀ w : DisplacedPlaqMonomial4D, resc (embedPoly4D w) = 1 := fun _ ↦ rfl
  have hresc_loop : ∀ p : ClosedLoopPoly4D, resc (embedLoopPoly4D p) = α_loop p := fun _ ↦ rfl
  obtain ⟨hLat_mix_sc, hBridge_sc, hHolo_sc, hPoly_sc, hEuclid_ward_sc⟩ :=
    rescaled_schwinger_and_tube_ics L F_faith N_sub a_sub β_sub φ_sub renorm α_loop hα_pos
      wickPhase_inr S_mix hLat_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  obtain ⟨hW_sc_eq, hDense_sc, hInner_sc⟩ :=
    rescaled_wightman_and_gns_ics α_loop hα_pos tubeFn hHolo hPoly hHolo_sc hPoly_sc hpos_W
  let W_sc := boundaryDistOfTubeMixed (tubeLoopRescale_ics α_loop tubeFn) hHolo_sc hPoly_sc
  have hW_scal : ∀ n : ℕ, W_sys n (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
      have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
        timeAxisEta_mem_forwardCone4D F
      have hk : tubeFn m (fun _ ↦ embedTag4D CurvatureChannelTag4D.scalar0pp) =
          tubeKernel hC₀ hlaws ho4 hreal m := hScalar m
      rw [hk] at h1
      exact tendsto_nhds_unique h1
        (core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F)
  let H_full : SeparableComplexHilbert := mcSeparableHilbert W_sys hpos_W
  let Ω_full : H_full := mcGNSVacuum W_sys hpos_W
  have hΩ_norm : ‖Ω_full‖ = 1 := mcGNSVacuum_norm W_sys hpos_W hbdry.1
  have hex_iota := exists_mcGNSIotaCore W_sys hpos_W (embedTag4D .scalar0pp)
    hW_scal core.hWightman_shift core.hWightman_lorentz
    core.Ω core.wightmanState core.hState_zero core.hState_dense
    (fun r s F G_fn ↦ wightmanGNSState_inner_general
      (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r s F G_fn)
  let iotaCore : core.H →ₗᵢ[ℂ] H_full := Classical.choose hex_iota
  have hiota_spec := Classical.choose_spec hex_iota
  let U_full := mcGNSPoincare W_sys hpos_W hbdry.2.2 L_alg hL_form
  have hU_laws := mcGNSPoincare_laws W_sys hpos_W hbdry.2.2 L_alg
    hL_one hL_mul hL_vac hL_shift hL_form
  have hU_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
      U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ) := by
    intro g
    let M_L : core.H →L[ℂ] H_full := (U_full g).comp iotaCore.toContinuousLinearMap
    let M_R : core.H →L[ℂ] H_full := iotaCore.toContinuousLinearMap.comp (core.U_poincare g)
    have hgen_eq : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        M_L (core.wightmanState r F) = M_R (core.wightmanState r F) := fun r F ↦ by
      change U_full g (iotaCore (core.wightmanState r F)) =
        iotaCore (core.U_poincare g (core.wightmanState r F))
      rw [← hiota_spec.2 r F, core.hState_poincare r g.a g.Λ F, ← hiota_spec.2 r _]
      change U_full g (mcGNSEmbed W_sys hpos_W
          (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩ F)) =
        mcGNSEmbed W_sys hpos_W (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩
          (schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)))
      rw [mcGNSPoincare_embed, hL_scalar g.Λ r F, mcBorchersShift_single]
    have hspan : ∀ x ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (core.wightmanState r)),
        M_L x = M_R x := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ M_L y = M_R y)
        (fun v hv ↦ by rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩; exact hgen_eq r F)
        (by rw [map_zero, map_zero])
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
    intro ψ
    exact (isClosed_eq M_L.continuous M_R.continuous).closure_subset_iff.mpr hspan
      (core.hState_dense ψ)
  have hboch := bochnerMomMeasure_cone_and_shell_of_osIsometry
    (mcOSData sys.hmc_os) (mcOS_hcont sys.hmc_os) hgap_mc Ω_full hΩ_norm
    U_full hU_laws.1 hU_laws.2.1 hU_laws.2.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    J_os hJ_vac hJ_time
  let U_tube_full := poincareTubeOp U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
  have htube_laws := poincareTubeOp_laws_and_cp10 Ω_full U_full
    hU_laws.1 hU_laws.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    hΔ_full_pos (fun v ↦ (hboch.1 v).1) hboch.2.1
  have htube_iota : ∀ (x y : Spacetime4) (ψ : core.H),
      U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ) := fun x y ψ ↦
    poincareTubeOp_intertwines_isometry core.U_poincare core.hU_unitary core.hU_trans_cont
      U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2 iotaCore (fun a v ↦ hU_iota ⟨a, 1⟩ v) x y ψ
  have hlor_tags := pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn hHolo hPoly hPseudo hStress hCurv_so4
  have hCurv := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_symm hTr_zero hSub_symm wickPhase_inr hWick_norm
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm wickPhase_inr S_mix hLat_mix hSO3_sp tubeFn hHolo hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn
    hHolo hPoly hBridge hpos_W
  let I_mc : MultiChannelContinuumInput4D L core F_faith.rep :=
    { renorm := renormLoopRescale_ics renorm α_loop hα_pos
      wickPhase_inr := wickPhase_inr
      hWickPhase_inr_norm := hWick_norm
      H_full := H_full
      Ω_full := Ω_full
      hΩ_full_norm := hΩ_norm
      iotaCore := iotaCore
      hΩ_full_eq := hiota_spec.1
      U_full := U_full
      hU_full_one := hU_laws.1
      hU_full_mul := hU_laws.2.1
      hU_full_vacuum := hU_laws.2.2.1
      hU_full_unitary := hU_laws.2.2.2.1
      hU_full_trans_cont := hU_laws.2.2.2.2.2.2
      hU_full_iota := hU_iota
      Δ_full := Δ_full
      hΔ_full_pos := hΔ_full_pos
      hΔ_full_le_core := hΔ_full_le
      hFourier_spec_all_full := hboch.2.2.1
      hFourier_spec_perp_full := hboch.2.2.2
      U_tube_full := U_tube_full
      hTube_full_real := htube_laws.1
      hTube_full_semigroup := htube_laws.2.1
      hTube_full_lorentz := fun Λ x y _ ↦ htube_laws.2.2.1 Λ x y
      hTube_full_massGap := htube_laws.2.2.2.1
      hTube_full_iota := htube_iota
      schwinger_mixed := schwingerLoopRescale_ics α_loop S_mix
      hSchwinger_scalar_eq := fun n ↦ by
        dsimp [schwingerLoopRescale_ics]
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), one_smul]
        exact sys.hScalar_eq n
      hSchwinger_mixed_shift := fun n αs a F_s ↦ by
        simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul, sys.hmc_os.2.2.1]
      hLattice_origin_mixed := hLat_mix_sc
      tubeFn_mixed := tubeLoopRescale_ics α_loop tubeFn
      hTube_mixed_holo_on := hHolo_sc
      hTube_mixed_poly := hPoly_sc
      hTube_scalar_eq := fun m ↦ by
        funext ζ
        change ((cprodRescale_ics α_loop (fun _ : Fin (m + 1) ↦ embedTag4D .scalar0pp) : ℝ) : ℂ) *
            tubeFn m (fun _ ↦ embedTag4D .scalar0pp) ζ = core.tubeFn m ζ
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_mul]
        exact congrFun (hScalar m) ζ
      hTube_mixed_schwinger_bridge := hBridge_sc
      hLocality_mixed := fun n αs i hi F hF ↦ by
        have hcp : cprodRescale_ics α_loop (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) =
            cprodRescale_ics α_loop αs :=
          Equiv.prod_comp (Equiv.swap i ⟨i.1 + 1, hi⟩) (fun k ↦ resc (αs k))
        rw [hW_sc_eq, hW_sc_eq, hcp, hLoc n αs i hi F hF]
      hPseudoscalar_lorentz := fun n Λ F ↦ by
        rw [hW_sc_eq, hW_sc_eq, cprodRescale_ics_tag α_loop (fun _ ↦ .pseudoscalar0mp),
          Complex.ofReal_one, one_mul, one_mul]
        exact hlor_tags.1 n Λ F
      hStress1_lorentz := fun n γs hγs μ ν_idx Λ F ↦ by
        have hcp : ∀ a b : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp a b)) γs) = 1 :=
          fun a b ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs i with hi | hi <;> rw [hi] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν_idx)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ α : Fin 4, ∑ β : Fin 4, (Λ.mat α μ : ℂ) * (Λ.mat β ν_idx : ℂ) *
            W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp α β)) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.1 n γs hγs μ ν_idx Λ F
      hCurvQuad1_lorentz := fun n γs hγs i j k l Λ F ↦ by
        have hcp : ∀ a b c d' : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) = 1 :=
          fun a b c d' ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun r _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs r with hr | hr <;> rw [hr] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
              W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.2 n γs hγs i j k l Λ F
      channelState := fun α ↦ ((resc α : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W α
      hState_scalar0pp := fun R hR f hf ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        rw [← mcGNSState_one_eq_channelState W_sys hpos_W (embedTag4D .scalar0pp) R hR f hf]
        have h1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
            fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i; rfl
        rw [h1]; exact hiota_spec.2 1 _
      hState_chan_trans := fun α a f ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((resc α : ℝ) : ℂ) • v) (hU_laws.2.2.2.2.2.1 α a f)
      hState_chan_vacuum_inner := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_right, mcGNSChannelState_vacuum_inner W_sys hpos_W α R hR f hf, hW_sc_eq]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hState_chan_inner := fun α β R hR f g hf hg ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          mcGNSChannelState_inner W_sys hpos_W α β R hR f g hf hg, hW_sc_eq, ← mul_assoc]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_two, Complex.ofReal_mul]; rfl
      mixedState := fun n αs ↦
        ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs
      hMixedState_zero := fun αs F ↦ by
        simp only [cprodRescale_ics, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
        exact mcGNSState_zero W_sys hpos_W αs F
      hMixedState_scalar := fun n F ↦ by
        simp only [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_smul]
        exact hiota_spec.2 n F
      hMixedState_one := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [mcGNSState_one_eq_channelState W_sys hpos_W α R hR f hf]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hMixedState_dense := hDense_sc
      hMixedState_trans := fun n αs a F ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • v)
          (hU_laws.2.2.2.2.1 n αs a F)
      hMixedState_inner := hInner_sc
      hCurvQuad_antisymm_left := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.1 i j k l
      hCurvQuad_antisymm_right := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.1 i j k l
      hCurvQuad_pair_symm := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.2 i j k l
      hExcited_curvQuad_weyl := by
        obtain ⟨i, j, k, l, R, hR, f, hf, hvac, hne⟩ := hExcited_curvQuad_weyl
        refine ⟨i, j, k, l, R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · intro c₀ c₁ c₂
          simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne c₀ c₁ c₂
      hParity_orthog := fun f g ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hPar f g
      hExcited_scalar0pp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExc0pp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_pseudoscalar0mp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_pseudoscalar0mp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_stress01 := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_stress01
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hPoly_excited := fun w hw ↦ by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hPoly_excited w hw
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hne
      q_norm := q_norm
      hLoopPoly_norm_upper := fun p hp f hf ↦ by
        simp only [_root_.smul_apply, hresc_loop p]; exact hLoopPoly_norm_upper p hp f hf
      hLoopPoly_norm_lower := fun p hp ↦ by
        obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hLoopPoly_norm_lower p hp
        refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
        · simp only [_root_.smul_apply, hresc_loop p]; exact hvac
        · simp only [_root_.smul_apply, hresc_loop p]; exact hnorm
      hDim_filtration_unbounded := fun D ↦ by
        obtain ⟨w, p, f, hw, hp, hdim, hvac, hli_w, hli_p, hli_wf⟩ := hDim_filtration_unbounded D
        refine ⟨w, p, f, hw, hp, hdim, ?_, ?_, ?_, ?_⟩
        · intro i; simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac i
        · have heq : (fun i : Fin D ↦ ((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_w
        · let u_l : Fin D → ℂˣ := fun i ↦
            Units.mk0 ((α_loop (p i) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hα_pos (p i)).ne')
          have heq : (fun i : Fin D ↦ ((resc (embedLoopPoly4D (p i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i))) =
              fun i ↦ u_l i • mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i)) :=
            funext fun _ ↦ rfl
          rw [heq]; exact hli_p.units_smul u_l
        · have heq : (fun i : Fin D ↦ (((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) (f i)) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) (f i) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_wf }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap jw1 htube_laws.2.2.2.2.1 htube_laws.2.2.2.2.2
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr (schwingerLoopRescale_ics α_loop S_mix) (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc hEuclid_ward_sc
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub (renormLoopRescale_ics renorm α_loop hα_pos) wickPhase_inr
    (schwingerLoopRescale_ics α_loop S_mix) hLat_mix_sc (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc
  have hAnom_sc : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((-z_tr : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f := fun f ↦ by
    have hch : ∀ t : CurvatureChannelTag4D, jw1.channelState (jw1.embedTag t) =
        mcGNSChannelState W_sys hpos_W (embedTag4D t) := fun t ↦ by
      change ((resc (embedTag4D t) : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W (embedTag4D t) = _
      rw [hresc_tag, Complex.ofReal_one, one_smul]
    simp only [hch]
    exact hAnom.2 f
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly jw1 hAnom.1 hAnom_sc
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hCons_state : ∀ (ν_dir : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν_dir))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 :=
    (stressMatrixElem_and_state_conserved_of_borchers jw1
      (stressBorchersOp_conserved_of_wightman jw1 hW_div)).1
  have hNoether_pair := (local_noether_vacuum_edges_discharged jw1 hSchw1_core hCons_state
    hAnom_sc).2.2.2 (fun r s hr hs αs βs _ hR₀ f g hf hg ν_dir ↦ by
      dsimp only
      simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
      have hcp_cons : cprodRescale_ics α_loop
          (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) = cprodRescale_ics α_loop βs :=
        (Fin.prod_univ_succ (fun i : Fin (s + 1) ↦
          resc ((Fin.cons (embedTag4D (CurvatureChannelTag4D.stress2pp 0 ν_dir)) βs :
            Fin (s + 1) → FullChannelIdx4D) i))).trans (one_mul _)
      have ht := (hLocal_noether_excited r s hr hs αs βs hR₀ f g hf hg ν_dir).const_mul
        (((cprodRescale_ics α_loop αs : ℝ) : ℂ) * ((cprodRescale_ics α_loop βs : ℝ) : ℂ))
      have hR_eq : (((cprodRescale_ics α_loop αs : ℝ) : ℂ) *
            ((cprodRescale_ics α_loop βs : ℝ) : ℂ)) *
          ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • mcGNSState W_sys hpos_W s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ⟪jw1.mixedState r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • jw1.mixedState s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ := by
        have h2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
                mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              Complex.I • (((cprodRescale_ics α_loop βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                  (schwartzProdOfCpt s _ g hR₀ hg)))⟫_ℂ =
            ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
              ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
                Complex.I • mcGNSState W_sys hpos_W s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
          rw [smul_comm, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        exact (mul_assoc _ _ _).trans h2.symm
      rw [hR_eq] at ht
      refine ht.congr fun R_idx ↦ ?_
      have hR2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            ((cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
            ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
        rw [hcp_cons, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact (mul_assoc _ _ _).trans hR2.symm)
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder jw1 cp10 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom_sc hStress00_nonzero hNoether_pair
  obtain ⟨hWilsonC_sc, hOPE_rem_sc⟩ :=
    rescaled_ope_bounds_ics α_loop hα_pos S_mix r_base opeBasis
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound remConst hOPE_remainder
  let jw4 := reconstructWilsonOPEClauseAt4D (base := base) (jw1 := jw1) (c_AF := c_AF)
    (tp := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) hc_AF jw2_c.hShortDistance_af_limit
    r_base hr_base_pos opeBasis offScalarIdentityC
    (fun a b K_ord k z ↦ (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z)
    logPower (fun a b K_ord k ↦ (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k)
    hWilsonC_sc
    (fun a b K_ord n γs x₀ δ_spec g ↦
      cprodRescale_ics α_loop γs * remConst a b K_ord n γs x₀ δ_spec g)
    hOPE_rem_sc
  let Q : ClayCompleteCorrelatorYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := jw1
      jw2_asymptotic_freedom := jw2_c
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := cp10 }
  exact ⟨Q⟩

/-! ## Section 3. The private rows of the source that the weld uses, word for word -/

private lemma toBasis_schwinger_of_lat_eq_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G : ℕ → ℝ)
    (φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ'_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (z : Site4D (cube4 (N'_lat k))),
      Continuous (φ'_G β k z))
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_eq : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
    (F_s : OffDiagSchwartzSubmodule n) :
    S_mix n αs F_s =
      ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1)
      atTop
      (𝓝 (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          S_mix n (Function.update αs k_slot (basisChan u)) F_s)) :=
    tendsto_finsetSum _ fun u _ ↦ (hLat_mix n (Function.update αs k_slot (basisChan u))
      F_s).const_mul _
  refine tendsto_nhds_unique (hLat_mix n αs F_s) (hRHS_lim.congr fun k ↦ ?_)
  symm
  rw [latticeMixedSchwinger_apply_siteCorr]
  simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
  have hint_u : ∀ u ∈ (toBasis (αs k_slot)).support,
      Integrable (fun x : SpacetimeN n ↦
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)))
        volume := fun u _ ↦
    (integrable_schwartz_mul_mixedSiteCorr_ics L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
      (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1).const_mul _
  rw [← integral_finsetSum _ hint_u]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfac : (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ))) =
      F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac]; congr 1
  have hcorr_lin :
      latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ : Fin n → Site4D (cube4 (N'_lat k)) :=
      fun i ↦ idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)
    have hprod_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦ ∏ i : Fin n, φ'_G (αs i) k (σ i) U) =
        fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U := by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
        hToBasis_eq k (αs k_slot) (σ k_slot) U, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U)
        (Finset.mem_univ k_slot), Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod_sum]
    have hcont_t : ∀ u : Σ s : SectorIdx, Fin (secDim s),
        Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦ toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := fun u ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ'_cont _ k (σ i))
    have hexp_sum : ∀ (S_fin : Finset (Σ s : SectorIdx, Fin (secDim s))),
        ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
          ∑ u ∈ S_fin, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n,
                φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := by
      classical
      intro S_fin
      induction S_fin using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq
          (β'_G k) (cube4 (N'_lat k)) 0
      | @insert a S_fin ha ih =>
        have hfn_ins : (fun U ↦ ∑ u ∈ insert a S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
            fun U ↦ (toBasis (αs k_slot) a *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan a) i) k (σ i) U) +
              ∑ u ∈ S_fin, toBasis (αs k_slot) u *
                ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U :=
          funext fun _ ↦ Finset.sum_insert ha
        rw [hfn_ins, Finset.sum_insert ha,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G L.carrier.continuous_wilsonPlaq
            (β'_G k) (cube4 (N'_lat k)) (hcont_t a)
            (continuous_finsetSum _ fun u _ ↦ hcont_t u),
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
    exact hexp_sum _
  rw [hcorr_lin, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_mul _ _

private lemma so3_scalar_pseudo_of_tensor_sys_ics
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2) :
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
      (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
  let us : Fin 2 → Σ s : sys.SectorIdx, Fin (sys.secDim s) :=
    ![⟨sys.secScalar, sys.idxScalar⟩, ⟨sys.secPseudo, sys.idxPseudo⟩]
  have hus_chan : (fun k : Fin 2 ↦ sys.basisChan (us k)) =
      ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
    funext k; fin_cases k
    · exact sys.hBasis_scalar
    · exact sys.hBasis_pseudo
  have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
      blockSO3Orthogonal R := Subtype.ext rfl
  have hcov := sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
  rw [hus_chan, hblk_eq] at hcov
  rw [hcov]
  let js₀ : ∀ i : Fin 2, Fin (sys.secDim (us i).1) := fun i ↦ (us i).2
  have huniq : ∀ js : (∀ i : Fin 2, Fin (sys.secDim (us i).1)), js = js₀ := by
    intro js; funext i; fin_cases i
    · exact sys.hSecScalar_dim (js 0)
    · exact sys.hSecPseudo_dim (js 1)
  rw [Finset.sum_eq_single js₀ (fun js _ hne ↦ (hne (huniq js)).elim)
    (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
  have hprod1 : (∏ k : Fin 2, sys.D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
    rw [Fin.prod_univ_two]
    change sys.D_so4 sys.secScalar (so4BlockSO3 R) sys.idxScalar sys.idxScalar *
      sys.D_so4 sys.secPseudo (so4BlockSO3 R) sys.idxPseudo sys.idxPseudo = 1
    rw [sys.hD_scalar, sys.hD_pseudo, mul_one]
  rw [hprod1, Complex.ofReal_one, one_mul, hus_chan]

private lemma euclid_ward_of_lat_symDiv_ics
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G β'_sc : ℕ → ℝ)
    (ha'_pos : ∀ k : ℕ, 0 < a'_lat k)
    (ha'_zero : Tendsto a'_lat atTop (𝓝 0))
    (hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop)
    (φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x))
    (renorm' : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) y| ≤
          M_shell n αs δ)
    (hward' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0))
    (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
    (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    (∑ μ_dir : Fin 4,
      S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
        (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
  have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
    (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G β'_sc
    ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix M_shell hM_shell
    m_ord ξ₀ i₀ ν_dir G_s).2.1
  have hsum0 := hw_iff.mp (hward' m_ord ξ₀ i₀ ν_dir G_s)
  refine Eq.trans ?_ hsum0
  refine Finset.sum_congr rfl fun μ_dir _ ↦ congrArg _ ?_
  apply Subtype.ext; ext x
  change (schwartzDirDerivCLM (slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir)) G_s.1) x =
    (schwartzDirDerivCLM (Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir))
      G_s.1) x
  have hv_eq : slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir) =
      Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir) := by
    funext j; by_cases hj : j = i₀ <;> simp [slotBasisVec, hj]
  rw [hv_eq]

/-! ## Section 4 (`ISL2` to `ISL4`). The welds at one lattice limit -/

/-- **`ISL2`.** The library's weld `IC-S4b` at the identity cover on a schedule whose couplings
    are positive and divergent, for the target on the correlators. -/
theorem clayCompleteCorrelator_of_identityCover_specSO4Reduced_at_latticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos₀ : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top₀ : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hmatch : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0 = β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₁ K (ν₀ k)) :=
          ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K (ν₀ k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2_ν₀ : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν₀ k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν₀ k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν₀ k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
        (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
        (cube4 (twoLoopTorusSide M₁ K (ν₀ k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (hΔ_ge : Real.log (20 / 17) / ℓ_conf ≤ Δ)
    (hspec : Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hp_loop_le, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    ⟨hR_w, ht_w, hv_w, hf_w_bdd, hf_w_pos, hrefl_weyl⟩,
    hSpec_red, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ := hspec
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  have : Fintype ↥(MonoidHom.id G).ker := (monoidHom_id_ker_finite G).fintype
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  have hc : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hβ_eq : ∀ m : ℕ, β_sc m = β_G m := fun m ↦ by
    rw [← hmatch m, hc, one_mul, add_zero]
  have hβ0 : ∀ m : ℕ, 0 ≤ β_sc m := fun m ↦ by
    rw [hβ_eq m]; exact (hβ_pos₀ m).le
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hP := fun α m ↦ idcPartnerField_laws L F_sc F_faith hℓ M₁ β_cross δβ β_sc K
    base_renorm p_uv θ_sign hθ_sq B_raw hψ_bdd α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have := ha_props.1 m; have := hB_nn α m; positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m ≤ Real.exp (c / a_lat m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 2 (p_uv α)
      (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / a_lat m) =
        Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m
        = 2 * (a_lat m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr_zero_mesh : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add ha_props.2.2.2
    rw [add_zero] at h
    exact h.congr fun m ↦ by push_cast; ring
  let Δ_full : ℝ := Real.log (20 / 17) / ℓ_conf
  have hΔ_full_pos : 0 < Δ_full := div_pos (Real.log_pos (by norm_num)) hℓ
  let δ_mesh : ℝ := ℓ_conf / (M₁ : ℝ)
  have hδ_mesh : 0 < δ_mesh := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  let K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ := fun _ ↦ 0
  let S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun m ↦ latMixS (cube4 (N_lat m)) (charPlaq G F_sc.rep) (β_sc m) (a_lat m)
      (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv
        θ_sign α m)
  have hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      (∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) := by
    intro x n
    obtain ⟨e, he, hev⟩ := mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_sc hβ0 hcold
      (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ_sq
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ m + 1) hr_zero_mesh (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m) hBnd0 hBndsub
      (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
    have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by simpa using he.abs
    refine ⟨fun m ↦ max
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
      fun m ↦ |e m|, he', Eventually.of_forall fun m ↦ ?_, ?_⟩
    · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
    · filter_upwards [hev] with m hm
      exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m
  have hev_sw : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
      ∀ᶠ m : ℕ in atTop, ∀ i : Fin n, idcSwitchLevel base_renorm (αs i) ≤ m :=
    fun _ αs ↦ Filter.eventually_all.mpr fun i ↦ Filter.eventually_ge_atTop _
  let φ_tamed : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    latticeChannelObs4D L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr α m
  have hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
            ε_loc₁ m + |(0 : ℝ)| * (a_lat m) ^ (-(0 : ℤ)) *
              (6 * ((0 : ℕ) : ℝ) ^ 4 * (Fintype.card (MonoidHom.id G).ker : ℝ) *
                Real.exp (-(freeAlphaSchedule 1 a_lat 0 m * (1 / 2)))) := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
    rw [sheetTamedCoverPlaq_monoidHom_id]; simp
  have hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m)) y| ≤ ε₂ m := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    filter_upwards [hev_sw n αs] with m hm y _ _
    have hfam : (fun i : Fin n ↦ centredShiftScale F_sc.wilsonPlaq
          (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m)) =
        fun i ↦ φ_tamed (αs i) m :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m]
        exact centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base_renorm p_uv
          (hm i) (hmean0 (αs i) m)
    rw [sheetTamedCoverPlaq_monoidHom_id, hfam, hplaq, hβ_eq m, sub_self, abs_zero]
  have hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_sw n αs] with m hm
    have hfam : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i))
          (centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m)
            (cube4 (N_lat m)) (ψ_sc (αs i) m))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m) :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m, centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K
          base_renorm p_uv (hm i) (hmean0 (αs i) m)]
    rw [hfam, hplaq, hβ_eq m, sub_self]
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    subExpMGF_cover_to_quotient_along_schedule F_sc (MonoidHom.id G) L F_faith hℓ
      hβ_pos₀ hβ_top₀ K hK_top hν₀ S hconv_G P_ctr β_sc
      (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
      hγ_lf hM_mgf hr_uv L_weib p_uv (fun _ ↦ 1) c_weib B_raw hc_weib hB_nn hB_sub ψ_sc
      (fun α m z ↦ (hraw_laws α m).1 z) (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
      (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
      one_pos 0 (fun _ ↦ 0) (fun _ ↦ 0) φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq
      hdiff_refl hrefl_sc_asymp hΔ_full_pos hδ_mesh K_mesh S_seq_full
      (fun n αs F_s ↦ hrefl_sc_asymp n αs F_s) hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = φ_tamed α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun _ _ _ _ ↦ by unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun _ x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_laws := fun β k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k
  have hToBasis_eq' : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U := by
    intro k α z U; rw [hobs_eq_ν α k]; simp_rw [hobs_eq_ν _ k]; exact hToBasis_lat_eq (ν k) α z U
  have hToBasis_schwinger := toBasis_schwinger_of_lat_eq_ics L N'_lat a'_lat β'_G φ'_G
    (fun β k ↦ (hφ_G_laws β k).2.2.2) S_mix hLat_mix SectorIdx secDim basisChan toBasis
    hToBasis_eq'
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 p_uv hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4
    (fun n us R F ↦ (hrot_sc_mc n us R F).comp hν.tendsto_atTop)
  have hSO3_sp := so3_scalar_pseudo_of_tensor_sys_ics sys
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k := fun k ↦ ha_props.1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hward_ν : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s
    refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; congr 2; funext j
    by_cases hj : j = i₀
    · subst hj; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne hj]; exact (hobs_eq_ν (ξ₀ j) k).symm
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 :=
    fun m_ord ξ₀ i₀ ν_dir G_s _ ↦
      euclid_ward_of_lat_symDiv_ics F_sc L F_faith N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k))
        ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _ hM_shell_ν hward_ν
        m_ord ξ₀ i₀ ν_dir G_s
  have hmean0_all : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G α k 0)) atTop (𝓝 0) := fun α ↦
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hmean0 α (ν k)).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp)
    (hmean0_all (embedTag4D .pseudoscalar0mp)) hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos
    (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1))
    (hmean0_all (embedTag4D (.stress2pp 0 1))) hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    (hν.tendsto_atTop.eventually hrefl_st)).2
  have hExc_weyl := identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
    β_cross δβ β_sc K ν₀ hν₀ hβ_eq base_renorm p_uv hZ_curv_symm hMix_symm θ_sign
    hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl S μ hμ S_mix hLat_mix sys hTimeRefl
  have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
    hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨hPoly_ne, hLoop_exc, hDim_unb, hLoc_noether_exc⟩ :=
    hSpec_red μ hμ S_mix hLat_mix sys hTimeRefl
  have hPoly_exc :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0 :=
    fun w hw ↦
      let ⟨R, hR, f, hf, hne⟩ := hPoly_ne w hw
      ⟨R, hR, f, hf, hvac_orth (embedPoly4D w) f, hne⟩
  obtain ⟨q_norm, α_loop, hα_pos, hLoop_up, hLoop_lo⟩ :=
    mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear L.carrier.rep sys c_p_uv
      hp_loop_le hTimeRefl (fun p f ↦ hvac_orth (embedLoopPoly4D p) f) hLoop_exc
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope (fun a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow ↦ by
      obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
        hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
      exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩)
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hLat_af2_ν := latticeTwoPointMatch_subseq L _ _ _ _ _ _ _ μ hμ hLat_af2_ν₀
  exact clayCompleteCorrelator_of_rescaledLoop_tensor_system_and_ward_ope
    L F_faith hℓ hβ_pos₀ hβ_top₀ K hK_top hν hC₀ S hlaws
    (fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop) ho4 hEuclid hgap
    hUrs hc_AF
    (fun ε hε ↦ by
      obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
      exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
        hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩)
    hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2_ν
    renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_ge hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm α_loop hα_pos
    hLoop_up hLoop_lo hDim_unb hLoc_noether_exc r_base hr_base_pos opeBasis offScalarIdentityC
    wilsonC logPower ampBound hWilsonC_power_log_bound _ hOPE_rem

/-- **`ISL3`.** The two reductions of the spectral line at one lattice limit: the master bundle
    gives the spectral reduced bundle. -/
theorem specSO4Reduced_of_continuumSO4Master
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmast : Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁ β_cross δβ β_sc K
      ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  specSO4Reduced_of_nonPrimaryReflReduced F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc K ν₀ hK_top
    hν₀ hC₀ S hlaws ho4 hreal
    (nonPrimaryReflReduced_of_continuumSO4Master F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc K ν₀
      hK_top hC₀ S hlaws ho4 hreal hmast)

/-- **`ISL4`.** At one lattice limit of a simply connected group, the master bundle of the
    spectral line and one cold box at every dyadic side give the Clay-complete target on the
    correlators: `ISL3`, then `ISL2` at the couplings of the schedule. -/
theorem clayCompleteCorrelator_of_identityCover_continuumSO4Master_at_latticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hconv : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k)) (cube4 (twoLoopTorusSide M₁ K (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s)))
    (hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8)
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
        (twoLoopBetaSchedule G L β_cross δβ (ν k))
        (cube4 (twoLoopTorusSide M₁ K (ν k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (hmast : Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁ β_cross δβ
      (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hc1 : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := by
    rw [hplaq]
    exact hcold
  have hspec := specSO4Reduced_of_continuumSO4Master F_sc L F_faith hplaq hℓ M₁ β_cross δβ
    (twoLoopBetaSchedule G L β_cross δβ) K ν hK_top hν hC₀ S hlaws ho4 hreal hmast
  exact clayCompleteCorrelator_of_identityCover_specSO4Reduced_at_latticeLimit L F_sc hplaq hcR hℓ
    F_faith hβ_pos hβ_top (twoLoopBetaSchedule G L β_cross δβ) K hK_top hKm
    (fun m ↦ by rw [hc1, one_mul, add_zero]) hcold_sc hν hC₀ S hlaws hconv ho4 hreal hEuc hgap hUrs
    hc_AF hLat_af hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2 le_rfl hspec

/-! ## Section 5 (`ISL5a` to `ISL8`). The master bundle at the lattice limits of a schedule,
    and the routes -/

/-- **`ISL5a` (`SpectralLayer3BAtScheduleLimitHyp`).**
    The library's master bundle of the spectral line at the identity cover, at every
    subsequence `ν` of a schedule in the two-loop form and every limit family `S` of the
    lattice Schwinger functions along `ν` that has the laws, the Euclidean fields, the gap
    `log (20/17) / ℓ_conf`, a vanishing one-point function, a non-zero fourth cumulant and the
    leading matching. -/
def SpectralLayer3BAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k)) (cube4 (twoLoopTorusSide M₁ K (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal

/-- **`ISL5b` (`SpectralLayer3BAtLatticeLimitHyp`).**
    `ISL5a` for a schedule given as a sequence of couplings: at every two-loop form
    `β_lat = twoLoopBetaSchedule G L β_cross δβ` of it. -/
def SpectralLayer3BAtLatticeLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    SpectralLayer3BAtScheduleLimitHyp L F_sc F_faith hℓ M₁ β_cross δβ K

/-- **`ISL6`.** For a positive divergent schedule that is cold at the dyadic sides, the master
    bundle at its lattice limits gives the target at every lattice limit: `ISL4`. -/
theorem latticeLimitTarget_of_spectralAtLatticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_lat : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (h : SpectralLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat) :
    LatticeLimitTargetHyp L ℓ_conf M₁ K β_lat := by
  intro β_cross δβ hβ C₀ hC₀ c_AF hc Λ_YM hΛ mdl₂ hmdl₂_cont hmdl₂_eq ν hν S hlaws ho4 hreal hconv
    hEuc hgap hS1 hUrs hLat hLat2
  subst hβ
  exact clayCompleteCorrelator_of_identityCover_continuumSO4Master_at_latticeLimit L F_sc hplaq
    hcR F_faith hℓ hβ_pos hβ_top K hK_top hKm hcold hν hC₀ S hlaws ho4 hreal hconv hEuc hgap hUrs
    hc hLat hΛ mdl₂ hmdl₂_cont hmdl₂_eq hLat2
    (h β_cross δβ rfl hC₀ hc ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat)

/-- **`ISL7`.** From `(UNB)`, with the far-geometry bundle and the master bundle of the spectral
    line along the last cold couplings: `LLC5` with `ISL6`. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          SpectralLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h hℓ hU hfg (fun K hK_top hKm ↦
    latticeLimitTarget_of_spectralAtLatticeLimit L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl F_faith hℓ
      (dyadicLastColdSchedule_pos G L hM₀)
      ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU) hK_top hKm
      (dyadicLastColdSchedule_cold G L hM₀) (h3B K hK_top hKm))

/-- **`ISL8`.** From the step and the exit at one side, with the far-geometry bundle and the
    master bundle of the spectral line along the last cold couplings. -/
theorem clayCompleteCorrelator_of_step_exit_farGeometry_twoLoop_and_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        ∀ (M_x : ℕ) [NeZero M_x],
        StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M_x →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          SpectralLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_spectral_layer3B L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

end

end Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
