import Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

/-! Control 5 of `CorrelatorClauseFromLatticeTwoLoopMatching4D`:
the passage to the limit offered a weight of which only `wt r ≠ 0` is known. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates Aperanton.OffDiagL1
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (mdl wt : ℝ → ℝ) (hmdl_cont : ContinuousOn mdl (Set.Ioi 0))
    (hbad : ∀ r : ℝ, 0 < r → wt r ≠ 0)
    (hLat : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat wt mdl) :
    Tendsto (fun r : ℝ ↦ wt r * (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r - mdl r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  radial_weighted_model_tendsto_of_lattice_siteCorr L N_lat hN_pos a_lat β_lat φ_lat S
    hLattice_origin hC₀ hlaws ho4 hreal mdl wt hmdl_cont hbad hLat
