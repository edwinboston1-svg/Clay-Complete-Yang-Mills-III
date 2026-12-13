import Aperanton.MultiChannelGapFromColdBoxesCorrelatorWeld4D

/-!
# The routes to the Clay-complete target on the correlators, reduced to the target at one lattice
  limit (`Aperanton.LatticeLimitTargetCorrelatorRoutes4D`)

Staked before any library text of this file in section 13.21 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`LLC0` to `LLC6`. 2026-12-03.

## What this file proves

The routes `MCG3` to `MCG6` ask the RAW Layer-3B data at every lattice limit. Their proofs build a
lattice limit of the scalar Schwinger functions with its laws, its Euclidean fields, its gap, a
vanishing one-point function, a non-zero fourth cumulant and both matchings, and only then use
the Layer-3B data. Here the routes are cut at that point: the hypothesis on Layer 3B is replaced
by the statement that the target holds at every such lattice limit (`LLC1`). Any discharge of the
Layer-3B data at one lattice limit can then be put on the routes by one lemma.

- `LLC0` (`exists_twoLoopRemainder`): every sequence of couplings is
  `twoLoopBetaSchedule G L 0 δβ` for a sequence `δβ`.
- `LLC1` (`LatticeLimitTargetHyp`, a definition): for every two-loop form
  `β_lat = twoLoopBetaSchedule G L β_cross δβ` of the schedule, every `C₀ ≥ 1`, `c_AF > 0`,
  `Λ_YM > 0`, model `mdl₂`, strictly increasing `ν` and limit family `S` of the lattice
  Schwinger functions along `ν` with the laws, the Euclidean fields, the gap
  `log (20/17) / ℓ_conf`, a vanishing one-point function, a non-zero fourth cumulant, the
  leading and the two-loop matching: `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.
- `LLC2` (`clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_limitContinuation`): the
  scalar route `SAF2` with its last step left to a continuation.
- `LLC3` to `LLC6`: the routes `MCG3` to `MCG6` with `LLC1` in the place of the raw data (a cold
  schedule with the walls; the far-geometry form; from `(UNB)`; from the step and the exit).

## The hypotheses its rows take

`LLC6` takes `StepS` and `ExitX`; along the last cold couplings, for every divergent number of
doublings with `m ≤ K m`: the bundle `SAF4a` (the far-geometry increment bound, the midpoint
approximation, the two-loop matching, the floor of the fourth cumulant) and `LLC1`.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.LatticeLimitTargetCorrelatorRoutes4D

noncomputable section Routes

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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D (halfTorusHoffBConst)
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D

/-- **`LLC0`.** Every sequence of couplings is the two-loop schedule at `β_cross = 0` with a
    remainder sequence. -/
theorem exists_twoLoopRemainder
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_lat : ℕ → ℝ) :
    ∃ δβ : ℕ → ℝ, β_lat = twoLoopBetaSchedule G L 0 δβ :=
  ⟨fun m ↦ β_lat m - twoLoopBetaSchedule G L 0 (fun _ ↦ 0) m, funext fun m ↦ by
    simp only [twoLoopBetaSchedule]
    ring⟩

/-- **`LLC1` (`LatticeLimitTargetHyp`).** The Clay-complete target on the correlators at every
    lattice limit of the schedule: for every two-loop form of the schedule and every limit
    family `S` of the lattice Schwinger functions along a subsequence `ν` that has the laws, the
    Euclidean fields, the gap `log (20/17) / ℓ_conf`, a vanishing one-point function, a non-zero
    fourth cumulant, the leading matching at `c_AF` and the two-loop matching at `Λ_YM`. -/
def LatticeLimitTargetHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ {Λ_YM : ℝ}, 0 < Λ_YM →
    ∀ (mdl₂ : ℝ → ℝ), ContinuousOn mdl₂ (Set.Ioi 0) →
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r) →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S),
    (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s) →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) →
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
    (LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
        (twoLoopBetaSchedule G L β_cross δβ (ν k))
        (cube4 (twoLoopTorusSide M₁ K (ν k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂) →
    Nonempty (ClayCompleteCorrelatorYangMills4D G L)

/-- **`LLC2`.** The scalar route `SAF2` with its last step left to a continuation: the target is
    reached as soon as it is given at every lattice limit with the listed properties. -/
theorem clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_limitContinuation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖)
    {c_AF : ℝ} {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ)
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_lat
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat m))) a_lat β_lat
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (hcont : ∀ (ν : ℕ → ℕ), StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
            n F_s.1)
          atTop (𝓝 (S n F_s))) →
      EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
      Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ →
      (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
      (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
      LatticeTwoPointMatch L (fun k ↦ N_lat (ν k))
        (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k)))) (fun k ↦ a_lat (ν k))
        (fun k ↦ β_lat (ν k))
        (fun k ↦ rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2) (twoPointRadialAF c_AF) →
      LatticeTwoPointMatch L (fun k ↦ N_lat (ν k))
        (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k)))) (fun k ↦ a_lat (ν k))
        (fun k ↦ β_lat (ν k))
        (fun k ↦ rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂ →
      Nonempty (ClayCompleteCorrelatorYangMills4D G L)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR
      β_lat Z_lat R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot hΔ hδ hgapV
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ := by
    convert hgap_S
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (Aperanton.SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := fun f₁ ↦ by
    have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv 1 f₁)
      (tendsto_const_nhds.congr fun k ↦
        (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier (Z_lat (ν k)) (β_lat (ν k))
          (a_lat (ν k)) (N_lat (ν k)) f₁.1).symm)
    rw [h0, zero_mul]
  have hLat_af := latticeLeadingMatch_of_twoLoopMatch L N_lat _ a_lat β_lat _ c_AF
    (twoLoopRatio4D G L) hΛ_pos mdl₂ hmdl₂_eq hLat_af2
  have hLat_af_ν := latticeTwoPointMatch_subseq L N_lat _ a_lat β_lat _ _ _ ν hν hLat_af
  have hLat_af2_ν := latticeTwoPointMatch_subseq L N_lat _ a_lat β_lat _ _ _ ν hν hLat_af2
  exact hcont ν hν S hlaws ho4 hreal hconv hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hLat_af_ν
    hLat_af2_ν

/-- **`LLC3`.** `MCG3` with `LLC1` in the place of the raw Layer-3B data: a positive schedule
    that is cold at the dyadic sides, the walls at the numbers of doublings with `m ≤ K m`, and
    the target at every lattice limit. -/
theorem clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_latticeLimitTarget
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF) (Λ_YM : ℝ) (_ : 0 < Λ_YM)
        (mdl₂ : ℝ → ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        ContinuousOn mdl₂ (Set.Ioi 0) ∧
        (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
          mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r) ∧
        LatticeTwoPointMatch L (twoLoopTorusSide M₀ K)
          (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₀ K m)))
          (twoLoopSpacing ℓ_conf M₀) β_lat
          (fun m ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)))
          (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂ ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_lat
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      LatticeLimitTargetHyp L ℓ_conf M₀ K β_lat) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨δβ, rfl⟩ := exists_twoLoopRemainder G L β_lat
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨K, hK_ge, hKm⟩ : ∃ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) ∧ ∀ m : ℕ, m ≤ K m :=
    ⟨fun m ↦ max (K₀ m) m, fun m ↦ le_max_left _ _, fun m ↦ le_max_right _ _⟩
  obtain ⟨hK_top, hdecay⟩ := hK₀ K hK_ge
  obtain ⟨C₀, hC₀, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4, hδ4, hoffB, hrot, hmdl₂_cont,
    hmdl₂_eq, hLat_af2, hUrs4⟩ := hUV_walls K hK_top hKm
  have hLat_af := latticeLeadingMatch_of_twoLoopMatch L (twoLoopTorusSide M₀ K) _
    (twoLoopSpacing ℓ_conf M₀) (twoLoopBetaSchedule G L 0 δβ) _ c_AF (twoLoopRatio4D G L) hΛ_pos
    mdl₂ hmdl₂_eq hLat_af2
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    (twoLoopBetaSchedule G L 0 δβ) hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR (twoLoopBetaSchedule G L 0 δβ) hβ_pos
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  exact clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_limitContinuation L
    (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR (twoLoopBetaSchedule G L 0 δβ)
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4 hΛ_pos mdl₂ hmdl₂_eq hLat_af2
    (fun ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat_af_ν hLat_af2_ν ↦
      h3B K hK_top hKm 0 δβ rfl hC₀ hc_AF hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq ν hν S hlaws ho4 hreal
        hconv hEuc hgap hS1 hUrs hLat_af_ν hLat_af2_ν)

/-- **`LLC4`.** `MCG4` with `LLC1`: the far-geometry form at the constant of `OL2`. -/
theorem clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_latticeLimitTarget
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        (β_lat : ℕ → ℝ), (∀ m : ℕ, 0 < β_lat m) → Tendsto β_lat atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K β_lat) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          LatticeLimitTargetHyp L ℓ_conf M₀ K
            β_lat) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, hOL2⟩ := hmgf_and_hoffB_of_farGeometry_increment L
  refine ⟨A_G, hAG, fun {ℓ_conf} hℓ {M₀} _ β_lat hβ_pos hβ_top hcold hfg
    h3B ↦ ?_⟩
  refine clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_latticeLimitTarget L
    hℓ β_lat hβ_pos hcold (fun K hK_top hKm ↦ ?_) h3B
  obtain ⟨C_ann₀, δ_uv, δ_band, c_AF, Λ_YM, mdl₂, T₀, δ4, hC₀, huv_pos, huv_le1, hband,
    hc_AF, hΛ_pos, hδ4, hOL, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ := hfg K hK_top hKm
  obtain ⟨_hmgf, hC1, hoff_lin, hoff_sq⟩ :=
    hOL2 (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hC₀ (le_refl (12 : ℝ))
      huv_pos huv_le1 one_pos hband hK_top hβ_top hOL
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              (canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R
                (twoLoopSpacing ℓ_conf M₀) m) (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨(halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k * (Nat.factorial k : ℝ) *
      (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ (halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k :=
      pow_nonneg (by linarith [hC1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨_ho4, hrot⟩ := midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ β_lat K hK_top hoff_shell hmid
  exact ⟨halfTorusHoffBConst 12 C_ann₀ δ_uv, hC1, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4,
    hδ4, hoff_sq, hrot, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩

/-- **`LLC5`.** `MCG5` with `LLC1`: from `(UNB)`, along the last cold couplings. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          LatticeLimitTargetHyp L ℓ_conf M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU)
    (dyadicLastColdSchedule_cold G L hM₀) hfg h3B

/-- **`LLC6`.** `MCG6` with `LLC1`: from the step and the exit at one side. -/
theorem clayCompleteCorrelator_of_step_exit_farGeometry_twoLoop_and_latticeLimitTarget
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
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
          LatticeLimitTargetHyp L ℓ_conf M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact h hℓ hU hfg h3B

end Routes

end Aperanton.LatticeLimitTargetCorrelatorRoutes4D
