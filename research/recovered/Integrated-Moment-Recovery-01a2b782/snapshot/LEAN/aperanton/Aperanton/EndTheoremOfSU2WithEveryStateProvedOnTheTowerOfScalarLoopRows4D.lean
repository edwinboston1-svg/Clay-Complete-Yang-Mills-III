/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D
import Aperanton.PowersOfTheLatticeLaplacianInTheRowsOfWordsAndLoopsAndTheirFamilies4D
import Aperanton.FloorsOfTheReflectedPairsOnEveryBaseTowerWithAFreeOffDiagonalStressFactor4D

/-!
# The end theorem of SU(2) with every state proved, on the tower of scalar loop rows

Namespace `Aperanton.ScalarLoopRows4D`.

From a cold schedule, the second premise in its form by steps, and five statements on one tower of
lattice operators, the three forms of the complete theory of SU(2). That the channels of all words,
of ALL loop monomials and of families of any size carry states is proved here from the second
premise; it is no hypothesis of the theorem, and neither is any bound on the loop monomials called
heads. The channels above the tags may be divided into tensors of any ranks.

## What it proves

1. `RotationConjunctAtRanksHyp`, `ChargeRelationAtSignsHyp`, `EveryLimitConjunctsAtSignsHyp`: the
   statements on a tower at a division of its channels into components of tensors of ANY ranks.
   `everyLimitConjuncts_of_lattice_overlaps`: the conjuncts of every limit follow from floors of
   overlaps at the lattice and the charge relation. `reducedTowerBounds_of_statements_at_ranks`: the
   hypothesis `ReducedTowerBoundsAtSchedule` of the end theorem of root 2631 from these statements.
2. `annulusBound_of_wired`, `reflectionAsymptotics_of_wired`, `reducedTowerBounds_of_scalar_rows`:
   for every simply connected compact simple group and the tower of scalar loop rows, with the
   reflection asymptotics PROVED on its wired tower.
3. `su2_states_of_scalar_rows`: THE STATES. From the second premise with moment bounds there are
   coefficients `cw`, `cl`, each zero or one at every rung, such that on the tower whose lists hold
   the steps of the powers of the lattice Laplacian at these coefficients the channel of every
   proper word and of every loop monomial that is not constant has a floor of its overlaps at the
   lattice, and in every dimension `D` families of `D` words and `D` loop monomials have a floor of
   the determinant of their overlaps.
4. `su2_complete_of_cold_schedule_on_scalar_loop_rows`: THE END THEOREM.
   `su2_complete_of_cold_schedule_on_scalar_loop_rows_and_tensor_rows`: the same with components of
   tensors of every rank on the auxiliary loops, all laws of these rows proved.
5. `no_overlap_floor_at_every_head`: on every tower with the rows of the reflection package at the
   heads, a floor of the overlaps at every head that is not constant is IMPOSSIBLE: the row of
   `figEightHead 1 1 2 3` is zero at every field and its monomial is not constant.

## From which hypotheses

The end theorem asks a cold schedule of the defining carrier; the second premise
(`CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`) along it; the steps of the
pseudoscalar pair, of the stress pair and of the pair of the difference field
(`PairRungStepsFrequently`); and on the tower `T` with its wired tower `T'`: the joint excess
variance of the raw fields of `T'` (those of `T`, the rows of the heads, and zero), the rotation
conjunct, the Ward conjunct, the charge relation and the conjuncts of the expansion of `T`. The
rows, their lists and factors, the four kinds of curvature rows, the exponents and the division
into tensors are data of one's choice.

## The rows

Every word and every loop monomial has the coefficient one in its own row. The entries of the powers
of the Laplacian have the coefficient `c k a^(P - 4 - 2 j) / (384 s(1) ζ)`: a constant at the
channels of the dimension four, a finite multiple of the plaquette, and a power of the spacing that
falls at the families. The channels of the third conclusion, the loops in the faithful carrier, are
the channels of the loop monomials.

## The controls

5 is the control of the earlier hypothesis on the heads. The forged claim is its opposite, a floor
at every head on a tower with these rows.

## The field it works towards

The third premise of the theorem for SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ScalarLoopRows4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D

section Statements

open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ShortDistanceVarianceFloor4D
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
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D

/-! ## Section 1. The statements of a tower at sectors of any ranks -/

section Statements

/-- **THE ROTATION CONJUNCT OF A TOWER AT SECTORS OF ANY RANKS.** For a tower `b`, exponents `p_uv`
and a division of the channels above the tags into the components of tensors of the ranks
`higherRank`: the mixed Schwinger functions of the centred, scaled raw fields of the channels of the
sectors at a test function turned by a rotation, less the sum over the components with the matrix of
the sector, tend to zero. At the rank zero for every channel it is the rotation conjunct of root
2567. -/
def RotationConjunctAtRanksHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D) : Prop :=
      (∀ (n : ℕ) (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  (p_uv (kroneckerBasisEmbed higherEquiv.toEmbedding (us i))))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                  (kroneckerBasisEmbed higherEquiv.toEmbedding (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
              ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (kroneckerBasisEmbed higherEquiv.toEmbedding ⟨(us i).1, js i⟩)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (kroneckerBasisEmbed higherEquiv.toEmbedding ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0))

/-- **THE CHARGE RELATION OF THE STRESS CHANNEL, AT EVERY LIMIT**, for the signs `θ_sign` of the
time reflection: at every limit of the mixed correlators of the tower, every tensor system and the
law of the time reflection, the relation between the charge of the stress channel on a growing ball
and the derivative of the test function, at `1 ≤ r` and `1 ≤ s`. -/
def ChargeRelationAtSignsHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (θ_sign : FullChannelIdx4D → ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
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
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ms := mcGNSState W_sys hpos_sys
          ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))

/-- **THE CONJUNCTS OF EVERY LIMIT OF A TOWER**, for the signs `θ_sign` of the time reflection: at
every limit of the mixed correlators, every tensor system and the law of the time reflection: for
every proper word and every non-trivial loop monomial a test function at which the state of its
channel is not zero; the linearly independent families of every dimension; and the charge relation
of the stress channel. -/
def EveryLimitConjunctsAtSignsHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (θ_sign : FullChannelIdx4D → ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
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
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ch := mcGNSChannelState W_sys hpos_sys
          let Ω_f := mcGNSVacuum W_sys hpos_sys
          let ms := mcGNSState W_sys hpos_sys
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
              ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))

/-- **THE STATES AND THE FAMILIES OF EVERY LIMIT, FROM OVERLAPS AT THE LATTICE, AT ANY SIGNS.** For
the channel of every proper word and of every non-trivial loop monomial, a family that contains it
and has a floor of its overlaps at the lattice; the families of the tower at the lattice; and the
charge relation at every limit give the conjuncts of every limit, for the same signs of the time
reflection. -/
theorem everyLimitConjuncts_of_lattice_overlaps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hw : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedPoly4D w))
    (hp : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedLoopPoly4D p))
    (hfam : ChannelFamiliesOfTheTowerAtTheLatticeHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hcharge : ChargeRelationAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K b θ_sign) :
    EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K b θ_sign := by
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j)))
          (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule G L β_cross δβ)
            (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) α m 0) = 0 := by
    intro α m
    have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) b
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
    have hP : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ)
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) =
        freeBaseRenorm4D L F_faith M₁ β_cross δβ K b := hrl.1
    rw [hP]
    exact hrl.2.2.2.2.2.1 α m 0
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    μ hμ S_mix hLat sys hTimeRefl
  have hone : ∀ α : FullChannelIdx4D,
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv α →
      ∃ (r : ℝ) (_ : 0 < r) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ r ^ 2) ∧
        mcGNSChannelState (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
          (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
          (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
          (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) α f ≠ 0 := by
    intro α hα
    obtain ⟨D, αs, i, rfl, R, t, δ, hR, ht, f, hf, βs, gs, hgs, hδ, hfl⟩ := hα
    obtain ⟨-, g, hgc, -, hLI⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
      F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
      hmean0 θ_sign αs βs hR ht hδ hf hgs hfl
      S μ hμ S_mix hLat sys hTimeRefl
    obtain ⟨r, hr, hsupp⟩ := exists_radius (hgc i)
    exact ⟨r, hr, g i, hsupp, hLI.ne_zero i⟩
  refine ⟨fun w hw' ↦ hone _ (hw w hw'), fun p hp' ↦ hone _ (hp p hp'), fun D ↦ ?_,
    hcharge hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    μ hμ S_mix hLat sys hTimeRefl⟩
  obtain ⟨w, p, hw', hp', hdim, ⟨R, t, δ, hR, ht, f, hf, βs, gs, hgs, hδ, hfl⟩,
    ⟨R', t', δ', hR', ht', f', hf', βs', gs', hgs', hδ', hfl'⟩⟩ := hfam D
  obtain ⟨h1, g, -, hvac, h2⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
    F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    hmean0 θ_sign (fun i : Fin D ↦ embedPoly4D (w i)) βs hR ht
    hδ hf hgs hfl S μ hμ S_mix hLat sys hTimeRefl
  obtain ⟨h3, -⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
    F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    hmean0 θ_sign (fun i : Fin D ↦ embedLoopPoly4D (p i)) βs'
    hR' ht' hδ' hf' hgs' hfl' S μ hμ S_mix hLat sys hTimeRefl
  exact ⟨w, p, g, hw', hp', hdim, hvac, h1, h3, h2⟩

/-- The raw field of a channel, centred and scaled by the inverse power of the spacing. -/
abbrev scaledChannel {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D) (m : ℕ) :
    Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  centredShiftScale F_sc.wilsonPlaq (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m)

/-- **THE REFLECTION ASYMPTOTICS OF A TOWER**, for the signs `θ_sign`: the mixed Schwinger functions
of the scaled raw fields and of their partners under the reflection of a cell have the same limits
at every tuple of channels. -/
def ReflectionAsymptoticsHyp {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ) : Prop :=
  ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
            (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m)) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv (αs i) m) F_s.1)
      atTop (𝓝 0)

/-- **A FLOOR OF THE REFLECTED PAIR OF A FIELD** at the sign `s`: a test function supported at
positive times at which, at all large rungs, `s` times the two-point function of the field and its
reflection is at least one positive number. -/
def ReflectedPairFloorHyp {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (s : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) : Prop :=
  ∃ (R t v : ℝ) (f : SchwartzMap Spacetime4 ℂ) (hR : 0 < R) (ht : 0 < t), 0 < v ∧
    ∃ (hf_bdd : ∀ y : Spacetime4, f y ≠ 0 → euclidNormSq4 y ≤ R ^ 2)
      (hf_pos : ∀ y : Spacetime4, f y ≠ 0 → t ≤ y 0),
      ∀ᶠ m : ℕ in atTop,
        v ≤ s * (latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ m, φ m]
          (reflPairOffDiag R hR t ht f hf_bdd hf_pos).1).re

/-- **THE BOUNDS ALONG THE SCHEDULE FROM THE STATEMENTS OF ONE TOWER, AT SECTORS OF ANY RANKS.**
For a simply connected compact simple group and a carrier with its Killing ratio: a tower with
polynomially bounded multipliers and a non-zero limit of its trace mixing, any exponents, and any
division of the channels above the tags into the components of tensors. The bound of the annulus
conditionals, the reflection asymptotics, the rotation conjunct at these ranks, the Ward conjunct,
the floors of the pseudoscalar pair, of the stress pair and of the pair of the difference of two
curvature channels, a linear bound of the exponents of the loop channels, the conjuncts of every
limit and the conjuncts of the expansion give the hypothesis `ReducedTowerBoundsAtSchedule` of the
end theorem. -/
theorem reducedTowerBounds_of_statements_at_ranks
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hrefl : ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K b)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K b
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K b p_uv) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀
    _ _ _ _ _ hmatch_β _ hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hrat1 : killingCouplingRatio F_sc L = 1 := by
    unfold killingCouplingRatio
    rw [hcR]
    exact div_self (killingRatio_pos L).ne'
  have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ := by
    funext m
    have hm := hmatch_β m
    rw [hrat1, one_mul, add_zero] at hm
    exact hm.symm
  subst hβ_eq
  have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
    unfold cAFCube
    have hkL : 0 < killingRatio L := killingRatio_pos L
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
    have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
    positivity
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, h13⟩ := hb
  have h43 := hlim hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h44, h45, h46⟩ := hexp hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨R_0mp, t_0mp, v_0mp, f_0mp, h40⟩ := hf0
  obtain ⟨R_st, t_st, v_st, f_st, h41⟩ := hf1
  obtain ⟨R_w, t_w, v_w, f_w, h42⟩ := hf2
  obtain ⟨h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  refine ⟨freeBaseRenorm4D L F_faith M₁ β_cross δβ K b, z_tr, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, c_p_uv, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hpl, h14, h15, hrefl,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    hrot, hward, h40, h41, h42, h43, h44, h45, ?_⟩
  intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt j1 j2 j3 j4 j5 j6 j7
  obtain ⟨ε_ope, hε0, hev⟩ :=
    h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt j1 j2 j3 j4 j5 j6 j7
  refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
  have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a' b') z) =
      (if a' = .scalar0pp ∧ b' = .scalar0pp then
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
      else offScalarIdentityC a' b' z) := by
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid]
  exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

end Statements

/-! ## Section 2. The bounds along the schedule on the tower of scalar loop rows -/

section Reindex

theorem wiredExponent_wireChannel (p_uv : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D) :
    wiredExponent p_uv (wireChannel α) = p_uv α := by
  rcases α with t | w | p | p
  · rfl
  · rfl
  · exact wiredExponent_shiftLoop p_uv p
  · rfl

/-- The sign of the time reflection does not read the empty trace. -/
theorem kroneckerThetaSign_wireChannel {Higher : Type} {higherRank : Higher → ℕ}
    (emb : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hsl : ∀ p : ClosedLoopPoly4D, kroneckerThetaSign emb (embedLoopPoly4D p) = 1)
    (α : FullChannelIdx4D) :
    kroneckerThetaSign emb (wireChannel α) = kroneckerThetaSign emb α := by
  rcases α with t | w | p | p
  · rfl
  · rfl
  · exact (hsl (shiftLoop p)).trans (hsl p).symm
  · rfl

/-- The exponents of the wired tower with the curvature tags at `4`, then at `q`. -/
theorem withCurvExponent_wiredExponent {p_uv : FullChannelIdx4D → ℕ} {q : ℕ}
    (hq : ∀ a b c d' : Fin 4, p_uv (embedTag4D (.curvQuad a b c d')) = q) :
    withCurvExponent (wiredExponent (withCurvExponent p_uv 4)) q = wiredExponent p_uv := by
  funext α
  rcases α with t | w | p | p
  · cases t with
    | curvQuad a b c d' => exact (hq a b c d').symm
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
  · rfl
  · rfl
  · rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

section Wired

variable (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
  {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
  (β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
  (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
  (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) (p_uv : FullChannelIdx4D → ℕ)

/-- **THE BOUND OF THE ANNULUS CONDITIONALS PASSES FROM THE WIRED TOWER TO THE TOWER OF SCALAR LOOP
ROWS**: every channel of the second is a channel of the first. -/
theorem annulusBound_of_wired [SimplyConnectedSpace G]
    (h : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) (wiredExponent p_uv)) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) p_uv := by
  obtain ⟨γ, Mm, r, Lw, c, h1, h2, h3, h4, h5⟩ := h
  refine ⟨γ, Mm, r, fun α ↦ Lw (wireChannel α), fun α ↦ c (wireChannel α), h1, h2, h3,
    fun α ↦ h4 _, fun n hn αs δ hδ hδr ↦ ?_⟩
  obtain ⟨C, hC, hev⟩ := h5 n hn (fun i ↦ wireChannel (αs i)) hδ hδr
  refine ⟨C, hC, hev.mono fun m hm σ hσ ↦ ?_⟩
  obtain ⟨Gj, Y, hG, hY, hbd, hint, hM, hcompl⟩ := hm σ hσ
  refine ⟨Gj, Y, hG, hY, fun i U hU ↦ ?_, hint, hM, hcompl⟩
  have h6 := hbd i U hU
  rw [idcRawField_wired, wiredExponent_wireChannel] at h6
  exact h6

/-- **THE REFLECTION ASYMPTOTICS PASS FROM THE WIRED TOWER TO THE TOWER OF SCALAR LOOP ROWS**, at
sectors in which every loop monomial has the sign `1`. -/
theorem reflectionAsymptotics_of_wired {Higher : Type} {higherRank : Higher → ℕ}
    (emb : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hsl : ∀ p : ClosedLoopPoly4D, kroneckerThetaSign emb (embedLoopPoly4D p) = 1)
    (h : ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) (wiredExponent p_uv) (kroneckerThetaSign emb)) :
    ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) p_uv (kroneckerThetaSign emb) := by
  intro n αs F_s
  have h1 := h n (fun i ↦ wireChannel (αs i)) F_s
  have h2 : ∀ (m : ℕ) (i : Fin n),
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K
        (fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
          hℓ M₁ ζs ζp ζT ζW hW) (wiredExponent p_uv) (wireChannel (αs i)) m =
      scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K
        (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
          hℓ M₁ ζs ζp ζT ζW hW) p_uv (αs i) m := by
    intro m i
    unfold scaledChannel
    rw [idcRawField_wired, wiredExponent_wireChannel]
  simp only [h2, kroneckerThetaSign_wireChannel emb hsl] at h1
  exact h1

end Wired

/-- **THE BOUNDS ALONG THE SCHEDULE ON THE TOWER OF SCALAR LOOP ROWS.** For a simply connected
compact simple group and a carrier with its plaquette function and its Killing ratio, along a
two-loop schedule on tori with `K → ∞`: take data `R` of rows with polynomial bounds, four kinds of
curvature rows, a division of the channels above the tags into components of tensors in which every
word and every loop monomial has the sign `1` and the auxiliary rows have the reflection law, and
exponents equal on the curvature tags and at most linear in the dimension on the loop channels. The
bound of the annulus conditionals of the WIRED tower, and for the tower of scalar loop rows the
rotation conjunct at these tensors, the Ward conjunct, the floors of three reflected pairs, the
conjuncts of every limit and the conjuncts of the expansion give the hypothesis
`ReducedTowerBoundsAtSchedule` of the end theorem. The reflection asymptotics are proved, on the
wired tower. -/
theorem reducedTowerBounds_of_scalar_rows [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |β_G m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M₁) d_F)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw F_faith.rep (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (p_uv : FullChannelIdx4D → ℕ) {q : ℕ}
    (hq : ∀ a b c d' : Fin 4, p_uv (embedTag4D (.curvQuad a b c d')) = q) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (T T' : CurvatureRenormTower4D)
    (hT : T = fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
      hℓ M₁ ζs ζp ζT ζW hW)
    (hT' : T' = fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
      hℓ M₁ ζs ζp ζT ζW hW)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T'
      (wiredExponent p_uv))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K T)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K T
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K T p_uv) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith := by
  subst hT hT'
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M₁ 0 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M₁ m
  obtain ⟨hp0, hw0, htr0, -⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L
    F_faith hℓ M₁ K β_G z_diag z_off z_tr R.polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly
    hzd_poly hzo_poly hR.polySub_le
  have hpT := polyBounded_scalarRows (β_G := β_G) (z_diag := z_diag) (z_off := z_off)
    (z_tr := z_tr) (ha_pos := ha) (hβ_pos := hβ_pos) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hp0 hR (ha 0).le hA1
  have hpT' := polyBounded_wiredRows hp0 hpT
  have hwT' := package_wiredRows hw0 higherEquiv.toEmbedding hsw hsl haux
    (p_uv := withCurvExponent p_uv 4) fun _ _ _ _ ↦ rfl
  obtain ⟨hP', hB', htr', hone⟩ :=
    classLaws_withFourKindRows_atBase hpT' hwT' htr0 rfl ζs ζp ζT ζW ha hW hrate q
  rw [withCurvExponent_wiredExponent hq] at hB'
  have hP : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁)
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        ha hβ_pos hzd_pos hzo_pos) hℓ M₁ ζs ζp ζT ζW hW) :=
    ⟨hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2.1, hP'.2.2.2.2.1, hpT.2.2.2.2.2.1,
      hP'.2.2.2.2.2.2⟩
  have hrefl' : ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        ha hβ_pos hzd_pos hzo_pos) hℓ M₁ ζs ζp ζT ζW hW) (wiredExponent p_uv)
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    obtain ⟨γ, Mm, r, Lw, c, h6, h7, h8, h9, h13⟩ := id hb
    intro n αs F_s
    exact hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base F_sc L F_faith hplaq hℓ
      h6 h7 h8 M₁ β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K hK_top _ htr' hP' Lw
      (wiredExponent p_uv) c h9 higherEquiv.toEmbedding _ hone hrate hB' h13 n αs F_s
  intro C₀ hC₀
  exact reducedTowerBounds_of_statements_at_ranks L F_sc hcR hℓ hz_ne M₁ β_cross δβ β_sc K
    F_faith (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
      ha hβ_pos hzd_pos hzo_pos) hℓ M₁ ζs ζp ζT ζW hW) p_uv higherRank higherEquiv hZ_tr hP
    (annulusBound_of_wired L F_sc F_faith hℓ M₁ β_cross δβ K β_G z_diag z_off z_tr R hβ_pos
      hzd_pos hzo_pos ζs ζp ζT ζW hW p_uv hb)
    (reflectionAsymptotics_of_wired L F_sc F_faith hℓ M₁ β_cross δβ K β_G z_diag z_off z_tr R
      hβ_pos hzd_pos hzo_pos ζs ζp ζT ζW hW p_uv higherEquiv.toEmbedding hsl hrefl')
    hrot hward hf0 hf1 hf2 hpl hlim hexp hC₀

end Reindex

end Statements

section Heads

open Aperanton.ChannelFamiliesFromLatticeOverlaps4D

/-! ## Section 3. The heads with a repeated direction -/

section DegenerateHeads

/-- A walk that opens with a plaquette of a repeated direction has the holonomy of the rest. -/
theorem pathHolonomy_degenerate_append {G : Type*} [Group G] {N : Fin 4 → ℕ} (U : Link4D N → G)
    (y : Site4D N) (a : Fin 4) (s : List (Fin 4 × Bool)) :
    pathHolonomy4D U y (icnrPlaqSteps a a ++ s) = pathHolonomy4D U y s := by
  have h1 : y + Pi.single a 1 + Pi.single a 1 - Pi.single a 1 = y + Pi.single a 1 :=
    add_sub_cancel_right _ _
  have h2 : y + Pi.single a 1 - Pi.single a 1 = y := add_sub_cancel_right _ _
  change U (y, a) * (U (y + Pi.single a 1, a) *
    ((U (y + Pi.single a 1 + Pi.single a 1 - Pi.single a 1, a))⁻¹ *
      ((U (y + Pi.single a 1 + Pi.single a 1 - Pi.single a 1 - Pi.single a 1, a))⁻¹ *
        pathHolonomy4D U
          (y + Pi.single a 1 + Pi.single a 1 - Pi.single a 1 - Pi.single a 1) s))) = _
  rw [h1, h2]
  group

/-- The links of the box of side two with the value `g` at the link at the origin in the direction
`3`, and the unit elsewhere. -/
def oneLink {G : Type*} [Group G] (g : G) : Link4D (cube4 (1 + 1)) → G :=
  fun ℓ ↦ if ℓ = (0, 3) then g else 1

/-- The holonomy of these links around the plaquette of the directions `3` and `2` at the origin is
the value `g`. -/
theorem holonomy_oneLink {G : Type*} [Group G] (g : G) :
    pathHolonomy4D (oneLink g) 0 (icnrPlaqSteps 3 2) = g := by
  have h1 : oneLink g (0, 3) = g := ite_eq_left rfl
  have h2 : ∀ y : Site4D (cube4 (1 + 1)), oneLink g (y, 2) = 1 := fun y ↦
    ite_eq_right fun h ↦ absurd (congrArg Prod.snd h) (show (2 : Fin 4) ≠ 3 by decide)
  have h3 : oneLink g (0 + Pi.single 3 1 + Pi.single 2 1 - Pi.single 3 1, 3) = 1 :=
    ite_eq_right fun h ↦ absurd (congrFun (congrArg Prod.fst h) 2) (by decide)
  change oneLink g (0, 3) * (oneLink g (0 + Pi.single 3 1, 2) *
    ((oneLink g (0 + Pi.single 3 1 + Pi.single 2 1 - Pi.single 3 1, 3))⁻¹ *
      ((oneLink g (0 + Pi.single 3 1 + Pi.single 2 1 - Pi.single 3 1 - Pi.single 2 1, 2))⁻¹ *
        1))) = g
  rw [h1, h2, h3, h2, inv_one, one_mul, one_mul, one_mul, mul_one]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- There are two elements of the group with different real parts of the trace. -/
theorem exists_char_re_ne (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ g₁ g₂ : G, (L.carrier.rep.char g₁).re ≠ (L.carrier.rep.char g₂).re := by
  obtain ⟨_, M, U₁, U₂, hne⟩ := (proper_and_nontrivial_power_sequences L (le_refl 1)).2.1
  have h0 : netLoopDisp4D plaqClosedWalk01 = 0 := by
    ext μ
    fin_cases μ <;> decide
  have key : ∀ U : Link4D (cube4 (M + 1)) → G,
      closedLoopMonomial L.carrier.rep (nontrivialLoopPowerPoly 1) 0 U =
        (L.carrier.rep.char (pathHolonomy4D U (0 + idxSite (cube4 (M + 1)) 0)
          plaqClosedWalk01)).re := by
    intro U
    change closedLoopTraceObs L.carrier.rep 0 plaqClosedWalk01 false 0 U * 1 = _
    rw [mul_one]
    unfold closedLoopTraceObs
    rw [ite_eq_left h0]
    rfl
  exact ⟨pathHolonomy4D U₁ (0 + idxSite (cube4 (M + 1)) 0) plaqClosedWalk01,
    pathHolonomy4D U₂ (0 + idxSite (cube4 (M + 1)) 0) plaqClosedWalk01,
    fun h ↦ hne (by rw [key, key, h])⟩

/-- **THE MONOMIAL OF A HEAD WITH A REPEATED DIRECTION IS NOT CONSTANT**: the walk
`figEightHead 1 1 2 3` has the holonomy of the plaquette of the directions `3` and `2`. -/
theorem figEightHead_repeated_nontrivial (L : IsCompactConnectedSimpleLieGroup G) :
    IsNontrivialClosedLoopPoly4D L.carrier.rep (figEightHead 1 1 2 3) := by
  obtain ⟨g₁, g₂, hne⟩ := exists_char_re_ne L
  have h0 : netLoopDisp4D (icnrPlaqSteps 1 1 ++ icnrPlaqSteps 3 2) = 0 := by
    ext μ
    fin_cases μ <;> decide
  have key : ∀ g : G, closedLoopMonomial L.carrier.rep (figEightHead 1 1 2 3) 0 (oneLink g) =
      (L.carrier.rep.char g).re := by
    intro g
    change closedLoopTraceObs L.carrier.rep 0 (icnrPlaqSteps 1 1 ++ icnrPlaqSteps 3 2) false 0
      (oneLink g) * 1 = _
    rw [mul_one]
    unfold closedLoopTraceObs
    rw [ite_eq_left h0]
    change (L.carrier.rep.char (pathHolonomy4D (oneLink g)
      (0 + idxSite (cube4 (1 + 1)) 0) (icnrPlaqSteps 1 1 ++ icnrPlaqSteps 3 2))).re = _
    rw [idxSite_zero', add_zero, pathHolonomy_degenerate_append, holonomy_oneLink]
  refine ⟨⟨List.cons_ne_nil _ _, fun item hitem ↦ ?_⟩, 1, oneLink g₁, oneLink g₂, ?_⟩
  · rw [List.mem_singleton.1 hitem]
    exact ⟨h0, List.cons_ne_nil _ _⟩
  · rw [key, key]
    exact hne

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **THE ROW OF THIS HEAD IN THE REFLECTION PACKAGE IS ZERO** at every field: it is the product of
the curvatures of the directions `1, 1` and `2, 3`. -/
theorem figEight_row_repeated {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (x : Site4D N)
    (U : Link4D N → G) :
    closedLoopPolyCombo R (figEightHead 1 1 2 3) (figEightMix 1 1 2 3) x U = 0 := by
  rw [((curvQuadRaw_all256_cellRefl0_and_loopCombo (N := N) R).2.1 1 1 2 3).2.2.2.2 x U]
  unfold latticeCurvQuadRaw
  rw [sub_self, zero_mul, Matrix.trace_zero, Complex.zero_re, neg_zero]

/-- The mixed two-point function of the zero field with any field is zero. -/
theorem latticeMixedSchwinger_zero_left {s : G → ℝ} (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (a : ℝ) (W : Site4D N → (Link4D N → G) → ℝ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeMixedSchwinger s β N a 2 ![fun _ _ ↦ 0, W] F = 0 := by
  have hcorr : ∀ x : SpacetimeN 2,
      latticeMixedSiteCorr s β N a 2 ![fun _ _ ↦ 0, W] x = 0 := by
    intro x
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have h1 : (fun U : Link4D N → G ↦ ∏ i : Fin 2,
        (![fun _ _ ↦ (0 : ℝ), W] : Fin 2 → Site4D N → (Link4D N → G) → ℝ) i
          (idxSite N (cellIdx a 2 x i)) U) = fun _ ↦ 0 * 0 := by
      funext U
      rw [Fin.prod_univ_two, mul_zero]
      exact zero_mul _
    rw [h1]
    exact (WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N 0 fun _ ↦ 0).trans (zero_mul _)
  rw [latticeMixedSchwinger_apply_siteCorr]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ _)
  rw [hcorr x, Complex.ofReal_zero, mul_zero]

/-- **A CHANNEL WHOSE ROW IS ZERO HAS NO FLOOR OF ITS OVERLAPS**, in no family of channels: its row
in the matrix of the overlaps is zero, and so is the determinant. -/
theorem no_overlap_floor_of_zero_row (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (T : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ) {p : ClosedLoopPoly4D}
    (hrow : ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      closedLoopPolyCombo L.carrier.rep p (T.loopPolyMix p m) x U = 0) :
    ¬ ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      (embedLoopPoly4D p) := by
  rintro ⟨D, αs, i, hi, R, t, δ, hR, ht, f, hf, βs, gs, hgs, hδ, hev⟩
  have hz : ∀ m : ℕ, loopRowField L M₁ β_cross δβ K T p m = fun _ _ ↦ 0 := by
    intro m
    have h : closedLoopPolyCombo L.carrier.rep p (T.loopPolyMix p m) =
        fun (_ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (_ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦ (0 : ℝ) :=
      funext fun x ↦ funext fun U ↦ hrow m x U
    unfold loopRowField
    rw [h]
    funext x U
    have h0 : fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (fun (_ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (_ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦ (0 : ℝ)) = 0 := by
      unfold fieldMean
      have h1 := WilsonTimeSymmetries4D.ymExpect4D_const_mul G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) 0 fun _ ↦ 0
      simp only [zero_mul] at h1
      exact h1
    unfold centredShiftScale aff
    rw [h0, sub_zero, mul_zero]
  obtain ⟨m, hm1, hm2⟩ := (hev.and (eventually_ge_atTop (idcSwitchLevel
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) (embedLoopPoly4D p)))).exists
  have hraw := raw_loop L ℓ_conf M₁ β_cross δβ K F_faith hℓ T p_uv p hm2
  rw [hz m, ← hplaq] at hraw
  rw [Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_, norm_zero] at hm1
  · exact absurd hm1 (not_le.2 hδ)
  · rw [Matrix.of_apply, hi, hraw]
    exact latticeMixedSchwinger_zero_left _ _ _ _

/-- **ON EVERY TOWER WITH THE ROWS OF THE REFLECTION PACKAGE AT THE HEADS, THE FLOOR OF THE OVERLAPS
CANNOT BE ASKED OF EVERY HEAD.** The head `figEightHead 1 1 2 3` is a loop monomial that is not
constant; its row in the package is zero at every field; so its channel has no floor of its overlaps
in no family of channels. A statement that asks a floor of every head that is not constant holds on
no such tower. On the tower of scalar loop rows the rows of all loop monomials are scalars with the
entries of the powers of the Laplacian, and the floors are proved for every loop monomial. -/
theorem no_overlap_floor_at_every_head (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (T : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ)
    (hT : ∀ m : ℕ, T.loopPolyMix (figEightHead 1 1 2 3) m = figEightMix 1 1 2 3) :
    ¬ ∀ p : ClosedLoopPoly4D, IsLoopHead p → IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedLoopPoly4D p) := fun h ↦
  no_overlap_floor_of_zero_row L F_sc hplaq F_faith hℓ M₁ β_cross δβ K T p_uv
    (fun m x U ↦ by
      rw [hT m]
      exact figEight_row_repeated L.carrier.rep x U)
    (h _ (Or.inl ⟨1, 1, 2, 3, rfl, by decide, by decide, by decide, by decide⟩)
      (figEightHead_repeated_nontrivial L))

end DegenerateHeads

end Heads

section EndTheorem

open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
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
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower su2LoopSubTower_classLaws)

open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)

/-! ## Section 4. The entries of the powers of the Laplacian in the lists of SU(2) -/

/-- Two families of lists, one after the other. -/
def withEntries {α : Type} (S E : α → ℕ → List (ℝ × α)) : α → ℕ → List (ℝ × α) :=
  fun w m ↦ S w m ++ E w m

/-- **THE ENTRIES OF THE WORD ROWS** for the coefficients `cw`: at the word `w` the steps of the
power `wordOrder w` of the lattice Laplacian. -/
def wordLapEntry (ℓ_conf : ℝ) (M : ℕ) [NeZero M] (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) :
    DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D) :=
  fun w m ↦ lapWords (wordOrder w)
    (lapCoefficient L₂ ℓ_conf M (wordOrder w) (wordMultiplier ℓ_conf M w m) (cw w m) m)

/-- **THE ENTRIES OF THE LOOP ROWS** for the coefficients `cl`: at the loop monomial `p` the steps
of the power `loopOrder p` of the lattice Laplacian. -/
def loopLapEntry (ℓ_conf : ℝ) (M : ℕ) [NeZero M] (ζL cl : ClosedLoopPoly4D → ℕ → ℝ) :
    ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D) :=
  fun p m ↦ lapLoops (loopOrder p)
    (lapCoefficient L₂ ℓ_conf M (loopOrder p) (loopMultiplier ℓ_conf M ζL p m) (cl p m) m)

/-- **THE LISTS WITH THE ENTRIES OF THE POWERS KEEP THEIR POLYNOMIAL BOUNDS.** For coefficients that
are zero or one, when the inverse factors of the loop multipliers have polynomial bounds. -/
theorem polyBounds_withLapEntries {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M : ℕ) [NeZero M]
    {polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)}
    {loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)}
    {ζL : ClosedLoopPoly4D → ℕ → ℝ} (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hζL_low : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (ζL p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {cw : DisplacedPlaqMonomial4D → ℕ → ℝ} (hcw : ∀ w m, cw w m = 0 ∨ cw w m = 1)
    {cl : ClosedLoopPoly4D → ℕ → ℝ} (hcl : ∀ p m, cl p m = 0 ∨ cl p m = 1) :
    (∀ w : DisplacedPlaqMonomial4D, ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((withEntries polySub (wordLapEntry ℓ_conf M cw) w m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s) ∧
    (∀ p : ClosedLoopPoly4D, ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((withEntries loopSub (loopLapEntry ℓ_conf M ζL cl) p m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have ha0 := twoLoopSpacing_le_first hℓ M
  have hpow : ∀ (k m : ℕ), ((twoLoopSpacing ℓ_conf M m)⁻¹ ^ k)⁻¹ ≤
      twoLoopSpacing ℓ_conf M 0 ^ k := by
    intro k m
    rw [inv_pow, inv_inv]
    exact pow_le_pow_left₀ (ha m).le (ha0 m) k
  have hmul : ∀ (j : ℕ) (κ : ℕ → ℝ), (∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
      |κ m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q) → ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
        16 ^ j * |κ m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q := by
    rintro j κ ⟨C, q, hC, h⟩
    refine ⟨16 ^ j * C, q, mul_nonneg (by positivity) hC, fun m ↦ ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h m) (by positivity)
  refine ⟨fun w ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨C, q, hC, h⟩ := polyBound_add ha ha0 (hsub_poly w)
      (hmul (wordOrder w) _ (lapCoefficient_poly L₂ ℓ_conf M hℓ (wordOrder w)
        (Z := wordMultiplier ℓ_conf M w) (fun m ↦ pow_pos (inv_pos.2 (ha m)) _)
        ⟨twoLoopSpacing ℓ_conf M 0 ^ canonicalReflWiredPUV (embedPoly4D w), 0,
          pow_nonneg (ha 0).le _, fun m ↦ by
            rw [pow_zero, mul_one]
            exact hpow _ m⟩ (hcw w)))
    refine ⟨C, q, hC, fun m ↦ le_trans (le_of_eq ?_) (h m)⟩
    unfold withEntries
    rw [List.map_append, List.sum_append]
    exact congrArg (fun r : ℝ ↦ ((polySub w m).map fun r ↦ |r.1|).sum + r)
      (sum_abs_lapWords _ _)
  · obtain ⟨C₁, q₁, hC₁, h₁⟩ := hζL_low p
    obtain ⟨C, q, hC, h⟩ := polyBound_add ha ha0 (hloopsub_poly p)
      (hmul (loopOrder p) _ (lapCoefficient_poly L₂ ℓ_conf M hℓ (loopOrder p)
        (Z := loopMultiplier ℓ_conf M ζL p)
        (fun m ↦ mul_pos (hζL p m) (pow_pos (inv_pos.2 (ha m)) _))
        ⟨C₁ * twoLoopSpacing ℓ_conf M 0 ^ canonicalReflWiredPUV (embedLoopPoly4D p), q₁,
          mul_nonneg hC₁ (pow_nonneg (ha 0).le _), fun m ↦ by
            rw [mul_inv]
            refine (mul_le_mul (h₁ m) (hpow _ m)
              (inv_nonneg.2 (pow_nonneg (inv_nonneg.2 (ha m).le) _))
              (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.2 (ha m).le) _))).trans (le_of_eq ?_)
            ring⟩ (hcl p)))
    refine ⟨C, q, hC, fun m ↦ le_trans (le_of_eq ?_) (h m)⟩
    unfold withEntries
    rw [List.map_append, List.sum_append]
    exact congrArg (fun r : ℝ ↦ ((loopSub p m).map fun r ↦ |r.1|).sum + r)
      (sum_abs_lapLoops _ _)

/-! ## Section 5. The rows of SU(2) with the entries of the powers of the Laplacian -/

/-- **THE DATA WITH THE ENTRIES OF THE POWERS OF THE LATTICE LAPLACIAN** at the coefficients `cw` of
the words and `cl` of the loop monomials: the lists of the data, then the steps of the powers
`wordOrder w` and `loopOrder p` of the lattice Laplacian of the plaquette. -/
def RowData.withLap (R : RowData) (ℓ_conf : ℝ) (M : ℕ) [NeZero M]
    (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ) : RowData :=
  { R with
    polySub := withEntries R.polySub (wordLapEntry ℓ_conf M cw)
    loopSub := withEntries R.loopSub (loopLapEntry ℓ_conf M R.loopFactor cl) }

/-- The data with these entries keep their polynomial bounds, at coefficients that are zero or one.
-/
theorem polyBounded_withLap {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M : ℕ) [NeZero M] {R : RowData}
    {d_aux : ℕ} (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M) d_aux)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {cw : DisplacedPlaqMonomial4D → ℕ → ℝ} (hcw : ∀ w m, cw w m = 0 ∨ cw w m = 1)
    {cl : ClosedLoopPoly4D → ℕ → ℝ} (hcl : ∀ p m, cl p m = 0 ∨ cl p m = 1) :
    (R.withLap ℓ_conf M cw cl).PolyBounded (twoLoopSpacing ℓ_conf M) d_aux := by
  obtain ⟨h1, h2⟩ := polyBounds_withLapEntries hℓ M R.loopFactor_pos hR.polySub_le hR.loopSub_le
    hlow hcw hcl
  exact ⟨h1, h2, hR.loopFactor_le, hR.aux_le⟩

/-- **THE TOWER OF SU(2) WITH A SCALAR ROW AT EVERY LOOP MONOMIAL**, on the spacing and the
couplings of the two-loop schedule of a cold schedule, with the stress factors `z_diag` and
`z_off`, the trace mixing `z_tr` and the data `R`. -/
def su2ScalarTower {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F₂ M b e) (z_diag z_off z_tr : ℕ → ℝ) (R : RowData)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  scalarRowsTower (twoLoopSpacing ℓ_conf M) (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr
    R (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m)
    hzd_pos hzo_pos

/-- **THE WIRED TOWER OF SU(2)** for the same data: the raw fields of the tower above, the rows of
the heads that the reflection of the curvature channels reads, and the zero row elsewhere. -/
def su2WiredTower {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F₂ M b e) (z_diag z_off z_tr : ℕ → ℝ) (R : RowData)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  wiredRowsTower (twoLoopSpacing ℓ_conf M) (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr
    R (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m)
    hzd_pos hzo_pos

section Rows

variable {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
  (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (z_diag z_off z_tr : ℕ → ℝ) (R : RowData)
  (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
  (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) (p_uv : FullChannelIdx4D → ℕ)

/-- **THE CHANNEL OF A WORD**: from its switch level on, the scaled raw field of the channel of a
word that is not empty is the field of its row without the entries, plus the coefficient times the
field of the power `wordOrder w`. -/
theorem su2_word_field (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ)
    {w : DisplacedPlaqMonomial4D} (hw : w ≠ []) :
    ∀ᶠ m : ℕ in atTop,
      centredShiftScale su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (p_uv (embedPoly4D w)))
        (twoLoopBetaSchedule SU2Group L₂ b e m) (cube4 (twoLoopTorusSide M K m))
        (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K
          (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
            (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW)) p_uv
          (embedPoly4D w) m) =
      fun x U ↦ wordRowField L₂ M b e K (su2ScalarTower hℓ hcs z_diag z_off z_tr R
          hzd_pos hzo_pos) w m x U +
        cw w m * lapRowField L₂ ℓ_conf M b e K (wordOrder w) m x U := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  filter_upwards [eventually_ge_atTop (idcSwitchLevel (freeBaseRenorm4D L₂ F₂ M b e K
    (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
      (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW)) (embedPoly4D w))] with m hm
  rw [raw_word L₂ ℓ_conf M b e K F₂ hℓ _ p_uv w hm]
  refine wordRowField_add_lap L₂ ℓ_conf M b e K (j := wordOrder w)
    (κ := lapCoefficient L₂ ℓ_conf M (wordOrder w) (wordMultiplier ℓ_conf M w m) (cw w m) m)
    rfl ?_
    (mul_lapCoefficient L₂ ℓ_conf M (pow_pos (inv_pos.2 (ha m)) _).ne' (wordOrder w) (cw w m)
      (ha m).ne')
  change (hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).polyMix w m ++
      expandSignedPermPlaqList (tunedPlaqSubValid w (R.polySub w m ++ lapWords (wordOrder w) _)) =
    ((hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M) ha).polyMix w m ++
      expandSignedPermPlaqList (tunedPlaqSubValid w (R.polySub w m))) ++
      expandSignedPermPlaqList (lapWords (wordOrder w) _)
  rw [tunedPlaqSubValid_append_lapWords hw (wordOrder_succ_le w), expandSignedPermPlaqList_append,
    List.append_assoc]

/-- **THE CHANNEL OF A LOOP MONOMIAL.** The same for EVERY loop monomial that is not constant. -/
theorem su2_loop_field (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ)
    {p : ClosedLoopPoly4D}
    (hp : IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p) :
    ∀ᶠ m : ℕ in atTop,
      centredShiftScale su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (p_uv (embedLoopPoly4D p)))
        (twoLoopBetaSchedule SU2Group L₂ b e m) (cube4 (twoLoopTorusSide M K m))
        (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K
          (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
            (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW)) p_uv
          (embedLoopPoly4D p) m) =
      fun x U ↦ loopRowField L₂ M b e K (su2ScalarTower hℓ hcs z_diag z_off z_tr R
          hzd_pos hzo_pos) p m x U +
        cl p m * lapRowField L₂ ℓ_conf M b e K (loopOrder p) m x U := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  filter_upwards [eventually_ge_atTop (idcSwitchLevel (freeBaseRenorm4D L₂ F₂ M b e K
    (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
      (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW)) (embedLoopPoly4D p))]
    with m hm
  rw [raw_loop L₂ ℓ_conf M b e K F₂ hℓ _ p_uv p hm]
  refine loopRowField_add_lap L₂ ℓ_conf M b e K (j := loopOrder p)
    (κ := lapCoefficient L₂ ℓ_conf M (loopOrder p) (loopMultiplier ℓ_conf M R.loopFactor p m)
      (cl p m) m)
    rfl ?_
    (mul_lapCoefficient L₂ ℓ_conf M
      (mul_pos (R.loopFactor_pos p m) (pow_pos (inv_pos.2 (ha m)) _)).ne'
      (loopOrder p) (cl p m) (ha m).ne')
  change genericLoopMix p ++
      expandSignedPermLoopList (tunedLoopSubValid p (R.loopSub p m ++ lapLoops (loopOrder p) _)) =
    (genericLoopMix p ++ expandSignedPermLoopList (tunedLoopSubValid p (R.loopSub p m))) ++
      expandSignedPermLoopList (lapLoops (loopOrder p) _)
  rw [tunedLoopSubValid_append_lapLoops hp.1.1
      (loopOrder_add_five_le su2IsCompactConnectedSimpleLieGroup.carrier.rep hp),
    expandSignedPermLoopList_append, List.append_assoc]

end Rows

/-- **THE STATES OF THE WORDS, OF ALL LOOP MONOMIALS, AND OF INDEPENDENT FAMILIES IN EVERY NUMBER,
FROM THE SECOND PREMISE.** Along a cold schedule of the defining carrier of SU(2), from the second
premise with moment bounds: there are coefficients `cw`, `cl`, each zero or one at every rung, such
that on the tower of scalar loop rows whose lists hold, for every word `w` and every loop monomial
`p`, the steps of the powers `wordOrder w` and `loopOrder p` of the lattice Laplacian at these
coefficients: the channel of every proper word and of EVERY loop monomial that is not constant has a
floor of its overlaps at the lattice, and in every dimension `D` the `D` channels of the words
`famWord` and the `D` channels of the loop monomials `famLoop` have a floor of the determinant of
their overlaps. -/
theorem su2_states_of_scalar_rows {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ)
    (h2A : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ (T : CurvatureRenormTower4D),
        T = su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos →
        ∀ (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) (p_uv : FullChannelIdx4D → ℕ),
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
            (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) p_uv (embedPoly4D w)) ∧
        (∀ p : ClosedLoopPoly4D,
          IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
          ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
            (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) p_uv (embedLoopPoly4D p)) ∧
        ChannelFamiliesOfTheTowerAtTheLatticeHyp L₂ F₂ F₂ ℓ_conf M b e K
          (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) p_uv := by
  obtain ⟨ρ, t, v₀, hρ, ht, f, hf, hv₀, hfl⟩ :=
    exists_scalar_floor L₂ ℓ_conf M b e K F₂ rfl rfl hℓ h2A
  choose Rf tf vf hRf htf ff hff gs hgs hvf hflf using fun D : ℕ ↦
    exists_independent_floor L₂ ℓ_conf M b e K F₂ rfl rfl hℓ h2A D
  choose cw₀ hcw₀ using fun w : DisplacedPlaqMonomial4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (wordRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) w)
      (reflPairOf hρ ht hf hf).1
  choose cl₀ hcl₀ using fun p : ClosedLoopPoly4D ↦
    exists_alignedCoefficient L₂ ℓ_conf M b e K (loopRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) p)
      (reflPairOf hρ ht hf hf).1
  choose cwf hcwf using fun D : ℕ ↦ exists_alignedFamily L₂ ℓ_conf M b e K
    (fun i : Fin D ↦ wordRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) (famWord ⟨D, i⟩))
    (fun j ↦ (reflPairOf (hRf D) (htf D) (hff D) (hgs D j)).1)
  choose clf hclf using fun D : ℕ ↦ exists_alignedFamily L₂ ℓ_conf M b e K
    (fun i : Fin D ↦ loopRowField L₂ M b e K
      (su2ScalarTower hℓ hcs z_diag z_off z_tr R hzd_pos hzo_pos) (famLoop ⟨D, i⟩))
    (fun j ↦ (reflPairOf (hRf D) (htf D) (hff D) (hgs D j)).1)
  obtain ⟨cw, hcw, hcw'⟩ : ∃ cw : DisplacedPlaqMonomial4D → ℕ → ℝ,
      (∀ (D : ℕ) (i : Fin D) (m : ℕ), cw (famWord ⟨D, i⟩) m = cwf D m i) ∧
      ∀ w, (¬ ∃ i, famWord i = w) → cw w = cw₀ w :=
    ⟨Function.extend famWord (fun i m ↦ cwf i.1 m i.2) cw₀, fun D i m ↦
      congrFun (famWord_injective.extend_apply (fun i m ↦ cwf i.1 m i.2) cw₀ ⟨D, i⟩) m,
      fun w h ↦ Function.extend_apply' _ _ _ h⟩
  obtain ⟨cl, hcl, hcl'⟩ : ∃ cl : ClosedLoopPoly4D → ℕ → ℝ,
      (∀ (D : ℕ) (i : Fin D) (m : ℕ), cl (famLoop ⟨D, i⟩) m = clf D m i) ∧
      ∀ p, (¬ ∃ i, famLoop i = p) → cl p = cl₀ p :=
    ⟨Function.extend famLoop (fun i m ↦ clf i.1 m i.2) cl₀, fun D i m ↦
      congrFun (famLoop_injective.extend_apply (fun i m ↦ clf i.1 m i.2) cl₀ ⟨D, i⟩) m,
      fun p h ↦ Function.extend_apply' _ _ _ h⟩
  refine ⟨cw, cl, fun w m ↦ ?_, fun p m ↦ ?_, ?_⟩
  · by_cases h : ∃ i, famWord i = w
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      rw [hcw]
      exact (hcwf D m).1 i
    · rw [hcw' w h]
      exact (hcw₀ w m).1
  · by_cases h : ∃ i, famLoop i = p
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      rw [hcl]
      exact (hclf D m).1 i
    · rw [hcl' p h]
      exact (hcl₀ p m).1
  intro T hT ζs ζp ζT ζW hW p_uv
  subst hT
  have hwf : ∀ D : ℕ, ChannelOverlapFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
        hℓ M ζs ζp ζT ζW hW) p_uv (fun i : Fin D ↦ embedPoly4D (famWord ⟨D, i⟩)) := by
    intro D
    refine family_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv _ (hRf D) (htf D) (hff D)
      (hgs D) (hvf D) (hflf D) (fun i ↦ continuous_wordRowField L₂ M b e K _ _) (hcwf D)
      fun i ↦ ?_
    filter_upwards [su2_word_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
      p_uv cw cl (famWord_proper ⟨D, i⟩).1] with m hm
    refine hm.trans ?_
    funext x U
    rw [hcw, wordOrder_famWord]
  have hlf : ∀ D : ℕ, ChannelOverlapFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
        hℓ M ζs ζp ζT ζW hW) p_uv (fun i : Fin D ↦ embedLoopPoly4D (famLoop ⟨D, i⟩)) := by
    intro D
    refine family_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv _ (hRf D) (htf D) (hff D)
      (hgs D) (hvf D) (hflf D) (fun i ↦ continuous_loopRowField L₂ M b e K _ _) (hclf D)
      fun i ↦ ?_
    filter_upwards [su2_loop_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
      p_uv cw cl (famLoop_nontrivial L₂ ⟨D, i⟩)] with m hm
    refine hm.trans ?_
    funext x U
    rw [hcl, loopOrder_famLoop]
  refine ⟨fun w hw ↦ ?_, fun p hp ↦ ?_, fun D ↦ ?_⟩
  · by_cases h : ∃ i, famWord i = w
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      exact ⟨D, _, i, rfl, hwf D⟩
    · refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedPoly4D w) hρ ht
        hf hv₀ hfl (continuous_wordRowField L₂ M b e K _ w) (hcw₀ w) ?_
      filter_upwards [su2_word_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
        p_uv cw cl hw.1] with m hm
      refine hm.trans ?_
      funext x U
      rw [hcw' w h, wordOrder_of_ne h, lapRowField_zero]
  · by_cases h : ∃ i, famLoop i = p
    · obtain ⟨⟨D, i⟩, rfl⟩ := h
      exact ⟨D, _, i, rfl, hlf D⟩
    · refine channel_floor_of_aligned L₂ ℓ_conf M b e K F₂ F₂ rfl hℓ _ p_uv (embedLoopPoly4D p) hρ
        ht hf hv₀ hfl (continuous_loopRowField L₂ M b e K _ p) (hcl₀ p) ?_
      filter_upwards [su2_loop_field hℓ hcs K z_diag z_off z_tr R hzd_pos hzo_pos ζs ζp ζT ζW hW
        p_uv cw cl hp] with m hm
      refine hm.trans ?_
      funext x U
      rw [hcl' p h, loopOrder_of_ne h, lapRowField_zero]
  · refine ⟨fun i ↦ famWord ⟨D, i⟩, fun i ↦ famLoop ⟨D, i⟩, fun i ↦ famWord_proper _,
      fun i ↦ famLoop_nontrivial L₂ _, fun i ↦ ⟨?_, ?_⟩, hwf D, hlf D⟩
    · exact ((Nat.le_succ D).trans_eq (List.length_replicate (n := D + 1)).symm).trans
        (fullChanDim4D_poly_ge_length (famWord ⟨D, i⟩)).1
    · exact ((Nat.le_succ D).trans_eq (List.length_replicate (n := D + 1)).symm).trans
        (fullChanDim4D_loop_ge_length (famLoop ⟨D, i⟩)).1

/-! ## Section 6. The end theorem of SU(2) on the tower of scalar loop rows -/

/-- **THE END THEOREM OF SU(2) WITH EVERY STATE PROVED.** Take a cold schedule of the defining
carrier of SU(2); the second premise with the midpoint clause, the steps of the two-point function
and the steps of the smeared numbers of the four-point member, along its schedule of two loops on
the tori of a `K` with `m ≤ K m`; stress factors, a trace mixing with a non-zero limit and data `R`
of rows, with polynomial bounds; a division of the channels above the tags into components of
tensors of any ranks, in which words and loop monomials have the sign `1` and the auxiliary rows
have the reflection law; four kinds of curvature rows; exponents with the value `4` at the
pseudoscalar tag and at the stress tag `(0, 1)`, equal on the curvature tags, at most linear in the
dimension on the loop channels and free elsewhere; and the steps of the pseudoscalar pair, of the
stress pair and of the pair of the difference field.

THERE ARE COEFFICIENTS `cw`, `cl`, EACH ZERO OR ONE AT EVERY RUNG, such that on the tower `T` whose
lists hold the steps of the powers of the lattice Laplacian at these coefficients, the joint excess
variance of the raw fields of its wired tower `T'`, and for `T` the rotation conjunct at these
tensors, the Ward conjunct, the charge relation and the conjuncts of the expansion give
`GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2).
The state of the channel of every proper word and of every loop monomial that is not constant, the
independent families in every number, the floors of the three reflected pairs and the reflection
asymptotics are proved. The channels of the third conclusion, the loops in the faithful carrier,
are the channels of the loop monomials, whose rows keep the monomial with the coefficient one. -/
theorem su2_complete_of_cold_schedule_on_scalar_loop_rows
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {q : ℕ}
    (hq : ∀ a b c d' : Fin 4, p_uv (embedTag4D (.curvQuad a b c d')) = q) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T T' : CurvatureRenormTower4D,
        T = fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW →
        T' = fourKindRowsOn (su2WiredTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) (wiredExponent p_uv) c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T')
            (wiredExponent p_uv)) r_UV γ_lf C_v D →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_scalar_rows hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T T' hT hT' c_weib hcweib r_UV γ_lf C_v D hr hγ hCv hD hjoint hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst _ rfl ζs ζp ζT ζW hW p_uv
  rw [← hT] at hwords hloops hfam
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    rw [hT]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    rw [hT]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    rw [hT]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  obtain ⟨hG, ⟨Q⟩, -⟩ := complete_of_cold_schedule_annulus_orders_and_reduced_tower L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBounds_of_scalar_rows L₂ F₂ rfl rfl hℓ hz_ne M b e _ K hKtop F₂
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      (polyBounded_withLap hℓ M hR hlow hcw hcl) ζs ζp ζT ζW hW hrate higherRank higherEquiv
      hsw hsl haux p_uv hq hpl T T' hT hT'
      (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop T' (wiredExponent p_uv)
        hcweib hr hγ hCv hD hjoint)
      hrot hward hg0 hg1 hg2 hlim hexp)
  exact ⟨hG, ⟨Q⟩, ⟨clayComplete_to_faithful L₂ su2_carrier_faithful Q⟩⟩

/-- **THE END THEOREM OF SU(2) WITH TENSORS OF EVERY RANK ON THE AUXILIARY LOOPS.** The theorem
above on the data `tensorRowData`: free lists of the words and of the loop monomials and free
factors; a division `e₀` of the auxiliary loops into components of tensors of the ranks `r`; for
every tensor a list of seeds at every rung, each a coefficient, a loop monomial and a component,
and one factor. The laws of these rows and of their sectors are theorems: every word and every loop
monomial is a scalar, the auxiliary rows are the components of their tensors under the signed
permutations, and the polynomial bounds are those of the lists, of the factors and of the seeds. -/
theorem su2_complete_of_cold_schedule_on_scalar_loop_rows_and_tensor_rows
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {H : Type} {r : H → ℕ} (e₀ : (Σ h : H, Fin (4 ^ r h)) ≃ ClosedLoopPoly4D)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (loopFactor : ClosedLoopPoly4D → ℕ → ℝ) (hloop : ∀ p m, 0 < loopFactor p m)
    (seeds : ∀ h : H, ℕ → List (TensorSeed (r h))) (ρ : H → ℕ)
    (hρ : ∀ (h : H) (m : ℕ), ∀ s ∈ seeds h m, loopPolyRadius s.2.1 ≤ ρ h)
    (blockFactor : H → ℕ → ℝ) (hblock : ∀ h m, 0 < blockFactor h m)
    (hS1 : ∀ w : DisplacedPlaqMonomial4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((polySub w m).map fun r ↦ |r.1|).sum ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS2 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((loopSub p m).map fun r ↦ |r.1|).sum ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS3 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      loopFactor p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS4 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      blockFactor h m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hS5 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((seeds h m).map fun s ↦ |s.1| *
        (max 1 (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ^ s.2.1.length).sum ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {q : ℕ}
    (hq : ∀ a b c d' : Fin 4, p_uv (embedTag4D (.curvQuad a b c d')) = q) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T T' : CurvatureRenormTower4D,
        T = fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          ((tensorRowData e₀ polySub loopSub loopFactor hloop seeds ρ hρ blockFactor
            hblock).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW →
        T' = fourKindRowsOn (su2WiredTower hℓ hcs z_diag z_off z_tr
          ((tensorRowData e₀ polySub loopSub loopFactor hloop seeds ρ hρ blockFactor
            hblock).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) (wiredExponent p_uv) c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T')
            (wiredExponent p_uv)) r_UV γ_lf C_v D →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv (blockRank r) (blockEquiv e₀) →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign ((blockEquiv e₀)).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
        Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) :=
  su2_complete_of_cold_schedule_on_scalar_loop_rows hℓ hz_ne hcs K hK h2A z_diag z_off z_tr
    hzd_pos hzo_pos hz_lo hzo_lo hZ_tr hzd_poly hzo_poly
    (tensorRowData e₀ polySub loopSub loopFactor hloop seeds ρ hρ blockFactor hblock)
    (polyBounded_tensorRowData (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
      ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 0).le
      (fun m ↦ by
        rw [← div_eq_mul_inv,
          le_div_iff₀ ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 m), one_mul]
        exact twoLoopSpacing_le_first hℓ M m)
      _ hS1 hS2 hS3 hS4 hS5)
    hlow (blockRank r) (blockEquiv e₀) (blockSign_word e₀) (blockSign_loop e₀)
    (auxReflectionLaw_tensorRowData _) ζs ζp ζT ζW hW hrate p_uv hp0 hp1 hq hpl h0 h1 h2

end EndTheorem

end

end Aperanton.ScalarLoopRows4D
