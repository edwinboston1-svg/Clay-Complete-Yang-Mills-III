/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
import Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

/-!
# Full-Measure Algebraic-Collar Layer-3B Repair Eliminating Shape `D5` and Degenerate Checks
  (`Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D`, `FMAC1`–`FMAC3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §20
(`2026-12-07 01:16 EST`, `HEAD = 68ba27c68f`), answering the audit in Section 10 (lines 199–214)
of `STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` and Synthesis §9CB item 4
(Row 41, `2026-12-02`).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED.**
`W = 0`: structural Layer-3B bundle generalization from exterior-uniform `ballCondExpect` (`D5`)
to full-measure `ymExpect4D` separated `n`-point joint Weibull moments, plus `n = 1` and `β = 0`
degenerate checks. Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero
direct `Mathlib.*` imports, and zero scratch imports.

## What this file proves

1. **`FMAC1` (`FullMeasureAlgebraicCollarContinuumSO4MasterHyp`,
   `fullMeasureMaster_of_algebraicCollarMaster`,
   `specSO4Reduced_of_fullMeasureAlgebraicCollarMaster`):**
   - Replaces Root 828's `D5`-shaped conditional collar pair (`ballCondExpect ... W ≤ ...` at every
     exterior `W` together with `ymExpect4D (G_locᶜ) ≤ C_lf_1 * exp(-γ_lf * R_m)`) by the
     **full-measure `ymExpect4D` separated `n`-point Weibull collar clause** of
     `IdentityCoverClusterDischarge4D` (lines 454–479, naming **no exterior `W`** and **no
     `ballCondExpect`** in the collar clause, with each separated site `σ i` entering `exp(∑ Y i)`
     with unit coefficient `1`), while keeping zero `m_CT > 0`, witness-free Ward
     (`latRenormSymDivStress → 0`), midpoint even-degree (`deg4D α % 2 = 0`) Taylor OPE + cell-
     Lipschitz shift, `SO(4)` tree-kernel / loop decomposition, small-field curvature variance
     floor, `∀ D` Gram margin, and `18`-primary-channel exact finite-rung reflection `= 0`
     (with asymptotic `hrefl_non18` on `¬ AllPrimary18Tuple4D` avoiding `§9AV`);
   - Proves `AlgebraicCollarContinuumSO4MasterHyp → FullMeasureAlgebraicCollarContinuumSO4MasterHyp`
     (strict generalization of Root 828) and welds `FullMeasureAlgebraicCollarContinuumSO4MasterHyp`
     directly into `Layer3BIdentityCoverSpecSO4ReducedHyp` (`ISL2`).
2. **`FMAC2` (`FullMeasureAlgebraicCollarLayer3BAtScheduleLimitHyp`,
   `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp`,
   `latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit`,
   `clayCompleteCorrelator_of_defectStep_farGeometry_and_fullMeasureCollar_layer3B`):**
   - Welds `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp` directly into
     `LatticeLimitTargetHyp` (`LLC1`) and `CFP5`
     (`Nonempty (ClayCompleteCorrelatorYangMills4D G L)`) with zero `m_CT` and zero shape `D5`.
3. **`FMAC3` (`fullMeasureJointCollar_forces_one_le_M_mgf_and_refutes_lt_one`,
   `fullMeasureJointCollar_zero_beta_satisfied_at_M_mgf_one`):**
   - Degenerate `n = 1` check (`2026-11-28` rule): `0 ≤ Y` on `G_joint` (`1 ≤ exp(∑ Y i)`) plus
     `ymExpect4D (G_joint.indicator (exp(∑ Y i))) ≤ M_mgf ^ 1` and `ymExpect4D (G_jointᶜ) ≤ ε_lf`
     forces `1 - ε_lf ≤ M_mgf`, refuting every `M_mgf < 1` along `twoLoopSpacing`;
   - Degenerate `β = 0` check: at `β = 0` on `cube4 M` (`1 ≤ R`), for every continuous shift-
     invariant `R`-local channel family `ψ` (in particular `fun _ ↦ plaqCubeCellField s`), taking
     `G_joint = Set.univ`, `Y = 0`, `M_mgf = 1`, `C_lf_joint = 0` satisfies all six conjuncts of
     the full-measure separated `n`-point collar clause unconditionally across every `n ≥ 1` and
     every `σ : Fin n → Site4D (cube4 M)`.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED.
- `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp` is NOT proved at positive dynamical
  two-loop couplings for any compact simple Lie group `G` (`FMAC3b` tests only the degenerate
  `β = 0` independent-Haar coupling).
- `CoverFarGeometryTwoLoopLayer2AHyp` (`SAF4a` / `hoffB`) is NOT proved.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: a conditional weld. `FMAC1` and `FMAC2` move
the third hypothesis of the finish line onto `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp`,
which is proved for no group at a positive coupling. Its COLLAR clause is now the finish line's
own (an event and variables with a joint exponential moment under `ymExpect4D`; no exterior is
named). Its SHORT-DISTANCE EXPANSION clause is NOT: it still asks bounds with constants that
do not depend on `W` at EVERY exterior `W` of an event `G_ball` whose complement is at most
`C * exp(-(γ_lf * R))` in the radius of the ball in lattice units. That is the pair of the
record's shape D5 in another clause (ARGUED at the desk on 2026-12-07 in the Maxwell picture:
not expected to be met as typed on the scaling schedule), and the library's own reduced bundle
`Layer3BIdentityCoverSpecSO4ReducedHyp` states that clause on correlators under the full
measure and names no exterior. `FMAC3` holds two degenerate checks of the collar clause.
-/

set_option autoImplicit false

namespace Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

noncomputable section

local instance fmacTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (`FMAC1`): Full-Measure Algebraic-Collar Master Bundle & Strict Generalization of 828
-/

/-- **`FMAC1a` (`FullMeasureAlgebraicCollarContinuumSO4MasterHyp`, `0` `let`/`have` in `Prop`):**
    Repairs Root 828 (`AlgebraicCollarContinuumSO4MasterHyp`) by replacing its `D5`-shaped
    exterior-uniform `ballCondExpect` collar pair with the **full-measure `ymExpect4D` separated
    `n`-point Weibull collar clause** of `IdentityCoverClusterDischarge4D` (lines 454–479), naming
    no exterior `W` in the collar clause while retaining zero `m_CT`, witness-free Ward, midpoint
    even-jet OPE, `SO(4)` tree/loop kernel, small-field curvature floor, and `∀ D` Gram margin. -/
def FullMeasureAlgebraicCollarContinuumSO4MasterHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (Higher : Type) (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (toBasis : FullChannelIdx4D →
      ((Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ))
    (K_tree : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (K_lat_tree : ℕ → ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (C_aniso : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℝ)
    (η_loop : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℕ → ℝ)
    (B_fl : TimePositiveSchwartz4D)
    (ε_sf : ℕ → ℝ) (c_fl : Fin 3 → ℝ)
    (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℝ),
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 1 ≤ L_weib α) ∧
    (∀ α : FullChannelIdx4D, 0 < c_weib α) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j →
            δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
              (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (αs i) m) (σ i) U| ≤
                c_weib (αs i) *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^
                    (canonicalReflWiredPUV (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint *
                Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    (canonicalReflWiredPUV (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  (canonicalReflWiredPUV (αs i)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (αs i) m)) F_s.1)
          atTop (𝓝 0)) ∧
    (∀ u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s),
      toBasis (kroneckerBasisEmbed higherEmbed u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D)
      (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
      u ∈ (toBasis α).support →
      kroneckerThetaSign higherEmbed (kroneckerBasisEmbed higherEmbed u) =
        kroneckerThetaSign higherEmbed α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              (kroneckerBasisEmbed higherEmbed u) m x U) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)),
      Measurable (K_tree n us)) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ →
      ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ x ∈ offDiagShell4D n δ, |K_tree n us x| ≤ B_t) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      K_tree n us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) =
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          (∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2) *
            K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x) ∧
    (∀ n us δ, 0 ≤ C_aniso n us δ) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |K_lat_tree m n us x - K_tree n us x| ≤
            C_aniso n us δ * (twoLoopSpacing ℓ_conf M₁ m) ^ 2) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → Tendsto (η_loop n us δ) atTop (𝓝 0)) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                  (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed (us i)) m) x -
            K_lat_tree m n us x| ≤ η_loop n us δ m) ∧
    (∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∀ m : ℕ, 0 < ε_sf m) ∧
    (∀ j : Fin 3, 0 < c_fl j) ∧
    (∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_fl.R B_fl.hR B_fl.t₀ B_fl.ht₀ B_fl.f B_fl.hf_bdd B_fl.hf_pos).1
          x ≠ 0 →
      2 * c_fl j ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m)).indicator
              (fun U ↦
                ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
                ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)))) ∧
    (∀ j : Fin 3, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 * (ivfsBareFloorBound j L.repDim) ^ 2 *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
        c_fl j) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) →
          OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
      ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign higherEmbed))
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, kroneckerThetaSign higherEmbed (αs i) : ℝ) : ℂ) *
              S_mix n αs F_s),
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f₀ ≠ 0) ∧
        (∀ D : ℕ,
          ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
            (∀ i : Fin D,
              v_w ≤ ‖mcSysChannelState sys hTimeRefl
                (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
            (∀ i j : Fin D, i ≠ j →
              ‖⟪mcSysChannelState sys hTimeRefl
                  (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
                mcSysChannelState sys hTimeRefl
                  (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤ ε_w) ∧
            ((D - 1 : ℕ) : ℝ) * ε_w < v_w ∧
            (∀ i : Fin D,
              v_p ≤ ‖mcSysChannelState sys hTimeRefl
                (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2) ∧
            (∀ i j : Fin D, i ≠ j →
              ‖⟪mcSysChannelState sys hTimeRefl
                  (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
                mcSysChannelState sys hTimeRefl
                  (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
                    ε_p) ∧
            ((D - 1 : ℕ) : ℝ) * ε_p < v_p) ∧
        (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
          ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
            {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            Tendsto (fun R_idx : ℕ ↦
              ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                mcSysState sys hTimeRefl (s + 1)
                  (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                  (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
              atTop
              (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                Complex.I • mcSysState sys hTimeRefl s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    0 < r_base ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 r_base →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_tay C_wmatch C_lip : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 r_base →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_tay ε_par ε_wmatch ε_lip : ℕ → ℝ)
            (S_jet : Finset (Fin 4 → ℕ)),
            Tendsto ε_tay atTop (𝓝 0) ∧ Tendsto ε_par atTop (𝓝 0) ∧
            Tendsto ε_wmatch atTop (𝓝 0) ∧ Tendsto ε_lip atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                max 0 C_lf_ball * Real.exp
                  (-(γ_lf * (mcboPairBallRadius (euclidNorm4 z)
                    (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              ∀ W ∈ G_ball m_idx,
                ∃ c_jet : (Fin 4 → ℕ) → ℂ,
                  ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                      x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D a) m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
                    symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                      x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D a) m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D b) m_idx) W z‖ ≤ |ε_par m_idx| ∧
                  ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                      x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D a) m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D b) m_idx) W z -
                    ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
                    max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                  ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                      x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D a) m_idx)
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                          (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                        canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
                    ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
                    max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                  ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0),
                      c_jet α * (monom4D α z : ℂ)) -
                      (((if a = .scalar0pp ∧ b = .scalar0pp then
                          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
                            (euclidNorm4 w) : ℂ)
                        else offScalarIdentityC a b) z) +
                        ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                            (twoLoopTorusSide M₁ K m_idx)
                            (mcboPairBallRadius (euclidNorm4 z)
                              (twoLoopSpacing ℓ_conf M₁ m_idx))
                            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ
                              β_sc K
                              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
                            W : ℝ) : ℂ))‖ ≤
                    max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch m_idx| ∧
                  ∀ (u_L u_R : Spacetime4),
                    euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                    euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                    ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                          (twoLoopTorusSide M₁ K m_idx)
                          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (embedTag4D a) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (embedTag4D b) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          ((if a = .scalar0pp ∧ b = .scalar0pp then
                              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
                                (euclidNorm4 w) : ℂ)
                            else offScalarIdentityC a b) z)
                          K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross
                            δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W -
                        mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                          (twoLoopTorusSide M₁ K m_idx)
                          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (embedTag4D a) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (embedTag4D b) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          ((if a = .scalar0pp ∧ b = .scalar0pp then
                              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
                                (euclidNorm4 w) : ℂ)
                            else offScalarIdentityC a b) z)
                          K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross
                            δβ β_sc K
                            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦
                              ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
                      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip m_idx|)

/-- **`FMAC1b` (`fullMeasureMaster_of_algebraicCollarMaster`):**
    Confirms `FullMeasureAlgebraicCollarContinuumSO4MasterHyp` strictly generalizes Root 828's
    `AlgebraicCollarContinuumSO4MasterHyp` while dropping Root 828's `D5` exterior-uniform
    `ballCondExpect` collar requirement. -/
theorem fullMeasureMaster_of_algebraicCollarMaster
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmast : AlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    FullMeasureAlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal := by
  obtain ⟨γ_lf, M_mom, r_UV, L_weib, c_mom, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hM_nn, hr_uv, hL_pos, hc_mom_pos, hG_meas, hG_loc, hmom, hinr_refl,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_free, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    hr_base_pos, hWilsonC_power_log_bound, hball_mid⟩ := hmast
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let P_can := canonicalReflWiredTower4D a_lat ha_pos
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) P_can
  have hcan := (canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero 2 le_rfl 2 le_rfl).1
    L F_faith hℓ M₁ K
  obtain ⟨_, _, hZ_tr_lim, hpoly, hwired_base⟩ := hcan
  have hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K a_lat P_can
      canonicalReflWiredPUV higherEmbed :=
    { hp_curv_eq := hwired_base.hp_curv_eq
      hcurv_bare_bdd := hwired_base.hcurv_bare_bdd
      hmix_parity := hwired_base.hmix_parity
      hfig8_mix := hwired_base.hfig8_mix
      hp_fig8 := hwired_base.hp_fig8
      hfig8_bare_lo := hwired_base.hfig8_bare_lo
      hem_mix := hwired_base.hem_mix
      hp_em := hwired_base.hp_em
      hem_bare_lo := hwired_base.hem_bare_lo
      hinr_shift_refl := hinr_refl }
  obtain ⟨hM_mgf, hc_weib_pos, hintr_mgf⟩ :=
    hintr_mgf_of_collar_subWeibull_integer_moments F_sc L F_faith hℓ hM_nn M₁
      β_cross δβ β_sc K base_rl L_weib canonicalReflWiredPUV hL_pos c_mom C_lf_1
      hc_mom_pos G_loc hG_meas hmom
  have hweib_joint := (idc_weibull_origin_and_joint_of_intrinsic_collar_mgf F_sc L F_faith hℓ
    hM_mgf M₁ β_cross δβ β_sc K base_rl L_weib canonicalReflWiredPUV hL_pos
    (fun α ↦ (2 : ℝ) ^ (L_weib α) * c_mom α) C_lf_1 hc_weib_pos
    G_loc hG_meas hG_loc hintr_mgf).2.2
  refine ⟨γ_lf, 2 + 2 * M_mom, r_UV, L_weib, (fun α ↦ (2 : ℝ) ^ (L_weib α) * c_mom α),
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hM_mgf, hr_uv, hL_pos, hc_weib_pos, hweib_joint,
    (fun n αs _ F_s ↦ hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell F_sc L F_faith hplaq
      hℓ hγ_lf hM_mgf hr_uv M₁ β_cross δβ β_sc K hK_top P_can hZ_tr_lim hpoly L_weib
      canonicalReflWiredPUV hL_pos (fun α ↦ (2 : ℝ) ^ (L_weib α) * c_mom α) C_lf_1 hc_weib_pos
      G_loc hG_meas hG_loc hintr_mgf higherEmbed hwired n αs F_s),
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_free, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    hr_base_pos, hWilsonC_power_log_bound, hball_mid⟩

/-- **`FMAC1c` (`specSO4Reduced_of_fullMeasureAlgebraicCollarMaster`):**
    Direct weld of `FullMeasureAlgebraicCollarContinuumSO4MasterHyp` into
    `Layer3BIdentityCoverSpecSO4ReducedHyp` (`ISL2`) with zero `D5` collar assumption. -/
theorem specSO4Reduced_of_fullMeasureAlgebraicCollarMaster
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
    (hmast : FullMeasureAlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hM_mgf, hr_uv, _hL_pos, hc_pos, hweib_joint, hrefl_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_free, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    hr_base_pos, hWilsonC_power_log_bound, hball_mid⟩ := hmast
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let P_can := canonicalReflWiredTower4D a_lat ha_pos
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G P_can
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hcan := (canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero 2 le_rfl 2 le_rfl).1
    L F_faith hℓ M₁ K
  obtain ⟨_, hp_loop_le, hZ_tr_lim, hpoly, _⟩ := hcan
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G P_can φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
          (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) α m 0) = 0 := by
    intro α m; rw [hrl.1]; exact hrl.2.2.2.2.2.1 α m 0
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m)
      ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K
      P_can hZ_tr_lim hpoly canonicalReflWiredPUV α hc
  have hrefl_sc_asymp := (hrefl_sc_asymp_primary18_zero L F_sc F_faith hplaq ℓ_conf M₁ β_cross
    δβ β_sc K base_rl canonicalReflWiredPUV higherEmbed).2 hrefl_non18
  have hToBasis_lat_eq' : ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
          (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl)
              (kroneckerBasisEmbed higherEmbed u) m x U := by
    intro m α x U; rw [hrl.1]; exact hToBasis_lat_eq m α x U
  have hward_iff := canonicalTower_ward_four_way_iff L F_faith hℓ M₁ β_cross δβ K hK_top
  have hward_A := hward_iff.2.1.mpr (hward_iff.2.2.1.mpr hward_free)
  have hward_G := (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K
    hK_top base_rl).2 hward_A
  have hward_G' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (a_lat m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl)
              (a_lat m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s; rw [hrl.1]; exact hward_G m_ord ξ₀ i₀ ν_dir G_s
  obtain ⟨_, hv_pos, h0mp_ev, hst_ev, hw_ev⟩ :=
    reflPair_floor_of_smallField_plaq_twoPoint_floor F_sc L F_faith hplaq hℓ M₁
      β_cross δβ β_sc K B_fl ε_sf hε_pos c_fl hc_fl_pos hsf_lo hlf_tail
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hir := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK_top).2
  have hrot_mc := hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem
    N_lat a_lat β_sc hsp.1 hsp.2.2.2 hir F_sc.wilsonPlaq higherRank
    (fun m u ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed u)))
      (β_sc m) (cube4 (N_lat m))
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed u) m))
    K_tree hK_meas hK_bdd hK_so4 K_lat_tree C_aniso hC_nn haniso η_loop hη_zero hloop
  have hball_ex : ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_ball : ℝ, ∀ (z : Spacetime4) (ρ : ℝ),
        0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 r_base →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (N_lat m)) → G))
          (C_lf_ball : ℝ) (ε_ball : ℕ → ℝ),
          0 ≤ C_lf_ball ∧ Tendsto ε_ball atTop (𝓝 0) ∧
          (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
          ∀ᶠ m_idx : ℕ in atTop,
            ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
              C_lf_ball * Real.exp
                (-(γ_lf * (mcboPairBallRadius (euclidNorm4 z) (a_lat m_idx) : ℝ))) ∧
            ∀ (u_L u_R : Spacetime4),
              euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
              euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
              ∀ W ∈ G_ball m_idx,
                ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx) (N_lat m_idx)
                    (mcboPairBallRadius (euclidNorm4 z) (a_lat m_idx))
                    (idxSite (cube4 (N_lat m_idx)) (fun μ ↦ ⌊x₀ μ / a_lat m_idx⌋))
                    (centredShiftScale F_sc.wilsonPlaq
                      (1 * (a_lat m_idx)⁻¹ ^ (canonicalReflWiredPUV (embedTag4D a)))
                      (β_sc m_idx) (cube4 (N_lat m_idx)) (ψ_sc (embedTag4D a) m_idx))
                    (idxSite (cube4 (N_lat m_idx)) (fun μ ↦ ⌊u_L μ / a_lat m_idx⌋))
                    (centredShiftScale F_sc.wilsonPlaq
                      (1 * (a_lat m_idx)⁻¹ ^ (canonicalReflWiredPUV (embedTag4D b)))
                      (β_sc m_idx) (cube4 (N_lat m_idx)) (ψ_sc (embedTag4D b) m_idx))
                    (idxSite (cube4 (N_lat m_idx)) (fun μ ↦ ⌊u_R μ / a_lat m_idx⌋))
                    (((if a = .scalar0pp ∧ b = .scalar0pp then
                        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
                          (euclidNorm4 w) : ℂ)
                      else offScalarIdentityC a b) z))
                    K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                    (fun k_idx ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (a_lat m_idx)⁻¹ ^
                        (canonicalReflWiredPUV (opeBasis a b K_ord k_idx)))
                      (β_sc m_idx) (cube4 (N_lat m_idx))
                      (ψ_sc (opeBasis a b K_ord k_idx) m_idx))
                    (idxSite (cube4 (N_lat m_idx))
                      (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_lat m_idx⌋)) W‖ ≤
                  max 0 C_ball * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ball m_idx| := by
    intro a b K_ord x₀
    obtain ⟨C_tay, C_wmatch, C_lip, hz_all⟩ := hball_mid a b K_ord x₀
    refine ⟨max 0 C_tay + max 0 C_wmatch + max 0 C_lip,
      fun z ρ hz_pos hz_le hρ_pos h4ρ hρ_cap ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, ε_tay, ε_par, ε_wmatch, ε_lip, S_jet,
      ht0, hp0, hw0, hl0, hGb_meas, hev_b⟩ :=
      hz_all z ρ hz_pos hz_le hρ_pos h4ρ hρ_cap
    let ε_ball : ℕ → ℝ := fun m ↦ |ε_tay m| + |ε_par m| + |ε_wmatch m| + |ε_lip m|
    have hε_zero : Tendsto ε_ball atTop (𝓝 0) := by
      have ht_a : Tendsto (fun m ↦ |ε_tay m|) atTop (𝓝 0) := by simpa using ht0.abs
      have hp_a : Tendsto (fun m ↦ |ε_par m|) atTop (𝓝 0) := by simpa using hp0.abs
      have hw_a : Tendsto (fun m ↦ |ε_wmatch m|) atTop (𝓝 0) := by simpa using hw0.abs
      have hl_a : Tendsto (fun m ↦ |ε_lip m|) atTop (𝓝 0) := by simpa using hl0.abs
      simpa only [add_zero] using ((ht_a.add hp_a).add hw_a).add hl_a
    refine ⟨G_ball, max 0 C_lf_ball, ε_ball, le_max_left 0 C_lf_ball, hε_zero, hGb_meas, ?_⟩
    filter_upwards [hev_b] with m_idx hm_b
    refine ⟨hm_b.1, fun u_L u_R huL huR W hW ↦ ?_⟩
    obtain ⟨c_jet, hpar, htay_p, htay_n, hwmatch, hlip_all⟩ := hm_b.2 W hW
    exact canonicalTower_gball_ope_of_evenTaylor_and_cellLip F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K E_ope opeBasis
      ((if a = .scalar0pp ∧ b = .scalar0pp then
          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a b) z)
      a b K_ord m_idx (fun k_idx ↦ wilsonC a b K_ord k_idx z)
      x₀ z u_L u_R hz_pos hz_le hρ_cap S_jet c_jet W
      C_tay C_wmatch C_lip (ε_tay m_idx) (ε_par m_idx) (ε_wmatch m_idx) (ε_lip m_idx)
      hpar htay_p htay_n hwmatch (hlip_all u_L u_R huL huR)
  choose C_ball hball_ope using hball_ex
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a b
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (canonicalReflWiredPUV α)
  let M_spec_weib : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n γs δ_spec ↦
    ∏ j : Fin n,
      |(1 : ℝ)| * C_loc (γs j) * (min (δ_spec / 2) r_UV)⁻¹ ^ (canonicalReflWiredPUV (γs j))
  let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
    fun a b K_ord n γs x₀ δ_spec ↦
      2 * max 0 (C_ball a b K_ord x₀) * M_spec_weib n γs δ_spec
  have hsite_ope_sc := idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect F_sc hℓ hγ_lf hM_mgf
    hr_uv K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib canonicalReflWiredPUV (fun _ ↦ 1) c_weib (fun α ↦ (hc_pos α).le)
    B_raw hB_nn hB_sub ψ_sc
    (fun α m z ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV α m).2.1 x v U)
    hψ_bdd
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV α m).2.2 z U₁ U₂ hU)
    hweib_joint opeBasis cid_G wilsonC C_ball
    (fun a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ hball_ope a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3)
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  refine ⟨base_rl, 1, γ_lf, M_mgf, r_UV, L_weib, canonicalReflWiredPUV, 1, c_weib,
    B_raw, θ_sign,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank, kroneckerBasisEmbed higherEmbed,
    .scalar, idx0, .pseudo, idx0, .stress, equivStress16, .curv, equivCurv256, toBasis,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    B_fl.R, B_fl.t₀, c_fl 0 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    B_fl.R, B_fl.t₀, c_fl 1 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    B_fl.R, B_fl.t₀, c_fl 2 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    min 1 r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, one_ne_zero, ?_, hrl.2.2.2.1, hrl.2.2.2.2.1, hγ_lf, hM_mgf, hr_uv,
    (fun α ↦ (hc_pos α).le), hB_nn, hB_sub, hψ_bdd, hweib_joint, hp_loop_le,
    hpkg.1, hpkg.2.1, hrefl_sc_asymp,
    hpkg.2.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2.1, hpkg.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.1,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq',
    hpkg.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hrot_mc, hward_G',
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 0, B_fl.hf_bdd, B_fl.hf_pos,
      by dsimp only [θ_sign]; rw [hpkg.1 .pseudoscalar0mp]; exact h0mp_ev⟩,
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 1, B_fl.hf_bdd, B_fl.hf_pos,
      by dsimp only [θ_sign]; rw [hpkg.1 (.stress2pp 0 1)]; exact hst_ev⟩,
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 2, B_fl.hf_bdd, B_fl.hf_pos,
      by dsimp only [θ_sign]; rw [hpkg.1 (.curvQuad 0 1 2 3)]; exact hw_ev⟩,
    ?_, lt_min zero_lt_one hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩
  · rw [hrl.2.1]; exact hZ_tr_lim
  · intro μ hμ S_mix hLat_mix sys hTimeRefl
    have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
      hν₀ base_rl hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
    have hLat_mix_rl : IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix := by
      rwa [hrl.1] at hLat_mix
    obtain ⟨hw_nz, hp_nz, hsep_D, hnoeth⟩ :=
      hSpec_sep μ hμ S_mix hLat_mix_rl sys hTimeRefl
    let ch := mcGNSChannelState
      (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
      (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
    have hgram_raw := (sun_fourSector_gram_and_filtration_weld 2 le_rfl M₁ K β_sc ch hsep_D).2
    refine ⟨hw_nz, hp_nz, ?_, hnoeth⟩
    refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L _ _ fun D ↦ ?_
    obtain ⟨f₀, g₀, hdw, hdp⟩ := hgram_raw D
    exact ⟨f₀, g₀, fun i ↦ hvac_orth _ f₀, hdw, hdp⟩


/-!
## Section 2 (`FMAC2`): Lattice-Limit & `CFP5` Welds Free of `m_CT` and Shape `D5`
-/

/-- Schedule-limit Layer-3B hypothesis using full-measure `ymExpect4D` separated `n`-point Weibull
    collar moments (zero `m_CT`, zero shape `D5`, `0` `let`/`have` in `Prop`). -/
def FullMeasureAlgebraicCollarLayer3BAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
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
    FullMeasureAlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal

/-- Arbitrary-coupling-sequence Layer-3B hypothesis using full-measure `ymExpect4D` separated
    `n`-point Weibull collar moments (`0` `let`/`have` in `Prop`). -/
def FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    FullMeasureAlgebraicCollarLayer3BAtScheduleLimitHyp L F_sc F_faith hℓ M₁ β_cross δβ K

/-- **`FMAC2a` (`latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit`):**
    Welds `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp` directly into
    `LatticeLimitTargetHyp` (`LLC1`). -/
theorem latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_lat : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_top : Tendsto β_lat atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (h : FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat) :
    LatticeLimitTargetHyp L ℓ_conf M₁ K β_lat := by
  intro β_cross δβ hβ C₀ hC₀ c_AF hc Λ_YM hΛ mdl₂ hmdl₂_cont hmdl₂_eq ν hν S hlaws
    ho4 hreal hconv hEuc hgap hS1 hUrs hLat hLat2
  subst hβ
  have hc1 : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := by
    rw [hplaq]
    exact hcold
  have hspec := specSO4Reduced_of_fullMeasureAlgebraicCollarMaster F_sc L F_faith hplaq hℓ M₁
    β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν hK_top hν hC₀ S hlaws ho4 hreal
    (h β_cross δβ rfl hC₀ hc ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat)
  exact clayCompleteCorrelator_of_identityCover_specSO4Reduced_at_latticeLimit L F_sc hplaq hcR
    hℓ F_faith hβ_pos hβ_top (twoLoopBetaSchedule G L β_cross δβ) K hK_top hKm
    (fun m ↦ by rw [hc1, one_mul, add_zero]) hcold_sc hν hC₀ S hlaws hconv ho4 hreal hEuc hgap
    hUrs hc hLat hΛ mdl₂ hmdl₂_cont hmdl₂_eq hLat2 le_rfl hspec

/-- **`FMAC2b`
    (`clayCompleteCorrelator_of_defectStep_farGeometry_and_fullMeasureCollar_layer3B`):**
    Finish-line crossing-form `CFP5` weld from `defectStep` beyond `lastColdOf`, `SAF4a`, and
    `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp` (zero `m_CT`, zero shape `D5`). -/
theorem clayCompleteCorrelator_of_defectStep_farGeometry_and_fullMeasureCollar_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ δ : ℝ, 0 < δ ∧
            ∃ᶠ k : ℕ in atTop,
              B ≤ lastColdOf G L (2 ^ k * M) ∨
                swapDefect4D G L.carrier.wilsonPlaq
                  (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hstep hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hU := (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep
  exact h hℓ hU hfg (fun K hK_top hKm ↦
    latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl F_faith hℓ
      (dyadicLastColdSchedule_pos G L hM₀)
      ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU) hK_top hKm
      (dyadicLastColdSchedule_cold G L hM₀) (h3B K hK_top hKm))


/-!
## Section 3 (`FMAC3`): Rule of `2026-11-28` Degenerate `n = 1` and `β = 0` Checks
-/

/-- **`FMAC3a` (`fullMeasureJointCollar_forces_one_le_M_mgf_and_refutes_lt_one`):**
    Rule of `2026-11-28` check on the full-measure separated `n`-point collar clause:
    1. On any `cube4 M`, whenever `0 ≤ Y` on measurable `G_joint`,
       `ymExpect4D (G_joint.indicator (exp(∑ Y i))) ≤ M_mgf ^ 1`, and
       `ymExpect4D (G_jointᶜ.indicator 1) ≤ ε_lf`, we have **`1 - ε_lf ≤ M_mgf`**;
    2. Along `twoLoopSpacing ℓ_conf M₁` (`0 < ℓ_conf`), every candidate `M_mgf < 1` is **refuted**
       by the `n = 1` full-measure collar clause with exponential tail
       `C_lf_joint * exp(-γ_lf R_m)`. -/
theorem fullMeasureJointCollar_forces_one_le_M_mgf_and_refutes_lt_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) :
    (∀ (β : ℝ) (M : ℕ) [NeZero M] (G_joint : Set (Link4D (cube4 M) → G))
      (Y : Fin 1 → (Link4D (cube4 M) → G) → ℝ) {M_mgf ε_lf : ℝ},
      MeasurableSet G_joint →
      (∀ i : Fin 1, ∀ U ∈ G_joint, 0 ≤ Y i U) →
      Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y i W)) U)
        (linkHaar4D G (cube4 M)) →
      ymExpect4D G s β (cube4 M)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y i W))) ≤ M_mgf ^ 1 →
      ymExpect4D G s β (cube4 M) (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ ε_lf →
      1 - ε_lf ≤ M_mgf) ∧
    (∀ {M_mgf γ_lf C_lf_joint δ ℓ_conf : ℝ},
      M_mgf < 1 → 0 < γ_lf → 0 < δ → 0 < ℓ_conf →
      ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
        (G_joint : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
        (Y : ∀ m : ℕ, Fin 1 → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ m, MeasurableSet (G_joint m)) →
        ¬ (∀ᶠ m : ℕ in atTop,
          (∀ i : Fin 1, ∀ U ∈ G_joint m, 0 ≤ Y m i U) ∧
          Integrable (fun U ↦ wilsonBoltzmann4D s (β_sc m) U *
            (G_joint m).indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y m i W)) U)
            (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((G_joint m).indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y m i W))) ≤ M_mgf ^ 1 ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((G_joint m)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
            C_lf_joint * Real.exp
              (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))) := by
  have hbox : ∀ (β : ℝ) (M : ℕ) [NeZero M] (G_joint : Set (Link4D (cube4 M) → G))
      (Y : Fin 1 → (Link4D (cube4 M) → G) → ℝ) {M_mgf ε_lf : ℝ},
      MeasurableSet G_joint →
      (∀ i : Fin 1, ∀ U ∈ G_joint, 0 ≤ Y i U) →
      Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y i W)) U)
        (linkHaar4D G (cube4 M)) →
      ymExpect4D G s β (cube4 M)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin 1, Y i W))) ≤ M_mgf ^ 1 →
      ymExpect4D G s β (cube4 M) (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ ε_lf →
      1 - ε_lf ≤ M_mgf := by
    intro β M _ G_joint Y M_mgf ε_lf hG_meas hY_nn hint_Y hmgf hlf
    have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
      unfold linkHaar4D; infer_instance
    have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).continuousOn
    have hint_ind : ∀ E : Set (Link4D (cube4 M) → G), MeasurableSet E →
        Integrable (fun U ↦ wilsonBoltzmann4D s β U * E.indicator (fun _ ↦ (1 : ℝ)) U)
          (linkHaar4D G (cube4 M)) := fun E hE ↦
      Integrable.mono' (integrable_const (max Mw 0))
        ((continuous_wilsonBoltzmann4D G hs β).measurable.mul
          (measurable_const.indicator hE)).aestronglyMeasurable
        (Eventually.of_forall fun U ↦ by
          have hw := hMw U (Set.mem_univ U)
          rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann4D_pos s β U)] at hw
          by_cases hU : U ∈ E
          · rw [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs,
              abs_of_pos (wilsonBoltzmann4D_pos s β U)]
            exact hw.trans (le_max_left Mw 0)
          · rw [Set.indicator_of_notMem hU, mul_zero, norm_zero]
            exact le_max_right Mw 0)
    have hym_good : ymExpect4D G s β (cube4 M) (G_joint.indicator (fun _ ↦ (1 : ℝ))) ≤ M_mgf := by
      rw [pow_one] at hmgf
      refine le_trans ?_ hmgf
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      refine integral_mono (hint_ind G_joint hG_meas) hint_Y fun U ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
      by_cases hU : U ∈ G_joint
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
        exact Real.one_le_exp (Finset.sum_nonneg fun i _ ↦ hY_nn i U hU)
      · simp [hU]
    have hsum1 : ymExpect4D G s β (cube4 M) (G_joint.indicator (fun _ ↦ (1 : ℝ))) +
        ymExpect4D G s β (cube4 M) (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) = 1 := by
      unfold ymExpect4D
      rw [← add_div, ← integral_add (hint_ind G_joint hG_meas) (hint_ind G_jointᶜ hG_meas.compl)]
      have hpt : (fun U : Link4D (cube4 M) → G ↦
            wilsonBoltzmann4D s β U * G_joint.indicator (fun _ ↦ (1 : ℝ)) U +
              wilsonBoltzmann4D s β U * G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
          wilsonBoltzmann4D s β := by
        funext U; by_cases hU : U ∈ G_joint <;> simp [hU]
      rw [hpt]; exact div_self hZ_pos.ne'
    linarith
  refine ⟨hbox, fun {M_mgf γ_lf C_lf_joint δ₀ ℓ_conf} hlt hγ_lf hδ₀_pos hℓ M₁ _ K β_sc
    G_joint Y hG_meas hev ↦ ?_⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  set c_rate : ℝ := γ_lf * δ₀ / 96
  have hc_rate : 0 < c_rate := div_pos (mul_pos hγ_lf hδ₀_pos) (by norm_num)
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((0 : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ₀ := by
    have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((0 : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((0 : ℝ) + 3))
    exact hlim0.eventually (Iic_mem_nhds hδ₀_pos)
  have h1m_pos : 0 < 1 - M_mgf := by linarith
  set K₀ : ℝ := 2 * max 1 |C_lf_joint| / (1 - M_mgf)
  have hK₀_pos : 0 < K₀ :=
    div_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left 1 _))) h1m_pos
  have hev_p : ∀ᶠ m : ℕ in atTop,
      K₀ ≤ Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m) := by
    have hev_a : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ c_rate / K₀ :=
      hsp.2.2.2.eventually (Iic_mem_nhds (div_pos hc_rate hK₀_pos))
    filter_upwards [hev_a] with m hma
    have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    have hm_a := mul_le_mul_of_nonneg_right hma hK₀_pos.le
    rw [div_mul_cancel₀ _ hK₀_pos.ne', mul_comm] at hm_a
    have hK_le : K₀ ≤ c_rate / twoLoopSpacing ℓ_conf M₁ m := (le_div_iff₀ ha_pos).mpr hm_a
    linarith [Real.add_one_le_exp (c_rate / twoLoopSpacing ℓ_conf M₁ m)]
  have hev_decay : ∀ᶠ m : ℕ in atTop,
      C_lf_joint *
        Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) <
        1 - M_mgf := by
    filter_upwards [hev_p, hev_sep] with m hmp hms
    have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    have hb_R := uvAnnulusRadius_bounds (r_loc := 0) ha_pos hδ₀_pos (by simpa using hms)
    have hR_ge : δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m) ≤
        (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) := hb_R.2.2.2.1
    have hrate_le : c_rate / twoLoopSpacing ℓ_conf M₁ m ≤
        γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hR_ge hγ_lf.le
      have h3 : c_rate / twoLoopSpacing ℓ_conf M₁ m ≤
          γ_lf * (δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m)) := by
        dsimp only [c_rate]; rw [div_le_iff₀ ha_pos]
        have hrhs : γ_lf * (δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m)) *
            twoLoopSpacing ℓ_conf M₁ m = γ_lf * δ₀ / 24 := by field_simp [ha_pos.ne']
        rw [hrhs]; linarith [mul_pos hγ_lf hδ₀_pos]
      exact h3.trans hm1
    have hexp_le : Real.exp (-(γ_lf *
          (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        (Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m))⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hmp h1m_pos.le
    dsimp only [K₀] at hm2; rw [mul_div_cancel₀ _ h1m_pos.ne'] at hm2
    have hm3 : 2 * max 1 |C_lf_joint| *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        ((1 - M_mgf) * Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m)) *
          (Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m))⁻¹ :=
      mul_le_mul hm2 hexp_le (Real.exp_pos _).le (by positivity)
    rw [mul_inv_cancel_right₀ (Real.exp_pos _).ne'] at hm3
    have hC_le : C_lf_joint ≤ max 1 |C_lf_joint| := (le_abs_self _).trans (le_max_right 1 _)
    have h4 : C_lf_joint *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        max 1 |C_lf_joint| *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    have hpos_m : 0 < max 1 |C_lf_joint| *
        Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
      mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 _)) (Real.exp_pos _)
    linarith
  obtain ⟨m, ⟨hm_nn, hm_int, hm_mgf, hm_lf⟩, hm_lt⟩ := (hev.and hev_decay).exists
  have h1le := hbox (β_sc m) (twoLoopTorusSide M₁ K m) (G_joint m) (Y m)
    (hG_meas m) hm_nn hm_int hm_mgf hm_lf
  linarith

/-- **`FMAC3b` (`fullMeasureJointCollar_zero_beta_satisfied_at_M_mgf_one`):**
    Degenerate `β = 0` check on the full-measure separated `n`-point collar clause: on `cube4 M`
    (`1 ≤ R`), for any continuous shift-invariant `R`-local channel family `ψ` (in particular
    `fun _ ↦ plaqCubeCellField s`), `G_joint = Set.univ`, `Y = 0`, `M_mgf = 1`, and
    `C_lf_joint = 0` satisfy ALL six conjuncts of the full-measure collar clause across **every**
    `n : ℕ`, **every** channel tuple `αs : Fin n → FullChannelIdx4D`, and **every** site tuple
    `σ : Fin n → Site4D (cube4 M)`. -/
theorem fullMeasureJointCollar_zero_beta_satisfied_at_M_mgf_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (M R : ℕ) [NeZero M]
    (ψ : FullChannelIdx4D → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ α x, Continuous (ψ α x))
    (hψ_shift : ∀ α (x u : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ α (x + u) (shiftConfig u U) = ψ α x U)
    (hψ_loc : ∀ α (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → ψ α z U₁ = ψ α z U₂)
    (c_weib : FullChannelIdx4D → ℝ) (hc_nn : ∀ α, 0 ≤ c_weib α)
    (p_uv L_weib : FullChannelIdx4D → ℕ)
    (γ_lf : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Fin n → Site4D (cube4 M)) :
    ∃ (G_joint : Set (Link4D (cube4 M) → G))
      (Y : Fin n → (Link4D (cube4 M) → G) → ℝ),
      MeasurableSet G_joint ∧
      (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
      (∀ i : Fin n, ∀ U ∈ G_joint,
        |annulusCondCentred G s 0 M R (ψ (αs i)) (σ i) U| ≤
          c_weib (αs i) * ((R : ℝ)⁻¹) ^ (p_uv (αs i)) * (Y i U) ^ (L_weib (αs i))) ∧
      Integrable
        (fun U ↦ wilsonBoltzmann4D s 0 U *
          G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
        (linkHaar4D G (cube4 M)) ∧
      ymExpect4D G s 0 (cube4 M)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ (1 : ℝ) ^ n ∧
      ymExpect4D G s 0 (cube4 M)
        (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (0 : ℝ) * Real.exp (-(γ_lf * (R : ℝ))) := by
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  refine ⟨Set.univ, fun _ _ ↦ 0, MeasurableSet.univ, fun _ _ _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i U _
    have hann0 := (ballCondExpect_zero_beta_const_and_annulusCondCentred_zero G hs
      (ψ (αs i)) (hψ_cont (αs i)) (hψ_shift (αs i)) (σ i) (hψ_loc (αs i) (σ i))).2 U
    rw [hann0, abs_zero]
    have h1 := hc_nn (αs i)
    positivity
  · have hfn : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s 0 U *
          (Set.univ : Set (Link4D (cube4 M) → G)).indicator
            (fun W ↦ Real.exp (∑ _i : Fin n, (0 : ℝ))) U) = fun _ ↦ 1 := by
      funext U; simp [wilsonBoltzmann4D, wilsonAction4D]
    rw [hfn]; exact integrable_const (1 : ℝ)
  · rw [one_pow]
    unfold ymExpect4D
    have hZ0 : wilsonPartition4D G s 0 (cube4 M) = 1 :=
      (periodicTwistRatio_zero_and_trivialTwist G s (cube4 M) 1 0).2.1
    rw [hZ0, div_one]
    have hfn : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s 0 U *
          (Set.univ : Set (Link4D (cube4 M) → G)).indicator
            (fun W ↦ Real.exp (∑ _i : Fin n, (0 : ℝ))) U) = fun _ ↦ 1 := by
      funext U; simp [wilsonBoltzmann4D, wilsonAction4D]
    rw [hfn]; simp
  · rw [Set.compl_univ, zero_mul]
    unfold ymExpect4D
    simp

end

end Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D
