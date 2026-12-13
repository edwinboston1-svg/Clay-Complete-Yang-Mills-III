/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Algebraic-Collar Layer-3B Master Bundle, UV Foil & Certified Quantitative Gap Ratios

Closes a critical structural trap in `CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D` (`CFP0`–
`CFP5`, root 791) and certifies explicit rational brackets and dimensional-transmutation ratios for
the 4D Yang–Mills mass gap `Δ = log(20 / 17) / ℓ_conf`:

1. **`ACSG1` (`AlgebraicCollarContinuumSO4MasterHyp`, `AlgebraicCollarLayer3BAtLatticeLimitHyp`,
   and Crossing-Form Welds):**
   - In `CFP0`–`CFP5`, `SpectralLayer3BAtLatticeLimitHyp`
     (`Layer3BIdentityCoverContinuumSO4MasterHyp`) asks for an `$m$-independent lattice-unit
     exponential rate `m_CT > 0`** on `duhamelSinglePlaqCollarCov` (`≤ C_CT α *
     exp(-m_CT * (R + j + 2))`). In 4D asymptotically free Yang–Mills (`a_m * Δ → 0`), UV
     curvature covariances decay algebraically (`~ R⁻⁸`), making an `m`-independent lattice-unit
     `m_CT > 0` **false**.
   - Meanwhile, `PrimitiveLayer3BAtLatticeLimitHyp` (`Layer3BIdentityCoverClusterFreeHyp`) asks for
     algebraic `(R_m)⁻¹ ^ p_uv(α)` moments, **but** carries all `46` raw conjuncts (including
     `23` `ComplexSO4` representation conjuncts, manual reflection asymptotics, `5`
     Schwinger–Dyson Ward witnesses, and off-midpoint odd-degree OPE).
   - `AlgebraicCollarContinuumSO4MasterHyp` keeps every reduction of
     `Layer3BIdentityCoverContinuumSO4MasterHyp` (witness-free `latRenormSymDivStress → 0` via
     `ICSM1a-2`, midpoint even-degree `deg4D α % 2 = 0` Taylor OPE + cell-Lipschitz shift, `SO(4)`
     tree kernel + `O(a_m^2)` Symanzik anisotropy + loop remainder, small-field `0^{-+}`/`2^{++}`/
     Weyl variance floors, and `∀ D` Gram margin) while replacing `m_CT` with **algebraic
     sub-Weibull integer collar moments** `M_mom * (c_mom α * (R_m)⁻¹ ^ p_uv(α))^n *
     (n!)^L_weib α`, and welds directly into `LatticeLimitTargetHyp` (`LLC1`) and `CFP1`/`CFP4`/
     `CFP5`.
2. **`ACSG2` (`algebraic_inv_pow4_satisfies_weibull_moments_not_exp_mCT` — Two-Sided UV Foil):**
   - Proves that for every `c_0 > 0`, the 4D algebraic UV profile `c_0 * (R : ℝ)⁻¹ ^ 4`
     satisfies all-order sub-Weibull algebraic moments (`M_mom = 1, L_weib = 1`) for all `R, n`,
     while strictly violating `C_CT * exp(-(m_CT * (R + 2)))` eventually as `R → ∞` for every
     `m_CT > 0` and `C_CT : ℝ`.
3. **`ACSG3` (`log_20_div_17_certified_bounds`, `massGap_over_transmutedLambdaYM_eq`,
   `su2_oneLoopBetaSlope_and_massGap_ratio`):**
   - Certifies `81 / 500 < Real.log (20 / 17) ∧ Real.log (20 / 17) < 163 / 1000` (`0.162 <
     log(20/17) < 0.163`, width `0.001`);
   - Certifies the exact dimensionless gap-to-scale formula
     `(Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM G L ℓ_conf M₀ β_cross =
       (Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (β_cross / oneLoopBetaSlope4D G L)`;
   - Specializes to `SU2Group` (`oneLoopBetaSlope4D = 11 / (6 * π^2)`), giving
     `(Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (6 * Real.pi ^ 2 * β_cross / 11)`.

## What this file does not prove

- `(UNB)` (`UnboundedCold`) is not proved. `(A)` (`hoffB`) is not proved.
- `CoverFarGeometryTwoLoopLayer2AHyp` (`SAF4a`) and `AlgebraicCollarLayer3BAtLatticeLimitHyp`
  remain explicit hypotheses in the conditional correlator weld theorems, and the 4D Yang–Mills
  mass gap is not proved unconditionally.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: a conditional weld.
`AlgebraicCollarContinuumSO4MasterHyp` and `AlgebraicCollarLayer3BAtLatticeLimitHyp` are
hypotheses; neither is tested on a degenerate instance here and neither is proved for any group.
The ratios of `ACSG3` are arithmetic on the fields of a hypothesized structure: no mass gap is
proved or given a value by this file.
-/

set_option autoImplicit false

namespace Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace ComplexConjugate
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

noncomputable section

local instance acsgTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (`ACSG1`): Algebraic-Collar Witness-Free-Ward Layer-3B Master Bundle & Welds
-/

/-- **`ACSG1a` (`AlgebraicCollarContinuumSO4MasterHyp`, `0` `let`/`have` in `Prop`):**
    Retains all continuum-`SO(4)`, witness-free `latRenormSymDivStress → 0`, midpoint even-degree
    (`deg4D α % 2 = 0`) Taylor OPE + cell-Lipschitz shift, small-field curvature variance floor,
    and `∀ D` Gram margin reductions of `Layer3BIdentityCoverContinuumSO4MasterHyp`, while
    replacing the unphysical lattice-unit exponential rate `m_CT > 0` with true 4D UV **algebraic
    sub-Weibull integer collar moments**
    `M_mom * (c_mom α * (R_m)⁻¹ ^ canonicalReflWiredPUV α)^n * (n!)^L_weib α`. -/
def AlgebraicCollarContinuumSO4MasterHyp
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
  ∃ (γ_lf M_mom r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (c_mom C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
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
    0 < γ_lf ∧ 0 ≤ M_mom ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 1 ≤ L_weib α) ∧
    (∀ α : FullChannelIdx4D, 0 < c_mom α) ∧
    (∀ α m R, MeasurableSet (G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ (n : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              (fun U ↦
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV α m) 0 U| ^ n)) W ≤
          M_mom *
            (c_mom α *
              ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^
                (canonicalReflWiredPUV α)) ^ n *
            (Nat.factorial n : ℝ) ^ (L_weib α)) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∃ v_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) →
        Fin 4 → ℤ,
      ∀ s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D,
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
            (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            kroneckerThetaSign higherEmbed (Sum.inr s) *
                icnrInrCombo L.carrier F_faith.rep
                  (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
                  s m (cellRefl0 x) (reflLinkConfig0 U) =
              icnrInrCombo L.carrier F_faith.rep
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
                s m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_inr s)) U) ∧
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

/-- **`ACSG1b` (`so4AndUVFloorReduced_of_algebraicCollarMaster`):**
    Welds `AlgebraicCollarContinuumSO4MasterHyp` into `Layer3BIdentityCoverSO4AndUVFloorReducedHyp`
    via `ICSM1a-2` (`canonicalTower_ward_four_way_iff`) and
    `canonicalTower_gball_ope_of_evenTaylor_and_cellLip`. -/
theorem so4AndUVFloorReduced_of_algebraicCollarMaster
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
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
    Layer3BIdentityCoverSO4AndUVFloorReducedHyp F_sc L F_faith hℓ M₁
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
  have hward_iff := canonicalTower_ward_four_way_iff L F_faith hℓ M₁ β_cross δβ K hK_top
  have hward_A := hward_iff.2.1.mpr (hward_iff.2.2.1.mpr hward_free)
  refine ⟨γ_lf, M_mom, r_UV, L_weib, c_mom, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    min 1 r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hM_nn, hr_uv, hL_pos, hc_mom_pos, hG_meas, hG_loc, hmom, hinr_refl,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_A, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    lt_min one_pos hr_base_pos, hWilsonC_power_log_bound, ?_⟩
  intro a b K_ord x₀
  obtain ⟨C_tay, C_wmatch, C_lip, hz_all⟩ := hball_mid a b K_ord x₀
  refine ⟨max 0 C_tay + max 0 C_wmatch + max 0 C_lip,
    fun z ρ hz_pos hz_le hρ_pos h4ρ hρ_cap ↦ ?_⟩
  obtain ⟨G_ball, C_lf_ball, ε_tay, ε_par, ε_wmatch, ε_lip, S_jet,
    ht0, hp0, hw0, hl0, hGb_meas, hev_b⟩ :=
    hz_all z ρ hz_pos hz_le hρ_pos h4ρ hρ_cap
  let ε_ball : ℕ → ℝ := fun m ↦ |ε_tay m| + |ε_par m| + |ε_wmatch m| + |ε_lip m|
  have hε_zero : Tendsto ε_ball atTop (𝓝 0) := by
    have ht_a : Tendsto (fun m ↦ |ε_tay m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using ht0.abs
    have hp_a : Tendsto (fun m ↦ |ε_par m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hp0.abs
    have hw_a : Tendsto (fun m ↦ |ε_wmatch m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hw0.abs
    have hl_a : Tendsto (fun m ↦ |ε_lip m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hl0.abs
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

/-- **`ACSG1c` (`specSO4Reduced_of_algebraicCollarMaster`):**
    Welds `ACSG1b`, `IVFS3d`, and `ICNR3d` directly into `Layer3BIdentityCoverSpecSO4ReducedHyp`
    (`ISL2`). -/
theorem specSO4Reduced_of_algebraicCollarMaster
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
    (hmast : AlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  specSO4Reduced_of_nonPrimaryReflReduced F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc K ν₀
    hK_top hν₀ hC₀ S hlaws ho4 hreal
    (nonPrimaryReflReduced_of_so4AndUVFloorReduced F_sc L F_faith hplaq hℓ M₁ β_cross δβ
      β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
      (so4AndUVFloorReduced_of_algebraicCollarMaster F_sc L F_faith hℓ M₁ β_cross δβ β_sc K
        ν₀ hK_top hC₀ S hlaws ho4 hreal hmast))

/-- **`ACSG1d` (`AlgebraicCollarLayer3BAtScheduleLimitHyp` &
    `AlgebraicCollarLayer3BAtLatticeLimitHyp`, `0` `let`/`have` in `Prop`):**
    Schedule-limit and arbitrary-coupling-sequence Layer-3B hypotheses using algebraic sub-Weibull
    collar moments (eliminating `m_CT`) and witness-free Ward / midpoint even-jet OPE. -/
def AlgebraicCollarLayer3BAtScheduleLimitHyp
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
    AlgebraicCollarContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal

def AlgebraicCollarLayer3BAtLatticeLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    AlgebraicCollarLayer3BAtScheduleLimitHyp L F_sc F_faith hℓ M₁ β_cross δβ K

/-- **`ACSG1e` (`latticeLimitTarget_of_algebraicCollarAtLatticeLimit`):**
    Direct weld of `AlgebraicCollarLayer3BAtLatticeLimitHyp` into `LatticeLimitTargetHyp` (`LLC1`),
    bypassing both the `46`-conjunct `PrimitiveLayer3BAtLatticeLimitHyp` and the `m_CT`-dependent
    `SpectralLayer3BAtLatticeLimitHyp`. -/
theorem latticeLimitTarget_of_algebraicCollarAtLatticeLimit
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
    (h : AlgebraicCollarLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat) :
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
  have hspec := specSO4Reduced_of_algebraicCollarMaster F_sc L F_faith hplaq hℓ M₁ β_cross δβ
    (twoLoopBetaSchedule G L β_cross δβ) K ν hK_top hν hC₀ S hlaws ho4 hreal
    (h β_cross δβ rfl hC₀ hc ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat)
  exact clayCompleteCorrelator_of_identityCover_specSO4Reduced_at_latticeLimit L F_sc hplaq hcR
    hℓ F_faith hβ_pos hβ_top (twoLoopBetaSchedule G L β_cross δβ) K hK_top hKm
    (fun m ↦ by rw [hc1, one_mul, add_zero]) hcold_sc hν hC₀ S hlaws hconv ho4 hreal hEuc hgap
    hUrs hc hLat hΛ mdl₂ hmdl₂_cont hmdl₂_eq hLat2 le_rfl hspec

/-- **`ACSG1f` (`CFP1` with `AlgebraicCollarLayer3BAtLatticeLimitHyp`):**
    From `UnboundedCold`, `CoverFarGeometryTwoLoopLayer2AHyp` (`SAF4a`), and
    `AlgebraicCollarLayer3BAtLatticeLimitHyp` along `dyadicLastColdSchedule G L M₀`, delivers
    `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_algebraicCollar_layer3B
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
          AlgebraicCollarLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h hℓ hU hfg (fun K hK_top hKm ↦
    latticeLimitTarget_of_algebraicCollarAtLatticeLimit L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl F_faith hℓ
      (dyadicLastColdSchedule_pos G L hM₀)
      ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU) hK_top hKm
      (dyadicLastColdSchedule_cold G L hM₀) (h3B K hK_top hKm))

/-- **`ACSG1g` (`CFP4` with `AlgebraicCollarLayer3BAtLatticeLimitHyp`):**
    From single-plaquette `virialTraceShiftDensity` bounds (`VTAC3b`), `SAF4a`, and
    `AlgebraicCollarLayer3BAtLatticeLimitHyp`. -/
theorem clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_algebraicCollar_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ (J_B : Set ℕ) (C_B : ℝ), J_B.Infinite ∧ 0 < C_B ∧
            ∀ k ∈ J_B, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
                C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          AlgebraicCollarLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_algebraicCollar_layer3B L
      hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hfreq hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    (unboundedCold_of_compact_ceiling_frequent_virialTraceShift G L hM hfreq) hfg h3B

/-- **`ACSG1h` (`CFP5` with `AlgebraicCollarLayer3BAtLatticeLimitHyp`):**
    Finish-line crossing-form weld from `defectStep` beyond `lastColdOf`, `SAF4a`, and
    `AlgebraicCollarLayer3BAtLatticeLimitHyp`. -/
theorem clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_algebraicCollar_layer3B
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
          AlgebraicCollarLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_algebraicCollar_layer3B L
      hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hstep hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    ((unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep) hfg h3B

/-!
## Section 2 (`ACSG2`): Two-Sided UV Foil — Algebraic `R⁻⁴` vs False Lattice-Unit `m_CT`
-/

/-- **`ACSG2` (`algebraic_inv_pow4_satisfies_weibull_moments_not_exp_mCT`, `0` open hyps):**
    For every `0 < c_0`:
    1. **Positive UV check:** `f(R) = c_0 * (R : ℝ)⁻¹ ^ 4` satisfies all-order sub-Weibull
       moments `(f R) ^ n ≤ 1 * (c_0 * (R : ℝ)⁻¹ ^ 4) ^ n * (n!) ^ 1` for all `R, n`;
    2. **Negative UV check:** for every lattice-unit exponential rate `0 < m_CT` and prefactor
       `C_CT : ℝ`, `f(R)` strictly violates `C_CT * exp(-(m_CT * (R + 2)))` eventually as
       `R → ∞`. -/
theorem algebraic_inv_pow4_satisfies_weibull_moments_not_exp_mCT {c_0 : ℝ} (hc₀ : 0 < c_0) :
    (∀ R n : ℕ,
      (c_0 * (R : ℝ)⁻¹ ^ 4) ^ n ≤
        1 * (c_0 * (R : ℝ)⁻¹ ^ 4) ^ n * (Nat.factorial n : ℝ) ^ (1 : ℕ)) ∧
    (∀ {m_CT : ℝ}, 0 < m_CT → ∀ C_CT : ℝ,
      ¬ ∀ᶠ R : ℕ in atTop,
        c_0 * (R : ℝ)⁻¹ ^ 4 ≤ C_CT * Real.exp (-(m_CT * ((R : ℝ) + 2)))) := by
  refine ⟨fun R n ↦ ?_, fun {m_CT} hm C_CT hev ↦ ?_⟩
  · rw [one_mul, pow_one]
    have h1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnn : 0 ≤ (c_0 * (R : ℝ)⁻¹ ^ 4) ^ n := by positivity
    exact le_mul_of_one_le_right hnn h1
  · rw [Filter.eventually_atTop] at hev
    obtain ⟨R₀, hR₀⟩ := hev
    set B : ℝ := max 1 ((max 0 C_CT * 3125) / (c_0 * m_CT ^ 5) + 1)
    obtain ⟨R₁, hR₁⟩ := exists_nat_gt B
    let R : ℕ := max (max R₀ 1) R₁
    have hR_ge0 : R₀ ≤ R := le_trans (le_max_left R₀ 1) (le_max_left _ R₁)
    have hR_ge1 : 1 ≤ R := le_trans (le_max_right R₀ 1) (le_max_left _ R₁)
    have hR_gtB : B < (R : ℝ) := lt_of_lt_of_le hR₁ (by exact_mod_cast le_max_right _ R₁)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
    have hle := hR₀ R hR_ge0
    -- Elementary 5th-order lower bound `exp(x) ≥ (x / 5)^5` for `x = m_CT * (R + 2) > 0`
    set x : ℝ := m_CT * ((R : ℝ) + 2)
    have hx_gt : m_CT * (R : ℝ) < x := by dsimp [x]; nlinarith
    have hx_pos : 0 < x := lt_trans (mul_pos hm hR_pos) hx_gt
    have h1 : 1 + x / 5 ≤ Real.exp (x / 5) := by linarith [Real.add_one_le_exp (x / 5)]
    have hpow5 : (x / 5) ^ 5 ≤ Real.exp x := by
      have hp1 : (x / 5) ^ 5 ≤ (1 + x / 5) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      have hp2 : (1 + x / 5) ^ 5 ≤ (Real.exp (x / 5)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1 5
      have hexp5 : (Real.exp (x / 5)) ^ 5 = Real.exp x := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact le_trans hp1 (hexp5 ▸ hp2)
    have hexp_neg : Real.exp (-x) ≤ 3125 / x ^ 5 := by
      rw [Real.exp_neg]
      have hx5_pos : 0 < (x / 5) ^ 5 := pow_pos (by positivity) 5
      have hinv := inv_anti₀ hx5_pos hpow5
      have h3125 : ((x / 5) ^ 5)⁻¹ = 3125 / x ^ 5 := by field_simp [hx_pos.ne']; norm_num
      rwa [← h3125]
    have hC_le : C_CT * Real.exp (-x) ≤ max 0 C_CT * (3125 / (m_CT * (R : ℝ)) ^ 5) := by
      calc C_CT * Real.exp (-x)
          ≤ max 0 C_CT * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right (le_max_right 0 C_CT) (Real.exp_pos _).le
        _ ≤ max 0 C_CT * (3125 / x ^ 5) :=
            mul_le_mul_of_nonneg_left hexp_neg (le_max_left 0 C_CT)
        _ ≤ max 0 C_CT * (3125 / (m_CT * (R : ℝ)) ^ 5) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_max_left 0 C_CT)
            exact div_le_div_of_nonneg_left (by norm_num)
              (pow_pos (mul_pos hm hR_pos) 5)
              (pow_le_pow_left₀ (by positivity) hx_gt.le 5)
    have hcomb : c_0 * (R : ℝ)⁻¹ ^ 4 ≤ max 0 C_CT * (3125 / (m_CT * (R : ℝ)) ^ 5) :=
      le_trans hle hC_le
    have hR5_pos : 0 < (R : ℝ) ^ 5 := pow_pos hR_pos 5
    have hmulR5 : c_0 * (R : ℝ) ≤ (max 0 C_CT * 3125) / m_CT ^ 5 := by
      have hlhs : (R : ℝ) ^ 5 * (c_0 * (R : ℝ)⁻¹ ^ 4) = c_0 * (R : ℝ) := by
        field_simp [hR_pos.ne']
      have hrhs : (R : ℝ) ^ 5 * (max 0 C_CT * (3125 / (m_CT * (R : ℝ)) ^ 5)) =
          (max 0 C_CT * 3125) / m_CT ^ 5 := by
        field_simp [hR_pos.ne', hm.ne']
      have hmul := mul_le_mul_of_nonneg_left hcomb hR5_pos.le
      rwa [hlhs, hrhs] at hmul
    have hR_le : (R : ℝ) ≤ (max 0 C_CT * 3125) / (c_0 * m_CT ^ 5) := by
      rw [mul_comm c_0, div_mul_eq_div_div]
      exact (le_div_iff₀' hc₀).mpr hmulR5
    have hB_ge : (max 0 C_CT * 3125) / (c_0 * m_CT ^ 5) + 1 ≤ B := le_max_right 1 _
    linarith

/-!
## Section 3 (`ACSG3`): Certified Rational Mass-Gap Bracket & Dimensional-Transmutation Ratios
-/

/-- **`ACSG3a` (`log_20_div_17_certified_bounds` — `0` open hypotheses):**
    Pins the universal dimensionless mass-gap numerator `Real.log (20 / 17)` strictly inside the
    width-`1 / 1000` rational interval `(81 / 500, 163 / 1000) = (0.162, 0.163)`. -/
theorem log_20_div_17_certified_bounds :
    (81 / 500 : ℝ) < Real.log (20 / 17) ∧ Real.log (20 / 17) < 163 / 1000 := by
  refine ⟨?_, ?_⟩
  · -- Lower bound via `exp(-1/500) ≥ 499/500` and `(500/499)^81 < 20/17`
    have hbase : (499 / 500 : ℝ) ≤ Real.exp (-1 / 500 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 500 : ℝ)]
    have hinv : Real.exp (1 / 500 : ℝ) ≤ 500 / 499 := by
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 499 / 500) hbase
      have hexp_inv : (Real.exp (-1 / 500 : ℝ))⁻¹ = Real.exp (1 / 500 : ℝ) := by
        rw [← Real.exp_neg]; congr 1; norm_num
      have hrat_inv : ((499 / 500 : ℝ))⁻¹ = 500 / 499 := by norm_num
      rwa [hexp_inv, hrat_inv] at hi
    have hpow : Real.exp (81 / 500 : ℝ) ≤ (500 / 499 : ℝ) ^ (81 : ℕ) := by
      have hp := pow_le_pow_left₀ (Real.exp_pos _).le hinv 81
      have hexp81 : (Real.exp (1 / 500 : ℝ)) ^ (81 : ℕ) = Real.exp (81 / 500 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rwa [hexp81] at hp
    have hnum : ((500 / 499 : ℝ) ^ (81 : ℕ)) < 20 / 17 := by norm_num
    have hlt : Real.exp (81 / 500 : ℝ) < 20 / 17 := lt_of_le_of_lt hpow hnum
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog
  · -- Upper bound via `1 + 163/64000 ≤ exp(163/64000)` and `20/17 < (64163/64000)^64`
    have hbase : (64163 / 64000 : ℝ) ≤ Real.exp (163 / 64000 : ℝ) := by
      linarith [Real.add_one_le_exp (163 / 64000 : ℝ)]
    have hpow : ((64163 / 64000 : ℝ) ^ (64 : ℕ)) ≤ Real.exp (163 / 1000 : ℝ) := by
      have hp := pow_le_pow_left₀ (by norm_num) hbase 64
      have hexp64 : (Real.exp (163 / 64000 : ℝ)) ^ (64 : ℕ) = Real.exp (163 / 1000 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rwa [hexp64] at hp
    have hnum : (20 / 17 : ℝ) < (64163 / 64000 : ℝ) ^ (64 : ℕ) := by norm_num
    have hlt : (20 / 17 : ℝ) < Real.exp (163 / 1000 : ℝ) := lt_of_lt_of_le hnum hpow
    have hlog := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog

/-- **`ACSG3b` (`massGap_over_transmutedLambdaYM_eq` — `0` open hypotheses):**
    Exact dimensionless mass-gap-to-scale identity for any compact connected simple Lie group
    `(G, L)`, confinement length `0 < ℓ_conf`, coarse cell count `0 < M₀`, and crossover
    coupling `β_cross`:
    `(Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM G L ℓ_conf M₀ β_cross =
      (Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (β_cross / oneLoopBetaSlope4D G L)`,
    canceling the physical length unit `ℓ_conf` identically. -/
theorem massGap_over_transmutedLambdaYM_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀) (β_cross : ℝ) :
    (Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM G L ℓ_conf M₀ β_cross =
      (Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (β_cross / oneLoopBetaSlope4D G L) := by
  have hM : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
  have hM_ne : (M₀ : ℝ) ≠ 0 := hM.ne'
  unfold transmutedLambdaYM
  have hneg : -β_cross / oneLoopBetaSlope4D G L = -(β_cross / oneLoopBetaSlope4D G L) :=
    neg_div _ _
  rw [hneg, Real.exp_neg]
  field_simp [hℓ_ne, hM_ne, (Real.exp_pos (β_cross / oneLoopBetaSlope4D G L)).ne']

/-- **`ACSG3c` (`su2_oneLoopBetaSlope_and_massGap_ratio` — `0` open hypotheses):**
    Explicit `SU(2)` evaluation (`killingRatio = 4`, `oneLoopBetaSlope4D = 11 / (6 * π^2)`) and
    certified quantitative mass-gap-to-`Λ_YM` ratio bounds:
    1. `oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup = 11 / (6 * Real.pi ^ 2)`;
    2. `(Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM SU2Group
         su2IsCompactConnectedSimpleLieGroup ℓ_conf M₀ β_cross =
         (Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (6 * Real.pi ^ 2 * β_cross / 11)`;
    3. Certified strict bracket `(81 / (500 * (M₀ : ℝ))) * exp(6 * π^2 * β_cross / 11) <
       Δ / Λ_YM < (163 / (1000 * (M₀ : ℝ))) * exp(6 * π^2 * β_cross / 11)`. -/
theorem su2_oneLoopBetaSlope_and_massGap_ratio
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀) (β_cross : ℝ) :
    let L₂ := su2IsCompactConnectedSimpleLieGroup
    oneLoopBetaSlope4D SU2Group L₂ = 11 / (6 * Real.pi ^ 2) ∧
    (Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM SU2Group L₂ ℓ_conf M₀ β_cross =
      (Real.log (20 / 17) / (M₀ : ℝ)) * Real.exp (6 * Real.pi ^ 2 * β_cross / 11) ∧
    (81 / (500 * (M₀ : ℝ))) * Real.exp (6 * Real.pi ^ 2 * β_cross / 11) <
      (Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM SU2Group L₂ ℓ_conf M₀ β_cross ∧
    (Real.log (20 / 17) / ℓ_conf) / transmutedLambdaYM SU2Group L₂ ℓ_conf M₀ β_cross <
      (163 / (1000 * (M₀ : ℝ))) * Real.exp (6 * Real.pi ^ 2 * β_cross / 11) := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsl : oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) := by
    rw [(oneLoopSlope_and_dyadicStep_pos SU2Group su2IsCompactConnectedSimpleLieGroup).2.2.1,
      killingRatio_su2_eq_kappaFund.1]
    field_simp [hpi]
    norm_num
  have hrat := massGap_over_transmutedLambdaYM_eq SU2Group su2IsCompactConnectedSimpleLieGroup
    hℓ hM₀ β_cross
  have hexp_arg : β_cross / oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      6 * Real.pi ^ 2 * β_cross / 11 := by
    rw [hsl]
    field_simp [hpi]
  rw [hexp_arg] at hrat
  have hb := log_20_div_17_certified_bounds
  have hM : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hexp_pos : 0 < Real.exp (6 * Real.pi ^ 2 * β_cross / 11) := Real.exp_pos _
  refine ⟨hsl, hrat, ?_, ?_⟩
  · rw [hrat]
    have hdiv : 81 / (500 * (M₀ : ℝ)) < Real.log (20 / 17) / (M₀ : ℝ) := by
      have h1 : 81 / (500 * (M₀ : ℝ)) = (81 / 500 : ℝ) / (M₀ : ℝ) := by ring
      rw [h1]
      exact div_lt_div_of_pos_right hb.1 hM
    exact mul_lt_mul_of_pos_right hdiv hexp_pos
  · rw [hrat]
    have hdiv : Real.log (20 / 17) / (M₀ : ℝ) < 163 / (1000 * (M₀ : ℝ)) := by
      have h1 : 163 / (1000 * (M₀ : ℝ)) = (163 / 1000 : ℝ) / (M₀ : ℝ) := by ring
      rw [h1]
      exact div_lt_div_of_pos_right hb.2 hM
    exact mul_lt_mul_of_pos_right hdiv hexp_pos

end

end Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
