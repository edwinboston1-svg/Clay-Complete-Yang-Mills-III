/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Continuum `SO(4)`, Combes–Thomas Collar Moments, Witness-Free Ward, Even-Jet Midpoint OPE, and
# All-20-Family Spectral-Gap Master Weld
# (`Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D`, `ICSM1`–`ICSM4`)

Unifies the Wave-4A Ward/collar/short-distance modules
(`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D`,
`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D`), the Wave-6 non-primary reflection-wired
package (`IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D`), the Wave-7 UV variance-floor +
continuum `SO(4)` Symanzik bridge (`IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`), and
the all-`20`-family Layer-3A master dichotomy (`All20FamiliesLayer3ATransferMasterWeld4D`) into a
single Layer-3B master surface (`ICSM1`–`ICSM4`).

## Attribution (`W = 0`)

- Combes–Thomas exponential resolvent/Gibbs covariance decay (Combes–Thomas 1973; Dobrushin
  1968), hypercubic parity cancellation of odd Taylor OPE jets, Symanzik `O(a^2)` lattice
  improvement (Symanzik 1983; Lüscher–Weisz 1985), Osterwalder–Schrader reconstruction, and
  Hasenfratz 1-loop central-quotient coupling shifts carry classical credit `W = 0`.
- No proof holes, no added postulates, no kernel-bypass evaluators, no direct Mathlib-prefix
  import, `set_option autoImplicit false`, and zero linter suppressions.

## What this file proves

1. **`ICSM1` (`icsmCombesThomasMomConst`,
   `canonicalTower_latRenormSymDivStress_isotropic_and_clover_offDiag_eq`,
   `canonicalTower_ward_four_way_iff`,
   `collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower`):**
   - Specializes `ILWA1a` and `ILWA1b` to `P_rl = riemLoopCenteredRenormTower4D ... P_can` over
     `canonicalReflWiredTower4D`, proving exact vanishing of the off-diagonal stress anisotropy
     sum (`Z_2pp_off - Z_2pp_diag = 0`, `Z_trace_mix = 1`) at every spacing `m` and configuration
     `U`, plus finite-spacing off-diagonal equality of `latRenormSymDivStress` and
     `latWardCloverDefect` (`spectatorLinkContactOp = 0`);
   - Proves the lossless four-way equivalence (`A ↔ B`, `B ↔ C`, `C ↔ D`) between `IVFS3c`'s
     per-test-function 5-witness Ward clause, `ILWA3b`'s per-direction Clover defect limit,
     `SCWO2a`'s witness-free `r_ord + 2` `latRenormSymDivStress → 0` limit, and all-arity
     `m_ord + 1 ≥ 1` `latRenormSymDivStress → 0` (plus exact `m_ord = 0` finite-`m` vanishing);
   - Derives automatic cold-vacuum shift bounds (`0` `c_vac` hypothesis) and all-order
     sub-Gaussian (`M_mom = 1`, `L_weib = 1`) conditional collar integer moments for `IVFS3c` from
     Combes–Thomas single-plaquette shell covariance decay (`0 < m_CT`) + explicit `G_locᶜ`
     exponential tail (`0 < γ_lf`).
2. **`ICSM2` (`canonicalTower_symMidpoint_even_and_movingOctave_wilsonC`,
   `canonicalTower_gball_ope_of_evenTaylor_and_cellLip`):**
   - Proves unconditional exact diagonal midpoint inversion parity (`0` rounding defect) for every
     `FullChannelIdx4D` channel of `idcCentredScaledObs4D` on `P_rl`, plus constructive `ILWA2a`
     moving-octave power-log conversion for `wilsonC` on `0 < |z| ≤ movingOctaveRadiusCap`;
   - Discharges `IVFS3c`'s all-`(u_L, u_R)` `mcboBallCondOPEDefect` obligation on
     `0 < |z| ≤ min 1 r_base` from midpoint parity + Taylor jet + even-degree (`deg4D α % 2 = 0`)
     Wilson matching at `x₀` + `ρ / |z|^9` cell-Lipschitz shift (`0 ≤ max 0 C_lf_ball`
     automatic).
3. **`ICSM3` (`Layer3BIdentityCoverContinuumSO4MasterHyp`,
   `Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp`,
   `so4AndUVFloorReduced_of_continuumSO4Master`,
   `nonPrimaryReflReduced_of_continuumSO4Master`,
   `clayComplete4D_of_simplyConnected_continuumSO4Master`,
   `sun_clayComplete4D_of_continuumSO4Master`,
   `su3_clayComplete4D_of_continuumSO4Master`,
   `simplyConnected_faithful_clayComplete4D_of_continuumSO4Master`):**
   Packages the unified Layer-3B master surface (`0` `let`/`letI`/`have`/`haveI` in `Prop`, `0`
   unused binders) and welds it into `GroundedYangMills4D`, `ClayCompleteFaithfulYangMills4D`,
   `ClayCompleteYangMills4D`, global 2-point `HasTubePolyBound 1`, CFT power-law exclusion, and
   trace-anomaly `Θ ≠ 0` across simply-connected faithful groups, `SU(n)` (`2 ≤ n`), and
   `SU(3)`.
4. **`ICSM4` (`all20_families_layer3A_and_continuumSO4_master_dichotomy`,
   `icsm_su2_su3_so3_and_all20_master_checks`):**
   Synthesizes the complete `9 + 1 + 10 = 20` Cartan–quotient Layer-3A + Layer-3B dichotomy
   (strictly `§9CM`-safe separated-point `offDiagShell4D` `MinimalLayer3AGoodEventHyp` on
   `2 ≤ F.pi1Order`) and certifies concrete unconditional `SU(2)`, `SU(3)`, `SO(3)`, and all-`20`
   laws.

## What this file does not prove

- `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. Positive-coupling
  cold boxes (`swapDefect4D ≤ 1 / 80`) and `CoverSpanningCutSetLayer2AHyp` remain explicit inputs.
- Combes–Thomas single-plaquette shell covariance decay + exponential `G_locᶜ` large-field tail,
  witness-free lattice stress 4-divergence vanishing (`latRenormSymDivStress → 0`), `SO(4)` tree
  kernel + `O(a_m^2)` Symanzik anisotropy + loop remainder, small-field `0^{-+}`/`2^{++}`/Weyl
  variance floors, `∀ D` GNS Gram margin dominance + Noether cutoff limit, and midpoint even-jet
  Wilson matching + cell-Lipschitz `G_ball` OPE remain explicit hypotheses inside
  `Layer3BIdentityCoverContinuumSO4MasterHyp`.
- On `Spin(4k)` and the `10` central-quotient families (`2 ≤ F.pi1Order`), separated-point
  `MinimalLayer3AGoodEventHyp` (`L3AM1c`) remains explicit, topological `[SimplyConnectedSpace]`
  for spin/exceptional groups is supplied via `UnivCover` or explicit instance, and the 4D
  continuum Yang–Mills mass gap is not proved unconditionally.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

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
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AdjointCompactSimpleGroup4D Aperanton.ExceptionalCompactLieGroups4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientTwoBridgeCorrelator4D Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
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
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

noncomputable section

local instance icsmTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (`ICSM1`): Canonical-Tower Isotropic Stress Divergence, Four-Way Ward Equivalence,
and Combes–Thomas → Sub-Gaussian Collar Moment Discharge
-/

section CanonicalWardAndCollarMoments

/-- Closed-form positive sub-Gaussian collar moment constant combining the `SCWO1a`
    Combes–Thomas boundary-plaquette sum `768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)`
    and the automatic cold-vacuum shift `(c_ct + 1)` on `canonicalReflWiredTower4D`. -/
def icsmCombesThomasMomConst (C_CT m_CT : ℝ) (p_uv : ℕ) : ℝ :=
  2 * (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) + 1

private lemma icsmCombesThomasMomConst_pos (C_CT m_CT : ℝ) (p_uv : ℕ) :
    0 < icsmCombesThomasMomConst C_CT m_CT p_uv := by
  unfold icsmCombesThomasMomConst
  have h1 : (1 : ℝ) ≤ max 1 (combesThomasToPolyConst C_CT m_CT p_uv) := le_max_left 1 _
  linarith

private lemma icsm_continuous_annulusCollarDiff
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) (hψ : Continuous (ψ z)) :
    Continuous (annulusCollarDiff G s β M R ψ z) := by
  unfold annulusCollarDiff
  exact continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_ballCondExpect G hs β M (R + j.1) z hψ).2).sub continuous_const)

/-- **`ICSM1a-1` (`canonicalTower_latRenormSymDivStress_isotropic_and_clover_offDiag_eq` — zero
    open hypotheses):**
    On `P_rl = riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ) (canonicalReflWiredTower4D ...)`:
    1. **Exact Off-Diagonal Stress Anisotropy Cancellation (`Z_2pp_off - Z_2pp_diag = 0`,
       `Z_trace_mix = 1`):**
       At every level `m : ℕ`, direction `ν : Fin 4`, site `x`, and configuration `U`,
       `latRenormSymDivStress` equals `a_m⁻¹ * (a_m⁻¹ ^ 4) * latSymDivStressCov` plus
       `(8 * a_m)⁻¹ * (twoLoopCubeField4D ... (x + e_ν) - twoLoopCubeField4D ... (x - e_ν))`
       with zero off-diagonal anisotropy remainder;
    2. **Exact Finite-Spacing Off-Diagonal Clover Equality (`ILWA1b` on `P_rl`):**
       For any local Haar link-variation step `(e_at, g_step, K_pre)` and any Schwartz test
       function `F` supported inside `offDiagShell4D (r_ord + 2) δ ∩ ballN (r_ord + 2)
       (M_m * a_m / 4)` once `2 * (r_sd + r_chan + 2) * a_m ≤ δ` and `2 * δ ≤ M_m * a_m`,
       `latticeMixedSchwinger ... latRenormSymDivStress F` equals
       `latticeMixedSchwinger ... latWardCloverDefect F` identically (`spectatorLinkContactOp =
       0`). -/
theorem canonicalTower_latRenormSymDivStress_isotropic_and_clover_offDiag_eq
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    let φ_0pp := twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K
    (∀ (m : ℕ) (ν : Fin 4) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl
          (a_lat m) m ν x U =
        (a_lat m)⁻¹ * ((a_lat m)⁻¹ ^ 4) * latSymDivStressCov L.carrier.wilsonPlaq ν x U +
          (8 * a_lat m)⁻¹ *
            (φ_0pp m (x + Pi.single ν 1) U - φ_0pp m (x - Pi.single ν 1) U)) ∧
    (∀ (m r_ord r_sd r_chan : ℕ) (ν : Fin 4) (i₀ : Fin (r_ord + 2))
      (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      {ι : Type} [Fintype ι]
      (e_at : ι → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        Link4D (cube4 (twoLoopTorusSide M₁ K m)))
      (g_step : ι → G)
      (K_pre : ι → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
      (F : SchwartzMap (SpacetimeN (r_ord + 2)) ℂ) {δ : ℝ},
      0 < δ →
      ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a_lat m ≤ δ →
      2 * δ ≤ (twoLoopTorusSide M₁ K m : ℝ) * a_lat m →
      (∀ j : Fin (r_ord + 2),
        channelLocalityRadius4D (fun _ ↦ 1) P_rl.r_mix (ξ₀ j) m ≤ r_chan) →
      (∀ (α : ι) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at α x).1 ∧
        Continuous (K_pre α x)) →
      (∀ y : SpacetimeN (r_ord + 2), F y ≠ 0 →
        y ∈ offDiagShell4D (r_ord + 2) δ ∧
          y ∈ ballN (r_ord + 2) ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4)) →
      latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl
              (a_lat m) m ν)) F =
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl
              (a_lat m) (twoLoopBetaSchedule G L β_cross δβ m) m ν e_at g_step K_pre)) F) := by
  intro a_lat P_rl φ_0pp
  have ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K k))),
      Continuous (φ_0pp k x) :=
    fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1
  have hφ_sh : ∀ (k : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K k)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K k)) → G),
      φ_0pp k (x + v) (shiftConfig v U) = φ_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  refine ⟨fun m ν x U ↦ ?_, fun m r_ord r_sd r_chan ν i₀ ξ₀ ι _ e_at g_step K_pre F {δ}
    hδ ha_sm hbox hr_ch hEK hF_supp ↦ ?_⟩
  · have hdec := latRenormSymDivStress_iso_aniso_trace_decomp L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) φ_0pp P_rl (a_lat m) m ν x U
    have hdiag : P_rl.Z_2pp_diag m = (a_lat m)⁻¹ ^ 4 := rfl
    have hoff : P_rl.Z_2pp_off m = (a_lat m)⁻¹ ^ 4 := rfl
    have htr : P_rl.Z_trace_mix m = 1 := rfl
    rw [hdec, hdiag, hoff, htr, sub_self, mul_zero, zero_mul, add_zero, mul_one]
  · have hlaws := fun j : Fin (r_ord + 2) ↦
      latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
        (fun _ ↦ 1)
        (fun k x g U ↦ by
          dsimp only [φ_0pp, twoLoopCubeField4D, rescaledCubeField, aff]
          rw [plaqCubeCellField_gauge_inv L.carrier])
        hφ_sh
        (fun k x U V hUV ↦ by
          dsimp only [φ_0pp, twoLoopCubeField4D, rescaledCubeField, aff]
          rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV])
        hφ_cont P_rl (ξ₀ j) m
    exact (latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) φ_0pp hφ_cont P_rl (a_lat m)
      (twoLoopBetaSchedule G L β_cross δβ m) m r_ord ν i₀
      (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl
        (ξ₀ j) m)
      (fun j x ↦ (hlaws j).2.2.2 x)
      e_at g_step K_pre (fun α x ↦ (hEK α x).2) F).2
      (ha_pos m) hδ ha_sm hbox
      (fun j z U₁ U₂ hU ↦ (hlaws j).2.2.1 z U₁ U₂ fun e ⟨Δ, hΔ_le, hΔ_eq⟩ ↦
        hU e ⟨Δ, fun μ ↦ (hΔ_le μ).trans (Int.ofNat_le.mpr (hr_ch j)), hΔ_eq⟩)
      (fun α x ↦ (hEK α x).1) hF_supp

/-- **`ICSM1a-2` (`canonicalTower_ward_four_way_iff` — zero open hypotheses):**
    Under `0 < ℓ_conf` and `Tendsto K atTop atTop`, proves on `P_rl` both exact finite-`m`
    vanishing at `m_ord = 0` (`1`-point `OffDiagSchwartzSubmodule 1`) and the lossless four-way
    equivalence (`A ↔ B`, `B ↔ C`, `C ↔ D`) between:
    - `(A)` `IVFS3c`'s per-test-function 5-witness Ward clause,
    - `(B)` `ILWA3b`'s per-direction `latWardCloverDefect → 0` clause,
    - `(C)` `SCWO2a`'s witness-free `r_ord + 2` `latRenormSymDivStress → 0` limit, and
    - `(D)` full all-arity `m_ord + 1 ≥ 1` witness-free `latRenormSymDivStress → 0`. -/
theorem canonicalTower_ward_four_way_iff
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    let φ_0pp := twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K
    let A : Prop := ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                φ_0pp P_rl (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_rl (a_lat m) m ν_dir x U -
                localFiniteStepSDOp L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (e_at m) (g_step m) (K_pre m) x U)) G_s.1)
          atTop (𝓝 0)
    let B : Prop := ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
          (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          Tendsto (fun m : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_rl (ξ₀ j) m) i₀
                (latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_rl (a_lat m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
                  (e_at m) (g_step m) (K_pre m))) G_s.1)
            atTop (𝓝 0)
    let C : Prop := ∀ (ν_dir : Fin 4) (r_ord : ℕ)
      (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1)
        atTop (𝓝 0)
    let D : Prop := ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1)
        atTop (𝓝 0)
    (∀ (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
      (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ),
      latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) 1
        (Function.update
          (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            φ_0pp P_rl (ξ₀ j) m) i₀
          (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1 = 0) ∧
    (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ D) := by
  intro a_lat P_rl φ_0pp A B C D
  have hred := idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K hK_top
    P_rl
  have hscwo := ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp L F_faith hℓ M₁ β_cross δβ
    K hK_top P_rl
  have hB_to_A : B → A := by
    intro hB r_ord ξ₀ i₀ ν_dir G_s
    obtain ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hlim⟩ := hB ν_dir
    exact ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hlim r_ord ξ₀ i₀ G_s⟩
  have hA_to_D : A → D := hred.2
  have hD_to_C : D → C :=
    fun hD ν_dir r_ord ξ₀ i₀ G_s ↦ hD (r_ord + 1) ξ₀ i₀ ν_dir G_s
  have hC_to_B : C → B := fun hC ↦ hscwo.mpr hC
  exact ⟨hred.1,
    ⟨fun hA ↦ hC_to_B (hD_to_C (hA_to_D hA)), hB_to_A⟩,
    ⟨fun hB ↦ hD_to_C (hA_to_D (hB_to_A hB)), hC_to_B⟩,
    ⟨fun hC ↦ hA_to_D (hB_to_A (hC_to_B hC)), hD_to_C⟩⟩

/-- **`ICSM1b` (`collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower`):**
    Connects `SCWO1a-2` (`collarWeibullMGF_of_combesThomas_shellDecay`), `ICNR4`
    (`HasPolyBoundedRenormMultipliers4D` of `canonicalReflWiredTower4D`), `ICFW`
    (`idcRawField_subExp_of_polyBoundedMultipliers`), and `CVBT` (`uvAnnulusRadius_bounds`,
    `ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff`,
    `const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually`):
    from Combes–Thomas single-plaquette shell covariance decay (`0 < m_CT`) on `G_loc α m R_m`
    and explicit `G_locᶜ` exponential tail (`0 < γ_lf`), derives **with zero `c_vac`, `L_weib`,
    or `M_mom` hypothesis**:
    1. `0 < icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α)`,
    2. automatic cold-vacuum shift
       `|annulusCondCentred ... 0 1| ≤ (c_ct α + 1) * R_m^{-p_uv α}`,
    3. pointwise good-event bound `|annulusCondCentred ... 0 U| ≤ icsmCombesThomasMomConst *
       R_m^{-p_uv α}`, and
    4. all-order sub-Gaussian (`M_mom = 1, L_weib = 1`) conditional collar moments for `IVFS3c`.
-/
theorem collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf m_CT : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hm_CT : 0 < m_CT)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (C_CT C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (α : FullChannelIdx4D) {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_ct_tail : ∀ᶠ m : ℕ in atTop,
      (∀ U ∈ G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
        ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
          |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV α m 0) 1 U p t| ≤
            C_CT α * Real.exp
              (-(m_CT *
                ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1 + 2 : ℕ) : ℝ)))) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
        C_lf_1 α *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    0 < icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α) ∧
    ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let R_m := uvAnnulusRadius δ a_m
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
      let ψ_m :=
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K P_rl canonicalReflWiredPUV α m
      let c_ct := 768 * max 1 (combesThomasToPolyConst (C_CT α) m_CT (canonicalReflWiredPUV α))
      let c_tot := icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α)
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 1| ≤
        (c_ct + 1) * (((R_m : ℝ))⁻¹) ^ (canonicalReflWiredPUV α) ∧
      (∀ U ∈ G_loc α m R_m,
        |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤
          c_tot * (((R_m : ℝ))⁻¹) ^ (canonicalReflWiredPUV α)) ∧
      (∀ (n : ℕ) (W : Link4D (cube4 M_m) → G),
        ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
          ((G_loc α m R_m).indicator
            (fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ^ n)) W ≤
          1 * (c_tot * (((R_m : ℝ))⁻¹) ^ (canonicalReflWiredPUV α)) ^ n *
            (Nat.factorial n : ℝ) ^ 1) := by
  refine ⟨icsmCombesThomasMomConst_pos (C_CT α) m_CT (canonicalReflWiredPUV α), ?_⟩
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  let P_can := canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁) hsp.1
  let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) P_can
  have hcan := (canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero 2 le_rfl 2 le_rfl).1
    L F_faith hℓ M₁ K
  set c_rate : ℝ := γ_lf * δ / 96
  have hc_rate : 0 < c_rate := div_pos (mul_pos hγ_lf hδ_pos) (by norm_num)
  have hev_sub := idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K
    P_can hcan.2.2.1 hcan.2.2.2.1 canonicalReflWiredPUV α hc_rate
  set r_sw : ℕ := idcSwitchLevel P_rl α
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
    have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((r_sw : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((r_sw : ℝ) + 3))
    exact hlim0.eventually (Iic_mem_nhds hδ_pos)
  set p_α : ℕ := canonicalReflWiredPUV α
  set C_tail_pow : ℝ := 2 * max 1 |C_lf_1 α| * ((δ / 16) ^ p_α + 1)
  have hev_pow_exp := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
    C_tail_pow p_α hc_rate
  filter_upwards [hev_ct_tail, hev_sub, hev_sep, hev_pow_exp]
    with m ⟨hm_ct, hm_tail⟩ hm_sub hm_sep hm_pexp
  set M_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set R_m := uvAnnulusRadius δ a_m
  have ha_pos : 0 < a_m := hsp.1 m
  have hb_R := uvAnnulusRadius_bounds (r_loc := r_sw) ha_pos hδ_pos hm_sep
  have hR1 : 1 ≤ R_m := hb_R.1
  have hr_sw_le : r_sw ≤ R_m := hb_R.2.1
  set ψ_m := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K P_rl canonicalReflWiredPUV α m
  have hψ_cont : Continuous (ψ_m 0) :=
    (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K P_rl canonicalReflWiredPUV α m).1 0
  have hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
      (∀ e : Link4D (cube4 M_m), ballLinkPred M_m R_m 0 e → U₁ e = U₂ e) →
      ψ_m 0 U₁ = ψ_m 0 U₂ :=
    (idcRawField_local_at_switchLevel L F_faith ℓ_conf M₁ β_cross δβ K P_rl
      canonicalReflWiredPUV α m 0).2 hr_sw_le
  set E_ev := G_loc α m R_m
  have hE_meas : MeasurableSet E_ev := hG_meas α m R_m
  set c_ct : ℝ := 768 * max 1 (combesThomasToPolyConst (C_CT α) m_CT p_α)
  have hc_ct_pos : 0 < c_ct := by
    dsimp only [c_ct]
    have h1 : (1 : ℝ) ≤ max 1 (combesThomasToPolyConst (C_CT α) m_CT p_α) := le_max_left 1 _
    linarith
  set r_pow : ℝ := (((R_m : ℝ))⁻¹) ^ p_α
  have hscwo := collarWeibullMGF_of_combesThomas_shellDecay G hs_sc (β_sc m) hR1 ψ_m hψ_cont
    hψ_loc (C_CT α) hm_CT p_α 1 E_ev hm_ct
  have hcol_good : ∀ U ∈ E_ev,
      |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤ c_ct * r_pow :=
    fun U hU ↦ (hscwo.1 U hU).1
  have hcv := ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff G hs_sc
    (β_sc m) M_m R_m ψ_m hψ_cont
  have hZ_pos := wilsonPartition4D_pos G hs_sc (β_sc m) (cube4 M_m)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M_m) hs_sc (β_sc m)
  obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M_m)) := by unfold linkHaar4D; infer_instance
  have hint_indc : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G (cube4 M_m)) := by
    refine Integrable.of_bound
      ((hB_cont.measurable.mul (measurable_const.indicator hE_meas.compl)).aestronglyMeasurable)
      (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_max)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := (Real.exp_pos _).le
    have hi_nn : 0 ≤ E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hi_le1 : E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
      by_cases hU : U ∈ E_evᶜ <;> simp [hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    exact (mul_le_mul_of_nonneg_left hi_le1 hw_nn).trans (by simpa using hBW (Set.mem_univ U))
  have hint_col : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|)
      (linkHaar4D G (cube4 M_m)) :=
    (hB_cont.mul (icsm_continuous_annulusCollarDiff hs_sc (β_sc m) M_m R_m ψ_m 0 hψ_cont).abs
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t1 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      (c_ct * r_pow)) (linkHaar4D G (cube4 M_m)) :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_t2 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
      (linkHaar4D G (cube4 M_m)) := by
    have hfn : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
        fun U ↦ (2 * siteZeroSupNorm ψ_m) *
          (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := funext fun _ ↦ by ring
    rw [hfn]
    exact hint_indc.const_mul _
  have hym_abs_le : |ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0)| ≤
      c_ct * r_pow +
        2 * siteZeroSupNorm ψ_m *
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos]
    have hw_pos : ∀ U : Link4D (cube4 M_m) → G,
        0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := fun _ ↦ Real.exp_pos _
    have hpt_dom : ∀ U : Link4D (cube4 M_m) → G,
        |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤
          c_ct * r_pow + 2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U := by
      intro U
      by_cases hU : U ∈ E_ev
      · have hnot : U ∉ E_evᶜ := not_not_intro hU
        rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
        exact hcol_good U hU
      · have hc_mem : U ∈ E_evᶜ := hU
        rw [Set.indicator_of_mem hc_mem, mul_one]
        have hcr_nn : 0 ≤ c_ct * r_pow := by positivity
        linarith [hcv.2.2 U]
    have h1 := abs_integral_le_integral_abs.trans
      (MeasureTheory.integral_mono
        (by
          have ha : (fun U ↦ |wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|) =
              fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| :=
            funext fun U ↦ by rw [abs_mul, abs_of_pos (hw_pos U)]
          rw [ha]; exact hint_col)
        (hint_t1.add hint_t2)
        (fun U ↦ by
          rw [abs_mul, abs_of_pos (hw_pos U)]
          dsimp only [Pi.add_apply]
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt_dom U) (hw_pos U).le))
    have hsplit : (∫ U, (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (c_ct * r_pow) +
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
          ∂(linkHaar4D G (cube4 M_m))) /
        wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
        c_ct * r_pow +
          2 * siteZeroSupNorm ψ_m *
            ((∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (cube4 M_m))) /
              wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) := by
      rw [integral_add hint_t1 hint_t2, add_div, integral_mul_const]
      have hpart_eq : (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U
            ∂(linkHaar4D G (cube4 M_m))) * (c_ct * r_pow) /
          wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) = c_ct * r_pow := by
        change wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) * (c_ct * r_pow) /
          wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) = c_ct * r_pow
        exact mul_div_cancel_left₀ (c_ct * r_pow) hZ_pos.ne'
      have hp2 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          (2 * siteZeroSupNorm ψ_m * E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          fun U ↦ (2 * siteZeroSupNorm ψ_m) *
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              E_evᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := funext fun _ ↦ by ring
      rw [hpart_eq, hp2, integral_const_mul, mul_div_assoc]
    exact (div_le_div_of_nonneg_right h1 hZ_pos.le).trans_eq hsplit
  have hbad_le_rpow : 2 * siteZeroSupNorm ψ_m *
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      r_pow := by
    have hR_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
    have hR_upper : (R_m : ℝ) ≤ (δ / 16) * a_m⁻¹ := by
      have h1 := hb_R.2.2.1
      rw [← le_div_iff₀ ha_pos, div_eq_mul_inv] at h1
      exact h1
    have hR_pow_le : (R_m : ℝ) ^ p_α ≤ ((δ / 16) ^ p_α + 1) * a_m⁻¹ ^ p_α := by
      calc (R_m : ℝ) ^ p_α
          ≤ ((δ / 16) * a_m⁻¹) ^ p_α := pow_le_pow_left₀ hR_pos.le hR_upper _
        _ = (δ / 16) ^ p_α * a_m⁻¹ ^ p_α := mul_pow _ _ _
        _ ≤ ((δ / 16) ^ p_α + 1) * a_m⁻¹ ^ p_α :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have htail_abs : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        max 1 |C_lf_1 α| * Real.exp (-(γ_lf * (R_m : ℝ))) :=
      hm_tail.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self (C_lf_1 α)).trans (le_max_right 1 |C_lf_1 α|)) (Real.exp_pos _).le)
    have hexp_R : Real.exp (-(γ_lf * (R_m : ℝ))) ≤ Real.exp (-(4 * c_rate / a_m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hR_lo : δ / (24 * a_m) ≤ (R_m : ℝ) := hb_R.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hR_lo hγ_lf.le
      have heq : γ_lf * (δ / (24 * a_m)) = 4 * c_rate / a_m := by
        dsimp only [c_rate]; ring
      linarith
    have hsup_nn := (siteZeroSupNorm_laws ψ_m hψ_cont).1
    have hprod_le1 : (2 * siteZeroSupNorm ψ_m *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) *
        (R_m : ℝ) ^ p_α ≤ 1 := by
      have hym_nn : 0 ≤ ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) := by
        unfold ymExpect4D
        exact div_nonneg
          (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)) hZ_pos.le
      have ht_le : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          max 1 |C_lf_1 α| * Real.exp (-(4 * c_rate / a_m)) :=
        htail_abs.trans (mul_le_mul_of_nonneg_left hexp_R (by positivity))
      have h12 : 2 * siteZeroSupNorm ψ_m *
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_evᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          2 * Real.exp (c_rate / a_m) *
            (max 1 |C_lf_1 α| * Real.exp (-(4 * c_rate / a_m))) := by
        calc 2 * siteZeroSupNorm ψ_m * _
            ≤ 2 * Real.exp (c_rate / a_m) * _ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_sub zero_le_two) hym_nn
          _ ≤ 2 * Real.exp (c_rate / a_m) *
                (max 1 |C_lf_1 α| * Real.exp (-(4 * c_rate / a_m))) :=
              mul_le_mul_of_nonneg_left ht_le (by positivity)
      calc (2 * siteZeroSupNorm ψ_m *
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) * (R_m : ℝ) ^ p_α
          ≤ (2 * Real.exp (c_rate / a_m) *
              (max 1 |C_lf_1 α| * Real.exp (-(4 * c_rate / a_m)))) *
              (((δ / 16) ^ p_α + 1) * a_m⁻¹ ^ p_α) :=
            mul_le_mul h12 hR_pow_le (by positivity) (by positivity)
        _ = (C_tail_pow * a_m⁻¹ ^ p_α) *
              (Real.exp (c_rate / a_m) * Real.exp (-(4 * c_rate / a_m))) := by
            dsimp only [C_tail_pow]; ring
        _ ≤ Real.exp (c_rate / a_m) *
              (Real.exp (c_rate / a_m) * Real.exp (-(4 * c_rate / a_m))) :=
            mul_le_mul_of_nonneg_right hm_pexp (by positivity)
        _ = Real.exp (-(2 * c_rate / a_m)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by
            have hpos : 0 < 2 * c_rate / a_m := div_pos (by positivity) ha_pos
            linarith)
    have hRpow_pos : 0 < (R_m : ℝ) ^ p_α := pow_pos hR_pos _
    have hrpow_eq : r_pow = ((R_m : ℝ) ^ p_α)⁻¹ := inv_pow (R_m : ℝ) p_α
    rw [hrpow_eq]
    calc 2 * siteZeroSupNorm ψ_m *
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_evᶜ.indicator fun _ ↦ (1 : ℝ))
        = ((2 * siteZeroSupNorm ψ_m *
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (E_evᶜ.indicator fun _ ↦ (1 : ℝ))) * (R_m : ℝ) ^ p_α) *
            ((R_m : ℝ) ^ p_α)⁻¹ :=
          (mul_inv_cancel_right₀ hRpow_pos.ne' _).symm
      _ ≤ 1 * ((R_m : ℝ) ^ p_α)⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_le1 (inv_pos.mpr hRpow_pos).le
      _ = ((R_m : ℝ) ^ p_α)⁻¹ := one_mul _
  have hvac_le : |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 1| ≤
      (c_ct + 1) * r_pow := by
    rw [hcv.2.1, abs_neg]
    linarith [hym_abs_le, hbad_le_rpow]
  set c_tot : ℝ := icsmCombesThomasMomConst (C_CT α) m_CT p_α
  have hctot_eq : c_tot = 2 * c_ct + 1 := rfl
  have hgood_tot : ∀ U ∈ E_ev,
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤ c_tot * r_pow := by
    intro U hU
    have hsplit := (annulusCondCentred_eq_collarDiff_add_coldVacuum G F_sc.wilsonPlaq
      (β_sc m) (M := M_m) (R := R_m) ψ_m 0).1 U
    have htri : |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ≤
        |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| +
          |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 1| := by
      rw [hsplit]
      exact abs_add_le _ _
    rw [hctot_eq]
    linarith [hcol_good U hU, hvac_le]
  refine ⟨hvac_le, hgood_tot, fun n W ↦ ?_⟩
  let μ_in := ballLinkHaar G M_m (2 * R_m + 1) 0
  have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
  have hZp := ballCondPartition_pos G hs_sc (β_sc m) M_m (2 * R_m + 1) 0 W
  set K_n : ℝ := (c_tot * r_pow) ^ n
  have hKn_nn : 0 ≤ K_n := by
    dsimp only [K_n]
    exact pow_nonneg (mul_nonneg (icsmCombesThomasMomConst_pos (C_CT α) m_CT p_α).le
      (by positivity)) n
  have hp_cont : Continuous (fun u_in : Subtype (ballLinkPred M_m (2 * R_m + 1) 0) → G ↦
      patchBallLinks M_m (2 * R_m + 1) 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M_m (2 * R_m + 1) 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M_m (2 * R_m + 1) 0))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbw_c : Continuous (fun u_in ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs_sc (β_sc m)).comp hp_cont
  obtain ⟨u_max, _, hB_in⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hbw_c.continuousOn
  have hacc_c : Continuous (annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0) := by
    have hfn : annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 =
        fun U ↦ annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U +
          annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 1 :=
      funext (annulusCondCentred_eq_collarDiff_add_coldVacuum G F_sc.wilsonPlaq (β_sc m)
        (M := M_m) (R := R_m) ψ_m 0).1
    rw [hfn]
    exact (icsm_continuous_annulusCollarDiff hs_sc (β_sc m) M_m R_m ψ_m 0 hψ_cont).add
      continuous_const
  have hpt_in : ∀ u_in : Subtype (ballLinkPred M_m (2 * R_m + 1) 0) → G,
      E_ev.indicator
        (fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ^ n)
        (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) ≤ K_n := by
    intro u_in
    set U_p := patchBallLinks M_m (2 * R_m + 1) 0 u_in W
    by_cases hU : U_p ∈ E_ev
    · rw [Set.indicator_of_mem hU]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgood_tot U_p hU) n
    · rw [Set.indicator_of_notMem hU]
      exact hKn_nn
  have hint_lhs : Integrable (fun u_in ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
        E_ev.indicator
          (fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ^ n)
          (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) μ_in := by
    refine Integrable.of_bound
      ((hbw_c.measurable.mul
        ((((hacc_c.abs.pow n).measurable).indicator hE_meas).comp
          hp_cont.measurable)).aestronglyMeasurable)
      (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
        (patchBallLinks M_m (2 * R_m + 1) 0 u_max W) * K_n)
      (Eventually.of_forall fun u_in ↦ ?_)
    set U_p := patchBallLinks M_m (2 * R_m + 1) 0 u_in W
    have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p := (Real.exp_pos _).le
    have hi_nn : 0 ≤ E_ev.indicator
        (fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ^ n) U_p :=
      Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) n) U_p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    have hw_le : wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U_p ≤
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
          (patchBallLinks M_m (2 * R_m + 1) 0 u_max W) := by
      simpa using hB_in (Set.mem_univ u_in)
    exact mul_le_mul hw_le (hpt_in u_in) hi_nn (Real.exp_pos _).le
  have hint_rhs : Integrable (fun u_in ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
        (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) * K_n) μ_in :=
    (hbw_c.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbce_le : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
        (E_ev.indicator
          (fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U| ^ n)) W ≤
      K_n := by
    unfold ballCondExpect
    have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs fun u_in ↦
      mul_le_mul_of_nonneg_left (hpt_in u_in) (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_right hmono hZp.le
    rw [integral_mul_const] at hdiv
    have hpart_eq : (∫ u_in, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
          (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) ∂μ_in) * K_n /
        ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0 W = K_n := by
      change ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0 W * K_n /
        ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0 W = K_n
      exact mul_div_cancel_left₀ K_n hZp.ne'
    exact hdiv.trans_eq hpart_eq
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 1 := by
    rw [pow_one]
    exact_mod_cast Nat.factorial_pos n
  rw [one_mul]
  exact hbce_le.trans (le_mul_of_one_le_right hKn_nn hfac_ge1)

end CanonicalWardAndCollarMoments

/-!
## Section 2 (`ICSM2`): Canonical-Tower Midpoint Inversion Parity, Moving-Octave `wilsonC`
Scaling, and Even-Jet `G_ball` OPE Weld (`§9CN.6`-Safe)
-/

section CanonicalMidpointAndOPE

/-- **`ICSM2a` (`canonicalTower_symMidpoint_even_and_movingOctave_wilsonC`):**
    1. **Unconditional Diagonal Midpoint Inversion Parity (`0` Rounding Defect):**
       For every channel `α : FullChannelIdx4D`, level `m : ℕ`, continuum midpoint `x₀`,
       separation `w`, and exterior configuration `W`, `symMidpointPairExpect` of
       `idcCentredScaledObs4D ... P_rl canonicalReflWiredPUV α m` satisfies
       `symMidpointPairExpect ... (-w) = symMidpointPairExpect ... w` identically;
    2. **Constructive Moving-Octave `wilsonC` Power-Log Conversion (`ILWA2a`):**
       Along `s₁(|z|) = movingOctaveSel ℓ_conf M₁ q_uv |z|` on
       `0 < |z| ≤ movingOctaveRadiusCap ℓ_conf M₁` (`> 0`), any Wilson coefficient bounded by
       a per-octave perturbative term `C_pert * a_{s₁(|z|)}^(dim_k - dim_a - dim_b) *
       (1 + β_{s₁(|z|)})^logPower` plus a continuum remainder satisfies `IVFS3c`'s continuum
       `ampBound` power-log inequality. -/
theorem canonicalTower_symMidpoint_even_and_movingOctave_wilsonC
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    0 < movingOctaveRadiusCap ℓ_conf M₁ ∧
    (∀ (α : FullChannelIdx4D) (m r_pair : ℕ) (x₀ w : Spacetime4)
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r_pair
          x₀ (a_lat m)
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
            canonicalReflWiredPUV α m) W (-w) =
        symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r_pair
          x₀ (a_lat m)
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
            canonicalReflWiredPUV α m) W w) ∧
    (∀ (q_uv : ℕ) {β_sc₀ : ℝ} (B_δ : ℝ) {δβ_sc : ℕ → ℝ},
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      (∀ m : ℕ, |δβ_sc m| ≤ max 0 B_δ) →
      ∀ (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → FullChannelIdx4D)
        (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → ℕ)
        (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → ℝ)
        (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → Spacetime4 → ℂ)
        (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4)
        {C_pert C_rem : ℝ},
        0 < euclidNorm4 z → euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁ →
        0 ≤ C_pert → 0 ≤ C_rem →
        (2 : ℝ) ^ ((q_uv + 1) *
            (fullChanDim4D (embedTag4D a) + fullChanDim4D (embedTag4D b))) *
            C_pert *
            (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_sc₀ B_δ) ^
              (logPower a b K_ord k) + C_rem ≤
          ampBound a b K_ord k →
        ‖wilsonC a b K_ord k z‖ ≤
          C_pert *
              (a_lat (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                  (fullChanDim4D (embedTag4D a) : ℝ) -
                  (fullChanDim4D (embedTag4D b) : ℝ)) *
              (1 + faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
                (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                (logPower a b K_ord k) +
            C_rem *
              (euclidNorm4 z) ^
                ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                  (fullChanDim4D (embedTag4D a) : ℝ) -
                  (fullChanDim4D (embedTag4D b) : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by
  intro a_lat P_rl
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ := by
    unfold movingOctaveRadiusCap
    exact lt_min (by norm_num) (div_pos hℓ (mul_pos two_pos (Nat.cast_pos.mpr hM₁)))
  refine ⟨hcap_pos, fun α m r_pair x₀ w W ↦
    (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound G F_sc.wilsonPlaq (β_sc m)
      (M := twoLoopTorusSide M₁ K m) (r_pair := r_pair) (K_ord := 0)).1 x₀ w (a_lat m) _ W,
    fun q_uv {β_sc₀} B_δ {δβ_sc} hβc hδ_lo hδ_abs opeBasis logPower ampBound wilsonC
      a b K_ord k z {C_pert C_rem} hz_pos hz_le hCp hCr hamp hw_bd ↦ ?_⟩
  have hsc := movingOctave_powerLog_scaling_and_beta_poly_bound F_sc hℓ hM₁ q_uv hβc B_δ
    hδ_lo hδ_abs hz_pos hz_le
  set d_k := fullChanDim4D (opeBasis a b K_ord k)
  set d_a := fullChanDim4D (embedTag4D a)
  set d_b := fullChanDim4D (embedTag4D b)
  have hexp_eq :
      (d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ) = (d_k : ℝ) - ((d_a + d_b : ℕ) : ℝ) := by
    push_cast; ring
  have hpow_a := hsc.2.2.2.2.1 d_k (d_a + d_b)
  rw [← hexp_eq] at hpow_a
  have hlog_b := hsc.2.2.2.2.2 (logPower a b K_ord k)
  have hβ_pos_s : 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
      (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)) :=
    (movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁ q_uv hβc
      (le_max_left 0 B_δ) hδ_lo hδ_abs).2.2.1
      (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))
  have hprod_pert :
      (a_lat (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
          ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
        (1 + faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
          (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k) ≤
      ((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) *
        (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_sc₀ B_δ) ^
          (logPower a b K_ord k)) *
        ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) :=
    (mul_le_mul hpow_a hlog_b (pow_nonneg (by linarith) _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hz_pos.le _))).trans_eq (by ring)
  have hcp_mul := mul_le_mul_of_nonneg_left hprod_pert hCp
  have hnonneg_env : 0 ≤ (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
      (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) :=
    mul_nonneg (Real.rpow_nonneg hz_pos.le _) (pow_nonneg (by positivity) _)
  have hamp_mul := mul_le_mul_of_nonneg_right hamp hnonneg_env
  calc ‖wilsonC a b K_ord k z‖
      ≤ C_pert *
            ((a_lat (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
                (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k)) +
          C_rem * ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by
          linarith [hw_bd]
    _ ≤ C_pert *
            (((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) *
              (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_sc₀ B_δ) ^
                (logPower a b K_ord k)) *
              ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
                (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))) +
          C_rem * ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) :=
        add_le_add hcp_mul le_rfl
    _ = ((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) * C_pert *
            (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_sc₀ B_δ) ^
              (logPower a b K_ord k) + C_rem) *
          ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by ring
    _ ≤ ampBound a b K_ord k *
          (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) := by
        linarith [hamp_mul]

/-- **`ICSM2b` (`canonicalTower_gball_ope_of_evenTaylor_and_cellLip` — zero open hypotheses):**
    Specializes `ILWA3a.2` (`symMidpoint_diag_exact_even_and_oddTaylor_ope_bound`) to
    `idcCentredScaledObs4D` over `P_rl`: whenever `0 < euclidNorm4 z ≤ min 1 r_base`,
    `ρ ≤ |z|^(⌈max 0 (E_ope.M K_ord)⌉ + 9)`, midpoint parity holds within `|ε_par|` (`= 0`
    automatically for all `a = b` by `ICSM2a`), `S_jet` approximates `symMidpointPairExpect` at
    `±z` within `max 0 C_tay * |z|^(E_ope.M K_ord) + |ε_tay|`, **only the even-degree sub-jet
    `S_jet.filter (fun α ↦ deg4D α % 2 = 0)`** matches the Wilson sum at `x₀` within
    `max 0 C_wmatch * |z|^(E_ope.M K_ord) + |ε_wmatch|`, and `(u_L, u_R)` has `ρ / |z|^9`
    cell-Lipschitz shift `≤ max 0 C_lip * (ρ / |z|^9) + |ε_lip|`, `mcboBallCondOPEDefect`
    satisfies `IVFS3c`'s full bound (`≤ max 0 (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
    |z|^(E_ope.M K_ord) + |(|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)|`). -/
theorem canonicalTower_gball_ope_of_evenTaylor_and_cellLip
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_base : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (c_id : ℂ) (a b : CurvatureChannelTag4D) (K_ord m_idx : ℕ)
    (wilsonC_ab : Fin K_ord → ℂ)
    (x₀ z u_L u_R : Spacetime4) {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le : euclidNorm4 z ≤ min 1 r_base)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 (twoLoopTorusSide M₁ K m_idx)) → G)
    (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ)
    (hpar : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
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
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z‖ ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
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
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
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
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch :
      ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k_idx : Fin K_ord, wilsonC_ab k_idx *
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
            W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
    (hlip : ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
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
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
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
            (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D b) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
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
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
            twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
        |(|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)| := by
  have hz_le1 : euclidNorm4 z ≤ 1 := hz_le.trans (min_le_left 1 r_base)
  have hbd := (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound G F_sc.wilsonPlaq
    (β_sc m_idx) (M := twoLoopTorusSide M₁ K m_idx)
    (r_pair := mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
    (K_ord := K_ord)).2
    E_ope x₀ z u_L u_R hz_pos hz_le1 hρ_cap _ _ c_id wilsonC_ab _
    S_jet c_jet W C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
    hpar htay_pos htay_neg hwmatch hlip
  have hmax_eq : max 0 (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) =
      max 0 C_tay + max 0 C_wmatch + max 0 C_lip :=
    max_eq_right (add_nonneg (add_nonneg (le_max_left 0 C_tay) (le_max_left 0 C_wmatch))
      (le_max_left 0 C_lip))
  have habs_eq : |(|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)| =
      |ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip| :=
    abs_of_nonneg (by positivity)
  rw [hmax_eq, habs_eq]
  exact hbd

end CanonicalMidpointAndOPE

/-!
## Section 3 (`ICSM3`): Unified Continuum `SO(4)` + Combes–Thomas + Even-Jet OPE Master Bundle
and Simply-Connected Crown Welds (`§9CM`-Safe)
-/

section UnifiedMasterBundleAndWelds

/-- **`ICSM3a-1` (`Layer3BIdentityCoverContinuumSO4MasterHyp` — `0` `let`/`letI`/`have`/`haveI` in
    `Prop` signature, `0` unused binders):**
    Master Layer-3B hypothesis surface over `canonicalReflWiredTower4D` unifying `SCWO`, `ILWA`,
    `ICNR`, and `IVFS`:
    1. **Retires `M_mom`, `L_weib`, `c_mom`, `0 ≤ M_mom`, `1 ≤ L_weib`, `0 < c_mom`, and the
       `∀ n : ℕ` collar moment hierarchy** in favor of Combes–Thomas single-plaquette shell
       covariance decay `(m_CT, C_CT)` (`0 < m_CT`) + explicit `G_locᶜ` exponential tail
       (`0 < γ_lf`, `C_lf_1`);
    2. **Retires all 5 Ward witnesses `(r_sd, k_terms, e_at, g_step, K_pre)` and
       `SiteNear4D ∧ Continuous`** in favor of the witness-free `latRenormSymDivStress → 0`
       limit;
    3. **Retires `0 ≤ C_lf_ball` and odd-degree (`k = 1, 3`) / off-midpoint Taylor OPE matching**
       in favor of midpoint parity + even-degree (`deg4D α % 2 = 0`) Wilson matching at `x₀` +
       `ρ / |z|^9` cell-Lipschitz shift on `0 < |z| ≤ min 1 r_base`. -/
def Layer3BIdentityCoverContinuumSO4MasterHyp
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
  ∃ (γ_lf m_CT r_UV : ℝ)
    (C_CT C_lf_1 : FullChannelIdx4D → ℝ)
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
    0 < γ_lf ∧ 0 < m_CT ∧ 0 < r_UV ∧
    (∀ α m R, MeasurableSet (G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ U ∈ G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
          ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
            |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                  (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                canonicalReflWiredPUV α m 0) 1 U p t| ≤
              C_CT α * Real.exp
                (-(m_CT *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1 + 2 : ℕ) :
                    ℝ)))) ∧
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

/-- **`ICSM3a-2` (`Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverContinuumSO4MasterHyp` (`0`
    `let`/`letI`/`have`/`haveI` in `Prop`, `0` unused binders). -/
def Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith
      hℓ M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`ICSM3b` (`so4AndUVFloorReduced_of_continuumSO4Master`):**
    Main Layer-3B master reduction: welds `ICSM1a-2`, `ICSM1b`, and `ICSM2b` directly into
    `Layer3BIdentityCoverSO4AndUVFloorReducedHyp` (`IVFS3c`). -/
theorem so4AndUVFloorReduced_of_continuumSO4Master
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
    (hmast : Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSO4AndUVFloorReducedHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal := by
  obtain ⟨γ_lf, m_CT, r_UV, C_CT, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hm_CT, hr_uv, hG_meas, hG_loc, hct_tail, hinr_refl,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_free, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    hr_base_pos, hWilsonC_power_log_bound, hball_mid⟩ := hmast
  have hward_iff := canonicalTower_ward_four_way_iff L F_faith hℓ M₁ β_cross δβ K hK_top
  have hward_A := hward_iff.2.1.mpr (hward_iff.2.2.1.mpr hward_free)
  refine ⟨γ_lf, 1, r_UV, (fun _ ↦ 1),
    (fun α ↦ icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α)),
    C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    min 1 r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, zero_le_one, hr_uv, (fun _ ↦ le_rfl),
    (fun α ↦ icsmCombesThomasMomConst_pos (C_CT α) m_CT (canonicalReflWiredPUV α)),
    hG_meas, hG_loc, ?_, hinr_refl,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_A, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    lt_min one_pos hr_base_pos, hWilsonC_power_log_bound, ?_⟩
  · intro α δ hδ1 hδ2
    have hct := (collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower
      F_sc L F_faith hℓ hγ_lf hm_CT M₁ β_cross δβ β_sc K C_CT C_lf_1 G_loc hG_meas
      α hδ1 (hct_tail α hδ1 hδ2)).2
    filter_upwards [hct, hct_tail α hδ1 hδ2] with m hm_mom hm_raw
    exact ⟨hm_mom.2.2, hm_raw.2⟩
  · intro a b K_ord x₀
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

/-- **`ICSM3c` (`nonPrimaryReflReduced_of_continuumSO4Master`):**
    Welds `ICSM3b` and `IVFS3d` directly into `Layer3BIdentityCoverNonPrimaryReflReducedHyp`
    (`ICNR3b`). -/
theorem nonPrimaryReflReduced_of_continuumSO4Master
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
    (hmast : Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal :=
  nonPrimaryReflReduced_of_so4AndUVFloorReduced F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc
    K ν₀ hK_top hC₀ S hlaws ho4 hreal
    (so4AndUVFloorReduced_of_continuumSO4Master F_sc L F_faith hℓ M₁ β_cross δβ β_sc K ν₀
      hK_top hC₀ S hlaws ho4 hreal hmast)

/-- **`ICSM3d` (`clayComplete4D_of_simplyConnected_continuumSO4Master`):**
    Master simply-connected crown route delivering `GroundedYangMills4D G L`,
    `ClayCompleteFaithfulYangMills4D G F_faith`, `ClayCompleteYangMills4D G L`, global 2-point
    `HasTubePolyBound 1`, and `MCTA4a` CFT / trace-anomaly exclusions from
    `Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp`. -/
theorem clayComplete4D_of_simplyConnected_continuumSO4Master
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hmast : Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp L F_sc hℓ) :
    Nonempty (GroundedYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D G L,
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) :=
  clayComplete4D_of_simplyConnected_so4AndUVFloorReduced L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      so4AndUVFloorReduced_of_continuumSO4Master (d_F := d_F) F_sc L F_faith hℓ M₁
        β_cross δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hmast (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`ICSM3e` (`sun_clayComplete4D_of_continuumSO4Master` — `SU(n)`, `2 ≤ n`):**
    Specializes `clayComplete4D_of_simplyConnected_continuumSO4Master` to `SUNGroup n`. -/
theorem sun_clayComplete4D_of_continuumSO4Master
    (n : ℕ) (hn : 2 ≤ n)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (SUNGroup n) (sunFaithfulGaugeCarrier n hn).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier n hn) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (SUNGroup n) (sunFaithfulGaugeCarrier n hn).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier n hn) β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup n hn)
          (sunFaithfulGaugeCarrier n hn) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier n hn) β_sc₁ δβ_sc₁))
    (hmast : Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp
      (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) hℓ) :
    Nonempty (GroundedYangMills4D (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn)) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier (SUNGroup n) d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D (SUNGroup n) F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn),
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) :=
  clayComplete4D_of_simplyConnected_continuumSO4Master
    (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) rfl rfl hℓ
    hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hmast

/-- **`ICSM3f` (`su3_clayComplete4D_of_continuumSO4Master` — QCD `SU(3)`):**
    Specializes `sun_clayComplete4D_of_continuumSO4Master` at `n = 3` (`SU3Group`). -/
theorem su3_clayComplete4D_of_continuumSO4Master
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ,
      -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₁ →
        (∀ m : ℕ,
          -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
              β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₁
            δβ_sc₁))
    (hmast : Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hℓ) :
    Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU3Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU3Group F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) :=
  sun_clayComplete4D_of_continuumSO4Master 3 (Nat.le_succ 2) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
    hcold_sc hlayer2A_span hmast

/-- **`ICSM3g` (`simplyConnected_faithful_clayComplete4D_of_continuumSO4Master`):**
    Unifies `L3AM1b-1` (`simplyConnected_faithful_layer3A_unconditional`) and `ICSM3d` for every
    `[SimplyConnectedSpace G]` compact connected simple Lie group `(G, L)` with faithful
    `L.carrier.rep.ρ` (`F_id = FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith`):
    certifies `killingCouplingRatio F_id L = 1`, `killingAmplitudeRatio F_id L = 1`,
    `(univProjOntoGroup L).ker = ⊥`, unconditional `J2` `hlayer3A_transfer`, and the full
    `ICSM3d` ClayComplete + `HasTubePolyBound 1` + CFT/trace-anomaly package (`hplaq = rfl`,
    `hcR = rfl`). -/
theorem simplyConnected_faithful_clayComplete4D_of_continuumSO4Master
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F_id := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    (univProjOntoGroup L).ker = ⊥ ∧
    killingCouplingRatio F_id L = 1 ∧
    killingAmplitudeRatio F_id L = 1 ∧
    ∀ {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_id ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_id ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      (∀ m : ℕ,
        swapDefect4D G F_id.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_id β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_id ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_id ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G F_id.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_id β_sc₁ δβ_sc₁ m)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L F_id ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_id β_sc₁ δβ_sc₁)) →
      Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp L F_id hℓ →
      Nonempty (GroundedYangMills4D G L) ∧
      (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
        Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
      ∃ Q : ClayCompleteYangMills4D G L,
        (∀ α β : Q.jw1_local_poly.ChannelIdx,
          HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
        (∀ (Δ_φ A : ℝ), A ≠ 0 →
          ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
        (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) =
              0) := by
  intro F_id
  obtain ⟨hbot, _, hrK, hamp, _, _, _, _, _, _⟩ :=
    simplyConnected_faithful_layer3A_unconditional L hfaith
  refine ⟨hbot, hrK, hamp,
    fun {ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_lo hδ_zero hcold h2A
        hmast ↦
      clayComplete4D_of_simplyConnected_continuumSO4Master L F_id rfl rfl hℓ hβ_sc₀ hδ_lo
        hδ_zero hcold h2A hmast⟩

end UnifiedMasterBundleAndWelds

/-!
## Section 4 (`ICSM4`): All-20-Family `9 + 1 + 10` Layer-3A + Layer-3B Synthesis & Concrete
`SU(2)` / `SU(3)` / `SO(3)` Master Certification (`§9CM`-Safe)
-/

section All20AndConcreteMasterChecks

/-- **`ICSM4a` (`all20_families_layer3A_and_continuumSO4_master_dichotomy`):**
    Complete `9 + 1 + 10 = 20` Cartan–quotient Layer-3A + Layer-3B synthesis across **every**
    constructor `F : CompactSimpleGaugeFamily`:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`):**
       Realizes `(G_F, L_F, F_sc)` with `killingCouplingRatio = 1`, `killingAmplitudeRatio = 1`,
       unconditional `J2` `hlayer3A_transfer` (`ε_seq = 0`), and direct `ICSM3d` ClayComplete +
       `HasTubePolyBound 1` + CFT/trace-anomaly weld under `[SimplyConnectedSpace G_F]`
       (unconditional in `HEAD` for `SU(r+1)` and `Sp(1)`);
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`):**
       `killingCouplingRatio F_dir L_sp = 1 / 2`, `killingAmplitudeRatio F_dir L_sp = 1 / 2`,
       and `(MonoidHom.id (Spin4kGroup k)).ker = ⊥`;
    3. **All `10` central-quotient families (`2 ≤ F.pi1Order`):**
       Realizes `[SimplyConnectedSpace G_sc]` `(G_sc, L_sc, F_sc, π_G, π)` with
       `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, and `§9CM`-safe `L3AM2b`
       (`CC4a`) weld from separated-point `MinimalLayer3AGoodEventHyp` +
       `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp` at explicit
       `Δβ_1loop = hasenfratzOneLoopShift`. -/
theorem all20_families_layer3A_and_continuumSO4_master_dichotomy
    (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio F_sc L_F = 1 ∧
        killingAmplitudeRatio F_sc L_F = 1 ∧
        ∀ [SimplyConnectedSpace G_F] {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
          {M₀ : ℕ} [NeZero M₀]
          {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
          ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
          Tendsto δβ_sc atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_F F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (dyadicConfBase M₀ m) ≤ 1 / 80) →
          (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
            ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
              2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
              (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
              Tendsto δβ_sc₁ atTop (𝓝 0) →
              (∀ m : ℕ,
                swapDefect4D G_F F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
                  (dyadicConfBase M₁ m) ≤ 1 / 80) →
              CoverSpanningCutSetLayer2AHyp L_F F_sc ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
          Layer3BIdentityCoverContinuumSO4MasterAtLatticeLimitHyp L_F F_sc hℓ →
          Nonempty (GroundedYangMills4D G_F L_F) ∧
          Nonempty (ClayCompleteYangMills4D G_F L_F)) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k),
      F = .spinDeven k hk ∧
      let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
      let F_dir := spin4kDiracFaithfulCarrier k hk
      killingCouplingRatio F_dir L_sp = 1 / 2 ∧
      killingAmplitudeRatio F_dir L_sp = 1 / 2 ∧
      (MonoidHom.id (Spin4kGroup k)).ker = ⊥) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite) (hπ_fin : (π.ker : Set G_sc).Finite),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          ∀ {M₀ : ℕ} [NeZero M₀]
            {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
            ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
            Tendsto δβ_sc atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
                (dyadicConfBase M₀ m) ≤ 1 / 80) →
            (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
              ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
                2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
                (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
                Tendsto δβ_sc₁ atTop (𝓝 0) →
                (∀ m : ℕ,
                  swapDefect4D G_sc F_sc.wilsonPlaq
                    (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
                    (dyadicConfBase M₁ m) ≤ 1 / 80) →
                CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
                  (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
            MinimalLayer3AGoodEventHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj
              hπG_fin hπ_fin ℓ_conf →
            Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := hπG_fin.fintype)
              L_sc F_sc π_G L_F ℓ_conf
              (hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin) →
            Nonempty (GroundedYangMills4D G_F L_F) ∧
            Nonempty (ClayCompleteYangMills4D G_F L_F))) := by
  have hpart := (card_all20_three_way_layer3A_partition.2.2.2.2.2 F).2.2.2.2
  rcases hpart with hcyc | ⟨k, hk, rfl⟩ | hquot
  · left
    obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, _, _, _,
      hq, hrK, hamp, _, _⟩ := nineCyclicSC_families_layer3A_unconditional F hcyc
    let _ := i1; let _ := i2; let _ := i3; let _ := i4
    let _ := i5; let _ := i6; let _ := i7; let _ := i8
    refine ⟨hcyc, G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hq, hrK, hamp,
      fun [SimplyConnectedSpace G_F] {ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ₀ {_δβ_sc} hδ_lo
        hδ_zero hcold h2A hmast ↦ ?_⟩
    have hw := (simplyConnected_faithful_clayComplete4D_of_continuumSO4Master L_F hfaith).2.2.2
      hℓ hβ₀ hδ_lo hδ_zero hcold h2A hmast
    obtain ⟨Q, _⟩ := hw.2.2
    exact ⟨hw.1, ⟨Q⟩⟩
  · right; left
    rcases all20_universalCover_layer3A_master_dichotomy (.spinDeven k hk) with
      ⟨hcyc, _⟩ | hsp | ⟨hq2, _⟩
    · cases hcyc
    · exact hsp
    · exfalso
      have h1 : (CompactSimpleGaugeFamily.spinDeven k hk).pi1Order = 1 := rfl
      rw [h1] at hq2
      omega
  · right; right
    obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, _,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, _, iFinG, iFinC,
      hq, hnot_sc, hπG_cont, _, _, hπG_haar,
      hπ_cont, hπ_surj, hcompat, hex_z, _, _, _, _, _, _⟩ :=
      tenQuotientFamilies_universalCover_monopole_and_tamed_rates F hquot
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
    let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
    let _ := iFinG; let _ := iFinC
    have hπG_fin : (π_G.ker : Set G_sc).Finite := Set.toFinite _
    have hπ_fin : (π.ker : Set G_sc).Finite := Set.toFinite _
    refine ⟨hquot, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπ_cont, hπ_surj, hπG_fin, hπ_fin,
      hq, hnot_sc, hex_z,
      fun {ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ₀ {_δβ_sc} hδ_lo hδ_zero hcold h2A hmin
          h3B ↦ ?_⟩
    have hw := centralCover_clusterFree_clayComplete4D_of_minimal_layer3A
      L_sc F_sc L_F π_G π hπG_cont hπG_haar hπ_cont hπ_surj hπG_fin hπ_fin hcompat
      hℓ hβ₀ hδ_lo hδ_zero hcold h2A hmin h3B
    exact ⟨hw.1, hw.2.1⟩

/-- **`ICSM4b` (`icsm_su2_su3_so3_and_all20_master_checks` — zero open hypotheses):**
    Concrete unconditional multi-group master verification across `SU(2)` (`SUNGroup 2`),
    `SU(3)` (`SU3Group`), `SO(3)` (`SONGroup 3`), and all `20` `CompactSimpleFamilyTag20` tags:
    1. Exact `9 + 1 + 10 = 20` tag cardinalities (`L3AM1a`);
    2. Exact isotropic stress 4-divergence on `canonicalReflWiredTower4D` (`Z_2pp_off - Z_2pp_diag
       = 0` killing off-diagonal stress anisotropy identically) for both `SU(2)` and `SU(3)`;
    3. Exact diagonal midpoint parity `symMidpointPairExpect ... (-w) = symMidpointPairExpect ...
       w` (`0` rounding defect) for both `SU(2)` and `SU(3)`;
    4. Strict positive mean-square variance floors (`ivfsBareFloorObs`, `j ∈ Fin 3`) and `4 × 4`
       Gram diagonal dominance on `SU(2)` and `SU(3)` alongside `cAFCube 2 4 3 = 9 / 7744`;
    5. Concrete `SU(2)` (`SimplyConnectedSpace`, `r_K = 1`, `ρ = 1`) vs `SU(2) → SO(3)`
       (`¬ SimplyConnectedSpace`, `r_K = 4`, `ρ = 32 / 3`, `Δβ_1loop = -5 / 8 ≠ 0`)
       dichotomy. -/
theorem icsm_su2_su3_so3_and_all20_master_checks
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃_su := su3IsCompactConnectedSimpleLieGroup
    let F₃_su := sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)
    let L_so3 := so3IsCompactConnectedSimpleLieGroup
    let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let P_rl₂ := riemLoopCenteredRenormTower4D L₂.carrier F₂.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule (SUNGroup 2) L₂ β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    let P_rl₃ := riemLoopCenteredRenormTower4D L₃_su.carrier F₃_su.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule SU3Group L₃_su β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isCyclicSCTag20 t = true)).card = 9 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isCyclicSCTag20 t = false ∧ isQuotientTag20 t = false)).card = 1 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isQuotientTag20 t = true)).card = 10 ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    SimplyConnectedSpace (SUNGroup 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio F₂ L₂ = 1 ∧
    killingCouplingRatio F₂ L_so3 = 4 ∧
    killingAmplitudeRatio F₂ L_so3 = 32 / 3 ∧
    hasenfratzOneLoopShift F₂ L_so3 sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 = -5 / 8 ∧
    (∀ (m : ℕ) (ν : Fin 4) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SUNGroup 2),
      latRenormSymDivStress L₂.carrier F₂.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L₂ ℓ_conf M₁ β_cross δβ K) P_rl₂ (a_lat m) m ν x U =
        (a_lat m)⁻¹ * ((a_lat m)⁻¹ ^ 4) * latSymDivStressCov L₂.carrier.wilsonPlaq ν x U +
          (8 * a_lat m)⁻¹ *
            (twoLoopCubeField4D L₂ ℓ_conf M₁ β_cross δβ K m (x + Pi.single ν 1) U -
              twoLoopCubeField4D L₂ ℓ_conf M₁ β_cross δβ K m (x - Pi.single ν 1) U)) ∧
    (∀ (m : ℕ) (ν : Fin 4) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
      latRenormSymDivStress L₃_su.carrier F₃_su.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L₃_su ℓ_conf M₁ β_cross δβ K) P_rl₃ (a_lat m) m ν x U =
        (a_lat m)⁻¹ * ((a_lat m)⁻¹ ^ 4) * latSymDivStressCov L₃_su.carrier.wilsonPlaq ν x U +
          (8 * a_lat m)⁻¹ *
            (twoLoopCubeField4D L₃_su ℓ_conf M₁ β_cross δβ K m (x + Pi.single ν 1) U -
              twoLoopCubeField4D L₃_su ℓ_conf M₁ β_cross δβ K m
                (x - Pi.single ν 1) U)) ∧
    (∀ (α : FullChannelIdx4D) (m r_pair : ℕ) (x₀ w : Spacetime4)
      (W₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SUNGroup 2)
      (W₃ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
      symMidpointPairExpect (SUNGroup 2) F₂.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m) r_pair x₀ (a_lat m)
          (idcCentredScaledObs4D F₂ L₂ F₂ ℓ_conf M₁ β_cross δβ β_sc K P_rl₂
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F₂ L₂ F₂ ℓ_conf M₁ β_cross δβ β_sc K P_rl₂
            canonicalReflWiredPUV α m) W₂ (-w) =
        symMidpointPairExpect (SUNGroup 2) F₂.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m) r_pair x₀ (a_lat m)
          (idcCentredScaledObs4D F₂ L₂ F₂ ℓ_conf M₁ β_cross δβ β_sc K P_rl₂
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F₂ L₂ F₂ ℓ_conf M₁ β_cross δβ β_sc K P_rl₂
            canonicalReflWiredPUV α m) W₂ w ∧
      symMidpointPairExpect SU3Group F₃_su.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m) r_pair x₀ (a_lat m)
          (idcCentredScaledObs4D F₃_su L₃_su F₃_su ℓ_conf M₁ β_cross δβ β_sc K P_rl₃
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F₃_su L₃_su F₃_su ℓ_conf M₁ β_cross δβ β_sc K P_rl₃
            canonicalReflWiredPUV α m) W₃ (-w) =
        symMidpointPairExpect SU3Group F₃_su.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m) r_pair x₀ (a_lat m)
          (idcCentredScaledObs4D F₃_su L₃_su F₃_su ℓ_conf M₁ β_cross δβ β_sc K P_rl₃
            canonicalReflWiredPUV α m)
          (idcCentredScaledObs4D F₃_su L₃_su F₃_su ℓ_conf M₁ β_cross δβ β_sc K P_rl₃
            canonicalReflWiredPUV α m) W₃ w) ∧
    (∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (β : ℝ) (j : Fin 3),
      0 < ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 M)
          (fun U ↦ (ivfsBareFloorObs (sunGaugeCarrier 2 le_rfl).wilsonPlaq (sunFundRep 2) j
            0 U) ^ 2) ∧
      0 < ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 M)
          (fun U ↦ (ivfsBareFloorObs (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (sunFundRep 3) j 0 U) ^ 2)) := by
  intro L₂ F₂ L₃_su F₃_su L_so3 hpC a_lat P_rl₂ P_rl₃
  have hpart := card_all20_three_way_layer3A_partition
  have hdich := su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
  have hivfs := sun_su2_su3_varianceFloors_fourSectorGram_and_cAFCube
  have hiso₂ := (canonicalTower_latRenormSymDivStress_isotropic_and_clover_offDiag_eq
    L₂ F₂ hℓ M₁ β_cross δβ K).1
  have hiso₃ := (canonicalTower_latRenormSymDivStress_isotropic_and_clover_offDiag_eq
    L₃_su F₃_su hℓ M₁ β_cross δβ K).1
  have hmid₂ := (canonicalTower_symMidpoint_even_and_movingOctave_wilsonC
    F₂ L₂ F₂ hℓ M₁ β_cross δβ β_sc K).2.1
  have hmid₃ := (canonicalTower_symMidpoint_even_and_movingOctave_wilsonC
    F₃_su L₃_su F₃_su hℓ M₁ β_cross δβ β_sc K).2.1
  exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hivfs.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2.1, hdich.2.2.2.2.2.2.1,
    hiso₂, hiso₃,
    fun α m r_pair x₀ w W₂ W₃ ↦
      ⟨hmid₂ α m r_pair x₀ w W₂, hmid₃ α m r_pair x₀ w W₃⟩,
    fun M _ hM β j ↦ ⟨(hivfs.2.2.1 2 le_rfl M hM β j).2,
      (hivfs.2.2.1 3 (Nat.le_succ 2) M hM β j).2⟩⟩

end All20AndConcreteMasterChecks

end

end Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
