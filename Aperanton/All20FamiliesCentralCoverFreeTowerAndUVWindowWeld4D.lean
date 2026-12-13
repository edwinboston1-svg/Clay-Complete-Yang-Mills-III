/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerClassLayer3BReduction4D
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Central-Cover Free-Base-Tower Layer-3B Reduction and All-20-Family Wall-3A Master Welds

Lifts the Free-Base-Tower Class reduction of Layer-3B from simply-connected identity covers
with matching carrier characters to arbitrary central covers across all twenty compact connected
simple Lie group families (including chiral spin groups and all ten non-trivial central quotients),
and welds the resulting free-tower lattice-limit bundle to the separated-shell and Combes-Thomas
Wall-3A transfers and ultraviolet-window spanning-cut-set Layer-2A bundle:

1. `covPullbackRawField`, `covPullbackRawField_kinematic_and_refl0`,
   `primary18_covPullback_cellRefl0SymPartner_eq_self`, and
   `hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges`:
   pulls back the raw channel tower along any continuous group homomorphism from a cover group,
   proves exact time-reflection commutation and finite-spacing reflection-partner invariance on all
   eighteen primary hypercube channels without assuming matching cover and target characters, and
   discharges both cover asymptotic reflection equivalence and cover-to-target reflection-partner
   transfer automatically from the separated-annulus Weibull collar clause and the two bridges.
2. `centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`,
   `centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses`,
   `trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B`,
   `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp`, and
   `centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass`:
   discharges thirty-eight of the fifty-four conjuncts of the central-cover cluster-free Layer-3B
   bundle outright across every polynomially bounded reflection-wired base tower (including tuned
   coupling-scaled and mean-subtracted towers), proves unconditional Bridge-I vanishing at the
   identity homomorphism for chiral spin groups without matching characters, and packages the
   lattice-limit reduction.
3. `su2FaithfulCarrier`, `su2_so3_and_spin8_wall3A_ratios_and_slope`,
   `centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas`, and
   `all20_wall3A_and_freeTowerLayer3B_master_weld`:
   records the coupling, amplitude, one-loop shift, and single-site variance-floor slope invariants
   on the special orthogonal and spin double covers, and unifies the three-way partition across all
   twenty compact connected simple Lie families asking cold-box hypotheses exclusively on faithful
   simply-connected covers.
GRADE AT ENTRY (2026-12-08, the desk; root 938).

WHAT IT BINDS. The raw channel tower of root 846 pulled back along a continuous homomorphism
from a cover group (covPullbackRawField), the cell reflection and its partner on the eighteen
primary channels, the Layer-3B bundle of a central cover
(Layer3BCentralCoverClusterFreeAtLatticeLimitHyp), the two Wall-3A statements on a central
quotient (SeparatedShellCollarBridgeIIHyp, CombesThomasGoodEventCollarHyp), root 626's
bundle CoverSpanningCutSetLayer2AHyp, the twenty families of compact simple groups
(CompactSimpleGaugeFamily), and the finish-line structures GroundedYangMills4D and
ClayCompleteYangMills4D.

WHAT IT PROVES.
(1) Section 1 (covPullbackRawField, covPullbackRawField_kinematic_and_refl0,
    primary18_covPullback_cellRefl0SymPartner_eq_self,
    hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges): for every continuous
    homomorphism from a compact cover group and every free base tower with polynomially
    bounded multipliers and a nonzero limit of its trace mix: the pulled-back field commutes
    with the time reflection of the links, is continuous, gauge invariant, shift covariant
    and local, and is bounded at the origin by the envelope of the free base tower. With no
    hypothesis that the plaquette functions of the cover and of the target agree, the
    eighteen primary channels of the pulled-back field have the exact sign under the cell
    reflection, equal their reflection partner and have partner defect 0 at every level.
    FROM the separated-annulus collar clause 13 on the pulled-back field: the asymptotic
    reflection clause of the cover; with a finite kernel and the two bridges as hypotheses:
    the target's reflection clause and the cover-to-target partner clause.
(2) Section 2 (centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv,
    centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses,
    trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B,
    CentralCoverFreeTowerLayer3BAtLatticeLimitHyp,
    centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass): the central-cover cluster-free
    bundle of 54 conjuncts FROM sixteen of them, for every polynomially bounded reflection
    wired base tower and every exponent map; at the identity homomorphism the first bridge
    vanishes with no hypothesis, so that the bundle there is asked through fourteen clauses
    (the thirteen dynamical ones and the second bridge); the fourteen packaged as
    CentralCoverFreeTowerLayer3BAtLatticeLimitHyp, and from it the library's central-cover
    Layer-3B statement at every lattice limit.
(3) Section 3 (su2FaithfulCarrier, su2_so3_and_spin8_wall3A_ratios_and_slope,
    centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas,
    all20_wall3A_and_freeTowerLayer3B_master_weld): for SU(2) over SO(3) the coupling ratio
    is 4, the amplitude ratio 32/3 and the one-loop shift -5/8, with 44 / pi^2 < 8; for
    Spin(8) with its Dirac carrier both ratios are 1/2 and the kernel of its semi-spin cover
    has 2 elements; the weld for a central cover of the strength below; and for each of the
    twenty families the statement of which hypotheses the finish-line structures are derived
    from, by the three cases (cyclic centre and simply connected; Spin(4k); a central
    quotient).

HOW IT MEETS THE OTHER ROOTS. It carries root 937's reduction of Layer 3B from the simply
connected groups with matching characters to every central cover of the twenty families,
and joins it with the Wall-3A transfers and root 626's bundle: S7 and S8 of the finish
line's list for the groups that are not simply connected.

ITS STRENGTH. centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas
derives the three finish-line structures of the target group from four hypotheses: the cover
is cold along a faithful two-loop schedule (swap defect at most 1/80 at every level);
CoverSpanningCutSetLayer2AHyp on every cold two-loop schedule of the cover;
SeparatedShellCollarBridgeIIHyp or CombesThomasGoodEventCollarHyp; and
CentralCoverFreeTowerLayer3BAtLatticeLimitHyp. The master weld states the same per family.
The reductions of Sections 1 and 2 have no hypothesis beyond the clauses they name; the
fourteen clauses, the collar statement, the bundle and the coldness of the cover are asked.

THE DOMAIN OF ITS THEOREMS. Section 1: compact groups with a continuous homomorphism onto or
into a compact connected simple Lie group, free base towers with polynomially bounded
multipliers; the partner statements for faithful cover carriers; the reflection clauses for
simply connected covers. Section 2: the same with a finite central kernel. Section 3: the
twenty families of compact connected simple Lie groups with their faithful carriers, a
positive confinement scale, a nonzero base side.

THE CONTROL WORKS: the false claim (the coupling ratio of SU(2) over SO(3) is 1; the module
proves it is 4) is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the thirteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D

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
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D hiding covPullbackRawField
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

noncomputable section

local instance acftTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-! ## Section 1. Central-Cover Raw-Field Pullback and
    `primary18_covPullback_cellRefl0SymPartner_eq_self` -/

/-- Pullback of the raw multi-channel lattice tower along any homomorphism `π_G : G_sc →* G` onto
    cover link configurations. -/
abbrev covPullbackRawField
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
  Aperanton.CentralCoverClusterAndBridgeDischarge4D.covPullbackRawField
    L F_faith π_G ℓ_conf M₁ β_cross δβ K base_renorm p_uv

private lemma piG_comp_reflLinkConfig0_acft
    {N : Fin 4 → ℕ} {G_sc G : Type*} [Group G_sc] [Group G]
    (π_G : G_sc →* G) (U_sc : Link4D N → G_sc) :
    (fun e ↦ π_G (reflLinkConfig0 U_sc e)) = reflLinkConfig0 (fun e ↦ π_G (U_sc e)) := by
  funext e
  unfold reflLinkConfig0
  by_cases hμ : e.2 = 0 <;> simp [hμ, map_inv]

private lemma piG_comp_shiftConfig_acft
    {N : Fin 4 → ℕ} {G_sc G : Type*} [Group G_sc] [MeasurableSpace G_sc]
    [Group G] [MeasurableSpace G]
    (π_G : G_sc →* G) (v : Site4D N) (U_sc : Link4D N → G_sc) :
    (fun e ↦ π_G (shiftConfig v U_sc e)) = shiftConfig v (fun e ↦ π_G (U_sc e)) := by
  funext ⟨y, μ⟩
  have h1 := shiftConfig_apply v U_sc (y - v) μ
  have h2 := shiftConfig_apply v (fun e ↦ π_G (U_sc e)) (y - v) μ
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2]

private lemma continuous_pi_piG_acft
    {N : Fin 4 → ℕ} {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [Group G] [TopologicalSpace G]
    {π_G : G_sc →* G} (hπG_cont : Continuous π_G) :
    Continuous (fun U_sc : Link4D N → G_sc ↦ fun e : Link4D N ↦ π_G (U_sc e)) :=
  continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)

/-- **`ACFT1a` (`covPullbackRawField_kinematic_and_refl0`).**
    Across every compact cover group `G_sc`, every continuous homomorphism `π_G : G_sc →* G`,
    and every free base tower `b` satisfying `HasPolyBoundedRenormMultipliers4D` and
    `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)` (`z_tr ≠ 0`), `covPullbackRawField` commutes with
    `reflLinkConfig0`, satisfies continuity, `G_sc`-gauge invariance, `π_G.ker` 1-cochain
    invariance, shift covariance, and `m`-locality, and is majorized at site `0` by the
    sub-exponentially growing envelope `freeBaseRawBound4D` with zero surjectivity or character
    matching assumptions. -/
theorem covPullbackRawField_kinematic_and_refl0
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ) :
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
    let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_rl p_uv
    let B_raw := freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv
    (∀ (m : ℕ) (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (fun e ↦ π_G (reflLinkConfig0 U_sc e)) = reflLinkConfig0 (fun e ↦ π_G (U_sc e))) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (gaugeTransform4D γ U) = ψ_sc α m z U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (η : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → π_G.ker)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (fun e ↦ (η e).1 * U e) = ψ_sc α m z U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) m z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U_sc| ≤ B_raw α m) := by
  intro base_rl ψ_sc B_raw
  have hlaws := covPullbackRawField_laws L F_faith π_G hπG_cont hℓ M₁ β_cross δβ K base_rl p_uv
  have hk123 := freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b
    hZ_tr hpoly p_uv
  exact ⟨fun _ U_sc ↦ piG_comp_reflLinkConfig0_acft π_G U_sc,
    hlaws.1, hlaws.2.1, hlaws.2.2.1, hlaws.2.2.2.1, hlaws.2.2.2.2.1, hlaws.2.2.2.2.2.1,
    hk123.2.2.2.2.2.1, hk123.2.2.2.2.2.2.1,
    fun α m U_sc ↦ hk123.2.2.2.2.2.2.2 α m (fun e ↦ π_G (U_sc e))⟩

/-- **`ACFT1b` (`primary18_covPullback_cellRefl0SymPartner_eq_self`).**
    With **zero character-matching premise** between `F_sc.wilsonPlaq` and `L.carrier.wilsonPlaq`,
    across **every** continuous homomorphism `π_G : G_sc →* G` and **every** faithful cover carrier
    `F_sc : FaithfulGaugeCarrier G_sc d_sc`, all `18` primary channels (`IsPrimary18Tag4D`)
    of `covPullbackRawField` satisfy exact finite-torus `cellRefl0` sign covariance, pointwise
    `cellRefl0SymPartner = centredShiftScale` invariance, and identically zero Schwinger partner
    defect at every level `m : ℕ`. -/
theorem primary18_covPullback_cellRefl0SymPartner_eq_self
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (_hπG_cont : Continuous π_G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) :
    let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    (∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc (embedTag4D t) m (cellRefl0 x) U_sc =
        θ_sign (embedTag4D t) * ψ_sc (embedTag4D t) m x (reflLinkConfig0 U_sc)) ∧
    (∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ),
      cellRefl0SymPartner (θ_sign (embedTag4D t))
        (centredShiftScale F_sc.wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t)))
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D t) m)) =
      centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t)))
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D t) m)) ∧
    (∀ (n : ℕ) (ts : Fin n → CurvatureChannelTag4D),
      (∀ i : Fin n, IsPrimary18Tag4D (ts i)) →
      ∀ (F_s : OffDiagSchwartzSubmodule n) (m : ℕ),
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (embedTag4D (ts i)))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i))))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m)) F_s.1 =
          0) := by
  intro ψ_sc
  have hraw_cell : ∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc (embedTag4D t) m (cellRefl0 x) U_sc =
        θ_sign (embedTag4D t) * ψ_sc (embedTag4D t) m x (reflLinkConfig0 U_sc) := by
    intro t ht m x U_sc
    dsimp only [ψ_sc, covPullbackRawField,
      Aperanton.CentralCoverClusterAndBridgeDischarge4D.covPullbackRawField, idcRawField]
    rw [piG_comp_reflLinkConfig0_acft π_G U_sc, hθ_tag t]
    by_cases hsw : idcSwitchLevel base_renorm (embedTag4D t) ≤ m
    · simp only [hsw, ↓reduceIte]
      have hex := hypercubeTag_cellRefl0_exact L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁))
        (twoLoopBetaSchedule G L β_cross δβ)
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_renorm) m x (fun e ↦ π_G (U_sc e))
      cases t with
      | scalar0pp => rw [hex.1]; simp [tagThetaSign4D]
      | pseudoscalar0mp => rw [hex.2.1]; simp [tagThetaSign4D]
      | stress2pp μ ν => rw [hex.2.2 μ ν]; simp [tagThetaSign4D]
      | curvQuad _ _ _ _ => exact False.elim ht
    · simp only [hsw, ↓reduceIte, mul_zero]
  have hconj_sc : ∀ g u : G_sc, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G_sc F_sc.rep
  have hinv_sc : ∀ u : G_sc, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G_sc F_sc.rep
  have hsh_all : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U_sc) = ψ_sc α m x U_sc := by
    intro α m x v U_sc
    dsimp only [ψ_sc, covPullbackRawField,
      Aperanton.CentralCoverClusterAndBridgeDischarge4D.covPullbackRawField]
    rw [piG_comp_shiftConfig_acft π_G v U_sc]
    exact (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m).2.1
      x v (fun e ↦ π_G (U_sc e))
  have hpart_eq : ∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ),
      cellRefl0SymPartner (θ_sign (embedTag4D t))
        (centredShiftScale F_sc.wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t)))
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D t) m)) =
      centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t)))
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D t) m) := by
    intro t ht m
    funext x U_sc
    have hθ_d : θ_sign (embedTag4D t) = 1 ∨ θ_sign (embedTag4D t) = -1 := by
      rw [hθ_tag t]
      cases t with
      | scalar0pp => left; rfl
      | pseudoscalar0mp => right; rfl
      | stress2pp μ ν =>
          by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [tagThetaSign4D, hμ, hν]
      | curvQuad _ _ _ _ => exact False.elim ht
    exact (centredShiftScale_cellRefl0_and_partner_eq_self hconj_sc hinv_sc
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m)
      (θ_sign (embedTag4D t)) hθ_d (ψ_sc (embedTag4D t) m) (hsh_all (embedTag4D t) m)
      (hraw_cell t ht m)).2.2 x U_sc
  refine ⟨hraw_cell, hpart_eq, fun n ts hts F_s m ↦ ?_⟩
  have hfn : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (embedTag4D (ts i)))
      (centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i))))
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m))) =
      fun i ↦ centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i))))
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m) :=
    funext fun i ↦ hpart_eq (ts i) (hts i) m
  rw [hfn, sub_self]

private lemma closedLoopPolyCombo_shift_acft
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {d_r : ℕ} (R : ContUnitaryRep G d_r) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D)) (x v : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo R p mix (x + v) (shiftConfig v U) =
      closedLoopPolyCombo R p mix x U := by
  have hpath_sh : ∀ (steps : List (Fin 4 × Bool)) (y : Site4D N),
      pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
    intro steps; induction steps with
    | nil => intro _; rfl
    | cons st rest ih =>
        intro y; simp only [pathHolonomy4D]
        have hst_el : stepLinkElem4D (shiftConfig v U) (y + v) st = stepLinkElem4D U y st := by
          unfold stepLinkElem4D
          cases st.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by abel
            rw [hsub, shiftConfig_apply]
          · simp only [↓reduceIte]; exact shiftConfig_apply v U y st.1
        have hst_site : stepSite4D (y + v) st = stepSite4D y st + v := by
          unfold stepSite4D
          cases st.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> abel
        rw [hst_el, hst_site, ih (stepSite4D y st)]
  have hmon : ∀ q : ClosedLoopPoly4D,
      closedLoopMonomial R q (x + v) (shiftConfig v U) = closedLoopMonomial R q x U := by
    intro q; unfold closedLoopMonomial; congr 1
    refine List.map_congr_left fun item _ ↦ ?_
    unfold closedLoopTraceObs
    have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
    by_cases hd : netLoopDisp4D item.2.1 = 0
    · simp only [hd, ↓reduceIte, hadd, hpath_sh]
    · simp only [hd, ↓reduceIte]
  unfold closedLoopPolyCombo
  rw [hmon p]
  congr 2
  exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]

private lemma icnrInrCombo_shift_acft
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
    (m : ℕ) (x v : Site4D N) (U : Link4D N → G) :
    icnrInrCombo C R_aux base s m (x + v) (shiftConfig v U) =
      icnrInrCombo C R_aux base s m x U := by
  have hplaq_sh : ∀ (y : Site4D N) (μ ν : Fin 4),
      orientedPlaqHolonomy4D (shiftConfig v U) (y + v) μ ν =
        orientedPlaqHolonomy4D U y μ ν := fun y μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    have hs1 : shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    have hs2 : shiftSite4D (y + v) ν = shiftSite4D y ν + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    rw [hs1, hs2, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  rcases s with w | (p | p)
  · change displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (x + v) (shiftConfig v U) =
        displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U
    have hmon : ∀ u : DisplacedPlaqMonomial4D,
        displacedPlaqMonomial C.wilsonPlaq u (x + v) (shiftConfig v U) =
          displacedPlaqMonomial C.wilsonPlaq u x U := by
      intro u; unfold displacedPlaqMonomial; congr 1
      refine List.map_congr_left fun item _ ↦ ?_
      have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
      rw [hadd, hplaq_sh]
    unfold displacedPlaqCombo
    rw [hmon w]
    congr 2
    exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]
  · exact closedLoopPolyCombo_shift_acft C.rep p (base.loopPolyMix p m) x v U
  · exact closedLoopPolyCombo_shift_acft R_aux p (base.auxLoopMix p m) x v U

private lemma continuous_shiftConfig_acft
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (v : Site4D N) : Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have heq : (fun W : Link4D N → G ↦ shiftConfig v W e) =
      fun W ↦ W (e.1 - v, e.2) := funext fun W ↦ by
    have h := shiftConfig_apply v W (e.1 - v) e.2
    rwa [sub_add_cancel] at h
  rw [heq]
  exact continuous_apply _

private lemma continuous_latticeCurvQuadRaw_zero_acft
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (M : ℕ) [NeZero M] (a b c d' : Fin 4) :
    Continuous (latticeCurvQuadRaw C_carr.rep a b c d' (0 : Site4D (cube4 M))) := by
  let H1 := hypercubicReflWiredTower4D (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hl := latticeChannelObs4D_laws C_carr R_aux (fun _ ↦ M)
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) H1
    (Sum.inl (.curvQuad a b c d')) 0
  have hobs : latticeChannelObs4D C_carr R_aux (fun _ ↦ M) (fun _ _ _ ↦ 0) H1
      (Sum.inl (.curvQuad a b c d')) 0 (0 : Site4D (cube4 M)) =
      latticeCurvQuadRaw C_carr.rep a b c d' 0 := by
    funext V
    simp only [latticeChannelObs4D]
    change (1 : ℝ)⁻¹ ^ 4 * latticeCurvQuadRaw C_carr.rep a b c d' 0 V +
      (∑ _, ∑ _, ∑ _, ∑ _, 0 * _) + 0 * 0 - 0 = _
    simp
  have hc0 := hl.2.2.2 0
  rwa [hobs] at hc0

private lemma continuous_icnrInrCombo_zero_acft
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (N_lat : ℕ → ℕ) [∀ m, NeZero (N_lat m)]
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) (m : ℕ) :
    Continuous (icnrInrCombo C_carr R_aux base s m (0 : Site4D (cube4 (N_lat m)))) := by
  have hl := latticeChannelObs4D_laws C_carr R_aux N_lat
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) base (Sum.inr s) m
  let Z_s : ℝ := match s with
    | Sum.inl w => base.Z_poly w m
    | Sum.inr (Sum.inl p) => base.Z_loopPoly p m
    | Sum.inr (Sum.inr p) => base.Z_auxLoop p m
  let c_s : ℝ := match s with
    | Sum.inl w => base.c_poly w m
    | Sum.inr (Sum.inl p) => base.c_loopPoly p m
    | Sum.inr (Sum.inr p) => base.c_auxLoop p m
  have hZ_ne : Z_s ≠ 0 := by
    rcases s with w | (p | p)
    · exact (base.hZ_poly_pos w m).ne'
    · exact (base.hZ_loopPoly_pos p m).ne'
    · exact (base.hZ_auxLoop_pos p m).ne'
  have hobs : latticeChannelObs4D C_carr R_aux N_lat (fun _ _ _ ↦ 0) base
      (Sum.inr s) m (0 : Site4D (cube4 (N_lat m))) =
      fun V ↦ Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s) := by
    funext V; dsimp only [Z_s, c_s]; rcases s with w | (p | p) <;> rfl
  have hc0 := hl.2.2.2 0
  rw [hobs] at hc0
  have hc1 : Continuous (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) :=
    (continuous_const.mul hc0).add continuous_const
  have hid : (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) =
      icnrInrCombo C_carr R_aux base s m 0 := by
    funext V; rw [← mul_assoc, inv_mul_cancel₀ hZ_ne, one_mul, sub_add_cancel]
  rwa [hid] at hc1

private lemma centredShiftScale_affine_acft
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β c d_sub : ℝ)
    (f : Site4D N → (Link4D N → G) → ℝ) (hf0 : Continuous (f 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ c * (f y W - d_sub)) x U =
      (A * c) * centredShiftScale s 1 β N f x U := by
  unfold centredShiftScale aff fieldMean
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hf0 continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]
  ring

private lemma centredShiftScale_finsetSum_acft
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β d_sub : ℝ)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (f : ι → Site4D N → (Link4D N → G) → ℝ)
    (hf0 : ∀ i ∈ S, Continuous (f i 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ (∑ i ∈ S, w i * f i y W) - d_sub) x U =
      A * ∑ i ∈ S, w i * centredShiftScale s 1 β N (f i) x U := by
  unfold centredShiftScale aff fieldMean
  have hsum_c : Continuous (fun W : Link4D N → G ↦ ∑ i ∈ S, w i * f i 0 W) :=
    continuous_finsetSum S fun i hi ↦ continuous_const.mul (hf0 i hi)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hsum_c continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
    Aperanton.Peristrophe.ymExpect4D_sum hs β S (fun i W ↦ w i * f i 0 W)
      (fun i hi ↦ continuous_const.mul (hf0 i hi))]
  have hmul_each : (∑ i ∈ S, ymExpect4D G s β N (fun W ↦ w i * f i 0 W)) =
      ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) :=
    Finset.sum_congr rfl fun i _ ↦
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (w i) (f i 0)
  rw [hmul_each]
  have hdiff : (∑ i ∈ S, w i * f i x U) - d_sub -
        ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
      ∑ i ∈ S, w i * (1 * (f i x U - ymExpect4D G s β N (f i 0))) := by
    have hsub_d : (∑ i ∈ S, w i * f i x U) - d_sub -
          ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
        (∑ i ∈ S, w i * f i x U) - ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) := by ring
    rw [hsub_d, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]

private lemma tagThetaSign4D_curvQuad_symm_acft (i j k l : Fin 4) :
    tagThetaSign4D (.curvQuad j i k l) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad i j l k) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad k l i j) = tagThetaSign4D (.curvQuad i j k l) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tagThetaSign4D] <;> ring

private lemma riemSymCurvMix_parity_zero_acft
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hpar : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
        M i j k l m a b c d' = 0)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4)
    (hne : tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l)) :
    riemSymCurvMix M i j k l m a b c d' = 0 := by
  have hL : ∀ p q r s : Fin 4,
      tagThetaSign4D (.curvQuad p q r s) = tagThetaSign4D (.curvQuad i j k l) →
      ∀ u v w z : Fin 4,
      tagThetaSign4D (.curvQuad u v w z) = tagThetaSign4D (.curvQuad a b c d') →
      M p q r s m u v w z = 0 := fun p q r s h1 u v w z h2 ↦
    hpar p q r s m u v w z (by rw [h1, h2]; exact hne)
  have sL1 := (tagThetaSign4D_curvQuad_symm_acft i j k l).1
  have sL2 := (tagThetaSign4D_curvQuad_symm_acft i j k l).2.1
  have sL3 := (tagThetaSign4D_curvQuad_symm_acft i j l k).1.trans sL2
  have sL4 := (tagThetaSign4D_curvQuad_symm_acft i j k l).2.2
  have sL5 := (tagThetaSign4D_curvQuad_symm_acft k l i j).1.trans sL4
  have sL6 := (tagThetaSign4D_curvQuad_symm_acft k l i j).2.1.trans sL4
  have sL7 := (tagThetaSign4D_curvQuad_symm_acft k l j i).1.trans sL6
  have sR1 := (tagThetaSign4D_curvQuad_symm_acft a b c d').1
  have sR2 := (tagThetaSign4D_curvQuad_symm_acft a b c d').2.1
  have sR3 := (tagThetaSign4D_curvQuad_symm_acft a b d' c).1.trans sR2
  have sR4 := (tagThetaSign4D_curvQuad_symm_acft a b c d').2.2
  have sR5 := (tagThetaSign4D_curvQuad_symm_acft c d' a b).1.trans sR4
  have sR6 := (tagThetaSign4D_curvQuad_symm_acft c d' a b).2.1.trans sR4
  have sR7 := (tagThetaSign4D_curvQuad_symm_acft c d' b a).1.trans sR6
  unfold riemSymCurvMix
  rw [hL i j k l rfl a b c d' rfl, hL j i k l sL1 b a c d' sR1,
    hL i j l k sL2 a b d' c sR2, hL j i l k sL3 b a d' c sR3,
    hL k l i j sL4 c d' a b sR4, hL l k i j sL5 d' c a b sR5,
    hL k l j i sL6 c d' b a sR6, hL l k j i sL7 d' c b a sR7]
  ring

private lemma riemSym_single_coeff_abs_le_acft
    {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {a_m B_curv : ℝ} {p_c m : ℕ} (ha_nn : 0 ≤ a_m)
    (hbdd : ∀ a b c d' : Fin 4,
      a_m ^ p_c * (|Z a b c d' m| +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          |M a b c d' m i j k l|) ≤ B_curv)
    (i j k l a b c d' : Fin 4) :
    a_m ^ p_c * (|if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| +
      |riemSymCurvMix M i j k l m a b c d'|) ≤ 2 * B_curv := by
  have hZ_single : ∀ p q r s : Fin 4, a_m ^ p_c * |Z p q r s m| ≤ B_curv := fun p q r s ↦ by
    have hsum_nn : 0 ≤ ∑ u : Fin 4, ∑ v : Fin 4, ∑ w : Fin 4, ∑ z : Fin 4,
        |M p q r s m u v w z| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : a_m ^ p_c * |Z p q r s m| ≤
        a_m ^ p_c * (|Z p q r s m| + ∑ u, ∑ v, ∑ w, ∑ z, |M p q r s m u v w z|) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha_nn p_c)
    exact h1.trans (hbdd p q r s)
  have hM_single : ∀ p q r s u v w z : Fin 4,
      a_m ^ p_c * |M p q r s m u v w z| ≤ B_curv := fun p q r s u v w z ↦ by
    have hle1 : |M p q r s m u v w z| ≤
        ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'| := by
      have s4 := Finset.single_le_sum (f := fun z' : Fin 4 ↦ |M p q r s m u v w z'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
      have s3 := Finset.single_le_sum
        (f := fun w' : Fin 4 ↦ ∑ z', |M p q r s m u v w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
      have s2 := Finset.single_le_sum
        (f := fun v' : Fin 4 ↦ ∑ w', ∑ z', |M p q r s m u v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)
      have s1 := Finset.single_le_sum
        (f := fun u' : Fin 4 ↦ ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      linarith
    have h1 : a_m ^ p_c * |M p q r s m u v w z| ≤
        a_m ^ p_c * (|Z p q r s m| + ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Z p q r s m)]) (pow_nonneg ha_nn p_c)
    exact h1.trans (hbdd p q r s)
  have hZ_riem : a_m ^ p_c * |riemSymCurvZ Z i j k l m| ≤ B_curv := by
    unfold riemSymCurvZ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
        Z k l i j m + Z l k i j m + Z k l j i m + Z l k j i m| ≤
        |Z i j k l m| + |Z j i k l m| + |Z i j l k m| + |Z j i l k m| +
        |Z k l i j m| + |Z l k i j m| + |Z k l j i m| + |Z l k j i m| := by
      linarith [abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m + Z k l j i m) (Z l k j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m) (Z k l j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m) (Z l k i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m) (Z k l i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m) (Z j i l k m),
        abs_add_le (Z i j k l m + Z j i k l m) (Z i j l k m),
        abs_add_le (Z i j k l m) (Z j i k l m)]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hZ_single i j k l, hZ_single j i k l, hZ_single i j l k, hZ_single j i l k,
      hZ_single k l i j, hZ_single l k i j, hZ_single k l j i, hZ_single l k j i]
  have hM_riem : a_m ^ p_c * |riemSymCurvMix M i j k l m a b c d'| ≤ B_curv := by
    unfold riemSymCurvMix
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |M i j k l m a b c d' + M j i k l m b a c d' +
        M i j l k m a b d' c + M j i l k m b a d' c +
        M k l i j m c d' a b + M l k i j m d' c a b +
        M k l j i m c d' b a + M l k j i m d' c b a| ≤
        |M i j k l m a b c d'| + |M j i k l m b a c d'| +
        |M i j l k m a b d' c| + |M j i l k m b a d' c| +
        |M k l i j m c d' a b| + |M l k i j m d' c a b| +
        |M k l j i m c d' b a| + |M l k j i m d' c b a| := by
      linarith [abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b + M k l j i m c d' b a)
          (M l k j i m d' c b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b) (M k l j i m c d' b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b) (M l k i j m d' c a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c) (M k l i j m c d' a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c) (M j i l k m b a d' c),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d') (M i j l k m a b d' c),
        abs_add_le (M i j k l m a b c d') (M j i k l m b a c d')]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hM_single i j k l a b c d', hM_single j i k l b a c d',
      hM_single i j l k a b d' c, hM_single j i l k b a d' c,
      hM_single k l i j c d' a b, hM_single l k i j d' c a b,
      hM_single k l j i c d' b a, hM_single l k j i d' c b a]
  have hZ_ite : a_m ^ p_c *
      |if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| ≤ B_curv := by
    by_cases he : (a, b, c, d') = (i, j, k, l)
    · simp only [he, ↓reduceIte]; exact hZ_riem
    · simp only [he, ↓reduceIte, abs_zero, mul_zero]
      linarith [hZ_riem,
        mul_nonneg (pow_nonneg ha_nn p_c) (abs_nonneg (riemSymCurvZ Z i j k l m))]
  linarith

private lemma curvQuad_pullback_slot_decomp_acft
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (a_lat β_sc : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    {s_sc : G_sc → ℝ} (hs_cont : Continuous s_sc)
    (hs_conj : ∀ g u : G_sc, s_sc (g * u * g⁻¹) = s_sc u)
    (hs_inv : ∀ u : G_sc, s_sc u⁻¹ = s_sc u)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D C_carr R_aux M₁ K a_lat base_renorm p_uv higherEmbed)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (swLevel : FullChannelIdx4D → ℕ)
    (hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), swLevel (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => base_renorm.Z_poly w m
           | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun y W ↦ icnrInrCombo C_carr R_aux base_renorm s m y (fun e ↦ π_G (W e))) x U)
    (hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      swLevel (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then
                riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix base_renorm.curvQuadMix i j k l m
                q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun z V ↦ latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
                (fun e ↦ π_G (V e))) y W)
    (i j k l : Fin 4) :
    ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
      (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
      (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
      (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
      (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
      (∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
          cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
              (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
            φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
          (∑ r : Fin k_sh, c_sh r m *
            (φ_sc (γ_sh r) m
              (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_sh r)) U -
              φ_sc (γ_sh r) m x U)) +
          ∑ r : Fin k_dm, c_dm r m * φ_sc (γ_dm r) m x U) := by
  obtain ⟨B_curv, hB_curv0, hcurv_bdd⟩ := hwired.hcurv_bare_bdd
  obtain ⟨c_fig8, hc_fig8_pos, hfig8_lo⟩ := hwired.hfig8_bare_lo
  obtain ⟨c_em, hc_em_pos, hem_lo⟩ := hwired.hem_bare_lo
  let p_c : ℕ := p_uv (embedTag4D (.curvQuad 0 1 2 3))
  let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℕ → ℝ := fun q m ↦
    (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
      riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
  have hw_bdd : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      a_lat m ^ p_c * |w_q q m| ≤ 2 * B_curv := by
    intro q m
    have htri := abs_add_le
      (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0)
      (riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2)
    have hm1 := mul_le_mul_of_nonneg_left htri (pow_nonneg (ha_pos m).le p_c)
    exact hm1.trans (riemSym_single_coeff_abs_le_acft (ha_pos m).le
      (fun a b c d' ↦ hcurv_bdd a b c d' m) i j k l q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hw_par : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      w_q q m * θ_sign (Sum.inl (.curvQuad i j k l)) =
        w_q q m * tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro q m
    have hθ_eq : θ_sign (Sum.inl (.curvQuad i j k l)) =
        tagThetaSign4D (.curvQuad i j k l) := hθ_tag (.curvQuad i j k l)
    rw [hθ_eq]
    by_cases hsame : tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) =
        tagThetaSign4D (.curvQuad i j k l)
    · rw [hsame]
    · have hne_q : q ≠ (i, j, k, l) := by rintro rfl; exact hsame rfl
      have hmix0 := riemSymCurvMix_parity_zero_acft hwired.hmix_parity i j k l m
        q.1 q.2.1 q.2.2.1 q.2.2.2 hsame
      dsimp only [w_q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_q, zero_add, hmix0, zero_mul, zero_mul]
  let isMM : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Prop := fun q ↦
    ¬ (q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
      q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0
  let emSpec : (Fin 4 × Fin 4 × Fin 4 × Fin 4) →
      Option (ℝ × Fin 4 × Fin 4 × Fin 4) := fun q ↦
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d' := q.2.2.2
    if a = b ∨ c = d' then none
    else if a = 0 then
      if c = 0 ∨ d' = 0 then none else some (1, b, c, d')
    else if b = 0 then
      if c = 0 ∨ d' = 0 then none else some (-1, a, c, d')
    else if c = 0 then some (1, d', a, b)
    else if d' = 0 then some (-1, c, a, b)
    else none
  let γ_sh : Fin 256 → FullChannelIdx4D := fun r ↦
    let q := equivCurv256.symm r
    embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
  let v_sh : Fin 256 → Fin 4 → ℤ := fun _ ↦ Pi.single 0 1
  let c_sh : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    @dite ℝ (isMM q) (Classical.propDecidable _)
      (fun _ ↦ (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹)
      (fun _ ↦ 0)
  let B_sh : Fin 256 → ℝ := fun _ ↦ B_curv / c_fig8
  let γ_dm' : Fin 256 → FullChannelIdx4D := fun r ↦
    match emSpec (equivCurv256.symm r) with
    | some (_, j', k', l') => embedLoopPoly4D (emCovDerivHead j' k' l')
    | none => embedTag4D .scalar0pp
  let c_dm : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    match emSpec q with
    | some (sgn, j', k', l') =>
        sgn * (1 / 2 : ℝ) * w_q q m *
          (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹
    | none => 0
  have hc_sh_bdd : ∀ r : Fin 256, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r := by
    intro r
    refine Eventually.of_forall fun m ↦ ?_
    dsimp only [c_sh, B_sh]
    set q := equivCurv256.symm r
    by_cases hmm : isMM q
    · simp only [hmm, ↓reduceDIte]
      have hlo := hfig8_lo q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2 m
      rw [hwired.hp_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2] at hlo
      have hZ_pos := base_renorm.hZ_loopPoly_pos (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m
      have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos (ha_pos m) p_c
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_inv, abs_of_pos hZ_pos]
      have h1 : (1 / 2 : ℝ) * |w_q q m| *
            (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹ =
          ((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
            (a_lat m ^ p_c *
              base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m) := by
        field_simp [ha_pow_pos.ne', hZ_pos.ne']
      rw [h1, div_le_div_iff₀ (hc_fig8_pos.trans_le hlo) hc_fig8_pos]
      have hw_m := hw_bdd q m
      nlinarith
    · simp only [hmm, ↓reduceDIte, abs_zero]
      exact div_nonneg hB_curv0 hc_fig8_pos.le
  have hemSpec_nz : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (sgn : ℝ)
      (j' k' l' : Fin 4),
      emSpec q = some (sgn, j', k', l') →
      (|sgn| = 1) ∧ j' ≠ 0 ∧ k' ≠ 0 ∧ l' ≠ 0 := by
    intro q sgn j' k' l' hsp_eq
    dsimp only [emSpec] at hsp_eq
    by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [hdeg] at hsp_eq
    · simp only [hdeg, ↓reduceIte] at hsp_eq
      have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
      by_cases ha0 : q.1 = 0
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [hcd0] at hsp_eq
        · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
          rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨by norm_num, fun hb0 ↦ hab (ha0.trans hb0.symm),
            fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hb0 : q.2.1 = 0
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [hcd0] at hsp_eq
          · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, ha0,
              fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hc0 : q.2.2.1 = 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, fun hd0 ↦ hcd (hc0.trans hd0.symm), ha0, hb0⟩
          · simp only [hc0, ↓reduceIte] at hsp_eq
            by_cases hd0 : q.2.2.2 = 0
            · simp only [hd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
              rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by norm_num, hc0, ha0, hb0⟩
            · simp [hd0] at hsp_eq
  have hc_dm_zero : ∀ r : Fin 256, Tendsto (c_dm r) atTop (𝓝 0) := by
    intro r
    set q := equivCurv256.symm r
    cases hem_r : emSpec q with
    | none =>
        have h0 : c_dm r = fun _ ↦ 0 := funext fun _ ↦ by simp [c_dm, q, hem_r]
        rw [h0]; exact tendsto_const_nhds
    | some val =>
        rcases val with ⟨sgn, j', k', l'⟩
        obtain ⟨hsgn1, hj0, hk0, hl0⟩ := hemSpec_nz q sgn j' k' l' hem_r
        have hmaj : Tendsto (fun m : ℕ ↦ (B_curv / c_em) * a_lat m) atTop (𝓝 0) := by
          simpa using ha_zero.const_mul (B_curv / c_em)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun m ↦ ?_) hmaj)
        dsimp only [c_dm]
        rw [show equivCurv256.symm r = q from rfl, hem_r, Real.norm_eq_abs]
        have hlo := hem_lo j' k' l' hj0 hk0 hl0 m
        rw [hwired.hp_em j' k' l' hj0 hk0 hl0, pow_succ'] at hlo
        have hZ_pos := base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m
        have ha_pos_m := ha_pos m
        have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos ha_pos_m p_c
        rw [abs_mul, abs_mul, abs_mul, hsgn1, one_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_inv, abs_of_pos hZ_pos]
        have h1 : (1 / 2 : ℝ) * |w_q q m| *
              (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹ =
            (((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
              (a_lat m * a_lat m ^ p_c *
                base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)) * a_lat m := by
          field_simp [ha_pos_m.ne', ha_pow_pos.ne', hZ_pos.ne']
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ ha_pos_m.le
        change _ / (a_lat m * a_lat m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) *
          base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m) ≤ B_curv / c_em
        rw [div_le_div_iff₀ (hc_em_pos.trans_le hlo) hc_em_pos]
        have hw_m := hw_bdd q m
        nlinarith
  have hev_tag : ∀ᶠ m : ℕ in atTop, swLevel (Sum.inl (.curvQuad i j k l)) ≤ m :=
    Filter.eventually_ge_atTop _
  have hev_f8 : ∀ᶠ m : ℕ in atTop, ∀ a b c d' : Fin 4,
      swLevel (embedLoopPoly4D (figEightHead a b c d')) ≤ m :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      Filter.eventually_all.mpr fun c ↦ Filter.eventually_all.mpr fun d' ↦
        Filter.eventually_ge_atTop _
  have hev_em : ∀ᶠ m : ℕ in atTop, ∀ j' k' l' : Fin 4,
      swLevel (embedLoopPoly4D (emCovDerivHead j' k' l')) ≤ m :=
    Filter.eventually_all.mpr fun j' ↦ Filter.eventually_all.mpr fun k' ↦
      Filter.eventually_all.mpr fun l' ↦ Filter.eventually_ge_atTop _
  refine ⟨256, c_sh, B_sh, γ_sh, v_sh, 256, c_dm, γ_dm', hc_sh_bdd, hc_dm_zero, ?_⟩
  filter_upwards [hev_tag, hev_f8, hev_em] with m hsw_tag hsw_fig8 hsw_em x U
  have hπ_map_c : Continuous (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
      fun e : Link4D (cube4 (twoLoopTorusSide M₁ K m)) ↦ π_G (W e)) :=
    continuous_pi_piG_acft hπG_cont
  let curvPull := fun (a b c d' : Fin 4) (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) ↦
    latticeCurvQuadRaw C_carr.rep a b c d' y (fun e ↦ π_G (W e))
  let remPull := fun (a b c d' : Fin 4) (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) ↦
    icnrCurvQuadAllReflRem C_carr.rep a b c d' y (fun e ↦ π_G (W e))
  let covPull := fun (j' k' l' : Fin 4) (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) ↦
    icnrCurvQuadCovDerivRem C_carr.rep j' k' l' y (fun e ↦ π_G (W e))
  have hφ_curv_exp := hcurv_obs_eq i j k l m hsw_tag
  have hloop_all := curvQuadRaw_all256_cellRefl0_and_loopCombo
    (N := cube4 (twoLoopTorusSide M₁ K m)) C_carr.rep
  have hcurv_c0 : ∀ a b c d' : Fin 4,
      Continuous (curvPull a b c d' (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) :=
    fun a b c d' ↦ (continuous_latticeCurvQuadRaw_zero_acft C_carr R_aux
      (twoLoopTorusSide M₁ K m) a b c d').comp hπ_map_c
  have hraw_sh_G : ∀ (a b c d' : Fin 4)
      (z v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeCurvQuadRaw C_carr.rep a b c d' (z + v) (shiftConfig v V) =
        latticeCurvQuadRaw C_carr.rep a b c d' z V := by
    intro a b c d' z v V
    rw [← (hloop_all.2.1 a b c d').2.2.2.2 (z + v) (shiftConfig v V),
      ← (hloop_all.2.1 a b c d').2.2.2.2 z V]
    exact closedLoopPolyCombo_shift_acft C_carr.rep
      (figEightHead a b c d') (figEightMix a b c d') z v V
  have hcurv_sh : ∀ (a b c d' : Fin 4)
      (z v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      curvPull a b c d' (z + v) (shiftConfig v W) = curvPull a b c d' z W := by
    intro a b c d' z v W
    dsimp only [curvPull]
    rw [piG_comp_shiftConfig_acft π_G v W]
    exact hraw_sh_G a b c d' z v (fun e ↦ π_G (W e))
  have hrem_shift : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4)
      (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      remPull q.1 q.2.1 q.2.2.1 q.2.2.2 (y + v) (shiftConfig v W) =
        remPull q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
    intro q y v W
    dsimp only [remPull]
    rw [piG_comp_shiftConfig_acft π_G v W]
    set V := fun e ↦ π_G (W e)
    have hcov_sh : ∀ (j' k' l' : Fin 4)
        (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' (z + v) (shiftConfig v V) =
          icnrCurvQuadCovDerivRem C_carr.rep j' k' l' z V := by
      intro j' k' l' z
      rw [← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 (z + v) (shiftConfig v V),
        ← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 z V]
      exact closedLoopPolyCombo_shift_acft C_carr.rep
        (emCovDerivHead j' k' l') (emCovDerivMix j' k' l') z v V
    have hs0 : shiftSite4D (y + v) 0 = shiftSite4D y 0 + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [h2b]
        · simp only [h2b, ↓reduceIte]; exact hcov_sh _ _ _ y
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [h3b]
          · simp only [h3b, ↓reduceIte, hcov_sh]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]; exact hcov_sh _ _ _ y
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte, hcov_sh]
            · simp only [h5, ↓reduceIte, hs0, hraw_sh_G]
  have hrem_cont0 : ∀ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      Continuous (remPull q.1 q.2.1 q.2.2.1 q.2.2.2
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
    intro q
    have hcov_c : ∀ {j' k' l' : Fin 4}, j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
        Continuous (covPull j' k' l' (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      intro j' k' l' hj' hk' hl'
      have heq : icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m))) =
          icnrInrCombo C_carr R_aux base_renorm
            (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m 0 := by
        funext V'
        dsimp only [icnrInrCombo]
        rw [hwired.hem_mix j' k' l' hj' hk' hl' m,
          (hloop_all.2.2.2.1 j' k' l').2.2.2.2 0 V']
      have hcG : Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
        rw [heq]
        exact continuous_icnrInrCombo_zero_acft C_carr R_aux (twoLoopTorusSide M₁ K)
          base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
      exact hcG.comp hπ_map_c
    dsimp only [remPull]
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp only [h1, ↓reduceIte]; exact continuous_const
    · simp only [h1, ↓reduceIte]
      have hab : q.1 ≠ q.2.1 := fun h ↦ h1 (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ h1 (Or.inr h)
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp only [h2b, ↓reduceIte]; exact continuous_const
        · simp only [h2b, ↓reduceIte]
          exact hcov_c (fun hb ↦ hab (h2.trans hb.symm))
            (fun hc ↦ h2b (Or.inl hc)) (fun hd ↦ h2b (Or.inr hd))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp only [h3b, ↓reduceIte]; exact continuous_const
          · simp only [h3b, ↓reduceIte]
            exact (hcov_c h2 (fun hc ↦ h3b (Or.inl hc))
              (fun hd ↦ h3b (Or.inr hd))).neg
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]
            exact hcov_c (fun hd ↦ hcd (h4.trans hd.symm)) h2 h3
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte]; exact (hcov_c h4 h2 h3).neg
            · simp only [h5, ↓reduceIte]
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
                    curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 (shiftSite4D 0 0) W) := by
                have hraw_sh : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc,
                    curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 (shiftSite4D 0 0) W =
                      curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 0
                        (shiftConfig (-(shiftSite4D 0 0)) W) := by
                  intro W
                  have hs := hcurv_sh q.1 q.2.1 q.2.2.1 q.2.2.2
                    (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs
                  exact hs.symm
                rw [funext hraw_sh]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_acft (-(shiftSite4D 0 0)))
              exact hsh_c.sub (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hpart_diff : cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
        (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
      φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
      ∑ r : Fin 256,
        ((1 / 2 : ℝ) * w_q (equivCurv256.symm r) m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (remPull (equivCurv256.symm r).1 (equivCurv256.symm r).2.1
              (equivCurv256.symm r).2.2.1 (equivCurv256.symm r).2.2.2) x U := by
    unfold cellRefl0SymPartner
    rw [hφ_curv_exp x U, hφ_curv_exp (cellRefl0 x) (reflLinkConfig0 U)]
    have hmul_sum : θ_sign (Sum.inl (.curvQuad i j k l)) *
          (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq := hw_par q m
      linear_combination
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
          (cellRefl0 x) (reflLinkConfig0 U) * hpq
    rw [hmul_sum]
    have hhalf_sub : (1 / 2 : ℝ) *
          ((∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U) +
            (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (cellRefl0 x) (reflLinkConfig0 U)))) -
        (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, ((1 / 2 : ℝ) * w_q q m) *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U) -
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hhalf_sub, ← Equiv.sum_comp equivCurv256.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set q := equivCurv256.symm r
    have hcs_rel := centredShiftScale_cellRefl0_of_shift_add_rem hs_cont hs_conj hs_inv
      1 (β_sc m) (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2)) 0
      (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
      (remPull q.1 q.2.1 q.2.2.1 q.2.2.2)
      (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2) (hrem_cont0 q)
      (hcurv_sh q.1 q.2.1 q.2.2.1 q.2.2.2) (hrem_shift q)
      (fun y W ↦ by
        rw [add_zero]
        dsimp only [curvPull, remPull]
        rw [piG_comp_reflLinkConfig0_acft π_G W]
        exact hloop_all.1 q.1 q.2.1 q.2.2.1 q.2.2.2 y (fun e ↦ π_G (W e)))
      x U
    rw [add_zero] at hcs_rel
    rw [hcs_rel, add_sub_cancel_left]
  rw [hpart_diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set q := equivCurv256.symm r
  have hcs_zero : centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun _ _ ↦ (0 : ℝ)) x U = 0 := by
    unfold centredShiftScale aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)), sub_self, mul_zero]
  have hem_match : ∀ (sgn : ℝ) (j' k' l' : Fin 4),
      j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
      remPull q.1 q.2.1 q.2.2.1 q.2.2.2 =
        (fun y W ↦ sgn * covPull j' k' l' y W) →
      ((1 / 2 : ℝ) * w_q q m) *
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (remPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
      (sgn * (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹) *
        φ_sc (embedLoopPoly4D (emCovDerivHead j' k' l')) m x U := by
    intro sgn j' k' l' hj' hk' hl' hrem_eq
    have hZ_ne := (base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m).ne'
    have hobs_em := hinr_obs_eq (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
      (hsw_em j' k' l') x U
    have hcombo_eq : (fun y W ↦ icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr R_aux base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m y
          (fun e ↦ π_G (W e))) = covPull j' k' l' := by
      funext y W
      dsimp only [icnrInrCombo, covPull]
      rw [hwired.hem_mix j' k' l' hj' hk' hl' m]
      exact (hloop_all.2.2.2.1 j' k' l').2.2.2.2 y (fun e ↦ π_G (W e))
    rw [hcombo_eq] at hobs_em
    have hcov_c : Continuous (covPull j' k' l'
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      rw [← hcombo_eq]
      exact (continuous_icnrInrCombo_zero_acft C_carr R_aux (twoLoopTorusSide M₁ K)
        base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m).comp hπ_map_c
    have hlin := centredShiftScale_affine_acft hs_cont 1 (β_sc m) sgn 0
      (covPull j' k' l') hcov_c x U
    simp only [sub_zero, one_mul] at hlin
    have hemb : embedLoopPoly4D (emCovDerivHead j' k' l') =
        Sum.inr (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) := rfl
    rw [hemb, hrem_eq, hlin, hobs_em]
    field_simp [hZ_ne]
  by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
  · have hmm_f : ¬ isMM q := fun hm ↦ hm.1 hdeg
    have hem_n : emSpec q = none := by
      unfold emSpec; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    have hrem0 : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
      funext y W; dsimp only [remPull]; unfold icnrCurvQuadAllReflRem
      exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    dsimp only [c_sh, c_dm]
    rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
    simp [hmm_f, hem_n]
  · have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
    have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
    by_cases ha0 : q.1 = 0
    · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.1 ha0
      by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
      · have hem_n : emSpec q = none := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem0 : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
          funext y W; dsimp only [remPull]; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        dsimp only [c_sh, c_dm]
        rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
        simp [hmm_f, hem_n]
      · have hem_s : emSpec q = some (1, q.2.1, q.2.2.1, q.2.2.2) := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem_e : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 =
            fun y W ↦ 1 * covPull q.2.1 q.2.2.1 q.2.2.2 y W := by
          funext y W; dsimp only [remPull, covPull]; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]; ring
        dsimp only [c_sh, c_dm, γ_dm']
        rw [show equivCurv256.symm r = q from rfl, hem_s]
        simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
        exact hem_match 1 q.2.1 q.2.2.1 q.2.2.2
          (fun hb0 ↦ hab (ha0.trans hb0.symm))
          (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
    · by_cases hb0 : q.2.1 = 0
      · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.1 hb0
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · have hem_n : emSpec q = none := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem0 : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
            funext y W; dsimp only [remPull]; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          dsimp only [c_sh, c_dm]
          rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
          simp [hmm_f, hem_n]
        · have hem_s : emSpec q = some (-1, q.1, q.2.2.1, q.2.2.2) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem_e : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ (-1) * covPull q.1 q.2.2.1 q.2.2.2 y W := by
            funext y W; dsimp only [remPull, covPull]; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match (-1) q.1 q.2.2.1 q.2.2.2 ha0
            (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
      · by_cases hc0 : q.2.2.1 = 0
        · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.1 hc0
          have hem_s : emSpec q = some (1, q.2.2.2, q.1, q.2.1) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]
          have hrem_e : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ 1 * covPull q.2.2.2 q.1 q.2.1 y W := by
            funext y W; dsimp only [remPull, covPull]; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match 1 q.2.2.2 q.1 q.2.1
            (fun hd0 ↦ hcd (hc0.trans hd0.symm)) ha0 hb0 hrem_e
        · by_cases hd0 : q.2.2.2 = 0
          · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.2 hd0
            have hem_s : emSpec q = some (-1, q.2.2.1, q.1, q.2.1) := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hrem_e : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 =
                fun y W ↦ (-1) * covPull q.2.2.1 q.1 q.2.1 y W := by
              funext y W; dsimp only [remPull, covPull]; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]; ring
            dsimp only [c_sh, c_dm, γ_dm']
            rw [show equivCurv256.symm r = q from rfl, hem_s]
            simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
            exact hem_match (-1) q.2.2.1 q.1 q.2.1 hc0 ha0 hb0 hrem_e
          · have hmm_t : isMM q := ⟨hdeg, ha0, hb0, hc0, hd0⟩
            have hem_n : emSpec q = none := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hZ_ne :=
              (base_renorm.hZ_loopPoly_pos (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m).ne'
            have hobs_f8 : ∀ y' W',
                φ_sc (embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)) m y' W' =
                base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m *
                  centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) y' W' := by
              intro y' W'
              have ho := hinr_obs_eq
                (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m
                (hsw_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2) y' W'
              have hc_eq : (fun z' V' ↦ icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
                  C_carr R_aux base_renorm
                  (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m z'
                  (fun e ↦ π_G (V' e))) = curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 := by
                funext z' V'
                dsimp only [icnrInrCombo, curvPull]
                rw [hwired.hfig8_mix q.1 q.2.1 q.2.2.1 q.2.2.2 ha0 hb0 hc0 hd0 m]
                exact (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 z' (fun e ↦ π_G (V' e))
              rw [hc_eq] at ho
              have hemb : embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) =
                  Sum.inr (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) := rfl
              rwa [hemb]
            have hrem_m : remPull q.1 q.2.1 q.2.2.1 q.2.2.2 = fun y W ↦
                curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 (shiftSite4D y 0) W -
                  curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
              funext y W; dsimp only [remPull, curvPull]; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hidx1 : x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (Pi.single 0 1) =
                shiftSite4D x 0 := by
              rw [shiftSite4D_eq_add_single]
              congr 1; funext ν
              by_cases hν : ν = 0
              · subst hν; simp [idxSite]
              · simp [idxSite, hν]
            have hcs_diff : centredShiftScale s_sc 1 (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (remPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) (shiftSite4D x 0) U -
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2) x U := by
              rw [hrem_m]
              unfold centredShiftScale aff fieldMean
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
                    curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 (shiftSite4D 0 0) W) := by
                have heq0 : (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
                    curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 (shiftSite4D 0 0) W) =
                    fun W ↦ curvPull q.1 q.2.1 q.2.2.1 q.2.2.2 0
                      (shiftConfig (-(shiftSite4D 0 0)) W) := funext fun W ↦ by
                  have hs := hcurv_sh q.1 q.2.1 q.2.2.1 q.2.2.2
                    (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs; exact hs.symm
                rw [heq0]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_acft (-(shiftSite4D 0 0)))
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_cont (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) hsh_c (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2),
                ymExpect4D_site_const s_sc (β_sc m) (curvPull q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (hcurv_sh q.1 q.2.1 q.2.2.1 q.2.2.2) (shiftSite4D 0 0)]
              ring
            dsimp only [c_sh, c_dm, γ_sh, v_sh]
            rw [show equivCurv256.symm r = q from rfl, hem_n]
            simp only [hmm_t, ↓reduceDIte, zero_mul, add_zero]
            rw [hidx1, hcs_diff, hobs_f8 (shiftSite4D x 0) U, hobs_f8 x U]
            field_simp [hZ_ne]

/-- **`ACFT1c` (`hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges`).**
    Across **every** central cover `π_G : G_sc →* G` (`Continuous π_G`,
    `[SimplyConnectedSpace G_sc]`)
    and **every** free base tower `b` satisfying `HasPolyBoundedRenormMultipliers4D`,
    `IsReflWiredRenormPackage4D`, and `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)` (`z_tr ≠ 0`),
    with **zero character-matching premise** between `F_sc.wilsonPlaq` and `L.carrier.wilsonPlaq`:
    1. Separated-annulus Weibull collar Clause `#13` on `covPullbackRawField` discharges
       `hrefl_sc_asymp` across all channel tuples;
    2. Together with `[Fintype π_G.ker]`, `0 < δ_Z`, `hbridge1_loc`, and `hbridge2`, transfers
       the off-diagonal shell bound from `(G_sc, F_sc)` to `(G, L)` and discharges **both**
       target-side `hrefl_G_asymp` and cover-to-target `hdiff_refl` automatically. -/
theorem hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (hc_weib_nn : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv higherEmbed)
    (hcollar13 :
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_rl p_uv
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_rl
    let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_rl p_uv
    let θ_sign := kroneckerThetaSign higherEmbed
    let φ_G : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ [Fintype π_G.ker] {δ_Z : ℝ} (_hδ_Z : 0 < δ_Z)
      (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
      (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n
              ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ φ_G (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m + |C_mon n| * (twoLoopSpacing ℓ_conf M₁ m) ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                    (δ_Z / 2))))) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n
              ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
              ε₂ m) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) m)) F_s.1 -
            latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ φ_G (αs i) m) F_s.1)
          atTop (𝓝 0)) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m))) F_s.1)
          atTop (𝓝 0))) := by
  intro base_rl P_ctr ψ_sc θ_sign φ_G
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  let B_raw := freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G b φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hkin := covPullbackRawField_kinematic_and_refl0 L F_faith π_G hπG_cont hℓ hz_ne
    M₁ β_cross δβ K b hZ_tr_lim hpoly p_uv
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv
    K hK_top β_sc (fun m ↦ m) hkin.2.1 L_weib p_uv (fun _ ↦ 1) c_weib B_raw
    hc_weib_nn hkin.2.2.2.2.2.2.2.1 hkin.2.2.2.2.2.2.2.2.1 ψ_sc
    hkin.2.2.1 hkin.2.2.2.2.2.1 hkin.2.2.2.2.2.2.2.2.2 hkin.2.2.2.2.2.2.1 hcollar13
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G_sc) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) :=
    fun α m x ↦ continuous_const.mul ((hkin.2.2.1 α m x).sub continuous_const)
  have hs_sc_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_sc_conj : ∀ g u : G_sc, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G_sc F_sc.rep
  have hs_sc_inv : ∀ u : G_sc, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G_sc F_sc.rep
  have hprim18_sc := (primary18_covPullback_cellRefl0SymPartner_eq_self F_sc L F_faith
    π_G hπG_cont ℓ_conf M₁ β_cross δβ β_sc K base_rl p_uv θ_sign hpkg.1).2.1
  have hinr_sc_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), idcSwitchLevel b (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G_sc),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => b.Z_poly w m
           | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => b.Z_auxLoop p m) *
          centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
            (fun y W ↦ icnrInrCombo L.carrier F_faith.rep b s m y (fun e ↦ π_G (W e))) x U := by
    intro s m hsw x U
    have hsw_rl : idcSwitchLevel base_rl (Sum.inr s) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b) (Sum.inr s) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inr s)) *
        (a_lat m ^ p_uv (Sum.inr s)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    have hraw_eq : ψ_sc (Sum.inr s) m =
        fun y W ↦
          (a_lat m ^ p_uv (Sum.inr s) *
            (match s with
             | Sum.inl w => b.Z_poly w m
             | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
             | Sum.inr (Sum.inr p) => b.Z_auxLoop p m)) *
          (icnrInrCombo L.carrier F_faith.rep b s m y (fun e ↦ π_G (W e)) -
            (match s with
             | Sum.inl w => base_rl.c_poly w m
             | Sum.inr (Sum.inl p) => base_rl.c_loopPoly p m
             | Sum.inr (Sum.inr p) => base_rl.c_auxLoop p m)) := by
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b
      have hZp : P_rl.Z_poly = b.Z_poly := rfl
      have hMp : P_rl.polyMix = b.polyMix := rfl
      have hZl : P_rl.Z_loopPoly = b.Z_loopPoly := rfl
      have hMl : P_rl.loopPolyMix = b.loopPolyMix := rfl
      have hZa : P_rl.Z_auxLoop = b.Z_auxLoop := rfl
      have hMa : P_rl.auxLoopMix = b.auxLoopMix := rfl
      funext y W
      dsimp only [ψ_sc, covPullbackRawField,
        Aperanton.CentralCoverClusterAndBridgeDischarge4D.covPullbackRawField]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inr s) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G P_rl) (Sum.inr s) m y
            (fun e ↦ π_G (W e)) = _
      rw [hrl.1]
      rcases s with w | (p | p)
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]; ring
    dsimp only [φ_sc]
    rw [hraw_eq, centredShiftScale_affine_acft hs_sc_cont _ _ _ _
      (fun y W ↦ icnrInrCombo L.carrier F_faith.rep b s m y (fun e ↦ π_G (W e)))
      ((continuous_icnrInrCombo_zero_acft L.carrier F_faith.rep N_lat b s m).comp
        (continuous_pi_piG_acft hπG_cont)),
      ← mul_assoc, hcancel, one_mul]
  have hcurv_sc_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      idcSwitchLevel b (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G_sc),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
              (fun z V ↦ latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
                (fun e ↦ π_G (V e))) y W := by
    intro i j k l m hsw y W
    have hsw_rl : idcSwitchLevel base_rl (Sum.inl (.curvQuad i j k l)) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b)
        (Sum.inl (.curvQuad i j k l)) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inl (.curvQuad i j k l))) *
        a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℝ := fun q ↦
      (if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
        riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
    have hraw_eq : ψ_sc (Sum.inl (.curvQuad i j k l)) m =
        fun z V ↦ (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
              (fun e ↦ π_G (V e))) -
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            base_rl.c_curvQuad_sub i j k l m := by
      funext z V
      dsimp only [ψ_sc, covPullbackRawField,
        Aperanton.CentralCoverClusterAndBridgeDischarge4D.covPullbackRawField]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b))
            (Sum.inl (.curvQuad i j k l)) m z (fun e ↦ π_G (V e)) = _
      rw [hrl.1]
      simp only [latticeChannelObs4D]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          (riemSymCurvZ b.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l z (fun e ↦ π_G (V e)) +
          (∑ a, ∑ b', ∑ c, ∑ d',
            riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
              latticeCurvQuadRaw L.carrier.rep a b' c d' z (fun e ↦ π_G (V e))) +
          0 * φ_0pp m z (fun e ↦ π_G (V e)) - base_rl.c_curvQuad_sub i j k l m) = _
      rw [zero_mul, add_zero]
      have hprod_sum : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
              (fun e ↦ π_G (V e))) =
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            (riemSymCurvZ b.Z_curvQuad i j k l m *
              latticeCurvQuadRaw L.carrier.rep i j k l z (fun e ↦ π_G (V e)) +
            ∑ a, ∑ b', ∑ c, ∑ d',
              riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
                latticeCurvQuadRaw L.carrier.rep a b' c d' z (fun e ↦ π_G (V e))) := by
        have h1 : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
              latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
                (fun e ↦ π_G (V e))) =
            a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q *
                latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
                  (fun e ↦ π_G (V e)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; congr 1
        dsimp only [w_q]
        simp_rw [add_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (i, j, k, l)]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1; simp only [Fintype.sum_prod_type]
      rw [hprod_sum]; ring
    dsimp only [φ_sc]
    rw [hraw_eq, centredShiftScale_finsetSum_acft hs_sc_cont _ _ _ Finset.univ _ _
      (fun q _ ↦ (continuous_latticeCurvQuadRaw_zero_acft L.carrier F_faith.rep
        (N_lat m) q.1 q.2.1 q.2.2.1 q.2.2.2).comp (continuous_pi_piG_acft hπG_cont)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
  have hdecomp_sc : ∀ α : FullChannelIdx4D,
      ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
        (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
        (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
        (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
        (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G_sc),
            cellRefl0SymPartner (θ_sign α) (φ_sc α m) x U - φ_sc α m x U =
              (∑ r : Fin k_sh,
                c_sh r m * (φ_sc (γ_sh r) m (x + idxSite (cube4 (N_lat m)) (v_sh r)) U -
                  φ_sc (γ_sh r) m x U)) +
              (∑ r : Fin k_dm, c_dm r m * φ_sc (γ_dm r) m x U) := by
    intro α
    rcases α with t | s
    · by_cases ht18 : IsPrimary18Tag4D t
      · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
          fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
        have heq := congrFun (congrFun (hprim18_sc t ht18 m) x) U
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact sub_eq_zero.mpr heq
      · cases t with
        | scalar0pp => exact absurd trivial ht18
        | pseudoscalar0mp => exact absurd trivial ht18
        | stress2pp μ ν => exact absurd trivial ht18
        | curvQuad i j k l =>
            exact curvQuad_pullback_slot_decomp_acft L.carrier F_faith.rep π_G hπG_cont
              M₁ K a_lat β_sc hsp.1 hsp.2.2.2 hs_sc_cont hs_sc_conj hs_sc_inv b p_uv
              higherEmbed hwired θ_sign hpkg.1 φ_sc (idcSwitchLevel b)
              hinr_sc_eq hcurv_sc_eq i j k l
    · obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
      refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s),
        (fun _ ↦ v_inr s), 0, Fin.elim0, Fin.elim0,
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
        (fun r ↦ r.elim0), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel b (Sum.inr s)),
        hvinr s] with m hm_sw hm_refl x U
      have hZ_eq := hinr_sc_eq s m hm_sw
      have hinr_sh_sc : ∀ (y v : Site4D (cube4 (N_lat m)))
          (W : Link4D (cube4 (N_lat m)) → G_sc),
          icnrInrCombo L.carrier F_faith.rep b s m (y + v)
            (fun e ↦ π_G (shiftConfig v W e)) =
          icnrInrCombo L.carrier F_faith.rep b s m y (fun e ↦ π_G (W e)) := by
        intro y v W
        rw [piG_comp_shiftConfig_acft π_G v W]
        exact icnrInrCombo_shift_acft L.carrier F_faith.rep b s m y v (fun e ↦ π_G (W e))
      have hm_refl_sc : ∀ (y : Site4D (cube4 (N_lat m)))
          (W : Link4D (cube4 (N_lat m)) → G_sc),
          θ_sign (Sum.inr s) * icnrInrCombo L.carrier F_faith.rep b s m
            (cellRefl0 y) (fun e ↦ π_G (reflLinkConfig0 W e)) =
          icnrInrCombo L.carrier F_faith.rep b s m
            (y + idxSite (cube4 (N_lat m)) (v_inr s)) (fun e ↦ π_G (W e)) := by
        intro y W
        rw [piG_comp_reflLinkConfig0_acft π_G W]
        exact hm_refl y (fun e ↦ π_G (W e))
      have hcs_sh := centredShiftScale_shift_cellRefl0 hs_sc_conj hs_sc_inv 1 (β_sc m)
        (θ_sign (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
        (idxSite (cube4 (N_lat m)) (v_inr s))
        (fun y W ↦ icnrInrCombo L.carrier F_faith.rep b s m y (fun e ↦ π_G (W e)))
        hinr_sh_sc hm_refl_sc x U
      simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      unfold cellRefl0SymPartner
      rw [hZ_eq x U, hZ_eq (cellRefl0 x) (reflLinkConfig0 U),
        hZ_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
      rcases s with w | (p | p)
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_poly w m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_loopPoly p m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_auxLoop p m * hcs_sh
  have hrefl_sc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) F_s.1)
        atTop (𝓝 0) :=
    fun n αs F_s ↦ hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp N_lat a_lat β_sc
      hsp.1 hsp.2.2.2 hIR hs_sc_cont φ_sc hφ_sc_cont θ_sign _ huv.2.1 hdecomp_sc n αs F_s
  refine ⟨hrefl_sc, fun {_iFin} {δ_Z} hδ_Z L_box q_ord C_mon φ_tamed hbr1 hbr2 ↦ ?_⟩
  -- Part 2: Transfer `M_shell` to `(G, L)` via Bridge I + Bridge II, prove `hrefl_G_asymp`,
  -- and combine with `CC5b` (`hdiff_refl_of_bridges_and_quotient_partner_asymp.2`)!
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
  let A_chan : FullChannelIdx4D → ℝ := fun α ↦
    max 1 (|(1 : ℝ)| * C_loc α) * (max 1 r_UV⁻¹) ^ (p_uv α)
  let M_shell_sc : ∀ k_n : ℕ, (Fin k_n → FullChannelIdx4D) → ℝ → ℝ := fun k_n βs δ ↦
    (∏ i : Fin k_n, A_chan (βs i)) * (Nat.factorial k_n : ℝ) ^ 2 *
      (1 + δ ^ (-(∑ i : Fin k_n, (p_uv (βs i) : ℤ)))) + 1
  have hbr := mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII F_sc π_G L.carrier.wilsonPlaq
    N_lat a_lat hsp.1 hIR β_G β_sc hδ_Z L_box q_ord C_mon φ_G φ_tamed φ_sc
    M_shell_sc huv.2.1 hbr1 hbr2 strictMono_id
  have hmean0_G : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (φ_G α m 0) = 0 :=
    (freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b
      hZ_tr_lim hpoly p_uv).1
  have hφ0_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x) :=
    fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1
  have hφ_G_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_G α m x) := by
    intro α m x
    have hφ0_gauge_raw : ∀ (j : ℕ) (z : Site4D (cube4 (N_lat j)))
        (g : Site4D (cube4 (N_lat j)) → G) (U : Link4D (cube4 (N_lat j)) → G),
        φ_0pp j z (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_0pp j z U :=
      fun j z g U ↦ by
        dsimp only [φ_0pp, rescaledCubeField, aff]; rw [plaqCubeCellField_gauge_inv L.carrier]
    have hφ0_loc : ∀ (j : ℕ) (z : Site4D (cube4 (N_lat j)))
        (U V : Link4D (cube4 (N_lat j)) → G),
        (∀ e : Link4D (cube4 (N_lat j)), SiteNear4D (cube4 (N_lat j)) 1 z e.1 → U e = V e) →
        φ_0pp j z U = φ_0pp j z V := fun j z U V hUV ↦ by
      dsimp only [φ_0pp, rescaledCubeField, aff]
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq z U V hUV]
    exact (latticeChannelObs4D_laws L.carrier F_faith.rep N_lat φ_0pp (fun _ ↦ 1)
      hφ0_gauge_raw (fun j ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq))
      hφ0_loc hφ0_cont P_ctr α m).2.2.2 x
  have hinr_G_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), idcSwitchLevel b (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_G (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => b.Z_poly w m
           | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => b.Z_auxLoop p m) *
          centredShiftScale L.carrier.wilsonPlaq 1 (β_G m) (cube4 (N_lat m))
            (fun y W ↦ icnrInrCombo L.carrier F_faith.rep b s m y
              (fun e ↦ MonoidHom.id G (W e))) x U := by
    intro s m _ x U
    have hcs_self : centredShiftScale L.carrier.wilsonPlaq 1 (β_G m) (cube4 (N_lat m))
        (φ_G (Sum.inr s) m) x U = φ_G (Sum.inr s) m x U := by
      unfold centredShiftScale aff fieldMean
      rw [hmean0_G (Sum.inr s) m, sub_zero, one_mul]
    rw [← hcs_self]
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b
    have hZp : P_rl.Z_poly = b.Z_poly := rfl
    have hMp : P_rl.polyMix = b.polyMix := rfl
    have hZl : P_rl.Z_loopPoly = b.Z_loopPoly := rfl
    have hMl : P_rl.loopPolyMix = b.loopPolyMix := rfl
    have hZa : P_rl.Z_auxLoop = b.Z_auxLoop := rfl
    have hMa : P_rl.auxLoopMix = b.auxLoopMix := rfl
    have hobs_eq : φ_G (Sum.inr s) m =
        fun y W ↦
          (match s with
           | Sum.inl w => b.Z_poly w m
           | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => b.Z_auxLoop p m) *
          (icnrInrCombo L.carrier F_faith.rep b s m y W -
            (match s with
             | Sum.inl w => base_rl.c_poly w m
             | Sum.inr (Sum.inl p) => base_rl.c_loopPoly p m
             | Sum.inr (Sum.inr p) => base_rl.c_auxLoop p m)) := by
      funext y W
      dsimp only [φ_G, P_ctr, base_rl, freeBaseRenorm4D]
      rw [hrl.1]
      rcases s with w | (p | p)
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]
    rw [hobs_eq, centredShiftScale_affine_acft L.carrier.continuous_wilsonPlaq 1 (β_G m) _ _
      (icnrInrCombo L.carrier F_faith.rep b s m)
      (continuous_icnrInrCombo_zero_acft L.carrier F_faith.rep N_lat b s m), one_mul]
    rfl
  have hcurv_G_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      idcSwitchLevel b (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
        φ_G (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale L.carrier.wilsonPlaq 1 (β_G m) (cube4 (N_lat m))
              (fun z V ↦ latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z
                (fun e ↦ MonoidHom.id G (V e))) y W := by
    intro i j k l m _ y W
    have hcs_self : centredShiftScale L.carrier.wilsonPlaq 1 (β_G m) (cube4 (N_lat m))
        (φ_G (Sum.inl (.curvQuad i j k l)) m) y W =
        φ_G (Sum.inl (.curvQuad i j k l)) m y W := by
      unfold centredShiftScale aff fieldMean
      rw [hmean0_G (Sum.inl (.curvQuad i j k l)) m, sub_zero, one_mul]
    rw [← hcs_self]
    let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℝ := fun q ↦
      (if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
        riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
    have hobs_eq : φ_G (Sum.inl (.curvQuad i j k l)) m =
        fun z V ↦ (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            w_q q * latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) -
          base_rl.c_curvQuad_sub i j k l m := by
      funext z V
      dsimp only [φ_G, P_ctr, base_rl, freeBaseRenorm4D]
      rw [hrl.1]
      simp only [latticeChannelObs4D]
      change riemSymCurvZ b.Z_curvQuad i j k l m *
          latticeCurvQuadRaw L.carrier.rep i j k l z V +
        (∑ a, ∑ b', ∑ c, ∑ d',
          riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
            latticeCurvQuadRaw L.carrier.rep a b' c d' z V) +
        0 * φ_0pp m z V - base_rl.c_curvQuad_sub i j k l m = _
      rw [zero_mul, add_zero]
      congr 1
      dsimp only [w_q]
      simp_rw [add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (i, j, k, l)]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1; simp only [Fintype.sum_prod_type]
    rw [hobs_eq, centredShiftScale_finsetSum_acft L.carrier.continuous_wilsonPlaq 1 (β_G m) _
      Finset.univ _ _
      (fun q _ ↦ continuous_latticeCurvQuadRaw_zero_acft L.carrier F_faith.rep
        (N_lat m) q.1 q.2.1 q.2.2.1 q.2.2.2), one_mul]
    rfl
  have hex18_G := (hypercube18_cellRefl0SymPartner_eq_self_exact L.carrier F_faith.rep N_lat
    φ_0pp (fun j x U ↦ by
      dsimp only [φ_0pp]
      unfold rescaledCubeField aff
      rw [plaqCubeCellField_cellRefl0 L.carrier.wilsonPlaq L.carrier.wilsonPlaq_conj
        L.carrier.wilsonPlaq_inv x U]) P_ctr)
  have hdecomp_G : ∀ α : FullChannelIdx4D,
      ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
        (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
        (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
        (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
        (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
            cellRefl0SymPartner (θ_sign α) (φ_G α m) x U - φ_G α m x U =
              (∑ r : Fin k_sh,
                c_sh r m * (φ_G (γ_sh r) m (x + idxSite (cube4 (N_lat m)) (v_sh r)) U -
                  φ_G (γ_sh r) m x U)) +
              (∑ r : Fin k_dm, c_dm r m * φ_G (γ_dm r) m x U) := by
    intro α
    rcases α with t | s
    · by_cases ht18 : IsPrimary18Tag4D t
      · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
          fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        cases t with
        | scalar0pp =>
            have hθ : θ_sign (Sum.inl .scalar0pp) =
                mcTagThetaSign4D HypercubeCurv18Tag4D.scalar0pp.toCurvatureTag :=
              (hpkg.1 .scalar0pp).trans
                (by simp [tagThetaSign4D, mcTagThetaSign4D, HypercubeCurv18Tag4D.toCurvatureTag])
            rw [hθ]
            exact sub_eq_zero.mpr (hex18_G.2.2.1 .scalar0pp m x U)
        | pseudoscalar0mp =>
            have hθ : θ_sign (Sum.inl .pseudoscalar0mp) =
                mcTagThetaSign4D HypercubeCurv18Tag4D.pseudoscalar0mp.toCurvatureTag :=
              (hpkg.1 .pseudoscalar0mp).trans
                (by simp [tagThetaSign4D, mcTagThetaSign4D, HypercubeCurv18Tag4D.toCurvatureTag])
            rw [hθ]
            exact sub_eq_zero.mpr (hex18_G.2.2.1 .pseudoscalar0mp m x U)
        | stress2pp μ ν =>
            have hθ : θ_sign (Sum.inl (.stress2pp μ ν)) =
                mcTagThetaSign4D (HypercubeCurv18Tag4D.stress2pp μ ν).toCurvatureTag := by
              refine (hpkg.1 (.stress2pp μ ν)).trans ?_
              by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;>
                simp [tagThetaSign4D, mcTagThetaSign4D, HypercubeCurv18Tag4D.toCurvatureTag, hμ, hν]
            rw [hθ]
            exact sub_eq_zero.mpr (hex18_G.2.2.1 (.stress2pp μ ν) m x U)
        | curvQuad _ _ _ _ => exact False.elim ht18
      · cases t with
        | scalar0pp => exact absurd trivial ht18
        | pseudoscalar0mp => exact absurd trivial ht18
        | stress2pp μ ν => exact absurd trivial ht18
        | curvQuad i j k l =>
            exact curvQuad_pullback_slot_decomp_acft L.carrier F_faith.rep (MonoidHom.id G)
              continuous_id M₁ K a_lat β_G hsp.1 hsp.2.2.2 L.carrier.continuous_wilsonPlaq
              L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv b p_uv higherEmbed hwired
              θ_sign hpkg.1 φ_G (idcSwitchLevel b) hinr_G_eq hcurv_G_eq i j k l
    · obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
      refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s),
        (fun _ ↦ v_inr s), 0, Fin.elim0, Fin.elim0,
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
        (fun r ↦ r.elim0), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel b (Sum.inr s)),
        hvinr s] with m hm_sw hm_refl x U
      have hZ_eq := hinr_G_eq s m hm_sw
      have hcs_sh := centredShiftScale_shift_cellRefl0 L.carrier.wilsonPlaq_conj
        L.carrier.wilsonPlaq_inv 1 (β_G m) (θ_sign (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
        (idxSite (cube4 (N_lat m)) (v_inr s))
        (icnrInrCombo L.carrier F_faith.rep b s m)
        (icnrInrCombo_shift_acft L.carrier F_faith.rep b s m) hm_refl x U
      simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      unfold cellRefl0SymPartner
      rw [hZ_eq x U, hZ_eq (cellRefl0 x) (reflLinkConfig0 U),
        hZ_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
      rcases s with w | (p | p)
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_poly w m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_loopPoly p m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_auxLoop p m * hcs_sh
  have hrefl_G : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) m)) F_s.1 -
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) F_s.1)
        atTop (𝓝 0) :=
    fun n αs F_s ↦ hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp N_lat a_lat β_G
      hsp.1 hsp.2.2.2 hIR L.carrier.continuous_wilsonPlaq φ_G hφ_G_cont θ_sign
      (fun k_n βs δ ↦ max 0 (M_shell_sc k_n βs δ) + 1) hbr.2.1 hdecomp_G n αs F_s
  refine ⟨hrefl_G, (hdiff_refl_of_bridges_and_quotient_partner_asymp F_sc π_G L F_faith hℓ K
    hK_top β_cross δβ β_sc base_rl).2 (fun m ↦ m) hkin.2.1 hγ_lf hM_mgf hr_uv L_weib p_uv
    (fun _ ↦ 1) c_weib B_raw hc_weib_nn hkin.2.2.2.2.2.2.2.1 hkin.2.2.2.2.2.2.2.2.1 ψ_sc
    hkin.2.2.1 hkin.2.2.2.2.2.1 hkin.2.2.2.2.2.2.2.2.2 hkin.2.2.2.2.2.2.1 hcollar13
    hδ_Z L_box q_ord C_mon φ_tamed hbr1 hbr2 θ_sign hrefl_sc hrefl_G⟩

/-! ## Section 2. Central-Cover Free-Base-Tower Class Reductions -/

/-- **`ACFT2a` (`centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`).**
    Lifts Root 846 (`FBTC2a`) from `[SimplyConnectedSpace G]` + character matching to **every**
    compact connected simple Lie group `(G, L)` and **every** central cover `π_G : G_sc →* G`
    (`Continuous π_G`, `[Fintype π_G.ker]`): for **every** base tower `b : CurvatureRenormTower4D`,
    **every** `z_tr ≠ 0`, **every** `p_uv`, and **every** Kronecker tensor-rank bijection
    `higherEquiv` satisfying `HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`,
    and `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)`, **discharges `38` of the `54` conjuncts** of
    `Layer3BCentralCoverClusterFreeHyp` (including both `hrefl_sc_asymp` and `hdiff_refl`) from
    the `13` dynamical clauses plus the `3` bridge clauses (`0 < δ_Z`, `hbridge1_loc`, `hbridge2`)
    with **zero character-matching premise**. -/
theorem centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker] (hπG_cont : Continuous π_G)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv higherEquiv.toEmbedding)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (δ_Z : ℝ) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem16 :
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEquiv.toEmbedding
      let SectorIdx := KroneckerSectorIdx Higher
      let secDim := kroneckerSecDim higherRank
      let basisChan := kroneckerBasisEmbed higherEquiv.toEmbedding
      let D_so4 := kroneckerD_so4 higherRank
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      0 < δ_Z ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m + |C_mon n| * (twoLoopSpacing ℓ_conf M₁ m) ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                    (δ_Z / 2))))) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (basisChan (us i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (basisChan (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (basisChan ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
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
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              ch (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • ch (embedTag4D .scalar0pp) f +
                  c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • ch (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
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
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BCentralCoverClusterFreeHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨_h1, h2, h3, h4, h5, _h10, _h11, _h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  have hkin := covPullbackRawField_kinematic_and_refl0 L F_faith π_G hπG_cont hℓ hz_ne
    M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  rcases hrem16 with ⟨h6, h7, h8, h9, h13, hδ_Z, hbr1, hbr2,
    h39, h40, h41, h42, h43, h44, h45, h46⟩
  have hrefl_both := hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges F_sc π_G
    hπG_cont L F_faith hℓ hz_ne h6 h7 h8 M₁ β_cross δβ β_sc K hK_top b hZ_tr hpoly
    L_weib p_uv c_weib h9 higherEquiv.toEmbedding hwired h13
  have hrefl_sc := hrefl_both.1
  have hdiff_refl := (hrefl_both.2 hδ_Z L_box q_ord C_mon φ_tamed hbr1 hbr2).2
  exact ⟨freeBaseRenorm4D L F_faith M₁ β_cross δβ K b, z_tr, id, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, fun _ ↦ 1, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv,
    δ_Z, L_box, q_ord, C_mon, φ_tamed,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h2, h3, h4, h5, hkin.2.1, h6, h7, h8, h9,
    hkin.2.2.2.2.2.2.2.1, hkin.2.2.2.2.2.2.2.2.1,
    hkin.2.2.1, hkin.2.2.2.1, hkin.2.2.2.2.2.1, hkin.2.2.2.2.2.2.2.2.2,
    hkin.2.2.2.2.2.2.1, h13, hδ_Z, hbr1, hbr2, h14, h15, hdiff_refl, hrefl_sc,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43, h44, h45, h46⟩

/-- **`ACFT2b` (`centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses`).**
    Rank-zero specialization of `ACFT2a` (`FullSectorIdx4D`, `fullSecDim4D`, `fullBasisChan4D`,
    `D_so4 = 1` on non-tag channels), leaving `b : CurvatureRenormTower4D`, `z_tr ≠ 0`, and
    `p_uv : FullChannelIdx4D → ℕ` completely free across all `20` compact simple Lie families. -/
theorem centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker] (hπG_cont : Continuous π_G)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv nonTagBijectiveEmbed)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (δ_Z : ℝ) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem16 :
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      0 < δ_Z ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m + |C_mon n| * (twoLoopSpacing ℓ_conf M₁ m) ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                    (δ_Z / 2))))) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (ψ_sc (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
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
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              ch (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • ch (embedTag4D .scalar0pp) f +
                  c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • ch (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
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
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BCentralCoverClusterFreeHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv F_sc π_G hπG_cont L F_faith
    hℓ hz_ne M₁ β_cross δβ β_sc K hK_top ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv
    nonTagRankZero nonTagRankZeroEquiv hwired γ_lf M_mgf r_UV L_weib c_weib
    δ_Z L_box q_ord C_mon φ_tamed R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base
    E_ope opeBasis offScalarIdentityC wilsonC logPower ampBound C_ope hrem16

/-- **`ACFT2c` (`trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B`).**
    At `π_G = MonoidHom.id G` (which includes `Spin4kGroup k` where `F_sc =
    spin4kDiracFaithfulCarrier k hk` has `F_sc.wilsonPlaq ≠ L.carrier.wilsonPlaq`), `hbridge1_loc`
    vanishes identically (`ε_loc₁ = 0`, `C_mon = 0`) with **zero open hypotheses**, reducing
    `Layer3BCentralCoverClusterFreeHyp` at `MonoidHom.id G` to `13 + 1 = 14` clauses (`13`
    dynamical clauses + `1` representation-change `hbridge2` clause) with **zero character-matching
    premise**. -/
theorem trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv nonTagBijectiveEmbed)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ) :
    let _iFin : Fintype (MonoidHom.id G).ker := (monoidHom_id_ker_finite G).fintype
    let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let φ_G_obs : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (m : ℕ) (y : SpacetimeN n),
      |latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ φ_G_obs (αs i) m) y -
        latticeMixedSiteCorr
          (@sheetTamedCoverPlaq G G _ _ _ d_sc F_sc (MonoidHom.id G) _iFin
            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (freeAlphaSchedule 1 (twoLoopSpacing ℓ_conf M₁) 0 m))
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ φ_G_obs (αs i) m) y| = 0) ∧
    ((0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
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
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_G_obs (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (ψ_sc (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update (fun j ↦ φ_G_obs (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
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
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              ch (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • ch (embedTag4D .scalar0pp) f +
                  c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • ch (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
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
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) →
      @Layer3BCentralCoverClusterFreeHyp G G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc d_F
        F_sc (MonoidHom.id G) _iFin L F_faith ℓ_conf M₁ _ β_cross δβ β_sc K ν₀ C₀ hC₀ S
        hlaws ho4 hreal) := by
  intro _iFin base_renorm P_ctr φ_G_obs ψ_sc θ_sign
  have hbr1_eq0 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (m : ℕ) (y : SpacetimeN n),
      |latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ φ_G_obs (αs i) m) y -
        latticeMixedSiteCorr
          (@sheetTamedCoverPlaq G G _ _ _ d_sc F_sc (MonoidHom.id G) _iFin
            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (freeAlphaSchedule 1 (twoLoopSpacing ℓ_conf M₁) 0 m))
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ φ_G_obs (αs i) m) y| = 0 := by
    intro n αs m y
    rw [sheetTamedCoverPlaq_monoidHom_id, sub_self, abs_zero]
  refine ⟨hbr1_eq0, fun h14 ↦ ?_⟩
  rcases h14 with ⟨h6, h7, h8, h9, h13, hbr2, h39, h40, h41, h42, h43, h44, h45, h46⟩
  refine centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses (iFinKerG := _iFin)
    F_sc (MonoidHom.id G) continuous_id L F_faith hℓ hz_ne M₁ β_cross δβ β_sc K hK_top
    ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv hwired γ_lf M_mgf r_UV L_weib c_weib
    1 0 (fun _ ↦ 0) (fun _ ↦ 0) φ_G_obs R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st
    q_norm r_base E_ope opeBasis offScalarIdentityC wilsonC logPower ampBound C_ope ?_
  refine ⟨h6, h7, h8, h9, h13, one_pos, ?_, ?_, h39, h40, h41, h42, h43, h44, h45, h46⟩
  · intro n αs δ _hδ
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
    rw [hbr1_eq0 n αs m y]
    simp
  · intro n αs δ hδ
    obtain ⟨ε₂, hε₂0, hev⟩ := hbr2 n αs hδ
    refine ⟨ε₂, hε₂0, hev.mono fun m hm y hy1 hy2 ↦ ?_⟩
    rw [sheetTamedCoverPlaq_monoidHom_id]
    exact hm y hy1 hy2

/-- **`ACFT2d` (`CentralCoverFreeTowerLayer3BAtLatticeLimitHyp`).**
    Free-Base-Tower Class reduction of `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp` under the
    exact same `14` lattice-limit premises across all `20` compact connected simple Lie families,
    leaving `b : CurvatureRenormTower4D`, `z_tr ≠ 0`, and `p_uv` completely free (admitting
    `tunedHypercubicReflWiredTower4D` and `meanSubtractedTunedTower4D`) with **zero
    character-matching premise**. -/
def CentralCoverFreeTowerLayer3BAtLatticeLimitHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (Δβ_1loop : ℝ) : Prop :=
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
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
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
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (b : CurvatureRenormTower4D) (z_tr : ℝ) (p_uv : FullChannelIdx4D → ℕ)
      (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
      (δ_Z : ℝ) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
      (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
      (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
      (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
      (q_norm : ℕ) (r_base : ℝ)
      (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ_G K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ_G) base_renorm
      let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      z_tr ≠ 0 ∧
      Tendsto b.Z_trace_mix atTop (𝓝 z_tr) ∧
      HasPolyBoundedRenormMultipliers4D
        (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b ∧
      IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
        (twoLoopSpacing ℓ_conf M₁) b p_uv nonTagBijectiveEmbed ∧
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      0 < δ_Z ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ_G j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m + |C_mon n| * (twoLoopSpacing ℓ_conf M₁ m) ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                    (δ_Z / 2))))) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (ψ_sc (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ_G r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ_G r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ_G K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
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
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              ch (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • ch (embedTag4D .scalar0pp) f +
                  c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • ch (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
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
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-- **`ACFT2e` (`centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass`).**
    Welds `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` directly into
    `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp` across all `20` compact simple Lie families
    with **zero character-matching premise**. -/
theorem centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker] (hπG_cont : Continuous π_G)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (Δβ_1loop : ℝ)
    (hfb : CentralCoverFreeTowerLayer3BAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Layer3BCentralCoverClusterFreeAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨b, z_tr, p_uv, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    δ_Z, L_box, q_ord, C_mon, φ_tamed,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hwired,
    h6, h7, h8, h9, h13, hδ_Z, hbr1, hbr2, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
    hfb (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  exact centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses F_sc π_G hπG_cont L F_faith
    hℓ hz_ne M₁ β_cross δβ_G β_sc K hK_top ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv hwired
    γ_lf M_mgf r_UV L_weib c_weib δ_Z L_box q_ord C_mon φ_tamed
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base
    E_ope opeBasis offScalarIdentityC wilsonC logPower ampBound C_ope
    ⟨h6, h7, h8, h9, h13, hδ_Z, hbr1, hbr2, h39, h40, h41, h42, h43, h44, h45, h46⟩

/-! ## Section 3. All-20-Family Wall-3A and Free-Base-Tower Layer-3B Master Welds -/

/-- Canonical `SUNGroup 2` faithful fundamental gauge carrier (`d_sc = 2`). -/
abbrev su2FaithfulCarrier : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

/-- **`ACFT3a` (`su2_so3_and_spin8_wall3A_ratios_and_slope`).**
    Concrete Wall-3A coupling, amplitude, Hasenfratz shift, and single-site rescaled variance-floor
    exponent checks matching C PoC `micro/poc2_all20_wall3a_central_quotients.c`:
    1. `SU(2) → SO(3)`: `killingCouplingRatio = 4`, `killingAmplitudeRatio = 32 / 3`,
       `hasenfratzOneLoopShift = -5 / 8`, and `44 / π^2 < 8` (`4.458132 < 8`, explaining why
       `COGS2`/`COGS3` carry zero single-site `M_L2_1`/`M_spec` clauses);
    2. `Spin(8) → SemiSpin(8)`: `killingCouplingRatio = 1 / 2`, `killingAmplitudeRatio = 1 / 2`,
       and `Nat.card (semiSpin4kCover 2).ker = 2`. -/
theorem su2_so3_and_spin8_wall3A_ratios_and_slope :
    killingCouplingRatio su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup = 4 ∧
    killingAmplitudeRatio su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    hasenfratzOneLoopShift su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    (44 : ℝ) / Real.pi ^ 2 < 8 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    Nat.card (semiSpin4kCover 2).ker = 2 := by
  have h23 := su2_so3_su3_e6Ad_separatedShell_and_actionDiffVar_checks.1
  have hsp8 := spin8_semiSpin8_sheetTamed_and_separatedShell_weld
  have hslope : (44 : ℝ) / Real.pi ^ 2 < 8 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨h23.1, h23.2.1, h23.2.2.1, hslope, hsp8.2.1, hsp8.2.2.1, hsp8.2.2.2.2.1⟩

/-- **`ACFT3b` (`centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas`).**
    Welds `SeparatedShellCollarBridgeIIHyp ∨ CombesThomasGoodEventCollarHyp` (`COGS3`, zero
    `plaqQuarticDefectVar`, zero `M_L2_1`/`M_L2`/`M_spec`, unconditional `t ∈ [0, 1]` Peierls
    bad-tail), cover-only cold boxes `hcold_sc` on `(G_sc, F_sc.wilsonPlaq)` (never on a
    centre-blind quotient carrier), UV-window `CoverSpanningCutSetLayer2AHyp` (`1 ≤ R` and
    `R * a_m ≤ δ_uv / 16`), and `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` directly into
    `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`, and
    `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (h3A : SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf ∨
      CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hfb3B : CentralCoverFreeTowerLayer3BAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hcf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
      (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) :=
    centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass
      (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G hπG_cont L hℓ
      (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) hfb3B
  rcases h3A with hsep | hct
  · exact centralCover_clusterFree_clayComplete4D_of_separatedShellCollar L_sc F_sc L π_G π
      hπG_cont hπG_surj hπG_cent hπG_haar hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat
      hfaith_G hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hsep hcf
  · exact centralCover_clusterFree_clayComplete4D_of_combesThomasGoodEventCollar L_sc F_sc L π_G π
      hπG_cont hπG_surj hπG_cent hπG_haar hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat
      hfaith_G hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hct hcf

/-- **`ACFT3c` (`all20_wall3A_and_freeTowerLayer3B_master_weld`).**
    Complete `9 + 1 + 10 = 20` Wall-3A + Free-Base-Tower Layer-3B synthesis across every
    constructor `F : CompactSimpleGaugeFamily`, asking `hcold_sc` exclusively on faithful
    simply-connected covers `(G_sc, F_sc)` across all `20` families:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`)**:
       Unconditional (`0` open Wall-3A premises) `hlayer3A_transfer` at `Δβ_1loop = 0` (`r_K = 1`,
       `ρ = 1`) and direct weld with `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` at
       `MonoidHom.id G_F`;
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`)**:
       `r_K = 1 / 2`, sheet-tamed `SeparatedShellSpin4kCollarHyp k hk ℓ_conf` transfer along
       `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k` (`r_UV = ∞`), and direct weld
       with `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` at `MonoidHom.id (Spin4kGroup k)`
       asking cold boxes exclusively on faithful Dirac `spin4kDiracFaithfulCarrier k hk` with
       **zero character-matching premise**;
    3. **All `10` non-simply-connected central-quotient families (`2 ≤ F.pi1Order`)**:
       `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, unconditional
       `(cogsNearRadius m)^6 * √(ε_diffVar m) → 0`, and direct weld of
       `SeparatedShellCollarBridgeIIHyp ∨ CombesThomasGoodEventCollarHyp` + cover-only `hcold_sc`
       on `(G_sc, F_sc)` + `CoverSpanningCutSetLayer2AHyp` +
       `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` into `GroundedYangMills4D G_F L_F` and
       `ClayCompleteYangMills4D G_F L_F`. -/
theorem all20_wall3A_and_freeTowerLayer3B_master_weld (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        identityHasenfratzShift (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 ∧
        (∀ [SimplyConnectedSpace G_F] {ℓ_conf : ℝ}, 0 < ℓ_conf →
          ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
            2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) ≤ β_sc₀ →
            ∀ {δβ_sc : ℕ → ℝ},
            (∀ m : ℕ,
              -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) ≤
                δβ_sc m) →
            Tendsto δβ_sc atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D G_F
                (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
                (faithfulTwoLoopBetaSchedule
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) β_sc₀ δβ_sc m)
                (dyadicConfBase M₀ m) ≤ 1 / 80) →
            (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
              ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
                2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) ≤
                  β_sc₁ →
                (∀ m : ℕ,
                  -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) ≤
                    δβ_sc₁ m) →
                Tendsto δβ_sc₁ atTop (𝓝 0) →
                (∀ m : ℕ,
                  swapDefect4D G_F
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
                    (faithfulTwoLoopBetaSchedule
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) β_sc₁ δβ_sc₁ m)
                    (dyadicConfBase M₁ m) ≤ 1 / 80) →
                CoverSpanningCutSetLayer2AHyp L_F
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) ℓ_conf M₁ K
                  (faithfulTwoLoopBetaSchedule
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) β_sc₁ δβ_sc₁)) →
            CentralCoverFreeTowerLayer3BAtLatticeLimitHyp
              (iFinKerG := (monoidHom_id_ker_finite G_F).fintype)
              L_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith)
              (MonoidHom.id G_F) L_F ℓ_conf 0 →
            Nonempty (GroundedYangMills4D G_F L_F) ∧
            Nonempty (ClayCompleteYangMills4D G_F L_F))) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), F = .spinDeven k hk ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
      (∀ [SimplyConnectedSpace (Spin4kGroup k)] {ℓ_conf : ℝ}, 0 < ℓ_conf →
        ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
          2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier k hk) ≤ β_sc₀ →
          ∀ {δβ_sc : ℕ → ℝ},
          (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier k hk) ≤ δβ_sc m) →
          Tendsto δβ_sc atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier k hk) β_sc₀ δβ_sc m)
              (dyadicConfBase M₀ m) ≤ 1 / 80) →
          (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
            ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
              2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier k hk) ≤ β_sc₁ →
              (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier k hk) ≤ δβ_sc₁ m) →
              Tendsto δβ_sc₁ atTop (𝓝 0) →
              (∀ m : ℕ,
                swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (faithfulTwoLoopBetaSchedule
                    (spin4kDiracFaithfulCarrier k hk) β_sc₁ δβ_sc₁ m)
                  (dyadicConfBase M₁ m) ≤ 1 / 80) →
              CoverSpanningCutSetLayer2AHyp (spin4kIsCompactConnectedSimpleLieGroup k hk)
                (spin4kDiracFaithfulCarrier k hk) ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule
                  (spin4kDiracFaithfulCarrier k hk) β_sc₁ δβ_sc₁)) →
          SeparatedShellSpin4kCollarHyp k hk ℓ_conf →
          CentralCoverFreeTowerLayer3BAtLatticeLimitHyp
            (iFinKerG := (identityKerFin (Spin4kGroup k)).fintype)
            (spin4kIsCompactConnectedSimpleLieGroup k hk)
            (spin4kDiracFaithfulCarrier k hk)
            (MonoidHom.id (Spin4kGroup k))
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ℓ_conf
            (identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk)) →
          Nonempty (GroundedYangMills4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk)) ∧
          Nonempty (ClayCompleteYangMills4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk)))) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
        (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
        (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G) (_hπG_surj : Function.Surjective π_G)
        (_hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
        (_hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G_F)
        (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite)
        (hπ_fin : (π.ker : Set G_sc).Finite)
        (_hcompat : ∀ u : G_sc, π u = carrierOnto L_F (π_G u)),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        Function.Injective L_F.carrier.rep.ρ ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (_K : ℕ → ℕ),
              ∃ ε_diffVar : ℕ → ℝ,
                (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
                Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 * Real.sqrt (ε_diffVar m))
                  atTop (𝓝 0)) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
            2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
            ∀ {δβ_sc : ℕ → ℝ},
            (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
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
            (SeparatedShellCollarBridgeIIHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj
                hπG_fin hπ_fin ℓ_conf ∨
              CombesThomasGoodEventCollarHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj
                hπG_fin hπ_fin ℓ_conf) →
            CentralCoverFreeTowerLayer3BAtLatticeLimitHyp (iFinKerG := hπG_fin.fintype)
              L_sc F_sc π_G L_F ℓ_conf
              (hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin) →
            Nonempty (GroundedYangMills4D G_F L_F) ∧
            Nonempty (ClayCompleteYangMills4D G_F L_F))) := by
  rcases all20_separatedShell_and_combesThomas_layer3A_master_weld F with
    ⟨hcyc, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, hfaith, hq, hrK, hamp, hsh, htr⟩ |
    ⟨k, hk, rfl, hrK, _⟩ |
    ⟨hquot, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπG_surj, hπG_cent, hπG_haar, hπ_cont, hπ_surj,
      hπG_fin, hπ_fin, hcompat, hq, hnot_sc, hfaith_F, hex_z, hdv, _, _⟩
  · refine Or.inl ⟨hcyc, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, hfaith,
      hq, hrK, hamp, hsh, ?_⟩
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    intro _iSC _ℓ_conf hℓ _M₀ _iM₀ _β_sc₀ hβ_sc₀ _δβ_sc hδ_lo hδ_zero hcold h2A hfb3B
    have hw := spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
      L_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F (MonoidHom.id G_F)
      (monoidHom_id_ker_finite G_F) hℓ hβ_sc₀ hδ_lo hδ_zero hcold h2A 0
      (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo' hδ_zero' K hK_top hcold_m ↦
        htr _ hβc hδ_lo' hδ_zero' K hK_top hcold_m)
      (centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass
        (iFinKerG := (monoidHom_id_ker_finite G_F).fintype)
        L_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) (MonoidHom.id G_F) continuous_id
        L_F hℓ 0 hfb3B)
    exact ⟨hw.1, hw.2.1⟩
  · refine Or.inr (Or.inl ⟨k, hk, rfl, hrK, ?_⟩)
    intro _iSC _ℓ_conf hℓ _M₀ _iM₀ _β_sc₀ hβ_sc₀ _δβ_sc hδ_lo hδ_zero hcold h2A hsep hfb3B
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
    let F_dir := spin4kDiracFaithfulCarrier k hk
    have hw := spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
      L_sp F_dir L_sp (MonoidHom.id (Spin4kGroup k)) (identityKerFin (Spin4kGroup k))
      hℓ hβ_sc₀ hδ_lo hδ_zero hcold h2A (identityHasenfratzShift F_dir L_sp)
      (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo' hδ_zero' K hK_top hcold_m ↦
        (hlayer3A_transfer_of_separatedShellSpin4k k hk hℓ hsep).2
          hβc hδ_lo' hδ_zero' K hK_top hcold_m)
      (centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass
        (iFinKerG := (identityKerFin (Spin4kGroup k)).fintype)
        L_sp F_dir (MonoidHom.id (Spin4kGroup k)) continuous_id L_sp hℓ
        (identityHasenfratzShift F_dir L_sp) hfb3B)
    exact ⟨hw.1, hw.2.1⟩
  · refine Or.inr (Or.inr ⟨hquot, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπG_surj, hπG_cent, hπG_haar, hπ_cont, hπ_surj,
      hπG_fin, hπ_fin, hcompat, hq, hnot_sc, hfaith_F, hex_z, hdv, ?_⟩)
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
    let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
    intro _ℓ_conf hℓ _M₀ _iM₀ _β_sc₀ hβ_sc₀ _δβ_sc hδ_lo hδ_zero hcold h2A h3A hfb3B
    have hw := centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas
      L_sc F_sc L_F π_G π hπG_cont hπG_surj hπG_cent hπG_haar hπ_cont hπ_surj
      hπG_fin hπ_fin hcompat hfaith_F hℓ hβ_sc₀ hδ_lo hδ_zero hcold h2A h3A hfb3B
    exact ⟨hw.1, hw.2.1⟩

end

end Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
