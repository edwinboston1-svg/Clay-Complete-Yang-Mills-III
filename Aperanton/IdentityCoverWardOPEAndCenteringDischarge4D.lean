/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverClusterDischarge4D
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
import Aperanton.DisjointAnnulusJointWeibullMGF4D
import Aperanton.SpanningCutSetMomentCouplingRadii4D
import Aperanton.OffDiagZeroContactSchwingerDyson4D
import Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-!
# Identity-Cover Curvature Tower Centering, `p_uv` Origin Weibull MGF, Local-Prefactor
# Schwinger–Dyson Ward Reduction, and Zero-Spectator Wilson OPE Discharge
# (`Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D`, `WC1`–`WC5`)

Systematically discharges and reduces the Wall-3B.1 conjuncts (`#1–#13`, `#40`, `#44–#46`) of
`Layer3BIdentityCoverClusterFreeHyp` (`Aperanton.IdentityCoverClusterDischarge4D`) with zero
overlap against Wall-3B.2 (`#14–#39`, `#41–#43`):

* **`WC1` (Group 1 — Riemann-Symmetrized & Loop-Centered Tower + Compact-Space Sup-Norm):**
  - `riemSymCurvZ`, `riemSymCurvMix`, `riemSymRenormTower4D`, `riemLoopCenteredRenormTower4D`,
    and `riemLoopCenteredRenormTower4D_laws`: builds a `CurvatureRenormTower4D` that is a
    definitional fixpoint of `mcMixCenteredRenormTower4D` (`rfl`), satisfies the three Riemann
    index symmetries of `Z_curvQuad` (`#4`) and `curvQuadMix` (`#5`) unconditionally, achieves
    exact finite-torus `ymExpect4D = 0` (`#1`) across ALL `FullChannelIdx4D` (all `274` primary
    tags, all `DisplacedPlaqMonomial4D`, and all `ClosedLoopPoly4D`), and agrees pointwise with
    `mcMixCenteredRenormTower4D ... base` whenever `base` was already centered and symmetric.
  - `siteZeroSupNorm` & `siteZeroSupNorm_laws`: canonical compact-space sup-norm eliminating the
    existential datum `B_raw` and discharging `#10 hB_nn` (`0 ≤ B_raw`) and `#12 hψ_bdd`
    (`|ψ_sc 0 U| ≤ B_raw`) unconditionally.
  - `idcRawField_scalar0pp_subExp_unconditional`: proves `#11 hB_sub` at `embedTag4D .scalar0pp`
    unconditionally with zero open hypotheses on `(G, L)`.
* **`WC2` (Group 2 — `p_uv`-Generalized Origin-to-`n`-Point Joint Weibull MGF & Scalar Bridge):**
  - `dajw_puv_joint_weibull_mgf_of_collarUniform_origin` &
    `idc_joint_weibull_mgf_of_collarUniform_origin`: upgrades `DAJW3b` from `fullChanDim4D` to
    arbitrary `p_uv : FullChannelIdx4D → ℕ` (Round R9) and plugs in `idcRawField_laws` +
    `tendsto_natCast_mul_twoLoopSpacing` to reduce `n`-point `#13 hweib_joint` to single-origin
    `(2 * R_m + 1)`-ball collar-uniform Weibull MGF.
  - `idc_scalar0pp_unconditional_annulus_mgf_coupling_radii`: connects
    `SpanningCutSetMomentCouplingRadii4D.bareWilson_annulus_expMoment_le` to `idcRawField` at
    `embedTag4D .scalar0pp` (`p_uv = 4`), proving `E[exp Y_0] ≤ 12` unconditionally on `Set.univ`
    at all coupling-controlled radii `4 A_G (1 + log β_m) R^4 ≤ c_R c_weib d β_m`.
* **`WC3` (Group 3A — Unconditional `m_ord = 0` Ward Vanishing & Local-Prefactor SD Reduction):**
  - `ymExpect4D_localPrefactor_linkDisjoint_schwingerDyson_zero` &
    `offDiag_mixedSiteCorr_localPrefactorSD_eq_zero`: extends `OZSD1`–`OZSD3` from `K ≡ 1` to
    arbitrary continuous local prefactors `K` (Caracciolo–Menotti–Pelissetto $F_{\mu\nu} D_\rho
    F_{\rho\mu}$) and proves `OZSD3`'s open premise `hzero_offDiag` unconditionally on `ymExpect4D`.
  - `idc_hward_m0_zero_and_localSD_reduction`: proves `#40 hward_G` unconditionally at `m_ord = 0`
    (`= 0` at every level `m`) and reduces `m_ord ≥ 1` modulo any local-prefactor Schwinger–Dyson
    equation-of-motion operator `E_sd`.
* **`WC4` (Group 3B — R7/R9/R10 Zero-Spectator Wilson OPE Without `hM_spec` or `C_ope`):**
  - `ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod` &
    `idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect`: upgrades `MCBO3` to arbitrary `p_uv`
    (Round R9), sub-exponential `B_raw` (Round R7), and `OPERemainderExponent4D` (Round R10), and
    eliminates BOTH `hM_spec` and the datum `C_ope` completely by conditioning the `n` spectators
    onto disjoint annuli around `δ_eff = min (δ_spec / 8) r_UV` separated from `r_pair + 2`,
    reducing `(n + 2)`-point `#46 hsite_ope_sc` strictly to `0`-spectator `hball_ope`.
* **`WC5` (`Layer3BIdentityCoverWardOPEReducedHyp`, `clusterFree_of_wardOPEReduced`,
  `spanningCutSet_clayComplete4D_of_simplyConnected_wardOPEReduced`):**
  Complete Wall-3B.1 reduced bundle eliminating `7` conjuncts (`#1`, `#4`, `#5`, `#7`, `#9`,
  `#10`, `#12`) and `2` multi-argument data (`B_raw`, `C_ope`) outright while reducing `#11`,
  `#13`, `#40`, and `#46` to their minimal local forms, welded directly into `IC-C4`.

## What this file does not prove

Classical DLR/Markov ball conditioning, Haar left-invariance integration by parts (Schwinger 1951,
Dyson 1949, Caracciolo–Menotti–Pelissetto 1989), and dihedral Riemann symmetrization carry `W = 0`.
`WC1` eliminates `#1`, `#4`, `#5`, `#10`, `#12` unconditionally and `#11` on `.scalar0pp`, leaving
sub-exponential growth `#11` on non-scalar channels, trace-anomaly scaling `#2–#3`, single-origin
collar-uniform Weibull MGF (`WC2`, above the coupling-radius scalar regime), `m_ord ≥ 1` local
anomaly residual vanishing (`WC3`), Wilson coefficient power-log bounds `#44–#45`, zero-spectator
`G_ball` conditional OPE accuracy `hball_ope` (`WC4`), and Wall-3B.2 conjuncts (`#14–#39`,
`#41–#43`) as explicit hypotheses in `Layer3BIdentityCoverWardOPEReducedHyp`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Finset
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
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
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
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D

noncomputable section

/-! ## Section 1 (`WC1`): Riemann-Symmetrized & Loop-Centered Tower and Compact Sup-Norm -/

/-- Eight-fold dihedral Riemann index symmetrization of `Z_curvQuad`. -/
def riemSymCurvZ (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (i j k l : Fin 4) (m : ℕ) : ℝ :=
  (1 / 8 : ℝ) *
    (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
      Z k l i j m + Z l k i j m + Z k l j i m + Z l k j i m)

/-- Eight-fold diagonal dihedral Riemann index symmetrization of `curvQuadMix`. -/
def riemSymCurvMix
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4) : ℝ :=
  (1 / 8 : ℝ) *
    (M i j k l m a b c d' + M j i k l m b a c d' +
      M i j l k m a b d' c + M j i l k m b a d' c +
      M k l i j m c d' a b + M l k i j m d' c a b +
      M k l j i m c d' b a + M l k j i m d' c b a)

lemma riemSymCurvZ_pos {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (i j k l : Fin 4) (m : ℕ) : 0 < riemSymCurvZ Z i j k l m := by
  unfold riemSymCurvZ
  linarith [hZ i j k l m, hZ j i k l m, hZ i j l k m, hZ j i l k m,
    hZ k l i j m, hZ l k i j m, hZ k l j i m, hZ l k j i m]

lemma riemSymCurvZ_symm (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (i j k l : Fin 4) (m : ℕ) :
    riemSymCurvZ Z j i k l m = riemSymCurvZ Z i j k l m ∧
    riemSymCurvZ Z i j l k m = riemSymCurvZ Z i j k l m ∧
    riemSymCurvZ Z k l i j m = riemSymCurvZ Z i j k l m :=
  ⟨by unfold riemSymCurvZ; ring, by unfold riemSymCurvZ; ring, by unfold riemSymCurvZ; ring⟩

lemma riemSymCurvZ_eq_of_symm {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ),
      Z j i k l m = Z i j k l m ∧
      Z i j l k m = Z i j k l m ∧
      Z k l i j m = Z i j k l m)
    (i j k l : Fin 4) (m : ℕ) :
    riemSymCurvZ Z i j k l m = Z i j k l m := by
  have h1 := (hZ i j k l m).1
  have h2 := (hZ i j k l m).2.1
  have h3 : Z j i l k m = Z i j k l m := (hZ i j l k m).1.trans h2
  have h4 := (hZ i j k l m).2.2
  have h5 : Z l k i j m = Z i j k l m := (hZ k l i j m).1.trans h4
  have h6 : Z k l j i m = Z i j k l m := (hZ k l i j m).2.1.trans h4
  have h7 : Z l k j i m = Z i j k l m := (hZ k l j i m).1.trans h6
  unfold riemSymCurvZ
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

lemma riemSymCurvMix_symm
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4) :
    riemSymCurvMix M j i k l m b a c d' = riemSymCurvMix M i j k l m a b c d' ∧
    riemSymCurvMix M i j l k m a b d' c = riemSymCurvMix M i j k l m a b c d' ∧
    riemSymCurvMix M k l i j m c d' a b = riemSymCurvMix M i j k l m a b c d' :=
  ⟨by unfold riemSymCurvMix; ring,
   by unfold riemSymCurvMix; ring,
   by unfold riemSymCurvMix; ring⟩

lemma riemSymCurvMix_eq_of_symm
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      M j i k l m b a c d' = M i j k l m a b c d' ∧
      M i j l k m a b d' c = M i j k l m a b c d' ∧
      M k l i j m c d' a b = M i j k l m a b c d')
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4) :
    riemSymCurvMix M i j k l m a b c d' = M i j k l m a b c d' := by
  have h1 := (hM i j k l m a b c d').1
  have h2 := (hM i j k l m a b c d').2.1
  have h3 : M j i l k m b a d' c = M i j k l m a b c d' :=
    (hM i j l k m a b d' c).1.trans h2
  have h4 := (hM i j k l m a b c d').2.2
  have h5 : M l k i j m d' c a b = M i j k l m a b c d' :=
    (hM k l i j m c d' a b).1.trans h4
  have h6 : M k l j i m c d' b a = M i j k l m a b c d' :=
    (hM k l i j m c d' a b).2.1.trans h4
  have h7 : M l k j i m d' c b a = M i j k l m a b c d' :=
    (hM k l j i m c d' b a).1.trans h6
  unfold riemSymCurvMix
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

/-- Base tower with `Z_curvQuad` and `curvQuadMix` unconditionally Riemann-symmetrized. -/
def riemSymRenormTower4D (base : CurvatureRenormTower4D) : CurvatureRenormTower4D :=
  { base with
    Z_curvQuad := riemSymCurvZ base.Z_curvQuad
    hZ_curvQuad_pos := riemSymCurvZ_pos base.hZ_curvQuad_pos
    curvQuadMix := riemSymCurvMix base.curvQuadMix }

/-- **`WC1` Tower (`riemLoopCenteredRenormTower4D`):**
    Applies `mcLoopCenteredRenormTower4D` to `riemSymRenormTower4D base`, yielding a
    definitional fixpoint of `mcMixCenteredRenormTower4D` that satisfies `#1 hmean0` across all
    `FullChannelIdx4D` and `#4 hZ_curv_symm` + `#5 hMix_symm` unconditionally. -/
def riemLoopCenteredRenormTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D) : CurvatureRenormTower4D :=
  mcLoopCenteredRenormTower4D C R_aux N_lat β_lat (riemSymRenormTower4D base)

/-- Continuity and zero expectation of `rescaledCubeField` at every site. -/
lemma rescaledCubeField_cont_and_mean_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) :
    Continuous (rescaledCubeField C Z β N x) ∧
    ymExpect4D G C.wilsonPlaq β N (rescaledCubeField C Z β N x) = 0 := by
  have hcont : Continuous (rescaledCubeField C Z β N x) :=
    cont_aff Z (fieldMean C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq))
      (fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y) x
  refine ⟨hcont, ?_⟩
  unfold rescaledCubeField aff
  rw [ymExpect4D_const_mul,
    ymExpect4D_sub G C.continuous_wilsonPlaq β N
      (continuous_plaqCubeCellField C.continuous_wilsonPlaq x) continuous_const,
    ymExpect4D_const G C.continuous_wilsonPlaq β N]
  unfold fieldMean
  rw [ymExpect4D_site_const C.wilsonPlaq β (plaqCubeCellField C.wilsonPlaq)
    (plaqCubeCellField_shift C.wilsonPlaq) x, sub_self, mul_zero]

/-- **`WC1a` (`riemLoopCenteredRenormTower4D_laws` — zero open hypotheses):**
    1. `mcMixCenteredRenormTower4D` fixpoint (`rfl`), `Z_trace_mix` preservation (`rfl`), and
       `idcSwitchLevel` preservation (`rfl`);
    2. Unconditional `Z_curvQuad` (`#4`) and `curvQuadMix` (`#5`) Riemann index symmetries;
    3. Unconditional `ymExpect4D = 0` (`#1`) across ALL `FullChannelIdx4D` (tags, plaquette
       words, primary & auxiliary loop polynomials), stress trace identity, and pointwise
       `curvQuad` Riemann antisymmetry / pair-symmetry;
    4. Exact pointwise observable agreement with `mcMixCenteredRenormTower4D C N_lat β_lat base`
       whenever `base` already satisfies `#1`, `#4`, and `#5`. -/
theorem riemLoopCenteredRenormTower4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) :
    let P_rl := riemLoopCenteredRenormTower4D C R_aux N_lat β_lat base
    mcMixCenteredRenormTower4D C N_lat β_lat P_rl = P_rl ∧
    P_rl.Z_trace_mix = base.Z_trace_mix ∧
    (∀ α : FullChannelIdx4D, idcSwitchLevel P_rl α = idcSwitchLevel base α) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      P_rl.Z_curvQuad j i k l m = P_rl.Z_curvQuad i j k l m ∧
      P_rl.Z_curvQuad i j l k m = P_rl.Z_curvQuad i j k l m ∧
      P_rl.Z_curvQuad k l i j m = P_rl.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      P_rl.curvQuadMix j i k l m b a c d' = P_rl.curvQuadMix i j k l m a b c d' ∧
      P_rl.curvQuadMix i j l k m a b d' c = P_rl.curvQuadMix i j k l m a b c d' ∧
      P_rl.curvQuadMix k l i j m c d' a b = P_rl.curvQuadMix i j k l m a b c d') ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_rl α m x) = 0) ∧
    (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_rl
          (embedTag4D (.stress2pp μ μ)) m x U) =
        base.Z_trace_mix m * φ_0pp m x U) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad j i k l)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad i j l k)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad k l i j)) m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P_rl (embedTag4D (.curvQuad i j k l)) m x U) ∧
    ((∀ (i j k l : Fin 4) (m : ℕ),
        base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m) →
      (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
        base.curvQuadMix j i k l m b a c d' = base.curvQuadMix i j k l m a b c d' ∧
        base.curvQuadMix i j l k m a b d' c = base.curvQuadMix i j k l m a b c d' ∧
        base.curvQuadMix k l i j m c d' a b = base.curvQuadMix i j k l m a b c d') →
      (∀ (α : FullChannelIdx4D) (m : ℕ),
        ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (latticeChannelObs4D C R_aux N_lat φ_0pp
            (mcMixCenteredRenormTower4D C N_lat β_lat base) α m 0) = 0) →
      ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P_rl α m x U =
          latticeChannelObs4D C R_aux N_lat φ_0pp
            (mcMixCenteredRenormTower4D C N_lat β_lat base) α m x U) := by
  intro P_rl
  have hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      (riemSymRenormTower4D base).Z_curvQuad j i k l m =
        (riemSymRenormTower4D base).Z_curvQuad i j k l m ∧
      (riemSymRenormTower4D base).Z_curvQuad i j l k m =
        (riemSymRenormTower4D base).Z_curvQuad i j k l m ∧
      (riemSymRenormTower4D base).Z_curvQuad k l i j m =
        (riemSymRenormTower4D base).Z_curvQuad i j k l m :=
    fun i j k l m ↦ riemSymCurvZ_symm base.Z_curvQuad i j k l m
  have hM_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      (riemSymRenormTower4D base).curvQuadMix j i k l m b a c d' =
        (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' ∧
      (riemSymRenormTower4D base).curvQuadMix i j l k m a b d' c =
        (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' ∧
      (riemSymRenormTower4D base).curvQuadMix k l i j m c d' a b =
        (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' :=
    fun i j k l m a b c d' ↦ riemSymCurvMix_symm base.curvQuadMix i j k l m a b c d'
  have hloop := mcLoopCenteredRenormTower_expect_eq_zero C R_aux N_lat β_lat
    (riemSymRenormTower4D base) φ_0pp hφ_cont hφ_mean0
  have hcurv_obs := (hloop.2.2.2.2.2 hZ_symm hM_symm).2
  refine ⟨rfl, rfl, fun _ ↦ rfl, hZ_symm, hM_symm, hloop.1, hloop.2.2.2.2.1, hcurv_obs, ?_⟩
  intro hbZ hbM hb0 α m x U
  have hZ_eq : ∀ i j k l, (riemSymRenormTower4D base).Z_curvQuad i j k l m =
      base.Z_curvQuad i j k l m :=
    fun i j k l ↦ riemSymCurvZ_eq_of_symm hbZ i j k l m
  have hM_eq : ∀ i j k l a b c d',
      (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' =
        base.curvQuadMix i j k l m a b c d' :=
    fun i j k l a b c d' ↦ riemSymCurvMix_eq_of_symm hbM i j k l m a b c d'
  let P_unit : CurvatureRenormTower4D :=
    { base with
      Z_0mp := fun _ ↦ 1
      hZ_0mp_pos := fun _ ↦ one_pos
      Z_2pp_diag := fun _ ↦ 1
      hZ_2pp_diag_pos := fun _ ↦ one_pos
      Z_2pp_off := fun _ ↦ 1
      hZ_2pp_off_pos := fun _ ↦ one_pos
      Z_trace_mix := fun _ ↦ 0
      c_trace_sub := fun _ ↦ 0
      Z_curvQuad := fun _ _ _ _ _ ↦ 1
      hZ_curvQuad_pos := fun _ _ _ _ _ ↦ one_pos
      curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
      c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
      c_curvQuad_sub := fun _ _ _ _ _ ↦ 0
      Z_poly := fun _ _ ↦ 1
      hZ_poly_pos := fun _ _ ↦ one_pos
      c_poly := fun _ _ ↦ 0
      Z_loopPoly := fun _ _ ↦ 1
      hZ_loopPoly_pos := fun _ _ ↦ one_pos
      c_loopPoly := fun _ _ ↦ 0
      Z_auxLoop := fun _ _ ↦ 1
      hZ_auxLoop_pos := fun _ _ ↦ one_pos
      c_auxLoop := fun _ _ ↦ 0 }
  have hunit_cont := fun γ ↦ (latticeChannelObs4D_laws C R_aux N_lat
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) P_unit γ m).2.2.2 0
  have hsub_eq_mean : ∀ {Z_c c_sub : ℝ} (hz : 0 < Z_c)
      {Ψ : (Link4D (cube4 (N_lat m)) → G) → ℝ} (hΨ : Continuous Ψ),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (fun W ↦ Z_c * (Ψ W - c_sub)) = 0 →
      c_sub = ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) Ψ := by
    intro Z_c c_sub hz Ψ hΨ h0
    rw [ymExpect4D_const_mul,
      ymExpect4D_sub G C.continuous_wilsonPlaq (β_lat m) (cube4 (N_lat m)) hΨ continuous_const,
      ymExpect4D_const G C.continuous_wilsonPlaq (β_lat m) (cube4 (N_lat m))] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left hz.ne'
    linarith
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
    | curvQuad i j k l =>
        change (riemSymRenormTower4D base).Z_curvQuad i j k l m *
            latticeCurvQuadRaw C.rep i j k l x U +
          (∑ a, ∑ b, ∑ c, ∑ d',
            (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' *
              latticeCurvQuadRaw C.rep a b c d' x U) +
          (0 : ℝ) * φ_0pp m x U -
          ((riemSymRenormTower4D base).Z_curvQuad i j k l m *
              fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (latticeCurvQuadRaw C.rep i j k l) +
            ∑ a, ∑ b, ∑ c, ∑ d',
              (riemSymRenormTower4D base).curvQuadMix i j k l m a b c d' *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep a b c d')) =
          base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
          (∑ a, ∑ b, ∑ c, ∑ d',
            base.curvQuadMix i j k l m a b c d' * latticeCurvQuadRaw C.rep a b c d' x U) +
          (0 : ℝ) * φ_0pp m x U -
          (base.Z_curvQuad i j k l m *
              fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (latticeCurvQuadRaw C.rep i j k l) +
            ∑ a, ∑ b, ∑ c, ∑ d',
              base.curvQuadMix i j k l m a b c d' *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep a b c d'))
        simp_rw [hZ_eq, hM_eq]
  · have hct : Continuous (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m)
        (0 : Site4D (cube4 (N_lat m)))) := by
      have hu := hunit_cont (embedPoly4D w)
      change Continuous (fun U ↦ (1 : ℝ) *
        (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) 0 U - 0)) at hu
      simpa only [one_mul, sub_zero] using hu
    have hc : base.c_poly w m =
        fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m)) :=
      hsub_eq_mean (base.hZ_poly_pos w m) hct (hb0 (embedPoly4D w) m)
    change base.Z_poly w m *
        (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U -
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m))) =
      base.Z_poly w m * (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U - base.c_poly w m)
    rw [hc]
  · have hct : Continuous (closedLoopPolyCombo C.rep p (base.loopPolyMix p m)
        (0 : Site4D (cube4 (N_lat m)))) := by
      have hu := hunit_cont (embedLoopPoly4D p)
      change Continuous (fun U ↦ (1 : ℝ) *
        (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) 0 U - 0)) at hu
      simpa only [one_mul, sub_zero] using hu
    have hc : base.c_loopPoly p m =
        fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (closedLoopPolyCombo C.rep p (base.loopPolyMix p m)) :=
      hsub_eq_mean (base.hZ_loopPoly_pos p m) hct (hb0 (embedLoopPoly4D p) m)
    change base.Z_loopPoly p m *
        (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) x U -
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (closedLoopPolyCombo C.rep p (base.loopPolyMix p m))) =
      base.Z_loopPoly p m *
        (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) x U - base.c_loopPoly p m)
    rw [hc]
  · have hct : Continuous (closedLoopPolyCombo R_aux p (base.auxLoopMix p m)
        (0 : Site4D (cube4 (N_lat m)))) := by
      have hu := hunit_cont (embedAuxLoopPoly4D p)
      change Continuous (fun U ↦ (1 : ℝ) *
        (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) 0 U - 0)) at hu
      simpa only [one_mul, sub_zero] using hu
    have hc : base.c_auxLoop p m =
        fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (closedLoopPolyCombo R_aux p (base.auxLoopMix p m)) :=
      hsub_eq_mean (base.hZ_auxLoop_pos p m) hct (hb0 (embedAuxLoopPoly4D p) m)
    change base.Z_auxLoop p m *
        (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) x U -
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (closedLoopPolyCombo R_aux p (base.auxLoopMix p m))) =
      base.Z_auxLoop p m *
        (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) x U - base.c_auxLoop p m)
    rw [hc]

/-- Canonical compact-space supremum norm of `|ψ 0 U|` over `Link4D N → G`. -/
def siteZeroSupNorm {G : Type*} [TopologicalSpace G] {N : Fin 4 → ℕ}
    (ψ : Site4D N → (Link4D N → G) → ℝ) : ℝ :=
  sSup (Set.range fun U : Link4D N → G ↦ |ψ 0 U|)

/-- **`WC1b` (`siteZeroSupNorm_laws` — zero open hypotheses):**
    Eliminates `B_raw`, `#10 hB_nn`, and `#12 hψ_bdd`: for any continuous `ψ 0` on compact `G`,
    `0 ≤ siteZeroSupNorm ψ`, `∀ U, |ψ 0 U| ≤ siteZeroSupNorm ψ`, and `siteZeroSupNorm ψ` is the
    least upper bound (`(∀ U, |ψ 0 U| ≤ B) ↔ siteZeroSupNorm ψ ≤ B`). -/
theorem siteZeroSupNorm_laws
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : Fin 4 → ℕ}
    (ψ : Site4D N → (Link4D N → G) → ℝ) (hcont : Continuous (ψ 0)) :
    0 ≤ siteZeroSupNorm ψ ∧
    (∀ U : Link4D N → G, |ψ 0 U| ≤ siteZeroSupNorm ψ) ∧
    (∀ B : ℝ, (∀ U : Link4D N → G, |ψ 0 U| ≤ B) ↔ siteZeroSupNorm ψ ≤ B) := by
  have hbdd : BddAbove (Set.range fun U : Link4D N → G ↦ |ψ 0 U|) :=
    (isCompact_range hcont.abs).bddAbove
  have hne : (Set.range fun U : Link4D N → G ↦ |ψ 0 U|).Nonempty := ⟨|ψ 0 1|, 1, rfl⟩
  have hle : ∀ U : Link4D N → G, |ψ 0 U| ≤ siteZeroSupNorm ψ :=
    fun U ↦ le_csSup hbdd ⟨U, rfl⟩
  refine ⟨(abs_nonneg (ψ 0 1)).trans (hle 1), hle, fun B ↦ ⟨?_, fun hB U ↦ (hle U).trans hB⟩⟩
  intro hU
  exact csSup_le hne (by rintro _ ⟨U, rfl⟩; exact hU U)

/-- **`WC1c` (`idcRawField_scalar0pp_subExp_unconditional` — zero open hypotheses):**
    Discharges `#11 hB_sub` at `embedTag4D .scalar0pp` unconditionally on `(G, L)`: because
    `|plaqCubeCellField| ≤ 1` and `canonicalCubeScale` grows as `a_m⁻¹ ^ 4`, `siteZeroSupNorm`
    of `idcRawField ... (embedTag4D .scalar0pp) m` is `≤ exp(c / a_m)` eventually (`∀ c > 0`). -/
theorem idcRawField_scalar0pp_subExp_unconditional
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (embedTag4D .scalar0pp) m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier
  let C_sc : ℝ := 2 * (killingRatio L)⁻¹
  have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ 1 :=
    hsp.2.2.2.eventually (Iic_mem_nhds zero_lt_one)
  have hev_exp := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) C_sc 4 hc
  filter_upwards [hev_a1, hev_exp] with m hm_a1 hm_exp
  have : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  have hcont0 := (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
    (embedTag4D .scalar0pp) m).1 0
  rw [← (siteZeroSupNorm_laws _ hcont0).2.2]
  intro U
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  have ha_pos : 0 < a_m := hsp.1 m
  unfold idcRawField
  by_cases hsw : idcSwitchLevel base (embedTag4D .scalar0pp) ≤ m
  · rw [ite_eq_left hsw]
    simp only [embedTag4D, Function.Embedding.inl_apply, latticeChannelObs4D]
    rw [abs_mul, abs_of_pos (pow_pos ha_pos _)]
    have hZ_nn : 0 ≤ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m := by
      unfold canonicalCubeScale; positivity
    have hresc : |rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) 0 U| ≤
        2 * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m * 1 :=
      abs_centredShiftScale_le L.carrier.continuous_wilsonPlaq hZ_nn
        (twoLoopBetaSchedule G L β_cross δβ m) (plaqCubeCellField L.carrier.wilsonPlaq)
        (fun σ ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq σ)
        (plaqCubeCellField_shift L.carrier.wilsonPlaq)
        (fun W ↦ abs_plaqCubeCellField_le L.carrier.wilsonPlaq habs hs1_pos 0 W) 0 U
    have hapow : a_m ^ p_uv (Sum.inl .scalar0pp) ≤ 1 :=
      pow_le_one₀ ha_pos.le hm_a1
    calc a_m ^ p_uv (Sum.inl .scalar0pp) *
          |rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) 0 U|
        ≤ 1 * (2 * canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m * 1) :=
          mul_le_mul hapow hresc (abs_nonneg _) zero_le_one
      _ = C_sc * a_m⁻¹ ^ 4 := by
          dsimp only [C_sc, canonicalCubeScale, a_m]; ring
      _ ≤ Real.exp (c / a_m) := hm_exp
  · rw [ite_eq_right hsw, abs_zero]
    exact (Real.exp_pos _).le

/-! ## Section 2 (`WC2`): `p_uv`-Generalized Origin Weibull MGF & Scalar Coupling-Radius Bridge -/

private lemma shiftConfig_neg_cancel_wc {G : Type*} [MeasurableSpace G]
    {M : ℕ} [NeZero M] (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    shiftConfig v (shiftConfig (-v) U) = U := by
  funext ⟨y, μ⟩
  have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M) v
    (shiftConfig (-v) U) (y - v) μ
  rw [sub_add_cancel] at h1
  have h2 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M) (-v) U y μ
  have hy : y + -v = y - v := (sub_eq_add_neg y v).symm
  rw [hy] at h2
  rw [h1, h2]

/-- **`WC2a` (`dajw_puv_joint_weibull_mgf_of_collarUniform_origin`):**
    Upgrades `DAJW3b` from `fullChanDim4D` to arbitrary `p_uv : FullChannelIdx4D → ℕ` (Round R9),
    discharging `n`-point separated-annuli `hweib_joint` from single-origin `(2 * R_m + 1)`-ball
    localized Weibull data `(G_loc, Y_loc)` with collar-uniform conditional MGF `≤ M_mgf`. -/
theorem dajw_puv_joint_weibull_mgf_of_collarUniform_origin
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_zero :
      Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hY_cont : ∀ α m R, Continuous (Y_loc α m R))
    (hGY_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R) ∧ Y_loc α m R U₁ = Y_loc α m R U₂)
    (horigin : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (∀ U ∈ G_loc α m R_m, 0 ≤ Y_loc α m R_m U) ∧
        (∀ U ∈ G_loc α m R_m,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
            c_weib α * ((R_m : ℝ)⁻¹) ^ (p_uv α) *
              (Y_loc α m R_m U) ^ (L_weib α)) ∧
        (∀ W : Link4D (cube4 M_m) → G_sc,
          ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦ Real.exp (Y_loc α m R_m U))) W ≤ M_mgf) ∧
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) := by
  intro n _hn1 αs δ hδ hδ_uv
  have hM₁_pos : 0 < M₁ := NeZero.pos M₁
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hM_nn : 0 ≤ M_mgf := zero_le_one.trans hM_mgf
  let C_lf_joint : ℝ := ∑ i : Fin n, max (C_lf_1 (αs i)) 0
  have hClf_nn : 0 ≤ C_lf_joint := Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
  refine ⟨C_lf_joint, hClf_nn, ?_⟩
  have hsep_tend : Tendsto
      (fun m : ℕ ↦ 16 * ((r_max_sc m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0) := by
    have h1 := (hr_zero.add (ha_props.2.2.2.const_mul 3)).const_mul 16
    have heq : (16 : ℝ) * (0 + 3 * 0) = 0 := by norm_num
    rw [heq] at h1
    exact h1.congr fun _ ↦ by ring
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((r_max_sc m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ :=
    hsep_tend.eventually (Iic_mem_nhds hδ)
  have hev_orig := Filter.eventually_all.mpr fun i : Fin n ↦ horigin (αs i) hδ hδ_uv
  filter_upwards [hev_sep, hev_orig] with m hm_sep hm_orig
  intro M_m a_m R_m σ hσ_sep
  have hb := uvAnnulusRadius_bounds (r_loc := r_max_sc m) (ha_props.1 m) hδ hm_sep
  have hsh_cont : ∀ v : Site4D (cube4 M_m),
      Continuous (fun U : Link4D (cube4 M_m) → G_sc ↦ shiftConfig v U) := fun v ↦ by
    refine continuous_pi fun ⟨y, μ⟩ ↦ ?_
    have hfn : (fun U : Link4D (cube4 M_m) → G_sc ↦ shiftConfig v U (y, μ)) =
        fun U ↦ U (y - v, μ) := funext fun U ↦ by
      have ha := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) v U (y - v) μ
      rwa [sub_add_cancel] at ha
    rw [hfn]
    exact continuous_apply (y - v, μ)
  let G_i : Fin n → Set (Link4D (cube4 M_m) → G_sc) :=
    fun i ↦ (shiftConfig (-σ i)) ⁻¹' (G_loc (αs i) m R_m)
  let Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ :=
    fun i U ↦ Y_loc (αs i) m R_m (shiftConfig (-σ i) U)
  let G_joint : Set (Link4D (cube4 M_m) → G_sc) := ⋂ i : Fin n, G_i i
  have hGi_meas : ∀ i : Fin n, MeasurableSet (G_i i) := fun i ↦
    (hG_meas (αs i) m R_m).preimage (shiftConfig (G := G_sc) (-σ i)).measurable
  have hGj_meas : MeasurableSet G_joint := MeasurableSet.iInter hGi_meas
  let Φ : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ :=
    fun i ↦ (G_i i).indicator (fun W ↦ Real.exp (Y i W))
  have hΦ_meas : ∀ i : Fin n, Measurable (Φ i) := fun i ↦
    ((Real.continuous_exp.comp
      ((hY_cont (αs i) m R_m).comp (hsh_cont (-σ i)))).measurable).indicator (hGi_meas i)
  have hΦ_nn : ∀ (i : Fin n) U, 0 ≤ Φ i U := fun i U ↦
    Set.indicator_nonneg (fun W _ ↦ (Real.exp_pos (Y i W)).le) U
  have hΦ_bdd_ex : ∀ i : Fin n, ∃ B_i : ℝ, ∀ U, Φ i U ≤ B_i := fun i ↦ by
    have hYc : Continuous (fun W ↦ Real.exp (Y i W)) :=
      Real.continuous_exp.comp ((hY_cont (αs i) m R_m).comp (hsh_cont (-σ i)))
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hYc.continuousOn
    refine ⟨Real.exp (Y i U₀), fun U ↦ ?_⟩
    dsimp only [Φ]
    by_cases hU : U ∈ G_i i
    · rw [Set.indicator_of_mem hU]; exact hmax (Set.mem_univ U)
    · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
  choose B_Φ hB_Φ using hΦ_bdd_ex
  have hΦ_loc : ∀ (i : Fin n) (U₁ U₂ : Link4D (cube4 M_m) → G_sc),
      (∀ e : Link4D (cube4 M_m), ballLinkPred M_m (2 * R_m + 1) (σ i) e → U₁ e = U₂ e) →
      Φ i U₁ = Φ i U₂ := by
    intro i U₁ U₂ hU
    have hsh_eq : ∀ e : Link4D (cube4 M_m), ballLinkPred M_m (2 * R_m + 1) 0 e →
        shiftConfig (-σ i) U₁ e = shiftConfig (-σ i) U₂ e := by
      intro ⟨y₀, μ⟩ he₀
      have h1 := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-σ i) U₁
        (y₀ + σ i) μ
      have h2 := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-σ i) U₂
        (y₀ + σ i) μ
      rw [add_neg_cancel_right] at h1 h2
      rw [h1, h2]
      refine hU (y₀ + σ i, μ) ?_
      unfold ballLinkPred at he₀ ⊢
      dsimp only at he₀ ⊢
      have hd := torusInfDist_add_right M_m 0 y₀ (σ i)
      rw [zero_add] at hd
      rwa [hd]
    obtain ⟨hiff, hYeq⟩ := hGY_loc (αs i) m R_m _ _ hsh_eq
    by_cases h1 : U₁ ∈ G_i i
    · have h2 : U₂ ∈ G_i i := hiff.mp h1
      dsimp only [Φ, Y]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hYeq]
    · have h2 : U₂ ∉ G_i i := fun h ↦ h1 (hiff.mpr h)
      dsimp only [Φ]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hcond_i : ∀ (i : Fin n) (W : Link4D (cube4 M_m) → G_sc),
      ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) (σ i) (Φ i) W ≤ M_mgf := by
    intro i W
    let ψ_ind : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
      fun z U ↦ (G_loc (αs i) m R_m).indicator
        (fun V ↦ Real.exp (Y_loc (αs i) m R_m V)) (shiftConfig (-z) U)
    have hψ_ind_shift : ∀ (x u : Site4D (cube4 M_m)) (U : Link4D (cube4 M_m) → G_sc),
        ψ_ind (x + u) (shiftConfig u U) = ψ_ind x U := by
      intro x u U
      dsimp only [ψ_ind]
      have hsh : shiftConfig (-(x + u)) (shiftConfig u U) = shiftConfig (-x) U := by
        funext ⟨y, μ⟩
        have ha := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-(x + u))
          (shiftConfig u U) (y + (x + u)) μ
        rw [add_neg_cancel_right] at ha
        have hb := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) u U (y + x) μ
        have hc := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-x) U (y + x) μ
        rw [add_neg_cancel_right] at hc
        have hsum : y + (x + u) = y + x + u := by abel
        rw [ha, hsum, hb, hc]
      rw [hsh]
    have h0_eq : ψ_ind 0 = (G_loc (αs i) m R_m).indicator
        (fun V ↦ Real.exp (Y_loc (αs i) m R_m V)) := by
      funext U
      dsimp only [ψ_ind]
      have hz : shiftConfig (0 : Site4D (cube4 M_m)) U = U := by
        funext ⟨y, μ⟩
        have h := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) 0 U y μ
        rwa [add_zero] at h
      rw [neg_zero, hz]
    have hσ_eq : ψ_ind (0 + σ i) = Φ i := by rw [zero_add]; rfl
    have hsh_ce := ballCondExpect_shift_site G_sc F_sc.wilsonPlaq (β_sc m)
      (r := 2 * R_m + 1) 0 (σ i) ψ_ind hψ_ind_shift (shiftConfig (-σ i) W)
    rw [hσ_eq, shiftConfig_neg_cancel_wc (σ i) W, h0_eq, zero_add] at hsh_ce
    rw [hsh_ce]
    exact (hm_orig i).2.2.1 (shiftConfig (-σ i) W)
  have hdisj : ∀ i j : Fin n, i ≠ j →
      (2 * R_m + 1) + (2 * R_m + 1) < torusInfDist M_m (σ i) (σ j) := by
    intro i j hij
    have h43 := hb.2.2.2.2.2 (hσ_sep i j hij)
    dsimp only [R_m, a_m] at h43 ⊢
    omega
  obtain ⟨hint_prod, hmgf_prod⟩ :=
    ymExpect4D_disjoint_balls_measurable_bdd_prod_le G_sc hs_cont (β_sc m) σ
      (fun _ ↦ 2 * R_m + 1) hdisj Φ hΦ_meas hΦ_nn B_Φ hB_Φ hΦ_loc hM_nn hcond_i
  have hpt_prod :
      G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) =
        fun U ↦ ∏ i : Fin n, Φ i U :=
    funext fun U ↦ iInter_indicator_exp_sum_eq_prod_indicator n G_i Y U
  refine ⟨G_joint, Y, hGj_meas, ?_, ?_, ?_, ?_, ?_⟩
  · intro i U hU
    exact (hm_orig i).1 (shiftConfig (-σ i) U) (Set.mem_iInter.mp hU i)
  · intro i U hU
    have hmem_i : shiftConfig (-σ i) U ∈ G_loc (αs i) m R_m := Set.mem_iInter.mp hU i
    have hann_sh := annulusCondCentred_shift_site G_sc F_sc.wilsonPlaq (β_sc m)
      (R := R_m) (ψ_sc (αs i) m) (hψ_shift (αs i) m) 0 (σ i) (shiftConfig (-σ i) U)
    rw [zero_add, shiftConfig_neg_cancel_wc (σ i) U] at hann_sh
    rw [hann_sh]
    exact (hm_orig i).2.1 (shiftConfig (-σ i) U) hmem_i
  · simp_rw [hpt_prod]; exact hint_prod
  · rw [hpt_prod]; exact hmgf_prod
  · have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
      unfold linkHaar4D; infer_instance
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    obtain ⟨U₀, _, hBW⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
    set B_W : ℝ := wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U₀
    have hBW_pos : 0 < B_W := Real.exp_pos _
    have hBW_le : ∀ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U ≤ B_W :=
      fun U ↦ hBW (Set.mem_univ U)
    have hint_c : ∀ S : Set (Link4D (cube4 M_m) → G_sc), MeasurableSet S →
        Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          S.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G_sc (cube4 M_m)) := by
      intro S hS
      refine Integrable.of_bound
        ((hB_cont.measurable.mul (measurable_const.indicator hS)).aestronglyMeasurable)
        B_W (Eventually.of_forall fun U ↦ ?_)
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := (Real.exp_pos _).le
      have hi_nn : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) U :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
      have hi_le : S.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
        by_cases h : U ∈ S
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
      exact (mul_le_mul_of_nonneg_left hi_le hw_nn).trans (by rw [mul_one]; exact hBW_le U)
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    have hunion_int :
        (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m))) ≤
          ∑ i : Fin n, ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)) := by
      have hsum_int : Integrable (fun U ↦ ∑ i : Fin n,
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G_sc (cube4 M_m)) :=
        integrable_finsetSum Finset.univ fun i _ ↦ hint_c (G_i i)ᶜ (hGi_meas i).compl
      calc (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)))
          ≤ ∫ U, (∑ i : Fin n, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G_sc (cube4 M_m)) := by
            refine MeasureTheory.integral_mono (hint_c G_jointᶜ hGj_meas.compl)
              hsum_int fun U ↦ ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (compl_iInter_indicator_one_le_sum n G_i U) (Real.exp_pos _).le
        _ = ∑ i : Fin n, ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)) :=
            integral_finsetSum Finset.univ fun i _ ↦ hint_c (G_i i)ᶜ (hGi_meas i).compl
    have hym_union :
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          ∑ i : Fin n, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
      unfold ymExpect4D
      have hdiv := div_le_div_of_nonneg_right hunion_int hZ_pos.le
      rwa [Finset.sum_div] at hdiv
    have hshift_lf : ∀ i : Fin n,
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_loc (αs i) m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
      intro i
      have hfn : ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
          fun U ↦ ((G_loc (αs i) m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) (shiftConfig (-σ i) U) := by
        funext U
        dsimp only [G_i]
        by_cases hU : shiftConfig (-σ i) U ∈ G_loc (αs i) m R_m
        · have hnc1 : U ∉ ((shiftConfig (-σ i)) ⁻¹' G_loc (αs i) m R_m)ᶜ := fun hc ↦ hc hU
          have hnc2 : shiftConfig (-σ i) U ∉ (G_loc (αs i) m R_m)ᶜ := fun hc ↦ hc hU
          rw [Set.indicator_of_notMem hnc1, Set.indicator_of_notMem hnc2]
        · have hc1 : U ∈ ((shiftConfig (-σ i)) ⁻¹' G_loc (αs i) m R_m)ᶜ := hU
          have hc2 : shiftConfig (-σ i) U ∈ (G_loc (αs i) m R_m)ᶜ := hU
          rw [Set.indicator_of_mem hc1, Set.indicator_of_mem hc2]
      rw [hfn]
      exact Peristrophe.ymExpect4D_shiftConfig (G := G_sc) F_sc.wilsonPlaq (β_sc m) (-σ i) _
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (G_jointᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ ∑ i : Fin n, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) := hym_union
      _ ≤ ∑ i : Fin n, max (C_lf_1 (αs i)) 0 * Real.exp (-(γ_lf * (R_m : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hshift_lf i]
          exact ((hm_orig i).2.2.2).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.exp_pos _).le)
      _ = C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) := (Finset.sum_mul _ _ _).symm

/-- **`WC2b` (`idc_joint_weibull_mgf_of_collarUniform_origin`):**
    Identity-cover specialization of `WC2a` discharging `hr_zero` and `hψ_shift` automatically
    via `tendsto_natCast_mul_twoLoopSpacing` and `idcRawField_laws`. -/
theorem idc_joint_weibull_mgf_of_collarUniform_origin
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hY_cont : ∀ α m R, Continuous (Y_loc α m R))
    (hGY_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R) ∧ Y_loc α m R U₁ = Y_loc α m R U₂)
    (horigin : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
        (∀ U ∈ G_loc α m R_m, 0 ≤ Y_loc α m R_m U) ∧
        (∀ U ∈ G_loc α m R_m,
          |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m) 0 U| ≤
            c_weib α * ((R_m : ℝ)⁻¹) ^ (p_uv α) *
              (Y_loc α m R_m U) ^ (L_weib α)) ∧
        (∀ W : Link4D (cube4 M_m) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦ Real.exp (Y_loc α m R_m U))) W ≤ M_mgf) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
            (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 M_m)) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  exact dajw_puv_joint_weibull_mgf_of_collarUniform_origin F_sc hℓ hM_mgf K β_sc
    (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv c_weib C_lf_1
    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m).2.1 x v U)
    G_loc Y_loc hG_meas hY_cont hGY_loc horigin

private lemma continuous_patchBallLinks_wc
    (G : Type*) [TopologicalSpace G] (M r : ℕ) (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  unfold patchBallLinks
  refine continuous_pi fun e ↦ ?_
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- **`WC2c` (`idc_scalar0pp_unconditional_annulus_mgf_coupling_radii` — zero open hypotheses):**
    Connects `SpanningCutSetMomentCouplingRadii4D.bareWilson_annulus_expMoment_le` to
    `idcRawField` at `embedTag4D .scalar0pp` (`p_uv = 4`): at all coupling-controlled radii
    `4 * A_G * (1 + Real.log β_m) * R ^ 4 ≤ killingRatio L * c_weib0 * L.repDim * β_m`, the
    full-torus (`Set.univ`) exponential moment of the `R^4`-scaled scalar annulus mean is `≤ 12`. -/
theorem idc_scalar0pp_unconditional_annulus_mgf_coupling_radii
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c_weib0 : ℝ},
        0 < ℓ_conf → 0 < c_weib0 →
        ∀ (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
          (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ),
          p_uv (embedTag4D .scalar0pp) = 4 →
          ∀ (m R : ℕ), 1 ≤ R →
            let M_m := twoLoopTorusSide M₁ K m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            have : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            1 ≤ β_m →
            4 * A_G * (1 + Real.log β_m) * (R : ℝ) ^ 4 ≤
              killingRatio L * c_weib0 * (L.repDim : ℝ) * β_m →
            ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
              (fun U ↦ Real.exp ((c_weib0⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
                    (embedTag4D .scalar0pp) m) 0 U|)) ≤ 12 := by
  obtain ⟨A_G, hAG, hC1⟩ := bareWilson_annulus_expMoment_le L
  refine ⟨A_G, hAG, ?_⟩
  intro _d_F F_faith ℓ_conf c_weib0 hℓ hc_w M₁ _ β_cross δβ K base p_uv hp4 m R hR
    M_m β_m _ hβ1 hrange
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₁).1 m
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  by_cases hsw : idcSwitchLevel base (embedTag4D .scalar0pp) ≤ m
  · have hraw_eq : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
          (embedTag4D .scalar0pp) m =
        fun z U ↦ (killingRatio L)⁻¹ *
          (plaqCubeCellField L.carrier.wilsonPlaq z U -
            fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
              (plaqCubeCellField L.carrier.wilsonPlaq)) := by
      funext z U
      unfold idcRawField
      rw [ite_eq_left hsw]
      simp only [embedTag4D, Function.Embedding.inl_apply, latticeChannelObs4D,
        rescaledCubeField, aff, canonicalCubeScale]
      have hp : p_uv (Sum.inl .scalar0pp) = 4 := hp4
      rw [hp]
      have ha_ne : twoLoopSpacing ℓ_conf M₁ m ≠ 0 := ha_pos.ne'
      field_simp [ha_ne]
      rfl
    have hann_scale : ∀ U : Link4D (cube4 M_m) → G,
        annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
            (embedTag4D .scalar0pp) m) 0 U =
          (killingRatio L)⁻¹ *
            annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U := by
      intro U
      rw [hraw_eq]
      have hmean0 : fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
          (fun z W ↦ (killingRatio L)⁻¹ *
            (plaqCubeCellField L.carrier.wilsonPlaq z W -
              fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                (plaqCubeCellField L.carrier.wilsonPlaq))) = 0 := by
        change ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
          (rescaledCubeField L.carrier (killingRatio L)⁻¹ β_m (cube4 M_m) 0) = 0
        exact (rescaledCubeField_cont_and_mean_zero L.carrier (killingRatio L)⁻¹ β_m
          (cube4 M_m) 0).2
      have hbce : ∀ j : Fin R,
          ballCondExpect G L.carrier.wilsonPlaq β_m M_m (R + j.1) 0
            (fun W ↦ (killingRatio L)⁻¹ *
              (plaqCubeCellField L.carrier.wilsonPlaq 0 W -
                fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                  (plaqCubeCellField L.carrier.wilsonPlaq))) U =
            (killingRatio L)⁻¹ *
              (ballCondExpect G L.carrier.wilsonPlaq β_m M_m (R + j.1) 0
                (plaqCubeCellField L.carrier.wilsonPlaq 0) U -
                fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                  (plaqCubeCellField L.carrier.wilsonPlaq)) := by
        intro j
        unfold ballCondExpect ballCondPartition
        set Z_j := ∫ u_in, wilsonBoltzmann4D L.carrier.wilsonPlaq β_m
          (patchBallLinks M_m (R + j.1) 0 u_in U) ∂(ballLinkHaar G M_m (R + j.1) 0)
        have hZ_ne : Z_j ≠ 0 :=
          (ballCondPartition_pos G L.carrier.continuous_wilsonPlaq β_m M_m (R + j.1) 0 U).ne'
        have hp_c : Continuous (fun u_in ↦ patchBallLinks M_m (R + j.1) 0 u_in U) :=
          continuous_patchBallLinks_wc G M_m (R + j.1) 0 U
        have hB_c := (continuous_wilsonBoltzmann4D G L.carrier.continuous_wilsonPlaq β_m).comp hp_c
        have : IsProbabilityMeasure (ballLinkHaar G M_m (R + j.1) 0) := by
          unfold ballLinkHaar; infer_instance
        set μ_0 := fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
          (plaqCubeCellField L.carrier.wilsonPlaq)
        have hint1 : Integrable (fun u_in ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β_m (patchBallLinks M_m (R + j.1) 0 u_in U) *
              plaqCubeCellField L.carrier.wilsonPlaq 0 (patchBallLinks M_m (R + j.1) 0 u_in U))
            (ballLinkHaar G M_m (R + j.1) 0) :=
          (hB_c.mul ((continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq 0).comp
            hp_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun u_in ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β_m (patchBallLinks M_m (R + j.1) 0 u_in U) *
              μ_0) (ballLinkHaar G M_m (R + j.1) 0) :=
          (hB_c.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt : (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β_m
              (patchBallLinks M_m (R + j.1) 0 u_in U) *
            ((killingRatio L)⁻¹ * (plaqCubeCellField L.carrier.wilsonPlaq 0
              (patchBallLinks M_m (R + j.1) 0 u_in U) - μ_0))) =
            fun u_in ↦ (killingRatio L)⁻¹ *
              (wilsonBoltzmann4D L.carrier.wilsonPlaq β_m
                  (patchBallLinks M_m (R + j.1) 0 u_in U) *
                plaqCubeCellField L.carrier.wilsonPlaq 0
                  (patchBallLinks M_m (R + j.1) 0 u_in U) -
                wilsonBoltzmann4D L.carrier.wilsonPlaq β_m
                  (patchBallLinks M_m (R + j.1) 0 u_in U) * μ_0) :=
          funext fun _ ↦ by ring
        rw [hpt, integral_const_mul, integral_sub hint1 hint2, integral_mul_const,
          mul_div_assoc, sub_div, mul_div_cancel_left₀ _ hZ_ne]
      unfold annulusCondCentred
      rw [hmean0]
      have hsum : (∑ j : Fin R,
          (ballCondExpect G L.carrier.wilsonPlaq β_m M_m (R + j.1) 0
            (fun W ↦ (killingRatio L)⁻¹ *
              (plaqCubeCellField L.carrier.wilsonPlaq 0 W -
                fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                  (plaqCubeCellField L.carrier.wilsonPlaq))) U - 0)) =
          (killingRatio L)⁻¹ * ∑ j : Fin R,
            (ballCondExpect G L.carrier.wilsonPlaq β_m M_m (R + j.1) 0
              (plaqCubeCellField L.carrier.wilsonPlaq 0) U -
              fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m)
                (plaqCubeCellField L.carrier.wilsonPlaq)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_zero, hbce j]
      rw [hsum]
      ring
    set a_coef : ℝ := (killingRatio L * c_weib0)⁻¹ * (R : ℝ) ^ 4
    have ha_nn : 0 ≤ a_coef := by dsimp only [a_coef]; positivity
    have hkc_pos : 0 < killingRatio L * c_weib0 := mul_pos hcR_pos hc_w
    have hrange' : 4 * A_G * (1 + Real.log β_m) * a_coef ≤ (L.repDim : ℝ) * β_m := by
      calc 4 * A_G * (1 + Real.log β_m) * a_coef
          = (killingRatio L * c_weib0)⁻¹ *
              (4 * A_G * (1 + Real.log β_m) * (R : ℝ) ^ 4) := by
            dsimp only [a_coef]; ring
        _ ≤ (killingRatio L * c_weib0)⁻¹ *
              (killingRatio L * c_weib0 * ((L.repDim : ℝ) * β_m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hkc_pos.le)
            linarith
        _ = (L.repDim : ℝ) * β_m := inv_mul_cancel_left₀ hkc_pos.ne' _
    have hfn_eq : (fun U : Link4D (cube4 M_m) → G ↦
          Real.exp ((c_weib0⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
                (embedTag4D .scalar0pp) m) 0 U|)) =
        fun U ↦ Real.exp (a_coef *
          |annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
            (plaqCubeCellField L.carrier.wilsonPlaq) 0 U|) := by
      funext U
      congr 1
      rw [hann_scale U, abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)]
      dsimp only [a_coef]
      rw [mul_inv]
      ring
    rw [hfn_eq]
    exact hC1 (2 ^ K m * dyadicConfBase M₁ m) M_m rfl hβ1 hR ha_nn hrange'
  · have hzero_ann : ∀ U : Link4D (cube4 M_m) → G,
        annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
            (embedTag4D .scalar0pp) m) 0 U = 0 := by
      intro U
      have hraw0 : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
          (embedTag4D .scalar0pp) m = fun _ _ ↦ 0 := by
        funext z W; unfold idcRawField; rw [ite_eq_right hsw]
      rw [hraw0]
      have hm0 : fieldMean L.carrier.wilsonPlaq β_m (cube4 M_m) (fun _ _ ↦ (0 : ℝ)) = 0 :=
        ymExpect4D_const G L.carrier.continuous_wilsonPlaq β_m (cube4 M_m) 0
      unfold annulusCondCentred ballCondExpect
      rw [hm0]
      simp
    simp_rw [hzero_ann, abs_zero, mul_zero, Real.exp_zero]
    rw [ymExpect4D_const G L.carrier.continuous_wilsonPlaq β_m (cube4 M_m) 1]
    norm_num

/-! ## Section 3 (`WC3`): Local-Prefactor Schwinger–Dyson & `hward_G` Reduction -/

/-- **`WC3a` (`ymExpect4D_localPrefactor_linkDisjoint_schwingerDyson_zero` — zero open
    hypotheses):**
    Extends `OZSD1`/`OZSD2` from `K ≡ 1` to any continuous local prefactor `K` (e.g.
    Caracciolo–Menotti–Pelissetto field strength $F_{\mu\nu}^a(x)$): for any continuous `O_ext`
    invariant under `linkMul e₀ g`, both the finite-step and infinitesimal local-prefactor
    Schwinger–Dyson operators have exact zero `ymExpect4D` against `O_ext` at every `(β, N)`. -/
theorem ymExpect4D_localPrefactor_linkDisjoint_schwingerDyson_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {K O_ext : (Link4D N → G) → ℝ} (hK : Continuous K) (hO : Continuous O_ext)
    (hO_inv : ∀ (g : G) (U : Link4D N → G), O_ext (linkMul e₀ g U) = O_ext U) :
    (∀ g : G,
      ymExpect4D G s β N
        (fun U ↦ (K (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
            (K (linkMul e₀ g U) - K U)) * O_ext U) = 0) ∧
    (∀ (γ : ℝ → G), γ 0 = 1 →
      ∀ {dK : (Link4D N → G) → ℝ}, Continuous dK →
      ∀ (ds_p : Plaquette4D N → (Link4D N → G) → ℝ),
      (∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p)) →
      ∀ {δ KK Ks : ℝ}, 0 < δ →
      (∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ →
        ∃ dKt : ℝ, HasDerivAt (fun τ ↦ K (linkMul e₀ (γ τ) U)) dKt t ∧
          |dKt| ≤ KK ∧ (t = 0 → dKt = dK U)) →
      (∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
        ∀ t ∈ Metric.ball 0 δ,
        ∃ dst : ℝ,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
          |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U)) →
      ymExpect4D G s β N
        (fun U ↦ (dK U + K U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) * O_ext U) =
          0) := by
  refine ⟨?_, ?_⟩
  · intro g
    have hsd := (ymExpect4D_linkMul_schwingerDyson G (N := N) hs β e₀ g (hK.mul hO)).2.1
    have hpt : (fun U : Link4D N → G ↦
        (K * O_ext) (linkMul e₀ g U) *
          (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          ((K * O_ext) (linkMul e₀ g U) - (K * O_ext) U)) =
        fun U ↦ (K (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (K (linkMul e₀ g U) - K U)) * O_ext U := by
      funext U
      simp only [Pi.mul_apply, hO_inv g U]
      ring
    rwa [hpt] at hsd
  · intro γ hγ0 dK hdK ds_p hds_cont δ KK Ks hδ hK_deriv hs_deriv
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hO.abs.continuousOn
    let BO : ℝ := |O_ext U₀|
    have hBO : ∀ U, |O_ext U| ≤ BO := fun U ↦ hmax (Set.mem_univ U)
    have hKO_deriv : ∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ →
        ∃ dFt : ℝ, HasDerivAt (fun τ ↦ (K * O_ext) (linkMul e₀ (γ τ) U))
          dFt t ∧ |dFt| ≤ max KK 0 * BO ∧ (t = 0 → dFt = (dK * O_ext) U) := by
      intro U t ht
      obtain ⟨dKt, hdKt, hKb, hK0⟩ := hK_deriv U t ht
      refine ⟨dKt * O_ext U, ?_, ?_, fun ht0 ↦ by simp only [Pi.mul_apply, hK0 ht0]⟩
      · have hfn : (fun τ : ℝ ↦ (K * O_ext) (linkMul e₀ (γ τ) U)) =
            fun τ ↦ K (linkMul e₀ (γ τ) U) * O_ext U :=
          funext fun τ ↦ by simp only [Pi.mul_apply, hO_inv (γ τ) U]
        rw [hfn]
        exact hdKt.mul_const (O_ext U)
      · rw [abs_mul]
        exact mul_le_mul (hKb.trans (le_max_left KK 0)) (hBO U) (abs_nonneg _) (le_max_right KK 0)
    have hγ_cont : ∀ t : ℝ, Continuous (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U *
          ((K * O_ext) (linkMul e₀ (γ t) U) *
            Real.exp (linkMulDeltaAction s β e₀ (γ t) U))) := fun t ↦
      (continuous_wilsonBoltzmann4D G hs β).mul
        (((hK.mul hO).comp (continuous_linkMul_config e₀ (γ t))).mul
          (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hs β e₀ (γ t))))
    have hinf := ymExpect4D_linkMul_schwingerDyson_infinitesimal G (N := N) hs β e₀ γ hγ0
      (hK.mul hO) (hdK.mul hO) ds_p hds_cont hδ hKO_deriv hs_deriv hγ_cont
    have hpt : (fun U : Link4D N → G ↦
        (dK * O_ext) U + (K * O_ext) U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) =
        fun U ↦ (dK U + K U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) * O_ext U :=
      funext fun _ ↦ by simp only [Pi.mul_apply]; ring
    rwa [hpt] at hinf

/-! ### Reusable Torus `ℓ^∞` Separation Helper from Euclidean Distance -/

private lemma zmod_val_natCast_le_wc {M : ℕ} [NeZero M] (k : ℕ) :
    ((k : ZMod M).val) ≤ k := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rw [ZMod.val_natCast]; exact Nat.mod_le k (m + 1)

private lemma torusCoordDist_natCast_zero_of_pos_lt_wc
    {M : ℕ} [NeZero M] {k : ℕ} (hk0 : 0 < k) (hkM : k < M) :
    torusCoordDist M (k : ZMod M) 0 = min k (M - k) := by
  unfold torusCoordDist
  rw [sub_zero, zero_sub]
  have hv1 : (k : ZMod M).val = k := ZMod.val_natCast_of_lt hkM
  have h0 : ((k + (M - k) : ℕ) : ZMod M) = 0 := by
    rw [Nat.add_sub_of_le hkM.le, ZMod.natCast_self]
  push_cast at h0
  have hneg_eq : (-(k : ZMod M)) = ((M - k : ℕ) : ZMod M) := by
    calc -(k : ZMod M) = -(k : ZMod M) + 0 := (add_zero _).symm
      _ = -(k : ZMod M) + ((k : ZMod M) + ((M - k : ℕ) : ZMod M)) := by rw [← h0]
      _ = ((M - k : ℕ) : ZMod M) := by ring
  have hv2 : (-(k : ZMod M)).val = M - k := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) hk0)
  rw [hv1, hv2]

private lemma torusCoordDist_intCast_eq_min_wc
    {M : ℕ} [NeZero M] {c₁ c₂ : ℤ}
    (hpos : 0 < |c₁ - c₂|) (hlt : |c₁ - c₂| < (M : ℤ)) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) =
      min (c₁ - c₂).natAbs (M - (c₁ - c₂).natAbs) := by
  set k : ℕ := (c₁ - c₂).natAbs
  have hcast : (k : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hk0 : 0 < k := by exact_mod_cast (hpos.trans_eq hcast.symm)
  have hkM : k < M := by exact_mod_cast (hcast.trans_lt hlt)
  by_cases hge : 0 ≤ c₁ - c₂
  · have hsub : c₁ - c₂ = (k : ℤ) := (abs_of_nonneg hge).symm.trans hcast.symm
    have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₂ : ZMod M) - (c₁ : ZMod M) = -(k : ZMod M) := by rw [← neg_sub, hz]
    unfold torusCoordDist; rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_wc (M := M) hk0 hkM
    unfold torusCoordDist at hbase; rwa [sub_zero, zero_sub] at hbase
  · push Not at hge
    have hsub : c₂ - c₁ = (k : ℤ) := by rw [hcast, abs_of_neg hge, neg_sub]
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₁ : ZMod M) - (c₂ : ZMod M) = -(k : ZMod M) := by rw [← neg_sub, hz]
    rw [torusCoordDist_symm]; unfold torusCoordDist; rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt_wc (M := M) hk0 hkM
    unfold torusCoordDist at hbase; rwa [sub_zero, zero_sub] at hbase

private lemma coord_abs_le_of_euclidNormSq4_le_wc
    {v : Spacetime4} {B : ℝ} (hB : 0 ≤ B) (hv : euclidNormSq4 v ≤ B ^ 2) (μ : Fin 4) :
    |v μ| ≤ B := by
  have hsq : (v μ) ^ 2 ≤ B ^ 2 := by
    rw [euclidNormSq4_eq] at hv
    match μ with
    | 0 | 1 | 2 | 3 =>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hB] at habs

private lemma torusInfDist_lb_of_euclid_sep_wc
    {M : ℕ} [NeZero M] {a d : ℝ} {u v : Spacetime4}
    (ha : 0 < a) (hd : 0 < d) (ha_d : 4 * a ≤ d)
    (hsep : d ^ 2 ≤ euclidNormSq4 (u - v))
    (hub : ∀ μ : Fin 4, |u μ - v μ| ≤ (M : ℝ) * a - d / 2 - a) :
    d / 2 - a <
      a * (torusInfDist M (idxSite (cube4 M) (fun μ ↦ ⌊u μ / a⌋))
        (idxSite (cube4 M) (fun μ ↦ ⌊v μ / a⌋)) : ℝ) := by
  obtain ⟨μ, hμ_sq⟩ : ∃ μ : Fin 4, (d / 2) ^ 2 ≤ (u μ - v μ) ^ 2 := by
    by_contra hall
    push Not at hall
    rw [euclidNormSq4_eq] at hsep
    simp only [Pi.sub_apply] at hsep
    linarith [hall 0, hall 1, hall 2, hall 3]
  have hμ_abs : d / 2 ≤ |u μ - v μ| := by
    have h1 := sq_le_sq.mp hμ_sq
    rwa [abs_of_pos (half_pos hd)] at h1
  set c₁ : ℤ := ⌊u μ / a⌋
  set c₂ : ℤ := ⌊v μ / a⌋
  set ks : ℕ := (c₁ - c₂).natAbs
  have hks_z : (ks : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hks_r : (ks : ℝ) = |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
    have hc : ((|c₁ - c₂| : ℤ) : ℝ) = |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
      dsimp only [c₁, c₂]; push_cast; rfl
    rw [← Int.cast_natCast ks, hks_z, hc]
  have hu1 : (⌊u μ / a⌋ : ℝ) ≤ u μ / a := Int.floor_le _
  have hu2 : u μ / a < (⌊u μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊v μ / a⌋ : ℝ) ≤ v μ / a := Int.floor_le _
  have hv2 : v μ / a < (⌊v μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_div : |u μ - v μ| / a < (ks : ℝ) + 1 := by
    rw [hks_r]
    have habs_div : |u μ - v μ| / a = |u μ / a - v μ / a| := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [habs_div]
    have hab : (⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ) ≤ |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| :=
      le_abs_self _
    have hba : (⌊v μ / a⌋ : ℝ) - (⌊u μ / a⌋ : ℝ) ≤ |(⌊u μ / a⌋ : ℝ) - (⌊v μ / a⌋ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_lb : d / 2 < a * (ks : ℝ) + a := by
    have hm := (div_lt_iff₀ ha).mp hdiff_div
    linarith
  have hks_pos_r : (0 : ℝ) < (ks : ℝ) := by
    by_contra hle; push Not at hle
    have hnp : a * (ks : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
    linarith
  have hks_pos : 0 < ks := Nat.cast_pos.mp hks_pos_r
  have hpos_abs : 0 < |c₁ - c₂| := by rw [← hks_z]; exact_mod_cast hks_pos
  have hks_ub_div : (ks : ℝ) < |u μ - v μ| / a + 1 := by
    have habs_div : |u μ / a - v μ / a| = |u μ - v μ| / a := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [hks_r]
    exact abs_lt.mpr ⟨by linarith [neg_abs_le (u μ / a - v μ / a), habs_div],
      by linarith [le_abs_self (u μ / a - v μ / a), habs_div]⟩
  have hmul_ub : a * (ks : ℝ) < (M : ℝ) * a - d / 2 := by
    have h1 := mul_lt_mul_of_pos_right hks_ub_div ha
    have h2 : (|u μ - v μ| / a + 1) * a = |u μ - v μ| + a := by field_simp [ha.ne']
    linarith [hub μ]
  have hkM : ks < M := by
    have hma : (ks : ℝ) * a < (M : ℝ) * a := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hma ha.le)
  have hlt_abs : |c₁ - c₂| < (M : ℤ) := by rw [← hks_z]; exact_mod_cast hkM
  set σ_u := idxSite (cube4 M) (fun ν ↦ ⌊u ν / a⌋)
  set σ_v := idxSite (cube4 M) (fun ν ↦ ⌊v ν / a⌋)
  have hcd_eq : torusCoordDist M (σ_u μ) (σ_v μ) = min ks (M - ks) :=
    torusCoordDist_intCast_eq_min_wc hpos_abs hlt_abs
  have hmin_lb : d / 2 - a < a * ((min ks (M - ks) : ℕ) : ℝ) := by
    rcases min_cases ks (M - ks) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · linarith
    · rw [Nat.cast_sub hkM.le]; linarith
  have hsup_ge : min ks (M - ks) ≤ torusInfDist M σ_u σ_v := by
    rw [← hcd_eq]
    exact Finset.le_sup
      (f := fun ν : Fin 4 ↦ torusCoordDist M (σ_u ν) (σ_v ν)) (Finset.mem_univ μ)
  have hcast : ((min ks (M - ks) : ℕ) : ℝ) ≤ (torusInfDist M σ_u σ_v : ℝ) := by
    exact_mod_cast hsup_ge
  exact hmin_lb.trans_le (mul_le_mul_of_nonneg_left hcast ha.le)

/-- A finite sum of local-prefactor finite-step Schwinger–Dyson terms centered at site `x`. -/
def localFiniteStepSDOp
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β : ℝ) {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D N → Link4D N)
    (g_step : ι → G)
    (K_pre : ι → Site4D N → (Link4D N → G) → ℝ)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ α : ι,
    (K_pre α x (linkMul (e_at α x) (g_step α) U) *
        (Real.exp (linkMulDeltaAction s β (e_at α x) (g_step α) U) - 1) +
      (K_pre α x (linkMul (e_at α x) (g_step α) U) - K_pre α x U))

/-- **`WC3b` (`offDiag_mixedSiteCorr_localPrefactorSD_eq_zero` — zero open hypotheses):**
    Discharges `OZSD3`'s open premise `hzero_offDiag` unconditionally on `ymExpect4D`: for any
    finite sum `localFiniteStepSDOp` of local-prefactor Schwinger–Dyson terms whose shifted links
    lie within `SiteNear4D (cube4 M) r_sd x`, `latticeMixedSiteCorr` vanishes identically on
    `offDiagShell4D (m_ord + 1) δ ∩ ballN (m_ord + 1) (M * a / 4)` whenever
    `((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ` and `2 * δ ≤ M * a`. -/
theorem offDiag_mixedSiteCorr_localPrefactorSD_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r_sd r_chan m_ord : ℕ} [NeZero M] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (ha_small : ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ)
    (hbox : 2 * δ ≤ (M : ℝ) * a)
    (i₀ : Fin (m_ord + 1))
    (base_φ : Fin (m_ord + 1) → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hbase_cont : ∀ (j : Fin (m_ord + 1)) (z : Site4D (cube4 M)), Continuous (base_φ j z))
    (hbase_loc : ∀ (j : Fin (m_ord + 1)) (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_chan z e.1 → U₁ e = U₂ e) →
      base_φ j z U₁ = base_φ j z U₂)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 M) → Link4D (cube4 M))
    (he_near : ∀ (α : ι) (x : Site4D (cube4 M)), SiteNear4D (cube4 M) r_sd x (e_at α x).1)
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hK_cont : ∀ (α : ι) (x : Site4D (cube4 M)), Continuous (K_pre α x))
    {y : SpacetimeN (m_ord + 1)}
    (hy_sh : y ∈ offDiagShell4D (m_ord + 1) δ)
    (hy_bl : y ∈ ballN (m_ord + 1) ((M : ℝ) * a / 4)) :
    latticeMixedSiteCorr s β (cube4 M) a (m_ord + 1)
      (Function.update base_φ i₀
        (localFiniteStepSDOp s β e_at g_step K_pre)) y = 0 := by
  let z : Fin (m_ord + 1) → Site4D (cube4 M) :=
    fun j ↦ idxSite (cube4 M) (cellIdx a (m_ord + 1) y j)
  let O_rest : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ∏ j ∈ Finset.univ.erase i₀, base_φ j (z j) U
  have hO_cont : Continuous O_rest :=
    continuous_finsetProd _ fun j _ ↦ hbase_cont j (z j)
  have ha_4 : 4 * a ≤ δ := by
    have h1 : (4 : ℝ) ≤ ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hR_nn : 0 ≤ (M : ℝ) * a / 4 := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    positivity
  have hO_inv : ∀ (α : ι) (g : G) (U : Link4D (cube4 M) → G),
      O_rest (linkMul (e_at α (z i₀)) g U) = O_rest U := by
    intro α g U
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hub : ∀ μ : Fin 4, |y j μ - y i₀ μ| ≤ (M : ℝ) * a - δ / 2 - a := fun μ ↦ by
      have h1 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hy_bl j) μ
      have h2 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hy_bl i₀) μ
      have h3 := abs_sub (y j μ) (y i₀ μ)
      linarith
    have hinf := torusInfDist_lb_of_euclid_sep_wc (M := M) ha hδ ha_4 (hy_sh j i₀ hji₀) hub
    change δ / 2 - a < a * (torusInfDist M (z j) (z i₀) : ℝ) at hinf
    have hgt : r_sd + r_chan < torusInfDist M (z j) (z i₀) := by
      have hmul : ((r_sd + r_chan : ℕ) : ℝ) * a < (torusInfDist M (z j) (z i₀) : ℝ) * a := by
        push_cast at ha_small ⊢
        linarith
      exact_mod_cast (lt_of_mul_lt_mul_right hmul ha.le)
    refine hbase_loc j (z j) _ _ fun e he_ch ↦ ?_
    have hne : e ≠ e_at α (z i₀) := by
      intro heq
      rw [heq] at he_ch
      have hd1 := siteNear4D_imp_torusInfDist_le he_ch
      have hd2 := siteNear4D_imp_torusInfDist_le (he_near α (z i₀))
      have htr := torusInfDist_triangle (z j) (e_at α (z i₀)).1 (z i₀)
      rw [torusInfDist_symm M (e_at α (z i₀)).1 (z i₀)] at htr
      omega
    simp [linkMul, hne]
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  have hprod_eq : (fun U : Link4D (cube4 M) → G ↦
      ∏ j : Fin (m_ord + 1),
        Function.update base_φ i₀ (localFiniteStepSDOp s β e_at g_step K_pre) j (z j) U) =
      fun U ↦ ∑ α : ι,
        ((K_pre α (z i₀) (linkMul (e_at α (z i₀)) (g_step α) U) *
            (Real.exp (linkMulDeltaAction s β (e_at α (z i₀)) (g_step α) U) - 1) +
          (K_pre α (z i₀) (linkMul (e_at α (z i₀)) (g_step α) U) - K_pre α (z i₀) U)) *
            O_rest U) := by
    funext U
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : Function.update base_φ i₀ (localFiniteStepSDOp s β e_at g_step K_pre) i₀ (z i₀) U =
        localFiniteStepSDOp s β e_at g_step K_pre (z i₀) U := by simp
    have hr : (∏ j ∈ Finset.univ.erase i₀,
        Function.update base_φ i₀ (localFiniteStepSDOp s β e_at g_step K_pre) j (z j) U) =
        O_rest U :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [h0, hr]
    unfold localFiniteStepSDOp
    rw [Finset.sum_mul]
  rw [hprod_eq]
  have hterm_cont : ∀ α : ι, Continuous (fun U : Link4D (cube4 M) → G ↦
      (K_pre α (z i₀) (linkMul (e_at α (z i₀)) (g_step α) U) *
          (Real.exp (linkMulDeltaAction s β (e_at α (z i₀)) (g_step α) U) - 1) +
        (K_pre α (z i₀) (linkMul (e_at α (z i₀)) (g_step α) U) - K_pre α (z i₀) U)) *
          O_rest U) := fun α ↦ by
    have hk_mul := (hK_cont α (z i₀)).comp (continuous_linkMul_config (e_at α (z i₀)) (g_step α))
    have hdel := continuous_linkMulDeltaAction_config hs β (e_at α (z i₀)) (g_step α)
    exact ((hk_mul.mul ((Real.continuous_exp.comp hdel).sub continuous_const)).add
      (hk_mul.sub (hK_cont α (z i₀)))).mul hO_cont
  rw [Peristrophe.ymExpect4D_sum hs β Finset.univ _ (fun α _ ↦ hterm_cont α)]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  exact (ymExpect4D_localPrefactor_linkDisjoint_schwingerDyson_zero hs β (e_at α (z i₀))
    (hK_cont α (z i₀)) hO_cont (hO_inv α)).1 (g_step α)

/-- **`WC3c` (`idc_hward_m0_zero_and_localSD_reduction`):**
    1. At `m_ord = 0` (`1`-point), `#40 hward_G` vanishes **identically at every rung `m`** (`= 0`
       with zero open hypotheses!);
    2. For `m_ord ≥ 1`, `#40 hward_G` holds whenever for each `(m_ord, ξ₀, i₀, ν_dir)` there is a
       local-prefactor Schwinger–Dyson operator `localFiniteStepSDOp` of bounded radius `r_sd`
       such that the pure local anomaly residual `latRenormSymDivStress - E_sd` tends to `0` on
       `OffDiagSchwartzSubmodule (m_ord + 1)`. -/
theorem idc_hward_m0_zero_and_localSD_reduction
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let φ_0pp := fun r : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
      (twoLoopBetaSchedule G L β_cross δβ r) (cube4 (twoLoopTorusSide M₁ K r))
    (∀ (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
        (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ),
      latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
        (Function.update
          (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
            P_ctr (ξ₀ j) m) i₀
          (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
            P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 = 0) ∧
    ((∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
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
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr a_m m ν_dir x U -
                localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m)
                  (K_pre m) x U)) G_s.1)
          atTop (𝓝 0)) →
      ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0)) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  intro _ φ_0pp
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ_0pp m x) :=
    fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1
  have hφ_sh : ∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ_0pp m (x + v) (shiftConfig v U) = φ_0pp m x U :=
    fun m ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hm0 : ∀ (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
      (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ),
      latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
        (Function.update
          (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
            P_ctr (ξ₀ j) m) i₀
          (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
            P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 = 0 := by
    intro ξ₀ i₀ ν_dir G_s m
    have hi₀ : i₀ = 0 := Fin.ext (by omega)
    subst hi₀
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hcorr0 : ∀ y : SpacetimeN 1,
        latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
              P_ctr (ξ₀ j) m) 0
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
              P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) y = 0 := by
      intro y
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      simp only [Fin.prod_univ_one, Function.update_self]
      exact (integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) φ_0pp hφ_cont P_ctr (hsp.1 m)).2.2.1 m
        (twoLoopBetaSchedule G L β_cross δβ m) ν_dir _ (hφ_sh m)
    simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]
  refine ⟨hm0, fun hanom m_ord ξ₀ i₀ ν_dir G_s ↦ ?_⟩
  cases m_ord with
  | zero =>
      exact tendsto_const_nhds.congr fun m ↦ (hm0 ξ₀ i₀ ν_dir G_s m).symm
  | succ r_ord =>
      obtain ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hlim⟩ := hanom r_ord ξ₀ i₀ ν_dir G_s
      let r_chan : ℕ := Finset.univ.sup fun j : Fin (r_ord + 2) ↦
        max 1 (max (fixedChannelRadius (ξ₀ j)) (P_ctr.r_mix (ξ₀ j)))
      have hlaws := fun (j : Fin (r_ord + 2)) (m : ℕ) ↦
        latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
          (fun _ ↦ 1)
          (fun k x g U ↦ by
            dsimp only [φ_0pp, rescaledCubeField, aff]
            rw [plaqCubeCellField_gauge_inv L.carrier])
          hφ_sh
          (fun k x U V hUV ↦ by
            dsimp only [φ_0pp, rescaledCubeField, aff]
            rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV])
          hφ_cont P_ctr (ξ₀ j) m
      obtain ⟨δ_G, R_G, hG_sep⟩ := G_s.2
      have hδ_pos : 0 < δ_G := hG_sep.1
      let R_tot : ℝ := ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ)
      have hev_a : ∀ᶠ m : ℕ in atTop, R_tot * twoLoopSpacing ℓ_conf M₁ m ≤ δ_G := by
        have ht := hsp.2.2.2.const_mul R_tot
        rw [mul_zero] at ht
        exact ht.eventually (Iic_mem_nhds hδ_pos)
      have hev_box : ∀ᶠ m : ℕ in atTop,
          max (4 * R_G) (2 * δ_G) ≤
            (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
        hir.eventually_ge_atTop _
      have hev_eq : ∀ᶠ m : ℕ in atTop,
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                localFiniteStepSDOp L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (e_at m) (g_step m) (K_pre m) x U)) G_s.1 =
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 := by
        filter_upwards [hev_a, hev_box] with m hm_a hm_box
        set M_m := twoLoopTorusSide M₁ K m
        set a_m := twoLoopSpacing ℓ_conf M₁ m
        set β_m := twoLoopBetaSchedule G L β_cross δβ m
        let base_φ := fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          φ_0pp P_ctr (ξ₀ j) m
        let D_w := latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
          P_ctr a_m m ν_dir
        let E_m := localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m) (K_pre m)
        have hD_cont : ∀ x : Site4D (cube4 M_m), Continuous (D_w x) := fun x ↦ by
          unfold D_w latRenormSymDivStress
          refine continuous_const.mul (continuous_finsetSum _ fun μ _ ↦ ?_)
          have hst : ∀ y : Site4D (cube4 M_m),
              Continuous (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                φ_0pp P_ctr (embedTag4D (.stress2pp μ ν_dir)) m y) := fun y ↦ by
            refine (continuous_const.mul
              (continuous_plaqStressTensorFieldCov L.carrier.continuous_wilsonPlaq
                μ ν_dir y)).add ?_
            split_ifs
            · exact continuous_const.mul ((continuous_const.mul (hφ_cont m y)).sub continuous_const)
            · exact continuous_const
          exact (hst _).sub (hst _)
        have hE_cont : ∀ x : Site4D (cube4 M_m), Continuous (E_m x) := fun x ↦ by
          unfold E_m localFiniteStepSDOp
          refine continuous_finsetSum _ fun α _ ↦ ?_
          have hk_c := (hEK m α x).2
          have hk_m := hk_c.comp (continuous_linkMul_config (e_at m α x) (g_step m α))
          have hd_c := continuous_linkMulDeltaAction_config L.carrier.continuous_wilsonPlaq β_m
            (e_at m α x) (g_step m α)
          exact (hk_m.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
            (hk_m.sub hk_c)
        have hloc_j : ∀ (j : Fin (r_ord + 2)) (z : Site4D (cube4 M_m))
            (U₁ U₂ : Link4D (cube4 M_m) → G),
            (∀ e : Link4D (cube4 M_m), SiteNear4D (cube4 M_m) r_chan z e.1 → U₁ e = U₂ e) →
            base_φ j z U₁ = base_φ j z U₂ := by
          intro j z U₁ U₂ hU
          have hle : channelLocalityRadius4D (fun _ ↦ 1) P_ctr.r_mix (ξ₀ j) m ≤ r_chan :=
            Finset.le_sup
              (f := fun idx : Fin (r_ord + 2) ↦
                max 1 (max (fixedChannelRadius (ξ₀ idx)) (P_ctr.r_mix (ξ₀ idx))))
              (Finset.mem_univ j)
          refine (hlaws j m).2.2.1 z U₁ U₂ fun e ⟨kv, hkv, hy⟩ ↦
            hU e ⟨kv, fun μ ↦ (hkv μ).trans (by exact_mod_cast hle), hy⟩
        rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy0 : G_s.1 y = 0
        · simp [hy0]
        · have hy_mem := hG_sep.2.2 y hy0
          have h4R : 4 * R_G ≤ (M_m : ℝ) * a_m := (le_max_left _ _).trans hm_box
          have h2δ : 2 * δ_G ≤ (M_m : ℝ) * a_m := (le_max_right _ _).trans hm_box
          have hy_q : y ∈ ballN (r_ord + 2) ((M_m : ℝ) * a_m / 4) := fun j ↦
            (hy_mem.1 j).trans (pow_le_pow_left₀ hG_sep.2.1.le (by linarith) 2)
          have hzE := offDiag_mixedSiteCorr_localPrefactorSD_eq_zero
            L.carrier.continuous_wilsonPlaq β_m (hsp.1 m) hδ_pos hm_a h2δ i₀ base_φ
            (fun j z ↦ (hlaws j m).2.2.2 z) hloc_j (e_at m) (fun α x ↦ (hEK m α x).1)
            (g_step m) (K_pre m) (fun α x ↦ (hEK m α x).2) hy_mem.2 hy_q
          unfold latticeMixedSiteCorr latticeMixedSiteCorrSites at hzE ⊢
          let z := fun j ↦ idxSite (cube4 M_m) (cellIdx a_m (r_ord + 2) y j)
          let O_rest : (Link4D (cube4 M_m) → G) → ℝ :=
            fun U ↦ ∏ j ∈ Finset.univ.erase i₀, base_φ j (z j) U
          have hO_cont : Continuous O_rest :=
            continuous_finsetProd _ fun j _ ↦ (hlaws j m).2.2.2 (z j)
          have hp_sub : (fun U : Link4D (cube4 M_m) → G ↦
              ∏ j : Fin (r_ord + 2),
                Function.update base_φ i₀ (fun x W ↦ D_w x W - E_m x W) j (z j) U) =
              fun U ↦ D_w (z i₀) U * O_rest U - E_m (z i₀) U * O_rest U := by
            funext U
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : Function.update base_φ i₀ (fun x W ↦ D_w x W - E_m x W) i₀ (z i₀) U =
                D_w (z i₀) U - E_m (z i₀) U := by simp
            have hr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update base_φ i₀ (fun x W ↦ D_w x W - E_m x W) j (z j) U) = O_rest U :=
              Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [h0, hr, sub_mul]
          have hp_D : (fun U : Link4D (cube4 M_m) → G ↦
              ∏ j : Fin (r_ord + 2), Function.update base_φ i₀ D_w j (z j) U) =
              fun U ↦ D_w (z i₀) U * O_rest U := by
            funext U
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : Function.update base_φ i₀ D_w i₀ (z i₀) U = D_w (z i₀) U := by simp
            have hr : (∏ j ∈ Finset.univ.erase i₀, Function.update base_φ i₀ D_w j (z j) U) =
                O_rest U :=
              Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [h0, hr]
          have hp_E : (fun U : Link4D (cube4 M_m) → G ↦
              ∏ j : Fin (r_ord + 2), Function.update base_φ i₀ E_m j (z j) U) =
              fun U ↦ E_m (z i₀) U * O_rest U := by
            funext U
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : Function.update base_φ i₀ E_m i₀ (z i₀) U = E_m (z i₀) U := by simp
            have hr : (∏ j ∈ Finset.univ.erase i₀, Function.update base_φ i₀ E_m j (z j) U) =
                O_rest U :=
              Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [h0, hr]
          rw [hp_sub, hp_D]
          rw [hp_E] at hzE
          rw [WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq β_m
            (cube4 M_m) (F := fun U ↦ D_w (z i₀) U * O_rest U)
            (F' := fun U ↦ E_m (z i₀) U * O_rest U)
            ((hD_cont (z i₀)).mul hO_cont) ((hE_cont (z i₀)).mul hO_cont), hzE, sub_zero]
      exact hlim.congr' hev_eq
  -- Note: also uses `offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff` below!

/-- Direct companion bridge packaging `WC3b` into `OZSD3`'s exact equivalence signature. -/
theorem idc_offDiag_schwinger_anomDiff_iff_of_localSD
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G : ℕ → ℝ)
    (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    {m_ord r_sd r_chan : ℕ} (i₀ : Fin (m_ord + 1))
    (base_φ : ∀ k : ℕ, Fin (m_ord + 1) →
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hbase_cont : ∀ (k : ℕ) (j : Fin (m_ord + 1)) (x : Site4D (cube4 (N_lat k))),
      Continuous (base_φ k j x))
    (hbase_loc : ∀ (k : ℕ) (j : Fin (m_ord + 1)) (z : Site4D (cube4 (N_lat k)))
      (U₁ U₂ : Link4D (cube4 (N_lat k)) → G),
      (∀ e : Link4D (cube4 (N_lat k)), SiteNear4D (cube4 (N_lat k)) r_chan z e.1 → U₁ e = U₂ e) →
      base_φ k j z U₁ = base_φ k j z U₂)
    (D_ward : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hD_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (D_ward k x))
    {ι : Type*} [Fintype ι]
    (e_at : ∀ k : ℕ, ι → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (he_near : ∀ (k : ℕ) (α : ι) (x : Site4D (cube4 (N_lat k))),
      SiteNear4D (cube4 (N_lat k)) r_sd x (e_at k α x).1)
    (g_step : ∀ _k : ℕ, ι → G)
    (K_pre : ∀ k : ℕ, ι → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hK_cont : ∀ (k : ℕ) (α : ι) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre k α x))
    (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    let E_sd := fun k : ℕ ↦ localFiniteStepSDOp s (β_G k) (e_at k) (g_step k) (K_pre k)
    Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (D_ward k)) G_s.1) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1)
        atTop (𝓝 0) := by
  intro E_sd
  have hE_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (E_sd k x) := fun k x ↦ by
    unfold E_sd localFiniteStepSDOp
    refine continuous_finsetSum _ fun α _ ↦ ?_
    have hk_m := (hK_cont k α x).comp (continuous_linkMul_config (e_at k α x) (g_step k α))
    have hd_c := continuous_linkMulDeltaAction_config hs (β_G k) (e_at k α x) (g_step k α)
    exact (hk_m.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
      (hk_m.sub (hK_cont k α x))
  refine (offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff hs N_lat a_lat β_G ha_pos
    ha_zero hIR i₀ base_φ hbase_cont D_ward E_sd hD_cont hE_cont
    (R_loc := ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ)) (Nat.cast_nonneg _) ?_ G_s).2
  intro δ hδ k hk_a y hy_sh hy_bl
  by_cases hbox : 2 * δ ≤ (N_lat k : ℝ) * a_lat k
  · exact offDiag_mixedSiteCorr_localPrefactorSD_eq_zero hs (β_G k) (ha_pos k) hδ hk_a.le hbox
      i₀ (base_φ k) (hbase_cont k) (hbase_loc k) (e_at k) (he_near k) (g_step k) (K_pre k)
      (hK_cont k) hy_sh hy_bl
  · push Not at hbox
    rcases Nat.eq_zero_or_pos m_ord with rfl | hm_pos
    · have hi₀ : i₀ = 0 := Fin.ext (by omega)
      subst hi₀
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      let z0 := idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 1 y 0)
      have hfn : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          ∏ i : Fin 1, Function.update (base_φ k) 0 (E_sd k) i
            (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 1 y i)) U) =
          fun U ↦ ∑ α : ι,
            ((K_pre k α z0 (linkMul (e_at k α z0) (g_step k α) U) *
                (Real.exp (linkMulDeltaAction s (β_G k) (e_at k α z0) (g_step k α) U) - 1) +
              (K_pre k α z0 (linkMul (e_at k α z0) (g_step k α) U) - K_pre k α z0 U)) * 1) := by
        funext U
        rw [Fin.prod_univ_one, Function.update_self]
        dsimp only [E_sd, localFiniteStepSDOp, z0]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_one _).symm
      rw [hfn]
      have htc : ∀ α : ι, Continuous (fun U : Link4D (cube4 (N_lat k)) → G ↦
          (K_pre k α z0 (linkMul (e_at k α z0) (g_step k α) U) *
              (Real.exp (linkMulDeltaAction s (β_G k) (e_at k α z0) (g_step k α) U) - 1) +
            (K_pre k α z0 (linkMul (e_at k α z0) (g_step k α) U) - K_pre k α z0 U)) * 1) :=
        fun α ↦ by
          have hk_m := (hK_cont k α z0).comp
            (continuous_linkMul_config (e_at k α z0) (g_step k α))
          have hd_c := continuous_linkMulDeltaAction_config hs (β_G k)
            (e_at k α z0) (g_step k α)
          exact ((hk_m.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
            (hk_m.sub (hK_cont k α z0))).mul continuous_const
      rw [Peristrophe.ymExpect4D_sum hs (β_G k) Finset.univ _ (fun α _ ↦ htc α)]
      exact Finset.sum_eq_zero fun α _ ↦
        (ymExpect4D_localPrefactor_linkDisjoint_schwingerDyson_zero hs (β_G k) (e_at k α z0)
          (hK_cont k α z0) continuous_const (fun _ _ ↦ rfl)).1 (g_step k α)
    · exfalso
      let j₁ : Fin (m_ord + 1) := ⟨1, by omega⟩
      have h01 := hy_sh 0 j₁ (by simp [j₁, Fin.ext_iff])
      have hb0 := hy_bl 0
      have hb1 := hy_bl j₁
      rw [euclidNormSq4_eq] at h01 hb0 hb1
      simp only [Pi.sub_apply] at h01
      have hsq : ∀ μ : Fin 4, (y 0 μ - y j₁ μ) ^ 2 ≤ 2 * (y 0 μ) ^ 2 + 2 * (y j₁ μ) ^ 2 :=
        fun μ ↦ by nlinarith [sq_nonneg (y 0 μ + y j₁ μ)]
      have hsum : (y 0 0 - y j₁ 0) ^ 2 + (y 0 1 - y j₁ 1) ^ 2 +
          (y 0 2 - y j₁ 2) ^ 2 + (y 0 3 - y j₁ 3) ^ 2 ≤
          ((N_lat k : ℝ) * a_lat k / 2) ^ 2 := by
        have h4 : 4 * ((N_lat k : ℝ) * a_lat k / 4) ^ 2 =
            ((N_lat k : ℝ) * a_lat k / 2) ^ 2 := by ring
        linarith [hsq 0, hsq 1, hsq 2, hsq 3, hb0, hb1, h4]
      have hlt_sq : ((N_lat k : ℝ) * a_lat k / 2) ^ 2 < δ ^ 2 := by
        have hnn : 0 ≤ (N_lat k : ℝ) * a_lat k / 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_pos k).le) zero_le_two
        have hlt_half : (N_lat k : ℝ) * a_lat k / 2 < δ := by linarith
        nlinarith
      linarith


/-! ## Section 4 (`WC4`): Zero-Spectator Wilson OPE Synthesis Without `hM_spec` or `C_ope` -/

/-- **`WC4a` (`ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod` — zero open
    hypotheses):**
    Extends `UCOL1b` to carry an exterior factor `H_ext` (such as `(mcboBallCondOPEDefect ·).re`
    or `(mcboBallCondOPEDefect ·).im`) that depends only on links outside `ballLinkPred M (2 * R)
    (σ i)` for every `i : Fin k`. Conditioning the `k` centered observables BEFORE taking absolute
    values preserves linear centering cancellation and brings down `(R⁻¹)^(p_uv i)`. -/
theorem ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (H_ext : (Link4D (cube4 M) → G) → ℝ) (hH_cont : Continuous H_ext)
    (hH_ext : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * R) (σ i) e → U₁ e = U₂ e) →
      H_ext U₁ = H_ext U₂)
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hdisj_ext : ∀ (r : Fin k → ℕ),
      (∀ i : Fin k, r i ≤ 2 * R) →
      (∀ i j : Fin k, i ≠ j → r i + r j + 3 ≤ torusInfDist M (σ i) (σ j)) →
      ∀ (Φ : Fin k → (Link4D (cube4 M) → G) → ℝ),
      (∀ i : Fin k, Continuous (Φ i)) →
      (∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
        (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) →
          Φ i U₁ = Φ i U₂) →
      ymExpect4D G s β (cube4 M) (fun U ↦ H_ext U * ∏ i : Fin k, Φ i U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ H_ext U * ∏ i : Fin k, ballCondExpect G s β M (r i) (σ i) (Φ i) U) := by
    intro r hr_2R hsep_r Φ hΦ_cont hΦ_loc
    have hgen : ∀ (S : Finset (Fin k)) (G_ext : (Link4D (cube4 M) → G) → ℝ),
        Continuous G_ext →
        (∀ (i : Fin k), i ∈ S → ∀ U₁ U₂ : Link4D (cube4 M) → G,
          (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) →
            G_ext U₁ = G_ext U₂) →
        ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * ∏ i ∈ S, Φ i U) =
          ymExpect4D G s β (cube4 M)
            (fun U ↦ G_ext U * ∏ i ∈ S, ballCondExpect G s β M (r i) (σ i) (Φ i) U) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro G_ext _ _
          simp only [Finset.prod_empty]
      | @insert i₀ S' hi₀ ih =>
          intro G_ext hG_cont hG_indep
          have hrew1 : (fun U ↦ G_ext U * ∏ i ∈ insert i₀ S', Φ i U) =
              fun U ↦ (G_ext U * ∏ j ∈ S', Φ j U) * Φ i₀ U := by
            funext U; rw [Finset.prod_insert hi₀]; ring
          have hprod_S'_cont : Continuous (fun U ↦ ∏ j ∈ S', Φ j U) :=
            continuous_finsetProd S' fun j _ ↦ hΦ_cont j
          have hstep1 := ymExpect4D_mul_ballCondExpect_eq G hs β (σ i₀) (r := r i₀)
            (G_ext := fun U ↦ G_ext U * ∏ j ∈ S', Φ j U)
            (hG_cont.mul hprod_S'_cont) (hΦ_cont i₀) fun U₁ U₂ hU ↦ by
              have hg := hG_indep i₀ (Finset.mem_insert_self i₀ S') U₁ U₂ hU
              have hp : (∏ j ∈ S', Φ j U₁) = ∏ j ∈ S', Φ j U₂ := by
                refine Finset.prod_congr rfl fun j hj ↦
                  hΦ_loc j U₁ U₂ fun e hej ↦ hU e fun hei₀ ↦ ?_
                have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
                have htr := torusInfDist_triangle (σ j) e.1 (σ i₀)
                rw [torusInfDist_symm M e.1 (σ i₀)] at htr
                have hs_ij := hsep_r j i₀ hji₀
                unfold ballLinkPred at hej hei₀
                omega
              rw [hg, hp]
          rw [hrew1, hstep1]
          have hrew2 : (fun U ↦ (G_ext U * ∏ j ∈ S', Φ j U) *
                ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U) =
              fun U ↦ (G_ext U * ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U) *
                ∏ j ∈ S', Φ j U := by
            funext U; ring
          rw [hrew2]
          have hcond_cont := (continuous_ballCondExpect G hs β M (r i₀) (σ i₀) (hΦ_cont i₀)).2
          have hstep2 := ih (fun U ↦ G_ext U * ballCondExpect G s β M (r i₀) (σ i₀) (Φ i₀) U)
            (hG_cont.mul hcond_cont) fun j hj U₁ U₂ hU ↦ by
              have hg := hG_indep j (Finset.mem_insert_of_mem hj) U₁ U₂ hU
              have hji₀ : i₀ ≠ j := fun h ↦ hi₀ (h ▸ hj)
              have hcb := ballCondExpect_congr_collar G s β (σ i₀) (hΦ_loc i₀)
                (W₁ := U₁) (W₂ := U₂) fun e he_col ↦ hU e fun he_j ↦ by
                  have htr := torusInfDist_triangle (σ i₀) e.1 (σ j)
                  rw [torusInfDist_symm M e.1 (σ j)] at htr
                  have hs_ij := hsep_r i₀ j hji₀
                  unfold ballLinkPred at he_j
                  omega
              rw [hg, hcb]
          rw [hstep2]
          congr 1; funext U; rw [Finset.prod_insert hi₀]; ring
    exact hgen Finset.univ H_ext hH_cont fun i _ U₁ U₂ hU ↦
      hH_ext i U₁ U₂ fun e he2R ↦ hU e fun her ↦ he2R (by
        unfold ballLinkPred at her ⊢
        exact her.trans (hr_2R i))
  have hper_tuple : ∀ τ : Fin k → Fin R,
      ymExpect4D G s β (cube4 M)
          (fun U ↦ H_ext U * ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ H_ext U * ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i))) := by
    intro τ
    have hr_2R : ∀ i : Fin k, R + (τ i).1 ≤ 2 * R := fun i ↦ by
      have hi := (τ i).2; omega
    have hsep_τ : ∀ i j : Fin k, i ≠ j →
        (R + (τ i).1) + (R + (τ j).1) + 3 ≤ torusInfDist M (σ i) (σ j) := by
      intro i j hij
      have hi := (τ i).2
      have hj := (τ j).2
      have hs_ij := hsep i j hij
      omega
    have heq := hdisj_ext (fun i ↦ R + (τ i).1) hr_2R hsep_τ
      (fun i ↦ centred s β (cube4 M) (ψ i) (σ i))
      (fun i ↦ (hψ_cont i (σ i)).sub continuous_const)
      (fun i U₁ U₂ hU ↦ by
        unfold centred
        congr 1
        refine hψ_loc i (σ i) U₁ U₂ fun e hnear ↦ hU e ?_
        have hd := siteNear4D_imp_torusInfDist_le hnear
        unfold ballLinkPred
        omega)
    rw [heq]
    congr 1; funext U; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold ballCondExpect ballCondPartition centred
    set Z_i := ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U)
      ∂(ballLinkHaar G M (R + (τ i).1) (σ i))
    have hZ_ne : Z_i ≠ 0 := (ballCondPartition_pos G hs β M (R + (τ i).1) (σ i) U).ne'
    have hpatch_c : Continuous (fun u_in ↦ patchBallLinks M (R + (τ i).1) (σ i) u_in U) :=
      continuous_patchBallLinks_wc G M (R + (τ i).1) (σ i) U
    have hB_c := (continuous_wilsonBoltzmann4D G hs β).comp hpatch_c
    have : IsProbabilityMeasure (ballLinkHaar G M (R + (τ i).1) (σ i)) := by
      unfold ballLinkHaar; infer_instance
    have hsub_pt : (fun u_in ↦
          wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
            (ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U) -
              fieldMean s β (cube4 M) (ψ i))) =
        fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
            ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U) -
          wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
            fieldMean s β (cube4 M) (ψ i) :=
      funext fun _ ↦ by ring
    have hint1 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
          ψ i (σ i) (patchBallLinks M (R + (τ i).1) (σ i) u_in U))
        (ballLinkHaar G M (R + (τ i).1) (σ i)) :=
      (hB_c.mul ((hψ_cont i (σ i)).comp hpatch_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s β (patchBallLinks M (R + (τ i).1) (σ i) u_in U) *
          fieldMean s β (cube4 M) (ψ i))
        (ballLinkHaar G M (R + (τ i).1) (σ i)) :=
      (hB_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsub_pt, integral_sub hint1 hint2,
      integral_mul_const, sub_div, mul_div_cancel_left₀ _ hZ_ne]
  have hprod_expand : ∀ U : Link4D (cube4 M) → G,
      H_ext U * (∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) =
        ((1 / (R : ℝ)) ^ k) *
          ∑ τ : Fin k → Fin R,
            (H_ext U * ∏ i : Fin k,
              (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
                fieldMean s β (cube4 M) (ψ i))) := by
    intro U
    unfold annulusCondCentred
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, ← mul_assoc, mul_comm (H_ext U) ((1 / (R : ℝ)) ^ k), mul_assoc]
    congr 2
    exact Fintype.prod_sum fun (i : Fin k) (j : Fin R) ↦
      ballCondExpect G s β M (R + j.1) (σ i) (ψ i (σ i)) U - fieldMean s β (cube4 M) (ψ i)
  simp_rw [hprod_expand]
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)]
  unfold ymExpect4D
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hterm_int : ∀ τ : Fin k → Fin R, Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U *
        (H_ext U * ∏ i : Fin k,
          (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
            fieldMean s β (cube4 M) (ψ i)))) (linkHaar4D G (cube4 M)) := fun τ ↦ by
    refine integrable_continuous_linkHaar4D G (hB_cont.mul (hH_cont.mul ?_))
    exact continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_ballCondExpect G hs β M (R + (τ i).1) (σ i)
        (hψ_cont i (σ i))).2).sub continuous_const
  have hpull_sum : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s β U * ∑ τ : Fin k → Fin R,
          (H_ext U * ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i)))) =
      fun U ↦ ∑ τ : Fin k → Fin R,
        (wilsonBoltzmann4D s β U *
          (H_ext U * ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i)))) :=
    funext fun _ ↦ Finset.mul_sum _ _ _
  rw [hpull_sum, integral_finsetSum Finset.univ fun τ _ ↦ hterm_int τ, Finset.sum_div]
  have hconst_tau : ∀ τ : Fin k → Fin R,
      (∫ U, wilsonBoltzmann4D s β U *
          (H_ext U * ∏ i : Fin k,
            (ballCondExpect G s β M (R + (τ i).1) (σ i) (ψ i (σ i)) U -
              fieldMean s β (cube4 M) (ψ i))) ∂(linkHaar4D G (cube4 M))) /
        wilsonPartition4D G s β (cube4 M) =
      (∫ U, wilsonBoltzmann4D s β U *
          (H_ext U * ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U)
          ∂(linkHaar4D G (cube4 M))) /
        wilsonPartition4D G s β (cube4 M) :=
    fun τ ↦ (hper_tuple τ).symm
  simp_rw [hconst_tau]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hcancel : (1 / (R : ℝ)) ^ k * ((R ^ k : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hR_pos.ne')]
  rw [hcancel, one_mul]

private lemma abs_centredShiftScale_le_wc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (Z β : ℝ) (M : ℕ) [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ U, |ψ 0 U| ≤ B)
    (σ : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    |centredShiftScale s Z β (cube4 M) ψ σ U| ≤ 2 * |Z| * B := by
  have _ := hB_nn
  have hψ_all : ∀ (y : Site4D (cube4 M)) (V : Link4D (cube4 M) → G), |ψ y V| ≤ B := by
    intro y V
    have hsh := hψ_shift y (-y) V
    rw [add_neg_cancel] at hsh
    rw [← hsh]
    exact hB (shiftConfig (-y) V)
  have hmean_le : |fieldMean s β (cube4 M) ψ| ≤ B :=
    abs_ymExpect4D_le G hs β (cube4 M) (hψ_cont 0) hB
  unfold centredShiftScale aff
  rw [abs_mul]
  have hdiff : |ψ σ U - fieldMean s β (cube4 M) ψ| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hψ_all σ U, hmean_le])
  calc |Z| * |ψ σ U - fieldMean s β (cube4 M) ψ|
      ≤ |Z| * (2 * B) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg Z)
    _ = 2 * |Z| * B := by ring

private lemma abs_annulusCondCentred_le_two_mul_wc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ U, |ψ 0 U| ≤ B)
    (σ : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ σ W| ≤ 2 * B := by
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · unfold annulusCondCentred
    simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]
    linarith
  · have hψ_σ : ∀ V : Link4D (cube4 M) → G, |ψ σ V| ≤ B := fun V ↦ by
      have hsh := hψ_shift σ (-σ) V
      rw [add_neg_cancel] at hsh
      rw [← hsh]
      exact hB (shiftConfig (-σ) V)
    have hmean_le : |fieldMean s β (cube4 M) ψ| ≤ B :=
      abs_ymExpect4D_le G hs β (cube4 M) (hψ_cont 0) hB
    have hR_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_r)]
    have hsum : |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) σ (ψ σ) W -
        fieldMean s β (cube4 M) ψ)| ≤ (R : ℝ) * (2 * B) := by
      calc |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) σ (ψ σ) W -
              fieldMean s β (cube4 M) ψ)|
          ≤ ∑ j : Fin R, |ballCondExpect G s β M (R + j.1) σ (ψ σ) W -
              fieldMean s β (cube4 M) ψ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin R, (2 * B) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hbce := abs_ballCondExpect_le G hs β M (R + j.1) σ (hψ_cont σ) hψ_σ W
            exact (abs_sub _ _).trans (by linarith)
        _ = (R : ℝ) * (2 * B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 1 / (R : ℝ) * |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) σ (ψ σ) W -
            fieldMean s β (cube4 M) ψ)|
        ≤ 1 / (R : ℝ) * ((R : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hR_r).le
      _ = 2 * B := by field_simp [hR_r.ne']

private lemma mcboBallCondOPEDefect_congr_collar_wc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K : ℕ} [NeZero M]
    (σ₀ σ_L σ_R σ_C : Site4D (cube4 M))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_ope : Fin K → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K → ℂ)
    (ha_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_a σ_L U₁ = φ_a σ_L U₂)
    (hb_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_b σ_R U₁ = φ_b σ_R U₂)
    (hope_loc : ∀ (k : Fin K) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_ope k σ_C U₁ = φ_ope k σ_C U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), torusInfDist M σ₀ e.1 ≤ r_pair + 2 → W₁ e = W₂ e) :
    mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C W₁ =
      mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_L φ_b σ_R c_id K c_ope φ_ope σ_C W₂ := by
  unfold mcboBallCondOPEDefect
  have hp := ballCondExpect_congr_collar G s β σ₀
    (Φ := fun U ↦ φ_a σ_L U * φ_b σ_R U)
    (fun U₁ U₂ hU ↦ by rw [ha_loc U₁ U₂ hU, hb_loc U₁ U₂ hU]) hW
  have hk : ∀ k : Fin K,
      ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W₁ =
        ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_C) W₂ :=
    fun k ↦ ballCondExpect_congr_collar G s β σ₀ (hope_loc k) hW
  rw [hp, Finset.sum_congr rfl fun k _ ↦ by rw [hk k]]

private lemma eventually_mcboBallCondOPEDefect_norm_le_exp_wc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (β_sc : ℕ → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (c_amp : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc), |ψ_sc α m 0 U| ≤ B_raw α m)
    (a b : CurvatureChannelTag4D) (K_ord : ℕ)
    (ope_idx : Fin K_ord → FullChannelIdx4D)
    (c_id : ℂ) (c_ope_z : Fin K_ord → ℂ)
    {c_D : ℝ} (hc_D : 0 < c_D) :
    ∀ᶠ m_idx : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m_idx
      let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
      let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
        fun α ↦ centredShiftScale F_sc.wilsonPlaq
          (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
      ∀ (r_pair : ℕ) (σ₀ σ_L σ_R σ_C : Site4D (cube4 M_m))
        (W : Link4D (cube4 M_m) → G_sc),
        ‖mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
            (φ_m (embedTag4D a)) σ_L (φ_m (embedTag4D b)) σ_R
            c_id K_ord c_ope_z (fun k_idx ↦ φ_m (ope_idx k_idx)) σ_C W‖ ≤
          Real.exp (c_D / a_m) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hc2 : 0 < c_D / 2 := half_pos hc_D
  have hc4 : 0 < c_D / 4 := div_pos hc_D (by norm_num)
  have hev_p1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
    (12 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)|)
    (p_uv (embedTag4D a) + p_uv (embedTag4D b)) hc2
  have hev_Ba := hB_sub (embedTag4D a) hc4
  have hev_Bb := hB_sub (embedTag4D b) hc4
  have hev_cid := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
    (3 * ‖c_id‖) 0 hc_D
  have hev_kp := Filter.eventually_all.mpr fun k_idx : Fin K_ord ↦
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      (6 * (K_ord + 1 : ℝ) * ‖c_ope_z k_idx‖ * |c_amp (ope_idx k_idx)|)
      (p_uv (ope_idx k_idx)) hc2
  have hev_kB := Filter.eventually_all.mpr fun k_idx : Fin K_ord ↦
    hB_sub (ope_idx k_idx) hc2
  filter_upwards [hev_p1, hev_Ba, hev_Bb, hev_cid, hev_kp, hev_kB] with
    m_idx hm_p1 hm_Ba hm_Bb hm_cid hm_kp hm_kB
  intro M_m a_m φ_m r_pair σ₀ σ_L σ_R σ_C W
  have ha_pos : 0 < a_m := hsp.1 m_idx
  have hφ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M_m)), Continuous (φ_m α σ) :=
    fun α σ ↦ continuous_const.mul ((hψ_cont α m_idx σ).sub continuous_const)
  have hφ_bdd : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M_m))
      (U : Link4D (cube4 M_m) → G_sc),
      |φ_m α σ U| ≤ 2 * |c_amp α| * a_m⁻¹ ^ p_uv α * B_raw α m_idx := by
    intro α σ U
    have hb := abs_centredShiftScale_le_wc hs_cont
      (c_amp α * a_m⁻¹ ^ p_uv α) (β_sc m_idx) M_m (hψ_cont α m_idx) (hψ_shift α m_idx)
      (hB_nn α m_idx) (hψ_bdd α m_idx) σ U
    have hpow_nn : (0 : ℝ) ≤ a_m⁻¹ ^ p_uv α := pow_nonneg (inv_nonneg.mpr ha_pos.le) _
    rw [abs_mul, abs_of_nonneg hpow_nn] at hb
    exact hb.trans_eq (by ring)
  have hp_le : |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
      (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W| ≤
      (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
    have h1 := abs_ballCondExpect_le G_sc hs_cont (β_sc m_idx) M_m r_pair σ₀
      (Φ := fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U)
      ((hφ_cont (embedTag4D a) σ_L).mul (hφ_cont (embedTag4D b) σ_R))
      (B := (4 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
        a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
        (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx))
      (fun U ↦ by
        rw [abs_mul]
        have hpa_nn : (0 : ℝ) ≤ 2 * |c_amp (embedTag4D a)| * a_m⁻¹ ^ p_uv (embedTag4D a) :=
          mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
            (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
        calc |φ_m (embedTag4D a) σ_L U| * |φ_m (embedTag4D b) σ_R U|
            ≤ (2 * |c_amp (embedTag4D a)| * a_m⁻¹ ^ p_uv (embedTag4D a) *
                B_raw (embedTag4D a) m_idx) *
              (2 * |c_amp (embedTag4D b)| * a_m⁻¹ ^ p_uv (embedTag4D b) *
                B_raw (embedTag4D b) m_idx) :=
              mul_le_mul (hφ_bdd _ _ U) (hφ_bdd _ _ U) (abs_nonneg _)
                (mul_nonneg hpa_nn (hB_nn _ m_idx))
          _ = (4 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
                a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
                (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx) := by
              rw [pow_add]; ring) W
    have hBab : B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx ≤
        Real.exp (c_D / 2 / a_m) := by
      have hm := mul_le_mul hm_Ba hm_Bb (hB_nn _ m_idx) (Real.exp_pos _).le
      rw [← Real.exp_add] at hm
      exact hm.trans_eq (congrArg Real.exp (by ring))
    have hmul3 : 3 * ((4 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
          a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
          (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx)) ≤
        Real.exp (c_D / a_m) := by
      have hp1' : 12 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
          a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b)) ≤
          Real.exp (c_D / 2 / a_m) := hm_p1
      have hm := mul_le_mul hp1' hBab (mul_nonneg (hB_nn _ m_idx) (hB_nn _ m_idx))
        (Real.exp_pos _).le
      rw [← Real.exp_add] at hm
      calc 3 * ((4 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
              a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
              (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx))
          = (12 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
              a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
              (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx) := by ring
        _ ≤ Real.exp (c_D / 2 / a_m + c_D / 2 / a_m) := hm
        _ = Real.exp (c_D / a_m) := congrArg Real.exp (by ring)
    have hb_le : (4 * |c_amp (embedTag4D a)| * |c_amp (embedTag4D b)| *
          a_m⁻¹ ^ (p_uv (embedTag4D a) + p_uv (embedTag4D b))) *
          (B_raw (embedTag4D a) m_idx * B_raw (embedTag4D b) m_idx) ≤
        (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
      linarith only [hmul3]
    exact h1.trans hb_le
  have hcid_le : ‖c_id‖ ≤ (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
    simp only [pow_zero, mul_one] at hm_cid
    linarith only [hm_cid]
  have hsum_le : ‖∑ k_idx : Fin K_ord, c_ope_z k_idx *
      ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
        (φ_m (ope_idx k_idx) σ_C) W : ℝ) : ℂ)‖ ≤
      (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
    have hK_pos : (0 : ℝ) < (K_ord + 1 : ℝ) := Nat.cast_add_one_pos K_ord
    have h3K_pos : (0 : ℝ) < 3 * (K_ord + 1 : ℝ) := mul_pos (by norm_num) hK_pos
    have hterm : ∀ k_idx : Fin K_ord,
        ‖c_ope_z k_idx * ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
          (φ_m (ope_idx k_idx) σ_C) W : ℝ) : ℂ)‖ ≤
          (1 / (3 * (K_ord + 1 : ℝ))) * Real.exp (c_D / a_m) := fun k_idx ↦ by
      rw [norm_mul, Complex.norm_real]
      have hb_k := abs_ballCondExpect_le G_sc hs_cont (β_sc m_idx)
        M_m r_pair σ₀ (hφ_cont (ope_idx k_idx) σ_C) (hφ_bdd (ope_idx k_idx) σ_C) W
      have hm1 := mul_le_mul_of_nonneg_left hb_k (norm_nonneg (c_ope_z k_idx))
      have hm2 := mul_le_mul (hm_kp k_idx) (hm_kB k_idx) (hB_nn _ m_idx) (Real.exp_pos _).le
      rw [← Real.exp_add] at hm2
      have hexp_eq : c_D / 2 / a_m + c_D / 2 / a_m = c_D / a_m := by ring
      rw [hexp_eq] at hm2
      have hdiv := (le_div_iff₀ h3K_pos).mpr (by
        calc ‖c_ope_z k_idx‖ *
              |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                (φ_m (ope_idx k_idx) σ_C) W| * (3 * (K_ord + 1 : ℝ))
            ≤ ‖c_ope_z k_idx‖ *
                (2 * |c_amp (ope_idx k_idx)| * a_m⁻¹ ^ p_uv (ope_idx k_idx) *
                  B_raw (ope_idx k_idx) m_idx) * (3 * (K_ord + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right hm1 h3K_pos.le
          _ = (6 * (K_ord + 1 : ℝ) * ‖c_ope_z k_idx‖ * |c_amp (ope_idx k_idx)| *
                a_m⁻¹ ^ p_uv (ope_idx k_idx)) * B_raw (ope_idx k_idx) m_idx := by ring
          _ ≤ Real.exp (c_D / a_m) := hm2)
      exact hdiv.trans_eq (by ring)
    calc ‖∑ k_idx : Fin K_ord, c_ope_z k_idx *
            ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
              (φ_m (ope_idx k_idx) σ_C) W : ℝ) : ℂ)‖
        ≤ ∑ k_idx : Fin K_ord, ‖c_ope_z k_idx *
            ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
              (φ_m (ope_idx k_idx) σ_C) W : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k_idx : Fin K_ord, (1 / (3 * (K_ord + 1 : ℝ))) * Real.exp (c_D / a_m) :=
          Finset.sum_le_sum fun k_idx _ ↦ hterm k_idx
      _ = ((K_ord : ℝ) / (3 * (K_ord + 1 : ℝ))) * Real.exp (c_D / a_m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_le_div_iff₀ h3K_pos (by norm_num)]
          linarith only [hK_pos]
  dsimp only [mcboBallCondOPEDefect]
  set z1 : ℂ := ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
    (fun U ↦ φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) W : ℝ) : ℂ)
  set z2 : ℂ := ∑ k_idx : Fin K_ord, c_ope_z k_idx *
    ((ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
      (φ_m (ope_idx k_idx) σ_C) W : ℝ) : ℂ)
  calc ‖z1 - c_id - z2‖
      ≤ ‖z1 - c_id‖ + ‖z2‖ := norm_sub_le (z1 - c_id) z2
    _ ≤ (‖z1‖ + ‖c_id‖) + ‖z2‖ := add_le_add (norm_sub_le z1 c_id) le_rfl
    _ ≤ ((1 / 3 : ℝ) * Real.exp (c_D / a_m) + (1 / 3 : ℝ) * Real.exp (c_D / a_m)) +
          (1 / 3 : ℝ) * Real.exp (c_D / a_m) := by
        dsimp only [z1]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (add_le_add hp_le hcid_le) hsum_le
    _ = Real.exp (c_D / a_m) := by ring

private lemma mcbo_spectator_annulus_collar_sep_wc
    {M r_loc n : ℕ} [NeZero M] {a_m δ_spec δ_eff ρ : ℝ}
    {x₀ z : Spacetime4} {x : SpacetimeN (n + 2)}
    (ha_pos : 0 < a_m) (hδ_pos : 0 < δ_spec) (hδ_eff_pos : 0 < δ_eff)
    (hδ_eff_le_half : δ_eff ≤ δ_spec / 2)
    (hz_pos : 0 < euclidNorm4 z) (hz_spec : euclidNorm4 z ≤ δ_spec / 2)
    (hρ_pos : 0 < ρ) (h4ρ : 4 * ρ ≤ euclidNorm4 z)
    (hm_ann_sep : 16 * ((r_loc : ℝ) + 3) * a_m ≤ δ_eff)
    (hm_96a : 96 * a_m ≤ δ_spec)
    (h8z_box : 8 * euclidNorm4 z ≤ (M : ℝ) * a_m)
    (h4δ_box : 4 * δ_spec ≤ (M : ℝ) * a_m)
    (hx_bl : x ∈ ballN (n + 2) ((M : ℝ) * a_m / 4))
    (hx0 : euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (hx_sp_ctr : ∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀))
    (hx_sp_pair : ∀ i j : Fin n, i ≠ j →
      δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) :
    let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
    let R_m := uvAnnulusRadius δ_eff a_m
    let σ₀ := idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_m⌋)
    let σ_S : Fin n → Site4D (cube4 M) :=
      fun j ↦ idxSite (cube4 M) (cellIdx a_m n (fun k ↦ x k.succ.succ) j)
    (∀ i j : Fin n, i ≠ j → δ_eff / 3 ≤ a_m * (torusInfDist M (σ_S i) (σ_S j) : ℝ)) ∧
    (∀ i j : Fin n, i ≠ j → 4 * R_m + 3 ≤ torusInfDist M (σ_S i) (σ_S j)) ∧
    (∀ (j : Fin n) (e : Link4D (cube4 M)),
      torusInfDist M σ₀ e.1 ≤ r_pair + 2 → ¬ ballLinkPred M (2 * R_m) (σ_S j) e) := by
  intro r_pair R_m σ₀ σ_S
  set y_spec : SpacetimeN n := fun j ↦ x j.succ.succ
  have hb_ann := uvAnnulusRadius_bounds (r_loc := r_loc) ha_pos hδ_eff_pos hm_ann_sep
  have hR_nn : 0 ≤ (M : ℝ) * a_m / 4 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg M) ha_pos.le) (by norm_num)
  have hσ_sep : ∀ i j : Fin n, i ≠ j →
      δ_eff / 3 ≤ a_m * (torusInfDist M (σ_S i) (σ_S j) : ℝ) := by
    intro i j hij
    have hub : ∀ μ : Fin 4, |y_spec i μ - y_spec j μ| ≤ (M : ℝ) * a_m - δ_spec / 2 - a_m :=
      fun μ ↦ by
        have h1 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hx_bl i.succ.succ) μ
        have h2 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hx_bl j.succ.succ) μ
        have h3 := abs_sub (y_spec i μ) (y_spec j μ)
        linarith
    have hlb := torusInfDist_lb_of_euclid_sep_wc (M := M) ha_pos hδ_pos
      (by linarith only [hm_96a, ha_pos]) (hx_sp_pair i j hij) hub
    change δ_spec / 2 - a_m < a_m * (torusInfDist M (σ_S i) (σ_S j) : ℝ) at hlb
    linarith only [hlb, hδ_eff_le_half, hm_96a, hδ_pos]
  refine ⟨hσ_sep, fun i j hij ↦ hb_ann.2.2.2.2.2 (hσ_sep i j hij), ?_⟩
  intro j e he_col he_2R
  have hz_coord : ∀ μ : Fin 4, |z μ| ≤ euclidNorm4 z := fun μ ↦ by
    have hsq : euclidNormSq4 z ≤ (euclidNorm4 z) ^ 2 := by
      unfold euclidNorm4; rw [Real.sq_sqrt (euclidNormSq4_nonneg z)]
    exact coord_abs_le_of_euclidNormSq4_le_wc hz_pos.le hsq μ
  have hx0_diff : ∀ μ : Fin 4, |x 0 μ - x₀ μ| ≤ (3 / 4 : ℝ) * euclidNorm4 z := fun μ ↦ by
    have hd := coord_abs_le_of_euclidNormSq4_le_wc hρ_pos.le hx0 μ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
    have hs : x 0 μ - x₀ μ = (x 0 μ - (x₀ μ + 1 / 2 * z μ)) + 1 / 2 * z μ := by ring
    rw [hs]
    calc |(x 0 μ - (x₀ μ + 1 / 2 * z μ)) + 1 / 2 * z μ|
        ≤ |x 0 μ - (x₀ μ + 1 / 2 * z μ)| + |1 / 2 * z μ| := abs_add_le _ _
      _ ≤ ρ + (1 / 2 : ℝ) * euclidNorm4 z := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [hz_coord μ]
      _ ≤ (3 / 4 : ℝ) * euclidNorm4 z := by linarith
  have hub0 : ∀ μ : Fin 4,
      |x j.succ.succ μ - x₀ μ| ≤ (M : ℝ) * a_m - δ_spec / 2 - a_m := fun μ ↦ by
    have h1 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hx_bl j.succ.succ) μ
    have h2 := coord_abs_le_of_euclidNormSq4_le_wc hR_nn (hx_bl 0) μ
    have hx0_b : |x₀ μ| ≤ (M : ℝ) * a_m / 4 + (3 / 4 : ℝ) * euclidNorm4 z := by
      have hs : x₀ μ = x 0 μ - (x 0 μ - x₀ μ) := by ring
      rw [hs]; exact (abs_sub _ _).trans (add_le_add h2 (hx0_diff μ))
    have h3 := abs_sub (x j.succ.succ μ) (x₀ μ)
    linarith
  have hlb0 := torusInfDist_lb_of_euclid_sep_wc (M := M) ha_pos hδ_pos
    (by linarith only [hm_96a, ha_pos]) (hx_sp_ctr j) hub0
  change δ_spec / 2 - a_m < a_m * (torusInfDist M (σ_S j) σ₀ : ℝ) at hlb0
  rw [torusInfDist_symm M (σ_S j) σ₀] at hlb0
  have hrp_ub : (r_pair : ℝ) * a_m ≤ 13 * δ_spec / 32 := by
    have hnn : 0 ≤ (13 * euclidNorm4 z / 16) / a_m :=
      div_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) hz_pos.le)
        (by norm_num : (0 : ℝ) ≤ 16)) ha_pos.le
    have hfl := Nat.floor_le hnn
    have hm1 := (mul_le_mul_of_nonneg_right hfl ha_pos.le).trans_eq
      (div_mul_cancel₀ _ ha_pos.ne')
    change (r_pair : ℝ) * a_m ≤ 13 * euclidNorm4 z / 16 at hm1
    linarith only [hm1, hz_spec]
  have hRm_ub : (R_m : ℝ) * a_m ≤ δ_spec / 32 :=
    hb_ann.2.2.1.trans (by linarith only [hδ_eff_le_half])
  have hlt_dist : r_pair + 2 + 2 * R_m < torusInfDist M σ₀ (σ_S j) := by
    have hmul : ((r_pair + 2 + 2 * R_m : ℕ) : ℝ) * a_m <
        (torusInfDist M σ₀ (σ_S j) : ℝ) * a_m := by
      push_cast
      have hlhs : ((r_pair : ℝ) + 2 + 2 * (R_m : ℝ)) * a_m =
          (r_pair : ℝ) * a_m + 2 * a_m + 2 * ((R_m : ℝ) * a_m) := by ring
      have hrhs : (torusInfDist M σ₀ (σ_S j) : ℝ) * a_m =
          a_m * (torusInfDist M σ₀ (σ_S j) : ℝ) := mul_comm _ _
      rw [hlhs, hrhs]
      linarith only [hlb0, hrp_ub, hRm_ub, hm_96a]
    exact_mod_cast lt_of_mul_lt_mul_right hmul ha_pos.le
  have htr := torusInfDist_triangle σ₀ e.1 (σ_S j)
  rw [torusInfDist_symm M e.1 (σ_S j)] at htr
  unfold ballLinkPred at he_2R
  omega

private lemma ope_siteCorr_le_two_annulus_expect_wc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs_cont : Continuous s) (β a_m : ℝ) (ha_pos : 0 < a_m)
    {M R_m r_pair r_loc K_ord n : ℕ} [NeZero M]
    (hR1 : 1 ≤ R_m) (hr_le : r_loc ≤ R_m)
    (p_uv : FullChannelIdx4D → ℕ) (c_amp : FullChannelIdx4D → ℝ)
    (ψ : FullChannelIdx4D → Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M)), Continuous (ψ α σ))
    (hψ_loc : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ e.1 → U₁ e = U₂ e) →
      ψ α σ U₁ = ψ α σ U₂)
    (a b : CurvatureChannelTag4D) (ope_idx : Fin K_ord → FullChannelIdx4D)
    (γs : Fin n → FullChannelIdx4D)
    (c_id : ℂ) (c_ope_z : Fin K_ord → ℂ)
    (z : Spacetime4) (x : SpacetimeN (n + 2)) (σ₀ : Site4D (cube4 M))
    (hsep_L : ∀ e : Link4D (cube4 M),
      SiteNear4D (cube4 M) r_loc (idxSite (cube4 M) (cellIdx a_m (n + 2) x 0)) e.1 →
      ballLinkPred M r_pair σ₀ e)
    (hsep_R : ∀ e : Link4D (cube4 M),
      SiteNear4D (cube4 M) r_loc (idxSite (cube4 M) (cellIdx a_m (n + 2) x 1)) e.1 →
      ballLinkPred M r_pair σ₀ e)
    (hsep_C : ∀ e : Link4D (cube4 M),
      SiteNear4D (cube4 M) r_loc
        (idxSite (cube4 M) (cellIdx a_m (n + 1)
          (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)) 0)) e.1 →
      ballLinkPred M r_pair σ₀ e)
    (hsep_S : ∀ (j : Fin n) (e : Link4D (cube4 M)),
      SiteNear4D (cube4 M) r_loc
        (idxSite (cube4 M) (cellIdx a_m n (fun k ↦ x k.succ.succ) j)) e.1 →
      ¬ ballLinkPred M r_pair σ₀ e)
    (hsep_4R : ∀ i j : Fin n, i ≠ j →
      4 * R_m + 3 ≤ torusInfDist M
        (idxSite (cube4 M) (cellIdx a_m n (fun k ↦ x k.succ.succ) i))
        (idxSite (cube4 M) (cellIdx a_m n (fun k ↦ x k.succ.succ) j)))
    (hcollar_disj : ∀ (j : Fin n) (e : Link4D (cube4 M)),
      torusInfDist M σ₀ e.1 ≤ r_pair + 2 →
      ¬ ballLinkPred M (2 * R_m)
          (idxSite (cube4 M) (cellIdx a_m n (fun k ↦ x k.succ.succ) j)) e) :
    let φ_m : FullChannelIdx4D → Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
      fun α ↦ centredShiftScale s (c_amp α * a_m⁻¹ ^ p_uv α) β (cube4 M) (ψ α)
    let σ_L := idxSite (cube4 M) (cellIdx a_m (n + 2) x 0)
    let σ_R := idxSite (cube4 M) (cellIdx a_m (n + 2) x 1)
    let y_ctr : SpacetimeN (n + 1) := Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)
    let y_spec : SpacetimeN n := fun j ↦ x j.succ.succ
    let σ_C := idxSite (cube4 M) (cellIdx a_m (n + 1) y_ctr 0)
    let σ_S : Fin n → Site4D (cube4 M) := fun j ↦ idxSite (cube4 M) (cellIdx a_m n y_spec j)
    let D_op : (Link4D (cube4 M) → G_sc) → ℂ :=
      mcboBallCondOPEDefect G_sc s β M r_pair σ₀
        (φ_m (embedTag4D a)) σ_L (φ_m (embedTag4D b)) σ_R
        c_id K_ord c_ope_z (fun k_idx ↦ φ_m (ope_idx k_idx)) σ_C
    Continuous D_op ∧
    ‖((latticeMixedSiteCorr s β (cube4 M) a_m (n + 2)
          (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
            (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i)) x : ℝ) : ℂ) -
      (c_id * ((latticeMixedSiteCorr s β (cube4 M) a_m n (fun j ↦ φ_m (γs j)) y_spec : ℝ) : ℂ) +
        ∑ k_idx : Fin K_ord, c_ope_z k_idx *
          ((latticeMixedSiteCorr s β (cube4 M) a_m (n + 1)
            (fun i ↦ φ_m ((Fin.cons (ope_idx k_idx) γs :
              Fin (n + 1) → FullChannelIdx4D) i)) y_ctr : ℝ) : ℂ))‖ ≤
      2 * ymExpect4D G_sc s β (cube4 M)
        (fun W ↦ (∏ j : Fin n, (|c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j))) * ‖D_op W‖ *
          ∏ j : Fin n, |annulusCondCentred G_sc s β M R_m (ψ (γs j)) (σ_S j) W|) := by
  intro φ_m σ_L σ_R y_ctr y_spec σ_C σ_S D_op
  have hφ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M)), Continuous (φ_m α σ) :=
    fun α σ ↦ continuous_const.mul ((hψ_cont α σ).sub continuous_const)
  have hD_cont : Continuous D_op := by
    unfold D_op mcboBallCondOPEDefect
    refine ((Complex.continuous_ofReal.comp
      (continuous_ballCondExpect G_sc hs_cont β M r_pair σ₀
        ((hφ_cont (embedTag4D a) σ_L).mul (hφ_cont (embedTag4D b) σ_R))).2).sub
      continuous_const).sub (continuous_finsetSum Finset.univ fun k_idx _ ↦ ?_)
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_ballCondExpect G_sc hs_cont β M r_pair σ₀
        (hφ_cont (ope_idx k_idx) σ_C)).2)
  refine ⟨hD_cont, ?_⟩
  have hspec_ext : ∀ (j : Fin n) (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r_pair σ₀ e → U₁ e = U₂ e) →
      φ_m (γs j) (σ_S j) U₁ = φ_m (γs j) (σ_S j) U₂ := by
    intro j U₁ U₂ hU
    dsimp only [φ_m, centredShiftScale, aff]
    congr 1; congr 1
    exact hψ_loc (γs j) (σ_S j) U₁ U₂ fun e hnear ↦ hU e (hsep_S j e hnear)
  have hlhs_eq :
      ((latticeMixedSiteCorr s β (cube4 M) a_m (n + 2)
          (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
            (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i)) x : ℝ) : ℂ) -
        (c_id *
            ((latticeMixedSiteCorr s β (cube4 M) a_m n
              (fun j ↦ φ_m (γs j)) y_spec : ℝ) : ℂ) +
          ∑ k_idx : Fin K_ord, c_ope_z k_idx *
            ((latticeMixedSiteCorr s β (cube4 M) a_m (n + 1)
              (fun i ↦ φ_m ((Fin.cons (ope_idx k_idx) γs :
                Fin (n + 1) → FullChannelIdx4D) i)) y_ctr : ℝ) : ℂ)) =
      ((ymExpect4D G_sc s β (cube4 M)
          (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) -
        (c_id * ((ymExpect4D G_sc s β (cube4 M)
            (fun U ↦ ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) +
          ∑ k_idx : Fin K_ord, c_ope_z k_idx *
            ((ymExpect4D G_sc s β (cube4 M)
              (fun U ↦ φ_m (ope_idx k_idx) σ_C U *
                ∏ j : Fin n, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ)) := by
    have hA : latticeMixedSiteCorr s β (cube4 M) a_m (n + 2)
        (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
          (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i)) x =
        ymExpect4D G_sc s β (cube4 M)
          (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      refine congrArg _ (funext fun U ↦ ?_)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (mul_assoc _ _ _).symm
    have hC : ∀ k_idx : Fin K_ord,
        latticeMixedSiteCorr s β (cube4 M) a_m (n + 1)
          (fun i ↦ φ_m ((Fin.cons (ope_idx k_idx) γs :
            Fin (n + 1) → FullChannelIdx4D) i)) y_ctr =
        ymExpect4D G_sc s β (cube4 M)
          (fun U ↦ φ_m (ope_idx k_idx) σ_C U *
            ∏ j : Fin n, φ_m (γs j) (σ_S j) U) := fun k_idx ↦ by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      refine congrArg _ (funext fun U ↦ ?_)
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl
    rw [hA]; simp only [hC]; rfl
  rw [hlhs_eq, latticeMixedSiteCorrSites_ope_eq_spectator_ballCondOPEDefect
    hs_cont β σ₀ σ_L σ_R σ_C σ_S
    (φ_m (embedTag4D a)) (φ_m (embedTag4D b))
    (fun k_idx ↦ φ_m (ope_idx k_idx)) (fun j ↦ φ_m (γs j))
    c_id c_ope_z
    (hφ_cont (embedTag4D a) σ_L) (hφ_cont (embedTag4D b) σ_R)
    (fun k_idx ↦ hφ_cont (ope_idx k_idx) σ_C)
    (fun j ↦ hφ_cont (γs j) (σ_S j)) hspec_ext]
  set G_ext : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ ∏ j : Fin n, φ_m (γs j) (σ_S j) U
  set X_ann : Fin n → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun j ↦ annulusCondCentred G_sc s β M R_m (ψ (γs j)) (σ_S j)
  set S_amp : ℝ := ∏ j : Fin n, (c_amp (γs j) * a_m⁻¹ ^ p_uv (γs j))
  set A_scale : ℝ := ∏ j : Fin n, (|c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j))
  have hA_scale_eq : |S_amp| = A_scale := by
    dsimp only [S_amp, A_scale]
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha_pos) _)]
  have hD_collar : ∀ {W₁ W₂ : Link4D (cube4 M) → G_sc},
      (∀ e : Link4D (cube4 M), torusInfDist M σ₀ e.1 ≤ r_pair + 2 → W₁ e = W₂ e) →
      D_op W₁ = D_op W₂ := fun hW ↦
    mcboBallCondOPEDefect_congr_collar_wc s β σ₀ σ_L σ_R σ_C
      (φ_m (embedTag4D a)) (φ_m (embedTag4D b))
      (fun k_idx ↦ φ_m (ope_idx k_idx)) c_id c_ope_z
      (fun U₁ U₂ hU ↦ by
        dsimp only [φ_m, centredShiftScale, aff]; congr 2
        exact hψ_loc (embedTag4D a) σ_L U₁ U₂ fun e hn ↦ hU e (hsep_L e hn))
      (fun U₁ U₂ hU ↦ by
        dsimp only [φ_m, centredShiftScale, aff]; congr 2
        exact hψ_loc (embedTag4D b) σ_R U₁ U₂ fun e hn ↦ hU e (hsep_R e hn))
      (fun k_idx U₁ U₂ hU ↦ by
        dsimp only [φ_m, centredShiftScale, aff]; congr 2
        exact hψ_loc (ope_idx k_idx) σ_C U₁ U₂ fun e hn ↦ hU e (hsep_C e hn)) hW
  have hcond_part : ∀ (H_ext : (Link4D (cube4 M) → G_sc) → ℝ),
      Continuous H_ext →
      (∀ W₁ W₂, (∀ e, torusInfDist M σ₀ e.1 ≤ r_pair + 2 → W₁ e = W₂ e) →
        H_ext W₁ = H_ext W₂) →
      (∀ W, |H_ext W| ≤ ‖D_op W‖) →
      |ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * H_ext U)| ≤
        ymExpect4D G_sc s β (cube4 M) (fun W ↦ A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|) := by
    intro H_ext hH_c hH_col hH_le
    have hG_pull : (fun U ↦ G_ext U * H_ext U) =
        fun U ↦ S_amp * (H_ext U * ∏ j : Fin n, centred s β (cube4 M) (ψ (γs j)) (σ_S j) U) := by
      funext U
      dsimp only [G_ext, φ_m, centredShiftScale, aff, centred, S_amp]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hG_pull, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc s β (cube4 M),
      ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod G_sc hs_cont β
        hR1 hr_le σ_S hsep_4R H_ext hH_c
        (fun j U₁ U₂ hU ↦ hH_col U₁ U₂ fun e he_col ↦ hU e (hcollar_disj j e he_col))
        (fun j ↦ ψ (γs j)) (fun j σ ↦ hψ_cont (γs j) σ)
        (fun j σ U₁ U₂ hU ↦ hψ_loc (γs j) σ U₁ U₂ hU),
      abs_mul, hA_scale_eq]
    have hX_c : Continuous (fun W ↦ ∏ j : Fin n, |X_ann j W|) :=
      continuous_finsetProd _ fun j _ ↦
        (continuous_annulusCondCentred G_sc hs_cont β (hψ_cont (γs j)) (σ_S j)).abs
    have hHX_c : Continuous (fun W ↦ H_ext W * ∏ j : Fin n, X_ann j W) :=
      hH_c.mul (continuous_finsetProd _ fun j _ ↦
        continuous_annulusCondCentred G_sc hs_cont β (hψ_cont (γs j)) (σ_S j))
    have hmaj_c : Continuous (fun W ↦ ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|) :=
      hD_cont.norm.mul hX_c
    have habs_ym : |ymExpect4D G_sc s β (cube4 M) (fun W ↦ H_ext W * ∏ j : Fin n, X_ann j W)| ≤
        ymExpect4D G_sc s β (cube4 M) (fun W ↦ ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|) := by
      have hpt_le : ∀ W, |H_ext W * ∏ j : Fin n, X_ann j W| ≤
          ‖D_op W‖ * ∏ j : Fin n, |X_ann j W| := fun W ↦ by
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right (hH_le W)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      refine abs_le.mpr ⟨?_, ymExpect4D_mono G_sc hs_cont β (cube4 M)
        hHX_c hmaj_c fun W ↦ (abs_le.mp (hpt_le W)).2⟩
      have hm := ymExpect4D_mono G_sc hs_cont β (cube4 M)
        (F := fun W ↦ -(‖D_op W‖ * ∏ j : Fin n, |X_ann j W|))
        hmaj_c.neg hHX_c fun W ↦ (abs_le.mp (hpt_le W)).1
      rwa [ymExpect4D_neg G_sc s β (cube4 M)] at hm
    have hA_nn : 0 ≤ A_scale := by rw [← hA_scale_eq]; exact abs_nonneg _
    have hm := mul_le_mul_of_nonneg_left habs_ym hA_nn
    rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc s β (cube4 M)] at hm
    exact hm.trans_eq (congrArg _ (funext fun _ ↦ by ring))
  have hre_bd := hcond_part (fun U ↦ (D_op U).re) (Complex.continuous_re.comp hD_cont)
    (fun _ _ hW ↦ congrArg Complex.re (hD_collar hW)) (fun W ↦ Complex.abs_re_le_norm (D_op W))
  have him_bd := hcond_part (fun U ↦ (D_op U).im) (Complex.continuous_im.comp hD_cont)
    (fun _ _ hW ↦ congrArg Complex.im (hD_collar hW)) (fun W ↦ Complex.abs_im_le_norm (D_op W))
  have htri := norm_add_le
    ((ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * (D_op U).re) : ℝ) : ℂ)
    (Complex.I * ((ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * (D_op U).im) : ℝ) : ℂ))
  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at htri
  exact (htri.trans (add_le_add hre_bd him_bd)).trans_eq (two_mul _).symm

private lemma annulus_ope_threeWay_expect_bound_wc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs_cont : Continuous s)
    {β a_m δ_eff M_mgf c_min B_good : ℝ}
    (ha_pos : 0 < a_m) (hM_mgf : 1 ≤ M_mgf) (hbg_nn : 0 ≤ B_good)
    {M R_m n : ℕ} [NeZero M] (hn_pos : 0 < n)
    (hR_inv : ∀ D : ℕ, ((R_m : ℝ)⁻¹) ^ D ≤ (24 : ℝ) ^ D * (a_m / δ_eff) ^ D)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (B_m : FullChannelIdx4D → ℝ) (hB_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_m α)
    (ψ : FullChannelIdx4D → Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M)), Continuous (ψ α σ))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (x v : Site4D (cube4 M))
      (U : Link4D (cube4 M) → G_sc), ψ α (x + v) (shiftConfig v U) = ψ α x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (U : Link4D (cube4 M) → G_sc), |ψ α 0 U| ≤ B_m α)
    (γs : Fin n → FullChannelIdx4D) (σ_S : Fin n → Site4D (cube4 M))
    (hm_sp_p : ∀ j : Fin n,
      2 * |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) ≤ Real.exp (c_min / (2 * (n : ℝ)) / a_m))
    (hm_sp_B : ∀ j : Fin n, B_m (γs j) ≤ Real.exp (c_min / (2 * (n : ℝ)) / a_m))
    (D_op : (Link4D (cube4 M) → G_sc) → ℂ) (hD_cont : Continuous D_op)
    (G_b G_joint : Set (Link4D (cube4 M) → G_sc))
    (hGb_meas : MeasurableSet G_b) (hGj_meas : MeasurableSet G_joint)
    (hD_good : ∀ W ∈ G_b, ‖D_op W‖ ≤ B_good)
    (hD_bad : ∀ W : Link4D (cube4 M) → G_sc, ‖D_op W‖ ≤ Real.exp (c_min / a_m))
    (Y : Fin n → (Link4D (cube4 M) → G_sc) → ℝ)
    (hY_nn : ∀ (j : Fin n), ∀ W ∈ G_joint, 0 ≤ Y j W)
    (hmaj : ∀ (j : Fin n), ∀ W ∈ G_joint,
      |annulusCondCentred G_sc s β M R_m (ψ (γs j)) (σ_S j) W| ≤
        c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j)) * (Y j W) ^ (L_weib (γs j)))
    (hY_int : Integrable
      (fun U ↦ wilsonBoltzmann4D s β U * G_joint.indicator (fun W ↦ Real.exp (∑ j, Y j W)) U)
      (linkHaar4D G_sc (cube4 M)))
    (hY_mgf : ymExpect4D G_sc s β (cube4 M)
      (G_joint.indicator (fun W ↦ Real.exp (∑ j, Y j W))) ≤ M_mgf ^ n) :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
    ymExpect4D G_sc s β (cube4 M)
        (fun W ↦ (∏ j : Fin n, (|c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j))) * ‖D_op W‖ *
          ∏ j : Fin n, |annulusCondCentred G_sc s β M R_m (ψ (γs j)) (σ_S j) W|) ≤
      B_good * (∏ j : Fin n, |c_amp (γs j)| * C_loc (γs j) * δ_eff⁻¹ ^ p_uv (γs j)) +
        Real.exp (2 * c_min / a_m) *
          ymExpect4D G_sc s β (cube4 M) (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) +
        Real.exp (2 * c_min / a_m) *
          ymExpect4D G_sc s β (cube4 M) (G_bᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
  intro C_loc
  set A_scale : ℝ := ∏ j : Fin n, (|c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j))
  set X_ann : Fin n → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun j ↦ annulusCondCentred G_sc s β M R_m (ψ (γs j)) (σ_S j)
  have hA_nn : 0 ≤ A_scale := Finset.prod_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
  have hsp_worst : ∀ W : Link4D (cube4 M) → G_sc,
      A_scale * (∏ j : Fin n, |X_ann j W|) ≤ Real.exp (c_min / a_m) := by
    intro W
    have hfac : ∀ j : Fin n,
        |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) * |X_ann j W| ≤
          Real.exp ((c_min / (n : ℝ)) / a_m) := fun j ↦ by
      have hXj := abs_annulusCondCentred_le_two_mul_wc hs_cont β M R_m
        (hψ_cont (γs j)) (hψ_shift (γs j)) (hB_nn (γs j)) (hψ_bdd (γs j)) (σ_S j) W
      have hm1 := mul_le_mul (hm_sp_p j) (hm_sp_B j) (hB_nn (γs j)) (Real.exp_pos _).le
      rw [← Real.exp_add] at hm1
      have heq_r : c_min / (2 * (n : ℝ)) / a_m + c_min / (2 * (n : ℝ)) / a_m =
          (c_min / (n : ℝ)) / a_m := by ring
      rw [heq_r] at hm1
      have hca_nn : 0 ≤ |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) :=
        mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
      calc |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) * |X_ann j W|
          ≤ |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) * (2 * B_m (γs j)) :=
            mul_le_mul_of_nonneg_left hXj hca_nn
        _ = (2 * |c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j)) * B_m (γs j) := by ring
        _ ≤ Real.exp ((c_min / (n : ℝ)) / a_m) := hm1
    calc A_scale * (∏ j : Fin n, |X_ann j W|)
        = ∏ j : Fin n, (|c_amp (γs j)| * a_m⁻¹ ^ p_uv (γs j) * |X_ann j W|) := by
            dsimp only [A_scale]; rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ _j : Fin n, Real.exp ((c_min / (n : ℝ)) / a_m) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
              (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)) (abs_nonneg _))
            fun j _ ↦ hfac j
      _ = Real.exp (c_min / a_m) := by
          rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
          field_simp [hn_ne]
  set C_pre : ℝ := ∏ j : Fin n,
    (c_weib (γs j) * (L_weib (γs j) : ℝ) ^ (L_weib (γs j))) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j))
  have hC_pre_nn : 0 ≤ C_pre := Finset.prod_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hc_weib (γs j)) (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R_m)) _)
  have hbac_nn : 0 ≤ B_good * A_scale * C_pre :=
    mul_nonneg (mul_nonneg hbg_nn hA_nn) hC_pre_nn
  have hgood_weib : ∀ W ∈ G_joint,
      ∏ j : Fin n, |X_ann j W| ≤ C_pre * Real.exp (∑ j : Fin n, Y j W) := by
    intro W hW
    have h1 : (∏ j : Fin n, |X_ann j W|) ≤
        ∏ j : Fin n, (c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j)) *
          (Y j W) ^ (L_weib (γs j))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hmaj j W hW
    have h2 : (∏ j : Fin n, (c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j)) *
          (Y j W) ^ (L_weib (γs j)))) =
        (∏ j : Fin n, c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j))) *
          (∏ j : Fin n, (Y j W) ^ (L_weib (γs j))) := Finset.prod_mul_distrib
    have h3 := prod_pow_le_prod_self_pow_mul_exp_sum
      (fun j ↦ L_weib (γs j)) (fun j ↦ Y j W) (fun j ↦ hY_nn j W hW)
    have hcr_nn : 0 ≤ ∏ j : Fin n, c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j)) :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (hc_weib (γs j))
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R_m)) _)
    have hC_eq : (∏ j : Fin n, c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j))) *
        (∏ j : Fin n, (L_weib (γs j) : ℝ) ^ (L_weib (γs j))) = C_pre := by
      dsimp only [C_pre]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    calc (∏ j : Fin n, |X_ann j W|)
        ≤ (∏ j : Fin n, c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j))) *
            (∏ j : Fin n, (Y j W) ^ (L_weib (γs j))) := by rwa [h2] at h1
      _ ≤ (∏ j : Fin n, c_weib (γs j) * ((R_m : ℝ)⁻¹) ^ (p_uv (γs j))) *
            ((∏ j : Fin n, (L_weib (γs j) : ℝ) ^ (L_weib (γs j))) *
              Real.exp (∑ j : Fin n, Y j W)) := mul_le_mul_of_nonneg_left h3 hcr_nn
      _ = C_pre * Real.exp (∑ j : Fin n, Y j W) := by rw [← mul_assoc, hC_eq]
  have hpt_3way : ∀ W : Link4D (cube4 M) → G_sc,
      A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W| ≤
        (B_good * A_scale * C_pre) *
            G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U)) W +
          Real.exp (2 * c_min / a_m) * G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) W +
          Real.exp (2 * c_min / a_m) * G_bᶜ.indicator (fun _ ↦ (1 : ℝ)) W := by
    intro W
    by_cases hJ : W ∈ G_joint
    · by_cases hB : W ∈ G_b
      · have hi1 : G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U)) W =
            Real.exp (∑ j : Fin n, Y j W) := Set.indicator_of_mem hJ _
        have hi2 : G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 0 :=
          Set.indicator_of_notMem (not_not.mpr hJ) _
        have hi3 : G_bᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 0 :=
          Set.indicator_of_notMem (not_not.mpr hB) _
        rw [hi1, hi2, hi3, mul_zero, add_zero, add_zero]
        calc A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|
            = (‖D_op W‖ * A_scale) * ∏ j : Fin n, |X_ann j W| := by ring
          _ ≤ (B_good * A_scale) * (C_pre * Real.exp (∑ j : Fin n, Y j W)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hD_good W hB) hA_nn) (hgood_weib W hJ)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hbg_nn hA_nn)
          _ = (B_good * A_scale * C_pre) * Real.exp (∑ j : Fin n, Y j W) := by ring
      · have hi3 : G_bᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 1 :=
          Set.indicator_of_mem (Set.mem_compl hB) _
        rw [hi3, mul_one]
        have hbad : A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W| ≤
            Real.exp (2 * c_min / a_m) := by
          have hm := mul_le_mul (hD_bad W) (hsp_worst W)
            (mul_nonneg hA_nn (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
            (Real.exp_pos _).le
          rw [← Real.exp_add] at hm
          calc A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|
              = ‖D_op W‖ * (A_scale * ∏ j : Fin n, |X_ann j W|) := by ring
            _ ≤ Real.exp (c_min / a_m + c_min / a_m) := hm
            _ = Real.exp (2 * c_min / a_m) := congrArg Real.exp (by ring)
        have h1_nn : 0 ≤ (B_good * A_scale * C_pre) *
            G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U)) W :=
          mul_nonneg hbac_nn (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
        have h2_nn : 0 ≤ Real.exp (2 * c_min / a_m) *
            G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) W :=
          mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)
        linarith only [hbad, h1_nn, h2_nn]
    · have hi2 : G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 1 :=
        Set.indicator_of_mem (Set.mem_compl hJ) _
      rw [hi2, mul_one]
      have hbad : A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W| ≤
          Real.exp (2 * c_min / a_m) := by
        have hm := mul_le_mul (hD_bad W) (hsp_worst W)
          (mul_nonneg hA_nn (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
          (Real.exp_pos _).le
        rw [← Real.exp_add] at hm
        calc A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|
            = ‖D_op W‖ * (A_scale * ∏ j : Fin n, |X_ann j W|) := by ring
          _ ≤ Real.exp (c_min / a_m + c_min / a_m) := hm
          _ = Real.exp (2 * c_min / a_m) := congrArg Real.exp (by ring)
      have h1_nn : 0 ≤ (B_good * A_scale * C_pre) *
          G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U)) W :=
        mul_nonneg hbac_nn (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
      have h3_nn : 0 ≤ Real.exp (2 * c_min / a_m) *
          G_bᶜ.indicator (fun _ ↦ (1 : ℝ)) W :=
        mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)
      linarith only [hbad, h1_nn, h3_nn]
  have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_cont β
  have hint_ind : ∀ S : Set (Link4D (cube4 M) → G_sc), MeasurableSet S →
      Integrable (fun W ↦ wilsonBoltzmann4D s β W * S.indicator (fun _ ↦ (1 : ℝ)) W)
        (linkHaar4D G_sc (cube4 M)) := by
    intro S hS
    refine (hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
      (hB_cont.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hS))
      (Eventually.of_forall fun W ↦ ?_)
    have hw : 0 < wilsonBoltzmann4D s β W := Real.exp_pos _
    by_cases hW : W ∈ S
    · rw [Set.indicator_of_mem hW, mul_one, Real.norm_eq_abs, abs_of_pos hw]
    · rw [Set.indicator_of_notMem hW, mul_zero, norm_zero]; exact hw.le
  have hexp_3way :
      ymExpect4D G_sc s β (cube4 M) (fun W ↦ A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|) ≤
        (B_good * A_scale * C_pre) *
            ymExpect4D G_sc s β (cube4 M)
              (G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U))) +
          Real.exp (2 * c_min / a_m) *
            ymExpect4D G_sc s β (cube4 M) (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) +
          Real.exp (2 * c_min / a_m) *
            ymExpect4D G_sc s β (cube4 M) (G_bᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
    unfold ymExpect4D
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hcL : Continuous (fun W : Link4D (cube4 M) → G_sc ↦
        wilsonBoltzmann4D s β W * (A_scale * ‖D_op W‖ * ∏ j : Fin n, |X_ann j W|)) :=
      hB_cont.mul ((continuous_const.mul hD_cont.norm).mul
        (continuous_finsetProd Finset.univ fun j _ ↦
          (continuous_annulusCondCentred G_sc hs_cont β (R := R_m)
            (hψ_cont (γs j)) (σ_S j)).abs))
    have hintL := integrable_continuous_linkHaar4D G_sc hcL
    have hintR1 := hY_int.const_mul (B_good * A_scale * C_pre)
    have hintR2 := (hint_ind G_jointᶜ hGj_meas.compl).const_mul (Real.exp (2 * c_min / a_m))
    have hintR3 := (hint_ind G_bᶜ hGb_meas.compl).const_mul (Real.exp (2 * c_min / a_m))
    have hm := integral_mono hintL ((hintR1.add hintR2).add hintR3) fun W ↦
      (mul_le_mul_of_nonneg_left (hpt_3way W) (Real.exp_pos _).le).trans_eq
        (by dsimp only [Pi.add_apply, wilsonBoltzmann4D]; ring)
    have e1 := integral_add (hintR1.add hintR2) hintR3
    dsimp only [Pi.add_apply] at hm e1
    rwa [e1, integral_add hintR1 hintR2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
  have hgood_cancel : A_scale * C_pre * M_mgf ^ n ≤
      ∏ j : Fin n, |c_amp (γs j)| * C_loc (γs j) * δ_eff⁻¹ ^ p_uv (γs j) := by
    have hMn : M_mgf ^ n = ∏ _j : Fin n, M_mgf := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcomb : A_scale * C_pre * M_mgf ^ n =
        ∏ j : Fin n, (|c_amp (γs j)| * (c_weib (γs j) * M_mgf *
          (L_weib (γs j) : ℝ) ^ (L_weib (γs j)))) *
          (a_m⁻¹ ^ p_uv (γs j) * ((R_m : ℝ)⁻¹) ^ p_uv (γs j)) := by
      dsimp only [A_scale, C_pre]
      rw [hMn, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hcomb]
    refine Finset.prod_le_prod₀ (fun j _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg (hc_weib (γs j)) (zero_le_one.trans hM_mgf))
          (pow_nonneg (Nat.cast_nonneg _) _)))
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)
          (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R_m)) _))) fun j _ ↦ ?_
    have hcancel_a : a_m⁻¹ ^ p_uv (γs j) * ((24 : ℝ) ^ p_uv (γs j) *
        (a_m / δ_eff) ^ p_uv (γs j)) =
        (24 : ℝ) ^ p_uv (γs j) * δ_eff⁻¹ ^ p_uv (γs j) := by
      rw [div_eq_mul_inv, mul_pow]
      have ha_pow : a_m⁻¹ ^ p_uv (γs j) * a_m ^ p_uv (γs j) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ ha_pos.ne', one_pow]
      calc a_m⁻¹ ^ p_uv (γs j) * ((24 : ℝ) ^ p_uv (γs j) *
            (a_m ^ p_uv (γs j) * δ_eff⁻¹ ^ p_uv (γs j)))
          = (24 : ℝ) ^ p_uv (γs j) *
              (a_m⁻¹ ^ p_uv (γs j) * a_m ^ p_uv (γs j)) * δ_eff⁻¹ ^ p_uv (γs j) := by ring
        _ = (24 : ℝ) ^ p_uv (γs j) * δ_eff⁻¹ ^ p_uv (γs j) := by rw [ha_pow, mul_one]
    have hpref_nn : 0 ≤ |c_amp (γs j)| * (c_weib (γs j) * M_mgf *
        (L_weib (γs j) : ℝ) ^ (L_weib (γs j))) :=
      mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg (hc_weib (γs j)) (zero_le_one.trans hM_mgf))
          (pow_nonneg (Nat.cast_nonneg _) _))
    calc (|c_amp (γs j)| * (c_weib (γs j) * M_mgf *
            (L_weib (γs j) : ℝ) ^ (L_weib (γs j)))) *
            (a_m⁻¹ ^ p_uv (γs j) * ((R_m : ℝ)⁻¹) ^ p_uv (γs j))
        ≤ (|c_amp (γs j)| * (c_weib (γs j) * M_mgf *
            (L_weib (γs j) : ℝ) ^ (L_weib (γs j)))) *
            (a_m⁻¹ ^ p_uv (γs j) * ((24 : ℝ) ^ p_uv (γs j) *
              (a_m / δ_eff) ^ p_uv (γs j))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hR_inv (p_uv (γs j)))
              (pow_nonneg (inv_nonneg.mpr ha_pos.le) _)) hpref_nn
      _ = |c_amp (γs j)| * C_loc (γs j) * δ_eff⁻¹ ^ p_uv (γs j) := by
          rw [hcancel_a]; dsimp only [C_loc]; ring
  have hgood_term : (B_good * A_scale * C_pre) *
      ymExpect4D G_sc s β (cube4 M)
        (G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U))) ≤
      B_good * (∏ j : Fin n, |c_amp (γs j)| * C_loc (γs j) * δ_eff⁻¹ ^ p_uv (γs j)) := by
    calc (B_good * A_scale * C_pre) *
            ymExpect4D G_sc s β (cube4 M)
              (G_joint.indicator (fun U ↦ Real.exp (∑ j : Fin n, Y j U)))
        ≤ (B_good * A_scale * C_pre) * M_mgf ^ n :=
          mul_le_mul_of_nonneg_left hY_mgf hbac_nn
      _ = B_good * (A_scale * C_pre * M_mgf ^ n) := by ring
      _ ≤ B_good * (∏ j : Fin n, |c_amp (γs j)| * C_loc (γs j) * δ_eff⁻¹ ^ p_uv (γs j)) :=
          mul_le_mul_of_nonneg_left hgood_cancel hbg_nn
  exact hexp_3way.trans (add_le_add (add_le_add hgood_term le_rfl) le_rfl)

/-- **`WC4b` (`idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect`):**
    Upgrades `MCBO3` simultaneously to Round-R9 arbitrary `p_uv`, Round-R7 sub-exponential
    `B_raw`, and Round-R10 `OPERemainderExponent4D`, while **eliminating both `hM_spec` and the
    existential datum `C_ope` completely**:
    - Surrounding all `n` spectators by thick annuli of `z`-independent parameter
      `δ_eff := min (δ_spec / 2) r_UV` (`R_m = uvAnnulusRadius δ_eff a_m`) keeps every spectator
      `(2 * R_m)`-ball strictly disjoint from the midpoint `(r_pair + 2)`-collar (`15 / 32 < 1 / 2`)
      and pairwise `(4 * R_m + 3)`-separated.
    - Conditioning the spectators via `WC4a` BEFORE taking absolute values cancels `a_m⁻¹ ^ p_uv`
      against `R_m⁻¹ ^ p_uv` on `G_joint ∩ G_ball` (`WJMC1`), while `hB_sub` is absorbed by
      `exp(-γ_lf * R_m)` and `exp(-γ_lf * r_pair)` on `G_jointᶜ ∪ G_ballᶜ`. -/
theorem idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect
    {E_ope : OPERemainderExponent4D}
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf r_UV r_base : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hrmax_zero :
      Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc), |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (C_ball : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → Spacetime4 → ℝ)
    (hball_ope : ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ z : Spacetime4) (ρ : ℝ),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
        (C_lf_ball : ℝ) (ε_ball : ℕ → ℝ),
        0 ≤ C_lf_ball ∧ Tendsto ε_ball atTop (𝓝 0) ∧
        (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
        ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
          let σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
              ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
            C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ))) ∧
          ∀ (u_L u_R : Spacetime4),
            euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            ∀ W ∈ G_ball m_idx,
              ‖mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                  (φ_m (embedTag4D a)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋))
                  (φ_m (embedTag4D b)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋))
                  (cid_G a b z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                  (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx))
                  (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋)) W‖ ≤
                max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                  |ε_ball m_idx|) :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
    let M_spec_weib : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n γs δ_spec ↦
      ∏ j : Fin n, |c_amp (γs j)| * C_loc (γs j) * (min (δ_spec / 2) r_UV)⁻¹ ^ (p_uv (γs j))
    let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
      fun a b K_ord n γs x₀ δ_spec ↦
        2 * max 0 (C_ball a b K_ord x₀) * M_spec_weib n γs δ_spec
    ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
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
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                  (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_G a b z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
              |ε_ope m_idx| := by
  intro C_loc M_spec_weib C_ope a b K_ord n γs x₀ z δ_spec ρ _R_pkt
    hδ_pos _hRpkt hz_pos hz_min hρ_pos h4ρ hρ_pow
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have hz_spec : euclidNorm4 z ≤ δ_spec / 2 := hz_min.trans (min_le_right _ _)
  obtain ⟨G_ball, C_lf_ball, ε_ball, hClf_ball_nn, hε_ball_zero, hG_ball_meas, hev_ball⟩ :=
    hball_ope a b K_ord x₀ z ρ hz_pos (hz_min.trans (min_le_left _ _)) hρ_pos h4ρ hρ_pow
  set δ_eff : ℝ := min (δ_spec / 2) r_UV
  have hδ_eff_pos : 0 < δ_eff := lt_min (half_pos hδ_pos) hr_uv
  have hδ_eff_le_half : δ_eff ≤ δ_spec / 2 := min_le_left _ _
  have hδ_eff_le_uv : δ_eff ≤ r_UV := min_le_right _ _
  have hC_loc_nn : ∀ α : FullChannelIdx4D, 0 ≤ C_loc α := fun α ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hc_weib α) (zero_le_one.trans hM_mgf))
      (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _)
  have hMspec_nn : 0 ≤ M_spec_weib n γs δ_spec :=
    Finset.prod_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (abs_nonneg _) (hC_loc_nn (γs j)))
      (pow_nonneg (inv_nonneg.mpr hδ_eff_pos.le) _)
  have hCope_nn : 0 ≤ C_ope a b K_ord n γs x₀ δ_spec :=
    mul_nonneg (mul_nonneg zero_le_two (le_max_left 0 _)) hMspec_nn
  have hev_small_z : ∀ᶠ m : ℕ in atTop,
      (16 * (r_max_sc m + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ euclidNorm4 z := by
    have hlim : Tendsto (fun m : ℕ ↦
        16 * ((r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) +
          64 * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
      have h1 := (hrmax_zero.const_mul 16).add (hsp.2.2.2.const_mul 64)
      rwa [mul_zero, mul_zero, add_zero] at h1
    filter_upwards [hlim.eventually (Iic_mem_nhds hz_pos)] with m hm
    push_cast; linarith
  have hev_box : ∀ᶠ m : ℕ in atTop,
      max (8 * euclidNorm4 z) (4 * δ_spec) ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hir.eventually_ge_atTop _
  have hev_rp_lb : ∀ᶠ m : ℕ in atTop, 16 * twoLoopSpacing ℓ_conf M₁ m ≤ 5 * euclidNorm4 z := by
    have h1 := hsp.2.2.2.const_mul 16
    rw [mul_zero] at h1
    exact h1.eventually (Iic_mem_nhds (mul_pos (by norm_num) hz_pos))
  have hexp_neg_zero : ∀ {κ : ℝ}, 0 < κ →
      Tendsto (fun m : ℕ ↦ Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m))) atTop (𝓝 0) := by
    intro κ hκ
    have hev := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 1 1 hκ
    refine squeeze_zero' (Eventually.of_forall fun m ↦ (Real.exp_pos _).le) ?_ hsp.2.2.2
    filter_upwards [hev] with m hm
    have ha_m : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    simp only [one_mul, pow_one] at hm
    have h1 := mul_le_mul_of_nonneg_right hm
      (mul_nonneg ha_m.le (Real.exp_pos (-(κ / twoLoopSpacing ℓ_conf M₁ m))).le)
    have hlhs : (twoLoopSpacing ℓ_conf M₁ m)⁻¹ *
        (twoLoopSpacing ℓ_conf M₁ m * Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m))) =
        Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m)) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha_m.ne', one_mul]
    have hrhs : Real.exp (κ / twoLoopSpacing ℓ_conf M₁ m) *
        (twoLoopSpacing ℓ_conf M₁ m * Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m))) =
        twoLoopSpacing ℓ_conf M₁ m := by
      have he : Real.exp (κ / twoLoopSpacing ℓ_conf M₁ m) *
          Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp (κ / twoLoopSpacing ℓ_conf M₁ m) *
            (twoLoopSpacing ℓ_conf M₁ m * Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m)))
          = twoLoopSpacing ℓ_conf M₁ m *
              (Real.exp (κ / twoLoopSpacing ℓ_conf M₁ m) *
                Real.exp (-(κ / twoLoopSpacing ℓ_conf M₁ m))) := by ring
        _ = twoLoopSpacing ℓ_conf M₁ m := by rw [he, mul_one]
    rwa [hlhs, hrhs] at h1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- Case `n = 0`: zero spectators (`G_ext ≡ 1`, `M_spec_weib 0 = 1`).
    set c_min0 : ℝ := γ_lf * euclidNorm4 z / 6
    have hc_min0 : 0 < c_min0 := div_pos (mul_pos hγ_lf hz_pos) (by norm_num)
    have hev_D := eventually_mcboBallCondOPEDefect_norm_le_exp_wc F_sc hℓ K β_sc p_uv c_amp B_raw
      hB_nn hB_sub ψ_sc hψ_cont hψ_shift hψ_bdd a b K_ord (opeBasis a b K_ord) (cid_G a b z)
      (fun k_idx ↦ wilsonC a b K_ord k_idx z) (mul_pos zero_lt_two hc_min0)
    let ε_ope : ℕ → ℝ := fun m ↦
      2 * |ε_ball m| + 2 * C_lf_ball * Real.exp (-(c_min0 / twoLoopSpacing ℓ_conf M₁ m))
    have hε_zero : Tendsto ε_ope atTop (𝓝 0) := by
      have h1 := (hε_ball_zero.abs).const_mul 2
      rw [abs_zero, mul_zero] at h1
      have h2 := (hexp_neg_zero hc_min0).const_mul (2 * C_lf_ball)
      rw [mul_zero] at h2
      have hs := h1.add h2
      rwa [add_zero] at hs
    refine ⟨ε_ope, hε_zero, ?_⟩
    filter_upwards [hev_ball, hev_small_z, hev_box, hev_rp_lb, hev_D] with
      m_idx hm_ball hm_small_z hm_box hm_rp hm_D
    intro M_m a_m φ_m x _hx_sh _hx_pkt hx_bl hx0 hx1 hx_sp_ctr _hx_sp_pair
    have ha_pos : 0 < a_m := hsp.1 m_idx
    set r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
    set σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
    set σ_L := idxSite (cube4 M_m) (cellIdx a_m 2 x 0)
    set σ_R := idxSite (cube4 M_m) (cellIdx a_m 2 x 1)
    set y_ctr : SpacetimeN 1 := Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)
    set y_spec : SpacetimeN 0 := fun j ↦ x j.succ.succ
    set σ_C := idxSite (cube4 M_m) (cellIdx a_m 1 y_ctr 0)
    set σ_S : Fin 0 → Site4D (cube4 M_m) := fun j ↦ idxSite (cube4 M_m) (cellIdx a_m 0 y_spec j)
    have hφ_cont : ∀ (α : FullChannelIdx4D) (σ : Site4D (cube4 M_m)), Continuous (φ_m α σ) :=
      fun α σ ↦ continuous_const.mul ((hψ_cont α m_idx σ).sub continuous_const)
    have hlhs_eq :
        ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m 2
            (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
              (Fin.cons (embedTag4D b) γs) : Fin 2 → FullChannelIdx4D) i)) x : ℝ) : ℂ) -
          (cid_G a b z *
              ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m 0
                (fun j ↦ φ_m (γs j)) y_spec : ℝ) : ℂ) +
            ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m 1
                (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                  Fin 1 → FullChannelIdx4D) i)) y_ctr : ℝ) : ℂ)) =
        ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
              ∏ j : Fin 0, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) -
          (cid_G a b z * ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
              (fun U ↦ ∏ j : Fin 0, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ) +
            ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
              ((ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
                (fun U ↦ φ_m (opeBasis a b K_ord k_idx) σ_C U *
                  ∏ j : Fin 0, φ_m (γs j) (σ_S j) U) : ℝ) : ℂ)) := by
      have hA : latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m 2
          (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
            (Fin.cons (embedTag4D b) γs) : Fin 2 → FullChannelIdx4D) i)) x =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            (fun U ↦ (φ_m (embedTag4D a) σ_L U * φ_m (embedTag4D b) σ_R U) *
              ∏ j : Fin 0, φ_m (γs j) (σ_S j) U) := by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        refine congrArg _ (funext fun U ↦ ?_)
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (mul_assoc _ _ _).symm
      have hC : ∀ k_idx : Fin K_ord,
          latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m 1
            (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
              Fin 1 → FullChannelIdx4D) i)) y_ctr =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            (fun U ↦ φ_m (opeBasis a b K_ord k_idx) σ_C U *
              ∏ j : Fin 0, φ_m (γs j) (σ_S j) U) := fun k_idx ↦ by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        refine congrArg _ (funext fun U ↦ ?_)
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl
      rw [hA]; simp only [hC]; rfl
    rw [hlhs_eq]
    have hstep1 := abs_ope_siteCorrSites_le_two_expect_ballCondOPEDefect (r_pair := r_pair)
      hs_cont (β_sc m_idx) σ₀ σ_L σ_R σ_C σ_S
      (φ_m (embedTag4D a)) (φ_m (embedTag4D b))
      (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx)) (fun j ↦ φ_m (γs j))
      (cid_G a b z) (fun k_idx ↦ wilsonC a b K_ord k_idx z)
      (hφ_cont (embedTag4D a) σ_L) (hφ_cont (embedTag4D b) σ_R)
      (fun k_idx ↦ hφ_cont (opeBasis a b K_ord k_idx) σ_C)
      (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    set D_op := mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
      (φ_m (embedTag4D a)) σ_L (φ_m (embedTag4D b)) σ_R
      (cid_G a b z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
      (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx)) σ_C
    set B_good : ℝ := max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
      |ε_ball m_idx|
    have hD_cont : Continuous D_op := by
      unfold D_op mcboBallCondOPEDefect
      refine ((Complex.continuous_ofReal.comp
        (continuous_ballCondExpect G_sc hs_cont (β_sc m_idx) M_m r_pair σ₀
          ((hφ_cont (embedTag4D a) σ_L).mul (hφ_cont (embedTag4D b) σ_R))).2).sub
        continuous_const).sub (continuous_finsetSum Finset.univ fun k_idx _ ↦ ?_)
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_ballCondExpect G_sc hs_cont (β_sc m_idx) M_m r_pair σ₀
          (hφ_cont (opeBasis a b K_ord k_idx) σ_C)).2)
    have hpt : ∀ W : Link4D (cube4 M_m) → G_sc,
        |∏ j : Fin 0, φ_m (γs j) (σ_S j) W| * ‖D_op W‖ ≤
          B_good + Real.exp (2 * c_min0 / a_m) *
            (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W := by
      intro W
      simp only [Finset.univ_eq_empty, Finset.prod_empty, abs_one, one_mul]
      by_cases hW : W ∈ G_ball m_idx
      · have hi0 : (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 0 :=
          Set.indicator_of_notMem (not_not.mpr hW) _
        rw [hi0, mul_zero, add_zero]
        exact hm_ball.2 (x 0) (x 1) hx0 hx1 W hW
      · have hi1 : (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W = 1 :=
          Set.indicator_of_mem (Set.mem_compl hW) _
        rw [hi1, mul_one]
        have hb_nn : 0 ≤ B_good := add_nonneg
          (mul_nonneg (le_max_left 0 _) (Real.rpow_nonneg hz_pos.le _)) (abs_nonneg _)
        have hd := hm_D r_pair σ₀ σ_L σ_R σ_C W
        linarith only [hb_nn, hd]
    have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
      unfold linkHaar4D; infer_instance
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m_idx) (cube4 M_m)
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m_idx)
    have hint_ind : Integrable
        (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
          (G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W)
        (linkHaar4D G_sc (cube4 M_m)) := by
      refine (hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
        (hB_cont.aestronglyMeasurable.mul
          (aestronglyMeasurable_const.indicator (hG_ball_meas m_idx).compl))
        (Eventually.of_forall fun W ↦ ?_)
      have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W := Real.exp_pos _
      by_cases hW : W ∈ (G_ball m_idx)ᶜ
      · rw [Set.indicator_of_mem hW, mul_one, Real.norm_eq_abs, abs_of_pos hw]
      · rw [Set.indicator_of_notMem hW, mul_zero, norm_zero]; exact hw.le
    have hexp_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
        (fun W ↦ |∏ j : Fin 0, φ_m (γs j) (σ_S j) W| * ‖D_op W‖) ≤
        B_good + Real.exp (2 * c_min0 / a_m) *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
            ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
      unfold ymExpect4D
      have h1 : B_good = (∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * B_good
          ∂linkHaar4D G_sc (cube4 M_m)) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) := by
        rw [integral_mul_const]; exact (mul_div_cancel_left₀ B_good hZ_pos.ne').symm
      rw [h1, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      have hcL : Continuous (fun W : Link4D (cube4 M_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W *
            (|∏ j : Fin 0, φ_m (γs j) (σ_S j) W| * ‖D_op W‖)) :=
        hB_cont.mul ((continuous_finsetProd Finset.univ fun j _ ↦ Fin.elim0 j).abs.mul
          hD_cont.norm)
      have hcR1 : Continuous (fun W : Link4D (cube4 M_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m_idx) W * B_good) :=
        hB_cont.mul continuous_const
      have hintL := integrable_continuous_linkHaar4D G_sc hcL
      have hintR1 := integrable_continuous_linkHaar4D G_sc hcR1
      have hintR2 := hint_ind.const_mul (Real.exp (2 * c_min0 / a_m))
      have hm := integral_mono hintL (hintR1.add hintR2) fun W ↦
        (mul_le_mul_of_nonneg_left (hpt W) (Real.exp_pos _).le).trans_eq
          (by dsimp only [Pi.add_apply, wilsonBoltzmann4D]; ring)
      dsimp only [Pi.add_apply] at hm
      rwa [integral_add hintR1 hintR2, integral_const_mul] at hm
    have hrp_ge : euclidNorm4 z / (2 * a_m) ≤ (r_pair : ℝ) := by
      have hfl : (13 * euclidNorm4 z / 16) / a_m - 1 ≤ (r_pair : ℝ) := by
        unfold r_pair mcboPairBallRadius
        have hlt := Nat.lt_floor_add_one ((13 * euclidNorm4 z / 16) / a_m)
        linarith only [hlt]
      have hm_rp' : 16 * a_m ≤ 5 * euclidNorm4 z := hm_rp
      have h1 : 1 ≤ (5 * euclidNorm4 z / 16) / a_m := by
        rw [le_div_iff₀ ha_pos]; linarith only [hm_rp']
      have hd : (13 * euclidNorm4 z / 16) / a_m - (5 * euclidNorm4 z / 16) / a_m =
          euclidNorm4 z / (2 * a_m) := by field_simp [ha_pos.ne']; ring
      linarith only [hfl, h1, hd]
    have htail_le : Real.exp (2 * c_min0 / a_m) *
        (C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ)))) ≤
        C_lf_ball * Real.exp (-(c_min0 / a_m)) := by
      have hexp_rp : Real.exp (-(γ_lf * (r_pair : ℝ))) ≤ Real.exp (-(3 * c_min0 / a_m)) := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : 3 * c_min0 / a_m = γ_lf * (euclidNorm4 z / (2 * a_m)) := by
          dsimp only [c_min0]; field_simp [ha_pos.ne']; ring
        exact neg_le_neg (h3.trans_le (mul_le_mul_of_nonneg_left hrp_ge hγ_lf.le))
      calc Real.exp (2 * c_min0 / a_m) * (C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ))))
          ≤ Real.exp (2 * c_min0 / a_m) * (C_lf_ball * Real.exp (-(3 * c_min0 / a_m))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_rp hClf_ball_nn) (Real.exp_pos _).le
        _ = C_lf_ball * (Real.exp (2 * c_min0 / a_m) * Real.exp (-(3 * c_min0 / a_m))) := by ring
        _ = C_lf_ball * Real.exp (-(c_min0 / a_m)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hε_nn : 0 ≤ ε_ope m_idx := add_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hClf_ball_nn) (Real.exp_pos _).le)
    have hM0 : M_spec_weib 0 γs δ_spec = 1 := by simp [M_spec_weib]
    rw [max_eq_right hCope_nn, abs_of_nonneg hε_nn]
    have hbd_tail := (mul_le_mul_of_nonneg_left hm_ball.1
      (Real.exp_pos (2 * c_min0 / a_m)).le).trans htail_le
    refine (hstep1.trans (mul_le_mul_of_nonneg_left
      (hexp_le.trans (add_le_add le_rfl hbd_tail)) zero_le_two)).trans_eq ?_
    dsimp only [C_ope, ε_ope, B_good, a_m]
    rw [hM0, mul_one]
    ring
  · -- Case `1 ≤ n`: spectator decoupling via `WC4a` + `hweib_joint` at `δ_eff` + `hB_sub`.
    obtain ⟨C_lf_joint, hClf_joint_nn, hev_weib⟩ :=
      hweib_joint n hn_pos γs hδ_eff_pos hδ_eff_le_uv
    set c_min : ℝ := min (γ_lf * δ_eff / 72) (γ_lf * euclidNorm4 z / 6)
    have hc_min : 0 < c_min := lt_min (div_pos (mul_pos hγ_lf hδ_eff_pos) (by norm_num))
      (div_pos (mul_pos hγ_lf hz_pos) (by norm_num))
    have hev_D := eventually_mcboBallCondOPEDefect_norm_le_exp_wc F_sc hℓ K β_sc p_uv c_amp B_raw
      hB_nn hB_sub ψ_sc hψ_cont hψ_shift hψ_bdd a b K_ord (opeBasis a b K_ord) (cid_G a b z)
      (fun k_idx ↦ wilsonC a b K_ord k_idx z) hc_min
    have hc_sp_rate : 0 < c_min / (2 * (n : ℝ)) :=
      div_pos hc_min (mul_pos zero_lt_two (Nat.cast_pos.mpr hn_pos))
    have hev_sp_p := Filter.eventually_all.mpr fun j : Fin n ↦
      const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
        (2 * |c_amp (γs j)|) (p_uv (γs j)) hc_sp_rate
    have hev_sp_B := Filter.eventually_all.mpr fun j : Fin n ↦ hB_sub (γs j) hc_sp_rate
    have hev_ann_sep : ∀ᶠ m : ℕ in atTop,
        16 * ((r_max_sc m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_eff := by
      have ht := (hrmax_zero.add (hsp.2.2.2.const_mul 3)).const_mul 16
      have hz0 : (16 : ℝ) * (0 + 3 * 0) = 0 := by norm_num
      rw [hz0] at ht
      exact (ht.congr fun _ ↦ by ring).eventually (Iic_mem_nhds hδ_eff_pos)
    have hev_96a : ∀ᶠ m : ℕ in atTop, 96 * twoLoopSpacing ℓ_conf M₁ m ≤ δ_spec := by
      have ht := hsp.2.2.2.const_mul 96
      rw [mul_zero] at ht
      exact ht.eventually (Iic_mem_nhds hδ_pos)
    let ε_ope : ℕ → ℝ := fun m ↦
      2 * |ε_ball m| * M_spec_weib n γs δ_spec +
        2 * (C_lf_joint + C_lf_ball) * Real.exp (-(c_min / twoLoopSpacing ℓ_conf M₁ m))
    have hε_zero : Tendsto ε_ope atTop (𝓝 0) := by
      have h1 := ((hε_ball_zero.abs).const_mul 2).mul_const (M_spec_weib n γs δ_spec)
      rw [abs_zero, mul_zero, zero_mul] at h1
      have h2 := (hexp_neg_zero hc_min).const_mul (2 * (C_lf_joint + C_lf_ball))
      rw [mul_zero] at h2
      have hs := h1.add h2
      rwa [add_zero] at hs
    refine ⟨ε_ope, hε_zero, ?_⟩
    filter_upwards [hev_ball, hev_weib, hev_small_z, hev_box, hev_rp_lb, hev_D,
      hev_sp_p, hev_sp_B, hev_ann_sep, hev_96a] with
      m_idx hm_ball hm_weib hm_small_z hm_box hm_rp hm_D hm_sp_p hm_sp_B hm_ann_sep hm_96a
    intro M_m a_m φ_m x _hx_sh _hx_pkt hx_bl hx0 hx1 hx_sp_ctr hx_sp_pair
    have ha_pos : 0 < a_m := hsp.1 m_idx
    have hm_96a' : 96 * a_m ≤ δ_spec := hm_96a
    have h8z_box : 8 * euclidNorm4 z ≤ (M_m : ℝ) * a_m := (le_max_left _ _).trans hm_box
    have h4δ_box : 4 * δ_spec ≤ (M_m : ℝ) * a_m := (le_max_right _ _).trans hm_box
    set r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
    set R_m := uvAnnulusRadius δ_eff a_m
    set σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
    set σ_L := idxSite (cube4 M_m) (cellIdx a_m (n + 2) x 0)
    set σ_R := idxSite (cube4 M_m) (cellIdx a_m (n + 2) x 1)
    set y_ctr : SpacetimeN (n + 1) := Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)
    set y_spec : SpacetimeN n := fun j ↦ x j.succ.succ
    set σ_C := idxSite (cube4 M_m) (cellIdx a_m (n + 1) y_ctr 0)
    set σ_S : Fin n → Site4D (cube4 M_m) := fun j ↦ idxSite (cube4 M_m) (cellIdx a_m n y_spec j)
    have hb_ann := uvAnnulusRadius_bounds (r_loc := r_max_sc m_idx) ha_pos hδ_eff_pos hm_ann_sep
    have hsep_pair := mcbo_pairBall_torus_separation ha_pos hδ_pos hz_pos hz_spec hρ_pos h4ρ
      hm_small_z h8z_box hx_bl hx0 hx1 hx_sp_ctr
    have hsep_all := mcbo_spectator_annulus_collar_sep_wc ha_pos hδ_pos hδ_eff_pos hδ_eff_le_half
      hz_pos hz_spec hρ_pos h4ρ hm_ann_sep hm_96a' h8z_box h4δ_box hx_bl hx0 hx_sp_ctr hx_sp_pair
    have hope_cond := ope_siteCorr_le_two_annulus_expect_wc hs_cont (β_sc m_idx) a_m ha_pos
      hb_ann.1 hb_ann.2.1 p_uv c_amp (fun α ↦ ψ_sc α m_idx) (fun α σ ↦ hψ_cont α m_idx σ)
      (fun α σ U₁ U₂ hU ↦ hψ_loc α m_idx σ U₁ U₂ hU) a b (opeBasis a b K_ord) γs
      (cid_G a b z) (fun k_idx ↦ wilsonC a b K_ord k_idx z) z x σ₀
      hsep_pair.1 hsep_pair.2.1 hsep_pair.2.2.1 hsep_pair.2.2.2 hsep_all.2.1 hsep_all.2.2
    obtain ⟨G_joint, Y, hGj_meas, hY_nn, hmaj, hY_int, hY_mgf, hlf_joint⟩ :=
      hm_weib σ_S hsep_all.1
    set D_op : (Link4D (cube4 M_m) → G_sc) → ℂ :=
      mcboBallCondOPEDefect G_sc F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
        (φ_m (embedTag4D a)) σ_L (φ_m (embedTag4D b)) σ_R
        (cid_G a b z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
        (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx)) σ_C
    set B_good : ℝ := max 0 (C_ball a b K_ord x₀) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
      |ε_ball m_idx|
    have hbg_nn : 0 ≤ B_good := add_nonneg
      (mul_nonneg (le_max_left 0 _) (Real.rpow_nonneg hz_pos.le _)) (abs_nonneg _)
    have hexp_3 := annulus_ope_threeWay_expect_bound_wc hs_cont
      (δ_eff := δ_eff) ha_pos hM_mgf hbg_nn hn_pos hb_ann.2.2.2.2.1
      L_weib p_uv c_amp c_weib hc_weib (fun α ↦ B_raw α m_idx) (fun α ↦ hB_nn α m_idx)
      (fun α ↦ ψ_sc α m_idx) (fun α σ ↦ hψ_cont α m_idx σ)
      (fun α x' v U ↦ hψ_shift α m_idx x' v U) (fun α U ↦ hψ_bdd α m_idx U)
      γs σ_S hm_sp_p hm_sp_B D_op hope_cond.1 (G_ball m_idx) G_joint
      (hG_ball_meas m_idx) hGj_meas (fun W hB ↦ hm_ball.2 (x 0) (x 1) hx0 hx1 W hB)
      (fun W ↦ hm_D r_pair σ₀ σ_L σ_R σ_C W) Y hY_nn hmaj hY_int hY_mgf
    have htail_joint : Real.exp (2 * c_min / a_m) *
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        C_lf_joint * Real.exp (-(c_min / a_m)) := by
      have hexp_Rm : Real.exp (-(γ_lf * (R_m : ℝ))) ≤ Real.exp (-(3 * c_min / a_m)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcm1 : c_min ≤ γ_lf * δ_eff / 72 := min_le_left _ _
        have h3c : 3 * c_min ≤ 3 * (γ_lf * δ_eff / 72) :=
          mul_le_mul_of_nonneg_left hcm1 (by norm_num)
        have hd : 3 * (γ_lf * δ_eff / 72) / a_m = γ_lf * (δ_eff / (24 * a_m)) := by
          field_simp [ha_pos.ne']; ring
        have h3 : 3 * c_min / a_m ≤ γ_lf * (δ_eff / (24 * a_m)) :=
          (div_le_div_of_nonneg_right h3c ha_pos.le).trans_eq hd
        exact neg_le_neg (h3.trans (mul_le_mul_of_nonneg_left hb_ann.2.2.2.1 hγ_lf.le))
      calc Real.exp (2 * c_min / a_m) *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
                (G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)))
          ≤ Real.exp (2 * c_min / a_m) * (C_lf_joint * Real.exp (-(3 * c_min / a_m))) :=
            mul_le_mul_of_nonneg_left
              (hlf_joint.trans (mul_le_mul_of_nonneg_left hexp_Rm hClf_joint_nn))
              (Real.exp_pos _).le
        _ = C_lf_joint * (Real.exp (2 * c_min / a_m) * Real.exp (-(3 * c_min / a_m))) := by ring
        _ = C_lf_joint * Real.exp (-(c_min / a_m)) := by rw [← Real.exp_add]; congr 2; ring
    have htail_ball : Real.exp (2 * c_min / a_m) *
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
          ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        C_lf_ball * Real.exp (-(c_min / a_m)) := by
      have hrp_ge : euclidNorm4 z / (2 * a_m) ≤ (r_pair : ℝ) := by
        have hfl : (13 * euclidNorm4 z / 16) / a_m - 1 ≤ (r_pair : ℝ) := by
          unfold r_pair mcboPairBallRadius
          have hlt := Nat.lt_floor_add_one ((13 * euclidNorm4 z / 16) / a_m)
          linarith only [hlt]
        have hm_rp' : 16 * a_m ≤ 5 * euclidNorm4 z := hm_rp
        have h1 : 1 ≤ (5 * euclidNorm4 z / 16) / a_m := by
          rw [le_div_iff₀ ha_pos]; linarith only [hm_rp']
        have hd : (13 * euclidNorm4 z / 16) / a_m - (5 * euclidNorm4 z / 16) / a_m =
            euclidNorm4 z / (2 * a_m) := by field_simp [ha_pos.ne']; ring
        linarith only [hfl, h1, hd]
      have hexp_rp : Real.exp (-(γ_lf * (r_pair : ℝ))) ≤ Real.exp (-(3 * c_min / a_m)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcm2 : c_min ≤ γ_lf * euclidNorm4 z / 6 := min_le_right _ _
        have h3c : 3 * c_min ≤ 3 * (γ_lf * euclidNorm4 z / 6) :=
          mul_le_mul_of_nonneg_left hcm2 (by norm_num)
        have hd : 3 * (γ_lf * euclidNorm4 z / 6) / a_m =
            γ_lf * (euclidNorm4 z / (2 * a_m)) := by field_simp [ha_pos.ne']; ring
        have h3 : 3 * c_min / a_m ≤ γ_lf * (euclidNorm4 z / (2 * a_m)) :=
          (div_le_div_of_nonneg_right h3c ha_pos.le).trans_eq hd
        exact neg_le_neg (h3.trans (mul_le_mul_of_nonneg_left hrp_ge hγ_lf.le))
      calc Real.exp (2 * c_min / a_m) *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
                ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ)))
          ≤ Real.exp (2 * c_min / a_m) * (C_lf_ball * Real.exp (-(3 * c_min / a_m))) :=
            mul_le_mul_of_nonneg_left
              (hm_ball.1.trans (mul_le_mul_of_nonneg_left hexp_rp hClf_ball_nn))
              (Real.exp_pos _).le
        _ = C_lf_ball * (Real.exp (2 * c_min / a_m) * Real.exp (-(3 * c_min / a_m))) := by ring
        _ = C_lf_ball * Real.exp (-(c_min / a_m)) := by rw [← Real.exp_add]; congr 2; ring
    have hε_nn : 0 ≤ ε_ope m_idx :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hMspec_nn)
        (mul_nonneg (mul_nonneg zero_le_two (add_nonneg hClf_joint_nn hClf_ball_nn))
          (Real.exp_pos _).le)
    rw [max_eq_right hCope_nn, abs_of_nonneg hε_nn]
    have hcomb_3 := hexp_3.trans (add_le_add (add_le_add le_rfl htail_joint) htail_ball)
    refine (hope_cond.2.trans (mul_le_mul_of_nonneg_left hcomb_3 zero_le_two)).trans_eq ?_
    dsimp only [C_ope, ε_ope, M_spec_weib, C_loc, B_good, δ_eff, a_m]
    ring

/-! ## Section 5 (`WC5`): Reduced Wall-3B.1 Bundle & `IC-C4` Crown Route Weld -/

/-- **`WC5a` (`Layer3BIdentityCoverWardOPEReducedHyp`):**
    Wall-3B.1 reduced counterpart of `Layer3BIdentityCoverClusterFreeHyp` (preserving all 29
    Wall-3B.2 conjuncts `#14–#39`, `#41–#43` byte-for-byte on `P_ctr` and `ψ_sc` for zero-overlap
    composition with Wall-3B.2):
    - **Eliminated data (2):** `B_raw` (replaced by `siteZeroSupNorm`), `C_ope` (explicitly built
      by `WC4b`).
    - **Eliminated conjuncts (7):** `#1 hmean0`, `#4 hZ_curv_symm`, `#5 hMix_symm` (`WC1a`),
      `#7 hM_mgf` (`max 1 M_mgf`), `#9 hc_weib` (`max 0 (c_weib α)`), `#10 hB_nn`, `#12 hψ_bdd`
      (`WC1b`).
    - **Localized conjuncts (4):** `#11` restricted to `α ≠ embedTag4D .scalar0pp` (`WC1c`);
      `#13` reduced to single-origin `(2 * R_m + 1)`-ball Weibull MGF (`WC2b`); `#40` discharged at
      `m_ord = 0` and reduced at `m_ord ≥ 1` modulo `localFiniteStepSDOp` (`WC3c`); `#46` reduced
      to `0`-spectator `G_ball` conditional OPE defect (`WC4b`). -/
def Layer3BIdentityCoverWardOPEReducedHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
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
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_rl
    let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
    let ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ (α : FullChannelIdx4D), α ≠ embedTag4D .scalar0pp → ∀ {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop,
        siteZeroSupNorm (ψ_sc α m) ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
        (Y_loc : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ m R, Continuous (Y_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R) ∧ Y_loc m R U₁ = Y_loc m R U₂) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
            (∀ U ∈ G_loc m R_m, 0 ≤ Y_loc m R_m U) ∧
            (∀ U ∈ G_loc m R_m,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
                max 0 (c_weib α) * ((R_m : ℝ)⁻¹) ^ (p_uv α) *
                  (Y_loc m R_m U) ^ (L_weib α)) ∧
            (∀ W : Link4D (cube4 M_m) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
                ((G_loc m R_m).indicator (fun U ↦ Real.exp (Y_loc m R_m U))) W ≤
                max 1 M_mgf) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              ((G_loc m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0)) ∧
    (∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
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
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let φ_0pp := fun r : ℕ ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
            (twoLoopBetaSchedule G L β_cross δβ r) (cube4 (twoLoopTorusSide M₁ K r))
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
                P_ctr (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp P_ctr a_m m ν_dir x U -
                localFiniteStepSDOp L.carrier.wilsonPlaq β_m (e_at m) (g_step m)
                  (K_pre m) x U)) G_s.1)
          atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D .pseudoscalar0mp) *
              a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.stress2pp 0 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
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
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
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
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
    0 < r_base ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_ball : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_ball : ℕ → ℝ),
            0 ≤ C_lf_ball ∧ Tendsto ε_ball atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              let M_m := twoLoopTorusSide M₁ K m_idx
              let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
              let r_pair := mcboPairBallRadius (euclidNorm4 z) a_m
              let σ₀ := idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)
              let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
                  (Link4D (cube4 M_m) → G) → ℝ :=
                fun α ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
              let cid_m : Spacetime4 → ℂ :=
                if a = .scalar0pp ∧ b = .scalar0pp then
                  fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
                else offScalarIdentityC a b
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m)
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                C_lf_ball * Real.exp (-(γ_lf * (r_pair : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx) M_m r_pair σ₀
                      (φ_m (embedTag4D a)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋))
                      (φ_m (embedTag4D b)) (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋))
                      (cid_m z) K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                      (fun k_idx ↦ φ_m (opeBasis a b K_ord k_idx))
                      (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋)) W‖ ≤
                    max 0 C_ball * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ball m_idx|)

/-- **`WC5b` (`Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp` with the
    conclusion replaced by `Layer3BIdentityCoverWardOPEReducedHyp`. -/
def Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) : Prop :=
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
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverWardOPEReducedHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`WC5c` (`clusterFree_of_wardOPEReduced`):**
    Complete Wall-3B.1 discharge theorem turning the 39-conjunct
    `Layer3BIdentityCoverWardOPEReducedHyp` into the 46-conjunct
    `Layer3BIdentityCoverClusterFreeHyp`. -/
theorem clusterFree_of_wardOPEReduced
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hwo : Layer3BIdentityCoverWardOPEReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hB_sub_nonscalar, hweib_origin,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_anom, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hball_ex⟩ := hwo
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm
  let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ) base_rl
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
    (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let M_mgf' : ℝ := max 1 M_mgf
  let c_weib' : FullChannelIdx4D → ℝ := fun α ↦ max 0 (c_weib α)
  let B_raw' : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hM_mgf' : 1 ≤ M_mgf' := le_max_left 1 M_mgf
  have hc_weib' : ∀ α : FullChannelIdx4D, 0 ≤ c_weib' α := fun α ↦ le_max_left 0 (c_weib α)
  -- `WC1`: Tower centering & Riemann symmetries + compact-space sup-norm + `.scalar0pp` `hB_sub`
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_ctr α m 0) =
        0 := by
    intro α m
    change ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m))
      (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_rl) α m 0) = 0
    rw [hrl.1]
    exact hrl.2.2.2.2.2.1 α m 0
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m)
      ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0)
  have hB_nn' : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw' α m :=
    fun α m ↦ (hsup α m).1
  have hψ_bdd' : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), |ψ_sc α m 0 U| ≤ B_raw' α m :=
    fun α m U ↦ (hsup α m).2.1 U
  have hB_sub' : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw' α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
    intro α c hc
    by_cases hsc : α = embedTag4D .scalar0pp
    · subst hsc
      exact idcRawField_scalar0pp_subExp_unconditional L F_faith hℓ M₁ β_cross δβ K
        base_rl p_uv hc
    · exact hB_sub_nonscalar α hsc hc
  -- `WC2`: Single-origin collar-uniform Weibull MGF -> `n`-point `#13 hweib_joint`
  choose C_lf_1 G_loc Y_loc hGY using hweib_origin
  have hweib_joint := idc_joint_weibull_mgf_of_collarUniform_origin L F_sc F_faith hℓ hM_mgf'
    β_cross δβ β_sc K base_rl L_weib p_uv c_weib' C_lf_1 G_loc Y_loc
    (fun α m R ↦ (hGY α).1 m R) (fun α m R ↦ (hGY α).2.1 m R)
    (fun α m R U₁ U₂ hU ↦ (hGY α).2.2.1 m R U₁ U₂ hU)
    (fun α {_} hδ hδ_uv ↦ (hGY α).2.2.2 hδ hδ_uv)
  -- `WC3`: Unconditional `m_ord = 0` + local-SD `m_ord ≥ 1` -> `#40 hward_G`
  have hward_G := (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K
    hK_top P_ctr).2 hward_anom
  -- `WC4`: Zero-spectator `hball_ope` + `hweib_joint` + `hB_sub'` -> `#46 hsite_ope_sc` & `C_ope`
  choose C_ball hball_ope using hball_ex
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a b
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib' α * M_mgf' * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
  let M_spec_weib : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n γs δ_spec ↦
    ∏ j : Fin n, |(1 : ℝ)| * C_loc (γs j) * (min (δ_spec / 2) r_UV)⁻¹ ^ (p_uv (γs j))
  let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
    fun a b K_ord n γs x₀ δ_spec ↦
      2 * max 0 (C_ball a b K_ord x₀) * M_spec_weib n γs δ_spec
  have hsite_ope_sc := idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect F_sc hℓ hγ_lf hM_mgf'
    hr_uv K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib p_uv (fun _ ↦ 1) c_weib' hc_weib' B_raw' hB_nn' hB_sub' ψ_sc
    (fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.1 x v U)
    hψ_bdd'
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.2 z U₁ U₂ hU)
    hweib_joint opeBasis cid_G wilsonC C_ball
    (fun a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ hball_ope a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3)
  exact ⟨base_rl, z_tr, γ_lf, M_mgf', r_UV, L_weib, p_uv, c_weib', B_raw', θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hrl.2.2.2.1, hrl.2.2.2.2.1, hγ_lf, hM_mgf', hr_uv,
    hc_weib', hB_nn', hB_sub', hψ_bdd', hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩

/-- **`WC5d` (`clusterFreeAtLatticeLimit_of_wardOPEReduced`):**
    Lattice-limit implication from `Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp` to
    `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp`. -/
theorem clusterFreeAtLatticeLimit_of_wardOPEReduced
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hwo : Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact clusterFree_of_wardOPEReduced F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K hK_top ν₀
    hC₀ S hlaws ho4 hreal
    (hwo (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`WC5e` (`spanningCutSet_clayComplete4D_of_simplyConnected_wardOPEReduced`):**
    Direct drop-in upgrade of `IC-C4`
    (`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`)
    replacing the 46-conjunct `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp` by the
    39-conjunct Wall-3B.1 reduced `Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_wardOPEReduced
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
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_wo : Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (clusterFreeAtLatticeLimit_of_wardOPEReduced L F_sc hℓ hlayer3B_wo)

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
