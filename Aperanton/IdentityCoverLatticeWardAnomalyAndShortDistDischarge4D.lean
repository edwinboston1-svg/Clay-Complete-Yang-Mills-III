/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Lattice Schwinger–Dyson Stress Divergence Decomposition, Moving-Octave Short-Distance
# Power-Log Envelope, and Hypercubic Parity `G_ball` OPE Kernel
# (`Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D`)

Advances Wall 3B.1 (`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D`, `SCWO1`–`SCWO4`) across
four zero-`sorry`, zero-custom-`axiom` theorem families (`ILWA1`–`ILWA4`):

* **`ILWA1` (Lattice Schwinger–Dyson Stress Divergence Decomposition & Clover/Plaquette Defect
  Reduction for `#26`):**
  1. `latWardCloverDefect` & `latRenormSymDivStress_iso_aniso_trace_decomp` (`W = 0`):
     Decomposes `latRenormSymDivStress` pointwise on every link configuration `U` into isotropic
     symmetric plaquette divergence `a⁻¹ * Z_2pp_diag * latSymDivStressCov`, off-diagonal anisotropy
     symmetric difference, and `0^{++}` trace-mixing gradient (cancelling `c_trace_sub`
     identically).
  2. `latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq`:
     Splits `latticeMixedSchwinger ... latRenormSymDivStress F` on **every** test function
     `F : SchwartzMap (SpacetimeN (r_ord + 2)) ℂ` into the overlapping-support contact integral
     `- ∫ y, F y * ymExpect4D (spectatorLinkContactOp ...)` plus `latticeMixedSchwinger ...
     latWardCloverDefect F`, proving that the contact integral vanishes identically (`= 0` at finite
     lattice spacing) whenever `F` is supported on `offDiagShell4D (r_ord + 2) δ ∩ ballN (r_ord + 2)
     (M * a / 4)` with `2 * (r_sd + r_chan + 2) * a ≤ δ` and `2 * δ ≤ M * a`.
  3. `ward_symDiv_of_cloverDefect_origin_L2`:
     Reduces `#26` inside `Layer3BIdentityCoverShellWardOPEKernelHyp` along the two-loop schedule to
     single-site `L²` expectation of `latWardCloverDefect` times off-diagonal spectator `L²`
     boundedness.
* **`ILWA2` (Short-Distance Wilson Power-Log Bound `#20` from Moving-Octave `MOAF` & Small-Field
  Truncation `FOSC`):**
  1. `movingOctaveBetaLogConst` & `movingOctave_powerLog_scaling_and_beta_poly_bound`:
     Connects `MOAF1a` + `MOAF1c` along `s₁(|z|) = movingOctaveSel ℓ_conf M₁ q_uv |z|` on
     `0 < |z| ≤ movingOctaveRadiusCap ℓ_conf M₁`, proving two-sided `(a₁⁻¹)^8 ↔ |z|⁻⁸` scaling,
     general `a₁^(d_k - d_ab) ≤ 2^((q_uv + 1) * d_ab) * |z|^(d_k - d_ab)`, and
     `(1 + β_sc s₁)^q_log ≤ C^q_log * (1 + |log |z||)^q_log`.
  2. `shortDist_twoPoint_and_wilsonC_of_fixedOctave_smallField`:
     Connects `FOSC1a` (`globalPlaqSmallFieldEvent` on the even torus `cube4 (fixedOctaveSide M₁
     q_uv)`) with `ILWA2a` to reduce short-distance `|z|⁻⁸ * (1 + |log |z||)^q` two-point bounds
     (`T_{μν}`, `G_ball`) and `hWilsonC_power_log_bound` (`clampedWilsonC = wilsonC`) to per-octave
     small-field scaling + unconditional exponential large-field tail.
* **`ILWA3` (`0`-Spectator `G_ball` Symmetric-Midpoint Hypercubic Parity OPE Cancellation &
  `Layer3BIdentityCoverAnomalyAndOPEKernelHyp` Weld):**
  1. `symMidpoint_diag_exact_even_and_oddTaylor_ope_bound`:
     Proves `x₀`-independent floor-discretized midpoint inversion symmetry `K_mid (-z) = K_mid z`
     (`0` rounding defect) for every diagonal channel pair `a = b`, cancels all odd Taylor orders
     (`k = 1, 3`, `deg4D α % 2 = 1`) on `G_ball`, and combines even-order Wilson matching with
     `SCWO3a`'s `ρ / |z|^9` cell-Lipschitz shift.
  2. `Layer3BIdentityCoverAnomalyAndOPEKernelHyp`, `shellWardOPEKernel_of_anomalyAndOPEKernel`, &
     `spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel`:
     Statement-clean (`0` `let`/`letI`/`have`/`haveI` in `Prop` signatures) kernel upgrade welding
     into `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`.
* **`ILWA4` (`su2_and_su3_ward_clover_and_shortDist_concrete`):**
  Unconditional `Rule 15.6` concrete verification on `SUNGroup 2` / `SU2Group` and `SU3Group`.

## Classical attribution (`W = 0`)

Compact-group Haar Dyson–Schwinger contact separation (Schwinger 1951, Dyson 1949, Caracciolo et al.
1989), moving-octave short-distance renormalization-group scaling (Wilson 1969, Gross–Wilczek 1973,
Politzer 1973), and hypercubic reflection parity cancellation of odd Taylor moments are classical
(`W = 0`; the machine-checked 4D Haar–Wilson formalization in Lean 4 is what is earned).

## What this file does not prove

- In `Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp`, the normalized collar Weibull MGF &
  bad-event tail (`#13`), the Clover/plaquette Ward commutator defect limit (`#26`), the
  symmetric-midpoint + cell-Lipschitz `G_ball` OPE bounds (`#46`), and Wall-3B.2's spectral/`SO(4)`
  hypotheses, together with `hcold_sc` and `hlayer2A_span`, remain explicit premises.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq`, `hmgf`, and cold boxes are not proved.
  `CLAY_STATEMENT_4D` remains `OPEN`, and the four-dimensional continuum Yang–Mills mass gap is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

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
open Aperanton.MonopoleFreeOpenCylinder4D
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
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

noncomputable section

/-! ## Section 1 (`ILWA1`): Lattice Stress Divergence Decomposition & Clover Ward Defect -/

/-- Local Clover/plaquette operator Ward commutator defect: difference between the renormalized
    symmetric lattice stress 4-divergence `latRenormSymDivStress` and a local Haar link-variation
    Schwinger–Dyson commutator `localFiniteStepSDOp`. -/
def latWardCloverDefect
    {G : Type*} [Group G] [TopologicalSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (x : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G) : ℝ :=
  latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x U -
    localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre x U

/-- **`ILWA1a` (`latRenormSymDivStress_iso_aniso_trace_decomp` — zero open hypotheses):**
    Exact all-configuration algebraic decomposition of `latRenormSymDivStress` into:
    1. isotropic symmetric plaquette divergence `a⁻¹ * P.Z_2pp_diag k * latSymDivStressCov`,
    2. off-diagonal anisotropy symmetric difference across `μ ∈ Finset.univ.erase ν`, and
    3. `0^{++}` trace-mixing symmetric difference (with exact cancellation of `P.c_trace_sub k`). -/
theorem latRenormSymDivStress_iso_aniso_trace_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (a : ℝ) (k : ℕ) (ν : Fin 4)
    (x : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G) :
    latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x U =
      a⁻¹ * P.Z_2pp_diag k * latSymDivStressCov C.wilsonPlaq ν x U +
      (2 * a)⁻¹ * (P.Z_2pp_off k - P.Z_2pp_diag k) *
        (∑ μ ∈ Finset.univ.erase ν,
          (plaqStressTensorFieldCov C.wilsonPlaq μ ν (x + Pi.single μ 1) U -
            plaqStressTensorFieldCov C.wilsonPlaq μ ν (x - Pi.single μ 1) U)) +
      (8 * a)⁻¹ * P.Z_trace_mix k *
        (φ_0pp k (x + Pi.single ν 1) U - φ_0pp k (x - Pi.single ν 1) U) := by
  let f_st : Fin 4 → ℝ := fun μ ↦
    plaqStressTensorFieldCov C.wilsonPlaq μ ν (x + Pi.single μ 1) U -
      plaqStressTensorFieldCov C.wilsonPlaq μ ν (x - Pi.single μ 1) U
  have hsym_div : latSymDivStressCov C.wilsonPlaq ν x U = (1 / 2 : ℝ) * ∑ μ : Fin 4, f_st μ := by
    unfold latSymDivStressCov latSymDiffStressCov shiftSite4DBack
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only [f_st]
    rw [shiftSite4D_eq_add_single,
      plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv ν μ,
      plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv ν μ]
  have hsum_split : (∑ μ : Fin 4,
        (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x + Pi.single μ 1) U -
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x - Pi.single μ 1) U)) =
      P.Z_2pp_diag k * (∑ μ : Fin 4, f_st μ) +
      (P.Z_2pp_off k - P.Z_2pp_diag k) * (∑ μ ∈ Finset.univ.erase ν, f_st μ) +
      (1 / 4 : ℝ) * P.Z_trace_mix k *
        (φ_0pp k (x + Pi.single ν 1) U - φ_0pp k (x - Pi.single ν 1) U) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ν)]
    have hdiag : latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp ν ν)) k
          (x + Pi.single ν 1) U -
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp ν ν)) k
          (x - Pi.single ν 1) U =
        P.Z_2pp_diag k * f_st ν +
          (1 / 4 : ℝ) * P.Z_trace_mix k *
            (φ_0pp k (x + Pi.single ν 1) U - φ_0pp k (x - Pi.single ν 1) U) := by
      simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply, ↓reduceIte, f_st]
      ring
    have hoff : (∑ μ ∈ Finset.univ.erase ν,
          (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
              (x + Pi.single μ 1) U -
            latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
              (x - Pi.single μ 1) U)) =
        P.Z_2pp_diag k * (∑ μ ∈ Finset.univ.erase ν, f_st μ) +
          (P.Z_2pp_off k - P.Z_2pp_diag k) * (∑ μ ∈ Finset.univ.erase ν, f_st μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hne : μ ≠ ν := Finset.ne_of_mem_erase hμ
      simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply, hne, ↓reduceIte,
        f_st]
      ring
    have hfull : P.Z_2pp_diag k * f_st ν + P.Z_2pp_diag k * (∑ μ ∈ Finset.univ.erase ν, f_st μ) =
        P.Z_2pp_diag k * (∑ μ : Fin 4, f_st μ) := by
      rw [← mul_add, Finset.add_sum_erase Finset.univ f_st (Finset.mem_univ ν)]
    rw [hdiag, hoff]
    linarith [hfull]
  unfold latRenormSymDivStress
  rw [hsum_split, hsym_div]
  have h2a : (2 * a)⁻¹ = (2 : ℝ)⁻¹ * a⁻¹ := mul_inv 2 a
  have h8a : (8 * a)⁻¹ = (8 : ℝ)⁻¹ * a⁻¹ := mul_inv 8 a
  rw [h2a, h8a]
  ring

private lemma continuous_latWardCloverDefect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hK_cont : ∀ (α : ι) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre α x))
    (x : Site4D (cube4 (N_lat k))) :
    Continuous (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre x) := by
  have hst : ∀ (μ : Fin 4) (y : Site4D (cube4 (N_lat k))),
      Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k y) := by
    intro μ y
    refine (continuous_const.mul
      (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν y)).add ?_
    split_ifs
    · exact continuous_const.mul ((continuous_const.mul (hφ_cont k y)).sub continuous_const)
    · exact continuous_const
  have hdiv_c : Continuous (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x) := by
    unfold latRenormSymDivStress
    exact continuous_const.mul
      (continuous_finsetSum _ fun μ _ ↦
        (hst μ (x + Pi.single μ 1)).sub (hst μ (x - Pi.single μ 1)))
  have hsd_c : Continuous (localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre x) := by
    unfold localFiniteStepSDOp
    refine continuous_finsetSum _ fun α _ ↦ ?_
    have hKm := (hK_cont α x).comp (continuous_linkMul_config (e_at α x) (g_step α))
    have hd_c := continuous_linkMulDeltaAction_config C.continuous_wilsonPlaq β
      (e_at α x) (g_step α)
    exact (hKm.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
      (hKm.sub (hK_cont α x))
  unfold latWardCloverDefect
  exact hdiv_c.sub hsd_c

/-- **`ILWA1b` (`latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq` — zero open
    hypotheses):**
    1. **Exact All-Schwartz Contact + Clover-Defect Split:** For **every** test function
       `F : SchwartzMap (SpacetimeN (r_ord + 2)) ℂ` (including overlapping supports),
       `latticeMixedSchwinger ... (update Φ i₀ latRenormSymDivStress) F` equals
       `- ∫ y, F y * (ymExpect4D (spectatorLinkContactOp ...))` plus
       `latticeMixedSchwinger ... (update Φ i₀ latWardCloverDefect) F`;
    2. **Exact Finite-Spacing Contact Vanishing on Disjoint Supports:** Whenever `0 < a`, `0 < δ`,
       `((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ`, `2 * δ ≤ (N_lat k : ℝ) * a`, and `F` is
       supported inside `offDiagShell4D (r_ord + 2) δ ∩ ballN (r_ord + 2) ((N_lat k : ℝ) * a / 4)`,
       the contact integral vanishes **identically (`= 0`)**, so `latticeMixedSchwinger` of
       `latRenormSymDivStress` equals `latticeMixedSchwinger` of `latWardCloverDefect` identically.
-/
theorem latRenormSymDivStress_schwinger_contact_and_offDiag_clover_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D) (a β : ℝ) (k r_ord : ℕ) (ν : Fin 4)
    (i₀ : Fin (r_ord + 2))
    (Φ : Fin (r_ord + 2) → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hΦ_cont : ∀ (j : Fin (r_ord + 2)) (x : Site4D (cube4 (N_lat k))), Continuous (Φ j x))
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hK_cont : ∀ (α : ι) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre α x))
    (F : SchwartzMap (SpacetimeN (r_ord + 2)) ℂ) :
    (latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2)
        (Function.update Φ i₀
          (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν)) F =
      -(∫ y : SpacetimeN (r_ord + 2),
          F y * ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
              (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j))) : ℝ) : ℂ)) +
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2)
          (Function.update Φ i₀
            (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre)) F) ∧
    (∀ {r_sd r_chan : ℕ} {δ : ℝ},
      0 < a → 0 < δ →
      ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ →
      2 * δ ≤ (N_lat k : ℝ) * a →
      (∀ (j : Fin (r_ord + 2)) (z : Site4D (cube4 (N_lat k)))
        (U₁ U₂ : Link4D (cube4 (N_lat k)) → G),
        (∀ e : Link4D (cube4 (N_lat k)), SiteNear4D (cube4 (N_lat k)) r_chan z e.1 → U₁ e = U₂ e) →
        Φ j z U₁ = Φ j z U₂) →
      (∀ (α : ι) (x : Site4D (cube4 (N_lat k))),
        SiteNear4D (cube4 (N_lat k)) r_sd x (e_at α x).1) →
      (∀ y : SpacetimeN (r_ord + 2), F y ≠ 0 →
        y ∈ offDiagShell4D (r_ord + 2) δ ∧
          y ∈ ballN (r_ord + 2) ((N_lat k : ℝ) * a / 4)) →
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2)
          (Function.update Φ i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν)) F =
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2)
          (Function.update Φ i₀
            (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre)) F) := by
  let Φ_div := Function.update Φ i₀ (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν)
  let Φ_clov := Function.update Φ i₀
    (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre)
  have hclov_c := continuous_latWardCloverDefect C R_aux N_lat φ_0pp hφ_cont P a β k ν
    e_at g_step K_pre hK_cont
  have hsd_c : ∀ x : Site4D (cube4 (N_lat k)),
      Continuous (localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre x) := fun x ↦ by
    unfold localFiniteStepSDOp
    refine continuous_finsetSum _ fun α _ ↦ ?_
    have hKm := (hK_cont α x).comp (continuous_linkMul_config (e_at α x) (g_step α))
    have hd_c := continuous_linkMulDeltaAction_config C.continuous_wilsonPlaq β
      (e_at α x) (g_step α)
    exact (hKm.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
      (hKm.sub (hK_cont α x))
  have hcont_c : ∀ z : Fin (r_ord + 2) → Site4D (cube4 (N_lat k)),
      Continuous (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre z) := fun z ↦ by
    unfold spectatorLinkContactOp
    have hO : Continuous (fun U : Link4D (cube4 (N_lat k)) → G ↦
        ∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U) :=
      continuous_finsetProd _ fun j _ ↦ hΦ_cont j (z j)
    refine continuous_finsetSum _ fun α _ ↦ ?_
    have hKm := (hK_cont α (z i₀)).comp (continuous_linkMul_config (e_at α (z i₀)) (g_step α))
    have hd_c := continuous_linkMulDeltaAction_config C.continuous_wilsonPlaq β
      (e_at α (z i₀)) (g_step α)
    have hOm := hO.comp (continuous_linkMul_config (e_at α (z i₀)) (g_step α))
    exact (hKm.mul (Real.continuous_exp.comp hd_c)).mul (hOm.sub hO)
  have hpt_corr : ∀ y : SpacetimeN (r_ord + 2),
      latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_div y =
        -ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
            (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j))) +
          latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_clov y := by
    intro y
    let z : Fin (r_ord + 2) → Site4D (cube4 (N_lat k)) :=
      fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j)
    let O_spec : (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun U ↦ ∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U
    have hO_c : Continuous O_spec := continuous_finsetProd _ fun j _ ↦ hΦ_cont j (z j)
    have hprod_upd : ∀ ψ : Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ,
        (fun U ↦ ∏ j : Fin (r_ord + 2), Function.update Φ i₀ ψ j (z j) U) =
          fun U ↦ ψ (z i₀) U * O_spec U := fun ψ ↦ by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    dsimp only [Φ_div, Φ_clov]
    rw [hprod_upd, hprod_upd]
    let A_fn : (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun U ↦ localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre (z i₀) U * O_spec U
    let B_fn : (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun U ↦ latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre (z i₀) U *
        O_spec U
    have hA_c : Continuous A_fn := (hsd_c (z i₀)).mul hO_c
    have hB_c : Continuous B_fn := (hclov_c (z i₀)).mul hO_c
    have hdiv_eq : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν (z i₀) U * O_spec U) =
        fun U ↦ A_fn U + B_fn U := by
      funext U; dsimp only [A_fn, B_fn]; unfold latWardCloverDefect; ring
    rw [hdiv_eq, WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β
      (cube4 (N_lat k)) hA_c hB_c]
    have hsd0 := ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero C.continuous_wilsonPlaq β
      i₀ Φ hΦ_cont e_at g_step K_pre hK_cont z
    change ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
        (fun U ↦ A_fn U + spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre z U) = 0
      at hsd0
    rw [WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 (N_lat k))
      hA_c (hcont_c z)] at hsd0
    dsimp only [B_fn, z] at hsd0 ⊢
    linarith
  have hint_corr : ∀ ψs : Fin (r_ord + 2) → Site4D (cube4 (N_lat k)) →
        (Link4D (cube4 (N_lat k)) → G) → ℝ,
      Integrable (fun y : SpacetimeN (r_ord + 2) ↦
        F y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) ψs y : ℝ) : ℂ))
        volume := fun ψs ↦ by
    have hm : AEStronglyMeasurable (fun y : SpacetimeN (r_ord + 2) ↦
        ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) ψs y : ℝ) : ℂ))
        volume :=
      (memLp_latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2)
        ψs).aestronglyMeasurable
    refine (F.integrable.bdd_mul
      (c := latticeMixedSiteCorrBound C.wilsonPlaq β (cube4 (N_lat k)) (r_ord + 2) ψs) hm
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) ψs y
  have hint_div := hint_corr Φ_div
  have hint_clov := hint_corr Φ_clov
  have hcon_eq : (fun y : SpacetimeN (r_ord + 2) ↦
        F y * ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
            (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j))) : ℝ) : ℂ)) =
      fun y ↦ F y *
          ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_clov y : ℝ) : ℂ) -
        F y *
          ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_div y : ℝ) : ℂ) :=
    funext fun y ↦ by
      rw [hpt_corr y]
      push_cast
      ring
  have hsplit : latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_div F =
      -(∫ y : SpacetimeN (r_ord + 2),
          F y * ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
              (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j))) : ℝ) : ℂ)) +
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (r_ord + 2) Φ_clov F := by
    rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
      hcon_eq, integral_sub hint_clov hint_div]
    ring
  refine ⟨hsplit, fun {r_sd r_chan δ} ha hδ ha_small hbox hΦ_loc he_near hF_supp ↦ ?_⟩
  rw [hsplit]
  have hcon0 : (∫ y : SpacetimeN (r_ord + 2),
      F y * ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
        (spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
          (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j))) : ℝ) : ℂ)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hFy : F y = 0
    · rw [hFy, zero_mul]
    · obtain ⟨hy_sh, hy_bl⟩ := hF_supp y hFy
      have hzero_op : spectatorLinkContactOp C.wilsonPlaq β i₀ Φ e_at g_step K_pre
          (fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx a (r_ord + 2) y j)) = fun _ ↦ 0 :=
        funext fun U ↦ spectatorLinkContactOp_eq_zero_of_offDiag_sep C.wilsonPlaq β
          ha hδ ha_small hbox i₀ Φ hΦ_loc e_at he_near g_step K_pre hy_sh hy_bl U
      rw [hzero_op, WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq β
        (cube4 (N_lat k)) 0]
      simp
  rw [hcon0, neg_zero, zero_add]

/-- **`ILWA1c` (`ward_symDiv_of_cloverDefect_origin_L2`):**
    Reduces `#26` (`latRenormSymDivStress → 0` on `OffDiagSchwartzSubmodule (r_ord + 2)`) along the
    two-loop schedule to single-origin `L²` expectation of `latWardCloverDefect` times off-diagonal
    spectator `L²` boundedness. -/
theorem ward_symDiv_of_cloverDefect_origin_L2
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D)
    (hclov : ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
            (e_at m) (g_step m) (K_pre m) x U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ, (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ (latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
                  (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
                  (e_at m) (g_step m) (K_pre m) 0 U) ^ 2) * B_spec2 m)
              atTop (𝓝 0)) :
    ∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K m x) :=
    fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1
  have hbcow := idc_ward_anomaly_jacobian_cancellation_m_ge_1 L F_faith hℓ M₁ β_cross δβ K P_ctr
  refine (ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp L F_faith hℓ M₁ β_cross δβ K hK_top
    P_ctr).mp fun ν_dir ↦ ?_
  obtain ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, hsh, hL2⟩ := hclov ν_dir
  refine ⟨r_sd, k_terms, e_at, g_step, K_pre, hEK, fun r_ord ξ₀ i₀ G_s ↦ ?_⟩
  obtain ⟨B_spec2, hB_nn, hev_spec, hprod0⟩ := hL2 r_ord ξ₀ i₀ G_s
  have hΔ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
        (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
        (e_at m) (g_step m) (K_pre m) x) := fun m x ↦
    continuous_latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) hφ_cont P_ctr
      (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m) m ν_dir
      (e_at m) (g_step m) (K_pre m) (fun α y ↦ (hEK m α y).2) x
  exact hbcow.2 r_ord ξ₀ i₀ G_s _ hΔ_cont hsh B_spec2 hB_nn hev_spec hprod0

/-! ## Section 2 (`ILWA2`): Short-Distance Wilson Power-Log Bound from `MOAF` & `FOSC` -/

/-- Explicit `z`-independent running-coupling-to-logarithm constant bounding `1 + β_{s₁(|z|)}` by
    `movingOctaveBetaLogConst * (1 + |log |z||)` across `0 < |z| ≤ movingOctaveRadiusCap ℓ_conf M₁`.
-/
def movingOctaveBetaLogConst
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ q_uv : ℕ) (β_cross B_δ : ℝ) : ℝ :=
  1 + faithfulOneLoopSlope F_sc +
    (|β_cross| + faithfulOneLoopSlope F_sc * |Real.log ((M₁ : ℝ) / ℓ_conf)| +
      2 * faithfulOneLoopSlope F_sc * Real.log 2 + max 0 B_δ +
      faithfulOneLoopSlope F_sc *
        (β_cross / faithfulOneLoopSlope F_sc + |Real.log ((M₁ : ℝ) / ℓ_conf)|) +
      faithfulOneLoopSlope F_sc) *
      (|Real.log (Real.log 2)| + (q_uv : ℝ) + 2)

/-- **`ILWA2a` (`movingOctave_powerLog_scaling_and_beta_poly_bound` — zero open hypotheses):**
    Along `s₁(|z|) = movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)` on
    `0 < euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁`:
    1. `0 < movingOctaveRadiusCap ℓ_conf M₁`, `1 + Real.log 2 ≤ 1 + |Real.log (euclidNorm4 z)|`,
       and `1 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁` (when `1 ≤ c₁` or via `c₁ > 0`);
    2. Two-sided `r⁻⁸` two-point scaling:
       `(2 : ℝ) ^ (8 * q_uv) * ((euclidNorm4 z)⁻¹) ^ 8 ≤ (twoLoopSpacing ℓ_conf M₁ s₁)⁻¹ ^ 8` and
       `(twoLoopSpacing ℓ_conf M₁ s₁)⁻¹ ^ 8 ≤ (2 : ℝ) ^ (8 * (q_uv + 1)) * ((euclidNorm4 z)⁻¹) ^ 8`;
    3. General operator-dimension conversion for all `d_k, d_ab : ℕ`:
       `(twoLoopSpacing ℓ_conf M₁ s₁) ^ ((d_k : ℝ) - (d_ab : ℝ)) ≤
         (2 : ℝ) ^ ((q_uv + 1) * d_ab) * (euclidNorm4 z) ^ ((d_k : ℝ) - (d_ab : ℝ))`;
    4. Polynomial coupling-to-log bound for all `q_log : ℕ`:
       `(1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) ^ q_log ≤
         (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ q_log *
           (1 + |Real.log (euclidNorm4 z)|) ^ q_log`. -/
theorem movingOctave_powerLog_scaling_and_beta_poly_bound
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) (q_uv : ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} (B_δ : ℝ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ max 0 B_δ)
    {z : Spacetime4} (hz_pos : 0 < euclidNorm4 z)
    (hz_le : euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁) :
    0 < movingOctaveRadiusCap ℓ_conf M₁ ∧
    1 + Real.log 2 ≤ 1 + |Real.log (euclidNorm4 z)| ∧
    (2 : ℝ) ^ (8 * q_uv) * ((euclidNorm4 z)⁻¹) ^ 8 ≤
      ((twoLoopSpacing ℓ_conf M₁
        (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))⁻¹) ^ 8 ∧
    ((twoLoopSpacing ℓ_conf M₁
        (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))⁻¹) ^ 8 ≤
      (2 : ℝ) ^ (8 * (q_uv + 1)) * ((euclidNorm4 z)⁻¹) ^ 8 ∧
    (∀ d_k d_ab : ℕ,
      (twoLoopSpacing ℓ_conf M₁
        (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ ((d_k : ℝ) - (d_ab : ℝ)) ≤
      (2 : ℝ) ^ ((q_uv + 1) * d_ab) * (euclidNorm4 z) ^ ((d_k : ℝ) - (d_ab : ℝ))) ∧
    (∀ q_log : ℕ,
      (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
        (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ q_log ≤
      (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ q_log *
        (1 + |Real.log (euclidNorm4 z)|) ^ q_log) := by
  let r : ℝ := euclidNorm4 z
  let s₁ : ℕ := movingOctaveSel ℓ_conf M₁ q_uv r
  let a₁ : ℝ := twoLoopSpacing ℓ_conf M₁ s₁
  have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁ q_uv hz_pos hz_le
  have hβ_sq := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁ q_uv hβc
    (le_max_left 0 B_δ) hδ_lo hδ_abs
  have ha₁_pos : 0 < a₁ := (twoLoopSpacing_properties hℓ hM₁).1 s₁
  have hr_half : r ≤ 1 / 2 := le_trans hz_le (min_le_left _ _)
  have hinv_ge2 : (2 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hz_pos]; linarith
  have hlog2_le : Real.log 2 ≤ Real.log (1 / r) := Real.log_le_log two_pos hinv_ge2
  have hlog_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2_le
  have habs_log : |Real.log r| = Real.log (1 / r) := by
    have hneg : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    have hlt : Real.log r < 0 := by linarith
    rw [abs_of_neg hlt, hneg]
  have ha₁_le_r : a₁ ≤ r / (2 : ℝ) ^ q_uv := hw.2.2.1
  have hr_lt_2a₁ : r / (2 : ℝ) ^ q_uv < 2 * a₁ := hw.2.2.2.1
  have hinv_lo : (2 : ℝ) ^ q_uv * r⁻¹ ≤ a₁⁻¹ := by
    rw [le_inv_comm₀ (by positivity) ha₁_pos]
    calc a₁ ≤ r / (2 : ℝ) ^ q_uv := ha₁_le_r
      _ = ((2 : ℝ) ^ q_uv * r⁻¹)⁻¹ := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hinv_hi : a₁⁻¹ ≤ (2 : ℝ) ^ (q_uv + 1) * r⁻¹ := by
    rw [inv_le_comm₀ ha₁_pos (by positivity)]
    have hle : r / (2 : ℝ) ^ (q_uv + 1) ≤ a₁ := by
      rw [pow_succ, ← div_div, div_le_iff₀ two_pos]
      linarith
    calc ((2 : ℝ) ^ (q_uv + 1) * r⁻¹)⁻¹
        = r / (2 : ℝ) ^ (q_uv + 1) := by rw [mul_inv, inv_inv, div_eq_mul_inv]; ring
      _ ≤ a₁ := hle
  have hp8_lo : (2 : ℝ) ^ (8 * q_uv) * (r⁻¹) ^ 8 ≤ (a₁⁻¹) ^ 8 := by
    have hp := pow_le_pow_left₀ (by positivity) hinv_lo 8
    rwa [mul_pow, ← pow_mul, mul_comm q_uv 8] at hp
  have hp8_hi : (a₁⁻¹) ^ 8 ≤ (2 : ℝ) ^ (8 * (q_uv + 1)) * (r⁻¹) ^ 8 := by
    have hp := pow_le_pow_left₀ (inv_pos.mpr ha₁_pos).le hinv_hi 8
    rwa [mul_pow, ← pow_mul, mul_comm (q_uv + 1) 8] at hp
  refine ⟨hw.1, by linarith, hp8_lo, hp8_hi, fun d_k d_ab ↦ ?_, fun q_log ↦ ?_⟩
  · have ha₁_le_plain : a₁ ≤ r := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ q_uv := one_le_pow₀ (by norm_num)
      exact ha₁_le_r.trans (div_le_self hz_pos.le hpow1)
    have hdk : a₁ ^ d_k ≤ r ^ d_k := pow_le_pow_left₀ ha₁_pos.le ha₁_le_plain d_k
    have hdab : (a₁⁻¹) ^ d_ab ≤ (2 : ℝ) ^ ((q_uv + 1) * d_ab) * (r⁻¹) ^ d_ab := by
      have hp := pow_le_pow_left₀ (inv_pos.mpr ha₁_pos).le hinv_hi d_ab
      rwa [mul_pow, ← pow_mul] at hp
    have hsplit_a : a₁ ^ ((d_k : ℝ) - (d_ab : ℝ)) = a₁ ^ d_k * (a₁⁻¹) ^ d_ab := by
      rw [Real.rpow_sub ha₁_pos, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    have hsplit_r : r ^ ((d_k : ℝ) - (d_ab : ℝ)) = r ^ d_k * (r⁻¹) ^ d_ab := by
      rw [Real.rpow_sub hz_pos, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hsplit_a, hsplit_r]
    calc a₁ ^ d_k * (a₁⁻¹) ^ d_ab
        ≤ r ^ d_k * ((2 : ℝ) ^ ((q_uv + 1) * d_ab) * (r⁻¹) ^ d_ab) :=
          mul_le_mul hdk hdab (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((q_uv + 1) * d_ab) * (r ^ d_k * (r⁻¹) ^ d_ab) := by ring
  · set L_r : ℝ := Real.log (1 / r)
    have hll_le : |Real.log L_r| ≤ L_r + |Real.log (Real.log 2)| := by
      rcases le_total 1 L_r with h1 | h1
      · have hnn : 0 ≤ Real.log L_r := Real.log_nonneg h1
        have hle_self : Real.log L_r ≤ L_r := by
          have hexp := Real.add_one_le_exp (Real.log L_r)
          rw [Real.exp_log hlog_pos] at hexp
          linarith
        rw [abs_of_nonneg hnn]
        linarith [abs_nonneg (Real.log (Real.log 2))]
      · have hnp : Real.log L_r ≤ 0 := Real.log_nonpos hlog_pos.le h1
        have hmon : Real.log (Real.log 2) ≤ Real.log L_r :=
          Real.log_le_log (Real.log_pos (by norm_num)) hlog2_le
        have hlog2_lt1 : Real.log 2 ≤ 1 := by
          have hexp := Real.add_one_le_exp (Real.log 2)
          rw [Real.exp_log two_pos] at hexp
          linarith
        have hll2_np : Real.log (Real.log 2) ≤ 0 :=
          Real.log_nonpos (Real.log_pos (by norm_num)).le hlog2_lt1
        rw [abs_of_nonpos hnp, abs_of_nonpos hll2_np]
        linarith
    have hβ_bd := hβ_sq.2.2.2.1 hz_pos hz_le
    have hβ_pos : 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁ := hβ_sq.2.2.1 s₁
    set C_2l : ℝ := |β_cross| + faithfulOneLoopSlope F_sc * |Real.log ((M₁ : ℝ) / ℓ_conf)| +
      2 * faithfulOneLoopSlope F_sc * Real.log 2 + max 0 B_δ +
      faithfulOneLoopSlope F_sc *
        (β_cross / faithfulOneLoopSlope F_sc + |Real.log ((M₁ : ℝ) / ℓ_conf)|) +
      faithfulOneLoopSlope F_sc
    have hC2l_pos : 0 < C_2l := hβ_sq.2.1
    have hβ_hi : faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁ ≤
        faithfulOneLoopSlope F_sc * L_r + C_2l * (|Real.log L_r| + (q_uv : ℝ) + 1) := by
      have hu := (abs_le.mp hβ_bd).2
      dsimp only [C_2l, L_r, r, s₁] at hu ⊢
      linarith
    have h1_le : 1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁ ≤
        movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ * (1 + |Real.log r|) := by
      unfold movingOctaveBetaLogConst
      rw [habs_log]
      change 1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁ ≤
        (1 + faithfulOneLoopSlope F_sc + C_2l * (|Real.log (Real.log 2)| + (q_uv : ℝ) + 2)) *
          (1 + L_r)
      have hm := mul_le_mul_of_nonneg_left hll_le hC2l_pos.le
      have hstep1 : 1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁ ≤
          1 + faithfulOneLoopSlope F_sc * L_r + C_2l * L_r +
            C_2l * (|Real.log (Real.log 2)| + (q_uv : ℝ) + 1) := by
        linarith [hβ_hi, hm]
      have hextra : 0 ≤ L_r + faithfulOneLoopSlope F_sc + C_2l +
          C_2l * ((|Real.log (Real.log 2)| + (q_uv : ℝ) + 1) * L_r) := by
        have hc1_pos : 0 < faithfulOneLoopSlope F_sc := hβ_sq.1
        positivity
      have hrhs_eq :
          (1 + faithfulOneLoopSlope F_sc +
              C_2l * (|Real.log (Real.log 2)| + (q_uv : ℝ) + 2)) * (1 + L_r) =
            (1 + faithfulOneLoopSlope F_sc * L_r + C_2l * L_r +
              C_2l * (|Real.log (Real.log 2)| + (q_uv : ℝ) + 1)) +
            (L_r + faithfulOneLoopSlope F_sc + C_2l +
              C_2l * ((|Real.log (Real.log 2)| + (q_uv : ℝ) + 1) * L_r)) := by
        ring
      linarith [hstep1, hextra, hrhs_eq]
    have hp := pow_le_pow_left₀ (by linarith) h1_le q_log
    rwa [mul_pow] at hp

/-- **`ILWA2b` (`shortDist_twoPoint_and_wilsonC_of_fixedOctave_smallField`):**
    Connects `FOSC1a` (`globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox`) and `ILWA2a` on
    `cube4 (fixedOctaveSide M₁ q_uv)`:
    1. **Even-Torus Large-Field Tail & Rescaled `r⁻⁸ (1 + |log r|)^q` Two-Point Bound:**
       Exposes the `FOSC1a` rate constant `C_rate > 0` such that at `s₁(|z|)` (whenever
       `1 ≤ β_sc s₁`), `P(SFᶜ) ≤ 6 * M_oct^4 * C_rate * β^(8 * dim g) * exp(-β * ε_sf)` AND any
       bounded observables `|Ψ_a| ≤ B_a`, `|Ψ_b| ≤ B_b` with small-field truncated expectation
       `|ymExpect4D (1_{SF} * (Ψ_a * Ψ_b))| ≤ C_sf * (1 + β_sc s₁)^q_log` satisfy the continuum
       short-distance power-log bound `≤ C_tot * |z|⁻⁸ * (1 + |log |z||)^q_log`;
    2. **`#20` / `#45` Wilson Coefficient Agreement:**
       Whenever `wilsonC a b K_ord k z` decomposes at `s₁(|z|)` into a per-octave small-field/tree
       term `≤ C_pert * a₁^(dim_k - dim_a - dim_b) * (1 + β_sc s₁)^q_log` plus a remainder
       `≤ C_rem * |z|^(dim_k - dim_a - dim_b) * (1 + |log |z||)^q_log`, `clampedWilsonC ... z =
       wilsonC a b K_ord k z` identically. -/
theorem shortDist_twoPoint_and_wilsonC_of_fixedOctave_smallField
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (q_uv : ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} (B_δ : ℝ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ max 0 B_δ) :
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ (ε_sf : ℝ) {z : Spacetime4},
        0 < euclidNorm4 z → euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁ →
        (1 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ
            (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)) →
          ymExpect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))
            (cube4 (fixedOctaveSide M₁ q_uv))
            ((globalPlaqSmallFieldEvent F_sc ε_sf (fixedOctaveSide M₁ q_uv))ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          6 * (fixedOctaveSide M₁ q_uv : ℝ) ^ 4 * C_rate *
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                (8 * Module.finrank ℝ F_sc.lieAlg) *
            Real.exp (-(faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)) * ε_sf))) ∧
        ∀ (Ψ_a Ψ_b : (Link4D (cube4 (fixedOctaveSide M₁ q_uv)) → G_sc) → ℝ)
          {B_a B_b C_sf : ℝ} (q_log : ℕ),
          Continuous Ψ_a → Continuous Ψ_b →
          0 ≤ B_a → 0 ≤ B_b →
          (∀ U, |Ψ_a U| ≤ B_a) → (∀ U, |Ψ_b U| ≤ B_b) →
          |ymExpect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))
            (cube4 (fixedOctaveSide M₁ q_uv))
            ((globalPlaqSmallFieldEvent F_sc ε_sf (fixedOctaveSide M₁ q_uv)).indicator
              fun U ↦ Ψ_a U * Ψ_b U)| ≤
            max 0 C_sf *
              (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ q_log →
          ((twoLoopSpacing ℓ_conf M₁
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))⁻¹) ^ 8 *
            |ymExpect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)))
              (cube4 (fixedOctaveSide M₁ q_uv))
              (fun U ↦ Ψ_a U * Ψ_b U)| ≤
          (2 : ℝ) ^ (8 * (q_uv + 1)) *
            (max 0 C_sf * (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ q_log +
              B_a * B_b) *
            ((euclidNorm4 z)⁻¹) ^ 8 * (1 + |Real.log (euclidNorm4 z)|) ^ q_log) ∧
    (∀ (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → FullChannelIdx4D)
       (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
       (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
       (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
          Fin K_ord → Spacetime4 → ℂ)
       (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4)
       {C_pert C_rem : ℝ},
      0 < euclidNorm4 z → euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      0 ≤ C_pert → 0 ≤ C_rem →
      (2 : ℝ) ^ ((q_uv + 1) * (fullChanDim4D (embedTag4D a) + fullChanDim4D (embedTag4D b))) *
          C_pert *
          (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ (logPower a b K_ord k) +
          C_rem ≤
        ampBound a b K_ord k →
      ‖wilsonC a b K_ord k z‖ ≤
        C_pert *
            (twoLoopSpacing ℓ_conf M₁
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k) +
          C_rem *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) →
      clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k z =
        wilsonC a b K_ord k z) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  obtain ⟨C_rate, hCr_pos, htail_all⟩ :=
    (globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F_sc).2.2
  have heven_oct : fixedOctaveSide M₁ q_uv = 2 * (4 * 2 ^ q_uv * M₁) := by
    unfold fixedOctaveSide; ring
  refine ⟨⟨C_rate, hCr_pos, fun ε_sf {z} hz_pos hz_le ↦ ⟨fun hβ1 ↦ ?_, ?_⟩⟩, ?_⟩
  · exact htail_all heven_oct hβ1 ε_sf
  · intro Ψ_a Ψ_b B_a B_b C_sf q_log hΨa hΨb hBa hBb habs_a habs_b hsf_bd
    have hsc := movingOctave_powerLog_scaling_and_beta_poly_bound F_sc hℓ hM₁ q_uv hβc B_δ
      hδ_lo hδ_abs hz_pos hz_le
    let β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
      (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))
    let M_oct := fixedOctaveSide M₁ q_uv
    let E_sf := globalPlaqSmallFieldEvent F_sc ε_sf M_oct
    have hE_meas : MeasurableSet E_sf :=
      ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F_sc).1 ε_sf M_oct).2.2.1
    have hs_cont : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
    have hw_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_oct) hs_cont β₁
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β₁ (cube4 M_oct)
    have hprod_c : Continuous (fun U ↦ Ψ_a U * Ψ_b U) := hΨa.mul hΨb
    have hint_part : ∀ S : Set (Link4D (cube4 M_oct) → G_sc), MeasurableSet S →
        Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U *
          S.indicator (fun V ↦ Ψ_a V * Ψ_b V) U) (linkHaar4D G_sc (cube4 M_oct)) := by
      intro S hSm
      have hi : Integrable (S.indicator fun U ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U * (Ψ_a U * Ψ_b U))
          (linkHaar4D G_sc (cube4 M_oct)) :=
        ((hw_cont.mul hprod_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hSm
      refine hi.congr (Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ S <;> simp [hU]
    have hexp_split : ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct) (fun U ↦ Ψ_a U * Ψ_b U) =
        ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct)
          (E_sf.indicator fun U ↦ Ψ_a U * Ψ_b U) +
        ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct)
          (E_sfᶜ.indicator fun U ↦ Ψ_a U * Ψ_b U) := by
      unfold ymExpect4D
      rw [← add_div, ← integral_add (hint_part E_sf hE_meas) (hint_part E_sfᶜ hE_meas.compl)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ E_sf <;> simp [hU]
    have hlf_le : |ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct)
          (E_sfᶜ.indicator fun U ↦ Ψ_a U * Ψ_b U)| ≤ B_a * B_b := by
      unfold ymExpect4D
      rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have hint_b : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U * (B_a * B_b))
          (linkHaar4D G_sc (cube4 M_oct)) :=
        (hw_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc |∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U *
              E_sfᶜ.indicator (fun V ↦ Ψ_a V * Ψ_b V) U ∂linkHaar4D G_sc (cube4 M_oct)|
          ≤ ∫ U, |wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U *
              E_sfᶜ.indicator (fun V ↦ Ψ_a V * Ψ_b V) U| ∂linkHaar4D G_sc (cube4 M_oct) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U * (B_a * B_b)
              ∂linkHaar4D G_sc (cube4 M_oct) := by
            refine MeasureTheory.integral_mono (hint_part E_sfᶜ hE_meas.compl).abs hint_b fun U ↦ ?_
            dsimp only
            have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq β₁ U := Real.exp_pos _
            rw [abs_mul, abs_of_pos hw_pos]
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            by_cases hU : U ∈ E_sfᶜ
            · rw [Set.indicator_of_mem hU, abs_mul]
              exact mul_le_mul (habs_a U) (habs_b U) (abs_nonneg _) hBa
            · rw [Set.indicator_of_notMem hU, abs_zero]
              exact mul_nonneg hBa hBb
        _ = B_a * B_b * wilsonPartition4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct) := by
            rw [integral_mul_const]; unfold wilsonPartition4D; ring
    have hlog_ge1 : (1 : ℝ) ≤ (1 + |Real.log (euclidNorm4 z)|) ^ q_log :=
      one_le_pow₀ (by linarith [abs_nonneg (Real.log (euclidNorm4 z))])
    have habs_tot : |ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_oct) (fun U ↦ Ψ_a U * Ψ_b U)| ≤
        (max 0 C_sf * (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ q_log +
          B_a * B_b) * (1 + |Real.log (euclidNorm4 z)|) ^ q_log := by
      rw [hexp_split]
      have h1 := (abs_add_le _ _).trans (add_le_add hsf_bd hlf_le)
      have h2 := mul_le_mul_of_nonneg_left (hsc.2.2.2.2.2 q_log) (le_max_left 0 C_sf)
      have h3 : B_a * B_b ≤ (B_a * B_b) * (1 + |Real.log (euclidNorm4 z)|) ^ q_log :=
        le_mul_of_one_le_right (mul_nonneg hBa hBb) hlog_ge1
      linarith
    have hmul := mul_le_mul hsc.2.2.2.1 habs_tot (abs_nonneg _) (by positivity)
    linarith
  · intro opeBasis logPower ampBound wilsonC a b K_ord k z C_pert C_rem hz_pos hz_le
      hCp hCr hamp hw_bd
    have hsc := movingOctave_powerLog_scaling_and_beta_poly_bound F_sc hℓ hM₁ q_uv hβc B_δ
      hδ_lo hδ_abs hz_pos hz_le
    refine (clampedWilsonC_laws opeBasis logPower ampBound wilsonC a b K_ord k z).2 ?_
    set d_k := fullChanDim4D (opeBasis a b K_ord k)
    set d_a := fullChanDim4D (embedTag4D a)
    set d_b := fullChanDim4D (embedTag4D b)
    have hexp_eq : (d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ) = (d_k : ℝ) - ((d_a + d_b : ℕ) : ℝ) := by
      push_cast; ring
    have hpow_a := hsc.2.2.2.2.1 d_k (d_a + d_b)
    rw [← hexp_eq] at hpow_a
    have hlog_b := hsc.2.2.2.2.2 (logPower a b K_ord k)
    have hprod_pert :
        (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
            ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
          (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
            (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k) ≤
        ((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) *
          (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ (logPower a b K_ord k)) *
          ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by
      have hβ_pos_s : 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ
          (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z)) :=
        (movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁ q_uv hβc
          (le_max_left 0 B_δ) hδ_lo hδ_abs).2.2.1
          (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))
      have h1β_nn : 0 ≤ (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
          (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k) :=
        pow_nonneg (by linarith) (logPower a b K_ord k)
      have h2z_nn : 0 ≤ (2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) *
          (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hz_pos.le _)
      exact (mul_le_mul hpow_a hlog_b h1β_nn h2z_nn).trans_eq (by ring)
    have hcp_mul := mul_le_mul_of_nonneg_left hprod_pert hCp
    have hnonneg_env : 0 ≤ (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
        (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) :=
      mul_nonneg (Real.rpow_nonneg hz_pos.le _) (pow_nonneg (by positivity) _)
    have hamp_mul := mul_le_mul_of_nonneg_right hamp hnonneg_env
    calc ‖wilsonC a b K_ord k z‖
        ≤ C_pert *
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k) +
            C_rem * (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) := hw_bd
      _ = C_pert *
              ((twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
                  ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
                (1 + faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^ (logPower a b K_ord k)) +
            C_rem * ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by ring
      _ ≤ C_pert *
              (((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) *
                (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^
                  (logPower a b K_ord k)) *
                ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
                  (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))) +
            C_rem * ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) :=
          add_le_add hcp_mul le_rfl
      _ = ((2 : ℝ) ^ ((q_uv + 1) * (d_a + d_b)) * C_pert *
              (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_cross B_δ) ^ (logPower a b K_ord k) +
            C_rem) *
            ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := by ring
      _ ≤ ampBound a b K_ord k *
            ((euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
              (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) := hamp_mul
      _ = ampBound a b K_ord k *
            (euclidNorm4 z) ^ ((d_k : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) := by ring

/-! ## Section 3 (`ILWA3`): Hypercubic Parity `G_ball` OPE & `AnomalyAndOPEKernel` Weld -/

/-- Complexified `0`-spectator conditional two-point expectation at the floor-discretized symmetric
    midpoint pair `(x₀ + (1 / 2) • w, x₀ - (1 / 2) • w)` inside the `r_pair`-ball centered at `x₀`.
-/
def symMidpointPairExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r_pair : ℕ) [NeZero M]
    (x₀ : Spacetime4) (a_sp : ℝ)
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (W : Link4D (cube4 M) → G) (w : Spacetime4) : ℂ :=
  ((ballCondExpect G s β M r_pair (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
    (fun U ↦
      φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • w) μ / a_sp⌋)) U *
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • w) μ / a_sp⌋)) U)
    W : ℝ) : ℂ)

/-- **`ILWA3a` (`symMidpoint_diag_exact_even_and_oddTaylor_ope_bound` — zero open hypotheses):**
    1. **Exact `x₀`-Independent Midpoint Inversion Symmetry (`0` Rounding Defect):**
       For **every** continuum midpoint `x₀ : Spacetime4`, separation `w : Spacetime4`, spacing
       `a_sp : ℝ`, exterior configuration `W`, and single channel `φ`,
       `symMidpointPairExpect G s β M r_pair x₀ a_sp φ φ W (-w) =
         symMidpointPairExpect G s β M r_pair x₀ a_sp φ φ W w`;
    2. **Odd-Taylor (`k = 1, 3`, `deg4D α % 2 = 1`) Hypercubic Parity Drop + Cell-Lipschitz Weld:**
       Whenever `0 < euclidNorm4 z ≤ 1`, `ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord))
       + 9)`, `‖K_mid (-z) - K_mid z‖ ≤ |ε_par|` (`ε_par = 0` for all `a = b`!), a Taylor jet
       `S_jet` approximates `K_mid` at `±z` within `max 0 C_tay * |z|^(E_ope.M K_ord) + |ε_tay|`,
       and **only the even-degree sub-jet `S_jet.filter (fun α ↦ deg4D α % 2 = 0)`** matches the
       Wilson sum at `x₀` within `max 0 C_wmatch * |z|^(E_ope.M K_ord) + |ε_wmatch|`, every
       `(u_L, u_R)` with `ρ / |z|^9` cell-Lipschitz shift satisfies the full `mcboBallCondOPEDefect`
       bound. -/
theorem symMidpoint_diag_exact_even_and_oddTaylor_ope_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M] :
    (∀ (x₀ w : Spacetime4) (a_sp : ℝ)
       (φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
       (W : Link4D (cube4 M) → G),
      symMidpointPairExpect G s β M r_pair x₀ a_sp φ φ W (-w) =
        symMidpointPairExpect G s β M r_pair x₀ a_sp φ φ W w) ∧
    (∀ (E_ope : OPERemainderExponent4D) (x₀ z u_L u_R : Spacetime4) {a_sp ρ : ℝ},
      0 < euclidNorm4 z → euclidNorm4 z ≤ 1 →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∀ (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
        (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
        (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
        (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
        (W : Link4D (cube4 M) → G)
        (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ),
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W (-z) -
            symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W z‖ ≤ |ε_par| →
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W z -
            ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
          max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay| →
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W (-z) -
            ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
          max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay| →
        ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)) -
            (c_id + ∑ k : Fin K_ord, c_ope k *
              ((ballCondExpect G s β M r_pair
                (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
                (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))) W : ℝ) : ℂ))‖ ≤
          max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch| →
        ‖mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
            mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
          max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip| →
        ‖mcboBallCondOPEDefect G s β M r_pair
            (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
            φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
            φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
            c_id K_ord c_ope φ_ope
            (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
          (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
            (euclidNorm4 z) ^ (E_ope.M K_ord) +
          (|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)) := by
  refine ⟨fun x₀ w a_sp φ W ↦ ?_, ?_⟩
  · unfold symMidpointPairExpect
    have h1 : x₀ + (1 / 2 : ℝ) • (-w) = x₀ - (1 / 2 : ℝ) • w := by
      rw [smul_neg, sub_eq_add_neg]
    have h2 : x₀ - (1 / 2 : ℝ) • (-w) = x₀ + (1 / 2 : ℝ) • w := by
      rw [smul_neg, sub_neg_eq_add]
    rw [h1, h2]
    congr 2
    funext U
    exact mul_comm _ _
  · intro E_ope x₀ z u_L u_R a_sp ρ hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope
      S_jet c_jet W C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
      hpar htay_pos htay_neg hwmatch hlip
    let K_mid : Spacetime4 → ℂ := symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W
    let F_sym : Spacetime4 → ℂ := fun w ↦ (1 / 2 : ℂ) * (K_mid w + K_mid (-w))
    set B_t : ℝ := max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|
    have hF_even : F_sym (-z) = F_sym z := by
      dsimp only [F_sym]
      rw [neg_neg, add_comm]
    have hn_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hdiff_pos : ‖F_sym z - K_mid z‖ ≤ (1 / 2 : ℝ) * |ε_par| := by
      have hrew : F_sym z - K_mid z = (1 / 2 : ℂ) * (K_mid (-z) - K_mid z) := by
        dsimp only [F_sym]; ring
      rw [hrew, norm_mul, hn_half]
      exact mul_le_mul_of_nonneg_left hpar (by norm_num)
    have hdiff_neg : ‖F_sym (-z) - K_mid (-z)‖ ≤ (1 / 2 : ℝ) * |ε_par| := by
      have hrew : F_sym (-z) - K_mid (-z) = -(1 / 2 : ℂ) * (K_mid (-z) - K_mid z) := by
        dsimp only [F_sym]; rw [neg_neg]; ring
      rw [hrew, norm_mul, norm_neg, hn_half]
      exact mul_le_mul_of_nonneg_left hpar (by norm_num)
    have hFs_pos : ‖F_sym z - ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
        B_t + (1 / 2 : ℝ) * |ε_par| := by
      have htr := norm_add_le (F_sym z - K_mid z)
        (K_mid z - ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ))
      rw [sub_add_sub_cancel] at htr
      linarith
    have hFs_neg : ‖F_sym (-z) - ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
        B_t + (1 / 2 : ℝ) * |ε_par| := by
      have htr := norm_add_le (F_sym (-z) - K_mid (-z))
        (K_mid (-z) - ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ))
      rw [sub_add_sub_cancel] at htr
      linarith
    have hev_drop := even_kernel_odd_taylor_drop_preserves_bound F_sym S_jet c_jet
      hF_even hFs_pos hFs_neg
    have hK_even : ‖K_mid z -
          ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)‖ ≤
        B_t + |ε_par| := by
      have htr := norm_add_le (K_mid z - F_sym z)
        (F_sym z - ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ))
      rw [sub_add_sub_cancel, norm_sub_rev (K_mid z) (F_sym z)] at htr
      linarith
    have hmid_bd := mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch G s β
      (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
      φ_a φ_b c_id c_ope φ_ope (S_jet.filter (fun α ↦ deg4D α % 2 = 0)) c_jet z W
      hK_even hwmatch
    have hmid_norm : ‖mcboBallCondOPEDefect G s β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
        max 0 (max 0 C_tay + max 0 C_wmatch) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
          |(|ε_tay| + |ε_par| + |ε_wmatch|)| := by
      have hmax_nn : max 0 (max 0 C_tay + max 0 C_wmatch) = max 0 C_tay + max 0 C_wmatch :=
        max_eq_right (add_nonneg (le_max_left 0 C_tay) (le_max_left 0 C_wmatch))
      have habs_nn : |(|ε_tay| + |ε_par| + |ε_wmatch|)| = |ε_tay| + |ε_par| + |ε_wmatch| :=
        abs_of_nonneg (by positivity)
      rw [hmax_nn, habs_nn]
      dsimp only [B_t] at hmid_bd
      linarith
    have hfull := gball_ope_defect_of_symMidpoint_and_cellLip G s β E_ope x₀ z u_L u_R
      hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope W
      (max 0 C_tay + max 0 C_wmatch) C_lip (|ε_tay| + |ε_par| + |ε_wmatch|) ε_lip
      hmid_norm hlip
    have hmax_nn : max 0 (max 0 C_tay + max 0 C_wmatch) = max 0 C_tay + max 0 C_wmatch :=
      max_eq_right (add_nonneg (le_max_left 0 C_tay) (le_max_left 0 C_wmatch))
    have habs_nn : |(|ε_tay| + |ε_par| + |ε_wmatch|)| = |ε_tay| + |ε_par| + |ε_wmatch| :=
      abs_of_nonneg (by positivity)
    rw [hmax_nn, habs_nn] at hfull
    linarith

/-- **`ILWA3b-1` (`Layer3BIdentityCoverAnomalyAndOPEKernelHyp` — `0` `let`/`letI`/`have`/`haveI` in
    `Prop` signature):**
    Upgrades `Layer3BIdentityCoverShellWardOPEKernelHyp` (`SCWO3b-1`) across `#26` and `#46`:
    1. Replaces `#26` raw `latRenormSymDivStress → 0` by existence per `ν_dir : Fin 4` of a local
       Haar link-variation commutator `(r_sd, k_terms, e_at, g_step, K_pre)` (`SiteNear4D` +
       `Continuous`) whose Clover/plaquette Ward defect `latWardCloverDefect` tends to `0` on
       `OffDiagSchwartzSubmodule (r_ord + 2)`;
    2. Replaces all-`(u_L, u_R)` `#46` on `G_ball` by the symmetric-midpoint OPE defect at
       `(x₀ + (1 / 2) • z, x₀ - (1 / 2) • z)` plus `ρ / |z|^9` cell-discretization Lipschitz shift
       on `0 < |z| ≤ min 1 r_UV`. -/
def Layer3BIdentityCoverAnomalyAndOPEKernelHyp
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
  ∃ (base_renorm : CurvatureRenormTower4D) (d_poly : FullChannelIdx4D → ℕ) (z_tr : ℝ)
    (γ_lf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_col : FullChannelIdx4D → ℝ)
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
    (q_norm : ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R)) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ min 1 r_UV →
          ∀ᶠ m : ℕ in atTop,
            (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
                ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
                  (fun U ↦ Real.exp
                    (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                      (twoLoopTorusSide M₁ K m)
                      (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                          base_renorm) p_uv α m)
                      (c_col α) (p_uv α) (L_weib α) U))) W ≤
                Real.exp 2) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp
                (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (αs i) m) F_s.1)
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
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (basisChan u) m x U) ∧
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
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (basisChan (us i)) m)
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (basisChan ⟨(us i).1, js i⟩) m) F.1)
        atTop (𝓝 0)) ∧
    (∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          Tendsto (fun m : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  (ξ₀ j) m) i₀
                (fun x U ↦
                  latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                      base_renorm)
                    (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (e_at m) (g_step m) (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪mcSysVacuum sys hTimeRefl,
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • mcSysChannelState sys hTimeRefl (embedTag4D .scalar0pp) f +
              c₁ • mcSysChannelState sys hTimeRefl (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • mcSysChannelState sys hTimeRefl
                  (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f⟫_ℂ = 0 ∧
          mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f -
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ •
              mcSysVacuum sys hTimeRefl‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D,
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            mcSysState sys hTimeRefl (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
          atTop
          (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            Complex.I • mcSysState sys hTimeRefl s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_mid C_lip : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_mid ε_lip : ℕ → ℝ),
            Tendsto ε_mid atTop (𝓝 0) ∧
            Tendsto ε_lip atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                max 0 C_lf_ball * Real.exp
                  (-(γ_lf *
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              (∀ W ∈ G_ball m_idx,
                ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx))
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (fun μ ↦
                        ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                          twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (fun μ ↦
                        ⌊(x₀ - (1 / 2 : ℝ) • z) μ /
                          twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                    (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
                    K_ord
                    (fun k_idx ↦
                      clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
                    (fun k_idx ↦
                      idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                          d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                    W‖ ≤
                  max 0 C_mid * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_mid m_idx|) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                        (twoLoopTorusSide M₁ K m_idx)
                        (mcboPairBallRadius (euclidNorm4 z)
                          (twoLoopSpacing ℓ_conf M₁ m_idx))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
                        K_ord
                        (fun k_idx ↦
                          clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
                        (fun k_idx ↦
                          idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                              d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        W -
                      mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                        (twoLoopTorusSide M₁ K m_idx)
                        (mcboPairBallRadius (euclidNorm4 z)
                          (twoLoopSpacing ℓ_conf M₁ m_idx))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(x₀ - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
                        K_ord
                        (fun k_idx ↦
                          clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
                        (fun k_idx ↦
                          idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                              d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        W‖ ≤
                    max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip m_idx|)

/-- **`ILWA3b-2` (`Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverAnomalyAndOPEKernelHyp` (`0` `let`/`letI`/
    `have`/`haveI` in `Prop` signature). -/
def Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp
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
    Layer3BIdentityCoverAnomalyAndOPEKernelHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`ILWA3c` (`shellWardOPEKernel_of_anomalyAndOPEKernel`):**
    Welds `Layer3BIdentityCoverAnomalyAndOPEKernelHyp` into
    `Layer3BIdentityCoverShellWardOPEKernelHyp` via `SCWO2a` (Clover-defect Ward discharge) and
    `SCWO3a` (symmetric-midpoint + cell-Lipschitz `G_ball` OPE discharge at `min 1 r_UV`). -/
theorem shellWardOPEKernel_of_anomalyAndOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hanom : Layer3BIdentityCoverAnomalyAndOPEKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
      ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverShellWardOPEKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, r_UV, L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_e2,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_clov, h0mp, hst, hSpec_witnesses, hball_mid⟩ := hanom
  have hr_min_pos : 0 < min 1 r_UV := lt_min zero_lt_one hr_uv
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, min 1 r_UV,
    L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_min_pos, hweib_e2,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc,
    (ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp L F_faith hℓ M₁ β_cross δβ K hK_top
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)).mp
      hward_clov,
    h0mp, hst, hSpec_witnesses, ?_⟩
  intro a b K_ord x₀
  obtain ⟨C_mid, C_lip, hC_ml⟩ := hball_mid a b K_ord x₀
  refine ⟨max 0 C_mid + max 0 C_lip, fun z ρ hz_pos hz_min hρ_pos hρ_4 hρ_cap ↦ ?_⟩
  have hz_le1 : euclidNorm4 z ≤ 1 := le_trans hz_min (min_le_left 1 r_UV)
  obtain ⟨G_ball, C_lf_ball, ε_mid, ε_lip, hεm_lim, hεl_lim, hG_meas, hev_b⟩ :=
    hC_ml z ρ hz_pos hz_min hρ_pos hρ_4 hρ_cap
  have hε_sum : Tendsto (fun m : ℕ ↦ |ε_mid m| + |ε_lip m|) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hεm_lim).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hεl_lim)
  refine ⟨G_ball, C_lf_ball, fun m ↦ |ε_mid m| + |ε_lip m|, hε_sum, hG_meas, ?_⟩
  filter_upwards [hev_b] with m_idx ⟨htail, hmid, hlip⟩
  refine ⟨htail, fun u_L u_R hu_L hu_R W hW ↦ ?_⟩
  have hbd := gball_ope_defect_of_symMidpoint_and_cellLip G F_sc.wilsonPlaq (β_sc m_idx)
    E_ope x₀ z u_L u_R hz_pos hz_le1 hρ_cap _ _ _ _ _ W C_mid C_lip
    (ε_mid m_idx) (ε_lip m_idx) (hmid W hW) (hlip u_L u_R hu_L hu_R W hW)
  have hmax_sum : max 0 (max 0 C_mid + max 0 C_lip) = max 0 C_mid + max 0 C_lip :=
    max_eq_right (add_nonneg (le_max_left 0 C_mid) (le_max_left 0 C_lip))
  have habs_sum : |(|ε_mid m_idx| + |ε_lip m_idx|)| = |ε_mid m_idx| + |ε_lip m_idx| :=
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rwa [hmax_sum, habs_sum]

/-- **`ILWA3d` (`anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel`):**
    Lattice-limit implication from `Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp` to
    `Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp` under `0 < ℓ_conf`. -/
theorem anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hanom : Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact shellWardOPEKernel_of_anomalyAndOPEKernel F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K hK_top
    ν₀ hC₀ S hlaws ho4 hreal
    (hanom (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`ILWA3e` (`spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel`):**
    Crown route upgrade from `Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp` directly to
    `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel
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
    (hlayer3B_anom : Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel L F_sc hℓ hlayer3B_anom)

/-! ## Section 4 (`ILWA4`): `Rule 15.6` Concrete `SUNGroup 2` & `SU3Group` Verification -/

/-- **`ILWA4` (`su2_and_su3_ward_clover_and_shortDist_concrete` — zero open hypotheses):**
    Concrete `Rule 15.6` verification on `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`):
    1. Isotropic/anisotropic/trace decomposition `latRenormSymDivStress_iso_aniso_trace_decomp` on
       `SU3Group` at arbitrary `(P, a, x, U)`;
    2. `Rule 15.6` constant-spectator exact contact vanishing
       `ymExpect4D ... (spectatorLinkContactOp ...) = 0` on `SUNGroup 2` across all `β : ℝ`;
    3. Positive deep-UV radius cap `0 < movingOctaveRadiusCap 1 2` and positive log constant
       `0 < movingOctaveBetaLogConst (sunFaithfulGaugeCarrier 2 _) 1 2 0 (2 * c₁) 0`;
    4. Exact off-grid midpoint inversion symmetry `symMidpointPairExpect ... (-w) =
       symMidpointPairExpect ... w` on `SU3Group` `plaqStressTensorFieldCov` (`T_{01} × T_{01}`). -/
theorem su2_and_su3_ward_clover_and_shortDist_concrete
    {M r_pair : ℕ} [NeZero M]
    (P : CurvatureRenormTower4D) (a β : ℝ) (ν : Fin 4)
    (x : Site4D (cube4 M)) (U₃ W₃ : Link4D (cube4 M) → SU3Group)
    (e_at : Fin 1 → Site4D (cube4 M) → Link4D (cube4 M))
    (g_step : Fin 1 → SUNGroup 2)
    (K_pre : Fin 1 → Site4D (cube4 M) → (Link4D (cube4 M) → SUNGroup 2) → ℝ)
    (z_sites : Fin 2 → Site4D (cube4 M)) (x₀ w : Spacetime4) :
    latRenormSymDivStress su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
        (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a 0 ν x U₃ =
      a⁻¹ * P.Z_2pp_diag 0 * latSymDivStressCov su3GaugeCarrier.wilsonPlaq ν x U₃ +
      (2 * a)⁻¹ * (P.Z_2pp_off 0 - P.Z_2pp_diag 0) *
        (∑ μ ∈ Finset.univ.erase ν,
          (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq μ ν (x + Pi.single μ 1) U₃ -
            plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq μ ν (x - Pi.single μ 1) U₃)) +
      (8 * a)⁻¹ * P.Z_trace_mix 0 *
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq (x + Pi.single ν 1) U₃ -
          plaqCubeCellField su3GaugeCarrier.wilsonPlaq (x - Pi.single ν 1) U₃) ∧
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      (spectatorLinkContactOp (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (0 : Fin 2)
        (fun _ _ _ ↦ (1 : ℝ)) e_at g_step K_pre z_sites) = 0 ∧
    0 < movingOctaveRadiusCap 1 2 ∧
    0 < movingOctaveBetaLogConst (sunFaithfulGaugeCarrier 2 (by decide)) 1 2 0
      (2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide))) 0 ∧
    symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a
        (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq 0 1)
        (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq 0 1) W₃ (-w) =
      symMidpointPairExpect SU3Group su3GaugeCarrier.wilsonPlaq β M r_pair x₀ a
        (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq 0 1)
        (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq 0 1) W₃ w := by
  have h1 := latRenormSymDivStress_iso_aniso_trace_decomp su3GaugeCarrier su3GaugeCarrier.rep
    (fun _ ↦ M) (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a 0 ν x U₃
  have hcon_zero : spectatorLinkContactOp (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (0 : Fin 2)
      (fun _ _ _ ↦ (1 : ℝ)) e_at g_step K_pre z_sites = fun _ ↦ 0 := by
    funext U
    unfold spectatorLinkContactOp
    simp
  have h2 : ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      (spectatorLinkContactOp (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (0 : Fin 2)
        (fun _ _ _ ↦ (1 : ℝ)) e_at g_step K_pre z_sites) = 0 := by
    rw [hcon_zero]
    exact WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2)
      (sunGaugeCarrier 2 (by decide)).continuous_wilsonPlaq β (cube4 M) 0
  have hcap : 0 < movingOctaveRadiusCap 1 2 := by
    unfold movingOctaveRadiusCap
    exact lt_min (by norm_num) (by positivity)
  let F2 := sunFaithfulGaugeCarrier 2 (by decide)
  have hc1_pos : 0 < faithfulOneLoopSlope F2 := mul_pos (by positivity) F2.hc_R_pos
  have hlog_c : 0 < movingOctaveBetaLogConst F2 1 2 0 (2 * faithfulOneLoopSlope F2) 0 := by
    unfold movingOctaveBetaLogConst
    have hsub : 0 ≤ |2 * faithfulOneLoopSlope F2| +
        faithfulOneLoopSlope F2 * |Real.log ((2 : ℝ) / 1)| +
        2 * faithfulOneLoopSlope F2 * Real.log 2 + max 0 (0 : ℝ) +
        faithfulOneLoopSlope F2 *
          (2 * faithfulOneLoopSlope F2 / faithfulOneLoopSlope F2 +
            |Real.log ((2 : ℝ) / 1)|) +
        faithfulOneLoopSlope F2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hfac : 0 ≤ |Real.log (Real.log 2)| + ((0 : ℕ) : ℝ) + 2 := by positivity
    have hmul : 0 ≤ (|2 * faithfulOneLoopSlope F2| +
        faithfulOneLoopSlope F2 * |Real.log ((2 : ℝ) / 1)| +
        2 * faithfulOneLoopSlope F2 * Real.log 2 + max 0 (0 : ℝ) +
        faithfulOneLoopSlope F2 *
          (2 * faithfulOneLoopSlope F2 / faithfulOneLoopSlope F2 +
            |Real.log ((2 : ℝ) / 1)|) +
        faithfulOneLoopSlope F2) * (|Real.log (Real.log 2)| + ((0 : ℕ) : ℝ) + 2) :=
      mul_nonneg hsub hfac
    linarith
  have h5 := (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound SU3Group
    su3GaugeCarrier.wilsonPlaq β (M := M) (r_pair := r_pair) (K_ord := 0)).1
    x₀ w a (plaqStressTensorFieldCov su3GaugeCarrier.wilsonPlaq 0 1) W₃
  exact ⟨h1, h2, hcap, hlog_c, h5⟩

end

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
