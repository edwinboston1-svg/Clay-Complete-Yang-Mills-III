/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# UV Variance Floors (`h0mp`, `hst`, `hw_floor`), Sub-Weibull Collar Moment `hintr_mgf`,
# `4`-Sector Gram Weld, and Continuum `SO(4)` Symanzik Anisotropy Decomposition
# (`Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`, `IVFS1`–`IVFS4`)

Staked in `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C–9G, 9Y.8, 9AS, 9AV, 9BL, 9BT, and 9BV–9BW (Wall 3B.2 Wave-7 Synthesis).

## What this file proves

- **`IVFS1` (`ivfsWeylCurvDiff`, `ivfsBareFloorObs`, `ivfsBareFloorBound`,
  `canonicalReflWired_threeFloor_obs_and_zero_mean`,
  `reflPair_floor_of_smallField_plaq_twoPoint_floor`):**
  Proves (`0` open hypotheses) that across all three primary excited variance-floor sectors
  `j ∈ Fin 3` (`0^{-+}` pseudoscalar, `2^{++}_{01}` shear stress, and Weyl reflection-pair
  difference `.curvQuad 0 1 2 3 - .curvQuad 0 2 3 1`), the bare finite-stencil lattice
  observables are continuous, shift-covariant, uniformly bounded by `ivfsBareFloorBound j d`,
  and have **identically zero `fieldMean` (`= 0`)** at every coupling `β : ℝ` and box `cube4 M`
  (via `cellRefl0` oddness on `0^{-+}` and `2^{++}_{01}`, and `Equiv.swap 2 3` / `Equiv.swap 1 3`
  axis-swap oddness on `.curvQuad`), so under `canonicalReflWiredTower4D` (`ICNR4`) the rescaled
  `idcRawField` observables equal `(a_lat m)⁻¹ ^ 4 * ivfsBareFloorObs` eventually in `m`.
  Combines this with `SFLC1a` (`globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit`) and
  `TimePositiveSchwartz4D` (`shortDistanceRefBump4D`) to discharge `h0mp`, `hst`, and `hw_floor`
  simultaneously from local small-field `globalPlaqSmallFieldEvent` curvature two-point floors.
- **`IVFS2` (`exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow`,
  `hintr_mgf_of_collar_subWeibull_integer_moments`,
  `sun_fourSector_gram_and_filtration_weld`):**
  Proves (`0` open hypotheses) the sub-Weibull series inequality bounding fractional-exponent
  `exp(x ^ (1 / L))` (`1 ≤ L`, `0 ≤ x`) by geometric `(1 / 2)^n` terms plus integer-power
  `(2 ^ (L - 1) * x) ^ n / (n!) ^ L` terms, discharging `ICNR3`'s stretched-exponential collar
  MGF `hintr_mgf` directly from **integer** `n`-th collar moments (`c_weib = 2^L * c_mom`,
  `M_mgf = 2 + 2 * M_mom`), and welds `ICAC`'s `sun_allCoupling_fourSector_strict_gram_dominance`
  with quantitative diagonal/off-diagonal margin dominance (`((D - 1 : ℕ) : ℝ) * ε < v`).
- **`IVFS3` (`gaussianCurvWick_cbpb_o4_invariant_and_symanzik_o_a_sq`,
  `hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem`,
  `Layer3BIdentityCoverSO4AndUVFloorReducedHyp`,
  `Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp`,
  `nonPrimaryReflReduced_of_so4AndUVFloorReduced`,
  `clayComplete4D_of_simplyConnected_so4AndUVFloorReduced`,
  `sun_clayComplete4D_of_so4AndUVFloorReduced`,
  `su3_clayComplete4D_of_so4AndUVFloorReduced`):**
  Proves exact `O(4)` invariance of `SFLC2`'s `gaussianCurvWickSiteCorr4D` on
  `cbpbContCurvCovMat` and `O(a_m^2)` Symanzik rotation-defect decay on `offDiagShell4D 2 δ`,
  decomposes `n`-point `hrot_sc_mc` into an exact `D_so4`-covariant tree kernel + `O(a_m^2)`
  propagator anisotropy + perturbative loop remainder, and packages a `0`-`let`/`have`-in-`Prop`
  reduced Wall 3B.2 hypothesis surface retiring `base_renorm`, `z_tr`, `p_uv`, `c_p_uv`, `hpoly`,
  `hp_loop_le`, `IsReflWiredRenormPackage4D`, `hintr_mgf`, `hrot_sc_mc`, `h0mp`, `hst`, and
  `hw_floor` into `ICNR3` and `ClayCompleteYangMills4D`.
- **`IVFS4` (`sun_su2_su3_varianceFloors_fourSectorGram_and_cAFCube`):**
  Unconditional `Rule 15.6` verification (`0` open hypotheses) across `SUNGroup 2` (`SU(2)`,
  `cAFCube = 9 / 7744`) and QCD `SUNGroup 3` / `SU3Group` (`SU(3)`).

## Classical attribution (`W = 0`)

Sub-Weibull moment-MGF equivalence (Vershynin 2018), Symanzik `O(a^2)` hypercubic propagator
isotropy restoration (Symanzik 1983, Lüscher–Weisz 1985), and hyperoctahedral parity selection
rules on Wilson lattices (Wilson 1974) carry `W = 0`; the Lean 4 formalization and kernel welds
are what is earned.

## What this file does not prove

- `(UNB)` (`swapDefect4D ≤ 1 / 80` along the faithful two-loop schedule) is not proved.
- `hoffB`, `hseq`, and `hmgf` (Layer-2A UV polymer / MGF inputs) are not proved.
- Small-field `globalPlaqSmallFieldEvent` two-point floors and complement tails, integer
  sub-Weibull collar moments, `O(a_m^2)` tree propagator anisotropy and loop remainders, Ward/OPE
  continuum limits, single-channel poly/loop nonvanishing, diagonal/off-diagonal Gram margins,
  `hcold_sc`, and `hlayer2A_span` remain explicit hypotheses in
  `Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp`.
- `CLAY_STATEMENT_4D` remains `OPEN`; the four-dimensional continuum Yang–Mills mass gap is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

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
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

local instance ivfsTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (`IVFS1`): UV Variance Floors (`h0mp`, `hst`, `hw_floor`) under
`canonicalReflWiredTower4D` from `SFLC` Small-Field Curvature Moments
-/

section UVVarianceFloors

/-- Bare Weyl reflection-pair difference observable
    `latticeCurvQuadRaw R 0 1 2 3 - latticeCurvQuadRaw R 0 2 3 1`. -/
def ivfsWeylCurvDiff
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  latticeCurvQuadRaw R 0 1 2 3 x U - latticeCurvQuadRaw R 0 2 3 1 x U

/-- Unified bare finite-stencil observable family for the three excited Layer-3B variance-floor
    sectors: `0 ↦ plaqDualPseudoscalarField s` (`0^{-+}`), `1 ↦ plaqStressTensorField s 0 1`
    (`2^{++}_{01}`), and `2 ↦ ivfsWeylCurvDiff R` (Weyl `2^{++}`). -/
def ivfsBareFloorObs
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (s : G → ℝ) (R : ContUnitaryRep G d) (j : Fin 3) :
    Site4D N → (Link4D N → G) → ℝ :=
  match j with
  | 0 => plaqDualPseudoscalarField s
  | 1 => plaqStressTensorField s 0 1
  | 2 => ivfsWeylCurvDiff R

/-- Explicit compact-group uniform sup bound `|ivfsBareFloorObs s R j x U| ≤
    ivfsBareFloorBound j d`
    (`1` on `0^{-+}`, `8` on `2^{++}_{01}`, and `8 * d^2` on `ivfsWeylCurvDiff`). -/
def ivfsBareFloorBound (j : Fin 3) (d : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => 8
  | 2 => 8 * (d : ℝ) ^ 2

private lemma unitary_entry_norm_le_one_ivfs
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (i j : Fin d) :
    ‖R.ρ g i j‖ ≤ 1 := by
  have hu := congrFun (congrFun (R.ρ_unitary g) i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
  have hre := congrArg Complex.re hu
  simp only [Complex.re_sum, Complex.one_re] at hre
  have hz : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hterm : ∀ k : Fin d, (R.ρ g i k * star (R.ρ g i k)).re = ‖R.ρ g i k‖ ^ 2 :=
    fun k ↦ hz (R.ρ g i k)
  simp_rw [hterm] at hre
  have hsq : ‖R.ρ g i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun k : Fin d ↦ ‖R.ρ g i k‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (R.ρ g i j)]

private lemma abs_latticeCurvQuadRaw_le_ivfs
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    |latticeCurvQuadRaw R i j k l x U| ≤ 4 * (d : ℝ) ^ 2 := by
  unfold latticeCurvQuadRaw
  rw [abs_neg]
  set u₁ := orientedPlaqHolonomy4D U x i j
  set u₂ := orientedPlaqHolonomy4D U x j i
  set v₁ := orientedPlaqHolonomy4D U x k l
  set v₂ := orientedPlaqHolonomy4D U x l k
  calc |(((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)).trace).re|
      ≤ ‖((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)).trace‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ a : Fin d, ‖((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)) a a‖ :=
        norm_sum_le Finset.univ _
    _ ≤ ∑ _a : Fin d, (4 * (d : ℝ)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Matrix.mul_apply]
        calc ‖∑ b : Fin d, (R.ρ u₁ - R.ρ u₂) a b * (R.ρ v₁ - R.ρ v₂) b a‖
            ≤ ∑ b : Fin d, ‖(R.ρ u₁ - R.ρ u₂) a b * (R.ρ v₁ - R.ρ v₂) b a‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _b : Fin d, (4 : ℝ) := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              rw [norm_mul, Matrix.sub_apply, Matrix.sub_apply]
              have hA : ‖R.ρ u₁ a b - R.ρ u₂ a b‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by
                  linarith [unitary_entry_norm_le_one_ivfs R u₁ a b,
                    unitary_entry_norm_le_one_ivfs R u₂ a b])
              have hB : ‖R.ρ v₁ b a - R.ρ v₂ b a‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by
                  linarith [unitary_entry_norm_le_one_ivfs R v₁ b a,
                    unitary_entry_norm_le_one_ivfs R v₂ b a])
              calc ‖R.ρ u₁ a b - R.ρ u₂ a b‖ * ‖R.ρ v₁ b a - R.ρ v₂ b a‖
                  ≤ 2 * 2 := mul_le_mul hA hB (norm_nonneg _) zero_le_two
                _ = 4 := by norm_num
          _ = 4 * (d : ℝ) := by simp [mul_comm]
    _ = 4 * (d : ℝ) ^ 2 := by simp [sq, mul_assoc, mul_comm]

private lemma continuous_latticeCurvQuadRaw_ivfs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (i j k l : Fin 4) (x : Site4D N) :
    Continuous (latticeCurvQuadRaw R i j k l x) := by
  have hop : ∀ a b : Fin 4, Continuous (fun U : Link4D N → G ↦
      orientedPlaqHolonomy4D U x a b) := fun a b ↦ by
    unfold orientedPlaqHolonomy4D
    exact (((continuous_apply (x, a)).mul (continuous_apply (shiftSite4D x a, b))).mul
      (continuous_apply (shiftSite4D x b, a)).inv).mul (continuous_apply (x, b)).inv
  have hmat : ∀ a b : Fin 4, Continuous (fun U : Link4D N → G ↦
      R.ρ (orientedPlaqHolonomy4D U x a b)) := fun a b ↦
    continuous_pi fun r ↦ continuous_pi fun c ↦ (R.ρ_cont r c).comp (hop a b)
  have hprod : Continuous (fun U : Link4D N → G ↦
      (R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
        (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))) :=
    ((hmat i j).sub (hmat j i)).mul ((hmat k l).sub (hmat l k))
  unfold latticeCurvQuadRaw
  exact (Complex.continuous_re.comp
    (continuous_finsetSum Finset.univ fun r _ ↦
      (continuous_apply r).comp ((continuous_apply r).comp hprod))).neg

private lemma latticeCurvQuadRaw_swap_right_neg_ivfs
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j l k x U = -latticeCurvQuadRaw R i j k l x U := by
  unfold latticeCurvQuadRaw
  set A := R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)
  set B := R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k)
  have hneg : R.ρ (orientedPlaqHolonomy4D U x l k) - R.ρ (orientedPlaqHolonomy4D U x k l) =
      -B := by
    dsimp only [B]; abel
  rw [hneg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg]

private lemma latticeCurvQuadRaw_actConfIso_ofPerm_zero_ivfs
    {M : ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (σ : Equiv.Perm (Fin 4)) (i j k l : Fin 4)
    (U : Link4D (fun _ ↦ M) → G) :
    latticeCurvQuadRaw R i j k l (0 : Site4D (fun _ ↦ M)) (actConfIso G (ofPerm σ) U) =
      latticeCurvQuadRaw R (σ i) (σ j) (σ k) (σ l) (0 : Site4D (fun _ ↦ M)) U := by
  have hop : ∀ μ ν : Fin 4,
      orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U) (0 : Site4D (fun _ ↦ M)) μ ν =
        orientedPlaqHolonomy4D U (0 : Site4D (fun _ ↦ M)) (σ μ) (σ ν) := fun μ ν ↦ by
    have hsh : ∀ β : Fin 4,
        (fun κ : Fin 4 ↦ shiftSite4D (0 : Site4D (fun _ ↦ M)) β (σ⁻¹ κ)) =
          shiftSite4D (0 : Site4D (fun _ ↦ M)) (σ β) := fun β ↦ by
      funext κ; unfold shiftSite4D
      have hinv_eq : σ⁻¹ κ = σ.symm κ := rfl
      rw [hinv_eq]
      by_cases hκ : κ = σ β
      · subst hκ; rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]; rfl
      · have hne : σ.symm κ ≠ β := fun heq ↦ hκ (by rw [← heq]; simp)
        rw [Function.update_of_ne hne, Function.update_of_ne hκ]; rfl
    have hz : (fun κ : Fin 4 ↦ (0 : Site4D (fun _ ↦ M)) (σ⁻¹ κ)) = 0 := rfl
    unfold orientedPlaqHolonomy4D
    change U ((fun κ ↦ (0 : Site4D (fun _ ↦ M)) (σ⁻¹ κ)), σ μ) *
        U ((fun κ ↦ shiftSite4D (0 : Site4D (fun _ ↦ M)) μ (σ⁻¹ κ)), σ ν) *
        (U ((fun κ ↦ shiftSite4D (0 : Site4D (fun _ ↦ M)) ν (σ⁻¹ κ)), σ μ))⁻¹ *
        (U ((fun κ ↦ (0 : Site4D (fun _ ↦ M)) (σ⁻¹ κ)), σ ν))⁻¹ = _
    rw [hz, hsh μ, hsh ν]
  unfold latticeCurvQuadRaw
  rw [hop i j, hop j i, hop k l, hop l k]

private lemma latticeCurvQuadRaw_shift_ivfs
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4) (x v : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j k l (x + v) (shiftConfig v U) =
      latticeCurvQuadRaw R i j k l x U := by
  have hop : ∀ a b : Fin 4,
      orientedPlaqHolonomy4D (shiftConfig v U) (x + v) a b =
        orientedPlaqHolonomy4D U x a b := fun a b ↦ by
    have hsh : ∀ μ : Fin 4, shiftSite4D (x + v) μ = shiftSite4D x μ + v := fun μ ↦ by
      ext ν; unfold shiftSite4D
      by_cases hν : ν = μ
      · subst hν; simp; ring
      · simp [hν]
    unfold orientedPlaqHolonomy4D
    simp_rw [hsh, shiftConfig_apply]
  unfold latticeCurvQuadRaw
  rw [hop i j, hop j i, hop k l, hop l k]

private lemma abs_plaqStress01_le_eight_ivfs
    {N : Fin 4 → ℕ} {G : Type*} [Group G] {s : G → ℝ}
    (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (x : Site4D N) (U : Link4D N → G) :
    |plaqStressTensorField s 0 1 x U| ≤ 8 := by
  have h01 : (0 : Fin 4) ≠ 1 := fun h ↦ by cases h
  simp only [plaqStressTensorField, h01, ↓reduceIte]
  have hpos : 0 < 64 * s 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
          curvBilinear s (orientedCornerPlaq U x ε 0 α) (orientedCornerPlaq U x ε 1 α)|
      ≤ ∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
          |curvBilinear s (orientedCornerPlaq U x ε 0 α) (orientedCornerPlaq U x ε 1 α)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ε : Fin 4 → Bool, ∑ _α : Fin 4, (2 * s 1) :=
        Finset.sum_le_sum fun ε _ ↦ Finset.sum_le_sum fun α _ ↦
          abs_curvBilinear_le s habs _ _
    _ = 128 * s 1 := by
        have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 8 * (64 * s 1) := by linarith

/-- **`IVFS1a` (`canonicalReflWired_threeFloor_obs_and_zero_mean` — `0` open hypotheses):**
    1. Across all `j : Fin 3` (`0^{-+}`, `2^{++}_{01}`, and Weyl `ivfsWeylCurvDiff`),
       `ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j` is continuous, shift-covariant,
       uniformly bounded by `ivfsBareFloorBound j L.repDim`, and has **identically zero**
       `fieldMean` (`= 0`) at every coupling `β : ℝ` and box `cube4 M` (`centred = self`).
    2. Under `canonicalReflWiredTower4D` and `canonicalReflWiredPUV` (`F_sc.wilsonPlaq =
       L.carrier.wilsonPlaq`), eventually in `m : ℕ` the three Layer-3B rescaled observables
       (`φ_0mp`, `φ_st`, and `φ₁ - φ₂`) equal `(a_lat m)⁻¹ ^ 4 * ivfsBareFloorObs ... j`
       pointwise everywhere. -/
theorem canonicalReflWired_threeFloor_obs_and_zero_mean
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    (∀ (M : ℕ) [NeZero M] (β : ℝ) (j : Fin 3),
      (∀ x : Site4D (cube4 M),
        Continuous (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x)) ∧
      (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j (x + v) (shiftConfig v U) =
          ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U) ∧
      (∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        |ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U| ≤
          ivfsBareFloorBound j L.repDim) ∧
      fieldMean L.carrier.wilsonPlaq β (cube4 M)
          (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j) = 0 ∧
      centred L.carrier.wilsonPlaq β (cube4 M)
          (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j) =
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j) ∧
    (∀ᶠ m : ℕ in atTop,
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
              canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m) x U =
          (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
            ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep 0 x U ∧
        centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
              canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m) x U =
          (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
            ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep 1 x U ∧
        (centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
              canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
          centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
              canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) x U) =
          (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
            ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep 2 x U) := by
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj := L.carrier.wilsonPlaq_conj
  have hs_inv := L.carrier.wilsonPlaq_inv
  have hwp_eq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := by
    rw [hwp_eq, charPlaq_one_dim L.carrier.rep]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.carrier.two_le_dim)
  have habs_s : ∀ g : G, |L.carrier.wilsonPlaq g| ≤ L.carrier.wilsonPlaq 1 := by
    intro g
    rw [hwp_eq, charPlaq_one_dim L.carrier.rep]
    exact (Complex.abs_re_le_norm _).trans (by
      unfold ContUnitaryRep.char Matrix.trace Matrix.diag
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin L.repDim, ‖L.carrier.rep.ρ g i i‖
          ≤ ∑ _i : Fin L.repDim, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ unitary_entry_norm_le_one_ivfs L.carrier.rep g i i
        _ = (L.repDim : ℝ) := by simp)
  have hcurv_mean0 : ∀ (M : ℕ) [NeZero M] (β : ℝ) (i j k l : Fin 4),
      k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      fieldMean L.carrier.wilsonPlaq β (cube4 M)
        (latticeCurvQuadRaw L.carrier.rep i j k l) = 0 := by
    intro M _ β i j k l hkl hik hil hjk hjl
    unfold fieldMean cube4
    let σ := Equiv.swap k l
    have hsi : σ i = i := Equiv.swap_apply_of_ne_of_ne hik hil
    have hsj : σ j = j := Equiv.swap_apply_of_ne_of_ne hjk hjl
    have hsk : σ k = l := Equiv.swap_apply_left k l
    have hsl : σ l = k := Equiv.swap_apply_right k l
    have hinv : ymExpect4D G L.carrier.wilsonPlaq β (fun _ ↦ M)
        (fun U ↦ latticeCurvQuadRaw L.carrier.rep i j k l 0 (actConfIso G (ofPerm σ) U)) =
        ymExpect4D G L.carrier.wilsonPlaq β (fun _ ↦ M)
          (latticeCurvQuadRaw L.carrier.rep i j k l 0) :=
      ymExpect4D_actConfIso G (ofPerm σ) hs_conj hs_inv β
        (latticeCurvQuadRaw L.carrier.rep i j k l 0)
    have hpt : (fun U : Link4D (fun _ ↦ M) → G ↦
          latticeCurvQuadRaw L.carrier.rep i j k l 0 (actConfIso G (ofPerm σ) U)) =
        fun U ↦ -latticeCurvQuadRaw L.carrier.rep i j k l 0 U := funext fun U ↦ by
      rw [latticeCurvQuadRaw_actConfIso_ofPerm_zero_ivfs, hsi, hsj, hsk, hsl,
        latticeCurvQuadRaw_swap_right_neg_ivfs]
    have hneg : ymExpect4D G L.carrier.wilsonPlaq β (fun _ ↦ M)
        (fun U ↦ latticeCurvQuadRaw L.carrier.rep i j k l 0 (actConfIso G (ofPerm σ) U)) =
        -ymExpect4D G L.carrier.wilsonPlaq β (fun _ ↦ M)
          (latticeCurvQuadRaw L.carrier.rep i j k l 0) :=
      (congrArg (ymExpect4D G L.carrier.wilsonPlaq β (fun _ ↦ M)) hpt).trans
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G L.carrier.wilsonPlaq β (fun _ ↦ M)
          (latticeCurvQuadRaw L.carrier.rep i j k l 0))
    linarith
  have hbare : ∀ (M : ℕ) [NeZero M] (β : ℝ) (j : Fin 3),
      (∀ x : Site4D (cube4 M),
        Continuous (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x)) ∧
      (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j (x + v) (shiftConfig v U) =
          ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U) ∧
      (∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        |ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U| ≤
          ivfsBareFloorBound j L.repDim) ∧
      fieldMean L.carrier.wilsonPlaq β (cube4 M)
          (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j) = 0 ∧
      centred L.carrier.wilsonPlaq β (cube4 M)
          (ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j) =
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j := by
    intro M _ β j
    let P₁ := canonicalReflWiredTower4D (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    have hexM := fun (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) ↦
      hypercubeTag_cellRefl0_exact L.carrier F_faith.rep (fun _ : ℕ ↦ M)
        (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ β) P₁ 0 x U
    fin_cases j
    · have hcont : ∀ x : Site4D (cube4 M),
          Continuous (plaqDualPseudoscalarField L.carrier.wilsonPlaq x) :=
        fun x ↦ continuous_plaqDualPseudoscalarField hs_cont x
      have hsh : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          plaqDualPseudoscalarField L.carrier.wilsonPlaq (x + v) (shiftConfig v U) =
            plaqDualPseudoscalarField L.carrier.wilsonPlaq x U :=
        plaqDualPseudoscalarField_shift L.carrier.wilsonPlaq
      have hrefl : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          plaqDualPseudoscalarField L.carrier.wilsonPlaq (cellRefl0 x) U =
            (-1 : ℝ) * plaqDualPseudoscalarField L.carrier.wilsonPlaq x (reflLinkConfig0 U) := by
        intro x U
        have h := (hexM x U).2.1
        change (1 : ℝ)⁻¹ ^ 4 * plaqDualPseudoscalarField L.carrier.wilsonPlaq (cellRefl0 x) U =
          (-1 : ℝ) * ((1 : ℝ)⁻¹ ^ 4 *
            plaqDualPseudoscalarField L.carrier.wilsonPlaq x (reflLinkConfig0 U)) at h
        norm_num at h
        linarith
      have hm0 := (centredShiftScale_cellRefl0_and_partner_eq_self hs_conj hs_inv 1 β (-1)
        (Or.inr rfl) (plaqDualPseudoscalarField L.carrier.wilsonPlaq) hsh hrefl).1 rfl
      have hcen : centred L.carrier.wilsonPlaq β (cube4 M)
          (plaqDualPseudoscalarField L.carrier.wilsonPlaq) =
          plaqDualPseudoscalarField L.carrier.wilsonPlaq := by
        funext x U; unfold centred; rw [hm0, sub_zero]
      exact ⟨hcont, hsh, fun x U ↦ abs_plaqDualPseudoscalarField_le _ habs_s hs1_pos x U,
        hm0, hcen⟩
    · have hcont : ∀ x : Site4D (cube4 M),
          Continuous (plaqStressTensorField L.carrier.wilsonPlaq 0 1 x) :=
        fun x ↦ continuous_plaqStressTensorField hs_cont 0 1 x
      have hsh : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          plaqStressTensorField L.carrier.wilsonPlaq 0 1 (x + v) (shiftConfig v U) =
            plaqStressTensorField L.carrier.wilsonPlaq 0 1 x U :=
        plaqStressTensorField_shift L.carrier.wilsonPlaq 0 1
      have hrefl : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          plaqStressTensorField L.carrier.wilsonPlaq 0 1 (cellRefl0 x) U =
            (-1 : ℝ) *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1 x (reflLinkConfig0 U) := by
        intro x U
        have h := (hexM x U).2.2 0 1
        have h01 : (0 : Fin 4) ≠ 1 := fun c ↦ by cases c
        have h10 : (1 : Fin 4) ≠ 0 := fun c ↦ by cases c
        simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply,
          h01, h10, ↓reduceIte, add_zero,
          plaqStressTensorFieldCov_of_ne L.carrier.wilsonPlaq h01] at h
        change (1 : ℝ)⁻¹ ^ 4 *
            plaqStressTensorField L.carrier.wilsonPlaq 0 1 (cellRefl0 x) U =
          (-1 : ℝ) * (1 : ℝ) *
            ((1 : ℝ)⁻¹ ^ 4 *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1 x (reflLinkConfig0 U)) at h
        norm_num at h
        linarith
      have hm0 := (centredShiftScale_cellRefl0_and_partner_eq_self hs_conj hs_inv 1 β (-1)
        (Or.inr rfl) (plaqStressTensorField L.carrier.wilsonPlaq 0 1) hsh hrefl).1 rfl
      have hcen : centred L.carrier.wilsonPlaq β (cube4 M)
          (plaqStressTensorField L.carrier.wilsonPlaq 0 1) =
          plaqStressTensorField L.carrier.wilsonPlaq 0 1 := by
        funext x U; unfold centred; rw [hm0, sub_zero]
      exact ⟨hcont, hsh, fun x U ↦ abs_plaqStress01_le_eight_ivfs habs_s hs1_pos x U,
        hm0, hcen⟩
    · have hcont : ∀ x : Site4D (cube4 M),
          Continuous (ivfsWeylCurvDiff L.carrier.rep x) := fun x ↦
        (continuous_latticeCurvQuadRaw_ivfs L.carrier.rep 0 1 2 3 x).sub
          (continuous_latticeCurvQuadRaw_ivfs L.carrier.rep 0 2 3 1 x)
      have hsh : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          ivfsWeylCurvDiff L.carrier.rep (x + v) (shiftConfig v U) =
            ivfsWeylCurvDiff L.carrier.rep x U := fun x v U ↦ by
        unfold ivfsWeylCurvDiff
        rw [latticeCurvQuadRaw_shift_ivfs, latticeCurvQuadRaw_shift_ivfs]
      have hbd : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
          |ivfsWeylCurvDiff L.carrier.rep x U| ≤ 8 * (L.repDim : ℝ) ^ 2 := fun x U ↦ by
        unfold ivfsWeylCurvDiff
        have h1 := abs_latticeCurvQuadRaw_le_ivfs L.carrier.rep 0 1 2 3 x U
        have h2 := abs_latticeCurvQuadRaw_le_ivfs L.carrier.rep 0 2 3 1 x U
        exact (abs_sub _ _).trans (by linarith)
      have hm1 : fieldMean L.carrier.wilsonPlaq β (cube4 M)
          (latticeCurvQuadRaw L.carrier.rep 0 1 2 3) = 0 :=
        hcurv_mean0 M β 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hm2 : fieldMean L.carrier.wilsonPlaq β (cube4 M)
          (latticeCurvQuadRaw L.carrier.rep 0 2 3 1) = 0 :=
        hcurv_mean0 M β 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hm0 : fieldMean L.carrier.wilsonPlaq β (cube4 M)
          (ivfsWeylCurvDiff L.carrier.rep) = 0 := by
        unfold fieldMean ivfsWeylCurvDiff
        rw [ymExpect4D_sub G hs_cont β (cube4 M)
          (continuous_latticeCurvQuadRaw_ivfs L.carrier.rep 0 1 2 3 0)
          (continuous_latticeCurvQuadRaw_ivfs L.carrier.rep 0 2 3 1 0)]
        change fieldMean L.carrier.wilsonPlaq β (cube4 M)
            (latticeCurvQuadRaw L.carrier.rep 0 1 2 3) -
          fieldMean L.carrier.wilsonPlaq β (cube4 M)
            (latticeCurvQuadRaw L.carrier.rep 0 2 3 1) = 0
        rw [hm1, hm2, sub_self]
      have hcen : centred L.carrier.wilsonPlaq β (cube4 M)
          (ivfsWeylCurvDiff L.carrier.rep) = ivfsWeylCurvDiff L.carrier.rep := by
        funext x U; unfold centred; rw [hm0, sub_zero]
      exact ⟨hcont, hsh, hbd, hm0, hcen⟩
  refine ⟨hbare, ?_⟩
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let P_can := canonicalReflWiredTower4D a_lat ha_pos
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) P_can
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) P_can
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat j)
      (twoLoopBetaSchedule G L β_cross δβ j)
      (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  let m_sw : ℕ := max
    (max (idcSwitchLevel base_rl (embedTag4D .pseudoscalar0mp))
      (idcSwitchLevel base_rl (embedTag4D (.stress2pp 0 1))))
    (max (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 1 2 3)))
      (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 2 3 1))))
  filter_upwards [Filter.eventually_ge_atTop m_sw] with m hm x U
  have hsw0 : idcSwitchLevel base_rl (embedTag4D .pseudoscalar0mp) ≤ m :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hsw1 : idcSwitchLevel base_rl (embedTag4D (.stress2pp 0 1)) ≤ m :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hsw2 : idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 1 2 3)) ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hsw3 : idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 2 3 1)) ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
  have hp0 : canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) = 4 := rfl
  have hp1 : canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) = 4 := rfl
  have hp2 : canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) = 4 := rfl
  have hp3 : canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) = 4 := rfl
  have hraw0 : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl
      canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m =
      ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep 0 := by
    funext y W
    unfold idcRawField
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw0 h, hrl.1, hp0]
    change a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 * plaqDualPseudoscalarField L.carrier.wilsonPlaq y W) =
      plaqDualPseudoscalarField L.carrier.wilsonPlaq y W
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne), one_mul]
  have hraw1 : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl
      canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m =
      ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep 1 := by
    funext y W
    unfold idcRawField
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw1 h, hrl.1, hp1]
    have h01 : (0 : Fin 4) ≠ 1 := fun c ↦ by cases c
    simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply,
      h01, ↓reduceIte, add_zero, plaqStressTensorFieldCov_of_ne L.carrier.wilsonPlaq h01]
    change a_lat m ^ 4 *
        ((a_lat m)⁻¹ ^ 4 * plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W) =
      plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne), one_mul]
  have hZ_riem : ∀ i j k l : Fin 4,
      riemSymCurvZ P_can.Z_curvQuad i j k l m = (a_lat m)⁻¹ ^ 4 := fun _ _ _ _ ↦ by
    unfold riemSymCurvZ; dsimp only [P_can, canonicalReflWiredTower4D]; ring
  have hM_riem : ∀ i j k l a b c d' : Fin 4,
      riemSymCurvMix P_can.curvQuadMix i j k l m a b c d' = 0 := fun _ _ _ _ _ _ _ _ ↦ by
    unfold riemSymCurvMix; dsimp only [P_can, canonicalReflWiredTower4D]; ring
  have hraw_curv : ∀ (i j k l : Fin 4),
      idcSwitchLevel base_rl (embedTag4D (.curvQuad i j k l)) ≤ m →
      fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (latticeCurvQuadRaw L.carrier.rep i j k l) = 0 →
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl
          canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) m =
        latticeCurvQuadRaw L.carrier.rep i j k l := by
    intro i j k l hsw_c hfm0
    funext y W
    unfold idcRawField
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_c h, hrl.1]
    have hpc : canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) = 4 := rfl
    rw [hpc]
    simp only [latticeChannelObs4D]
    change a_lat m ^ 4 *
        (riemSymCurvZ P_can.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l y W +
          (∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix P_can.curvQuadMix i j k l m a b c d' *
            latticeCurvQuadRaw L.carrier.rep a b c d' y W) +
          0 * _ -
          (riemSymCurvZ P_can.Z_curvQuad i j k l m *
              fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (latticeCurvQuadRaw L.carrier.rep i j k l) +
            ∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix P_can.curvQuadMix i j k l m a b c d' * _)) =
      latticeCurvQuadRaw L.carrier.rep i j k l y W
    simp_rw [hZ_riem, hM_riem, hfm0]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, mul_zero, sub_zero]
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne), one_mul]
  have hraw2 := hraw_curv 0 1 2 3 hsw2
    (hcurv_mean0 (twoLoopTorusSide M₁ K m) _ 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide))
  have hraw3 := hraw_curv 0 2 3 1 hsw3
    (hcurv_mean0 (twoLoopTorusSide M₁ K m) _ 0 2 3 1
      (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, ?_, ?_⟩
  · rw [hplaq, hp0, one_mul, hraw0]
    unfold centredShiftScale aff
    rw [(hbare (twoLoopTorusSide M₁ K m) (β_sc m) 0).2.2.2.1, sub_zero]
  · rw [hplaq, hp1, one_mul, hraw1]
    unfold centredShiftScale aff
    rw [(hbare (twoLoopTorusSide M₁ K m) (β_sc m) 1).2.2.2.1, sub_zero]
  · rw [hplaq, hp2, hp3, one_mul, hraw2, hraw3]
    unfold centredShiftScale aff
    rw [hcurv_mean0 (twoLoopTorusSide M₁ K m) (β_sc m) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide),
      hcurv_mean0 (twoLoopTorusSide M₁ K m) (β_sc m) 0 2 3 1
        (by decide) (by decide) (by decide) (by decide) (by decide),
      sub_zero, sub_zero]
    unfold ivfsBareFloorObs ivfsWeylCurvDiff
    ring

private lemma measurableSet_globalPlaqSmallFieldEvent_ivfs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε : ℝ) (M : ℕ) [NeZero M] :
    MeasurableSet (globalPlaqSmallFieldEvent F ε M) := by
  have hop : IsOpen (globalPlaqSmallFieldEvent F ε M) := by
    have heq : globalPlaqSmallFieldEvent F ε M =
        ⋂ p : Plaquette4D (cube4 M),
          {U : Link4D (cube4 M) → G |
            F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) < ε} := by
      ext U; simp [globalPlaqSmallFieldEvent]
    rw [heq]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    have hp_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ plaquetteHolonomy4D U p) := by
      unfold plaquetteHolonomy4D
      exact (((continuous_apply (p.1, p.2.1.1)).mul
        (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
        (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
        (continuous_apply (p.1, p.2.1.2)).inv
    exact isOpen_lt (continuous_const.sub ((continuous_charPlaq G F.rep).comp hp_cont))
      continuous_const
  exact hop.measurableSet

/-- **`IVFS1b` (`reflPair_floor_of_smallField_plaq_twoPoint_floor`):**
    Combines `IVFS1a` with `SFLC1a` (`globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit`)
    and `TimePositiveSchwartz4D` (`shortDistanceRefBump4D`): whenever on
    `globalPlaqSmallFieldEvent F_sc (ε_sf m) M_m` (`‖ρ(U_p) - 1‖_F < √(2 * ε_sf m)`), the
    `(-1)`-signed two-point expectation of `ivfsBareFloorObs ... j` (`j ∈ Fin 3`) is bounded
    below by `2 * c_fl j` (`0 < c_fl j`) on the support of `reflPairOffDiag` while the
    large-field complement tail is bounded by `c_fl j`, all three Layer-3B variance-floor
    obligations (`h0mp`, `hst`, and `hw_floor`) hold under `canonicalReflWiredTower4D`! -/
theorem reflPair_floor_of_smallField_plaq_twoPoint_floor
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (B : TimePositiveSchwartz4D)
    (ε_sf : ℕ → ℝ) (hε_pos : ∀ m : ℕ, 0 < ε_sf m)
    (c_fl : Fin 3 → ℝ) (hc_pos : ∀ j : Fin 3, 0 < c_fl j)
    (hsf_lo : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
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
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))))
    (hlf_tail : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 * (ivfsBareFloorBound j L.repDim) ^ 2 *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
        c_fl j) :
    (∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      U ∈ globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m) ↔
        ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
          frobNorm (F_sc.rep.ρ (plaquetteHolonomy4D U p) - 1) <
            Real.sqrt (2 * ε_sf m)) ∧
    (∀ j : Fin 3, 0 < c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 0 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D .pseudoscalar0mp *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m),
              centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m)]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 1 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D (.stress2pp 0 1) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m),
              centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m)]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 2 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D (.curvQuad 0 1 2 3) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![fun x U ↦
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) x U,
              fun x U ↦
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) x U]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) := by
  have hfrob : ∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      U ∈ globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m) ↔
        ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
          frobNorm (F_sc.rep.ρ (plaquetteHolonomy4D U p) - 1) < Real.sqrt (2 * ε_sf m) :=
    fun m U ↦ (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit F_sc).2.2.1 (hε_pos m) U
  have hv_pos : ∀ j : Fin 3, 0 < c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2 :=
    fun j ↦ mul_pos (hc_pos j) (sq_pos_of_pos B.hf_int_pos)
  obtain ⟨hbare, hev_obs⟩ := canonicalReflWired_threeFloor_obs_and_zero_mean F_sc L F_faith
    hplaq hℓ M₁ β_cross δβ β_sc K
  set P := (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1
  have hP_re : ∀ x : SpacetimeN 2, P x = ((P x).re : ℂ) := fun x ↦ by
    have him0 : (P x).im = 0 := by
      dsimp only [P]
      rw [reflPair_apply]
      have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
      have h1 : (B.f (x 1)).im = 0 := B.hf_im _
      have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) = B.f (timeReflEquiv4 (x 0)) :=
        Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    exact Complex.ext rfl (by simp [him0])
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := fun x ↦ by
    dsimp only [P]
    rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) = B.f (timeReflEquiv4 (x 0)) :=
      Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B.hf_re_nonneg _) (B.hf_re_nonneg _)
  have hP_int_eq : (∫ x : SpacetimeN 2, (P x).re) = ((∫ v : Spacetime4, B.f v).re) ^ 2 := by
    have h1 := integral_reflPair B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
    have hf_int_im : (∫ v : Spacetime4, B.f v).im = 0 := by
      have him_comm := (Complex.imCLM.integral_comp_comm (B.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B.f v).im = ∫ v : Spacetime4, (B.f v).im at him_comm
      rw [him_comm]; simp [B.hf_im]
    have hconj_int : (starRingEnd ℂ) (∫ v : Spacetime4, B.f v) = ∫ v : Spacetime4, B.f v :=
      Complex.conj_eq_iff_im.mpr hf_int_im
    have hre_pull : (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re :=
      (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    rw [← hre_pull]; dsimp only [P]
    rw [h1, hconj_int, Complex.mul_re, hf_int_im, mul_zero, sub_zero, sq]
  have hP_re_int : Integrable (fun x : SpacetimeN 2 ↦ (P x).re) volume :=
    Complex.reCLM.integrable_comp (P.integrable (μ := volume))
  have hs_sc_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hsector : ∀ (j : Fin 3)
      (φ_seq : ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
      (∀ᶠ m : ℕ in atTop, ∀ x U,
        φ_seq m x U = (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
          ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U) →
      ∀ᶠ m : ℕ in atTop,
        c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
          (-1 : ℝ) * (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
            ![φ_seq m, φ_seq m] P).re := by
    intro j φ_seq hφ_ev
    filter_upwards [hφ_ev, hsf_lo j, hlf_tail j] with m hm_φ hm_sf hm_lf
    let M_m := twoLoopTorusSide M₁ K m
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    let E_sf := globalPlaqSmallFieldEvent F_sc (ε_sf m) M_m
    have hE_meas : MeasurableSet E_sf :=
      measurableSet_globalPlaqSmallFieldEvent_ivfs F_sc (ε_sf m) M_m
    have hφ_eq : φ_seq m = fun x U ↦ a_m⁻¹ ^ 4 *
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j x U :=
      funext fun x ↦ funext fun U ↦ hm_φ x U
    have hvec_eq : (![φ_seq m, φ_seq m] : Fin 2 → _) = fun _ : Fin 2 ↦ φ_seq m :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hvec_eq, latticeMixedSchwinger_const_eq, latticeSchwinger_apply_siteCorr]
    set corr := siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m (φ_seq m) 2
    have hpt_floor : ∀ x : SpacetimeN 2, P x ≠ 0 → c_fl j ≤ (-1 : ℝ) * corr x := by
      intro x hx
      let σ₀ := idxSite (cube4 M_m) (cellIdx a_m 2 x 0)
      let σ₁ := idxSite (cube4 M_m) (cellIdx a_m 2 x 1)
      let Ψ : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
        ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j σ₀ U *
          ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j σ₁ U
      have hΨ_cont : Continuous Ψ :=
        ((hbare M_m (β_sc m) j).1 σ₀).mul ((hbare M_m (β_sc m) j).1 σ₁)
      have hB_nn : 0 ≤ ivfsBareFloorBound j L.repDim := by
        fin_cases j
        · norm_num [ivfsBareFloorBound]
        · norm_num [ivfsBareFloorBound]
        · dsimp only [ivfsBareFloorBound]; positivity
      have hΨ_bd : ∀ U, |Ψ U| ≤ (ivfsBareFloorBound j L.repDim) ^ 2 := fun U ↦ by
        dsimp only [Ψ]; rw [abs_mul, sq]
        exact mul_le_mul ((hbare M_m (β_sc m) j).2.2.1 σ₀ U)
          ((hbare M_m (β_sc m) j).2.2.1 σ₁ U) (abs_nonneg _) hB_nn
      have hcorr_val : corr x = a_m⁻¹ ^ 8 *
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Ψ := by
        dsimp only [corr]
        unfold siteCorr siteCorrSites
        simp_rw [Fin.prod_univ_two, hφ_eq]
        have hmul : (fun U : Link4D (cube4 M_m) → G ↦
            (a_m⁻¹ ^ 4 * ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j σ₀ U) *
              (a_m⁻¹ ^ 4 * ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j σ₁ U)) =
            fun U ↦ a_m⁻¹ ^ 8 * Ψ U := funext fun U ↦ by dsimp only [Ψ]; ring
        change ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) _ = _
        rw [hmul, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      have hsplit_ind : Ψ = fun U ↦ E_sf.indicator Ψ U + E_sfᶜ.indicator Ψ U :=
        (Set.indicator_self_add_compl E_sf Ψ).symm
      have hB_cont := continuous_wilsonBoltzmann4D (N := cube4 M_m) G hs_sc_cont (β_sc m)
      have hZ_pos : 0 < wilsonPartition4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) :=
        wilsonPartition4D_pos G hs_sc_cont (β_sc m) (cube4 M_m)
      have hint_sf : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          E_sf.indicator Ψ U) (linkHaar4D G (cube4 M_m)) := by
        have heq_i : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            E_sf.indicator Ψ U) =
            E_sf.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Ψ U) :=
          funext fun U ↦ by by_cases hU : U ∈ E_sf <;> simp [hU]
        rw [heq_i]
        exact (integrable_continuous_linkHaar4D G (hB_cont.mul hΨ_cont)).indicator hE_meas
      have hint_lf : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          E_sfᶜ.indicator Ψ U) (linkHaar4D G (cube4 M_m)) := by
        have heq_i : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            E_sfᶜ.indicator Ψ U) =
            E_sfᶜ.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Ψ U) :=
          funext fun U ↦ by by_cases hU : U ∈ E_sf <;> simp [hU]
        rw [heq_i]
        exact (integrable_continuous_linkHaar4D G (hB_cont.mul hΨ_cont)).indicator hE_meas.compl
      have hint_1c : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          E_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G (cube4 M_m)) := by
        have heq_i : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            E_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
            E_sfᶜ.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)) :=
          funext fun U ↦ by by_cases hU : U ∈ E_sf <;> simp [hU]
        rw [heq_i]
        exact (integrable_continuous_linkHaar4D G hB_cont).indicator hE_meas.compl
      have hym_add : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) Ψ =
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_sf.indicator Ψ) +
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_sfᶜ.indicator Ψ) := by
        conv_lhs => rw [hsplit_ind]
        unfold ymExpect4D
        rw [← add_div]
        congr 1
        have hrew : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (E_sf.indicator Ψ U + E_sfᶜ.indicator Ψ U)) =
            fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * E_sf.indicator Ψ U +
              wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * E_sfᶜ.indicator Ψ U :=
          funext fun _ ↦ mul_add _ _ _
        rw [hrew, integral_add hint_sf hint_lf]
      have hlf_abs : |ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_sfᶜ.indicator Ψ)| ≤
          (ivfsBareFloorBound j L.repDim) ^ 2 *
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_sfᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
        unfold ymExpect4D
        rw [abs_div, abs_of_pos hZ_pos, mul_div_assoc', div_le_div_iff_of_pos_right hZ_pos]
        calc |∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * E_sfᶜ.indicator Ψ U
              ∂(linkHaar4D G (cube4 M_m))|
            ≤ ∫ U, ‖wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * E_sfᶜ.indicator Ψ U‖
              ∂(linkHaar4D G (cube4 M_m)) :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ ≤ ∫ U, (ivfsBareFloorBound j L.repDim) ^ 2 *
              (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                E_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G (cube4 M_m)) := by
              refine integral_mono hint_lf.norm (hint_1c.const_mul _) fun U ↦ ?_
              have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U :=
                Real.exp_pos _
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
              by_cases hU : U ∈ E_sf
              · simp [hU]
              · simp only [Set.mem_compl_iff, hU, not_false_eq_true, Set.indicator_of_mem,
                  mul_one]
                calc wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * |Ψ U|
                    ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                        (ivfsBareFloorBound j L.repDim) ^ 2 :=
                      mul_le_mul_of_nonneg_left (hΨ_bd U) hw_pos.le
                  _ = (ivfsBareFloorBound j L.repDim) ^ 2 *
                        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := mul_comm _ _
          _ = (ivfsBareFloorBound j L.repDim) ^ 2 *
              ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                E_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (cube4 M_m)) :=
              integral_const_mul _ _
      have ha8_nn : 0 ≤ a_m⁻¹ ^ 8 :=
        pow_nonneg (inv_nonneg.mpr ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).le) 8
      have h1 := hm_sf x hx
      have h2 := mul_le_mul_of_nonneg_left hlf_abs ha8_nn
      have h3 : a_m⁻¹ ^ 8 *
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (E_sfᶜ.indicator Ψ) ≤ c_fl j := by
        have hle := (mul_le_mul_of_nonneg_left (le_abs_self _) ha8_nn).trans h2
        rw [← mul_assoc] at hle
        exact hle.trans hm_lf
      rw [hcorr_val, hym_add]
      linarith
    have hmem : MemLp (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ)) ⊤ volume :=
      memLp_siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m (φ_seq m) 2
    have hprod_swap : Integrable (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ) * P x) volume :=
      (P.integrable (μ := volume)).bdd_mul hmem.aestronglyMeasurable
        (c := siteCorrBound F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (φ_seq m) 2)
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_siteCorr_le _ _ _ _ _ 2 x)
    have hprod_c : Integrable (fun x : SpacetimeN 2 ↦ P x * ((corr x : ℝ) : ℂ)) volume :=
      hprod_swap.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hpt_re : ∀ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re = (P x).re * corr x := by
      intro x; conv_lhs => rw [hP_re x]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hreal_int : (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
        ∫ x : SpacetimeN 2, (P x).re * corr x := by
      have hcomm := (Complex.reCLM.integral_comp_comm hprod_c).symm
      change (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
        ∫ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re at hcomm
      rw [hcomm]
      exact integral_congr_ae (Eventually.of_forall hpt_re)
    rw [hreal_int, ← integral_const_mul]
    have hcorr_int : Integrable (fun x : SpacetimeN 2 ↦ (-1 : ℝ) * ((P x).re * corr x))
      volume := by
      have hre_p : Integrable (fun x : SpacetimeN 2 ↦ (P x * ((corr x : ℝ) : ℂ)).re) volume :=
        Complex.reCLM.integrable_comp hprod_c
      have hrew : (fun x : SpacetimeN 2 ↦ (-1 : ℝ) * ((P x).re * corr x)) =
          fun x ↦ (-1 : ℝ) * (P x * ((corr x : ℝ) : ℂ)).re :=
        funext fun x ↦ by rw [hpt_re x]
      rw [hrew]; exact hre_p.const_mul (-1)
    calc c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2
        = ∫ x : SpacetimeN 2, c_fl j * (P x).re := by
          rw [← hP_int_eq, integral_const_mul]
      _ ≤ ∫ x : SpacetimeN 2, (-1 : ℝ) * ((P x).re * corr x) := by
          refine integral_mono (hP_re_int.const_mul (c_fl j)) hcorr_int fun x ↦ ?_
          by_cases hx0 : P x = 0
          · simp [hx0]
          · have hpt := hpt_floor x hx0
            have hnn := hP_nn x
            calc c_fl j * (P x).re ≤ ((-1 : ℝ) * corr x) * (P x).re :=
                  mul_le_mul_of_nonneg_right hpt hnn
              _ = (-1 : ℝ) * ((P x).re * corr x) := by ring
  have hθ0 : tagThetaSign4D .pseudoscalar0mp = -1 := by norm_num [tagThetaSign4D]
  have hθ1 : tagThetaSign4D (.stress2pp 0 1) = -1 := by norm_num [tagThetaSign4D]
  have hθ2 : tagThetaSign4D (.curvQuad 0 1 2 3) = -1 := by norm_num [tagThetaSign4D]
  rw [hθ0, hθ1, hθ2]
  exact ⟨hfrob, hv_pos,
    hsector 0 _ (hev_obs.mono fun m hm x U ↦ (hm x U).1),
    hsector 1 _ (hev_obs.mono fun m hm x U ↦ (hm x U).2.1),
    hsector 2 _ (hev_obs.mono fun m hm x U ↦ (hm x U).2.2)⟩

end UVVarianceFloors

/-!
## Section 2 (`IVFS2`): Sub-Weibull Collar Integer Moments for `hintr_mgf` and
`ICAC` `4`-Sector Gram Witness Weld
-/

section SubWeibullMomentsAndFourSectorGram

/-- **`IVFS2a` (`exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow` — `0` open hypotheses):**
    Elementary sub-Weibull power-series inequality: for every integer `1 ≤ L`, real `0 ≤ x`,
    and truncation `N : ℕ`,
    `∑ n ∈ range N, (x ^ (1 / L)) ^ n / n! ≤ ∑ n ∈ range N, ((1 / 2) ^ n + (2 ^ (L -
      1) * x) ^ n / (n!) ^ L)`,
    and for `x ≤ Z_max` (`0 ≤ Z_max`), `Real.exp (x ^ (1 / L))` is bounded by the `N`-term sum
    plus the monotone Taylor tail `Real.exp (Z_max ^ (1 / L)) - ∑ n ∈ range N, (Z_max ^ (1 /
      L)) ^ n / n!`. -/
theorem exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow
    {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    (∀ n : ℕ,
      (x ^ (1 / (L : ℝ))) ^ n / (Nat.factorial n : ℝ) ≤
        (1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L) ∧
    (∀ N : ℕ,
      ∑ n ∈ Finset.range N, (x ^ (1 / (L : ℝ))) ^ n / (Nat.factorial n : ℝ) ≤
        ∑ n ∈ Finset.range N,
          ((1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L)) ∧
    (∀ {Z_max : ℝ}, x ≤ Z_max → ∀ N : ℕ,
      Real.exp (x ^ (1 / (L : ℝ))) ≤
        (∑ n ∈ Finset.range N,
          ((1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L)) +
        (Real.exp (Z_max ^ (1 / (L : ℝ))) -
          ∑ n ∈ Finset.range N, (Z_max ^ (1 / (L : ℝ))) ^ n / (Nat.factorial n : ℝ))) := by
  set z : ℝ := x ^ (1 / (L : ℝ))
  have hz_nn : 0 ≤ z := Real.rpow_nonneg hx _
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_pow : z ^ L = x := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hL_ne, Real.rpow_one]
  have hterm : ∀ n : ℕ,
      z ^ n / (Nat.factorial n : ℝ) ≤
        (1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L := by
    intro n
    set u : ℝ := z ^ n / (Nat.factorial n : ℝ)
    set a : ℝ := (1 / 2 : ℝ) ^ n
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hfn_pos : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hrhs2_nn : 0 ≤ ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L := by
      positivity
    rcases le_or_gt u a with hua | hau
    · linarith
    · have h1le : 1 ≤ u / a := (one_le_div ha_pos).mpr hau.le
      have hpow_le : (u / a) ^ 1 ≤ (u / a) ^ L := pow_le_pow_right₀ h1le hL
      rw [pow_one, div_pow] at hpow_le
      have hmul_a := mul_le_mul_of_nonneg_right hpow_le ha_pos.le
      rw [div_mul_cancel₀ _ ha_pos.ne'] at hmul_a
      have ha_pow : a ^ L = a ^ (L - 1) * a := by
        have hL_eq : L = (L - 1) + 1 := by omega
        conv_lhs => rw [hL_eq, pow_succ]
      have hu_eq : u ^ L / a ^ L * a =
          ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L := by
        rw [ha_pow, ← div_div, div_mul_cancel₀ _ ha_pos.ne']
        dsimp only [u, a]
        rw [div_pow, ← pow_mul, mul_comm n L, pow_mul, hz_pow]
        have ha_inv : ((1 / 2 : ℝ) ^ n) ^ (L - 1) = (((2 : ℝ) ^ (L - 1)) ^ n)⁻¹ := by
          rw [← pow_mul, mul_comm n (L - 1), pow_mul, one_div, inv_pow, inv_pow]
        rw [ha_inv, div_inv_eq_mul, div_mul_eq_mul_div, ← mul_pow, mul_comm (x) _]
      rw [hu_eq] at hmul_a
      linarith [ha_pos.le]
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, z ^ n / (Nat.factorial n : ℝ) ≤
        ∑ n ∈ Finset.range N,
          ((1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (L - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ L) :=
    fun N ↦ Finset.sum_le_sum fun n _ ↦ hterm n
  refine ⟨hterm, hsum, fun {Z_max} hxZ N ↦ ?_⟩
  set zM : ℝ := Z_max ^ (1 / (L : ℝ))
  have hz_le_zM : z ≤ zM :=
    Real.rpow_le_rpow hx hxZ (by positivity)
  have hhas_z : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hhas_zM : HasSum (fun k : ℕ ↦ zM ^ k / (k.factorial : ℝ)) (Real.exp zM) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp zM
  have htail := sum_le_hasSum (Finset.range N)
    (fun k _ ↦ sub_nonneg.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hz_nn hz_le_zM k) (Nat.cast_nonneg k.factorial)))
    (hhas_zM.sub hhas_z)
  rw [Finset.sum_sub_distrib] at htail
  linarith [hsum N]

/-- **`IVFS2b` (`hintr_mgf_of_collar_subWeibull_integer_moments`):**
    Discharges `ICNR3`'s fractional-exponent `(2 * R_m + 1)`-collar stretched-exponential MGF
    `hintr_mgf` directly from **integer** `n`-th collar moments: if
    `ballCondExpect ... (G_loc.indicator (|annulusCondCentred|^n)) W ≤ M_mom * (c_mom α *
      R_m^{-p_uv α})^n * (n!) ^ (L_weib α)`,
    then `hintr_mgf` holds with `c_weib α = 2 ^ (L_weib α) * c_mom α` (`0 < c_weib α`) and
    `M_mgf = 2 + 2 * M_mom` (`1 ≤ 2 + 2 * M_mom`). -/
theorem hintr_mgf_of_collar_subWeibull_integer_moments
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mom r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_nn : 0 ≤ M_mom)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_mom C_lf_1 : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_mom α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hmom : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ (n : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              (fun U ↦
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m) 0 U| ^
                    n)) W ≤
          M_mom *
            (c_mom α *
              ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv α)) ^ n *
            (Nat.factorial n : ℝ) ^ (L_weib α)) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    1 ≤ 2 + 2 * M_mom ∧
    (∀ α : FullChannelIdx4D, 0 < (2 : ℝ) ^ (L_weib α) * c_mom α) ∧
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              (fun U ↦
                Real.exp (((((2 : ℝ) ^ (L_weib α) * c_mom α))⁻¹ *
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) ^ (p_uv α) *
                  |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m) 0 U|) ^
                  (1 / (L_weib α : ℝ))))) W ≤
            2 + 2 * M_mom) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) := by
  have h1le : 1 ≤ 2 + 2 * M_mom := by linarith
  have hc_weib_pos : ∀ α : FullChannelIdx4D, 0 < (2 : ℝ) ^ (L_weib α) * c_mom α :=
    fun α ↦ mul_pos (by positivity) (hc_pos α)
  refine ⟨h1le, hc_weib_pos, fun α {δ} hδ hδ_uv ↦ ?_⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hev_a : ∀ᶠ m : ℕ in atTop, 16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing ℓ_conf
    M₁ m ≤ δ := by
    have ht : Tendsto (fun m : ℕ ↦ 16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      rw [← mul_zero (16 * ((0 : ℕ) + 3 : ℝ))]
      exact hsp.2.2.2.const_mul (16 * ((0 : ℕ) + 3 : ℝ))
    exact ht.eventually (Iic_mem_nhds hδ)
  filter_upwards [hev_a, hmom α hδ hδ_uv] with m hm_a hm_mom
  refine ⟨fun W ↦ ?_, hm_mom.2⟩
  let M_m := twoLoopTorusSide M₁ K m
  let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
  let r_ball := 2 * R_m + 1
  let ψ_m := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  let c_w := (2 : ℝ) ^ (L_weib α) * c_mom α
  have hR1 : 1 ≤ R_m := (uvAnnulusRadius_bounds (hsp.1 m) hδ hm_a).1
  have hR_pos : (0 : ℝ) < (R_m : ℝ) := by exact_mod_cast hR1
  have hc_m_pos : 0 < c_mom α := hc_pos α
  have hpref_nn : 0 ≤ c_w⁻¹ * (R_m : ℝ) ^ (p_uv α) :=
    mul_nonneg (inv_nonneg.mpr (hc_weib_pos α).le) (pow_nonneg hR_pos.le _)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hψ_cont : ∀ z, Continuous (ψ_m z) :=
    (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m).1
  have hA_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|) :=
    (continuous_annulusCondCentred G hs_cont (β_sc m) hψ_cont 0).abs
  let A_fn : (Link4D (cube4 M_m) → G) → ℝ :=
    fun U ↦ |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m ψ_m 0 U|
  let X_fn : (Link4D (cube4 M_m) → G) → ℝ :=
    fun U ↦ c_w⁻¹ * (R_m : ℝ) ^ (p_uv α) * A_fn U
  let Z_max : ℝ := c_w⁻¹ * (R_m : ℝ) ^ (p_uv α) * max 0 (2 * siteZeroSupNorm ψ_m)
  have hZ_max_nn : 0 ≤ Z_max := mul_nonneg hpref_nn (le_max_left 0 _)
  have hX_le : ∀ U, X_fn U ≤ Z_max := fun U ↦ by
    dsimp only [X_fn, Z_max, A_fn]
    have hb := (annulusCondCentred_abs_le_two_mul_supNorm hs_cont (β_sc m) hR1 ψ_m (hψ_cont 0)
      U).trans (le_max_right 0 _)
    exact mul_le_mul_of_nonneg_left hb hpref_nn
  have hX_nn : ∀ U, 0 ≤ X_fn U := fun U ↦ mul_nonneg hpref_nn (abs_nonneg _)
  have : IsProbabilityMeasure (ballLinkHaar G M_m r_ball 0) := by
    unfold ballLinkHaar; infer_instance
  have hZ_part_pos : 0 < ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0 W :=
    ballCondPartition_pos G hs_cont (β_sc m) M_m r_ball 0 W
  have hpatch_cont : Continuous (fun u_in : Subtype (ballLinkPred M_m r_ball 0) → G ↦
      patchBallLinks M_m r_ball 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M_m r_ball 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M_m r_ball 0))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hw_cont : Continuous (fun u_in ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs_cont (β_sc m)).comp hpatch_cont
  have hG_m : MeasurableSet (G_loc α m R_m) := hG_meas α m R_m
  have hind_int : ∀ {Φ : (Link4D (cube4 M_m) → G) → ℝ}, Continuous Φ →
      Integrable (fun u_in ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
          (G_loc α m R_m).indicator Φ (patchBallLinks M_m r_ball 0 u_in W))
        (ballLinkHaar G M_m r_ball 0) := by
    intro Φ hΦ
    let S_in : Set (Subtype (ballLinkPred M_m r_ball 0) → G) :=
      (fun u_in ↦ patchBallLinks M_m r_ball 0 u_in W) ⁻¹' (G_loc α m R_m)
    have hS_meas : MeasurableSet S_in := hpatch_cont.measurable hG_m
    have heq_i : (fun u_in ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
            (G_loc α m R_m).indicator Φ (patchBallLinks M_m r_ball 0 u_in W)) =
        S_in.indicator (fun u_in ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
            Φ (patchBallLinks M_m r_ball 0 u_in W)) := by
      funext u_in
      by_cases hu : patchBallLinks M_m r_ball 0 u_in W ∈ G_loc α m R_m <;> simp [S_in, hu]
    rw [heq_i]
    exact ((hw_cont.mul (hΦ.comp hpatch_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hS_meas
  have hconst_ball : ∀ c : ℝ,
      ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0 (fun _ ↦ c) W = c := fun c ↦ by
    unfold ballCondExpect
    have hrew : (fun u_in ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) * c) =
        fun u_in ↦ c *
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) :=
      funext fun _ ↦ mul_comm _ _
    rw [hrew, integral_const_mul]
    change (c * ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0 W) /
      ballCondPartition G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0 W = c
    rw [mul_div_assoc, div_self hZ_part_pos.ne', mul_one]
  have hind_const_le : ∀ {c : ℝ}, 0 ≤ c →
      ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
        ((G_loc α m R_m).indicator (fun _ ↦ c)) W ≤ c := by
    intro c hc
    conv_rhs => rw [← hconst_ball c]
    unfold ballCondExpect
    refine div_le_div_of_nonneg_right ?_ hZ_part_pos.le
    refine integral_mono (hind_int continuous_const)
      ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun u_in ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hu : patchBallLinks M_m r_ball 0 u_in W ∈ G_loc α m R_m <;> simp [hu, hc]
  have hterm_le : ∀ n : ℕ,
      ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
        ((G_loc α m R_m).indicator
          (fun U ↦ ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
            (Nat.factorial n : ℝ) ^ (L_weib α))) W ≤
        (1 / 2 : ℝ) ^ n * M_mom := by
    intro n
    let κ_n : ℝ := (1 / 2 : ℝ) ^ n * (c_mom α)⁻¹ ^ n * (R_m : ℝ) ^ (p_uv α * n) /
      (Nat.factorial n : ℝ) ^ (L_weib α)
    have hκ_nn : 0 ≤ κ_n :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (inv_nonneg.mpr hc_m_pos.le) n)) (pow_nonneg hR_pos.le _)) (by positivity)
    have h2L : (2 : ℝ) ^ (L_weib α) = 2 * (2 : ℝ) ^ (L_weib α - 1) := by
      have hL1 := hL_pos α
      have hL_eq : L_weib α = (L_weib α - 1) + 1 := by omega
      conv_lhs => rw [hL_eq, pow_succ']
    have hfn_eq : (G_loc α m R_m).indicator
          (fun U ↦ ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
            (Nat.factorial n : ℝ) ^ (L_weib α)) =
        fun U ↦ κ_n * (G_loc α m R_m).indicator (fun V ↦ A_fn V ^ n) U := by
      funext U
      by_cases hU : U ∈ G_loc α m R_m
      · simp only [hU, Set.indicator_of_mem]
        dsimp only [X_fn, c_w, κ_n]
        have hbase : (2 : ℝ) ^ (L_weib α - 1) *
            (((2 : ℝ) ^ (L_weib α) * c_mom α)⁻¹ * (R_m : ℝ) ^ p_uv α * A_fn U) =
            (1 / 2 : ℝ) * (c_mom α)⁻¹ * (R_m : ℝ) ^ p_uv α * A_fn U := by
          rw [h2L, mul_inv, mul_inv]
          have h2p_ne : ((2 : ℝ) ^ (L_weib α - 1)) ≠ 0 := by positivity
          field_simp [h2p_ne, hc_m_pos.ne']
        rw [hbase, mul_pow, mul_pow, mul_pow, ← pow_mul]
        ring
      · simp [hU]
    have hpull : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
          (fun U ↦ κ_n * (G_loc α m R_m).indicator (fun V ↦ A_fn V ^ n) U) W =
        κ_n * ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
          ((G_loc α m R_m).indicator (fun V ↦ A_fn V ^ n)) W := by
      unfold ballCondExpect
      have hrew : (fun u_in ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
            (κ_n * (G_loc α m R_m).indicator (fun V ↦ A_fn V ^ n)
              (patchBallLinks M_m r_ball 0 u_in W))) =
          fun u_in ↦ κ_n *
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
              (G_loc α m R_m).indicator (fun V ↦ A_fn V ^ n)
                (patchBallLinks M_m r_ball 0 u_in W)) := funext fun _ ↦ by ring
      rw [hrew, integral_const_mul, mul_div_assoc]
    rw [hfn_eq, hpull]
    have hm_n := hm_mom.1 n W
    have hprod_le := mul_le_mul_of_nonneg_left hm_n hκ_nn
    have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ (L_weib α) :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) _
    have halg : κ_n *
        (M_mom * (c_mom α * ((R_m : ℝ)⁻¹) ^ (p_uv α)) ^ n *
          (Nat.factorial n : ℝ) ^ (L_weib α)) =
        (1 / 2 : ℝ) ^ n * M_mom := by
      dsimp only [κ_n]
      rw [mul_pow, ← pow_mul, inv_pow]
      have hRpn_ne : ((R_m : ℝ) ^ (p_uv α * n)) ≠ 0 := pow_ne_zero _ hR_pos.ne'
      have hcmn_ne : (c_mom α) ^ n ≠ 0 := pow_ne_zero _ hc_m_pos.ne'
      field_simp [hfn_pos.ne', hRpn_ne, hcmn_ne]
      rw [one_div, inv_pow, mul_right_comm, mul_inv_cancel₀ hRpn_ne, one_mul]
    exact hprod_le.trans_eq halg
  have hgeom_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 := fun N ↦ by
    induction N with
    | zero => norm_num
    | succ k _ =>
        have hsum_eq : (∑ n ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ n) * (1 - (1 / 2 : ℝ)) =
            1 - (1 / 2 : ℝ) ^ (k + 1) :=
          geom_sum_mul_neg (1 / 2 : ℝ) (k + 1)
        have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith
  have hN_bound : ∀ N : ℕ,
      ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
        ((G_loc α m R_m).indicator
          (fun U ↦ Real.exp ((X_fn U) ^ (1 / (L_weib α : ℝ))))) W ≤
        (2 + 2 * M_mom) +
          (Real.exp (Z_max ^ (1 / (L_weib α : ℝ))) -
            ∑ n ∈ Finset.range N,
              (Z_max ^ (1 / (L_weib α : ℝ))) ^ n / (Nat.factorial n : ℝ)) := by
    intro N
    let tail_N : ℝ := Real.exp (Z_max ^ (1 / (L_weib α : ℝ))) -
      ∑ n ∈ Finset.range N, (Z_max ^ (1 / (L_weib α : ℝ))) ^ n / (Nat.factorial n : ℝ)
    have hpt_U : ∀ U : Link4D (cube4 M_m) → G,
        (G_loc α m R_m).indicator
          (fun V ↦ Real.exp ((X_fn V) ^ (1 / (L_weib α : ℝ)))) U ≤
        (∑ n ∈ Finset.range N,
          ((G_loc α m R_m).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) U +
            (G_loc α m R_m).indicator
              (fun V ↦ ((2 : ℝ) ^ (L_weib α - 1) * X_fn V) ^ n /
                (Nat.factorial n : ℝ) ^ (L_weib α)) U)) +
          tail_N := by
      intro U
      have htail_nn : 0 ≤ tail_N := by
        set zM := Z_max ^ (1 / (L_weib α : ℝ))
        have hhas : HasSum (fun k : ℕ ↦ zM ^ k / (k.factorial : ℝ)) (Real.exp zM) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp zM
        have hs_le := sum_le_hasSum (Finset.range N) (fun k _ ↦
          div_nonneg (pow_nonneg (Real.rpow_nonneg hZ_max_nn _) k)
            (Nat.cast_nonneg k.factorial)) hhas
        dsimp only [tail_N, zM] at hs_le ⊢
        linarith
      by_cases hU : U ∈ G_loc α m R_m
      · simp only [hU, Set.indicator_of_mem]
        exact (exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow
          (hL_pos α) (hX_nn U)).2.2 (hX_le U) N
      · simp only [hU, not_false_eq_true, Set.indicator_of_notMem, add_zero,
          Finset.sum_const_zero, zero_add]
        exact htail_nn
    have hexp_cont : Continuous (fun V ↦ Real.exp ((X_fn V) ^ (1 / (L_weib α : ℝ)))) :=
      Real.continuous_exp.comp
        ((continuous_const.mul hA_cont).rpow_const fun _ ↦ Or.inr (by positivity))
    let Φ_sum : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
      ∑ n ∈ Finset.range N,
        ((1 / 2 : ℝ) ^ n +
          ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n / (Nat.factorial n : ℝ) ^ (L_weib α))
    have hΦ_sum_cont : Continuous Φ_sum :=
      continuous_finsetSum _ fun n _ ↦ continuous_const.add
        (((continuous_const.mul (continuous_const.mul hA_cont)).pow n).div_const _)
    have hrhs_eq : (fun U ↦ (∑ n ∈ Finset.range N,
          ((G_loc α m R_m).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) U +
            (G_loc α m R_m).indicator
              (fun V ↦ ((2 : ℝ) ^ (L_weib α - 1) * X_fn V) ^ n /
                (Nat.factorial n : ℝ) ^ (L_weib α)) U)) + tail_N) =
        fun U ↦ (G_loc α m R_m).indicator Φ_sum U + tail_N := by
      funext U
      by_cases hU : U ∈ G_loc α m R_m <;> simp [hU, Φ_sum]
    have hmono_int : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
          ((G_loc α m R_m).indicator
            (fun V ↦ Real.exp ((X_fn V) ^ (1 / (L_weib α : ℝ))))) W ≤
        ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
          ((G_loc α m R_m).indicator Φ_sum) W + tail_N := by
      unfold ballCondExpect
      have hint_tail : Integrable
          (fun u_in ↦
            wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
              tail_N)
          (ballLinkHaar G M_m r_ball 0) :=
        (hw_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1 : (∫ u_in,
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
            (G_loc α m R_m).indicator
              (fun V ↦ Real.exp ((X_fn V) ^ (1 / (L_weib α : ℝ))))
              (patchBallLinks M_m r_ball 0 u_in W)
          ∂(ballLinkHaar G M_m r_ball 0)) ≤
          ∫ u_in,
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
              (G_loc α m R_m).indicator Φ_sum (patchBallLinks M_m r_ball 0 u_in W) +
            wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (patchBallLinks M_m r_ball 0 u_in W) *
              tail_N) ∂(ballLinkHaar G M_m r_ball 0) := by
        refine integral_mono (hind_int hexp_cont)
          ((hind_int hΦ_sum_cont).add hint_tail) fun u_in ↦ ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hp := hpt_U (patchBallLinks M_m r_ball 0 u_in W)
        have hr := congrFun hrhs_eq (patchBallLinks M_m r_ball 0 u_in W)
        linarith
      rw [integral_add (hind_int hΦ_sum_cont) hint_tail] at h1
      have hdiv := div_le_div_of_nonneg_right h1 hZ_part_pos.le
      rw [add_div] at hdiv
      have hc_tail := hconst_ball tail_N
      unfold ballCondExpect at hc_tail
      rwa [hc_tail] at hdiv
    have hsum_ball : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
          ((G_loc α m R_m).indicator Φ_sum) W ≤ 2 + 2 * M_mom := by
      have hfin_split : ∀ k : ℕ,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
            ((G_loc α m R_m).indicator (fun U ↦ ∑ n ∈ Finset.range k,
              ((1 / 2 : ℝ) ^ n +
                ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
                  (Nat.factorial n : ℝ) ^ (L_weib α)))) W ≤
          ∑ n ∈ Finset.range k, ((1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n * M_mom) := by
        intro k
        induction k with
        | zero =>
            have h0 : (G_loc α m R_m).indicator (fun _ : Link4D (cube4 M_m) → G ↦ (0 : ℝ)) =
                fun _ ↦ 0 := funext fun U ↦ by by_cases hU : U ∈ G_loc α m R_m <;> simp [hU]
            simp only [Finset.range_zero, Finset.sum_empty]
            rw [h0, hconst_ball 0]
        | succ k ih =>
            let g_prev : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
              ∑ n ∈ Finset.range k,
                ((1 / 2 : ℝ) ^ n +
                  ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
                    (Nat.factorial n : ℝ) ^ (L_weib α))
            let g_cur : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
              ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ k / (Nat.factorial k : ℝ) ^ (L_weib α)
            have hg_prev_cont : Continuous g_prev :=
              continuous_finsetSum _ fun n _ ↦ continuous_const.add
                (((continuous_const.mul (continuous_const.mul hA_cont)).pow n).div_const _)
            have hg_cur_cont : Continuous g_cur :=
              (((continuous_const.mul (continuous_const.mul hA_cont)).pow k).div_const _)
            have hadd_eq : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
                  ((G_loc α m R_m).indicator (fun U ↦ ∑ n ∈ Finset.range (k + 1),
                    ((1 / 2 : ℝ) ^ n +
                      ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
                        (Nat.factorial n : ℝ) ^ (L_weib α)))) W =
                ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
                  ((G_loc α m R_m).indicator g_prev) W +
                ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
                  ((G_loc α m R_m).indicator (fun _ ↦ (1 / 2 : ℝ) ^ k)) W +
                ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
                  ((G_loc α m R_m).indicator g_cur) W := by
              unfold ballCondExpect
              rw [← add_div, ← add_div]
              congr 1
              have hrew : (fun u_in ↦
                  wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                    (patchBallLinks M_m r_ball 0 u_in W) *
                  (G_loc α m R_m).indicator (fun U ↦ ∑ n ∈ Finset.range (k + 1),
                    ((1 / 2 : ℝ) ^ n +
                      ((2 : ℝ) ^ (L_weib α - 1) * X_fn U) ^ n /
                        (Nat.factorial n : ℝ) ^ (L_weib α)))
                    (patchBallLinks M_m r_ball 0 u_in W)) =
                  fun u_in ↦
                    (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                        (patchBallLinks M_m r_ball 0 u_in W) *
                      (G_loc α m R_m).indicator g_prev
                        (patchBallLinks M_m r_ball 0 u_in W) +
                    wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                        (patchBallLinks M_m r_ball 0 u_in W) *
                      (G_loc α m R_m).indicator (fun _ ↦ (1 / 2 : ℝ) ^ k)
                        (patchBallLinks M_m r_ball 0 u_in W)) +
                    wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                        (patchBallLinks M_m r_ball 0 u_in W) *
                      (G_loc α m R_m).indicator g_cur
                        (patchBallLinks M_m r_ball 0 u_in W) := by
                funext u_in
                by_cases hu : patchBallLinks M_m r_ball 0 u_in W ∈ G_loc α m R_m
                · simp only [hu, Set.indicator_of_mem, Finset.sum_range_succ, g_prev, g_cur]
                  ring
                · simp [hu]
              have hi1 := hind_int hg_prev_cont
              have hi2 := hind_int
                (continuous_const : Continuous (fun _ : Link4D (cube4 M_m) → G ↦ (1 / 2 :
                  ℝ) ^ k))
              have hi3 := hind_int hg_cur_cont
              have hi12 : Integrable
                  (fun u_in ↦
                    wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                        (patchBallLinks M_m r_ball 0 u_in W) *
                      (G_loc α m R_m).indicator g_prev
                        (patchBallLinks M_m r_ball 0 u_in W) +
                    wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
                        (patchBallLinks M_m r_ball 0 u_in W) *
                      (G_loc α m R_m).indicator (fun _ ↦ (1 / 2 : ℝ) ^ k)
                        (patchBallLinks M_m r_ball 0 u_in W))
                  (ballLinkHaar G M_m r_ball 0) := hi1.add hi2
              rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2]
            rw [hadd_eq, Finset.sum_range_succ]
            have hc_k := hind_const_le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
            have ht_k := hterm_le k
            linarith
      calc ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m r_ball 0
              ((G_loc α m R_m).indicator Φ_sum) W
          ≤ ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n * M_mom) :=
            hfin_split N
        _ = (1 + M_mom) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ ≤ (1 + M_mom) * 2 := mul_le_mul_of_nonneg_left (hgeom_sum N) (by positivity)
        _ = 2 + 2 * M_mom := by ring
    linarith
  set zM := Z_max ^ (1 / (L_weib α : ℝ))
  have hhas_zM : HasSum (fun n : ℕ ↦ zM ^ n / (n.factorial : ℝ)) (Real.exp zM) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp zM
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦ (2 + 2 * M_mom) +
        (Real.exp zM - ∑ n ∈ Finset.range N, zM ^ n / (n.factorial : ℝ)))
      atTop (𝓝 ((2 + 2 * M_mom) + (Real.exp zM - Real.exp zM))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub hhas_zM.tendsto_sum_nat)
  rw [sub_self, add_zero] at hlim_rhs
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hN_bound)

/-- **`IVFS2c` (`sun_fourSector_gram_and_filtration_weld`):**
    Combines `ICAC`'s `sun_allCoupling_fourSector_strict_gram_dominance` (`sunPrimaryFourObs`,
    `sunCurvQuadQuadrupoleObs`) across all `SUNGroup n` (`2 ≤ n`), `twoLoopTorusSide M₁ K
      m`, and
    couplings `β_sc m` with quantitative diagonal/off-diagonal margin dominance
    (`((D - 1 : ℕ) : ℝ) * ε < v`), discharging both `4 × 4` lattice Gram dominance and the
      `∀ D`
    `properPlaqPowerWord` / `nontrivialLoopPowerPoly` Gram separation witness in `hSpec_gram`. -/
theorem sun_fourSector_gram_and_filtration_weld
    (n : ℕ) (hn : 2 ≤ n) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hsep : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
        (∀ i : Fin D,
          v_w ≤ ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
            ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤ ε_w) ∧
        ((D - 1 : ℕ) : ℝ) * ε_w < v_w ∧
        (∀ i : Fin D,
          v_p ≤ ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
            ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
              ε_p) ∧
        ((D - 1 : ℕ) : ℝ) * ε_p < v_p) :
    (∀ (m : ℕ) (i : Fin 4),
      ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (sunPrimaryFourObs n hn (twoLoopTorusSide M₁ K m) (β_sc m) i) = 0 ∧
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦
            sunPrimaryFourObs n hn (twoLoopTorusSide M₁ K m) (β_sc m) i U *
              sunPrimaryFourObs n hn (twoLoopTorusSide M₁ K m) (β_sc m) j U)| <
        ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ (sunPrimaryFourObs n hn (twoLoopTorusSide M₁ K m) (β_sc m) i U) ^ 2)) ∧
    (∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
              ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ <
            ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
              ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ <
            ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) := by
  have hM2 : ∀ m : ℕ, 2 ≤ twoLoopTorusSide M₁ K m := fun m ↦ by
    unfold twoLoopTorusSide
    have h1 : 1 ≤ 2 ^ K m := Nat.one_le_two_pow
    have h2 : 1 ≤ dyadicConfBase M₁ m := dyadicConfBase_pos (NeZero.pos M₁) m
    have h3 : 1 ≤ 2 ^ K m * dyadicConfBase M₁ m := Nat.mul_pos h1 h2
    omega
  refine ⟨fun m i ↦ ?_, fun D ↦ ?_⟩
  · have h4 := sun_allCoupling_fourSector_strict_gram_dominance n hn
      (twoLoopTorusSide M₁ K m) (hM2 m) (β_sc m)
    exact ⟨h4.2.2.1 i, h4.2.2.2.2.2 i⟩
  · obtain ⟨f₀, g₀, v_w, ε_w, v_p, ε_p, hdw, how, hsw, hdp, hop, hsp⟩ := hsep D
    exact ⟨f₀, g₀,
      (strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound _ hdw how hsw).1,
      (strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound _ hdp hop hsp).1⟩

end SubWeibullMomentsAndFourSectorGram

/-!
## Section 3 (`IVFS3`): Continuum `SO(4)` Symanzik Propagator Anisotropy Decomposition
(`hrot_sc_mc`) and Unified Wall 3B.2 Synthesis
-/

section ContinuumSO4AndMasterSynthesis

private lemma mul_div_a_sq_assoc_ivfs (P B C D A : ℝ) :
    P * (B * (C * A / D)) = P * (B * (C / D)) * A := by
  rw [mul_div_right_comm C A D, ← mul_assoc B (C / D) A, ← mul_assoc P _ A]

private lemma add_self_mul_assoc_ivfs (P Y A : ℝ) :
    P * Y * A + P * Y * A = 2 * P * Y * A := by
  ring

/-- **`IVFS3a` (`gaussianCurvWick_cbpb_o4_invariant_and_symanzik_o_a_sq` — `0` open hypotheses):**
    1. Exact `O(4)` invariance of `SFLC2`'s `gaussianCurvWickSiteCorr4D` on `cbpbContCurvCovMat`:
       `gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat (o4Equiv4 Q z)) =
       gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z)` whenever
       `0 < euclidNormSq4 z` (`0` continuum anisotropy).
    2. Quantitative Symanzik `O(a^2)` rotation-defect bound: if a `6 × 6` lattice curvature
       propagator `M_lat` approximates `cbpbContCurvCovMat` within `C_sym * a ^ 2 / δ ^ 6` across
       `δ ^ 2 ≤ euclidNormSq4 z` (`0 < δ`, `0 < β`, `0 ≤ a`, `0 ≤ C_sym`), then on
       `offDiagShell4D 2 δ` its `O(4)` Wick rotation discrepancy is `O(a ^ 2)` (tending to `0`
       along any `a_lat → 0` with `β_lo ≤ β_lat m`). -/
theorem gaussianCurvWick_cbpb_o4_invariant_and_symanzik_o_a_sq
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) (N_g : ℕ) :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (β : ℝ) {z : Spacetime4},
      0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat (o4Equiv4 Q z)) =
        gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z)) ∧
    (∀ {δ β a C_sym : ℝ}, 0 < δ → 0 < β → 0 ≤ a → 0 ≤ C_sym →
      ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (M_lat : Spacetime4 → Matrix (Fin 6) (Fin 6) ℝ),
        (∀ z : Spacetime4, δ ^ 2 ≤ euclidNormSq4 z →
          ∀ α γ : Fin 6, |(M_lat z - cbpbContCurvCovMat z) α γ| ≤ C_sym * a ^ 2 / δ ^
            6) →
        ∀ x ∈ offDiagShell4D 2 δ,
          |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β
              (M_lat (o4Equiv4 Q (x 0 - x 1))) -
            gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (M_lat (x 0 - x 1))| ≤
          2 * ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))) *
            (36 * (4 / (Real.pi ^ 2 * δ ^ 4) + C_sym * a ^ 2 / δ ^ 6) *
              (C_sym / δ ^ 6)) * a ^ 2) := by
  have ho4_inv : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (β : ℝ) {z : Spacetime4},
      0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat (o4Equiv4 Q z)) =
        gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z) := by
    intro Q β z hz
    by_cases hβ : β = 0
    · subst hβ
      have hz0 : (1 / (12 * (d_sc : ℝ) * F_sc.c_R * 0)) ^ 2 = 0 := by norm_num
      unfold gaussianCurvWickSiteCorr4D
      rw [hz0, zero_mul, zero_mul, zero_mul]
    · have hzQ : 0 < euclidNormSq4 (o4Equiv4 Q z) := by rwa [euclidNormSq4_o4Equiv4]
      have hnQ : euclidNorm4 (o4Equiv4 Q z) = euclidNorm4 z :=
        congrArg Real.sqrt (euclidNormSq4_o4Equiv4 Q z)
      rw [(gaussianCurvWick_cAFCube_identity_and_perturb_bound F_sc N_g).1 hβ hzQ,
        (gaussianCurvWick_cAFCube_identity_and_perturb_bound F_sc N_g).1 hβ hz, hnQ]
  refine ⟨ho4_inv, fun {δ β a C_sym} hδ _hβ _ha hC Q M_lat hM x hx ↦ ?_⟩
  set z : Spacetime4 := x 0 - x 1
  have hz_lo : δ ^ 2 ≤ euclidNormSq4 z := hx 0 1 (by decide)
  have hz_pos : 0 < euclidNormSq4 z := lt_of_lt_of_le (sq_pos_of_pos hδ) hz_lo
  have hzQ_lo : δ ^ 2 ≤ euclidNormSq4 (o4Equiv4 Q z) := by rwa [euclidNormSq4_o4Equiv4]
  have hzQ_pos : 0 < euclidNormSq4 (o4Equiv4 Q z) := by rwa [euclidNormSq4_o4Equiv4]
  set η : ℝ := C_sym * a ^ 2 / δ ^ 6
  have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg hC (sq_nonneg a)) (pow_nonneg hδ.le 6)
  set pref : ℝ := (1 / (12 * (d_sc : ℝ) * F_sc.c_R * β)) ^ 2 * (2 * (N_g : ℝ))
  have hpref_nn : 0 ≤ pref :=
    mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg N_g))
  have hsingle : ∀ {w : Spacetime4}, δ ^ 2 ≤ euclidNormSq4 w → 0 < euclidNormSq4 w →
      |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (M_lat w) -
        gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat w)| ≤
      pref * (36 * (4 / (Real.pi ^ 2 * δ ^ 4) + η) * (C_sym / δ ^ 6)) * a ^ 2 := by
    intro w hw_lo hw_pos
    have hpert := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hw_pos).2 hη_nn
      (hM w hw_lo)
    have htr0 := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hw_pos).2 le_rfl
      (M_lat := cbpbContCurvCovMat w)
      (fun _ _ ↦ by rw [sub_self, Matrix.zero_apply, abs_zero])
    rw [mul_zero] at htr0
    have htr_eq : (cbpbContCurvCovMat w * (cbpbContCurvCovMat w).transpose).trace =
        6 / (Real.pi ^ 4 * (euclidNorm4 w) ^ 8) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp htr0)
    have hw4_ge : δ ^ 4 ≤ (euclidNormSq4 w) ^ 2 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg δ) hw_lo 2
      have h2 : (δ ^ 2) ^ 2 = δ ^ 4 := by ring
      rwa [h2] at h1
    have hcov_le : 4 / (Real.pi ^ 2 * (euclidNormSq4 w) ^ 2) ≤ 4 / (Real.pi ^ 2 * δ ^ 4) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) (pow_pos hδ 4))
        (mul_le_mul_of_nonneg_left hw4_ge (sq_nonneg Real.pi))
    have htr_le : |(M_lat w * (M_lat w).transpose).trace -
        (cbpbContCurvCovMat w * (cbpbContCurvCovMat w).transpose).trace| ≤
        36 * (4 / (Real.pi ^ 2 * δ ^ 4) + η) * η := by
      rw [htr_eq]
      exact hpert.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hcov_le le_rfl) (by norm_num)) hη_nn)
    unfold gaussianCurvWickSiteCorr4D
    have heq_sub : pref * (M_lat w * (M_lat w).transpose).trace -
        pref * (cbpbContCurvCovMat w * (cbpbContCurvCovMat w).transpose).trace =
        pref * ((M_lat w * (M_lat w).transpose).trace -
          (cbpbContCurvCovMat w * (cbpbContCurvCovMat w).transpose).trace) :=
      (mul_sub pref _ _).symm
    rw [heq_sub, abs_mul, abs_of_nonneg hpref_nn]
    exact (mul_le_mul_of_nonneg_left htr_le hpref_nn).trans_eq
      (mul_div_a_sq_assoc_ivfs pref (36 * (4 / (Real.pi ^ 2 * δ ^ 4) + η)) C_sym (δ ^ 6) (a ^ 2))
  have h1 := hsingle hzQ_lo hzQ_pos
  have h2 := hsingle hz_lo hz_pos
  have hc_eq := ho4_inv Q β hz_pos
  have htri := abs_sub_le
    (gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (M_lat (o4Equiv4 Q z)))
    (gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat (o4Equiv4 Q z)))
    (gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (M_lat z))
  rw [hc_eq] at htri h1
  have h2rev := abs_sub_comm
    (gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (cbpbContCurvCovMat z))
    (gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β (M_lat z)) ▸ h2
  exact (htri.trans (add_le_add h1 h2rev)).trans_eq
    (add_self_mul_assoc_ivfs pref
      (36 * (4 / (Real.pi ^ 2 * δ ^ 4) + η) * (C_sym / δ ^ 6)) (a ^ 2))

private lemma measurableSet_offDiagShell4D_ivfs (n : ℕ) (δ : ℝ) :
    MeasurableSet (offDiagShell4D n δ) := by
  have heq : offDiagShell4D n δ =
      ⋂ i : Fin n, ⋂ j : Fin n,
        if i = j then Set.univ else {x : SpacetimeN n | δ ^ 2 ≤ euclidNormSq4 (x i - x j)} := by
    ext x; simp only [offDiagShell4D, Set.mem_iInter]
    constructor
    · intro h i j
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, Set.mem_univ]
      · simp only [hij, ↓reduceIte]; exact h i j hij
    · intro h i j hij
      have hij' := h i j
      simp only [hij, ↓reduceIte] at hij'
      exact hij'
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hcont_norm : Continuous (fun x : SpacetimeN n ↦ euclidNormSq4 (x i - x j)) := by
      unfold euclidNormSq4
      refine continuous_finsetSum _ fun μ _ ↦ ?_
      exact (((continuous_apply μ).comp (continuous_apply i)).sub
        ((continuous_apply μ).comp (continuous_apply j))).pow 2
    exact (isClosed_le continuous_const hcont_norm).measurableSet

/-- **`IVFS3b` (`hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem`):**
    Decomposes general `n`-point `hrot_sc_mc` across Kronecker `SO(4)` basis channels into:
    1. An exact `D_so4`-covariant reference kernel `K_tree` (measurable and bounded on every
       `offDiagShell4D n δ`, `0 < δ`) whose `offDiagO4N` rotation difference vanishes
       **identically (`= 0`)** via `measurePreserving_o4EquivN`,
    2. A tree-level lattice propagator kernel `K_lat_tree m` with `O(a_m^2)` hypercubic
       anisotropy `|K_lat_tree m n us x - K_tree n us x| ≤ C_aniso n us δ * (a_lat m) ^ 2` on
       `offDiagShell4D n δ ∩ ballN n (N_m * a_m / 4)`, and
    3. A perturbative loop remainder `|latticeMixedSiteCorr ... x - K_lat_tree m n us x| ≤
       η_loop n us δ m` (`η_loop n us δ m → 0` as `m → ∞`). -/
theorem hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (_ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (s : G → ℝ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (φ_basis : ∀ m : ℕ,
      (Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (K_tree : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (hK_meas : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)),
      Measurable (K_tree n us))
    (hK_bdd : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ x ∈ offDiagShell4D n δ, |K_tree
        n us x| ≤ B_t)
    (hK_so4 : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      K_tree n us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) =
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          (∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2) *
            K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x)
    (K_lat_tree : ℕ → ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (C_aniso : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℝ)
    (_hC_nn : ∀ n us δ, 0 ≤ C_aniso n us δ)
    (haniso : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |K_lat_tree m n us x - K_tree n us x| ≤ C_aniso n us δ * (a_lat m) ^ 2)
    (η_loop : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℕ → ℝ)
    (hη_zero : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → Tendsto (η_loop n us δ) atTop (𝓝 0))
    (hloop : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m (us i)) x -
            K_lat_tree m n us x| ≤ η_loop n us δ m) :
    ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_basis m (us i)) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
            ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1)
        atTop (𝓝 0) := by
  intro n us R F
  obtain ⟨δ, R_supp, hδ, hR_supp, hF_sep⟩ := F.2
  let Q : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨R.1, R.2.1⟩
  have hshell_F : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
    fun x hx ↦ mem_offDiagShell4D_of_sep ⟨hδ, hR_supp, hF_sep⟩ hx
  have hball_F : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ ballN n R_supp :=
    fun x hx i ↦ (hF_sep x hx).1 i
  have hshell_RF : ∀ x : SpacetimeN n, (offDiagO4N n Q F).1 x ≠ 0 → x ∈ offDiagShell4D n
    δ := by
    intro x hx
    have hpull := offDiagShell4D_o4 n δ Q⁻¹ (hshell_F (o4EquivN n Q x) hx)
    have hinv : (fun i : Fin n ↦ o4Equiv4 Q⁻¹ (o4EquivN n Q x i)) = x := by
      funext i μ
      change (Q⁻¹.1.mulVec (Q.1.mulVec (x i))) μ = x i μ
      rw [Matrix.mulVec_mulVec]
      have hmul : Q⁻¹.1 * Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
      rw [hmul, Matrix.one_mulVec]
    rwa [hinv] at hpull
  have hball_RF : ∀ x : SpacetimeN n, (offDiagO4N n Q F).1 x ≠ 0 → x ∈ ballN n R_supp := by
    intro x hx i
    rw [← euclidNormSq4_o4Equiv4 Q (x i)]
    exact (hF_sep (o4EquivN n Q x) hx).1 i
  have hshell_meas : MeasurableSet (offDiagShell4D n δ) :=
    measurableSet_offDiagShell4D_ivfs n δ
  have hint_tree : ∀ (G_s : OffDiagSchwartzSubmodule n)
      (hG_sh : ∀ x : SpacetimeN n, G_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ)
      (vs : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)),
      Integrable (fun x : SpacetimeN n ↦ G_s.1 x * ((K_tree n vs x : ℝ) : ℂ)) volume := by
    intro G_s hG_sh vs
    obtain ⟨B_t, _hB0, hB_t⟩ := hK_bdd n vs hδ
    let K_ind : SpacetimeN n → ℂ :=
      fun x ↦ (((offDiagShell4D n δ).indicator (K_tree n vs) x : ℝ) : ℂ)
    have hK_ind_meas : Measurable K_ind :=
      Complex.measurable_ofReal.comp ((hK_meas n vs).indicator hshell_meas)
    have hK_ind_bd : ∀ x : SpacetimeN n, ‖K_ind x‖ ≤ B_t := fun x ↦ by
      dsimp only [K_ind]
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : x ∈ offDiagShell4D n δ
      · simp only [hx, Set.indicator_of_mem]; exact hB_t x hx
      · simp [hx, _hB0]
    have hprod := (G_s.1.integrable (μ := volume)).bdd_mul hK_ind_meas.aestronglyMeasurable
      (Eventually.of_forall hK_ind_bd)
    refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [K_ind]
    by_cases hx0 : G_s.1 x = 0
    · simp [hx0]
    · simp [hG_sh x hx0, mul_comm]
  have htree_cancel :
      (∫ x : SpacetimeN n, (offDiagO4N n Q F).1 x * ((K_tree n us x : ℝ) : ℂ)) -
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            ∫ x : SpacetimeN n,
              F.1 x * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x : ℝ) : ℂ) = 0 := by
    have hinv_apply : ∀ x : SpacetimeN n,
        o4EquivN n Q⁻¹ (o4EquivN n Q x) = x := fun x ↦ by
      funext i μ
      change (Q⁻¹.1.mulVec (Q.1.mulVec (x i))) μ = x i μ
      rw [Matrix.mulVec_mulVec]
      have hmul : Q⁻¹.1 * Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
      rw [hmul, Matrix.one_mulVec]
    have hcomp_eq : (∫ x : SpacetimeN n, (offDiagO4N n Q F).1 x * ((K_tree n us x : ℝ) : ℂ)) =
        ∫ y : SpacetimeN n, F.1 y * ((K_tree n us (o4EquivN n Q⁻¹ y) : ℝ) : ℂ) := by
      have hpt : ∀ x : SpacetimeN n,
          (offDiagO4N n Q F).1 x * ((K_tree n us x : ℝ) : ℂ) =
            F.1 (o4EquivN n Q x) *
              ((K_tree n us (o4EquivN n Q⁻¹ (o4EquivN n Q x)) : ℝ) : ℂ) := fun x ↦ by
        rw [hinv_apply x]; rfl
      rw [integral_congr_ae (Eventually.of_forall hpt)]
      exact MeasurePreserving.integral_comp'
        (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
        (measurePreserving_o4EquivN n Q)
        (fun y : SpacetimeN n ↦ F.1 y * ((K_tree n us (o4EquivN n Q⁻¹ y) : ℝ) : ℂ))
    rw [hcomp_eq]
    have hsum_int :
        (∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            ∫ y : SpacetimeN n,
              F.1 y * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) y : ℝ) : ℂ)) =
        ∫ y : SpacetimeN n,
          ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
            ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              (F.1 y * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) y : ℝ) : ℂ)) := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun js _ ↦
        (hint_tree F hshell_F (fun i ↦ ⟨(us i).1, js i⟩)).const_mul _).symm
    rw [hsum_int, sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Q]
    rw [hK_so4 n us R y]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun js _ ↦ by ring
  have hsingle_lim : ∀ (G_s : OffDiagSchwartzSubmodule n)
      (hG_sh : ∀ x : SpacetimeN n, G_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ)
      (hG_b : ∀ x : SpacetimeN n, G_s.1 x ≠ 0 → x ∈ ballN n R_supp)
      (vs : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_basis m (vs i)) G_s.1 -
          ∫ x : SpacetimeN n, G_s.1 x * ((K_tree n vs x : ℝ) : ℂ))
        atTop (𝓝 0) := by
    intro G_s hG_sh hG_b vs
    let I_G : ℝ := ∫ x : SpacetimeN n, ‖G_s.1 x‖
    let b_seq : ℕ → ℝ := fun m ↦
      (C_aniso n vs δ * (a_lat m) ^ 2 + |η_loop n vs δ m|) * I_G
    have hb_zero : Tendsto b_seq atTop (𝓝 0) := by
      have ha2 : Tendsto (fun m : ℕ ↦ C_aniso n vs δ * (a_lat m) ^ 2) atTop (𝓝 0) := by
        have hsq := ha_zero.pow 2
        rw [zero_pow two_ne_zero] at hsq
        rw [← mul_zero (C_aniso n vs δ)]
        exact hsq.const_mul (C_aniso n vs δ)
      have hη_abs : Tendsto (fun m ↦ |η_loop n vs δ m|) atTop (𝓝 0) := by
        rw [← abs_zero]
        exact (hη_zero n vs hδ).abs
      dsimp only [b_seq]
      rw [← zero_mul I_G, ← zero_add (0 : ℝ)]
      exact (ha2.add hη_abs).mul_const I_G
    have hev_box : ∀ᶠ m : ℕ in atTop, 4 * R_supp ≤ (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_ge_atTop (4 * R_supp))
    refine squeeze_zero_norm' ?_ hb_zero
    filter_upwards [hev_box, haniso n vs hδ, hloop n vs hδ] with m hm_box hm_an hm_lp
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hi_lat : Integrable
        (fun x : SpacetimeN n ↦
          G_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_basis m (vs i)) x : ℝ) : ℂ)) volume := by
      have hmem := memLp_latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ_basis m (vs i))
      exact ((G_s.1.integrable (μ := volume)).bdd_mul hmem.aestronglyMeasurable
        (c := latticeMixedSiteCorrBound s (β_lat m) (cube4 (N_lat m)) n
          (fun i ↦ φ_basis m (vs i)))
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← integral_sub hi_lat (hint_tree G_s hG_sh vs)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt_bd : ∀ x : SpacetimeN n,
        ‖G_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_basis m (vs i)) x : ℝ) : ℂ) -
          G_s.1 x * ((K_tree n vs x : ℝ) : ℂ)‖ ≤
        (C_aniso n vs δ * (a_lat m) ^ 2 + |η_loop n vs δ m|) * ‖G_s.1 x‖ := by
      intro x
      by_cases hx0 : G_s.1 x = 0
      · simp [hx0]
      · have hsh_x := hG_sh x hx0
        have hbl_x : x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := by
          intro i
          have hi := hG_b x hx0 i
          have hle_r : R_supp ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
          exact hi.trans (pow_le_pow_left₀ hR_supp.le hle_r 2)
        have h1 := hm_an x hsh_x hbl_x
        have h2 := (hm_lp x hsh_x hbl_x).trans (le_abs_self _)
        have htri := (abs_sub_le
          (latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_basis m (vs i)) x)
          (K_lat_tree m n vs x) (K_tree n vs x)).trans (add_le_add h2 h1)
        rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc ‖G_s.1 x‖ * |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ_basis m (vs i)) x - K_tree n vs x|
            ≤ ‖G_s.1 x‖ * (|η_loop n vs δ m| + C_aniso n vs δ * (a_lat m) ^ 2) :=
              mul_le_mul_of_nonneg_left htri (norm_nonneg _)
          _ = (C_aniso n vs δ * (a_lat m) ^ 2 + |η_loop n vs δ m|) * ‖G_s.1 x‖ := by ring
    calc ∫ x : SpacetimeN n,
            ‖G_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ_basis m (vs i)) x : ℝ) : ℂ) -
              G_s.1 x * ((K_tree n vs x : ℝ) : ℂ)‖
        ≤ ∫ x : SpacetimeN n,
            (C_aniso n vs δ * (a_lat m) ^ 2 + |η_loop n vs δ m|) * ‖G_s.1 x‖ :=
          integral_mono (hi_lat.sub (hint_tree G_s hG_sh vs)).norm
            ((G_s.1.integrable (μ := volume)).norm.const_mul _) hpt_bd
      _ = b_seq m := by dsimp only [b_seq, I_G]; rw [integral_const_mul]
  have hlhs_lim := hsingle_lim (offDiagO4N n Q F) hshell_RF hball_RF us
  have hrhs_lim : Tendsto (fun m : ℕ ↦
      ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
        ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1 -
            ∫ x : SpacetimeN n,
              F.1 x * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum
      (Finset.univ : Finset (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)))
      fun js _ ↦
        (hsingle_lim F hshell_F hball_F (fun i ↦ ⟨(us i).1, js i⟩)).const_mul
          (((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ))
    simpa only [mul_zero, Finset.sum_const_zero] using h
  have hdiff_lim := hlhs_lim.sub hrhs_lim
  rw [sub_zero] at hdiff_lim
  refine hdiff_lim.congr fun m ↦ ?_
  have halg :
      (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_basis m (us i)) (offDiagO4N n Q F).1 -
        ∫ x : SpacetimeN n, (offDiagO4N n Q F).1 x * ((K_tree n us x : ℝ) : ℂ)) -
      (∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
        ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1 -
            ∫ x : SpacetimeN n,
              F.1 x * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x : ℝ) : ℂ))) =
      (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_basis m (us i)) (offDiagO4N n Q F).1 -
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1) -
      ((∫ x : SpacetimeN n, (offDiagO4N n Q F).1 x * ((K_tree n us x : ℝ) : ℂ)) -
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            ∫ x : SpacetimeN n,
              F.1 x * ((K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x : ℝ) : ℂ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [halg, htree_cancel, sub_zero]

/-- **`IVFS3c` (`Layer3BIdentityCoverSO4AndUVFloorReducedHyp`):**
    Wave-7 reduced Wall 3B.2 hypothesis surface (`0` `let`/`letI`/`have`/`haveI` in `Prop`)
    fixing `canonicalReflWiredTower4D` and `canonicalReflWiredPUV` (`ICNR4`), replacing
    `hintr_mgf` with integer sub-Weibull collar moments (`IVFS2`), replacing `h0mp`, `hst`, and
    `hw_floor` with `SFLC` `globalPlaqSmallFieldEvent` two-point curvature floors (`IVFS1`),
    replacing `∀ D` Gram dominance with diagonal/off-diagonal separation (`IVFS2`), and replacing
    `hrot_sc_mc` with `SO(4)` tree-kernel + `O(a_m^2)` Symanzik anisotropy + loop remainder
    (`IVFS3b`). -/
def Layer3BIdentityCoverSO4AndUVFloorReducedHyp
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
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j)))
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j)))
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
      {δ : ℝ}, 0 < δ → ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ x ∈ offDiagShell4D n δ, |K_tree
        n us x| ≤ B_t) ∧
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
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  (canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed (us i))))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed (us i)) m)) x -
            K_lat_tree m n us x| ≤ η_loop n us δ m) ∧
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
          latticeMixedSchwinger L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r : ℕ ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                  (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun r : ℕ ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                    (twoLoopBetaSchedule G L β_cross δβ r)
                    (cube4 (twoLoopTorusSide M₁ K r)))
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                localFiniteStepSDOp L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (e_at m) (g_step m) (K_pre m) x U)) G_s.1)
          atTop (𝓝 0)) ∧
    (∀ m : ℕ, 0 < ε_sf m) ∧
    (∀ j : Fin 3, 0 < c_fl j) ∧
    (∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_fl.R B_fl.hR B_fl.t₀ B_fl.ht₀ B_fl.f B_fl.hf_bdd B_fl.hf_pos).1 x
        ≠ 0 →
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
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n
        →ₗ[ℂ] ℂ),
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
            ((∏ i : Fin n, kroneckerThetaSign higherEmbed (αs i) : ℝ) : ℂ) * S_mix n αs
              F_s),
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            mcGNSChannelState
              (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
              (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
              (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
            mcGNSChannelState
              (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
              (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
              (embedLoopPoly4D p) f₀ ≠ 0) ∧
        (∀ D : ℕ,
          ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
            (∀ i : Fin D,
              v_w ≤ ‖mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
            (∀ i j : Fin D, i ≠ j →
              ‖⟪mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤ ε_w) ∧
            ((D - 1 : ℕ) : ℝ) * ε_w < v_w ∧
            (∀ i : Fin D,
              v_p ≤ ‖mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2) ∧
            (∀ i j : Fin D, i ≠ j →
              ‖⟪mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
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
              ⟪mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                  (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
              atTop
              (𝓝 ⟪mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                Complex.I • mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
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
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                C_lf_ball * Real.exp
                  (-(γ_lf * (mcboPairBallRadius (euclidNorm4 z)
                    (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (centredShiftScale F_sc.wilsonPlaq
                        (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                          (canonicalReflWiredPUV (embedTag4D a)))
                        (β_sc m_idx) (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                          canonicalReflWiredPUV (embedTag4D a) m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (centredShiftScale F_sc.wilsonPlaq
                        (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                          (canonicalReflWiredPUV (embedTag4D b)))
                        (β_sc m_idx) (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                          canonicalReflWiredPUV (embedTag4D b) m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      ((if a = .scalar0pp ∧ b = .scalar0pp then
                          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
                            (euclidNorm4 w) : ℂ)
                        else offScalarIdentityC a b) z)
                      K_ord (fun k_idx ↦ wilsonC a b K_ord k_idx z)
                      (fun k_idx ↦ centredShiftScale F_sc.wilsonPlaq
                        (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                          (canonicalReflWiredPUV (opeBasis a b K_ord k_idx)))
                        (β_sc m_idx) (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                          twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      W‖ ≤
                    max 0 C_ball * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ball m_idx|)

/-- Lattice-limit counterpart of `Layer3BIdentityCoverSO4AndUVFloorReducedHyp`
    (`0` `let`/`letI`/`have`/`haveI` in `Prop`). -/
def Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp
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
    Layer3BIdentityCoverSO4AndUVFloorReducedHyp F_sc L F_faith
      hℓ M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`IVFS3d` (`nonPrimaryReflReduced_of_so4AndUVFloorReduced`):**
    Welds `ICNR4` (`canonicalReflWiredTower4D`), `IVFS1b`, `IVFS2b`, `IVFS2c`, and `IVFS3b`
    directly into `Layer3BIdentityCoverNonPrimaryReflReducedHyp` (`ICNR3b`). -/
theorem nonPrimaryReflReduced_of_so4AndUVFloorReduced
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
    (hred : Layer3BIdentityCoverSO4AndUVFloorReducedHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal := by
  obtain ⟨γ_lf, M_mom, r_UV, L_weib, c_mom, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    K_tree, K_lat_tree, C_aniso, η_loop,
    B_fl, ε_sf, c_fl,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hγ_lf, hM_nn, hr_uv, hL_pos, hc_mom_pos, hG_meas, hG_loc, hmom, hinr_refl,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hK_meas, hK_bdd, hK_so4, hC_nn, haniso, hη_zero, hloop,
    hward_anom, hε_pos, hc_fl_pos, hsf_lo, hlf_tail, hSpec_sep,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hred
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let P_can := canonicalReflWiredTower4D a_lat ha_pos
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) P_can
  have hcan := (canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero 2 le_rfl 2 le_rfl).1
    L F_faith hℓ M₁ K
  obtain ⟨_hp_sc4, hp_loop_le, hZ_tr_lim, hpoly, hwired_base⟩ := hcan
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
  obtain ⟨_hfrob, hv_pos, h0mp_ev, hst_ev, hw_ev⟩ :=
    reflPair_floor_of_smallField_plaq_twoPoint_floor F_sc L F_faith hplaq hℓ M₁
      β_cross δβ β_sc K B_fl ε_sf hε_pos c_fl hc_fl_pos hsf_lo hlf_tail
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hir := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK_top).2
  have hrot_mc := hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem
    (twoLoopTorusSide M₁ K) a_lat β_sc hsp.1 hsp.2.2.2 hir F_sc.wilsonPlaq higherRank
    (fun m u ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed u)))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        canonicalReflWiredPUV (kroneckerBasisEmbed higherEmbed u) m))
    K_tree hK_meas hK_bdd hK_so4 K_lat_tree C_aniso hC_nn haniso η_loop hη_zero hloop
  have hθ_tag := (kroneckerSectorPackage_laws higherRank higherEmbed).1
  refine ⟨P_can, 1, γ_lf, 2 + 2 * M_mom, r_UV, L_weib, canonicalReflWiredPUV, 1,
    (fun α ↦ (2 : ℝ) ^ (L_weib α) * c_mom α), C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    B_fl.R, B_fl.t₀, c_fl 0 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    B_fl.R, B_fl.t₀, c_fl 1 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    B_fl.R, B_fl.t₀, c_fl 2 * ((∫ v : Spacetime4, B_fl.f v).re) ^ 2, B_fl.f,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    one_ne_zero, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_weib_pos,
    hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, hwired,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_mc, hward_anom,
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 0, B_fl.hf_bdd, B_fl.hf_pos,
      by rw [hθ_tag .pseudoscalar0mp]; exact h0mp_ev⟩,
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 1, B_fl.hf_bdd, B_fl.hf_pos,
      by rw [hθ_tag (.stress2pp 0 1)]; exact hst_ev⟩,
    ⟨B_fl.hR, B_fl.ht₀, hv_pos 2, B_fl.hf_bdd, B_fl.hf_pos,
      by rw [hθ_tag (.curvQuad 0 1 2 3)]; exact hw_ev⟩,
    ?_, hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩
  intro μ hμ S_mix hlim sys hTimeRefl
  obtain ⟨hw_nz, hp_nz, hsep_D, hnoeth⟩ := hSpec_sep μ hμ S_mix hlim sys hTimeRefl
  let ch := mcGNSChannelState
    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
  exact ⟨hw_nz, hp_nz,
    (sun_fourSector_gram_and_filtration_weld 2 le_rfl M₁ K β_sc ch hsep_D).2,
    hnoeth⟩

/-- **`IVFS3e` (`clayComplete4D_of_simplyConnected_so4AndUVFloorReduced`):**
    Master simply-connected route delivering `GroundedYangMills4D G L`,
    `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point
    `HasTubePolyBound 1`, and `MCTA4a` CFT / trace-anomaly exclusions from
    `Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp`. -/
theorem clayComplete4D_of_simplyConnected_so4AndUVFloorReduced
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
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 /
              80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hred : Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp L F_sc hℓ) :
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
  clayComplete4D_of_simplyConnected_nonPrimaryReflReduced L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      nonPrimaryReflReduced_of_so4AndUVFloorReduced (d_F := d_F) F_sc L F_faith hplaq hℓ M₁
        β_cross δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hred (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`IVFS3f` (`sun_clayComplete4D_of_so4AndUVFloorReduced` — `SU(n)`, `2 ≤ n`):**
    Specializes `clayComplete4D_of_simplyConnected_so4AndUVFloorReduced` to `SUNGroup n`. -/
theorem sun_clayComplete4D_of_so4AndUVFloorReduced
    (n : ℕ) (hn : 2 ≤ n)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤
      β_sc₀)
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
    (hred : Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp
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
  clayComplete4D_of_simplyConnected_so4AndUVFloorReduced
    (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) rfl rfl hℓ
    hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hred

/-- **`IVFS3g` (`su3_clayComplete4D_of_so4AndUVFloorReduced` — QCD `SU(3)`):**
    Specializes `sun_clayComplete4D_of_so4AndUVFloorReduced` at `n = 3` (`SU3Group`). -/
theorem su3_clayComplete4D_of_so4AndUVFloorReduced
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
    (hred : Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp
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
  sun_clayComplete4D_of_so4AndUVFloorReduced 3 (Nat.le_succ 2) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
    hcold_sc hlayer2A_span hred

end ContinuumSO4AndMasterSynthesis

/-!
## Section 4 (`IVFS4`): `Rule 15.6` Concrete `SUNGroup 2` & `SUNGroup 3` Verification
-/

section ConcreteSU2AndSU3Verification

/-- **`IVFS4` (`sun_su2_su3_varianceFloors_fourSectorGram_and_cAFCube` — `0` open hypotheses):**
    Concrete `Rule 15.6` verification across all `SUNGroup n` (`2 ≤ n`, including `SU(2)` at
    `n = 2` with `cAFCube 2 4 3 = 9 / 7744` and QCD `SU(3)` at `n = 3`):
    1. Exact zero `fieldMean` (`= 0`) and strict `ymExpect4D` mean-square positivity (`> 0`)
       across all `3` floor observables `ivfsBareFloorObs ... j` (`j ∈ Fin 3`) for all `2 ≤ M`
       and `β : ℝ`,
    2. Simultaneous `ICAC` `4 × 4` strict Gram diagonal dominance (`sunPrimaryFourObs`,
       `sunCurvQuadQuadrupoleObs`),
    3. `SFLC` `SU(2)` `cAFCube 2 4 3 = 9 / 7744` and Frobenius small-field equivalence, and
    4. Exact `O(4)` invariance of `gaussianCurvWickSiteCorr4D` on `cbpbContCurvCovMat` for
       `SUNGroup n`. -/
theorem sun_su2_su3_varianceFloors_fourSectorGram_and_cAFCube :
    cAFCube 2 4 3 = 9 / 7744 ∧
    (sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4 ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (M : ℕ) [NeZero M], 2 ≤ M → ∀ (β : ℝ) (j : Fin 3),
      fieldMean (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
          (ivfsBareFloorObs (sunGaugeCarrier n hn).wilsonPlaq (sunFundRep n) j) = 0 ∧
      0 < ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
          (fun U ↦
            (ivfsBareFloorObs (sunGaugeCarrier n hn).wilsonPlaq (sunFundRep n) j 0 U) ^ 2)) ∧
    (∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (β : ℝ) (i : Fin 4),
      ∑ k ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 M)
          (fun U ↦
            sunPrimaryFourObs 3 (Nat.le_succ 2) M β i U *
              sunPrimaryFourObs 3 (Nat.le_succ 2) M β k U)| <
        ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 M)
          (fun U ↦ (sunPrimaryFourObs 3 (Nat.le_succ 2) M β i U) ^ 2)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (β : ℝ) {z :
      Spacetime4},
      0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D n (sunFaithfulGaugeCarrier n hn).c_R
          (simpleLieDim (sunIsCompactConnectedSimpleLieGroup n hn)) β
          (cbpbContCurvCovMat (o4Equiv4 Q z)) =
        gaussianCurvWickSiteCorr4D n (sunFaithfulGaugeCarrier n hn).c_R
          (simpleLieDim (sunIsCompactConnectedSimpleLieGroup n hn)) β
          (cbpbContCurvCovMat z)) := by
  have hsu2 := su2_smallField_quadratic_action_and_cAFCube_wick
  refine ⟨hsu2.1, hsu2.2.1, ?_, ?_, ?_⟩
  · intro n hn M _ hM β j
    let L_n := sunIsCompactConnectedSimpleLieGroup n hn
    let F_n := sunFaithfulGaugeCarrier n hn
    have hobs := (canonicalReflWired_threeFloor_obs_and_zero_mean F_n L_n F_n rfl
      one_pos 2 0 (fun _ ↦ 0) (fun _ ↦ β) id).1 M β j
    refine ⟨hobs.2.2.2.1, ?_⟩
    have h4 := sun_allCoupling_fourSector_strict_gram_dominance n hn M hM β
    fin_cases j
    · exact h4.2.2.2.2.1 1
    · exact h4.2.2.2.2.1 2
    · obtain ⟨U_w, hw1, hw2⟩ :=
        (canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero n hn M hM).2.1
      have : (linkHaar4D (SUNGroup n) (cube4 M)).IsOpenPosMeasure := by
        unfold linkHaar4D; infer_instance
      have hs_cont : Continuous (sunGaugeCarrier n hn).wilsonPlaq :=
        (sunGaugeCarrier n hn).continuous_wilsonPlaq
      have hB_cont := continuous_wilsonBoltzmann4D (N := cube4 M) (SUNGroup n) hs_cont β
      let f_w : (Link4D (cube4 M) → SUNGroup n) → ℝ :=
        ivfsBareFloorObs (sunGaugeCarrier n hn).wilsonPlaq (sunFundRep n) 2 0
      have hf_cont : Continuous f_w := hobs.1 0
      let g_w : (Link4D (cube4 M) → SUNGroup n) → ℝ :=
        fun U ↦ wilsonBoltzmann4D (sunGaugeCarrier n hn).wilsonPlaq β U * (f_w U) ^ 2
      have hg_cont : Continuous g_w := hB_cont.mul (hf_cont.pow 2)
      have hg_nn : ∀ U, 0 ≤ g_w U := fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hUw_ne : f_w U_w ≠ 0 := by
        change latticeCurvQuadRaw (sunFundRep n) 0 1 2 3 0 U_w -
          latticeCurvQuadRaw (sunFundRep n) 0 2 3 1 0 U_w ≠ 0
        have hr1 : latticeCurvQuadRaw (sunFundRep n) 0 1 2 3 0 U_w = 8 := hw1
        have hr2 : latticeCurvQuadRaw (sunFundRep n) 0 2 3 1 0 U_w = 0 := hw2
        rw [hr1, hr2]; norm_num
      have hg_pos : 0 < g_w U_w := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hUw_ne)
      have hg_int : Integrable g_w (linkHaar4D (SUNGroup n) (cube4 M)) :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_pos : 0 < ∫ U, g_w U ∂(linkHaar4D (SUNGroup n) (cube4 M)) :=
        (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall hg_nn) hg_int).mpr
          (hg_cont.isOpen_support.measure_pos _ ⟨U_w, hg_pos.ne'⟩)
      have hZ_pos : 0 < wilsonPartition4D (SUNGroup n)
          (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M) :=
        wilsonPartition4D_pos (SUNGroup n) hs_cont β (cube4 M)
      unfold ymExpect4D
      exact div_pos hint_pos hZ_pos
  · intro M _ hM β i
    exact (sun_allCoupling_fourSector_strict_gram_dominance 3 (Nat.le_succ 2) M hM β).2.2.2.2.2 i
  · intro n hn Q β z hz
    exact (gaussianCurvWick_cbpb_o4_invariant_and_symanzik_o_a_sq
      (sunFaithfulGaugeCarrier n hn)
      (simpleLieDim (sunIsCompactConnectedSimpleLieGroup n hn))).1 Q β hz

end ConcreteSU2AndSU3Verification

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
