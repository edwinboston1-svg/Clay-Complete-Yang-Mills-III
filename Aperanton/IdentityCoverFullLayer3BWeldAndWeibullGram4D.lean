/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Unified Layer-3B Joint Weld, Polynomial-Multiplier `hB_sub` Discharge, Intrinsic Weibull
  Envelope, and `SU(N)` Reflection-Positivity / Gram Dominance
  (`Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D`, `IC-W1`–`IC-W2`)

Staked in `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C–9G, 9Y.8, and 9AS (Wave-4 Joint Layer-3B Synthesis).

## What this file proves

- **`IC-W2a1` (`HasPolyBoundedRenormMultipliers4D`,
  `idcRawField_subExp_of_polyBoundedMultipliers`):**
  Proves explicit compact-group sup bounds on every raw lattice channel observable (`0^{-+}`,
  `2^{++}`, `Tr F_{ij} F_{kl}`, `DisplacedPlaqMonomial4D`, and primary/auxiliary
  `ClosedLoopPoly4D`). Under polynomial-in-`a_m⁻¹` bounds on `base_renorm`'s multipliers (with
  `Z_trace_mix` bounded automatically from `Z_trace_mix → z_tr`), `siteZeroSupNorm` of
  `idcRawField ... (riemLoopCenteredRenormTower4D ... base_renorm)` grows at most polynomially in
  `a_m⁻¹` and therefore discharges `#11 hB_sub` (`≤ exp(c / a_m)` eventually for all `c > 0`)
  **unconditionally across ALL `FullChannelIdx4D`**, retiring `WardOPE`'s `#11 hB_sub_nonscalar`.
- **`IC-W2a2` (`annulusCondCentred_abs_le_two_mul_supNorm`,
  `idc_weibull_origin_and_joint_of_uniform_supBound`):**
  Proves `|annulusCondCentred G s β M R ψ 0 U| ≤ 2 * siteZeroSupNorm ψ` everywhere on `Set.univ`;
  consequently, at fixed ultraviolet rescaling (`p_uv α = 0` and `siteZeroSupNorm (ψ_sc α m) ≤
  B_α`), both single-origin `hweib_origin` and separated `n`-point `#13 hweib_joint` hold
  unconditionally on `Set.univ` (`M_mgf = exp 1`, `C_lf = 0`).
- **`IC-W2a3` (`intrinsicAnnulusWeibullVar`,
  `idc_weibull_origin_and_joint_of_intrinsic_collar_mgf`):**
  Constructs a canonical continuous, nonnegative, `(2 * R + 1)`-link-ball-local variable `Y_loc`
  via `DAJW3a` (`annulusCondCentred_congr_ball_two_mul_add_one`), eliminating the existential
  witness `Y_loc` (and its continuity, nonnegativity, `(2 * R + 1)`-locality, and envelope-bound
  obligations) from `hweib_origin` and `hweib_joint` for arbitrary `p_uv` and `1 ≤ L_weib`.
- **`IC-W2b` (`sun_identityCover_carrier_and_refusals`,
  `sun_even_torus_cellRefl0_reflection_positivity`,
  `strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound`,
  `dim_filtration_of_diag_floor_and_offDiag_bound`,
  `sun_allCoupling_threeSector_strict_gram_dominance`):**
  Establishes unconditional `SimplyConnectedSpace (SUNGroup n)`, `repDim = n`, `hplaq`, `hcR`, and
  `killingCouplingRatio = 1` for all `2 ≤ n` (with `SUNGroup 1` and `SU3Group × SU2Group`
  refusals), explicit `SUNGroup n` site and `cellRefl0SymPartner` reflection positivity on even
  4-tori, an off-diagonal correlation bound `(D - 1) * ε_off < v_diag` implying strict Gram
  diagonal dominance and `hDim_filtration_unbounded`, and a concrete all-coupling (`∀ β : ℝ`),
  all-rank (`∀ n ≥ 2`), all-box (`∀ M ≥ 2`) strictly diagonally dominant `3 × 3` Gram matrix on
  `ymExpect4D (SUNGroup n)` across centered `(0^{++}, 0^{-+}, 2^{++}_{01})` channels.
- **`IC-W1` (`AllPrimary18Tuple4D`, `hrefl_sc_asymp_primary18_zero`,
  `Layer3BIdentityCoverUnifiedClusterFreeHyp`,
  `j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree`,
  `Layer3BIdentityCoverUnifiedMinimalHyp`,
  `clayComplete4D_of_simplyConnected_unifiedMinimal`,
  `sun_clayComplete4D_of_unifiedMinimal`, `su3_clayComplete4D_of_unifiedMinimal`):**
  Welds `WC1`–`WC5`, `IC-S1b`/`IC-S2c`/`IC-S3`–`IC-S4b`/`IC-C5`, and `IC-W2` strictly through the
  asymptotic Schwinger reflection limit `hrefl_sc_asymp` (discharged identically `= 0` at every
  finite rung on all `AllPrimary18Tuple4D` tuples via `IC-S1b` and kept in asymptotic limit form on
  `¬ AllPrimary18Tuple4D`) into a single unified minimal Layer-3B surface feeding both
  `spanningCutSet_fourLayer_clayComplete4D` (`J2`) and `IC-C5`, with concrete `SUNGroup n`
  (`∀ n ≥ 2`) and QCD `SU3Group` specializations.

## What this file does not prove

- `(UNB)` (`swapDefect4D ≤ 1 / 80` along the faithful two-loop schedule) is not proved.
- `hoffB`, `hseq`, and `hmgf` (Layer-2A UV polymer / MGF inputs) are not proved.
- Per `§9AV` (`5cd73c068e`), the exact single-site shifted reflection relation `hshift_refl_raw`
  asked of every channel in `IC-S4a` / `IC-C5'` and the Weyl reflection-pair floor `hw_floor`
  exclude each other on electric-magnetic curvature tags (`curvQuad 0 1 2 3`, `curvQuad 0 2 3 1`),
  whose `cellRefl0` reflection produces an electric plaquette at `x` times a magnetic plaquette at
  `x + e_0` carried back along the time link (differing from same-site `latticeCurvQuadRaw` by an
  `O(a_m)` lattice-derivative loop remainder). Accordingly, this module **never** invokes
  `hshift_refl_raw`, `IC-S4a`, or `IC-C5'`; it composes strictly through the asymptotic Schwinger
  reflection limit `hrefl_sc_asymp` (`IC-S4b` / `IC-C5`), proving exact finite-rung `= 0` vanishing
  on all `18`-primary-tag tuples (`AllPrimary18Tuple4D`) and keeping asymptotic `hrefl_sc_asymp`
  explicit on `¬ AllPrimary18Tuple4D`.
- At physical `p_uv α > 0` (`R_m → ∞`), `IC-W2a3` reduces `hweib_joint` without existential `Y_loc`
  boilerplate to the intrinsic `(2 * R_m + 1)`-collar stretched-exponential moment bound; uniform
  boundedness alone (`IC-W2a2`) discharges `p_uv α = 0` (`W = 0`) and does not prove short-distance
  decay for `p_uv α > 0`.
- Remaining dynamical Layer-3B inputs in `Layer3BIdentityCoverUnifiedMinimalHyp` (intrinsic collar
  MGF, asymptotic `hrefl_sc_asymp` on `¬ AllPrimary18Tuple4D`, `SO(4)` basis limit, `m_ord ≥ 1`
  local SD anomaly vanishing, `0^{-+}`/`2^{++}`/Weyl reflection-pair floors, single-channel
  poly/loop nonvanishing, Gram separation, excited `1 ≤ r ∧ 1 ≤ s` Noether normalization, and
  `0`-spectator ball OPE) remain explicit hypotheses.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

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

noncomputable section

/-! ## Section 1 (`IC-W2a`): Polynomial-Multiplier `hB_sub` Discharge & Weibull Envelopes -/

section WeibullAndSubExpEnvelopes

/-- Polynomial-in-`a_m⁻¹` growth condition on the non-scalar renormalization multipliers and
    finite mixing combinations of `base : CurvatureRenormTower4D` (`Z_trace_mix` is omitted
    because `Tendsto base.Z_trace_mix atTop (𝓝 z_tr)` bounds `|base.Z_trace_mix m|`
    automatically). -/
def HasPolyBoundedRenormMultipliers4D
    (s1 : ℝ) (d_rep d_aux : ℕ) (a_lat : ℕ → ℝ) (base : CurvatureRenormTower4D) : Prop :=
  (∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ, |base.Z_0mp m| ≤ C * (a_lat m)⁻¹ ^ q) ∧
  (∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ, |base.Z_2pp_diag m| ≤ C * (a_lat m)⁻¹ ^ q) ∧
  (∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ, |base.Z_2pp_off m| ≤ C * (a_lat m)⁻¹ ^ q) ∧
  (∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    |base.Z_curvQuad i j k l m| +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        |base.curvQuadMix i j k l m a b c d'|) ≤ C * (a_lat m)⁻¹ ^ q) ∧
  (∀ w : DisplacedPlaqMonomial4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    |base.Z_poly w m| *
      ((max 1 s1) ^ w.length +
        ((base.polyMix w m).map fun r ↦ |r.1| * (max 1 s1) ^ r.2.length).sum) ≤
      C * (a_lat m)⁻¹ ^ q) ∧
  (∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    |base.Z_loopPoly p m| *
      ((max 1 (d_rep : ℝ)) ^ p.length +
        ((base.loopPolyMix p m).map fun r ↦ |r.1| * (max 1 (d_rep : ℝ)) ^ r.2.length).sum) ≤
      C * (a_lat m)⁻¹ ^ q) ∧
  (∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    |base.Z_auxLoop p m| *
      ((max 1 (d_aux : ℝ)) ^ p.length +
        ((base.auxLoopMix p m).map fun r ↦ |r.1| * (max 1 (d_aux : ℝ)) ^ r.2.length).sum) ≤
      C * (a_lat m)⁻¹ ^ q)

private lemma unitary_entry_norm_le_one_icw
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

private lemma abs_char_le_dim_icw
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    ‖R.char g‖ ≤ (d : ℝ) := by
  unfold ContUnitaryRep.char Matrix.trace Matrix.diag
  calc ‖∑ i : Fin d, R.ρ g i i‖
      ≤ ∑ i : Fin d, ‖R.ρ g i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ unitary_entry_norm_le_one_icw R g i i
    _ = (d : ℝ) := by simp

private lemma abs_latticeCurvQuadRaw_le_icw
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
      ≤ ‖((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)).trace‖ := Complex.abs_re_le_norm _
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
                  linarith [unitary_entry_norm_le_one_icw R u₁ a b,
                    unitary_entry_norm_le_one_icw R u₂ a b])
              have hB : ‖R.ρ v₁ b a - R.ρ v₂ b a‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by
                  linarith [unitary_entry_norm_le_one_icw R v₁ b a,
                    unitary_entry_norm_le_one_icw R v₂ b a])
              nlinarith [norm_nonneg (R.ρ u₁ a b - R.ρ u₂ a b),
                norm_nonneg (R.ρ v₁ b a - R.ρ v₂ b a)]
          _ = 4 * (d : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 4 * (d : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_plaqStressTensorField_le_eight_icw
    {G : Type*} [Group G] {s : G → ℝ} (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    |plaqStressTensorField s μ ν x U| ≤ 8 := by
  have havg : ∀ α β : Fin 4, |cubePlanePlaqAvg s x U α β| ≤ 1 := fun α β ↦ by
    unfold cubePlanePlaqAvg
    by_cases h : α = β
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hpos : 0 < 16 * s 1 := by positivity
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      calc |∑ ε : Fin 4 → Bool, s (orientedCornerPlaq U x ε α β)|
          ≤ ∑ ε : Fin 4 → Bool, |s (orientedCornerPlaq U x ε α β)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ε : Fin 4 → Bool, s 1 := Finset.sum_le_sum fun ε _ ↦ habs _
        _ = 16 * s 1 := by
            have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
            rw [Finset.sum_const, Finset.card_univ, hc]; ring
  unfold plaqStressTensorField
  by_cases hμν : μ = ν
  · simp only [hμν, ↓reduceIte]
    have h1 : |∑ α : Fin 4, cubePlanePlaqAvg s x U ν α| ≤ 4 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc ∑ α : Fin 4, |cubePlanePlaqAvg s x U ν α|
            ≤ ∑ _α : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun α _ ↦ havg ν α
          _ = 4 := by norm_num)
    have h2 : |∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β| ≤ 16 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc ∑ α : Fin 4, |∑ β : Fin 4, cubePlanePlaqAvg s x U α β|
            ≤ ∑ α : Fin 4, ∑ β : Fin 4, |cubePlanePlaqAvg s x U α β| :=
              Finset.sum_le_sum fun α _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (1 : ℝ) :=
              Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ havg α β
          _ = 16 := by norm_num)
    have hsub := abs_sub (∑ α : Fin 4, cubePlanePlaqAvg s x U ν α)
      ((1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hsub
    linarith
  · simp only [hμν, ↓reduceIte]
    have hpos : 0 < 64 * s 1 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)|
        ≤ ∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            |curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _ε : Fin 4 → Bool, ∑ _α : Fin 4, (2 * s 1) :=
          Finset.sum_le_sum fun ε _ ↦ Finset.sum_le_sum fun α _ ↦
            abs_curvBilinear_le s habs _ _
      _ = 128 * s 1 := by
          have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
          rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 8 * (64 * s 1) := by linarith

private lemma list_prod_abs_le_pow_icw {α : Type*} (l : List α) (f : α → ℝ) {B : ℝ}
    (hB1 : 1 ≤ B) (hf : ∀ a ∈ l, |f a| ≤ B) :
    |(l.map f).prod| ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul]
    exact mul_le_mul (hf a List.mem_cons_self)
      (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)) (abs_nonneg _) ( zero_le_one.trans hB1)

private lemma list_sum_abs_le_icw {α : Type*} (l : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (hfg a List.mem_cons_self)
      (ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)))

private lemma abs_displacedPlaqCombo_le_icw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] {s : G → ℝ} (habs : ∀ u : G, |s u| ≤ s 1)
    (w : DisplacedPlaqMonomial4D) (mix : List (ℝ × DisplacedPlaqMonomial4D))
    (x : Site4D N) (U : Link4D N → G) :
    |displacedPlaqCombo s w mix x U| ≤
      (max 1 (s 1)) ^ w.length + (mix.map fun r ↦ |r.1| * (max 1 (s 1)) ^ r.2.length).sum := by
  have hmon : ∀ v : DisplacedPlaqMonomial4D,
      |displacedPlaqMonomial s v x U| ≤ (max 1 (s 1)) ^ v.length := fun v ↦
    list_prod_abs_le_pow_icw v _ (le_max_left 1 (s 1))
      (fun _ _ ↦ (habs _).trans (le_max_right 1 (s 1)))
  unfold displacedPlaqCombo
  refine (abs_add_le _ _).trans (add_le_add (hmon w) ?_)
  exact list_sum_abs_le_icw mix _ _ fun r _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmon r.2) (abs_nonneg _)

private lemma abs_closedLoopPolyCombo_le_icw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (U : Link4D N → G) :
    |closedLoopPolyCombo R p mix x U| ≤
      (max 1 (d : ℝ)) ^ p.length + (mix.map fun r ↦ |r.1| * (max 1 (d : ℝ)) ^ r.2.length).sum := by
  have htr : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      |closedLoopTraceObs R δ steps useIm x U| ≤ max 1 (d : ℝ) := fun δ steps useIm ↦ by
    unfold closedLoopTraceObs
    by_cases hd : netLoopDisp4D steps = 0
    · simp only [hd, ↓reduceIte]
      have hc := abs_char_le_dim_icw R (pathHolonomy4D U (x + idxSite N δ) steps)
      cases useIm
      · exact (Complex.abs_re_le_norm _).trans (hc.trans (le_max_right 1 _))
      · exact (Complex.abs_im_le_norm _).trans (hc.trans (le_max_right 1 _))
    · simp only [hd, ↓reduceIte, abs_zero]; exact zero_le_one.trans (le_max_left 1 _)
  have hmon : ∀ q : ClosedLoopPoly4D,
      |closedLoopMonomial R q x U| ≤ (max 1 (d : ℝ)) ^ q.length := fun q ↦
    list_prod_abs_le_pow_icw q _ (le_max_left 1 _) (fun item _ ↦ htr item.1 item.2.1 item.2.2)
  unfold closedLoopPolyCombo
  refine (abs_add_le _ _).trans (add_le_add (hmon p) ?_)
  exact list_sum_abs_le_icw mix _ _ fun r _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmon r.2) (abs_nonneg _)

private lemma continuous_displacedPlaqCombo_zero_icw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (w : DisplacedPlaqMonomial4D)
    (mix : List (ℝ × DisplacedPlaqMonomial4D)) :
    Continuous (displacedPlaqCombo s w mix (0 : Site4D N)) := by
  have hplaq_cont : ∀ (y : Site4D N) (μ ν : Fin 4),
      Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := fun y μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
  have hlist_prod : ∀ l : List ((Link4D N → G) → ℝ), (∀ f ∈ l, Continuous f) →
      Continuous (fun U : Link4D N → G ↦ (l.map fun f ↦ f U).prod) := by
    intro l hl; induction l with
    | nil => exact continuous_const
    | cons f rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hl f List.mem_cons_self).mul (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))
  have hmon : ∀ v : DisplacedPlaqMonomial4D,
      Continuous (displacedPlaqMonomial s v (0 : Site4D N)) :=
    fun v ↦ by
      have heq : displacedPlaqMonomial s v (0 : Site4D N) =
          fun U ↦ ((v.map fun item U' ↦
            s (orientedPlaqHolonomy4D U' (0 + idxSite N item.1) item.2.1 item.2.2)).map
              fun f ↦ f U).prod := by
        funext U; unfold displacedPlaqMonomial; rw [List.map_map]; rfl
      rw [heq]
      refine hlist_prod _ fun f hf ↦ ?_
      rcases List.mem_map.mp hf with ⟨item, _, rfl⟩
      exact hs.comp (hplaq_cont _ _ _)
  unfold displacedPlaqCombo
  refine (hmon w).add ?_
  induction mix with
  | nil => exact continuous_const
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (hmon r.2)).add ih

private lemma continuous_closedLoopPolyCombo_zero_icw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D)) :
    Continuous (closedLoopPolyCombo R p mix (0 : Site4D N)) := by
  have hpath : ∀ (steps : List (Fin 4 × Bool)) (y : Site4D N),
      Continuous (fun U : Link4D N → G ↦ pathHolonomy4D U y steps) := by
    intro steps; induction steps with
    | nil => intro _; exact continuous_const
    | cons st rest ih =>
      intro y; simp only [pathHolonomy4D]
      have hst : Continuous (fun U : Link4D N → G ↦ stepLinkElem4D U y st) := by
        unfold stepLinkElem4D
        cases st.2
        · exact (continuous_apply _).inv
        · exact continuous_apply _
      exact hst.mul (ih (stepSite4D y st))
  have hchar : Continuous (fun g : G ↦ R.char g) := by
    unfold ContUnitaryRep.char Matrix.trace Matrix.diag
    exact continuous_finsetSum Finset.univ fun i _ ↦ R.ρ_cont i i
  have htr : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      Continuous (closedLoopTraceObs R δ steps useIm (0 : Site4D N)) := fun δ steps useIm ↦ by
    unfold closedLoopTraceObs
    by_cases hd : netLoopDisp4D steps = 0
    · simp only [hd, ↓reduceIte]
      cases useIm
      · exact Complex.continuous_re.comp (hchar.comp (hpath steps _))
      · exact Complex.continuous_im.comp (hchar.comp (hpath steps _))
    · simp only [hd, ↓reduceIte]; exact continuous_const
  have hlist_prod : ∀ l : List ((Link4D N → G) → ℝ), (∀ f ∈ l, Continuous f) →
      Continuous (fun U : Link4D N → G ↦ (l.map fun f ↦ f U).prod) := by
    intro l hl; induction l with
    | nil => exact continuous_const
    | cons f rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hl f List.mem_cons_self).mul (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))
  have hmon : ∀ q : ClosedLoopPoly4D, Continuous (closedLoopMonomial R q (0 : Site4D N)) :=
    fun q ↦ by
      have heq : closedLoopMonomial R q (0 : Site4D N) =
          fun U ↦ ((q.map fun item U' ↦
            closedLoopTraceObs R item.1 item.2.1 item.2.2 (0 : Site4D N) U').map
              fun f ↦ f U).prod := by
        funext U; unfold closedLoopMonomial; rw [List.map_map]; rfl
      rw [heq]
      refine hlist_prod _ fun f hf ↦ ?_
      rcases List.mem_map.mp hf with ⟨item, _, rfl⟩
      exact htr item.1 item.2.1 item.2.2
  unfold closedLoopPolyCombo
  refine (hmon p).add ?_
  induction mix with
  | nil => exact continuous_const
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (hmon r.2)).add ih

private lemma continuous_latticeCurvQuadRaw_zero_icw
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4) :
    Continuous (latticeCurvQuadRaw R i j k l (0 : Site4D N)) := by
  have hplaq : ∀ μ ν : Fin 4,
      Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U (0 : Site4D N) μ ν) :=
    fun μ ν ↦ by
      unfold orientedPlaqHolonomy4D
      exact (((continuous_apply (0, μ)).mul (continuous_apply (shiftSite4D 0 μ, ν))).mul
        (continuous_apply (shiftSite4D 0 ν, μ)).inv).mul (continuous_apply (0, ν)).inv
  have hρ : ∀ g_fn : (Link4D N → G) → G, Continuous g_fn →
      Continuous (fun U : Link4D N → G ↦ R.ρ (g_fn U)) :=
    fun g_fn hg ↦ continuous_matrix fun a b ↦ (R.ρ_cont a b).comp hg
  unfold latticeCurvQuadRaw
  refine (Complex.continuous_re.comp (continuous_finsetSum _ fun a _ ↦ ?_)).neg
  have hm := ((hρ _ (hplaq i j)).sub (hρ _ (hplaq j i))).mul
    ((hρ _ (hplaq k l)).sub (hρ _ (hplaq l k)))
  exact (continuous_apply a).comp ((continuous_apply a).comp hm)

private lemma riemSym_curv_l1_le_icw
    {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (m : ℕ) (i j k l : Fin 4) :
    |riemSymCurvZ Z i j k l m| +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        |riemSymCurvMix M i j k l m a b c d'|) ≤
      (|Z i j k l m| + ∑ a, ∑ b, ∑ c, ∑ d', |M i j k l m a b c d'|) +
      (|Z j i k l m| + ∑ a, ∑ b, ∑ c, ∑ d', |M j i k l m a b c d'|) +
      (|Z i j l k m| + ∑ a, ∑ b, ∑ c, ∑ d', |M i j l k m a b c d'|) +
      (|Z j i l k m| + ∑ a, ∑ b, ∑ c, ∑ d', |M j i l k m a b c d'|) +
      (|Z k l i j m| + ∑ a, ∑ b, ∑ c, ∑ d', |M k l i j m a b c d'|) +
      (|Z l k i j m| + ∑ a, ∑ b, ∑ c, ∑ d', |M l k i j m a b c d'|) +
      (|Z k l j i m| + ∑ a, ∑ b, ∑ c, ∑ d', |M k l j i m a b c d'|) +
      (|Z l k j i m| + ∑ a, ∑ b, ∑ c, ∑ d', |M l k j i m a b c d'|) := by
  have permSum : ∀ (M₀ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (π : Equiv.Perm (Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        |M₀ (π (a, b, c, d')).1 (π (a, b, c, d')).2.1
          (π (a, b, c, d')).2.2.1 (π (a, b, c, d')).2.2.2|) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M₀ a b c d'| := by
    intro M₀ π
    have h := Equiv.sum_comp π (fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
      |M₀ q.1 q.2.1 q.2.2.1 q.2.2.2|)
    simpa only [Fintype.sum_prod_type] using h
  have hZ : |riemSymCurvZ Z i j k l m| ≤
      |Z i j k l m| + |Z j i k l m| + |Z i j l k m| + |Z j i l k m| +
      |Z k l i j m| + |Z l k i j m| + |Z k l j i m| + |Z l k j i m| := by
    unfold riemSymCurvZ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h1 := abs_add_le
      (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
        Z k l i j m + Z l k i j m + Z k l j i m) (Z l k j i m)
    have h2 := abs_add_le
      (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
        Z k l i j m + Z l k i j m) (Z k l j i m)
    have h3 := abs_add_le
      (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m + Z k l i j m) (Z l k i j m)
    have h4 := abs_add_le
      (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m) (Z k l i j m)
    have h5 := abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m) (Z j i l k m)
    have h6 := abs_add_le (Z i j k l m + Z j i k l m) (Z i j l k m)
    have h7 := abs_add_le (Z i j k l m) (Z j i k l m)
    linarith [abs_nonneg (Z i j k l m), abs_nonneg (Z j i k l m), abs_nonneg (Z i j l k m),
      abs_nonneg (Z j i l k m), abs_nonneg (Z k l i j m), abs_nonneg (Z l k i j m),
      abs_nonneg (Z k l j i m), abs_nonneg (Z l k j i m)]
  have hM_pt : ∀ a b c d' : Fin 4,
      |riemSymCurvMix M i j k l m a b c d'| ≤
        |M i j k l m a b c d'| + |M j i k l m b a c d'| +
        |M i j l k m a b d' c| + |M j i l k m b a d' c| +
        |M k l i j m c d' a b| + |M l k i j m d' c a b| +
        |M k l j i m c d' b a| + |M l k j i m d' c b a| := fun a b c d' ↦ by
    unfold riemSymCurvMix
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h1 := abs_add_le
      (M i j k l m a b c d' + M j i k l m b a c d' + M i j l k m a b d' c +
        M j i l k m b a d' c + M k l i j m c d' a b + M l k i j m d' c a b +
        M k l j i m c d' b a) (M l k j i m d' c b a)
    have h2 := abs_add_le
      (M i j k l m a b c d' + M j i k l m b a c d' + M i j l k m a b d' c +
        M j i l k m b a d' c + M k l i j m c d' a b + M l k i j m d' c a b)
      (M k l j i m c d' b a)
    have h3 := abs_add_le
      (M i j k l m a b c d' + M j i k l m b a c d' + M i j l k m a b d' c +
        M j i l k m b a d' c + M k l i j m c d' a b) (M l k i j m d' c a b)
    have h4 := abs_add_le
      (M i j k l m a b c d' + M j i k l m b a c d' + M i j l k m a b d' c +
        M j i l k m b a d' c) (M k l i j m c d' a b)
    have h5 := abs_add_le
      (M i j k l m a b c d' + M j i k l m b a c d' + M i j l k m a b d' c)
      (M j i l k m b a d' c)
    have h6 := abs_add_le (M i j k l m a b c d' + M j i k l m b a c d') (M i j l k m a b d' c)
    have h7 := abs_add_le (M i j k l m a b c d') (M j i k l m b a c d')
    linarith [abs_nonneg (M i j k l m a b c d'), abs_nonneg (M j i k l m b a c d'),
      abs_nonneg (M i j l k m a b d' c), abs_nonneg (M j i l k m b a d' c),
      abs_nonneg (M k l i j m c d' a b), abs_nonneg (M l k i j m d' c a b),
      abs_nonneg (M k l j i m c d' b a), abs_nonneg (M l k j i m d' c b a)]
  have hM_sum :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        |riemSymCurvMix M i j k l m a b c d'|) ≤
      (∑ a, ∑ b, ∑ c, ∑ d', |M i j k l m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M j i k l m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M i j l k m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M j i l k m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M k l i j m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M l k i j m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M k l j i m a b c d'|) +
      (∑ a, ∑ b, ∑ c, ∑ d', |M l k j i m a b c d'|) := by
    have hle := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
        Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
          Finset.sum_le_sum fun d' (_ : d' ∈ Finset.univ) ↦ hM_pt a b c d'
    simp only [Finset.sum_add_distrib] at hle
    have p2 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M j i k l m b a c d'|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M j i k l m a b c d'| :=
      permSum (M j i k l m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (b, a, c, d')
          invFun := fun ⟨a, b, c, d'⟩ ↦ (b, a, c, d')
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p3 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M i j l k m a b d' c|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M i j l k m a b c d'| :=
      permSum (M i j l k m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (a, b, d', c)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (a, b, d', c)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p4 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M j i l k m b a d' c|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M j i l k m a b c d'| :=
      permSum (M j i l k m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (b, a, d', c)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (b, a, d', c)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p5 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M k l i j m c d' a b|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M k l i j m a b c d'| :=
      permSum (M k l i j m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (c, d', a, b)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (c, d', a, b)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p6 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M l k i j m d' c a b|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M l k i j m a b c d'| :=
      permSum (M l k i j m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (d', c, a, b)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (c, d', b, a)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p7 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M k l j i m c d' b a|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M k l j i m a b c d'| :=
      permSum (M k l j i m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (c, d', b, a)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (d', c, a, b)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have p8 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |M l k j i m d' c b a|) =
        ∑ a, ∑ b, ∑ c, ∑ d', |M l k j i m a b c d'| :=
      permSum (M l k j i m)
        { toFun := fun ⟨a, b, c, d'⟩ ↦ (d', c, b, a)
          invFun := fun ⟨a, b, c, d'⟩ ↦ (d', c, b, a)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    linarith
  linarith

/-- **`IC-W2a1` (`idcRawField_subExp_of_polyBoundedMultipliers` — Complete Unconditional
    Discharge of `#11 hB_sub` Across ALL `FullChannelIdx4D`):**
    Under `Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr)` and
    `HasPolyBoundedRenormMultipliers4D`, every channel `α : FullChannelIdx4D` of `idcRawField`
    over `riemLoopCenteredRenormTower4D` satisfies
    `siteZeroSupNorm (ψ_sc α m) ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)` eventually (`∀ c > 0`),
    retiring `WardOPE`'s `#11 hB_sub_nonscalar` completely. -/
theorem idcRawField_subExp_of_polyBoundedMultipliers
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) base_renorm)
    (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) {c : ℝ} (hc : 0 < c) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    ∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  intro _ base_rl
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  have habs_s : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G base_renorm φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hev_a1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 :=
    hsp.2.2.2.eventually (Iic_mem_nhds zero_lt_one)
  have hpoly_bound : ∀ (C_p : ℝ) (q_p : ℕ), 0 ≤ C_p →
      (∀ᶠ m : ℕ in atTop,
        ∀ U : Link4D (cube4 (N_lat m)) → G,
          |latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp base_rl α m 0 U| ≤
            C_p * (a_lat m)⁻¹ ^ q_p) →
      ∀ᶠ m : ℕ in atTop,
        siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
          Real.exp (c / a_lat m) := by
    intro C_p q_p _ hev_obs
    have hev_exp := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      C_p q_p hc
    filter_upwards [hev_a1, hev_obs, hev_exp] with m hm_a1 hm_obs hm_exp
    have hcont0 := (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0
    rw [← (siteZeroSupNorm_laws _ hcont0).2.2]
    intro U
    have ha_pos : 0 < a_lat m := hsp.1 m
    unfold idcRawField
    by_cases hsw : idcSwitchLevel base_rl α ≤ m
    · rw [ite_eq_left hsw, hrl.1, abs_mul, abs_of_pos (pow_pos ha_pos _)]
      have hapow : a_lat m ^ p_uv α ≤ 1 := pow_le_one₀ ha_pos.le hm_a1
      calc a_lat m ^ p_uv α *
            |latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp base_rl α m 0 U|
          ≤ 1 * (C_p * (a_lat m)⁻¹ ^ q_p) :=
            mul_le_mul hapow (hm_obs U) (abs_nonneg _) zero_le_one
        _ = C_p * (a_lat m)⁻¹ ^ q_p := one_mul _
        _ ≤ Real.exp (c / a_lat m) := hm_exp
    · rw [ite_eq_right hsw, abs_zero]
      exact (Real.exp_pos _).le
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp =>
        exact idcRawField_scalar0pp_subExp_unconditional L F_faith hℓ M₁ β_cross δβ K base_rl
          p_uv hc
    | pseudoscalar0mp =>
        obtain ⟨C, q, hC0, hZ⟩ := hpoly.1
        refine hpoly_bound C q hC0 (Eventually.of_forall fun m U ↦ ?_)
        simp only [latticeChannelObs4D]
        rw [abs_mul]
        calc |base_rl.Z_0mp m| * |plaqDualPseudoscalarField L.carrier.wilsonPlaq 0 U|
            ≤ (C * (a_lat m)⁻¹ ^ q) * 1 :=
              mul_le_mul (hZ m) (abs_plaqDualPseudoscalarField_le _ habs_s hs1_pos 0 U)
                (abs_nonneg _) (mul_nonneg hC0 (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q))
          _ = C * (a_lat m)⁻¹ ^ q := mul_one _
    | stress2pp μ ν =>
        by_cases hμν : μ = ν
        · subst hμν
          obtain ⟨C_d, q_d, hCd0, hZd⟩ := hpoly.2.1
          have htr_ev : ∀ᶠ m : ℕ in atTop, |base_renorm.Z_trace_mix m| ≤ |z_tr| + 1 := by
            have hd := hZ_tr_lim.eventually (Metric.ball_mem_nhds z_tr one_pos)
            refine hd.mono fun m hm ↦ ?_
            rw [Real.dist_eq] at hm
            linarith [abs_sub_abs_le_abs_sub (base_renorm.Z_trace_mix m) z_tr]
          let C_sc : ℝ := 8 * C_d + (|z_tr| + 1) * (killingRatio L)⁻¹
          have hCsc0 : 0 ≤ C_sc := by dsimp [C_sc]; positivity
          refine hpoly_bound C_sc (max q_d 4) hCsc0 ?_
          filter_upwards [hev_a1, htr_ev] with m hm_a1 hm_tr U
          have ha_pos : 0 < a_lat m := hsp.1 m
          have hainv1 : 1 ≤ (a_lat m)⁻¹ := (one_le_inv₀ ha_pos).mpr hm_a1
          have hpow_d : (a_lat m)⁻¹ ^ q_d ≤ (a_lat m)⁻¹ ^ max q_d 4 :=
            pow_le_pow_right₀ hainv1 (le_max_left q_d 4)
          have hpow_4 : (a_lat m)⁻¹ ^ 4 ≤ (a_lat m)⁻¹ ^ max q_d 4 :=
            pow_le_pow_right₀ hainv1 (le_max_right q_d 4)
          have hZ_nn : 0 ≤ canonicalCubeScale (killingRatio L) a_lat m := by
            unfold canonicalCubeScale; positivity
          have hφ_bd : |φ_0pp m 0 U| ≤ 2 * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 := by
            have hresc := abs_centredShiftScale_le L.carrier.continuous_wilsonPlaq hZ_nn
              (β_G m) (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun σ ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq σ)
              (plaqCubeCellField_shift L.carrier.wilsonPlaq)
              (fun W ↦ abs_plaqCubeCellField_le L.carrier.wilsonPlaq habs_s hs1_pos 0 W) 0 U
            calc |φ_0pp m 0 U|
                ≤ 2 * canonicalCubeScale (killingRatio L) a_lat m * 1 := hresc
              _ = 2 * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 := by
                  unfold canonicalCubeScale; ring
          simp only [latticeChannelObs4D, ↓reduceIte]
          change |base_renorm.Z_2pp_diag m * plaqStressTensorFieldCov L.carrier.wilsonPlaq μ μ 0 U +
              (1 / 4 : ℝ) * (base_renorm.Z_trace_mix m * φ_0pp m 0 U - 0)| ≤ _
          rw [sub_zero]
          have h1 : |base_renorm.Z_2pp_diag m *
              plaqStressTensorFieldCov L.carrier.wilsonPlaq μ μ 0 U| ≤
              8 * C_d * (a_lat m)⁻¹ ^ max q_d 4 := by
            rw [abs_mul, abs_plaqStressTensorFieldCov]
            calc |base_renorm.Z_2pp_diag m| *
                  |plaqStressTensorField L.carrier.wilsonPlaq μ μ 0 U|
                ≤ (C_d * (a_lat m)⁻¹ ^ q_d) * 8 :=
                  mul_le_mul (hZd m) (abs_plaqStressTensorField_le_eight_icw habs_s hs1_pos μ μ 0 U)
                    (abs_nonneg _) (by positivity)
              _ = 8 * C_d * (a_lat m)⁻¹ ^ q_d := by ring
              _ ≤ 8 * C_d * (a_lat m)⁻¹ ^ max q_d 4 :=
                  mul_le_mul_of_nonneg_left hpow_d (by positivity)
          have h2 : |(1 / 4 : ℝ) * (base_renorm.Z_trace_mix m * φ_0pp m 0 U)| ≤
              (|z_tr| + 1) * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ max q_d 4 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have hm1 : |base_renorm.Z_trace_mix m| * |φ_0pp m 0 U| ≤
                (|z_tr| + 1) * (2 * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4) :=
              mul_le_mul hm_tr hφ_bd (abs_nonneg _) (by positivity)
            have hm2 : (1 / 2 : ℝ) * ((|z_tr| + 1) * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4) ≤
                (|z_tr| + 1) * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ max q_d 4 := by
              have hle1 : (|z_tr| + 1) * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 ≤
                  (|z_tr| + 1) * (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ max q_d 4 :=
                mul_le_mul_of_nonneg_left hpow_4 (by positivity)
              linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (|z_tr| + 1) * (killingRatio L)⁻¹)
                (pow_nonneg (inv_nonneg.mpr ha_pos.le) 4)]
            linarith
          exact (abs_add_le _ _).trans (by dsimp [C_sc]; linarith)
        · obtain ⟨C_o, q_o, hCo0, hZo⟩ := hpoly.2.2.1
          refine hpoly_bound (8 * C_o) q_o (by positivity) (Eventually.of_forall fun m U ↦ ?_)
          simp only [latticeChannelObs4D, hμν, ↓reduceIte, add_zero]
          rw [abs_mul, abs_plaqStressTensorFieldCov]
          calc |base_renorm.Z_2pp_off m| *
                |plaqStressTensorField L.carrier.wilsonPlaq μ ν 0 U|
              ≤ (C_o * (a_lat m)⁻¹ ^ q_o) * 8 :=
                mul_le_mul (hZo m) (abs_plaqStressTensorField_le_eight_icw habs_s hs1_pos μ ν 0 U)
                  (abs_nonneg _) (mul_nonneg hCo0 (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_o))
            _ = 8 * C_o * (a_lat m)⁻¹ ^ q_o := by ring
    | curvQuad i j k l =>
        let P8 : Fin 8 → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
          ![(i, j, k, l), (j, i, k, l), (i, j, l, k), (j, i, l, k),
            (k, l, i, j), (l, k, i, j), (k, l, j, i), (l, k, j, i)]
        choose C_q q_q hCq0 hZq using fun r : Fin 8 ↦
          hpoly.2.2.2.1 (P8 r).1 (P8 r).2.1 (P8 r).2.2.1 (P8 r).2.2.2
        let Q_max : ℕ := Finset.univ.sup q_q
        let C_sum : ℝ := ∑ r : Fin 8, C_q r
        let C_tot : ℝ := 8 * (L.repDim : ℝ) ^ 2 * C_sum
        have hCtot0 : 0 ≤ C_tot := by
          have hs : 0 ≤ C_sum := Finset.sum_nonneg fun r _ ↦ hCq0 r
          dsimp [C_tot]; positivity
        refine hpoly_bound C_tot Q_max hCtot0 ?_
        filter_upwards [hev_a1] with m hm_a1 U
        have ha_pos : 0 < a_lat m := hsp.1 m
        have hainv1 : 1 ≤ (a_lat m)⁻¹ := (one_le_inv₀ ha_pos).mpr hm_a1
        have hr_le : ∀ r : Fin 8,
            |base_renorm.Z_curvQuad (P8 r).1 (P8 r).2.1 (P8 r).2.2.1 (P8 r).2.2.2 m| +
              (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
                |base_renorm.curvQuadMix (P8 r).1 (P8 r).2.1 (P8 r).2.2.1 (P8 r).2.2.2 m
                  a b c d'|) ≤ C_q r * (a_lat m)⁻¹ ^ Q_max := fun r ↦
          (hZq r m).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hainv1 (Finset.le_sup (Finset.mem_univ r))) (hCq0 r))
        have hl1 : |riemSymCurvZ base_renorm.Z_curvQuad i j k l m| +
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
              |riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d'|) ≤
            C_sum * (a_lat m)⁻¹ ^ Q_max := by
          have hriem := riemSym_curv_l1_le_icw (Z := base_renorm.Z_curvQuad)
            (M := base_renorm.curvQuadMix) m i j k l
          have hsum8 : C_sum * (a_lat m)⁻¹ ^ Q_max = ∑ r : Fin 8, C_q r * (a_lat m)⁻¹ ^ Q_max :=
            Finset.sum_mul _ _ _
          have hr0 : |base_renorm.Z_curvQuad i j k l m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix i j k l m a b c d'| ≤
              C_q 0 * (a_lat m)⁻¹ ^ Q_max := hr_le 0
          have hr1 : |base_renorm.Z_curvQuad j i k l m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix j i k l m a b c d'| ≤
              C_q 1 * (a_lat m)⁻¹ ^ Q_max := hr_le 1
          have hr2 : |base_renorm.Z_curvQuad i j l k m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix i j l k m a b c d'| ≤
              C_q 2 * (a_lat m)⁻¹ ^ Q_max := hr_le 2
          have hr3 : |base_renorm.Z_curvQuad j i l k m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix j i l k m a b c d'| ≤
              C_q 3 * (a_lat m)⁻¹ ^ Q_max := hr_le 3
          have hr4 : |base_renorm.Z_curvQuad k l i j m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix k l i j m a b c d'| ≤
              C_q 4 * (a_lat m)⁻¹ ^ Q_max := hr_le 4
          have hr5 : |base_renorm.Z_curvQuad l k i j m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix l k i j m a b c d'| ≤
              C_q 5 * (a_lat m)⁻¹ ^ Q_max := hr_le 5
          have hr6 : |base_renorm.Z_curvQuad k l j i m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix k l j i m a b c d'| ≤
              C_q 6 * (a_lat m)⁻¹ ^ Q_max := hr_le 6
          have hr7 : |base_renorm.Z_curvQuad l k j i m| +
              ∑ a, ∑ b, ∑ c, ∑ d', |base_renorm.curvQuadMix l k j i m a b c d'| ≤
              C_q 7 * (a_lat m)⁻¹ ^ Q_max := hr_le 7
          rw [hsum8, Fin.sum_univ_eight]
          linarith
        let B_raw_c : ℝ := 4 * (L.repDim : ℝ) ^ 2
        have hfm_bd : ∀ a b c d' : Fin 4,
            |fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep a b c d')| ≤ B_raw_c := fun a b c d' ↦
          Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq
            (β_G m) (cube4 (N_lat m))
            (continuous_latticeCurvQuadRaw_zero_icw L.carrier.rep a b c d')
            (abs_latticeCurvQuadRaw_le_icw L.carrier.rep a b c d' 0)
        simp only [latticeChannelObs4D]
        change |riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l 0 U +
          (∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
            latticeCurvQuadRaw L.carrier.rep a b c d' 0 U) +
          0 * φ_0pp m 0 U -
          (riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
              fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
                (latticeCurvQuadRaw L.carrier.rep i j k l) +
            ∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
              fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
                (latticeCurvQuadRaw L.carrier.rep a b c d'))| ≤ _
        rw [zero_mul, add_zero]
        have hpart1 : |riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l 0 U +
          ∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
            latticeCurvQuadRaw L.carrier.rep a b c d' 0 U| ≤
            (|riemSymCurvZ base_renorm.Z_curvQuad i j k l m| +
              ∑ a, ∑ b, ∑ c, ∑ d',
                |riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d'|) * B_raw_c := by
          refine (abs_add_le _ _).trans ?_
          rw [add_mul, abs_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left
            (abs_latticeCurvQuadRaw_le_icw L.carrier.rep i j k l 0 U) (abs_nonneg _)) ?_
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d' _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_latticeCurvQuadRaw_le_icw L.carrier.rep a b c d' 0 U) (abs_nonneg _)
        have hpart2 : |riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
            fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep i j k l) +
          ∑ a, ∑ b, ∑ c, ∑ d', riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
            fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep a b c d')| ≤
            (|riemSymCurvZ base_renorm.Z_curvQuad i j k l m| +
              ∑ a, ∑ b, ∑ c, ∑ d',
                |riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d'|) * B_raw_c := by
          refine (abs_add_le _ _).trans ?_
          rw [add_mul, abs_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left (hfm_bd i j k l) (abs_nonneg _)) ?_
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d' _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hfm_bd a b c d') (abs_nonneg _)
        have hB0 : 0 ≤ B_raw_c := by dsimp [B_raw_c]; positivity
        have hmul := mul_le_mul_of_nonneg_right hl1 hB0
        exact (abs_sub _ _).trans (by dsimp [C_tot, B_raw_c] at *; linarith)
  · obtain ⟨C, q, hC0, hZw⟩ := hpoly.2.2.2.2.1 w
    refine hpoly_bound (2 * C) q (by positivity) (Eventually.of_forall fun m U ↦ ?_)
    let B_w : ℝ := (max 1 (L.carrier.wilsonPlaq 1)) ^ w.length +
      ((base_renorm.polyMix w m).map fun r ↦
        |r.1| * (max 1 (L.carrier.wilsonPlaq 1)) ^ r.2.length).sum
    have hfm : |fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m))| ≤ B_w :=
      Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq
        (β_G m) (cube4 (N_lat m))
        (continuous_displacedPlaqCombo_zero_icw L.carrier.continuous_wilsonPlaq w _)
        (abs_displacedPlaqCombo_le_icw habs_s w _ 0)
    simp only [latticeChannelObs4D]
    change |base_renorm.Z_poly w m *
      (displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m)))| ≤ _
    rw [abs_mul]
    have hbd : |displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m) 0 U| ≤ B_w :=
      abs_displacedPlaqCombo_le_icw habs_s w (base_renorm.polyMix w m) 0 U
    have hsub : |displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m))| ≤ 2 * B_w :=
      (abs_sub _ _).trans (by linarith)
    have hm := hZw m
    calc |base_renorm.Z_poly w m| *
          |displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m) 0 U -
            fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (displacedPlaqCombo L.carrier.wilsonPlaq w (base_renorm.polyMix w m))|
        ≤ |base_renorm.Z_poly w m| * (2 * B_w) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = 2 * (|base_renorm.Z_poly w m| * B_w) := by ring
      _ ≤ 2 * (C * (a_lat m)⁻¹ ^ q) := mul_le_mul_of_nonneg_left hm zero_le_two
      _ = 2 * C * (a_lat m)⁻¹ ^ q := by ring
  · obtain ⟨C, q, hC0, hZp⟩ := hpoly.2.2.2.2.2.1 p
    refine hpoly_bound (2 * C) q (by positivity) (Eventually.of_forall fun m U ↦ ?_)
    let B_p : ℝ := (max 1 (L.repDim : ℝ)) ^ p.length +
      ((base_renorm.loopPolyMix p m).map fun r ↦
        |r.1| * (max 1 (L.repDim : ℝ)) ^ r.2.length).sum
    have hfm : |fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m))| ≤ B_p :=
      Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq
        (β_G m) (cube4 (N_lat m))
        (continuous_closedLoopPolyCombo_zero_icw L.carrier.rep p _)
        (abs_closedLoopPolyCombo_le_icw L.carrier.rep p _ 0)
    simp only [latticeChannelObs4D]
    change |base_renorm.Z_loopPoly p m *
      (closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m)))| ≤ _
    rw [abs_mul]
    have hbd : |closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m) 0 U| ≤ B_p :=
      abs_closedLoopPolyCombo_le_icw L.carrier.rep p (base_renorm.loopPolyMix p m) 0 U
    have hsub : |closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m))| ≤ 2 * B_p :=
      (abs_sub _ _).trans (by linarith)
    have hm := hZp m
    calc |base_renorm.Z_loopPoly p m| *
          |closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m) 0 U -
            fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (closedLoopPolyCombo L.carrier.rep p (base_renorm.loopPolyMix p m))|
        ≤ |base_renorm.Z_loopPoly p m| * (2 * B_p) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = 2 * (|base_renorm.Z_loopPoly p m| * B_p) := by ring
      _ ≤ 2 * (C * (a_lat m)⁻¹ ^ q) := mul_le_mul_of_nonneg_left hm zero_le_two
      _ = 2 * C * (a_lat m)⁻¹ ^ q := by ring
  · obtain ⟨C, q, hC0, hZp⟩ := hpoly.2.2.2.2.2.2 p
    refine hpoly_bound (2 * C) q (by positivity) (Eventually.of_forall fun m U ↦ ?_)
    let B_p : ℝ := (max 1 (d_F : ℝ)) ^ p.length +
      ((base_renorm.auxLoopMix p m).map fun r ↦ |r.1| * (max 1 (d_F : ℝ)) ^ r.2.length).sum
    have hfm : |fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m))| ≤ B_p :=
      Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq
        (β_G m) (cube4 (N_lat m))
        (continuous_closedLoopPolyCombo_zero_icw F_faith.rep p _)
        (abs_closedLoopPolyCombo_le_icw F_faith.rep p _ 0)
    simp only [latticeChannelObs4D]
    change |base_renorm.Z_auxLoop p m *
      (closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m)))| ≤ _
    rw [abs_mul]
    have hbd : |closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m) 0 U| ≤ B_p :=
      abs_closedLoopPolyCombo_le_icw F_faith.rep p (base_renorm.auxLoopMix p m) 0 U
    have hsub : |closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m) 0 U -
        fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m))| ≤ 2 * B_p :=
      (abs_sub _ _).trans (by linarith)
    have hm := hZp m
    calc |base_renorm.Z_auxLoop p m| *
          |closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m) 0 U -
            fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
              (closedLoopPolyCombo F_faith.rep p (base_renorm.auxLoopMix p m))|
        ≤ |base_renorm.Z_auxLoop p m| * (2 * B_p) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = 2 * (|base_renorm.Z_auxLoop p m| * B_p) := by ring
      _ ≤ 2 * (C * (a_lat m)⁻¹ ^ q) := mul_le_mul_of_nonneg_left hm zero_le_two
      _ = 2 * C * (a_lat m)⁻¹ ^ q := by ring

/-- **`IC-W2a2` Part 1 (`annulusCondCentred_abs_le_two_mul_supNorm` — `W = 0`):**
    For any continuous observable `ψ` on `cube4 M` and `1 ≤ R`,
    `|annulusCondCentred G s β M R ψ 0 U| ≤ 2 * siteZeroSupNorm ψ` everywhere. -/
theorem annulusCondCentred_abs_le_two_mul_supNorm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ0_cont : Continuous (ψ 0))
    (U : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ 0 U| ≤ 2 * siteZeroSupNorm ψ := by
  have hsup := siteZeroSupNorm_laws ψ hψ0_cont
  have hfm : |fieldMean s β (cube4 M) ψ| ≤ siteZeroSupNorm ψ :=
    Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M) hψ0_cont hsup.2.1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold annulusCondCentred
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
  calc (1 / (R : ℝ)) * |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) 0 (ψ 0) U -
          fieldMean s β (cube4 M) ψ)|
      ≤ (1 / (R : ℝ)) * ∑ j : Fin R, |ballCondExpect G s β M (R + j.1) 0 (ψ 0) U -
          fieldMean s β (cube4 M) ψ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, (2 * siteZeroSupNorm ψ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        have hb := abs_ballCondExpect_le G hs β M (R + j.1) 0 hψ0_cont hsup.2.1 U
        exact (abs_sub _ _).trans (by linarith)
    _ = 2 * siteZeroSupNorm ψ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hR_pos.ne']

/-- **`IC-W2a2` Part 2 (`idc_weibull_origin_and_joint_of_uniform_supBound` — `W = 0`):**
    At fixed ultraviolet rescaling (`p_uv α = 0`) with uniform sup-norm bound
    `siteZeroSupNorm (ψ_sc α m) ≤ B_α`, both single-origin `hweib_origin` (`G_loc = Set.univ`,
    `Y_loc = 1`, `M_mgf = exp 1`, `C_lf_1 = 0`) and `n`-point `#13 hweib_joint` (`p_uv ≡ 0`) hold
    unconditionally with zero open dynamical hypotheses. -/
theorem idc_weibull_origin_and_joint_of_uniform_supBound
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf r_UV : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (L_weib p_uv : FullChannelIdx4D → ℕ)
    (B_sup : FullChannelIdx4D → ℝ) (hB_nn : ∀ α, 0 ≤ B_sup α) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
    (∀ α : FullChannelIdx4D, p_uv α = 0 →
      (∀ m : ℕ, siteZeroSupNorm (ψ_sc α m) ≤ B_sup α) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          (∀ U ∈ (Set.univ : Set (Link4D (cube4 M_m) → G)), (0 : ℝ) ≤ 1) ∧
          (∀ U ∈ (Set.univ : Set (Link4D (cube4 M_m) → G)),
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
              (2 * B_sup α) * ((R_m : ℝ)⁻¹) ^ (p_uv α) * (1 : ℝ) ^ (L_weib α)) ∧
          (∀ W : Link4D (cube4 M_m) → G,
            ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
              ((Set.univ : Set (Link4D (cube4 M_m) → G)).indicator
                (fun _ ↦ Real.exp 1)) W ≤ Real.exp 1) ∧
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((Set.univ : Set (Link4D (cube4 M_m) → G))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            0 * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    ((∀ α : FullChannelIdx4D, p_uv α = 0 ∧ ∀ m : ℕ, siteZeroSupNorm (ψ_sc α m) ≤ B_sup α) →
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
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  (2 * B_sup (αs i)) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                (Real.exp 1) ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  intro _ ψ_sc
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have horig : ∀ α : FullChannelIdx4D, p_uv α = 0 →
      (∀ m : ℕ, siteZeroSupNorm (ψ_sc α m) ≤ B_sup α) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          (∀ U ∈ (Set.univ : Set (Link4D (cube4 M_m) → G)), (0 : ℝ) ≤ 1) ∧
          (∀ U ∈ (Set.univ : Set (Link4D (cube4 M_m) → G)),
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
              (2 * B_sup α) * ((R_m : ℝ)⁻¹) ^ (p_uv α) * (1 : ℝ) ^ (L_weib α)) ∧
          (∀ W : Link4D (cube4 M_m) → G,
            ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
              ((Set.univ : Set (Link4D (cube4 M_m) → G)).indicator
                (fun _ ↦ Real.exp 1)) W ≤ Real.exp 1) ∧
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((Set.univ : Set (Link4D (cube4 M_m) → G))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            0 * Real.exp (-(γ_lf * (R_m : ℝ))) := by
    intro α hp0 hsup_le δ hδ _
    have hev_a : ∀ᶠ m : ℕ in atTop, 16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
      have ht : Tendsto (fun m : ℕ ↦ 16 * ((0 : ℕ) + 3 : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
          atTop (𝓝 0) := by
        simpa using hsp.2.2.2.const_mul (16 * ((0 : ℕ) + 3 : ℝ))
      exact ht.eventually (Iic_mem_nhds hδ)
    filter_upwards [hev_a] with m hm_a
    have hR1 : 1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) :=
      (uvAnnulusRadius_bounds (hsp.1 m) hδ hm_a).1
    refine ⟨fun _ _ ↦ zero_le_one, fun U _ ↦ ?_, fun W ↦ ?_, ?_⟩
    · rw [hp0, pow_zero, one_pow, mul_one, mul_one]
      have hcont0 := (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m).1 0
      exact (annulusCondCentred_abs_le_two_mul_supNorm (continuous_charPlaq G F_sc.rep)
        (β_sc m) hR1 (ψ_sc α m) hcont0 U).trans
        (mul_le_mul_of_nonneg_left (hsup_le m) zero_le_two)
    · rw [Set.indicator_univ]
      exact (le_abs_self _).trans (abs_ballCondExpect_le G (continuous_charPlaq G F_sc.rep)
        (β_sc m) (twoLoopTorusSide M₁ K m) (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1)
        0 continuous_const (fun _ ↦ le_of_eq (abs_of_pos (Real.exp_pos 1))) W)
    · rw [Set.compl_univ, Set.indicator_empty]
      have h0 : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun _ ↦ (0 : ℝ)) = 0 :=
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G (continuous_charPlaq G F_sc.rep)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) 0
      change ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun _ ↦ (0 : ℝ)) ≤ _
      rw [h0, zero_mul]
  refine ⟨horig, fun hall ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have _ := hB_nn
  exact idc_joint_weibull_mgf_of_collarUniform_origin L F_sc F_faith hℓ hexp1
    β_cross δβ β_sc K base L_weib p_uv (fun α ↦ 2 * B_sup α) (fun _ ↦ 0)
    (fun _ _ _ ↦ Set.univ) (fun _ _ _ _ ↦ 1)
    (fun _ _ _ ↦ MeasurableSet.univ) (fun _ _ _ ↦ continuous_const)
    (fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, rfl⟩)
    (fun α {_} hδ hδ_uv ↦ horig α (hall α).1 (hall α).2 hδ hδ_uv)

/-- Canonical `(2 * R + 1)`-link-ball-local stretched-exponential variable (`IC-W2a3`)
    eliminating the existential witness `Y_loc` from `hweib_origin`. -/
def intrinsicAnnulusWeibullVar
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M m R p L_w : ℕ) [NeZero M] (c_w : ℝ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  if 1 ≤ R ∧ m ≤ R then
    (c_w⁻¹ * (R : ℝ) ^ p * |annulusCondCentred G s β M R ψ 0 U|) ^ (1 / (L_w : ℝ))
  else 0

/-- **`IC-W2a3` (`idc_weibull_origin_and_joint_of_intrinsic_collar_mgf`):**
    Via `DAJW3a` (`annulusCondCentred_congr_ball_two_mul_add_one`), `intrinsicAnnulusWeibullVar`
    is unconditionally continuous, nonnegative, `(2 * R + 1)`-ball-local at **every** `(m, R)`,
    and saturates the Weibull envelope at `R_m = uvAnnulusRadius δ a_m`, reducing `hweib_origin`
    and `n`-point `#13 hweib_joint` for arbitrary `p_uv` and `1 ≤ L_weib` strictly to the
    intrinsic `(2 * R_m + 1)`-collar conditional stretched-exponential moment inequality. -/
theorem idc_weibull_origin_and_joint_of_intrinsic_collar_mgf
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_weib α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hG_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R))
    (hintr_mgf :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          (∀ W : Link4D (cube4 M_m) → G,
            ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
              ((G_loc α m R_m).indicator (fun U ↦
                Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                  |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                  (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
    let Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m R ↦ intrinsicAnnulusWeibullVar F_sc.wilsonPlaq (β_sc m)
        (twoLoopTorusSide M₁ K m) m R (p_uv α) (L_weib α) (c_weib α) (ψ_sc α m)
    (∀ α m R, Continuous (Y_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      Y_loc α m R U₁ = Y_loc α m R U₂) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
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
                  (ψ_sc (αs i) m) (σ i) U| ≤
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
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  intro _ ψ_sc Y_loc
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hraw := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  have hY_cont : ∀ α m R, Continuous (Y_loc α m R) := fun α m R ↦ by
    by_cases hRm : 1 ≤ R ∧ m ≤ R
    · have hfn : Y_loc α m R = fun U ↦
          ((c_weib α)⁻¹ * (R : ℝ) ^ (p_uv α) *
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (ψ_sc α m) 0 U|) ^ (1 / (L_weib α : ℝ)) :=
        funext fun _ ↦ ite_eq_left hRm
      rw [hfn]
      have hL_nn : (0 : ℝ) ≤ 1 / (L_weib α : ℝ) := by positivity
      exact (continuous_const.mul
        (continuous_annulusCondCentred G (continuous_charPlaq G F_sc.rep) (β_sc m)
          (hraw α m).1 0).abs).rpow_const fun _ ↦ Or.inr hL_nn
    · have hfn : Y_loc α m R = fun _ ↦ 0 := funext fun _ ↦ ite_eq_right hRm
      rw [hfn]; exact continuous_const
  have hY_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      Y_loc α m R U₁ = Y_loc α m R U₂ := fun α m R U₁ U₂ hU ↦ by
    dsimp only [Y_loc, intrinsicAnnulusWeibullVar]
    by_cases hRm : 1 ≤ R ∧ m ≤ R
    · rw [ite_eq_left hRm, ite_eq_left hRm,
        annulusCondCentred_congr_ball_two_mul_add_one G F_sc.wilsonPlaq (β_sc m) hRm.1 hRm.2
          (ψ_sc α m) 0 ((hraw α m).2.2 0) hU]
    · rw [ite_eq_right hRm, ite_eq_right hRm]
  refine ⟨hY_cont, hY_loc, ?_⟩
  refine idc_joint_weibull_mgf_of_collarUniform_origin L F_sc F_faith hℓ hM_mgf
    β_cross δβ β_sc K base L_weib p_uv c_weib C_lf_1 G_loc Y_loc hG_meas hY_cont
    (fun α m R U₁ U₂ hU ↦ ⟨hG_loc α m R U₁ U₂ hU, hY_loc α m R U₁ U₂ hU⟩) ?_
  intro α δ hδ hδ_uv
  have hev_sep : ∀ᶠ m : ℕ in atTop, 16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
    have ht : Tendsto (fun m : ℕ ↦ 16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      have h1 := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).const_mul 16
      have h2 := hsp.2.2.2.const_mul 48
      have hsum := h1.add h2
      rw [mul_zero, mul_zero, add_zero] at hsum
      exact hsum.congr fun m ↦ by ring
    exact ht.eventually (Iic_mem_nhds hδ)
  filter_upwards [hev_sep, hintr_mgf α hδ hδ_uv] with m hm_sep hm_mgf
  set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
  have hRb := uvAnnulusRadius_bounds (hsp.1 m) hδ hm_sep
  have hRm : 1 ≤ R_m ∧ m ≤ R_m := ⟨hRb.1, hRb.2.1⟩
  have hY_eq : ∀ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      Y_loc α m R_m U =
        ((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
          |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m
            (ψ_sc α m) 0 U|) ^ (1 / (L_weib α : ℝ)) := fun U ↦ by
    dsimp only [Y_loc, intrinsicAnnulusWeibullVar]; simp [hRm]
  have hc_w : 0 < c_weib α := hc_pos α
  have hL_ne : (L_weib α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero
    (by have := hL_pos α; omega)).ne'
  have hR_ne : (R_m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun U _ ↦ ?_, fun U _ ↦ ?_, fun W ↦ ?_, hm_mgf.2⟩
  · rw [hY_eq U]
    exact Real.rpow_nonneg (by positivity) _
  · rw [hY_eq U]
    set X : ℝ := (c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m (ψ_sc α m) 0 U|
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hpow : (X ^ (1 / (L_weib α : ℝ))) ^ (L_weib α) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn, one_div_mul_cancel hL_ne, Real.rpow_one]
    rw [hpow]
    refine le_of_eq ?_
    change |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m
        (ψ_sc α m) 0 U| = c_weib α * ((R_m : ℝ)⁻¹) ^ (p_uv α) * X
    calc |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m
            (ψ_sc α m) 0 U|
        = (c_weib α * (c_weib α)⁻¹) * (((R_m : ℝ) ^ (p_uv α))⁻¹ * (R_m : ℝ) ^ (p_uv α)) *
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m
              (ψ_sc α m) 0 U| := by
          rw [mul_inv_cancel₀ hc_w.ne', inv_mul_cancel₀ (pow_ne_zero _ hR_ne), one_mul, one_mul]
      _ = c_weib α * ((R_m : ℝ)⁻¹) ^ (p_uv α) * X := by
          rw [inv_pow]; dsimp only [X]; ring
  · have hind_eq : (G_loc α m R_m).indicator (fun U ↦ Real.exp (Y_loc α m R_m U)) =
        (G_loc α m R_m).indicator (fun U ↦
          Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R_m
              (ψ_sc α m) 0 U|) ^ (1 / (L_weib α : ℝ)))) :=
      Set.indicator_congr fun U _ ↦ by rw [hY_eq U]
    rw [hind_eq]
    exact hm_mgf.1 W

end WeibullAndSubExpEnvelopes

/-! ## Section 2 (`IC-W2b`): `SU(N)` Reflection Positivity & Strict Gram Diagonal Dominance -/

section SUNReflectionPositivityAndGram

/-- **`IC-W2b1` (`sun_identityCover_carrier_and_refusals` — `W = 0`):**
    Unconditional identity-cover carrier certification for `SUNGroup n` across all `2 ≤ n`
    (`SimplyConnectedSpace`, `repDim = n`, `hplaq`, `hcR`, `killingCouplingRatio = 1`,
    `|Z(SU(n))| = n`), paired with two-sided boundary refusals at `SUNGroup 1` and
    `SU3Group × SU2Group`. -/
theorem sun_identityCover_carrier_and_refusals :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let L_n := sunIsCompactConnectedSimpleLieGroup n hn
      let F_n := sunFaithfulGaugeCarrier n hn
      SimplyConnectedSpace (SUNGroup n) ∧
      L_n.repDim = n ∧
      F_n.wilsonPlaq = L_n.carrier.wilsonPlaq ∧
      F_n.c_R = killingRatio L_n ∧
      killingCouplingRatio F_n L_n = 1 ∧
      Nat.card (Subgroup.center (SUNGroup n)) = n) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SUNGroup 1)) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU3Group × SU2Group)) :=
  ⟨fun n hn ↦
    ⟨instSimplyConnectedSpaceSUNGroup n, rfl, rfl, rfl,
      (killingRatios_eq_one_of_same_killing (sunIsCompactConnectedSimpleLieGroup n hn)
        (sunFaithfulGaugeCarrier n hn) rfl).1,
      sun_center_card hn⟩,
    sun1_not_compactConnectedSimpleLieGroup,
    su3ProdSU2_not_compactConnectedSimpleLieGroup⟩

/-- **`IC-W2b2` (`sun_even_torus_cellRefl0_reflection_positivity`):**
    Explicit `SUNGroup n` (`2 ≤ n`) reflection positivity on any even 4-torus `cube4 (2 * n_half)`
    at every coupling `β : ℝ` and spacing `0 < a`:
    1. Positive-half site reflection quadratic form is `≥ 0`;
    2. `θ`-signed `cellRefl0SymPartner` reflection-pair two-point Schwinger pairing is `≥ 0`;
    3. On all `18` hypercube-centered primary tags (`IsPrimary18Tag4D t`), `idcRawField` on
       `SUNGroup n` has exact `cellRefl0` parity (`cellRefl0SymPartner = self`), so the
       un-symmetrized channel `φ_t` itself satisfies reflection-pair two-point nonnegativity at all
       sufficiently fine rungs `m`. -/
theorem sun_even_torus_cellRefl0_reflection_positivity
    (n : ℕ) (hn : 2 ≤ n) :
    let L_n := sunIsCompactConnectedSimpleLieGroup n hn
    let F_n := sunFaithfulGaugeCarrier n hn
    (∀ (n_half : ℕ) [NeZero n_half] (β : ℝ)
      (φ : Site4D (cube4 (2 * n_half)) → (Link4D (cube4 (2 * n_half)) → SUNGroup n) → ℝ),
      have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
      (∀ x, Continuous (φ x)) →
      ∀ (w : Site4D (cube4 (2 * n_half)) → ℝ),
        (∀ σ, w σ ≠ 0 → ∀ U V : Link4D (cube4 (2 * n_half)) → SUNGroup n,
          (∀ e, ¬ isNegHalfLink n_half e → U e = V e) → φ σ U = φ σ V) →
        0 ≤ ∑ σ : Site4D (cube4 (2 * n_half)), ∑ τ : Site4D (cube4 (2 * n_half)),
          ymExpect4D (SUNGroup n) F_n.wilsonPlaq β (cube4 (2 * n_half))
            (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) * (w σ * w τ)) ∧
    (∀ (n_half : ℕ) [NeZero n_half] (β a θ : ℝ), 0 < a → θ * θ = 1 →
      ∀ (φ : Site4D (cube4 (2 * n_half)) → (Link4D (cube4 (2 * n_half)) → SUNGroup n) → ℝ)
        (r_loc : ℕ),
        have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
        (∀ x, Continuous (φ x)) →
        (∀ (x : Site4D (cube4 (2 * n_half)))
          (U V : Link4D (cube4 (2 * n_half)) → SUNGroup n),
          (∀ e, SiteNear4D (cube4 (2 * n_half)) r_loc x e.1 → U e = V e) → φ x U = φ x V) →
        ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
          (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
          (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
          ((r_loc + 1 : ℕ) : ℝ) * a ≤ t₀ →
          R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a →
          0 ≤ θ * (latticeMixedSchwinger F_n.wilsonPlaq β (cube4 (2 * n_half)) a 2
            ![cellRefl0SymPartner θ φ, cellRefl0SymPartner θ φ]
            (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) ∧
    (∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier (SUNGroup n) d_F)
      {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
      (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
      (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
      (t : CurvatureChannelTag4D), IsPrimary18Tag4D t →
      ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
        (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
        (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          have : NeZero (twoLoopTorusSide M₁ K m) :=
            ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_t := centredShiftScale F_n.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m) (cube4 M_m)
            (idcRawField L_n F_faith ℓ_conf M₁ β_cross δβ K base p_uv (embedTag4D t) m)
          0 ≤ tagThetaSign4D t *
            (latticeMixedSchwinger F_n.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_t, φ_t]
              (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) := by
  intro L_n F_n
  refine ⟨fun n_half _ β φ hφ_cont w hw ↦ ?_,
    fun n_half _ β a θ ha hθ φ r_loc hφ_cont hφ_loc R hR t₀ ht₀ f hf_bdd hf_pos hlo hhi ↦ ?_,
    ?_⟩
  · have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    exact reflected_form_nonneg (N := cube4 (2 * n_half)) rfl (NeZero.pos n_half)
      (continuous_charPlaq (SUNGroup n) F_n.rep) (charPlaq_conj (SUNGroup n) F_n.rep)
      (charPlaq_inv (SUNGroup n) F_n.rep) β φ hφ_cont w hw
  · have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    have hrp := cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos n_half
      (continuous_charPlaq (SUNGroup n) F_n.rep) (charPlaq_conj (SUNGroup n) F_n.rep)
      (charPlaq_inv (SUNGroup n) F_n.rep) β ha hθ φ hφ_cont r_loc hφ_loc R hR t₀ ht₀ f
      hf_bdd hf_pos hlo hhi
    have hQ : (0 : ℝ) ≤ _ := hrp.1 ▸ hrp.2.1
    exact (hrp.2.2 hQ).2
  · intro d_F F_faith ℓ_conf hℓ M₁ _ β_cross δβ β_sc K hK_top base p_uv t ht R hR t₀ ht₀ f
      hf_bdd hf_pos
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hsp := twoLoopSpacing_properties hℓ hM₁
    have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
    have hlo_ev : ∀ᶠ m : ℕ in atTop,
        ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀ := by
      have hlim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
          atTop (𝓝 0) := by
        have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add hsp.2.2.2
        rw [add_zero] at h
        exact h.congr fun m ↦ by push_cast; ring
      exact hlim.eventually (Iic_mem_nhds ht₀)
    have hhi_ev : ∀ᶠ m : ℕ in atTop,
        2 * (R + ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) <
          (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      have h1 : ∀ᶠ m : ℕ in atTop,
          ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ 1 := by
        have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add hsp.2.2.2
        rw [add_zero] at h
        exact (h.congr fun m ↦ by push_cast; ring).eventually (Iic_mem_nhds zero_lt_one)
      have h2 := hir.eventually_gt_atTop (2 * (R + 1))
      filter_upwards [h1, h2] with m hm1 hm2
      linarith
    filter_upwards [hlo_ev, hhi_ev] with m hm_lo hm_hi
    let n_half : ℕ := 2 ^ K m * dyadicConfBase M₁ m
    have hnh_pos : 0 < n_half := Nat.mul_pos (Nat.two_pow_pos (K m)) (dyadicConfBase_pos hM₁ m)
    have hM_eq : twoLoopTorusSide M₁ K m = 2 * n_half := rfl
    have : NeZero n_half := ⟨hnh_pos.ne'⟩
    have : NeZero (2 * n_half) := ⟨Nat.mul_ne_zero two_ne_zero hnh_pos.ne'⟩
    let θ_t : FullChannelIdx4D → ℝ := fun α ↦
      match α with
      | .inl tag => tagThetaSign4D tag
      | .inr _ => 1
    have hθ_sq : tagThetaSign4D t * tagThetaSign4D t = 1 := by
      cases t with
      | scalar0pp => norm_num [tagThetaSign4D]
      | pseudoscalar0mp => norm_num [tagThetaSign4D]
      | stress2pp μ ν =>
          by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [tagThetaSign4D, hμ, hν]
      | curvQuad _ _ _ _ => exact False.elim ht
    let ψ_t : Site4D (cube4 (2 * n_half)) → (Link4D (cube4 (2 * n_half)) → SUNGroup n) → ℝ :=
      centredShiftScale F_n.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L_n F_faith ℓ_conf M₁ β_cross δβ K base p_uv (embedTag4D t) m)
    have hpart : cellRefl0SymPartner (tagThetaSign4D t) ψ_t = ψ_t :=
      (idcRawField_and_schwinger_refl_exact_on_primary18 L_n F_n F_faith rfl
        ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_t (fun _ ↦ rfl)).2.1 t ht m
    have hvec :
        (![cellRefl0SymPartner (tagThetaSign4D t) ψ_t,
          cellRefl0SymPartner (tagThetaSign4D t) ψ_t] : Fin 2 → _) = ![ψ_t, ψ_t] := by
      rw [hpart]
    have hraw := idcRawField_laws L_n F_faith ℓ_conf M₁ β_cross δβ K base p_uv (embedTag4D t) m
    have hψ_cont : ∀ x, Continuous (ψ_t x) :=
      fun x ↦ continuous_const.mul ((hraw.1 x).sub continuous_const)
    have hψ_loc : ∀ (x : Site4D (cube4 (2 * n_half)))
        (U V : Link4D (cube4 (2 * n_half)) → SUNGroup n),
        (∀ e, SiteNear4D (cube4 (2 * n_half)) m x e.1 → U e = V e) →
        ψ_t x U = ψ_t x V := fun x U V hUV ↦ by
      dsimp only [ψ_t, centredShiftScale, aff]
      rw [hraw.2.2 x U V hUV]
    have hhi_nh : R + ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
        (n_half : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      have hcast : (twoLoopTorusSide M₁ K m : ℝ) = 2 * (n_half : ℝ) := by
        exact_mod_cast hM_eq
      rw [hcast] at hm_hi
      linarith
    change 0 ≤ tagThetaSign4D t *
      (latticeMixedSchwinger F_n.wilsonPlaq (β_sc m) (cube4 (2 * n_half))
        (twoLoopSpacing ℓ_conf M₁ m) 2 ![ψ_t, ψ_t]
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re
    rw [← hvec]
    have hrp := cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos n_half
      (continuous_charPlaq (SUNGroup n) F_n.rep) (charPlaq_conj (SUNGroup n) F_n.rep)
      (charPlaq_inv (SUNGroup n) F_n.rep) (β_sc m) (hsp.1 m) hθ_sq ψ_t hψ_cont m hψ_loc
      R hR t₀ ht₀ f hf_bdd hf_pos hm_lo hhi_nh
    have hQ : (0 : ℝ) ≤ _ := hrp.1 ▸ hrp.2.1
    exact (hrp.2.2 hQ).2

/-- **`IC-W2b3` Part 1 (`strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound` — `W = 0`):**
    Explicit quantitative criterion: if `D` vectors `v : Fin D → H` have diagonal norm-squared
    floor `v_diag ≤ ‖v i‖ ^ 2` (`0 < v_diag`) and pairwise off-diagonal inner-product bound
    `‖⟪v i, v j⟫_ℂ‖ ≤ ε_off` (`i ≠ j`) with `((D - 1 : ℕ) : ℝ) * ε_off < v_diag`, then `v` has
    strictly diagonally dominant Gram matrix and is `ℂ`-linearly independent. -/
theorem strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound
    {D : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin D → H) {v_diag ε_off : ℝ}
    (hdiag : ∀ i : Fin D, v_diag ≤ ‖v i‖ ^ 2)
    (hoff : ∀ i j : Fin D, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ ε_off)
    (hsep : ((D - 1 : ℕ) : ℝ) * ε_off < v_diag) :
    (∀ i : Fin D, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) ∧
    LinearIndependent ℂ v := by
  have hdom : ∀ i : Fin D, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2 := by
    intro i
    have hcard : (Finset.univ.erase i).card = D - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    calc ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖
        ≤ ∑ _j ∈ Finset.univ.erase i, ε_off :=
          Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
      _ = ((D - 1 : ℕ) : ℝ) * ε_off := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ < v_diag := hsep
      _ ≤ ‖v i‖ ^ 2 := hdiag i
  exact ⟨hdom, linearIndependent_of_strictly_diag_dominant_gram v hdom⟩

/-- **`IC-W2b3` Part 2 (`dim_filtration_of_diag_floor_and_offDiag_bound`):**
    Discharges `hDim_filtration_unbounded` for any `(G, L)` (in particular `SUNGroup n`, `2 ≤ n`)
    and any channel-state family `(Ω_f, ch)` on a complex inner-product space `H` from diagonal
    norm floors `v_w, v_p` and pairwise off-diagonal bounds `((D - 1 : ℕ) : ℝ) * ε_w < v_w`,
    `((D - 1 : ℕ) : ℝ) * ε_p < v_p` on `properPlaqPowerWord` and `nontrivialLoopPowerPoly`. -/
theorem dim_filtration_of_diag_floor_and_offDiag_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω_f : H) (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hsep : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
        (∀ i : Fin D,
          ⟪Ω_f, ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀⟫_ℂ = 0) ∧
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
            ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤ ε_p) ∧
        ((D - 1 : ℕ) : ℝ) * ε_p < v_p) :
    ∀ D : ℕ,
      ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
        (f : Fin D → SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
        (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
        (∀ i : Fin D,
          D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
        (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)) := by
  refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L Ω_f ch fun D ↦ ?_
  obtain ⟨f₀, g₀, v_w, ε_w, v_p, ε_p, hvac, hdw, how, hsw, hdp, hop, hsp⟩ := hsep D
  exact ⟨f₀, g₀, hvac,
    (strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound _ hdw how hsw).1,
    (strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound _ hdp hop hsp).1⟩

/-- Concrete centered `3`-sector observable tuple `(0^{++}, 0^{-+}, 2^{++}_{01})` at site `0`
    on `SUNGroup n` (`2 ≤ n`). -/
def sunPrimaryThreeObs (n : ℕ) (hn : 2 ≤ n) (M : ℕ) [NeZero M] (β : ℝ) :
    Fin 3 → (Link4D (cube4 M) → SUNGroup n) → ℝ
  | 0 => rescaledCubeField (sunGaugeCarrier n hn) 1 β (cube4 M) 0
  | 1 => plaqDualPseudoscalarField (sunGaugeCarrier n hn).wilsonPlaq 0
  | 2 => plaqStressTensorField (sunGaugeCarrier n hn).wilsonPlaq 0 1 0

private def su2NegOneLocal_icw : SU2Group :=
  ⟨⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]⟩,
    by
      change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
      rw [Matrix.det_fin_two]; simp⟩

private lemma ymExpect4D_sq_pos_of_ne_zero_icw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {f : (Link4D (cube4 M) → G) → ℝ} (hf : Continuous f)
    {U₀ : Link4D (cube4 M) → G} (hU₀ : f U₀ ≠ 0) :
    0 < ymExpect4D G s β (cube4 M) (fun U ↦ (f U) ^ 2) := by
  have : (linkHaar4D G (cube4 M)).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hB_cont := continuous_wilsonBoltzmann4D (N := cube4 M) G hs β
  let g : (Link4D (cube4 M) → G) → ℝ := fun U ↦ wilsonBoltzmann4D s β U * (f U) ^ 2
  have hg_cont : Continuous g := hB_cont.mul (hf.pow 2)
  have hg_nn : ∀ U, 0 ≤ g U := fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hg_pos : 0 < g U₀ := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hU₀)
  have hg_int : Integrable g (linkHaar4D G (cube4 M)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ U, g U ∂(linkHaar4D G (cube4 M)) :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mpr
      (hg_cont.isOpen_support.measure_pos _ ⟨U₀, hg_pos.ne'⟩)
  have hZ_pos : 0 < wilsonPartition4D G s β (cube4 M) := by
    have h1_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G (cube4 M)) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) h1_int).mpr
      (hB_cont.isOpen_support.measure_pos _ ⟨U₀, (Real.exp_pos _).ne'⟩)
  unfold ymExpect4D
  exact div_pos hint_pos hZ_pos

private lemma embedSU2InSUN_wilsonPlaq_icw {n : ℕ} (hn : 2 ≤ n) (g : SU2Group) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hij : i₀ < i₁ := by simp [i₀, i₁]
    (sunGaugeCarrier n hn).wilsonPlaq (embedSU2InSUN i₀ i₁ hij g) =
      su2GaugeCarrier.wilsonPlaq g + ((n - 2 : ℕ) : ℝ) := by
  intro i₀ i₁ hij
  change ((embedMat2x2 i₀ i₁ hij.ne g.1.1).trace).re = (g.1.1.trace).re + _
  have htr : (embedMat2x2 i₀ i₁ hij.ne g.1.1).trace =
      g.1.1.trace + ((n - 2 : ℕ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag]
    have hdiag : ∀ r : Fin n, embedMat2x2 i₀ i₁ hij.ne g.1.1 r r =
        if r = i₀ then g.1.1 0 0 else if r = i₁ then g.1.1 1 1 else 1 := fun r ↦ by
      rw [embedMat2x2_apply]
      by_cases h0 : r = i₀
      · subst h0; simp
      · by_cases h1 : r = i₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp_rw [hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ i₁⟩)]
    simp only [hij.ne.symm, ↓reduceIte]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
        (if x = i₀ then g.1.1 0 0 else if x = i₁ then g.1.1 1 1 else (1 : ℂ)) =
        ((n - 2 : ℕ) : ℂ) := by
      have hcongr : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
          (if x = i₀ then g.1.1 0 0 else if x = i₁ then g.1.1 1 1 else (1 : ℂ)) =
          ∑ _x ∈ (Finset.univ.erase i₀).erase i₁, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx0, hx1]
      rw [hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]; simp
    rw [hrest, Fin.sum_univ_two]
    ring
  rw [htr, Complex.add_re, Complex.natCast_re]

private lemma orientedCornerPlaq_comp_hom_icw {N : Fin 4 → ℕ} {H G : Type*} [Group H] [Group G]
    (φ : H →* G) (U : Link4D N → H) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (fun e ↦ φ (U e)) x ε μ ν = φ (orientedCornerPlaq U x ε μ ν) := by
  have hce : ∀ (η : Fin 4 → Bool) (α : Fin 4),
      cubeEdge (fun e ↦ φ (U e)) x η α = φ (cubeEdge U x η α) := fun η α ↦ by
    unfold cubeEdge; split_ifs <;> simp [map_inv]
  have hrcl : ∀ a b : Fin 4,
      rawCornerLoop (fun e ↦ φ (U e)) x ε a b = φ (rawCornerLoop U x ε a b) := fun a b ↦ by
    unfold rawCornerLoop; simp [hce, map_mul]
  unfold orientedCornerPlaq
  split_ifs <;> exact hrcl _ _

/-- **`IC-W2b4` (`sun_allCoupling_threeSector_strict_gram_dominance`):**
    Concrete unconditional `SU(n)` Gram theorem across **all ranks `2 ≤ n`** (including `SU(2)`
    and QCD `SU(3)`), **all box sides `2 ≤ M`**, and **all couplings `β : ℝ`**:
    the `3`-sector centered observable family `sunPrimaryThreeObs n hn M β`
    (`0^{++}`, `0^{-+}`, `2^{++}_{01}`) has exact zero mean, exact zero off-diagonal covariances,
    strictly positive diagonal variances, and strictly diagonally dominant `3 × 3` Gram matrix. -/
theorem sun_allCoupling_threeSector_strict_gram_dominance
    (n : ℕ) (hn : 2 ≤ n) (M : ℕ) (hM : 2 ≤ M) (β : ℝ) :
    have : NeZero M := ⟨by omega⟩
    let s_n := (sunGaugeCarrier n hn).wilsonPlaq
    let Φ := sunPrimaryThreeObs n hn M β
    (∀ i : Fin 3, ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ i) = 0) ∧
    (∀ i j : Fin 3, i ≠ j →
      ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U) = 0) ∧
    (∀ i : Fin 3, 0 < ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ (Φ i U) ^ 2)) ∧
    (∀ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U)| <
        ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ (Φ i U) ^ 2)) := by
  have : NeZero M := ⟨by omega⟩
  intro _ s_n Φ
  let C_n := sunGaugeCarrier n hn
  have hcont : ∀ i : Fin 3, Continuous (Φ i) := fun i ↦ by
    fin_cases i
    · exact (rescaledCubeField_cont_and_mean_zero C_n 1 β (cube4 M) 0).1
    · exact continuous_plaqDualPseudoscalarField C_n.continuous_wilsonPlaq 0
    · exact continuous_plaqStressTensorField C_n.continuous_wilsonPlaq 0 1 0
  have hmean : ∀ i : Fin 3, ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ i) = 0 := fun i ↦ by
    fin_cases i
    · exact (rescaledCubeField_cont_and_mean_zero C_n 1 β (cube4 M) 0).2
    · exact ymExpect4D_pseudoscalar_eq_zero C_n β M 0
    · exact ymExpect4D_stress_eq_zero C_n β M 0 0 1
  have h01 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 0 U * Φ 1 U) = 0 := by
    let μ_c := fieldMean C_n.wilsonPlaq β (cube4 M) (plaqCubeCellField C_n.wilsonPlaq)
    have hpt : (fun U ↦ Φ 0 U * Φ 1 U) = fun U ↦
        plaqCubeCellField C_n.wilsonPlaq 0 U * plaqDualPseudoscalarField C_n.wilsonPlaq 0 U -
          μ_c * plaqDualPseudoscalarField C_n.wilsonPlaq 0 U := by
      funext U; dsimp only [Φ, C_n, μ_c, sunPrimaryThreeObs, rescaledCubeField, aff]; ring
    have hF1 : Continuous (fun U : Link4D (cube4 M) → SUNGroup n ↦
        plaqCubeCellField C_n.wilsonPlaq 0 U * plaqDualPseudoscalarField C_n.wilsonPlaq 0 U) :=
      (continuous_plaqCubeCellField C_n.continuous_wilsonPlaq 0).mul
        (continuous_plaqDualPseudoscalarField C_n.continuous_wilsonPlaq 0)
    have hF2 : Continuous (fun U : Link4D (cube4 M) → SUNGroup n ↦
        μ_c * plaqDualPseudoscalarField C_n.wilsonPlaq 0 U) :=
      (continuous_const (y := μ_c)).mul
        (continuous_plaqDualPseudoscalarField C_n.continuous_wilsonPlaq 0)
    dsimp only [s_n]
    rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub (SUNGroup n)
      C_n.continuous_wilsonPlaq β (cube4 M) hF1 hF2,
      ymExpect4D_scalar_mul_pseudoscalar_same_site_eq_zero C_n β M 0,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      ymExpect4D_pseudoscalar_eq_zero C_n β M 0, mul_zero, sub_self]
  have h02 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 0 U * Φ 2 U) = 0 := by
    let μ_c := fieldMean C_n.wilsonPlaq β (cube4 M) (plaqCubeCellField C_n.wilsonPlaq)
    have hpt : (fun U ↦ Φ 0 U * Φ 2 U) = fun U ↦
        plaqCubeCellField C_n.wilsonPlaq 0 U * plaqStressTensorField C_n.wilsonPlaq 0 1 0 U -
          μ_c * plaqStressTensorField C_n.wilsonPlaq 0 1 0 U := by
      funext U; dsimp only [Φ, C_n, μ_c, sunPrimaryThreeObs, rescaledCubeField, aff]; ring
    have hF1 : Continuous (fun U : Link4D (cube4 M) → SUNGroup n ↦
        plaqCubeCellField C_n.wilsonPlaq 0 U * plaqStressTensorField C_n.wilsonPlaq 0 1 0 U) :=
      (continuous_plaqCubeCellField C_n.continuous_wilsonPlaq 0).mul
        (continuous_plaqStressTensorField C_n.continuous_wilsonPlaq 0 1 0)
    have hF2 : Continuous (fun U : Link4D (cube4 M) → SUNGroup n ↦
        μ_c * plaqStressTensorField C_n.wilsonPlaq 0 1 0 U) :=
      (continuous_const (y := μ_c)).mul
        (continuous_plaqStressTensorField C_n.continuous_wilsonPlaq 0 1 0)
    dsimp only [s_n]
    rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub (SUNGroup n)
      C_n.continuous_wilsonPlaq β (cube4 M) hF1 hF2,
      ymExpect4D_scalar_mul_stress_same_site_eq_zero C_n β M 0 0 1,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      ymExpect4D_stress_eq_zero C_n β M 0 0 1, mul_zero, sub_self]
  have h12 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 1 U * Φ 2 U) = 0 :=
    ymExpect4D_pseudoscalar_mul_stress_same_site_eq_zero C_n β M 0 0 1
  have hoff : ∀ i j : Fin 3, i ≠ j →
      ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact h01
    · exact h02
    · have hsw : (fun U ↦ Φ 1 U * Φ 0 U) = fun U ↦ Φ 0 U * Φ 1 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 1 U * Φ 0 U) = 0
      rw [hsw]; exact h01
    · exact h12
    · have hsw : (fun U ↦ Φ 2 U * Φ 0 U) = fun U ↦ Φ 0 U * Φ 2 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 2 U * Φ 0 U) = 0
      rw [hsw]; exact h02
    · have hsw : (fun U ↦ Φ 2 U * Φ 1 U) = fun U ↦ Φ 1 U * Φ 2 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 2 U * Φ 1 U) = 0
      rw [hsw]; exact h12
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij_n : i₀ < i₁ := by simp [i₀, i₁]
  let ι := embedSU2InSUN i₀ i₁ hij_n
  have hcb_eq : ∀ u v : SU2Group,
      curvBilinear (sunGaugeCarrier n hn).wilsonPlaq (ι u) (ι v) =
        curvBilinear su2GaugeCarrier.wilsonPlaq u v := fun u v ↦ by
    unfold curvBilinear
    dsimp only [ι]
    rw [← map_inv, ← map_mul, ← map_mul,
      embedSU2InSUN_wilsonPlaq_icw hn (u⁻¹ * v), embedSU2InSUN_wilsonPlaq_icw hn (u * v)]
    ring
  have hs_n1 : (sunGaugeCarrier n hn).wilsonPlaq 1 = (n : ℝ) := by
    change ((1 : Matrix (Fin n) (Fin n) ℂ).trace).re = (n : ℝ)
    simp [Matrix.trace_one]
  have hs_21 : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2
    norm_num [Matrix.trace_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiag : ∀ i : Fin 3,
      0 < ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ (Φ i U) ^ 2) := by
    intro i
    fin_cases i
    · let U_neg : Link4D (cube4 M) → SUNGroup n :=
        Function.update (fun _ ↦ 1) ((0 : Site4D (cube4 M)), (0 : Fin 4)) (ι su2NegOneLocal_icw)
      have hne_val :
          plaqCubeCellField s_n (0 : Site4D (cube4 M)) U_neg <
            plaqCubeCellField s_n (0 : Site4D (cube4 M)) (fun _ ↦ 1) := by
        unfold plaqCubeCellField
        have hden : 0 < 24 * s_n 1 := by dsimp only [s_n]; rw [hs_n1]; positivity
        refine div_lt_div_of_pos_right ?_ hden
        have hflat_f : ∀ f : CubeFace4D,
            s_n (plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ (1 : SUNGroup n))
              (cubeShiftSite 0 f.1.1, f.1.2)) = s_n 1 := fun _ ↦ by
          unfold plaquetteHolonomy4D; simp
        simp_rw [hflat_f]
        let cf₀ : CubeFace4D := ⟨((fun _ ↦ false), ⟨(0, 1), by decide⟩), ⟨rfl, rfl⟩⟩
        refine Finset.sum_lt_sum (fun f _ ↦ Aperanton.Peristrophe.abs_wilsonPlaq_le C_n _ |>.trans'
          (le_abs_self _)) ⟨cf₀, Finset.mem_univ cf₀, ?_⟩
        have hcs0 : cubeShiftSite (0 : Site4D (cube4 M)) (fun _ ↦ false) = 0 := by
          ext μ; simp [cubeShiftSite]
        have h01_zmod : (0 : ZMod M) ≠ 1 := by
          intro h01_eq
          have h10 := (ZMod.natCast_eq_zero_iff 1 M).mp (by simpa using h01_eq.symm)
          exact absurd (Nat.le_of_dvd one_pos h10) (by omega)
        have hsh_ne : shiftSite4D (0 : Site4D (cube4 M)) 1 ≠ 0 := by
          intro heq
          have hc := congrFun heq 1
          simp [shiftSite4D] at hc
          exact h01_zmod hc.symm
        have hhol : plaquetteHolonomy4D U_neg (cubeShiftSite 0 cf₀.1.1, cf₀.1.2) =
            ι su2NegOneLocal_icw := by
          change plaquetteHolonomy4D U_neg
              (cubeShiftSite 0 (fun _ ↦ false), ⟨(0, 1), by decide⟩) = _
          rw [hcs0]
          unfold plaquetteHolonomy4D U_neg
          have ne2 : (shiftSite4D (0 : Site4D (cube4 M)) 1, (0 : Fin 4)) ≠ (0, 0) := by
            intro h; exact hsh_ne (congrArg Prod.fst h)
          simp [Function.update_self, Function.update_of_ne ne2]
        rw [hhol]
        dsimp only [s_n, ι, i₀, i₁]
        have hs_neg : su2GaugeCarrier.wilsonPlaq su2NegOneLocal_icw = -2 := by
          change ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)).trace).re = -2
          norm_num [Matrix.trace_neg, Matrix.trace_one]
        have h1 := embedSU2InSUN_wilsonPlaq_icw hn su2NegOneLocal_icw
        have h2 := embedSU2InSUN_wilsonPlaq_icw hn 1
        dsimp only at h1 h2
        rw [map_one] at h2
        linarith
      have hex_ne : ∃ U₀ : Link4D (cube4 M) → SUNGroup n, Φ 0 U₀ ≠ 0 := by
        by_contra hall
        have h_u1 : Φ 0 (fun _ ↦ 1) = 0 := not_not.mp fun h ↦ hall ⟨_, h⟩
        have h_un : Φ 0 U_neg = 0 := not_not.mp fun h ↦ hall ⟨_, h⟩
        dsimp only [Φ, sunPrimaryThreeObs, rescaledCubeField, aff] at h_u1 h_un
        linarith
      obtain ⟨U₀, hU₀⟩ := hex_ne
      exact ymExpect4D_sq_pos_of_ne_zero_icw C_n.continuous_wilsonPlaq β (hcont 0) hU₀
    · let U₁ : Link4D (cube4 M) → SUNGroup n := fun e ↦ ι (su2DualWitnessConfig (L := M) e)
      have hU₁ : Φ 1 U₁ ≠ 0 := by
        dsimp only [Φ, U₁, sunPrimaryThreeObs]
        unfold plaqDualPseudoscalarField cornerDualDensity
        simp_rw [orientedCornerPlaq_comp_hom_icw ι, hcb_eq]
        have h2 : plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
            (0 : Site4D (cube4 M)) (su2DualWitnessConfig (L := M)) = 1 / 3 :=
          (plaqDualPseudoscalarField_su2DualWitnessConfig M hM).1
        unfold plaqDualPseudoscalarField cornerDualDensity at h2
        rw [hs_21] at h2
        have hsum : (∑ ε : Fin 4 → Bool,
            (curvBilinear su2GaugeCarrier.wilsonPlaq
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 0 1)
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 2 3) -
              curvBilinear su2GaugeCarrier.wilsonPlaq
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 0 2)
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 1 3) +
              curvBilinear su2GaugeCarrier.wilsonPlaq
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 0 3)
                (orientedCornerPlaq (su2DualWitnessConfig (L := M)) 0 ε 1 2))) = 64 := by
          linarith
        rw [hsum, hs_n1]
        positivity
      exact ymExpect4D_sq_pos_of_ne_zero_icw C_n.continuous_wilsonPlaq β (hcont 1) hU₁
    · let U₂ : Link4D (cube4 M) → SUNGroup n := fun e ↦ ι (su2ShearWitnessConfig (L := M) e)
      have hU₂ : Φ 2 U₂ ≠ 0 := by
        dsimp only [Φ, U₂, sunPrimaryThreeObs]
        unfold plaqStressTensorField
        simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
        simp_rw [orientedCornerPlaq_comp_hom_icw ι, hcb_eq]
        have h2 : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1
            (0 : Site4D (cube4 M)) (su2ShearWitnessConfig (L := M)) = 1 / 2 :=
          (plaqStressTensorField_su2ShearWitnessConfig M hM).1
        unfold plaqStressTensorField at h2
        simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, hs_21] at h2
        have hsum : (∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            curvBilinear su2GaugeCarrier.wilsonPlaq
              (orientedCornerPlaq (su2ShearWitnessConfig (L := M)) 0 ε 0 α)
              (orientedCornerPlaq (su2ShearWitnessConfig (L := M)) 0 ε 1 α)) = 64 := by
          linarith
        rw [hsum, hs_n1]
        positivity
      exact ymExpect4D_sq_pos_of_ne_zero_icw C_n.continuous_wilsonPlaq β (hcont 2) hU₂
  refine ⟨hmean, hoff, hdiag, fun i ↦ ?_⟩
  have hsum0 : ∑ j ∈ Finset.univ.erase i,
      |ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U)| = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hoff i j (Finset.ne_of_mem_erase hj).symm, abs_zero]
  rw [hsum0]
  exact hdiag i

end SUNReflectionPositivityAndGram

/-! ## Section 3 (`IC-W1`): Joint Wall-3B.1 × Wall-3B.2 Unified Weld into `J2` & `IC-C5` -/

section JointLayer3BWeld

/-- Predicate identifying the `18` hypercube-centered primary channels inside `FullChannelIdx4D`. -/
def IsPrimary18Channel4D : FullChannelIdx4D → Prop
  | .inl t => IsPrimary18Tag4D t
  | .inr _ => False

/-- Predicate identifying tuples `αs : Fin n → FullChannelIdx4D` supported entirely on the `18`
    hypercube-centered primary tags (`scalar0pp`, `pseudoscalar0mp`, `stress2pp μ ν`). -/
def AllPrimary18Tuple4D {n : ℕ} (αs : Fin n → FullChannelIdx4D) : Prop :=
  ∀ i : Fin n, IsPrimary18Channel4D (αs i)

/-- **`IC-W1a` (`hrefl_sc_asymp_primary18_zero` — zero open hypotheses):**
    Via `IC-S1b` (`idcRawField_and_schwinger_refl_exact_on_primary18`), on every tuple `αs` of
    hypercube-centered primary tags (`AllPrimary18Tuple4D αs`), the `cellRefl0SymPartner`-minus-raw
    mixed Schwinger difference vanishes **identically (`= 0`) at every finite rung `m : ℕ`**,
    reducing asymptotic `hrefl_sc_asymp` strictly to tuples `¬ AllPrimary18Tuple4D αs` without
    invoking `hshift_refl_raw` (`§9AV`). -/
theorem hrefl_sc_asymp_primary18_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
    let θ_sign := kroneckerThetaSign higherEmbed
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n) (m : ℕ),
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1 = 0) ∧
    ((∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0)) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0)) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  intro _ ψ_sc θ_sign
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hex := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith hplaq ℓ_conf M₁
    β_cross δβ β_sc K base p_uv θ_sign hpkg.1).2.1
  have hzero : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n) (m : ℕ),
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1 = 0 := by
    intro n αs hαs F_s m
    have hfn : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i))
          (centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m))) =
        fun i ↦ centredShiftScale F_sc.wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m) :=
      funext fun i ↦ by
        have hi := hαs i
        rcases hcase : αs i with t | _
        · rw [hcase] at hi
          exact hex t hi m
        · rw [hcase] at hi
          exact False.elim hi
    dsimp only
    rw [hfn, sub_self]
  refine ⟨hzero, fun hnon18 n αs F_s ↦ ?_⟩
  by_cases h18 : AllPrimary18Tuple4D αs
  · exact tendsto_const_nhds.congr fun m ↦ (hzero n αs h18 F_s m).symm
  · exact hnon18 n αs h18 F_s

/-- **`IC-W1b` (`Layer3BIdentityCoverUnifiedClusterFreeHyp`):**
    Unified minimal cluster-free Layer-3B bundle welding `WC1`–`WC4`
    (`riemLoopCenteredRenormTower4D`, `siteZeroSupNorm`, `m_ord = 0` Ward vanishing + local-SD
    `m_ord ≥ 1`, `0`-spectator ball OPE), `IC-S1b`/`IC-S2c`/`IC-S3c`–`IC-S3e` (`KroneckerSectorIdx`,
    asymptotic `hrefl_sc_asymp` on `¬ AllPrimary18Tuple4D`, `hw_floor`, strict Gram dominance,
    vacuum orthogonality), and `IC-W2a1`/`IC-W2a3`/`IC-W1a`. -/
def Layer3BIdentityCoverUnifiedClusterFreeHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (Higher : Type) (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (toBasis : FullChannelIdx4D →
      ((Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ))
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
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
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
    let θ_sign := kroneckerThetaSign higherEmbed
    let basisChan := kroneckerBasisEmbed higherEmbed
    let D_so4 := kroneckerD_so4 higherRank
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) base_renorm ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 1 ≤ L_weib α) ∧
    (∀ α : FullChannelIdx4D, 0 < c_weib α) ∧
    (∀ α m R, MeasurableSet (G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (∀ W : Link4D (cube4 M_m) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦
              Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (1 * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0)) ∧
    (∀ u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s),
      toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D)
      (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) base_rl α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) base_rl (basisChan u) m x U) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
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
                base_rl (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp base_rl a_m m ν_dir x U -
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
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re) ∧
    (∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
      ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
        (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ₁ := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
          let φ₂ := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
          let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun x U ↦ φ₁ x U - φ₂ x U
          v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
              (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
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
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ch (embedPoly4D w) f ≠ 0) ∧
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
            (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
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
                ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) ∧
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
                  (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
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

/-- Lattice-limit counterpart of `Layer3BIdentityCoverUnifiedClusterFreeHyp`. -/
def Layer3BIdentityCoverUnifiedClusterFreeAtLatticeLimitHyp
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
    Layer3BIdentityCoverUnifiedClusterFreeHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`IC-W1b1` (`clusterFree_of_unifiedClusterFree`):**
    Discharges all `46` conjuncts of `Layer3BIdentityCoverClusterFreeHyp` from
    `Layer3BIdentityCoverUnifiedClusterFreeHyp` via `WC1`–`WC4`,
    `IC-S1b`/`IC-S2c`/`IC-S3c`–`IC-S3e`, and `IC-W2a1`/`IC-W2a3`/`IC-W1a` strictly through
    asymptotic `hrefl_sc_asymp` (never `IC-S4a` or `hshift_refl_raw`). -/
theorem clusterFree_of_unifiedClusterFree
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
    (hβ_eq : ∀ m : ℕ, β_sc m = twoLoopBetaSchedule G L β_cross δβ m)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hunif : Layer3BIdentityCoverUnifiedClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos,
    hG_meas, hG_loc, hintr_mgf, hrefl_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_cf_core,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hunif
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let N_lat := twoLoopTorusSide M₁ K
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G base_renorm φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
          (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) α m 0) = 0 := by
    intro α m; rw [hrl.1]; exact hrl.2.2.2.2.2.1 α m 0
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m)
      ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K
      base_renorm hZ_tr_lim hpoly p_uv α hc
  have hweib_joint := (idc_weibull_origin_and_joint_of_intrinsic_collar_mgf F_sc L F_faith hℓ
    hM_mgf M₁ β_cross δβ β_sc K base_rl L_weib p_uv hL_pos c_weib C_lf_1 hc_pos
    G_loc hG_meas hG_loc hintr_mgf).2.2
  have hrefl_sc_asymp := (hrefl_sc_asymp_primary18_zero L F_sc F_faith hplaq ℓ_conf M₁ β_cross
    δβ β_sc K base_rl p_uv higherEmbed).2 hrefl_non18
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
  have hward_G := (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K
    hK_top base_rl).2 hward_anom
  have hward_G' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl)
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s; rw [hrl.1]; exact hward_G m_ord ξ₀ i₀ ν_dir G_s
  choose C_ball hball_ope using hball_ex
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a b
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
  let M_spec_weib : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n γs δ_spec ↦
    ∏ j : Fin n, |(1 : ℝ)| * C_loc (γs j) * (min (δ_spec / 2) r_UV)⁻¹ ^ (p_uv (γs j))
  let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
    fun a b K_ord n γs x₀ δ_spec ↦
      2 * max 0 (C_ball a b K_ord x₀) * M_spec_weib n γs δ_spec
  have hsite_ope_sc := idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect F_sc hℓ hγ_lf hM_mgf
    hr_uv K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib p_uv (fun _ ↦ 1) c_weib (fun α ↦ (hc_pos α).le) B_raw hB_nn hB_sub ψ_sc
    (fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.1 x v U)
    hψ_bdd
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.2 z U₁ U₂ hU)
    hweib_joint opeBasis cid_G wilsonC C_ball
    (fun a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ hball_ope a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3)
  obtain ⟨hR_w, ht_w, hv_w, hf_w_bdd, hf_w_pos, hrefl_weyl⟩ := hw_floor
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  refine ⟨base_rl, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank, kroneckerBasisEmbed higherEmbed,
    .scalar, idx0, .pseudo, idx0, .stress, equivStress16, .curv, equivCurv256, toBasis,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, ?_, hrl.2.2.2.1, hrl.2.2.2.2.1, hγ_lf, hM_mgf, hr_uv,
    (fun α ↦ (hc_pos α).le), hB_nn, hB_sub, hψ_bdd, hweib_joint,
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
    hrot_sc_mc, hward_G', h0mp, hst, ?_, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩
  · rw [hrl.2.1]; exact hZ_tr_lim
  · intro μ hμ S_mix hLat_mix sys hTimeRefl
    have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
      hν₀ base_rl hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
    have hweyl := identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
      β_cross δβ β_sc K ν₀ hν₀ hβ_eq base_rl p_uv hrl.2.2.2.1 hrl.2.2.2.2.1 θ_sign
      hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl S μ hμ S_mix hLat_mix sys hTimeRefl
    have hLat_mix_rl : IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix := by
      rwa [hrl.1] at hLat_mix
    obtain ⟨hPoly_ne, hLoop_up, hLoop_lo_raw, hgram_raw, hLoc_noether⟩ :=
      hSpec_cf_core μ hμ S_mix hLat_mix_rl sys hTimeRefl
    refine ⟨hweyl, fun w hw ↦ ?_, hLoop_up, fun p hp ↦ ?_, ?_, hLoc_noether⟩
    · obtain ⟨R, hR, f, hf, hne⟩ := hPoly_ne w hw
      exact ⟨R, hR, f, hf, hvac_orth (embedPoly4D w) f, hne⟩
    · obtain ⟨R, hR, f, hf, hsem, hnorm⟩ := hLoop_lo_raw p hp
      exact ⟨R, hR, f, hf, hsem, hvac_orth (embedLoopPoly4D p) f, hnorm⟩
    · refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L _ _ fun D ↦ ?_
      obtain ⟨f₀, g₀, hdw, hdp⟩ := hgram_raw D
      exact ⟨f₀, g₀, fun i ↦ hvac_orth _ f₀, hdw, hdp⟩

/-- **`IC-W1b2` (`layer3BAtLatticeLimit_of_unifiedClusterFree`):**
    Produces `J2`'s exact Layer-3B input `Layer3BSubExpMGFAtLatticeLimitHyp` at the identity cover
    and `Δβ_1loop = 0` from `Layer3BIdentityCoverUnifiedClusterFreeAtLatticeLimitHyp`. -/
theorem layer3BAtLatticeLimit_of_unifiedClusterFree
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hunif : Layer3BIdentityCoverUnifiedClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0 := by
  have hc : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hcf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13
    have hβ_eq : ∀ m : ℕ, β_sc m = twoLoopBetaSchedule G L β_cross δβ_G m := fun m ↦ by
      rw [← hmatch m, hc, one_mul, add_zero]
    exact clusterFree_of_unifiedClusterFree F_sc L F_faith hplaq hℓ M₁ β_cross δβ_G β_sc K ν₀
      hK_top hν₀ hβ_eq hC₀ S hlaws ho4 hreal
      (hunif (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
        h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13)
  have hred : Layer3BIdentityCoverReducedAtLatticeLimitHyp L F_sc ℓ_conf :=
    reducedAtLatticeLimit_of_clusterFree L F_sc hcR hℓ hcf
  intro d_F F_faith
  exact layer3B_atLatticeLimit_of_identityCover_reduced L F_sc hplaq hcR hℓ hred F_faith

/-- **`IC-W1b3` (`j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree` — Direct Weld
    into `J2`):**
    Feeds `layer3BAtLatticeLimit_of_unifiedClusterFree` and
    `layer3A_transfer_of_same_plaq_and_killing` directly into
    `spanningCutSet_fourLayer_clayComplete4D` (`J2` in
    `Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`). -/
theorem j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree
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
    (hunif : Layer3BIdentityCoverUnifiedClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D L F_sc L (MonoidHom.id G) (monoidHom_id_ker_finite G)
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span 0
    (fun {_} _ {_} hβc {_} hδ_lo hδ_zero K hK_top hcold ↦
      layer3A_transfer_of_same_plaq_and_killing L F_sc hplaq hcR ℓ_conf hβc hδ_lo hδ_zero K
        hK_top hcold)
    (layer3BAtLatticeLimit_of_unifiedClusterFree L F_sc hplaq hcR hℓ hunif)

/-- **`IC-W1c` (`Layer3BIdentityCoverUnifiedMinimalHyp` — Single Unified Minimal Layer-3B
    Surface):**
    Combines `Layer3BIdentityCoverUnifiedClusterFreeHyp` with `IC-S3a`/`IC-S3b`/`MCTA3`,
    additionally retiring `q_norm`, `hLoopPoly_norm_upper`, `hLoopPoly_norm_lower` (replaced by
    `c_p_uv : ℕ` + bare single-channel loop nonvanishing), and the `r = 0 ∨ s = 0` vacuum edges of
    `hLocal_noether` (restricted to `1 ≤ r ∧ 1 ≤ s`). -/
def Layer3BIdentityCoverUnifiedMinimalHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (c_p_uv : ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (Higher : Type) (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (toBasis : FullChannelIdx4D →
      ((Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ))
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
    (r_base : ℝ)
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
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
    let θ_sign := kroneckerThetaSign higherEmbed
    let basisChan := kroneckerBasisEmbed higherEmbed
    let D_so4 := kroneckerD_so4 higherRank
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) base_renorm ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 1 ≤ L_weib α) ∧
    (∀ α : FullChannelIdx4D, 0 < c_weib α) ∧
    (∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
    (∀ α m R, MeasurableSet (G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (∀ W : Link4D (cube4 M_m) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦
              Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (1 * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0)) ∧
    (∀ u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s),
      toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D)
      (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) base_rl α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) base_rl (basisChan u) m x U) ∧
    (∀ (n : ℕ)
      (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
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
                base_rl (ξ₀ j) m) i₀
              (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  φ_0pp base_rl a_m m ν_dir x U -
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
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re) ∧
    (∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
      ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
        (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ₁ := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
          let φ₂ := centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
          let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun x U ↦ φ₁ x U - φ₂ x U
          v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
              (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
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
                ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) ∧
        (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
          ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
                  (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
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

/-- Lattice-limit counterpart of `Layer3BIdentityCoverUnifiedMinimalHyp`. -/
def Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp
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
    Layer3BIdentityCoverUnifiedMinimalHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`IC-W1c1` (`specSO4Reduced_of_unifiedMinimal`):**
    Welds `Layer3BIdentityCoverUnifiedMinimalHyp` directly into
    `Layer3BIdentityCoverSpecSO4ReducedHyp` via `WC1`–`WC4`, `IC-S1b`/`IC-S2c`/`IC-S3d`/`IC-S3e`,
    and `IC-W2a1`/`IC-W2a3`/`IC-W1a` strictly through asymptotic `hrefl_sc_asymp` (never `IC-C5'` or
    `hshift_refl_raw`). -/
theorem specSO4Reduced_of_unifiedMinimal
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
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmin : Layer3BIdentityCoverUnifiedMinimalHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos, hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, hrefl_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_gram,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hmin
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let N_lat := twoLoopTorusSide M₁ K
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G base_renorm φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
          (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) α m 0) = 0 := by
    intro α m; rw [hrl.1]; exact hrl.2.2.2.2.2.1 α m 0
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m)
      ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K
      base_renorm hZ_tr_lim hpoly p_uv α hc
  have hweib_joint := (idc_weibull_origin_and_joint_of_intrinsic_collar_mgf F_sc L F_faith hℓ
    hM_mgf M₁ β_cross δβ β_sc K base_rl L_weib p_uv hL_pos c_weib C_lf_1 hc_pos
    G_loc hG_meas hG_loc hintr_mgf).2.2
  have hrefl_sc_asymp := (hrefl_sc_asymp_primary18_zero L F_sc F_faith hplaq ℓ_conf M₁ β_cross
    δβ β_sc K base_rl p_uv higherEmbed).2 hrefl_non18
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
  have hward_G := (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K
    hK_top base_rl).2 hward_anom
  have hward_G' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
          (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl) (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N_lat φ_0pp
              (mcMixCenteredRenormTower4D L.carrier N_lat β_G base_rl)
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s; rw [hrl.1]; exact hward_G m_ord ξ₀ i₀ ν_dir G_s
  choose C_ball hball_ope using hball_ex
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a b
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
  let M_spec_weib : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n γs δ_spec ↦
    ∏ j : Fin n, |(1 : ℝ)| * C_loc (γs j) * (min (δ_spec / 2) r_UV)⁻¹ ^ (p_uv (γs j))
  let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
    fun a b K_ord n γs x₀ δ_spec ↦
      2 * max 0 (C_ball a b K_ord x₀) * M_spec_weib n γs δ_spec
  have hsite_ope_sc := idc_hsite_ope_of_zeroSpectator_ballCondOPEDefect F_sc hℓ hγ_lf hM_mgf
    hr_uv K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib p_uv (fun _ ↦ 1) c_weib (fun α ↦ (hc_pos α).le) B_raw hB_nn hB_sub ψ_sc
    (fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.1 x v U)
    hψ_bdd
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.2 z U₁ U₂ hU)
    hweib_joint opeBasis cid_G wilsonC C_ball
    (fun a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ hball_ope a b K_ord x₀ z ρ hz1 hz2 hρ1 hρ2 hρ3)
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  refine ⟨base_rl, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, B_raw, θ_sign,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank, kroneckerBasisEmbed higherEmbed,
    .scalar, idx0, .pseudo, idx0, .stress, equivStress16, .curv, equivCurv256, toBasis,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, ?_, hrl.2.2.2.1, hrl.2.2.2.2.1, hγ_lf, hM_mgf, hr_uv,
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
    hrot_sc_mc, hward_G', h0mp, hst, hw_floor, ?_, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  · rw [hrl.2.1]; exact hZ_tr_lim
  · intro μ hμ S_mix hLat_mix sys hTimeRefl
    have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
      hν₀ base_rl hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
    have hLat_mix_rl : IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix := by
      rwa [hrl.1] at hLat_mix
    obtain ⟨hPoly_ne, hLoop_ne, hgram_raw, hLoc_noether_exc⟩ :=
      hSpec_gram μ hμ S_mix hLat_mix_rl sys hTimeRefl
    refine ⟨hPoly_ne, hLoop_ne, ?_, hLoc_noether_exc⟩
    refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L _ _ fun D ↦ ?_
    obtain ⟨f₀, g₀, hdw, hdp⟩ := hgram_raw D
    exact ⟨f₀, g₀, fun i ↦ hvac_orth _ f₀, hdw, hdp⟩

/-- **`IC-W1c2` (`clayComplete4D_of_simplyConnected_unifiedMinimal` — Master Simply-Connected
    Unified Route):**
    Delivers `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`,
    `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point `HasTubePolyBound 1`, and `MCTA4a`
    CFT / trace-anomaly exclusions from `Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp`. -/
theorem clayComplete4D_of_simplyConnected_unifiedMinimal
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
    (hmin : Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp L F_sc ℓ_conf) :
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
  spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      specSO4Reduced_of_unifiedMinimal (d_F := d_F) F_sc L F_faith hplaq hℓ M₁ β_cross δβ_G
        β_sc K ν₀ hK_top hν₀ hC₀ S hlaws ho4 hreal
        (hmin (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`IC-W1d` (`sun_clayComplete4D_of_unifiedMinimal` — Concrete `SU(n)` Route, `2 ≤ n`):**
    Specializes `clayComplete4D_of_simplyConnected_unifiedMinimal` directly to `SUNGroup n` across
    all `2 ≤ n`, discharging `SimplyConnectedSpace`, `F_sc`, `hplaq`, and `hcR` unconditionally. -/
theorem sun_clayComplete4D_of_unifiedMinimal
    (n : ℕ) (hn : 2 ≤ n)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier n hn) ≤ β_sc₀)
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
    (hmin : Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp
      (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) ℓ_conf) :
    let L_n := sunIsCompactConnectedSimpleLieGroup n hn
    Nonempty (GroundedYangMills4D (SUNGroup n) L_n) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier (SUNGroup n) d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D (SUNGroup n) F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D (SUNGroup n) L_n,
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) :=
  clayComplete4D_of_simplyConnected_unifiedMinimal (sunIsCompactConnectedSimpleLieGroup n hn)
    (sunFaithfulGaugeCarrier n hn) rfl rfl hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span hmin

/-- **`IC-W1e` (`su3_clayComplete4D_of_unifiedMinimal` — Concrete QCD `SU(3)` Specialization):**
    Specializes `sun_clayComplete4D_of_unifiedMinimal` at `n = 3` (`SU3Group`). -/
theorem su3_clayComplete4D_of_unifiedMinimal
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁))
    (hmin : Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf) :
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
  sun_clayComplete4D_of_unifiedMinimal 3 (by decide) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span hmin

end JointLayer3BWeld

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
