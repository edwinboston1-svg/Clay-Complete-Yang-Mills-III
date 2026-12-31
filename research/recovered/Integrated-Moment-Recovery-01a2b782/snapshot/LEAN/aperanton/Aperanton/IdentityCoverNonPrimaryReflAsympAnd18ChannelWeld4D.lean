/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Non-Primary Asymptotic Reflection Discharge, `O(a^2)` Symmetric Shift Commutator, Loop-Wired
  `.curvQuad` Covariant-Derivative Reduction, and `Layer3BIdentityCoverSpecSO4ReducedHyp` Weld
  (`Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D`, `ICNR1`–`ICNR4`)

Staked in `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C–9G, 9Y.8, 9AS, 9AV, 9BL, 9BP, and 9BT.

## What this file proves

- **`ICNR1` (`icnrReflStep0` .. `curvQuadRaw_all256_cellRefl0_and_loopCombo`):**
  Proves the exhaustive `256`-tag finite-torus `cellRefl0` reflection decomposition of
  `latticeCurvQuadRaw R i j k l` (`0` remainder on degenerate and all 4 electric-electric
  orientations, `1`-step time-shift difference on magnetic-magnetic quadruples, and
  `±icnrCurvQuadCovDerivRem` on all 4 electric-magnetic orientations), realizes both
  `latticeCurvQuadRaw` and `icnrCurvQuadCovDerivRem` as explicit active `8`-step and `10`-step
  `closedLoopPolyCombo` observables (`figEightHead`/`figEightMix` and
  `emCovDerivHead`/`emCovDerivMix`) with injective disjoint loop heads, and proves exact `+1`
  involution invariance of `icnrCurvQuadCovDerivRem` at shift `0`.
- **`ICNR2` (`centredShiftScale_cellRefl0_of_shift_add_rem`, `siteSymSecondDiff`,
  `schwartz_symSecondDiff_and_schwinger_o_a_sq`,
  `hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp`):**
  Establishes exact `centredShiftScale` reflection-remainder linearity, proves the `O(a^2)`
  symmetric `1`-lattice-unit second-difference Schwinger theorem (`(a_lat m)⁻¹ * ‖...‖ →
    0`),
  and proves `n`-point asymptotic `cellRefl0SymPartner` Schwinger convergence `hrefl_sc_asymp`
  from `M_shell` alone via unreflected local shift-differences and `o(1)` damped loop channels
  (never placing `cellRefl0` inside off-diagonal correlators).
- **`ICNR3` (`IsReflWiredRenormPackage4D`,
  `hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell`,
  `Layer3BIdentityCoverNonPrimaryReflReducedHyp`, `specSO4Reduced_of_nonPrimaryReflReduced`,
  `unifiedClusterFree_of_nonPrimaryReflClusterFree`,
  `clayComplete4D_of_simplyConnected_nonPrimaryReflReduced`):**
  Formalizes `§9AV` line 2198 end-to-end, discharging `hrefl_sc_asymp` across all
  `FullChannelIdx4D` tuples (`AllPrimary18Tuple4D` and `¬ AllPrimary18Tuple4D`) from
  `IsReflWiredRenormPackage4D` + `hintr_mgf`, retiring `hrefl_non18` from both `IC-C5` and `J2`.
- **`ICNR4` (`reflPlaqWordAt0`, `reflClosedLoopPolyAt0`, `canonicalReflWiredPUV`,
  `canonicalReflWiredTower4D`, `canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero`):**
  Constructs an explicit renormalization tower inhabiting `IsReflWiredRenormPackage4D`,
  `HasPolyBoundedRenormMultipliers4D`, `hp_loop_le` (`c_p_uv = 1`), and `p_uv (.scalar0pp) = 4`,
  together with a concrete `SUNGroup n` (`2 ≤ n`) / `SU3Group` configuration where the Weyl
  reflection-pair difference `.curvQuad 0 1 2 3 - .curvQuad 0 2 3 1` is non-zero (`raw = 8 ≠ 0`),
  certifying zero mutual exclusion with `hw_floor`.

## What this file does not prove

- `(UNB)` (`swapDefect4D ≤ 1 / 80` along the faithful two-loop schedule) is not proved.
- `hoffB`, `hseq`, and `hmgf` (Layer-2A UV polymer / MGF inputs) are not proved.
- Consistent with `§9AV` (`5cd73c068e`), this module never invokes exact raw single-site
  shift-reflection across electric-magnetic `.curvQuad` tags; instead it discharges asymptotic
  `hrefl_sc_asymp` through loop-wired `p_uv = p_curv + 1` covariant-derivative channels.
- Remaining dynamical Layer-3B inputs in `Layer3BIdentityCoverNonPrimaryReflReducedHyp`
  (intrinsic `(2 * R_m + 1)`-collar Weibull MGF `hintr_mgf`, `SO(4)` continuum restoration
  `hrot_sc_mc`, `m_ord ≥ 1` local SD Ward vanishing, `0^{-+}`/`2^{++}`/Weyl reflection-pair
  floors, single-channel poly/loop nonvanishing, Gram dominance, excited `1 ≤ r ∧ 1 ≤ s`
  Noether normalization, and `0`-spectator ball OPE) remain explicit hypotheses.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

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

noncomputable section

/-! ## Section 1 (`ICNR1`): Exhaustive `256`-Tag `.curvQuad` Reflection, Closed-Loop
    Realizations, and Exact `+1` Involution Parity -/

section CurvQuadAll256AndLoopRealizations

/-- Time-reflection involution on directed lattice steps: flips `Bool` orientation iff `μ = 0`. -/
def icnrReflStep0 (st : Fin 4 × Bool) : Fin 4 × Bool :=
  if st.1 = 0 then (0, !st.2) else st

/-- Directed 4-step oriented plaquette walk `+e_a, +e_b, -e_a, -e_b`. -/
def icnrPlaqSteps (a b : Fin 4) : List (Fin 4 × Bool) :=
  [(a, true), (b, true), (a, false), (b, false)]

/-- Directed 6-step closed lollipop walk `+e_0`, `(k, l)`-plaquette, `-e_0`. -/
def icnrLollipopSteps (k l : Fin 4) : List (Fin 4 × Bool) :=
  [(0, true), (k, true), (l, true), (k, false), (l, false), (0, false)]

/-- Parallel-transported `(k, l)` plaquette holonomy based at `x` along link `(x, 0)`. -/
def icnrParTransSpatialPlaq {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (k l : Fin 4) : G :=
  U (x, 0) * orientedPlaqHolonomy4D U (shiftSite4D x 0) k l * (U (x, 0))⁻¹

/-- Gauge-invariant parallel-transported electric-magnetic curvature product at `x`. -/
def icnrCurvQuadParTrans {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  -(((R.ρ (orientedPlaqHolonomy4D U x 0 j) - R.ρ (orientedPlaqHolonomy4D U x j 0)) *
      (R.ρ (icnrParTransSpatialPlaq U x k l) -
        R.ρ (icnrParTransSpatialPlaq U x l k))).trace).re

/-- Exact covariant time-derivative remainder `ρ(x, U)` (`§9AV`) separating
    `(-1) * latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U)` from
    `latticeCurvQuadRaw R 0 j k l x U`. -/
def icnrCurvQuadCovDerivRem {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  icnrCurvQuadParTrans R j k l x U - latticeCurvQuadRaw R 0 j k l x U

/-- Exhaustive `256`-tag `cellRefl0` remainder for `latticeCurvQuadRaw R i j k l`:
    `0` on degenerate and all 4 electric-electric orientations, `±icnrCurvQuadCovDerivRem` on
    all 4 electric-magnetic orientations, and `1`-step forward time-shift difference on
    magnetic-magnetic quadruples. -/
def icnrCurvQuadAllReflRem {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (i j k l : Fin 4)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  if i = j ∨ k = l then 0
  else if i = 0 then
    if k = 0 ∨ l = 0 then 0 else icnrCurvQuadCovDerivRem R j k l x U
  else if j = 0 then
    if k = 0 ∨ l = 0 then 0 else -icnrCurvQuadCovDerivRem R i k l x U
  else if k = 0 then
    icnrCurvQuadCovDerivRem R l i j x U
  else if l = 0 then
    -icnrCurvQuadCovDerivRem R k i j x U
  else
    latticeCurvQuadRaw R i j k l (shiftSite4D x 0) U - latticeCurvQuadRaw R i j k l x U

/-- `8`-step figure-eight closed-loop head monomial for `latticeCurvQuadRaw R a b c d'`. -/
def figEightHead (a b c d' : Fin 4) : ClosedLoopPoly4D :=
  [(0, icnrPlaqSteps a b ++ icnrPlaqSteps d' c, false)]

/-- `3`-item mixing list completing `figEightHead a b c d'` to `latticeCurvQuadRaw R a b c d'`. -/
def figEightMix (a b c d' : Fin 4) : List (ℝ × ClosedLoopPoly4D) :=
  [(-1, [(0, icnrPlaqSteps a b ++ icnrPlaqSteps c d', false)]),
   (-1, [(0, icnrPlaqSteps b a ++ icnrPlaqSteps d' c, false)]),
   (1, [(0, icnrPlaqSteps b a ++ icnrPlaqSteps c d', false)])]

/-- `10`-step electric-magnetic lollipop figure-eight head monomial for
    `icnrCurvQuadCovDerivRem R j k l`. -/
def emCovDerivHead (j k l : Fin 4) : ClosedLoopPoly4D :=
  [(0, icnrPlaqSteps 0 j ++ icnrLollipopSteps l k, false)]

/-- `7`-item mixing list completing `emCovDerivHead j k l` to
    `icnrCurvQuadCovDerivRem R j k l`. -/
def emCovDerivMix (j k l : Fin 4) : List (ℝ × ClosedLoopPoly4D) :=
  [(-1, [(0, icnrPlaqSteps 0 j ++ icnrLollipopSteps k l, false)]),
   (-1, [(0, icnrPlaqSteps j 0 ++ icnrLollipopSteps l k, false)]),
   (1, [(0, icnrPlaqSteps j 0 ++ icnrLollipopSteps k l, false)]),
   (1, [(0, icnrPlaqSteps 0 j ++ icnrPlaqSteps k l, false)]),
   (-1, [(0, icnrPlaqSteps 0 j ++ icnrPlaqSteps l k, false)]),
   (-1, [(0, icnrPlaqSteps j 0 ++ icnrPlaqSteps k l, false)]),
   (1, [(0, icnrPlaqSteps j 0 ++ icnrPlaqSteps l k, false)])]

private lemma icnrReflStep0_invol (st : Fin 4 × Bool) :
    icnrReflStep0 (icnrReflStep0 st) = st := by
  rcases st with ⟨μ, b⟩
  by_cases hμ : μ = 0
  · subst hμ; simp [icnrReflStep0]
  · simp [icnrReflStep0, hμ]

private lemma netLoopDisp4D_append_icnr (s₁ s₂ : List (Fin 4 × Bool)) :
    netLoopDisp4D (s₁ ++ s₂) = netLoopDisp4D s₁ + netLoopDisp4D s₂ := by
  induction s₁ with
  | nil => simp [netLoopDisp4D]
  | cons st rest ih =>
      simp only [List.cons_append, netLoopDisp4D, ih, add_assoc]

private lemma pathHolonomy4D_append_icnr {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (s₁ s₂ : List (Fin 4 × Bool)) :
    pathHolonomy4D U y (s₁ ++ s₂) =
      pathHolonomy4D U y s₁ * pathHolonomy4D U (walkEndSite4D y s₁) s₂ := by
  induction s₁ generalizing y with
  | nil => simp [pathHolonomy4D, walkEndSite4D]
  | cons st rest ih =>
      simp only [List.cons_append, pathHolonomy4D, walkEndSite4D]
      rw [ih (stepSite4D y st), mul_assoc]

private lemma netLoopDisp4D_icnrPlaqSteps (a b : Fin 4) :
    netLoopDisp4D (icnrPlaqSteps a b) = 0 := by
  funext μ
  simp only [icnrPlaqSteps, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply]
  ring

private lemma netLoopDisp4D_icnrLollipopSteps (k l : Fin 4) :
    netLoopDisp4D (icnrLollipopSteps k l) = 0 := by
  funext μ
  simp only [icnrLollipopSteps, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply]
  ring

private lemma pathHolonomy4D_icnrPlaqSteps {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (a b : Fin 4) :
    pathHolonomy4D U y (icnrPlaqSteps a b) = orientedPlaqHolonomy4D U y a b := by
  simp only [icnrPlaqSteps, pathHolonomy4D, stepLinkElem4D, stepSite4D, ↓reduceIte,
    Bool.false_eq_true, mul_one]
  have hs1 : y + Pi.single a 1 = shiftSite4D y a :=
    (shiftSite4D_eq_add_single y a).symm
  have hs2 : y + Pi.single a 1 + Pi.single b 1 - Pi.single a 1 = shiftSite4D y b := by
    rw [shiftSite4D_eq_add_single]
    abel
  have hs3 : shiftSite4D y b - Pi.single b 1 = y := by
    rw [shiftSite4D_eq_add_single, add_sub_cancel_right]
  rw [hs2, hs3, hs1]
  unfold orientedPlaqHolonomy4D
  group

private lemma pathHolonomy4D_icnrLollipopSteps {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (k l : Fin 4) :
    pathHolonomy4D U y (icnrLollipopSteps k l) = icnrParTransSpatialPlaq U y k l := by
  have hsplit : icnrLollipopSteps k l =
      [(0, true)] ++ (icnrPlaqSteps k l ++ [(0, false)]) := rfl
  rw [hsplit, pathHolonomy4D_append_icnr, pathHolonomy4D_append_icnr]
  have hy1 : walkEndSite4D y [(0, true)] = shiftSite4D y 0 := by
    simp [walkEndSite4D, stepSite4D, shiftSite4D_eq_add_single]
  have hy2 : walkEndSite4D (shiftSite4D y 0) (icnrPlaqSteps k l) = shiftSite4D y 0 := by
    rw [walkEndSite4D_eq_add_disp, netLoopDisp4D_icnrPlaqSteps]
    have hz : idxSite N 0 = 0 := funext fun _ ↦ by simp [idxSite]
    rw [hz, add_zero]
  rw [hy1, hy2, pathHolonomy4D_icnrPlaqSteps]
  have h0_fwd : pathHolonomy4D U y [(0, true)] = U (y, 0) := by
    simp [pathHolonomy4D, stepLinkElem4D]
  have h0_bwd : pathHolonomy4D U (shiftSite4D y 0) [(0, false)] = (U (y, 0))⁻¹ := by
    simp only [pathHolonomy4D, stepLinkElem4D, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [shiftSite4D_eq_add_single, add_sub_cancel_right]
  rw [h0_fwd, h0_bwd]
  unfold icnrParTransSpatialPlaq
  group

private lemma closedLoopMonomial_twoLoops_re_icnr
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (s₁ s₂ : List (Fin 4 × Bool))
    (hs₁ : netLoopDisp4D s₁ = 0) (hs₂ : netLoopDisp4D s₂ = 0)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial R [(0, s₁ ++ s₂, false)] x U =
      (((R.ρ (pathHolonomy4D U x s₁) * R.ρ (pathHolonomy4D U x s₂)).trace)).re := by
  have hdisp : netLoopDisp4D (s₁ ++ s₂) = 0 := by
    rw [netLoopDisp4D_append_icnr, hs₁, hs₂, add_zero]
  have hz : idxSite N 0 = 0 := funext fun _ ↦ by simp [idxSite]
  have hend : walkEndSite4D x s₁ = x := by
    rw [walkEndSite4D_eq_add_disp, hs₁, hz, add_zero]
  simp only [closedLoopMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, closedLoopTraceObs, hdisp, ↓reduceIte, Bool.false_eq_true, hz, add_zero]
  rw [pathHolonomy4D_append_icnr, hend]
  unfold ContUnitaryRep.char
  rw [R.ρ_mul]

private lemma loopPolyRadius_single_zero_icnr (steps : List (Fin 4 × Bool)) :
    loopPolyRadius [(0, steps, false)] = steps.length + 1 := by
  unfold loopPolyRadius
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Pi.zero_apply,
    Int.natAbs_zero, Finset.sum_const_zero, zero_add]
  omega

private lemma orientedPlaqHolonomy4D_refl_em_icnr
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {j k l : Fin 4}
    (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) 0 j =
      (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x j 0 * U (x, 0) ∧
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) j 0 =
      (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x 0 j * U (x, 0) ∧
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) k l =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) k l ∧
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) l k =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) l k := by
  have hx0 : Function.update (cellRefl0 x) 0 (-(cellRefl0 x 0) - 1) = x :=
    cellRefl0_involutive x
  have hs0 : reflSite0 (cellRefl0 x) = shiftSite4D x 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hs1 : reflSite0 (shiftSite4D (cellRefl0 x) 0) = x := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hsj : Function.update (shiftSite4D (cellRefl0 x) j) 0
      (-(shiftSite4D (cellRefl0 x) j 0) - 1) = shiftSite4D x j := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, Function.update_of_ne hj.symm, Function.update_self, cellRefl0]
      ring
    · by_cases hνj : ν = j
      · subst hνj; simp [shiftSite4D, hj, cellRefl0]
      · simp [shiftSite4D, hν, hνj, cellRefl0]
  have hsp : ∀ {a : Fin 4}, a ≠ 0 →
      reflSite0 (shiftSite4D (cellRefl0 x) a) = shiftSite4D (shiftSite4D x 0) a := by
    intro a ha
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, Function.update_of_ne ha.symm, Function.update_self,
        cellRefl0]
      ring
    · by_cases hνa : ν = a
      · subst hνa; simp [reflSite0, shiftSite4D, hν, cellRefl0]
      · simp [reflSite0, shiftSite4D, hν, hνa, cellRefl0]
  have h0j : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) 0 j =
      (U (x, 0))⁻¹ * (orientedPlaqHolonomy4D U x 0 j)⁻¹ * U (x, 0) := by
    unfold orientedPlaqHolonomy4D reflLinkConfig0
    simp only [reflLinkPerm0_apply, hj, ↓reduceIte, hx0, hs1, hsj, hs0]
    group
  have hkl : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) k l =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) k l := by
    unfold orientedPlaqHolonomy4D reflLinkConfig0
    simp only [reflLinkPerm0_apply, hk, hl, ↓reduceIte, hs0, hsp hk, hsp hl]
  have hlk : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) l k =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) l k := by
    unfold orientedPlaqHolonomy4D reflLinkConfig0
    simp only [reflLinkPerm0_apply, hl, hk, ↓reduceIte, hs0, hsp hl, hsp hk]
  refine ⟨?_, ?_, hkl, hlk⟩
  · rw [h0j, ← orientedPlaqHolonomy4D_swap_inv U x 0 j]
  · rw [orientedPlaqHolonomy4D_swap_inv, h0j]; group

private lemma curvQuadRaw_em_canonical_cellRefl0_icnr
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {j k l : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (x : Site4D N) (U : Link4D N → G) :
    (-1 : ℝ) * latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U) =
      icnrCurvQuadParTrans R j k l x U := by
  obtain ⟨h0j, hj0, hkl, hlk⟩ := orientedPlaqHolonomy4D_refl_em_icnr U x hj hk hl
  unfold latticeCurvQuadRaw icnrCurvQuadParTrans icnrParTransSpatialPlaq
  rw [h0j, hj0, hkl, hlk]
  set g := R.ρ (U (x, 0))
  set gi := R.ρ (U (x, 0))⁻¹
  have hg_gi : g * gi = 1 := by
    dsimp only [g, gi]; rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  have hconj1 : ∀ u : G, R.ρ ((U (x, 0))⁻¹ * u * U (x, 0)) = gi * R.ρ u * g := fun u ↦ by
    rw [R.ρ_mul, R.ρ_mul]
  have hconj2 : ∀ u : G, R.ρ (U (x, 0) * u * (U (x, 0))⁻¹) = g * R.ρ u * gi := fun u ↦ by
    rw [R.ρ_mul, R.ρ_mul]
  rw [hconj1, hconj1, hconj2, hconj2]
  set E1 := R.ρ (orientedPlaqHolonomy4D U x 0 j)
  set E2 := R.ρ (orientedPlaqHolonomy4D U x j 0)
  set S1 := R.ρ (orientedPlaqHolonomy4D U (shiftSite4D x 0) k l)
  set S2 := R.ρ (orientedPlaqHolonomy4D U (shiftSite4D x 0) l k)
  have hmat : (gi * E2 * g - gi * E1 * g) * (S1 - S2) =
      -(gi * ((E1 - E2) * (g * S1 * gi - g * S2 * gi) * g)) := by
    have hsub : gi * E2 * g - gi * E1 * g = -(gi * (E1 - E2) * g) := by noncomm_ring
    rw [hsub, neg_mul]
    congr 1
    calc (gi * (E1 - E2) * g) * (S1 - S2)
        = (gi * (E1 - E2) * g * S1 - gi * (E1 - E2) * g * S2) * (gi * g) := by
            rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one, Matrix.mul_one]
            noncomm_ring
      _ = gi * ((E1 - E2) * (g * S1 * gi - g * S2 * gi) * g) := by noncomm_ring
  have htr : ((gi * E2 * g - gi * E1 * g) * (S1 - S2)).trace =
      -(((E1 - E2) * (g * S1 * gi - g * S2 * gi)).trace) := by
    rw [hmat, Matrix.trace_neg, Matrix.trace_mul_comm gi, Matrix.mul_assoc, hg_gi,
      Matrix.mul_one]
  rw [htr, Complex.neg_re]
  ring

/-- **`ICNR1` (`curvQuadRaw_all256_cellRefl0_and_loopCombo` — zero open hypotheses):**
    1. Exhaustive `256`-tag finite-torus `cellRefl0` reflection decomposition of
       `latticeCurvQuadRaw R i j k l` with remainder `icnrCurvQuadAllReflRem R i j k l`;
    2. Exact active `8`-step `closedLoopPolyCombo` realization of `latticeCurvQuadRaw`, with
       injective head `figEightHead` and mixing radii `≤ 10`;
    3. Exact active `10`-step `closedLoopPolyCombo` realization of `icnrCurvQuadCovDerivRem`,
       with injective head `emCovDerivHead`, disjointness from `figEightHead`, and mixing
       radii `≤ 12`;
    4. Exact `+1` involution invariance of `icnrCurvQuadCovDerivRem R j k l` (`j, k, l ≠ 0`)
       under `(cellRefl0 x, reflLinkConfig0 U)` at shift `0`. -/
theorem curvQuadRaw_all256_cellRefl0_and_loopCombo
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) :
    (∀ (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G),
      tagThetaSign4D (.curvQuad i j k l) *
          latticeCurvQuadRaw R i j k l (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw R i j k l x U + icnrCurvQuadAllReflRem R i j k l x U) ∧
    (∀ a b c d' : Fin 4,
      IsActiveClosedLoopPoly4D (figEightHead a b c d') ∧
      (figEightHead a b c d').length = 1 ∧
      loopPolyRadius (figEightHead a b c d') ≤ 10 ∧
      (∀ q ∈ figEightMix a b c d',
        IsActiveClosedLoopPoly4D q.2 ∧ loopPolyRadius q.2 ≤ 10) ∧
      ∀ (x : Site4D N) (U : Link4D N → G),
        closedLoopPolyCombo R (figEightHead a b c d') (figEightMix a b c d') x U =
          latticeCurvQuadRaw R a b c d' x U) ∧
    Function.Injective
      (fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦ figEightHead t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    (∀ j k l : Fin 4,
      IsActiveClosedLoopPoly4D (emCovDerivHead j k l) ∧
      (emCovDerivHead j k l).length = 1 ∧
      loopPolyRadius (emCovDerivHead j k l) ≤ 12 ∧
      (∀ q ∈ emCovDerivMix j k l,
        IsActiveClosedLoopPoly4D q.2 ∧ loopPolyRadius q.2 ≤ 12) ∧
      ∀ (x : Site4D N) (U : Link4D N → G),
        closedLoopPolyCombo R (emCovDerivHead j k l) (emCovDerivMix j k l) x U =
          icnrCurvQuadCovDerivRem R j k l x U) ∧
    Function.Injective
      (fun t : Fin 4 × Fin 4 × Fin 4 ↦ emCovDerivHead t.1 t.2.1 t.2.2) ∧
    (∀ (a b c d' j k l : Fin 4), figEightHead a b c d' ≠ emCovDerivHead j k l) ∧
    (∀ {j k l : Fin 4}, j ≠ 0 → k ≠ 0 → l ≠ 0 →
      ∀ (x : Site4D N) (U : Link4D N → G),
        icnrCurvQuadCovDerivRem R j k l (cellRefl0 x) (reflLinkConfig0 U) =
          icnrCurvQuadCovDerivRem R j k l x U) := by
  have hdeg : ∀ (i j k l : Fin 4) (y : Site4D N) (W : Link4D N → G),
      i = j ∨ k = l → latticeCurvQuadRaw R i j k l y W = 0 := by
    intro i j k l y W h
    unfold latticeCurvQuadRaw
    rcases h with rfl | rfl <;> simp
  have hsymm := fun (a b c d' : Fin 4) (y : Site4D N) (W : Link4D N → G) ↦
    latticeCurvQuadRaw_gauge_inv_and_symm R a b c d' y (fun _ ↦ 1) W
  have heem := fun (y : Site4D N) (W : Link4D N → G) ↦
    latticeCurvQuadRaw_electric_and_magnetic_cellRefl0 R y W
  have hall256 : ∀ (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G),
      tagThetaSign4D (.curvQuad i j k l) *
          latticeCurvQuadRaw R i j k l (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw R i j k l x U + icnrCurvQuadAllReflRem R i j k l x U := by
    intro i j k l x U
    unfold icnrCurvQuadAllReflRem
    by_cases hdeg_ij : i = j ∨ k = l
    · simp only [hdeg_ij, ↓reduceIte, hdeg i j k l _ _ hdeg_ij, mul_zero, add_zero]
    · simp only [hdeg_ij, ↓reduceIte]
      have hij : i ≠ j := fun h ↦ hdeg_ij (Or.inl h)
      have hkl : k ≠ l := fun h ↦ hdeg_ij (Or.inr h)
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := hij.symm
        simp only [↓reduceIte]
        by_cases hkl0 : k = 0 ∨ l = 0
        · simp only [hkl0, ↓reduceIte, add_zero]
          rcases hkl0 with rfl | rfl
          · have hl0 : l ≠ 0 := hkl.symm
            have hθ : tagThetaSign4D (.curvQuad 0 j 0 l) = 1 := by simp [tagThetaSign4D, hj0, hl0]
            rw [hθ, one_mul, (heem x U).1 hj0 hl0]
          · have hk0 : k ≠ 0 := hkl
            have hθ : tagThetaSign4D (.curvQuad 0 j k 0) = 1 := by simp [tagThetaSign4D, hj0, hk0]
            rw [hθ, one_mul, (hsymm 0 j 0 k _ _).2.2.1, (hsymm 0 j 0 k x U).2.2.1,
              (heem x U).1 hj0 hk0]
        · simp only [hkl0, ↓reduceIte]
          have hk0 : k ≠ 0 := fun h ↦ hkl0 (Or.inl h)
          have hl0 : l ≠ 0 := fun h ↦ hkl0 (Or.inr h)
          have hθ : tagThetaSign4D (.curvQuad 0 j k l) = -1 := by
            simp [tagThetaSign4D, hj0, hk0, hl0]
          rw [hθ, curvQuadRaw_em_canonical_cellRefl0_icnr R hj0 hk0 hl0 x U]
          unfold icnrCurvQuadCovDerivRem; ring
      · simp only [hi0, ↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte]
          by_cases hkl0 : k = 0 ∨ l = 0
          · simp only [hkl0, ↓reduceIte, add_zero]
            rcases hkl0 with rfl | rfl
            · have hl0 : l ≠ 0 := hkl.symm
              have hθ : tagThetaSign4D (.curvQuad i 0 0 l) = 1 := by
                simp [tagThetaSign4D, hi0, hl0]
              rw [hθ, one_mul, (hsymm 0 i 0 l _ _).2.1, (hsymm 0 i 0 l x U).2.1,
                (heem x U).1 hi0 hl0]
            · have hk0 : k ≠ 0 := hkl
              have hθ : tagThetaSign4D (.curvQuad i 0 k 0) = 1 := by
                simp [tagThetaSign4D, hi0, hk0]
              rw [hθ, one_mul, (hsymm 0 i k 0 _ _).2.1, (hsymm 0 i 0 k _ _).2.2.1,
                (hsymm 0 i k 0 x U).2.1, (hsymm 0 i 0 k x U).2.2.1, (heem x U).1 hi0 hk0]
          · simp only [hkl0, ↓reduceIte]
            have hk0 : k ≠ 0 := fun h ↦ hkl0 (Or.inl h)
            have hl0 : l ≠ 0 := fun h ↦ hkl0 (Or.inr h)
            have hθ : tagThetaSign4D (.curvQuad i 0 k l) = -1 := by
              simp [tagThetaSign4D, hi0, hk0, hl0]
            have hem := curvQuadRaw_em_canonical_cellRefl0_icnr R hi0 hk0 hl0 x U
            rw [hθ, (hsymm 0 i k l _ _).2.1, (hsymm 0 i k l x U).2.1]
            unfold icnrCurvQuadCovDerivRem
            linarith
        · simp only [hj0, ↓reduceIte]
          by_cases hk0 : k = 0
          · subst hk0
            have hl0 : l ≠ 0 := hkl.symm
            simp only [↓reduceIte]
            have hθ : tagThetaSign4D (.curvQuad i j 0 l) = -1 := by
              simp [tagThetaSign4D, hi0, hj0, hl0]
            have hem := curvQuadRaw_em_canonical_cellRefl0_icnr R hl0 hi0 hj0 x U
            rw [hθ, (hsymm 0 l i j _ _).2.2.2, (hsymm 0 l i j x U).2.2.2]
            unfold icnrCurvQuadCovDerivRem
            linarith
          · simp only [hk0, ↓reduceIte]
            by_cases hl0 : l = 0
            · subst hl0
              simp only [↓reduceIte]
              have hθ : tagThetaSign4D (.curvQuad i j k 0) = -1 := by
                simp [tagThetaSign4D, hi0, hj0, hk0]
              have hem := curvQuadRaw_em_canonical_cellRefl0_icnr R hk0 hi0 hj0 x U
              rw [hθ, (hsymm k 0 i j _ _).2.2.2, (hsymm 0 k i j _ _).2.1,
                (hsymm k 0 i j x U).2.2.2, (hsymm 0 k i j x U).2.1]
              unfold icnrCurvQuadCovDerivRem
              linarith
            · simp only [hl0, ↓reduceIte]
              have hθ : tagThetaSign4D (.curvQuad i j k l) = 1 := by
                simp [tagThetaSign4D, hi0, hj0, hk0, hl0]
              rw [hθ, one_mul, (heem x U).2 hi0 hj0 hk0 hl0]
              ring
  have hact_pp : ∀ a b c d' : Fin 4,
      IsActiveClosedLoopPoly4D [(0, icnrPlaqSteps a b ++ icnrPlaqSteps c d', false)] ∧
      loopPolyRadius [(0, icnrPlaqSteps a b ++ icnrPlaqSteps c d', false)] ≤ 10 := by
    intro a b c d'
    refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩
    · intro item hmem
      rcases List.mem_singleton.mp hmem with rfl
      refine ⟨?_, by simp [icnrPlaqSteps]⟩
      rw [netLoopDisp4D_append_icnr, netLoopDisp4D_icnrPlaqSteps,
        netLoopDisp4D_icnrPlaqSteps, add_zero]
    · rw [loopPolyRadius_single_zero_icnr]
      simp [icnrPlaqSteps]
  have hact_pl : ∀ j k l : Fin 4,
      IsActiveClosedLoopPoly4D [(0, icnrPlaqSteps j 0 ++ icnrLollipopSteps k l, false)] ∧
      IsActiveClosedLoopPoly4D [(0, icnrPlaqSteps 0 j ++ icnrLollipopSteps k l, false)] ∧
      loopPolyRadius [(0, icnrPlaqSteps j 0 ++ icnrLollipopSteps k l, false)] ≤ 12 ∧
      loopPolyRadius [(0, icnrPlaqSteps 0 j ++ icnrLollipopSteps k l, false)] ≤ 12 := by
    intro j k l
    refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, ⟨List.cons_ne_nil _ _, ?_⟩, ?_, ?_⟩
    · intro item hmem
      rcases List.mem_singleton.mp hmem with rfl
      refine ⟨?_, by simp [icnrPlaqSteps]⟩
      rw [netLoopDisp4D_append_icnr, netLoopDisp4D_icnrPlaqSteps,
        netLoopDisp4D_icnrLollipopSteps, add_zero]
    · intro item hmem
      rcases List.mem_singleton.mp hmem with rfl
      refine ⟨?_, by simp [icnrPlaqSteps]⟩
      rw [netLoopDisp4D_append_icnr, netLoopDisp4D_icnrPlaqSteps,
        netLoopDisp4D_icnrLollipopSteps, add_zero]
    · rw [loopPolyRadius_single_zero_icnr]
      simp [icnrPlaqSteps, icnrLollipopSteps]
    · rw [loopPolyRadius_single_zero_icnr]
      simp [icnrPlaqSteps, icnrLollipopSteps]
  refine ⟨hall256, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d'
    refine ⟨(hact_pp a b d' c).1, rfl, (hact_pp a b d' c).2, ?_, fun x U ↦ ?_⟩
    · intro q hq
      simp only [figEightMix, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hact_pp a b c d'
      · exact hact_pp b a d' c
      · exact hact_pp b a c d'
    · unfold closedLoopPolyCombo figEightHead figEightMix
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        closedLoopMonomial_twoLoops_re_icnr R _ _ (netLoopDisp4D_icnrPlaqSteps _ _)
          (netLoopDisp4D_icnrPlaqSteps _ _),
        pathHolonomy4D_icnrPlaqSteps]
      unfold latticeCurvQuadRaw
      set A1 := R.ρ (orientedPlaqHolonomy4D U x a b)
      set A2 := R.ρ (orientedPlaqHolonomy4D U x b a)
      set B1 := R.ρ (orientedPlaqHolonomy4D U x c d')
      set B2 := R.ρ (orientedPlaqHolonomy4D U x d' c)
      have hmat : -((A1 - A2) * (B1 - B2)) = A1 * B2 - A1 * B1 - A2 * B2 + A2 * B1 := by
        noncomm_ring
      have htr : (-(((A1 - A2) * (B1 - B2)).trace)).re =
          ((A1 * B2).trace).re + (-1 * ((A1 * B1).trace).re +
            (-1 * ((A2 * B2).trace).re + 1 * ((A2 * B1).trace).re)) := by
        rw [← Matrix.trace_neg, hmat]
        simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
        ring
      rw [← Complex.neg_re]
      exact htr.symm
  · rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ heq
    have h0 : a₁ = a₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with | [(_, s0 :: _, _)] => s0.1 | _ => 0) heq
    have h1 : b₁ = b₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: s1 :: _, _)] => s1.1 | _ => 0) heq
    have h4 : d₁ = d₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: _ :: _ :: _ :: s4 :: _, _)] => s4.1 | _ => 0) heq
    have h5 : c₁ = c₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: _ :: _ :: _ :: _ :: s5 :: _, _)] => s5.1 | _ => 0) heq
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h5 h4))
  · intro j k l
    refine ⟨(hact_pl j l k).2.1, rfl, (hact_pl j l k).2.2.2, ?_, fun x U ↦ ?_⟩
    · intro q hq
      simp only [emCovDerivMix, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(hact_pl j k l).2.1, (hact_pl j k l).2.2.2⟩
      · exact ⟨(hact_pl j l k).1, (hact_pl j l k).2.2.1⟩
      · exact ⟨(hact_pl j k l).1, (hact_pl j k l).2.2.1⟩
      · exact ⟨(hact_pp 0 j k l).1, (hact_pp 0 j k l).2.trans (by omega)⟩
      · exact ⟨(hact_pp 0 j l k).1, (hact_pp 0 j l k).2.trans (by omega)⟩
      · exact ⟨(hact_pp j 0 k l).1, (hact_pp j 0 k l).2.trans (by omega)⟩
      · exact ⟨(hact_pp j 0 l k).1, (hact_pp j 0 l k).2.trans (by omega)⟩
    · unfold closedLoopPolyCombo emCovDerivHead emCovDerivMix
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        closedLoopMonomial_twoLoops_re_icnr R _ _ (netLoopDisp4D_icnrPlaqSteps _ _)
          (netLoopDisp4D_icnrLollipopSteps _ _),
        closedLoopMonomial_twoLoops_re_icnr R _ _ (netLoopDisp4D_icnrPlaqSteps _ _)
          (netLoopDisp4D_icnrPlaqSteps _ _),
        pathHolonomy4D_icnrPlaqSteps, pathHolonomy4D_icnrLollipopSteps]
      unfold icnrCurvQuadCovDerivRem icnrCurvQuadParTrans latticeCurvQuadRaw
      set E1 := R.ρ (orientedPlaqHolonomy4D U x 0 j)
      set E2 := R.ρ (orientedPlaqHolonomy4D U x j 0)
      set L1 := R.ρ (icnrParTransSpatialPlaq U x k l)
      set L2 := R.ρ (icnrParTransSpatialPlaq U x l k)
      set P1 := R.ρ (orientedPlaqHolonomy4D U x k l)
      set P2 := R.ρ (orientedPlaqHolonomy4D U x l k)
      have hm1 : -((E1 - E2) * (L1 - L2)) = E1 * L2 - E1 * L1 - E2 * L2 + E2 * L1 := by
        noncomm_ring
      have hm2 : (E1 - E2) * (P1 - P2) = E1 * P1 - E1 * P2 - E2 * P1 + E2 * P2 := by
        noncomm_ring
      have htr1 : -(((E1 - E2) * (L1 - L2)).trace).re =
          ((E1 * L2).trace).re - ((E1 * L1).trace).re -
            ((E2 * L2).trace).re + ((E2 * L1).trace).re := by
        rw [← Complex.neg_re, ← Matrix.trace_neg, hm1]
        simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
      have htr2 : (((E1 - E2) * (P1 - P2)).trace).re =
          ((E1 * P1).trace).re - ((E1 * P2).trace).re -
            ((E2 * P1).trace).re + ((E2 * P2).trace).re := by
        rw [hm2]
        simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
      rw [htr1, htr2]
      ring
  · rintro ⟨j₁, k₁, l₁⟩ ⟨j₂, k₂, l₂⟩ heq
    have h1 : j₁ = j₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: s1 :: _, _)] => s1.1 | _ => 0) heq
    have h5 : l₁ = l₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: _ :: _ :: _ :: _ :: s5 :: _, _)] => s5.1 | _ => 0) heq
    have h6 : k₁ = k₂ :=
      congrArg (fun p : ClosedLoopPoly4D ↦ match p with
        | [(_, _ :: _ :: _ :: _ :: _ :: _ :: s6 :: _, _)] => s6.1 | _ => 0) heq
    exact Prod.ext h1 (Prod.ext h6 h5)
  · intro a b c d' j k l heq
    have hlen := congrArg (fun p : ClosedLoopPoly4D ↦ (p.map fun it ↦ it.2.1.length).sum) heq
    simp [figEightHead, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps] at hlen
  · intro j k l hj hk hl x U
    have h1 := curvQuadRaw_em_canonical_cellRefl0_icnr R hj hk hl x U
    have h2 := curvQuadRaw_em_canonical_cellRefl0_icnr R hj hk hl
      (cellRefl0 x) (reflLinkConfig0 U)
    rw [cellRefl0_involutive, reflLinkConfig0_involutive] at h2
    unfold icnrCurvQuadCovDerivRem
    linarith

end CurvQuadAll256AndLoopRealizations

/-! ## Section 2 (`ICNR2`): `centredShiftScale` Linearity, `O(a^2)` Symmetric Second-Difference,
    and Unreflected Shift-Difference + Damped-Loop Telescoping -/

section AsympReflAndSymSecondDiff

private lemma continuous_shiftConfig_icnr
    {N : Fin 4 → ℕ} {G : Type*} [TopologicalSpace G] [MeasurableSpace G] (w : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ (shiftConfig w U : Link4D N → G)) := by
  refine continuous_pi fun e ↦ ?_
  have heq : (fun U : Link4D N → G ↦ shiftConfig w U e) = fun U ↦ U (e.1 - w, e.2) :=
    funext fun U ↦ by
      have h1 := shiftConfig_apply w U (e.1 - w) e.2
      rwa [sub_add_cancel] at h1
  rw [heq]
  exact continuous_apply (e.1 - w, e.2)

/-- **`ICNR2a` (`centredShiftScale_cellRefl0_of_shift_add_rem`):**
    Lifts any raw `cellRefl0` reflection relation with an additive local remainder
    `θ * ψ (cellRefl0 x) (reflLinkConfig0 U) = ψ (x + v) U + ρ x U` directly to
    `centredShiftScale s A β N ψ` + `centredShiftScale s A β N ρ`, eliminating vacuum-mean
    drift across all `θ, A, β : ℝ` and all shifts `v : Site4D N`. -/
theorem centredShiftScale_cellRefl0_of_shift_add_rem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (A β θ : ℝ) (v : Site4D N)
    (ψ ρ : Site4D N → (Link4D N → G) → ℝ)
    (hψ_cont0 : Continuous (ψ 0))
    (hρ_cont0 : Continuous (ρ 0))
    (hψ_shift : ∀ (x w : Site4D N) (U : Link4D N → G), ψ (x + w) (shiftConfig w U) = ψ x U)
    (_hρ_shift : ∀ (x w : Site4D N) (U : Link4D N → G), ρ (x + w) (shiftConfig w U) = ρ x U)
    (hrel : ∀ (x : Site4D N) (U : Link4D N → G),
      θ * ψ (cellRefl0 x) (reflLinkConfig0 U) = ψ (x + v) U + ρ x U)
    (x : Site4D N) (U : Link4D N → G) :
    θ * centredShiftScale s A β N ψ (cellRefl0 x) (reflLinkConfig0 U) =
      centredShiftScale s A β N ψ (x + v) U + centredShiftScale s A β N ρ x U := by
  have hψ_v_cont : Continuous (ψ v) := by
    have heq : ψ v = fun W : Link4D N → G ↦ ψ 0 (shiftConfig (-v) W) := funext fun W ↦ by
      have h1 := hψ_shift v (-v) W
      rw [add_neg_cancel] at h1
      exact h1.symm
    have hsh_cont : Continuous (fun W : Link4D N → G ↦ (shiftConfig (-v) W : Link4D N → G)) :=
      continuous_shiftConfig_icnr (-v)
    rw [heq]
    exact hψ_cont0.comp hsh_cont
  have hfn0 : (fun W : Link4D N → G ↦ θ * ψ (cellRefl0 0) (reflLinkConfig0 W)) =
      fun W ↦ ψ v W + ρ 0 W := funext fun W ↦ by
    have h0 := hrel 0 W
    rwa [zero_add] at h0
  have hexp := congrArg (ymExpect4D G s β N) hfn0
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (ψ (cellRefl0 0)),
    ymExpect4D_site_const (G := G) (N := N) s β ψ hψ_shift (cellRefl0 0),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hψ_v_cont hρ_cont0,
    ymExpect4D_site_const (G := G) (N := N) s β ψ hψ_shift v] at hexp
  change θ * fieldMean s β N ψ = fieldMean s β N ψ + fieldMean s β N ρ at hexp
  unfold centredShiftScale aff
  have hpt := hrel x U
  linear_combination A * hpt - A * hexp

/-- Weighted two-sided `1`-step lattice difference
    `c_plus * φ (x + v) U + c_minus * φ (x - v) U - (c_plus + c_minus) * φ x U`. -/
def siteSymSecondDiff {N : Fin 4 → ℕ} {G : Type*}
    (c_plus c_minus : ℝ) (v : Site4D N)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  c_plus * φ (x + v) U + c_minus * φ (x - v) U - (c_plus + c_minus) * φ x U

private lemma schwartz_lip_icnr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap E ℂ) (z h : E) :
    ‖F (z + h) - F z‖ ≤ SchwartzMap.seminorm ℂ 0 1 F * ‖h‖ := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ F (z + t • h))
        (fderiv ℝ (⇑F) (z + t • h) h) (Set.Icc 0 1) t := by
    intro t _
    have hf := ((F.smooth'.differentiable (by simp)) (z + t • h)).hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
      have hs0 := ((hasDerivAt_id t).smul_const h).const_add z
      rwa [one_smul] at hs0
    exact (hf.comp_hasDerivAt t hp).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (⇑F) (z + t • h) h‖ ≤ SchwartzMap.seminorm ℂ 0 1 F * ‖h‖ := by
    intro t _
    have hle := SchwartzMap.le_seminorm ℂ 0 1 F (z + t • h)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one]
    using hmv

private lemma cellIdx_add_intVec_icnr {a : ℝ} (ha : 0 < a) (n : ℕ) (x : SpacetimeN n)
    (w : Fin n → Fin 4 → ℤ) :
    cellIdx a n (x + a • (fun i μ ↦ (w i μ : ℝ))) =
      fun i μ ↦ cellIdx a n x i μ + w i μ := by
  funext i μ
  change ⌊(x i μ + a * (w i μ : ℝ)) / a⌋ = ⌊x i μ / a⌋ + w i μ
  rw [add_div, mul_div_cancel_left₀ _ ha.ne', Int.floor_add_intCast]

private lemma euclidNorm4_le_two_norm_icnr (u : Spacetime4) :
    euclidNorm4 u ≤ 2 * ‖u‖ := by
  unfold euclidNorm4
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  have h3 : |u 3| ≤ ‖u‖ := norm_le_pi_norm u 3
  have hsq : euclidNormSq4 u ≤ (2 * ‖u‖) ^ 2 := by
    rw [euclidNormSq4_eq]
    have s0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (u 2) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s3 : (u 3) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma ballN_subset_closedBall_icnr {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ballN n R ⊆ Metric.closedBall (0 : SpacetimeN n) R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun μ ↦ ?_
  have hi : euclidNormSq4 (x i) ≤ R ^ 2 := hx i
  have hμ : (x i μ) ^ 2 ≤ euclidNormSq4 (x i) := by
    rw [euclidNormSq4_eq]
    fin_cases μ
    · change (x i 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 1) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 2) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 3)]
    · change (x i 3) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2)]
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hμ.trans hi) hR)

private lemma euclidNorm4_neg_icnr (p : Spacetime4) :
    euclidNorm4 (-p) = euclidNorm4 p := by
  unfold euclidNorm4
  congr 1
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_add_le_icnr (p q : Spacetime4) :
    euclidNorm4 (p + q) ≤ euclidNorm4 p + euclidNorm4 q := by
  unfold euclidNorm4
  have a0 : 0 ≤ euclidNormSq4 p := by rw [euclidNormSq4_eq]; positivity
  have b0 : 0 ≤ euclidNormSq4 q := by rw [euclidNormSq4_eq]; positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤
      euclidNormSq4 p * euclidNormSq4 q := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 0 * q 3 - p 3 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1),
      sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hpq : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤
      Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q) := by
    have hrt : (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) ^ 2 =
        euclidNormSq4 p * euclidNormSq4 q := by
      rw [mul_pow, Real.sq_sqrt a0, Real.sq_sqrt b0]
    exact (abs_le_of_sq_le_sq' (hrt ▸ hcs) (by positivity)).2
  have hexp : (Real.sqrt (euclidNormSq4 p) + Real.sqrt (euclidNormSq4 q)) ^ 2 =
      euclidNormSq4 p + euclidNormSq4 q +
        2 * (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) := by
    nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0]
  have hsum : euclidNormSq4 (p + q) = euclidNormSq4 p + euclidNormSq4 q +
      2 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]; ring
  linarith

private lemma supp_shifted_in_shell_ball_icnr
    {n : ℕ} {F : OffDiagSchwartzSubmodule n} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hsep : ∀ x : SpacetimeN n, F.1 x ≠ 0 →
      (∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2) ∧
      ∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (x i - x j))
    {a : ℝ} (ha : 0 ≤ a) {u : SpacetimeN n}
    (ha_u_δ : a * (2 * ‖u‖) ≤ δ / 4) (ha_u_R : a * (2 * ‖u‖) ≤ R)
    {z : SpacetimeN n} (hne : F.1 (z - a • u) ≠ 0) :
    z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
  have hsp := hsep (z - a • u) hne
  have hdu : ∀ i : Fin n, euclidNorm4 ((a • u) i) ≤ a * (2 * ‖u‖) := fun i ↦ by
    have hni : ‖(a • u) i‖ ≤ a * ‖u‖ := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) ha
    linarith [euclidNorm4_le_two_norm_icnr ((a • u) i)]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hge_sep : δ ≤ euclidNorm4 ((z - a • u) i - (z - a • u) j) :=
      (Real.le_sqrt hδ.le (by rw [euclidNormSq4_eq]; positivity)).mpr (hsp.2 i j hij)
    have hdec : (z - a • u) i - (z - a • u) j =
        (z i - z j) + (-((a • u) i) + (a • u) j) := by
      ext μ; simp [sub_eq_add_neg]; ring
    have htri : euclidNorm4 ((z - a • u) i - (z - a • u) j) ≤
        euclidNorm4 (z i - z j) +
          (euclidNorm4 ((a • u) i) + euclidNorm4 ((a • u) j)) := by
      rw [hdec]
      have t1 := euclidNorm4_add_le_icnr (z i - z j) (-((a • u) i) + (a • u) j)
      have t2 := (euclidNorm4_add_le_icnr (-((a • u) i)) ((a • u) j)).trans_eq
        (by rw [euclidNorm4_neg_icnr])
      linarith
    have hge2 : δ / 2 ≤ euclidNorm4 (z i - z j) := by
      linarith [hge_sep, htri, hdu i, hdu j, ha_u_δ]
    have hnn : 0 ≤ euclidNormSq4 (z i - z j) := by rw [euclidNormSq4_eq]; positivity
    have hsq := pow_le_pow_left₀ (by positivity) hge2 2
    unfold euclidNorm4 at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  · have hle_r : euclidNorm4 ((z - a • u) i) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨hR.le, hsp.1 i⟩
    have htri : euclidNorm4 (z i) ≤
        euclidNorm4 ((z - a • u) i) + euclidNorm4 ((a • u) i) := by
      have hpq : z i = (z - a • u) i + (a • u) i := by ext μ; simp
      rw [hpq]
      exact euclidNorm4_add_le_icnr _ _
    have hle2 : euclidNorm4 (z i) ≤ 2 * R := by linarith [htri, hle_r, hdu i, ha_u_R]
    have hnn : 0 ≤ euclidNormSq4 (z i) := by rw [euclidNormSq4_eq]; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
    rwa [Real.sq_sqrt hnn] at hsq

private lemma integrable_schwartz_mul_mixedSiteCorr_icnr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (n : ℕ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (g : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦
      g x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume := by
  have hml : AEStronglyMeasurable (fun x : SpacetimeN n ↦
      ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp
      (measurable_latticeMixedSiteCorr s β N a n φs)).aestronglyMeasurable
  exact (g.integrable.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs) hml
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s β N a n φs x)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma shifted_mixedSchwinger_eq_integral_icnr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (n : ℕ)
    (φs : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (ws : Fin n → Fin 4 → ℤ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) F =
      ∫ z : SpacetimeN n,
        F (z - a • (fun i μ ↦ (ws i μ : ℝ))) *
          ((latticeMixedSiteCorr s β (cube4 M) a n φs z : ℝ) : ℂ) := by
  let wVec : SpacetimeN n := fun i μ ↦ (ws i μ : ℝ)
  have hcorr : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) y =
      latticeMixedSiteCorr s β (cube4 M) a n φs (y + a • wVec) := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    congr 1; funext U
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [cellIdx_add_intVec_icnr ha n y ws]
    have hidx : idxSite (cube4 M) (fun μ ↦ cellIdx a n y i μ + ws i μ) =
        idxSite (cube4 M) (cellIdx a n y i) + idxSite (cube4 M) (ws i) := by
      funext μ; simp [idxSite]
    dsimp only
    rw [hidx]
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hpt : (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) y : ℝ) : ℂ)) =
      fun y ↦ F y * ((latticeMixedSiteCorr s β (cube4 M) a n φs (y + a • wVec) : ℝ) : ℂ)
        :=
    funext fun y ↦ by rw [hcorr y]
  rw [hpt]
  have hcov := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun z : SpacetimeN n ↦ F (z - a • wVec) *
      ((latticeMixedSiteCorr s β (cube4 M) a n φs z : ℝ) : ℂ)) (a • wVec)
  rw [← hcov]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [add_sub_cancel_right])

/-- **`ICNR2b` (`schwartz_symSecondDiff_and_schwinger_o_a_sq`):**
    Under symmetric weights `c_plus = c_minus`:
    1. For every `F : SchwartzMap E ℂ`, `z, u : E`, and `0 ≤ a`, the symmetric second
       difference satisfies the quadratic `O(a^2)` bound
       `‖(c_plus : ℂ) • F (z + a • u) + (c_minus : ℂ) • F (z - a • u) -
         ((c_plus + c_minus : ℝ) : ℂ) • F z‖ ≤
         (|c_plus| * SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2`;
    2. Inserting `siteSymSecondDiff c_plus c_minus` in slot `i₀` of `latticeMixedSchwinger`
       under `M_shell` is `o(a_lat m)`, i.e. `(a_lat m)⁻¹ * ‖latticeMixedSchwinger ...‖ →
         0`. -/
theorem schwartz_symSecondDiff_and_schwinger_o_a_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (c_plus c_minus : ℝ) (hc_symm : c_plus = c_minus) :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : SchwartzMap E ℂ) (z u : E) {a : ℝ}, 0 ≤ a →
      ‖(c_plus : ℂ) • F (z + a • u) + (c_minus : ℂ) • F (z - a • u) -
          ((c_plus + c_minus : ℝ) : ℂ) • F z‖ ≤
        (|c_plus| * SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (i₀ : Fin n) (v_dir : Fin 4 → ℤ)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        (a_lat m)⁻¹ *
          ‖latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update (fun i ↦ φ (αs i) m) i₀
              (siteSymSecondDiff c_plus c_minus
                (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) F_s.1‖)
        atTop (𝓝 0)) := by
  have hquad : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : SchwartzMap E ℂ) (z u : E) {a : ℝ}, 0 ≤ a →
      ‖(c_plus : ℂ) • F (z + a • u) + (c_minus : ℂ) • F (z - a • u) -
          ((c_plus + c_minus : ℝ) : ℂ) • F z‖ ≤
        (|c_plus| * SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2 := by
    intro E _ _ F z u a ha
    rw [hc_symm]
    set h := a • u
    let g : ℝ → ℂ := fun t ↦ F (z + t • h) - F (z + (t - 1) • h)
    have hhd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g
          ((a : ℂ) • (schwartzDirDerivCLM u F (z + t • h) -
            schwartzDirDerivCLM u F (z + (t - 1) • h)))
          (Set.Icc 0 1) t := by
      intro t _
      have hf1 := ((F.smooth'.differentiable (by simp)) (z + t • h)).hasFDerivAt
      have hp1 : HasDerivAt (fun r : ℝ ↦ z + r • h) h t := by
        have hs0 := ((hasDerivAt_id t).smul_const h).const_add z
        rwa [one_smul] at hs0
      have hd1 := hf1.comp_hasDerivAt t hp1
      have hf2 := ((F.smooth'.differentiable (by simp)) (z + (t - 1) • h)).hasFDerivAt
      have hp2 : HasDerivAt (fun r : ℝ ↦ z + (r - 1) • h) h t := by
        have hs0 := (((hasDerivAt_id t).sub_const 1).smul_const h).const_add z
        rwa [one_smul] at hs0
      have hd2 := hf2.comp_hasDerivAt t hp2
      have hsub : HasDerivWithinAt g
          (fderiv ℝ (⇑F) (z + t • h) h - fderiv ℝ (⇑F) (z + (t - 1) • h) h)
          (Set.Icc 0 1) t :=
        (hd1.sub hd2).hasDerivWithinAt
      have hlin : fderiv ℝ (⇑F) (z + t • h) h - fderiv ℝ (⇑F) (z + (t - 1) • h) h =
          (a : ℂ) • (schwartzDirDerivCLM u F (z + t • h) -
            schwartzDirDerivCLM u F (z + (t - 1) • h)) := by
        dsimp only [h, schwartzDirDerivCLM_apply]
        rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
        simp only [Complex.real_smul, smul_eq_mul]
        ring
      rwa [hlin] at hsub
    have hhbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(a : ℂ) • (schwartzDirDerivCLM u F (z + t • h) -
            schwartzDirDerivCLM u F (z + (t - 1) • h))‖ ≤
          (SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2 := by
      intro t _
      have heq_pt : z + t • h = (z + (t - 1) • h) + h := by
        calc z + t • h = z + ((t - 1) • h + (1 : ℝ) • h) := by rw [← add_smul]; ring_nf
          _ = (z + (t - 1) • h) + h := by rw [one_smul, add_assoc]
      have hlip := schwartz_lip_icnr (schwartzDirDerivCLM u F) (z + (t - 1) • h) h
      rw [← heq_pt] at hlip
      have hnh : ‖h‖ = a * ‖u‖ := by
        dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg ha]
      rw [hnh] at hlip
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
      calc a * ‖schwartzDirDerivCLM u F (z + t • h) -
              schwartzDirDerivCLM u F (z + (t - 1) • h)‖
          ≤ a * (SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * (a * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hlip ha
        _ = (SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2 := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhd hhbd
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hg10 : g 1 - g 0 = F (z + h) + F (z - h) - (2 : ℂ) • F z := by
      dsimp only [g]
      have hz1 : z + ((0 : ℝ) - 1) • h = z - h := by
        rw [zero_sub, neg_one_smul, sub_eq_add_neg]
      rw [one_smul, sub_self, zero_smul, add_zero, hz1]
      module
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one, hg10] at hmv
    have hcomb : (c_minus : ℂ) • F (z + h) + (c_minus : ℂ) • F (z - h) -
        ((c_minus + c_minus : ℝ) : ℂ) • F z =
        (c_minus : ℂ) • (F (z + h) + F (z - h) - (2 : ℂ) • F z) := by
      simp only [smul_eq_mul]; push_cast; ring
    rw [hcomb, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |c_minus| * ‖F (z + h) + F (z - h) - (2 : ℂ) • F z‖
        ≤ |c_minus| *
            ((SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2) :=
          mul_le_mul_of_nonneg_left hmv (abs_nonneg c_minus)
      _ = (|c_minus| * SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2
        := by
          ring
  refine ⟨hquad, fun n αs i₀ v_dir F_s ↦ ?_⟩
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let ws_p : Fin n → Fin 4 → ℤ := Function.update 0 i₀ v_dir
  let ws_m : Fin n → Fin 4 → ℤ := Function.update 0 i₀ (-v_dir)
  let u : SpacetimeN n := fun i μ ↦ (ws_p i μ : ℝ)
  have hws_m_vec : (fun i μ ↦ (ws_m i μ : ℝ)) = -u := by
    funext i μ
    by_cases hi : i = i₀
    · subst hi; simp [ws_m, ws_p, u]
    · simp [ws_m, ws_p, u, hi]
  let S₂ : ℝ := SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F_s.1)
  have hS₂_nn : 0 ≤ S₂ := apply_nonneg _ _
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  let M_b : ℝ := max 0 (M_shell n αs (δ / 2))
  have hM_nn : 0 ≤ M_b := le_max_left 0 _
  have hmaj_zero : Tendsto
      (fun m : ℕ ↦ (M_b * V_ball * |c_plus| * S₂ * ‖u‖) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero.const_mul (M_b * V_ball * |c_plus| * S₂ * ‖u‖)
  refine squeeze_zero'
    (Eventually.of_forall fun m ↦ mul_nonneg (inv_nonneg.mpr (ha_pos m).le) (norm_nonneg _))
    ?_ hmaj_zero
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * ‖u‖ + 1) ≤ min (δ / 4) R := by
    have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * ‖u‖ + 1)) atTop (𝓝 0) := by
      simpa using ha_zero.mul_const (2 * ‖u‖ + 1)
    exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
  have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
    (tendsto_atTop.mp hIR) (8 * R)
  filter_upwards [hev_a, hev_ir, hM_shell n αs (half_pos hδ)] with m hm_a hm_ir hm_sh
  have ha_m_pos : 0 < a_lat m := ha_pos m
  have ha_u_δ : a_lat m * (2 * ‖u‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u_R : a_lat m * (2 * ‖u‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  have hcorr_decomp : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (Function.update (fun i ↦ φ (αs i) m) i₀
          (siteSymSecondDiff c_plus c_minus
            (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) y =
      c_plus * latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (αs i) m (x + idxSite (cube4 (N_lat m)) (ws_p i)) U) y +
        c_minus * latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (αs i) m (x + idxSite (cube4 (N_lat m)) (ws_m i)) U) y -
        (c_plus + c_minus) * latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ := fun i : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)
    have hidx0 : idxSite (cube4 (N_lat m)) 0 = 0 := funext fun _ ↦ by simp [idxSite]
    have hidx_neg : idxSite (cube4 (N_lat m)) (-v_dir) = -idxSite (cube4 (N_lat m)) v_dir := by
      funext μ; simp [idxSite]
    have hp_prod : ∀ U : Link4D (cube4 (N_lat m)) → G,
        (∏ i : Fin n, Function.update (fun i ↦ φ (αs i) m) i₀
          (siteSymSecondDiff c_plus c_minus
            (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m)) i (σ i) U) =
        c_plus * (∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_p i)) U) +
          c_minus * (∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_m i)) U) -
          (c_plus + c_minus) * (∏ i : Fin n, φ (αs i) m (σ i) U) := by
      intro U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have her : (∏ j ∈ Finset.univ.erase i₀,
          Function.update (fun i ↦ φ (αs i) m) i₀
            (siteSymSecondDiff c_plus c_minus
              (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m)) j (σ j) U) =
          ∏ j ∈ Finset.univ.erase i₀, φ (αs j) m (σ j) U :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have her_p : (∏ j ∈ Finset.univ.erase i₀,
          φ (αs j) m (σ j + idxSite (cube4 (N_lat m)) (ws_p j)) U) =
          ∏ j ∈ Finset.univ.erase i₀, φ (αs j) m (σ j) U :=
        Finset.prod_congr rfl fun j hj ↦ by
          dsimp only [ws_p]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.zero_apply, hidx0, add_zero]
      have her_m : (∏ j ∈ Finset.univ.erase i₀,
          φ (αs j) m (σ j + idxSite (cube4 (N_lat m)) (ws_m j)) U) =
          ∏ j ∈ Finset.univ.erase i₀, φ (αs j) m (σ j) U :=
        Finset.prod_congr rfl fun j hj ↦ by
          dsimp only [ws_m]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.zero_apply, hidx0, add_zero]
      rw [her,
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_p i)) U)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_m i)) U)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ φ (αs i) m (σ i) U) (Finset.mem_univ
          i₀),
        her_p, her_m]
      dsimp only [ws_p, ws_m, siteSymSecondDiff]
      rw [Function.update_self, Function.update_self, hidx_neg, ← sub_eq_add_neg]
      ring
    have h1_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        c_plus * ∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_p i)) U) :=
      continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _)
    have h2_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        c_minus * ∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_m i)) U) :=
      continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _)
    have h3_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        (c_plus + c_minus) * ∏ i : Fin n, φ (αs i) m (σ i) U) :=
      continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _)
    have h12_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        c_plus * (∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_p i)) U) +
          c_minus * ∏ i : Fin n, φ (αs i) m (σ i + idxSite (cube4 (N_lat m)) (ws_m i)) U) :=
      h1_cont.add h2_cont
    dsimp only
    rw [funext hp_prod,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
        h12_cont h3_cont,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs (β_lat m) (cube4 (N_lat m))
        h1_cont h2_cont,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  have hsch_eq : latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (Function.update (fun i ↦ φ (αs i) m) i₀
          (siteSymSecondDiff c_plus c_minus
            (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) F_s.1 =
      ∫ z : SpacetimeN n,
        ((c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
          (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
          ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) z : ℝ) : ℂ) := by
    have hi_p := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i x U ↦ φ (αs i) m (x + idxSite (cube4 (N_lat m)) (ws_p i)) U) F_s.1
    have hi_m := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i x U ↦ φ (αs i) m (x + idxSite (cube4 (N_lat m)) (ws_m i)) U) F_s.1
    have hi_0 := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (αs i) m) F_s.1
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hpt : (fun x : SpacetimeN n ↦
        F_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (Function.update (fun i ↦ φ (αs i) m) i₀
            (siteSymSecondDiff c_plus c_minus
              (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) x : ℝ) : ℂ)) =
        fun x ↦ (c_plus : ℂ) * (F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i y U ↦ φ (αs i) m (y + idxSite (cube4 (N_lat m)) (ws_p i)) U) x : ℝ) :
                ℂ)) +
          (c_minus : ℂ) * (F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i y U ↦ φ (αs i) m (y + idxSite (cube4 (N_lat m)) (ws_m i)) U) x : ℝ) :
                ℂ)) -
          ((c_plus + c_minus : ℝ) : ℂ) * (F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) x : ℝ) : ℂ)) :=
      funext fun x ↦ by rw [hcorr_decomp x]; push_cast; ring
    have hi_pm : Integrable (fun x : SpacetimeN n ↦
        (c_plus : ℂ) * (F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i y U ↦ φ (αs i) m (y + idxSite (cube4 (N_lat m)) (ws_p i)) U) x : ℝ) :
                ℂ)) +
          (c_minus : ℂ) * (F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i y U ↦ φ (αs i) m (y + idxSite (cube4 (N_lat m)) (ws_m i)) U) x : ℝ) :
                ℂ))) volume :=
      (hi_p.const_mul _).add (hi_m.const_mul _)
    rw [hpt, integral_sub hi_pm (hi_0.const_mul _),
      integral_add (hi_p.const_mul _) (hi_m.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← latticeMixedSchwinger_apply_siteCorr, ← latticeMixedSchwinger_apply_siteCorr,
      shifted_mixedSchwinger_eq_integral_icnr s (β_lat m) (N_lat m) ha_m_pos n
        (fun i ↦ φ (αs i) m) ws_p F_s.1,
      shifted_mixedSchwinger_eq_integral_icnr s (β_lat m) (N_lat m) ha_m_pos n
        (fun i ↦ φ (αs i) m) ws_m F_s.1]
    have hsm_p := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (αs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1)
    have hsm_m := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (αs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • (-u))
        F_s.1)
    simp only [SchwartzMap.compSubConstCLM_apply] at hsm_p hsm_m
    have hsm_pm : Integrable (fun z : SpacetimeN n ↦
        (c_plus : ℂ) * (F_s.1 (z - a_lat m • u) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) +
          (c_minus : ℂ) * (F_s.1 (z - a_lat m • (-u)) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ))) volume :=
      (hsm_p.const_mul _).add (hsm_m.const_mul _)
    rw [hws_m_vec, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsm_p.const_mul _) (hsm_m.const_mul _),
      ← integral_sub hsm_pm (hi_0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hzu : z - a_lat m • (-u) = z + a_lat m • u := by
      rw [smul_neg, sub_neg_eq_add]
    rw [hzu]
    simp only [smul_eq_mul]
    push_cast
    ring
  let g_comb : SchwartzMap (SpacetimeN n) ℂ :=
    (c_minus : ℂ) • SchwartzMap.compSubConstCLM ℂ (-(a_lat m • u)) F_s.1 +
      (c_plus : ℂ) • SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1 -
      ((c_minus + c_plus : ℝ) : ℂ) • F_s.1
  have hint_g : Integrable (fun z : SpacetimeN n ↦
      ‖((c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
          (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
          ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖) volume := by
    have hi := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (αs i) m) g_comb
    refine hi.norm.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g_comb]
    simp [sub_neg_eq_add]
  have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦
      (M_b * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hnorm_int : ‖latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (Function.update (fun i ↦ φ (αs i) m) i₀
          (siteSymSecondDiff c_plus c_minus
            (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) F_s.1‖ ≤
      (M_b * V_ball * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2 := by
    rw [hsch_eq]
    calc ‖∫ z : SpacetimeN n,
            ((c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
              (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
              ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖
        ≤ ∫ z : SpacetimeN n,
            ‖((c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
                (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
                ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n,
            K_ball.indicator (fun _ ↦ (M_b * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          by_cases hzero : (c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
              (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
              ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z = 0
          · rw [hzero, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              positivity
            · rw [Set.indicator_of_notMem hzK]
          · have hor : F_s.1 (z + a_lat m • u) ≠ 0 ∨
                F_s.1 (z - a_lat m • u) ≠ 0 ∨ F_s.1 z ≠ 0 := by
              by_contra h3
              push Not at h3
              exact hzero (by simp [h3.1, h3.2.1, h3.2.2])
            have hz_sb : z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
              rcases hor with h1 | h2 | h3
              · have h1' : F_s.1 (z - a_lat m • (-u)) ≠ 0 := by
                  rwa [smul_neg, sub_neg_eq_add]
                exact supp_shifted_in_shell_ball_icnr hδ hR hsep ha_m_pos.le
                  (by rwa [norm_neg]) (by rwa [norm_neg]) h1'
              · exact supp_shifted_in_shell_ball_icnr hδ hR hsep ha_m_pos.le
                  ha_u_δ ha_u_R h2
              · have hsp := hsep z h3
                exact ⟨offDiagShell4D_anti n (half_pos hδ).le (by linarith) hsp.2,
                  fun i ↦ (hsp.1 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)⟩
            have hzK : z ∈ K_ball := ballN_subset_closedBall_icnr (by positivity) hz_sb.2
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_sb.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z| ≤ M_b :=
              (hm_sh z hz_sb.1 hz_ir).trans (le_max_right 0 _)
            have hq_z := hquad F_s.1 z u ha_m_pos.le
            have hsym_eq : (c_minus : ℂ) • F_s.1 (z + a_lat m • u) +
                (c_plus : ℂ) • F_s.1 (z - a_lat m • u) -
                ((c_minus + c_plus : ℝ) : ℂ) • F_s.1 z =
                (c_plus : ℂ) • F_s.1 (z + a_lat m • u) +
                (c_minus : ℂ) • F_s.1 (z - a_lat m • u) -
                ((c_plus + c_minus : ℝ) : ℂ) • F_s.1 z := by
              rw [hc_symm]
            rw [hsym_eq]
            calc ‖(c_plus : ℂ) • F_s.1 (z + a_lat m • u) +
                    (c_minus : ℂ) • F_s.1 (z - a_lat m • u) -
                    ((c_plus + c_minus : ℝ) : ℂ) • F_s.1 z‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (αs i) m) z|
                ≤ ((|c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2) * M_b :=
                  mul_le_mul hq_z hcorr_le (abs_nonneg _) (by positivity)
              _ = (M_b * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2 := by ring
      _ = (M_b * V_ball * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2 := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  calc (a_lat m)⁻¹ *
        ‖latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (Function.update (fun i ↦ φ (αs i) m) i₀
            (siteSymSecondDiff c_plus c_minus
              (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) F_s.1‖
      ≤ (a_lat m)⁻¹ * ((M_b * V_ball * |c_plus| * S₂ * ‖u‖) * (a_lat m) ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr ha_m_pos.le)
    _ = (M_b * V_ball * |c_plus| * S₂ * ‖u‖) * a_lat m := by
        field_simp [ha_m_pos.ne']

private lemma schwinger_shifted_diff_tendsto_zero_icnr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (s : G → ℝ)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (n : ℕ) (βs : Fin n → FullChannelIdx4D)
    (ws₁ ws₂ : Fin n → Fin 4 → ℤ)
    (c : ℕ → ℝ) {B_c : ℝ} (hc_bdd : ∀ᶠ m : ℕ in atTop, |c m| ≤ B_c)
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      (c m : ℂ) *
        (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws₁ i)) U) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws₂ i)) U) F_s.1))
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let u₁ : SpacetimeN n := fun i μ ↦ (ws₁ i μ : ℝ)
  let u₂ : SpacetimeN n := fun i μ ↦ (ws₂ i μ : ℝ)
  let L_lip : ℝ := SchwartzMap.seminorm ℂ 0 1 F_s.1
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  let M_b : ℝ := max 0 (M_shell n βs (δ / 2))
  let B_p : ℝ := max 0 B_c
  let U_max : ℝ := max ‖u₁‖ ‖u₂‖
  have hmaj_zero : Tendsto (fun m : ℕ ↦
      (B_p * M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero.const_mul (B_p * M_b * V_ball * L_lip * ‖u₂ - u₁‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * U_max + 1) ≤ min (δ / 4) R := by
    have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * U_max + 1)) atTop (𝓝 0) := by
      simpa using ha_zero.mul_const (2 * U_max + 1)
    exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
  have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
    (tendsto_atTop.mp hIR) (8 * R)
  filter_upwards [hev_a, hev_ir, hc_bdd, hM_shell n βs (half_pos hδ)] with m hm_a hm_ir hm_c hm_sh
  have ha_m_pos : 0 < a_lat m := ha_pos m
  have hu1_le : ‖u₁‖ ≤ U_max := le_max_left _ _
  have hu2_le : ‖u₂‖ ≤ U_max := le_max_right _ _
  have ha_u1_δ : a_lat m * (2 * ‖u₁‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u1_R : a_lat m * (2 * ‖u₁‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  have ha_u2_δ : a_lat m * (2 * ‖u₂‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u2_R : a_lat m * (2 * ‖u₂‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  rw [shifted_mixedSchwinger_eq_integral_icnr s (β_lat m) (N_lat m) ha_m_pos n
      (fun i ↦ φ (βs i) m) ws₁ F_s.1,
    shifted_mixedSchwinger_eq_integral_icnr s (β_lat m) (N_lat m) ha_m_pos n
      (fun i ↦ φ (βs i) m) ws₂ F_s.1]
  have hi1 := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u₁) F_s.1)
  have hi2 := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u₂) F_s.1)
  simp only [SchwartzMap.compSubConstCLM_apply] at hi1 hi2
  rw [← integral_sub hi1 hi2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let g_diff : SchwartzMap (SpacetimeN n) ℂ :=
    SchwartzMap.compSubConstCLM ℂ (a_lat m • u₁) F_s.1 -
      SchwartzMap.compSubConstCLM ℂ (a_lat m • u₂) F_s.1
  have hint_g : Integrable (fun z : SpacetimeN n ↦
      ‖F_s.1 (z - a_lat m • u₁) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ) -
        F_s.1 (z - a_lat m • u₂) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖) volume := by
    have hi := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (βs i) m) g_diff
    refine hi.norm.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g_diff]
    simp [sub_mul]
  have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦
      (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hint_le : ‖∫ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u₁) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ) -
        F_s.1 (z - a_lat m • u₂) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖ ≤
      (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m := by
    calc ‖∫ z : SpacetimeN n, _‖
        ≤ ∫ z : SpacetimeN n, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n,
            K_ball.indicator (fun _ ↦ (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          rw [← sub_mul]
          by_cases hz0 : F_s.1 (z - a_lat m • u₁) - F_s.1 (z - a_lat m • u₂) = 0
          · rw [hz0, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              have hL0 : 0 ≤ L_lip := apply_nonneg _ _
              have hM0 : 0 ≤ M_b := le_max_left 0 _
              positivity
            · rw [Set.indicator_of_notMem hzK]
          · have hor : F_s.1 (z - a_lat m • u₁) ≠ 0 ∨ F_s.1 (z - a_lat m • u₂) ≠ 0
            := by
              by_contra hboth; push Not at hboth
              exact hz0 (by rw [hboth.1, hboth.2, sub_self])
            have hz_sb : z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
              rcases hor with h1 | h2
              · exact supp_shifted_in_shell_ball_icnr hδ hR hsep ha_m_pos.le
                  ha_u1_δ ha_u1_R h1
              · exact supp_shifted_in_shell_ball_icnr hδ hR hsep ha_m_pos.le
                  ha_u2_δ ha_u2_R h2
            have hzK : z ∈ K_ball := ballN_subset_closedBall_icnr (by positivity) hz_sb.2
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_sb.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (βs i) m) z| ≤ M_b :=
              (hm_sh z hz_sb.1 hz_ir).trans (le_max_right 0 _)
            have hstep : z - a_lat m • u₁ = (z - a_lat m • u₂) + a_lat m • (u₂ - u₁)
              := by
              rw [smul_sub]; abel
            have hlip := schwartz_lip_icnr F_s.1 (z - a_lat m • u₂) (a_lat m • (u₂ - u₁))
            rw [← hstep, norm_smul, Real.norm_of_nonneg ha_m_pos.le] at hlip
            have hL0 : 0 ≤ L_lip := apply_nonneg _ _
            calc ‖F_s.1 (z - a_lat m • u₁) - F_s.1 (z - a_lat m • u₂)‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (βs i) m) z|
                ≤ (L_lip * (a_lat m * ‖u₂ - u₁‖)) * M_b :=
                  mul_le_mul hlip hcorr_le (abs_nonneg _) (by positivity)
              _ = (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m := by ring
      _ = (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  have hc_le : |c m| ≤ B_p := hm_c.trans (le_max_right 0 B_c)
  have hBp0 : 0 ≤ B_p := le_max_left 0 B_c
  calc |c m| * ‖∫ z : SpacetimeN n, _‖
      ≤ B_p * ((M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m) :=
        mul_le_mul hc_le hint_le (norm_nonneg _) hBp0
    _ = (B_p * M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m := by ring

private lemma schwinger_shifted_damped_tendsto_zero_icnr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (s : G → ℝ)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (n : ℕ) (βs : Fin n → FullChannelIdx4D)
    (ws : Fin n → Fin 4 → ℤ)
    (c : ℕ → ℝ) (hc_zero : Tendsto c atTop (𝓝 0))
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      (c m : ℂ) *
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws i)) U) F_s.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let u : SpacetimeN n := fun i μ ↦ (ws i μ : ℝ)
  let S₀ : ℝ := SchwartzMap.seminorm ℂ 0 0 F_s.1
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  let M_b : ℝ := max 0 (M_shell n βs (δ / 2))
  have hmaj_zero : Tendsto (fun m : ℕ ↦ |c m| * (M_b * V_ball * S₀)) atTop (𝓝 0) := by
    simpa using hc_zero.abs.mul_const (M_b * V_ball * S₀)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * ‖u‖ + 1) ≤ min (δ / 4) R := by
    have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * ‖u‖ + 1)) atTop (𝓝 0) := by
      simpa using ha_zero.mul_const (2 * ‖u‖ + 1)
    exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
  have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
    (tendsto_atTop.mp hIR) (8 * R)
  filter_upwards [hev_a, hev_ir, hM_shell n βs (half_pos hδ)] with m hm_a hm_ir hm_sh
  have ha_m_pos : 0 < a_lat m := ha_pos m
  have ha_u_δ : a_lat m * (2 * ‖u‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u_R : a_lat m * (2 * ‖u‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  rw [shifted_mixedSchwinger_eq_integral_icnr s (β_lat m) (N_lat m) ha_m_pos n
    (fun i ↦ φ (βs i) m) ws F_s.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint_g : Integrable (fun z : SpacetimeN n ↦
      ‖F_s.1 (z - a_lat m • u) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖) volume := by
    have hi := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1)
    exact hi.norm.congr (Eventually.of_forall fun _ ↦ rfl)
  have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦ M_b * S₀) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hint_le : ‖∫ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖ ≤ M_b * V_ball * S₀ := by
    calc ‖∫ z : SpacetimeN n, _‖
        ≤ ∫ z : SpacetimeN n, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n, K_ball.indicator (fun _ ↦ M_b * S₀) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          by_cases hz0 : F_s.1 (z - a_lat m • u) = 0
          · rw [hz0, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              have hS0 : 0 ≤ S₀ := apply_nonneg _ _
              have hM0 : 0 ≤ M_b := le_max_left 0 _
              positivity
            · rw [Set.indicator_of_notMem hzK]
          · have hz_sb := supp_shifted_in_shell_ball_icnr hδ hR hsep ha_m_pos.le
              ha_u_δ ha_u_R hz0
            have hzK : z ∈ K_ball := ballN_subset_closedBall_icnr (by positivity) hz_sb.2
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_sb.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (βs i) m) z| ≤ M_b :=
              (hm_sh z hz_sb.1 hz_ir).trans (le_max_right 0 _)
            have hsup : ‖F_s.1 (z - a_lat m • u)‖ ≤ S₀ := by
              have hle := SchwartzMap.le_seminorm ℂ 0 0 F_s.1 (z - a_lat m • u)
              rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hle
            have hS0 : 0 ≤ S₀ := apply_nonneg _ _
            calc ‖F_s.1 (z - a_lat m • u)‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (βs i) m) z|
                ≤ S₀ * M_b := mul_le_mul hsup hcorr_le (abs_nonneg _) hS0
              _ = M_b * S₀ := mul_comm _ _
      _ = M_b * V_ball * S₀ := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)

/-- **`ICNR2c` (`hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp`):**
    Discharges `n`-point asymptotic `cellRefl0SymPartner` Schwinger convergence `hrefl_sc_asymp`
    from `M_shell` alone whenever each channel's reflection defect
    `cellRefl0SymPartner (θ_sign α) (φ α m) - φ α m` expands eventually into a finite sum of
    bounded Type-I unreflected local shift-differences plus `o(1)` Type-II damped channels. -/
theorem hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (hdecomp : ∀ α : FullChannelIdx4D,
      ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
        (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
        (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
        (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
        (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
            cellRefl0SymPartner (θ_sign α) (φ α m) x U - φ α m x U =
              (∑ r : Fin k_sh,
                c_sh r m * (φ (γ_sh r) m (x + idxSite (cube4 (N_lat m)) (v_sh r)) U -
                  φ (γ_sh r) m x U)) +
              (∑ r : Fin k_dm, c_dm r m * φ (γ_dm r) m x U))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  choose k_sh c_sh B_sh γ_sh v_sh k_dm c_dm γ_dm hB_sh hc_dm heq_dec
    using fun i : Fin n ↦ hdecomp (αs i)
  let TermIdx (i : Fin n) : Type := Option (Fin (k_sh i) ⊕ Fin (k_dm i))
  let c₀ : ∀ i : Fin n, TermIdx i := fun _ ↦ none
  let termChan (i : Fin n) : TermIdx i → Bool → FullChannelIdx4D
    | none, _ => αs i
    | some (Sum.inl r), _ => γ_sh i r
    | some (Sum.inr r), _ => γ_dm i r
  let termShift (i : Fin n) : TermIdx i → Bool → Fin 4 → ℤ
    | none, _ => 0
    | some (Sum.inl r), true => v_sh i r
    | some (Sum.inl _), false => 0
    | some (Sum.inr _), _ => 0
  let termCoeff (i : Fin n) : TermIdx i → Bool → ℕ → ℝ
    | none, _, _ => 1 / 2
    | some (Sum.inl r), true, m => c_sh i r m
    | some (Sum.inl r), false, m => -c_sh i r m
    | some (Sum.inr r), _, m => (1 / 2) * c_dm i r m
  have hterm_bdd : ∀ (i : Fin n) (t : TermIdx i) (b : Bool),
      ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ᶠ m : ℕ in atTop, |termCoeff i t b m| ≤ B_t := by
    intro i t b
    rcases t with _ | (r | r)
    · exact ⟨1 / 2, by norm_num, Eventually.of_forall fun _ ↦ by norm_num [termCoeff]⟩
    · refine ⟨max 0 (B_sh i r), le_max_left _ _, (hB_sh i r).mono fun m hm ↦ ?_⟩
      cases b <;> simp only [termCoeff, abs_neg] <;> exact hm.trans (le_max_right 0 _)
    · have hev1 : ∀ᶠ m : ℕ in atTop, |c_dm i r m| ≤ 1 := by
        have hd := (hc_dm i r).eventually (Metric.ball_mem_nhds 0 one_pos)
        exact hd.mono fun m hm ↦ by simpa [Real.dist_eq] using hm.le
      refine ⟨1, zero_le_one, hev1.mono fun m hm ↦ ?_⟩
      simp only [termCoeff, abs_mul]
      norm_num
      linarith
  have hprod_bdd : ∀ (S : Finset (Fin n)) (c : ∀ i : Fin n, TermIdx i) (b : Fin n → Bool),
      ∃ B_S : ℝ, 0 ≤ B_S ∧
        ∀ᶠ m : ℕ in atTop, |∏ j ∈ S, termCoeff j (c j) (b j) m| ≤ B_S := by
    intro S c b
    induction S using Finset.cons_induction with
    | empty =>
        exact ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    | cons j S hj ih =>
        obtain ⟨B₁, hB₁0, h1⟩ := hterm_bdd j (c j) (b j)
        obtain ⟨B₂, hB₂0, h2⟩ := ih
        refine ⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, ?_⟩
        filter_upwards [h1, h2] with m hm1 hm2
        rw [Finset.prod_cons, abs_mul]
        exact mul_le_mul hm1 hm2 (abs_nonneg _) hB₁0
  let termObs (i : Fin n) (t : TermIdx i) (m : ℕ)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) : ℝ :=
    termCoeff i t true m *
        φ (termChan i t true) m (x + idxSite (cube4 (N_lat m)) (termShift i t true)) U +
      termCoeff i t false m *
        φ (termChan i t false) m (x + idxSite (cube4 (N_lat m)) (termShift i t false)) U
  have hterm_cont : ∀ (i : Fin n) (t : TermIdx i) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (termObs i t m x) := fun i t m x ↦
    (continuous_const.mul (hφ_cont _ m _)).add (continuous_const.mul (hφ_cont _ m _))
  have hbranch_zero : ∀ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1)
        atTop (𝓝 0) := by
    intro c hc
    have hc_ne : c ≠ c₀ := Finset.ne_of_mem_erase hc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    dsimp only [c₀] at hi₀
    let SpecB : Type := {b : Fin n → Bool // b i₀ = false}
    have hspec_exp : ∀ m : ℕ,
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1 =
        ∑ sb : SpecB,
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) F_s.1 := by
      intro m
      have hcorr_sum : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ termObs i (c i) m) y =
          ∑ sb : SpecB,
            latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (Function.update
                (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
                i₀ (termObs i₀ (c i₀) m)) y := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun i : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ i : Fin n, termObs i (c i) m (σ i) U) =
            fun U ↦ ∑ sb : SpecB, ∏ i : Fin n,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (c i₀) m) i (σ i) U := by
          funext U
          let g_all : Fin n → Bool → ℝ := fun i b ↦
            if i = i₀ then (if b then 0 else termObs i₀ (c i₀) m (σ i₀) U)
            else termCoeff i (c i) b m *
              φ (termChan i (c i) b) m
                (σ i + idxSite (cube4 (N_lat m)) (termShift i (c i) b)) U
          have h1 : (∏ i : Fin n, termObs i (c i) m (σ i) U) =
              ∏ i : Fin n, ∑ b : Bool, g_all i b := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_bool]
            by_cases hi : i = i₀
            · subst hi; simp [g_all]
            · simp [g_all, hi, termObs]
          rw [h1, Fintype.prod_sum]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun b : Fin n → Bool ↦ b i₀ = false)]
          have htrue0 : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ ¬ b i₀ =
            false),
              ∏ i : Fin n, g_all i (b i)) = 0 := by
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            have hbt : b i₀ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb).2
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            simp [g_all, hbt]
          rw [htrue0, add_zero]
          have hbij : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ b i₀ = false),
              ∏ i : Fin n, g_all i (b i)) =
              ∑ sb : SpecB, ∏ i : Fin n, g_all i (sb.1 i) := by
            refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun sb _ ↦ ⟨sb.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sb.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
          refine Finset.sum_congr rfl fun sb _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [g_all, sb.2]
          · simp [g_all, hi]
        rw [hpt, Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _]
        intro sb _
        refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
        by_cases hi : i = i₀
        · rw [hi, Function.update_self]; exact hterm_cont i₀ (c i₀) m _
        · rw [Function.update_of_ne hi]
          exact continuous_const.mul (hφ_cont _ m _)
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hpt_int : (fun x : SpacetimeN n ↦
          F_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ termObs i (c i) m) x : ℝ) : ℂ)) =
          fun x ↦ ∑ sb : SpecB, F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (Function.update
                (fun j z W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (z + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (c i₀) m)) x : ℝ) : ℂ) :=
        funext fun x ↦ by rw [hcorr_sum x]; push_cast; rw [Finset.mul_sum]
      rw [hpt_int, integral_finsetSum Finset.univ fun sb _ ↦
        integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n _
          F_s.1]
      exact Finset.sum_congr rfl fun sb _ ↦ (latticeMixedSchwinger_apply_siteCorr _ _ _ _ _ _
        _).symm
    simp_rw [hspec_exp]
    suffices hsb_zero : ∀ sb ∈ (Finset.univ : Finset SpecB),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m)) F_s.1)
          atTop (𝓝 0) by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset SpecB) hsb_zero
    intro sb _
    obtain ⟨B_sp, _, hB_sp⟩ := hprod_bdd (Finset.univ.erase i₀) c sb.1
    let c_spec : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.univ.erase i₀, termCoeff j (c j) (sb.1
      j) m
    rcases hci : c i₀ with _ | (r | r)
    · exact absurd hci hi₀
    · let βs_sb : Fin n → FullChannelIdx4D :=
        Function.update (fun j ↦ termChan j (c j) (sb.1 j)) i₀ (γ_sh i₀ r)
      let ws₁ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ (v_sh i₀ r)
      let ws₂ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ 0
      let c_tot : ℕ → ℝ := fun m ↦ c_spec m * c_sh i₀ r m
      have hc_tot_bdd : ∀ᶠ m : ℕ in atTop, |c_tot m| ≤ max 0 B_sp * max 0 (B_sh i₀ r)
        := by
        filter_upwards [hB_sp, hB_sh i₀ r] with m hm1 hm2
        dsimp only [c_tot, c_spec]
        rw [abs_mul]
        exact mul_le_mul (hm1.trans (le_max_right 0 _)) (hm2.trans (le_max_right 0 _))
          (abs_nonneg _) (le_max_left 0 _)
      have hlim := schwinger_shifted_diff_tendsto_zero_icnr N_lat a_lat β_lat ha_pos ha_zero hIR
        s φ M_shell hM_shell n βs_sb ws₁ ws₂ c_tot hc_tot_bdd F_s
      refine hlim.congr fun m ↦ ?_
      have hcorr_eq : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) y =
          c_tot m * (latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₁ j)) U) y -
            latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₂ j)) U) y) := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun j : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y j)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ j : Fin n, Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m) j (σ j) U) =
            fun U ↦ c_tot m *
                (∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) -
              c_tot m *
                (∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
                  := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Function.update_self, hci]
          have her1 : (∏ j ∈ Finset.univ.erase i₀,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (some (Sum.inl r)) m) j (σ j) U) =
              c_spec m * ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U := by
            have hcongr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update
                  (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                    φ (termChan j (c j) (sb.1 j)) m
                      (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                  i₀ (termObs i₀ (some (Sum.inl r)) m) j (σ j) U) =
                ∏ j ∈ Finset.univ.erase i₀, (termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hcongr, Finset.prod_mul_distrib]
          have her_w1 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₁]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have her_w2 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₂]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her1,
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U)
              (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
              (Finset.mem_univ i₀),
            her_w1, her_w2]
          dsimp only [termObs, termCoeff, termChan, termShift, βs_sb, ws₁, ws₂, c_tot]
          rw [Function.update_self, Function.update_self, Function.update_self]
          ring
        have h1_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            c_tot m * ∏ j : Fin n, φ (βs_sb j) m
              (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) :=
          continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ hφ_cont _ m _)
        have h2_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            c_tot m * ∏ j : Fin n, φ (βs_sb j) m
              (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U) :=
          continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ hφ_cont _ m _)
        rw [hpt,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
            h1_c h2_c,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ← mul_sub]
      have hi1 := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₁ j)) U)
          F_s.1
      have hi2 := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
          F_s.1
      rw [hci] at hcorr_eq
      rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
        latticeMixedSchwinger_apply_siteCorr, ← integral_sub hi1 hi2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hcorr_eq y]
      push_cast; ring
    · let βs_sb : Fin n → FullChannelIdx4D :=
        Function.update (fun j ↦ termChan j (c j) (sb.1 j)) i₀ (γ_dm i₀ r)
      let ws₀ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ 0
      let c_tot : ℕ → ℝ := fun m ↦ c_spec m * c_dm i₀ r m
      have hc_tot_zero : Tendsto c_tot atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa using (hc_dm i₀ r).abs.const_mul (max 0 B_sp)) |>
          tendsto_zero_iff_norm_tendsto_zero.mpr
        refine hB_sp.mono fun m hm ↦ ?_
        dsimp only [c_tot]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hm.trans (le_max_right 0 _)) (abs_nonneg _)
      have hlim := schwinger_shifted_damped_tendsto_zero_icnr N_lat a_lat β_lat ha_pos ha_zero
        hIR s φ M_shell hM_shell n βs_sb ws₀ c_tot hc_tot_zero F_s
      refine hlim.congr fun m ↦ ?_
      have hcorr_eq : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) y =
          c_tot m * latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₀ j)) U) y := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun j : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y j)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ j : Fin n, Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m) j (σ j) U) =
            fun U ↦ c_tot m *
              ∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Function.update_self, hci]
          have her1 : (∏ j ∈ Finset.univ.erase i₀,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (some (Sum.inr r)) m) j (σ j) U) =
              c_spec m * ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U := by
            have hcongr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update
                  (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                    φ (termChan j (c j) (sb.1 j)) m
                      (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                  i₀ (termObs i₀ (some (Sum.inr r)) m) j (σ j) U) =
                ∏ j ∈ Finset.univ.erase i₀, (termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hcongr, Finset.prod_mul_distrib]
          have her_w0 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₀]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her1,
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U)
              (Finset.mem_univ i₀),
            her_w0]
          dsimp only [termObs, termCoeff, termChan, termShift, βs_sb, ws₀, c_tot]
          rw [Function.update_self, Function.update_self]
          ring
        rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      rw [hci] at hcorr_eq
      rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hcorr_eq y]
      push_cast; ring
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum ((Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀) hbranch_zero
  refine hsum_zero.congr' ?_
  filter_upwards [Filter.eventually_all.mpr heq_dec] with m hm_dec
  have hidx0 : idxSite (cube4 (N_lat m)) 0 = 0 := funext fun _ ↦ by simp [idxSite]
  have hslot_eq : ∀ (i : Fin n) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m) x U =
        ∑ t : TermIdx i, termObs i t m x U := by
    intro i x U
    have hd := hm_dec i x U
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnone : termObs i none m x U = φ (αs i) m x U := by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    have hinl : ∀ r : Fin (k_sh i),
        termObs i (some (Sum.inl r)) m x U =
          c_sh i r m * (φ (γ_sh i r) m (x + idxSite (cube4 (N_lat m)) (v_sh i r)) U -
            φ (γ_sh i r) m x U) := fun r ↦ by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    have hinr : ∀ r : Fin (k_dm i),
        termObs i (some (Sum.inr r)) m x U =
          c_dm i r m * φ (γ_dm i r) m x U := fun r ↦ by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    simp_rw [hnone, hinl, hinr]
    linarith
  have hc0_eq : (fun i : Fin n ↦ termObs i (c₀ i) m) = fun i ↦ φ (αs i) m := by
    funext i x U
    dsimp only [c₀, termObs, termCoeff, termChan, termShift]
    rw [hidx0, add_zero]
    ring
  have hcorr_diff : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y -
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y =
      ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) y := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ := fun i : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)
    have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m) (σ i) U) =
        fun U ↦ (∏ i : Fin n, φ (αs i) m (σ i) U) +
          ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
            ∏ i : Fin n, termObs i (c i) m (σ i) U := by
      funext U
      simp_rw [hslot_eq _ _ U]
      rw [Fintype.prod_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ congrFun (congrFun (congrFun hc0_eq i) (σ i)) U
    have h1_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, φ (αs i) m (σ i) U) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _
    have h2_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
          ∏ i : Fin n, termObs i (c i) m (σ i) U) :=
      continuous_finsetSum _ fun c _ ↦
        continuous_finsetProd Finset.univ fun i _ ↦ hterm_cont i (c i) m _
    rw [hpt,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs (β_lat m) (cube4 (N_lat m)) h1_c h2_c,
      add_sub_cancel_left,
      Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) _ _
        (fun c _ ↦ continuous_finsetProd Finset.univ fun i _ ↦ hterm_cont i (c i) m _)]
  have hi_part := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1
  have hi_orig := integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (αs i) m) F_s.1
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_sub hi_part hi_orig]
  have hpt_int : (fun y : SpacetimeN n ↦
      F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y : ℝ) : ℂ) -
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y : ℝ) : ℂ)) =
      fun y ↦ ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) y : ℝ) : ℂ) :=
    funext fun y ↦ by
      rw [← mul_sub, ← Complex.ofReal_sub, hcorr_diff y]
      push_cast; rw [Finset.mul_sum]
  rw [hpt_int, integral_finsetSum _ fun c _ ↦
    integrable_schwartz_mul_mixedSiteCorr_icnr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n _ F_s.1]
  exact (Finset.sum_congr rfl fun c _ ↦
    (latticeMixedSchwinger_apply_siteCorr _ _ _ _ _ _ _).symm).symm

end AsympReflAndSymSecondDiff

/-! ## Section 3 (`ICNR3`): Loop-Wired Renormalization Package, Complete `hrefl_sc_asymp`
    Discharge Across `FullChannelIdx4D`, and Layer-3B Welds into `IC-C5` & `J2` -/

section ReflWiredPackageAndLayer3BWelds

/-- Uncentered higher-summand lattice observable combination on
    `DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D`. -/
def icnrInrCombo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
    (m : ℕ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) : ℝ :=
  match s with
  | Sum.inl w => displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U
  | Sum.inr (Sum.inl p) => closedLoopPolyCombo C.rep p (base.loopPolyMix p m) x U
  | Sum.inr (Sum.inr p) => closedLoopPolyCombo R_aux p (base.auxLoopMix p m) x U

/-- **`ICNR3` Package (`IsReflWiredRenormPackage4D`):**
    Formalizes `§9AV` line 2198 on `(base, p_uv, higherEmbed)`:
    1. Common `.curvQuad` scaling exponent `p_curv := p_uv (embedTag4D (.curvQuad 0 1 2 3))`,
       bounded bare `.curvQuad` multipliers `a_m ^ p_curv * (|Z_curvQuad| + ∑ |curvQuadMix|) ≤
       B_curv`, and T-parity-preserving `.curvQuad` mixing (`hmix_parity`);
    2. Spatial `figEightHead a b c d'` wired to `figEightMix a b c d'` at `p_uv = p_curv` with
       bare multiplier lower bound `c_fig8 > 0`;
    3. Electric-magnetic `emCovDerivHead j k l` wired to `emCovDerivMix j k l` at
       `p_uv = p_curv + 1` (`hp_em`) with bare multiplier lower bound `c_em > 0`;
    4. Site-shifted `cellRefl0` reflection covariance `v_inr` on `Sum.inr` combinations. -/
structure IsReflWiredRenormPackage4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (M₁ : ℕ) (K : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) : Prop where
  hp_curv_eq : ∀ a b c d' : Fin 4,
    p_uv (embedTag4D (.curvQuad a b c d')) = p_uv (embedTag4D (.curvQuad 0 1 2 3))
  hcurv_bare_bdd : ∃ B_curv : ℝ, 0 ≤ B_curv ∧ ∀ (a b c d' : Fin 4) (m : ℕ),
    a_lat m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) *
      (|base.Z_curvQuad a b c d' m| +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          |base.curvQuadMix a b c d' m i j k l|) ≤ B_curv
  hmix_parity : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
    tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
      base.curvQuadMix i j k l m a b c d' = 0
  hfig8_mix : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
    ∀ m : ℕ, base.loopPolyMix (figEightHead a b c d') m = figEightMix a b c d'
  hp_fig8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
    p_uv (embedLoopPoly4D (figEightHead a b c d')) = p_uv (embedTag4D (.curvQuad 0 1 2 3))
  hfig8_bare_lo : ∃ c_fig8 : ℝ, 0 < c_fig8 ∧
    ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 → ∀ m : ℕ,
      c_fig8 ≤ a_lat m ^ p_uv (embedLoopPoly4D (figEightHead a b c d')) *
        base.Z_loopPoly (figEightHead a b c d') m
  hem_mix : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
    ∀ m : ℕ, base.loopPolyMix (emCovDerivHead j k l) m = emCovDerivMix j k l
  hp_em : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
    p_uv (embedLoopPoly4D (emCovDerivHead j k l)) =
      p_uv (embedTag4D (.curvQuad 0 1 2 3)) + 1
  hem_bare_lo : ∃ c_em : ℝ, 0 < c_em ∧
    ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 → ∀ m : ℕ,
      c_em ≤ a_lat m ^ p_uv (embedLoopPoly4D (emCovDerivHead j k l)) *
        base.Z_loopPoly (emCovDerivHead j k l) m
  hinr_shift_refl :
    ∃ v_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → Fin 4 →
      ℤ,
      ∀ s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D,
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
            (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            kroneckerThetaSign higherEmbed (Sum.inr s) *
                icnrInrCombo C R_aux base s m (cellRefl0 x) (reflLinkConfig0 U) =
              icnrInrCombo C R_aux base s m
                (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_inr s)) U

private lemma continuous_latticeCurvQuadRaw_zero_icnr
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4) :
    Continuous (latticeCurvQuadRaw R i j k l (0 : Site4D N)) := by
  have hplaq : ∀ (y : Site4D N) (μ ν : Fin 4),
      Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := fun y μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
  have hent : ∀ (μ ν : Fin 4) (a b : Fin d),
      Continuous (fun U : Link4D N → G ↦ R.ρ (orientedPlaqHolonomy4D U 0 μ ν) a b) :=
    fun μ ν a b ↦ (R.ρ_cont a b).comp (hplaq 0 μ ν)
  unfold latticeCurvQuadRaw
  refine Continuous.neg (Complex.continuous_re.comp ?_)
  unfold Matrix.trace Matrix.diag
  refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  exact continuous_finsetSum Finset.univ fun b _ ↦
    ((hent i j a b).sub (hent j i a b)).mul ((hent k l b a).sub (hent l k b a))

private lemma continuous_closedLoopPolyCombo_zero_icnr
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d_r : ℕ} (R : ContUnitaryRep G d_r) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D)) :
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
  have hlist_prod : ∀ l : List ((Link4D N → G) → ℝ), (∀ f ∈ l, Continuous f) →
      Continuous (fun U : Link4D N → G ↦ (l.map fun f ↦ f U).prod) := by
    intro l hl; induction l with
    | nil => exact continuous_const
    | cons f rest ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hl f List.mem_cons_self).mul (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))
  have hchar : Continuous (fun g : G ↦ R.char g) := by
    unfold ContUnitaryRep.char Matrix.trace Matrix.diag
    exact continuous_finsetSum Finset.univ fun i _ ↦ R.ρ_cont i i
  have htr : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      Continuous (closedLoopTraceObs R δ steps useIm (0 : Site4D N)) :=
    fun δ steps useIm ↦ by
      unfold closedLoopTraceObs
      by_cases hd : netLoopDisp4D steps = 0
      · simp only [hd, ↓reduceIte]
        cases useIm
        · exact Complex.continuous_re.comp (hchar.comp (hpath steps _))
        · exact Complex.continuous_im.comp (hchar.comp (hpath steps _))
      · simp only [hd, ↓reduceIte]; exact continuous_const
  have hmon : ∀ q : ClosedLoopPoly4D,
      Continuous (closedLoopMonomial R q (0 : Site4D N)) := fun q ↦ by
    have heq : closedLoopMonomial R q (0 : Site4D N) =
        fun U ↦ ((q.map fun item U' ↦
          closedLoopTraceObs R item.1 item.2.1 item.2.2 0 U').map fun f ↦ f U).prod := by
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

private lemma closedLoopPolyCombo_shift_icnr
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

private lemma continuous_icnrInrCombo_zero
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) (m : ℕ) :
    Continuous (icnrInrCombo C R_aux base s m (0 : Site4D N)) := by
  have hlist_prod : ∀ l : List ((Link4D N → G) → ℝ), (∀ f ∈ l, Continuous f) →
      Continuous (fun U : Link4D N → G ↦ (l.map fun f ↦ f U).prod) := by
    intro l hl; induction l with
    | nil => exact continuous_const
    | cons f rest ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hl f List.mem_cons_self).mul (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))
  rcases s with w | (p | p)
  · change Continuous (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (0 : Site4D N))
    have hplaq_cont : ∀ (y : Site4D N) (μ ν : Fin 4),
        Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := fun y μ ν ↦
          by
      unfold orientedPlaqHolonomy4D
      exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
        (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
    have hmon : ∀ v : DisplacedPlaqMonomial4D,
        Continuous (displacedPlaqMonomial C.wilsonPlaq v (0 : Site4D N)) := fun v ↦ by
      have heq : displacedPlaqMonomial C.wilsonPlaq v (0 : Site4D N) =
          fun U ↦ ((v.map fun item U' ↦ C.wilsonPlaq
            (orientedPlaqHolonomy4D U' (0 + idxSite N item.1) item.2.1 item.2.2)).map
              fun f ↦ f U).prod := by
        funext U; unfold displacedPlaqMonomial; rw [List.map_map]; rfl
      rw [heq]
      refine hlist_prod _ fun f hf ↦ ?_
      rcases List.mem_map.mp hf with ⟨item, _, rfl⟩
      exact C.continuous_wilsonPlaq.comp (hplaq_cont _ _ _)
    unfold displacedPlaqCombo
    refine (hmon w).add ?_
    induction (base.polyMix w m) with
    | nil => exact continuous_const
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_const.mul (hmon r.2)).add ih
  · exact continuous_closedLoopPolyCombo_zero_icnr C.rep p (base.loopPolyMix p m)
  · exact continuous_closedLoopPolyCombo_zero_icnr R_aux p (base.auxLoopMix p m)

private lemma icnrInrCombo_shift
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (base : CurvatureRenormTower4D)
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
  · exact closedLoopPolyCombo_shift_icnr C.rep p (base.loopPolyMix p m) x v U
  · exact closedLoopPolyCombo_shift_icnr R_aux p (base.auxLoopMix p m) x v U

private lemma centredShiftScale_affine_icnr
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

private lemma centredShiftScale_finsetSum_icnr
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

private lemma tagThetaSign4D_curvQuad_symm (i j k l : Fin 4) :
    tagThetaSign4D (.curvQuad j i k l) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad i j l k) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad k l i j) = tagThetaSign4D (.curvQuad i j k l) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tagThetaSign4D] <;> ring

private lemma riemSymCurvMix_parity_zero
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 →
      ℝ}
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
  have sL1 := (tagThetaSign4D_curvQuad_symm i j k l).1
  have sL2 := (tagThetaSign4D_curvQuad_symm i j k l).2.1
  have sL3 := (tagThetaSign4D_curvQuad_symm i j l k).1.trans sL2
  have sL4 := (tagThetaSign4D_curvQuad_symm i j k l).2.2
  have sL5 := (tagThetaSign4D_curvQuad_symm k l i j).1.trans sL4
  have sL6 := (tagThetaSign4D_curvQuad_symm k l i j).2.1.trans sL4
  have sL7 := (tagThetaSign4D_curvQuad_symm k l j i).1.trans sL6
  have sR1 := (tagThetaSign4D_curvQuad_symm a b c d').1
  have sR2 := (tagThetaSign4D_curvQuad_symm a b c d').2.1
  have sR3 := (tagThetaSign4D_curvQuad_symm a b d' c).1.trans sR2
  have sR4 := (tagThetaSign4D_curvQuad_symm a b c d').2.2
  have sR5 := (tagThetaSign4D_curvQuad_symm c d' a b).1.trans sR4
  have sR6 := (tagThetaSign4D_curvQuad_symm c d' a b).2.1.trans sR4
  have sR7 := (tagThetaSign4D_curvQuad_symm c d' b a).1.trans sR6
  unfold riemSymCurvMix
  rw [hL i j k l rfl a b c d' rfl,
    hL j i k l sL1 b a c d' sR1,
    hL i j l k sL2 a b d' c sR2,
    hL j i l k sL3 b a d' c sR3,
    hL k l i j sL4 c d' a b sR4,
    hL l k i j sL5 d' c a b sR5,
    hL k l j i sL6 c d' b a sR6,
    hL l k j i sL7 d' c b a sR7]
  ring

private lemma riemSym_single_coeff_abs_le
    {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 →
      ℝ}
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
      linarith [hZ_riem, mul_nonneg (pow_nonneg ha_nn p_c) (abs_nonneg (riemSymCurvZ Z i j k l m))]
  linarith

private lemma curvQuad_slot_decomp_icnr
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (M₁ : ℕ) (K : ℕ → ℕ)
    [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (a_lat β_sc : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    {s_sc : G → ℝ} (hs_cont : Continuous s_sc)
    (hs_conj : ∀ g u : G, s_sc (g * u * g⁻¹) = s_sc u)
    (hs_inv : ∀ u : G, s_sc u⁻¹ = s_sc u)
    (base_renorm : CurvatureRenormTower4D)
    (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D C_carr R_aux M₁ K a_lat base_renorm p_uv higherEmbed)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (swLevel : FullChannelIdx4D → ℕ)
    (hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), swLevel (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => base_renorm.Z_poly w m
           | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrInrCombo C_carr R_aux base_renorm s m) x U)
    (hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      swLevel (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W)
    (i j k l : Fin 4) :
    ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
      (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
      (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
      (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
      (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
      (∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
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
    exact hm1.trans (riemSym_single_coeff_abs_le (ha_pos m).le
      (fun a b c d' ↦ hcurv_bdd a b c d' m) i j k l q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hw_par : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      w_q q m * θ_sign (Sum.inl (.curvQuad i j k l)) =
        w_q q m * tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro q m
    have hθ_eq : θ_sign (Sum.inl (.curvQuad i j k l)) = tagThetaSign4D (.curvQuad i j k l) :=
      hθ_tag (.curvQuad i j k l)
    rw [hθ_eq]
    by_cases hsame : tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) =
        tagThetaSign4D (.curvQuad i j k l)
    · rw [hsame]
    · have hne_q : q ≠ (i, j, k, l) := by
        rintro rfl; exact hsame rfl
      have hmix0 := riemSymCurvMix_parity_zero hwired.hmix_parity i j k l m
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
    else if c = 0 then
      some (1, d', a, b)
    else if d' = 0 then
      some (-1, c, a, b)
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
  let γ_dm : Fin 256 → FullChannelIdx4D := fun r ↦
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
  have hemSpec_nz : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (sgn : ℝ) (j' k' l' : Fin 4),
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
  refine ⟨256, c_sh, B_sh, γ_sh, v_sh, 256, c_dm, γ_dm, hc_sh_bdd, hc_dm_zero, ?_⟩
  filter_upwards [hev_tag, hev_f8, hev_em] with m hsw_tag hsw_fig8 hsw_em x U
  have hφ_curv_exp := hcurv_obs_eq i j k l m hsw_tag
  have hloop_all := curvQuadRaw_all256_cellRefl0_and_loopCombo
    (N := cube4 (twoLoopTorusSide M₁ K m)) C_carr.rep
  have hrem_shift : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4)
      (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 (y + v) (shiftConfig v W) =
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
    intro q y v W
    have hraw_sh : ∀ (a b c d' : Fin 4) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        latticeCurvQuadRaw C_carr.rep a b c d' (z + v) (shiftConfig v W) =
          latticeCurvQuadRaw C_carr.rep a b c d' z W := by
      intro a b c d' z
      rw [← (hloop_all.2.1 a b c d').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.1 a b c d').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_icnr C_carr.rep
        (figEightHead a b c d') (figEightMix a b c d') z v W
    have hcov_sh : ∀ (j' k' l' : Fin 4) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' (z + v) (shiftConfig v W) =
          icnrCurvQuadCovDerivRem C_carr.rep j' k' l' z W := by
      intro j' k' l' z
      rw [← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_icnr C_carr.rep
        (emCovDerivHead j' k' l') (emCovDerivMix j' k' l') z v W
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
            · simp only [h5, ↓reduceIte, hs0, hraw_sh]
  have hrem_cont0 : ∀ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      Continuous (icnrCurvQuadAllReflRem C_carr.rep
        q.1 q.2.1 q.2.2.1 q.2.2.2 (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
    intro q
    have hcov_c : ∀ j' k' l' : Fin 4,
        Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      intro j' k' l'
      have heq := fun U ↦ (hloop_all.2.2.2.1 j' k' l').2.2.2.2 0 U
      rw [← funext heq]
      exact continuous_closedLoopPolyCombo_zero_icnr C_carr.rep
        (emCovDerivHead j' k' l') (emCovDerivMix j' k' l')
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp only [h1, ↓reduceIte]; exact continuous_const
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp only [h2b, ↓reduceIte]; exact continuous_const
        · simp only [h2b, ↓reduceIte]; exact hcov_c _ _ _
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp only [h3b, ↓reduceIte]; exact continuous_const
          · simp only [h3b, ↓reduceIte]; exact (hcov_c _ _ _).neg
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]; exact hcov_c _ _ _
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte]; exact (hcov_c _ _ _).neg
            · simp only [h5, ↓reduceIte]
              have hsh_c : Continuous (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                    (shiftSite4D 0 0) W) := by
                have hraw_sh : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W =
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := by
                  intro W
                  rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 _ W,
                    ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 0 _]
                  have hs := closedLoopPolyCombo_shift_icnr C_carr.rep
                    (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs
                  exact hs.symm
                rw [funext hraw_sh]
                exact (continuous_latticeCurvQuadRaw_zero_icnr C_carr.rep
                  q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_icnr (-(shiftSite4D 0 0)))
              exact hsh_c.sub (continuous_latticeCurvQuadRaw_zero_icnr C_carr.rep
                q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hpart_diff : cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
        (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
      φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
      ∑ r : Fin 256,
        ((1 / 2 : ℝ) * w_q (equivCurv256.symm r) m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrCurvQuadAllReflRem C_carr.rep
              (equivCurv256.symm r).1 (equivCurv256.symm r).2.1
              (equivCurv256.symm r).2.2.1 (equivCurv256.symm r).2.2.2) x U := by
    unfold cellRefl0SymPartner
    rw [hφ_curv_exp x U, hφ_curv_exp (cellRefl0 x) (reflLinkConfig0 U)]
    have hmul_sum : θ_sign (Sum.inl (.curvQuad i j k l)) *
          (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq := hw_par q m
      linear_combination
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
          (cellRefl0 x) (reflLinkConfig0 U) * hpq
    rw [hmul_sum]
    have hhalf_sub : (1 / 2 : ℝ) *
          ((∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) +
            (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (cellRefl0 x) (reflLinkConfig0 U)))) -
        (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, ((1 / 2 : ℝ) * w_q q m) *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U) -
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hhalf_sub, ← Equiv.sum_comp equivCurv256.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set q := equivCurv256.symm r
    have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
          (y + v) (shiftConfig v W) =
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
      intro y v W
      rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 (y + v) (shiftConfig v W),
        ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
      exact closedLoopPolyCombo_shift_icnr C_carr.rep
        (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
        (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
    have hcs_rel := centredShiftScale_cellRefl0_of_shift_add_rem hs_cont hs_conj hs_inv
      1 (β_sc m) (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2)) 0
      (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (continuous_latticeCurvQuadRaw_zero_icnr C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (hrem_cont0 q) hraw_sh (hrem_shift q)
      (fun y W ↦ by rw [add_zero]; exact hloop_all.1 q.1 q.2.1 q.2.2.1 q.2.2.2 y W) x U
    rw [add_zero] at hcs_rel
    rw [hcs_rel, add_sub_cancel_left]
  rw [hpart_diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set q := equivCurv256.symm r
  have hcs_zero : centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun _ _ ↦ (0 : ℝ)) x U = 0 := by
    unfold centredShiftScale aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)), sub_self, mul_zero]
  have hem_match : ∀ (sgn : ℝ) (j' k' l' : Fin 4),
      j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
      icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
          C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
        (fun y W ↦ sgn * icnrCurvQuadCovDerivRem C_carr.rep j' k' l' y W) →
      ((1 / 2 : ℝ) * w_q q m) *
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
      (sgn * (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹) *
        φ_sc (embedLoopPoly4D (emCovDerivHead j' k' l')) m x U := by
    intro sgn j' k' l' hj' hk' hl' hrem_eq
    have hZ_ne := (base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m).ne'
    have hobs_em := hinr_obs_eq (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
      (hsw_em j' k' l') x U
    have hcombo_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr R_aux base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m =
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' := by
      funext y W
      dsimp only [icnrInrCombo]
      rw [hwired.hem_mix j' k' l' hj' hk' hl' m]
      exact (hloop_all.2.2.2.1 j' k' l').2.2.2.2 y W
    rw [hcombo_eq] at hobs_em
    have hcov_c : Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      rw [← hcombo_eq]
      exact continuous_icnrInrCombo_zero C_carr R_aux base_renorm
        (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
    have hlin := centredShiftScale_affine_icnr hs_cont 1 (β_sc m) sgn 0
      (icnrCurvQuadCovDerivRem C_carr.rep j' k' l') hcov_c x U
    simp only [sub_zero, one_mul] at hlin
    have hemb : embedLoopPoly4D (emCovDerivHead j' k' l') =
        Sum.inr (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) := rfl
    rw [hemb, hrem_eq, hlin, hobs_em]
    field_simp [hZ_ne]
  by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
  · have hmm_f : ¬ isMM q := fun hm ↦ hm.1 hdeg
    have hem_n : emSpec q = none := by
      unfold emSpec; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
        fun _ _ ↦ 0 := by
      funext y W; unfold icnrCurvQuadAllReflRem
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
        have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
            fun _ _ ↦ 0 := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        dsimp only [c_sh, c_dm]
        rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
        simp [hmm_f, hem_n]
      · have hem_s : emSpec q = some (1, q.2.1, q.2.2.1, q.2.2.2) := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
            fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
              q.2.1 q.2.2.1 q.2.2.2 y W := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]; ring
        dsimp only [c_sh, c_dm, γ_dm]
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
          have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun _ _ ↦ 0 := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          dsimp only [c_sh, c_dm]
          rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
          simp [hmm_f, hem_n]
        · have hem_s : emSpec q = some (-1, q.1, q.2.2.1, q.2.2.2) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                q.1 q.2.2.1 q.2.2.2 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm]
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
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
                q.2.2.2 q.1 q.2.1 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm]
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
            have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
                fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                  q.2.2.1 q.1 q.2.1 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]; ring
            dsimp only [c_sh, c_dm, γ_dm]
            rw [show equivCurv256.symm r = q from rfl, hem_s]
            simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
            exact hem_match (-1) q.2.2.1 q.1 q.2.1 hc0 ha0 hb0 hrem_e
          · have hmm_t : isMM q := ⟨hdeg, ha0, hb0, hc0, hd0⟩
            have hem_n : emSpec q = none := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hZ_ne :=
              (base_renorm.hZ_loopPoly_pos
                (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m).ne'
            have hobs_f8 : ∀ y' W',
                φ_sc (embedLoopPoly4D
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)) m y' W' =
                base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m *
                  centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y' W' := by
              intro y' W'
              have ho := hinr_obs_eq
                (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m
                (hsw_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2) y' W'
              have hc_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
                  C_carr R_aux base_renorm
                  (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 := by
                funext z' V'
                dsimp only [icnrInrCombo]
                rw [hwired.hfig8_mix q.1 q.2.1 q.2.2.1 q.2.2.2 ha0 hb0 hc0 hd0 m]
                exact (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 z' V'
              rw [hc_eq] at ho
              have hemb : embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) =
                  Sum.inr (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) := rfl
              rwa [hemb]
            have hrem_m : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun y W ↦
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                  (shiftSite4D y 0) W -
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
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
                (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (shiftSite4D x 0) U -
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U := by
              rw [hrem_m]
              unfold centredShiftScale aff fieldMean
              have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
                  (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                    (y + v) (shiftConfig v W) =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
                intro y v W
                rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2
                    (y + v) (shiftConfig v W),
                  ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
                exact closedLoopPolyCombo_shift_icnr C_carr.rep
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) := by
                have heq0 : (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) =
                    fun W ↦ latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := funext fun W ↦ by
                  have hs := hraw_sh (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs; exact hs.symm
                rw [heq0]
                exact (continuous_latticeCurvQuadRaw_zero_icnr C_carr.rep
                  q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_icnr (-(shiftSite4D 0 0)))
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) hsh_c
                (continuous_latticeCurvQuadRaw_zero_icnr C_carr.rep
                  q.1 q.2.1 q.2.2.1 q.2.2.2),
                ymExpect4D_site_const s_sc (β_sc m)
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  hraw_sh (shiftSite4D 0 0)]
              ring
            dsimp only [c_sh, c_dm, γ_sh, v_sh]
            rw [show equivCurv256.symm r = q from rfl, hem_n]
            simp only [hmm_t, ↓reduceDIte, zero_mul, add_zero]
            rw [hidx1, hcs_diff, hobs_f8 (shiftSite4D x 0) U, hobs_f8 x U]
            field_simp [hZ_ne]

/-- **`ICNR3a` (`hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell`):**
    Discharges multi-channel asymptotic `cellRefl0SymPartner` Schwinger convergence
    `hrefl_sc_asymp` across **all `n : ℕ` and all `αs : Fin n → FullChannelIdx4D`** (both
    `AllPrimary18Tuple4D` and `¬ AllPrimary18Tuple4D`) from `IsReflWiredRenormPackage4D`,
    `HasPolyBoundedRenormMultipliers4D`, and the intrinsic `(2 * R_m + 1)`-collar Weibull MGF
    `hintr_mgf`. -/
theorem hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (base_renorm : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) base_renorm)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (hL_pos : ∀ α : FullChannelIdx4D, 1 ≤ L_weib α)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (hc_pos : ∀ α : FullChannelIdx4D, 0 < c_weib α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hG_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R))
    (hintr_mgf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator (fun U ↦
              Real.exp (((c_weib α)⁻¹ *
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (@idcRawField G _ _ _ _ _ _ _ _ L d_F F_faith ℓ_conf M₁ _ β_cross δβ K
                    (@riemLoopCenteredRenormTower4D G _ _ _ _ _ _ _ _ _ _ L.carrier F_faith.rep
                      (twoLoopTorusSide M₁ K)
                      (fun k ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩)
                      (twoLoopBetaSchedule G L β_cross δβ) base_renorm) p_uv α m) 0 U|) ^
                (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) base_renorm p_uv higherEmbed)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
            (centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (@idcRawField G _ _ _ _ _ _ _ _ L d_F F_faith ℓ_conf M₁ _ β_cross δβ K
                (@riemLoopCenteredRenormTower4D G _ _ _ _ _ _ _ _ _ _ L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K)
                  (fun k ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩)
                  (twoLoopBetaSchedule G L β_cross δβ) base_renorm) p_uv (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (@idcRawField G _ _ _ _ _ _ _ _ L d_F F_faith ℓ_conf M₁ _ β_cross δβ K
              (@riemLoopCenteredRenormTower4D G _ _ _ _ _ _ _ _ _ _ L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K)
                (fun k ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩)
                (twoLoopBetaSchedule G L β_cross δβ) base_renorm) p_uv (αs i) m)) F_s.1)
      atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G base_renorm φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
    p_uv α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m) ((hraw_laws α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ
      K base_renorm hZ_tr_lim hpoly p_uv α hc
  have hweib_joint := (idc_weibull_origin_and_joint_of_intrinsic_collar_mgf F_sc L F_faith hℓ
    hM_mgf M₁ β_cross δβ β_sc K base_rl L_weib p_uv hL_pos c_weib C_lf_1 hc_pos
    G_loc hG_meas hG_loc hintr_mgf).2.2
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv (fun _ ↦ 1)
      c_weib
    B_raw (fun α ↦ (hc_pos α).le) hB_nn hB_sub ψ_sc (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hs_conj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G F_sc.rep
  have hs_inv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G F_sc.rep
  have hprim18 := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith hplaq
    ℓ_conf M₁ β_cross δβ β_sc K base_rl p_uv θ_sign hpkg.1).2.1
  have hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), idcSwitchLevel base_renorm (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => base_renorm.Z_poly w m
           | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m) *
          centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
            (icnrInrCombo L.carrier F_faith.rep base_renorm s m) x U := by
    intro s m hsw x U
    have hsw_rl : idcSwitchLevel base_rl (Sum.inr s) ≤ m := by rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inr s)) *
        (a_lat m ^ p_uv (Sum.inr s)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    dsimp only [φ_sc, ψ_sc]
    have hraw_eq : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv (Sum.inr s) m =
        fun y W ↦
          (a_lat m ^ p_uv (Sum.inr s) *
            (match s with
             | Sum.inl w => base_renorm.Z_poly w m
             | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
             | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m)) *
          (icnrInrCombo L.carrier F_faith.rep base_renorm s m y W -
            (match s with
             | Sum.inl w => base_rl.c_poly w m
             | Sum.inr (Sum.inl p) => base_rl.c_loopPoly p m
             | Sum.inr (Sum.inr p) => base_rl.c_auxLoop p m)) := by
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
      have hZp : P_rl.Z_poly = base_renorm.Z_poly := rfl
      have hMp : P_rl.polyMix = base_renorm.polyMix := rfl
      have hZl : P_rl.Z_loopPoly = base_renorm.Z_loopPoly := rfl
      have hMl : P_rl.loopPolyMix = base_renorm.loopPolyMix := rfl
      have hZa : P_rl.Z_auxLoop = base_renorm.Z_auxLoop := rfl
      have hMa : P_rl.auxLoopMix = base_renorm.auxLoopMix := rfl
      funext y W
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h, hrl.1]
      dsimp only [a_lat, base_rl]
      rcases s with w | (p | p)
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]; ring
    rw [hraw_eq, centredShiftScale_affine_icnr hs_cont _ _ _ _
      (icnrInrCombo L.carrier F_faith.rep base_renorm s m)
      (continuous_icnrInrCombo_zero L.carrier F_faith.rep base_renorm s m),
      ← mul_assoc, hcancel, one_mul]
  have hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      idcSwitchLevel base_renorm (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W := by
    intro i j k l m hsw y W
    have hsw_rl : idcSwitchLevel base_rl (Sum.inl (.curvQuad i j k l)) ≤ m := by
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inl (.curvQuad i j k l))) *
        a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℝ := fun q ↦
      (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
        riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
    have hraw_eq : ψ_sc (Sum.inl (.curvQuad i j k l)) m =
        fun z V ↦ (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) -
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            base_rl.c_curvQuad_sub i j k l m := by
      funext z V
      dsimp only [ψ_sc]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h, hrl.1]
      simp only [latticeChannelObs4D]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          (riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l z V +
          (∑ a, ∑ b, ∑ c, ∑ d',
            riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
              latticeCurvQuadRaw L.carrier.rep a b c d' z V) +
          0 * φ_0pp m z V - base_rl.c_curvQuad_sub i j k l m) = _
      rw [zero_mul, add_zero]
      have hprod_sum : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            (riemSymCurvZ base_renorm.Z_curvQuad i j k l m *
              latticeCurvQuadRaw L.carrier.rep i j k l z V +
            ∑ a, ∑ b, ∑ c, ∑ d',
              riemSymCurvMix base_renorm.curvQuadMix i j k l m a b c d' *
                latticeCurvQuadRaw L.carrier.rep a b c d' z V) := by
        have h1 : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
              latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
            a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q *
                latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; congr 1
        dsimp only [w_q]
        simp_rw [add_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (i, j, k, l)]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [Fintype.sum_prod_type]
      rw [hprod_sum]; ring
    dsimp only [φ_sc]
    rw [hraw_eq, centredShiftScale_finsetSum_icnr hs_cont _ _ _ Finset.univ _ _
      (fun q _ ↦ continuous_latticeCurvQuadRaw_zero_icnr L.carrier.rep
        q.1 q.2.1 q.2.2.1 q.2.2.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
  refine hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp N_lat a_lat β_sc
    hsp.1 hsp.2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 hs_cont
    φ_sc hφ_sc_cont θ_sign _ huv.2.1 ?_ n αs F_s
  intro α
  rcases α with t | s
  · by_cases ht18 : IsPrimary18Tag4D t
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
        fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
      have heq := congrFun (congrFun (hprim18 t ht18 m) x) U
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact sub_eq_zero.mpr heq
    · cases t with
      | scalar0pp => exact absurd trivial ht18
      | pseudoscalar0mp => exact absurd trivial ht18
      | stress2pp μ ν => exact absurd trivial ht18
      | curvQuad i j k l =>
          exact curvQuad_slot_decomp_icnr L.carrier F_faith.rep M₁ K a_lat β_sc hsp.1
            hsp.2.2.2 hs_cont hs_conj hs_inv base_renorm p_uv higherEmbed hwired θ_sign
            hpkg.1 φ_sc (idcSwitchLevel base_renorm) hinr_obs_eq hcurv_obs_eq i j k l
  · obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
    refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s), (fun _ ↦ v_inr s),
      0, Fin.elim0, Fin.elim0,
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
      (fun r ↦ r.elim0), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel base_renorm (Sum.inr s)),
      hvinr s] with m hm_sw hm_refl x U
    have hZ_eq := hinr_obs_eq s m hm_sw
    have hcs_sh := centredShiftScale_shift_cellRefl0 hs_conj hs_inv 1 (β_sc m)
      (θ_sign (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
      (idxSite (cube4 (N_lat m)) (v_inr s))
      (icnrInrCombo L.carrier F_faith.rep base_renorm s m)
      (icnrInrCombo_shift L.carrier F_faith.rep base_renorm s m) hm_refl x U
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    unfold cellRefl0SymPartner
    rw [hZ_eq x U, hZ_eq (cellRefl0 x) (reflLinkConfig0 U),
      hZ_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
    rcases s with w | (p | p)
    · dsimp only; linear_combination (1 / 2 : ℝ) * base_renorm.Z_poly w m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * base_renorm.Z_loopPoly p m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * base_renorm.Z_auxLoop p m * hcs_sh

/-- **`ICNR3b` (`Layer3BIdentityCoverNonPrimaryReflReducedHyp`):**
    Upgrades `Layer3BIdentityCoverUnifiedMinimalHyp` (`IC-W1c`) by retiring `hrefl_non18`
    completely in favor of `IsReflWiredRenormPackage4D`. -/
def Layer3BIdentityCoverNonPrimaryReflReducedHyp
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
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℝ),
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
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) base_renorm p_uv higherEmbed ∧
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
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n
        →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
          (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
      ∀ (sys : MCTensorSO4System S S_mix θ_sign)
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s :
          OffDiagSchwartzSubmodule n),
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
                      (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋))
                        W‖ ≤
                    max 0 C_ball * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ball m_idx|)

/-- Lattice-limit counterpart of `Layer3BIdentityCoverNonPrimaryReflReducedHyp`. -/
def Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp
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
    Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- Cluster-free companion (`J2` surface) of `Layer3BIdentityCoverNonPrimaryReflReducedHyp`,
    retiring `hrefl_non18` from `Layer3BIdentityCoverUnifiedClusterFreeHyp`. -/
def Layer3BIdentityCoverNonPrimaryReflClusterFreeHyp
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
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord →
      ℝ),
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
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) base_renorm p_uv higherEmbed ∧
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
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n
        →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K base_rl
          (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
      ∀ (sys : MCTensorSO4System S S_mix θ_sign)
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s :
          OffDiagSchwartzSubmodule n),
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
            ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤
              1) ∧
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
                      (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋))
                        W‖ ≤
                    max 0 C_ball * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ball m_idx|)

/-- Lattice-limit counterpart of `Layer3BIdentityCoverNonPrimaryReflClusterFreeHyp`. -/
def Layer3BIdentityCoverNonPrimaryReflClusterFreeAtLatticeLimitHyp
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
    Layer3BIdentityCoverNonPrimaryReflClusterFreeHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`ICNR3c` (`unifiedMinimal_of_nonPrimaryReflReduced`):**
    Discharges `hrefl_non18` in `Layer3BIdentityCoverUnifiedMinimalHyp` from
    `Layer3BIdentityCoverNonPrimaryReflReducedHyp`. -/
theorem unifiedMinimal_of_nonPrimaryReflReduced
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
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverUnifiedMinimalHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos, hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, hwired,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_gram,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hred
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos, hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, ?_,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_gram,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩
  intro n αs _ F_s
  exact hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell F_sc L F_faith hplaq hℓ
    hγ_lf hM_mgf hr_uv M₁ β_cross δβ β_sc K hK_top base_renorm hZ_tr_lim hpoly L_weib p_uv
    hL_pos c_weib C_lf_1 hc_pos G_loc hG_meas hG_loc hintr_mgf higherEmbed hwired n αs F_s

/-- **`ICNR3d` (`specSO4Reduced_of_nonPrimaryReflReduced` — Direct Weld into `IC-C5`):**
    Welds `Layer3BIdentityCoverNonPrimaryReflReducedHyp` directly into
    `Layer3BIdentityCoverSpecSO4ReducedHyp` with `hrefl_sc_asymp` and `hrefl_non18` both
    completely retired. -/
theorem specSO4Reduced_of_nonPrimaryReflReduced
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
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  specSO4Reduced_of_unifiedMinimal F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc K ν₀
    hK_top hν₀ hC₀ S hlaws ho4 hreal
    (unifiedMinimal_of_nonPrimaryReflReduced F_sc L F_faith hplaq hℓ M₁ β_cross δβ β_sc
      K ν₀ hK_top hC₀ S hlaws ho4 hreal hred)

/-- **`ICNR3e` (`unifiedClusterFree_of_nonPrimaryReflClusterFree` — Direct Weld into `IC-W1b`):**
    Discharges `hrefl_non18` in `Layer3BIdentityCoverUnifiedClusterFreeHyp` from
    `Layer3BIdentityCoverNonPrimaryReflClusterFreeHyp`. -/
theorem unifiedClusterFree_of_nonPrimaryReflClusterFree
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
    (hcf : Layer3BIdentityCoverNonPrimaryReflClusterFreeHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverUnifiedClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
      ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos,
    hG_meas, hG_loc, hintr_mgf, hwired,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_cf_core,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hcf
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos,
    hG_meas, hG_loc, hintr_mgf, ?_,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_cf_core,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩
  intro n αs _ F_s
  exact hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell F_sc L F_faith hplaq hℓ
    hγ_lf hM_mgf hr_uv M₁ β_cross δβ β_sc K hK_top base_renorm hZ_tr_lim hpoly L_weib p_uv
    hL_pos c_weib C_lf_1 hc_pos G_loc hG_meas hG_loc hintr_mgf higherEmbed hwired n αs F_s

/-- **`ICNR3f` (`j2_fourLayer_clayComplete4D_of_simplyConnected_nonPrimaryReflClusterFree`):**
    Feeds `unifiedClusterFree_of_nonPrimaryReflClusterFree` directly into `J2`
    (`spanningCutSet_fourLayer_clayComplete4D`). -/
theorem j2_fourLayer_clayComplete4D_of_simplyConnected_nonPrimaryReflClusterFree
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
    (hcf : Layer3BIdentityCoverNonPrimaryReflClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      unifiedClusterFree_of_nonPrimaryReflClusterFree (d_F := d_F) F_sc L F_faith hplaq hℓ
        M₁ β_cross δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hcf (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`ICNR3g` (`clayComplete4D_of_simplyConnected_nonPrimaryReflReduced`):**
    Delivers `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`,
    `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point `HasTubePolyBound 1`, and
    `MCTA4a` CFT / trace-anomaly exclusions from
    `Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp`. -/
theorem clayComplete4D_of_simplyConnected_nonPrimaryReflReduced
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
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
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
  clayComplete4D_of_simplyConnected_unifiedMinimal L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      unifiedMinimal_of_nonPrimaryReflReduced (d_F := d_F) F_sc L F_faith hplaq hℓ M₁ β_cross
        δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hred (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`ICNR3h` (`sun_clayComplete4D_of_nonPrimaryReflReduced` — `SU(n)`, `2 ≤ n`):**
    Specializes `clayComplete4D_of_simplyConnected_nonPrimaryReflReduced` to `SUNGroup n`. -/
theorem sun_clayComplete4D_of_nonPrimaryReflReduced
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
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp
      (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) ℓ_conf) :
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
  clayComplete4D_of_simplyConnected_nonPrimaryReflReduced
    (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn) rfl rfl hℓ
    hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hred

/-- **`ICNR3i` (`su3_clayComplete4D_of_nonPrimaryReflReduced` — QCD `SU(3)`):**
    Specializes `sun_clayComplete4D_of_nonPrimaryReflReduced` at `n = 3` (`SU3Group`). -/
theorem su3_clayComplete4D_of_nonPrimaryReflReduced
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤
      δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc₁
          m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁
              m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁))
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp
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
  sun_clayComplete4D_of_nonPrimaryReflReduced 3 (by decide) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
    hcold_sc hlayer2A_span hred

end ReflWiredPackageAndLayer3BWelds

/-! ## Section 4 (`ICNR4`): Constructive Non-Vacuity Tower `canonicalReflWiredTower4D` and
    Explicit `SUNGroup n` (`n ≥ 2`) / `SU3Group` Non-Zero Weyl Difference Witness -/

section CanonicalReflWiredNonVacuity

/-- Zero-shift `cellRefl0` reflection involution on displaced-plaquette words:
    flips `δ 0 ↦ -δ 0` on temporal plaquettes and `δ 0 ↦ 1 - δ 0` on spatial plaquettes. -/
def reflPlaqWordAt0 (w : DisplacedPlaqMonomial4D) : DisplacedPlaqMonomial4D :=
  w.map fun it ↦
    if it.2.1 = 0 ∨ it.2.2 = 0 then (Function.update it.1 0 (-it.1 0), it.2)
    else (Function.update it.1 0 (1 - it.1 0), it.2)

/-- Zero-shift `cellRefl0` reflection involution on closed-loop polynomials
    (`δ 0 ↦ 1 - δ 0`). -/
def reflClosedLoopPolyAt0 (p : ClosedLoopPoly4D) : ClosedLoopPoly4D :=
  p.map fun it ↦ (Function.update it.1 0 (1 - it.1 0), it.2.1.map icnrReflStep0, it.2.2)

private def decodeFigEightSpatial (p : ClosedLoopPoly4D) :
    Option (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  match p with
  | [(δ, [(a, true), (b, true), (a', false), (b', false),
          (d', true), (c, true), (d'', false), (c', false)], false)] =>
      if δ = 0 ∧ a = a' ∧ b = b' ∧ c = c' ∧ d' = d'' ∧
          a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d' ≠ 0 then
        some (a, b, c, d')
      else none
  | _ => none

private def decodeEmCovDerivSpatial (p : ClosedLoopPoly4D) :
    Option (Fin 4 × Fin 4 × Fin 4) :=
  match p with
  | [(δ, [(z1, true), (j, true), (z2, false), (j', false),
          (z3, true), (l, true), (k, true), (l', false), (k', false), (z4, false)], false)] =>
      if δ = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = 0 ∧
          j = j' ∧ k = k' ∧ l = l' ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 then
        some (j, k, l)
      else none
  | _ => none

/-- Canonical UV scaling exponent table: `4` on all primary curvature tags and spatial
    `figEightHead` loops, `5` on electric-magnetic `emCovDerivHead` loops, and `fullChanDim4D`
    elsewhere. -/
def canonicalReflWiredPUV (α : FullChannelIdx4D) : ℕ :=
  match α with
  | Sum.inl _ => 4
  | Sum.inr (Sum.inl w) => fullChanDim4D (embedPoly4D w)
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      match decodeFigEightSpatial p, decodeEmCovDerivSpatial p with
      | some _, _ => 4
      | none, some _ => 5
      | none, none => fullChanDim4D (embedLoopPoly4D p)
  | Sum.inr (Sum.inr (Sum.inr p)) => fullChanDim4D (embedAuxLoopPoly4D p)

private lemma reflPlaqWordAt0_laws
    {N : Fin 4 → ℕ} {G : Type*} [Group G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (w : DisplacedPlaqMonomial4D) :
    reflPlaqWordAt0 (reflPlaqWordAt0 w) = w ∧
    (reflPlaqWordAt0 w).length = w.length ∧
    plaqWordRadius (reflPlaqWordAt0 w) ≤ plaqWordRadius w + 1 ∧
    ∀ (x : Site4D N) (U : Link4D N → G),
      displacedPlaqMonomial s w (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqMonomial s (reflPlaqWordAt0 w) x U := by
  have hinv : reflPlaqWordAt0 (reflPlaqWordAt0 w) = w := by
    unfold reflPlaqWordAt0
    rw [List.map_map]
    refine (List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_).trans (List.map_id w)
    simp only [Function.comp_apply, id_eq]
    by_cases h0 : μ = 0 ∨ ν = 0 <;> simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true] <;>
    · funext α
      by_cases hα : α = 0
      · subst hα; simp
      · simp [hα]
  have hrad : plaqWordRadius (reflPlaqWordAt0 w) ≤ plaqWordRadius w + 1 := by
    clear hinv
    induction w with
    | nil => simp [reflPlaqWordAt0, plaqWordRadius]
    | cons it rest ih =>
        rcases it with ⟨δ, μ, ν⟩
        change max ((∑ α : Fin 4,
              ((if μ = 0 ∨ ν = 0 then (Function.update δ 0 (-δ 0), μ, ν)
                else (Function.update δ 0 (1 - δ 0), μ, ν)).1 α).natAbs) + 1)
              (plaqWordRadius (reflPlaqWordAt0 rest)) ≤
            max ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius rest) + 1
        have he_eq : (if μ = 0 ∨ ν = 0 then (Function.update δ 0 (-δ 0), μ, ν)
              else (Function.update δ 0 (1 - δ 0), μ, ν)).1 =
            (if μ = 0 ∨ ν = 0 then Function.update δ 0 (-δ 0)
              else Function.update δ 0 (1 - δ 0)) := by
          by_cases h0 : μ = 0 ∨ ν = 0 <;> simp [h0]
        rw [he_eq]
        have hstep : (∑ α : Fin 4,
              ((if μ = 0 ∨ ν = 0 then Function.update δ 0 (-δ 0)
                else Function.update δ 0 (1 - δ 0)) α).natAbs) ≤
            (∑ α : Fin 4, (δ α).natAbs) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)),
            ← Finset.add_sum_erase Finset.univ (fun α : Fin 4 ↦ (δ α).natAbs)
              (Finset.mem_univ (0 : Fin 4))]
          have her : (∑ α ∈ Finset.univ.erase (0 : Fin 4),
                ((if μ = 0 ∨ ν = 0 then Function.update δ 0 (-δ 0)
                  else Function.update δ 0 (1 - δ 0)) α).natAbs) =
              ∑ α ∈ Finset.univ.erase (0 : Fin 4), (δ α).natAbs :=
            Finset.sum_congr rfl fun α hα ↦ by
              have hne : α ≠ 0 := Finset.ne_of_mem_erase hα
              by_cases h0 : μ = 0 ∨ ν = 0 <;> simp [h0, hne]
          rw [her]
          by_cases h0 : μ = 0 ∨ ν = 0
          · simp only [h0, ↓reduceIte, Function.update_self, Int.natAbs_neg]; omega
          · simp only [h0, ↓reduceIte, Function.update_self]; omega
        exact max_le
          (Nat.add_le_add_right (hstep.trans (le_max_left _ _)) 1)
          (ih.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  refine ⟨hinv, by simp [reflPlaqWordAt0], hrad, fun x U ↦ ?_⟩
  unfold displacedPlaqMonomial reflPlaqWordAt0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  let y : Site4D N := x + idxSite N (Function.update δ 0 (-δ 0))
  have hcell_eq : cellRefl0 x + idxSite N δ = cellRefl0 y := by
    ext α
    by_cases hα : α = 0
    · subst hα
      dsimp only [y]
      simp only [cellRefl0, idxSite, Function.update_self, Pi.add_apply, Int.cast_neg]
      abel
    · simp [y, cellRefl0, idxSite, hα]
  by_cases h0 : μ = 0 ∨ ν = 0
  · simp only [h0, ↓reduceIte, hcell_eq]
    by_cases hμν : μ = ν
    · subst hμν; simp [orientedPlaqHolonomy4D]
    · rcases h0 with rfl | rfl
      · have hν : ν ≠ 0 := fun h ↦ hμν h.symm
        obtain ⟨h0ν, _, _, _⟩ := orientedPlaqHolonomy4D_refl_em_icnr U y hν one_ne_zero
          one_ne_zero
        rw [h0ν]
        have hc := hs_conj (U (y, 0))⁻¹ (orientedPlaqHolonomy4D U y ν 0)
        simp only [inv_inv] at hc
        rw [hc, orientedPlaqHolonomy4D_swap_inv U y 0 ν, hs_inv]
      · have hμ : μ ≠ 0 := hμν
        obtain ⟨_, hμ0, _, _⟩ := orientedPlaqHolonomy4D_refl_em_icnr U y hμ one_ne_zero
          one_ne_zero
        rw [hμ0]
        have hc := hs_conj (U (y, 0))⁻¹ (orientedPlaqHolonomy4D U y 0 μ)
        simp only [inv_inv] at hc
        rw [hc, orientedPlaqHolonomy4D_swap_inv U y μ 0, hs_inv]
  · simp only [h0, ↓reduceIte, hcell_eq]
    have hμ0 : μ ≠ 0 := fun h ↦ h0 (Or.inl h)
    have hν0 : ν ≠ 0 := fun h ↦ h0 (Or.inr h)
    obtain ⟨_, _, hsp_eq, _⟩ := orientedPlaqHolonomy4D_refl_em_icnr U y one_ne_zero hμ0 hν0
    have hy_sh : shiftSite4D y 0 = x + idxSite N (Function.update δ 0 (1 - δ 0)) := by
      ext α
      by_cases hα : α = 0
      · subst hα
        dsimp only [y]
        simp only [shiftSite4D, idxSite, Function.update_self, Pi.add_apply, Int.cast_sub,
          Int.cast_one, Int.cast_neg]
        abel
      · simp [y, shiftSite4D, idxSite, hα]
    rw [hsp_eq, hy_sh]

private lemma reflClosedLoopPolyAt0_laws
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) :
    reflClosedLoopPolyAt0 (reflClosedLoopPolyAt0 p) = p ∧
    (reflClosedLoopPolyAt0 p).length = p.length ∧
    loopPolyRadius (reflClosedLoopPolyAt0 p) ≤ loopPolyRadius p + 1 ∧
    ∀ (x : Site4D N) (U : Link4D N → G),
      closedLoopMonomial R p (cellRefl0 x) (reflLinkConfig0 U) =
        closedLoopMonomial R (reflClosedLoopPolyAt0 p) x U := by
  have hstep_site : ∀ (z : Site4D N) (st : Fin 4 × Bool),
      reflSite0 (stepSite4D z st) = stepSite4D (reflSite0 z) (icnrReflStep0 st) := by
    intro z ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · change reflSite0 (z - Pi.single 0 1) = reflSite0 z + Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
      · change reflSite0 (z + Pi.single 0 1) = reflSite0 z - Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir <;> ext ν <;> by_cases hν : ν = 0
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
  have hstep_link : ∀ (W : Link4D N → G) (z : Site4D N) (st : Fin 4 × Bool),
      stepLinkElem4D (reflLinkConfig0 W) z st =
        stepLinkElem4D W (reflSite0 z) (icnrReflStep0 st) := by
    intro W z ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · let w : Site4D N := z - Pi.single 0 1
        have heq : Function.update w 0 (-w 0 - 1) = reflSite0 z := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [w]; simp [reflSite0]
          · simp [w, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, 0))⁻¹ = W (reflSite0 z, 0)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, inv_inv]
        rw [heq]
      · let r : Site4D N := reflSite0 z - Pi.single 0 1
        have heq : Function.update z 0 (-z 0 - 1) = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [r]; simp [reflSite0]
          · simp [r, reflSite0, hν]
        change (reflLinkConfig0 W) (z, 0) = (W (r, 0))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
        rw [heq]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir
      · let w : Site4D N := z - Pi.single μ 1
        let r : Site4D N := reflSite0 z - Pi.single μ 1
        have heq : reflSite0 w = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; simp [w, r, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [w, r, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, μ))⁻¹ = (W (r, μ))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
        rw [heq]
      · change (reflLinkConfig0 W) (z, μ) = W (reflSite0 z, μ)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
  have hpath : ∀ (W : Link4D N → G) (z : Site4D N) (steps : List (Fin 4 × Bool)),
      pathHolonomy4D (reflLinkConfig0 W) z steps =
        pathHolonomy4D W (reflSite0 z) (steps.map icnrReflStep0) := by
    intro W z steps; induction steps generalizing z with
    | nil => rfl
    | cons st rest ih =>
        simp only [List.map_cons, pathHolonomy4D]
        rw [hstep_link W z st, ih (stepSite4D z st), hstep_site z st]
  have hdisp : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) =
        Function.update (netLoopDisp4D steps) 0 (-(netLoopDisp4D steps 0)) := by
    intro steps; induction steps with
    | nil =>
        funext ν; by_cases hν : ν = 0 <;> simp [netLoopDisp4D, hν]
    | cons st rest ih =>
        rcases st with ⟨μ, dir⟩
        simp only [List.map_cons, netLoopDisp4D, ih]
        by_cases hμ : μ = 0
        · subst hμ
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
        · simp only [icnrReflStep0, hμ, ↓reduceIte]
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
  have hdisp_iff : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) = 0 ↔ netLoopDisp4D steps = 0 := by
    intro steps; rw [hdisp steps]
    constructor
    · intro h
      funext ν; have hν := congrFun h ν
      by_cases h0 : ν = 0
      · subst h0; simpa using hν
      · simpa [h0] using hν
    · intro h; rw [h]; funext ν; by_cases h0 : ν = 0 <;> simp [h0]
  have hinv : reflClosedLoopPolyAt0 (reflClosedLoopPolyAt0 p) = p := by
    unfold reflClosedLoopPolyAt0
    rw [List.map_map]
    refine (List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_).trans (List.map_id p)
    simp only [Function.comp_apply, id_eq, List.map_map, Prod.mk.injEq, and_true]
    refine ⟨?_, (List.map_congr_left fun st _ ↦ icnrReflStep0_invol st).trans (List.map_id
      steps)⟩
    funext α; by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  have hrad : loopPolyRadius (reflClosedLoopPolyAt0 p) ≤ loopPolyRadius p + 1 := by
    clear hinv
    induction p with
    | nil => simp [reflClosedLoopPolyAt0, loopPolyRadius]
    | cons it rest ih =>
        rcases it with ⟨δ, steps, useIm⟩
        change max ((∑ α : Fin 4, (Function.update δ 0 (1 - δ 0) α).natAbs) +
              (steps.map icnrReflStep0).length + 1)
              (loopPolyRadius (reflClosedLoopPolyAt0 rest)) ≤
            max ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1)
              (loopPolyRadius rest) + 1
        rw [List.length_map]
        have hstep : (∑ α : Fin 4, (Function.update δ 0 (1 - δ 0) α).natAbs) ≤
            (∑ α : Fin 4, (δ α).natAbs) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)),
            ← Finset.add_sum_erase Finset.univ (fun α : Fin 4 ↦ (δ α).natAbs)
              (Finset.mem_univ (0 : Fin 4))]
          have her : (∑ α ∈ Finset.univ.erase (0 : Fin 4),
                (Function.update δ 0 (1 - δ 0) α).natAbs) =
              ∑ α ∈ Finset.univ.erase (0 : Fin 4), (δ α).natAbs :=
            Finset.sum_congr rfl fun α hα ↦ by simp [Finset.ne_of_mem_erase hα]
          rw [her, Function.update_self]; omega
        have hhead : (∑ α : Fin 4, (Function.update δ 0 (1 - δ 0) α).natAbs) +
            steps.length + 1 ≤ ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1) + 1 := by
          omega
        exact max_le
          (hhead.trans (Nat.add_le_add_right (le_max_left _ _) 1))
          (ih.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  refine ⟨hinv, by simp [reflClosedLoopPolyAt0], hrad, fun x U ↦ ?_⟩
  unfold closedLoopMonomial reflClosedLoopPolyAt0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  unfold closedLoopTraceObs
  have hsite : reflSite0 (cellRefl0 x + idxSite N δ) =
      x + idxSite N (Function.update δ 0 (1 - δ 0)) := by
    ext ν; by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, idxSite, Function.update_self, Pi.add_apply,
        Int.cast_sub, Int.cast_one]
      ring
    · simp [reflSite0, cellRefl0, idxSite, hν]
  by_cases hd0 : netLoopDisp4D steps = 0
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) = 0 := (hdisp_iff steps).mpr hd0
    simp only [hd0, hd0', ↓reduceIte, hpath, hsite]
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) ≠ 0 := mt (hdisp_iff steps).mp hd0
    simp only [hd0, hd0', ↓reduceIte]

private lemma canonicalReflWiredPUV_tag (t : CurvatureChannelTag4D) :
    canonicalReflWiredPUV (embedTag4D t) = 4 := by
  rfl

private lemma canonicalReflWiredPUV_loop (p : ClosedLoopPoly4D) :
    canonicalReflWiredPUV (embedLoopPoly4D p) =
      match decodeFigEightSpatial p, decodeEmCovDerivSpatial p with
      | some _, _ => 4
      | none, some _ => 5
      | none, none => fullChanDim4D (embedLoopPoly4D p) := by
  rfl

/-- Canonical constructive renormalization tower inhabiting `IsReflWiredRenormPackage4D` with
    physical inverse-spacing multipliers `(a_lat m)⁻¹ ^ (canonicalReflWiredPUV α)`. -/
def canonicalReflWiredTower4D
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) : CurvatureRenormTower4D where
  r_mix
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl w) => plaqWordRadius w + 1
    | Sum.inr (Sum.inr (Sum.inl p)) => max 12 (loopPolyRadius p + 1)
    | Sum.inr (Sum.inr (Sum.inr p)) => loopPolyRadius p + 1
  Z_0mp m := (a_lat m)⁻¹ ^ 4
  hZ_0mp_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_2pp_diag m := (a_lat m)⁻¹ ^ 4
  hZ_2pp_diag_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_2pp_off m := (a_lat m)⁻¹ ^ 4
  hZ_2pp_off_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_trace_mix _ := 1
  c_trace_sub _ := 0
  Z_curvQuad _ _ _ _ m := (a_lat m)⁻¹ ^ 4
  hZ_curvQuad_pos _ _ _ _ m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  curvQuadMix _ _ _ _ _ _ _ _ _ := 0
  c_curvQuad_trace _ _ _ _ _ := 0
  c_curvQuad_sub _ _ _ _ _ := 0
  Z_poly w m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedPoly4D w)
  hZ_poly_pos w m := pow_pos (inv_pos.mpr (ha_pos m)) _
  polyMix w _ := if w = reflPlaqWordAt0 w then [] else [(1, reflPlaqWordAt0 w)]
  hPolyMix_len := by
    intro w _ q hq
    by_cases hw : w = reflPlaqWordAt0 w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h] at hq; cases hq
    · simp only [hw, ↓reduceIte, List.mem_singleton] at hq
      subst hq; simp [reflPlaqWordAt0]
  hPolyMix_rad := by
    intro w _ q hq
    by_cases hw : w = reflPlaqWordAt0 w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h] at hq; cases hq
    · simp only [hw, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      exact (reflPlaqWordAt0_laws (G := SU2Group) (N := cube4 2) (s := fun _ ↦ 0)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl) w).2.2.1
  c_poly _ _ := 0
  Z_loopPoly p m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p)
  hZ_loopPoly_pos p m := pow_pos (inv_pos.mpr (ha_pos m)) _
  loopPolyMix p _ :=
    match decodeFigEightSpatial p, decodeEmCovDerivSpatial p with
    | some (a, b, c, d'), _ => figEightMix a b c d'
    | none, some (j, k, l) => emCovDerivMix j k l
    | none, none =>
        if p = reflClosedLoopPolyAt0 p then [] else [(1, reflClosedLoopPolyAt0 p)]
  hLoopPolyMix_rad := by
    intro p _ q hq
    have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo (N := cube4 2) su2FundRep
    change loopPolyRadius q.2 ≤ max 12 (loopPolyRadius p + 1)
    cases hf8 : decodeFigEightSpatial p with
    | some abcd =>
        rcases abcd with ⟨a, b, c, d'⟩
        simp only [hf8] at hq
        exact ((hloop.2.1 a b c d').2.2.2.1 q hq).2.trans (( by omega : 10 ≤ 12).trans
          (le_max_left 12 _))
    | none =>
        cases hem : decodeEmCovDerivSpatial p with
        | some jkl =>
            rcases jkl with ⟨j, k, l⟩
            simp only [hf8, hem] at hq
            exact ((hloop.2.2.2.1 j k l).2.2.2.1 q hq).2.trans (le_max_left 12 _)
        | none =>
            simp only [hf8, hem] at hq
            by_cases hp : p = reflClosedLoopPolyAt0 p
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hq; cases hq
            · simp only [hp, ↓reduceIte, List.mem_singleton] at hq
              subst hq
              exact ((reflClosedLoopPolyAt0_laws (N := cube4 2) su2FundRep p).2.2.1).trans
                (le_max_right 12 _)
  c_loopPoly _ _ := 0
  Z_auxLoop p m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedAuxLoopPoly4D p)
  hZ_auxLoop_pos p m := pow_pos (inv_pos.mpr (ha_pos m)) _
  auxLoopMix p _ :=
    if p = reflClosedLoopPolyAt0 p then [] else [(1, reflClosedLoopPolyAt0 p)]
  hAuxLoopMix_rad := by
    intro p _ q hq
    by_cases hp : p = reflClosedLoopPolyAt0 p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hq; cases hq
    · simp only [hp, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      exact (reflClosedLoopPolyAt0_laws (N := cube4 2) su2FundRep p).2.2.1
  c_auxLoop _ _ := 0

private def su2DiagI_icnr : SU2Group :=
  ⟨⟨!![Complex.I, 0; 0, -Complex.I], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by
      change (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      rw [Matrix.det_fin_two]
      simp⟩

private def icnrEmptyHigherEmbed :
    (Σ h : PEmpty, Fin (4 ^ PEmpty.elim h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) :=
  { toFun := fun u ↦ u.1.elim
    inj' := fun u ↦ u.1.elim }

local instance icnrTwoLoopTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (k : ℕ) :
    NeZero (twoLoopTorusSide M₁ K k) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩

/-- **`ICNR4` (`canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero`):**
    1. `canonicalReflWiredTower4D` + `canonicalReflWiredPUV` simultaneously inhabit
       `IsReflWiredRenormPackage4D`, `HasPolyBoundedRenormMultipliers4D`,
       `p_uv (.scalar0pp) = 4`, and `hp_loop_le` at `c_p_uv = 1`;
    2. Across all `SUNGroup n` with `2 ≤ n` (including `SU(2)` and QCD `SU(3)`) and all torus
       sides `2 ≤ M`, there exists an explicit gauge configuration `U_w` where
       `latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 1 2 3 0 U_w = 8` and
       `latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 2 3 1 0 U_w = 0`, and the centered
       rescaled Weyl reflection-pair difference `φ₁ - φ₂` is non-zero (`≠ 0`), proving zero
       mutual exclusion with `hw_floor` (`§9AV`). -/
theorem canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero
    (n : ℕ) (hn : 2 ≤ n) (M : ℕ) (hM : 2 ≤ M) :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ),
      canonicalReflWiredPUV (embedTag4D .scalar0pp) = 4 ∧
      (∀ p : ClosedLoopPoly4D,
        canonicalReflWiredPUV (embedLoopPoly4D p) ≤
          1 * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
      Tendsto
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1).Z_trace_mix
        atTop (𝓝 1) ∧
      HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
        (twoLoopSpacing ℓ_conf M₁)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1) ∧
      IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
        (twoLoopSpacing ℓ_conf M₁)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
        canonicalReflWiredPUV icnrEmptyHigherEmbed) ∧
    (∃ U_w : Link4D (cube4 M) → SUNGroup n,
      latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 1 2 3 0 U_w = 8 ∧
      latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 2 3 1 0 U_w = 0) ∧
    (∀ (β : ℝ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
      (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (m : ℕ),
      2 ≤ twoLoopTorusSide M₁ K m →
      idcSwitchLevel
        (riemLoopCenteredRenormTower4D
          (sunIsCompactConnectedSimpleLieGroup n hn).carrier
          (sunFaithfulGaugeCarrier n hn).rep (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn)
            β_cross δβ)
          (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
            (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
        (embedTag4D (.curvQuad 0 1 2 3)) ≤ m →
      ∃ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SUNGroup n,
        centredShiftScale (sunFaithfulGaugeCarrier n hn).wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
            canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
          β (cube4 (twoLoopTorusSide M₁ K m))
          (idcRawField (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn)
            ℓ_conf M₁ β_cross δβ K
            (riemLoopCenteredRenormTower4D
              (sunIsCompactConnectedSimpleLieGroup n hn).carrier
              (sunFaithfulGaugeCarrier n hn).rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn)
                β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) 0 U -
        centredShiftScale (sunFaithfulGaugeCarrier n hn).wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
            canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
          β (cube4 (twoLoopTorusSide M₁ K m))
          (idcRawField (sunIsCompactConnectedSimpleLieGroup n hn) (sunFaithfulGaugeCarrier n hn)
            ℓ_conf M₁ β_cross δβ K
            (riemLoopCenteredRenormTower4D
              (sunIsCompactConnectedSimpleLieGroup n hn).carrier
              (sunFaithfulGaugeCarrier n hn).rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule (SUNGroup n) (sunIsCompactConnectedSimpleLieGroup n hn)
                β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) 0 U ≠ 0) := by
  have hdec_f8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      decodeFigEightSpatial (figEightHead a b c d') = some (a, b, c, d') ∧
      decodeEmCovDerivSpatial (figEightHead a b c d') = none := by
    intro a b c d' ha hb hc hd'
    exact ⟨by simp [decodeFigEightSpatial, figEightHead, icnrPlaqSteps, ha, hb, hc, hd'],
      by simp [decodeEmCovDerivSpatial, figEightHead, icnrPlaqSteps]⟩
  have hdec_em : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
      decodeFigEightSpatial (emCovDerivHead j k l) = none ∧
      decodeEmCovDerivSpatial (emCovDerivHead j k l) = some (j, k, l) := by
    intro j k l hj hk hl
    exact ⟨by simp [decodeFigEightSpatial, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps],
      by simp [decodeEmCovDerivSpatial, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps,
        hj, hk, hl]⟩
  have hdec_f8_inv : ∀ (p : ClosedLoopPoly4D) (a b c d' : Fin 4),
      decodeFigEightSpatial p = some (a, b, c, d') →
      p = figEightHead a b c d' ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d' ≠ 0 := by
    intro p a b c d' h
    unfold decodeFigEightSpatial at h
    split at h
    · next δ a₁ b₁ a₂ b₂ d₁ c₁ d₂ c₂ =>
        split_ifs at h with hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, ha, hb, hc, hd'⟩
        exact ⟨rfl, ha, hb, hc, hd'⟩
    · cases h
  have hdec_em_inv : ∀ (p : ClosedLoopPoly4D) (j k l : Fin 4),
      decodeEmCovDerivSpatial p = some (j, k, l) →
      p = emCovDerivHead j k l ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 := by
    intro p j k l h
    unfold decodeEmCovDerivSpatial at h
    split at h
    · next δ z1 j1 z2 j2 z3 l1 k1 l2 k2 z4 =>
        split_ifs at h with hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hj, hk, hl⟩
        exact ⟨rfl, hj, hk, hl⟩
    · cases h
  have hraw_sun : ∀ (M' : ℕ), 2 ≤ M' →
      ∃ U_w : Link4D (cube4 M') → SUNGroup n,
        latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 1 2 3 0 U_w = 8 ∧
        latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 2 3 1 0 U_w = 0 := by
    intro M' hM'
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hij : i₀ < i₁ := by simp [i₀, i₁]
    let ι := embedSU2InSUN i₀ i₁ hij
    let U_w : Link4D (cube4 M') → SUNGroup n := fun e ↦
      if e = (0, 0) ∨ e = (0, 2) then ι su2DiagI_icnr else 1
    have hsh_ne : ∀ μ : Fin 4, shiftSite4D (0 : Site4D (cube4 M')) μ ≠ 0 := by
      intro μ heq
      rw [shiftSite4D_eq_add_single] at heq
      have hc := congrFun heq μ
      simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add] at hc
      change (1 : ZMod M') = 0 at hc
      have h10 := (ZMod.natCast_eq_zero_iff 1 M').mp ((Nat.cast_one (R := ZMod M')).trans hc)
      exact absurd (Nat.le_of_dvd one_pos h10) (by omega)
    have h01 : orientedPlaqHolonomy4D U_w 0 0 1 = ι su2DiagI_icnr := by
      unfold orientedPlaqHolonomy4D
      have hA : U_w (0, 0) = ι su2DiagI_icnr := by dsimp only [U_w]; simp
      have hB : U_w (shiftSite4D 0 0, 1) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 0)
      have hC : U_w (shiftSite4D 0 1, 0) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 1)
      have hD : U_w (0, 1) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> cases Prod.mk.inj h |>.2
      rw [hA, hB, hC, hD]; group
    have h23 : orientedPlaqHolonomy4D U_w 0 2 3 = ι su2DiagI_icnr := by
      unfold orientedPlaqHolonomy4D
      have hA : U_w (0, 2) = ι su2DiagI_icnr := by dsimp only [U_w]; simp
      have hB : U_w (shiftSite4D 0 2, 3) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 2)
      have hC : U_w (shiftSite4D 0 3, 2) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 3)
      have hD : U_w (0, 3) = 1 := by
        dsimp only [U_w]
        refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> cases Prod.mk.inj h |>.2
      rw [hA, hB, hC, hD]; group
    have h31 : orientedPlaqHolonomy4D U_w 0 3 1 = 1 := by
      unfold orientedPlaqHolonomy4D
      have hA : U_w (0, 3) = 1 := by
        dsimp only [U_w]; refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> cases Prod.mk.inj h |>.2
      have hB : U_w (shiftSite4D 0 3, 1) = 1 := by
        dsimp only [U_w]; refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 3)
      have hC : U_w (shiftSite4D 0 1, 3) = 1 := by
        dsimp only [U_w]; refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 1)
      have hD : U_w (0, 1) = 1 := by
        dsimp only [U_w]; refine ite_eq_right_iff.mpr ?_
        rintro (h | h) <;> cases Prod.mk.inj h |>.2
      rw [hA, hB, hC, hD]; group
    have h13 : orientedPlaqHolonomy4D U_w 0 1 3 = 1 := by
      rw [orientedPlaqHolonomy4D_swap_inv, h31, inv_one]
    have hval2 : latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 2 3 1 0 U_w = 0 := by
      unfold latticeCurvQuadRaw
      rw [h31, h13, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero]
    have h10 : orientedPlaqHolonomy4D U_w 0 1 0 = (ι su2DiagI_icnr)⁻¹ := by
      rw [orientedPlaqHolonomy4D_swap_inv, h01]
    have h32 : orientedPlaqHolonomy4D U_w 0 3 2 = (ι su2DiagI_icnr)⁻¹ := by
      rw [orientedPlaqHolonomy4D_swap_inv, h23]
    let R_n := (sunGaugeCarrier n hn).rep
    have hmat_diff : R_n.ρ (ι su2DiagI_icnr) - R_n.ρ (ι su2DiagI_icnr)⁻¹ =
        Matrix.diagonal (fun r : Fin n ↦
          if r = i₀ then 2 * Complex.I else if r = i₁ then -2 * Complex.I else 0) := by
      let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
      have hA00 : A 0 0 = Complex.I := rfl
      have hA01 : A 0 1 = 0 := rfl
      have hA10 : A 1 0 = 0 := rfl
      have hA11 : A 1 1 = -Complex.I := rfl
      have hstI' : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
      have hstI : star (-Complex.I) = Complex.I := by rw [star_neg, hstI', neg_neg]
      have hρ_pos : R_n.ρ (ι su2DiagI_icnr) = embedMat2x2 i₀ i₁ hij.ne A := rfl
      rw [R_n.ρ_inv, hρ_pos]
      ext r c
      rw [Matrix.sub_apply, Matrix.conjTranspose_apply, embedMat2x2_apply, embedMat2x2_apply,
        Matrix.diagonal_apply, hA00, hA01, hA10, hA11]
      by_cases hr0 : r = i₀
      · rw [hr0]
        by_cases hc0 : c = i₀
        · rw [hc0]; simp only [↓reduceIte, hstI']; ring
        · by_cases hc1 : c = i₁
          · rw [hc1]; simp only [↓reduceIte, hij.ne, hij.ne.symm, star_zero, sub_self]
          · simp only [↓reduceIte, hc0, hc1, Ne.symm hc0, star_zero, sub_self]
      · by_cases hr1 : r = i₁
        · rw [hr1]
          by_cases hc0 : c = i₀
          · rw [hc0]; simp only [↓reduceIte, hij.ne.symm, star_zero, sub_self]
          · by_cases hc1 : c = i₁
            · rw [hc1]; simp only [↓reduceIte, hij.ne.symm, hstI]; ring
            · simp only [↓reduceIte, hij.ne.symm, hc0, hc1, Ne.symm hc1, star_zero, sub_self]
        · by_cases hrc : r = c
          · rw [← hrc]; simp only [↓reduceIte, hr0, hr1, star_one, sub_self]
          · simp only [↓reduceIte, hr0, hr1, hrc, Ne.symm hrc, ite_self, star_zero, sub_self]
    have hval1 : latticeCurvQuadRaw (sunGaugeCarrier n hn).rep 0 1 2 3 0 U_w = 8 := by
      unfold latticeCurvQuadRaw
      rw [h01, h10, h23, h32]
      change -(((R_n.ρ (ι su2DiagI_icnr) - R_n.ρ (ι su2DiagI_icnr)⁻¹) *
          (R_n.ρ (ι su2DiagI_icnr) - R_n.ρ (ι su2DiagI_icnr)⁻¹)).trace).re = 8
      rw [hmat_diff, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ i₁⟩)]
      simp only [hij.ne.symm, ↓reduceIte]
      have hrest0 : (∑ x ∈ (Finset.univ.erase i₀).erase i₁,
          (if x = i₀ then 2 * Complex.I else if x = i₁ then -2 * Complex.I else 0) *
          (if x = i₀ then 2 * Complex.I else if x = i₁ then -2 * Complex.I else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx0, hx1]
      rw [hrest0, add_zero]
      have hsq : (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I) =
          (-8 : ℂ) := by
        calc (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I)
            = 8 * Complex.I ^ 2 := by ring
          _ = -8 := by rw [Complex.I_sq]; ring
      rw [hsq]
      norm_num
    exact ⟨U_w, hval1, hval2⟩
  refine ⟨?_, hraw_sun M hM, ?_⟩
  · intro G _ _ _ _ _ _ _ _ L d_F F_faith ℓ_conf hℓ M₁ _ K
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let P_can := canonicalReflWiredTower4D a_lat ha_pos
    let empEmb := icnrEmptyHigherEmbed
    have hp_le : ∀ p : ClosedLoopPoly4D,
        canonicalReflWiredPUV (embedLoopPoly4D p) ≤
          1 * (fullChanDim4D (embedLoopPoly4D p) + 1) := by
      intro p
      have h4 : 4 ≤ fullChanDim4D (embedLoopPoly4D p) := (fullChanDim4D_loop_ge_length p).2
      rw [canonicalReflWiredPUV_loop p]
      cases decodeFigEightSpatial p with
      | some _ => dsimp only; omega
      | none =>
          cases decodeEmCovDerivSpatial p with
          | some _ => dsimp only; omega
          | none => dsimp only; omega
    have hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
        a_lat P_can := by
      refine ⟨⟨1, 4, zero_le_one, fun m ↦ by
          dsimp [P_can, canonicalReflWiredTower4D]
          rw [abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) 4), one_mul]⟩,
        ⟨1, 4, zero_le_one, fun m ↦ by
          dsimp [P_can, canonicalReflWiredTower4D]
          rw [abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) 4), one_mul]⟩,
        ⟨1, 4, zero_le_one, fun m ↦ by
          dsimp [P_can, canonicalReflWiredTower4D]
          rw [abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) 4), one_mul]⟩,
        fun i j k l ↦ ⟨1, 4, zero_le_one, fun m ↦ by
          dsimp [P_can, canonicalReflWiredTower4D]
          simp only [abs_zero, Finset.sum_const_zero, add_zero]
          rw [abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) 4), one_mul]⟩,
        fun w ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
      · let C_w : ℝ := (max 1 (L.carrier.wilsonPlaq 1)) ^ w.length +
          ((P_can.polyMix w 0).map
            fun r ↦ |r.1| * (max 1 (L.carrier.wilsonPlaq 1)) ^ r.2.length).sum
        have hCw_nn : 0 ≤ C_w := by
          dsimp only [C_w]
          have h1 : 0 ≤ (max 1 (L.carrier.wilsonPlaq 1)) ^ w.length :=
            pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _
          have h2 : 0 ≤ ((P_can.polyMix w 0).map
              fun r ↦ |r.1| * (max 1 (L.carrier.wilsonPlaq 1)) ^ r.2.length).sum :=
            List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
              exact mul_nonneg (abs_nonneg _)
                (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
          linarith
        refine ⟨C_w, canonicalReflWiredPUV (embedPoly4D w), hCw_nn, fun m ↦ ?_⟩
        have hpm_eq : P_can.polyMix w m = P_can.polyMix w 0 := rfl
        have hZp_eq : P_can.Z_poly w m =
            (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedPoly4D w) := rfl
        rw [hpm_eq, hZp_eq, abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) _), mul_comm]
      · let C_p : ℝ := (max 1 (L.repDim : ℝ)) ^ p.length +
          ((P_can.loopPolyMix p 0).map
            fun r ↦ |r.1| * (max 1 (L.repDim : ℝ)) ^ r.2.length).sum
        have hCp_nn : 0 ≤ C_p := by
          dsimp only [C_p]
          have h1 : 0 ≤ (max 1 (L.repDim : ℝ)) ^ p.length :=
            pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _
          have h2 : 0 ≤ ((P_can.loopPolyMix p 0).map
              fun r ↦ |r.1| * (max 1 (L.repDim : ℝ)) ^ r.2.length).sum :=
            List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
              exact mul_nonneg (abs_nonneg _)
                (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
          linarith
        refine ⟨C_p, canonicalReflWiredPUV (embedLoopPoly4D p), hCp_nn, fun m ↦ ?_⟩
        have hlm_eq : P_can.loopPolyMix p m = P_can.loopPolyMix p 0 := rfl
        have hZl_eq : P_can.Z_loopPoly p m =
            (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p) := rfl
        rw [hlm_eq, hZl_eq, abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) _), mul_comm]
      · let C_p : ℝ := (max 1 (d_F : ℝ)) ^ p.length +
          ((P_can.auxLoopMix p 0).map
            fun r ↦ |r.1| * (max 1 (d_F : ℝ)) ^ r.2.length).sum
        have hCp_nn : 0 ≤ C_p := by
          dsimp only [C_p]
          have h1 : 0 ≤ (max 1 (d_F : ℝ)) ^ p.length :=
            pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _
          have h2 : 0 ≤ ((P_can.auxLoopMix p 0).map
              fun r ↦ |r.1| * (max 1 (d_F : ℝ)) ^ r.2.length).sum :=
            List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
              exact mul_nonneg (abs_nonneg _)
                (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
          linarith
        refine ⟨C_p, canonicalReflWiredPUV (embedAuxLoopPoly4D p), hCp_nn, fun m ↦ ?_⟩
        have ham_eq : P_can.auxLoopMix p m = P_can.auxLoopMix p 0 := rfl
        have hZa_eq : P_can.Z_auxLoop p m =
            (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedAuxLoopPoly4D p) := rfl
        rw [ham_eq, hZa_eq, abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) _), mul_comm]
    refine ⟨rfl, hp_le, tendsto_const_nhds, hpoly, ?_⟩
    refine
      { hp_curv_eq := fun _ _ _ _ ↦ rfl
        hcurv_bare_bdd := ⟨1, zero_le_one, fun a b c d' m ↦ by
          have hZc : P_can.Z_curvQuad a b c d' m = (a_lat m)⁻¹ ^ 4 := rfl
          have hMc : P_can.curvQuadMix a b c d' m = fun _ _ _ _ ↦ 0 := rfl
          rw [canonicalReflWiredPUV_tag, hZc, hMc]
          simp only [abs_zero, Finset.sum_const_zero, add_zero]
          rw [abs_of_pos (pow_pos (inv_pos.mpr (ha_pos m)) 4), inv_pow,
            mul_inv_cancel₀ (pow_ne_zero 4 (ha_pos m).ne')]⟩
        hmix_parity := fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
        hfig8_mix := fun a b c d' ha hb hc hd' m ↦ by
          dsimp only [P_can, canonicalReflWiredTower4D]
          rw [(hdec_f8 a b c d' ha hb hc hd').1]
        hp_fig8 := fun a b c d' ha hb hc hd' ↦ by
          rw [canonicalReflWiredPUV_loop, canonicalReflWiredPUV_tag,
            (hdec_f8 a b c d' ha hb hc hd').1]
        hfig8_bare_lo := ⟨1, one_pos, fun a b c d' _ _ _ _ m ↦ by
          have hZf : P_can.Z_loopPoly (figEightHead a b c d') m =
            (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D (figEightHead a b c d')) :=
            rfl
          rw [hZf, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ha_pos m).ne')]⟩
        hem_mix := fun j k l hj hk hl m ↦ by
          dsimp only [P_can, canonicalReflWiredTower4D]
          rw [(hdec_em j k l hj hk hl).1, (hdec_em j k l hj hk hl).2]
        hp_em := fun j k l hj hk hl ↦ by
          rw [canonicalReflWiredPUV_loop, canonicalReflWiredPUV_tag,
            (hdec_em j k l hj hk hl).1, (hdec_em j k l hj hk hl).2]
        hem_bare_lo := ⟨1, one_pos, fun j k l _ _ _ m ↦ by
          have hZe : P_can.Z_loopPoly (emCovDerivHead j k l) m =
            (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D (emCovDerivHead j k l)) :=
            rfl
          rw [hZe, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ha_pos m).ne')]⟩
        hinr_shift_refl := ?_ }
    let v_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) →
        Fin 4 → ℤ := fun s ↦
      match s with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl p) =>
          match decodeFigEightSpatial p with
          | some _ => Pi.single 0 1
          | none => 0
      | Sum.inr (Sum.inr _) => 0
    refine ⟨v_inr, fun s ↦ Eventually.of_forall fun m x U ↦ ?_⟩
    have hθ1 : kroneckerThetaSign empEmb (Sum.inr s) = 1 := by
      unfold kroneckerThetaSign
      simp
    rw [hθ1, one_mul]
    have hidx0 : idxSite (cube4 (twoLoopTorusSide M₁ K m)) 0 = 0 :=
      funext fun _ ↦ by simp [idxSite]
    rcases s with w | (p | p)
    · dsimp only [icnrInrCombo, v_inr, P_can, canonicalReflWiredTower4D]
      rw [hidx0, add_zero]
      have hpw := reflPlaqWordAt0_laws (N := cube4 (twoLoopTorusSide M₁ K m))
        L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv w
      unfold displacedPlaqCombo
      by_cases hw : w = reflPlaqWordAt0 w
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
        simp only [List.map_nil, List.sum_nil, add_zero]
        have h2 := hpw.2.2.2 x U
        rwa [← hw] at h2
      · simp only [hw, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          one_mul, add_zero]
        have h1 := hpw.2.2.2 x U
        have h2 := (reflPlaqWordAt0_laws (N := cube4 (twoLoopTorusSide M₁ K m))
          L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv (reflPlaqWordAt0 w)).2.2.2 x U
        rw [hpw.1] at h2
        rw [h1, h2, add_comm]
    · dsimp only [icnrInrCombo, v_inr, P_can, canonicalReflWiredTower4D]
      have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo
        (N := cube4 (twoLoopTorusSide M₁ K m)) L.carrier.rep
      cases hf8 : decodeFigEightSpatial p with
      | some abcd =>
          rcases abcd with ⟨a, b, c, d'⟩
          obtain ⟨hp_eq, ha, hb, hc, hd'⟩ := hdec_f8_inv p a b c d' hf8
          subst hp_eq
          have hidx1 : x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (Pi.single 0 1) =
              shiftSite4D x 0 := by
            rw [shiftSite4D_eq_add_single]
            congr 1; funext ν
            by_cases hν : ν = 0
            · subst hν; simp [idxSite]
            · simp [idxSite, hν]
          rw [hidx1, (hloop.2.1 a b c d').2.2.2.2 _ _, (hloop.2.1 a b c d').2.2.2.2 _ _]
          exact (latticeCurvQuadRaw_electric_and_magnetic_cellRefl0 L.carrier.rep x U).2
            ha hb hc hd'
      | none =>
          rw [hidx0, add_zero]
          cases hem : decodeEmCovDerivSpatial p with
          | some jkl =>
              rcases jkl with ⟨j, k, l⟩
              obtain ⟨hp_eq, hj, hk, hl⟩ := hdec_em_inv p j k l hem
              subst hp_eq
              rw [(hloop.2.2.2.1 j k l).2.2.2.2 _ _, (hloop.2.2.2.1 j k l).2.2.2.2 _ _]
              exact hloop.2.2.2.2.2.2 hj hk hl x U
          | none =>
              have hlp := reflClosedLoopPolyAt0_laws
                (N := cube4 (twoLoopTorusSide M₁ K m)) L.carrier.rep p
              unfold closedLoopPolyCombo
              by_cases hp : p = reflClosedLoopPolyAt0 p
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
                simp only [List.map_nil, List.sum_nil, add_zero]
                have h2 := hlp.2.2.2 x U
                rwa [← hp] at h2
              · simp only [hp, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, one_mul, add_zero]
                have h1 := hlp.2.2.2 x U
                have h2 := (reflClosedLoopPolyAt0_laws
                  (N := cube4 (twoLoopTorusSide M₁ K m)) L.carrier.rep
                  (reflClosedLoopPolyAt0 p)).2.2.2 x U
                rw [hlp.1] at h2
                rw [h1, h2, add_comm]
    · dsimp only [icnrInrCombo, v_inr, P_can, canonicalReflWiredTower4D]
      rw [hidx0, add_zero]
      have hlp := reflClosedLoopPolyAt0_laws
        (N := cube4 (twoLoopTorusSide M₁ K m)) F_faith.rep p
      unfold closedLoopPolyCombo
      by_cases hp : p = reflClosedLoopPolyAt0 p
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        simp only [List.map_nil, List.sum_nil, add_zero]
        have h2 := hlp.2.2.2 x U
        rwa [← hp] at h2
      · simp only [hp, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          one_mul, add_zero]
        have h1 := hlp.2.2.2 x U
        have h2 := (reflClosedLoopPolyAt0_laws
          (N := cube4 (twoLoopTorusSide M₁ K m)) F_faith.rep
          (reflClosedLoopPolyAt0 p)).2.2.2 x U
        rw [hlp.1] at h2
        rw [h1, h2, add_comm]
  · intro β ℓ_conf hℓ M₁ _ β_cross δβ K m hMm hsw
    let L_n := sunIsCompactConnectedSimpleLieGroup n hn
    let F_n := sunFaithfulGaugeCarrier n hn
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let P_can := canonicalReflWiredTower4D a_lat ha_pos
    let base_rl := riemLoopCenteredRenormTower4D L_n.carrier F_n.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule (SUNGroup n) L_n β_cross δβ) P_can
    have hrl := riemLoopCenteredRenormTower4D_laws L_n.carrier F_n.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule (SUNGroup n) L_n β_cross δβ) P_can
      (fun j ↦ rescaledCubeField L_n.carrier
        (canonicalCubeScale (killingRatio L_n) a_lat j)
        (twoLoopBetaSchedule (SUNGroup n) L_n β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j)))
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L_n.carrier _ _ _ x).1)
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L_n.carrier _ _ _ x).2)
    have hsw2 : idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 2 3 1)) ≤ m := hsw
    obtain ⟨U_w, hw1, hw2⟩ := hraw_sun (twoLoopTorusSide M₁ K m) hMm
    let U_flat : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SUNGroup n := fun _ ↦ 1
    have hf1 : latticeCurvQuadRaw L_n.carrier.rep 0 1 2 3 0 U_flat = 0 := by
      unfold latticeCurvQuadRaw orientedPlaqHolonomy4D
      dsimp only [U_flat]
      simp only [inv_one, mul_one, sub_self, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re, neg_zero]
    have hf2 : latticeCurvQuadRaw L_n.carrier.rep 0 2 3 1 0 U_flat = 0 := by
      unfold latticeCurvQuadRaw orientedPlaqHolonomy4D
      dsimp only [U_flat]
      simp only [inv_one, mul_one, sub_self, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re, neg_zero]
    let Z_m : ℝ := (a_lat m)⁻¹ ^ 4
    have hZm_pos : 0 < Z_m := pow_pos (inv_pos.mpr (ha_pos m)) 4
    have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
    have hs_fn_cont : Continuous F_n.wilsonPlaq := continuous_charPlaq (SUNGroup n) F_n.rep
    have hZ_riem : ∀ i j k l : Fin 4,
        riemSymCurvZ P_can.Z_curvQuad i j k l m = Z_m := fun i j k l ↦ by
      unfold riemSymCurvZ; dsimp only [P_can, canonicalReflWiredTower4D, Z_m]; ring
    have hM_riem : ∀ i j k l a b c d' : Fin 4,
        riemSymCurvMix P_can.curvQuadMix i j k l m a b c d' = 0 := fun _ _ _ _ _ _ _ _ ↦ by
      unfold riemSymCurvMix; dsimp only [P_can, canonicalReflWiredTower4D]; ring
    have hφ_eval : ∀ (i j k l : Fin 4),
        idcSwitchLevel base_rl (embedTag4D (.curvQuad i j k l)) ≤ m →
        ∀ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SUNGroup n,
          centredShiftScale F_n.wilsonPlaq
              (1 * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)))
              β (cube4 (twoLoopTorusSide M₁ K m))
              (idcRawField L_n F_n ℓ_conf M₁ β_cross δβ K base_rl
                canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) m) 0 U =
            Z_m * centredShiftScale F_n.wilsonPlaq 1 β
              (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw L_n.carrier.rep i j k l) 0 U := by
      intro i j k l hsw_t U
      have hraw_eq : idcRawField L_n F_n ℓ_conf M₁ β_cross δβ K base_rl
          canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) m =
          fun y W ↦ (a_lat m ^ 4 * Z_m) *
            (latticeCurvQuadRaw L_n.carrier.rep i j k l y W -
              Z_m⁻¹ * base_rl.c_curvQuad_sub i j k l m) := by
        funext y W
        unfold idcRawField
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_t h, hrl.1, canonicalReflWiredPUV_tag]
        simp only [latticeChannelObs4D]
        change a_lat m ^ 4 *
            (riemSymCurvZ P_can.Z_curvQuad i j k l m *
              latticeCurvQuadRaw L_n.carrier.rep i j k l y W +
            (∑ a, ∑ b, ∑ c, ∑ d',
              riemSymCurvMix P_can.curvQuadMix i j k l m a b c d' *
                latticeCurvQuadRaw L_n.carrier.rep a b c d' y W) +
            0 * _ - base_rl.c_curvQuad_sub i j k l m) = _
        simp_rw [hZ_riem, hM_riem, zero_mul, Finset.sum_const_zero, add_zero]
        field_simp [hZm_pos.ne']
      rw [hraw_eq, canonicalReflWiredPUV_tag,
        centredShiftScale_affine_icnr hs_fn_cont
          (1 * (a_lat m)⁻¹ ^ 4) β (a_lat m ^ 4 * Z_m) _
          (latticeCurvQuadRaw L_n.carrier.rep i j k l)
          (continuous_latticeCurvQuadRaw_zero_icnr L_n.carrier.rep i j k l)]
      have hc : (1 * (a_lat m)⁻¹ ^ 4) * (a_lat m ^ 4 * Z_m) = Z_m := by
        rw [one_mul, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 ha_ne), one_mul]
      rw [hc]
    by_contra hall_zero
    push Not at hall_zero
    have he1 := hall_zero U_w
    have he2 := hall_zero U_flat
    rw [hφ_eval 0 1 2 3 hsw U_w, hφ_eval 0 2 3 1 hsw2 U_w] at he1
    rw [hφ_eval 0 1 2 3 hsw U_flat, hφ_eval 0 2 3 1 hsw2 U_flat] at he2
    unfold centredShiftScale aff at he1 he2
    change latticeCurvQuadRaw L_n.carrier.rep 0 1 2 3 0 U_w = 8 at hw1
    change latticeCurvQuadRaw L_n.carrier.rep 0 2 3 1 0 U_w = 0 at hw2
    rw [hw1, hw2] at he1
    rw [hf1, hf2] at he2
    have hdiff_Z : Z_m * 8 = 0 := by linarith
    nlinarith

end CanonicalReflWiredNonVacuity

end

end Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
