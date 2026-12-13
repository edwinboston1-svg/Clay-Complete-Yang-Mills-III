/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# All-Channel Asymptotic Reflection Algebra, Covariant Time-Derivative Remainder, Positive-Half
  Bare Reflection Positivity, and `SU(N)` `4 × 4` `.curvQuad` Gram Dominance
  (`Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D`, `IC-R1`–`IC-R4`)

Staked in `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C–9G, 9Y.8, 9AS, 9AV, and 9BL (Wave-5 All-Channel Reflection & `.curvQuad` Gram
Synthesis).

## What this file proves

- **`IC-R1a` (`reflStep0`, `reflDisp0`, `reflClosedLoopPoly0`,
  `pathHolonomy4D_reflLinkConfig0`, `closedLoopMonomial_cellRefl0`):**
  Proves exact finite-torus `cellRefl0` reflection identities (`0` open hypotheses) for arbitrary
  directed lattice walks `pathHolonomy4D`, real/imaginary trace factors `closedLoopTraceObs`, and
  multi-loop monomials `closedLoopMonomial`, together with strict involutivity and radius/activity
  invariance of `reflClosedLoopPoly0`.
- **`IC-R1b` (`lollipopSteps`, `parTransSpatialPlaq`, `curvQuadParTrans`, `curvQuadCovDerivRem`,
  `latticeCurvQuadRaw_electricMagnetic_cellRefl0`, `su2_curvQuadCovDerivRem_nonzero_witness`):**
  Proves (`0` open hypotheses) the exact `§9AV` electric-magnetic reflection identity
  `(-1) * latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U) =
   curvQuadParTrans R j k l x U =
   latticeCurvQuadRaw R 0 j k l x U + curvQuadCovDerivRem R j k l x U`,
  realizes `parTransSpatialPlaq` as the 6-link closed lollipop loop `pathHolonomy4D U x
  (lollipopSteps k l)` (`netLoopDisp4D = 0`), proves gauge invariance, shift covariance,
  `SiteNear4D N 2`-locality, uniform bound `≤ 8 * d`, flat/static vanishing, and exhibits an
  explicit `SU(2)` configuration on `cube4 4` where `latticeCurvQuadRaw = 0` while
  `curvQuadCovDerivRem = -8 ≠ 0` (kernel proof of `§9AV`).
- **`IC-R1c` (`siteShiftAvg`, `siteShiftReflRem`,
  `bare_positiveHalf_reflection_positivity_and_lip_shift_bound`):**
  Proves (`0` reflection-symmetry hypotheses) that any continuous `r_loc`-local lattice observable
  (including bare un-symmetrized `latticeCurvQuadRaw 0 b c d`) has `≥ 0` half-integer
  link-reflected quadratic form on test functions supported strictly in `{v_0 ≥ δ_supp > 0}` once
  `((r_loc + 1 : ℕ) : ℝ) * a ≤ δ_supp` and `R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a`, and
  bounds the smeared `siteShiftAvg`-minus-raw `latticeMixedSchwinger` discrepancy by an explicit
  `O(a_m)` Schwartz Lipschitz shift bound (`→ 0` as `a_m → 0`).
- **`IC-R1d` (`canonicalReflShift4D`, `hrefl_sc_asymp_of_shift_and_rem_shell_decay`):**
  Decomposes `cellRefl0SymPartner θ φ = siteShiftAvg v φ + siteShiftReflRem θ v φ` (concrete
  definitions, zero free remainder variables) and telescopes `n`-point mixed correlations to
  discharge `hrefl_sc_asymp` across **all** `FullChannelIdx4D` tuples without `hshift_refl_raw`
  whenever non-exact single-slot remainders decay on `offDiagShell4D`.
- **`IC-R2` (`Layer3BIdentityCoverAllChanReflClusterFreeHyp`,
  `Layer3BIdentityCoverAllChanReflMinimalHyp`,
  `unifiedClusterFree_of_allChanReflClusterFree`, `unifiedMinimal_of_allChanReflMinimal`):**
  Upgrades `IC-W1b` and `IC-W1c` by eliminating `hrefl_sc_asymp` completely: off-diagonal shell
  bounds are derived automatically from `hintr_mgf` + `HasPolyBoundedRenormMultipliers4D` via
  `mcJointWeibull_shell_and_e0prime_of_annulus_mgf`, Primary-18 slots have `siteShiftReflRem = 0`
  identically, and `¬ IsPrimary18Channel4D` slots reduce to single-slot `siteShiftReflRem` shell
  decay `ε_rem → 0`.
- **`IC-R3` (`sunCurvQuadQuadrupoleObs`, `sunPrimaryFourObs`,
  `sun_allCoupling_fourSector_strict_gram_dominance`):**
  Extends `sunPrimaryThreeObs` (`IC-W2b4`) with the concrete `.curvQuad` quadrupole observable
  `(F_{02}^2 + F_{12}^2) - (F_{03}^2 + F_{13}^2)` on `SUNGroup n` (`∀ n ≥ 2`, `∀ M ≥ 2`, `∀ β : ℝ`),
  proving exact zero means, exact zero `12/12` off-diagonal covariances, C-even charge-conjugation
  invariance, strict diagonal positivity (`= 16` witness on `Φ 3`), and strict `4 × 4` Gram
  diagonal dominance (`0` open hypotheses).
- **`IC-R4` (`j2_fourLayer_clayComplete4D_of_simplyConnected_allChanReflClusterFree`,
  `clayComplete4D_of_simplyConnected_allChanReflMinimal`,
  `sun_clayComplete4D_of_allChanReflMinimal`, `su3_clayComplete4D_of_allChanReflMinimal`):**
  Welds `IC-R2` directly into `J2` and `IC-C5` across all simply-connected `(G, L)`, `SUNGroup n`
  (`∀ n ≥ 2`), and QCD `SU3Group`.

## What this file does not prove

- `(UNB)` (`swapDefect4D ≤ 1 / 80` along the faithful two-loop schedule) is not proved.
- `hoffB`, `hseq`, and `hmgf` (Layer-2A UV polymer / MGF inputs) are not proved.
- Per `§9AV` (`5cd73c068e`), exact single-site `hshift_refl_raw` across every channel (`IC-S4a` /
  `IC-C5'`) and `hw_floor` exclude each other on electric-magnetic `.curvQuad` tags (confirmed in
  Lean by `su2_curvQuadCovDerivRem_nonzero_witness`). This module **never** invokes
  `hshift_refl_raw`, `IC-S4a`, or `IC-C5'`; single-slot `siteShiftReflRem` off-diagonal shell decay
  on `¬ IsPrimary18Channel4D`, intrinsic `(2 * R_m + 1)`-collar Weibull MGF, Ward/OPE continuum
  limits, `h0mp`/`hst`/`hw_floor`, and Gram bounds remain explicit in
  `Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp`.
- The four-dimensional continuum Yang–Mills mass gap is not proved unconditionally.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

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
open Aperanton.OffDiagTubePolyBoundAndLocality4D Aperanton.OffDiagOSWightmanWeld4D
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

/-! ## Section 1 (`IC-R1`): All-Channel `cellRefl0` Reflection Algebra, `§9AV` Covariant
    Time-Derivative Remainder, and Positive-Half Bare Reflection Positivity -/

section AllChannelReflectionAlgebra

/-- Time-reflection of a directed lattice step `(μ, dir)`: reverses temporal direction `μ = 0` and
    leaves spatial directions `μ ≠ 0` unchanged. -/
def reflStep0 (st : Fin 4 × Bool) : Fin 4 × Bool :=
  if st.1 = 0 then (0, !st.2) else st

@[simp]
private lemma reflStep0_invol (st : Fin 4 × Bool) : reflStep0 (reflStep0 st) = st := by
  rcases st with ⟨μ, dir⟩
  by_cases hμ : μ = 0
  · subst hμ; simp [reflStep0]
  · simp [reflStep0, hμ]

/-- Time-reflection of an integer lattice displacement `δ : Fin 4 → ℤ`: negates `δ 0` and fixes
    spatial components `δ μ` (`μ ≠ 0`). -/
def reflDisp0 (δ : Fin 4 → ℤ) : Fin 4 → ℤ :=
  Function.update δ 0 (-δ 0)

@[simp]
private lemma reflDisp0_invol (δ : Fin 4 → ℤ) : reflDisp0 (reflDisp0 δ) = δ := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ; simp [reflDisp0]
  · simp [reflDisp0, hμ]

/-- Time-reflection involution on closed-loop curvature polynomials `ClosedLoopPoly4D`. -/
def reflClosedLoopPoly0 (p : ClosedLoopPoly4D) : ClosedLoopPoly4D :=
  p.map fun it ↦ (reflDisp0 it.1, it.2.1.map reflStep0, it.2.2)

private lemma reflSite0_stepSite4D {N : Fin 4 → ℕ} (z : Site4D N) (st : Fin 4 × Bool) :
    reflSite0 (stepSite4D z st) = stepSite4D (reflSite0 z) (reflStep0 st) := by
  rcases st with ⟨μ, dir⟩
  by_cases hμ : μ = 0
  · subst hμ
    cases dir
    · have hrf : reflStep0 (0, false) = (0, true) := rfl
      rw [hrf]
      change reflSite0 (z - Pi.single 0 1) = reflSite0 z + Pi.single 0 1
      unfold reflSite0
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
        ring
      · simp [hν]
    · have hrf : reflStep0 (0, true) = (0, false) := rfl
      rw [hrf]
      change reflSite0 (z + Pi.single 0 1) = reflSite0 z - Pi.single 0 1
      unfold reflSite0
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        ring
      · simp [hν]
  · have hrf : reflStep0 (μ, dir) = (μ, dir) := by simp [reflStep0, hμ]
    rw [hrf]
    cases dir
    · change reflSite0 (z - Pi.single μ 1) = reflSite0 z - Pi.single μ 1
      unfold reflSite0
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [hν]
    · change reflSite0 (z + Pi.single μ 1) = reflSite0 z + Pi.single μ 1
      unfold reflSite0
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [hν]

private lemma stepLinkElem4D_reflLinkConfig0 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (z : Site4D N) (st : Fin 4 × Bool) :
    stepLinkElem4D (reflLinkConfig0 U) z st =
      stepLinkElem4D U (reflSite0 z) (reflStep0 st) := by
  rcases st with ⟨μ, dir⟩
  by_cases hμ : μ = 0
  · subst hμ
    cases dir
    · let w : Site4D N := z - Pi.single 0 1
      have heq : Function.update w 0 (-w 0 - 1) = reflSite0 z := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          dsimp only [w]
          simp only [Function.update_self, reflSite0, Pi.sub_apply, Pi.single_eq_same]
          ring
        · simp [w, reflSite0, hν]
      change ((reflLinkConfig0 U) (w, 0))⁻¹ = U (reflSite0 z, 0)
      simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, inv_inv]
      rw [heq]
    · let r : Site4D N := reflSite0 z - Pi.single 0 1
      have heq : Function.update z 0 (-z 0 - 1) = r := by
        ext ν
        by_cases hν : ν = 0
        · subst hν
          dsimp only [r]
          simp only [Function.update_self, reflSite0, Pi.sub_apply, Pi.single_eq_same]
        · simp [r, reflSite0, hν]
      change (reflLinkConfig0 U) (z, 0) = (U (r, 0))⁻¹
      simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
      rw [heq]
  · have hrf : reflStep0 (μ, dir) = (μ, dir) := by simp [reflStep0, hμ]
    rw [hrf]
    cases dir
    · let w : Site4D N := z - Pi.single μ 1
      let r : Site4D N := reflSite0 z - Pi.single μ 1
      have heq : reflSite0 w = r := by
        ext ν
        by_cases hν : ν = 0
        · subst hν; simp [w, r, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
        · simp [w, r, reflSite0, hν]
      change ((reflLinkConfig0 U) (w, μ))⁻¹ = (U (r, μ))⁻¹
      simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
      rw [heq]
    · change (reflLinkConfig0 U) (z, μ) = U (reflSite0 z, μ)
      simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]

private lemma netLoopDisp4D_map_reflStep0 (steps : List (Fin 4 × Bool)) :
    netLoopDisp4D (steps.map reflStep0) = reflDisp0 (netLoopDisp4D steps) := by
  induction steps with
  | nil =>
      funext ν
      by_cases hν : ν = 0 <;> simp [netLoopDisp4D, reflDisp0, hν]
  | cons st rest ih =>
      rcases st with ⟨μ, dir⟩
      simp only [List.map_cons, netLoopDisp4D, ih]
      unfold reflStep0 reflDisp0
      by_cases hμ : μ = 0
      · subst hμ
        cases dir
        · funext ν
          by_cases hν : ν = 0
          · subst hν
            simp only [↓reduceIte, Bool.not_false, Bool.false_eq_true, Function.update_self,
              Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
            ring
          · simp [hν]
        · funext ν
          by_cases hν : ν = 0
          · subst hν
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Function.update_self,
              Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
            ring
          · simp [hν]
      · simp only [hμ, ↓reduceIte]
        cases dir <;> funext ν <;> by_cases hν : ν = 0
        · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
        · simp [hν]
        · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
        · simp [hν]

private lemma netLoopDisp4D_map_reflStep0_eq_zero_iff (steps : List (Fin 4 × Bool)) :
    netLoopDisp4D (steps.map reflStep0) = 0 ↔ netLoopDisp4D steps = 0 := by
  rw [netLoopDisp4D_map_reflStep0]
  constructor
  · intro h
    have h2 := congrArg reflDisp0 h
    rw [reflDisp0_invol] at h2
    refine h2.trans ?_
    funext ν; by_cases hν : ν = 0 <;> simp [reflDisp0, hν]
  · intro h
    rw [h]
    funext ν; by_cases hν : ν = 0 <;> simp [reflDisp0, hν]

/-- **`IC-R1a` Part 1 (`pathHolonomy4D_reflLinkConfig0` — zero open hypotheses):**
    Exact finite-torus reflection law for directed lattice walks of arbitrary length:
    evaluating `pathHolonomy4D` on `reflLinkConfig0 U` from `z` equals `pathHolonomy4D` on `U` from
    `reflSite0 z` along `steps.map reflStep0`. -/
theorem pathHolonomy4D_reflLinkConfig0
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (z : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (reflLinkConfig0 U) z steps =
      pathHolonomy4D U (reflSite0 z) (steps.map reflStep0) := by
  induction steps generalizing z with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.map_cons, pathHolonomy4D]
      rw [stepLinkElem4D_reflLinkConfig0 U z st, ih (stepSite4D z st), reflSite0_stepSite4D z st]

/-- **`IC-R1a` Part 2 (`closedLoopMonomial_cellRefl0` — zero open hypotheses):**
    Exact `cellRefl0` reflection law for `closedLoopTraceObs` and `closedLoopMonomial`, together
    with involutivity and length/radius/activity preservation of `reflClosedLoopPoly0`. -/
theorem closedLoopMonomial_cellRefl0
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial R p (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopMonomial R (reflClosedLoopPoly0 p) (shiftSite4D x 0) U ∧
    reflClosedLoopPoly0 (reflClosedLoopPoly0 p) = p ∧
    (reflClosedLoopPoly0 p).length = p.length ∧
    loopPolyRadius (reflClosedLoopPoly0 p) = loopPolyRadius p ∧
    (IsActiveClosedLoopPoly4D (reflClosedLoopPoly0 p) ↔ IsActiveClosedLoopPoly4D p) := by
  have hsite : ∀ δ : Fin 4 → ℤ,
      reflSite0 (cellRefl0 x + idxSite N δ) = shiftSite4D x 0 + idxSite N (reflDisp0 δ) := by
    intro δ
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, shiftSite4D, reflDisp0, idxSite, Function.update_self,
        Pi.add_apply, Int.cast_neg]
      ring
    · simp [reflSite0, cellRefl0, shiftSite4D, reflDisp0, idxSite, hν]
  have htrace : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      closedLoopTraceObs R δ steps useIm (cellRefl0 x) (reflLinkConfig0 U) =
        closedLoopTraceObs R (reflDisp0 δ) (steps.map reflStep0) useIm (shiftSite4D x 0) U := by
    intro δ steps useIm
    unfold closedLoopTraceObs
    by_cases h0 : netLoopDisp4D steps = 0
    · have h0' : netLoopDisp4D (steps.map reflStep0) = 0 :=
        (netLoopDisp4D_map_reflStep0_eq_zero_iff steps).mpr h0
      simp only [h0, h0', ↓reduceIte]
      rw [pathHolonomy4D_reflLinkConfig0, hsite δ]
    · have h0' : netLoopDisp4D (steps.map reflStep0) ≠ 0 :=
        mt (netLoopDisp4D_map_reflStep0_eq_zero_iff steps).mp h0
      simp only [h0, h0', ↓reduceIte]
  have hinv : reflClosedLoopPoly0 (reflClosedLoopPoly0 p) = p := by
    unfold reflClosedLoopPoly0
    rw [List.map_map]
    refine (List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_).trans (List.map_id p)
    simp only [Function.comp_apply, id_eq, reflDisp0_invol, List.map_map]
    congr 2
    exact (List.map_congr_left fun st _ ↦ reflStep0_invol st).trans (List.map_id steps)
  have hrad : loopPolyRadius (reflClosedLoopPoly0 p) = loopPolyRadius p := by
    unfold loopPolyRadius reflClosedLoopPoly0
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
    simp only [Function.comp_apply, List.length_map]
    have hsum : (∑ μ : Fin 4, (reflDisp0 δ μ).natAbs) = ∑ μ : Fin 4, (δ μ).natAbs := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases hμ : μ = 0
      · subst hμ; simp [reflDisp0]
      · simp [reflDisp0, hμ]
    rw [hsum]
  have hact : IsActiveClosedLoopPoly4D (reflClosedLoopPoly0 p) ↔ IsActiveClosedLoopPoly4D p := by
    unfold IsActiveClosedLoopPoly4D reflClosedLoopPoly0
    simp only [ne_eq, List.map_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, netLoopDisp4D_map_reflStep0_eq_zero_iff]
  refine ⟨?_, hinv, by simp [reflClosedLoopPoly0], hrad, hact⟩
  unfold closedLoopMonomial reflClosedLoopPoly0
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ htrace δ steps useIm

/-- Directed 6-step closed "lollipop" walk starting at `x`, stepping `+e_0` to `x + e_0`,
    traversing the `(k, l)` plaquette, and stepping `-e_0` back to `x`. -/
def lollipopSteps (k l : Fin 4) : List (Fin 4 × Bool) :=
  [(0, true), (k, true), (l, true), (k, false), (l, false), (0, false)]

/-- Parallel-transported `(k, l)` spatial plaquette holonomy based at `x`:
    `U(x, 0) * hol(x + e_0; k, l) * U(x, 0)⁻¹`. -/
def parTransSpatialPlaq {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (k l : Fin 4) : G :=
  U (x, 0) * orientedPlaqHolonomy4D U (shiftSite4D x 0) k l * (U (x, 0))⁻¹

/-- Gauge-invariant parallel-transported electric-magnetic curvature product at `x`, equal to
    `(-1) * latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U)` (`§9AV`). -/
def curvQuadParTrans {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  -(((R.ρ (orientedPlaqHolonomy4D U x 0 j) - R.ρ (orientedPlaqHolonomy4D U x j 0)) *
      (R.ρ (parTransSpatialPlaq U x k l) - R.ρ (parTransSpatialPlaq U x l k))).trace).re

/-- Exact gauge-invariant covariant time-derivative remainder `ρ(x, U)` (`§9AV`) separating
    `(-1) * latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U)` from same-site
    `latticeCurvQuadRaw R 0 j k l x U`. -/
def curvQuadCovDerivRem {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (j k l : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  curvQuadParTrans R j k l x U - latticeCurvQuadRaw R 0 j k l x U

private lemma orientedPlaqHolonomy4D_refl_em_temporal
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {j : Fin 4} (hj : j ≠ 0) :
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) 0 j =
      (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x j 0 * U (x, 0) ∧
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) j 0 =
      (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x 0 j * U (x, 0) := by
  have hx0 : Function.update (cellRefl0 x) 0 (-(cellRefl0 x 0) - 1) = x :=
    cellRefl0_involutive x
  have hs1 : reflSite0 (shiftSite4D (cellRefl0 x) 0) = x := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hs2 : Function.update (shiftSite4D (cellRefl0 x) j) 0
      (-(shiftSite4D (cellRefl0 x) j 0) - 1) = shiftSite4D x j := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, Function.update_of_ne hj.symm, Function.update_self, cellRefl0]
      ring
    · by_cases hνj : ν = j
      · subst hνj; simp [shiftSite4D, hj, cellRefl0]
      · simp [shiftSite4D, hν, hνj, cellRefl0]
  have hs3 : reflSite0 (cellRefl0 x) = shiftSite4D x 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have h0j : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) 0 j =
      (U (x, 0))⁻¹ * (orientedPlaqHolonomy4D U x 0 j)⁻¹ * U (x, 0) := by
    unfold orientedPlaqHolonomy4D reflLinkConfig0
    simp only [reflLinkPerm0_apply, hj, ↓reduceIte, hx0, hs1, hs2, hs3]
    group
  refine ⟨?_, ?_⟩
  · rw [h0j, ← orientedPlaqHolonomy4D_swap_inv U x 0 j]
  · rw [orientedPlaqHolonomy4D_swap_inv, h0j]; group

private lemma orientedPlaqHolonomy4D_refl_em_spatial
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {k l : Fin 4} (hk : k ≠ 0) (hl : l ≠ 0) :
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) k l =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) k l := by
  have hs0 : reflSite0 (cellRefl0 x) = shiftSite4D x 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hsk : reflSite0 (shiftSite4D (cellRefl0 x) k) = shiftSite4D (shiftSite4D x 0) k := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, Function.update_of_ne hk.symm, Function.update_self,
        cellRefl0]
      ring
    · by_cases hνk : ν = k
      · subst hνk; simp [reflSite0, shiftSite4D, hν, cellRefl0]
      · simp [reflSite0, shiftSite4D, hν, hνk, cellRefl0]
  have hsl : reflSite0 (shiftSite4D (cellRefl0 x) l) = shiftSite4D (shiftSite4D x 0) l := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, Function.update_of_ne hl.symm, Function.update_self,
        cellRefl0]
      ring
    · by_cases hνl : ν = l
      · subst hνl; simp [reflSite0, shiftSite4D, hν, cellRefl0]
      · simp [reflSite0, shiftSite4D, hν, hνl, cellRefl0]
  unfold orientedPlaqHolonomy4D reflLinkConfig0
  simp only [reflLinkPerm0_apply, hk, hl, ↓reduceIte, hs0, hsk, hsl]

private lemma rep_entry_norm_le_one_icr {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (w : G) (i j : Fin d) :
    ‖R.ρ w i j‖ ≤ 1 := by
  have hu := congrFun (congrFun (R.ρ_unitary w) i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
  have hre := congrArg Complex.re hu
  rw [Complex.one_re, Complex.re_sum] at hre
  have hterm : ∀ k : Fin d, (R.ρ w i k * star (R.ρ w i k)).re = ‖R.ρ w i k‖ ^ 2 := fun k ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hle : ‖R.ρ w i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖R.ρ w i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (R.ρ w i j)]

private lemma abs_trace_diff_prod_le_four_mul_icr {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (u₁ u₂ v₁ v₂ : G) :
    |-(((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)).trace).re| ≤ 4 * (d : ℝ) := by
  have hchar : ∀ w : G, |(R.char w).re| ≤ (d : ℝ) := fun w ↦ by
    have hnorm : ‖R.char w‖ ≤ (d : ℝ) := by
      unfold ContUnitaryRep.char Matrix.trace
      calc ‖∑ a : Fin d, R.ρ w a a‖
          ≤ ∑ a : Fin d, ‖R.ρ w a a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ rep_entry_norm_le_one_icr R w a a
        _ = (d : ℝ) := by simp
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hexp : ((R.ρ u₁ - R.ρ u₂) * (R.ρ v₁ - R.ρ v₂)).trace =
      R.char (u₁ * v₁) - R.char (u₁ * v₂) - R.char (u₂ * v₁) + R.char (u₂ * v₂) := by
    unfold ContUnitaryRep.char
    rw [sub_mul, mul_sub, mul_sub, ← R.ρ_mul, ← R.ρ_mul, ← R.ρ_mul, ← R.ρ_mul]
    simp only [Matrix.trace_sub]
    ring
  rw [abs_neg, hexp]
  simp only [Complex.add_re, Complex.sub_re]
  have b1 := hchar (u₁ * v₁)
  have b2 := hchar (u₁ * v₂)
  have b3 := hchar (u₂ * v₁)
  have b4 := hchar (u₂ * v₂)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp b1, abs_le.mp b2, abs_le.mp b3, abs_le.mp b4]

/-- **`IC-R1b` Part 1 (`latticeCurvQuadRaw_electricMagnetic_cellRefl0` — zero open hypotheses):**
    Exact `§9AV` electric-magnetic reflection identity and closed-loop realization:
    1. `netLoopDisp4D (lollipopSteps k l) = 0` and
       `parTransSpatialPlaq U x k l = pathHolonomy4D U x (lollipopSteps k l)`;
    2. For `j ≠ 0, k ≠ 0, l ≠ 0` (`tagThetaSign4D (.curvQuad 0 j k l) = -1`),
       `tagThetaSign4D (.curvQuad 0 j k l) *
          latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U) =
        curvQuadParTrans R j k l x U =
        latticeCurvQuadRaw R 0 j k l x U + curvQuadCovDerivRem R j k l x U`;
    3. `curvQuadParTrans` and `curvQuadCovDerivRem` are strictly gauge-invariant under
       `gaugeTransform4D`, shift-covariant under `shiftConfig`, bounded by `4 * d` and `8 * d`,
       and `curvQuadCovDerivRem` vanishes identically on temporally static configurations
       (`U (x, 0) = 1` and `∀ y, ∀ μ ≠ 0, U (shiftSite4D y 0, μ) = U (y, μ)`). -/
theorem latticeCurvQuadRaw_electricMagnetic_cellRefl0
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {j k l : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    netLoopDisp4D (lollipopSteps k l) = 0 ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      parTransSpatialPlaq U x k l = pathHolonomy4D U x (lollipopSteps k l)) ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      tagThetaSign4D (.curvQuad 0 j k l) *
          latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U) =
        curvQuadParTrans R j k l x U ∧
      curvQuadParTrans R j k l x U =
        latticeCurvQuadRaw R 0 j k l x U + curvQuadCovDerivRem R j k l x U) ∧
    (∀ (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G),
      curvQuadParTrans R j k l x (gaugeTransform4D g U) = curvQuadParTrans R j k l x U ∧
      curvQuadCovDerivRem R j k l x (gaugeTransform4D g U) = curvQuadCovDerivRem R j k l x U) ∧
    (∀ (x v : Site4D N) (U : Link4D N → G),
      curvQuadParTrans R j k l (x + v) (shiftConfig v U) = curvQuadParTrans R j k l x U ∧
      curvQuadCovDerivRem R j k l (x + v) (shiftConfig v U) = curvQuadCovDerivRem R j k l x U) ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      |curvQuadParTrans R j k l x U| ≤ 4 * (d : ℝ) ∧
      |curvQuadCovDerivRem R j k l x U| ≤ 8 * (d : ℝ)) ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      U (x, 0) = 1 →
      (∀ (y : Site4D N) (μ : Fin 4), μ ≠ 0 →
        U (shiftSite4D y 0, μ) = U (y, μ)) →
      curvQuadCovDerivRem R j k l x U = 0) := by
  have hdisp : netLoopDisp4D (lollipopSteps k l) = 0 := by
    funext ν
    simp only [lollipopSteps, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
      Pi.neg_apply, Pi.zero_apply]
    ring
  have hpath : ∀ (x : Site4D N) (U : Link4D N → G) (a b : Fin 4),
      parTransSpatialPlaq U x a b = pathHolonomy4D U x (lollipopSteps a b) := by
    intro x U a b
    simp only [parTransSpatialPlaq, lollipopSteps, orientedPlaqHolonomy4D, pathHolonomy4D,
      stepLinkElem4D, stepSite4D, ↓reduceIte, Bool.false_eq_true]
    have e1 : x + Pi.single 0 1 = shiftSite4D x 0 := (shiftSite4D_eq_add_single x 0).symm
    have e2 : x + Pi.single 0 1 + Pi.single a 1 = shiftSite4D (shiftSite4D x 0) a := by
      rw [e1, ← shiftSite4D_eq_add_single]
    have e3 : x + Pi.single 0 1 + Pi.single a 1 + Pi.single b 1 - Pi.single a 1 =
        shiftSite4D (shiftSite4D x 0) b := by
      rw [e1, shiftSite4D_eq_add_single (shiftSite4D x 0) b]
      abel
    have e4 : x + Pi.single 0 1 + Pi.single a 1 + Pi.single b 1 - Pi.single a 1 - Pi.single b 1 =
        shiftSite4D x 0 := by
      rw [e3, shiftSite4D_eq_add_single]
      abel
    have e5 : x + Pi.single 0 1 + Pi.single a 1 + Pi.single b 1 - Pi.single a 1 - Pi.single b 1 -
        Pi.single 0 1 = x := by
      rw [e4, shiftSite4D_eq_add_single]
      abel
    rw [e5, e4, e3, e2, e1]
    group
  have hrefl : ∀ (x : Site4D N) (U : Link4D N → G),
      tagThetaSign4D (.curvQuad 0 j k l) *
          latticeCurvQuadRaw R 0 j k l (cellRefl0 x) (reflLinkConfig0 U) =
        curvQuadParTrans R j k l x U := by
    intro x U
    have hθ : tagThetaSign4D (.curvQuad 0 j k l) = -1 := by
      simp [tagThetaSign4D, hj, hk, hl]
    rw [hθ]
    unfold latticeCurvQuadRaw curvQuadParTrans parTransSpatialPlaq
    obtain ⟨h0j, hj0⟩ := orientedPlaqHolonomy4D_refl_em_temporal U x hj
    have hkl := orientedPlaqHolonomy4D_refl_em_spatial U x hk hl
    have hlk := orientedPlaqHolonomy4D_refl_em_spatial U x hl hk
    rw [h0j, hj0, hkl, hlk]
    set g := R.ρ (U (x, 0))
    set gi := R.ρ (U (x, 0))⁻¹
    have hgi_g : gi * g = 1 := by
      dsimp only [gi, g]; rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
    have hg_gi : g * gi = 1 := by
      dsimp only [gi, g]; rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
    have hc1 : ∀ u : G, R.ρ ((U (x, 0))⁻¹ * u * U (x, 0)) = gi * R.ρ u * g := fun u ↦ by
      rw [R.ρ_mul, R.ρ_mul]
    have hc2 : ∀ u : G, R.ρ (U (x, 0) * u * (U (x, 0))⁻¹) = g * R.ρ u * gi := fun u ↦ by
      rw [R.ρ_mul, R.ρ_mul]
    rw [hc1, hc1, hc2, hc2]
    set A := R.ρ (orientedPlaqHolonomy4D U x 0 j)
    set A' := R.ρ (orientedPlaqHolonomy4D U x j 0)
    set B := R.ρ (orientedPlaqHolonomy4D U (shiftSite4D x 0) k l)
    set B' := R.ρ (orientedPlaqHolonomy4D U (shiftSite4D x 0) l k)
    have hmat : ((gi * A' * g - gi * A * g) * (B - B')).trace =
        (-((A - A') * (g * B * gi - g * B' * gi))).trace := by
      have hsub1 : gi * A' * g - gi * A * g = -(gi * (A - A') * g) := by noncomm_ring
      have hsub2 : g * B * gi - g * B' * gi = g * (B - B') * gi := by noncomm_ring
      rw [hsub1, hsub2, neg_mul, Matrix.trace_neg, Matrix.trace_neg]
      congr 1
      calc ((gi * (A - A') * g) * (B - B')).trace
          = (gi * ((A - A') * g * (B - B'))).trace := by
              congr 1; noncomm_ring
        _ = (((A - A') * g * (B - B')) * gi).trace := Matrix.trace_mul_comm _ _
        _ = ((A - A') * (g * (B - B') * gi)).trace := by
              congr 1; noncomm_ring
    rw [hmat, Matrix.trace_neg, Complex.neg_re]
    ring
  have hgauge_par : ∀ (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) (a b : Fin 4),
      parTransSpatialPlaq (gaugeTransform4D g U) x a b =
        g x * parTransSpatialPlaq U x a b * (g x)⁻¹ := by
    intro x g U a b
    rw [hpath, hpath, pathHolonomy4D_gaugeTransform]
    have hend : walkEndSite4D x (lollipopSteps a b) = x := by
      have hd : netLoopDisp4D (lollipopSteps a b) = 0 := by
        funext ν
        simp only [lollipopSteps, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
          Pi.neg_apply, Pi.zero_apply]
        ring
      rw [walkEndSite4D_eq_add_disp, hd]
      funext ν; simp [idxSite]
    rw [hend]
  have hgauge : ∀ (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G),
      curvQuadParTrans R j k l x (gaugeTransform4D g U) = curvQuadParTrans R j k l x U := by
    intro x g U
    unfold curvQuadParTrans
    rw [orientedPlaqHolonomy4D_gaugeTransform, orientedPlaqHolonomy4D_gaugeTransform,
      hgauge_par, hgauge_par]
    set M := R.ρ (g x)
    set Mi := R.ρ (g x)⁻¹
    have hMi_M : Mi * M = 1 := by
      dsimp only [M, Mi]; rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
    have hc : ∀ u : G, R.ρ (g x * u * (g x)⁻¹) = M * R.ρ u * Mi := fun u ↦ by
      rw [R.ρ_mul, R.ρ_mul]
    rw [hc, hc, hc, hc]
    set A := R.ρ (orientedPlaqHolonomy4D U x 0 j)
    set A' := R.ρ (orientedPlaqHolonomy4D U x j 0)
    set B := R.ρ (parTransSpatialPlaq U x k l)
    set B' := R.ρ (parTransSpatialPlaq U x l k)
    have hprod : (M * A * Mi - M * A' * Mi) * (M * B * Mi - M * B' * Mi) =
        M * ((A - A') * (B - B')) * Mi := by
      calc (M * A * Mi - M * A' * Mi) * (M * B * Mi - M * B' * Mi)
          = M * (A - A') * (Mi * M) * (B - B') * Mi := by noncomm_ring
        _ = M * ((A - A') * (B - B')) * Mi := by rw [hMi_M]; noncomm_ring
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMi_M, Matrix.one_mul]
  have hshift_plaq : ∀ (y v : Site4D N) (a b : Fin 4) (U : Link4D N → G),
      orientedPlaqHolonomy4D (shiftConfig v U) (y + v) a b =
        orientedPlaqHolonomy4D U y a b := by
    intro y v a b U
    unfold orientedPlaqHolonomy4D
    have hsa : shiftSite4D (y + v) a = shiftSite4D y a + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    have hsb : shiftSite4D (y + v) b = shiftSite4D y b + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    rw [hsa, hsb, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  have hshift : ∀ (x v : Site4D N) (U : Link4D N → G),
      curvQuadParTrans R j k l (x + v) (shiftConfig v U) = curvQuadParTrans R j k l x U ∧
      curvQuadCovDerivRem R j k l (x + v) (shiftConfig v U) = curvQuadCovDerivRem R j k l x U := by
    intro x v U
    have hs0 : shiftSite4D (x + v) 0 = shiftSite4D x 0 + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    have hpar : ∀ a b : Fin 4,
        parTransSpatialPlaq (shiftConfig v U) (x + v) a b = parTransSpatialPlaq U x a b := by
      intro a b
      unfold parTransSpatialPlaq
      rw [hs0, hshift_plaq, shiftConfig_apply]
    have hcp : curvQuadParTrans R j k l (x + v) (shiftConfig v U) =
        curvQuadParTrans R j k l x U := by
      unfold curvQuadParTrans
      rw [hshift_plaq, hshift_plaq, hpar, hpar]
    have hcq : latticeCurvQuadRaw R 0 j k l (x + v) (shiftConfig v U) =
        latticeCurvQuadRaw R 0 j k l x U := by
      unfold latticeCurvQuadRaw
      rw [hshift_plaq, hshift_plaq, hshift_plaq, hshift_plaq]
    exact ⟨hcp, by unfold curvQuadCovDerivRem; rw [hcp, hcq]⟩
  refine ⟨hdisp, fun x U ↦ hpath x U k l,
    fun x U ↦ ⟨hrefl x U, by unfold curvQuadCovDerivRem; ring⟩,
    fun x g U ↦ ⟨hgauge x g U, by
      unfold curvQuadCovDerivRem
      rw [hgauge x g U, (latticeCurvQuadRaw_gauge_inv_and_symm R 0 j k l x g U).1]⟩,
    hshift,
    fun x U ↦ ?_,
    fun x U hU0 hstat ↦ ?_⟩
  · have b1 : |curvQuadParTrans R j k l x U| ≤ 4 * (d : ℝ) :=
      abs_trace_diff_prod_le_four_mul_icr R _ _ _ _
    have b2 : |latticeCurvQuadRaw R 0 j k l x U| ≤ 4 * (d : ℝ) :=
      abs_trace_diff_prod_le_four_mul_icr R _ _ _ _
    refine ⟨b1, ?_⟩
    unfold curvQuadCovDerivRem
    linarith [abs_sub (curvQuadParTrans R j k l x U) (latticeCurvQuadRaw R 0 j k l x U)]
  · have hsh_comm : ∀ (y : Site4D N) (a : Fin 4),
        shiftSite4D (shiftSite4D y 0) a = shiftSite4D (shiftSite4D y a) 0 := by
      intro y a
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single,
        shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
      abel
    have hpl : ∀ (a b : Fin 4), a ≠ 0 → b ≠ 0 →
        parTransSpatialPlaq U x a b = orientedPlaqHolonomy4D U x a b := by
      intro a b ha hb
      unfold parTransSpatialPlaq orientedPlaqHolonomy4D
      rw [hU0, one_mul, inv_one, mul_one, hsh_comm x a, hsh_comm x b,
        hstat x a ha, hstat (shiftSite4D x a) b hb, hstat (shiftSite4D x b) a ha, hstat x b hb]
    unfold curvQuadCovDerivRem curvQuadParTrans latticeCurvQuadRaw
    rw [hpl k l hk hl, hpl l k hl hk, sub_self]

private abbrev su2ImagZ_icr : SU2Group :=
  Aperanton.LatticeGaugeModel4D.su2DiagI

/-- **`IC-R1b` Part 2 (`su2_curvQuadCovDerivRem_nonzero_witness` — Kernel Proof of `§9AV`):**
    Exhibits an explicit gauge configuration `U_em : Link4D (cube4 4) → SU2Group` on which
    `latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U_em = 0` while
    `curvQuadParTrans su2FundRep 1 2 3 0 U_em = -8` and
    `curvQuadCovDerivRem su2FundRep 1 2 3 0 U_em = -8 ≠ 0`, proving directly in Lean why exact
    single-site `hshift_refl_raw` fails on `.curvQuad 0 1 2 3`. -/
theorem su2_curvQuadCovDerivRem_nonzero_witness :
    ∃ U_em : Link4D (cube4 4) → SU2Group,
      latticeCurvQuadRaw su2FundRep 0 1 2 3 (0 : Site4D (cube4 4)) U_em = 0 ∧
      curvQuadParTrans su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em = -8 ∧
      curvQuadCovDerivRem su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em = -8 ∧
      curvQuadCovDerivRem su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em ≠ 0 := by
  let e₁ : Link4D (cube4 4) := ((0 : Site4D (cube4 4)), (1 : Fin 4))
  let e₂ : Link4D (cube4 4) := (shiftSite4D (0 : Site4D (cube4 4)) 0, (2 : Fin 4))
  let U_em : Link4D (cube4 4) → SU2Group :=
    Function.update (Function.update (fun _ ↦ 1) e₁ su2ImagZ_icr) e₂ su2ImagZ_icr
  have h1 : latticeCurvQuadRaw su2FundRep 0 1 2 3 (0 : Site4D (cube4 4)) U_em = 0 := by
    have h23_1 : orientedPlaqHolonomy4D U_em (0 : Site4D (cube4 4)) 2 3 = 1 := by
      unfold orientedPlaqHolonomy4D U_em
      have n1 : ((0 : Site4D (cube4 4)), (2 : Fin 4)) ≠ e₂ := by
        intro h; have hc := congrFun (congrArg Prod.fst h) 0; revert hc; decide
      have n2 : ((0 : Site4D (cube4 4)), (2 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have n3 : (shiftSite4D (0 : Site4D (cube4 4)) 2, (3 : Fin 4)) ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have n4 : (shiftSite4D (0 : Site4D (cube4 4)) 2, (3 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have n5 : (shiftSite4D (0 : Site4D (cube4 4)) 3, (2 : Fin 4)) ≠ e₂ := by
        intro h; have hc := congrFun (congrArg Prod.fst h) 0; revert hc; decide
      have n6 : (shiftSite4D (0 : Site4D (cube4 4)) 3, (2 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have n7 : ((0 : Site4D (cube4 4)), (3 : Fin 4)) ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have n8 : ((0 : Site4D (cube4 4)), (3 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      simp [Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3,
        Function.update_of_ne n4, Function.update_of_ne n5, Function.update_of_ne n6,
        Function.update_of_ne n7, Function.update_of_ne n8]
    have h32_1 : orientedPlaqHolonomy4D U_em (0 : Site4D (cube4 4)) 3 2 = 1 := by
      rw [orientedPlaqHolonomy4D_swap_inv, h23_1, inv_one]
    unfold latticeCurvQuadRaw
    rw [h23_1, h32_1, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero]
  have h2 : curvQuadParTrans su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em = -8 := by
    have h01 : orientedPlaqHolonomy4D U_em (0 : Site4D (cube4 4)) 0 1 = su2ImagZ_icr⁻¹ := by
      unfold orientedPlaqHolonomy4D U_em
      have m1 : ((0 : Site4D (cube4 4)), (0 : Fin 4)) ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have m3 : (shiftSite4D (0 : Site4D (cube4 4)) 0, (1 : Fin 4)) ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have m4 : (shiftSite4D (0 : Site4D (cube4 4)) 0, (1 : Fin 4)) ≠ e₁ := by
        intro h; have hc := congrFun (congrArg Prod.fst h) 0; revert hc; decide
      have m5 : (shiftSite4D (0 : Site4D (cube4 4)) 1, (0 : Fin 4)) ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have m7 : e₁ ≠ e₂ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      simp [e₁, Function.update_of_ne m1, Function.update_of_ne m3,
        Function.update_of_ne m4, Function.update_of_ne m5, Function.update_of_ne m7]
    have h10 : orientedPlaqHolonomy4D U_em (0 : Site4D (cube4 4)) 1 0 = su2ImagZ_icr := by
      rw [orientedPlaqHolonomy4D_swap_inv, h01, inv_inv]
    have hp23 : parTransSpatialPlaq U_em (0 : Site4D (cube4 4)) 2 3 = su2ImagZ_icr := by
      unfold parTransSpatialPlaq orientedPlaqHolonomy4D U_em
      have k2 : ((0 : Site4D (cube4 4)), (0 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have k4 : (shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 2, (3 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have k5 : (shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 3, (2 : Fin 4)) ≠ e₂ := by
        intro h; have hc := congrFun (congrArg Prod.fst h) 3; revert hc; decide
      have k6 : (shiftSite4D (shiftSite4D (0 : Site4D (cube4 4)) 0) 3, (2 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      have k8 : (shiftSite4D (0 : Site4D (cube4 4)) 0, (3 : Fin 4)) ≠ e₁ := by
        intro h; exact absurd (congrArg Prod.snd h) (by decide)
      simp [e₂, Function.update_self, Function.update_of_ne k2, Function.update_of_ne k4,
        Function.update_of_ne k5, Function.update_of_ne k6, Function.update_of_ne k8]
    have hp32 : parTransSpatialPlaq U_em (0 : Site4D (cube4 4)) 3 2 = su2ImagZ_icr⁻¹ := by
      unfold parTransSpatialPlaq
      rw [orientedPlaqHolonomy4D_swap_inv]
      have hsub : U_em (0, 0) * (orientedPlaqHolonomy4D U_em (shiftSite4D 0 0) 2 3)⁻¹ *
          (U_em (0, 0))⁻¹ = (parTransSpatialPlaq U_em 0 2 3)⁻¹ := by
        unfold parTransSpatialPlaq; group
      rw [hsub, hp23]
    unfold curvQuadParTrans
    rw [h01, h10, hp23, hp32, su2FundRep.ρ_inv]
    change -((((!![Complex.I, (0 : ℂ); 0, -Complex.I])ᴴ -
          !![Complex.I, (0 : ℂ); 0, -Complex.I]) *
        (!![Complex.I, (0 : ℂ); 0, -Complex.I] -
          (!![Complex.I, (0 : ℂ); 0, -Complex.I])ᴴ)).trace).re = -8
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
    norm_num
  have h3 : curvQuadCovDerivRem su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em = -8 := by
    unfold curvQuadCovDerivRem; rw [h2, h1, sub_zero]
  exact ⟨U_em, h1, h2, h3, by rw [h3]; norm_num⟩

/-- Shifted two-point site average `(1 / 2) * (φ x U + φ (x + idxSite N v) U)`. -/
def siteShiftAvg {N : Fin 4 → ℕ} {G : Type*} (v : Fin 4 → ℤ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (1 / 2 : ℝ) * (φ x U + φ (x + idxSite N v) U)

/-- Concrete site-shifted reflection remainder (`0` free variables):
    `(1 / 2) * (θ * φ (cellRefl0 x) (reflLinkConfig0 U) - φ (x + idxSite N v) U)`, satisfying
    `cellRefl0SymPartner θ φ = siteShiftAvg v φ + siteShiftReflRem θ v φ` identically. -/
def siteShiftReflRem {N : Fin 4 → ℕ} {G : Type*} [Group G] (θ : ℝ) (v : Fin 4 → ℤ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (1 / 2 : ℝ) * (θ * φ (cellRefl0 x) (reflLinkConfig0 U) - φ (x + idxSite N v) U)

/-- Canonical lattice reflection shift vector across `FullChannelIdx4D`:
    `0` on Primary-18 tags, electric-electric `.curvQuad`, and electric-magnetic `.curvQuad`;
    `+e_0` (`Pi.single 0 1`) on magnetic-magnetic `.curvQuad` (`i, j, k, l ≠ 0`) and higher
    displaced-plaquette / closed-loop channels. -/
def canonicalReflShift4D (α : FullChannelIdx4D) : Fin 4 → ℤ :=
  match α with
  | .inl (.curvQuad i j k l) =>
      if i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 then Pi.single 0 1 else 0
  | .inl _ => 0
  | .inr _ => Pi.single 0 1

private lemma cellIdx_add_intVec_icr {a : ℝ} (ha : 0 < a) (n : ℕ) (x : SpacetimeN n)
    (w : Fin n → Fin 4 → ℤ) :
    cellIdx a n (x + a • (fun i μ ↦ (w i μ : ℝ))) =
      fun i μ ↦ cellIdx a n x i μ + w i μ := by
  funext i μ
  change ⌊(x i μ + a * (w i μ : ℝ)) / a⌋ = ⌊x i μ / a⌋ + w i μ
  rw [add_div, mul_div_cancel_left₀ _ ha.ne', Int.floor_add_intCast]

private lemma euclidNorm4_le_two_norm_icr (u : Spacetime4) :
    euclidNorm4 u ≤ 2 * ‖u‖ := by
  unfold euclidNorm4
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  have h3 : |u 3| ≤ ‖u‖ := norm_le_pi_norm u 3
  have hsq : euclidNormSq4 u ≤ (2 * ‖u‖) ^ 2 := by
    rw [euclidNormSq4_eq]
    have s0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (u 2) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s3 : (u 3) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma ballN_subset_closedBall_icr {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ballN n R ⊆ Metric.closedBall (0 : SpacetimeN n) R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun μ ↦ ?_
  have hi : euclidNormSq4 (x i) ≤ R ^ 2 := hx i
  have hμ : (x i μ) ^ 2 ≤ euclidNormSq4 (x i) := by
    rw [euclidNormSq4_eq]
    fin_cases μ
    · change (x i 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 3)]
    · change (x i 3) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2)]
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hμ.trans hi) hR)

private lemma euclidNorm4_neg_icr (p : Spacetime4) :
    euclidNorm4 (-p) = euclidNorm4 p := by
  unfold euclidNorm4
  congr 1
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_add_le_icr (p q : Spacetime4) :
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

private lemma integrable_schwartz_mul_mixedSiteCorr_icr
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

private lemma shiftAvg_schwinger_tendsto_zero_icr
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
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let wVec : (Fin n → Bool) → SpacetimeN n := fun b i μ ↦
    if b i then (v_refl (αs i) μ : ℝ) else 0
  have hterm_zero : ∀ b : Fin n → Bool,
      Tendsto (fun m : ℕ ↦
        ∫ z : SpacetimeN n,
          (F_s.1 (z - a_lat m • wVec b) - F_s.1 z) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ))
        atTop (𝓝 0) := by
    intro b
    let u := wVec b
    have hC₁_lip : ∀ z h : SpacetimeN n, ‖F_s.1 (z + h) - F_s.1 z‖ ≤
        (SchwartzMap.seminorm ℂ 0 1 F_s.1) * ‖h‖ := by
      intro z h
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t : ℝ ↦ F_s.1 (z + t • h))
            (fderiv ℝ (⇑F_s.1) (z + t • h) h) (Set.Icc 0 1) t := by
        intro t _
        have hf := ((F_s.1.smooth'.differentiable (by simp)) (z + t • h)).hasFDerivAt
        have hp : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
          have hs0 := ((hasDerivAt_id t).smul_const h).const_add z
          rwa [one_smul] at hs0
        exact (hf.comp_hasDerivAt t hp).hasDerivWithinAt
      have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (⇑F_s.1) (z + t • h) h‖ ≤
            (SchwartzMap.seminorm ℂ 0 1 F_s.1) * ‖h‖ := by
        intro t _
        have hle := SchwartzMap.le_seminorm ℂ 0 1 F_s.1 (z + t • h)
        rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
        exact (ContinuousLinearMap.le_opNorm _ h).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
        (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      simpa only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one]
        using hmv
    let L_lip : ℝ := SchwartzMap.seminorm ℂ 0 1 F_s.1
    have hL_nn : 0 ≤ L_lip := apply_nonneg _ _
    let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
    have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
    have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
    let V_ball : ℝ := (volume K_ball).toReal
    let M_b : ℝ := max 0 (M_shell n αs (δ / 2))
    have hM_nn : 0 ≤ M_b := le_max_left 0 _
    have hmaj_zero : Tendsto
        (fun m : ℕ ↦ (M_b * V_ball * L_lip * ‖u‖) * a_lat m) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul (M_b * V_ball * L_lip * ‖u‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
    have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * ‖u‖ + 1) ≤ min (δ / 4) R := by
      have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * ‖u‖ + 1)) atTop (𝓝 0) := by
        simpa using ha_zero.mul_const (2 * ‖u‖ + 1)
      exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
    have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
      (tendsto_atTop.mp hIR) (8 * R)
    filter_upwards [hev_a, hev_ir, hM_shell n αs (half_pos hδ)] with m hm_a hm_ir hm_sh
    have ha_u_δ : a_lat m * (2 * ‖u‖) ≤ δ / 4 := by
      have h1 : a_lat m * (2 * ‖u‖) ≤ a_lat m * (2 * ‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (ha_pos m).le
      exact h1.trans (hm_a.trans (min_le_left _ _))
    have ha_u_R : a_lat m * (2 * ‖u‖) ≤ R := by
      have h1 : a_lat m * (2 * ‖u‖) ≤ a_lat m * (2 * ‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (ha_pos m).le
      exact h1.trans (hm_a.trans (min_le_right _ _))
    have hsupp_diff : ∀ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u) - F_s.1 z ≠ 0 →
        z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
      intro z hne
      have hor : F_s.1 (z - a_lat m • u) ≠ 0 ∨ F_s.1 z ≠ 0 := by
        by_contra hboth
        have hb1 : F_s.1 (z - a_lat m • u) = 0 := not_not.mp fun h ↦ hboth (Or.inl h)
        have hb2 : F_s.1 z = 0 := not_not.mp fun h ↦ hboth (Or.inr h)
        exact hne (by rw [hb1, hb2, sub_self])
      rcases hor with h1 | h2
      · have hsp := hsep (z - a_lat m • u) h1
        have hdu : ∀ i : Fin n, euclidNorm4 ((a_lat m • u) i) ≤ a_lat m * (2 * ‖u‖) := fun i ↦ by
          have hni : ‖(a_lat m • u) i‖ ≤ a_lat m * ‖u‖ := by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (ha_pos m).le]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (ha_pos m).le
          linarith [euclidNorm4_le_two_norm_icr ((a_lat m • u) i)]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · have hge_sep : δ ≤ euclidNorm4 ((z - a_lat m • u) i - (z - a_lat m • u) j) :=
            (Real.le_sqrt hδ.le (by rw [euclidNormSq4_eq]; positivity)).mpr (hsp.2 i j hij)
          have hdec : (z - a_lat m • u) i - (z - a_lat m • u) j =
              (z i - z j) + (-((a_lat m • u) i) + (a_lat m • u) j) := by
            ext μ; simp [sub_eq_add_neg]; ring
          have htri : euclidNorm4 ((z - a_lat m • u) i - (z - a_lat m • u) j) ≤
              euclidNorm4 (z i - z j) +
                (euclidNorm4 ((a_lat m • u) i) + euclidNorm4 ((a_lat m • u) j)) := by
            rw [hdec]
            have t1 := euclidNorm4_add_le_icr (z i - z j) (-((a_lat m • u) i) + (a_lat m • u) j)
            have t2 := (euclidNorm4_add_le_icr (-((a_lat m • u) i)) ((a_lat m • u) j)).trans_eq
              (by rw [euclidNorm4_neg_icr])
            linarith
          have hge2 : δ / 2 ≤ euclidNorm4 (z i - z j) := by
            linarith [hge_sep, htri, hdu i, hdu j, ha_u_δ]
          have hnn : 0 ≤ euclidNormSq4 (z i - z j) := by rw [euclidNormSq4_eq]; positivity
          have hsq := pow_le_pow_left₀ (by positivity) hge2 2
          unfold euclidNorm4 at hsq
          rwa [Real.sq_sqrt hnn] at hsq
        · have hle_r : euclidNorm4 ((z - a_lat m • u) i) ≤ R :=
            Real.sqrt_le_iff.mpr ⟨hR.le, hsp.1 i⟩
          have htri : euclidNorm4 (z i) ≤
              euclidNorm4 ((z - a_lat m • u) i) + euclidNorm4 ((a_lat m • u) i) := by
            have hpq : z i = (z - a_lat m • u) i + (a_lat m • u) i := by ext μ; simp
            rw [hpq]
            exact euclidNorm4_add_le_icr _ _
          have hle2 : euclidNorm4 (z i) ≤ 2 * R := by linarith [htri, hle_r, hdu i, ha_u_R]
          have hnn : 0 ≤ euclidNormSq4 (z i) := by rw [euclidNormSq4_eq]; positivity
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
          rwa [Real.sq_sqrt hnn] at hsq
      · have hsp := hsep z h2
        exact ⟨offDiagShell4D_anti n (half_pos hδ).le (by linarith) hsp.2,
          fun i ↦ (hsp.1 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)⟩
    let g_diff : SchwartzMap (SpacetimeN n) ℂ :=
      SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1 - F_s.1
    have hint_g : Integrable (fun z : SpacetimeN n ↦
        ‖(F_s.1 (z - a_lat m • u) - F_s.1 z) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖) volume := by
      have hi := integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n (fun i ↦ φ (αs i) m) g_diff
      exact hi.norm.congr (Eventually.of_forall fun _ ↦ rfl)
    have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦
        (M_b * L_lip * ‖u‖) * a_lat m) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
    calc ‖∫ z : SpacetimeN n,
            (F_s.1 (z - a_lat m • u) - F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖
        ≤ ∫ z : SpacetimeN n,
            ‖(F_s.1 (z - a_lat m • u) - F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n,
            K_ball.indicator (fun _ ↦ (M_b * L_lip * ‖u‖) * a_lat m) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          by_cases hzero : F_s.1 (z - a_lat m • u) - F_s.1 z = 0
          · rw [hzero, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              exact mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_nn) (norm_nonneg u)) (ha_pos m).le
            · rw [Set.indicator_of_notMem hzK]
          · obtain ⟨hz_sh, hz_bl⟩ := hsupp_diff z hzero
            have hzK : z ∈ K_ball := ballN_subset_closedBall_icr (by positivity) hz_bl
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_bl i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z| ≤ M_b :=
              (hm_sh z hz_sh hz_ir).trans (le_max_right 0 _)
            have hlip_z : ‖F_s.1 (z - a_lat m • u) - F_s.1 z‖ ≤ L_lip * (a_lat m * ‖u‖) := by
              have h1 := hC₁_lip z (-(a_lat m • u))
              rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (ha_pos m).le] at h1
              exact h1
            calc ‖F_s.1 (z - a_lat m • u) - F_s.1 z‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (αs i) m) z|
                ≤ (L_lip * (a_lat m * ‖u‖)) * M_b :=
                  mul_le_mul hlip_z hcorr_le (abs_nonneg _)
                    (mul_nonneg hL_nn (mul_nonneg (ha_pos m).le (norm_nonneg u)))
              _ = (M_b * L_lip * ‖u‖) * a_lat m := by ring
      _ = (M_b * V_ball * L_lip * ‖u‖) * a_lat m := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          (F_s.1 (z - a_lat m • wVec b) - F_s.1 z) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hs0 := (tendsto_finsetSum Finset.univ fun b _ ↦ hterm_zero b).const_mul ((1 / 2 : ℂ) ^ n)
    simpa using hs0
  refine hsum_zero.congr fun m ↦ ?_
  symm
  have hcorr_exp : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) y =
      (1 / 2 : ℝ) ^ n * ∑ b : Fin n → Bool,
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hpt_U : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, siteShiftAvg (v_refl (αs i)) (φ (αs i) m)
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) =
        fun U ↦ (1 / 2 : ℝ) ^ n * ∑ b : Fin n → Bool,
          ∏ i : Fin n, φ (αs i) m
            (idxSite (cube4 (N_lat m))
              (cellIdx (a_lat m) n (y + a_lat m • wVec b) i)) U := by
      funext U
      have h1 : (∏ i : Fin n, siteShiftAvg (v_refl (αs i)) (φ (αs i) m)
            (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) =
          (1 / 2 : ℝ) ^ n * ∏ i : Fin n,
            (φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U +
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U) := by
        unfold siteShiftAvg
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      congr 1
      have hbool := (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
        if b then
          φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
            idxSite (cube4 (N_lat m)) (v_refl (αs i))) U
        else
          φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U)
      have h2 : (∏ i : Fin n,
            (φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U +
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U)) =
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            (if b i then
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U
            else
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) := by
        rw [← hbool]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool]; simp [add_comm]
      rw [h2]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      let wInt : Fin n → Fin 4 → ℤ := fun j μ ↦ if b j then v_refl (αs j) μ else 0
      have hw_eq : wVec b = fun j μ ↦ (wInt j μ : ℝ) := by
        funext j μ; by_cases hb : b j <;> simp [wVec, wInt, hb]
      rw [hw_eq, cellIdx_add_intVec_icr (ha_pos m) n y wInt]
      have hidx : idxSite (cube4 (N_lat m)) (fun μ ↦ cellIdx (a_lat m) n y i μ + wInt i μ) =
          if b i then
            idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
              idxSite (cube4 (N_lat m)) (v_refl (αs i))
          else idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) := by
        by_cases hbi : b i
        · simp only [hbi, ↓reduceIte]; funext μ; simp [idxSite, wInt, hbi]
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte]; funext μ; simp [idxSite, wInt, hbi]
      rw [hidx]; split_ifs <;> rfl
    rw [hpt_U, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m)
      (cube4 (N_lat m)),
      Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _
        (fun b _ ↦ continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _)]
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
  have hint_shift : ∀ b : Fin n → Bool,
      Integrable (fun y : SpacetimeN n ↦
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ)) volume := by
    intro b
    have hm_sh : AEStronglyMeasurable (fun y : SpacetimeN n ↦
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ)) volume :=
      ((Complex.measurable_ofReal.comp
        (measurable_latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m))).comp
        (measurable_id.add_const (a_lat m • wVec b))).aestronglyMeasurable
    refine (F_s.1.integrable.bdd_mul
      (c := latticeMixedSiteCorrBound s (β_lat m) (cube4 (N_lat m)) n (fun i ↦ φ (αs i) m)) hm_sh
      (Eventually.of_forall fun _ ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ (αs i) m) _
  have hint_orig : Integrable (fun z : SpacetimeN n ↦
      F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) volume :=
    integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ (αs i) m) F_s.1
  have hlhs_int : (∫ y : SpacetimeN n,
      F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) y : ℝ) : ℂ)) =
      ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          F_s.1 (z - a_lat m • wVec b) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ) := by
    have hpt : (fun y : SpacetimeN n ↦
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) y : ℝ) : ℂ)) =
        fun y ↦ ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
          F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ) := by
      funext y
      rw [hcorr_exp y]
      push_cast
      rw [← mul_assoc, mul_comm (F_s.1 y) ((1 / 2 : ℂ) ^ n), mul_assoc, Finset.mul_sum]
    rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hint_shift b]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcov := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
      (fun z : SpacetimeN n ↦ F_s.1 (z - a_lat m • wVec b) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) (a_lat m • wVec b)
    rw [← hcov]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [add_sub_cancel_right])
  have hcard : ((1 / 2 : ℂ) ^ n) * ((Finset.univ : Finset (Fin n → Bool)).card : ℂ) = 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hrhs_int : (∫ z : SpacetimeN n,
      F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) =
      ((1 / 2 : ℂ) ^ n) * ∑ _b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) z : ℝ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]
  rw [hlhs_int, hrhs_int, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hint_sub_b : Integrable (fun z : SpacetimeN n ↦
      F_s.1 (z - a_lat m • wVec b) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) volume := by
    simpa only [SchwartzMap.compSubConstCLM_apply] using
      integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • wVec b) F_s.1)
  rw [← integral_sub hint_sub_b hint_orig]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (sub_mul _ _ _).symm)


/-- **`IC-R1c` (`bare_positiveHalf_reflection_positivity_and_lip_shift_bound`):**
    1. Pointwise identity `cellRefl0SymPartner θ φ = siteShiftAvg v φ + siteShiftReflRem θ v φ`
       (`0` free remainder functions).
    2. Positive-half bare reflection positivity (`0` reflection-symmetry hypotheses on `φ`):
       for any continuous `r_loc`-local field `φ` on `cube4 M` (`M = 2 * n_half`, `0 < n_half`,
       including bare un-symmetrized `latticeCurvQuadRaw 0 b c d`), the half-integer link-reflected
       quadratic form over `cellCoeff (cube4 M) a f` is `≥ 0` whenever `f` is supported in
       `{|v| ≤ R, δ_supp ≤ v 0}` with `((r_loc + 1 : ℕ) : ℝ) * a ≤ δ_supp` and
       `R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a`.
    3. Asymptotic `O(a_lat m) → 0` Schwartz Lipschitz shift equivalence between `siteShiftAvg` and
       raw `latticeMixedSchwinger` across all `n`-point channel tuples under off-diagonal shell
       bounds `M_shell`. -/
theorem bare_positiveHalf_reflection_positivity_and_lip_shift_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    (∀ {N : Fin 4 → ℕ} (θ : ℝ) (v : Fin 4 → ℤ)
      (φ : Site4D N → (Link4D N → G) → ℝ) (x : Site4D N) (U : Link4D N → G),
      cellRefl0SymPartner θ φ x U = siteShiftAvg v φ x U + siteShiftReflRem θ v φ x U) ∧
    (∀ (M n_half : ℕ) [NeZero M], M = 2 * n_half → 0 < n_half →
      ∀ {s : G → ℝ}, Continuous s →
        (∀ g u : G, s (g * u * g⁻¹) = s u) → (∀ u : G, s u⁻¹ = s u) →
      ∀ (β a : ℝ), 0 < a →
      ∀ (φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (r_loc : ℕ),
        (∀ x : Site4D (cube4 M), Continuous (φ x)) →
        (∀ (x : Site4D (cube4 M)) (U V : Link4D (cube4 M) → G),
          (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc x e.1 → U e = V e) →
          φ x U = φ x V) →
      ∀ (R δ_supp : ℝ), 0 < R → 0 < δ_supp →
      ∀ (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
        (∀ v : Spacetime4, f v ≠ 0 → δ_supp ≤ v 0) →
        ((r_loc + 1 : ℕ) : ℝ) * a ≤ δ_supp →
        R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a →
        0 ≤ (∑ σ : Site4D (cube4 M), ∑ τ : Site4D (cube4 M),
              ymExpect4D G s β (cube4 M) (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) *
                ((cellCoeff (cube4 M) a f σ).re * (cellCoeff (cube4 M) a f τ).re)) +
            (∑ σ : Site4D (cube4 M), ∑ τ : Site4D (cube4 M),
              ymExpect4D G s β (cube4 M) (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) *
                ((cellCoeff (cube4 M) a f σ).im * (cellCoeff (cube4 M) a f τ).im))) ∧
    (∀ (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
      (a_lat β_lat : ℕ → ℝ), (∀ m : ℕ, 0 < a_lat m) →
      Tendsto a_lat atTop (𝓝 0) →
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop →
      ∀ {s : G → ℝ}, Continuous s →
      ∀ (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
          (Link4D (cube4 (N_lat m)) → G) → ℝ),
        (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
          Continuous (φ α m x)) →
      ∀ (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
        (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ),
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
            |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) F_s.1 -
            latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) F_s.1)
          atTop (𝓝 0)) := by
  refine ⟨fun θ v φ x U ↦ ?_,
    fun M n_half _ hM hn {_} hs hs_conj hs_inv β a ha φ r_loc hφ_cont hφ_loc R δ_supp hR _hδ f
      hf_bdd hf_pos hlow hhigh ↦ ?_,
    fun N_lat _ a_lat β_lat ha_pos ha_zero hIR {_} hs φ hφ_cont v_refl M_shell hM_shell
      n αs F_s ↦
      shiftAvg_schwinger_tendsto_zero_icr N_lat a_lat β_lat ha_pos ha_zero hIR hs φ hφ_cont
        v_refl M_shell hM_shell n αs F_s⟩
  · unfold cellRefl0SymPartner siteShiftAvg siteShiftReflRem
    ring
  · have hN0 : cube4 M 0 = 2 * n_half := hM
    have hnear_mono : ∀ {x y : Site4D (cube4 M)},
        SiteNear4D (cube4 M) r_loc x y → SiteNear4D (cube4 M) (r_loc + 1) x y := by
      rintro x y ⟨kk, hkk, hy⟩
      exact ⟨kk, fun ν ↦ (hkk ν).trans (by omega), hy⟩
    have hsupp : ∀ σ : Site4D (cube4 M), cellCoeff (cube4 M) a f σ ≠ 0 →
        ∀ U V : Link4D (cube4 M) → G,
          (∀ e : Link4D (cube4 M), ¬ isNegHalfLink n_half e → U e = V e) →
          φ σ U = φ σ V := by
      intro σ hσ U V hUV
      obtain ⟨k, hk_low, hk_high, hk⟩ :=
        cellCoeff_ne_zero_time ha hf_bdd hR hf_pos hlow hhigh hσ
      exact hφ_loc σ U V fun e he ↦
        hUV e (not_isNegHalfLink_of_near hN0 hk_low hk_high hk (hnear_mono he))
    have hre := reflected_form_nonneg (N := cube4 M) hN0 hn hs hs_conj hs_inv β φ hφ_cont
      (fun σ ↦ (cellCoeff (cube4 M) a f σ).re)
      (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_re]))
    have him := reflected_form_nonneg (N := cube4 M) hN0 hn hs hs_conj hs_inv β φ hφ_cont
      (fun σ ↦ (cellCoeff (cube4 M) a f σ).im)
      (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_im]))
    exact add_nonneg hre him

/-- Hybrid `n`-slot lattice observable family at telescoping slot `k : Fin n`:
    slots `i < k` carry `siteShiftAvg`, slot `k` carries `siteShiftReflRem`, and slots `k < i`
    carry `cellRefl0SymPartner`. -/
def hybridReflRemSlot {N : Fin 4 → ℕ} {G : Type*} [Group G] {n : ℕ}
    (θs : Fin n → ℝ) (vs : Fin n → Fin 4 → ℤ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (k i : Fin n) : Site4D N → (Link4D N → G) → ℝ :=
  if i.1 < k.1 then siteShiftAvg (vs i) (φs i)
  else if i = k then siteShiftReflRem (θs k) (vs k) (φs k)
  else cellRefl0SymPartner (θs i) (φs i)

private lemma sum_range_sub_left_icr (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k - f (k + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma fin_prod_sub_prod_hybrid_icr {N : Fin 4 → ℕ} {G : Type*} [Group G] {n : ℕ}
    (θs : Fin n → ℝ) (vs : Fin n → Fin 4 → ℤ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (σ : Fin n → Site4D N) (U : Link4D N → G) :
    (∏ i : Fin n, cellRefl0SymPartner (θs i) (φs i) (σ i) U) -
        (∏ i : Fin n, siteShiftAvg (vs i) (φs i) (σ i) U) =
      ∑ k : Fin n, ∏ i : Fin n, hybridReflRemSlot θs vs φs k i (σ i) U := by
  let A : Fin n → ℝ := fun i ↦ cellRefl0SymPartner (θs i) (φs i) (σ i) U
  let B : Fin n → ℝ := fun i ↦ siteShiftAvg (vs i) (φs i) (σ i) U
  let P : ℕ → ℝ := fun r ↦ ∏ i : Fin n, (if i.1 < r then B i else A i)
  have hP0 : P 0 = ∏ i : Fin n, A i :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  have hPn : P n = ∏ i : Fin n, B i :=
    Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  change (∏ i : Fin n, A i) - (∏ i : Fin n, B i) = _
  rw [← hP0, ← hPn, ← sum_range_sub_left_icr P n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_mem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  have h1 := (Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ if i.1 < k.1 then B i else A i)
    hk_mem).symm
  have h2 := (Finset.mul_prod_erase Finset.univ
    (fun i : Fin n ↦ if i.1 < k.1 + 1 then B i else A i) hk_mem).symm
  have h3 := (Finset.mul_prod_erase Finset.univ
    (fun i : Fin n ↦ hybridReflRemSlot θs vs φs k i (σ i) U) hk_mem).symm
  have her1 : (∏ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then B i else A i)) =
      ∏ i ∈ Finset.univ.erase k, (if i.1 < k.1 then B i else A i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ k.1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
    by_cases hlt : i.1 < k.1
    · have hlt2 : i.1 < k.1 + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt2]
    · have hlt2 : ¬ i.1 < k.1 + 1 := by omega
      simp [hlt, hlt2]
  have her2 : (∏ i ∈ Finset.univ.erase k, hybridReflRemSlot θs vs φs k i (σ i) U) =
      ∏ i ∈ Finset.univ.erase k, (if i.1 < k.1 then B i else A i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    by_cases hlt : i.1 < k.1
    · simp [hybridReflRemSlot, hlt, B]
    · simp [hybridReflRemSlot, hlt, hne, A]
  change P k.1 - P (k.1 + 1) = _
  dsimp only [P]
  rw [h1, h2, h3, her1, her2]
  have hk_a : (if k.1 < k.1 then B k else A k) = A k := by simp
  have hk_b : (if k.1 < k.1 + 1 then B k else A k) = B k := by simp
  have hk_c : hybridReflRemSlot θs vs φs k k (σ k) U = A k - B k := by
    simp only [hybridReflRemSlot, lt_irrefl, ↓reduceIte, A, B, cellRefl0SymPartner,
      siteShiftAvg, siteShiftReflRem]
    ring
  rw [hk_a, hk_b, hk_c, sub_mul]

/-- **`IC-R1d` (`hrefl_sc_asymp_of_shift_and_rem_shell_decay`):**
    Discharges multi-channel asymptotic reflection symmetry `hrefl_sc_asymp` across **all**
    `FullChannelIdx4D` tuples **without** single-site `hshift_refl_raw` (`§9AV`):
    decomposing `cellRefl0SymPartner θ φ = siteShiftAvg v φ + siteShiftReflRem θ v φ` and
    telescoping `n`-point mixed correlations via `hybridReflRemSlot`, every slot `k` whose
    `siteShiftReflRem` vanishes eventually contributes `0`, while every remaining slot `k`
    contributes at most `(∫ ‖F_s.1‖) * max 0 (ε_rem n αs k δ m) → 0`. -/
theorem hrefl_sc_asymp_of_shift_and_rem_shell_decay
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
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (ε_rem : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → Fin n → ℝ → ℕ → ℝ)
    (hrem_zero : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (θ_sign (αs k)) (v_refl (αs k)) (φ (αs k) m) = 0) →
      Tendsto (ε_rem n αs k δ) atTop (𝓝 0))
    (hrem_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (θ_sign (αs k)) (v_refl (αs k)) (φ (αs k) m) = 0) →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun i ↦ θ_sign (αs i)) (fun i ↦ v_refl (αs i))
            (fun i ↦ φ (αs i) m) k) y| ≤ ε_rem n αs k δ m)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  have hshift := shiftAvg_schwinger_tendsto_zero_icr N_lat a_lat β_lat ha_pos ha_zero hIR hs φ
    hφ_cont v_refl M_shell hM_shell n αs F_s
  have hθ_cont : ∀ m : ℕ, Continuous (reflLinkConfig0 :
      (Link4D (cube4 (N_lat m)) → G) → (Link4D (cube4 (N_lat m)) → G)) :=
    fun _ ↦ continuous_reflLinkConfig0 G
  have hpart_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (cellRefl0SymPartner (θ_sign α) (φ α m) x) := fun α m x ↦ by
    unfold cellRefl0SymPartner
    exact continuous_const.mul ((hφ_cont α m x).add
      (continuous_const.mul ((hφ_cont α m (cellRefl0 x)).comp (hθ_cont m))))
  have havg_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (siteShiftAvg (v_refl α) (φ α m) x) := fun α m x ↦ by
    unfold siteShiftAvg
    exact continuous_const.mul ((hφ_cont α m x).add (hφ_cont α m _))
  have hrem_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (siteShiftReflRem (θ_sign α) (v_refl α) (φ α m) x) := fun α m x ↦ by
    unfold siteShiftReflRem
    exact continuous_const.mul
      ((continuous_const.mul ((hφ_cont α m (cellRefl0 x)).comp (hθ_cont m))).sub
        (hφ_cont α m _))
  have hhyb_cont : ∀ (k : Fin n) (m : ℕ) (i : Fin n) (x : Site4D (cube4 (N_lat m))),
      Continuous (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
        (fun j ↦ φ (αs j) m) k i x) := fun k m i x ↦ by
    unfold hybridReflRemSlot
    split_ifs
    · exact havg_cont (αs i) m x
    · exact hrem_cont (αs k) m x
    · exact hpart_cont (αs i) m x
  have hslot_zero : ∀ k : Fin n,
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
            (fun j ↦ φ (αs j) m) k) F_s.1)
        atTop (𝓝 0) := by
    intro k
    by_cases hexact : ∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (θ_sign (αs k)) (v_refl (αs k)) (φ (αs k) m) = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hexact] with m hm0
      symm
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hcorr0 : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k) y = 0 := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        have hprod0 : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ i : Fin n, hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k i
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) = fun _ ↦ 0 := by
          funext U
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          simp [hybridReflRemSlot, hm0]
        rw [hprod0, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_lat m)
          (cube4 (N_lat m)) 0]
      simp [hcorr0]
    · obtain ⟨δ, R, hδ, _hR, hsep⟩ := F_s.2
      let L_int : ℝ := ∫ y : SpacetimeN n, ‖F_s.1 y‖
      have hmaj : Tendsto (fun m : ℕ ↦ L_int * max 0 (ε_rem n αs k δ m)) atTop (𝓝 0) := by
        have hmax0 : Tendsto (fun m : ℕ ↦ max (0 : ℝ) (ε_rem n αs k δ m)) atTop (𝓝 0) := by
          have hm := (tendsto_const_nhds (x := (0 : ℝ))).max (hrem_zero n αs k hδ hexact)
          rwa [max_self] at hm
        simpa using hmax0.const_mul L_int
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
      have hev_ir : ∀ᶠ m : ℕ in atTop, 4 * R ≤ (N_lat m : ℝ) * a_lat m :=
        (tendsto_atTop.mp hIR) (4 * R)
      filter_upwards [hev_ir, hrem_shell n αs k hδ hexact] with m hm_ir hm_rem
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hint1 : Integrable (fun y : SpacetimeN n ↦
          ‖F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k) y : ℝ) : ℂ)‖) volume :=
        (integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          _ F_s.1).norm
      have hint2 : Integrable (fun y : SpacetimeN n ↦
          ‖F_s.1 y‖ * max 0 (ε_rem n αs k δ m)) volume :=
        F_s.1.integrable.norm.mul_const _
      calc ‖∫ y : SpacetimeN n,
              F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
                  (fun j ↦ φ (αs j) m) k) y : ℝ) : ℂ)‖
          ≤ ∫ y : SpacetimeN n,
              ‖F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
                  (fun j ↦ φ (αs j) m) k) y : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : SpacetimeN n, ‖F_s.1 y‖ * max 0 (ε_rem n αs k δ m) := by
            refine integral_mono hint1 hint2 fun y ↦ ?_
            by_cases hy0 : F_s.1 y = 0
            · simp [hy0]
            · obtain ⟨hy_bl, hy_sh⟩ := hsep y hy0
              have hy_ir : y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
                (hy_bl i).trans (pow_le_pow_left₀ (_hR.le) (by linarith) 2)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                ((hm_rem y hy_sh hy_ir).trans (le_max_right 0 _)) (norm_nonneg _)
        _ = L_int * max 0 (ε_rem n αs k δ m) := by
            rw [integral_mul_const]
  have htel_zero : Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) F_s.1)
      atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun m : ℕ ↦
        ∑ k : Fin n,
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k) F_s.1)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hslot_zero k
    refine hsum0.congr fun m ↦ ?_
    symm
    have hcorr_tel : ∀ y : SpacetimeN n,
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y -
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) y =
        ∑ k : Fin n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k) y := by
      intro y
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      have hA_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          ∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)
            (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) :=
        continuous_finsetProd Finset.univ fun i _ ↦ hpart_cont (αs i) m _
      have hB_cont : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          ∏ i : Fin n, siteShiftAvg (v_refl (αs i)) (φ (αs i) m)
            (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) :=
        continuous_finsetProd Finset.univ fun i _ ↦ havg_cont (αs i) m _
      rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
        hA_cont hB_cont]
      have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
          (∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) -
            (∏ i : Fin n, siteShiftAvg (v_refl (αs i)) (φ (αs i) m)
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U)) =
          fun U ↦ ∑ k : Fin n, ∏ i : Fin n,
            hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
              (fun j ↦ φ (αs j) m) k i
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U :=
        funext fun U ↦ fin_prod_sub_prod_hybrid_icr _ _ _ _ U
      rw [hpt, Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _
        (fun k _ ↦ continuous_finsetProd Finset.univ fun i _ ↦ hhyb_cont k m i _)]
    have hint_A := integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1
    have hint_B := integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ siteShiftAvg (v_refl (αs i)) (φ (αs i) m)) F_s.1
    have hint_k : ∀ k : Fin n, Integrable (fun y : SpacetimeN n ↦
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun j ↦ θ_sign (αs j)) (fun j ↦ v_refl (αs j))
            (fun j ↦ φ (αs j) m) k) y : ℝ) : ℂ)) volume :=
      fun k ↦ integrable_schwartz_mul_mixedSiteCorr_icr s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n _ F_s.1
    simp_rw [latticeMixedSchwinger_apply_siteCorr]
    rw [← integral_sub hint_A hint_B, ← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_sub, ← Complex.ofReal_sub, hcorr_tel y, Complex.ofReal_sum, Finset.mul_sum]
  have hsum := htel_zero.add hshift
  rw [add_zero] at hsum
  exact hsum.congr fun m ↦ by ring

end AllChannelReflectionAlgebra

/-! ## Section 2 (`IC-R2`): All-Channel `hrefl_sc_asymp`-Eliminated Layer-3B Surfaces -/

section AllChanReflLayer3BWeld

/-- **`IC-R2a` (`Layer3BIdentityCoverAllChanReflClusterFreeHyp`):**
    Upgrades `Layer3BIdentityCoverUnifiedClusterFreeHyp` (`IC-W1b`) by eliminating `hrefl_sc_asymp`
    completely: off-diagonal shell bounds `M_shell_sc` are derived automatically from `hintr_mgf` +
    `HasPolyBoundedRenormMultipliers4D` via `mcJointWeibull_shell_and_e0prime_of_annulus_mgf`,
    Primary-18 slots have `siteShiftReflRem = 0` identically, and non-Primary-18 slots reduce to
    single-slot `siteShiftReflRem` off-diagonal shell decay `ε_rem → 0` relative to
    `canonicalReflShift4D`. -/
def Layer3BIdentityCoverAllChanReflClusterFreeHyp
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
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n),
      ¬ IsPrimary18Channel4D (αs k) →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_rem : ℕ → ℝ,
          Tendsto ε_rem atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (hybridReflRemSlot (fun i ↦ θ_sign (αs i))
                (fun i ↦ canonicalReflShift4D (αs i))
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) k) y| ≤
              ε_rem m) ∧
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

/-- Lattice-limit counterpart of `Layer3BIdentityCoverAllChanReflClusterFreeHyp`. -/
def Layer3BIdentityCoverAllChanReflClusterFreeAtLatticeLimitHyp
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
    Layer3BIdentityCoverAllChanReflClusterFreeHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

private lemma primary18_siteShiftReflRem_eq_zero_icr
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (α : FullChannelIdx4D) (hα : IsPrimary18Channel4D α) (m : ℕ) :
    siteShiftReflRem (kroneckerThetaSign higherEmbed α) (canonicalReflShift4D α)
      (centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m)) = 0 := by
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hex := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith hplaq ℓ_conf M₁
    β_cross δβ β_sc K base p_uv (kroneckerThetaSign higherEmbed) hpkg.1).2.1
  rcases α with t | rest
  · have hv0 : canonicalReflShift4D (.inl t) = 0 := by
      cases t with
      | scalar0pp => rfl
      | pseudoscalar0mp => rfl
      | stress2pp _ _ => rfl
      | curvQuad _ _ _ _ => exact False.elim hα
    have hidx0 : idxSite (cube4 (twoLoopTorusSide M₁ K m)) (0 : Fin 4 → ℤ) = 0 := by
      ext μ; simp [idxSite]
    have hpart := hex t hα m
    let φ_t := centredShiftScale F_sc.wilsonPlaq
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (.inl t)))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (.inl t) m)
    funext x U
    have hpt : (1 / 2 : ℝ) *
        (φ_t x U +
          kroneckerThetaSign higherEmbed (.inl t) * φ_t (cellRefl0 x) (reflLinkConfig0 U)) =
        φ_t x U := congrFun (congrFun hpart x) U
    unfold siteShiftReflRem
    rw [hv0, hidx0, add_zero]
    change (1 / 2 : ℝ) *
      (kroneckerThetaSign higherEmbed (.inl t) * φ_t (cellRefl0 x) (reflLinkConfig0 U) -
        φ_t x U) = 0
    linarith
  · exact False.elim hα

/-- **`IC-R2b` (`unifiedClusterFree_of_allChanReflClusterFree`):**
    Discharges `Layer3BIdentityCoverUnifiedClusterFreeHyp` (`IC-W1b`) from
    `Layer3BIdentityCoverAllChanReflClusterFreeHyp`, deriving `M_shell_sc` automatically via
    `mcJointWeibull_shell_and_e0prime_of_annulus_mgf` and eliminating `hrefl_non18` via `IC-R1d`
    without `hshift_refl_raw`. -/
theorem unifiedClusterFree_of_allChanReflClusterFree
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
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hall : Layer3BIdentityCoverAllChanReflClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverUnifiedClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos,
    hG_meas, hG_loc, hintr_mgf, hrem_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_cf_core,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hall
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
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
  have hM_shell_sc := (mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv
    K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib p_uv (fun _ ↦ 1) c_weib B_raw (fun α ↦ (hc_pos α).le) hB_nn hB_sub ψ_sc
    (fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.1 x v U)
    hψ_bdd
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.2 z U₁ U₂ hU)
    hweib_joint).2.1
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α)) (β_sc m)
      (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) := fun α m x ↦ by
    dsimp only [φ_sc, centredShiftScale, aff]
    exact continuous_const.mul
      (((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 x).sub
        continuous_const)
  have hex_rem : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) (δ : ℝ),
      ∃ ε_rem : ℕ → ℝ,
        0 < δ → ¬ IsPrimary18Channel4D (αs k) →
          Tendsto ε_rem atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (hybridReflRemSlot (fun i ↦ θ_sign (αs i))
                (fun i ↦ canonicalReflShift4D (αs i))
                (fun i ↦ φ_sc (αs i) m) k) y| ≤ ε_rem m := by
    intro n αs k δ
    by_cases h18 : IsPrimary18Channel4D (αs k)
    · exact ⟨fun _ ↦ 0, fun _ hn18 ↦ False.elim (hn18 h18)⟩
    · by_cases hδ : 0 < δ
      · obtain ⟨ε, h1, h2⟩ := hrem_non18 n αs k h18 hδ
        exact ⟨ε, fun _ _ ↦ ⟨h1, h2⟩⟩
      · exact ⟨fun _ ↦ 0, fun hδ' _ ↦ False.elim (hδ hδ')⟩
  choose ε_rem_fn hε_rem using hex_rem
  have hrefl_non18 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) F_s.1)
          atTop (𝓝 0) := by
    intro n αs _hnon18 F_s
    refine hrefl_sc_asymp_of_shift_and_rem_shell_decay N_lat a_lat β_sc hsp.1 hsp.2.2.2 hir
      (continuous_charPlaq G F_sc.rep) φ_sc hφ_cont θ_sign canonicalReflShift4D _ hM_shell_sc
      ε_rem_fn
      (fun n' αs' k' {_} hδ' hnot_ev ↦ ?_)
      (fun n' αs' k' {_} hδ' hnot_ev ↦ ?_)
      n αs F_s
    · have hn18 : ¬ IsPrimary18Channel4D (αs' k') := fun hk18 ↦
        hnot_ev (Eventually.of_forall fun m ↦
          primary18_siteShiftReflRem_eq_zero_icr L F_sc F_faith hplaq ℓ_conf M₁ β_cross δβ β_sc K
            base_rl p_uv higherEmbed (αs' k') hk18 m)
      exact (hε_rem n' αs' k' _ hδ' hn18).1
    · have hn18 : ¬ IsPrimary18Channel4D (αs' k') := fun hk18 ↦
        hnot_ev (Eventually.of_forall fun m ↦
          primary18_siteShiftReflRem_eq_zero_icr L F_sc F_faith hplaq ℓ_conf M₁ β_cross δβ β_sc K
            base_rl p_uv higherEmbed (αs' k') hk18 m)
      exact (hε_rem n' αs' k' _ hδ' hn18).2
  exact ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos,
    hG_meas, hG_loc, hintr_mgf, hrefl_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_cf_core,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩

/-- **`IC-R2c` (`Layer3BIdentityCoverAllChanReflMinimalHyp`):**
    Upgrades `Layer3BIdentityCoverUnifiedMinimalHyp` (`IC-W1c`) by eliminating `hrefl_sc_asymp`
    completely in favor of single-slot `siteShiftReflRem` off-diagonal shell decay `ε_rem → 0`
    solely on `¬ IsPrimary18Channel4D` slots relative to `canonicalReflShift4D`. -/
def Layer3BIdentityCoverAllChanReflMinimalHyp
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
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n),
      ¬ IsPrimary18Channel4D (αs k) →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_rem : ℕ → ℝ,
          Tendsto ε_rem atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) n
              (hybridReflRemSlot (fun i ↦ θ_sign (αs i))
                (fun i ↦ canonicalReflShift4D (αs i))
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) k) y| ≤
              ε_rem m) ∧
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

/-- Lattice-limit counterpart of `Layer3BIdentityCoverAllChanReflMinimalHyp`. -/
def Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp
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
    Layer3BIdentityCoverAllChanReflMinimalHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`IC-R2d` (`unifiedMinimal_of_allChanReflMinimal`):**
    Discharges `Layer3BIdentityCoverUnifiedMinimalHyp` (`IC-W1c`) from
    `Layer3BIdentityCoverAllChanReflMinimalHyp`, deriving `M_shell_sc` automatically via
    `mcJointWeibull_shell_and_e0prime_of_annulus_mgf` and eliminating `hrefl_non18` via `IC-R1d`
    without `hshift_refl_raw`. -/
theorem unifiedMinimal_of_allChanReflMinimal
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
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hall : Layer3BIdentityCoverAllChanReflMinimalHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverUnifiedMinimalHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos, hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, hrem_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_gram,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩ := hall
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hir := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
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
  have hM_shell_sc := (mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv
    K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
    L_weib p_uv (fun _ ↦ 1) c_weib B_raw (fun α ↦ (hc_pos α).le) hB_nn hB_sub ψ_sc
    (fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 z)
    (fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.1 x v U)
    hψ_bdd
    (fun α m z U₁ U₂ hU ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).2.2 z U₁ U₂ hU)
    hweib_joint).2.1
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α)) (β_sc m)
      (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) := fun α m x ↦ by
    dsimp only [φ_sc, centredShiftScale, aff]
    exact continuous_const.mul
      (((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m).1 x).sub
        continuous_const)
  have hex_rem : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) (δ : ℝ),
      ∃ ε_rem : ℕ → ℝ,
        0 < δ → ¬ IsPrimary18Channel4D (αs k) →
          Tendsto ε_rem atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (hybridReflRemSlot (fun i ↦ θ_sign (αs i))
                (fun i ↦ canonicalReflShift4D (αs i))
                (fun i ↦ φ_sc (αs i) m) k) y| ≤ ε_rem m := by
    intro n αs k δ
    by_cases h18 : IsPrimary18Channel4D (αs k)
    · exact ⟨fun _ ↦ 0, fun _ hn18 ↦ False.elim (hn18 h18)⟩
    · by_cases hδ : 0 < δ
      · obtain ⟨ε, h1, h2⟩ := hrem_non18 n αs k h18 hδ
        exact ⟨ε, fun _ _ ↦ ⟨h1, h2⟩⟩
      · exact ⟨fun _ ↦ 0, fun hδ' _ ↦ False.elim (hδ hδ')⟩
  choose ε_rem_fn hε_rem using hex_rem
  have hrefl_non18 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D), ¬ AllPrimary18Tuple4D αs →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) F_s.1)
          atTop (𝓝 0) := by
    intro n αs _hnon18 F_s
    refine hrefl_sc_asymp_of_shift_and_rem_shell_decay N_lat a_lat β_sc hsp.1 hsp.2.2.2 hir
      (continuous_charPlaq G F_sc.rep) φ_sc hφ_cont θ_sign canonicalReflShift4D _ hM_shell_sc
      ε_rem_fn
      (fun n' αs' k' {_} hδ' hnot_ev ↦ ?_)
      (fun n' αs' k' {_} hδ' hnot_ev ↦ ?_)
      n αs F_s
    · have hn18 : ¬ IsPrimary18Channel4D (αs' k') := fun hk18 ↦
        hnot_ev (Eventually.of_forall fun m ↦
          primary18_siteShiftReflRem_eq_zero_icr L F_sc F_faith hplaq ℓ_conf M₁ β_cross δβ β_sc K
            base_rl p_uv higherEmbed (αs' k') hk18 m)
      exact (hε_rem n' αs' k' _ hδ' hn18).1
    · have hn18 : ¬ IsPrimary18Channel4D (αs' k') := fun hk18 ↦
        hnot_ev (Eventually.of_forall fun m ↦
          primary18_siteShiftReflRem_eq_zero_icr L F_sc F_faith hplaq ℓ_conf M₁ β_cross δβ β_sc K
            base_rl p_uv higherEmbed (αs' k') hk18 m)
      exact (hε_rem n' αs' k' _ hδ' hn18).2
  exact ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, C_lf_1, G_loc,
    Higher, higherRank, higherEmbed, toBasis,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w,
    r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hpoly, hγ_lf, hM_mgf, hr_uv, hL_pos, hc_pos, hp_loop_le,
    hG_meas, hG_loc, hintr_mgf, hrefl_non18,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hrot_sc_mc, hward_anom, h0mp, hst, hw_floor, hSpec_gram,
    hr_base_pos, hWilsonC_power_log_bound, hball_ex⟩

end AllChanReflLayer3BWeld

/-! ## Section 3 (`IC-R3`): `SU(n)` `4 × 4` `.curvQuad` Quadrupole Gram Matrix (`∀ n ≥ 2`) -/

section SUNFourSectorGram

/-- Entrywise complex-conjugation (charge-conjugation) automorphism `U ↦ U*` on `SUNGroup n`. -/
def sunChargeConj {n : ℕ} : SUNGroup n →* SUNGroup n where
  toFun g :=
    ⟨⟨(starRingEnd ℂ).mapMatrix g.1.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hct : ((starRingEnd ℂ).mapMatrix g.1.1)ᴴ =
            (starRingEnd ℂ).mapMatrix (g.1.1)ᴴ := by
          ext i j
          simp [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply]
        rw [hct, ← map_mul, sun_mul_conjTranspose g, map_one]⟩,
      by
        change ((starRingEnd ℂ).mapMatrix g.1.1).det = 1
        rw [← RingHom.map_det, sun_det g, map_one]⟩
  map_one' := sun_ext (map_one (starRingEnd ℂ).mapMatrix)
  map_mul' g h := sun_ext (map_mul (starRingEnd ℂ).mapMatrix g.1.1 h.1.1)

@[simp]
private lemma sunChargeConj_invol {n : ℕ} (g : SUNGroup n) :
    sunChargeConj (sunChargeConj g) = g := by
  apply sun_ext
  ext i j
  change (starRingEnd ℂ) ((starRingEnd ℂ) (g.1.1 i j)) = g.1.1 i j
  simp

private lemma latticeCurvQuadRaw_sunChargeConj {n : ℕ} {N : Fin 4 → ℕ}
    (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → SUNGroup n) :
    latticeCurvQuadRaw (sunFundRep n) i j k l x (fun e ↦ sunChargeConj (U e)) =
      latticeCurvQuadRaw (sunFundRep n) i j k l x U := by
  have hop : ∀ a b : Fin 4,
      orientedPlaqHolonomy4D (fun e ↦ sunChargeConj (U e)) x a b =
        sunChargeConj (orientedPlaqHolonomy4D U x a b) := fun a b ↦ by
    unfold orientedPlaqHolonomy4D
    simp [map_mul, map_inv]
  unfold latticeCurvQuadRaw
  rw [hop i j, hop j i, hop k l, hop l k]
  let P := ((sunFundRep n).ρ (orientedPlaqHolonomy4D U x i j) -
      (sunFundRep n).ρ (orientedPlaqHolonomy4D U x j i)) *
    ((sunFundRep n).ρ (orientedPlaqHolonomy4D U x k l) -
      (sunFundRep n).ρ (orientedPlaqHolonomy4D U x l k))
  have hmat : (((sunFundRep n).ρ (sunChargeConj (orientedPlaqHolonomy4D U x i j)) -
        (sunFundRep n).ρ (sunChargeConj (orientedPlaqHolonomy4D U x j i))) *
      ((sunFundRep n).ρ (sunChargeConj (orientedPlaqHolonomy4D U x k l)) -
        (sunFundRep n).ρ (sunChargeConj (orientedPlaqHolonomy4D U x l k)))) =
      (starRingEnd ℂ).mapMatrix P := by
    dsimp only [P, sunFundRep]
    change ((starRingEnd ℂ).mapMatrix _ - (starRingEnd ℂ).mapMatrix _) *
        ((starRingEnd ℂ).mapMatrix _ - (starRingEnd ℂ).mapMatrix _) = _
    rw [← map_sub, ← map_sub, ← map_mul]
  rw [hmat]
  have htr : ((starRingEnd ℂ).mapMatrix P).trace = (starRingEnd ℂ) P.trace := by
    simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, map_sum]
    rfl
  rw [htr, Complex.conj_re]

/-- Concrete gauge-invariant `.curvQuad` electric-magnetic + spatial quadrupole observable
    `(F_{02}^2 + F_{12}^2) - (F_{03}^2 + F_{13}^2)` at site `0` on `SUNGroup n`:
    `(latticeCurvQuadRaw (sunFundRep n) 0 2 0 2 0 U +
      latticeCurvQuadRaw (sunFundRep n) 1 2 1 2 0 U) -
     (latticeCurvQuadRaw (sunFundRep n) 0 3 0 3 0 U +
      latticeCurvQuadRaw (sunFundRep n) 1 3 1 3 0 U)`. -/
def sunCurvQuadQuadrupoleObs (n M : ℕ) : (Link4D (cube4 M) → SUNGroup n) → ℝ :=
  fun U ↦
    (latticeCurvQuadRaw (sunFundRep n) 0 2 0 2 0 U +
      latticeCurvQuadRaw (sunFundRep n) 1 2 1 2 0 U) -
    (latticeCurvQuadRaw (sunFundRep n) 0 3 0 3 0 U +
      latticeCurvQuadRaw (sunFundRep n) 1 3 1 3 0 U)

/-- Concrete centered `4`-sector observable tuple
    `(0^{++}, 0^{-+}, 2^{++}_{01}, sunCurvQuadQuadrupoleObs)` at site `0` on `SUNGroup n`
    (`2 ≤ n`). -/
def sunPrimaryFourObs (n : ℕ) (hn : 2 ≤ n) (M : ℕ) [NeZero M] (β : ℝ) (i : Fin 4) :
    (Link4D (cube4 M) → SUNGroup n) → ℝ :=
  match i with
  | 0 => rescaledCubeField (sunGaugeCarrier n hn) 1 β (cube4 M) 0
  | 1 => plaqDualPseudoscalarField (sunGaugeCarrier n hn).wilsonPlaq 0
  | 2 => plaqStressTensorField (sunGaugeCarrier n hn).wilsonPlaq 0 1 0
  | 3 => sunCurvQuadQuadrupoleObs n M

private lemma actConfIso_ofPerm_apply_icr {M : ℕ} {G : Type*} [Group G]
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ ↦ M) → G)
    (y : Site4D (fun _ ↦ M)) (α : Fin 4) :
    actConfIso G (ofPerm σ) U (y, α) =
      U ((fun κ : Fin 4 ↦ y (σ⁻¹ κ)), σ α) :=
  rfl

private lemma orientedPlaqHolonomy4D_actConfIso_ofPerm_zero_icr {M : ℕ} {G : Type*} [Group G]
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (cube4 M) → G) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U) (0 : Site4D (cube4 M)) μ ν =
      orientedPlaqHolonomy4D U (0 : Site4D (cube4 M)) (σ μ) (σ ν) := by
  unfold cube4 at U ⊢
  have hsh : ∀ β : Fin 4,
      (fun κ : Fin 4 ↦ shiftSite4D (0 : Site4D (fun _ ↦ M)) β (σ⁻¹ κ)) =
        shiftSite4D (0 : Site4D (fun _ ↦ M)) (σ β) := fun β ↦ by
    funext κ
    unfold shiftSite4D
    have hinv_eq : σ⁻¹ κ = σ.symm κ := rfl
    rw [hinv_eq]
    by_cases hκ : κ = σ β
    · subst hκ
      rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      rfl
    · have hne : σ.symm κ ≠ β := fun heq ↦ hκ (by rw [← heq]; simp)
      rw [Function.update_of_ne hne, Function.update_of_ne hκ]
      rfl
  have hz : (fun κ : Fin 4 ↦ (0 : Site4D (fun _ ↦ M)) (σ⁻¹ κ)) = 0 := rfl
  unfold orientedPlaqHolonomy4D
  rw [actConfIso_ofPerm_apply_icr, actConfIso_ofPerm_apply_icr,
    actConfIso_ofPerm_apply_icr, actConfIso_ofPerm_apply_icr, hz, hsh μ, hsh ν]

private lemma latticeCurvQuadRaw_actConfIso_ofPerm_zero_icr {M : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (σ : Equiv.Perm (Fin 4)) (i j k l : Fin 4) (U : Link4D (cube4 M) → G) :
    latticeCurvQuadRaw R i j k l (0 : Site4D (cube4 M)) (actConfIso G (ofPerm σ) U) =
      latticeCurvQuadRaw R (σ i) (σ j) (σ k) (σ l) (0 : Site4D (cube4 M)) U := by
  have hop := orientedPlaqHolonomy4D_actConfIso_ofPerm_zero_icr σ U
  change -(((R.ρ (orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U)
            (0 : Site4D (cube4 M)) i j) -
          R.ρ (orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U)
            (0 : Site4D (cube4 M)) j i)) *
        (R.ρ (orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U)
            (0 : Site4D (cube4 M)) k l) -
          R.ρ (orientedPlaqHolonomy4D (actConfIso G (ofPerm σ) U)
            (0 : Site4D (cube4 M)) l k))).trace).re = _
  rw [hop i j, hop j i, hop k l, hop l k]
  rfl

private lemma continuous_latticeCurvQuadRaw_icr {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
  have htr : Continuous (fun U : Link4D N → G ↦
      (((R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
        (R.ρ (orientedPlaqHolonomy4D U x k l) -
          R.ρ (orientedPlaqHolonomy4D U x l k))).trace).re) :=
    Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun r _ ↦
        (continuous_apply r).comp ((continuous_apply r).comp hprod))
  exact htr.neg

private lemma sunFundRep_embedSU2_curvDiff_trace_icr {n : ℕ}
    (i₀ i₁ : Fin n) (hij : i₀ < i₁)
    (a₁ a₂ b₁ b₂ : SU2Group) :
    -((((sunFundRep n).ρ (embedSU2InSUN i₀ i₁ hij a₁) -
          (sunFundRep n).ρ (embedSU2InSUN i₀ i₁ hij a₂)) *
        ((sunFundRep n).ρ (embedSU2InSUN i₀ i₁ hij b₁) -
          (sunFundRep n).ρ (embedSU2InSUN i₀ i₁ hij b₂))).trace).re =
      -(((su2FundRep.ρ a₁ - su2FundRep.ρ a₂) *
          (su2FundRep.ρ b₁ - su2FundRep.ρ b₂)).trace).re := by
  let ι := embedSU2InSUN i₀ i₁ hij
  have hij_ne : i₀ ≠ i₁ := hij.ne
  have hsub : ∀ u v : SU2Group,
      (sunFundRep n).ρ (ι u) - (sunFundRep n).ρ (ι v) =
        Matrix.reindex (blockEquiv i₀ i₁ hij_ne) (blockEquiv i₀ i₁ hij_ne)
          (Matrix.fromBlocks (su2FundRep.ρ u - su2FundRep.ρ v) 0 0
            (0 : Matrix (ComplPair i₀ i₁) (ComplPair i₀ i₁) ℂ)) := fun u v ↦ by
    change embedMat2x2 i₀ i₁ hij_ne u.1.1 - embedMat2x2 i₀ i₁ hij_ne v.1.1 = _
    ext r c
    simp only [embedMat2x2, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (blockEquiv i₀ i₁ hij_ne).symm r with r₂ | r_c <;>
      rcases (blockEquiv i₀ i₁ hij_ne).symm c with c₂ | c_c <;>
      simp [su2FundRep]
  rw [hsub a₁ a₂, hsub b₁ b₂]
  have hmul :
      Matrix.reindex (blockEquiv i₀ i₁ hij_ne) (blockEquiv i₀ i₁ hij_ne)
          (Matrix.fromBlocks (su2FundRep.ρ a₁ - su2FundRep.ρ a₂) 0 0
            (0 : Matrix (ComplPair i₀ i₁) (ComplPair i₀ i₁) ℂ)) *
        Matrix.reindex (blockEquiv i₀ i₁ hij_ne) (blockEquiv i₀ i₁ hij_ne)
          (Matrix.fromBlocks (su2FundRep.ρ b₁ - su2FundRep.ρ b₂) 0 0
            (0 : Matrix (ComplPair i₀ i₁) (ComplPair i₀ i₁) ℂ)) =
      Matrix.reindex (blockEquiv i₀ i₁ hij_ne) (blockEquiv i₀ i₁ hij_ne)
        (Matrix.fromBlocks
          ((su2FundRep.ρ a₁ - su2FundRep.ρ a₂) * (su2FundRep.ρ b₁ - su2FundRep.ρ b₂))
          0 0 (0 : Matrix (ComplPair i₀ i₁) (ComplPair i₀ i₁) ℂ)) := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  have htr_reidx : ∀ B : Matrix (Fin 2 ⊕ ComplPair i₀ i₁) (Fin 2 ⊕ ComplPair i₀ i₁) ℂ,
      (Matrix.reindex (blockEquiv i₀ i₁ hij_ne) (blockEquiv i₀ i₁ hij_ne) B).trace =
        B.trace := fun B ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (blockEquiv i₀ i₁ hij_ne).symm fun k ↦ B k k
  have htr_fb : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (Matrix.fromBlocks A 0 0
        (0 : Matrix (ComplPair i₀ i₁) (ComplPair i₀ i₁) ℂ)).trace = A.trace := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_sum_type]
    simp
  rw [hmul, htr_reidx, htr_fb]

/-- **`IC-R3` (`sun_allCoupling_fourSector_strict_gram_dominance` — zero open hypotheses):**
    Concrete unconditional `4 × 4` `SU(n)` Gram theorem across **all ranks `2 ≤ n`** (including
    `SU(2)` and QCD `SU(3)`), **all box sides `2 ≤ M`**, and **all couplings `β : ℝ`**:
    extending `sunPrimaryThreeObs` (`IC-W2b4`) by the `.curvQuad` quadrupole observable
    `sunCurvQuadQuadrupoleObs n M`, `sunPrimaryFourObs n hn M β` has:
    1. Exact C-even charge-conjugation invariance on `Φ 3` and explicit witness `Φ 3 U₃ = 16`,
    2. Exact zero means across all `4` channels,
    3. Exact zero `12 / 12` off-diagonal covariances across all `i ≠ j` in `Fin 4`,
    4. Strictly positive diagonal variances across all `4` channels,
    5. Strictly diagonally dominant `4 × 4` Gram matrix. -/
theorem sun_allCoupling_fourSector_strict_gram_dominance
    (n : ℕ) (hn : 2 ≤ n) (M : ℕ) [NeZero M] (hM : 2 ≤ M) (β : ℝ) :
    (∀ U : Link4D (cube4 M) → SUNGroup n,
      sunCurvQuadQuadrupoleObs n M (fun e ↦ sunChargeConj (U e)) =
        sunCurvQuadQuadrupoleObs n M U) ∧
    (∃ U₃ : Link4D (cube4 M) → SUNGroup n, sunPrimaryFourObs n hn M β 3 U₃ = 16) ∧
    (∀ i : Fin 4,
      ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
        (sunPrimaryFourObs n hn M β i) = 0) ∧
    (∀ i j : Fin 4, i ≠ j →
      ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
        (fun U ↦ sunPrimaryFourObs n hn M β i U * sunPrimaryFourObs n hn M β j U) = 0) ∧
    (∀ i : Fin 4,
      0 < ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
        (fun U ↦ (sunPrimaryFourObs n hn M β i U) ^ 2)) ∧
    (∀ i : Fin 4,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
          (fun U ↦ sunPrimaryFourObs n hn M β i U * sunPrimaryFourObs n hn M β j U)| <
        ymExpect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (cube4 M)
          (fun U ↦ (sunPrimaryFourObs n hn M β i U) ^ 2)) := by
  let C_n := sunGaugeCarrier n hn
  let s_n := C_n.wilsonPlaq
  let Φ := sunPrimaryFourObs n hn M β
  have h3sec := sun_allCoupling_threeSector_strict_gram_dominance n hn M hM β
  have hceven : ∀ U : Link4D (cube4 M) → SUNGroup n,
      sunCurvQuadQuadrupoleObs n M (fun e ↦ sunChargeConj (U e)) =
        sunCurvQuadQuadrupoleObs n M U := fun U ↦ by
    unfold sunCurvQuadQuadrupoleObs
    simp only [latticeCurvQuadRaw_sunChargeConj]
  have hcont3 : Continuous (Φ 3) := by
    change Continuous (sunCurvQuadQuadrupoleObs n M)
    unfold sunCurvQuadQuadrupoleObs
    exact ((continuous_latticeCurvQuadRaw_icr (sunFundRep n) 0 2 0 2 0).add
      (continuous_latticeCurvQuadRaw_icr (sunFundRep n) 1 2 1 2 0)).sub
      ((continuous_latticeCurvQuadRaw_icr (sunFundRep n) 0 3 0 3 0).add
        (continuous_latticeCurvQuadRaw_icr (sunFundRep n) 1 3 1 3 0))
  let σ₂₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σ₀₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hcell0 : ∀ σ : Equiv.Perm (Fin 4),
      actCellIso (ofPerm σ) (0 : Site4D (cube4 M)) = 0 := fun _ ↦ rfl
  have hΦ3_swap23 : ∀ U : Link4D (cube4 M) → SUNGroup n,
      Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) = -Φ 3 U := fun U ↦ by
    change sunCurvQuadQuadrupoleObs n M (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) =
      -sunCurvQuadQuadrupoleObs n M U
    unfold sunCurvQuadQuadrupoleObs
    simp only [latticeCurvQuadRaw_actConfIso_ofPerm_zero_icr]
    have s0 : σ₂₃ 0 = 0 := by decide
    have s1 : σ₂₃ 1 = 1 := by decide
    have s2 : σ₂₃ 2 = 3 := by decide
    have s3 : σ₂₃ 3 = 2 := by decide
    rw [s0, s1, s2, s3]
    ring
  have hΦ3_swap01 : ∀ U : Link4D (cube4 M) → SUNGroup n,
      Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) = Φ 3 U := fun U ↦ by
    change sunCurvQuadQuadrupoleObs n M (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) =
      sunCurvQuadQuadrupoleObs n M U
    unfold sunCurvQuadQuadrupoleObs
    simp only [latticeCurvQuadRaw_actConfIso_ofPerm_zero_icr]
    have s0 : σ₀₁ 0 = 1 := by decide
    have s1 : σ₀₁ 1 = 0 := by decide
    have s2 : σ₀₁ 2 = 2 := by decide
    have s3 : σ₀₁ 3 = 3 := by decide
    rw [s0, s1, s2, s3]
    ring
  have hΦ0_swap23 : ∀ U : Link4D (cube4 M) → SUNGroup n,
      Φ 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) = Φ 0 U := fun U ↦ by
    change rescaledCubeField C_n 1 β (cube4 M) 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) =
      rescaledCubeField C_n 1 β (cube4 M) 0 U
    unfold rescaledCubeField aff
    have hc := plaqCubeCellField_actConfIso (L := M) (ofPerm σ₂₃) s_n
      C_n.wilsonPlaq_conj C_n.wilsonPlaq_inv 0 U
    rw [hcell0 σ₂₃] at hc
    rw [hc]
  have hΦ2_swap23 : ∀ U : Link4D (cube4 M) → SUNGroup n,
      Φ 2 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) = Φ 2 U := fun U ↦ by
    change plaqStressTensorField s_n 0 1 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) =
      plaqStressTensorField s_n 0 1 0 U
    have hc := plaqStressTensorField_actConfIso (L := M) (ofPerm σ₂₃) s_n
      C_n.wilsonPlaq_conj C_n.wilsonPlaq_inv 0 1 0 U
    have s0 : (ofPerm σ₂₃).perm 0 = 0 := by decide
    have s1 : (ofPerm σ₂₃).perm 1 = 1 := by decide
    rw [hcell0 σ₂₃, axisSign_ofPerm, axisSign_ofPerm, s0, s1, one_mul, one_mul] at hc
    exact hc
  have hΦ1_swap01 : ∀ U : Link4D (cube4 M) → SUNGroup n,
      Φ 1 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) = -Φ 1 U := fun U ↦ by
    change plaqDualPseudoscalarField s_n 0 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) =
      -plaqDualPseudoscalarField s_n 0 U
    have hc := plaqDualPseudoscalarField_ofPerm (L := M) σ₀₁ s_n
      C_n.wilsonPlaq_conj C_n.wilsonPlaq_inv 0 U
    have hz : actSite (ofPerm σ₀₁) (cube4Compat M (ofPerm σ₀₁)) 0 = 0 := rfl
    have hsg : ((Equiv.Perm.sign σ₀₁ : ℤ) : ℝ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
      norm_num
    rw [hz, hsg, neg_one_mul] at hc
    exact hc
  have hmean3 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ 3) = 0 := by
    have hinv : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ 3) :=
      ymExpect4D_actConfIso (SUNGroup n) (ofPerm σ₂₃) C_n.wilsonPlaq_conj
        C_n.wilsonPlaq_inv β (Φ 3)
    have hneg : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        -ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ 3) :=
      (congrArg (ymExpect4D (SUNGroup n) s_n β (cube4 M)) (funext hΦ3_swap23)).trans
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg (SUNGroup n) s_n β (cube4 M) (Φ 3))
    linarith
  have h03 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 0 U * Φ 3 U) = 0 := by
    have hinv : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 0 U * Φ 3 U) :=
      ymExpect4D_actConfIso (SUNGroup n) (ofPerm σ₂₃) C_n.wilsonPlaq_conj
        C_n.wilsonPlaq_inv β (fun U ↦ Φ 0 U * Φ 3 U)
    have hpt : (fun U ↦ Φ 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) = fun U ↦ -(Φ 0 U * Φ 3 U) := by
      funext U; rw [hΦ0_swap23 U, hΦ3_swap23 U, mul_neg]
    have hneg : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 0 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        -ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 0 U * Φ 3 U) :=
      (congrArg (ymExpect4D (SUNGroup n) s_n β (cube4 M)) hpt).trans
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg (SUNGroup n) s_n β (cube4 M)
          (fun U ↦ Φ 0 U * Φ 3 U))
    linarith
  have h13 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 1 U * Φ 3 U) = 0 := by
    have hinv : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 1 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U)) =
        ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 1 U * Φ 3 U) :=
      ymExpect4D_actConfIso (SUNGroup n) (ofPerm σ₀₁) C_n.wilsonPlaq_conj
        C_n.wilsonPlaq_inv β (fun U ↦ Φ 1 U * Φ 3 U)
    have hpt : (fun U ↦ Φ 1 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U)) = fun U ↦ -(Φ 1 U * Φ 3 U) := by
      funext U; rw [hΦ1_swap01 U, hΦ3_swap01 U, neg_mul]
    have hneg : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 1 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₀₁) U)) =
        -ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 1 U * Φ 3 U) :=
      (congrArg (ymExpect4D (SUNGroup n) s_n β (cube4 M)) hpt).trans
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg (SUNGroup n) s_n β (cube4 M)
          (fun U ↦ Φ 1 U * Φ 3 U))
    linarith
  have h23 : ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 2 U * Φ 3 U) = 0 := by
    have hinv : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 2 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 2 U * Φ 3 U) :=
      ymExpect4D_actConfIso (SUNGroup n) (ofPerm σ₂₃) C_n.wilsonPlaq_conj
        C_n.wilsonPlaq_inv β (fun U ↦ Φ 2 U * Φ 3 U)
    have hpt : (fun U ↦ Φ 2 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) = fun U ↦ -(Φ 2 U * Φ 3 U) := by
      funext U; rw [hΦ2_swap23 U, hΦ3_swap23 U, mul_neg]
    have hneg : ymExpect4D (SUNGroup n) s_n β (cube4 M)
        (fun U ↦ Φ 2 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U) *
          Φ 3 (actConfIso (SUNGroup n) (ofPerm σ₂₃) U)) =
        -ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 2 U * Φ 3 U) :=
      (congrArg (ymExpect4D (SUNGroup n) s_n β (cube4 M)) hpt).trans
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg (SUNGroup n) s_n β (cube4 M)
          (fun U ↦ Φ 2 U * Φ 3 U))
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij_n : i₀ < i₁ := by simp [i₀, i₁]
  let ι := embedSU2InSUN i₀ i₁ hij_n
  let e₀₂ : Link4D (cube4 M) := ((0 : Site4D (cube4 M)), (2 : Fin 4))
  let U₃ : Link4D (cube4 M) → SUNGroup n :=
    Function.update (fun _ ↦ 1) e₀₂ (ι su2ImagZ_icr)
  have h01_zmod : (0 : ZMod M) ≠ 1 := by
    intro h01_eq
    have h10 := (ZMod.natCast_eq_zero_iff 1 M).mp (by simpa using h01_eq.symm)
    exact absurd (Nat.le_of_dvd one_pos h10) (by omega)
  have hsh_ne : ∀ μ : Fin 4, shiftSite4D (0 : Site4D (cube4 M)) μ ≠ 0 := fun μ heq ↦ by
    have hc := congrFun heq μ
    simp [shiftSite4D] at hc
    exact h01_zmod hc.symm
  have hU₃_val : Φ 3 U₃ = 16 := by
    change sunCurvQuadQuadrupoleObs n M U₃ = 16
    have hp03 : orientedPlaqHolonomy4D U₃ 0 0 3 = 1 := by
      unfold orientedPlaqHolonomy4D U₃
      have n1 : ((0 : Site4D (cube4 M)), (0 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n2 : (shiftSite4D (0 : Site4D (cube4 M)) 0, (3 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n3 : (shiftSite4D (0 : Site4D (cube4 M)) 3, (0 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n4 : ((0 : Site4D (cube4 M)), (3 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      simp [Function.update_of_ne, n1, n2, n3, n4]
    have hp30 : orientedPlaqHolonomy4D U₃ 0 3 0 = 1 := by
      rw [orientedPlaqHolonomy4D_swap_inv, hp03, inv_one]
    have hp13 : orientedPlaqHolonomy4D U₃ 0 1 3 = 1 := by
      unfold orientedPlaqHolonomy4D U₃
      have n1 : ((0 : Site4D (cube4 M)), (1 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n2 : (shiftSite4D (0 : Site4D (cube4 M)) 1, (3 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n3 : (shiftSite4D (0 : Site4D (cube4 M)) 3, (1 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n4 : ((0 : Site4D (cube4 M)), (3 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      simp [Function.update_of_ne, n1, n2, n3, n4]
    have hp31 : orientedPlaqHolonomy4D U₃ 0 3 1 = 1 := by
      rw [orientedPlaqHolonomy4D_swap_inv, hp13, inv_one]
    have hp02 : orientedPlaqHolonomy4D U₃ 0 0 2 = ι su2ImagZ_icr⁻¹ := by
      unfold orientedPlaqHolonomy4D U₃
      have n1 : ((0 : Site4D (cube4 M)), (0 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n2 : (shiftSite4D (0 : Site4D (cube4 M)) 0, (2 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ hsh_ne 0 (congrArg Prod.fst h)
      have n3 : (shiftSite4D (0 : Site4D (cube4 M)) 2, (0 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      simp [e₀₂, Function.update_self, Function.update_of_ne, n1, n2, n3, map_inv]
    have hp20 : orientedPlaqHolonomy4D U₃ 0 2 0 = ι su2ImagZ_icr := by
      rw [orientedPlaqHolonomy4D_swap_inv, hp02, ← map_inv, inv_inv]
    have hp12 : orientedPlaqHolonomy4D U₃ 0 1 2 = ι su2ImagZ_icr⁻¹ := by
      unfold orientedPlaqHolonomy4D U₃
      have n1 : ((0 : Site4D (cube4 M)), (1 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      have n2 : (shiftSite4D (0 : Site4D (cube4 M)) 1, (2 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ hsh_ne 1 (congrArg Prod.fst h)
      have n3 : (shiftSite4D (0 : Site4D (cube4 M)) 2, (1 : Fin 4)) ≠ e₀₂ :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd h)
      simp [e₀₂, Function.update_self, Function.update_of_ne, n1, n2, n3, map_inv]
    have hp21 : orientedPlaqHolonomy4D U₃ 0 2 1 = ι su2ImagZ_icr := by
      rw [orientedPlaqHolonomy4D_swap_inv, hp12, ← map_inv, inv_inv]
    have hc03 : latticeCurvQuadRaw (sunFundRep n) 0 3 0 3 0 U₃ = 0 := by
      unfold latticeCurvQuadRaw; rw [hp03, hp30]; simp
    have hc13 : latticeCurvQuadRaw (sunFundRep n) 1 3 1 3 0 U₃ = 0 := by
      unfold latticeCurvQuadRaw; rw [hp13, hp31]; simp
    have hsu2_eight : -(((su2FundRep.ρ su2ImagZ_icr⁻¹ - su2FundRep.ρ su2ImagZ_icr) *
        (su2FundRep.ρ su2ImagZ_icr⁻¹ - su2FundRep.ρ su2ImagZ_icr)).trace).re = 8 := by
      rw [su2FundRep.ρ_inv]
      change -((((!![Complex.I, (0 : ℂ); 0, -Complex.I])ᴴ -
            !![Complex.I, (0 : ℂ); 0, -Complex.I]) *
          ((!![Complex.I, (0 : ℂ); 0, -Complex.I])ᴴ -
            !![Complex.I, (0 : ℂ); 0, -Complex.I])).trace).re = 8
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      norm_num
    have hc02 : latticeCurvQuadRaw (sunFundRep n) 0 2 0 2 0 U₃ = 8 := by
      unfold latticeCurvQuadRaw
      rw [hp02, hp20]
      exact (sunFundRep_embedSU2_curvDiff_trace_icr i₀ i₁ hij_n su2ImagZ_icr⁻¹ su2ImagZ_icr
        su2ImagZ_icr⁻¹ su2ImagZ_icr).trans hsu2_eight
    have hc12 : latticeCurvQuadRaw (sunFundRep n) 1 2 1 2 0 U₃ = 8 := by
      unfold latticeCurvQuadRaw
      rw [hp12, hp21]
      exact (sunFundRep_embedSU2_curvDiff_trace_icr i₀ i₁ hij_n su2ImagZ_icr⁻¹ su2ImagZ_icr
        su2ImagZ_icr⁻¹ su2ImagZ_icr).trans hsu2_eight
    unfold sunCurvQuadQuadrupoleObs
    rw [hc02, hc12, hc03, hc13]
    norm_num
  have hdiag3 : 0 < ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ (Φ 3 U) ^ 2) := by
    have : (linkHaar4D (SUNGroup n) (cube4 M)).IsOpenPosMeasure := by
      unfold linkHaar4D; infer_instance
    have hB_cont := continuous_wilsonBoltzmann4D (N := cube4 M) (SUNGroup n)
      C_n.continuous_wilsonPlaq β
    let g : (Link4D (cube4 M) → SUNGroup n) → ℝ := fun U ↦ wilsonBoltzmann4D s_n β U * (Φ 3 U) ^ 2
    have hg_cont : Continuous g := hB_cont.mul (hcont3.pow 2)
    have hg_nn : ∀ U, 0 ≤ g U := fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hU₃_ne : Φ 3 U₃ ≠ 0 := by rw [hU₃_val]; norm_num
    have hg_pos : 0 < g U₃ := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hU₃_ne)
    have hg_int : Integrable g (linkHaar4D (SUNGroup n) (cube4 M)) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_pos : 0 < ∫ U, g U ∂(linkHaar4D (SUNGroup n) (cube4 M)) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mpr
        (hg_cont.isOpen_support.measure_pos _ ⟨U₃, hg_pos.ne'⟩)
    have hZ_pos : 0 < wilsonPartition4D (SUNGroup n) s_n β (cube4 M) := by
      have h1_int : Integrable (wilsonBoltzmann4D s_n β) (linkHaar4D (SUNGroup n) (cube4 M)) :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) h1_int).mpr
        (hB_cont.isOpen_support.measure_pos _ ⟨U₃, (Real.exp_pos _).ne'⟩)
    unfold ymExpect4D
    exact div_pos hint_pos hZ_pos
  have hmean : ∀ i : Fin 4, ymExpect4D (SUNGroup n) s_n β (cube4 M) (Φ i) = 0 := fun i ↦ by
    fin_cases i
    · exact h3sec.1 0
    · exact h3sec.1 1
    · exact h3sec.1 2
    · exact hmean3
  have hoff : ∀ i j : Fin 4, i ≠ j →
      ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact h3sec.2.1 0 1 (by decide)
    · exact h3sec.2.1 0 2 (by decide)
    · exact h03
    · exact h3sec.2.1 1 0 (by decide)
    · exact h3sec.2.1 1 2 (by decide)
    · exact h13
    · exact h3sec.2.1 2 0 (by decide)
    · exact h3sec.2.1 2 1 (by decide)
    · exact h23
    · have hsw : (fun U ↦ Φ 3 U * Φ 0 U) = fun U ↦ Φ 0 U * Φ 3 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 3 U * Φ 0 U) = 0
      rw [hsw]; exact h03
    · have hsw : (fun U ↦ Φ 3 U * Φ 1 U) = fun U ↦ Φ 1 U * Φ 3 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 3 U * Φ 1 U) = 0
      rw [hsw]; exact h13
    · have hsw : (fun U ↦ Φ 3 U * Φ 2 U) = fun U ↦ Φ 2 U * Φ 3 U := funext fun _ ↦ mul_comm _ _
      change ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ 3 U * Φ 2 U) = 0
      rw [hsw]; exact h23
  have hdiag : ∀ i : Fin 4,
      0 < ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ (Φ i U) ^ 2) := fun i ↦ by
    fin_cases i
    · exact h3sec.2.2.1 0
    · exact h3sec.2.2.1 1
    · exact h3sec.2.2.1 2
    · exact hdiag3
  refine ⟨hceven, ⟨U₃, hU₃_val⟩, hmean, hoff, hdiag, fun i ↦ ?_⟩
  have hsum0 : ∑ j ∈ Finset.univ.erase i,
      |ymExpect4D (SUNGroup n) s_n β (cube4 M) (fun U ↦ Φ i U * Φ j U)| = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hoff i j (Finset.ne_of_mem_erase hj).symm, abs_zero]
  rw [hsum0]
  exact hdiag i

end SUNFourSectorGram

/-! ## Section 4 (`IC-R4`): Direct Master Welds of `IC-R2` into `J2` & `IC-C5` -/

section MasterAllChanReflWelds

/-- **`IC-R4a` (`j2_fourLayer_clayComplete4D_of_simplyConnected_allChanReflClusterFree`):**
    Feeds `Layer3BIdentityCoverAllChanReflClusterFreeAtLatticeLimitHyp` directly into `J2`
    (`spanningCutSet_fourLayer_clayComplete4D`) via `IC-R2b` + `IC-W1b3` (`0` `hrefl_sc_asymp`,
    `0` `hshift_refl_raw`). -/
theorem j2_fourLayer_clayComplete4D_of_simplyConnected_allChanReflClusterFree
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
    (hall : Layer3BIdentityCoverAllChanReflClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      unifiedClusterFree_of_allChanReflClusterFree (d_F := d_F) F_sc L F_faith hplaq hℓ M₁
        β_cross δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hall (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`IC-R4b` (`clayComplete4D_of_simplyConnected_allChanReflMinimal`):**
    Master simply-connected route delivering `GroundedYangMills4D G L`,
    `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point
    `HasTubePolyBound 1`, and `MCTA4a` CFT / trace-anomaly exclusions from
    `Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp` (`0` `hrefl_sc_asymp`,
    `0` `hshift_refl_raw`). -/
theorem clayComplete4D_of_simplyConnected_allChanReflMinimal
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
    (hall : Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp L F_sc ℓ_conf) :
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
  clayComplete4D_of_simplyConnected_unifiedMinimal L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (fun {d_F} F_faith {M₁} _ β_cross δβ_G β_sc K {_C₀} hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13 ↦
      unifiedMinimal_of_allChanReflMinimal (d_F := d_F) F_sc L F_faith hplaq hℓ M₁
        β_cross δβ_G β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal
        (hall (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
          h1 h2 h3 hK_top hKm hmatch h6 hν₀ h8 h9 h10 h11 h12 h13))

/-- **`IC-R4c` (`sun_clayComplete4D_of_allChanReflMinimal`):**
    Concrete `SUNGroup n` (`∀ n ≥ 2`) specialization of
    `clayComplete4D_of_simplyConnected_allChanReflMinimal`. -/
theorem sun_clayComplete4D_of_allChanReflMinimal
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
    (hall : Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp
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
  clayComplete4D_of_simplyConnected_allChanReflMinimal (sunIsCompactConnectedSimpleLieGroup n hn)
    (sunFaithfulGaugeCarrier n hn) rfl rfl hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span hall

/-- **`IC-R4d` (`su3_clayComplete4D_of_allChanReflMinimal`):**
    Concrete QCD `SU(3)` specialization (`SU3Group`, `n = 3`) of
    `sun_clayComplete4D_of_allChanReflMinimal`. -/
theorem su3_clayComplete4D_of_allChanReflMinimal
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo :
      ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₁ δβ_sc₁))
    (hall : Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf) :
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
  sun_clayComplete4D_of_allChanReflMinimal 3 (Nat.le_succ 2) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
    hcold_sc hlayer2A_span hall

end MasterAllChanReflWelds

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
