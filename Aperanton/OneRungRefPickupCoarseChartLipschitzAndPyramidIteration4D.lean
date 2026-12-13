/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
import Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

/-!
# Reference Pickup Continuity, Carrier Factorization, One-Sixteenth Coarse-Chart Lipschitz
# Response, Super-Coarse Fat-Ball Weld, and Uniform Multi-Rung Pyramid Iteration

## What this file proves

* ORPL1 (`continuous_stepSetIntegral_pair`, `continuous_stepSetCondExpect_pair`,
  `continuous_canonicalFineField`, `continuous_oneRungRefPickup`, `wideSliceRefPickup`,
  `wideSliceRefPickup_laws`, `oneRungRefPickupCarrier`, `wideSliceRefPickupCarrier`,
  `wideSliceRefPickup_eq_carrier`, `oneRungRefPickup_eq_carrier_and_laws`,
  `twoDensity_condExpect_diff_le_of_logRatio`, `oneRungRefPickup_interiorCoarse_diff_le`):
  proves joint coarse-and-fine continuity of the one-rung integral and conditional mean,
  proves global continuity of the canonical fine field and of both regional and wide-slice
  reference pickups, factors both pickups onto the matrix carrier group across all compact
  connected simple Lie groups (central covers included) with full coarse gauge invariance and
  two-collar locality, and proves exact cancellation of the Wilson-Boltzmann factor under
  interior coarse perturbations together with the sharp two-density log-ratio mean bound.
* ORPL2 (`unitary_conjSub_mul_eq_one_sub`, `unitary_plaqDeficit_diff_le_half_sum_mul_diff`,
  `twoSmoothBackgrounds_plaqDeficit_boxMean_sixteenth_lip_le`):
  proves the exact unitary conjugate-difference product identity, bounds the difference of two
  unitary plaquette deficits by half the sum of their identity deviations times their Frobenius
  distance, and proves on symmetric chart boxes around two quarter-curl-contracted smooth
  trilinear backgrounds that the damping dial cancels identically and the shifted
  plaquette-deficit box mean moves with the one-sixteenth factor of the level.
* ORPL3 (`siteInfDist_fineBlock4D_le_half_add_one`, `regCollar2_subset_superCoarseFatBall`,
  `oneRungRefPickupCarrier_superCoarseFatBall_contraction_and_mgf`):
  proves the doubled-torus halving inequality placing the two-collar of any coarse region inside
  a super-coarse fat ball of half the radius, and welds `oneRungRefPickupCarrier` directly into
  Root 922's fat-centre one-rung centred contraction and outer-shell exponential-moment theorems
  with all regularity, locality, and intra-super-block gauge premises discharged automatically.
* ORPL4 (`dyadicCushionBudget_fits_exponential_slice`, `geom_sixteenth_rung_sum_mul_quartic_le`,
  `multiRung_refPickup_pyramid_annulusCondCentred_mgf`):
  proves quadratic-vs-exponential cushion capacity so a fixed coarsest base radius accommodates
  linear cushion growth at every pyramid level, bounds the quartic-scaled one-sixteenth rung sum
  uniformly in both radius and rung count, and welds Root 929's nested-link-set telescope into
  Root 892's annulus exponential-moment and complement theorem.

## Domain of the theorems

Section 1 holds for all compact second-countable topological groups with Haar measure, and its
carrier factorization holds for every compact connected simple Lie group on doubled 4D tori.
Section 2 holds for all unitary matrix dimensions and all continuous midpoint-convex chart
densities on symmetric boxes. Section 3 holds across arbitrary three-level doubled 4D tori
and all compact connected simple Lie groups. Section 4 holds for all compact second-countable
groups across all pyramid heights and ultraviolet-window radii.
GRADE AT ENTRY (2026-12-08, the desk; root 953; the text read has the digest
3605180042 115776).

WHAT IT BINDS. The one-rung integral and conditional mean over a decidable set of fine
links of the density of one block step at a coarse field (stepSetIntegral,
stepSetCondExpect), the canonical fine field of a coarse field, root 931's reference
pickup oneRungRefPickup, the carrier range of the group (carrierRange, carrierOnto), root
922's centred bound on a fat ball of three doubled tori
(concentricFatBall_stepSetCondExpect_centred_le), the chart-box mean boxProbExpect, and
root 892's two pyramid bounds on Wilson's expectation ymExpect4D (pyrCondExpect,
trajCondExpect, softGoodExteriorEvent, annulusCondCentred).

WHAT IT PROVES.
(ORPL1) continuous_stepSetIntegral_pair, continuous_stepSetCondExpect_pair,
    continuous_canonicalFineField, continuous_oneRungRefPickup, wideSliceRefPickup,
    wideSliceRefPickup_laws, oneRungRefPickupCarrier, wideSliceRefPickupCarrier,
    wideSliceRefPickup_eq_carrier, oneRungRefPickup_eq_carrier_and_laws,
    twoDensity_condExpect_diff_le_of_logRatio, oneRungRefPickup_interiorCoarse_diff_le:
    THE REFERENCE PICKUP OF A RUNG AS A CONTINUOUS FUNCTION OF THE COARSE FIELD. The
    one-rung integral and the one-rung conditional mean of a continuous function are
    jointly continuous in the coarse field and the fine configuration; the canonical fine
    field is continuous in the coarse field; so the reference pickup is continuous. The
    reference pickup over an arbitrary decidable slice of fine links is continuous,
    bounded, invariant under coarse gauge changes, and equal to root 931's pickup at the
    slice of the non-tree links of a region. The pickup written on the carrier range
    equals the pickup on the group (central covers included), is continuous, bounded,
    invariant under every carrier-valued coarse gauge change, and reads only the coarse
    links of the 2-collar. Two normalized weighted means of a function bounded by B whose
    weights are within the factors e^(-delta), e^(delta) of each other differ by at most
    B (e^(2 delta) - 1). When two coarse fields agree on the coarse links based in the
    2-collar of a region and outside it, and the function reads only fine links based in
    that 2-collar, the two pickups differ by at most B (e^(2 delta) - 1), FROM the ratio
    of the two products of the stapled link kernels over the active coarse links within
    those factors at every value of the slice (hker_ratio).
(ORPL2) unitary_conjSub_mul_eq_one_sub, unitary_plaqDeficit_diff_le_half_sum_mul_diff,
    twoSmoothBackgrounds_plaqDeficit_boxMean_sixteenth_lip_le: THE ONE-SIXTEENTH RESPONSE
    BETWEEN TWO SMOOTH BACKGROUNDS. For unitary P: (P - 1)^H P = 1 - P; the deficits of
    two unitary matrices differ by at most (1/2)(|P1 - 1| + |P0 - 1|) |P1 - P0| in
    Frobenius norms. For two backgrounds with |Pi - 1| at most M_curl / 4 and
    |P1 - P0| at most D_curl / 4, and two chart densities on a symmetric box, each
    (c_kappa beta)-strongly midpoint convex, whose difference has slope
    (1/4) C_tilt beta D_curl, the odd part of the first of slope (1/4) C_tilt beta M_curl, with
    the chart holonomy Q equal to 1 at 0: the two box means of the shifted plaquette
    deficits differ by at most (1/16)(1 + 2 C_Q C_tilt / c_kappa) M_curl D_curl
    + (1/4)(C_Q^2 C_tilt sqrt(D) r / c_kappa + C_rem r^2) D_curl; the factor beta cancels.
(ORPL3) siteInfDist_fineBlock4D_le_half_add_one, regCollar2_subset_superCoarseFatBall,
    oneRungRefPickupCarrier_superCoarseFatBall_contraction_and_mgf: THE PICKUP OF A RUNG
    AS THE INPUT OF THE NEXT COARSER RUNG. On a doubled torus twice the distance of the
    blocks of two sites is at most their distance plus 1; the 2-collar of a region within
    R_Theta of z0 projects into the fat ball of radius (R_Theta + 3) / 2 of the next
    level. On three levels N_sc, Nc = 2 N_sc, Nf = 2 Nc: FROM the hypotheses of root 922's
    statement (the caps on the chart radii, the plaquette bounds on the collar at every
    value of the buffer set, the alignment bounds on the active links) and a Lipschitz
    bound L_ref of the pickup in the chart coordinates of the fat core (hPsi_lip): the
    one-rung conditional mean at the coarser level of the pickup times the chart event and
    the buffer event differs from its normalized value at a reference outside times the
    conditional mean of the two events by at most eps_sc times that conditional mean,
    eps_sc = L_ref chainSlopeConst(kappa_sc, l_sc, lam_sc, n_sc) / kappa_sc. The
    continuity, the bound, the locality and the gauge invariance that root 922 asks of the
    pickup are supplied by ORPL1.
(ORPL4) dyadicCushionBudget_fits_exponential_slice, geom_sixteenth_rung_sum_mul_quartic_le,
    multiRung_refPickup_pyramid_annulusCondCentred_mgf: THE SUM OVER THE RUNGS, UNIFORM IN
    THE RADIUS AND IN THE NUMBER OF RUNGS. (j + 1)^2 is at most 4 * 2^j, so
    C_pad (j + 1)^2 is at most 2^j R' when 4 C_pad <= R'. For R at most
    2^(r+1) (R' + 1) and 0 <= rho_pad <= 1/32: R^4 times the sum over j < r + 1 of
    C_step (1/16)^(r+1-j) rho_pad^(j+1) is at most C_step (R' + 1)^4. FROM a telescope of
    the pyramid conditional mean minus the field mean into r + 1 rung terms d_j, each not
    reading the trajectory links of its set Q_j, whose conditional means of
    exp(a d_j) and exp(-a d_j) over Q_(j+1) at a = R^4 / (c_R C_ann0) are at most
    exp(a C_step (1/16)^(r+1-j) rho_pad^(j+1)): the mean under Wilson's weight of
    exp(a |annulus mean|) on the soft good exterior event is at most
    e (2 exp(C_step (R' + 1)^4 / (c_R C_ann0)) + 1), a bound free of R and of r, and the
    weight of the complement of that event is at most R (a B + 1) times the mean of
    1 - cutoff.

HOW IT MEETS THE OTHER ROOTS. It is part (b) of the rung theorem with the composition of
the rungs (the proof line's 16.37 and the count of 16.38 (a)). ORPL1 makes root 931's
pickup an admissible input of root 922's fat-ball statement one level up; ORPL3 is that
composition for one pair of rungs; ORPL2 is the chart-box form of the Lipschitz constant
that ORPL3 asks; ORPL4 is the sum over the rungs in the form that the finish line's S3
(hmgf) asks, with the per-rung size (1/16)^(r+1-j) rho_pad^(j+1). S3 is reached FROM the
telescope and the per-rung bounds.

ITS STRENGTH. The continuity and law statements of ORPL1, the two-density bound, ORPL2,
the two distance statements and the two budget statements have no hypothesis beyond the
ones they name. oneRungRefPickup_interiorCoarse_diff_le takes the kernel ratio hker_ratio;
ORPL3's weld takes root 922's hypotheses and the Lipschitz bound hPsi_lip; ORPL4's weld
takes the telescope htel_eq and the per-rung bounds hstep_pos, hstep_neg; no statement of
the module derives them. ORPL2 is on chart boxes and binds no lattice weight.

THE DOMAIN OF ITS THEOREMS. ORPL1: every compact second countable Hausdorff group with a
continuous plaquette function, every doubled 4D torus, every decidable set of fine links;
the carrier forms for every compact connected simple Lie group. ORPL2: unitary matrices of
every dimension, symmetric boxes of every dimension, r > 0, c_kappa > 0, beta > 0. ORPL3:
every compact connected simple Lie group, three doubled tori, 0 < a_ker <= 1 / (10^17 d^2),
beta_sc >= 0. ORPL4: every compact second countable Hausdorff group with a continuous
plaquette function, R >= 1, 2^(r+1) (R' + 1) <= R + 1, R <= 2^(r+1) (R' + 1), c_R > 0,
C_ann0 > 0, C_step >= 0, 0 <= rho_pad <= 1/32.

THE CONTROL WORKS: the false claim ((j + 1)^2 <= 2^j for every j; the module proves
4 * 2^j, and j = 1 gives 4 > 2) is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the twenty-one names of the module's header is a declaration of the module;
its probe has twenty-three axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

noncomputable section

/-!
## Section 1 (ORPL1): Joint Continuity, Wide-Slice & Regional Reference Pickups,
   Carrier Factorization Across Central Covers, and Core-Perturbation Boltzmann Cancellation
-/

/-- **`ORPL1` (`continuous_stepSetIntegral_pair`).**
    The one-rung integral of a continuous function `h` over any decidable set `S` of fine links
    is jointly continuous in the coarse field `Vc` and the fine configuration `U`. -/
theorem continuous_stepSetIntegral_pair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) :
    Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h p.1 p.2) := by
  have hpatch : Continuous
      (fun q : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
        patchLinks S q.2 q.1.2) :=
    (continuous_patchLinks_pair G S).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hker : Continuous
      (fun q : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S q.2 q.1.2) q.1.1) :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (hpatch.prodMk (continuous_fst.comp continuous_fst))
  have hint : Continuous
      (fun q : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S q.2 q.1.2) q.1.1 *
          wilsonBoltzmann4D s β (patchLinks S q.2 q.1.2) *
          h (patchLinks S q.2 q.1.2)) :=
    (hker.mul ((continuous_wilsonBoltzmann4D G hs β).comp hpatch)).mul (hh.comp hpatch)
  have hpar := continuous_parametric_integral_of_continuous
    (μ := Measure.pi (fun _ : Subtype S ↦ probHaar G))
    (f := fun (p : (Link4D Nc → G) × (Link4D Nf → G)) (u : Subtype S → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u p.2) p.1 *
        wilsonBoltzmann4D s β (patchLinks S u p.2) * h (patchLinks S u p.2))
    hint isCompact_univ
  simp only [Measure.restrict_univ] at hpar
  exact hpar

/-- **`ORPL1` (`continuous_stepSetCondExpect_pair`).**
    The one-rung conditional mean of a continuous function `h` over any decidable set `S` of
    fine links is jointly continuous in `(Vc, U)`. -/
theorem continuous_stepSetCondExpect_pair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) :
    Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h p.1 p.2) := by
  have hnum := continuous_stepSetIntegral_pair G (Nf := Nf) (Nc := Nc) hs a β S hh
  have hden := continuous_stepSetIntegral_pair G (Nf := Nf) (Nc := Nc) hs a β S
    (h := fun _ ↦ (1 : ℝ)) continuous_const
  have hden_eq : (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S p.1 p.2) =
      fun p ↦ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ (1 : ℝ)) p.1 p.2 :=
    funext fun p ↦ stepSetPartition_eq_stepSetIntegral G s a β S p.1 p.2
  have hden_c : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S p.1 p.2) := by
    rw [hden_eq]; exact hden
  have heq : (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h p.1 p.2) =
      fun p ↦ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h p.1 p.2 /
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S p.1 p.2 :=
    funext fun p ↦ stepSetCondExpect_eq_div G s a β S h p.1 p.2
  rw [heq]
  exact hnum.div hden_c fun p ↦ (stepSetPartition_pos G hs a β S p.1 p.2).ne'

/-- **`ORPL1` (`continuous_canonicalFineField`).**
    The canonical fine field `Vc ↦ canonicalFineField hNf Vc` is continuous. -/
theorem continuous_canonicalFineField
    {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (canonicalFineField (G := G) hNf) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have hfn : (fun Vc : Link4D Nc → G ↦ canonicalFineField hNf Vc e) =
        fun Vc ↦ bif ((blockSiteEquiv hNf).symm e.1).2 e.2
          then Vc (fineBlock4D hNf e.1, e.2) else 1 :=
      funext fun Vc ↦ extendTreeOne_nonTree (canonicalCoarseBg hNf Vc) ⟨e, hnt⟩
    rw [hfn]
    cases ((blockSiteEquiv hNf).symm e.1).2 e.2
    · exact continuous_const
    · exact continuous_apply (fineBlock4D hNf e.1, e.2)
  · have hfn : (fun Vc : Link4D Nc → G ↦ canonicalFineField hNf Vc e) = fun _ ↦ (1 : G) :=
      funext fun Vc ↦ extendTreeOne_tree (canonicalCoarseBg hNf Vc) hnt
    rw [hfn]
    exact continuous_const

/-- **`ORPL1` (`continuous_oneRungRefPickup`).**
    Root 931's regional reference pickup `Vc ↦ oneRungRefPickup G hNf s a β Λ F Vc` is
    continuous whenever `s` and `F` are continuous. -/
theorem continuous_oneRungRefPickup
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    Continuous (oneRungRefPickup G hNf s a β Λ F) := by
  change Continuous ((fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F p.1 p.2) ∘
    fun Vc ↦ (Vc, canonicalFineField hNf Vc))
  exact (continuous_stepSetCondExpect_pair G hs a β (regNonTreeLinkSet hNf Λ) hF).comp
    (continuous_id.prodMk (continuous_canonicalFineField hNf))

/-- **`ORPL1` (`wideSliceRefPickup`).**
    Reference pickup over an arbitrary decidable fine-link slice `S` (including wide pyramid
    slices where interior cells are integrated over rather than excised):
    `stepSetCondExpect G s a β S F Vc (canonicalFineField hNf Vc)`. -/
def wideSliceRefPickup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) : ℝ :=
  stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc (canonicalFineField hNf Vc)

/-- **`ORPL1` (`wideSliceRefPickup_laws`).**
    Global continuity, uniform bound, coarse gauge invariance for every decidable slice `S`,
    and exact specialization to `oneRungRefPickup` at `S = regNonTreeLinkSet hNf Λ`. -/
theorem wideSliceRefPickup_laws
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ U, |F U| ≤ B) :
    Continuous (wideSliceRefPickup G hNf s a β S F) ∧
    (∀ Vc, |wideSliceRefPickup G hNf s a β S F Vc| ≤ B) ∧
    (∀ (g_c : Site4D Nc → G),
      (∀ U : Link4D Nf → G, F (gaugeTransform4D (blockLiftGauge hNf g_c) U) = F U) →
      ∀ Vc : Link4D Nc → G,
        wideSliceRefPickup G hNf s a β S F (gaugeTransform4D g_c Vc) =
          wideSliceRefPickup G hNf s a β S F Vc) ∧
    (∀ Λ : Finset (Site4D Nc),
      wideSliceRefPickup G hNf s a β (regNonTreeLinkSet hNf Λ) F =
        oneRungRefPickup G hNf s a β Λ F) := by
  refine ⟨by
      change Continuous ((fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F p.1 p.2) ∘
        fun Vc ↦ (Vc, canonicalFineField hNf Vc))
      exact (continuous_stepSetCondExpect_pair G hs a β S hF).comp
        (continuous_id.prodMk (continuous_canonicalFineField hNf)),
    fun Vc ↦ abs_stepSetCondExpect_le G hs a β S hF.measurable hB Vc
      (canonicalFineField hNf Vc),
    fun g_c hF_inv Vc ↦ ?_,
    fun _ ↦ rfl⟩
  unfold wideSliceRefPickup
  have hcov := stepSetCondExpect_gaugeTransform G hNf hs hs_conj a β S F
    (blockLiftGauge hNf g_c) Vc (canonicalFineField hNf Vc)
  rw [coarseGaugeOf_blockLiftGauge hNf g_c, ← canonicalFineField_gaugeTransform hNf g_c Vc]
    at hcov
  rw [hcov, show (fun U' ↦ F (gaugeTransform4D (blockLiftGauge hNf g_c) U')) = F
    from funext hF_inv]

/-- **`ORPL1` (`oneRungRefPickupCarrier`).**
    Regional reference pickup evaluated directly on `carrierRange L`, providing a globally
    continuous `(Link4D Nc → carrierRange L) → ℝ` pickup for the next coarser rung across all
    compact connected simple Lie groups (non-faithful central covers included). -/
def oneRungRefPickupCarrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) (V_H : Link4D Nc → carrierRange L) : ℝ :=
  oneRungRefPickup (carrierRange L) hNf (matrixPlaq L) a β Λ Ψ_in V_H

/-- **`ORPL1` (`wideSliceRefPickupCarrier`).**
    Wide-slice reference pickup evaluated directly on `carrierRange L`. -/
def wideSliceRefPickupCarrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) (V_H : Link4D Nc → carrierRange L) : ℝ :=
  wideSliceRefPickup (carrierRange L) hNf (matrixPlaq L) a β S Ψ_in V_H

private lemma matrixPlaq_conj_orpl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (h u : carrierRange L) :
    matrixPlaq L (h * u * h⁻¹) = matrixPlaq L u := by
  change (Matrix.trace ((h * u * h⁻¹ : carrierRange L).1.1)).re =
    (Matrix.trace (u.1.1)).re
  have hmul : (h * u * h⁻¹ : carrierRange L).1.1 = (h.1.1 * u.1.1) * (h⁻¹).1.1 := rfl
  have hinv : (h⁻¹).1.1 * h.1.1 = 1 := by
    change ((h⁻¹ * h : carrierRange L).1.1) = 1
    rw [inv_mul_cancel]
    rfl
  rw [hmul, Matrix.trace_mul_comm (h.1.1 * u.1.1) (h⁻¹).1.1, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

private lemma carrierOnto_canonicalFineField_orpl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G) :
    (fun e : Link4D Nf ↦ carrierOnto L (canonicalFineField hNf Vc e)) =
      canonicalFineField hNf (fun ℓ ↦ carrierOnto L (Vc ℓ)) := by
  funext e
  unfold canonicalFineField
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [extendTreeOne_nonTree (canonicalCoarseBg hNf Vc) ⟨e, hnt⟩,
      extendTreeOne_nonTree (canonicalCoarseBg hNf (fun ℓ ↦ carrierOnto L (Vc ℓ))) ⟨e, hnt⟩]
    change carrierOnto L (bif ((blockSiteEquiv hNf).symm e.1).2 e.2
        then Vc (fineBlock4D hNf e.1, e.2) else 1) =
      bif ((blockSiteEquiv hNf).symm e.1).2 e.2
        then carrierOnto L (Vc (fineBlock4D hNf e.1, e.2)) else 1
    cases ((blockSiteEquiv hNf).symm e.1).2 e.2
    · exact map_one (carrierOnto L)
    · rfl
  · rw [extendTreeOne_tree (canonicalCoarseBg hNf Vc) hnt,
      extendTreeOne_tree (canonicalCoarseBg hNf (fun ℓ ↦ carrierOnto L (Vc ℓ))) hnt,
      map_one (carrierOnto L)]

private lemma stepSetIntegral_carrierOnto_eq_orpl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {Ψ_in : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ_in)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U =
      stepSetIntegral (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a β S Ψ_in
        (fun ℓ ↦ carrierOnto L (Vc ℓ)) (fun e ↦ carrierOnto L (U e)) := by
  let H := carrierRange L
  let π_S : (Subtype S → G) → (Subtype S → H) := fun u e ↦ carrierOnto L (u e)
  have hmp : MeasurePreserving π_S
      (Measure.pi fun _ : Subtype S ↦ probHaar G)
      (Measure.pi fun _ : Subtype S ↦ probHaar H) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
  let V_H : Link4D Nc → H := fun ℓ ↦ carrierOnto L (Vc ℓ)
  let U_H : Link4D Nf → H := fun e ↦ carrierOnto L (U e)
  let g_H : (Subtype S → H) → ℝ := fun u_H ↦
    stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (patchLinks S u_H U_H) V_H *
      wilsonBoltzmann4D (matrixPlaq L) β (patchLinks S u_H U_H) *
      Ψ_in (patchLinks S u_H U_H)
  have hp_c : Continuous (fun u_H : Subtype S → H ↦ patchLinks S u_H U_H) :=
    (continuous_patchLinks_pair H S).comp (continuous_const.prodMk continuous_id)
  have hgH_c : Continuous g_H :=
    (((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) (continuous_matrixPlaq L) a
        V_H).comp hp_c).mul
      ((continuous_wilsonBoltzmann4D H (continuous_matrixPlaq L) β).comp hp_c)).mul
      (hΨ.comp hp_c)
  have hpatch_onto : ∀ u : Subtype S → G,
      (fun e : Link4D Nf ↦ carrierOnto L (patchLinks S u U e)) =
        patchLinks S (π_S u) U_H := fun u ↦ by
    funext e
    by_cases he : S e
    · rw [patchLinks_of_pos S u U he, patchLinks_of_pos S (π_S u) U_H he]
    · rw [patchLinks_of_neg S u U he, patchLinks_of_neg S (π_S u) U_H he]
  have hwb_onto : ∀ W : Link4D Nf → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β W =
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (W e)) := fun W ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) (Finset.sum_congr rfl fun p _ ↦ ?_))
    unfold plaquetteHolonomy4D
    have hhom : carrierOnto L
        (W (p.1, p.2.1.1) * W (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (W (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (W (p.1, p.2.1.2))⁻¹) =
        carrierOnto L (W (p.1, p.2.1.1)) *
          carrierOnto L (W (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
          (carrierOnto L (W (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
          (carrierOnto L (W (p.1, p.2.1.2)))⁻¹ := by
      simp only [map_mul, map_inv]
    rw [← hhom]; rfl
  have hsm : AEStronglyMeasurable g_H
      (Measure.map π_S (Measure.pi fun _ : Subtype S ↦ probHaar G)) := by
    rw [hmp.map_eq]; exact hgH_c.aestronglyMeasurable
  have hmap := integral_map (μ := Measure.pi fun _ : Subtype S ↦ probHaar G)
    hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hmap
  unfold stepSetIntegral
  refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans hmap.symm
  dsimp only [g_H, V_H]
  rw [stapledBlockKer_carrierOnto_eq L a (patchLinks S u U) Vc,
    hwb_onto (patchLinks S u U), hpatch_onto u]

/-- **`ORPL1` (`wideSliceRefPickup_eq_carrier`).**
    For every compact connected simple Lie group `(G, L)` and every decidable slice `S`,
    `wideSliceRefPickup` on `G` equals `wideSliceRefPickupCarrier` on `carrierRange L`. -/
theorem wideSliceRefPickup_eq_carrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {Ψ_in : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ_in)
    (Vc : Link4D Nc → G) :
    wideSliceRefPickup G hNf L.carrier.wilsonPlaq a β S
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc =
      wideSliceRefPickupCarrier L hNf a β S Ψ_in (fun ℓ ↦ carrierOnto L (Vc ℓ)) := by
  unfold wideSliceRefPickupCarrier wideSliceRefPickup
  rw [stepSetCondExpect_eq_div G L.carrier.wilsonPlaq a β S
      (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc (canonicalFineField hNf Vc),
    stepSetCondExpect_eq_div (carrierRange L) (matrixPlaq L) a β S Ψ_in
      (fun ℓ ↦ carrierOnto L (Vc ℓ))
      (canonicalFineField hNf (fun ℓ ↦ carrierOnto L (Vc ℓ))),
    stepSetPartition_eq_stepSetIntegral G L.carrier.wilsonPlaq a β S Vc
      (canonicalFineField hNf Vc),
    stepSetPartition_eq_stepSetIntegral (carrierRange L) (matrixPlaq L) a β S
      (fun ℓ ↦ carrierOnto L (Vc ℓ))
      (canonicalFineField hNf (fun ℓ ↦ carrierOnto L (Vc ℓ))),
    stepSetIntegral_carrierOnto_eq_orpl L a β S hΨ Vc (canonicalFineField hNf Vc),
    stepSetIntegral_carrierOnto_eq_orpl L a β S (Ψ_in := fun _ ↦ (1 : ℝ)) continuous_const
      Vc (canonicalFineField hNf Vc),
    carrierOnto_canonicalFineField_orpl L hNf Vc]

/-- **`ORPL1` (`oneRungRefPickup_eq_carrier_and_laws`).**
    Complete package for `oneRungRefPickupCarrier`: exact equality with `oneRungRefPickup` on `G`
    (central covers included), continuity on `Link4D Nc → carrierRange L`, uniform `BΨ` bound,
    invariance under every carrier-valued coarse gauge turn, and `2`-collar locality. -/
theorem oneRungRefPickup_eq_carrier_and_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    {Ψ_in : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ_in)
    {BΨ : ℝ} (hB : ∀ U_H, |Ψ_in U_H| ≤ BΨ) :
    (∀ Vc : Link4D Nc → G,
      oneRungRefPickup G hNf L.carrier.wilsonPlaq a β Λ
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc =
        oneRungRefPickupCarrier L hNf a β Λ Ψ_in (fun ℓ ↦ carrierOnto L (Vc ℓ))) ∧
    Continuous (oneRungRefPickupCarrier L hNf a β Λ Ψ_in) ∧
    (∀ V_H : Link4D Nc → carrierRange L,
      |oneRungRefPickupCarrier L hNf a β Λ Ψ_in V_H| ≤ BΨ) ∧
    (∀ g_H : Site4D Nc → carrierRange L,
      (∀ U_H : Link4D Nf → carrierRange L,
        Ψ_in (gaugeTransform4D (blockLiftGauge hNf g_H) U_H) = Ψ_in U_H) →
      ∀ V_H : Link4D Nc → carrierRange L,
        oneRungRefPickupCarrier L hNf a β Λ Ψ_in (gaugeTransform4D g_H V_H) =
          oneRungRefPickupCarrier L hNf a β Λ Ψ_in V_H) ∧
    ((∀ W₁ W₂ : Link4D Nf → carrierRange L,
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → W₁ e = W₂ e) →
        Ψ_in W₁ = Ψ_in W₂) →
      ∀ {V₁ V₂ : Link4D Nc → carrierRange L},
        (∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ → V₁ ℓ = V₂ ℓ) →
        oneRungRefPickupCarrier L hNf a β Λ Ψ_in V₁ =
          oneRungRefPickupCarrier L hNf a β Λ Ψ_in V₂) := by
  refine ⟨fun Vc ↦ wideSliceRefPickup_eq_carrier L hNf a β (regNonTreeLinkSet hNf Λ) hΨ Vc,
    continuous_oneRungRefPickup (carrierRange L) hNf (continuous_matrixPlaq L) a β Λ hΨ,
    fun V_H ↦ abs_oneRungRefPickup_le (carrierRange L) hNf (continuous_matrixPlaq L) a β Λ
      hΨ.measurable hB V_H,
    fun g_H hinv V_H ↦ oneRungRefPickup_gaugeTransform (carrierRange L) hNf
      (continuous_matrixPlaq L) (matrixPlaq_conj_orpl L) a β Λ g_H hinv V_H,
    fun hloc {_ _} hV ↦ oneRungRefPickup_congr_coarse (carrierRange L) hNf
      (continuous_matrixPlaq L) a β Λ hloc hV⟩

/-- **`ORPL1` (`twoDensity_condExpect_diff_le_of_logRatio`).**
    Sharp two-density log-ratio conditional-mean bound (`[44A]`): if `e^(-δ) w₀ ≤ w₁ ≤ e^δ w₀`
    (`0 ≤ δ`, `0 ≤ w₀`, `0 < ∫ w₀`, `0 < ∫ w₁`) and `|f| ≤ B`, then the two normalized weighted
    means differ by at most `B * (Real.exp (2 * δ) - 1)` (with zero factor-of-2 loss). -/
theorem twoDensity_condExpect_diff_le_of_logRatio
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w₁ w₀ f : Ω → ℝ} {B δ : ℝ}
    (hδ : 0 ≤ δ)
    (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (hw₁_int : Integrable w₁ μ) (hw₀_int : Integrable w₀ μ)
    (hw₁f_int : Integrable (fun x ↦ w₁ x * f x) μ)
    (hw₀f_int : Integrable (fun x ↦ w₀ x * f x) μ)
    (hZ₁ : 0 < ∫ x, w₁ x ∂μ) (hZ₀ : 0 < ∫ x, w₀ x ∂μ)
    (hratio : ∀ x, Real.exp (-δ) * w₀ x ≤ w₁ x ∧ w₁ x ≤ Real.exp δ * w₀ x)
    (hf_bd : ∀ x, |f x| ≤ B) :
    |(∫ x, w₁ x * f x ∂μ) / (∫ x, w₁ x ∂μ) -
        (∫ x, w₀ x * f x ∂μ) / (∫ x, w₀ x ∂μ)| ≤
      B * (Real.exp (2 * δ) - 1) := by
  let M₀ : ℝ := (∫ x, w₀ x * f x ∂μ) / (∫ x, w₀ x ∂μ)
  let g : Ω → ℝ := fun x ↦ f x - M₀
  let g_pos : Ω → ℝ := fun x ↦ max (g x) 0
  let g_neg : Ω → ℝ := fun x ↦ max (-(g x)) 0
  have hw₀g_int : Integrable (fun x ↦ w₀ x * g x) μ := by
    have heq : (fun x ↦ w₀ x * g x) = fun x ↦ w₀ x * f x - M₀ * w₀ x := by
      funext x; dsimp only [g]; ring
    rw [heq]; exact hw₀f_int.sub (hw₀_int.const_mul M₀)
  have hw₁g_int : Integrable (fun x ↦ w₁ x * g x) μ := by
    have heq : (fun x ↦ w₁ x * g x) = fun x ↦ w₁ x * f x - M₀ * w₁ x := by
      funext x; dsimp only [g]; ring
    rw [heq]; exact hw₁f_int.sub (hw₁_int.const_mul M₀)
  have hw₀abs_int : Integrable (fun x ↦ |w₀ x * g x|) μ := hw₀g_int.norm
  have hpos_eq : (fun x ↦ w₀ x * g_pos x) =
      fun x ↦ ((1 / 2 : ℝ) * |w₀ x * g x|) + (1 / 2 : ℝ) * (w₀ x * g x) := by
    funext x
    dsimp only [g_pos]
    rw [abs_mul, abs_of_nonneg (hw₀_nn x)]
    rcases le_total 0 (g x) with hge | hle
    · rw [max_eq_left hge, abs_of_nonneg hge]; ring
    · rw [max_eq_right hle, abs_of_nonpos hle]; ring
  have hneg_eq : (fun x ↦ w₀ x * g_neg x) =
      fun x ↦ ((1 / 2 : ℝ) * |w₀ x * g x|) - (1 / 2 : ℝ) * (w₀ x * g x) := by
    funext x
    dsimp only [g_neg]
    rw [abs_mul, abs_of_nonneg (hw₀_nn x)]
    rcases le_total 0 (g x) with hge | hle
    · rw [max_eq_right (by linarith), abs_of_nonneg hge]; ring
    · rw [max_eq_left (by linarith), abs_of_nonpos hle]; ring
  have hw₀pos_int : Integrable (fun x ↦ w₀ x * g_pos x) μ := by
    rw [hpos_eq]; exact (hw₀abs_int.const_mul _).add (hw₀g_int.const_mul _)
  have hw₀neg_int : Integrable (fun x ↦ w₀ x * g_neg x) μ := by
    rw [hneg_eq]; exact (hw₀abs_int.const_mul _).sub (hw₀g_int.const_mul _)
  have hint_g0 : (∫ x, w₀ x * g x ∂μ) = 0 := by
    have heq : (fun x ↦ w₀ x * g x) = fun x ↦ w₀ x * f x - M₀ * w₀ x := by
      funext x; dsimp only [g]; ring
    rw [heq, integral_sub hw₀f_int (hw₀_int.const_mul M₀), integral_const_mul]
    dsimp only [M₀]
    rw [div_mul_cancel₀ _ hZ₀.ne', sub_self]
  have hM₀_abs : |M₀| ≤ B := by
    dsimp only [M₀]
    rw [abs_div, abs_of_pos hZ₀, div_le_iff₀ hZ₀]
    calc |∫ x, w₀ x * f x ∂μ|
        ≤ ∫ x, |w₀ x * f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, B * w₀ x ∂μ := integral_mono_ae hw₀f_int.norm (hw₀_int.const_mul B)
          (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [abs_mul, abs_of_nonneg (hw₀_nn x), mul_comm]
            exact mul_le_mul_of_nonneg_right (hf_bd x) (hw₀_nn x))
      _ = B * ∫ x, w₀ x ∂μ := integral_const_mul B w₀
  have hP_eq_N : (∫ x, w₀ x * g_pos x ∂μ) = ∫ x, w₀ x * g_neg x ∂μ := by
    rw [hpos_eq, hneg_eq,
      integral_add (hw₀abs_int.const_mul _) (hw₀g_int.const_mul _),
      integral_sub (hw₀abs_int.const_mul _) (hw₀g_int.const_mul _),
      integral_const_mul (1 / 2 : ℝ) (fun x ↦ w₀ x * g x), hint_g0, mul_zero,
      add_zero, sub_zero]
  have hP_le : (∫ x, w₀ x * g_pos x ∂μ) ≤ B * ∫ x, w₀ x ∂μ := by
    -- Pointwise `g_pos x ≤ (f x + B) / 2 + (B - M₀) / 2`? Direct: `|g x| ≤ |f x| + |M₀| ≤ 2 * B`!
    rw [hpos_eq, integral_add (hw₀abs_int.const_mul _) (hw₀g_int.const_mul _),
      integral_const_mul (1 / 2 : ℝ) (fun x ↦ w₀ x * g x), hint_g0, mul_zero, add_zero,
      integral_const_mul]
    have habs_le : (∫ x, |w₀ x * g x| ∂μ) ≤ (2 * B) * ∫ x, w₀ x ∂μ := by
      calc (∫ x, |w₀ x * g x| ∂μ)
          ≤ ∫ x, (2 * B) * w₀ x ∂μ := integral_mono_ae hw₀abs_int (hw₀_int.const_mul (2 * B))
              (Eventually.of_forall fun x ↦ by
                dsimp only
                rw [abs_mul, abs_of_nonneg (hw₀_nn x), mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (hw₀_nn x)
                dsimp only [g]
                exact (abs_sub _ _).trans (by linarith [hf_bd x, hM₀_abs]))
        _ = (2 * B) * ∫ x, w₀ x ∂μ := integral_const_mul (2 * B) w₀
    linarith
  have hdiff_eq : (∫ x, w₁ x * f x ∂μ) / (∫ x, w₁ x ∂μ) - M₀ =
      (∫ x, w₁ x * g x ∂μ) / (∫ x, w₁ x ∂μ) := by
    have heq : (fun x ↦ w₁ x * g x) = fun x ↦ w₁ x * f x - M₀ * w₁ x := by
      funext x; dsimp only [g]; ring
    rw [heq, integral_sub hw₁f_int (hw₁_int.const_mul M₀), integral_const_mul,
      sub_div, mul_div_cancel_right₀ M₀ hZ₁.ne']
  have hZ₁_ge : Real.exp (-δ) * ∫ x, w₀ x ∂μ ≤ ∫ x, w₁ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hw₀_int.const_mul _) hw₁_int
      (Eventually.of_forall fun x ↦ (hratio x).1)
  have hg_split : ∀ x, g x = g_pos x - g_neg x := fun x ↦ by
    dsimp only [g_pos, g_neg]
    rcases le_total 0 (g x) with hge | hle
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  have hint_up : (∫ x, w₁ x * g x ∂μ) ≤
      (Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ := by
    have hpt : ∀ x, w₁ x * g x ≤
        Real.exp δ * (w₀ x * g_pos x) - Real.exp (-δ) * (w₀ x * g_neg x) := fun x ↦ by
      rw [hg_split x, mul_sub]
      have h1 : w₁ x * g_pos x ≤ Real.exp δ * (w₀ x * g_pos x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio x).2 (le_max_right _ _)
      have h2 : Real.exp (-δ) * (w₀ x * g_neg x) ≤ w₁ x * g_neg x := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hratio x).1 (le_max_right _ _)
      linarith
    calc (∫ x, w₁ x * g x ∂μ)
        ≤ ∫ x, (Real.exp δ * (w₀ x * g_pos x) - Real.exp (-δ) * (w₀ x * g_neg x)) ∂μ :=
          integral_mono_ae hw₁g_int
            ((hw₀pos_int.const_mul _).sub (hw₀neg_int.const_mul _))
            (Eventually.of_forall hpt)
      _ = Real.exp δ * (∫ x, w₀ x * g_pos x ∂μ) -
            Real.exp (-δ) * (∫ x, w₀ x * g_neg x ∂μ) := by
          rw [integral_sub (hw₀pos_int.const_mul _) (hw₀neg_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ := by
          rw [← hP_eq_N]; ring
  have hint_lo : -((Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ) ≤
      ∫ x, w₁ x * g x ∂μ := by
    have hpt : ∀ x,
        Real.exp (-δ) * (w₀ x * g_pos x) - Real.exp δ * (w₀ x * g_neg x) ≤ w₁ x * g x :=
      fun x ↦ by
        rw [hg_split x, mul_sub]
        have h1 : Real.exp (-δ) * (w₀ x * g_pos x) ≤ w₁ x * g_pos x := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hratio x).1 (le_max_right _ _)
        have h2 : w₁ x * g_neg x ≤ Real.exp δ * (w₀ x * g_neg x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hratio x).2 (le_max_right _ _)
        linarith
    calc -((Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ)
        = Real.exp (-δ) * (∫ x, w₀ x * g_pos x ∂μ) -
            Real.exp δ * (∫ x, w₀ x * g_neg x ∂μ) := by
          rw [← hP_eq_N]; ring
      _ = ∫ x, (Real.exp (-δ) * (w₀ x * g_pos x) - Real.exp δ * (w₀ x * g_neg x)) ∂μ := by
          rw [integral_sub (hw₀pos_int.const_mul _) (hw₀neg_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ x, w₁ x * g x ∂μ :=
          integral_mono_ae ((hw₀pos_int.const_mul _).sub (hw₀neg_int.const_mul _)) hw₁g_int
            (Eventually.of_forall hpt)
  have hK_nn : 0 ≤ (Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (integral_nonneg fun x ↦ mul_nonneg (hw₀_nn x) (le_max_right _ _))
  have habs_int : |∫ x, w₁ x * g x ∂μ| ≤
      (Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ :=
    abs_le.mpr ⟨hint_lo, hint_up⟩
  have hexp_pos : 0 < Real.exp (-δ) * ∫ x, w₀ x ∂μ := mul_pos (Real.exp_pos _) hZ₀
  have hexp_id : (Real.exp δ - Real.exp (-δ)) / Real.exp (-δ) = Real.exp (2 * δ) - 1 := by
    rw [sub_div, div_self (Real.exp_pos _).ne', ← Real.exp_sub, show δ - -δ = 2 * δ by ring]
  rw [hdiff_eq, abs_div, abs_of_pos hZ₁]
  calc |∫ x, w₁ x * g x ∂μ| / ∫ x, w₁ x ∂μ
      ≤ ((Real.exp δ - Real.exp (-δ)) * ∫ x, w₀ x * g_pos x ∂μ) /
          (Real.exp (-δ) * ∫ x, w₀ x ∂μ) :=
        (div_le_div_of_nonneg_right habs_int hZ₁.le).trans
          (div_le_div_of_nonneg_left hK_nn hexp_pos hZ₁_ge)
    _ = ((Real.exp δ - Real.exp (-δ)) / Real.exp (-δ)) *
          ((∫ x, w₀ x * g_pos x ∂μ) / ∫ x, w₀ x ∂μ) :=
        (div_mul_div_comm _ _ _ _).symm
    _ ≤ (Real.exp (2 * δ) - 1) * B := by
        rw [hexp_id]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hZ₀).mpr hP_le) ?_
        linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * δ)]
    _ = B * (Real.exp (2 * δ) - 1) := mul_comm _ _

private lemma continuous_condStepHol_orpl (G : Type*) [One G] [TopologicalSpace G]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath_orpl (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol_orpl G _ _ _).mul
    (continuous_condStepHol_orpl G _ _ _)).mul
    (continuous_condStepHol_orpl G _ _ _)).mul
    (continuous_condStepHol_orpl G _ _ _)

private lemma continuous_stapledPathHolonomy_orpl (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  exact ((continuous_fwdTransPath_orpl G _ η σ).mul
    ((continuous_apply _).mul (continuous_apply _))).mul
    (continuous_fwdTransPath_orpl G _ η σ).inv

/-- **`ORPL1` (`oneRungRefPickup_interiorCoarse_diff_le`).**
    Core-perturbation Wilson-Boltzmann cancellation on `oneRungRefPickup`: when two coarse fields
    `Vc₁, Vc₀` agree on the exterior `2`-ring `regCollarBlocks Nc 2 Λ \ Λ` and `F` reads fine
    links based in `regCollarBlocks Nc 2 Λ`, the fine patch onto `canonicalFineField` is
    identical on `regCollarBlocks Nc 2 Λ`, `wilsonBoltzmann4D` cancels with zero direct `β`
    variation, and `|oneRungRefPickup ... Vc₁ - oneRungRefPickup ... Vc₀| ≤ B * (e^(2 δ) - 1)`
    whenever the active coarse-link kernel product ratio stays within `[e^(-δ), e^δ]`. -/
theorem oneRungRefPickup_interiorCoarse_diff_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc))
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {B δ : ℝ}
    (hδ : 0 ≤ δ) (hB : ∀ U, |F U| ≤ B)
    (hF_loc : ∀ W₁ W₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → W₁ e = W₂ e) →
      F W₁ = F W₂)
    {Vc₁ Vc₀ : Link4D Nc → G}
    (hV_ring : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ → ℓ.1 ∉ Λ → Vc₁ ℓ = Vc₀ ℓ)
    (hker_ratio : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      let W₀ := patchLinks (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc₀)
      Real.exp (-δ) * (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₀ ℓ)) ≤
        (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₁ ℓ)) ∧
      (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₁ ℓ)) ≤
        Real.exp δ * (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₀ ℓ))) :
    |oneRungRefPickup G hNf s a β Λ F Vc₁ - oneRungRefPickup G hNf s a β Λ F Vc₀| ≤
      B * (Real.exp (2 * δ) - 1) := by
  let S := regNonTreeLinkSet hNf Λ
  let μ_S := Measure.pi (fun _ : Subtype S ↦ probHaar G)
  have hP_eq : ∀ (u : Subtype S → G) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      patchLinks S u (canonicalFineField hNf Vc₁) e =
        patchLinks S u (canonicalFineField hNf Vc₀) e := fun u e he ↦ by
    by_cases hS : S e
    · rw [patchLinks_of_pos S u _ hS, patchLinks_of_pos S u _ hS]
    · rw [patchLinks_of_neg S u _ hS, patchLinks_of_neg S u _ hS]
      unfold canonicalFineField
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have hnot_Λ : fineBlock4D hNf e.1 ∉ Λ := fun hΛ ↦ hS ⟨hnt, hΛ⟩
        rw [extendTreeOne_nonTree (canonicalCoarseBg hNf Vc₁) ⟨e, hnt⟩,
          extendTreeOne_nonTree (canonicalCoarseBg hNf Vc₀) ⟨e, hnt⟩]
        change (bif ((blockSiteEquiv hNf).symm e.1).2 e.2
            then Vc₁ (fineBlock4D hNf e.1, e.2) else 1) =
          bif ((blockSiteEquiv hNf).symm e.1).2 e.2
            then Vc₀ (fineBlock4D hNf e.1, e.2) else 1
        rw [hV_ring (fineBlock4D hNf e.1, e.2) he hnot_Λ]
      · rw [extendTreeOne_tree (canonicalCoarseBg hNf Vc₁) hnt,
          extendTreeOne_tree (canonicalCoarseBg hNf Vc₀) hnt]
  let w₁ : (Subtype S → G) → ℝ := fun u ↦
    regionalStepDensity G hNf s a β Λ Vc₁ (patchLinks S u (canonicalFineField hNf Vc₁))
  let w₀ : (Subtype S → G) → ℝ := fun u ↦
    regionalStepDensity G hNf s a β Λ Vc₀ (patchLinks S u (canonicalFineField hNf Vc₀))
  let f₀ : (Subtype S → G) → ℝ := fun u ↦
    F (patchLinks S u (canonicalFineField hNf Vc₀))
  have hw₁_eq_W₀ : ∀ u : Subtype S → G,
      w₁ u = regionalStepDensity G hNf s a β Λ Vc₁
        (patchLinks S u (canonicalFineField hNf Vc₀)) :=
    fun u ↦ regionalStepDensity_congr_collar G hNf s a β Λ Vc₁ (hP_eq u)
  have hf_eq : ∀ u : Subtype S → G,
      F (patchLinks S u (canonicalFineField hNf Vc₁)) = f₀ u :=
    fun u ↦ hF_loc _ _ (hP_eq u)
  have hrw1 : oneRungRefPickup G hNf s a β Λ F Vc₁ =
      (∫ u, w₁ u * f₀ u ∂μ_S) / (∫ u, w₁ u ∂μ_S) := by
    unfold oneRungRefPickup
    rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc₁
      (canonicalFineField hNf Vc₁)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp [w₁]; rw [hf_eq u])
  have hrw0 : oneRungRefPickup G hNf s a β Λ F Vc₀ =
      (∫ u, w₀ u * f₀ u ∂μ_S) / (∫ u, w₀ u ∂μ_S) := by
    unfold oneRungRefPickup
    exact stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc₀
      (canonicalFineField hNf Vc₀)
  have hreg_c : ∀ Vc : Link4D Nc → G,
      Continuous (fun u : Subtype S → G ↦
        regionalStepDensity G hNf s a β Λ Vc (patchLinks S u (canonicalFineField hNf Vc))) :=
    fun Vc ↦ by
      have hp_c : Continuous (fun u : Subtype S → G ↦
          patchLinks S u (canonicalFineField hNf Vc)) :=
        (continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id)
      unfold regionalStepDensity
      refine (continuous_finsetProd _ fun ℓ _ ↦ ?_).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)))
      · unfold stapledLinkKer
        have hact : Continuous (fun W : Link4D Nf → G ↦ stapledLinkAct s a W ℓ (Vc ℓ)) := by
          simp_rw [stapledLinkAct_def]
          exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
            continuous_finsetSum _ fun σ _ ↦
              hs.comp ((continuous_stapledPathHolonomy_orpl G ℓ η σ).inv.mul continuous_const))
        exact ((Real.continuous_exp.comp hact).div
          (continuous_stapledLinkNorm G Nf Nc hs a ℓ)
          fun W ↦ (stapledLinkNorm_pos G hs a W ℓ).ne').comp hp_c
      · refine hs.comp ?_
        unfold plaquetteHolonomy4D
        exact ((((continuous_apply _).comp hp_c).mul ((continuous_apply _).comp hp_c)).mul
          ((continuous_apply _).comp hp_c).inv).mul ((continuous_apply _).comp hp_c).inv
  have hf₀_c : Continuous f₀ :=
    hF.comp ((continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id))
  have hw₁_c : Continuous w₁ := hreg_c Vc₁
  have hw₀_c : Continuous w₀ := hreg_c Vc₀
  have hreg_pos : ∀ (Vc : Link4D Nc → G) (W : Link4D Nf → G),
      0 < regionalStepDensity G hNf s a β Λ Vc W := fun Vc W ↦
    mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a W ℓ (Vc ℓ)) (Real.exp_pos _)
  have hZ₁_pos : 0 < ∫ u, w₁ u ∂μ_S := by
    have hpos := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc₁
      (canonicalFineField hNf Vc₁)
    unfold stepSetPartition at hpos
    have hoff : ∀ (u : Subtype S → G) (e : Link4D Nf),
        fineBlock4D hNf e.1 ∉ Λ → patchLinks S u (canonicalFineField hNf Vc₁) e =
          canonicalFineField hNf Vc₁ e :=
      fun u e he ↦ patchLinks_of_neg S u _ fun hS ↦ he hS.2
    have hC_pos : 0 < (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
          stapledLinkKer G s a (canonicalFineField hNf Vc₁) ℓ (Vc₁ ℓ)) *
        Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
          s (plaquetteHolonomy4D (canonicalFineField hNf Vc₁) p)) :=
      mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a _ ℓ _) (Real.exp_pos _)
    have hfac : (∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (patchLinks S u (canonicalFineField hNf Vc₁)) Vc₁ *
            wilsonBoltzmann4D s β (patchLinks S u (canonicalFineField hNf Vc₁)) ∂μ_S) =
        (∫ u, w₁ u ∂μ_S) *
          ((∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
              stapledLinkKer G s a (canonicalFineField hNf Vc₁) ℓ (Vc₁ ℓ)) *
            Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
              s (plaquetteHolonomy4D (canonicalFineField hNf Vc₁) p))) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun u ↦
        blockStepDensity_eq_regional_mul_exterior G hNf s a β Λ Vc₁ (hoff u))
    rw [hfac] at hpos
    exact pos_of_mul_pos_left hpos hC_pos.le
  have hZ₀_pos : 0 < ∫ u, w₀ u ∂μ_S := by
    have hpos := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc₀
      (canonicalFineField hNf Vc₀)
    unfold stepSetPartition at hpos
    have hoff : ∀ (u : Subtype S → G) (e : Link4D Nf),
        fineBlock4D hNf e.1 ∉ Λ → patchLinks S u (canonicalFineField hNf Vc₀) e =
          canonicalFineField hNf Vc₀ e :=
      fun u e he ↦ patchLinks_of_neg S u _ fun hS ↦ he hS.2
    have hC_pos : 0 < (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
          stapledLinkKer G s a (canonicalFineField hNf Vc₀) ℓ (Vc₀ ℓ)) *
        Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
          s (plaquetteHolonomy4D (canonicalFineField hNf Vc₀) p)) :=
      mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a _ ℓ _) (Real.exp_pos _)
    have hfac : (∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (patchLinks S u (canonicalFineField hNf Vc₀)) Vc₀ *
            wilsonBoltzmann4D s β (patchLinks S u (canonicalFineField hNf Vc₀)) ∂μ_S) =
        (∫ u, w₀ u ∂μ_S) *
          ((∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
              stapledLinkKer G s a (canonicalFineField hNf Vc₀) ℓ (Vc₀ ℓ)) *
            Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
              s (plaquetteHolonomy4D (canonicalFineField hNf Vc₀) p))) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun u ↦
        blockStepDensity_eq_regional_mul_exterior G hNf s a β Λ Vc₀ (hoff u))
    rw [hfac] at hpos
    exact pos_of_mul_pos_left hpos hC_pos.le
  rw [hrw1, hrw0]
  refine twoDensity_condExpect_diff_le_of_logRatio μ_S hδ
    (fun u ↦ (hreg_pos Vc₀ _).le)
    (hw₁_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hw₀_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hw₁_c.mul hf₀_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hw₀_c.mul hf₀_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hZ₁_pos hZ₀_pos (fun u ↦ ?_) (fun u ↦ hB _)
  rw [hw₁_eq_W₀ u]
  dsimp only [w₀, regionalStepDensity]
  obtain ⟨hlo, hhi⟩ := hker_ratio u
  have hexp_nn : 0 ≤ Real.exp (β * ∑ p ∈ regCollarPlaquettes hNf Λ,
      s (plaquetteHolonomy4D (patchLinks S u (canonicalFineField hNf Vc₀)) p)) :=
    (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlo hexp_nn
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hhi hexp_nn

/-!
## Section 2 (ORPL2): Two-Background One-Sixteenth Coarse-Field Chart Lipschitz Response
   with Exact Damping-Dial Cancellation
-/

/-- **`ORPL2` (`unitary_conjSub_mul_eq_one_sub`).**
    For every unitary matrix `P ∈ Matrix.unitaryGroup (Fin d) ℂ`,
    `(P.1 - 1)ᴴ * P.1 = 1 - P.1`. -/
theorem unitary_conjSub_mul_eq_one_sub {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) :
    (P.1 - 1)ᴴ * P.1 = 1 - P.1 := by
  have hU : P.1ᴴ * P.1 = 1 := (Unitary.mem_iff.mp P.2).1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, hU, Matrix.one_mul]

/-- **`ORPL2` (`unitary_plaqDeficit_diff_le_half_sum_mul_diff`).**
    Difference of two unitary plaquette deficits:
    `|(d - Re tr P₁) - (d - Re tr P₀)| ≤ (1 / 2) (‖P₁ - 1‖_F + ‖P₀ - 1‖_F) ‖P₁ - P₀‖_F`. -/
theorem unitary_plaqDeficit_diff_le_half_sum_mul_diff {d : ℕ}
    (P₁ P₀ : Matrix.unitaryGroup (Fin d) ℂ) :
    |((d : ℝ) - (Matrix.trace P₁.1).re) - ((d : ℝ) - (Matrix.trace P₀.1).re)| ≤
      (1 / 2 : ℝ) * (frobNorm (P₁.1 - 1) + frobNorm (P₀.1 - 1)) * frobNorm (P₁.1 - P₀.1) := by
  rw [unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq P₁,
    unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq P₀]
  have hid : (1 / 2 : ℝ) * frobNorm (P₁.1 - 1) ^ 2 - (1 / 2 : ℝ) * frobNorm (P₀.1 - 1) ^ 2 =
      (1 / 2 : ℝ) * (frobNorm (P₁.1 - 1) + frobNorm (P₀.1 - 1)) *
        (frobNorm (P₁.1 - 1) - frobNorm (P₀.1 - 1)) := by ring
  have hsum_nn : 0 ≤ frobNorm (P₁.1 - 1) + frobNorm (P₀.1 - 1) :=
    add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  have hrev := frobNorm_sub_frobNorm_le (P₁.1 - 1) (P₀.1 - 1)
  have hsub : (P₁.1 - 1) - (P₀.1 - 1) = P₁.1 - P₀.1 := by abel
  rw [hsub] at hrev
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg hsum_nn]
  exact mul_le_mul_of_nonneg_left hrev (mul_nonneg (by norm_num) hsum_nn)

private lemma abs_frobInner_le_mul_orpl {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner X Y| ≤ frobNorm X * frobNorm Y := by
  by_cases hX0 : X = 0
  · rw [hX0, frobNorm_zero, zero_mul]; unfold frobInner; simp
  · have hXp : 0 < frobNorm X := frobNorm_pos_iff.mpr hX0
    let t : ℝ := frobInner X Y / frobNorm X ^ 2
    have hnn : 0 ≤ frobInner (Y - t • X) (Y - t • X) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm Y X, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm Y ^ 2 - t * frobInner X Y -
          (t * frobInner X Y - t * (t * frobNorm X ^ 2)) =
        frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2 := by
      dsimp [t]; field_simp [hXp.ne']; ring
    rw [hsimp] at hnn
    have hsq : (frobInner X Y) ^ 2 ≤ (frobNorm X * frobNorm Y) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hnn (sq_nonneg (frobNorm X))
      have hdiv : (frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2) * frobNorm X ^ 2 =
          (frobNorm X * frobNorm Y) ^ 2 - (frobInner X Y) ^ 2 := by
        field_simp [hXp.ne']
      rw [hdiv] at hm
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at habs

private lemma frobNorm_conjTranspose_orpl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  have hsq : frobNorm Aᴴ ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm A Aᴴ]
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at habs

private lemma frobNorm_neg_orpl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (-A) = frobNorm A := by
  have hsq : frobNorm (-A) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at habs

private lemma abs_trace_re_mul_le_frobNorm_orpl {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ frobNorm A * frobNorm B := by
  have heq : (Matrix.trace (A * B)).re = frobInner Aᴴ B := by
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose]
  rw [heq, ← frobNorm_conjTranspose_orpl A]
  exact abs_frobInner_le_mul_orpl Aᴴ B

private lemma boxIterIntegral_neg_symm_orpl :
    ∀ (D : ℕ) (r : ℝ) (f : (Fin D → ℝ) → ℝ),
      boxIterIntegral D (-r) r (fun x ↦ f (-x)) = boxIterIntegral D (-r) r f
  | 0, _, f => by
      dsimp only [boxIterIntegral]
      congr 1; funext i; exact Fin.elim0 i
  | D + 1, r, f => by
      dsimp only [boxIterIntegral]
      have hcons : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
          -(@Fin.cons D (fun _ ↦ ℝ) x₀ xs) = @Fin.cons D (fun _ ↦ ℝ) (-x₀) (-xs) := by
        intro x₀ xs; funext i
        refine @Fin.cases D (fun k ↦ -(@Fin.cons D (fun _ ↦ ℝ) x₀ xs) k =
          @Fin.cons D (fun _ ↦ ℝ) (-x₀) (-xs) k) rfl (fun _ ↦ rfl) i
      have hstep : ∀ x₀ : ℝ,
          boxIterIntegral D (-r) r (fun xs ↦ f (-(Fin.cons x₀ xs))) =
            boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons (-x₀) xs)) := fun x₀ ↦ by
        simp_rw [hcons x₀]
        exact boxIterIntegral_neg_symm_orpl D r (fun xs ↦ f (Fin.cons (-x₀) xs))
      simp_rw [hstep]
      have hint := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons u xs))) (a := -r) (b := r)
      simpa only [neg_neg] using hint

private lemma boxProbExpect_oddLinear_le_orpl {D : ℕ} {r κ L_lip ℓ_asym : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hL : 0 ≤ L_lip) (hℓ : 0 ≤ ℓ_asym)
    {W L_odd : (Fin D → ℝ) → ℝ} (hW_c : Continuous W) (hL_c : Continuous L_odd)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hL_odd : ∀ x, L_odd (-x) = -L_odd x)
    (hL_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |L_odd x - L_odd y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D (-r) r W L_odd| ≤ L_lip * ℓ_asym / κ := by
  have hlt : -r < r := by linarith
  let W_fam : ℝ → (Fin D → ℝ) → ℝ :=
    fun τ x ↦ (1 - τ) * ((W x + W (-x)) / 2) + τ * W x
  have hfam_c : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Continuous (W_fam τ) := fun τ _ ↦
    (continuous_const.mul ((hW_c.add (hW_c.comp continuous_neg)).div_const 2)).add
      (continuous_const.mul hW_c)
  have hneg_box : ∀ {x : Fin D → ℝ}, (∀ i, x i ∈ Set.Icc (-r) r) →
      ∀ i, (-x) i ∈ Set.Icc (-r) r := fun {x} hx i ↦ by
    change -x i ∈ Set.Icc (-r) r
    exact ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hfam_sc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_fam τ (fun i ↦ (x i + y i) / 2) ≤
        (W_fam τ x + W_fam τ y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro τ hτ x y hx hy
    have h1 := hW_sc x y hx hy
    have h2 := hW_sc (-x) (-y) (hneg_box hx) (hneg_box hy)
    have hmid_neg : (fun i : Fin D ↦ ((-x) i + (-y) i) / 2) =
        -(fun i : Fin D ↦ (x i + y i) / 2) := by
      funext i; change (-x i + -y i) / 2 = -((x i + y i) / 2); ring
    have hsq_neg : (∑ i : Fin D, ((-x) i - (-y) i) ^ 2) = ∑ i : Fin D, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by change (-x i - -y i) ^ 2 = _; ring
    rw [hmid_neg, hsq_neg] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith [hτ.1] : 0 ≤ (1 + τ) / 2)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith [hτ.2] : 0 ≤ (1 - τ) / 2)
    dsimp only [W_fam]; linarith
  have hfam_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y)| ≤
        ℓ_asym * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro s _ s' _ x y hx hy
    have hid : (W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y) =
        ((s' - s) / 2) * ((W x - W (-x)) - (W y - W (-y))) := by
      dsimp only [W_fam]; ring
    rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hm := mul_le_mul_of_nonneg_left (hW_asym x y hx hy)
      (div_nonneg (abs_nonneg (s' - s)) zero_le_two)
    linarith [show (|s' - s| / 2) * (2 * ℓ_asym * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
      ℓ_asym * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) by ring]
  have hresp := boxProbExpect_mean_response_le_of_family hlt hκ hL hℓ
    hfam_c hL_c hfam_sc hL_lip hfam_cross
  have h0_zero : boxProbExpect D (-r) r (W_fam 0) L_odd = 0 := by
    unfold boxProbExpect
    have hnum : boxIterIntegral D (-r) r (fun x ↦ L_odd x * Real.exp (-W_fam 0 x)) = 0 := by
      have hsym := boxIterIntegral_neg_symm_orpl D r (fun x ↦ L_odd x * Real.exp (-W_fam 0 x))
      have hev : ∀ x, W_fam 0 (-x) = W_fam 0 x := fun x ↦ by
        dsimp only [W_fam]; rw [neg_neg]; ring
      have hneg_fn : (fun x : Fin D → ℝ ↦ L_odd (-x) * Real.exp (-W_fam 0 (-x))) =
          fun x ↦ -(L_odd x * Real.exp (-W_fam 0 x)) := by
        funext x; rw [hL_odd x, hev x, neg_mul]
      rw [hneg_fn] at hsym
      have hneg_int : ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
          boxIterIntegral n (-r) r (fun x ↦ -g x) = -boxIterIntegral n (-r) r g := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ m ih =>
            intro g; dsimp only [boxIterIntegral]; simp_rw [ih]
            exact intervalIntegral.integral_neg
      rw [hneg_int] at hsym; linarith
    rw [hnum, zero_div]
  have h1_eq : W_fam 1 = W := by funext x; dsimp only [W_fam]; ring
  rw [h0_zero, h1_eq, sub_zero] at hresp
  exact hresp

/-- **`ORPL2` (`twoSmoothBackgrounds_plaqDeficit_boxMean_sixteenth_lip_le`).**
    Two-background `(1 / 16)` coarse-chart Lipschitz response (`16.37 (i)`, `[44B]`):
    comparing two `(1 / 4)`-curl-contracted smooth trilinear backgrounds `P₁, P₀`
    (`‖P_i - 1‖_F ≤ (1 / 4) M_curl`, `‖P₁ - P₀‖_F ≤ (1 / 4) Δ_curl`) under two
    `(c_κ * β)`-strongly midpoint-convex shifted chart densities `W₁, W₀` on `[-r, r]^D`
    with `Q 0 = 1`, `β / β = 1` cancels identically and the shifted plaquette-deficit box
    means differ by at most
    `(1 / 16) * ((1 + 2 * C_Q * C_tilt / c_κ) * M_curl * Δ_curl) +
     (1 / 4) * ((C_Q^2 * C_tilt * √D * r / c_κ + C_rem * r^2) * Δ_curl)`. -/
theorem twoSmoothBackgrounds_plaqDeficit_boxMean_sixteenth_lip_le
    {d D : ℕ} {r c_κ β M_curl Δ_curl C_Q C_rem C_tilt : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β)
    (hM : 0 ≤ M_curl) (hΔ : 0 ≤ Δ_curl)
    (hCQ : 0 ≤ C_Q) (_hCrem : 0 ≤ C_rem) (hCtilt : 0 ≤ C_tilt)
    (P₁ P₀ : Matrix.unitaryGroup (Fin d) ℂ)
    (hP₁_bd : frobNorm (P₁.1 - 1) ≤ (1 / 4 : ℝ) * M_curl)
    (hP₀_bd : frobNorm (P₀.1 - 1) ≤ (1 / 4 : ℝ) * M_curl)
    (hP_diff : frobNorm (P₁.1 - P₀.1) ≤ (1 / 4 : ℝ) * Δ_curl)
    (Q : (Fin D → ℝ) → Matrix.unitaryGroup (Fin d) ℂ)
    (A_lin : (Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    {W₁ W₀ : (Fin D → ℝ) → ℝ}
    (hW₁_c : Continuous W₁) (hW₀_c : Continuous W₀)
    (hQ_c : Continuous (fun x ↦ (Q x).1)) (hA_c : Continuous A_lin)
    (hQ_zero : Q 0 = 1)
    (hW₁_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W₁ (fun i ↦ (x i + y i) / 2) ≤
        (W₁ x + W₁ y) / 2 - ((c_κ * β) / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW₀_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W₀ (fun i ↦ (x i + y i) / 2) ≤
        (W₀ x + W₀ y) / 2 - ((c_κ * β) / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW_diff : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W₁ x - W₀ x) - (W₁ y - W₀ y)| ≤
        ((1 / 4 : ℝ) * C_tilt * β * Δ_curl) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hW₁_asym : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W₁ x - W₁ (-x)) - (W₁ y - W₁ (-y))| ≤
        2 * ((1 / 4 : ℝ) * C_tilt * β * M_curl) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hQ_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      frobNorm ((Q x).1 - (Q y).1) ≤ C_Q * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hA_odd : ∀ x, A_lin (-x) = -A_lin x)
    (hA_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      frobNorm (A_lin x - A_lin y) ≤ C_Q * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hQ_rem : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      frobNorm ((Q x).1 - 1 - A_lin x) ≤ C_rem * r ^ 2) :
    |boxProbExpect D (-r) r W₁ (fun x ↦ (d : ℝ) - (Matrix.trace (P₁ * Q x).1).re) -
        boxProbExpect D (-r) r W₀ (fun x ↦ (d : ℝ) - (Matrix.trace (P₀ * Q x).1).re)| ≤
      (1 / 16 : ℝ) * ((1 + 2 * C_Q * C_tilt / c_κ) * M_curl * Δ_curl) +
        (1 / 4 : ℝ) * ((C_Q ^ 2 * C_tilt * Real.sqrt (D : ℝ) * r / c_κ + C_rem * r ^ 2) *
          Δ_curl) := by
  have hlt : -r < r := by linarith
  have hκ : 0 < c_κ * β := mul_pos hcκ hβ
  let d₁ : ℝ := (d : ℝ) - (Matrix.trace P₁.1).re
  let d₀ : ℝ := (d : ℝ) - (Matrix.trace P₀.1).re
  let fQ : (Fin D → ℝ) → ℝ := fun x ↦ (d : ℝ) - (Matrix.trace (Q x).1).re
  let X₁ : (Fin D → ℝ) → ℝ := fun x ↦ (Matrix.trace ((1 - P₁.1) * ((Q x).1 - 1))).re
  let X₀ : (Fin D → ℝ) → ℝ := fun x ↦ (Matrix.trace ((1 - P₀.1) * ((Q x).1 - 1))).re
  have htr_c : ∀ {F : (Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ}, Continuous F →
      Continuous (fun x ↦ (Matrix.trace (F x)).re) := fun {F} hF ↦
    Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hF))
  have hfQ_c : Continuous fQ := continuous_const.sub (htr_c hQ_c)
  have hX₁_c : Continuous X₁ := htr_c (continuous_const.mul (hQ_c.sub continuous_const))
  have hX₀_c : Continuous X₀ := htr_c (continuous_const.mul (hQ_c.sub continuous_const))
  have hmul_id : ∀ (P : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin D → ℝ),
      (d : ℝ) - (Matrix.trace (P * Q x).1).re =
        ((d : ℝ) - (Matrix.trace P.1).re) + fQ x +
          (Matrix.trace ((1 - P.1) * ((Q x).1 - 1))).re := fun P x ↦ by
    have halg : 1 - (P.1 * (Q x).1) =
        (1 - P.1) + (1 - (Q x).1) + (1 - P.1) * ((Q x).1 - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      abel
    have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (Matrix.trace M).re) halg
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      Complex.sub_re, Complex.add_re, Complex.natCast_re] at htr
    dsimp only [fQ]
    change (d : ℝ) - (Matrix.trace (P.1 * (Q x).1)).re = _
    linarith
  have hexp_add : ∀ {W : (Fin D → ℝ) → ℝ}, Continuous W →
      ∀ {g₁ g₂ : (Fin D → ℝ) → ℝ}, Continuous g₁ → Continuous g₂ →
      boxProbExpect D (-r) r W (fun x ↦ g₁ x + g₂ x) =
        boxProbExpect D (-r) r W g₁ + boxProbExpect D (-r) r W g₂ := by
    intro W hW g₁ g₂ hg₁ hg₂
    exact boxProbExpect_add (a := -r) (b := r) hW hg₁ hg₂
  have hc_d1 : Continuous (fun _ : Fin D → ℝ ↦ d₁) := continuous_const
  have hc_d0 : Continuous (fun _ : Fin D → ℝ ↦ d₀) := continuous_const
  have hE1 : boxProbExpect D (-r) r W₁ (fun x ↦ (d : ℝ) - (Matrix.trace (P₁ * Q x).1).re) =
      d₁ + boxProbExpect D (-r) r W₁ fQ + boxProbExpect D (-r) r W₁ X₁ := by
    have he1 := hexp_add (g₁ := fun x ↦ d₁ + fQ x) (g₂ := X₁) hW₁_c (hc_d1.add hfQ_c) hX₁_c
    have he2 := hexp_add (g₁ := fun _ ↦ d₁) (g₂ := fQ) hW₁_c hc_d1 hfQ_c
    rw [show (fun x ↦ (d : ℝ) - (Matrix.trace (P₁ * Q x).1).re) =
        fun x ↦ (d₁ + fQ x) + X₁ x from funext fun x ↦ hmul_id P₁ x,
      he1, he2, boxProbExpect_const hlt hW₁_c d₁]
  have hE0 : boxProbExpect D (-r) r W₀ (fun x ↦ (d : ℝ) - (Matrix.trace (P₀ * Q x).1).re) =
      d₀ + boxProbExpect D (-r) r W₀ fQ + boxProbExpect D (-r) r W₀ X₀ := by
    have he1 := hexp_add (g₁ := fun x ↦ d₀ + fQ x) (g₂ := X₀) hW₀_c (hc_d0.add hfQ_c) hX₀_c
    have he2 := hexp_add (g₁ := fun _ ↦ d₀) (g₂ := fQ) hW₀_c hc_d0 hfQ_c
    rw [show (fun x ↦ (d : ℝ) - (Matrix.trace (P₀ * Q x).1).re) =
        fun x ↦ (d₀ + fQ x) + X₀ x from funext fun x ↦ hmul_id P₀ x,
      he1, he2, boxProbExpect_const hlt hW₀_c d₀]
  rw [hE1, hE0]
  -- Term 1: `|d₁ - d₀| ≤ (1 / 16) * M_curl * Δ_curl`
  have hd_diff : |d₁ - d₀| ≤ (1 / 16 : ℝ) * (M_curl * Δ_curl) := by
    calc |d₁ - d₀|
        ≤ (1 / 2 : ℝ) * (frobNorm (P₁.1 - 1) + frobNorm (P₀.1 - 1)) * frobNorm (P₁.1 - P₀.1) :=
          unitary_plaqDeficit_diff_le_half_sum_mul_diff P₁ P₀
      _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * M_curl + (1 / 4 : ℝ) * M_curl) *
            ((1 / 4 : ℝ) * Δ_curl) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hP₁_bd hP₀_bd) (by norm_num))
            hP_diff (frobNorm_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * (M_curl * Δ_curl) := by ring
  -- Interpolating family `W_seg τ = (1 - τ) W₀ + τ W₁`
  let W_seg : ℝ → (Fin D → ℝ) → ℝ := fun τ x ↦ (1 - τ) * W₀ x + τ * W₁ x
  let ℓ_Δ := (1 / 4 : ℝ) * C_tilt * β * Δ_curl
  have hℓΔ_nn : 0 ≤ ℓ_Δ := by dsimp only [ℓ_Δ]; positivity
  have hseg_c : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Continuous (W_seg τ) := fun τ _ ↦
    (continuous_const.mul hW₀_c).add (continuous_const.mul hW₁_c)
  have hseg_sc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_seg τ (fun i ↦ (x i + y i) / 2) ≤
        (W_seg τ x + W_seg τ y) / 2 - ((c_κ * β) / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro τ hτ x y hx hy
    have hm0 := mul_le_mul_of_nonneg_left (hW₀_sc x y hx hy) (sub_nonneg.mpr hτ.2)
    have hm1 := mul_le_mul_of_nonneg_left (hW₁_sc x y hx hy) hτ.1
    dsimp only [W_seg]; linarith
  have hseg_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_seg s' x - W_seg s x) - (W_seg s' y - W_seg s y)| ≤
        ℓ_Δ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro s _ s' _ x y hx hy
    have hid : (W_seg s' x - W_seg s x) - (W_seg s' y - W_seg s y) =
        (s' - s) * ((W₁ x - W₀ x) - (W₁ y - W₀ y)) := by dsimp only [W_seg]; ring
    rw [hid, abs_mul]
    have hm := mul_le_mul_of_nonneg_left (hW_diff x y hx hy) (abs_nonneg (s' - s))
    dsimp only [ℓ_Δ]
    linarith [show |s' - s| * (((1 / 4 : ℝ) * C_tilt * β * Δ_curl) *
        Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
      ((1 / 4 : ℝ) * C_tilt * β * Δ_curl) * |s' - s| *
        Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) by ring]
  have hseg0 : W_seg 0 = W₀ := by funext x; dsimp only [W_seg]; ring
  have hseg1 : W_seg 1 = W₁ := by funext x; dsimp only [W_seg]; ring
  -- Term 2: `fQ` Lipschitz bound `C_Q^2 * √D * r` on `[-r, r]^D` from `Q 0 = 1`
  let L_def : ℝ := C_Q ^ 2 * Real.sqrt (D : ℝ) * r
  have hLdef_nn : 0 ≤ L_def := by dsimp only [L_def]; positivity
  have hfQ_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |fQ x - fQ y| ≤ L_def * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have h0_box : ∀ i : Fin D, (0 : Fin D → ℝ) i ∈ Set.Icc (-r) r := fun _ ↦ by
      change (0 : ℝ) ∈ Set.Icc (-r) r
      exact ⟨by linarith, hr.le⟩
    have hQ0_mat : (Q 0).1 = 1 := by rw [hQ_zero]; rfl
    have hnorm_box : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc (-r) r) →
        frobNorm ((Q z).1 - 1) ≤ C_Q * Real.sqrt (D : ℝ) * r := fun z hz ↦ by
      have hlip0 := hQ_lip z 0 hz h0_box
      rw [hQ0_mat] at hlip0
      have hsq : ∑ i : Fin D, (z i - 0) ^ 2 ≤ (Real.sqrt (D : ℝ) * r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
        calc ∑ i : Fin D, (z i - 0) ^ 2
            = ∑ i : Fin D, |z i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
              rw [sub_zero, sq_abs]
          _ ≤ ∑ _i : Fin D, r ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hz i)) 2
          _ = (D : ℝ) * r ^ 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hr.le)] at hrt
      exact hlip0.trans ((mul_le_mul_of_nonneg_left hrt hCQ).trans_eq (by ring))
    have hxy := unitary_plaqDeficit_diff_le_half_sum_mul_diff (Q x) (Q y)
    dsimp only [fQ]
    refine hxy.trans ?_
    calc (1 / 2 : ℝ) * (frobNorm ((Q x).1 - 1) + frobNorm ((Q y).1 - 1)) *
            frobNorm ((Q x).1 - (Q y).1)
        ≤ (1 / 2 : ℝ) * (C_Q * Real.sqrt (D : ℝ) * r + C_Q * Real.sqrt (D : ℝ) * r) *
            (C_Q * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (add_le_add (hnorm_box x hx) (hnorm_box y hy))
              (by norm_num))
            (hQ_lip x y hx hy) (frobNorm_nonneg _) (by positivity)
      _ = L_def * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by dsimp only [L_def]; ring
  have hfQ_shift : |boxProbExpect D (-r) r W₁ fQ - boxProbExpect D (-r) r W₀ fQ| ≤
      (1 / 4 : ℝ) * (C_Q ^ 2 * C_tilt * Real.sqrt (D : ℝ) * r / c_κ) * Δ_curl := by
    have h := boxProbExpect_mean_response_le_of_family hlt hκ hLdef_nn hℓΔ_nn
      hseg_c hfQ_c hseg_sc hfQ_lip hseg_cross
    rw [hseg1, hseg0] at h
    have hcancel : L_def * ℓ_Δ / (c_κ * β) =
        (1 / 4 : ℝ) * (C_Q ^ 2 * C_tilt * Real.sqrt (D : ℝ) * r / c_κ) * Δ_curl := by
      dsimp only [L_def, ℓ_Δ]; field_simp [hcκ.ne', hβ.ne']
    rwa [hcancel] at h
  -- Term 3A: `|E_{W₁}[X₀] - E_{W₀}[X₀]|`
  have h1mP₀ : frobNorm (1 - P₀.1) ≤ (1 / 4 : ℝ) * M_curl := by
    have hng : 1 - P₀.1 = -(P₀.1 - 1) := by abel
    rwa [hng, frobNorm_neg_orpl (P₀.1 - 1)]
  have hX₀_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |X₀ x - X₀ y| ≤ (((1 / 4 : ℝ) * M_curl) * C_Q) *
        Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have hsub : X₀ x - X₀ y = (Matrix.trace ((1 - P₀.1) * ((Q x).1 - (Q y).1))).re := by
      dsimp only [X₀]
      have hm : ((Q x).1 - 1) - ((Q y).1 - 1) = (Q x).1 - (Q y).1 := by abel
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hm]
    rw [hsub]
    exact (abs_trace_re_mul_le_frobNorm_orpl (1 - P₀.1) ((Q x).1 - (Q y).1)).trans
      ((mul_le_mul h1mP₀ (hQ_lip x y hx hy) (frobNorm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hX₀_shift : |boxProbExpect D (-r) r W₁ X₀ - boxProbExpect D (-r) r W₀ X₀| ≤
      (1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) := by
    have h := boxProbExpect_mean_response_le_of_family hlt hκ (by positivity) hℓΔ_nn
      hseg_c hX₀_c hseg_sc hX₀_lip hseg_cross
    rw [hseg1, hseg0] at h
    have hcancel : (((1 / 4 : ℝ) * M_curl) * C_Q) * ℓ_Δ / (c_κ * β) =
        (1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) := by
      dsimp only [ℓ_Δ]; field_simp [hcκ.ne', hβ.ne']; ring
    rwa [hcancel] at h
  -- Term 3B: `|E_{W₁}[X₁ - X₀]|` decomposed into odd `A_lin` + remainder `Q - 1 - A_lin`
  let L_diff : (Fin D → ℝ) → ℝ := fun x ↦ (Matrix.trace ((P₀.1 - P₁.1) * A_lin x)).re
  let R_diff : (Fin D → ℝ) → ℝ :=
    fun x ↦ (Matrix.trace ((P₀.1 - P₁.1) * ((Q x).1 - 1 - A_lin x))).re
  have hLdiff_c : Continuous L_diff := htr_c (continuous_const.mul hA_c)
  have hRdiff_c : Continuous R_diff :=
    htr_c (continuous_const.mul ((hQ_c.sub continuous_const).sub hA_c))
  have hX_sub : boxProbExpect D (-r) r W₁ X₁ - boxProbExpect D (-r) r W₁ X₀ =
      boxProbExpect D (-r) r W₁ L_diff + boxProbExpect D (-r) r W₁ R_diff := by
    have h1 : boxProbExpect D (-r) r W₁ (fun x ↦ X₁ x + (-1 : ℝ) * X₀ x) =
        boxProbExpect D (-r) r W₁ X₁ + (-1 : ℝ) * boxProbExpect D (-r) r W₁ X₀ := by
      have ha1 := boxProbExpect_add (a := -r) (b := r) (φ := X₁)
        (ψ := fun x ↦ (-1 : ℝ) * X₀ x) hW₁_c hX₁_c (continuous_const.mul hX₀_c)
      have hm1 := boxProbExpect_const_mul (a := -r) (b := r) (φ := X₀) hW₁_c hX₀_c (-1)
      rw [ha1, hm1]
    have hfn : (fun x ↦ X₁ x + (-1 : ℝ) * X₀ x) = fun x ↦ L_diff x + R_diff x := by
      funext x
      dsimp only [X₁, X₀, L_diff, R_diff]
      have hm : (1 - P₁.1) * ((Q x).1 - 1) - (1 - P₀.1) * ((Q x).1 - 1) =
          (P₀.1 - P₁.1) * A_lin x + (P₀.1 - P₁.1) * ((Q x).1 - 1 - A_lin x) := by
        rw [← Matrix.sub_mul, ← Matrix.mul_add]
        have hl : (1 - P₁.1) - (1 - P₀.1) = P₀.1 - P₁.1 := by abel
        have hr_eq : A_lin x + ((Q x).1 - 1 - A_lin x) = (Q x).1 - 1 := by abel
        rw [hl, hr_eq]
      have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (Matrix.trace M).re) hm
      simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at htr
      linarith
    have hr1 := hexp_add (g₁ := L_diff) (g₂ := R_diff) hW₁_c hLdiff_c hRdiff_c
    rw [hfn, hr1] at h1
    linarith
  have hP01_bd : frobNorm (P₀.1 - P₁.1) ≤ (1 / 4 : ℝ) * Δ_curl := by
    have hng : P₀.1 - P₁.1 = -(P₁.1 - P₀.1) := by abel
    rwa [hng, frobNorm_neg_orpl (P₁.1 - P₀.1)]
  have hLdiff_odd : ∀ x, L_diff (-x) = -L_diff x := fun x ↦ by
    dsimp only [L_diff]; rw [hA_odd x, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  have hLdiff_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |L_diff x - L_diff y| ≤ (((1 / 4 : ℝ) * Δ_curl) * C_Q) *
        Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have hsub : L_diff x - L_diff y =
        (Matrix.trace ((P₀.1 - P₁.1) * (A_lin x - A_lin y))).re := by
      dsimp only [L_diff]; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    exact (abs_trace_re_mul_le_frobNorm_orpl (P₀.1 - P₁.1) (A_lin x - A_lin y)).trans
      ((mul_le_mul hP01_bd (hA_lip x y hx hy) (frobNorm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hLdiff_bd : |boxProbExpect D (-r) r W₁ L_diff| ≤
      (1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) := by
    have h := boxProbExpect_oddLinear_le_orpl hr hκ (by positivity) (by positivity)
      hW₁_c hLdiff_c hW₁_sc hW₁_asym hLdiff_odd hLdiff_lip
    have hcancel : (((1 / 4 : ℝ) * Δ_curl) * C_Q) * ((1 / 4 : ℝ) * C_tilt * β * M_curl) /
        (c_κ * β) = (1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) := by
      field_simp [hcκ.ne', hβ.ne']; ring
    rwa [hcancel] at h
  have hRdiff_bd : |boxProbExpect D (-r) r W₁ R_diff| ≤
      (1 / 4 : ℝ) * (C_rem * r ^ 2 * Δ_curl) := by
    let B_r : ℝ := (1 / 4 : ℝ) * (C_rem * r ^ 2 * Δ_curl)
    have hpt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |R_diff x| ≤ B_r := fun x hx ↦
      (abs_trace_re_mul_le_frobNorm_orpl (P₀.1 - P₁.1) ((Q x).1 - 1 - A_lin x)).trans
        ((mul_le_mul hP01_bd (hQ_rem x hx) (frobNorm_nonneg _) (by positivity)).trans_eq
          (by dsimp only [B_r]; ring))
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlo := boxProbExpect_mono hlt hW₁_c
        (continuous_const : Continuous (fun _ : Fin D → ℝ ↦ -B_r)) hRdiff_c
        (fun x hx ↦ (abs_le.mp (hpt x hx)).1)
      rwa [boxProbExpect_const hlt hW₁_c] at hlo
    · have hhi := boxProbExpect_mono hlt hW₁_c hRdiff_c
        (continuous_const : Continuous (fun _ : Fin D → ℝ ↦ B_r))
        (fun x hx ↦ (abs_le.mp (hpt x hx)).2)
      rwa [boxProbExpect_const hlt hW₁_c] at hhi
  have hsplit : (d₁ + boxProbExpect D (-r) r W₁ fQ + boxProbExpect D (-r) r W₁ X₁) -
        (d₀ + boxProbExpect D (-r) r W₀ fQ + boxProbExpect D (-r) r W₀ X₀) =
      (d₁ - d₀) + (boxProbExpect D (-r) r W₁ fQ - boxProbExpect D (-r) r W₀ fQ) +
        (boxProbExpect D (-r) r W₁ X₀ - boxProbExpect D (-r) r W₀ X₀) +
        (boxProbExpect D (-r) r W₁ L_diff + boxProbExpect D (-r) r W₁ R_diff) := by
    linarith [hX_sub]
  rw [hsplit]
  have htri : |(d₁ - d₀) + (boxProbExpect D (-r) r W₁ fQ - boxProbExpect D (-r) r W₀ fQ) +
        (boxProbExpect D (-r) r W₁ X₀ - boxProbExpect D (-r) r W₀ X₀) +
        (boxProbExpect D (-r) r W₁ L_diff + boxProbExpect D (-r) r W₁ R_diff)| ≤
      |d₁ - d₀| + |boxProbExpect D (-r) r W₁ fQ - boxProbExpect D (-r) r W₀ fQ| +
        |boxProbExpect D (-r) r W₁ X₀ - boxProbExpect D (-r) r W₀ X₀| +
        (|boxProbExpect D (-r) r W₁ L_diff| + |boxProbExpect D (-r) r W₁ R_diff|) :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      (abs_add_le _ _))
  have hgoal_eq : (1 / 16 : ℝ) * (M_curl * Δ_curl) +
      (1 / 4 : ℝ) * (C_Q ^ 2 * C_tilt * Real.sqrt (D : ℝ) * r / c_κ) * Δ_curl +
      (1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) +
      ((1 / 16 : ℝ) * ((C_Q * C_tilt / c_κ) * M_curl * Δ_curl) +
        (1 / 4 : ℝ) * (C_rem * r ^ 2 * Δ_curl)) =
      (1 / 16 : ℝ) * ((1 + 2 * C_Q * C_tilt / c_κ) * M_curl * Δ_curl) +
        (1 / 4 : ℝ) * ((C_Q ^ 2 * C_tilt * Real.sqrt (D : ℝ) * r / c_κ + C_rem * r ^ 2) *
          Δ_curl) := by ring
  linarith

/-!
## Section 3 (ORPL3): Doubled-Torus Halving Containment and Super-Coarse Fat-Ball
   Contraction / Outer-Shell Exponential-Moment Weld on `oneRungRefPickupCarrier`
-/

private lemma torusCoordDist_div_two_le_orpl {M : ℕ} [NeZero M] {N : ℕ} [NeZero N]
    (hN : N = 2 * M) (u v : ZMod N) :
    2 * torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) ≤
      torusCoordDist N u v + 1 := by
  subst hN
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hkey : ∀ a b : ZMod (2 * M),
      2 * torusCoordDist M (((a.val / 2 : ℕ) : ZMod M)) (((b.val / 2 : ℕ) : ZMod M)) ≤
        (a - b).val + 1 := fun a b ↦ by
    set d : ℕ := (a - b).val
    have hd_lt : d < 2 * M := ZMod.val_lt (a - b)
    have hab : a = b + (d : ZMod (2 * M)) := by
      dsimp only [d]; rw [ZMod.natCast_zmod_val]; ring
    have hsum_mod : (b.val + d) % (2 * M) = a.val := by
      have h1 : (((b.val + d : ℕ) : ZMod (2 * M))) = a := by
        push_cast
        rw [ZMod.natCast_zmod_val b]
        exact hab.symm
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h2
    have hb_lt : b.val < 2 * M := ZMod.val_lt b
    by_cases hwrap : b.val + d < 2 * M
    · have ha_val : a.val = b.val + d := by
        rw [← hsum_mod, Nat.mod_eq_of_lt hwrap]
      set q : ℕ := a.val / 2 - b.val / 2
      have h2q : 2 * q ≤ d + 1 := by omega
      have ha_ge : b.val / 2 ≤ a.val / 2 := by omega
      have hcast_eq : (((a.val / 2 : ℕ) : ZMod M)) - (((b.val / 2 : ℕ) : ZMod M)) =
          (q : ZMod M) := by
        have hq_add : b.val / 2 + q = a.val / 2 := Nat.add_sub_of_le ha_ge
        rw [← hq_add, Nat.cast_add]; ring
      calc 2 * torusCoordDist M (((a.val / 2 : ℕ) : ZMod M)) (((b.val / 2 : ℕ) : ZMod M))
          ≤ 2 * ((((a.val / 2 : ℕ) : ZMod M)) - (((b.val / 2 : ℕ) : ZMod M))).val :=
            Nat.mul_le_mul_left 2 (min_le_left _ _)
        _ = 2 * (q : ZMod M).val := by rw [hcast_eq]
        _ ≤ 2 * q := Nat.mul_le_mul_left 2 (zmod_val_natCast_le_self q)
        _ ≤ d + 1 := h2q
    · have ha_val : a.val + 2 * M = b.val + d := by
        have hlt2 : b.val + d - 2 * M < 2 * M := by omega
        have hmod2 : (b.val + d) % (2 * M) = b.val + d - 2 * M := by
          have hsub_eq : b.val + d = (b.val + d - 2 * M) + 2 * M := by omega
          conv_lhs => rw [hsub_eq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      set q : ℕ := a.val / 2 + M - b.val / 2
      have h2q : 2 * q ≤ d + 1 := by omega
      have hq_add : b.val / 2 + q = a.val / 2 + M := by omega
      have hcast_eq : (((a.val / 2 : ℕ) : ZMod M)) - (((b.val / 2 : ℕ) : ZMod M)) =
          (q : ZMod M) := by
        have hc := congrArg (fun k : ℕ ↦ (k : ZMod M)) hq_add
        push_cast at hc
        rw [ZMod.natCast_self, add_zero] at hc
        linear_combination -hc
      calc 2 * torusCoordDist M (((a.val / 2 : ℕ) : ZMod M)) (((b.val / 2 : ℕ) : ZMod M))
          ≤ 2 * ((((a.val / 2 : ℕ) : ZMod M)) - (((b.val / 2 : ℕ) : ZMod M))).val :=
            Nat.mul_le_mul_left 2 (min_le_left _ _)
        _ = 2 * (q : ZMod M).val := by rw [hcast_eq]
        _ ≤ 2 * q := Nat.mul_le_mul_left 2 (zmod_val_natCast_le_self q)
        _ ≤ d + 1 := h2q
  have h1 := hkey u v
  have h2 := hkey v u
  have hsym : torusCoordDist M (((v.val / 2 : ℕ) : ZMod M)) (((u.val / 2 : ℕ) : ZMod M)) =
      torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) := by
    unfold torusCoordDist; rw [min_comm]
  rw [hsym] at h2
  unfold torusCoordDist
  rcases le_total (u - v).val (v - u).val with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

/-- **`ORPL3` (`siteInfDist_fineBlock4D_le_half_add_one`).**
    On any doubled 4D torus `Nc = 2 * N_sc`,
    `2 * siteInfDist (fineBlock4D hNc x) (fineBlock4D hNc y) ≤ siteInfDist x y + 1`. -/
theorem siteInfDist_fineBlock4D_le_half_add_one
    {N_sc Nc : Fin 4 → ℕ} [∀ μ, NeZero (N_sc μ)] [∀ μ, NeZero (Nc μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N_sc μ) (x y : Site4D Nc) :
    2 * siteInfDist (fineBlock4D hNc x) (fineBlock4D hNc y) ≤ siteInfDist x y + 1 := by
  have hle : siteInfDist (fineBlock4D hNc x) (fineBlock4D hNc y) ≤ (siteInfDist x y + 1) / 2 := by
    unfold siteInfDist
    refine Finset.sup_le fun μ _ ↦ ?_
    have hcoord := torusCoordDist_div_two_le_orpl (hNc μ) (x μ) (y μ)
    have hsup : torusCoordDist (Nc μ) (x μ) (y μ) ≤
        Finset.univ.sup (fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (x ν) (y ν)) :=
      Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (x ν) (y ν))
        (Finset.mem_univ μ)
    change torusCoordDist (N_sc μ) (((x μ).val / 2 : ℕ) : ZMod (N_sc μ))
        (((y μ).val / 2 : ℕ) : ZMod (N_sc μ)) ≤ _
    omega
  omega

/-- **`ORPL3` (`regCollar2_subset_superCoarseFatBall`).**
    If a coarse region `Θ : Finset (Site4D Nc)` lies within `siteInfDist z₀ z ≤ R_Θ`, then
    every block `w ∈ regCollarBlocks Nc 2 Θ` projects under `fineBlock4D hNc` into the
    super-coarse fat ball of radius `(R_Θ + 3) / 2` around `fineBlock4D hNc z₀`. -/
theorem regCollar2_subset_superCoarseFatBall
    {N_sc Nc : Fin 4 → ℕ} [∀ μ, NeZero (N_sc μ)] [∀ μ, NeZero (Nc μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N_sc μ)
    (z₀ : Site4D Nc) (R_Θ : ℕ) {Θ : Finset (Site4D Nc)}
    (hΘ : ∀ z ∈ Θ, siteInfDist z₀ z ≤ R_Θ)
    {w : Site4D Nc} (hw : w ∈ regCollarBlocks Nc 2 Θ) :
    siteInfDist (fineBlock4D hNc z₀) (fineBlock4D hNc w) ≤ (R_Θ + 3) / 2 := by
  obtain ⟨z, hz, hzw⟩ := (Finset.mem_filter.mp hw).2
  rw [siteInfDist_symm] at hzw
  have hdist : siteInfDist z₀ w ≤ R_Θ + 2 :=
    (siteInfDist_triangle z₀ z w).trans (Nat.add_le_add (hΘ z hz) hzw)
  have hhalf := siteInfDist_fineBlock4D_le_half_add_one hNc z₀ w
  omega

set_option maxHeartbeats 800000 in
-- Three-level fat-ball contraction weld carries 24 local regularity hypotheses.
/-- **`ORPL3` (`oneRungRefPickupCarrier_superCoarseFatBall_contraction_and_mgf`).**
    Welds `oneRungRefPickupCarrier` across three-level doubled 4D tori `N_sc → Nc → Nf`
    directly into Root 922's `concentricFatBall_stepSetCondExpect_centred_le` at core radius
    `r_core = (R_Θ + 3) / 2`, discharging continuity, boundedness, fat-ball locality, and
    intra-super-block gauge invariance automatically from `ORPL1`. -/
theorem oneRungRefPickupCarrier_superCoarseFatBall_contraction_and_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {N_sc Nc Nf : Fin 4 → ℕ}
        [∀ μ, NeZero (N_sc μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNc : ∀ μ : Fin 4, Nc μ = 2 * N_sc μ)
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (R_Θ n_sc : ℕ) (Θ : Finset (Site4D Nc))
        (_hΘ : ∀ z ∈ Θ, siteInfDist z₀ z ≤ R_Θ)
        {a_f β_f a_ker β_sc r_sf r_plaq r_align BΨ L_ref : ℝ}
        (W_bg_sc : NonTreeIn4D N_sc Nc hNc
          (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0 (n_sc + 1 + (R_Θ + 3) / 2)) → G)
        (Λ_buf Λ_rest : Finset (Site4D N_sc))
        (K_buf : Set (NonTreeIn4D N_sc Nc hNc Λ_buf → G))
        (V_sc : Link4D N_sc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        Continuous Ψ_in →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ W₁ W₂ : Link4D Nf → carrierRange L,
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Θ → W₁ e = W₂ e) →
          Ψ_in W₁ = Ψ_in W₂) →
        (∀ g_H : Site4D Nc → carrierRange L,
          ∀ U_H : Link4D Nf → carrierRange L,
            Ψ_in (gaugeTransform4D (blockLiftGauge hNf g_H) U_H) = Ψ_in U_H) →
        Disjoint (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
          (n_sc + 1 + (R_Θ + 3) / 2)) Λ_buf →
        Disjoint (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
          (n_sc + 1 + (R_Θ + 3) / 2) ∪ Λ_buf) Λ_rest →
        MeasurableSet K_buf →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β_sc → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ b ∈ K_buf, ∀ W : NonTreeOut4D N_sc Nc hNc
            (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
              (n_sc + 1 + (R_Θ + 3) / 2) ∪ Λ_buf) → G,
          ∀ p : Plaquette4D Nc,
            fineBlock4D hNc p.1 ∈
              regCollarBlocks N_sc 1 (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
                (n_sc + 1 + (R_Θ + 3) / 2)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNc
                (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
                  (n_sc + 1 + (R_Θ + 3) / 2)) W_bg_sc
                (regGlueOut hNc (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
                  (n_sc + 1 + (R_Θ + 3) / 2)) Λ_buf b W))) p).1.1 - 1) ≤ 2 * r_plaq) →
        (∀ b ∈ K_buf, ∀ W : NonTreeOut4D N_sc Nc hNc
            (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
              (n_sc + 1 + (R_Θ + 3) / 2) ∪ Λ_buf) → G,
          ∀ ℓ ∈ regActiveCoarseLinks N_sc (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
            (n_sc + 1 + (R_Θ + 3) / 2)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNc
                  (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
                    (n_sc + 1 + (R_Θ + 3) / 2)) W_bg_sc
                  (regGlueOut hNc (concentricBlockAnnulus4D (fineBlock4D hNc z₀) 0
                    (n_sc + 1 + (R_Θ + 3) / 2)) Λ_buf b W))) ℓ η σ)⁻¹ *
                carrierOnto L (V_sc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let z_sc := fineBlock4D hNc z₀
        let r_core := (R_Θ + 3) / 2
        let M_tot := n_sc + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z_sc 0 M_tot
        let D_sc := annulusShellDim4D L hNc z_sc 0 M_tot
        let D_fat := coalesceFatDim D_sc n_sc r_core
        let κ_sc := kappaStapledChart L a_ker β_sc
        let ℓ_sc := annulusCleanCrossConst L (a_ker * β_sc) β_sc
        let lam_sc := (72 * Real.sqrt (L.repDim : ℝ) * β_sc +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β_sc)) * Real.sqrt (D_sc 0 : ℝ)
        let ε_sc := L_ref * chainSlopeConst κ_sc ℓ_sc lam_sc n_sc / κ_sc
        let Ψ_sc := oneRungRefPickupCarrier L hNf a_f β_f Θ Ψ_in
        let F₁ : (Link4D Nc → G) → ℝ := fun Vc ↦
          (regNonTreeChartEvent4D L hNc Λ_ann W_bg_sc r_sf).indicator
              (fun Vc' ↦ oneRungRefPickup G hNf L.carrier.wilsonPlaq a_f β_f Θ
                (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc') Vc *
            K_buf.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNc Λ_buf Vc) * (1 : ℝ)
        let G₁ : (Link4D Nc → G) → ℝ := fun Vc ↦
          (regNonTreeChartEvent4D L hNc Λ_ann W_bg_sc r_sf).indicator (fun _ ↦ (1 : ℝ)) Vc *
            K_buf.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNc Λ_buf Vc) * (1 : ℝ)
        0 ≤ L_ref →
        (∀ y y' : Fin (D_fat (n_sc + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_sc (blockFibreGroupField L N_sc Nc
                (nonTreeBgToGroupField L (patchNonTree hNc Λ_ann W_bg_sc (fun _ ↦ 1)))
                (embedFatCoreVec L hNc z_sc n_sc r_core y)) -
              Ψ_sc (blockFibreGroupField L N_sc Nc
                (nonTreeBgToGroupField L (patchNonTree hNc Λ_ann W_bg_sc (fun _ ↦ 1)))
                (embedFatCoreVec L hNc z_sc n_sc r_core y'))| ≤
            L_ref * Real.sqrt (∑ j : Fin (D_fat (n_sc + 1)), (y j - y' j) ^ 2)) →
        ∀ Vc₀ : Link4D Nc → G,
          0 < stepSetIntegral G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq (a_ker * β_sc) β_sc
            (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ V_sc Vc₀ →
          ∀ Vc : Link4D Nc → G,
            |stepSetCondExpect G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq (a_ker * β_sc) β_sc
                  (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ V_sc Vc -
                stepSetIntegral G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq (a_ker * β_sc) β_sc
                    (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ V_sc Vc₀ /
                  stepSetIntegral G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq (a_ker * β_sc) β_sc
                    (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ V_sc Vc₀ *
                  stepSetCondExpect G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq
                    (a_ker * β_sc) β_sc
                    (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ V_sc Vc| ≤
              ε_sc * stepSetCondExpect G (Nf := Nc) (Nc := N_sc) L.carrier.wilsonPlaq
                (a_ker * β_sc) β_sc
                (regNonTreeLinkSet hNc ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ V_sc Vc := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hfat⟩ :=
    concentricFatBall_stepSetCondExpect_centred_le L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro N_sc Nc Nf _ _ _ hNc hNf z₀ R_Θ n_sc Θ hΘ
    a_f β_f a_ker β_sc r_sf r_plaq r_align BΨ L_ref
    W_bg_sc Λ_buf Λ_rest K_buf V_sc Ψ_in hΨ_c hΨ_bd hΨ_loc hΨ_inv
    hdisj1 hdisj2 hK_m ha_pos ha_max hβ hrsf hrplaq hralign hrm hr_cap hcol_cap
    hplaq_col halign_act
    z_sc r_core M_tot Λ_ann D_sc D_fat κ_sc ℓ_sc lam_sc ε_sc Ψ_sc F₁ G₁
    hLref hΨ_lip
  obtain ⟨heq_car, hΨsc_c, hΨsc_bd, hΨsc_inv, hΨsc_loc⟩ :=
    oneRungRefPickup_eq_carrier_and_laws L hNf a_f β_f Θ hΨ_c hΨ_bd
  have hloc_core : ∀ {V₁ V₂ : Link4D Nc → carrierRange L},
      (∀ ℓ : Link4D Nc, siteInfDist z_sc (fineBlock4D hNc ℓ.1) ≤ r_core → V₁ ℓ = V₂ ℓ) →
      Ψ_sc V₁ = Ψ_sc V₂ := fun {_ _} hcore ↦
    hΨsc_loc hΨ_loc fun ℓ hℓ ↦ hcore ℓ (regCollar2_subset_superCoarseFatBall hNc z₀ R_Θ hΘ hℓ)
  have hinv_sc : ∀ (g_c : Site4D Nc → G), coarseGaugeOf (Nc := N_sc) g_c = 1 →
      ∀ Vc : Link4D Nc → G,
        Ψ_sc (fun ℓ ↦ carrierOnto L (gaugeTransform4D g_c Vc ℓ)) =
          Ψ_sc (fun ℓ ↦ carrierOnto L (Vc ℓ)) := fun g_c _ Vc ↦ by
    have hgt : (fun ℓ : Link4D Nc ↦ carrierOnto L (gaugeTransform4D g_c Vc ℓ)) =
        gaugeTransform4D (fun x ↦ carrierOnto L (g_c x)) (fun ℓ ↦ carrierOnto L (Vc ℓ)) := by
      funext ℓ
      change carrierOnto L (g_c ℓ.1 * Vc ℓ * (g_c (shiftSite4D ℓ.1 ℓ.2))⁻¹) = _
      simp only [map_mul, map_inv]
      rfl
    rw [hgt]
    exact hΨsc_inv (fun x ↦ carrierOnto L (g_c x)) (hΨ_inv _) _
  have hF₁_eq : F₁ = fun Vc ↦
      (regNonTreeChartEvent4D L hNc Λ_ann W_bg_sc r_sf).indicator
          (fun Vc' ↦ Ψ_sc (fun ℓ ↦ carrierOnto L (Vc' ℓ))) Vc *
        K_buf.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNc Λ_buf Vc) * (1 : ℝ) := by
    funext Vc; dsimp only [F₁, Ψ_sc]
    congr 2
    exact congrFun (Set.indicator_congr fun Vc' _ ↦ heq_car Vc') Vc
  rw [hF₁_eq]
  exact (hfat hNc z_sc n_sc r_core W_bg_sc Λ_buf Λ_rest K_buf V_sc Ψ_sc
    hdisj1 hK_m ha_pos ha_max hβ hrsf hrplaq hralign hrm hr_cap hcol_cap
    hplaq_col halign_act hΨsc_c hLref hΨsc_bd hloc_core hdisj2 hinv_sc hΨ_lip).2

/-!
## Section 4 (ORPL4): Exponential Pyramid Slice Capacity, Uniform One-Sixteenth
   Geometric Rung Sum, and Direct Weld into Root 892
-/

private lemma two_mul_add_one_le_two_pow_orpl : ∀ m : ℕ, 2 * m + 1 ≤ 2 ^ (m + 1)
  | 0 => by decide
  | m + 1 => by
      have ih := two_mul_add_one_le_two_pow_orpl m
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
      calc 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
        _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 2) := by rw [pow_succ]; ring

/-- **`ORPL4` (`dyadicCushionBudget_fits_exponential_slice`).**
    For every rung index `j : ℕ`, `(j + 1) ^ 2 ≤ 4 * 2 ^ j`, and hence whenever `4 * C_pad ≤ R'`,
    `C_pad * (j + 1) ^ 2 ≤ 2 ^ j * R'` across all `j : ℕ`. -/
theorem dyadicCushionBudget_fits_exponential_slice :
    (∀ j : ℕ, (j + 1) ^ 2 ≤ 4 * 2 ^ j) ∧
    (∀ {C_pad R' : ℕ}, 4 * C_pad ≤ R' → ∀ j : ℕ, C_pad * (j + 1) ^ 2 ≤ 2 ^ j * R') := by
  have hsq : ∀ j : ℕ, (j + 1) ^ 2 ≤ 4 * 2 ^ j := fun j ↦ by
    induction j with
    | zero => decide
    | succ m ih =>
        have hlin := two_mul_add_one_le_two_pow_orpl m
        calc (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (2 * (m + 1) + 1) := by ring
          _ ≤ 4 * 2 ^ m + (2 * m + 1 + 2) := by omega
          _ ≤ 4 * 2 ^ m + (2 ^ (m + 1) + 2 ^ (m + 1)) := by
              have h2 : 2 ≤ 2 ^ (m + 1) := by
                rw [pow_succ]; have := Nat.one_le_pow m 2 (by decide); omega
              omega
          _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  refine ⟨hsq, fun {C_pad R'} hCR j ↦ ?_⟩
  calc C_pad * (j + 1) ^ 2
      ≤ C_pad * (4 * 2 ^ j) := Nat.mul_le_mul_left C_pad (hsq j)
    _ = 2 ^ j * (4 * C_pad) := by ring
    _ ≤ 2 ^ j * R' := Nat.mul_le_mul_left (2 ^ j) hCR

/-- **`ORPL4` (`geom_sixteenth_rung_sum_mul_quartic_le`).**
    `R`-uniform `(1 / 16)` multi-rung budget (`[44D]`): whenever `R ≤ 2 ^ (r + 1) * (R' + 1)`,
    `0 ≤ C_step`, and `0 ≤ ρ_pad ≤ 1 / 32`,
    `(R : ℝ)^4 * ∑_{j < r + 1} C_step * (1 / 16)^(r + 1 - j) * ρ_pad^(j + 1) ≤ C_step * (R' + 1)^4`
    uniformly across all `r` and `R`. -/
theorem geom_sixteenth_rung_sum_mul_quartic_le
    {r R R' : ℕ} {C_step ρ_pad : ℝ}
    (hR_le : R ≤ 2 ^ (r + 1) * (R' + 1))
    (hC : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32) :
    (R : ℝ) ^ 4 *
        (∑ j ∈ Finset.range (r + 1),
          C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) ≤
      C_step * ((R' : ℝ) + 1) ^ 4 := by
  have h16_R : (R : ℝ) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) ≤ ((R' : ℝ) + 1) ^ 4 := by
    have hle_r : (R : ℝ) ≤ (2 : ℝ) ^ (r + 1) * ((R' : ℝ) + 1) := by exact_mod_cast hR_le
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hle_r 4
    have hid : ((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) = 1 := by
      rw [← pow_mul, mul_comm (r + 1) 4, pow_mul, ← mul_pow]; norm_num
    calc (R : ℝ) ^ 4 * (1 / 16 : ℝ) ^ (r + 1)
        ≤ ((2 : ℝ) ^ (r + 1) * ((R' : ℝ) + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1)) * ((R' : ℝ) + 1) ^ 4 := by
          rw [mul_pow]; ring
      _ = ((R' : ℝ) + 1) ^ 4 := by rw [hid, one_mul]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1) ≤
        C_step * (1 / 16 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
    intro j hj
    have hj_le : j ≤ r + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hsplit_16 : (1 / 16 : ℝ) ^ (r + 1) =
        (1 / 16 : ℝ) ^ (r + 1 - j) * (1 / 16 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have hρ_le : ρ_pad ^ (j + 1) ≤ (1 / 16 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) := by
      have hp := pow_le_pow_left₀ hρ0 hρ32 (j + 1)
      calc ρ_pad ^ (j + 1)
          ≤ (1 / 32 : ℝ) ^ (j + 1) := hp
        _ = (1 / 16 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 16 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [pow_succ]; nlinarith [ (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ j) ]
    calc C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)
        ≤ C_step * (1 / 16 : ℝ) ^ (r + 1 - j) *
            ((1 / 16 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hρ_le (by positivity)
      _ = C_step * ((1 / 16 : ℝ) ^ (r + 1 - j) * (1 / 16 : ℝ) ^ j) *
            (1 / 2 : ℝ) ^ (j + 1) := by ring
      _ = C_step * (1 / 16 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (j + 1) := by rw [← hsplit_16]
  have hgeom_half : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
    intro m
    have hexact : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hexact m]
    linarith [ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m) ]
  have hsum_le : (∑ j ∈ Finset.range (r + 1),
        C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) ≤
      C_step * (1 / 16 : ℝ) ^ (r + 1) := by
    calc (∑ j ∈ Finset.range (r + 1),
            C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
        ≤ ∑ j ∈ Finset.range (r + 1),
            (C_step * (1 / 16 : ℝ) ^ (r + 1)) * (1 / 2 : ℝ) ^ (j + 1) :=
          Finset.sum_le_sum hterm
      _ = (C_step * (1 / 16 : ℝ) ^ (r + 1)) *
            ∑ j ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ (C_step * (1 / 16 : ℝ) ^ (r + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (hgeom_half (r + 1)) (by positivity)
      _ = C_step * (1 / 16 : ℝ) ^ (r + 1) := mul_one _
  calc (R : ℝ) ^ 4 *
          (∑ j ∈ Finset.range (r + 1),
            C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
      ≤ (R : ℝ) ^ 4 * (C_step * (1 / 16 : ℝ) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C_step * ((R : ℝ) ^ 4 * (1 / 16 : ℝ) ^ (r + 1)) := by ring
    _ ≤ C_step * ((R' : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left h16_R hC

private lemma towerToTrajHomeomorph_fst_eq_bot_orpl
    (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) :
    ∀ (s : ℕ) (tr : ScaleTower4D G Nc s),
      (towerToTrajHomeomorph G Nc s tr).1 = towerBotConfig s tr
  | 0, _ => rfl
  | s + 1, p => towerToTrajHomeomorph_fst_eq_bot_orpl G Nc s p.1

/-- **`ORPL4` (`multiRung_refPickup_pyramid_annulusCondCentred_mgf`).**
    Welds `CTSP4`'s zero-Holder nested-link-set exponential-moment telescope and
    `geom_sixteenth_rung_sum_mul_quartic_le` directly into Root 892 `BCT5`
    (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid`) at the `RBSH4` quartic weight
    `a = (c_R * C_ann₀)⁻¹ * (R : ℝ)^4`, establishing an `R`-uniform and `r`-uniform
    exponential-moment ceiling
    `Real.exp 1 * (2 * Real.exp (C_step * (R' + 1)^4 / (c_R * C_ann₀)) + 1)`
    on `softGoodExteriorEvent` together with its complement tail bound. -/
theorem multiRung_refPickup_pyramid_annulusCondCentred_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ_lo : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    (hρ_hi : R ≤ 2 ^ (r + 1) * (R' + 1))
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {c_R C_ann₀ B C_step ρ_pad : ℝ}
    (hcR : 0 < c_R) (hCann : 0 < C_ann₀)
    (hC : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (d : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hd_cont : ∀ j < r + 1, Continuous (d j))
    (hd_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
      d j (V, ω₁) = d j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (htel_eq : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      pyrCondExpect G s aSeq β₀ M (r + 1) R' 0 (fun U ↦ ψ 0 (castCfg h U)) p.1 p.2 -
        fieldMean s β₀ (cube4 M') ψ =
      ∑ j ∈ Finset.range (r + 1), d j p)
    (hstep_pos : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))
    (hstep_neg : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (-(((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)))) :
    let a := (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    let S_unif := C_step * ((R' : ℝ) + 1) ^ 4 / (c_R * C_ann₀)
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * Real.exp S_unif + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  intro a S_unif
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  let s_step : ℕ → ℝ := fun j ↦
    a * (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
  have hS_sum : (∑ j ∈ Finset.range (r + 1), s_step j) ≤ S_unif := by
    dsimp only [s_step, a, S_unif]
    rw [← Finset.mul_sum]
    have hgeom := geom_sixteenth_rung_sum_mul_quartic_le hρ_hi hC hρ0 hρ32
    have hinv_nn : 0 ≤ (c_R * C_ann₀)⁻¹ := inv_nonneg.mpr (mul_pos hcR hCann).le
    calc ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
        = (c_R * C_ann₀)⁻¹ *
            ((R : ℝ) ^ 4 * ∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) := by ring
      _ ≤ (c_R * C_ann₀)⁻¹ * (C_step * ((R' : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left hgeom hinv_nn
      _ = C_step * ((R' : ℝ) + 1) ^ 4 / (c_R * C_ann₀) := by rw [inv_mul_eq_div]
  let G_ext : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
    fun p ↦ χ (castCfg h (towerTopConfig (r + 1)
      ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm p)))
  have hcast_c : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have htop_c : Continuous (towerTopConfig (G := G) (Nc := cube4 M) (r + 1)) := continuous_snd
  have hG_cont : Continuous G_ext :=
    hχ.comp (hcast_c.comp (htop_c.comp
      (towerToTrajHomeomorph G (cube4 M) (r + 1)).symm.continuous))
  have hG_nn : ∀ p, 0 ≤ G_ext p := fun _ ↦ hχ0 _
  have hG_le1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) ≤ 1 := by
    have hrew_G : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
      fun tr ↦ Set.univ.indicator (χ ∘ castCfg h) (towerTopConfig (r + 1) tr) := by
      funext tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr, Set.indicator_univ]
      rfl
    rw [hrew_G, iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M)
      (r + 1) MeasurableSet.univ (hχ.comp hcast_c)]
    unfold ymExpect4D wilsonPartition4D
    have hW_c : Continuous (wilsonBoltzmann4D s β₀ (N := scaleBox4D (r + 1) (cube4 M))) :=
      continuous_wilsonBoltzmann4D G hs β₀
    have hW_nn : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        0 ≤ wilsonBoltzmann4D s β₀ U := fun _ ↦ (Real.exp_pos _).le
    have hF_c : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        Set.univ.indicator (χ ∘ castCfg h) U) := by
      simpa only [Set.indicator_univ] using hχ.comp hcast_c
    refine div_le_one_of_le₀
      (integral_mono
        ((hW_c.mul hF_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun U ↦ by
          rw [Set.indicator_univ, Function.comp_apply]
          exact (mul_le_mul_of_nonneg_left (hχ1 _) (hW_nn U)).trans_eq (mul_one _)))
      (integral_nonneg hW_nn)
  have hpyr_sign : ∀ sgn : ℝ,
      (∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G),
        trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
          (fun ω' ↦ Real.exp (sgn * d j (V, ω'))) V ω ≤ Real.exp (s_step j)) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_unif := by
    intro sgn hstep_sgn
    have htel := iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le
      G hs aSeq β₀ (cube4 M) (r + 1) Q hQ (r + 1) sgn d s_step
      hd_cont hd_off hstep_sgn hG_cont hG_nn hχ_off_top
    have hfn_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
              (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
                fieldMean s β₀ (cube4 M') ψ))) =
        fun tr ↦
          let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
          G_ext p * Real.exp (sgn * ∑ j ∈ Finset.range (r + 1), d j p) := by
      funext tr
      have hbot : (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1 =
          towerBotConfig (r + 1) tr :=
        towerToTrajHomeomorph_fst_eq_bot_orpl G (cube4 M) (r + 1) tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr,
        ← hbot, htel_eq (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
    rw [hfn_eq]
    calc iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1) _
        ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) *
            iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
              (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) := htel
      _ ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) * 1 :=
          mul_le_mul_of_nonneg_left hG_le1 (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) := mul_one _
      _ ≤ Real.exp S_unif := Real.exp_le_exp.mpr hS_sum
  exact ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid G hs aSeq β₀ h hR hρ_lo hψ ha_nn hB
    hχ hχ0 hχ1 hχ_ext (hpyr_sign a hstep_pos) (hpyr_sign (-a) hstep_neg)

end

end Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
