/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
import Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
import Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

/-!
# Curved Trilinear Smooth Subdivision Patch, Pointwise Two-Sided Ratio Carry,
# and Zero-Holder Nested-Link-Set Exponential-Moment Composition

## What this file proves

* CTSP1 (`liftFromCarrier`, `liftFromCarrier_laws`, `exp_four_prod_sub_one_sub_sum_le`,
  `curvedCoarseChartField4D`, `curvedTrilinearNonTree4D`, `curvedTrilinearSmoothField4D`,
  `trilinearNonTreeChartLift_corner_and_local_norm_le`,
  `curvedTrilinearSmoothField4D_tree_and_corner_exact`,
  `curvedTrilinearSmoothField4D_zero_one`).
  Constructs the identity-preserving carrier section across all compact connected simple Lie
  groups (including central covers), proves the four-factor matrix exponential BCH remainder
  bound, and builds the coarse-gauge-covariant curved trilinear smooth fine field: it equals
  the identity on all intra-block spanning-tree links, reproduces every corner two-step wire in
  the group with zero BCH error, and has zero fine-plaquette and stapled-path deficits at zero
  chart tilt for arbitrary wild coarse gauge transformations.
* CTSP2 (`curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit`,
  `curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le`,
  `curvedTrilinearSmoothField4D_global_wilsonEnergy_le`, `smoothTreeGaugeValues`,
  `smoothTrilinearRefPatch`, `regionalCost_smoothTrilinearRefPatch_le`,
  `simple_badCellSet_stepSetCondExpect_le_of_smoothPatch`).
  Proves the pointwise one-sixteenth fine-plaquette deficit contraction of the curved smooth
  subdivision field from the two-collar coarse plaquette deficit, the global summed fine Wilson
  energy transfer with no factor-four rung growth, and the regional cost and Peierls bad-cell
  bound of the smooth trilinear reference patch glued to a flat collar.
* CTSP3 (`pointwiseCarry_of_twoSidedRatio_on_class`,
  `strideAnnulusGroup_pointwiseCarry_stepSetCondExpect_le`).
  Proves the pointwise two-sided ratio carry on any class conditional-expectation tower,
  carrying unconditional weights to every fixed configuration at the price of the group's own
  local rough weight there, and specializes it to concentric stride-annulus shell groups.
* CTSP4 (`iterTrajExpect_mul_trajCondExpect_eq_of_measurable`,
  `trajCondExpect_enlargingChain_telescope`,
  `iterTrajExpect_exp_telescope_of_nestedLinkSets_le`,
  `iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le`).
  Extends the ladder link-set conditional law to bounded measurable exterior weights, telescopes
  conditional means along any increasing chain of decidable trajectory link sets, and peels
  exponential moments sequentially across J steps with zero Holder exponent inflation.

## Domain of the theorems

The four-factor matrix exponential remainder in CTSP1 holds for all complex square matrices on
radius at most one quarter. The gauge and curved trilinear theorems of CTSP1 and CTSP2 hold for
every compact connected simple Lie group on doubled four-dimensional tori. CTSP3 holds on any
class conditional-expectation tower and for every compact connected simple Lie group on doubled
tori. CTSP4 holds for every compact topological group across all four-dimensional coarse boxes
with nonzero sides and all ladder heights.
GRADE AT ENTRY (2026-12-08, the desk; root 929).

WHAT IT BINDS. The fine and the coarse field of one block step of a compact connected simple
Lie group: the trilinear chart lift of root 872 (trilinearHalfLinkLift4D,
trilinearNonTreeChartLift, cellTreePotential4D), the exponential chart expEucl of the matrix
carrier, the plaquette and stapled path deficits (pairDeficit, stapledPathDeficit), the cost
regionalCost of a region and root 923's Peierls bound at a reference patch; the one-rung
conditional mean stepSetCondExpect on root 914's tower of nested link sets with root 921's
ring cutoff strideAnnulusGroupCutoff4D; the ladder's trajectory measure (iterTrajExpect,
trajCondExpect, iterTowerExpect4D: roots 893, 899).

WHAT IT PROVES.
(1) CTSP1 (liftFromCarrier, liftFromCarrier_laws, exp_four_prod_sub_one_sub_sum_le,
    curvedCoarseChartField4D, curvedTrilinearNonTree4D, curvedTrilinearSmoothField4D,
    trilinearNonTreeChartLift_corner_and_local_norm_le,
    curvedTrilinearSmoothField4D_tree_and_corner_exact,
    curvedTrilinearSmoothField4D_zero_one). A right inverse of the map onto the matrix
    carrier that sends 1 to 1. For four complex matrices of Frobenius norm at most
    r <= 1/4: |exp X1 exp X2 exp X3 exp X4 - 1 - (X1 + X2 + X3 + X4)| <= 41 r^2. THE SMOOTH
    FINE FIELD of a coarse gauge function g_c and a coarse chart field Y: the exponential
    of the trilinear lift of Y on the non-tree links, the unit on the tree links, carried
    by g_c on the blocks. The lift is 0 at the first corner link and Y(z, mu) at the second;
    it is at most (9/2) r_Y at the links based in the r-collar of a region when |Y| <= r_Y
    on the (r + 2)-collar. For every g_c and Y the smooth field is 1 on the tree links, its
    own tree gauge is 1, and the two-step corner path of every coarse link is the value of
    the gauge transform by g_c of exp(Y) there, in the group, with no remainder. At Y = 0
    it is a pure block gauge: plaquette and stapled path deficits 0 for every g_c.
(2) CTSP2 (curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit,
    curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le,
    curvedTrilinearSmoothField4D_global_wilsonEnergy_le, smoothTreeGaugeValues,
    smoothTrilinearRefPatch, regionalCost_smoothTrilinearRefPatch_le,
    simple_badCellSet_stepSetCondExpect_le_of_smoothPatch). For a coarse field Vc whose
    image in the matrix carrier is that of the gauge transform by g_c of exp(Y), and
    theta > 0, theta tau = 1: on a coarse plaquette whose four links have |Y| <= r_Y <= 1/4,
    (1/2) |curl Y|^2 <= (1 + theta) D_P(Vc) + 841 (1 + tau) r_Y^4. For a region, |Y| <= r_Y
    <= 1/20 on its 4-collar and the coarse plaquettes based in its 2-collar of deficit at
    most T_c: THE ONE-SIXTEENTH CONTRACTION, every fine plaquette of the region's 1-collar
    has a deficit at most delta_sm = ((1 + theta)^2 / 16) T_c + 527000 (1 + theta)
    (1 + tau) r_Y^4, and every active coarse link has a mean path deficit at most
    64 delta_sm at the value of Vc. With |Y| <= r_Y at every coarse link: the sum of the
    fine plaquette deficits of the smooth field is at most (1 + theta)^2 times the sum of
    the coarse plaquette deficits plus 527000 (1 + theta)(1 + tau) r_Y^4 for each fine
    plaquette. THE SMOOTH REFERENCE PATCH of a region (the smooth field carried back from
    the tree gauge of the fine configuration) and its cost when the tree-gauge values of
    the fine configuration at the non-tree links of the 2-collar outside the region are
    within the pair deficit eps' of the smooth field:
    <= (1 + theta0) (beta |P| + 64 a |A|) delta_sm + (1 + tau0)(16 beta |P| + 112 a |A|) eps'.
    The Peierls bound of a set of bad cells at this reference (root 923's bound with it).
(3) CTSP3 (pointwiseCarry_of_twoSidedRatio_on_class,
    strideAnnulusGroup_pointwiseCarry_stepSetCondExpect_le). THE CARRY: on every tower on
    a class of functions, for admissible 0 <= g <= B_g and 0 <= chi <= 1 with
    globalE chi >= 1/2 and the two-sided ratio of g chi against chi at a level m <= M,
    E_M g (w) <= 2 e^(2 delta) globalE g + B_g E_M (1 - chi)(w) at every point w. On the
    lattice: for root 921's ring cutoff of the group idx k, k + 2 <= M, a measurable F in
    [0, BF] that reads the tree-gauge values in the region k + 1 only, and a reference at
    which the cutoff has the mean at least 1/2: E_{S M}[F](U) <= 2 e^(2 delta) E_top[F](U_ref)
    + BF E_{S M}[1 - chi](U) at every fine configuration U, delta the ratio constant of
    root 921.
(4) CTSP4 (iterTrajExpect_mul_trajCondExpect_eq_of_measurable,
    trajCondExpect_enlargingChain_telescope,
    iterTrajExpect_exp_telescope_of_nestedLinkSets_le,
    iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le). The ladder's conditional law
    over a link set for a bounded MEASURABLE weight that does not read the set (root 893
    had it for continuous weights). Along an increasing family of link sets Q j, with
    d j = E[F | off Q j] - E[F | off Q (j + 1)]: E[F | off Q 0] - E[F | off Q J] is the sum
    of the d j, each d j is continuous, does not read Q j, and has the conditional mean 0
    over Q (j + 1). THE PEEL: if each continuous d j, j < J, does not read Q j and
    E[exp(t d j) | off Q (j + 1)] <= exp(s_step j) at every configuration, then for every
    bounded measurable weight G_ext >= 0 that does not read Q J,
    E[G_ext exp(t sum_j d j)] <= exp(sum_j s_step j) E[G_ext], under the trajectory mean at
    a fixed coarsest field and (for a continuous weight) under the full tower mean: the
    exponents add and no Holder exponent enters.

HOW IT MEETS THE OTHER ROOTS. (2) is the reference of the proof line's 16.31 (c) at one
block step: the canonical background of roots 924 and 926 carries each coarse plaquette
at its full deficit on 4 fine plaquettes, the smooth field carries one sixteenth of it on
each, so the fine energy of the reference does not grow by the factor 4 at a rung; its
cost enters root 923's Peierls bound in the place of root 924's. (3) is the tool named in
16.31 (d): the reference weight of an event of the centre carried to every fixed datum at
the price of one group's rough weight there. (4) is the sum over the rungs in the form of
a product of conditional exponential moments along nested link sets of the ladder.

ITS STRENGTH. (1), (2): the statements on the smooth field take as hypothesis a
representation of the coarse field, Vc = the gauge transform by g_c of exp(Y) in the
matrix carrier AT EVERY COARSE LINK, with Y small on a collar (r_Y <= 1/20 on the
4-collar; at every link for the global energy); the existence of such a pair (g_c, Y) for
a given coarse field is not a statement of the module. The contraction holds up to the
term 527000 (1 + theta)(1 + tau) r_Y^4, of fourth order in the size of Y in that gauge.
The cost of the smooth patch asks the 2-ring outside the region within eps' of the SMOOTH
field (root 924 asks it of the canonical background). (3) asks the mean at least 1/2 of
the cutoff at the reference and gives the carry with the rough weight of ONE group. (4):
the peel asks the bound of the conditional exponential moment of each increment at EVERY
configuration; the increments d j are those of any family of continuous functions with
the two reading properties, the telescope identity is for a continuous F.

THE DOMAIN OF ITS THEOREMS. The exponential remainder: all complex square matrices,
0 <= r <= 1/4. (1), (2): every compact connected simple Lie group with its matrix
carrier, every doubled 4D torus Nf = 2 Nc, every coarse gauge function, every region,
a >= 0, beta >= 0, theta > 0, theta tau = 1. (3): every tower on a class of functions;
on the lattice the conditions of root 921's ring ratio (0 < a_ker <= 10^-17 / d^2,
beta >= 0, the three radii below root 921's constants). (4): every compact group with its
Haar measure, every continuous plaquette function, every schedule of couplers, every 4D
box with nonzero sides, every height.

THE CONTROL WORKS: the forged file claims that the smooth field of SU(2) at Y = 0 and the
unit coarse gauge differs from 1 at a link; the module proves it equal to 1, and the
claim is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the twenty-two names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

noncomputable section

/-! ## Section 1 (CTSP1): Carrier Section, Four-Factor Exponential BCH Bound, and
    Coarse-Gauge-Covariant Curved Trilinear Smooth Subdivision Field -/

open Classical in
/-- Identity-preserving right inverse `carrierRange L → G` of `carrierOnto L`. -/
def liftFromCarrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (u : carrierRange L) : G :=
  if u = 1 then 1 else Function.surjInv (surjective_carrierOnto L) u

/-- **`CTSP1` (`liftFromCarrier_laws`).**
    `liftFromCarrier L` sends `1` to `1` and satisfies `carrierOnto L (liftFromCarrier L u) = u`
    for every `u : carrierRange L`. -/
theorem liftFromCarrier_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    liftFromCarrier L 1 = 1 ∧
      ∀ u : carrierRange L, carrierOnto L (liftFromCarrier L u) = u := by
  classical
  refine ⟨by simp [liftFromCarrier], fun u ↦ ?_⟩
  by_cases hu : u = 1
  · subst hu
    simp [liftFromCarrier]
  · unfold liftFromCarrier
    simp only [hu, ↓reduceIte]
    exact Function.surjInv_eq (surjective_carrierOnto L) u

/-- **`CTSP1` (`exp_four_prod_sub_one_sub_sum_le`).**
    Algebraic four-factor matrix exponential BCH remainder: whenever four complex `d × d` matrices
    satisfy `frobNorm Xᵢ ≤ r` with `0 ≤ r ≤ 1 / 4`,
    `frobNorm (exp X₁ * exp X₂ * exp X₃ * exp X₄ - 1 - (X₁ + X₂ + X₃ + X₄)) ≤ 41 * r ^ 2`. -/
theorem exp_four_prod_sub_one_sub_sum_le {d : ℕ}
    {X₁ X₂ X₃ X₄ : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h1 : frobNorm X₁ ≤ r) (h2 : frobNorm X₂ ≤ r)
    (h3 : frobNorm X₃ ≤ r) (h4 : frobNorm X₄ ≤ r) :
    frobNorm (NormedSpace.exp X₁ * NormedSpace.exp X₂ *
        NormedSpace.exp X₃ * NormedSpace.exp X₄ - 1 -
        (X₁ + X₂ + X₃ + X₄)) ≤ 41 * r ^ 2 := by
  have hr0 : 0 ≤ r := (frobNorm_nonneg X₁).trans h1
  have hsingle : ∀ {A : Matrix (Fin d) (Fin d) ℂ}, frobNorm A ≤ r →
      frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * r ^ 2 ∧
        frobNorm (NormedSpace.exp A - 1) ≤ 2 * r := fun {A} hA ↦ by
    have hAhalf : frobNorm A ≤ 1 / 2 := hA.trans (by linarith)
    have hrem := exp_sub_exp_sub_linear_bound A 0
    simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at hrem
    have hexp2 : Real.exp (frobNorm A) ≤ 2 := exp_le_two_of_le_half hAhalf
    have hA0 := frobNorm_nonneg A
    have hrem_le : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * r ^ 2 := by
      have h1' : frobNorm A * Real.exp (frobNorm A) ≤ 2 * r := by
        nlinarith [Real.exp_pos (frobNorm A)]
      have h2' : (frobNorm A * Real.exp (frobNorm A)) * frobNorm A ≤ (2 * r) * r :=
        mul_le_mul h1' hA hA0 (by linarith)
      linarith [hrem, show (2 * r) * r = 2 * r ^ 2 by ring]
    exact ⟨hrem_le, (frobNorm_exp_sub_one_le hAhalf).trans (by linarith)⟩
  have hpair : ∀ {A B : Matrix (Fin d) (Fin d) ℂ}, frobNorm A ≤ r → frobNorm B ≤ r →
      frobNorm (NormedSpace.exp A * NormedSpace.exp B - 1 - (A + B)) ≤ 8 * r ^ 2 ∧
        frobNorm (NormedSpace.exp A * NormedSpace.exp B - 1) ≤ 5 * r := fun {A B} hA hB ↦ by
    obtain ⟨hAr, hA1⟩ := hsingle hA
    obtain ⟨hBr, hB1⟩ := hsingle hB
    set EA := NormedSpace.exp A
    set EB := NormedSpace.exp B
    have hid1 : EA * EB - 1 - (A + B) =
        (EA - 1 - A) + (EB - 1 - B) + (EA - 1) * (EB - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have hpr : frobNorm ((EA - 1) * (EB - 1)) ≤ 4 * r ^ 2 := by
      refine (frobNorm_mul_le _ _).trans ?_
      have hm := mul_le_mul hA1 hB1 (frobNorm_nonneg _) (by linarith)
      linarith [show (2 * r) * (2 * r) = 4 * r ^ 2 by ring]
    have h12 : frobNorm (EA * EB - 1 - (A + B)) ≤ 8 * r ^ 2 := by
      rw [hid1]
      have ht1 := frobNorm_add_le ((EA - 1 - A) + (EB - 1 - B)) ((EA - 1) * (EB - 1))
      have ht2 := frobNorm_add_le (EA - 1 - A) (EB - 1 - B)
      linarith
    have hid2 : EA * EB - 1 = (EA - 1) + (EB - 1) + (EA - 1) * (EB - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have h12_one : frobNorm (EA * EB - 1) ≤ 5 * r := by
      rw [hid2]
      have ht1 := frobNorm_add_le ((EA - 1) + (EB - 1)) ((EA - 1) * (EB - 1))
      have ht2 := frobNorm_add_le (EA - 1) (EB - 1)
      have hr2 : 4 * r ^ 2 ≤ r := by nlinarith
      linarith
    exact ⟨h12, h12_one⟩
  obtain ⟨hp12_r, hp12_1⟩ := hpair h1 h2
  obtain ⟨hp34_r, hp34_1⟩ := hpair h3 h4
  set P := NormedSpace.exp X₁ * NormedSpace.exp X₂
  set Q := NormedSpace.exp X₃ * NormedSpace.exp X₄
  have hassoc : NormedSpace.exp X₁ * NormedSpace.exp X₂ *
      NormedSpace.exp X₃ * NormedSpace.exp X₄ = P * Q := by
    dsimp only [P, Q]
    rw [mul_assoc]
  have hid : P * Q - 1 - (X₁ + X₂ + X₃ + X₄) =
      (P - 1 - (X₁ + X₂)) + (Q - 1 - (X₃ + X₄)) + (P - 1) * (Q - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hPQ_mul : frobNorm ((P - 1) * (Q - 1)) ≤ 25 * r ^ 2 := by
    refine (frobNorm_mul_le _ _).trans ?_
    have hm := mul_le_mul hp12_1 hp34_1 (frobNorm_nonneg _) (by linarith)
    linarith [show (5 * r) * (5 * r) = 25 * r ^ 2 by ring]
  rw [hassoc, hid]
  have ht1 := frobNorm_add_le ((P - 1 - (X₁ + X₂)) + (Q - 1 - (X₃ + X₄))) ((P - 1) * (Q - 1))
  have ht2 := frobNorm_add_le (P - 1 - (X₁ + X₂)) (Q - 1 - (X₃ + X₄))
  linarith

/-- Curved coarse-link chart configuration `ℓ ↦ liftFromCarrier L (expEucl (Y ℓ))`. -/
def curvedCoarseChartField4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ}
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    Link4D Nc → G :=
  fun ℓ ↦ liftFromCarrier L
    (expEucl (carrierRange L) (isClosed_carrierRange L) (Y ℓ))

/-- Curved non-tree fine-link chart lift `w ↦ liftFromCarrier L (expEucl (trilinearNonTreeChartLift
    L hNf Y w))`. -/
def curvedTrilinearNonTree4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    NonTreeLink4D Nc Nf → G :=
  fun w ↦ liftFromCarrier L
    (expEucl (carrierRange L) (isClosed_carrierRange L)
      (trilinearNonTreeChartLift L hNf Y w))

/-- Coarse-gauge-covariant curved trilinear smooth fine configuration
    `gaugeTransform4D (fun y ↦ g_c (fineBlock4D hNf y)) (extendTreeOne (curvedTrilinearNonTree4D L
    hNf Y))`. -/
def curvedTrilinearSmoothField4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    Link4D Nf → G :=
  gaugeTransform4D (fun y ↦ g_c (fineBlock4D hNf y))
    (extendTreeOne (curvedTrilinearNonTree4D L hNf Y))

section TrilinearGeometryHelpers

private lemma siteInfDist_shiftSiteByMask_le_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (m : Fin 4 → Bool) :
    siteInfDist z (shiftSiteByMask z m) ≤ 1 := by
  unfold siteInfDist
  refine Finset.sup_le fun ρ _ ↦ ?_
  unfold shiftSiteByMask fineOffset
  cases hm : m ρ
  · simp [hm, boolStep, torusCoordDist]
  · have heq : (z + fun i ↦ (boolStep (m i) : ZMod (Nc i))) ρ = shiftSite4D z ρ ρ := by
      simp [shiftSite4D, hm, boolStep]
    rw [heq]
    have hle : torusCoordDist (Nc ρ) (z ρ) (shiftSite4D z ρ ρ) ≤
        siteInfDist z (shiftSite4D z ρ) :=
      Finset.le_sup (f := fun i : Fin 4 ↦ torusCoordDist (Nc i) (z i) (shiftSite4D z ρ i))
        (Finset.mem_univ ρ)
    exact hle.trans (siteInfDist_shiftSite4D_le_one z ρ)

private lemma mem_regCollarBlocks_of_shiftSiteByMask {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {r s : ℕ} (hrs : r + 1 ≤ s) {z : Site4D Nc}
    (hz : z ∈ regCollarBlocks Nc r Λ) (m : Fin 4 → Bool) :
    shiftSiteByMask z m ∈ regCollarBlocks Nc s Λ := by
  obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, ?_⟩
  have htr := siteInfDist_triangle (shiftSiteByMask z m) z z₀
  have h1 : siteInfDist (shiftSiteByMask z m) z ≤ 1 := by
    rw [siteInfDist_symm]
    exact siteInfDist_shiftSiteByMask_le_one z m
  omega

private lemma dblSite_link_mem_treeLinkFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (μ : Fin 4) :
    (dblSite4D (Nf := Nf) z, μ) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  let η : Fin 4 → Bool := Function.update (fun _ ↦ false) μ true
  have hne : η ≠ fun _ ↦ false := by
    intro h
    have hμ := congrFun h μ
    simp [η] at hμ
  have htree : intraBlockTreeLink (Nf := Nf) ⟨z, ⟨η, hne⟩⟩ = (dblSite4D (Nf := Nf) z, μ) := by
    unfold intraBlockTreeLink
    dsimp only [η]
    have hax : lastTrueAxis (Function.update (fun _ : Fin 4 ↦ false) μ true) = μ := by
      fin_cases μ <;> decide
    have hpar : treeParentParity (Function.update (fun _ : Fin 4 ↦ false) μ true) =
        (fun _ ↦ false) := by
      funext i
      fin_cases μ <;> fin_cases i <;> decide
    rw [hax, hpar, blockSite4D_zeroParity z]
  unfold treeLinkFinset
  exact Finset.mem_image.mpr ⟨⟨z, ⟨η, hne⟩⟩, Finset.mem_univ _, htree⟩

private lemma fineBlock4D_shift_eq_of_mem_treeLinkFinset {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    fineBlock4D hNf (shiftSite4D e.1 e.2) = fineBlock4D hNf e.1 := by
  unfold treeLinkFinset at he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  unfold intraBlockTreeLink
  dsimp only
  have hshift : shiftSite4D (blockSite4D (Nf := Nf) t.coarse (treeParentParity t.parity.1))
      (lastTrueAxis t.parity.1) = blockSite4D (Nf := Nf) t.coarse t.parity.1 := by
    funext ν
    by_cases hν : ν = lastTrueAxis t.parity.1
    · subst hν
      have hp : treeParentParity t.parity.1 (lastTrueAxis t.parity.1) = false := by
        simp [treeParentParity]
      have hη : t.parity.1 (lastTrueAxis t.parity.1) = true := by
        rcases t.parity with ⟨η, hne⟩
        dsimp only
        by_cases h3 : η 3 = true
        · simp [lastTrueAxis, h3]
        · by_cases h2 : η 2 = true
          · simp [lastTrueAxis, h3, h2]
          · by_cases h1 : η 1 = true
            · simp [lastTrueAxis, h3, h2, h1]
            · by_cases h0 : η 0 = true
              · simp [lastTrueAxis, h3, h2, h1, h0]
              · exfalso
                apply hne
                funext i
                fin_cases i
                · exact Bool.eq_false_iff.mpr h0
                · exact Bool.eq_false_iff.mpr h1
                · exact Bool.eq_false_iff.mpr h2
                · exact Bool.eq_false_iff.mpr h3
      simp [shiftSite4D, blockSite4D, fineOffset, hp, hη, boolStep]
    · have hp : treeParentParity t.parity.1 ν = t.parity.1 ν := by
        simp [treeParentParity, hν]
      simp [shiftSite4D, hν, blockSite4D, fineOffset, hp]
  rw [hshift, fineBlock4D_blockSite4D hNf, fineBlock4D_blockSite4D hNf]

private lemma shiftSite4D_dblSite4D_eq_blockSite {Nc Nf : Fin 4 → ℕ} (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (dblSite4D (Nf := Nf) z) μ =
      blockSite4D (Nf := Nf) z (Function.update (fun _ ↦ false) μ true) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp [shiftSite4D, dblSite4D, blockSite4D, fineOffset, boolStep]
  · simp [shiftSite4D, dblSite4D, blockSite4D, fineOffset, boolStep, hν]

private lemma shiftSite4D_twice_dblSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set a := ZMod.val (z ν)
    have ha_lt : a < Nc ν := ZMod.val_lt (z ν)
    have hz_eq : z ν + 1 = ((a + 1 : ℕ) : ZMod (Nc ν)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    by_cases hlt : a + 1 < Nc ν
    · have hval : ZMod.val (z ν + 1) = a + 1 := by
        rw [hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval]
      push_cast
      ring
    · have heq : a + 1 = Nc ν := by omega
      have hval : ZMod.val (z ν + 1) = 0 := by
        rw [hz_eq, heq, ZMod.natCast_self, ZMod.val_zero]
      rw [hval, Nat.mul_zero]
      have hsum : ((2 * a : ℕ) : ZMod (Nf ν)) + 1 + 1 = ((Nf ν : ℕ) : ZMod (Nf ν)) := by
        rw [hNf ν, ← heq]
        push_cast
        ring
      rw [hsum, ZMod.natCast_self, Nat.cast_zero]
  · simp [shiftSite4D, dblSite4D, hν]

private lemma trilinearHalfLinkLift4D_corner_steps
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (z : Site4D Nc) (μ : Fin 4) :
    trilinearHalfLinkLift4D hNf Y (dblSite4D (Nf := Nf) z, μ) = (1 / 2 : ℝ) • Y (z, μ) ∧
      trilinearHalfLinkLift4D hNf Y (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ) =
        (1 / 2 : ℝ) • Y (z, μ) := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hmask0 : ∀ ζ : Fin 4 → Bool,
      shiftSiteByMask z (maskAnd4D (fun _ ↦ false) ζ) = z := fun ζ ↦ by
    have hm : maskAnd4D (fun _ ↦ false) ζ = fun _ ↦ false := by
      funext i
      simp [maskAnd4D]
    rw [hm]
    funext i
    simp [shiftSiteByMask]
  have hsym : ∀ η : Fin 4 → Bool,
      (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η) = (z, η) :=
    fun η ↦ (blockSiteEquiv hNf).left_inv (z, η)
  refine ⟨?_, ?_⟩
  · rw [← blockSite4D_zeroParity z]
    unfold trilinearHalfLinkLift4D
    dsimp only
    rw [hsym (fun _ ↦ false)]
    dsimp only
    have hup : Function.update (fun _ : Fin 4 ↦ false) μ false = fun _ ↦ false := by
      funext i
      by_cases hi : i = μ
      · subst hi; simp
      · simp [hi]
    rw [hup]
    simp_rw [hmask0]
    rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  · rw [shiftSite4D_dblSite4D_eq_blockSite z μ]
    unfold trilinearHalfLinkLift4D
    dsimp only
    rw [hsym (Function.update (fun _ ↦ false) μ true)]
    dsimp only
    have hup : Function.update (Function.update (fun _ : Fin 4 ↦ false) μ true) μ false =
        fun _ ↦ false := by
      rw [Function.update_idem, Function.update_eq_self]
    rw [hup]
    simp_rw [hmask0]
    rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num

private lemma norm_trilinearHalfLinkLift4D_local_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (r : ℕ)
    {Y : Link4D Nc → E} {r_Y : ℝ} (hr0 : 0 ≤ r_Y)
    (hY : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc (r + 1) Λ → ‖Y ℓ‖ ≤ r_Y)
    {e : Link4D Nf} (he : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc r Λ) :
    ‖trilinearHalfLinkLift4D hNf Y e‖ ≤ (1 / 2 : ℝ) * r_Y := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  unfold trilinearHalfLinkLift4D
  dsimp only
  have hq1 : ((blockSiteEquiv hNf).symm e.1).1 = fineBlock4D hNf e.1 := rfl
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have hsum : ‖∑ ζ : Fin 4 → Bool,
      Y (shiftSiteByMask ((blockSiteEquiv hNf).symm e.1).1
          (maskAnd4D (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false) ζ), e.2)‖ ≤
      16 * r_Y := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ζ : Fin 4 → Bool,
          ‖Y (shiftSiteByMask ((blockSiteEquiv hNf).symm e.1).1
              (maskAnd4D (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false) ζ), e.2)‖
        ≤ ∑ _ζ : Fin 4 → Bool, r_Y :=
          Finset.sum_le_sum fun ζ _ ↦ hY _ (by
            dsimp only
            rw [hq1]
            exact mem_regCollarBlocks_of_shiftSiteByMask Λ le_rfl he _)
      _ = 16 * r_Y := by
          rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
          norm_num
  have _ := hr0
  linarith

private lemma norm_cellTreePotential4D_local_le
    {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {S : Link4D Nf → E} {r_S : ℝ} (hr0 : 0 ≤ r_S) {z : Site4D Nc}
    (hS : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = z → ‖S e‖ ≤ r_S)
    {y : Site4D Nf} (hy : fineBlock4D hNf y = z) :
    ‖cellTreePotential4D hNf S y‖ ≤ 4 * r_S := by
  let p := (blockSiteEquiv hNf).symm y
  have hp1 : p.1 = z := hy
  unfold cellTreePotential4D intraBlockTreeGauge
  change ‖Multiplicative.toAdd (fwdTransPath (fun e ↦ Multiplicative.ofAdd (S e))
    (dblSite4D p.1) p.2 1)‖ ≤ 4 * r_S
  rw [hp1]
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  simp only [toAdd_mul]
  set s₀ := dblSite4D (Nf := Nf) z
  set s₁ := condStepSite s₀ 0 (p.2 0)
  set s₂ := condStepSite s₁ 1 (p.2 1)
  set s₃ := condStepSite s₂ 2 (p.2 2)
  have hs₀_eq : s₀ = blockSite4D (Nf := Nf) z ![false, false, false, false] := by
    dsimp only [s₀]
    have hz0 : (fun _ : Fin 4 ↦ false) = ![false, false, false, false] := by
      funext i; fin_cases i <;> rfl
    rw [← blockSite4D_zeroParity z, hz0]
  have hs₁_eq : s₁ = blockSite4D (Nf := Nf) z ![p.2 0, false, false, false] := by
    dsimp only [s₁]
    rw [hs₀_eq]
    cases p.2 0 <;> (funext i; fin_cases i <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  have hs₂_eq : s₂ = blockSite4D (Nf := Nf) z ![p.2 0, p.2 1, false, false] := by
    dsimp only [s₂]
    rw [hs₁_eq]
    cases p.2 0 <;> cases p.2 1 <;> (funext i; fin_cases i <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  have hs₃_eq : s₃ = blockSite4D (Nf := Nf) z ![p.2 0, p.2 1, p.2 2, false] := by
    dsimp only [s₃]
    rw [hs₂_eq]
    cases p.2 0 <;> cases p.2 1 <;> cases p.2 2 <;> (funext i; fin_cases i <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  have hb₀ : fineBlock4D hNf s₀ = z := by rw [hs₀_eq, fineBlock4D_blockSite4D hNf]
  have hb₁ : fineBlock4D hNf s₁ = z := by rw [hs₁_eq, fineBlock4D_blockSite4D hNf]
  have hb₂ : fineBlock4D hNf s₂ = z := by rw [hs₂_eq, fineBlock4D_blockSite4D hNf]
  have hb₃ : fineBlock4D hNf s₃ = z := by rw [hs₃_eq, fineBlock4D_blockSite4D hNf]
  have hstep : ∀ (w : Site4D Nf) (ρ : Fin 4) (b : Bool),
      fineBlock4D hNf w = z →
      ‖Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) w ρ b)‖ ≤ r_S :=
    fun w ρ b hw ↦ by
      cases b
      · simp [condStepHol, hr0]
      · dsimp only [condStepHol]
        exact hS (w, ρ) hw
  have h0 := hstep s₀ 0 (p.2 0) hb₀
  have h1 := hstep s₁ 1 (p.2 1) hb₁
  have h2 := hstep s₂ 2 (p.2 2) hb₂
  have h3 := hstep s₃ 3 (p.2 3) hb₃
  have ht1 := norm_add_le
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₀ 0 (p.2 0)) +
      Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₁ 1 (p.2 1)) +
      Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₂ 2 (p.2 2)))
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₃ 3 (p.2 3)))
  have ht2 := norm_add_le
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₀ 0 (p.2 0)) +
      Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₁ 1 (p.2 1)))
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₂ 2 (p.2 2)))
  have ht3 := norm_add_le
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₀ 0 (p.2 0)))
    (Multiplicative.toAdd (condStepHol (fun e ↦ Multiplicative.ofAdd (S e)) s₁ 1 (p.2 1)))
  linarith

private lemma extendTreeOne_curvedTrilinearNonTree4D_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (e : Link4D Nf) :
    extendTreeOne (curvedTrilinearNonTree4D L hNf Y) e =
      liftFromCarrier L (expEucl (carrierRange L) (isClosed_carrierRange L)
        (extendTreeZero (trilinearNonTreeChartLift L hNf Y) e)) := by
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [extendTreeOne_tree _ (not_not_intro he), extendTreeZero_mem_tree _ he, expEucl_zero,
      (liftFromCarrier_laws L).1]
  · have h1 : extendTreeOne (curvedTrilinearNonTree4D L hNf Y) e =
        curvedTrilinearNonTree4D L hNf Y ⟨e, he⟩ := extendTreeOne_nonTree _ ⟨e, he⟩
    have h2 : extendTreeZero (trilinearNonTreeChartLift L hNf Y) e =
        trilinearNonTreeChartLift L hNf Y ⟨e, he⟩ := by
      unfold extendTreeZero
      rw [dite_eq_left he]
    rw [h1, h2]
    rfl

end TrilinearGeometryHelpers

/-- **`CTSP1` (`trilinearNonTreeChartLift_corner_and_local_norm_le`).**
    For `A := extendTreeZero (trilinearNonTreeChartLift L hNf Y)`:
    1. At every coarse block origin `dblSite4D z` and axis `μ`, `A (dblSite4D z, μ) = 0` and
       `A (shiftSite4D (dblSite4D z) μ, μ) = Y (z, μ)` identically;
    2. Locally on any region `Λ` and collar radius `r`, if `‖Y ℓ‖ ≤ r_Y` on the `(r + 2)`-collar
       of `Λ`, then `‖A e‖ ≤ (9 / 2) * r_Y` for every fine link `e` based in the `r`-collar. -/
theorem trilinearNonTreeChartLift_corner_and_local_norm_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    let A := extendTreeZero (trilinearNonTreeChartLift L hNf Y)
    (∀ (z : Site4D Nc) (μ : Fin 4),
      A (dblSite4D (Nf := Nf) z, μ) = 0 ∧
        A (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ) = Y (z, μ)) ∧
    (∀ (Λ : Finset (Site4D Nc)) (r : ℕ) {r_Y : ℝ}, 0 ≤ r_Y →
      (∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc (r + 2) Λ → ‖Y ℓ‖ ≤ r_Y) →
      ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc r Λ →
        ‖A e‖ ≤ (9 / 2 : ℝ) * r_Y) := by
  intro A
  obtain ⟨hA_eq, hroot, _, _⟩ :=
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf (trilinearHalfLinkLift4D hNf Y)
  have hA_def : A = trilinearHalfLinkLift4D hNf Y -
      latticeGrad4D (cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y)) := hA_eq
  refine ⟨fun z μ ↦ ?_, fun Λ r {r_Y} hr0 hY e he ↦ ?_⟩
  · have h0 : A (dblSite4D (Nf := Nf) z, μ) = 0 :=
      extendTreeZero_mem_tree _ (dblSite_link_mem_treeLinkFinset z μ)
    refine ⟨h0, ?_⟩
    obtain ⟨hs0, hs1⟩ := trilinearHalfLinkLift4D_corner_steps hNf Y z μ
    have hsum : A (dblSite4D (Nf := Nf) z, μ) +
        A (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ) = Y (z, μ) := by
      have hev0 := congrFun hA_def (dblSite4D (Nf := Nf) z, μ)
      have hev1 := congrFun hA_def (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ)
      rw [hev0, hev1]
      dsimp only [Pi.sub_apply, latticeGrad4D]
      rw [shiftSite4D_twice_dblSite4D hNf z μ, hroot z, hroot (shiftSite4D z μ), hs0, hs1]
      module
    rw [h0, zero_add] at hsum
    exact hsum
  · have he_r1 : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc (r + 1) Λ :=
      regCollarBlocks_mono Λ (Nat.le_succ r) he
    have hshift_r1 : fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ regCollarBlocks Nc (r + 1) Λ := by
      rcases fineBlock4D_shiftSite4D_eq_or_shift hNf e.1 e.2 with h | h
      · rw [h]; exact he_r1
      · rw [h]; exact mem_regCollarBlocks_of_shift Λ le_rfl he e.2
    have hSe : ‖trilinearHalfLinkLift4D hNf Y e‖ ≤ (1 / 2 : ℝ) * r_Y :=
      norm_trilinearHalfLinkLift4D_local_le hNf Λ (r + 1) hr0 hY he_r1
    have hpot_le : ∀ y : Site4D Nf,
        fineBlock4D hNf y ∈ regCollarBlocks Nc (r + 1) Λ →
        ‖cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y) y‖ ≤ 2 * r_Y :=
      fun y hy ↦ by
        have h4 := norm_cellTreePotential4D_local_le hNf (r_S := (1 / 2 : ℝ) * r_Y)
          (by positivity) (z := fineBlock4D hNf y)
          (fun e' he' ↦ norm_trilinearHalfLinkLift4D_local_le hNf Λ (r + 1) hr0 hY
            (he'.symm ▸ hy)) rfl
        linarith
    have hp1 := hpot_le e.1 he_r1
    have hp2 := hpot_le (shiftSite4D e.1 e.2) hshift_r1
    have hev := congrFun hA_def e
    rw [hev]
    dsimp only [Pi.sub_apply, latticeGrad4D]
    have ht1 := norm_sub_le (trilinearHalfLinkLift4D hNf Y e)
      (cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y) (shiftSite4D e.1 e.2) -
        cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y) e.1)
    have ht2 := norm_sub_le
      (cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y) (shiftSite4D e.1 e.2))
      (cellTreePotential4D hNf (trilinearHalfLinkLift4D hNf Y) e.1)
    linarith

/-- **`CTSP1` (`curvedTrilinearSmoothField4D_tree_and_corner_exact`).**
    For **every** coarse gauge `g_c : Site4D Nc → G` and coarse chart field `Y`:
    1. `curvedTrilinearSmoothField4D L hNf g_c Y e = 1` on every intra-block tree link
       `e ∈ treeLinkFinset`;
    2. Its own `intraBlockTreeGauge` is `1` at every fine site, so
       `treeGaugeFixedNonTree hNf (curvedTrilinearSmoothField4D L hNf g_c Y) w =
        curvedTrilinearSmoothField4D L hNf g_c Y w.1`;
    3. Every corner two-step wire reproduces `gaugeTransform4D g_c (curvedCoarseChartField4D L Y)`
       in `G` with **zero BCH error**:
       `longTwoStep (curvedTrilinearSmoothField4D L hNf g_c Y) (dblSite4D z) μ =
        gaugeTransform4D g_c (curvedCoarseChartField4D L Y) (z, μ)`. -/
theorem curvedTrilinearSmoothField4D_tree_and_corner_exact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    let U_sm := curvedTrilinearSmoothField4D L hNf g_c Y
    (∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_sm e = 1) ∧
    (intraBlockTreeGauge hNf U_sm = fun _ ↦ 1) ∧
    (∀ w : NonTreeLink4D Nc Nf, treeGaugeFixedNonTree hNf U_sm w = U_sm w.1) ∧
    (∀ (z : Site4D Nc) (μ : Fin 4),
      longTwoStep U_sm (dblSite4D (Nf := Nf) z) μ =
        gaugeTransform4D g_c (curvedCoarseChartField4D L Y) (z, μ)) := by
  intro U_sm
  have htree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_sm e = 1 := fun e he ↦ by
    dsimp only [U_sm]
    unfold curvedTrilinearSmoothField4D gaugeTransform4D
    dsimp only
    rw [extendTreeOne_tree _ (not_not_intro he), mul_one,
      fineBlock4D_shift_eq_of_mem_treeLinkFinset hNf he, mul_inv_cancel]
  have hlast_up : ∀ (ξ : Fin 4 → Bool) (ρ : Fin 4),
      (∀ i : Fin 4, ρ ≤ i → ξ i = false) →
      lastTrueAxis (Function.update ξ ρ true) = ρ := fun ξ ρ hξ ↦ by
    fin_cases ρ
    · have h1 := hξ 1 (by decide)
      have h2 := hξ 2 (by decide)
      have h3 := hξ 3 (by decide)
      simp [lastTrueAxis, h3, h2, h1]
    · have h2 := hξ 2 (by decide)
      have h3 := hξ 3 (by decide)
      simp [lastTrueAxis, h3, h2]
    · have h3 := hξ 3 (by decide)
      simp [lastTrueAxis, h3]
    · simp [lastTrueAxis]
  have htg_one : intraBlockTreeGauge hNf U_sm = fun _ ↦ 1 := by
    funext y
    let p := (blockSiteEquiv hNf).symm y
    unfold intraBlockTreeGauge
    change fwdTransPath U_sm (dblSite4D p.1) p.2 1 = 1
    rcases p with ⟨z, η⟩
    dsimp only
    unfold fwdTransPath
    dsimp only [Equiv.Perm.coe_one, id_eq]
    have hstep_one : ∀ (ξ : Fin 4 → Bool) (ρ : Fin 4),
        (∀ i : Fin 4, ρ ≤ i → ξ i = false) →
        condStepHol U_sm (blockSite4D (Nf := Nf) z ξ) ρ (η ρ) = 1 := fun ξ ρ hξ ↦ by
      cases hηρ : η ρ
      · simp [condStepHol]
      · simp only [condStepHol]
        apply htree
        let ξ' := Function.update ξ ρ true
        have hne : ξ' ≠ fun _ ↦ false := by
          intro h
          have hρ := congrFun h ρ
          simp [ξ'] at hρ
        have hax : lastTrueAxis ξ' = ρ := hlast_up ξ ρ hξ
        have hpar : treeParentParity ξ' = ξ := by
          unfold treeParentParity
          rw [hax]
          dsimp only [ξ']
          rw [Function.update_idem, ← hξ ρ le_rfl, Function.update_eq_self]
        unfold treeLinkFinset
        refine Finset.mem_image.mpr ⟨⟨z, ⟨ξ', hne⟩⟩, Finset.mem_univ _, ?_⟩
        unfold intraBlockTreeLink
        dsimp only
        rw [hax, hpar]
    have hs0 : dblSite4D (Nf := Nf) z = blockSite4D z ![false, false, false, false] := by
      have hz0 : (fun _ : Fin 4 ↦ false) = ![false, false, false, false] := by
        funext i; fin_cases i <;> rfl
      rw [← blockSite4D_zeroParity z, hz0]
    have hw1 : condStepSite (blockSite4D (Nf := Nf) z ![false, false, false, false]) 0 (η 0) =
        blockSite4D z ![η 0, false, false, false] := by
      cases η 0 <;> (funext i; fin_cases i <;>
        simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
    have hw2 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, false, false, false]) 1 (η 1) =
        blockSite4D z ![η 0, η 1, false, false] := by
      cases η 0 <;> cases η 1 <;> (funext i; fin_cases i <;>
        simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
    have hw3 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, η 1, false, false]) 2 (η 2) =
        blockSite4D z ![η 0, η 1, η 2, false] := by
      cases η 0 <;> cases η 1 <;> cases η 2 <;> (funext i; fin_cases i <;>
        simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
    rw [hs0]
    have h0 := hstep_one ![false, false, false, false] 0 (fun i _ ↦ by fin_cases i <;> rfl)
    rw [h0, hw1, one_mul]
    have h1 := hstep_one ![η 0, false, false, false] 1
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    rw [h1, hw2, one_mul]
    have h2 := hstep_one ![η 0, η 1, false, false] 2
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    rw [h2, hw3, one_mul]
    exact hstep_one ![η 0, η 1, η 2, false] 3
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  have hnt : ∀ w : NonTreeLink4D Nc Nf, treeGaugeFixedNonTree hNf U_sm w = U_sm w.1 := fun w ↦ by
    unfold treeGaugeFixedNonTree
    rw [htg_one]
    simp [gaugeTransform4D]
  refine ⟨htree, htg_one, hnt, fun z μ ↦ ?_⟩
  obtain ⟨hcorner, _⟩ := trilinearNonTreeChartLift_corner_and_local_norm_le L hNf Y
  obtain ⟨hA0, hA1⟩ := hcorner z μ
  dsimp only [U_sm]
  unfold curvedTrilinearSmoothField4D longTwoStep gaugeTransform4D curvedCoarseChartField4D
  dsimp only
  rw [extendTreeOne_curvedTrilinearNonTree4D_eq L hNf Y (dblSite4D (Nf := Nf) z, μ),
    extendTreeOne_curvedTrilinearNonTree4D_eq L hNf Y
      (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ),
    hA0, hA1, expEucl_zero, (liftFromCarrier_laws L).1,
    shiftSite4D_twice_dblSite4D hNf z μ]
  have hfb0 : fineBlock4D hNf (dblSite4D (Nf := Nf) z) = z := by
    rw [← blockSite4D_zeroParity z, fineBlock4D_blockSite4D hNf]
  have hfb2 : fineBlock4D hNf (dblSite4D (Nf := Nf) (shiftSite4D z μ)) = shiftSite4D z μ := by
    rw [← blockSite4D_zeroParity (shiftSite4D z μ), fineBlock4D_blockSite4D hNf]
  rw [hfb0, hfb2]
  group

/-- **`CTSP1` (`curvedTrilinearSmoothField4D_zero_one`).**
    Degenerate zero-tilt check: at `Y = 0`, `curvedTrilinearSmoothField4D L hNf g_c 0` is the pure
    coarse-block gauge transformation of `1`, has zero fine-plaquette and stapled-path deficits
    for **every** wild coarse gauge `g_c`, and equals `1` identically when `g_c = fun _ ↦ 1`. -/
theorem curvedTrilinearSmoothField4D_zero_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (∀ e : Link4D Nf,
      curvedTrilinearSmoothField4D L hNf (fun _ : Site4D Nc ↦ (1 : G)) 0 e = 1) ∧
    (∀ (g_c : Site4D Nc → G) (p : Plaquette4D Nf),
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c 0) p) = 0) ∧
    (∀ (g_c : Site4D Nc → G) (ℓ : Link4D Nc),
      stapledPathDeficit L.carrier.rep (curvedTrilinearSmoothField4D L hNf g_c 0) ℓ
        (gaugeTransform4D g_c (fun _ ↦ (1 : G)) ℓ) = 0) := by
  have hS0 : trilinearHalfLinkLift4D hNf
      (0 : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) = 0 := by
    funext e
    unfold trilinearHalfLinkLift4D
    simp
  have hA0 : extendTreeZero (trilinearNonTreeChartLift L hNf 0) = 0 := by
    unfold trilinearNonTreeChartLift
    obtain ⟨hext, _, _, _⟩ := projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf
      (trilinearHalfLinkLift4D hNf
        (0 : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))))
    rw [hext, hS0]
    funext e
    have hpot0 : ∀ y : Site4D Nf,
        cellTreePotential4D hNf
          (0 : Link4D Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) y = 0 := fun y ↦ by
      have h0 := norm_cellTreePotential4D_local_le hNf
        (S := (0 : Link4D Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))) (r_S := 0) le_rfl
        (z := fineBlock4D hNf y) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) rfl
      exact norm_le_zero_iff.mp (by linarith)
    simp only [Pi.sub_apply, Pi.zero_apply, latticeGrad4D, hpot0, sub_zero]
  have hU0 : extendTreeOne (curvedTrilinearNonTree4D L hNf 0) = fun _ : Link4D Nf ↦ (1 : G) := by
    funext e
    rw [extendTreeOne_curvedTrilinearNonTree4D_eq L hNf 0 e, hA0]
    simp [(liftFromCarrier_laws L).1]
  refine ⟨fun e ↦ ?_, fun g_c p ↦ ?_, fun g_c ℓ ↦ ?_⟩
  · unfold curvedTrilinearSmoothField4D
    rw [hU0]
    simp [gaugeTransform4D]
  · unfold curvedTrilinearSmoothField4D
    rw [hU0, pairDeficit_one_left, charPlaq_plaquetteHolonomy4D_gaugeTransform]
    have hp1 : plaquetteHolonomy4D (fun _ : Link4D Nf ↦ (1 : G)) p = 1 := by
      unfold plaquetteHolonomy4D
      simp
    rw [hp1, charPlaq_one_dim, sub_self]
  · have hplaq0 : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
        (L.repDim : ℝ) - charPlaq G L.carrier.rep
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c 0) q) ≤ 0 := fun q _ ↦ by
      unfold curvedTrilinearSmoothField4D
      rw [hU0, charPlaq_plaquetteHolonomy4D_gaugeTransform]
      have hq1 : plaquetteHolonomy4D (fun _ : Link4D Nf ↦ (1 : G)) q = 1 := by
        unfold plaquetteHolonomy4D
        simp
      rw [hq1, charPlaq_one_dim, sub_self]
    have hcor := stapledPathDeficit_corner_le L.carrier.rep hNf le_rfl ℓ hplaq0
    have hce := (curvedTrilinearSmoothField4D_tree_and_corner_exact L hNf g_c 0).2.2.2 ℓ.1 ℓ.2
    have hcc0 : curvedCoarseChartField4D L 0 = fun _ : Link4D Nc ↦ (1 : G) := by
      funext ℓ'
      unfold curvedCoarseChartField4D
      simp [(liftFromCarrier_laws L).1]
    rw [hcc0] at hce
    rw [← hce]
    have hnn : 0 ≤ stapledPathDeficit L.carrier.rep
        (curvedTrilinearSmoothField4D L hNf g_c 0) ℓ
        (longTwoStep (curvedTrilinearSmoothField4D L hNf g_c 0) (dblSite4D ℓ.1) ℓ.2) := by
      unfold stapledPathDeficit
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      have hsum : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            charPlaq G L.carrier.rep
              ((stapledPathHolonomy (curvedTrilinearSmoothField4D L hNf g_c 0) ℓ η σ)⁻¹ *
                longTwoStep (curvedTrilinearSmoothField4D L hNf g_c 0) (dblSite4D ℓ.1) ℓ.2) ≤
          ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (L.repDim : ℝ) :=
        Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
          (abs_le.mp (abs_charPlaq_le_dim G L.carrier.rep _)).2
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
        nsmul_eq_mul] at hsum
      push_cast at hsum
      linarith
    linarith

/-! ## Section 2 (CTSP2): Curved One-Sixteenth Fine-Plaquette Contraction, Global Wilson Energy,
    and Regional Cost of the Smooth Trilinear Reference Patch -/

section CurvedDeficitHelpers

private lemma pairDeficit_one_eq_half_frobNorm_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (h : G) :
    pairDeficit L.carrier.rep 1 h =
      (1 / 2 : ℝ) * frobNorm
        ((((carrierOnto L h).1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 := by
  rw [pairDeficit_one_left]
  change (L.repDim : ℝ) - L.carrier.wilsonPlaq h = _
  rw [wilsonPlaq_eq_matrixPlaq L h]
  have hud : (L.repDim : ℝ) - matrixPlaq L (carrierOnto L h) =
      unitaryDefect ((carrierOnto L h).1) := rfl
  rw [hud, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]

private lemma weighted_sq_add_le {a b θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + τ) * b ^ 2 := by
  have hid : (1 + θ) * a ^ 2 + (1 + τ) * b ^ 2 - (a + b) ^ 2 =
      θ * (a - τ * b) ^ 2 := by
    calc (1 + θ) * a ^ 2 + (1 + τ) * b ^ 2 - (a + b) ^ 2
        = θ * a ^ 2 - 2 * a * b + τ * b ^ 2 := by ring
      _ = θ * a ^ 2 - 2 * (θ * τ) * a * b + (θ * τ) * τ * b ^ 2 := by rw [hθτ]; ring
      _ = θ * (a - τ * b) ^ 2 := by ring
  have hnn : 0 ≤ θ * (a - τ * b) ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
  linarith

private lemma expChartField_plaq_frob_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ}
    (B : Link4D N → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (U : Link4D N → G)
    (hU : ∀ e : Link4D N,
      carrierOnto L (U e) = expEucl (carrierRange L) (isClosed_carrierRange L) (B e))
    (p : Plaquette4D N) {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (hB : ‖B (p.1, p.2.1.1)‖ ≤ r ∧
      ‖B (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ≤ r ∧
      ‖B (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ≤ r ∧
      ‖B (p.1, p.2.1.2)‖ ≤ r) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let M_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (((carrierOnto L (plaquetteHolonomy4D U p)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    let L_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (chartToLie H hCl (linPlaqCurl B p)).1
    frobNorm L_p = ‖linPlaqCurl B p‖ ∧
      frobNorm (M_p - 1 - L_p) ≤ 41 * r ^ 2 := by
  intro H hCl M_p L_p
  have hLp : frobNorm L_p = ‖linPlaqCurl B p‖ := frobNorm_chartToLie H hCl (linPlaqCurl B p)
  refine ⟨hLp, ?_⟩
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hB
  dsimp only at hb1 hb2 hb3 hb4
  let X₁ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (chartToLie H hCl (B (y, μ))).1
  let X₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (chartToLie H hCl (B (shiftSite4D y μ, ν))).1
  let X₃ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    -(chartToLie H hCl (B (shiftSite4D y ν, μ))).1
  let X₄ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := -(chartToLie H hCl (B (y, ν))).1
  have hMp_eq : M_p = NormedSpace.exp X₁ * NormedSpace.exp X₂ *
      NormedSpace.exp X₃ * NormedSpace.exp X₄ := by
    dsimp only [M_p, plaquetteHolonomy4D]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      hU (y, μ), hU (shiftSite4D y μ, ν), hU (shiftSite4D y ν, μ), hU (y, ν),
      ← expEucl_neg H hCl, ← expEucl_neg H hCl]
    unfold expEucl expLie
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, map_neg, Submodule.coe_neg]
    rfl
  have hLp_eq : L_p = X₁ + X₂ + X₃ + X₄ := by
    dsimp only [L_p, linPlaqCurl, X₁, X₂, X₃, X₄]
    simp only [map_sub, map_add, Submodule.coe_sub, Submodule.coe_add]
    abel
  have hn1 : frobNorm X₁ ≤ r := by rwa [frobNorm_chartToLie H hCl]
  have hn2 : frobNorm X₂ ≤ r := by rwa [frobNorm_chartToLie H hCl]
  have hn3 : frobNorm X₃ ≤ r := by
    dsimp only [X₃]
    rwa [frobNorm_neg, frobNorm_chartToLie H hCl]
  have hn4 : frobNorm X₄ ≤ r := by
    dsimp only [X₄]
    rwa [frobNorm_neg, frobNorm_chartToLie H hCl]
  rw [hMp_eq, hLp_eq]
  exact exp_four_prod_sub_one_sub_sum_le hr0 hr4 hn1 hn2 hn3 hn4

end CurvedDeficitHelpers

/-- **`CTSP2` (`curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit`).**
    Reverse BCH coercivity on a coarse plaquette `P`: whenever `Vc` agrees under `carrierOnto L`
    with `gaugeTransform4D g_c (curvedCoarseChartField4D L Y)` on the four links of `P` and those
    four links satisfy `‖Y ℓ‖ ≤ r_Y ≤ 1 / 4`,
    `(1 / 2) * ‖linPlaqCurl Y P‖ ^ 2 ≤ (1 + θ) * D_P(Vc) + 841 * (1 + τ) * r_Y ^ 4`. -/
theorem curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ}
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Vc : Link4D Nc → G)
    (hVc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Vc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    (P : Plaquette4D Nc) {r_Y : ℝ} (hr0 : 0 ≤ r_Y) (hr4 : r_Y ≤ 1 / 4)
    (hY : ‖Y (P.1, P.2.1.1)‖ ≤ r_Y ∧
      ‖Y (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ ≤ r_Y ∧
      ‖Y (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ ≤ r_Y ∧
      ‖Y (P.1, P.2.1.2)‖ ≤ r_Y)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    (1 / 2 : ℝ) * ‖linPlaqCurl Y P‖ ^ 2 ≤
      (1 + θ) * pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) +
        841 * (1 + τ) * r_Y ^ 4 := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hV_eq : pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) =
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P) := by
    rw [pairDeficit_one_left, pairDeficit_one_left]
    change (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D Vc P) =
      (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P)
    have hhol : carrierOnto L (plaquetteHolonomy4D Vc P) =
        carrierOnto L (plaquetteHolonomy4D
          (gaugeTransform4D g_c (curvedCoarseChartField4D L Y)) P) := by
      unfold plaquetteHolonomy4D
      simp only [map_mul, map_inv, hVc]
    have hw1 : L.carrier.wilsonPlaq (plaquetteHolonomy4D Vc P) =
        L.carrier.wilsonPlaq
          (plaquetteHolonomy4D (gaugeTransform4D g_c (curvedCoarseChartField4D L Y)) P) := by
      rw [wilsonPlaq_eq_matrixPlaq, wilsonPlaq_eq_matrixPlaq, hhol]
    have hw2 : L.carrier.wilsonPlaq
          (plaquetteHolonomy4D (gaugeTransform4D g_c (curvedCoarseChartField4D L Y)) P) =
        L.carrier.wilsonPlaq (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P) :=
      charPlaq_plaquetteHolonomy4D_gaugeTransform L.carrier.rep g_c
        (curvedCoarseChartField4D L Y) P
    rw [hw1, hw2]
  rw [hV_eq]
  have hU_c : ∀ ℓ : Link4D Nc,
      carrierOnto L (curvedCoarseChartField4D L Y ℓ) =
        expEucl (carrierRange L) (isClosed_carrierRange L) (Y ℓ) :=
    fun ℓ ↦ (liftFromCarrier_laws L).2 _
  obtain ⟨hLp_norm, hrem⟩ := expChartField_plaq_frob_decomp L Y
    (curvedCoarseChartField4D L Y) hU_c P hr0 hr4 hY
  set M_P : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (((carrierOnto L (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P)).1 :
      Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
  set L_P : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (chartToLie (carrierRange L) (isClosed_carrierRange L) (linPlaqCurl Y P)).1
  have hdef := pairDeficit_one_eq_half_frobNorm_sq L
    (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P)
  change pairDeficit L.carrier.rep 1
    (plaquetteHolonomy4D (curvedCoarseChartField4D L Y) P) =
      (1 / 2 : ℝ) * frobNorm (M_P - 1) ^ 2 at hdef
  have hid : L_P = (M_P - 1) + -(M_P - 1 - L_P) := by abel
  have htri : ‖linPlaqCurl Y P‖ ≤ frobNorm (M_P - 1) + 41 * r_Y ^ 2 := by
    rw [← hLp_norm, hid]
    have h1 := frobNorm_add_le (M_P - 1) (-(M_P - 1 - L_P))
    rw [frobNorm_neg] at h1
    linarith
  have hsq : ‖linPlaqCurl Y P‖ ^ 2 ≤ (frobNorm (M_P - 1) + 41 * r_Y ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hw := weighted_sq_add_le (a := frobNorm (M_P - 1)) (b := 41 * r_Y ^ 2) hθ hθτ
  rw [hdef]
  have h41 : ((1 + τ) / 2 : ℝ) * (41 * r_Y ^ 2) ^ 2 ≤ 841 * (1 + τ) * r_Y ^ 4 := by
    have hr4_nn : 0 ≤ r_Y ^ 4 := by positivity
    nlinarith
  nlinarith

/-- **`CTSP2` (`curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le`).**
    Pointwise `(1 / 16)` curved fine-plaquette contraction and stapled-path deficit bound on a
    region `Λ`: when `0 ≤ r_Y ≤ 1 / 20`, `‖Y ℓ‖ ≤ r_Y` on the `4`-collar of `Λ`, and every coarse
    plaquette based in the `2`-collar of `Λ` has curved deficit `≤ T_c`, every fine plaquette in
    `regCollarPlaquettes hNf Λ` has deficit at most
    `((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4`, and every active coarse
    link `ℓ ∈ regActiveCoarseLinks Nc Λ` has `stapledPathDeficit ≤ 64` times that bound. -/
theorem curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Vc : Link4D Nc → G)
    (hVc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Vc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    {r_Y T_c : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20) (hTc0 : 0 ≤ T_c)
    (hY : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 4 Λ → ‖Y ℓ‖ ≤ r_Y)
    (hVc_plaq : ∀ P : Plaquette4D Nc, P.1 ∈ regCollarBlocks Nc 2 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
    let U_sm := curvedTrilinearSmoothField4D L hNf g_c Y
    (∀ p ∈ regCollarPlaquettes hNf Λ,
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) ≤ δ_sm) ∧
    (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) ≤ 64 * δ_sm) := by
  intro δ_sm U_sm
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  let A := extendTreeZero (trilinearNonTreeChartLift L hNf Y)
  let U_0 := extendTreeOne (curvedTrilinearNonTree4D L hNf Y)
  have hU0_c : ∀ e : Link4D Nf,
      carrierOnto L (U_0 e) =
        expEucl (carrierRange L) (isClosed_carrierRange L) (A e) := fun e ↦ by
    dsimp only [U_0, A]
    rw [extendTreeOne_curvedTrilinearNonTree4D_eq L hNf Y e, (liftFromCarrier_laws L).2]
  have hA_loc : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      ‖A e‖ ≤ 5 * r_Y := fun e he ↦ by
    have h92 := (trilinearNonTreeChartLift_corner_and_local_norm_le L hNf Y).2 Λ 2 hr0 hY e he
    linarith
  have hplaq_1col : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) ≤ δ_sm := fun p hp1 ↦ by
    have hg_inv : pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) =
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_0 p) := by
      dsimp only [U_sm]
      unfold curvedTrilinearSmoothField4D
      rw [pairDeficit_one_left, pairDeficit_one_left,
        charPlaq_plaquetteHolonomy4D_gaugeTransform]
    rw [hg_inv]
    have hx2 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
      regCollarBlocks_mono Λ (by norm_num) hp1
    have hsh2 : ∀ ρ : Fin 4,
        fineBlock4D hNf (shiftSite4D p.1 ρ) ∈ regCollarBlocks Nc 2 Λ := fun ρ ↦ by
      rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 ρ with h | h
      · rw [h]; exact hx2
      · rw [h]; exact mem_regCollarBlocks_of_shift Λ (by norm_num) hp1 ρ
    have hrA0 : 0 ≤ 5 * r_Y := by positivity
    have hrA4 : 5 * r_Y ≤ 1 / 4 := by linarith
    obtain ⟨hLp_norm, hrem⟩ := expChartField_plaq_frob_decomp L A U_0 hU0_c p hrA0 hrA4
      ⟨hA_loc _ hx2, hA_loc _ (hsh2 _), hA_loc _ (hsh2 _), hA_loc _ hx2⟩
    set M_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (((carrierOnto L (plaquetteHolonomy4D U_0 p)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    set L_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (chartToLie (carrierRange L) (isClosed_carrierRange L) (linPlaqCurl A p)).1
    have hdef := pairDeficit_one_eq_half_frobNorm_sq L (plaquetteHolonomy4D U_0 p)
    change pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_0 p) =
      (1 / 2 : ℝ) * frobNorm (M_p - 1) ^ 2 at hdef
    have hid : M_p - 1 = L_p + (M_p - 1 - L_p) := by abel
    have htri : frobNorm (M_p - 1) ≤ ‖linPlaqCurl A p‖ + 1025 * r_Y ^ 2 := by
      rw [hid, ← hLp_norm]
      have h1 := frobNorm_add_le L_p (M_p - 1 - L_p)
      have h1025 : 41 * (5 * r_Y) ^ 2 = 1025 * r_Y ^ 2 := by ring
      linarith
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    have hw := weighted_sq_add_le (a := ‖linPlaqCurl A p‖) (b := 1025 * r_Y ^ 2) hθ hθτ
    -- Now bound `(1 / 2) * ‖linPlaqCurl A p‖ ^ 2` by `(1 / 16)` of the 2-collar coarse curl!
    obtain ⟨_, _, hcurl_eq, _⟩ :=
      projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf (trilinearHalfLinkLift4D hNf Y)
    have hA_curl : linPlaqCurl A p = linPlaqCurl (trilinearHalfLinkLift4D hNf Y) p :=
      congrFun hcurl_eq p
    let q := (blockSiteEquiv hNf).symm p.1
    have hp_eq : p = (blockSite4D (Nf := Nf) q.1 q.2, p.2) :=
      Prod.ext ((blockSiteEquiv hNf).apply_symm_apply p.1).symm rfl
    have hq1_mem : q.1 ∈ regCollarBlocks Nc 1 Λ := hp1
    have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    have hcurl_bound : (1 / 2 : ℝ) * ‖linPlaqCurl A p‖ ^ 2 ≤
        ((1 + θ) / 16) * T_c + (841 / 16 : ℝ) * (1 + τ) * r_Y ^ 4 := by
      rw [hA_curl, hp_eq,
        trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y q.1 q.2 p.2,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_pow]
      unfold transversePlaqAvg4D
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16), mul_pow]
      -- Each of the 16 coarse plaquettes `P_ζ` is based in `regCollarBlocks Nc 2 Λ`:
      have hterm : ∀ ζ : Fin 4 → Bool,
          ‖linPlaqCurl Y
            (shiftSiteByMask q.1
              (maskAnd4D (Function.update (Function.update q.2 p.2.1.1 false) p.2.1.2 false)
                ζ), p.2)‖ ≤
          Real.sqrt (2 * ((1 + θ) * T_c + 841 * (1 + τ) * r_Y ^ 4)) := fun ζ ↦ by
        set z_ζ := shiftSiteByMask q.1
          (maskAnd4D (Function.update (Function.update q.2 p.2.1.1 false) p.2.1.2 false) ζ)
        have hz2 : z_ζ ∈ regCollarBlocks Nc 2 Λ :=
          mem_regCollarBlocks_of_shiftSiteByMask Λ le_rfl hq1_mem _
        have hz4 : z_ζ ∈ regCollarBlocks Nc 4 Λ := regCollarBlocks_mono Λ (by norm_num) hz2
        have hsh4 : ∀ ρ : Fin 4, shiftSite4D z_ζ ρ ∈ regCollarBlocks Nc 4 Λ := fun ρ ↦
          mem_regCollarBlocks_of_shift Λ (by norm_num) hz2 ρ
        have hc_def := curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit L g_c Y Vc hVc
          (z_ζ, p.2) hr0 (by linarith)
          ⟨hY _ hz4, hY _ (hsh4 _), hY _ (hsh4 _), hY _ hz4⟩ hθ hθτ
        have hP_le := hVc_plaq (z_ζ, p.2) hz2
        have hsq_le : ‖linPlaqCurl Y (z_ζ, p.2)‖ ^ 2 ≤
            2 * ((1 + θ) * T_c + 841 * (1 + τ) * r_Y ^ 4) := by
          nlinarith
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq_le
      set R_bnd := Real.sqrt (2 * ((1 + θ) * T_c + 841 * (1 + τ) * r_Y ^ 4))
      have hsum_norm : ‖∑ ζ : Fin 4 → Bool,
          linPlaqCurl Y
            (shiftSiteByMask q.1
              (maskAnd4D (Function.update (Function.update q.2 p.2.1.1 false) p.2.1.2 false)
                ζ), p.2)‖ ≤ 16 * R_bnd := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ ζ : Fin 4 → Bool,
              ‖linPlaqCurl Y
                (shiftSiteByMask q.1
                  (maskAnd4D (Function.update (Function.update q.2 p.2.1.1 false) p.2.1.2 false)
                    ζ), p.2)‖
            ≤ ∑ _ζ : Fin 4 → Bool, R_bnd := Finset.sum_le_sum fun ζ _ ↦ hterm ζ
          _ = 16 * R_bnd := by
              rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
              norm_num
      have hsum_sq := pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
      have hRbnd_sq : R_bnd ^ 2 = 2 * ((1 + θ) * T_c + 841 * (1 + τ) * r_Y ^ 4) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    rw [hdef]
    dsimp only [δ_sm]
    have hprod_ge : 1 + τ ≤ (1 + θ) * (1 + τ) := by
      have hexp_p : (1 + θ) * (1 + τ) = 1 + θ + τ + θ * τ := by ring
      rw [hexp_p, hθτ]
      linarith
    have hr4_nn : 0 ≤ r_Y ^ 4 := by positivity
    have hrem_num : ((1 + τ) / 2 : ℝ) * (1025 * r_Y ^ 2) ^ 2 +
        (1 + θ) * ((841 / 16 : ℝ) * (1 + τ) * r_Y ^ 4) ≤
        527000 * (1 + θ) * (1 + τ) * r_Y ^ 4 := by
      have h1 : ((1 + τ) / 2 : ℝ) * (1025 * r_Y ^ 2) ^ 2 =
          (1050625 / 2 : ℝ) * (1 + τ) * r_Y ^ 4 := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1050625 / 2)) hr4_nn
      have hnn_p : 0 ≤ (1 + θ) * (1 + τ) * r_Y ^ 4 := by positivity
      have hsum_r : (1050625 / 2 : ℝ) * ((1 + θ) * (1 + τ)) * r_Y ^ 4 +
          (1 + θ) * ((841 / 16 : ℝ) * (1 + τ) * r_Y ^ 4) =
          (8405841 / 16 : ℝ) * ((1 + θ) * (1 + τ) * r_Y ^ 4) := by ring
      have hrhs_r : 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4 =
          527000 * ((1 + θ) * (1 + τ) * r_Y ^ 4) := by ring
      linarith
    nlinarith
  refine ⟨fun p hp ↦ hplaq_1col p (Finset.mem_filter.mp hp).2, fun ℓ hℓ ↦ ?_⟩
  have hℓ1 : ℓ.1 ∈ regCollarBlocks Nc 1 Λ := (regActive_endpoints_mem_collar Λ hℓ).1
  have hδ_nn : 0 ≤ δ_sm := by
    dsimp only [δ_sm]
    positivity
  have hcell : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_sm q) ≤ δ_sm :=
    fun q hq ↦ by
      rw [← pairDeficit_one_left]
      exact hplaq_1col q (by rw [fineBlock4D_of_mem_cellPlaqFinset hNf hq]; exact hℓ1)
  have hcor := stapledPathDeficit_corner_le L.carrier.rep hNf hδ_nn ℓ hcell
  have hce := (curvedTrilinearSmoothField4D_tree_and_corner_exact L hNf g_c Y).2.2.2 ℓ.1 ℓ.2
  have hstap_eq : stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) =
      stapledPathDeficit L.carrier.rep U_sm ℓ (longTwoStep U_sm (dblSite4D ℓ.1) ℓ.2) := by
    rw [hce]
    unfold stapledPathDeficit
    congr 2
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    change L.carrier.wilsonPlaq ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ) =
      L.carrier.wilsonPlaq ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ *
        gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ)
    rw [wilsonPlaq_eq_matrixPlaq, wilsonPlaq_eq_matrixPlaq, map_mul, map_mul, hVc ℓ]
  rw [hstap_eq]
  exact hcor

/-- **`CTSP2` (`curvedTrilinearSmoothField4D_global_wilsonEnergy_le`).**
    Global summed curved fine Wilson energy transfer across `Nf = 2 * Nc`: for `0 ≤ r_Y ≤ 1 / 20`
    and `∀ ℓ, ‖Y ℓ‖ ≤ r_Y`, the summed fine plaquette deficit of `curvedTrilinearSmoothField4D`
    is at most `(1 + θ) ^ 2` times the summed coarse plaquette deficit plus `O(r_Y ^ 4)` (no
    factor-`4` energy growth across rungs). -/
theorem curvedTrilinearSmoothField4D_global_wilsonEnergy_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Vc : Link4D Nc → G)
    (hVc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Vc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    {r_Y : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20)
    (hY : ∀ ℓ : Link4D Nc, ‖Y ℓ‖ ≤ r_Y)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    (∑ p : Plaquette4D Nf,
        pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c Y) p)) ≤
      (1 + θ) ^ 2 *
          (∑ P : Plaquette4D Nc, pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P)) +
        527000 * (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4 := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  let A := extendTreeZero (trilinearNonTreeChartLift L hNf Y)
  let U_0 := extendTreeOne (curvedTrilinearNonTree4D L hNf Y)
  have hU0_c : ∀ e : Link4D Nf,
      carrierOnto L (U_0 e) =
        expEucl (carrierRange L) (isClosed_carrierRange L) (A e) := fun e ↦ by
    dsimp only [U_0, A]
    rw [extendTreeOne_curvedTrilinearNonTree4D_eq L hNf Y e, (liftFromCarrier_laws L).2]
  have huniv_col : ∀ (r : ℕ) (z : Site4D Nc), z ∈ regCollarBlocks Nc r Finset.univ :=
    fun r z ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, z, Finset.mem_univ z, by
      simp [siteInfDist, torusCoordDist]⟩
  have hA_all : ∀ e : Link4D Nf, ‖A e‖ ≤ 5 * r_Y := fun e ↦ by
    have h92 := (trilinearNonTreeChartLift_corner_and_local_norm_le L hNf Y).2
      Finset.univ 0 hr0 (fun ℓ _ ↦ hY ℓ) e (huniv_col 0 _)
    linarith
  have hpt_f : ∀ p : Plaquette4D Nf,
      pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c Y) p) ≤
        ((1 + θ) / 2) * ‖linPlaqCurl A p‖ ^ 2 +
          (1050625 / 2 : ℝ) * (1 + τ) * r_Y ^ 4 := fun p ↦ by
    unfold curvedTrilinearSmoothField4D
    rw [pairDeficit_one_left, charPlaq_plaquetteHolonomy4D_gaugeTransform, ← pairDeficit_one_left]
    obtain ⟨hLp_norm, hrem⟩ := expChartField_plaq_frob_decomp L A U_0 hU0_c p
      (by positivity) (by linarith) ⟨hA_all _, hA_all _, hA_all _, hA_all _⟩
    set M_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (((carrierOnto L (plaquetteHolonomy4D U_0 p)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    set L_p : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      (chartToLie (carrierRange L) (isClosed_carrierRange L) (linPlaqCurl A p)).1
    have hdef := pairDeficit_one_eq_half_frobNorm_sq L (plaquetteHolonomy4D U_0 p)
    change pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_0 p) =
      (1 / 2 : ℝ) * frobNorm (M_p - 1) ^ 2 at hdef
    have hid : M_p - 1 = L_p + (M_p - 1 - L_p) := by abel
    have htri : frobNorm (M_p - 1) ≤ ‖linPlaqCurl A p‖ + 1025 * r_Y ^ 2 := by
      rw [hid, ← hLp_norm]
      have h1 := frobNorm_add_le L_p (M_p - 1 - L_p)
      linarith [show 41 * (5 * r_Y) ^ 2 = 1025 * r_Y ^ 2 by ring]
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    have hw := weighted_sq_add_le (a := ‖linPlaqCurl A p‖) (b := 1025 * r_Y ^ 2) hθ hθτ
    rw [hdef]
    nlinarith
  have hsum_f := Finset.sum_le_sum (s := (Finset.univ : Finset (Plaquette4D Nf)))
    fun p _ ↦ hpt_f p
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum_f
  obtain ⟨_, _, hcurl_eq, _⟩ :=
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf (trilinearHalfLinkLift4D hNf Y)
  have hcurl_sum : (∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) ≤
      ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
    dsimp only [A]
    unfold trilinearNonTreeChartLift
    rw [hcurl_eq]
    exact (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1
  have hpt_c : ∀ P : Plaquette4D Nc,
      (1 / 2 : ℝ) * ‖linPlaqCurl Y P‖ ^ 2 ≤
        (1 + θ) * pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) +
          841 * (1 + τ) * r_Y ^ 4 := fun P ↦
    curvedCoarseChartField4D_linPlaqCurl_sq_le_deficit L g_c Y Vc hVc P hr0 (by linarith)
      ⟨hY _, hY _, hY _, hY _⟩ hθ hθτ
  have hsum_c := Finset.sum_le_sum (s := (Finset.univ : Finset (Plaquette4D Nc)))
    fun P _ ↦ hpt_c P
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum_c
  have hcard_le : (Fintype.card (Plaquette4D Nc) : ℝ) ≤ (Fintype.card (Plaquette4D Nf) : ℝ) := by
    have hinj : Function.Injective
        (fun P : Plaquette4D Nc ↦ ((dblSite4D (Nf := Nf) P.1, P.2) : Plaquette4D Nf)) := by
      intro P₁ P₂ h
      have hs : dblSite4D (Nf := Nf) P₁.1 = dblSite4D (Nf := Nf) P₂.1 := (Prod.mk.inj h).1
      have hp : P₁.2 = P₂.2 := (Prod.mk.inj h).2
      have hs' : P₁.1 = P₂.1 := by
        rw [← fineBlock4D_blockSite4D hNf P₁.1 (fun _ ↦ false),
          ← fineBlock4D_blockSite4D hNf P₂.1 (fun _ ↦ false),
          blockSite4D_zeroParity, blockSite4D_zeroParity, hs]
      exact Prod.ext hs' hp
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ hinj)
  have hprod_ge : 1 + τ ≤ (1 + θ) * (1 + τ) := by
    have hexp_p : (1 + θ) * (1 + τ) = 1 + θ + τ + θ * τ := by ring
    rw [hexp_p, hθτ]
    linarith
  have hr4_nn : 0 ≤ r_Y ^ 4 := by positivity
  have hc_nn : (0 : ℝ) ≤ (Fintype.card (Plaquette4D Nf) : ℝ) := Nat.cast_nonneg _
  have hnum1 : (Fintype.card (Plaquette4D Nf) : ℝ) * ((1050625 / 2 : ℝ) * (1 + τ) * r_Y ^ 4) ≤
      (1050625 / 2 : ℝ) * (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1050625 / 2)) hc_nn) hr4_nn
    linarith
  have hnum2 : (1 + θ) * ((Fintype.card (Plaquette4D Nc) : ℝ) * (841 * (1 + τ) * r_Y ^ 4)) ≤
      841 * (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard_le (by positivity : (0 : ℝ) ≤ 841 * (1 + θ) * (1 + τ)))
      hr4_nn
    linarith
  have hmul_curl := mul_le_mul_of_nonneg_left hcurl_sum (by positivity : (0 : ℝ) ≤ (1 + θ) / 2)
  have hmul_c := mul_le_mul_of_nonneg_left hsum_c (by positivity : (0 : ℝ) ≤ 1 + θ)
  have hnn_glob : 0 ≤ (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4 := by
    positivity
  have hf_r : (1050625 / 2 : ℝ) * (1 + τ) * ((Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4) =
      (Fintype.card (Plaquette4D Nf) : ℝ) * ((1050625 / 2 : ℝ) * (1 + τ) * r_Y ^ 4) := by ring
  have hc_r : (1 + θ) *
      ((1 + θ) * ∑ i : Plaquette4D Nc, pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc i) +
        841 * (1 + τ) * ((Fintype.card (Plaquette4D Nc) : ℝ) * r_Y ^ 4)) =
      (1 + θ) ^ 2 *
          (∑ i : Plaquette4D Nc, pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc i)) +
        (1 + θ) * ((Fintype.card (Plaquette4D Nc) : ℝ) * (841 * (1 + τ) * r_Y ^ 4)) := by ring
  have hmid_r : (1 + θ) * ((1 / 2 : ℝ) * ∑ i : Plaquette4D Nc, ‖linPlaqCurl Y i‖ ^ 2) =
      ((1 + θ) / 2) * ∑ i : Plaquette4D Nc, ‖linPlaqCurl Y i‖ ^ 2 := by ring
  linarith

/-- Tree-gauge non-tree values of the smooth trilinear reference configuration on `Λ`:
    `curvedTrilinearSmoothField4D L hNf g_c Y` on `Λ` and `treeGaugeFixedNonTree hNf U` outside
    `Λ`. -/
def smoothTreeGaugeValues
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (U : Link4D Nf → G) : NonTreeLink4D Nc Nf → G :=
  patchNonTree hNf Λ
    (fun x ↦ curvedTrilinearSmoothField4D L hNf g_c Y x.1.1)
    (regOutProj hNf Λ U)

/-- Smooth trilinear reference patch on `regNonTreeLinkSet hNf Λ`: carries
    `curvedTrilinearSmoothField4D L hNf g_c Y` back from the intra-block tree gauge of `U`. -/
def smoothTrilinearRefPatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (U : Link4D Nf → G) : Subtype (regNonTreeLinkSet hNf Λ) → G :=
  (regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U)).symm
    (fun x ↦ curvedTrilinearSmoothField4D L hNf g_c Y x.1.1)

/-- **`CTSP2` (`regionalCost_smoothTrilinearRefPatch_le`).**
    Regional cost of `smoothTrilinearRefPatch` glued to a `2`-collar where `U` in its tree gauge is
    within pair deficit `ε'` of `curvedTrilinearSmoothField4D L hNf g_c Y`: the coarse plaquette
    deficit `T_c` enters with the `(1 / 16)` smooth-subdivision contraction factor
    `δ_sm = ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4`. -/
theorem regionalCost_smoothTrilinearRefPatch_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ θ₀ τ₀ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) (hθ₀ : 0 < θ₀) (hθ₀τ₀ : θ₀ * τ₀ = 1)
    {r_Y T_c ε' : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20) (hTc0 : 0 ≤ T_c) (hε' : 0 ≤ ε')
    (Λ : Finset (Site4D Nc))
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hVc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Vc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    (hY : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 4 Λ → ‖Y ℓ‖ ≤ r_Y)
    (hVc_plaq : ∀ P : Plaquette4D Nc, P.1 ∈ regCollarBlocks Nc 2 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (curvedTrilinearSmoothField4D L hNf g_c Y w.1)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
    regionalCost L.carrier.rep hNf a β Λ Vc
        (patchLinks (regNonTreeLinkSet hNf Λ) (smoothTrilinearRefPatch L hNf Λ g_c Y U) U) ≤
      (1 + θ₀) * ((β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
          64 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * δ_sm) +
        (1 + τ₀) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε') := by
  intro δ_sm
  let U_sm := curvedTrilinearSmoothField4D L hNf g_c Y
  have htg_patch : gaugeTransform4D
        (intraBlockTreeGauge hNf
          (patchLinks (regNonTreeLinkSet hNf Λ) (smoothTrilinearRefPatch L hNf Λ g_c Y U) U))
        (patchLinks (regNonTreeLinkSet hNf Λ) (smoothTrilinearRefPatch L hNf Λ g_c Y U) U) =
      extendTreeOne (smoothTreeGaugeValues L hNf Λ g_c Y U) := by
    rw [(treeGaugeFixedNonTree_props G hNf).2.2.2,
      (treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ
        (smoothTrilinearRefPatch L hNf Λ g_c Y U) U).2]
    unfold smoothTrilinearRefPatch smoothTreeGaugeValues
    rw [MeasurableEquiv.apply_symm_apply]
  have hgX : coarseGaugeOf (Nc := Nc) (intraBlockTreeGauge hNf
      (patchLinks (regNonTreeLinkSet hNf Λ) (smoothTrilinearRefPatch L hNf Λ g_c Y U) U)) = 1 :=
    coarseGaugeOf_intraBlockTreeGauge hNf _
  have hcost1 : regionalCost L.carrier.rep hNf a β Λ Vc
        (patchLinks (regNonTreeLinkSet hNf Λ) (smoothTrilinearRefPatch L hNf Λ g_c Y U) U) =
      regionalCost L.carrier.rep hNf a β Λ Vc
        (collarGlue hNf Λ (extendTreeOne (smoothTreeGaugeValues L hNf Λ g_c Y U)) U_sm) := by
    rw [← regionalCost_gaugeTransform L.carrier.rep hNf a β Λ Vc hgX, htg_patch]
    exact regionalCost_congr_collar L.carrier.rep hNf a β Λ Vc fun e he ↦
      (collarGlue_of_mem hNf Λ _ _ he).symm
  obtain ⟨htree_sm, _, _, _⟩ := curvedTrilinearSmoothField4D_tree_and_corner_exact L hNf g_c Y
  have hlink : ∀ e : Link4D Nf,
      pairDeficit L.carrier.rep (U_sm e)
        (collarGlue hNf Λ (extendTreeOne (smoothTreeGaugeValues L hNf Λ g_c Y U)) U_sm e) ≤
        ε' := fun e ↦ by
    by_cases hc : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ
    · rw [collarGlue_of_mem hNf Λ _ _ hc]
      by_cases ht : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [extendTreeOne_nonTree (smoothTreeGaugeValues L hNf Λ g_c Y U) ⟨e, ht⟩]
        by_cases hΛ : fineBlock4D hNf e.1 ∈ Λ
        · have hm : smoothTreeGaugeValues L hNf Λ g_c Y U ⟨e, ht⟩ = U_sm e :=
            patchNonTree_apply_mem hNf Λ _ _ hΛ
          rw [hm, pairDeficit_self]
          exact hε'
        · have hnm : smoothTreeGaugeValues L hNf Λ g_c Y U ⟨e, ht⟩ =
              treeGaugeFixedNonTree hNf U ⟨e, ht⟩ :=
            patchNonTree_apply_notMem hNf Λ _ _ hΛ
          rw [hnm]
          exact hflat ⟨e, ht⟩ hc hΛ
      · have ht' : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := Decidable.of_not_not ht
        dsimp only [U_sm]
        rw [htree_sm e ht', extendTreeOne_tree _ ht, pairDeficit_self]
        exact hε'
    · unfold collarGlue
      simp only [hc, ↓reduceIte, pairDeficit_self]
      exact hε'
  have hcost2 := regionalCost_le_of_linkwise L.carrier.rep hNf ha hβ hθ₀ hθ₀τ₀ hε' Λ Vc hlink
  obtain ⟨hp_sm, hs_sm⟩ := curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le
    L hNf Λ g_c Y Vc hVc hr0 hr20 hTc0 hY hVc_plaq hθ hθτ
  have hcost_sm : regionalCost L.carrier.rep hNf a β Λ Vc U_sm ≤
      (β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
        64 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * δ_sm := by
    unfold regionalCost
    have hP : ∑ p ∈ regCollarPlaquettes hNf Λ,
          ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_sm p)) ≤
        ((regCollarPlaquettes hNf Λ).card : ℝ) * δ_sm := by
      calc ∑ p ∈ regCollarPlaquettes hNf Λ,
            ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_sm p))
          ≤ ∑ _p ∈ regCollarPlaquettes hNf Λ, δ_sm :=
            Finset.sum_le_sum fun p hp ↦ by
              rw [← pairDeficit_one_left]
              exact hp_sm p hp
        _ = ((regCollarPlaquettes hNf Λ).card : ℝ) * δ_sm := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hA : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) ≤
        ((regActiveCoarseLinks Nc Λ).card : ℝ) * (64 * δ_sm) := by
      calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ)
          ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ, (64 * δ_sm) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hs_sm ℓ hℓ
        _ = ((regActiveCoarseLinks Nc Λ).card : ℝ) * (64 * δ_sm) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hm1 := mul_le_mul_of_nonneg_left hP hβ
    have hm2 := mul_le_mul_of_nonneg_left hA ha
    linarith
  have hm_sm := mul_le_mul_of_nonneg_left hcost_sm (by linarith : (0 : ℝ) ≤ 1 + θ₀)
  rw [hcost1]
  linarith

/-- **`CTSP2` (`simple_badCellSet_stepSetCondExpect_le_of_smoothPatch`).**
    Peierls bound for a bad-cell set `B ⊆ Λ` evaluated at `smoothTrilinearRefPatch`: combines
    Root 923 `simple_badCellSet_stepSetCondExpect_le` with
    `regionalCost_smoothTrilinearRefPatch_le`. -/
theorem simple_badCellSet_stepSetCondExpect_le_of_smoothPatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {r_Y T_c ε' : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20) (hTc0 : 0 ≤ T_c) (hε' : 0 ≤ ε')
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hVc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Vc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    (hY : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 4 Λ → ‖Y ℓ‖ ≤ r_Y)
    (hVc_plaq : ∀ P : Plaquette4D Nc, P.1 ∈ regCollarBlocks Nc 2 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (curvedTrilinearSmoothField4D L hNf g_c Y w.1)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
    let K_reg := 16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
      112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ B, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + θ) * ((1 + θ) * ((β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              64 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * δ_sm) +
            (1 + τ) * (K_reg * ε')) +
          (1 + τ) * (K_reg * ε) -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
          Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by
  intro δ_sm K_reg
  have hpeierls := simple_badCellSet_stepSetCondExpect_le L hNf ha hβ Λ B hB hδf hgap hM hMε
    hθ hθτ Vc U (smoothTrilinearRefPatch L hNf Λ g_c Y U)
  have hrc := regionalCost_smoothTrilinearRefPatch_le L hNf ha hβ hθ hθτ hθ hθτ
    hr0 hr20 hTc0 hε' Λ g_c Y Vc U hVc hY hVc_plaq hflat
  refine hpeierls.trans ?_
  gcongr

/-! ## Section 3 (CTSP3): Pointwise Two-Sided Ratio Carry on Class Towers and
    Concentric Stride-Annulus Shell Groups -/

/-- **`CTSP3` (`pointwiseCarry_of_twoSidedRatio_on_class`).**
    Pointwise two-sided ratio carry on any `ClassCondExpectTower Ω`: whenever `0 ≤ g ≤ B_g` and
    `0 ≤ χ ≤ 1` satisfy `1 / 2 ≤ T.globalE χ` and the two-sided conditional ratio at level `m ≤ M`,
    `T.E M g ω₀ ≤ 2 * Real.exp (2 * δ) * T.globalE g + B_g * T.E M (fun ω ↦ 1 - χ ω) ω₀`
    holds **pointwise at every configuration `ω₀ : Ω`**. -/
theorem pointwiseCarry_of_twoSidedRatio_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    {m M : ℕ} (hmM : m ≤ M) {g χ : Ω → ℝ} {B_g μ_g δ : ℝ}
    (hga : T.Adm g) (hχa : T.Adm χ)
    (_hB : 0 ≤ B_g) (hμ : 0 ≤ μ_g) (hδ : 0 ≤ δ)
    (hg : ∀ ω, 0 ≤ g ω ∧ g ω ≤ B_g) (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1)
    (hχ_half : (1 / 2 : ℝ) ≤ T.globalE χ)
    (hlo : ∀ ω₀, Real.exp (-δ) * μ_g * T.E m χ ω₀ ≤ T.E m (fun ω ↦ g ω * χ ω) ω₀)
    (hhi : ∀ ω₀, T.E m (fun ω ↦ g ω * χ ω) ω₀ ≤ Real.exp δ * μ_g * T.E m χ ω₀)
    (ω₀ : Ω) :
    T.E M g ω₀ ≤
      2 * Real.exp (2 * δ) * T.globalE g + B_g * T.E M (fun ω ↦ 1 - χ ω) ω₀ := by
  have hμ_le : μ_g ≤ 2 * Real.exp δ * T.globalE g :=
    (multiplicativeRoughStep_split_bound_on_class T m hga hχa hμ hδ
      (fun ω ↦ (hg ω).1) hχ hχ_half hlo hhi).1
  have hgχ_a : T.Adm (fun ω ↦ g ω * χ ω) := T.adm_mul hga hχa
  have h1χ_a : T.Adm (fun ω ↦ 1 - χ ω) := T.adm_sub (T.adm_const 1) hχa
  have hg1χ_a : T.Adm (fun ω ↦ g ω * (1 - χ ω)) := T.adm_mul hga h1χ_a
  have hsplit : g = fun ω ↦ g ω * χ ω + g ω * (1 - χ ω) := by
    funext ω
    ring
  have hE_split : T.E M g ω₀ =
      T.E M (fun ω ↦ g ω * χ ω) ω₀ + T.E M (fun ω ↦ g ω * (1 - χ ω)) ω₀ := by
    conv_lhs => rw [hsplit]
    exact T.E_add M hgχ_a hg1χ_a ω₀
  have hEmχ_a : T.Adm (T.E m χ) := T.adm_E m hχa
  have hclean_le : T.E M (fun ω ↦ g ω * χ ω) ω₀ ≤ 2 * Real.exp (2 * δ) * T.globalE g := by
    rw [← T.E_tower hmM hgχ_a ω₀]
    have hm1 : T.E M (T.E m (fun ω ↦ g ω * χ ω)) ω₀ ≤
        T.E M (fun ω ↦ (Real.exp δ * μ_g) * T.E m χ ω) ω₀ :=
      T.E_mono M (T.adm_E m hgχ_a) (T.adm_smul (Real.exp δ * μ_g) hEmχ_a) hhi ω₀
    rw [T.E_smul M (Real.exp δ * μ_g) hEmχ_a ω₀, T.E_tower hmM hχa ω₀] at hm1
    have hEχ_le1 : T.E M χ ω₀ ≤ 1 := by
      have hm2 := T.E_mono M hχa (T.adm_const 1) (fun ω ↦ (hχ ω).2) ω₀
      rwa [T.E_const M 1 ω₀] at hm2
    have hEχ_nn : 0 ≤ T.E M χ ω₀ := by
      have hm0 := T.E_mono M (T.adm_const 0) hχa (fun ω ↦ (hχ ω).1) ω₀
      rwa [T.E_const M 0 ω₀] at hm0
    have h1' : (Real.exp δ * μ_g) * T.E M χ ω₀ ≤ Real.exp δ * μ_g := by
      have hc_nn : 0 ≤ Real.exp δ * μ_g := by positivity
      nlinarith
    have h2' : Real.exp δ * μ_g ≤ 2 * Real.exp (2 * δ) * T.globalE g := by
      have hm := mul_le_mul_of_nonneg_left hμ_le (Real.exp_pos δ).le
      have hexp2 : Real.exp δ * (2 * Real.exp δ * T.globalE g) =
          2 * Real.exp (2 * δ) * T.globalE g := by
        have he : Real.exp δ * Real.exp δ = Real.exp (2 * δ) := by
          rw [← Real.exp_add, two_mul]
        calc Real.exp δ * (2 * Real.exp δ * T.globalE g)
            = 2 * (Real.exp δ * Real.exp δ) * T.globalE g := by ring
          _ = 2 * Real.exp (2 * δ) * T.globalE g := by rw [he]
      linarith
    linarith
  have hrough_le : T.E M (fun ω ↦ g ω * (1 - χ ω)) ω₀ ≤
      B_g * T.E M (fun ω ↦ 1 - χ ω) ω₀ := by
    have hm1 : T.E M (fun ω ↦ g ω * (1 - χ ω)) ω₀ ≤
        T.E M (fun ω ↦ B_g * (1 - χ ω)) ω₀ :=
      T.E_mono M hg1χ_a (T.adm_smul B_g h1χ_a)
        (fun ω ↦ mul_le_mul_of_nonneg_right (hg ω).2 (by linarith [(hχ ω).2])) ω₀
    rwa [T.E_smul M B_g h1χ_a ω₀] at hm1
  linarith

/-- **`CTSP3` (`strideAnnulusGroup_pointwiseCarry_stepSetCondExpect_le`).**
    Specializes `pointwiseCarry_of_twoSidedRatio_on_class` to `strideAnnulusGroupCutoff4D` on
    `stepSetClassTower` over `nestedBallAnnulusLinkSlice4D` (`k + 2 ≤ M`) and any superset slice
    `S_top` (including `fun _ ↦ True`, the full one-rung conditional mean), carrying
    `stepSetCondExpect ... S_top F Vc U_ref` pointwise to every exterior configuration `U`. -/
theorem strideAnnulusGroup_pointwiseCarry_stepSetCondExpect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1)) {k M : ℕ}
        (_hkM : k + 2 ≤ M)
        {a_ker β r_sf r_plaq r_align BF : ℝ}
        (Vc : Link4D Nc → G)
        (F : (Link4D Nf → G) → ℝ)
        (S_top : Link4D Nf → Prop) [DecidablePred S_top]
        (_htop : ∀ (m : ℕ) (e : Link4D Nf),
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx m e → S_top e)
        (U_ref U : Link4D Nf → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ BF →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Measurable F →
        (∀ U' : Link4D Nf → G, 0 ≤ F U' ∧ F U' ≤ BF) →
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          F U₁ = F U₂) →
        (1 / 2 : ℝ) ≤
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S_top (strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align)
            Vc U_ref →
        let r_in := idx k * (n + 9)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let δ := 2 * (chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf)))
        let χ := strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (nestedBallAnnulusLinkSlice4D hNf z₀ n idx M) F Vc U ≤
          2 * Real.exp (2 * δ) *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S_top F Vc U_ref +
            BF * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (nestedBallAnnulusLinkSlice4D hNf z₀ n idx M) (fun U' ↦ 1 - χ U') Vc U := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, htwo⟩ := strideAnnulusGroup_stepSetCondExpect_two_sided L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc k M hkM a_ker β r_sf r_plaq r_align BF Vc F S_top _
    htop U_ref U ha_pos ha_max hβ hrsf hrplaq hralign hBF hrm hr_cap hcol_cap
    hF_m hF_b hF_loc hχ_half
    r_in D κ_mod ℓ_c lam δ χ
  have hF_abs : ∀ U' : Link4D Nf → G, |F U'| ≤ BF := fun U' ↦ by
    rw [abs_of_nonneg (hF_b U').1]
    exact (hF_b U').2
  obtain ⟨hχ_m, hχ_01, _, hδ_nn, μ, hμ_nn, hratio⟩ :=
    htwo hNf z₀ n h0 hinc k Vc F (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (k + 2))
      ha_pos ha_max hβ hrsf hrplaq hralign hrm hr_cap hcol_cap hF_m hF_abs
      (fun U' ↦ (hF_b U').1) hF_loc (fun _ he ↦ he)
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    (nestedBallAnnulusLinkSlice4D hNf z₀ n idx)
    (nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0 hinc) S_top htop U_ref
  have hFa : T.Adm F := ⟨hF_m, BF, hF_abs⟩
  have hχa : T.Adm χ := ⟨hχ_m, 1, fun U' ↦ by
    rw [abs_of_nonneg (hχ_01 U').1]
    exact (hχ_01 U').2⟩
  have hres := pointwiseCarry_of_twoSidedRatio_on_class T hkM hFa hχa hBF hμ_nn hδ_nn hF_b hχ_01
    hχ_half (fun U₀ ↦ (hratio U₀).1) (fun U₀ ↦ (hratio U₀).2) U
  simpa only [T, stepSetClassTower_E, stepSetClassTower_globalE] using hres

/-! ## Section 4 (CTSP4): Measurable Exterior Ladder Law and Zero-Holder Nested-Link-Set
    Conditional Exponential-Moment Composition -/

/-- **`CTSP4` (`iterTrajExpect_mul_trajCondExpect_eq_of_measurable`).**
    Extension of Root 893 `LLS2` (`iterTrajExpect_mul_trajCondExpect_eq`) from continuous `G_ext`
    to any bounded `Measurable` exterior weight `G_ext` reading only off `P`. -/
theorem iterTrajExpect_mul_trajCondExpect_eq_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G)
    {G_ext Ψ : (TrajLink4D Nc r → G) → ℝ} {B_G : ℝ}
    (hG_meas : Measurable G_ext) (hG_bnd : ∀ ω, |G_ext ω| ≤ B_G)
    (hΨ_cont : Continuous Ψ)
    (hG_ext : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → G_ext ω₁ = G_ext ω₂) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ G_ext ω * Ψ ω) =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω ↦ G_ext ω * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω) := by
  unfold iterTrajExpect
  congr 1
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TrajLink4D Nc r ↦ G) P
  let μ_in := trajSetHaar G Nc r P
  let μ_out : Measure ({q : TrajLink4D Nc r // ¬ P q} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in trajSetHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (trajHaar4D G Nc r) := by
    unfold trajHaar4D μ_in trajSetHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : TrajLink4D Nc r ↦ probHaar G) P).symm
  let liftOut : ({q : TrajLink4D Nc r // ¬ P q} → G) → (TrajLink4D Nc r → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G)
      (w_out : {q : TrajLink4D Nc r // ¬ P q} → G),
      me.symm (u_in, w_out) = patchTraj P u_in (liftOut w_out) := by
    intro u_in w_out
    funext q
    by_cases hq : P q <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchTraj, liftOut, hq]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : P q
    · have h1 : (fun p : (Subtype P → G) × ({q' // ¬ P q'} → G) ↦ me.symm p q) =
          fun p ↦ p.1 ⟨q, hq⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h1]
      exact (continuous_apply (⟨q, hq⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({q' // ¬ P q'} → G) ↦ me.symm p q) =
          fun p ↦ p.2 ⟨q, hq⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h2]
      exact (continuous_apply (⟨q, hq⟩ : {q' // ¬ P q'})).comp continuous_snd
  have hB_cont := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  have hcond_cont := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ_cont).2
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hBG_nn : 0 ≤ B_G := (abs_nonneg _).trans (hG_bnd (fun _ ↦ 1))
  have hint_prod : ∀ {H_f : (TrajLink4D Nc r → G) → ℝ}, Continuous H_f →
      Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) *
        (G_ext (me.symm p) * H_f (me.symm p))) (μ_in.prod μ_out) := fun {H_f} hH_c ↦ by
    have hBH_c : Continuous (fun ω ↦ |iterTrajBoltzmann G s aSeq β₀ Nc r V ω * H_f ω|) :=
      (hB_cont.mul hH_c).abs
    have hne : (Set.univ : Set (TrajLink4D Nc r → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
    obtain ⟨ω_m, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hBH_c.continuousOn
    set M_H := |iterTrajBoltzmann G s aSeq β₀ Nc r V ω_m * H_f ω_m|
    have hmeas_p : Measurable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) *
        (G_ext (me.symm p) * H_f (me.symm p))) :=
      (hB_cont.comp hsymm_cont).measurable.mul
        ((hG_meas.comp me.symm.measurable).mul (hH_c.comp hsymm_cont).measurable)
    refine Integrable.of_bound hmeas_p.aestronglyMeasurable (B_G * M_H)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have heq : |iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) *
        (G_ext (me.symm p) * H_f (me.symm p))| =
        |G_ext (me.symm p)| *
          |iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) * H_f (me.symm p)| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul (hG_bnd (me.symm p)) (hmax (Set.mem_univ (me.symm p)))
      (abs_nonneg _) hBG_nn
  have hint_L := hint_prod hΨ_cont
  have hint_R := hint_prod hcond_cont
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hoff : ∀ (u_in : Subtype P → G) (q : TrajLink4D Nc r), ¬ P q →
      me.symm (u_in, w_out) q = liftOut w_out q := by
    intro u_in q hq
    rw [hme_patch]
    exact patchTraj_of_neg P u_in (liftOut w_out) hq
  have hG_indep : ∀ u_in : Subtype P → G,
      G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ (hoff u_in)
  have hC_indep : ∀ u_in : Subtype P → G,
      trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out)) =
        trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out) :=
    fun u_in ↦ trajCondExpect_congr_off G s aSeq β₀ Nc r P Ψ V (hoff u_in)
  have hlhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) *
          Ψ (patchTraj P u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) =
        G_ext (liftOut w_out) *
          (iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) *
            Ψ (patchTraj P u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]
      ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) * trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out)) *
        trajCondPartition G s aSeq β₀ Nc r P V (liftOut w_out) := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) * trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out)) *
          iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) :=
      fun u_in ↦ by
        rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]
        ring
    simp_rw [hpt, integral_const_mul]
    rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (trajCondPartition_pos G hs aSeq β₀ Nc r P V (liftOut w_out)).ne'
  unfold trajCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-- **`CTSP4` (`trajCondExpect_enlargingChain_telescope`).**
    Exact telescoping of `trajCondExpect` along any family `Q : ℕ → TrajLink4D Nc r → Prop` across
    `J` steps, with `d j := trajCondExpect (Q j) F V - trajCondExpect (Q (j + 1)) F V`
    reading only off `Q j` when `Q j ⊆ Q (j + 1)` and having zero conditional mean under
    `trajCondExpect (Q (j + 1))`. -/
theorem trajCondExpect_enlargingChain_telescope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (hQ : ∀ (j : ℕ) (q : TrajLink4D Nc r), Q j q → Q (j + 1) q)
    (V : Link4D Nc → G) {F : (TrajLink4D Nc r → G) → ℝ} (hF : Continuous F) :
    let d : ℕ → (TrajLink4D Nc r → G) → ℝ := fun j ω ↦
      trajCondExpect G s aSeq β₀ Nc r (Q j) F V ω -
        trajCondExpect G s aSeq β₀ Nc r (Q (j + 1)) F V ω
    (∀ (J : ℕ) (ω : TrajLink4D Nc r → G),
      trajCondExpect G s aSeq β₀ Nc r (Q 0) F V ω -
          trajCondExpect G s aSeq β₀ Nc r (Q J) F V ω =
        ∑ j ∈ Finset.range J, d j ω) ∧
    (∀ (j : ℕ), Continuous (d j)) ∧
    (∀ (j : ℕ) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) → d j ω₁ = d j ω₂) ∧
    (∀ (j : ℕ) (ω : TrajLink4D Nc r → G),
      trajCondExpect G s aSeq β₀ Nc r (Q (j + 1)) (d j) V ω = 0) := by
  intro d
  refine ⟨fun J ω ↦ ?_, fun j ↦ ?_, fun j ω₁ ω₂ hoff ↦ ?_, fun j ω ↦ ?_⟩
  · induction J with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        dsimp only [d]
        ring
  · exact ((continuous_trajCondExpect G hs aSeq β₀ Nc r (Q j) V hF).2).sub
      (continuous_trajCondExpect G hs aSeq β₀ Nc r (Q (j + 1)) V hF).2
  · have hoff_next : ∀ q : TrajLink4D Nc r, ¬ Q (j + 1) q → ω₁ q = ω₂ q :=
      fun q hnq ↦ hoff q fun hqj ↦ hnq (hQ j q hqj)
    dsimp only [d]
    rw [trajCondExpect_congr_off G s aSeq β₀ Nc r (Q j) F V hoff,
      trajCondExpect_congr_off G s aSeq β₀ Nc r (Q (j + 1)) F V hoff_next]
  · have hc_j := (continuous_trajCondExpect G hs aSeq β₀ Nc r (Q j) V hF).2
    have hc_j1 := (continuous_trajCondExpect G hs aSeq β₀ Nc r (Q (j + 1)) V hF).2
    have hlin : trajCondExpect G s aSeq β₀ Nc r (Q (j + 1)) (d j) V ω =
        trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
            (trajCondExpect G s aSeq β₀ Nc r (Q j) F V) V ω -
          trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
            (trajCondExpect G s aSeq β₀ Nc r (Q (j + 1)) F V) V ω := by
      have : IsProbabilityMeasure (trajSetHaar G Nc r (Q (j + 1))) := by
        unfold trajSetHaar; infer_instance
      let f₁ := trajCondExpect G s aSeq β₀ Nc r (Q j) F V
      let f₂ := trajCondExpect G s aSeq β₀ Nc r (Q (j + 1)) F V
      change (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
            (f₁ (patchTraj (Q (j + 1)) u_in ω) - f₂ (patchTraj (Q (j + 1)) u_in ω))
              ∂(trajSetHaar G Nc r (Q (j + 1)))) /
            trajCondPartition G s aSeq β₀ Nc r (Q (j + 1)) V ω =
        (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
            f₁ (patchTraj (Q (j + 1)) u_in ω) ∂(trajSetHaar G Nc r (Q (j + 1)))) /
          trajCondPartition G s aSeq β₀ Nc r (Q (j + 1)) V ω -
        (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
            f₂ (patchTraj (Q (j + 1)) u_in ω) ∂(trajSetHaar G Nc r (Q (j + 1)))) /
          trajCondPartition G s aSeq β₀ Nc r (Q (j + 1)) V ω
      have hB_c := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
      have hp_c : Continuous (fun u_in : Subtype (Q (j + 1)) → G ↦ patchTraj (Q (j + 1)) u_in ω) :=
        (continuous_patchTraj_pair G (Q (j + 1))).comp
          (Continuous.prodMk continuous_const continuous_id)
      have hi1 : Integrable (fun u_in ↦
          iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
            f₁ (patchTraj (Q (j + 1)) u_in ω))
          (trajSetHaar G Nc r (Q (j + 1))) :=
        ((hB_c.comp hp_c).mul (hc_j.comp hp_c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u_in ↦
          iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
            f₂ (patchTraj (Q (j + 1)) u_in ω))
          (trajSetHaar G Nc r (Q (j + 1))) :=
        ((hB_c.comp hp_c).mul (hc_j1.comp hp_c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : (fun u_in ↦
            iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
              (f₁ (patchTraj (Q (j + 1)) u_in ω) - f₂ (patchTraj (Q (j + 1)) u_in ω))) =
          fun u_in ↦
            iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
                f₁ (patchTraj (Q (j + 1)) u_in ω) -
              iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (Q (j + 1)) u_in ω) *
                f₂ (patchTraj (Q (j + 1)) u_in ω) := by
        funext u_in
        ring
      rw [hsub, integral_sub hi1 hi2, sub_div]
    rw [hlin, trajCondExpect_tower G hs aSeq β₀ Nc r (Q j) (Q (j + 1)) (hQ j) V hF ω,
      trajCondExpect_tower G hs aSeq β₀ Nc r (Q (j + 1)) (Q (j + 1)) (fun _ h ↦ h) V hF ω,
      sub_self]

/-- **`CTSP4` (`iterTrajExpect_exp_telescope_of_nestedLinkSets_le`).**
    Zero-Hölder sequential conditional exponential-moment composition on `iterTrajExpect`: along
    any increasing chain `Q 0 ⊆ Q 1 ⊆ ... ⊆ Q J` of decidable trajectory link sets, if each
    continuous increment `d j` reads only off `Q j` and satisfies
    `trajCondExpect (Q (j + 1)) (exp (t * d j)) V ω ≤ exp (s_step j)`, then for every nonnegative
    bounded measurable exterior weight `G_ext` reading only off `Q J`,
    `iterTrajExpect ... V (G_ext * exp (t * ∑_{j < J} d j)) ≤ exp (∑_{j < J} s_step j) *
     iterTrajExpect ... V G_ext` with **zero Hölder exponent inflation**. -/
theorem iterTrajExpect_exp_telescope_of_nestedLinkSets_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (hQ : ∀ (j : ℕ) (q : TrajLink4D Nc r), Q j q → Q (j + 1) q)
    (V : Link4D Nc → G) (J : ℕ) (t : ℝ)
    (d : ℕ → (TrajLink4D Nc r → G) → ℝ) (s_step : ℕ → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    (hd_off : ∀ j < J, ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) → d j ω₁ = d j ω₂)
    (hstep : ∀ j < J, ∀ ω : TrajLink4D Nc r → G,
      trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
        (fun ω' ↦ Real.exp (t * d j ω')) V ω ≤ Real.exp (s_step j))
    {G_ext : (TrajLink4D Nc r → G) → ℝ} {B_G : ℝ}
    (hG_meas : Measurable G_ext) (hG_nn : ∀ ω, 0 ≤ G_ext ω) (hG_bnd : ∀ ω, G_ext ω ≤ B_G)
    (hG_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ Q J q → ω₁ q = ω₂ q) → G_ext ω₁ = G_ext ω₂) :
    iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω ↦ G_ext ω * Real.exp (t * ∑ j ∈ Finset.range J, d j ω)) ≤
      Real.exp (∑ j ∈ Finset.range J, s_step j) *
        iterTrajExpect G s aSeq β₀ Nc r V G_ext := by
  have hQ_le : ∀ {a b : ℕ}, a ≤ b → ∀ q : TrajLink4D Nc r, Q a q → Q b q := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h ↦ h
    | @step m _ ih => exact fun q hqa ↦ hQ m q (ih q hqa)
  have hB_c := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  have hB_pos : ∀ ω, 0 < iterTrajBoltzmann G s aSeq β₀ Nc r V ω := fun ω ↦ by
    unfold iterTrajBoltzmann
    -- `iterTrajBoltzmann` is a product of positive `stapledBlockKer` and `wilsonBoltzmann4D`:
    have hZ := trajCondPartition_pos G hs aSeq β₀ Nc r (fun _ ↦ False) V ω
    unfold trajCondPartition at hZ
    have hpt : ∀ u : Subtype (fun _ : TrajLink4D Nc r ↦ False) → G,
        patchTraj (fun _ : TrajLink4D Nc r ↦ False) u ω = ω := by
      intro u; funext q; exact patchTraj_of_neg _ u ω id
    simp_rw [hpt] at hZ
    have : IsProbabilityMeasure (trajSetHaar G Nc r (fun _ ↦ False)) := by
      unfold trajSetHaar; infer_instance
    rw [integral_const, probReal_univ, one_smul] at hZ
    exact hZ
  have hZ_pos : 0 < iterTrajPartition G s aSeq β₀ Nc r V := by
    have h1 : iterTrajPartition G s aSeq β₀ Nc r V =
        trajCondPartition G s aSeq β₀ Nc r (fun _ ↦ True) V (fun _ ↦ 1) := by
      unfold iterTrajPartition trajCondPartition
      let me := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : TrajLink4D Nc r ↦ G) (fun _ ↦ True)
      let μ_in := trajSetHaar G Nc r (fun _ ↦ True)
      let μ_out : Measure ({q : TrajLink4D Nc r // ¬ True} → G) :=
        Measure.pi (fun _ ↦ probHaar G)
      have : IsProbabilityMeasure μ_in := by unfold μ_in trajSetHaar; infer_instance
      have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
      have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (trajHaar4D G Nc r) :=
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : TrajLink4D Nc r ↦ probHaar G) (fun _ ↦ True)).symm
      rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
      have hsymm_c : Continuous me.symm := continuous_pi fun q ↦
        (continuous_apply (⟨q, trivial⟩ : Subtype (fun _ : TrajLink4D Nc r ↦ True))).comp
          continuous_fst
      have hint : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p))
          (μ_in.prod μ_out) :=
        (hB_c.comp hsymm_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod_symm _ hint]
      have hconst : ∀ w_out : {q : TrajLink4D Nc r // ¬ True} → G,
          (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) ∂μ_in) =
            ∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V
              (patchTraj (fun _ ↦ True) u_in (fun _ ↦ 1)) ∂μ_in := fun w_out ↦
        integral_congr_ae (Eventually.of_forall fun u_in ↦
          congrArg (iterTrajBoltzmann G s aSeq β₀ Nc r V) (funext fun q ↦ by
            simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
              patchTraj]))
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    exact trajCondPartition_pos G hs aSeq β₀ Nc r (fun _ ↦ True) V (fun _ ↦ 1)
  have hG_abs : ∀ ω, |G_ext ω| ≤ B_G := fun ω ↦ by
    rw [abs_of_nonneg (hG_nn ω)]
    exact hG_bnd ω
  have hBG_nn : 0 ≤ B_G := (hG_nn (fun _ ↦ 1)).trans (hG_bnd (fun _ ↦ 1))
  -- Induct on `k ≤ J` peeling from `j = 0` up to `J - 1`:
  -- Suffices to peel `k = 0 .. J - 1` sequentially: `ω₁ = ω₂` off `Q (k + 1)` implies `ω₁ = ω₂`
  -- off `Q j` for every `j ≥ k + 1` (and off `Q J`).
  have hsuf : ∀ k : ℕ, k ≤ J →
      iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω ↦ G_ext ω * Real.exp (t * ∑ j ∈ Finset.range J, d j ω)) ≤
        Real.exp (∑ j ∈ Finset.range k, s_step j) *
          iterTrajExpect G s aSeq β₀ Nc r V
            (fun ω ↦ G_ext ω * Real.exp (t * ∑ j ∈ Finset.Ico k J, d j ω)) := by
    intro k hk
    induction k with
    | zero =>
        have hr : Finset.Ico 0 J = Finset.range J := by
          ext x
          simp
        rw [hr, Finset.sum_range_zero, Real.exp_zero, one_mul]
    | succ m ih =>
        have hmJ : m < J := Nat.lt_of_succ_le hk
        have hprev := ih hmJ.le
        let E_tail : (TrajLink4D Nc r → G) → ℝ :=
          fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Ico (m + 1) J, d j ω)
        have hEtail_c : Continuous E_tail :=
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j hj ↦ hd_cont j (Finset.mem_Ico.mp hj).2))
        let W_ext : (TrajLink4D Nc r → G) → ℝ := fun ω ↦ G_ext ω * E_tail ω
        have hsplit_ico : ∀ ω, Real.exp (t * ∑ j ∈ Finset.Ico m J, d j ω) =
            E_tail ω * Real.exp (t * d m ω) := fun ω ↦ by
          rw [Finset.sum_eq_sum_Ico_succ_bot hmJ, mul_add, Real.exp_add, mul_comm]
        have hprod_eq : (fun ω ↦ G_ext ω * Real.exp (t * ∑ j ∈ Finset.Ico m J, d j ω)) =
            fun ω ↦ W_ext ω * Real.exp (t * d m ω) := by
          funext ω
          dsimp only [W_ext]
          rw [hsplit_ico ω, ← mul_assoc]
        have hW_meas : Measurable W_ext := hG_meas.mul hEtail_c.measurable
        have hne : (Set.univ : Set (TrajLink4D Nc r → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
        obtain ⟨ω_e, _, hmax_e⟩ := isCompact_univ.exists_isMaxOn hne hEtail_c.continuousOn
        have hW_bnd : ∀ ω, |W_ext ω| ≤ B_G * E_tail ω_e := fun ω ↦ by
          dsimp only [W_ext]
          have hnn : 0 ≤ G_ext ω * E_tail ω :=
            mul_nonneg (hG_nn ω) (Real.exp_pos _).le
          rw [abs_of_nonneg hnn]
          exact mul_le_mul (hG_bnd ω) (hmax_e (Set.mem_univ ω)) (Real.exp_pos _).le hBG_nn
        have hW_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
            (∀ q : TrajLink4D Nc r, ¬ Q (m + 1) q → ω₁ q = ω₂ q) →
            W_ext ω₁ = W_ext ω₂ := fun ω₁ ω₂ hoff ↦ by
          have hG_eq : G_ext ω₁ = G_ext ω₂ :=
            hG_off ω₁ ω₂ fun q hnqJ ↦ hoff q fun hqm1 ↦ hnqJ (hQ_le hk q hqm1)
          have hE_eq : E_tail ω₁ = E_tail ω₂ := by
            dsimp only [E_tail]
            congr 2
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hmj : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjJ : j < J := (Finset.mem_Ico.mp hj).2
            exact hd_off j hjJ ω₁ ω₂ fun q hnqj ↦ hoff q fun hqm1 ↦ hnqj (hQ_le hmj q hqm1)
          dsimp only [W_ext]
          rw [hG_eq, hE_eq]
        have hdm_c : Continuous (fun ω ↦ Real.exp (t * d m ω)) :=
          Real.continuous_exp.comp (continuous_const.mul (hd_cont m hmJ))
        have hpeel := iterTrajExpect_mul_trajCondExpect_eq_of_measurable G hs aSeq β₀ Nc r
          (Q (m + 1)) V hW_meas hW_bnd hdm_c hW_off
        -- Pointwise bound inside `iterTrajExpect`:
        have hcond_c := (continuous_trajCondExpect G hs aSeq β₀ Nc r (Q (m + 1)) V hdm_c).2
        have hmono_step_le : iterTrajExpect G s aSeq β₀ Nc r V
              (fun ω ↦ W_ext ω *
                trajCondExpect G s aSeq β₀ Nc r (Q (m + 1))
                  (fun ω' ↦ Real.exp (t * d m ω')) V ω) ≤
            Real.exp (s_step m) * iterTrajExpect G s aSeq β₀ Nc r V W_ext := by
          unfold iterTrajExpect
          rw [← mul_div_assoc, ← integral_const_mul]
          refine div_le_div_of_nonneg_right ?_ hZ_pos.le
          have hint_pair : ∀ {H_f : (TrajLink4D Nc r → G) → ℝ}, Continuous H_f →
              Integrable (fun ω ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V ω *
                (W_ext ω * H_f ω)) (trajHaar4D G Nc r) := fun {H_f} hH_c ↦ by
            have : IsProbabilityMeasure (trajHaar4D G Nc r) := by
              unfold trajHaar4D; infer_instance
            obtain ⟨ω_h, _, hmax_h⟩ :=
              isCompact_univ.exists_isMaxOn hne ((hB_c.mul hH_c).abs).continuousOn
            set M_H := |iterTrajBoltzmann G s aSeq β₀ Nc r V ω_h * H_f ω_h|
            have hm_p : Measurable (fun ω ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V ω *
                (W_ext ω * H_f ω)) :=
              hB_c.measurable.mul (hW_meas.mul hH_c.measurable)
            refine Integrable.of_bound hm_p.aestronglyMeasurable ((B_G * E_tail ω_e) * M_H)
              (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs]
            have heq : |iterTrajBoltzmann G s aSeq β₀ Nc r V ω * (W_ext ω * H_f ω)| =
                |W_ext ω| * |iterTrajBoltzmann G s aSeq β₀ Nc r V ω * H_f ω| := by
              rw [← abs_mul]; congr 1; ring
            rw [heq]
            exact mul_le_mul (hW_bnd ω) (hmax_h (Set.mem_univ ω)) (abs_nonneg _)
              (mul_nonneg hBG_nn (Real.exp_pos _).le)
          have hiL := hint_pair hcond_c
          have hiR : Integrable (fun ω ↦ Real.exp (s_step m) *
              (iterTrajBoltzmann G s aSeq β₀ Nc r V ω * W_ext ω)) (trajHaar4D G Nc r) := by
            have hi1 := hint_pair (continuous_const (y := (1 : ℝ)))
            simp only [mul_one] at hi1
            exact hi1.const_mul (Real.exp (s_step m))
          refine integral_mono hiL hiR fun ω ↦ ?_
          dsimp only
          have hBW_nn : 0 ≤ iterTrajBoltzmann G s aSeq β₀ Nc r V ω * W_ext ω :=
            mul_nonneg (hB_pos ω).le (mul_nonneg (hG_nn ω) (Real.exp_pos _).le)
          have hhm := mul_le_mul_of_nonneg_left (hstep m hmJ ω) hBW_nn
          linarith [show iterTrajBoltzmann G s aSeq β₀ Nc r V ω *
              (W_ext ω * trajCondExpect G s aSeq β₀ Nc r (Q (m + 1))
                (fun ω' ↦ Real.exp (t * d m ω')) V ω) =
            (iterTrajBoltzmann G s aSeq β₀ Nc r V ω * W_ext ω) *
              trajCondExpect G s aSeq β₀ Nc r (Q (m + 1))
                (fun ω' ↦ Real.exp (t * d m ω')) V ω by ring,
            show Real.exp (s_step m) * (iterTrajBoltzmann G s aSeq β₀ Nc r V ω * W_ext ω) =
            (iterTrajBoltzmann G s aSeq β₀ Nc r V ω * W_ext ω) * Real.exp (s_step m) by ring]
        refine hprev.trans ?_
        rw [hprod_eq, hpeel, Finset.sum_range_succ, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmono_step_le (Real.exp_pos _).le
  have hfin := hsuf J le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hfin
  exact hfin

/-- **`CTSP4` (`iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le`).**
    Full ladder (`iterTowerExpect4D`) version of
    `iterTrajExpect_exp_telescope_of_nestedLinkSets_le`, integrating over the coarsest field
    `V : Link4D Nc → G` with **zero Hölder exponent inflation** across `J` steps. -/
theorem iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (hQ : ∀ (j : ℕ) (q : TrajLink4D Nc r), Q j q → Q (j + 1) q)
    (J : ℕ) (t : ℝ)
    (d : ℕ → (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ) (s_step : ℕ → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    (hd_off : ∀ j < J, ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) → d j (V, ω₁) = d j (V, ω₂))
    (hstep : ∀ j < J, ∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G),
      trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
        (fun ω' ↦ Real.exp (t * d j (V, ω'))) V ω ≤ Real.exp (s_step j))
    {G_ext : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ}
    (hG_cont : Continuous G_ext) (hG_nn : ∀ p, 0 ≤ G_ext p)
    (hG_off : ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q J q → ω₁ q = ω₂ q) → G_ext (V, ω₁) = G_ext (V, ω₂)) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦
          let p := towerToTrajHomeomorph G Nc r tr
          G_ext p * Real.exp (t * ∑ j ∈ Finset.range J, d j p)) ≤
      Real.exp (∑ j ∈ Finset.range J, s_step j) *
        iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr)) := by
  have hQ_le : ∀ {a b : ℕ}, a ≤ b → ∀ q : TrajLink4D Nc r, Q a q → Q b q := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h ↦ h
    | @step m _ ih => exact fun q hqa ↦ hQ m q (ih q hqa)
  have hpeel_joint : ∀ (P : TrajLink4D Nc r → Prop) [DecidablePred P]
      {W_e Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ},
      Continuous W_e → Continuous Φ →
      (∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
        (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → W_e (V, ω₁) = W_e (V, ω₂)) →
      iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦
            let p := towerToTrajHomeomorph G Nc r tr
            W_e p * Φ p) =
        iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦
            let p := towerToTrajHomeomorph G Nc r tr
            W_e p * trajCondExpect G s aSeq β₀ Nc r P
              (fun ω' ↦ Φ (p.1, ω')) p.1 p.2) :=
    fun P _ {W_e Φ} hW_c hΦ_c hW_off ↦ by
      have hcoarse :=
        (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β₀).1
      have hΨ₁c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
          W_e q * Φ q) := hW_c.mul hΦ_c
      have hΨ₂c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
          W_e q * trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (q.1, ω')) q.1 q.2) :=
        hW_c.mul (continuous_trajCondExpect_joint G hs aSeq β₀ Nc r P hΦ_c)
      have h1 := hcoarse Nc r hΨ₁c
      have h2 := hcoarse Nc r hΨ₂c
      have hfun : (fun V : Link4D Nc → G ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ W_e (V, ω) * Φ (V, ω))) =
          fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterTrajExpect G s aSeq β₀ Nc r V
              (fun ω ↦ W_e (V, ω) *
                trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V ω) := by
        funext V
        rw [iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P V
          (G_ext := fun ω ↦ W_e (V, ω)) (Ψ := fun ω ↦ Φ (V, ω))
          (hW_c.comp (Continuous.prodMk continuous_const continuous_id))
          (hΦ_c.comp (Continuous.prodMk continuous_const continuous_id))
          (hW_off V)]
      dsimp only at h1 h2 ⊢
      rw [h1, h2, hfun]
  have hzero_tower : iterTowerExpect4D G s aSeq β₀ Nc r (fun _ ↦ (0 : ℝ)) = 0 := by
    unfold iterTowerExpect4D
    simp
  have hconst_mul : ∀ (c : ℝ) {F : ScaleTower4D G Nc r → ℝ}, Continuous F →
      iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ c * F tr) =
        c * iterTowerExpect4D G s aSeq β₀ Nc r F := fun c {F} hF ↦ by
    have h0 := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r
      (F₁ := fun _ ↦ (0 : ℝ)) (F₂ := F) continuous_const hF c
    simp only [zero_add, hzero_tower] at h0
    exact h0
  have hth_c : Continuous (towerToTrajHomeomorph G Nc r) :=
    (towerToTrajHomeomorph G Nc r).continuous
  have hsuf : ∀ k : ℕ, k ≤ J →
      iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦
            let p := towerToTrajHomeomorph G Nc r tr
            G_ext p * Real.exp (t * ∑ j ∈ Finset.range J, d j p)) ≤
        Real.exp (∑ j ∈ Finset.range k, s_step j) *
          iterTowerExpect4D G s aSeq β₀ Nc r
            (fun tr ↦
              let p := towerToTrajHomeomorph G Nc r tr
              G_ext p * Real.exp (t * ∑ j ∈ Finset.Ico k J, d j p)) := by
    intro k hk
    induction k with
    | zero =>
        have hr : Finset.Ico 0 J = Finset.range J := by
          ext x
          simp
        rw [hr, Finset.sum_range_zero, Real.exp_zero, one_mul]
    | succ m ih =>
        have hmJ : m < J := Nat.lt_of_succ_le hk
        have hprev := ih hmJ.le
        let E_tail : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ :=
          fun p ↦ Real.exp (t * ∑ j ∈ Finset.Ico (m + 1) J, d j p)
        have hEtail_c : Continuous E_tail :=
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j hj ↦ hd_cont j (Finset.mem_Ico.mp hj).2))
        let W_e : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ := fun p ↦ G_ext p * E_tail p
        have hW_c : Continuous W_e := hG_cont.mul hEtail_c
        let Φ_m : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ :=
          fun p ↦ Real.exp (t * d m p)
        have hΦ_c : Continuous Φ_m :=
          Real.continuous_exp.comp (continuous_const.mul (hd_cont m hmJ))
        have hprod_eq : (fun tr : ScaleTower4D G Nc r ↦
              let p := towerToTrajHomeomorph G Nc r tr
              G_ext p * Real.exp (t * ∑ j ∈ Finset.Ico m J, d j p)) =
            fun tr ↦
              let p := towerToTrajHomeomorph G Nc r tr
              W_e p * Φ_m p := by
          funext tr
          dsimp only [W_e, E_tail, Φ_m]
          rw [Finset.sum_eq_sum_Ico_succ_bot hmJ, mul_add, Real.exp_add]
          ring
        have hW_off : ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
            (∀ q : TrajLink4D Nc r, ¬ Q (m + 1) q → ω₁ q = ω₂ q) →
            W_e (V, ω₁) = W_e (V, ω₂) := fun V ω₁ ω₂ hoff ↦ by
          have hG_eq : G_ext (V, ω₁) = G_ext (V, ω₂) :=
            hG_off V ω₁ ω₂ fun q hnqJ ↦ hoff q fun hqm1 ↦ hnqJ (hQ_le hk q hqm1)
          have hE_eq : E_tail (V, ω₁) = E_tail (V, ω₂) := by
            dsimp only [E_tail]
            congr 2
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hmj : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjJ : j < J := (Finset.mem_Ico.mp hj).2
            exact hd_off j hjJ V ω₁ ω₂ fun q hnqj ↦ hoff q fun hqm1 ↦ hnqj (hQ_le hmj q hqm1)
          dsimp only [W_e]
          rw [hG_eq, hE_eq]
        have hpeel := hpeel_joint (Q (m + 1)) hW_c hΦ_c hW_off
        have hcond_c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
            trajCondExpect G s aSeq β₀ Nc r (Q (m + 1)) (fun ω' ↦ Φ_m (q.1, ω')) q.1 q.2) :=
          continuous_trajCondExpect_joint G hs aSeq β₀ Nc r (Q (m + 1)) hΦ_c
        have hmono := iterTowerExpect4D_mono G hs aSeq β₀ Nc r
          (F₁ := fun tr ↦
            let p := towerToTrajHomeomorph G Nc r tr
            W_e p * trajCondExpect G s aSeq β₀ Nc r (Q (m + 1))
              (fun ω' ↦ Φ_m (p.1, ω')) p.1 p.2)
          (F₂ := fun tr ↦ Real.exp (s_step m) * W_e (towerToTrajHomeomorph G Nc r tr))
          ((hW_c.mul hcond_c).comp hth_c)
          (continuous_const.mul (hW_c.comp hth_c))
          (fun tr ↦ by
            dsimp only
            set p := towerToTrajHomeomorph G Nc r tr
            have hW_nn : 0 ≤ W_e p := mul_nonneg (hG_nn p) (Real.exp_pos _).le
            have hm1 := mul_le_mul_of_nonneg_left (hstep m hmJ p.1 p.2) hW_nn
            linarith [show Real.exp (s_step m) * W_e p = W_e p * Real.exp (s_step m) by ring])
        rw [hconst_mul (Real.exp (s_step m))
          (F := fun tr ↦ W_e (towerToTrajHomeomorph G Nc r tr)) (hW_c.comp hth_c)] at hmono
        refine hprev.trans ?_
        rw [hprod_eq, hpeel, Finset.sum_range_succ, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
  have hfin := hsuf J le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hfin
  exact hfin

end

end Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
