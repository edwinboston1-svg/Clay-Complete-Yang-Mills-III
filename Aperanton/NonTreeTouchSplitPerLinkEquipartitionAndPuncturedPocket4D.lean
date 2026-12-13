/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

/-!
# Non-Tree Sub-Slice Covariant Reference Reduction, Cell-by-Cell Per-Link Gluing Bridge,
# Core-Truncated Pocket Closure, and Punctured-Lattice Fixed-Threshold Equipartition

## What this file proves

* NTSP1 (`nonTreeSubSlice`, `nonTreeSubSlice_sub`,
  `stepSetCondExpect_le_of_nonTreeSubSlice_uniform`, `covTreeRefField`,
  `gaugeTransform4D_intraBlockTreeGauge_covTreeRefField`, `covTreeRefField_eq_on_treeLinks`,
  `touchCost_covTreeRefField_eq`, `pairDeficit_covTreeRefField_eq`,
  `pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole`,
  `nonTreeRestTreeGaugeEquiv`, `measurePreserving_nonTreeRestTreeGaugeEquiv`,
  `restDensity_perLink_nonTree_eq_treeGauge`):
  restricts any decidable fine-link slice to its non-tree sub-slice so all intra-block tree
  links are held fixed in the outer conditioning field, constructs the covariant intra-block
  tree reference field from any unit-tree smooth patch, proves identical vanishing of link
  deficits on all tree and hole links together with invariance of the region cost, and reduces
  the per-link remainder-density integral at an unfixed fine field to its unit-tree-gauge form
  by a product-Haar measure-preserving change of variables.
* NTSP2 (`plaqFourLinksFinset`, `coarseLinkReadsFinset`, `card_plaqFourLinksFinset_le`,
  `card_coarseLinkReadsFinset_le`, `plaquetteDeficit_le_of_fourLinkSum`,
  `stapledPathDeficit_le_of_readSum`, `touchCost_le_of_termwise`,
  `meanLeastGluingCost_of_perLinkMeanDistance`,
  `pocketMeanLeastGluingCost_of_activeCollarPerLink`, `coreBadFamily`,
  `measurableSet_coreBadFamily`, `closedBadPocketEvent_coreBadFamily_eq_empty_of_not_subset`,
  `cellBad_subset_existsConnectedCoreBad_one`,
  `singleton_cellBad_stepSetCondExpect_le`,
  `wideSlice_corePocket_cellBad_stepSetCondExpect_le`):
  proves the cell-by-cell per-link gluing bridge into Root 950's mean least-gluing-cost
  condition asking a per-link mean bound exclusively on active non-tree exterior-collar links,
  and truncates bad-cell families to an interior core inside the slice so pockets escaping the
  core carry zero closed-pocket weight while every seed cell is covered with zero dependence on
  the slice size or on the configuration outside the slice.
* NTSP3 (`plaqTouchesRegion_singleton_disjoint_of_dist_ge_two`,
  `regActiveCoarseLinks_singleton_disjoint_of_dist_ge_two`,
  `intraBlockPlaqs_disjoint_plaqTouchesRegion`,
  `dominoPlaqs_and_coarseLink_disjoint_of_both_outside`,
  `restFactor_union_disjoint_factorization`, `restSplitEquiv`,
  `measurePreserving_restSplitEquiv`, `restDensity_perLink_le_of_localSplit_goodShare`):
  proves complete retention in the punctured remainder factor of all intra-block plaquettes on
  every undeleted block, all two-block domino plaquettes and link kernels on every undeleted
  coarse link, and all touching plaquettes and active coarse links at blocks at distance at
  least two from the deleted set, together with a product-Haar Fubini split reducing the global
  per-link remainder expectation to a fixed-size local punctured-annulus mean on a good collar
  share.
* NTSP4 (`wideSlice_refPickup_contraction_of_smoothBall_and_perLinkEquipartition`):
  welds Root 952's gauge-unfixed smooth trilinear ball patch, the non-tree per-link
  equipartition reduction, the core-truncated pocket sum, and Root 932's wide-slice reference
  pickup theorem across arbitrary wide fine-link slices.

## Domain of the theorems

Sections 1, 2, and 3 hold for all compact second-countable topological groups with normalized
Haar measure and continuous unitary representations on doubled 4D tori across arbitrary
decidable fine-link slices; the pocket and wide-slice welds hold for every compact connected
simple Lie group.
GRADE AT ENTRY (2026-12-09, the desk; root 968; the text read has the digest
316182607 111120).

WHAT IT BINDS. The one-rung conditional mean over a set of fine links stepSetCondExpect at a
fixed coarse field (Wilson's weight with the stapled link kernel of sharpness a), the tree
links of the blocks and the unit tree gauge intraBlockTreeGauge, root 944's weight of the
rest restDensity with its factors restFactor and touchFactor, the cost touchCost of a region
and the least gluing cost gluingCost, the bad-cell event cellBadStepEvent, root 950's named
statement PocketMeanLeastGluingCostHyp, root 952's smooth patch on a ball and root 932's
pickup of the reference on a wide slice.

WHAT IT PROVES.
(1) NTSP1 (nonTreeSubSlice, nonTreeSubSlice_sub,
    stepSetCondExpect_le_of_nonTreeSubSlice_uniform, covTreeRefField,
    gaugeTransform4D_intraBlockTreeGauge_covTreeRefField, covTreeRefField_eq_on_treeLinks,
    touchCost_covTreeRefField_eq, pairDeficit_covTreeRefField_eq,
    pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole, nonTreeRestTreeGaugeEquiv,
    measurePreserving_nonTreeRestTreeGaugeEquiv, restDensity_perLink_nonTree_eq_treeGauge):
    THE NON-TREE SUB-SLICE AND THE COVARIANT REFERENCE. nonTreeSubSlice S is the set of the
    links of S that are not tree links of a block. A bound of the conditional mean over
    nonTreeSubSlice S that holds at every configuration holds for the conditional mean over
    S (the tower rule over nested sets). covTreeRefField U U_sm is U_sm carried back by the
    tree gauge of U: it agrees with U on every tree link when U_sm is 1 there; touchCost of
    every region is the same at covTreeRefField U U_sm and at U_sm; the pair deficit from it
    to a field is the pair deficit from U_sm to that field in the tree gauge of U; on the
    non-tree sub-slice the pair deficit between the reference and the glued patch is 0 at
    every tree link and at every link of S that touches the region. For every link e the
    integral of restDensity on the non-tree sub-slice at U equals the integral at the
    tree-gauge transform of U, and the integral of restDensity times the pair deficit at e
    between covTreeRefField U U_sm and the glued patch equals the same integral at the
    tree-gauge transform with U_sm as the reference (a change of variables that preserves
    the product Haar measure).
(2) NTSP2 (plaqFourLinksFinset, coarseLinkReadsFinset, card_plaqFourLinksFinset_le,
    card_coarseLinkReadsFinset_le, plaquetteDeficit_le_of_fourLinkSum,
    stapledPathDeficit_le_of_readSum, touchCost_le_of_termwise,
    meanLeastGluingCost_of_perLinkMeanDistance,
    pocketMeanLeastGluingCost_of_activeCollarPerLink, coreBadFamily,
    measurableSet_coreBadFamily, closedBadPocketEvent_coreBadFamily_eq_empty_of_not_subset,
    cellBad_subset_existsConnectedCoreBad_one, singleton_cellBad_stepSetCondExpect_le,
    wideSlice_corePocket_cellBad_stepSetCondExpect_le): THE GLUING COST CELL BY CELL, AND
    POCKETS INSIDE A CORE. With theta tau = 1: a plaquette deficit at U_1 is at most
    (1 + theta) times the deficit at U_2 plus (1 + tau) 16 times the sum of the pair
    deficits of its four links; a stapled path deficit, the same with 112 and the at most
    128 fine links of the two blocks of the coarse link; so touchCost of a region at U_1 is
    at most (1 + theta) touchCost at U_2 plus (1 + tau) times the two sums over the links
    read, with no product of the two counts. FROM hlink (for each link read by the region,
    the mean under restDensity of the pair deficit between W and the glued patch at most
    eta times the integral of restDensity): a bounded measurable majorant of the least
    gluing cost whose mean is at most (1 + theta) touchCost(W) + (1 + tau) (64 beta
    |touching plaquettes| + 14336 a |active coarse links|) eta. On the non-tree sub-slice
    with the covariant reference, FROM U_sm = 1 on the tree links, hS_reads (S holds the
    non-tree links read by each connected pocket that meets the seed), htc_sm (touchCost of
    each such pocket at U_sm at most t_0 |P|) and hcollar (the per-link mean bound at the
    links read by P, in the sub-slice, that do not touch P), with
    2 ((1 + theta) t_0 + (1 + tau) (24576 beta + 114688 a) eta + gamma) <= C_1: root 950's
    PocketMeanLeastGluingCostHyp at C_1. coreBadFamily is the family of bad cells cut to a
    core: a pocket that is not inside the core has an empty closed-pocket event, and a bad
    cell of the core is a connected pocket of size one of the cut family. FROM hcollar for
    the pocket of the one cell y_0 at every configuration U' (with htree, hS_reads, htc_sm):
    the conditional mean over S that y_0 is bad is at most 2 q_0, where q_0 =
    (e (4 d^3 (1 + a))^(2 d^2))^8 exp((1 + tau) (6144 beta + 896 a) eps + (1 + theta) C_1 -
    min(beta delta_f, a (delta_w / 2 - 128 delta_f))) (M^(2 d^2))^128 and 4 d^2 < eps M^2;
    no sum over pockets enters. FROM hcollar for every connected pocket inside a core at
    every U' and (2K + 1)^8 2 q_0 <= 1/2: the conditional mean that a cell of the core is
    bad is at most 2 (2K + 1)^8 2 q_0, free of the size of S and of the configuration
    outside S.
(3) NTSP3 (plaqTouchesRegion_singleton_disjoint_of_dist_ge_two,
    regActiveCoarseLinks_singleton_disjoint_of_dist_ge_two,
    intraBlockPlaqs_disjoint_plaqTouchesRegion,
    dominoPlaqs_and_coarseLink_disjoint_of_both_outside,
    restFactor_union_disjoint_factorization, restSplitEquiv,
    measurePreserving_restSplitEquiv, restDensity_perLink_le_of_localSplit_goodShare): THE
    PUNCTURED WEIGHT AND THE LOCAL SPLIT. For a block z at sup-distance at least 2 from
    every block of P_del the touching plaquettes of z and of P_del are disjoint, and so are
    their active coarse links; a fine plaquette with its four corners in one block outside
    P_del, or in the two blocks of a coarse link with both ends outside P_del, does not
    touch P_del, and that coarse link is not active for P_del. When the touching plaquettes
    and the active coarse links of P_del and Q are disjoint, restFactor P_del =
    exp(beta d |touching plaquettes of Q|) touchFactor Q restFactor (P_del union Q). The
    variables of the rest split into a local set L_loc and its complement by a map that
    preserves the product Haar measure. FROM hbad_ext (the weight of the rest on the
    complement of a measurable exterior event at most q_ext of the whole) and hloc (at each
    exterior configuration of the event the local mean of the pair deficit at e_0 at most
    eta_loc times the local integral): the per-link mean under restDensity at e_0 is at
    most (eta_loc + 2 d q_ext) times the integral of restDensity.
(4) NTSP4 (wideSlice_refPickup_contraction_of_smoothBall_and_perLinkEquipartition): on the
    cube of side M_c > 2 (R_loc + 4) + 1 with the fine lattice its double, FROM hVc_plaq
    (the coarse plaquette deficits at most T_c in the ball of radius R_loc + 4) with
    12 (2 (R_loc + 4) + 1)^2 sqrt(2 (R_loc + 4)) sqrt(T_c) at most the carrier's logarithm
    radius, hS_core (S holds the non-tree links read by the regions inside the ball of
    radius R_loc), hcollar (for every patch U_sm that is 1 on the tree links with collar
    plaquette deficits at most delta_sm and stapled path deficits at most 64 delta_sm on
    that ball, delta_sm = (1 + theta)^2 T_c / 16 + 527000 (1 + theta) (1 + tau) r_Y^4, the
    per-link mean bound eta at every U' and every connected pocket inside the ball),
    hplaq_sub, the budget with t_0 = (384 beta + 512 a) delta_sm, and (2 K_p + 1)^8 2 q_0
    <= 1/2: the sum over the two-block buffer of a region Theta inside the ball of the
    conditional means over S that a cell is bad is at most
    |buffer| 2 (2 K_p + 1)^8 2 q_0.

HOW IT MEETS THE OTHER ROOTS. It belongs to part (c) of the rung tool (Task A2 of the plan
of the seven statements: the pocket weights at a fixed coarse field, free of the size of
the slice). Roots 957 and 966 ask the per-link mean of the pair deficit under the weight of
the rest; (1) puts that mean in the unit tree gauge with the tree links held fixed, the
gauge in which root 966's block statement (a block that is not bad fixes its 64 links)
reads the same reference; (2) gives the weight of ONE bad cell from the per-link mean of
its own pockets, with the slice entering only through the links the core reads; (3) is the
split by which a per-link mean under the weight of the rest follows from a local mean on a
good exterior share; (4) puts (2) under root 932's pickup on the ball of root 952's patch.
The count read from root 961 stays seven.

ITS STRENGTH. (1) and the geometric statements of (3) have no hypothesis beyond the ones
they name (the patch is 1 on the tree links; the distances; the disjointness). The mean
statements take the per-link mean bounds as hypotheses BY NAME: hlink, hcollar, hloc with
hbad_ext; no statement of the module derives one of them. hcollar is asked at every
configuration U' of the links outside the slice. ARGUED at the desk (not compiled): at a
pocket on the edge of the core it is a statement about a slice that extends past the links
the core reads, since a link read by an edge pocket lies in plaquettes with links outside a
tight slice, and a rough field there keeps it away from the reference at every dial.

THE DOMAIN OF ITS THEOREMS. (1), (3) and the cell-by-cell statements of (2): every compact
second countable Hausdorff group with a continuous unitary representation, every doubled
4D torus, every decidable set of fine links. The statements about pockets and bad cells
and (4): every compact connected simple Lie group; (4) on cubes of side M_c.

THE CONTROL WORKS: the false claim (a coarse link reads more than 128 fine links,
128 < card (coarseLinkReadsFinset hNf l)) is rejected with a type mismatch at the claim,
LEAN_RC=1, after the known answer (at most 128) is taken from the module's own statement
card_coarseLinkReadsFinset_le; run here at entry (unify/agy/land/ctl_r968). Its probe has
31 axiom statements, every one inside the standard three; its two known-answer statements
are on SU(2) at the cubes of sides 2 and 4.
-/

set_option autoImplicit false

namespace Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

noncomputable section

/-! ## Section 1 (NTSP1). Non-tree sub-slice lift and covariant intra-block reference -/

/-- The non-tree sub-slice of a fine-link predicate `S`: links in `S` that are not intra-block
    tree links. -/
def nonTreeSubSlice {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Link4D Nf → Prop) (e : Link4D Nf) : Prop :=
  S e ∧ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)

instance instDecidablePredNonTreeSubSlice {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Link4D Nf → Prop) [DecidablePred S] :
    DecidablePred (nonTreeSubSlice hNf S) :=
  fun e ↦ inferInstanceAs (Decidable (S e ∧ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)))

/-- **`NTSP1` (`nonTreeSubSlice_sub`).** Every link of `nonTreeSubSlice hNf S` lies in `S`. -/
theorem nonTreeSubSlice_sub {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Link4D Nf → Prop) (e : Link4D Nf)
    (he : nonTreeSubSlice hNf S e) : S e :=
  he.1

/-- **`NTSP1` (`stepSetCondExpect_le_of_nonTreeSubSlice_uniform`).** A configuration-uniform
    upper bound on the one-rung conditional expectation over `nonTreeSubSlice hNf S` lifts
    verbatim to `S` via the nested-set tower identity. -/
theorem stepSetCondExpect_le_of_nonTreeSubSlice_uniform (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U', |f U'| ≤ B)
    (Vc : Link4D Nc → G) {C : ℝ}
    (hunif : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (nonTreeSubSlice hNf S) f Vc U' ≤ C)
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U ≤ C := by
  rw [← stepSetCondExpect_tower G hs a β (nonTreeSubSlice hNf S) S
    (nonTreeSubSlice_sub hNf S) hf_m hf_b Vc U]
  have hg_m : Measurable fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (nonTreeSubSlice hNf S) f Vc U' :=
    measurable_stepSetCondExpect G hs a β (nonTreeSubSlice hNf S) hf_m Vc
  have hg_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (nonTreeSubSlice hNf S) f Vc U'| ≤ B :=
    fun U' ↦ abs_stepSetCondExpect_le G hs a β (nonTreeSubSlice hNf S) hf_m hf_b Vc U'
  have hconst : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ C) Vc U = C :=
    stepSetCondExpect_const G hs a β S C Vc U
  rw [← hconst]
  exact stepSetCondExpect_mono G hs a β S hg_m measurable_const hg_b
    (B₂ := |C|) (fun _ ↦ le_rfl) hunif Vc U

/-- The covariant reference field obtained by pulling a unit-tree smooth patch `U_sm` back to the
    intra-block tree gauge of `U`. -/
def covTreeRefField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U_sm : Link4D Nf → G) : Link4D Nf → G :=
  gaugeTransform4D (fun x ↦ (intraBlockTreeGauge hNf U x)⁻¹) U_sm

/-- **`NTSP1` (`gaugeTransform4D_intraBlockTreeGauge_covTreeRefField`).** Applying
    `gaugeTransform4D (intraBlockTreeGauge hNf U)` to `covTreeRefField hNf U U_sm` recovers
    `U_sm`. -/
theorem gaugeTransform4D_intraBlockTreeGauge_covTreeRefField {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U_sm : Link4D Nf → G) :
    gaugeTransform4D (intraBlockTreeGauge hNf U) (covTreeRefField hNf U U_sm) = U_sm := by
  funext e
  unfold covTreeRefField gaugeTransform4D
  group

/-- **`NTSP1` (`covTreeRefField_eq_on_treeLinks`).** Whenever `U_sm = 1` on every intra-block
    tree link, `covTreeRefField hNf U U_sm` agrees identically with `U` on every intra-block
    tree link. -/
theorem covTreeRefField_eq_on_treeLinks {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    {U_sm : Link4D Nf → G}
    (htree : ∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → U_sm e = 1)
    {e : Link4D Nf} (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    covTreeRefField hNf U U_sm e = U e := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  set e₀ := intraBlockTreeLink t
  have hfix : intraBlockTreeGauge hNf U e₀.1 * U e₀ *
      (intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2))⁻¹ = 1 :=
    intraBlockTreeGauge_fixes_tree hNf U t
  unfold covTreeRefField gaugeTransform4D
  change (intraBlockTreeGauge hNf U e₀.1)⁻¹ * U_sm e₀ *
    ((intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2))⁻¹)⁻¹ = U e₀
  rw [htree e₀ he, mul_one]
  calc (intraBlockTreeGauge hNf U e₀.1)⁻¹ *
        ((intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2))⁻¹)⁻¹
      = (intraBlockTreeGauge hNf U e₀.1)⁻¹ * 1 *
          intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2) := by group
    _ = (intraBlockTreeGauge hNf U e₀.1)⁻¹ *
          (intraBlockTreeGauge hNf U e₀.1 * U e₀ *
            (intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2))⁻¹) *
          intraBlockTreeGauge hNf U (shiftSite4D e₀.1 e₀.2) := by rw [hfix]
    _ = U e₀ := by group

private lemma plaquetteHolonomy4D_gaugeTransform_conj {G : Type*} [Group G]
    {N : Fin 4 → ℕ} (g : Site4D N → G) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (gaugeTransform4D g U) p =
      g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by
  have hcomm : shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 =
      shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1 :=
    shiftSite4D_comm p.1 (ne_of_lt p.2.2)
  unfold plaquetteHolonomy4D gaugeTransform4D
  dsimp only
  rw [← hcomm]
  group

private lemma coarseGaugeOf_inv_intraBlockTreeGauge {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) (w : Site4D Nc) :
    coarseGaugeOf (Nc := Nc) (fun x ↦ (intraBlockTreeGauge hNf U x)⁻¹) w = 1 := by
  have hc := congr_fun (coarseGaugeOf_intraBlockTreeGauge hNf U) w
  change (intraBlockTreeGauge hNf U (dblSite4D w)) = 1 at hc
  change (intraBlockTreeGauge hNf U (dblSite4D w))⁻¹ = 1
  rw [hc, inv_one]

/-- **`NTSP1` (`touchCost_covTreeRefField_eq`).** Pulling `U_sm` back to the intra-block tree
    gauge of `U` leaves `touchCost` unchanged identically. -/
theorem touchCost_covTreeRefField_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U U_sm : Link4D Nf → G) :
    touchCost R hNf a β Λ Vc (covTreeRefField hNf U U_sm) =
      touchCost R hNf a β Λ Vc U_sm := by
  set g : Site4D Nf → G := fun x ↦ (intraBlockTreeGauge hNf U x)⁻¹
  have hP : ∀ p ∈ plaqTouchesRegion hNf Λ,
      charPlaq G R (plaquetteHolonomy4D (covTreeRefField hNf U U_sm) p) =
        charPlaq G R (plaquetteHolonomy4D U_sm p) := fun p _ ↦ by
    change charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U_sm) p) = _
    rw [plaquetteHolonomy4D_gaugeTransform_conj g U_sm p, charPlaq_conj G R (g p.1)]
  have hA : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit R (covTreeRefField hNf U U_sm) ℓ (Vc ℓ) =
        stapledPathDeficit R U_sm ℓ (Vc ℓ) := fun ℓ _ ↦ by
    unfold stapledPathDeficit
    congr 2
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpath := stapledPathHolonomy_gaugeTransform hNf g U_sm ℓ η σ
    rw [coarseGaugeOf_inv_intraBlockTreeGauge hNf U ℓ.1,
      coarseGaugeOf_inv_intraBlockTreeGauge hNf U (shiftSite4D ℓ.1 ℓ.2),
      one_mul, inv_one, mul_one] at hpath
    change charPlaq G R ((stapledPathHolonomy (gaugeTransform4D g U_sm) ℓ η σ)⁻¹ * Vc ℓ) = _
    rw [hpath]
  unfold touchCost
  have hS1 : (∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D (covTreeRefField hNf U U_sm) p))) =
      ∑ p ∈ plaqTouchesRegion hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U_sm p)) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hP p hp]
  have hS2 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit R (covTreeRefField hNf U U_sm) ℓ (Vc ℓ)) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U_sm ℓ (Vc ℓ) :=
    Finset.sum_congr rfl hA
  rw [hS1, hS2]

/-- **`NTSP1` (`pairDeficit_covTreeRefField_eq`).** Conjugacy invariance of `charPlaq` equates
    the link deficit from `covTreeRefField hNf U U_sm` to the link deficit from `U_sm` after
    rotating `U_full` by `intraBlockTreeGauge hNf U`. -/
theorem pairDeficit_covTreeRefField_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U_sm U_full : Link4D Nf → G) (e : Link4D Nf) :
    pairDeficit R (covTreeRefField hNf U U_sm e) (U_full e) =
      pairDeficit R (U_sm e) (gaugeTransform4D (intraBlockTreeGauge hNf U) U_full e) := by
  unfold pairDeficit covTreeRefField gaugeTransform4D
  set g₁ := intraBlockTreeGauge hNf U e.1
  set g₂ := intraBlockTreeGauge hNf U (shiftSite4D e.1 e.2)
  have hconj : (g₁⁻¹ * U_sm e * (g₂⁻¹)⁻¹)⁻¹ * U_full e =
      g₂⁻¹ * ((U_sm e)⁻¹ * (g₁ * U_full e * g₂⁻¹)) * (g₂⁻¹)⁻¹ := by group
  rw [hconj, charPlaq_conj G R g₂⁻¹]

/-- **`NTSP1` (`pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole`).** On
    `nonTreeSubSlice hNf S`, the link deficit between `W = covTreeRefField hNf U U_sm` and
    `touchPatch hNf Λ (nonTreeSubSlice hNf S) U (holeRestriction ... W, y)` vanishes identically
    at every intra-block tree link and at every link touching `Λ` inside `S`. -/
theorem pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G)
    {U_sm : Link4D Nf → G}
    (htree : ∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → U_sm e = 1)
    (y : {e : Subtype (nonTreeSubSlice hNf S) //
      ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e} → G)
    (e : Link4D Nf)
    (hor : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∨ (S e ∧ linkTouchesRegion hNf Λ e)) :
    pairDeficit R (covTreeRefField hNf U U_sm e)
      (touchPatch hNf Λ (nonTreeSubSlice hNf S) U
        (holeRestriction hNf Λ (nonTreeSubSlice hNf S) (covTreeRefField hNf U U_sm), y) e) =
      0 := by
  rcases hor with htr | ⟨hSe, htouch⟩
  · have hnotS : ¬ nonTreeSubSlice hNf S e := fun h ↦ h.2 htr
    have hpatch : touchPatch hNf Λ (nonTreeSubSlice hNf S) U
        (holeRestriction hNf Λ (nonTreeSubSlice hNf S)
          (covTreeRefField hNf U U_sm), y) e = U e :=
      patchLinks_of_neg (nonTreeSubSlice hNf S) _ U hnotS
    rw [hpatch, covTreeRefField_eq_on_treeLinks hNf U htree htr, pairDeficit_self]
  · by_cases htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hnotS : ¬ nonTreeSubSlice hNf S e := fun h ↦ h.2 htr
      have hpatch : touchPatch hNf Λ (nonTreeSubSlice hNf S) U
          (holeRestriction hNf Λ (nonTreeSubSlice hNf S)
            (covTreeRefField hNf U U_sm), y) e = U e :=
        patchLinks_of_neg (nonTreeSubSlice hNf S) _ U hnotS
      rw [hpatch, covTreeRefField_eq_on_treeLinks hNf U htree htr, pairDeficit_self]
    · have hSnt : nonTreeSubSlice hNf S e := ⟨hSe, htr⟩
      have hhole : touchHole hNf Λ (nonTreeSubSlice hNf S) ⟨e, hSnt⟩ := htouch
      have hpatch : touchPatch hNf Λ (nonTreeSubSlice hNf S) U
          (holeRestriction hNf Λ (nonTreeSubSlice hNf S)
            (covTreeRefField hNf U U_sm), y) e = covTreeRefField hNf U U_sm e := by
        unfold touchPatch
        rw [patchLinks_of_pos (nonTreeSubSlice hNf S) _ U hSnt,
          glueSplit_of_pos (touchHole hNf Λ (nonTreeSubSlice hNf S)) _ hhole]
        rfl
      rw [hpatch, pairDeficit_self]

/-- Bilateral product-Haar gauge bijection on the non-hole remainder coordinates of
    `nonTreeSubSlice hNf S` induced by `intraBlockTreeGauge hNf U`. -/
def nonTreeRestTreeGaugeEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G) :
    ({e : Subtype (nonTreeSubSlice hNf S) //
        ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e} → G) ≃ᵐ
      ({e : Subtype (nonTreeSubSlice hNf S) //
        ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e} → G) :=
  MeasurableEquiv.piCongrRight fun i ↦
    (MeasurableEquiv.mulLeft (intraBlockTreeGauge hNf U i.1.1.1)).trans
      (MeasurableEquiv.mulRight
        (intraBlockTreeGauge hNf U (shiftSite4D i.1.1.1 i.1.1.2))⁻¹)

private lemma measurePreserving_pi_bilateral (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Idx : Type*) {instF1 instF2 : Fintype Idx}
    (g₁ g₂ : Idx → G) :
    MeasurePreserving
      (MeasurableEquiv.piCongrRight fun i : Idx ↦
        (MeasurableEquiv.mulLeft (g₁ i)).trans (MeasurableEquiv.mulRight (g₂ i)))
      (@Measure.pi Idx (fun _ ↦ G) instF1 (fun _ ↦ inferInstance) (fun _ ↦ probHaar G))
      (@Measure.pi Idx (fun _ ↦ G) instF2 (fun _ ↦ inferInstance) (fun _ ↦ probHaar G)) := by
  obtain rfl : instF1 = instF2 := Subsingleton.elim _ _
  exact @MeasureTheory.measurePreserving_pi Idx instF1 (fun _ ↦ G) (fun _ ↦ G)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun _ ↦ probHaar G) (fun _ ↦ probHaar G) _ _ fun i ↦
      measurePreserving_bilateral_mul G (g₁ i) (g₂ i)

/-- **`NTSP1` (`measurePreserving_nonTreeRestTreeGaugeEquiv`).** The bilateral gauge bijection
    preserves the product Haar measure on the non-hole remainder of `nonTreeSubSlice hNf S`. -/
theorem measurePreserving_nonTreeRestTreeGaugeEquiv (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G) :
    MeasurePreserving (nonTreeRestTreeGaugeEquiv G hNf Λ S U)
      (Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
        ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e} ↦ probHaar G)
      (Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
        ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e} ↦ probHaar G) := by
  unfold nonTreeRestTreeGaugeEquiv
  exact measurePreserving_pi_bilateral G
    {e : Subtype (nonTreeSubSlice hNf S) //
      ¬ touchHole hNf Λ (nonTreeSubSlice hNf S) e}
    (fun i ↦ intraBlockTreeGauge hNf U i.1.1.1)
    (fun i ↦ (intraBlockTreeGauge hNf U (shiftSite4D i.1.1.1 i.1.1.2))⁻¹)

private lemma restFactor_intraBlock_gauge_inv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {g : Site4D Nf → G} (hg : coarseGaugeOf (Nc := Nc) g = 1)
    (U_full : Link4D Nf → G) :
    restFactor G R hNf a β Λ Vc (gaugeTransform4D g U_full) =
      restFactor G R hNf a β Λ Vc U_full := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hs_conj : ∀ h u : G, charPlaq G R (h * u * h⁻¹) = charPlaq G R u :=
    fun h u ↦ charPlaq_conj G R h u
  have hker : ∀ ℓ : Link4D Nc,
      stapledLinkKer G (charPlaq G R) a (gaugeTransform4D g U_full) ℓ (Vc ℓ) =
        stapledLinkKer G (charPlaq G R) a U_full ℓ (Vc ℓ) := fun ℓ ↦ by
    unfold stapledLinkKer
    rw [stapledLinkNorm_gauge_inv G hNf hs hs_conj a g U_full ℓ]
    congr 2
    rw [stapledLinkAct_def, stapledLinkAct_def]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpath := stapledPathHolonomy_gaugeTransform hNf g U_full ℓ η σ
    have h1 : coarseGaugeOf (Nc := Nc) g ℓ.1 = 1 := congr_fun hg ℓ.1
    have h2 : coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2) = 1 :=
      congr_fun hg (shiftSite4D ℓ.1 ℓ.2)
    rw [h1, h2, one_mul, inv_one, mul_one] at hpath
    rw [hpath]
  have hplaq : ∀ p : Plaquette4D Nf,
      charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U_full) p) =
        charPlaq G R (plaquetteHolonomy4D U_full p) := fun p ↦ by
    rw [plaquetteHolonomy4D_gaugeTransform_conj g U_full p, charPlaq_conj G R (g p.1)]
  unfold restFactor
  have hP : (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
      stapledLinkKer G (charPlaq G R) a (gaugeTransform4D g U_full) ℓ (Vc ℓ)) =
      ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
        stapledLinkKer G (charPlaq G R) a U_full ℓ (Vc ℓ) :=
    Finset.prod_congr rfl fun ℓ _ ↦ hker ℓ
  have hS : (∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ,
      charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U_full) p)) =
      ∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ,
        charPlaq G R (plaquetteHolonomy4D U_full p) :=
    Finset.sum_congr rfl fun p _ ↦ hplaq p
  rw [hP, hS]

/-- **`NTSP1` (`restDensity_perLink_nonTree_eq_treeGauge`).** At every link `e`, the remainder
    partition integral and per-link deficit integral on `nonTreeSubSlice hNf S` around
    `covTreeRefField hNf U U_sm` equal the corresponding unit-tree-gauge integrals at
    `gaugeTransform4D (intraBlockTreeGauge hNf U) U` around `U_sm`. -/
theorem restDensity_perLink_nonTree_eq_treeGauge (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U U_sm : Link4D Nf → G)
    (e : Link4D Nf) :
    let S_nt := nonTreeSubSlice hNf S
    let W := covTreeRefField hNf U U_sm
    let U_tg := gaugeTransform4D (intraBlockTreeGauge hNf U) U
    let μ_rest := Measure.pi fun _ : {i : Subtype S_nt // ¬ touchHole hNf Λ S_nt i} ↦ probHaar G
    (∫ y, restDensity G R hNf a β Λ S_nt Vc U y ∂μ_rest =
      ∫ y, restDensity G R hNf a β Λ S_nt Vc U_tg y ∂μ_rest) ∧
    (∫ y, restDensity G R hNf a β Λ S_nt Vc U y *
        pairDeficit R (W e) (touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e)
      ∂μ_rest =
      ∫ y, restDensity G R hNf a β Λ S_nt Vc U_tg y *
        pairDeficit R (U_sm e)
          (touchPatch hNf Λ S_nt U_tg (holeRestriction hNf Λ S_nt U_sm, y) e)
      ∂μ_rest) := by
  intro S_nt W U_tg μ_rest
  set g := intraBlockTreeGauge hNf U
  have hg_c : coarseGaugeOf (Nc := Nc) g = 1 := coarseGaugeOf_intraBlockTreeGauge hNf U
  have hmp := measurePreserving_nonTreeRestTreeGaugeEquiv G hNf Λ S U
  have hpatch_eq : ∀ y : {i : Subtype S_nt // ¬ touchHole hNf Λ S_nt i} → G,
      gaugeTransform4D g (touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y)) =
        touchPatch hNf Λ S_nt U_tg
          (holeRestriction hNf Λ S_nt U_sm, nonTreeRestTreeGaugeEquiv G hNf Λ S U y) := by
    intro y
    funext e'
    by_cases hS : S_nt e'
    · by_cases hH : touchHole hNf Λ S_nt ⟨e', hS⟩
      · have h1 : touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' = W e' := by
          unfold touchPatch
          rw [patchLinks_of_pos S_nt _ U hS, glueSplit_of_pos _ _ hH]
          rfl
        have h2 : touchPatch hNf Λ S_nt U_tg
            (holeRestriction hNf Λ S_nt U_sm,
              nonTreeRestTreeGaugeEquiv G hNf Λ S U y) e' = U_sm e' := by
          unfold touchPatch
          rw [patchLinks_of_pos S_nt _ U_tg hS, glueSplit_of_pos _ _ hH]
          rfl
        change g e'.1 * touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' *
            (g (shiftSite4D e'.1 e'.2))⁻¹ = _
        rw [h1, h2]
        have hW := congr_fun (gaugeTransform4D_intraBlockTreeGauge_covTreeRefField hNf U U_sm) e'
        exact hW
      · have h1 : touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' =
            y ⟨⟨e', hS⟩, hH⟩ := by
          unfold touchPatch
          rw [patchLinks_of_pos S_nt _ U hS, glueSplit_of_neg _ _ hH]
        have h2 : touchPatch hNf Λ S_nt U_tg
            (holeRestriction hNf Λ S_nt U_sm,
              nonTreeRestTreeGaugeEquiv G hNf Λ S U y) e' =
            nonTreeRestTreeGaugeEquiv G hNf Λ S U y ⟨⟨e', hS⟩, hH⟩ := by
          unfold touchPatch
          rw [patchLinks_of_pos S_nt _ U_tg hS, glueSplit_of_neg _ _ hH]
        change g e'.1 * touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' *
            (g (shiftSite4D e'.1 e'.2))⁻¹ = _
        rw [h1, h2]
        rfl
    · have h1 : touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' = U e' :=
        patchLinks_of_neg S_nt _ U hS
      have h2 : touchPatch hNf Λ S_nt U_tg
          (holeRestriction hNf Λ S_nt U_sm,
            nonTreeRestTreeGaugeEquiv G hNf Λ S U y) e' = U_tg e' :=
        patchLinks_of_neg S_nt _ U_tg hS
      change g e'.1 * touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e' *
          (g (shiftSite4D e'.1 e'.2))⁻¹ = _
      rw [h1, h2]
      rfl
  have hρ_eq : ∀ y : {i : Subtype S_nt // ¬ touchHole hNf Λ S_nt i} → G,
      restDensity G R hNf a β Λ S_nt Vc U y =
        restDensity G R hNf a β Λ S_nt Vc U_tg
          (nonTreeRestTreeGaugeEquiv G hNf Λ S U y) := fun y ↦ by
    rw [← restFactor_touchPatch_eq_restDensity G R hNf a β Λ S_nt Vc U
        (holeRestriction hNf Λ S_nt W) y,
      ← restFactor_touchPatch_eq_restDensity G R hNf a β Λ S_nt Vc U_tg
        (holeRestriction hNf Λ S_nt U_sm) (nonTreeRestTreeGaugeEquiv G hNf Λ S U y),
      ← hpatch_eq y,
      restFactor_intraBlock_gauge_inv G R hNf a β Λ Vc hg_c]
  refine ⟨?_, ?_⟩
  · calc ∫ y, restDensity G R hNf a β Λ S_nt Vc U y ∂μ_rest
        = ∫ y, restDensity G R hNf a β Λ S_nt Vc U_tg
            (nonTreeRestTreeGaugeEquiv G hNf Λ S U y) ∂μ_rest :=
          integral_congr_ae (Filter.Eventually.of_forall hρ_eq)
      _ = ∫ y, restDensity G R hNf a β Λ S_nt Vc U_tg y ∂μ_rest :=
          hmp.integral_comp' (restDensity G R hNf a β Λ S_nt Vc U_tg)
  · have hprod_eq : ∀ y : {i : Subtype S_nt // ¬ touchHole hNf Λ S_nt i} → G,
        restDensity G R hNf a β Λ S_nt Vc U y *
          pairDeficit R (W e)
            (touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e) =
        (fun z ↦ restDensity G R hNf a β Λ S_nt Vc U_tg z *
          pairDeficit R (U_sm e)
            (touchPatch hNf Λ S_nt U_tg (holeRestriction hNf Λ S_nt U_sm, z) e))
          (nonTreeRestTreeGaugeEquiv G hNf Λ S U y) := fun y ↦ by
      dsimp only
      rw [hρ_eq y, pairDeficit_covTreeRefField_eq R hNf U U_sm _ e, hpatch_eq y]
    calc ∫ y, restDensity G R hNf a β Λ S_nt Vc U y *
          pairDeficit R (W e)
            (touchPatch hNf Λ S_nt U (holeRestriction hNf Λ S_nt W, y) e) ∂μ_rest
        = ∫ y, (fun z ↦ restDensity G R hNf a β Λ S_nt Vc U_tg z *
            pairDeficit R (U_sm e)
              (touchPatch hNf Λ S_nt U_tg (holeRestriction hNf Λ S_nt U_sm, z) e))
            (nonTreeRestTreeGaugeEquiv G hNf Λ S U y) ∂μ_rest :=
          integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
      _ = ∫ y, restDensity G R hNf a β Λ S_nt Vc U_tg y *
            pairDeficit R (U_sm e)
              (touchPatch hNf Λ S_nt U_tg (holeRestriction hNf Λ S_nt U_sm, y) e) ∂μ_rest :=
          hmp.integral_comp' (fun z ↦ restDensity G R hNf a β Λ S_nt Vc U_tg z *
            pairDeficit R (U_sm e)
              (touchPatch hNf Λ S_nt U_tg (holeRestriction hNf Λ S_nt U_sm, z) e))

/-! ## Section 2 (NTSP2). Cell-by-cell per-link gluing bridge and core-truncated pockets -/

/-- The four boundary links of a fine plaquette as a finite set. -/
def plaqFourLinksFinset {N : Fin 4 → ℕ} (p : Plaquette4D N) : Finset (Link4D N) :=
  {(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)}

/-- The fine links with both endpoints in the two blocks of a coarse link `ℓ`. -/
def coarseLinkReadsFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) : Finset (Link4D Nf) :=
  Finset.univ.filter fun e ↦
    (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) ∧
    (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
      fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2)

/-- **`NTSP2` (`card_plaqFourLinksFinset_le`).** Every plaquette reads at most `4` links. -/
theorem card_plaqFourLinksFinset_le {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    (plaqFourLinksFinset p).card ≤ 4 :=
  Finset.card_le_four

/-- **`NTSP2` (`card_coarseLinkReadsFinset_le`).** Every coarse link reads at most `128` fine
    links. -/
theorem card_coarseLinkReadsFinset_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) :
    (coarseLinkReadsFinset hNf ℓ).card ≤ 128 := by
  have hsites := card_fineSites_of_region_le hNf
    ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))
  have hsub : coarseLinkReadsFinset hNf ℓ ⊆
      (Finset.univ.filter fun y : Site4D Nf ↦
        fineBlock4D hNf y ∈ ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))) ×ˢ
        (Finset.univ : Finset (Fin 4)) := fun e he ↦ by
    unfold coarseLinkReadsFinset at he
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_fin] at hcard
  calc (coarseLinkReadsFinset hNf ℓ).card
      ≤ (Finset.univ.filter fun y : Site4D Nf ↦
          fineBlock4D hNf y ∈ ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))).card * 4 :=
        hcard
    _ ≤ (16 * ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc)).card) * 4 :=
        Nat.mul_le_mul_right 4 hsites
    _ ≤ (16 * 2) * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 Finset.card_le_two)
    _ = 128 := by norm_num

/-- **`NTSP2` (`plaquetteDeficit_le_of_fourLinkSum`).** A plaquette's deficit is bounded
    termwise by its four links alone. -/
theorem plaquetteDeficit_le_of_fourLinkSum {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {N : Fin 4 → ℕ} (U₁ U₂ : Link4D N → G) (p : Plaquette4D N) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p) ≤
      (1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
        (1 + τ) * (16 * ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e)) := by
  classical
  let Um : Link4D N → G := fun e ↦ if e ∈ plaqFourLinksFinset p then U₁ e else U₂ e
  have hsum_nn : 0 ≤ ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e) :=
    Finset.sum_nonneg fun e _ ↦ pairDeficit_nonneg R _ _
  have hmod : ∀ e : Link4D N, pairDeficit R (U₂ e) (Um e) ≤
      ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e) := fun e ↦ by
    dsimp only [Um]
    by_cases he : e ∈ plaqFourLinksFinset p
    · simp only [he, ↓reduceIte]
      exact Finset.single_le_sum (f := fun e' ↦ pairDeficit R (U₂ e') (U₁ e'))
        (fun _ _ ↦ pairDeficit_nonneg R _ _) he
    · simp only [he, ↓reduceIte]
      rw [pairDeficit_self]
      exact hsum_nn
  have hon : ∀ e : Link4D N, e ∈ plaqFourLinksFinset p → Um e = U₁ e := fun e he ↦ by
    dsimp only [Um]
    simp only [he, ↓reduceIte]
  have h1 : (p.1, p.2.1.1) ∈ plaqFourLinksFinset p := Finset.mem_insert_self _ _
  have h2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ plaqFourLinksFinset p :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ plaqFourLinksFinset p :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h4 : (p.1, p.2.1.2) ∈ plaqFourLinksFinset p :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hcongr : plaquetteHolonomy4D Um p = plaquetteHolonomy4D U₁ p :=
    plaquetteHolonomy4D_congr_fourLinks p (hon _ h1) (hon _ h2) (hon _ h3) (hon _ h4)
  rw [← hcongr]
  exact plaquetteDeficit_le_of_linkwise R hθ hθτ hmod p

/-- **`NTSP2` (`stapledPathDeficit_le_of_readSum`).** A coarse link's stapled path deficit is
    bounded termwise by the fine links in its two blocks alone. -/
theorem stapledPathDeficit_le_of_readSum {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (U₁ U₂ : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R U₁ ℓ v ≤
      (1 + θ) * stapledPathDeficit R U₂ ℓ v +
        (1 + τ) * (112 * ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
  classical
  let Um : Link4D Nf → G := fun e ↦ if e ∈ coarseLinkReadsFinset hNf ℓ then U₁ e else U₂ e
  have hsum_nn : 0 ≤ ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e) :=
    Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg R _ _
  have hmod : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (Um e) ≤
      ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e) := fun e ↦ by
    dsimp only [Um]
    by_cases he : e ∈ coarseLinkReadsFinset hNf ℓ
    · simp only [he, ↓reduceIte]
      exact Finset.single_le_sum (f := fun e' ↦ pairDeficit R (U₂ e') (U₁ e'))
        (fun _ _ ↦ pairDeficit_nonneg R _ _) he
    · simp only [he, ↓reduceIte]
      rw [pairDeficit_self]
      exact hsum_nn
  have hcongr : stapledPathDeficit R Um ℓ v = stapledPathDeficit R U₁ ℓ v :=
    stapledPathDeficit_congr_ends R hNf ℓ (fun e he he' ↦ by
      have hmem : e ∈ coarseLinkReadsFinset hNf ℓ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, he'⟩
      dsimp only [Um]
      simp only [hmem, ↓reduceIte]) v
  rw [← hcongr]
  exact stapledPathDeficit_le_of_linkwise R hθ hθτ hsum_nn hmod ℓ v

/-- **`NTSP2` (`touchCost_le_of_termwise`).** Cell-by-cell (`O(|Λ|)`) comparison of `touchCost`
    with zero quadratic `|touch| * |N|` factor. -/
theorem touchCost_le_of_termwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U₁ U₂ : Link4D Nf → G) :
    touchCost R hNf a β Λ Vc U₁ ≤
      (1 + θ) * touchCost R hNf a β Λ Vc U₂ +
        (1 + τ) * (16 * β * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e) +
          112 * a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
  have hP : (∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p))) ≤
      (1 + θ) * ∑ p ∈ plaqTouchesRegion hNf Λ,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
        (1 + τ) * (16 * ∑ p ∈ plaqTouchesRegion hNf Λ,
          ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e)) := by
    calc (∑ p ∈ plaqTouchesRegion hNf Λ,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))
        ≤ ∑ p ∈ plaqTouchesRegion hNf Λ,
            ((1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
              (1 + τ) * (16 * ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e))) :=
          Finset.sum_le_sum fun p _ ↦ plaquetteDeficit_le_of_fourLinkSum R hθ hθτ U₁ U₂ p
      _ = (1 + θ) * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
          (1 + τ) * (16 * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ∑ e ∈ plaqFourLinksFinset p, pairDeficit R (U₂ e) (U₁ e)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ)) ≤
      (1 + θ) * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) +
        (1 + τ) * (112 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
    calc (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ))
        ≤ ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ((1 + θ) * stapledPathDeficit R U₂ ℓ (Vc ℓ) +
              (1 + τ) * (112 * ∑ e ∈ coarseLinkReadsFinset hNf ℓ,
                pairDeficit R (U₂ e) (U₁ e))) :=
          Finset.sum_le_sum fun ℓ _ ↦
            stapledPathDeficit_le_of_readSum R hNf hθ hθτ U₁ U₂ ℓ (Vc ℓ)
      _ = (1 + θ) * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) +
          (1 + τ) * (112 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold touchCost
  have h1 := mul_le_mul_of_nonneg_left hP hβ
  have h2 := mul_le_mul_of_nonneg_left hA ha
  linarith

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ hB x (Set.mem_univ x))

private lemma integral_mul_doubleSum_le_card {α ι κ : Type*} [MeasurableSpace α]
    {μ : Measure α} {ρ : α → ℝ} (s : Finset ι) (t : ι → Finset κ)
    {f : κ → α → ℝ} {c m : ℝ} (hc : 0 ≤ c)
    (hint : ∀ k : κ, Integrable (fun y ↦ ρ y * f k y) μ)
    (hm : ∀ i ∈ s, ((t i).card : ℝ) ≤ m)
    (hle : ∀ i ∈ s, ∀ k ∈ t i, ∫ y, ρ y * f k y ∂μ ≤ c) :
    ∫ y, ρ y * ∑ i ∈ s, ∑ k ∈ t i, f k y ∂μ ≤ (s.card : ℝ) * (m * c) := by
  have houter_eq : (fun y ↦ ρ y * ∑ i ∈ s, ∑ k ∈ t i, f k y) =
      fun y ↦ ∑ i ∈ s, ρ y * ∑ k ∈ t i, f k y := funext fun y ↦ Finset.mul_sum s _ (ρ y)
  have houter_int : ∀ i ∈ s, Integrable (fun y ↦ ρ y * ∑ k ∈ t i, f k y) μ := fun i _ ↦ by
    have heq : (fun y ↦ ρ y * ∑ k ∈ t i, f k y) = fun y ↦ ∑ k ∈ t i, ρ y * f k y :=
      funext fun y ↦ Finset.mul_sum (t i) _ (ρ y)
    rw [heq]
    exact MeasureTheory.integrable_finsetSum (t i) fun k _ ↦ hint k
  rw [houter_eq, MeasureTheory.integral_finsetSum s houter_int]
  calc ∑ i ∈ s, ∫ y, ρ y * ∑ k ∈ t i, f k y ∂μ
      ≤ ∑ _i ∈ s, (m * c) := Finset.sum_le_sum fun i hi ↦ by
        have hinner_eq : (fun y ↦ ρ y * ∑ k ∈ t i, f k y) =
            fun y ↦ ∑ k ∈ t i, ρ y * f k y := funext fun y ↦ Finset.mul_sum (t i) _ (ρ y)
        rw [hinner_eq, MeasureTheory.integral_finsetSum (t i) (fun k _ ↦ hint k)]
        calc ∑ k ∈ t i, ∫ y, ρ y * f k y ∂μ
            ≤ ∑ _k ∈ t i, c := Finset.sum_le_sum (hle i hi)
          _ = ((t i).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ m * c := mul_le_mul_of_nonneg_right (hm i hi) hc
    _ = (s.card : ℝ) * (m * c) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **`NTSP2` (`meanLeastGluingCost_of_perLinkMeanDistance`).** Cell-by-cell (`O(|Λ|)`) upgrade
    of Root 951: a uniform bound `η` on the remainder-weighted mean deficit of each single link
    read by `Λ` produces Root 950's bounded measurable gluing majorant `w₀` with mean
    `(1 + θ) touchCost W + (1 + τ) ((64 β |touch| + 14336 a |active|) η)`. -/
theorem meanLeastGluingCost_of_perLinkMeanDistance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G) {η : ℝ} (hη : 0 ≤ η)
    (hlink : ∀ e : Link4D Nf, readByRegion hNf Λ e →
      ∫ y, restDensity G R hNf a β Λ S Vc U y *
          pairDeficit R (W e) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e)
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    ∃ (w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ) (Bw₀ : ℝ),
      Measurable w₀ ∧ (∀ y, 0 ≤ w₀ y) ∧ (∀ y, w₀ y ≤ Bw₀) ∧
      (∀ y, ∃ x₀ : {e : Subtype S // touchHole hNf Λ S e} → G,
        gluingCost R hNf a β Λ S Vc U x₀ y ≤ w₀ y) ∧
      ∫ y, restDensity G R hNf a β Λ S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ((1 + θ) * touchCost R hNf a β Λ Vc W +
        (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          14336 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * η)) *
        ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  set μ_rest := Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G
  set d_link : Link4D Nf → ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ :=
    fun e y ↦ pairDeficit R (W e) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e)
  set t_dist : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ := fun y ↦
    16 * β * ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinksFinset p, d_link e y +
      112 * a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReadsFinset hNf ℓ, d_link e y
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hτ1 : (0 : ℝ) ≤ 1 + τ := by linarith
  have hc₁0 : 0 ≤ (1 + θ) * touchCost R hNf a β Λ Vc W :=
    mul_nonneg (by linarith) (touchCost_nonneg G R hNf ha hβ Λ Vc W)
  have hd_cont : ∀ e : Link4D Nf, Continuous (d_link e) := fun e ↦ by
    dsimp only [d_link]
    unfold pairDeficit
    exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_const.mul
      ((continuous_apply e).comp ((continuous_touchPatch hNf Λ S U).comp
        (continuous_const.prodMk continuous_id)))))
  have ht_cont : Continuous t_dist :=
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_finsetSum _ fun e _ ↦ hd_cont e)).add
      (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_finsetSum _ fun e _ ↦ hd_cont e))
  have ht_nn : ∀ y, 0 ≤ t_dist y := fun y ↦
    add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg R _ _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg R _ _))
  have hρc : Continuous (restDensity G R hNf a β Λ S Vc U) :=
    continuous_restDensity G R hNf a β Λ S Vc U
  have hwc : Continuous fun y ↦ (1 + θ) * touchCost R hNf a β Λ Vc W + (1 + τ) * t_dist y :=
    continuous_const.add (continuous_const.mul ht_cont)
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  refine ⟨fun y ↦ (1 + θ) * touchCost R hNf a β Λ Vc W + (1 + τ) * t_dist y, Bw,
    hwc.measurable, fun y ↦ add_nonneg hc₁0 (mul_nonneg hτ1 (ht_nn y)),
    fun y ↦ (Real.le_norm_self _).trans (hBw y (Set.mem_univ y)),
    fun y ↦ ⟨holeRestriction hNf Λ S W, ?_⟩, ?_⟩
  · unfold gluingCost
    exact touchCost_le_of_termwise R hNf ha hβ hθ hθτ Λ Vc
      (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y)) W
  · set I₀ := ∫ y, restDensity G R hNf a β Λ S Vc U y ∂μ_rest
    have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y ↦ (restDensity_pos G R hNf a β Λ S Vc U y).le
    have hc_nn : 0 ≤ η * I₀ := mul_nonneg hη hI₀_nn
    have hρ_int : Integrable (restDensity G R hNf a β Λ S Vc U) μ_rest :=
      integrable_of_continuous_compact hρc
    have hρd_int : ∀ e : Link4D Nf,
        Integrable (fun y ↦ restDensity G R hNf a β Λ S Vc U y * d_link e y) μ_rest :=
      fun e ↦ integrable_of_continuous_compact (hρc.mul (hd_cont e))
    have hρt_int : Integrable (fun y ↦ restDensity G R hNf a β Λ S Vc U y * t_dist y) μ_rest :=
      integrable_of_continuous_compact (hρc.mul ht_cont)
    have hP_read : ∀ p ∈ plaqTouchesRegion hNf Λ, ∀ e ∈ plaqFourLinksFinset p,
        readByRegion hNf Λ e := fun p hp e he ↦ by
      unfold plaqFourLinksFinset at he
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      exact Or.inl ⟨p, hp, he⟩
    have hA_read : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ e ∈ coarseLinkReadsFinset hNf ℓ,
        readByRegion hNf Λ e := fun ℓ hℓ e he ↦ by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
      exact Or.inr ⟨ℓ, hℓ, h1, h2⟩
    have hP_int := integral_mul_doubleSum_le_card (plaqTouchesRegion hNf Λ) plaqFourLinksFinset
      (m := 4) hc_nn hρd_int (fun p _ ↦ by exact_mod_cast card_plaqFourLinksFinset_le p)
      (fun p hp e he ↦ hlink e (hP_read p hp e he))
    have hA_int := integral_mul_doubleSum_le_card (regActiveCoarseLinks Nc Λ)
      (coarseLinkReadsFinset hNf) (m := 128) hc_nn hρd_int
      (fun ℓ _ ↦ by exact_mod_cast card_coarseLinkReadsFinset_le hNf ℓ)
      (fun ℓ hℓ e he ↦ hlink e (hA_read ℓ hℓ e he))
    have ht_int_le : ∫ y, restDensity G R hNf a β Λ S Vc U y * t_dist y ∂μ_rest ≤
        ((64 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          14336 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * η) * I₀ := by
      have hsplit : (fun y ↦ restDensity G R hNf a β Λ S Vc U y * t_dist y) = fun y ↦
          (16 * β) * (restDensity G R hNf a β Λ S Vc U y *
            ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinksFinset p, d_link e y) +
          (112 * a) * (restDensity G R hNf a β Λ S Vc U y *
            ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReadsFinset hNf ℓ, d_link e y) :=
        funext fun y ↦ by dsimp only [t_dist]; ring
      have hi1 : Integrable (fun y ↦ restDensity G R hNf a β Λ S Vc U y *
          ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinksFinset p, d_link e y) μ_rest :=
        integrable_of_continuous_compact (hρc.mul (continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun e _ ↦ hd_cont e))
      have hi2 : Integrable (fun y ↦ restDensity G R hNf a β Λ S Vc U y *
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, d_link e y) μ_rest :=
        integrable_of_continuous_compact (hρc.mul (continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun e _ ↦ hd_cont e))
      rw [hsplit, integral_add (hi1.const_mul (16 * β)) (hi2.const_mul (112 * a)),
        integral_const_mul, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hP_int (by positivity : (0 : ℝ) ≤ 16 * β)
      have h2 := mul_le_mul_of_nonneg_left hA_int (by positivity : (0 : ℝ) ≤ 112 * a)
      linarith
    have hw_split : (fun y ↦ restDensity G R hNf a β Λ S Vc U y *
        ((1 + θ) * touchCost R hNf a β Λ Vc W + (1 + τ) * t_dist y)) = fun y ↦
        ((1 + θ) * touchCost R hNf a β Λ Vc W) * restDensity G R hNf a β Λ S Vc U y +
          (1 + τ) * (restDensity G R hNf a β Λ S Vc U y * t_dist y) :=
      funext fun _ ↦ by ring
    rw [hw_split,
      integral_add (hρ_int.const_mul ((1 + θ) * touchCost R hNf a β Λ Vc W))
        (hρt_int.const_mul (1 + τ)),
      integral_const_mul, integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left ht_int_le hτ1
    dsimp only [I₀] at h3 ⊢
    linarith

/-- **`NTSP2` (`pocketMeanLeastGluingCost_of_activeCollarPerLink`).** On `nonTreeSubSlice hNf S`
    with `covTreeRefField hNf U U_sm` (for unit-tree `U_sm`), Root 950's
    `PocketMeanLeastGluingCostHyp` follows from a single per-link mean bound asked ONLY at
    active non-tree exterior-collar links `e` (since tree and hole links have deficit `0`). -/
theorem pocketMeanLeastGluingCost_of_activeCollarPerLink {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    {U_sm : Link4D Nf → G}
    (htree : ∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → U_sm e = 1)
    (hS_reads : ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
      ∀ e : Link4D Nf, readByRegion hNf P e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) → S e)
    (htc_sm : ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
      touchCost L.carrier.rep hNf a β P Vc U_sm ≤ t₀ * (P.card : ℝ))
    (hcollar : ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
      ∀ e : Link4D Nf, readByRegion hNf P e →
        nonTreeSubSlice hNf S e → ¬ linkTouchesRegion hNf P e →
        ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U y *
            pairDeficit L.carrier.rep (covTreeRefField hNf U U_sm e)
              (touchPatch hNf P (nonTreeSubSlice hNf S) U
                (holeRestriction hNf P (nonTreeSubSlice hNf S)
                  (covTreeRefField hNf U U_sm), y) e)
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U y
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G)) :
    PocketMeanLeastGluingCostHyp L hNf a β (nonTreeSubSlice hNf S) Vc U K Ω_seed C₁ := by
  unfold PocketMeanLeastGluingCostHyp
  intro P hPc hPm
  set S_nt := nonTreeSubSlice hNf S
  set W := covTreeRefField hNf U U_sm
  have htcW : touchCost L.carrier.rep hNf a β P Vc W ≤ t₀ * (P.card : ℝ) := by
    rw [touchCost_covTreeRefField_eq L.carrier.rep hNf a β P Vc U U_sm]
    exact htc_sm P hPc hPm
  have hI0 : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S_nt Vc U y).le
  have hlink : ∀ e : Link4D Nf, readByRegion hNf P e →
      ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
          pairDeficit L.carrier.rep (W e)
            (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e)
        ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} ↦ probHaar G) := by
    intro e he
    by_cases htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hzero : (fun y : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} → G ↦
          restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
            pairDeficit L.carrier.rep (W e)
              (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e)) = fun _ ↦ 0 :=
        funext fun y ↦ by
          rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf P S U
            htree y e (Or.inl htr), mul_zero]
      rw [hzero, integral_zero]
      exact mul_nonneg hη hI0
    · have hSe : S e := hS_reads P hPc hPm e he htr
      by_cases htouch : linkTouchesRegion hNf P e
      · have hzero : (fun y : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} → G ↦
            restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
              pairDeficit L.carrier.rep (W e)
                (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e)) = fun _ ↦ 0 :=
          funext fun y ↦ by
            rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf P S
              U htree y e (Or.inr ⟨hSe, htouch⟩), mul_zero]
        rw [hzero, integral_zero]
        exact mul_nonneg hη hI0
      · exact hcollar P hPc hPm e he ⟨hSe, htr⟩ htouch
  obtain ⟨w₀, Bw₀, hw₀_m, hw₀_nn, hw₀_b, hfill, hint⟩ :=
    meanLeastGluingCost_of_perLinkMeanDistance G L.carrier.rep hNf ha hβ hθ hθτ P S_nt Vc U W hη
      hlink
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have htc0 : 0 ≤ touchCost L.carrier.rep hNf a β P Vc W :=
    touchCost_nonneg G L.carrier.rep hNf ha hβ P Vc W
  have hn1 : (1 : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hPm.mono Finset.inter_subset_left)
  have hT : ((plaqTouchesRegion hNf P).card : ℝ) ≤ 384 * (P.card : ℝ) := by
    exact_mod_cast card_plaqTouchesRegion_le hNf P
  have hA : ((regActiveCoarseLinks Nc P).card : ℝ) ≤ 8 * (P.card : ℝ) := by
    exact_mod_cast card_regActiveCoarseLinks_le Nc P
  have hκ0 : (0 : ℝ) ≤ 64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ) := by positivity
  have hκ : (64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η ≤
      ((24576 * β + 114688 * a) * η) * (P.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 64 * β)
    have h2 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 14336 * a)
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hη
    linarith
  have h0 : 0 ≤ (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W :=
    mul_nonneg (by linarith) htc0
  have h00 : 0 ≤ (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) :=
    mul_nonneg (by linarith) (mul_nonneg hκ0 hη)
  refine ⟨w₀, Bw₀, (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
      (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
        14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) + γ,
    hw₀_m, hw₀_nn, hw₀_b, by linarith, hfill, ?_, ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left htcW (by linarith : (0 : ℝ) ≤ 1 + θ)
    have h5 : γ ≤ γ * (P.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn1 hγ.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ (P.card : ℝ))
    have h7 := mul_le_mul_of_nonneg_left hκ (by linarith : (0 : ℝ) ≤ 1 + τ)
    linarith
  · exact hint.trans (mul_le_mul_of_nonneg_right (by linarith) hI0)

/-- Core-truncated bad-cell event family: agrees with `bad` inside `Ω_core` and is empty outside
    `Ω_core`, preventing connected pockets from escaping the interior of a local slice `S`. -/
def coreBadFamily {Ω : Type*} {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (Ω_core : Finset (Site4D Nc)) (bad : Site4D Nc → Set Ω) (z : Site4D Nc) : Set Ω :=
  if z ∈ Ω_core then bad z else ∅

/-- **`NTSP2` (`measurableSet_coreBadFamily`).** Measurability of `coreBadFamily`. -/
theorem measurableSet_coreBadFamily {Ω : Type*} [MeasurableSpace Ω] {Nc : Fin 4 → ℕ}
    [DecidableEq (Site4D Nc)] (Ω_core : Finset (Site4D Nc)) (bad : Site4D Nc → Set Ω)
    (hbad : ∀ z, MeasurableSet (bad z)) (z : Site4D Nc) :
    MeasurableSet (coreBadFamily Ω_core bad z) := by
  unfold coreBadFamily
  by_cases hz : z ∈ Ω_core
  · simp only [hz, ↓reduceIte]
    exact hbad z
  · simp only [hz, ↓reduceIte]
    exact MeasurableSet.empty

/-- **`NTSP2` (`closedBadPocketEvent_coreBadFamily_eq_empty_of_not_subset`).** Any pocket `P` not
    contained in `Ω_core` has empty `closedBadPocketEvent` under `coreBadFamily`. -/
theorem closedBadPocketEvent_coreBadFamily_eq_empty_of_not_subset {Ω : Type*} {Nc : Fin 4 → ℕ}
    [DecidableEq (Site4D Nc)] (Ω_core : Finset (Site4D Nc)) (bad : Site4D Nc → Set Ω)
    (K : ℕ) {P : Finset (Site4D Nc)} (hnot : ¬ P ⊆ Ω_core) :
    closedBadPocketEvent (coreBadFamily Ω_core bad) K P = ∅ := by
  rw [Finset.not_subset] at hnot
  obtain ⟨z, hzP, hznot⟩ := hnot
  ext ω
  simp only [closedBadPocketEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hbadz := h.1 z hzP
  unfold coreBadFamily at hbadz
  simp only [hznot, ↓reduceIte, Set.mem_empty_iff_false] at hbadz

/-- **`NTSP2` (`cellBad_subset_existsConnectedCoreBad_one`).** Every bad cell `y ∈ Ω_core` forms
    a size-`1` `K`-connected pocket of `coreBadFamily Ω_core bad` meeting `{y}`. -/
theorem cellBad_subset_existsConnectedCoreBad_one {Ω : Type*} {Nc : Fin 4 → ℕ}
    [DecidableEq (Site4D Nc)] (Ω_core : Finset (Site4D Nc)) (bad : Site4D Nc → Set Ω)
    (K : ℕ) {y : Site4D Nc} (hy : y ∈ Ω_core) :
    bad y ⊆ existsConnectedBadPocketSection (coreBadFamily Ω_core bad) K {y} 1 := by
  intro ω hω
  refine ⟨{y}, ?_, by simp, ⟨y, by simp⟩, fun z hz ↦ ?_⟩
  · intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact ⟨[y], List.cons_ne_nil y [], trivial,
      fun u hu ↦ Finset.mem_singleton.mpr (List.mem_singleton.mp hu), rfl, rfl⟩
  · rw [Finset.mem_singleton.mp hz]
    unfold coreBadFamily
    simp only [hy, ↓reduceIte]
    exact hω

/-- **`NTSP2` (`singleton_cellBad_stepSetCondExpect_le`).** On ANY wide slice `S` containing the
    non-tree links read by `{y₀}`, a per-link active-collar mean bound `≤ η` for the singleton
    pocket `{y₀}` bounds the one-rung conditional weight of `{y₀}` being bad by `2 * q₀`, with
    zero connected-pocket summation, zero geometric-series side condition, and zero dependence on
    `|S|` or on `U` outside `S`. -/
theorem singleton_cellBad_stepSetCondExpect_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G)
    (y₀ : Site4D Nc) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    {U_sm : Link4D Nf → G}
    (htree : ∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → U_sm e = 1)
    (hS_reads : ∀ e : Link4D Nf,
      readByRegion hNf {y₀} e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) → S e)
    (htc_sm : touchCost L.carrier.rep hNf a β {y₀} Vc U_sm ≤ t₀)
    (hcollar : ∀ U' : Link4D Nf → G,
      ∀ e : Link4D Nf, readByRegion hNf {y₀} e →
        nonTreeSubSlice hNf S e → ¬ linkTouchesRegion hNf {y₀} e →
        ∫ y, restDensity G L.carrier.rep hNf a β {y₀} (nonTreeSubSlice hNf S) Vc U' y *
            pairDeficit L.carrier.rep (covTreeRefField hNf U' U_sm e)
              (touchPatch hNf {y₀} (nonTreeSubSlice hNf S) U'
                (holeRestriction hNf {y₀} (nonTreeSubSlice hNf S)
                  (covTreeRefField hNf U' U_sm), y) e)
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf {y₀} (nonTreeSubSlice hNf S) e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G L.carrier.rep hNf a β {y₀} (nonTreeSubSlice hNf S) Vc U' y
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf {y₀} (nonTreeSubSlice hNf S) e} ↦ probHaar G))
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y₀}.indicator
          fun _ ↦ (1 : ℝ)) Vc U ≤
      2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128) := by
  classical
  set bad : Site4D Nc → Set (Link4D Nf → G) :=
    fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}
  have hbad_m : MeasurableSet (bad y₀) := measurableSet_badCellSection L hNf δ_f δ_w Vc y₀
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hbnd : ∀ V' : Link4D Nf → G,
      |(bad y₀).indicator (fun _ ↦ (1 : ℝ)) V'| ≤ 1 := fun V' ↦ by
    by_cases h : V' ∈ bad y₀ <;> simp [h]
  refine stepSetCondExpect_le_of_nonTreeSubSlice_uniform G hNf hs_c a β S
    (measurable_const.indicator hbad_m) (B := 1) hbnd Vc (fun U' ↦ ?_) U
  set S_nt := nonTreeSubSlice hNf S
  set W := covTreeRefField hNf U' U_sm
  have htcW : touchCost L.carrier.rep hNf a β {y₀} Vc W ≤
      t₀ * (({y₀} : Finset (Site4D Nc)).card : ℝ) := by
    rw [touchCost_covTreeRefField_eq L.carrier.rep hNf a β {y₀} Vc U' U_sm,
      Finset.card_singleton, Nat.cast_one, mul_one]
    exact htc_sm
  have hI0 : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β {y₀} S_nt Vc U' y
      ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf {y₀} S_nt e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β {y₀} S_nt Vc U' y).le
  have hlink : ∀ e : Link4D Nf, readByRegion hNf {y₀} e →
      ∫ y, restDensity G L.carrier.rep hNf a β {y₀} S_nt Vc U' y *
          pairDeficit L.carrier.rep (W e)
            (touchPatch hNf {y₀} S_nt U' (holeRestriction hNf {y₀} S_nt W, y) e)
        ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf {y₀} S_nt e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G L.carrier.rep hNf a β {y₀} S_nt Vc U' y
        ∂(Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf {y₀} S_nt e} ↦ probHaar G) := by
    intro e he
    by_cases htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hzero : (fun y : {e : Subtype S_nt // ¬ touchHole hNf {y₀} S_nt e} → G ↦
          restDensity G L.carrier.rep hNf a β {y₀} S_nt Vc U' y *
            pairDeficit L.carrier.rep (W e)
              (touchPatch hNf {y₀} S_nt U' (holeRestriction hNf {y₀} S_nt W, y) e)) =
          fun _ ↦ 0 :=
        funext fun y ↦ by
          rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf {y₀}
            S U' htree y e (Or.inl htr), mul_zero]
      rw [hzero, integral_zero]
      exact mul_nonneg hη hI0
    · have hSe : S e := hS_reads e he htr
      by_cases htouch : linkTouchesRegion hNf {y₀} e
      · have hzero : (fun y : {e : Subtype S_nt // ¬ touchHole hNf {y₀} S_nt e} → G ↦
            restDensity G L.carrier.rep hNf a β {y₀} S_nt Vc U' y *
              pairDeficit L.carrier.rep (W e)
                (touchPatch hNf {y₀} S_nt U' (holeRestriction hNf {y₀} S_nt W, y) e)) =
            fun _ ↦ 0 :=
          funext fun y ↦ by
            rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf
              {y₀} S U' htree y e (Or.inr ⟨hSe, htouch⟩), mul_zero]
        rw [hzero, integral_zero]
        exact mul_nonneg hη hI0
      · exact hcollar U' e he ⟨hSe, htr⟩ htouch
  have hev_eq : allBadEvent bad {y₀} = bad y₀ := by
    ext V'
    simp only [allBadEvent, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
  have hall := allBad_stepSetCondExpect_le_of_perLinkMeanDistance L hNf ha hβ hδf hgap hM hMε
    hθ hθτ S_nt Vc U' {y₀} (Finset.singleton_nonempty y₀) hη hγ hC W htcW hlink
  rw [hev_eq, Finset.card_singleton, pow_one] at hall
  exact hall

/-- **`NTSP2` (`wideSlice_corePocket_cellBad_stepSetCondExpect_le`).** On ANY wide slice `S`
    containing the non-tree links read by `Ω_core`, a per-link active-collar mean bound `≤ η` for
    connected pockets `P ⊆ Ω_core` bounds the one-rung conditional weight of every single bad
    cell `y ∈ Ω_core` independently of `|S|` and independently of `U` outside `S`. -/
theorem wideSlice_corePocket_cellBad_stepSetCondExpect_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G)
    (Ω_core : Finset (Site4D Nc)) (K : ℕ) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    {U_sm : Link4D Nf → G}
    (htree : ∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → U_sm e = 1)
    (hS_core : ∀ P : Finset (Site4D Nc), P ⊆ Ω_core →
      ∀ e : Link4D Nf, readByRegion hNf P e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) → S e)
    (htc_sm : ∀ P : Finset (Site4D Nc), P ⊆ Ω_core → IsStepConnected4D K P → P.Nonempty →
      touchCost L.carrier.rep hNf a β P Vc U_sm ≤ t₀ * (P.card : ℝ))
    (hcollar : ∀ (U' : Link4D Nf → G) (P : Finset (Site4D Nc)),
      P ⊆ Ω_core → IsStepConnected4D K P → P.Nonempty →
      ∀ e : Link4D Nf, readByRegion hNf P e →
        nonTreeSubSlice hNf S e → ¬ linkTouchesRegion hNf P e →
        ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U' y *
            pairDeficit L.carrier.rep (covTreeRefField hNf U' U_sm e)
              (touchPatch hNf P (nonTreeSubSlice hNf S) U'
                (holeRestriction hNf P (nonTreeSubSlice hNf S)
                  (covTreeRefField hNf U' U_sm), y) e)
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U' y
          ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
            ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G))
    (_hq_half : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ≤ 1 / 2)
    {y₀ : Site4D Nc} (hy₀ : y₀ ∈ Ω_core) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y₀}.indicator
          fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128))) := by
  have hsub : ({y₀} : Finset (Site4D Nc)) ⊆ Ω_core := Finset.singleton_subset_iff.mpr hy₀
  have hconn : IsStepConnected4D K ({y₀} : Finset (Site4D Nc)) := by
    intro a₁ ha₁ b₁ hb₁
    rw [Finset.mem_singleton.mp ha₁, Finset.mem_singleton.mp hb₁]
    exact ⟨[y₀], List.cons_ne_nil y₀ [], trivial,
      fun u hu ↦ Finset.mem_singleton.mpr (List.mem_singleton.mp hu), rfl, rfl⟩
  have htc1 : touchCost L.carrier.rep hNf a β {y₀} Vc U_sm ≤ t₀ := by
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using
      htc_sm {y₀} hsub hconn (Finset.singleton_nonempty y₀)
  have h1 := singleton_cellBad_stepSetCondExpect_le L hNf ha hβ hδf hgap hM hMε hθ hθτ S Vc y₀
    hη hγ hC htree (hS_core {y₀} hsub) htc1
    (fun U' ↦ hcollar U' {y₀} hsub hconn (Finset.singleton_nonempty y₀)) U
  set q₀ : ℝ :=
    (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
      Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
        min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
      ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128
  have hq0_nn : 0 ≤ 2 * q₀ := by
    have hd_pos : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
    positivity
  have hK1 : (1 : ℝ) ≤ 2 * (((2 * K + 1) ^ 8 : ℕ) : ℝ) := by
    have hpos : 1 ≤ (2 * K + 1) ^ 8 := Nat.one_le_pow 8 (2 * K + 1) (Nat.succ_pos _)
    have hpos_r : (1 : ℝ) ≤ (((2 * K + 1) ^ 8 : ℕ) : ℝ) := by exact_mod_cast hpos
    linarith
  calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y₀}.indicator
          fun _ ↦ (1 : ℝ)) Vc U
      ≤ 1 * (2 * q₀) := by rw [one_mul]; exact h1
    _ ≤ (2 * (((2 * K + 1) ^ 8 : ℕ) : ℝ)) * (2 * q₀) :=
        mul_le_mul_of_nonneg_right hK1 hq0_nn
    _ = 2 * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀)) := by ring

/-! ## Section 3 (NTSP3). Punctured-lattice fixed-threshold retention (16.45) & local split -/

/-- **`NTSP3` (`plaqTouchesRegion_singleton_disjoint_of_dist_ge_two`).** At any block `z` with
    `2 ≤ siteInfDist p z` for all `p ∈ P_del`, `100%` of the touching plaquettes of `{z}` are
    disjoint from `plaqTouchesRegion hNf P_del` (retained in `restFactor P_del`). -/
theorem plaqTouchesRegion_singleton_disjoint_of_dist_ge_two {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (P_del : Finset (Site4D Nc)) {z : Site4D Nc}
    (hdist : ∀ p ∈ P_del, 2 ≤ siteInfDist p z) :
    Disjoint (plaqTouchesRegion hNf P_del) (plaqTouchesRegion hNf {z}) := by
  refine Finset.disjoint_left.mpr fun pl hPd hz ↦ ?_
  obtain ⟨_, hPdc⟩ := Finset.mem_filter.mp hPd
  obtain ⟨_, hzc⟩ := Finset.mem_filter.mp hz
  have hax_le1 : ∀ (x : Site4D Nf) (μ : Fin 4),
      torusCoordDist (Nf μ) (x μ) (shiftSite4D x μ μ) ≤ 1 := fun x μ ↦
    (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (Nf ρ) (x ρ) (shiftSite4D x μ ρ))
      (Finset.mem_univ μ)).trans (siteInfDist_shiftSite4D_le_one x μ)
  set C4 : Finset (Site4D Nf) :=
    {pl.1, shiftSite4D pl.1 pl.2.1.1, shiftSite4D pl.1 pl.2.1.2,
      shiftSite4D (shiftSite4D pl.1 pl.2.1.1) pl.2.1.2}
  have hne : pl.2.1.1 ≠ pl.2.1.2 := ne_of_lt pl.2.2
  have hC4_fine : ∀ c₁ ∈ C4, ∀ c₂ ∈ C4, siteInfDist c₁ c₂ ≤ 1 := by
    intro c₁ hc₁ c₂ hc₂
    unfold siteInfDist
    refine Finset.sup_le fun ν _ ↦ ?_
    have htc_self : ∀ (M : ℕ) (u : ZMod M), torusCoordDist M u u = 0 := fun M u ↦ by
      unfold torusCoordDist; simp
    have htc_symm : ∀ (M : ℕ) (u v : ZMod M), torusCoordDist M u v = torusCoordDist M v u :=
      fun _ _ _ ↦ min_comm _ _
    have hsh_ne : ∀ (x : Site4D Nf) (μ : Fin 4), ν ≠ μ → shiftSite4D x μ ν = x ν :=
      fun x μ h ↦ by simp [shiftSite4D, h]
    have hcoord : ∀ c ∈ C4,
        c ν = pl.1 ν ∨
          (ν = pl.2.1.1 ∧ c ν = shiftSite4D pl.1 pl.2.1.1 ν) ∨
          (ν = pl.2.1.2 ∧ c ν = shiftSite4D pl.1 pl.2.1.2 ν) := by
      intro c hc
      dsimp only [C4] at hc
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · by_cases h : ν = pl.2.1.1
        · exact Or.inr (Or.inl ⟨h, rfl⟩)
        · rw [hsh_ne _ _ h]; exact Or.inl rfl
      · by_cases h : ν = pl.2.1.2
        · exact Or.inr (Or.inr ⟨h, rfl⟩)
        · rw [hsh_ne _ _ h]; exact Or.inl rfl
      · by_cases h2 : ν = pl.2.1.2
        · rw [shiftSite4D_comm pl.1 hne]
          have hsh_eq : shiftSite4D (shiftSite4D pl.1 pl.2.1.2) pl.2.1.1 ν =
              shiftSite4D pl.1 pl.2.1.2 ν := by
            have hne' : ν ≠ pl.2.1.1 := h2 ▸ hne.symm
            exact hsh_ne _ _ hne'
          exact Or.inr (Or.inr ⟨h2, hsh_eq⟩)
        · rw [hsh_ne _ _ h2]
          by_cases h1' : ν = pl.2.1.1
          · exact Or.inr (Or.inl ⟨h1', rfl⟩)
          · rw [hsh_ne _ _ h1']; exact Or.inl rfl
    rcases hcoord c₁ hc₁ with h1c | ⟨hEq1, h1c⟩ | ⟨hEq1, h1c⟩ <;>
      rcases hcoord c₂ hc₂ with h2c | ⟨hEq2, h2c⟩ | ⟨hEq2, h2c⟩
    · rw [h1c, h2c, htc_self]; exact Nat.zero_le 1
    · subst hEq2; rw [h1c, h2c]; exact hax_le1 pl.1 _
    · subst hEq2; rw [h1c, h2c]; exact hax_le1 pl.1 _
    · subst hEq1; rw [h1c, h2c, htc_symm]; exact hax_le1 pl.1 _
    · rw [h1c, h2c, htc_self]; exact Nat.zero_le 1
    · exact absurd (hEq1.symm.trans hEq2) hne
    · subst hEq1; rw [h1c, h2c, htc_symm]; exact hax_le1 pl.1 _
    · exact absurd (hEq1.symm.trans hEq2) hne.symm
    · rw [h1c, h2c, htc_self]; exact Nat.zero_le 1
  obtain ⟨c₁, hc₁C, hc₁Pd⟩ : ∃ c₁ ∈ C4, fineBlock4D hNf c₁ ∈ P_del := by
    rcases hPdc with h | h | h | h
    · exact ⟨pl.1, by dsimp [C4]; simp, h⟩
    · exact ⟨shiftSite4D pl.1 pl.2.1.1, by dsimp [C4]; simp, h⟩
    · exact ⟨shiftSite4D pl.1 pl.2.1.2, by dsimp [C4]; simp, h⟩
    · exact ⟨shiftSite4D (shiftSite4D pl.1 pl.2.1.1) pl.2.1.2, by dsimp [C4]; simp, h⟩
  obtain ⟨c₂, hc₂C, hc₂z⟩ : ∃ c₂ ∈ C4, fineBlock4D hNf c₂ = z := by
    rcases hzc with h | h | h | h
    · exact ⟨pl.1, by dsimp [C4]; simp, Finset.mem_singleton.mp h⟩
    · exact ⟨shiftSite4D pl.1 pl.2.1.1, by dsimp [C4]; simp, Finset.mem_singleton.mp h⟩
    · exact ⟨shiftSite4D pl.1 pl.2.1.2, by dsimp [C4]; simp, Finset.mem_singleton.mp h⟩
    · exact ⟨shiftSite4D (shiftSite4D pl.1 pl.2.1.1) pl.2.1.2, by dsimp [C4]; simp,
        Finset.mem_singleton.mp h⟩
  have hle1 : siteInfDist (fineBlock4D hNf c₁) (fineBlock4D hNf c₂) ≤ 1 := by
    have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf c₁ c₂
    have hf := hC4_fine c₁ hc₁C c₂ hc₂C
    omega
  rw [hc₂z] at hle1
  have hge2 := hdist (fineBlock4D hNf c₁) hc₁Pd
  omega

/-- **`NTSP3` (`regActiveCoarseLinks_singleton_disjoint_of_dist_ge_two`).** At any block `z` with
    `2 ≤ siteInfDist p z` for all `p ∈ P_del`, all `8` active coarse links of `{z}` are disjoint
    from `regActiveCoarseLinks Nc P_del` (retained in `restFactor P_del`). -/
theorem regActiveCoarseLinks_singleton_disjoint_of_dist_ge_two {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (P_del : Finset (Site4D Nc)) {z : Site4D Nc}
    (hdist : ∀ p ∈ P_del, 2 ≤ siteInfDist p z) :
    Disjoint (regActiveCoarseLinks Nc P_del) (regActiveCoarseLinks Nc {z}) := by
  refine Finset.disjoint_left.mpr fun ℓ hPd hz ↦ ?_
  simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hPd hz
  rcases hz with rfl | hshz
  · rcases hPd with h1 | h2
    · have := hdist ℓ.1 h1
      simp [siteInfDist_self] at this
    · have hge := hdist (shiftSite4D ℓ.1 ℓ.2) h2
      rw [siteInfDist_symm] at hge
      have hle := siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
      omega
  · rcases hPd with h1 | h2
    · have hge := hdist ℓ.1 h1
      rw [← hshz] at hge
      have hle := siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
      omega
    · rw [hshz] at h2
      have := hdist z h2
      simp [siteInfDist_self] at this

/-- **`NTSP3` (`intraBlockPlaqs_disjoint_plaqTouchesRegion`).** Every fine plaquette whose four
    corners lie inside an undeleted block `z ∉ P_del` is retained in
    `(plaqTouchesRegion hNf P_del)ᶜ` (even when `siteInfDist P_del z = 1`). -/
theorem intraBlockPlaqs_disjoint_plaqTouchesRegion {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (P_del : Finset (Site4D Nc)) {z : Site4D Nc}
    (hz : z ∉ P_del) {p : Plaquette4D Nf}
    (h0 : fineBlock4D hNf p.1 = z)
    (h1 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) = z)
    (h2 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) = z)
    (h3 : fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) = z) :
    p ∈ (plaqTouchesRegion hNf P_del)ᶜ := by
  rw [Finset.mem_compl]
  intro hmem
  obtain ⟨_, hc⟩ := Finset.mem_filter.mp hmem
  rw [h0, h1, h2, h3] at hc
  rcases hc with h | h | h | h <;> exact hz h

/-- **`NTSP3` (`dominoPlaqs_and_coarseLink_disjoint_of_both_outside`).** For any coarse link
    `ℓ = (z, μ)` with both endpoints `z, shiftSite4D z μ ∉ P_del`, `ℓ` is retained in
    `(regActiveCoarseLinks Nc P_del)ᶜ`, and every fine plaquette whose four corners lie in the
    two-block domino `{z, shiftSite4D z μ}` is retained in `(plaqTouchesRegion hNf P_del)ᶜ`. -/
theorem dominoPlaqs_and_coarseLink_disjoint_of_both_outside {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (P_del : Finset (Site4D Nc)) (ℓ : Link4D Nc)
    (hz1 : ℓ.1 ∉ P_del) (hz2 : shiftSite4D ℓ.1 ℓ.2 ∉ P_del) :
    ℓ ∈ (regActiveCoarseLinks Nc P_del)ᶜ ∧
    ∀ p : Plaquette4D Nf,
      (fineBlock4D hNf p.1 = ℓ.1 ∨ fineBlock4D hNf p.1 = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) =
          shiftSite4D ℓ.1 ℓ.2) →
      p ∈ (plaqTouchesRegion hNf P_del)ᶜ := by
  refine ⟨?_, fun p c0 c1 c2 c3 ↦ ?_⟩
  · rw [Finset.mem_compl]
    intro hmem
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with h | h
    · exact hz1 h
    · exact hz2 h
  · rw [Finset.mem_compl]
    intro hmem
    obtain ⟨_, hc⟩ := Finset.mem_filter.mp hmem
    rcases hc with h | h | h | h
    · rcases c0 with e | e <;> rw [e] at h <;> [exact hz1 h; exact hz2 h]
    · rcases c1 with e | e <;> rw [e] at h <;> [exact hz1 h; exact hz2 h]
    · rcases c2 with e | e <;> rw [e] at h <;> [exact hz1 h; exact hz2 h]
    · rcases c3 with e | e <;> rw [e] at h <;> [exact hz1 h; exact hz2 h]

/-- **`NTSP3` (`restFactor_union_disjoint_factorization`).** Fixed-threshold (`16.45`) touch-split
    factorization on an already-punctured lattice: whenever `P_del` and `Q` have disjoint touching
    plaquettes and disjoint active coarse links (e.g. `2 ≤ siteInfDist P_del Q`), `restFactor P_del`
    factors into `exp(β d |touch(Q)|) * touchFactor Q * restFactor (P_del ∪ Q)` with zero loss of
    gain. -/
theorem restFactor_union_disjoint_factorization (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (P_del Q : Finset (Site4D Nc))
    (hdisj_plaq : Disjoint (plaqTouchesRegion hNf P_del) (plaqTouchesRegion hNf Q))
    (hdisj_act : Disjoint (regActiveCoarseLinks Nc P_del) (regActiveCoarseLinks Nc Q))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    restFactor G R hNf a β P_del Vc U =
      Real.exp (β * (d : ℝ) * ((plaqTouchesRegion hNf Q).card : ℝ)) *
        touchFactor G R hNf a β Q Vc U *
        restFactor G R hNf a β (P_del ∪ Q) Vc U := by
  classical
  have hact_un : regActiveCoarseLinks Nc (P_del ∪ Q) =
      regActiveCoarseLinks Nc P_del ∪ regActiveCoarseLinks Nc Q := by
    ext ℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  have hplaq_un : plaqTouchesRegion hNf (P_del ∪ Q) =
      plaqTouchesRegion hNf P_del ∪ plaqTouchesRegion hNf Q := by
    ext p
    simp only [plaqTouchesRegion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  have hact_part : (regActiveCoarseLinks Nc P_del)ᶜ =
      regActiveCoarseLinks Nc Q ∪ (regActiveCoarseLinks Nc (P_del ∪ Q))ᶜ := by
    ext ℓ
    rw [hact_un, Finset.mem_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_union]
    have hd : ¬ (ℓ ∈ regActiveCoarseLinks Nc P_del ∧ ℓ ∈ regActiveCoarseLinks Nc Q) :=
      fun h ↦ Finset.disjoint_left.mp hdisj_act h.1 h.2
    tauto
  have hact_disj : Disjoint (regActiveCoarseLinks Nc Q)
      (regActiveCoarseLinks Nc (P_del ∪ Q))ᶜ := by
    refine Finset.disjoint_left.mpr fun ℓ hQ hc ↦ ?_
    rw [hact_un, Finset.mem_compl, Finset.mem_union] at hc
    exact hc (Or.inr hQ)
  have hplaq_part : (plaqTouchesRegion hNf P_del)ᶜ =
      plaqTouchesRegion hNf Q ∪ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ := by
    ext p
    rw [hplaq_un, Finset.mem_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_union]
    have hd : ¬ (p ∈ plaqTouchesRegion hNf P_del ∧ p ∈ plaqTouchesRegion hNf Q) :=
      fun h ↦ Finset.disjoint_left.mp hdisj_plaq h.1 h.2
    tauto
  have hplaq_disj : Disjoint (plaqTouchesRegion hNf Q)
      (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ := by
    refine Finset.disjoint_left.mpr fun p hQ hc ↦ ?_
    rw [hplaq_un, Finset.mem_compl, Finset.mem_union] at hc
    exact hc (Or.inr hQ)
  unfold restFactor touchFactor
  rw [hact_part, Finset.prod_union hact_disj, hplaq_part, Finset.sum_union hplaq_disj]
  have hdef : β * (d : ℝ) * ((plaqTouchesRegion hNf Q).card : ℝ) +
      (-(β * ∑ p ∈ plaqTouchesRegion hNf Q,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) +
      β * ∑ p ∈ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ,
        charPlaq G R (plaquetteHolonomy4D U p) =
      β * (∑ p ∈ plaqTouchesRegion hNf Q, charPlaq G R (plaquetteHolonomy4D U p) +
        ∑ p ∈ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ,
          charPlaq G R (plaquetteHolonomy4D U p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  calc (∏ ℓ ∈ regActiveCoarseLinks Nc Q, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
          (∏ ℓ ∈ (regActiveCoarseLinks Nc (P_del ∪ Q))ᶜ,
            stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
          Real.exp (β * (∑ p ∈ plaqTouchesRegion hNf Q, charPlaq G R (plaquetteHolonomy4D U p) +
            ∑ p ∈ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ, charPlaq G R (plaquetteHolonomy4D U p)))
      = (∏ ℓ ∈ regActiveCoarseLinks Nc Q, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
          (∏ ℓ ∈ (regActiveCoarseLinks Nc (P_del ∪ Q))ᶜ,
            stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
          (Real.exp (β * (d : ℝ) * ((plaqTouchesRegion hNf Q).card : ℝ)) *
            Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Q,
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) *
            Real.exp (β * ∑ p ∈ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ,
              charPlaq G R (plaquetteHolonomy4D U p))) := by
        rw [← Real.exp_add, ← Real.exp_add, hdef]
    _ = Real.exp (β * (d : ℝ) * ((plaqTouchesRegion hNf Q).card : ℝ)) *
          ((∏ ℓ ∈ regActiveCoarseLinks Nc Q, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
            Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Q,
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))) *
          ((∏ ℓ ∈ (regActiveCoarseLinks Nc (P_del ∪ Q))ᶜ,
            stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
            Real.exp (β * ∑ p ∈ (plaqTouchesRegion hNf (P_del ∪ Q))ᶜ,
              charPlaq G R (plaquetteHolonomy4D U p))) := by ring

/-- Fubini product-Haar equivalence splitting the remainder variables of `S` off `Λ` into a
    local punctured-annulus link predicate `L_loc` and its exterior complement. -/
def restSplitEquiv (G : Type*) [MeasurableSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S]
    (L_loc : {e : Subtype S // ¬ touchHole hNf Λ S e} → Prop) [DecidablePred L_loc] :
    ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) ≃ᵐ
      ({i // L_loc i} → G) × ({i // ¬ L_loc i} → G) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ G) L_loc

/-- **`NTSP3` (`measurePreserving_restSplitEquiv`).** `restSplitEquiv` preserves product Haar
    measure. -/
theorem measurePreserving_restSplitEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S]
    (L_loc : {e : Subtype S // ¬ touchHole hNf Λ S e} → Prop) [DecidablePred L_loc] :
    MeasurePreserving (restSplitEquiv G hNf Λ S L_loc)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)
      ((Measure.pi fun _ : {i // L_loc i} ↦ probHaar G).prod
        (Measure.pi fun _ : {i // ¬ L_loc i} ↦ probHaar G)) :=
  MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) L_loc

/-- **`NTSP3` (`restDensity_perLink_le_of_localSplit_goodShare`).** Splitting the remainder into
    a fixed-size local punctured annulus `L_loc` and its exterior `¬ L_loc`: if a measurable good
    exterior collar event `Gd_ext` carries mass fraction `1 - q_ext` and at every `y_ext ∈ Gd_ext`
    the local conditional mean of `pairDeficit` on `L_loc` is at most `η_loc`, then the global
    remainder per-link expectation satisfies `≤ (η_loc + 2 d * q_ext) * ∫ restDensity`. -/
theorem restDensity_perLink_le_of_localSplit_goodShare (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U W : Link4D Nf → G)
    (L_loc : {e : Subtype S // ¬ touchHole hNf Λ S e} → Prop) [DecidablePred L_loc]
    (e₀ : Link4D Nf)
    {Gd_ext : Set ({i // ¬ L_loc i} → G)} (hGd_m : MeasurableSet Gd_ext)
    {η_loc q_ext : ℝ} (hη_nn : 0 ≤ η_loc)
    (hbad_ext :
      ∫ y_ext, Gd_extᶜ.indicator
          (fun z ↦ ∫ y_loc,
            restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, z))
              ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G)) y_ext
        ∂(Measure.pi fun _ : {i // ¬ L_loc i} ↦ probHaar G) ≤
      q_ext * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G))
    (hloc : ∀ y_ext ∈ Gd_ext,
      ∫ y_loc, restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, y_ext)) *
          pairDeficit R (W e₀)
            (touchPatch hNf Λ S U
              (holeRestriction hNf Λ S W, glueSplit L_loc (y_loc, y_ext)) e₀)
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G) ≤
      η_loc * ∫ y_loc, restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, y_ext))
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G)) :
    ∫ y, restDensity G R hNf a β Λ S Vc U y *
        pairDeficit R (W e₀) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀)
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
    (η_loc + 2 * (d : ℝ) * q_ext) * ∫ y, restDensity G R hNf a β Λ S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  set μ_rest := Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G
  set μ_loc := Measure.pi fun _ : {i // L_loc i} ↦ probHaar G
  set μ_ext := Measure.pi fun _ : {i // ¬ L_loc i} ↦ probHaar G
  set ρ := restDensity G R hNf a β Λ S Vc U
  set f : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ :=
    fun y ↦ pairDeficit R (W e₀) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀)
  have hρ_c : Continuous ρ := continuous_restDensity G R hNf a β Λ S Vc U
  have hf_c : Continuous f := by
    dsimp only [f]
    unfold pairDeficit
    exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_const.mul
      ((continuous_apply e₀).comp ((continuous_touchPatch hNf Λ S U).comp
        (continuous_const.prodMk continuous_id)))))
  have hf_le : ∀ y, f y ≤ 2 * (d : ℝ) := fun y ↦ by
    dsimp only [f]
    unfold pairDeficit
    have h := (abs_le.mp (abs_charPlaq_le_dim G R
      ((W e₀)⁻¹ * touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀))).1
    linarith
  have hmp := measurePreserving_restSplitEquiv G hNf Λ S L_loc
  have hF_c : Continuous (fun z : ({i // L_loc i} → G) × ({i // ¬ L_loc i} → G) ↦
      ρ (glueSplit L_loc z) * f (glueSplit L_loc z)) :=
    (hρ_c.comp (continuous_glueSplit L_loc)).mul (hf_c.comp (continuous_glueSplit L_loc))
  have hG_c : Continuous (fun z : ({i // L_loc i} → G) × ({i // ¬ L_loc i} → G) ↦
      ρ (glueSplit L_loc z)) := hρ_c.comp (continuous_glueSplit L_loc)
  have hF_int : Integrable (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))
      (μ_loc.prod μ_ext) := integrable_of_continuous_compact hF_c
  have hG_int : Integrable (fun z ↦ ρ (glueSplit L_loc z)) (μ_loc.prod μ_ext) :=
    integrable_of_continuous_compact hG_c
  have hrew : ∫ y, ρ y * f y ∂μ_rest =
      ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
        f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext := by
    have heq : (fun y ↦ ρ y * f y) = fun y ↦
        (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))
          (restSplitEquiv G hNf Λ S L_loc y) :=
      funext fun y ↦ by
        dsimp only [restSplitEquiv]
        rw [glueSplit_piEquivPiSubtypeProd L_loc y]
    rw [heq]
    exact (hmp.integral_comp'
      (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))).trans
      (MeasureTheory.integral_prod_symm _ hF_int)
  have hZ_rew : ∫ y, ρ y ∂μ_rest =
      ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext := by
    have heq : ρ = fun y ↦ (fun z ↦ ρ (glueSplit L_loc z))
        (restSplitEquiv G hNf Λ S L_loc y) :=
      funext fun y ↦ by
        dsimp only [restSplitEquiv]
        rw [glueSplit_piEquivPiSubtypeProd L_loc y]
    conv_lhs => rw [heq]
    exact (hmp.integral_comp' (fun z ↦ ρ (glueSplit L_loc z))).trans
      (MeasureTheory.integral_prod_symm _ hG_int)
  set Z_loc : ({i // ¬ L_loc i} → G) → ℝ :=
    fun y_ext ↦ ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc
  have hZloc_int : Integrable Z_loc μ_ext := hG_int.integral_prod_right
  have hpt : ∀ y_ext : {i // ¬ L_loc i} → G,
      ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤
        η_loc * Z_loc y_ext + (2 * (d : ℝ)) * Gd_extᶜ.indicator Z_loc y_ext := by
    intro y_ext
    have hZ_nn : 0 ≤ Z_loc y_ext :=
      integral_nonneg fun y_loc ↦ (restDensity_pos G R hNf a β Λ S Vc U _).le
    by_cases hy : y_ext ∈ Gd_ext
    · have hnot : y_ext ∉ Gd_extᶜ := fun hc ↦ hc hy
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact hloc y_ext hy
    · have hmem : y_ext ∈ Gd_extᶜ := hy
      rw [Set.indicator_of_mem hmem]
      have hslice_int : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
        integrable_of_continuous_compact
          (hF_c.comp (continuous_id.prodMk continuous_const))
      have hslice_Z : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
        integrable_of_continuous_compact
          (hG_c.comp (continuous_id.prodMk continuous_const))
      have hcrude : ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
            f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤
          (2 * (d : ℝ)) * Z_loc y_ext := by
        calc ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
              f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc
            ≤ ∫ y_loc, (2 * (d : ℝ)) * ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc :=
              integral_mono hslice_int (hslice_Z.const_mul (2 * (d : ℝ))) fun y_loc ↦ by
                have hρ_nn := (restDensity_pos G R hNf a β Λ S Vc U
                  (glueSplit L_loc (y_loc, y_ext))).le
                calc ρ (glueSplit L_loc (y_loc, y_ext)) * f (glueSplit L_loc (y_loc, y_ext))
                    ≤ ρ (glueSplit L_loc (y_loc, y_ext)) * (2 * (d : ℝ)) :=
                      mul_le_mul_of_nonneg_left (hf_le _) hρ_nn
                  _ = (2 * (d : ℝ)) * ρ (glueSplit L_loc (y_loc, y_ext)) := mul_comm _ _
          _ = (2 * (d : ℝ)) * Z_loc y_ext := integral_const_mul _ _
      have hηZ_nn : 0 ≤ η_loc * Z_loc y_ext := mul_nonneg hη_nn hZ_nn
      linarith
  have hI_ind : Integrable (Gd_extᶜ.indicator Z_loc) μ_ext := hZloc_int.indicator hGd_m.compl
  have hmono : ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext ≤
        ∫ y_ext, (η_loc * Z_loc y_ext + (2 * (d : ℝ)) * Gd_extᶜ.indicator Z_loc y_ext) ∂μ_ext :=
    integral_mono hF_int.integral_prod_right
      ((hZloc_int.const_mul η_loc).add (hI_ind.const_mul (2 * (d : ℝ)))) hpt
  rw [integral_add (hZloc_int.const_mul η_loc) (hI_ind.const_mul (2 * (d : ℝ))),
    integral_const_mul, integral_const_mul] at hmono
  rw [hrew]
  have hZ_eq : ∫ y_ext, Z_loc y_ext ∂μ_ext = ∫ y, ρ y ∂μ_rest := hZ_rew.symm
  rw [hZ_eq] at hmono
  have h2d_nn : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
  have hbad2 := mul_le_mul_of_nonneg_left hbad_ext h2d_nn
  linarith

/-! ## Section 4 (NTSP4). Wide-slice reference contraction weld (Root 932 + Root 952) -/

/-- **`NTSP4` (`wideSlice_refPickup_contraction_of_smoothBall_and_perLinkEquipartition`).**
    Composes Root 952's gauge-unfixed smooth ball patch (`CFQR1`), `wideSlice_corePocket_cellBad`
    (`NTSP2`), and Root 932's wide-slice reference pickup inequality (`WSR3`), replacing the
    2-ring bad-cell sum with a slice-size-free and outside-configuration-free pocket constant. -/
theorem wideSlice_refPickup_contraction_of_smoothBall_and_perLinkEquipartition
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M_c R_loc : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
    (hM_c : 2 * (R_loc + 4) + 1 < M_c)
    (z₀ : Site4D (cube4 M_c)) (Vc : Link4D (cube4 M_c) → G)
    {T_c : ℝ} (hTc_nn : 0 ≤ T_c)
    (hVc_plaq : ∀ P : Plaquette4D (cube4 M_c),
      P.1 ∈ concentricBlockBall4D z₀ (R_loc + 4) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    (hTc_cap : 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
      localCarrierLogRadius L)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f' δ_w' : ℝ} (hδf' : 0 ≤ δ_f') (hgap : 256 * δ_f' ≤ δ_w')
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Θ : Finset (Site4D (cube4 M_c)))
    (hΘ_sub : regTwoBlockBuffer4D (cube4 M_c) Θ ⊆ concentricBlockBall4D z₀ R_loc)
    (hS_core : ∀ P : Finset (Site4D (cube4 M_c)), P ⊆ concentricBlockBall4D z₀ R_loc →
      ∀ e : Link4D Nf, readByRegion hNf P e →
        e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) → S e)
    (K_p : ℕ) {η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC :
      let r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
      let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
      let t₀ := (384 * β + 512 * a) * δ_sm
      2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    (hcollar :
      let r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
      let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
      ∀ U_sm : Link4D Nf → G,
        (∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) → U_sm e = 1) →
        (∀ p ∈ regCollarPlaquettes hNf (concentricBlockBall4D z₀ R_loc),
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) ≤ δ_sm) →
        (∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) (concentricBlockBall4D z₀ R_loc),
          stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) ≤ 64 * δ_sm) →
        ∀ (U' : Link4D Nf → G) (P : Finset (Site4D (cube4 M_c))),
          P ⊆ concentricBlockBall4D z₀ R_loc → IsStepConnected4D K_p P → P.Nonempty →
          ∀ e : Link4D Nf, readByRegion hNf P e →
            nonTreeSubSlice hNf S e → ¬ linkTouchesRegion hNf P e →
            ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U' y *
                pairDeficit L.carrier.rep (covTreeRefField hNf U' U_sm e)
                  (touchPatch hNf P (nonTreeSubSlice hNf S) U'
                    (holeRestriction hNf P (nonTreeSubSlice hNf S)
                      (covTreeRefField hNf U' U_sm), y) e)
              ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
                ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G) ≤
            η * ∫ y, restDensity G L.carrier.rep hNf a β P (nonTreeSubSlice hNf S) Vc U' y
              ∂(Measure.pi fun _ : {e : Subtype (nonTreeSubSlice hNf S) //
                ¬ touchHole hNf P (nonTreeSubSlice hNf S) e} ↦ probHaar G))
    (hplaq_sub : ∀ P : Finset (Site4D (cube4 M_c)), P ⊆ concentricBlockBall4D z₀ R_loc →
      plaqTouchesRegion hNf P ⊆ regCollarPlaquettes hNf (concentricBlockBall4D z₀ R_loc))
    (hq_half : (((2 * K_p + 1) ^ 8 : ℕ) : ℝ) * (2 *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f') (a * (δ_w' / 2 - 128 * δ_f'))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ≤ 1 / 2)
    (U : Link4D Nf → G) :
    ∑ y ∈ regTwoBlockBuffer4D (cube4 M_c) Θ,
      stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq a β S
        ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f' δ_w' y}.indicator
          fun _ ↦ (1 : ℝ)) Vc U ≤
      ((regTwoBlockBuffer4D (cube4 M_c) Θ).card : ℝ) *
        (2 * ((((2 * K_p + 1) ^ 8 : ℕ) : ℝ) * (2 *
          ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
            Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
              min (β * δ_f') (a * (δ_w' / 2 - 128 * δ_f'))) *
            ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)))) := by
  obtain ⟨U_sm, htree, hsm_plaq, hsm_act⟩ :=
    gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le L hNf hM_c z₀ Vc hTc_nn hVc_plaq
      hTc_cap hθ hθτ
  set r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
    Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
  set δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
  set t₀ := (384 * β + 512 * a) * δ_sm
  have hδsm_nn : 0 ≤ δ_sm := by
    have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
    dsimp only [δ_sm, r_Y]
    positivity
  have hact_mono : ∀ P : Finset (Site4D (cube4 M_c)), P ⊆ concentricBlockBall4D z₀ R_loc →
      regActiveCoarseLinks (cube4 M_c) P ⊆
        regActiveCoarseLinks (cube4 M_c) (concentricBlockBall4D z₀ R_loc) := by
    intro P hP ℓ hℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    rcases hℓ with h | h
    · exact Or.inl (hP h)
    · exact Or.inr (hP h)
  have htc_sm : ∀ P : Finset (Site4D (cube4 M_c)),
      P ⊆ concentricBlockBall4D z₀ R_loc → IsStepConnected4D K_p P → P.Nonempty →
      touchCost L.carrier.rep hNf a β P Vc U_sm ≤ t₀ * (P.card : ℝ) := by
    intro P hPsub _ _
    have hT_card : ((plaqTouchesRegion hNf P).card : ℝ) ≤ 384 * (P.card : ℝ) := by
      exact_mod_cast card_plaqTouchesRegion_le hNf P
    have hA_card : ((regActiveCoarseLinks (cube4 M_c) P).card : ℝ) ≤ 8 * (P.card : ℝ) := by
      exact_mod_cast card_regActiveCoarseLinks_le (cube4 M_c) P
    have hP_le : ∑ p ∈ plaqTouchesRegion hNf P,
        ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_sm p)) ≤
        (384 * (P.card : ℝ)) * δ_sm := by
      calc ∑ p ∈ plaqTouchesRegion hNf P,
            ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_sm p))
          ≤ ∑ _p ∈ plaqTouchesRegion hNf P, δ_sm := Finset.sum_le_sum fun p hp ↦ by
            have h := hsm_plaq p (hplaq_sub P hPsub hp)
            unfold pairDeficit at h
            simpa only [inv_one, one_mul] using h
        _ = ((plaqTouchesRegion hNf P).card : ℝ) * δ_sm := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (384 * (P.card : ℝ)) * δ_sm := mul_le_mul_of_nonneg_right hT_card hδsm_nn
    have hA_le : ∑ ℓ ∈ regActiveCoarseLinks (cube4 M_c) P,
        stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) ≤
        (8 * (P.card : ℝ)) * (64 * δ_sm) := by
      calc ∑ ℓ ∈ regActiveCoarseLinks (cube4 M_c) P,
            stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ)
          ≤ ∑ _ℓ ∈ regActiveCoarseLinks (cube4 M_c) P, (64 * δ_sm) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hsm_act ℓ (hact_mono P hPsub hℓ)
        _ = ((regActiveCoarseLinks (cube4 M_c) P).card : ℝ) * (64 * δ_sm) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (P.card : ℝ)) * (64 * δ_sm) :=
            mul_le_mul_of_nonneg_right hA_card (by positivity)
    unfold touchCost
    have h1 := mul_le_mul_of_nonneg_left hP_le hβ
    have h2 := mul_le_mul_of_nonneg_left hA_le ha
    dsimp only [t₀]
    linarith
  set B_cell : ℝ := 2 * ((((2 * K_p + 1) ^ 8 : ℕ) : ℝ) * (2 *
    ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
      Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
        min (β * δ_f') (a * (δ_w' / 2 - 128 * δ_f'))) *
      ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)))
  calc ∑ y ∈ regTwoBlockBuffer4D (cube4 M_c) Θ,
        stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq a β S
          ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f' δ_w' y}.indicator
            fun _ ↦ (1 : ℝ)) Vc U
      ≤ ∑ _y ∈ regTwoBlockBuffer4D (cube4 M_c) Θ, B_cell :=
        Finset.sum_le_sum fun y hy ↦
          wideSlice_corePocket_cellBad_stepSetCondExpect_le L hNf ha hβ hδf' hgap hM hMε hθ hθτ S
            Vc (concentricBlockBall4D z₀ R_loc) K_p hη hγ hC htree hS_core htc_sm
            (hcollar U_sm htree hsm_plaq hsm_act) hq_half (hΘ_sub hy) U
    _ = ((regTwoBlockBuffer4D (cube4 M_c) Θ).card : ℝ) * B_cell := by
        rw [Finset.sum_const, nsmul_eq_mul]

end

end Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
