/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
import Aperanton.OneRungFourPointRatioEnlargement4D

/-!
# Endpoint-Extended Pocket Removal, Good-Remainder One-Rung Peierls Weld, and Chart-Box
# Mean-Displacement Equipartition

## What this file proves

* EHRP1 (`continuous_condStepHol`, `continuous_fwdTransPath`, `continuous_stapledPathHolonomy`,
  `continuous_stapledPathDeficit`, `continuous_stapledLinkKer_left`,
  `continuous_regionalCost_right`, `endpointHolePred`, `card_endpointHole_le`,
  `plaqVertexTouches`, `plaqTouchesFinset`, `card_plaqTouchesFinset_le`,
  `card_regActiveCoarseLinks_le`, `cellPlaqFinset_subset_plaqTouchesFinset`,
  `plaquetteHolonomy4D_congr_off_endpointHole`, `stapledLinkKer_congr_off_endpointHole`):
  exports public fine-field continuity of intra-block paths, stapled path holonomies, stapled
  path deficits, single-link stapled kernels, and regional gluing cost; introduces the
  zero-flat-mode endpoint-extended pocket hole `endpointHolePred` (at most 128 links per cell)
  and the vertex-touching plaquette set `plaqTouchesFinset` (at most 384 plaquettes per cell,
  with at most 8 active coarse links per cell); and proves exact off-hole locality of both
  plaquette holonomies and non-active stapled link kernels.
* EHRP2 (`removal_inequality_prod_on_goodRest`, `removal_inequality_linkSet_on_goodRest`,
  `holeTouchDensity`, `holeRestDensity`, `holeTouchCost`, `holeTouchCost_le_regionalCost`,
  `blockStepDensity_eq_holeTouch_mul_holeRest`, `holeRestDensity_congr_off_endpointHole`,
  `holeTouchDensity_le_on_badCellSet`, `holeTouchDensity_ge_on_fillingBall`,
  `endpointHole_badCellSet_stepSetCondExpect_le`):
  extends Root 939's pocket removal inequality so the linear gluing-cost mean is evaluated
  exclusively on a good remainder event of positive mass fraction, splits the block-step
  density into `holeTouchDensity` times `holeRestDensity` with zero exponential cost factor in
  the bad-cell upper bound, bounds `holeTouchCost` above by the regional gluing cost, and welds
  them into a slice-size-free one-rung Peierls bound for arbitrary bad-cell subsets.
* EHRP3 (`chartBox_coord_mean_displacement_and_sq_le`, `chartBox_pairDeficit_equipartition_le`,
  `chartBox_regionalCost_canonicalPatch_equipartition_le`):
  proves on symmetric chart boxes under any continuous strongly midpoint-convex density that
  each coordinate's mean displacement and damping-scaled second moment are bounded
  independently of box dimension, yielding dimension-free and region-size-free chart-box
  equipartition for link pair-deficit sums and `holeTouchCost` around the canonical patch at
  curved coarse fields.
* EHRP4 (`pocketAnimalSum_geom_le`, `goodRemainder_step_of_pocketPeierls`):
  proves the geometric connected-pocket series bound when the product of adjacency growth and
  per-cell rate is at most one half, and deduces the one-half good-remainder mass lower bound
  and slice-size-free single-cell bad weight across linear-size pocket buffers.

## Domain of the theorems

Sections 1 and 2 hold for all compact second-countable topological groups with normalized Haar
measure and all continuous unitary representations of positive dimension on doubled 4D tori
across arbitrary decidable link slices. Section 3 holds across all box dimensions, positive
radii, positive stiffness constants, and positive couplings. Section 4 holds across all finite
pocket covers with nonnegative adjacency constant and rate whose product is at most one half.
GRADE AT ENTRY (2026-12-08, the desk; root 959; the text read has the digest
2594105124 110931).

WHAT IT BINDS. The one-rung conditional mean stepSetCondExpect over a decidable set S of fine
links at a fixed coarse field Vc and a fixed outside configuration U; the density of the block
step blockStepDensity; for a region Lambda_B of blocks: the fine links with an end in a block
of the region (endpointHolePred, the predicate of root 944's linkTouchesRegion), the fine
plaquettes with a corner in a block of the region (plaqTouchesFinset, the set of root 944's
plaqTouchesRegion), the coarse links active for the region; the two factors holeTouchDensity
and holeRestDensity of the density, the cost holeTouchCost, root 926's regionalCost; the bad
cells at a pair of thresholds (a plaquette of the cell with deficit at least delta_f, or a
long two-step with deficit at least delta_w against the coarse value); the chart-box mean
boxProbExpect on a symmetric box; finite sums of real numbers.

WHAT IT PROVES.
(1) continuous_condStepHol, continuous_fwdTransPath, continuous_stapledPathHolonomy,
    continuous_stapledPathDeficit, continuous_stapledLinkKer_left,
    continuous_regionalCost_right, endpointHolePred, card_endpointHole_le, plaqVertexTouches,
    plaqTouchesFinset, card_plaqTouchesFinset_le, card_regActiveCoarseLinks_le,
    cellPlaqFinset_subset_plaqTouchesFinset, plaquetteHolonomy4D_congr_off_endpointHole,
    stapledLinkKer_congr_off_endpointHole: THE HOLE AND WHAT READS IT. The stapled paths,
    their deficits, the link kernels and the regional cost are continuous in the fine field.
    A region of n cells has at most 128 n links in its hole, at most 384 n plaquettes that
    touch it and at most 8 n active coarse links; the plaquettes of a cell of the region touch
    it. Two fine fields that agree off the hole have the same holonomy at every plaquette
    that does not touch the region and the same kernel at every coarse link that is not
    active for it.
(2) removal_inequality_prod_on_goodRest, removal_inequality_linkSet_on_goodRest,
    holeTouchDensity, holeRestDensity, holeTouchCost, holeTouchCost_le_regionalCost,
    blockStepDensity_eq_holeTouch_mul_holeRest, holeRestDensity_congr_off_endpointHole,
    holeTouchDensity_le_on_badCellSet, holeTouchDensity_ge_on_fillingBall,
    endpointHole_badCellSet_stepSetCondExpect_le: THE REMOVAL INEQUALITY WITH THE MEAN OF THE
    COST TAKEN ON A GOOD SET OF THE REST. The density of the block step is holeTouchDensity
    times holeRestDensity, and holeRestDensity does not read the hole. holeTouchDensity is at
    most CK^|active| everywhere and at most CK^|active| exp(-|B| min(beta delta_f,
    a (delta_w / 2 - 128 delta_f))) where every cell of B is bad (256 delta_f <= delta_w); at
    a field within pair deficit eps of a reference W_c at every link it is at least
    exp(-((1 + tau)(16 beta |touch| + 112 a |active|) eps + (1 + theta) holeTouchCost W_c)).
    THE WELD: for every S, every B inside Lambda_B, every measurable event A on which every
    cell of B is bad, ONE fixed filling c_H of the hole and a measurable set G_good of values
    of the rest, FROM h_alpha_mass (the integral of holeRestDensity over G_good is at least
    alpha > 0 times its integral over all values of the rest) and hcost_mean (the mean over
    G_good, with the weight holeRestDensity, of holeTouchCost of the field made of c_H and the
    rest is at most C_mean): the one-rung mean of the indicator of A is at most
    (1 / alpha) CK^|active| (M^(2 d^2))^(128 |Lambda_B|) exp(b0 + (1 + theta) C_mean - m_gain),
    b0 = (1 + tau)(16 beta |touch| + 112 a |active|) eps, 4 d^2 < eps M^2,
    m_gain = |B| min(beta delta_f, a (delta_w / 2 - 128 delta_f)), with no factor of the size
    of S.
(3) chartBox_coord_mean_displacement_and_sq_le, chartBox_pairDeficit_equipartition_le,
    chartBox_regionalCost_canonicalPatch_equipartition_le: EQUIPARTITION ON A CHART BOX WITH
    A TILT. For a continuous W on the box [-r, r]^D that is (c_kappa beta)-strongly midpoint
    convex and whose odd part has Lipschitz slope at most 2 l_asym: the mean of every
    coordinate is at most l_asym / (c_kappa beta) in absolute value and beta times the mean of
    its square is at most 1 / c_kappa + l_asym^2 / (c_kappa^2 beta), free of D; for g bounded
    by (C_exp^2 / 2) times the sum of the squares of the coordinates of a set J: beta times
    the mean of g is at most (C_exp^2 / 2) |J| (1 / c_kappa + l_asym^2 / (c_kappa^2 beta));
    for a cost bounded by C_T beta n_B T + K_ring beta g with |J| <= d_ring n_B and
    l_asym <= C_tilt beta sqrt(T): the mean of the cost is at most n_B times
    (C_exp^2 K_ring d_ring / (2 c_kappa) + (C_T + C_exp^2 K_ring d_ring C_tilt^2 /
    (2 c_kappa^2)) beta T).
(4) pocketAnimalSum_geom_le, goodRemainder_step_of_pocketPeierls: TWO STATEMENTS ABOUT REAL
    NUMBERS. For A_adj, q >= 0 with A_adj q <= 1/2 the sum of (A_adj q)^(m+1) over m < M_max
    is at most 2 A_adj q; and FROM bounds p_bad z <= K_0 times that sum at every cell z of a
    finite buffer of at most N_buf cells: p_bad z <= 2 K_0 A_adj q, and when
    2 N_buf K_0 A_adj q <= 1/2 the number 1 minus the sum of the p_bad is at least 1/2.

HOW IT MEETS THE OTHER ROOTS. It is a second development of the touch split of roots 944 to
951 (part (c) of the rung theorem), with its own names for the same hole and the same
touching plaquettes. Its weld asks the mean of the cost of ONE fixed filling on a good set of
the rest (the share alpha and the mean C_mean are its two hypotheses); root 950 asks the mean
of the least gluing cost, and roots 956 and 957 ask one bound of the mean pair deficit of
each link, for the pockets of one size. The term b0 of its exponent is at most
(1 + tau)(6144 beta + 896 a) eps for each cell of Lambda_B, against the gain
min(beta delta_f, a (delta_w / 2 - 128 delta_f)) for each bad cell: with theta = tau = 1 the
radius eps of the filling ball is to be taken of the order of
delta_f |B| / (12288 |Lambda_B|) or below. (3) is
the chart-box form of the bound that the per-link statement asks at a curved coarse field (a
tilt l_asym): the constants are free of the dimension of the box and linear in the number of
cells. (4) is the arithmetic of the sum over the pockets, which root 957 no longer uses (the
pockets of exactly k cells need no series).

ITS STRENGTH. (1), the factorization, the two bounds of holeTouchDensity, (3) and the first
statement of (4) have no hypothesis beyond the ones they name. The weld takes h_alpha_mass and
hcost_mean as hypotheses, and the second statement of (4) takes the bounds of the p_bad; no
statement of the module derives them. (3) is on chart boxes and binds no lattice weight; (4)
is about real numbers.

THE DOMAIN OF ITS THEOREMS. (1) and (2): every compact second countable Hausdorff group with
a continuous unitary representation of dimension d >= 1, every doubled 4D torus, a, beta >= 0,
every decidable set S of fine links, every region of blocks, 0 <= delta_f,
256 delta_f <= delta_w, theta > 0, theta tau = 1, M >= 1. (3): symmetric boxes of every
dimension, r > 0, c_kappa > 0, beta > 0. (4): real numbers A_adj, q, K_0 >= 0, finite index
sets.

THE CONTROL WORKS: the false claim (the sum of (A_adj q)^(m+1) over m < M_max is at most
A_adj q, without the factor 2; at M_max = 2 and A_adj q = 1/2 the sum is 3/4) is rejected
with a type mismatch at the claim, LEAN_RC=1. Every one of the thirty-one names of the
module's header is a declaration of the module; its probe has thirty-three axiom statements,
every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

noncomputable section

/-!
## Section 1 (EHRP1): Public Path, Kernel, and Regional-Cost Continuity and Zero-Flat-Mode
   Endpoint-Extended Hole / Vertex-Touching Plaquette Split
-/

/-- **`EHRP1` (`continuous_condStepHol`).**
    Public fine-field continuity of conditional unit-step holonomy `U ↦ condStepHol U y ν b`. -/
theorem continuous_condStepHol (G : Type*) [One G] [TopologicalSpace G]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

/-- **`EHRP1` (`continuous_fwdTransPath`).**
    Public fine-field continuity of ordered intra-block transport `U ↦ fwdTransPath U z η σ`. -/
theorem continuous_fwdTransPath (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol G _ _ _).mul (continuous_condStepHol G _ _ _)).mul
    (continuous_condStepHol G _ _ _)).mul (continuous_condStepHol G _ _ _)

/-- **`EHRP1` (`continuous_stapledPathHolonomy`).**
    Public fine-field continuity of `U ↦ stapledPathHolonomy U ℓ η σ`. -/
theorem continuous_stapledPathHolonomy (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  exact ((continuous_fwdTransPath G _ η σ).mul
    ((continuous_apply _).mul (continuous_apply _))).mul
    (continuous_fwdTransPath G _ η σ).inv

/-- **`EHRP1` (`continuous_stapledPathDeficit`).**
    Public fine-field continuity of `U ↦ stapledPathDeficit R U ℓ v`. -/
theorem continuous_stapledPathDeficit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) (v : G) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathDeficit R U ℓ v := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  unfold stapledPathDeficit
  exact continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦
        hs.comp ((continuous_stapledPathHolonomy G ℓ η σ).inv.mul continuous_const)))

/-- **`EHRP1` (`continuous_stapledLinkKer_left`).**
    Public fine-field continuity of a single coarse link's stapled kernel
    `U ↦ stapledLinkKer G s a U ℓ v`. -/
theorem continuous_stapledLinkKer_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) (v : G) :
    Continuous fun U : Link4D Nf → G ↦ stapledLinkKer G s a U ℓ v := by
  unfold stapledLinkKer
  have hact : Continuous fun U : Link4D Nf → G ↦ stapledLinkAct s a U ℓ v := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦
        hs.comp ((continuous_stapledPathHolonomy G ℓ η σ).inv.mul continuous_const))
  exact (Real.continuous_exp.comp hact).div
    (continuous_stapledLinkNorm G Nf Nc hs a ℓ)
    fun U ↦ (stapledLinkNorm_pos G hs a U ℓ).ne'

/-- **`EHRP1` (`continuous_regionalCost_right`).**
    Public fine-field continuity of `U ↦ regionalCost R hNf a β Λ Vc U`. -/
theorem continuous_regionalCost_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ regionalCost R hNf a β Λ Vc U := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  unfold regionalCost
  refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)).add
    (continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
      continuous_stapledPathDeficit R ℓ (Vc ℓ)))
  refine continuous_const.sub (hs.comp ?_)
  unfold plaquetteHolonomy4D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

/-- **`EHRP1` (`endpointHolePred`).**
    Endpoint-extended pocket hole predicate on fine links: holds iff either the base site `e.1`
    or the shifted tip `shiftSite4D e.1 e.2` lies in a coarse block of `Λ_B`. -/
def endpointHolePred {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  fineBlock4D hNf e.1 ∈ Λ_B ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_B

instance instDecidableEndpointHolePred {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    DecidablePred (endpointHolePred hNf Λ_B) :=
  fun e ↦ inferInstanceAs
    (Decidable (fineBlock4D hNf e.1 ∈ Λ_B ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_B))

private def shiftSiteEquiv_ehrp {N : Fin 4 → ℕ} (μ : Fin 4) : Site4D N ≃ Site4D N where
  toFun y := shiftSite4D y μ
  invFun y := Function.update y μ (y μ - 1)
  left_inv y := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [shiftSite4D]
    · simp [shiftSite4D, h]
  right_inv y := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [shiftSite4D]
    · simp [shiftSite4D, h]

private lemma card_fineSites_in_blocks_ehrp {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ_B).card = 16 * Λ_B.card := by
  have hbool : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hmap : Finset.map (blockSiteEquiv hNf).toEmbedding
      (Λ_B ×ˢ (Finset.univ : Finset (Fin 4 → Bool))) =
      Finset.univ.filter (fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ_B) := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and,
      Equiv.toEmbedding_apply, fineBlock4D]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [(blockSiteEquiv hNf).symm_apply_apply] using hp
    · intro hy
      exact ⟨(blockSiteEquiv hNf).symm y, hy, (blockSiteEquiv hNf).apply_symm_apply y⟩
  rw [← hmap, Finset.card_map, Finset.card_product, Finset.card_univ, hbool, mul_comm]

private lemma card_filter_equiv_ehrp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : α ↦ P (e a))).card = (Finset.univ.filter P).card := by
  have hmap : Finset.map e.toEmbedding (Finset.univ.filter fun a : α ↦ P (e a)) =
      Finset.univ.filter P := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hb
      exact ⟨e.symm b, by simpa only [e.apply_symm_apply] using hb, e.apply_symm_apply b⟩
  rw [← hmap, Finset.card_map]

/-- **`EHRP1` (`card_endpointHole_le`).**
    The total number of fine links (and of `S`-restricted links for any `S`) satisfying
    `endpointHolePred hNf Λ_B` is at most `128 * Λ_B.card`, independent of lattice or slice size. -/
theorem card_endpointHole_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    (Finset.univ.filter (endpointHolePred hNf Λ_B)).card ≤ 128 * Λ_B.card ∧
    ∀ (S : Link4D Nf → Prop) [DecidablePred S],
      Fintype.card {e : Subtype S // endpointHolePred hNf Λ_B e.1} ≤ 128 * Λ_B.card := by
  have hbase : (Finset.univ.filter fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ_B).card =
      64 * Λ_B.card := by
    have hprod : (Finset.univ.filter fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ_B) =
        (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ_B) ×ˢ
          (Finset.univ : Finset (Fin 4)) := by
      ext ⟨y, μ⟩; simp [Finset.mem_product]
    rw [hprod, Finset.card_product, card_fineSites_in_blocks_ehrp hNf Λ_B, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hshift_eq : (Finset.univ.filter fun e : Link4D Nf ↦
      fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_B).card = 64 * Λ_B.card := by
    let eqv : Link4D Nf ≃ Link4D Nf :=
      { toFun := fun e ↦ (shiftSiteEquiv_ehrp e.2 e.1, e.2)
        invFun := fun e ↦ ((shiftSiteEquiv_ehrp e.2).symm e.1, e.2)
        left_inv := fun ⟨y, μ⟩ ↦ by simp
        right_inv := fun ⟨y, μ⟩ ↦ by simp }
    have hc := card_filter_equiv_ehrp eqv (fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ_B)
    dsimp only [eqv, shiftSiteEquiv_ehrp] at hc
    exact hc.trans hbase
  have h128 : (Finset.univ.filter (endpointHolePred hNf Λ_B)).card ≤ 128 * Λ_B.card := by
    have hsub : Finset.univ.filter (endpointHolePred hNf Λ_B) ⊆
        (Finset.univ.filter fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ_B) ∪
          (Finset.univ.filter fun e : Link4D Nf ↦
            fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_B) := fun e he ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases (Finset.mem_filter.mp he).2 with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ e, h1⟩
      · exact Or.inr ⟨Finset.mem_univ e, h2⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by rw [hbase, hshift_eq]; omega))
  refine ⟨h128, fun S _ ↦ ?_⟩
  let emb : {e : Subtype S // endpointHolePred hNf Λ_B e.1} ↪ Link4D Nf :=
    ⟨fun x ↦ x.1.1, fun x y h ↦ Subtype.ext (Subtype.ext h)⟩
  have hmap_sub : (Finset.univ : Finset {e : Subtype S // endpointHolePred hNf Λ_B e.1}).map emb ⊆
      Finset.univ.filter (endpointHolePred hNf Λ_B) := fun e he ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  calc Fintype.card {e : Subtype S // endpointHolePred hNf Λ_B e.1}
      = ((Finset.univ : Finset {e : Subtype S // endpointHolePred hNf Λ_B e.1}).map emb).card := by
        rw [Finset.card_map, Finset.card_univ]
    _ ≤ (Finset.univ.filter (endpointHolePred hNf Λ_B)).card := Finset.card_le_card hmap_sub
    _ ≤ 128 * Λ_B.card := h128

/-- **`EHRP1` (`plaqVertexTouches`).**
    Fine plaquette predicate holding iff at least one of the four corner sites of plaquette `p`
    lies in a coarse block of `Λ_B`. -/
def plaqVertexTouches {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc))
    (p : Plaquette4D Nf) : Prop :=
  fineBlock4D hNf p.1 ∈ Λ_B ∨
  fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ_B ∨
  fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ_B ∨
  fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ_B

instance instDecidablePlaqVertexTouches {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    DecidablePred (plaqVertexTouches hNf Λ_B) :=
  fun p ↦ inferInstanceAs (Decidable
    (fineBlock4D hNf p.1 ∈ Λ_B ∨
     fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ_B ∨
     fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ_B ∨
     fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ_B))

/-- **`EHRP1` (`plaqTouchesFinset`).**
    Finset of all fine plaquettes having at least one corner vertex in `Λ_B`. -/
def plaqTouchesFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter (plaqVertexTouches hNf Λ_B)

/-- **`EHRP1` (`card_plaqTouchesFinset_le`).**
    The number of vertex-touching fine plaquettes of `Λ_B` is at most `384 * Λ_B.card`. -/
theorem card_plaqTouchesFinset_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    (plaqTouchesFinset hNf Λ_B).card ≤ 384 * Λ_B.card := by
  have hplanes : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  have hbase96 : (Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B).card =
      96 * Λ_B.card := by
    have hprod : (Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B) =
        (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ_B) ×ˢ
          (Finset.univ : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) := by
      ext ⟨y, pq⟩; simp [Finset.mem_product]
    rw [hprod, Finset.card_product, card_fineSites_in_blocks_ehrp hNf Λ_B, Finset.card_univ,
      hplanes]
    ring
  have hv1 : (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ_B).card = 96 * Λ_B.card := by
    let eqv : Plaquette4D Nf ≃ Plaquette4D Nf :=
      { toFun := fun p ↦ (shiftSiteEquiv_ehrp p.2.1.1 p.1, p.2)
        invFun := fun p ↦ ((shiftSiteEquiv_ehrp p.2.1.1).symm p.1, p.2)
        left_inv := fun ⟨y, pq⟩ ↦ by simp
        right_inv := fun ⟨y, pq⟩ ↦ by simp }
    have hc := card_filter_equiv_ehrp eqv (fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B)
    dsimp only [eqv, shiftSiteEquiv_ehrp] at hc
    exact hc.trans hbase96
  have hv2 : (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ_B).card = 96 * Λ_B.card := by
    let eqv : Plaquette4D Nf ≃ Plaquette4D Nf :=
      { toFun := fun p ↦ (shiftSiteEquiv_ehrp p.2.1.2 p.1, p.2)
        invFun := fun p ↦ ((shiftSiteEquiv_ehrp p.2.1.2).symm p.1, p.2)
        left_inv := fun ⟨y, pq⟩ ↦ by simp
        right_inv := fun ⟨y, pq⟩ ↦ by simp }
    have hc := card_filter_equiv_ehrp eqv (fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B)
    dsimp only [eqv, shiftSiteEquiv_ehrp] at hc
    exact hc.trans hbase96
  have hv3 : (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ_B).card =
      96 * Λ_B.card := by
    let eqv : Plaquette4D Nf ≃ Plaquette4D Nf :=
      { toFun := fun p ↦ (shiftSiteEquiv_ehrp p.2.1.2 (shiftSiteEquiv_ehrp p.2.1.1 p.1), p.2)
        invFun := fun p ↦
          ((shiftSiteEquiv_ehrp p.2.1.1).symm ((shiftSiteEquiv_ehrp p.2.1.2).symm p.1), p.2)
        left_inv := fun ⟨y, pq⟩ ↦ by simp
        right_inv := fun ⟨y, pq⟩ ↦ by simp }
    have hc := card_filter_equiv_ehrp eqv (fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B)
    dsimp only [eqv, shiftSiteEquiv_ehrp] at hc
    exact hc.trans hbase96
  have hsub : plaqTouchesFinset hNf Λ_B ⊆
      (Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B) ∪
        ((Finset.univ.filter fun p : Plaquette4D Nf ↦
            fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ_B) ∪
          ((Finset.univ.filter fun p : Plaquette4D Nf ↦
              fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ_B) ∪
            (Finset.univ.filter fun p : Plaquette4D Nf ↦
              fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ_B))) :=
    fun p hp ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hp).2
  refine (Finset.card_le_card hsub).trans ?_
  calc _ ≤ (Finset.univ.filter (fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ_B)).card +
          ((Finset.univ.filter
              (fun p : Plaquette4D Nf ↦ fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ_B)).card +
            ((Finset.univ.filter
                (fun p : Plaquette4D Nf ↦ fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ_B)).card +
              (Finset.univ.filter (fun p : Plaquette4D Nf ↦
                fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ_B)).card)) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
    _ = 96 * Λ_B.card + (96 * Λ_B.card + (96 * Λ_B.card + 96 * Λ_B.card)) := by
        rw [hbase96, hv1, hv2, hv3]
    _ = 384 * Λ_B.card := by ring

/-- **`EHRP1` (`card_regActiveCoarseLinks_le`).**
    The number of active coarse links of `Λ_B` is at most `8 * Λ_B.card`. -/
theorem card_regActiveCoarseLinks_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ_B : Finset (Site4D Nc)) :
    (regActiveCoarseLinks Nc Λ_B).card ≤ 8 * Λ_B.card := by
  have h1 : (Finset.univ.filter fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ_B).card = 4 * Λ_B.card := by
    have hprod : (Finset.univ.filter fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ_B) =
        Λ_B ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext ⟨z, μ⟩; simp [Finset.mem_product]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
  have h2 : (Finset.univ.filter fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_B).card =
      4 * Λ_B.card := by
    let eqv : Link4D Nc ≃ Link4D Nc :=
      { toFun := fun ℓ ↦ (shiftSiteEquiv_ehrp ℓ.2 ℓ.1, ℓ.2)
        invFun := fun ℓ ↦ ((shiftSiteEquiv_ehrp ℓ.2).symm ℓ.1, ℓ.2)
        left_inv := fun ⟨z, μ⟩ ↦ by simp
        right_inv := fun ⟨z, μ⟩ ↦ by simp }
    have hc := card_filter_equiv_ehrp eqv (fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ_B)
    dsimp only [eqv, shiftSiteEquiv_ehrp] at hc
    exact hc.trans h1
  have hsub : regActiveCoarseLinks Nc Λ_B ⊆
      (Finset.univ.filter fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ_B) ∪
        (Finset.univ.filter fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_B) := fun ℓ hℓ ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hℓ).2
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [h1, h2]; omega))

private lemma torusCoordDist_self_ehrp (M : ℕ) (u : ZMod M) : torusCoordDist M u u = 0 := by
  unfold torusCoordDist; simp

/-- **`EHRP1` (`cellPlaqFinset_subset_plaqTouchesFinset`).**
    Every cell plaquette of every cell `z ∈ Λ_B` belongs to `plaqTouchesFinset hNf Λ_B`, and
    `plaqTouchesFinset hNf Λ_B` is contained in `regCollarPlaquettes hNf Λ_B`. -/
theorem cellPlaqFinset_subset_plaqTouchesFinset {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc)) :
    (∀ z ∈ Λ_B, cellPlaqFinset (Nf := Nf) z ⊆ plaqTouchesFinset hNf Λ_B) ∧
    plaqTouchesFinset hNf Λ_B ⊆ regCollarPlaquettes hNf Λ_B := by
  refine ⟨fun z hz q hq ↦ ?_, fun p hp ↦ ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl ?_⟩
    rw [fineBlock4D_of_mem_cellPlaqFinset hNf hq]
    exact hz
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    rcases (Finset.mem_filter.mp hp).2 with h0 | h1 | h2 | h3
    · exact subset_regCollarBlocks 1 Λ_B h0
    · rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.1 with he | he
      · rw [he] at h1; exact subset_regCollarBlocks 1 Λ_B h1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1, ?_⟩
        rw [he]; exact siteInfDist_shiftSite4D_le_one _ _
    · rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.2 with he | he
      · rw [he] at h2; exact subset_regCollarBlocks 1 Λ_B h2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2, ?_⟩
        rw [he]; exact siteInfDist_shiftSite4D_le_one _ _
    · set μ := p.2.1.1
      set ν := p.2.1.2
      have hne : μ ≠ ν := ne_of_lt p.2.2
      set z₀ := fineBlock4D hNf p.1
      set z₁ := fineBlock4D hNf (shiftSite4D p.1 μ)
      set z₂ := fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 μ) ν)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₂, h3, ?_⟩
      have h1 : z₁ = z₀ ∨ z₁ = shiftSite4D z₀ μ :=
        fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 μ
      have h2 : z₂ = z₁ ∨ z₂ = shiftSite4D z₁ ν :=
        fineBlock4D_shiftSite4D_eq_or_shift hNf (shiftSite4D p.1 μ) ν
      unfold siteInfDist
      refine Finset.sup_le fun ρ _ ↦ ?_
      rcases h2 with h2e | h2s <;> rcases h1 with h1e | h1s
      · rw [h2e, h1e, torusCoordDist_self_ehrp]; exact Nat.zero_le 1
      · rw [h2e]
        by_cases hρ : ρ = μ
        · rw [hρ, h1s]
          have hd := siteInfDist_shiftSite4D_le_one z₀ μ
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nc α) (z₀ α)
            (shiftSite4D z₀ μ α)) (Finset.mem_univ μ)).trans hd
        · simp only [h1s, shiftSite4D, Function.update_of_ne hρ, torusCoordDist_self_ehrp]
          exact Nat.zero_le 1
      · rw [h2s, h1e]
        by_cases hρ : ρ = ν
        · rw [hρ]
          have hd := siteInfDist_shiftSite4D_le_one z₀ ν
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nc α) (z₀ α)
            (shiftSite4D z₀ ν α)) (Finset.mem_univ ν)).trans hd
        · simp only [shiftSite4D, Function.update_of_ne hρ, torusCoordDist_self_ehrp]
          exact Nat.zero_le 1
      · by_cases hρν : ρ = ν
        · rw [hρν]
          have hcoord : shiftSite4D (shiftSite4D z₀ μ) ν ν = shiftSite4D z₀ ν ν := by
            simp only [shiftSite4D, Function.update_self, Function.update_of_ne (Ne.symm hne)]
          rw [h2s, h1s, hcoord]
          have hd := siteInfDist_shiftSite4D_le_one z₀ ν
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nc α) (z₀ α)
            (shiftSite4D z₀ ν α)) (Finset.mem_univ ν)).trans hd
        · rw [h2s, shiftSite4D, Function.update_of_ne hρν, h1s]
          by_cases hρμ : ρ = μ
          · rw [hρμ]
            have hd := siteInfDist_shiftSite4D_le_one z₀ μ
            exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nc α) (z₀ α)
              (shiftSite4D z₀ μ α)) (Finset.mem_univ μ)).trans hd
          · simp [shiftSite4D, Function.update_of_ne hρμ, torusCoordDist_self_ehrp]

private lemma shiftSite4D_comm_ehrp {N : Fin 4 → ℕ} (y : Site4D N) (μ ν : Fin 4) :
    shiftSite4D (shiftSite4D y ν) μ = shiftSite4D (shiftSite4D y μ) ν := by
  funext ρ
  by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
  · subst h1; subst h2; rfl
  · subst h1; simp [shiftSite4D, h2]
  · subst h2; simp [shiftSite4D, h1]
  · simp [shiftSite4D, h1, h2]

/-- **`EHRP1` (`plaquetteHolonomy4D_congr_off_endpointHole`).**
    Two fine fields agreeing off `endpointHolePred hNf Λ_B` have identical holonomy on every
    plaquette outside `plaqTouchesFinset hNf Λ_B`. -/
theorem plaquetteHolonomy4D_congr_off_endpointHole {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ endpointHolePred hNf Λ_B e → U₁ e = U₂ e)
    {p : Plaquette4D Nf} (hp : p ∉ plaqTouchesFinset hNf Λ_B) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have hnot : ¬ plaqVertexTouches hNf Λ_B p := fun hv ↦
    hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv⟩)
  unfold plaqVertexTouches at hnot
  rcases not_or.mp hnot with ⟨hv0, hrest1⟩
  rcases not_or.mp hrest1 with ⟨hv1, hrest2⟩
  rcases not_or.mp hrest2 with ⟨hv2, hv3⟩
  have hv3' : fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) ∉ Λ_B := by
    rwa [shiftSite4D_comm_ehrp]
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hU (p.1, p.2.1.1) (not_or.mpr ⟨hv0, hv1⟩),
    hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) (not_or.mpr ⟨hv1, hv3⟩),
    hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) (not_or.mpr ⟨hv2, hv3'⟩),
    hU (p.1, p.2.1.2) (not_or.mpr ⟨hv0, hv2⟩)]

private lemma shiftSite4D_blockSite4D_false_ehrp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStep_blockSite4D_congr_ehrp {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ endpointHolePred hNf Λ_B e → U₁ e = U₂ e)
    {z : Site4D Nc} (hz : z ∉ Λ_B) (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool)
    (hξ : b = true → ξ ν = false) :
    (∃ ξ' : Fin 4 → Bool,
      condStepSite (blockSite4D (Nf := Nf) z ξ) ν b = blockSite4D (Nf := Nf) z ξ' ∧
      (∀ ρ : Fin 4, ρ ≠ ν → ξ' ρ = ξ ρ)) ∧
    condStepHol U₁ (blockSite4D (Nf := Nf) z ξ) ν b =
      condStepHol U₂ (blockSite4D (Nf := Nf) z ξ) ν b := by
  cases b
  · exact ⟨⟨ξ, rfl, fun _ _ ↦ rfl⟩, rfl⟩
  · have hf : ξ ν = false := hξ rfl
    refine ⟨⟨Function.update ξ ν true, shiftSite4D_blockSite4D_false_ehrp z hf,
      fun ρ hρ ↦ Function.update_of_ne hρ true ξ⟩, ?_⟩
    change U₁ (blockSite4D z ξ, ν) = U₂ (blockSite4D z ξ, ν)
    refine hU _ (not_or.mpr ⟨?_, ?_⟩)
    · rwa [fineBlock4D_blockSite4D hNf z ξ]
    · rw [shiftSite4D_blockSite4D_false_ehrp z hf, fineBlock4D_blockSite4D hNf z]
      exact hz

private lemma fwdTransPath_congr_off_endpointHole_ehrp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ endpointHolePred hNf Λ_B e → U₁ e = U₂ e)
    {z : Site4D Nc} (hz : z ∉ Λ_B) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath U₁ (dblSite4D z) η σ = fwdTransPath U₂ (dblSite4D z) η σ := by
  have hne : ∀ {i j : Fin 4}, i ≠ j → σ i ≠ σ j := fun hij h ↦ hij (σ.injective h)
  have h0_eq : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
    (blockSite4D_zeroParity z).symm
  obtain ⟨⟨ξ₁, hy₁, hξ₁⟩, hc₀⟩ := condStep_blockSite4D_congr_ehrp hNf Λ_B hU hz
    (fun _ ↦ false) (σ 0) (η (σ 0)) (fun _ ↦ rfl)
  obtain ⟨⟨ξ₂, hy₂, hξ₂⟩, hc₁⟩ := condStep_blockSite4D_congr_ehrp hNf Λ_B hU hz
    ξ₁ (σ 1) (η (σ 1)) (fun _ ↦ hξ₁ (σ 1) (hne (by decide)))
  obtain ⟨⟨ξ₃, hy₃, hξ₃⟩, hc₂⟩ := condStep_blockSite4D_congr_ehrp hNf Λ_B hU hz
    ξ₂ (σ 2) (η (σ 2)) (fun _ ↦ (hξ₂ (σ 2) (hne (by decide))).trans
      (hξ₁ (σ 2) (hne (by decide))))
  obtain ⟨_, hc₃⟩ := condStep_blockSite4D_congr_ehrp hNf Λ_B hU hz
    ξ₃ (σ 3) (η (σ 3)) (fun _ ↦ (hξ₃ (σ 3) (hne (by decide))).trans
      ((hξ₂ (σ 3) (hne (by decide))).trans (hξ₁ (σ 3) (hne (by decide)))))
  unfold fwdTransPath
  dsimp only
  rw [h0_eq, hc₀, hy₁, hc₁, hy₂, hc₂, hy₃, hc₃]

/-- **`EHRP1` (`stapledLinkKer_congr_off_endpointHole`).**
    Two fine fields agreeing off `endpointHolePred hNf Λ_B` have identical stapled link kernels
    at every coarse link outside `regActiveCoarseLinks Nc Λ_B`. -/
theorem stapledLinkKer_congr_off_endpointHole (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ) (Λ_B : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ endpointHolePred hNf Λ_B e → U₁ e = U₂ e)
    {ℓ : Link4D Nc} (hℓ : ℓ ∉ regActiveCoarseLinks Nc Λ_B) (v : G) :
    stapledLinkKer G s a U₁ ℓ v = stapledLinkKer G s a U₂ ℓ v := by
  have hnot : ℓ.1 ∉ Λ_B ∧ shiftSite4D ℓ.1 ℓ.2 ∉ Λ_B := by
    have h := hℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at h
    exact h
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ := fun η hη σ ↦ by
    have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hf1 := fwdTransPath_congr_off_endpointHole_ehrp hNf Λ_B hU hnot.1 η σ
    have hf2 := fwdTransPath_congr_off_endpointHole_ehrp hNf Λ_B hU hnot.2 η σ
    have hmid : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
        blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true) :=
      shiftSite4D_blockSite4D_false_ehrp ℓ.1 hη_false
    have hb_start : fineBlock4D hNf (blockSite4D (Nf := Nf) ℓ.1 η) ∉ Λ_B := by
      rw [fineBlock4D_blockSite4D hNf]; exact hnot.1
    have hb_mid : fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) ∉ Λ_B := by
      rw [hmid, fineBlock4D_blockSite4D hNf]; exact hnot.1
    have hb_end : fineBlock4D hNf
        (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) ℓ.2) ∉ Λ_B := by
      rcases fineBlock4D_shiftSite4D_eq_or_shift hNf
          (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) ℓ.2 with he | he
      · rw [he]; exact hb_mid
      · rw [he, hmid, fineBlock4D_blockSite4D hNf]; exact hnot.2
    have hl1 : U₁ (blockSite4D ℓ.1 η, ℓ.2) = U₂ (blockSite4D ℓ.1 η, ℓ.2) :=
      hU _ (not_or.mpr ⟨hb_start, hb_mid⟩)
    have hl2 : U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) =
        U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) :=
      hU _ (not_or.mpr ⟨hb_mid, hb_end⟩)
    unfold stapledPathHolonomy longTwoStep
    rw [hf1, hf2, hl1, hl2]
  have hact_eq : ∀ w : G, stapledLinkAct s a U₁ ℓ w = stapledLinkAct s a U₂ ℓ w := fun w ↦ by
    simp_rw [stapledLinkAct_def]
    congr 1
    exact Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [hpath η hη σ]
  have hnorm_eq : stapledLinkNorm G s a U₁ ℓ = stapledLinkNorm G s a U₂ ℓ := by
    unfold stapledLinkNorm
    exact congrArg (fun f : G → ℝ ↦ ∫ w : G, f w ∂(probHaar G))
      (funext fun w ↦ congrArg Real.exp (hact_eq w))
  unfold stapledLinkKer
  rw [hact_eq v, hnorm_eq]

/-!
## Section 2 (EHRP2): Good-Remainder Pocket Removal Inequality, Exact Block-Step Density
   Split with Zero Exponential Cost Factor, and Slice-Size-Free One-Rung Peierls Bound
-/

/-- **`EHRP2` (`removal_inequality_prod_on_goodRest`).**
    Good-remainder extension of Root 939 `PRI1`: when a measurable good remainder event
    `G_good ⊆ Y` carries at least fraction `α ≥ 0` of `∫ ψ` and the gluing-cost mean bound
    `∫_{G_good} ψ(y) w(x, y) dy ≤ c * ∫_{G_good} ψ(y) dy` holds on `G_good` alone,
    `α * μ(N) * ∫ 1_E φ ψ ≤ e^(-m + b + c) * ∫ φ ψ`. -/
theorem removal_inequality_prod_on_goodRest {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X × Y → ℝ} {ψ : Y → ℝ} {w : X × Y → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (X × Y)} (hE : MeasurableSet E) {m : ℝ} (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set X} (hN : MeasurableSet N) {G_good : Set Y} (hG : MeasurableSet G_good)
    {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_mass : α * ∫ y, ψ y ∂ν ≤ ∫ y, G_good.indicator ψ y ∂ν)
    {b : ℝ} (hfill : ∀ x ∈ N, ∀ y ∈ G_good, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ}
    (hcost : ∀ x ∈ N,
      ∫ y, G_good.indicator ψ y * w (x, y) ∂ν ≤ c * ∫ y, G_good.indicator ψ y ∂ν) :
    α * μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
  have hψ_le : ∀ y, |ψ y| ≤ |Bψ| := fun y ↦ by
    rw [abs_of_nonneg (hψ_nn y)]; exact (hψ_b y).trans (le_abs_self _)
  have hφ_le : ∀ z, |φ z| ≤ |Bφ| := fun z ↦ by
    rw [abs_of_nonneg (hφ_nn z)]; exact (hφ_b z).trans (le_abs_self _)
  have hw_le : ∀ z, |w z| ≤ |Bw| := fun z ↦ (hw_b z).trans (le_abs_self _)
  have hψZ_int : Integrable ψ ν :=
    Integrable.of_bound hψ_m.aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_le y)
  have hρG_int : Integrable (G_good.indicator ψ) ν := hψZ_int.indicator hG
  have hρG_nn : ∀ y, 0 ≤ G_good.indicator ψ y := fun y ↦
    Set.indicator_nonneg (fun y' _ ↦ hψ_nn y') y
  have hρG_le : ∀ y, |G_good.indicator ψ y| ≤ |Bψ| := fun y ↦ by
    by_cases hy : y ∈ G_good
    · rw [Set.indicator_of_mem hy]; exact hψ_le y
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  have hψ2_int : Integrable (fun z : X × Y ↦ ψ z.2) (μ.prod ν) :=
    Integrable.of_bound (hψ_m.comp measurable_snd).aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hψ_le z.2)
  have hF_m : Measurable (fun z : X × Y ↦ φ z * ψ z.2) := hφ_m.mul (hψ_m.comp measurable_snd)
  have hF_int : Integrable (fun z : X × Y ↦ φ z * ψ z.2) (μ.prod ν) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (|Bφ| * |Bψ|)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hφ_le z) (hψ_le z.2) (abs_nonneg _) (abs_nonneg _))
  have hA : ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m) * ∫ y, ψ y ∂ν := by
    have hle : ∀ z : X × Y,
        E.indicator (fun z ↦ φ z * ψ z.2) z ≤ Real.exp (-m) * ψ z.2 := fun z ↦ by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact mul_le_mul_of_nonneg_right (hgain z hz) (hψ_nn z.2)
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (Real.exp_pos _).le (hψ_nn z.2)
    have hmono := integral_mono (hF_int.indicator hE) (hψ2_int.const_mul (Real.exp (-m))) hle
    have hval : ∫ z : X × Y, Real.exp (-m) * ψ z.2 ∂(μ.prod ν) =
        Real.exp (-m) * ∫ y, ψ y ∂ν := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ hψ2_int]
      simp only [integral_const, probReal_univ, one_smul]
    rwa [hval] at hmono
  have hB : μ.real N * (Real.exp (-(b + c)) * (α * ∫ y, ψ y ∂ν)) ≤
      ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
    rw [MeasureTheory.integral_prod _ hF_int]
    have hpt : ∀ x, N.indicator
          (fun _ ↦ Real.exp (-(b + c)) * (α * ∫ y, ψ y ∂ν)) x ≤
        ∫ y, φ (x, y) * ψ (x, y).2 ∂ν := fun x ↦ by
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx]
        have hwx_m : Measurable (fun y ↦ w (x, y)) :=
          hw_m.comp (measurable_const.prodMk measurable_id)
        have hφx_m : Measurable (fun y ↦ φ (x, y)) :=
          hφ_m.comp (measurable_const.prodMk measurable_id)
        have hρ_m : Measurable (G_good.indicator ψ) := hψ_m.indicator hG
        have hρw : Integrable (fun y ↦ G_good.indicator ψ y * w (x, y)) ν :=
          Integrable.of_bound (hρ_m.mul hwx_m).aestronglyMeasurable (|Bψ| * |Bw|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hρG_le y) (hw_le (x, y)) (abs_nonneg _) (abs_nonneg _))
        have hρe : Integrable (fun y ↦ G_good.indicator ψ y * Real.exp (-(w (x, y)))) ν :=
          Integrable.of_bound
            (hρ_m.mul (Real.measurable_exp.comp hwx_m.neg)).aestronglyMeasurable
            (|Bψ| * Real.exp |Bw|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul (hρG_le y) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
                (abs_nonneg _)
              exact (neg_le_abs _).trans (hw_le (x, y)))
        have hφψx : Integrable (fun y ↦ φ (x, y) * ψ y) ν :=
          Integrable.of_bound (hφx_m.mul hψ_m).aestronglyMeasurable (|Bφ| * |Bψ|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hφ_le (x, y)) (hψ_le y) (abs_nonneg _) (abs_nonneg _))
        have hJ := exp_neg_mul_integral_le_integral_mul_exp_neg ν hρG_nn hρG_int hρw hρe
          (hcost x hx)
        have hstep : Real.exp (-b) *
              ∫ y, G_good.indicator ψ y * Real.exp (-(w (x, y))) ∂ν ≤
            ∫ y, φ (x, y) * ψ y ∂ν := by
          rw [← integral_const_mul]
          refine integral_mono (hρe.const_mul _) hφψx fun y ↦ ?_
          change Real.exp (-b) * (G_good.indicator ψ y * Real.exp (-(w (x, y)))) ≤
            φ (x, y) * ψ y
          by_cases hy : y ∈ G_good
          · rw [Set.indicator_of_mem hy]
            have he : Real.exp (-b) * (ψ y * Real.exp (-(w (x, y)))) =
                ψ y * Real.exp (-(b + w (x, y))) := by
              rw [neg_add, Real.exp_add]; ring
            rw [he, mul_comm (φ (x, y))]
            exact mul_le_mul_of_nonneg_left (hfill x hx y hy) (hψ_nn y)
          · rw [Set.indicator_of_notMem hy, zero_mul, mul_zero]
            exact mul_nonneg (hφ_nn (x, y)) (hψ_nn y)
        calc Real.exp (-(b + c)) * (α * ∫ y, ψ y ∂ν)
            ≤ Real.exp (-(b + c)) * ∫ y, G_good.indicator ψ y ∂ν :=
              mul_le_mul_of_nonneg_left hα_mass (Real.exp_pos _).le
          _ = Real.exp (-b) * (Real.exp (-c) * ∫ y, G_good.indicator ψ y ∂ν) := by
              rw [neg_add, Real.exp_add]; ring
          _ ≤ Real.exp (-b) * ∫ y, G_good.indicator ψ y * Real.exp (-(w (x, y))) ∂ν :=
              mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
          _ ≤ ∫ y, φ (x, y) * ψ y ∂ν := hstep
      · rw [Set.indicator_of_notMem hx]
        exact integral_nonneg fun _ ↦ mul_nonneg (hφ_nn _) (hψ_nn _)
    have hmono := integral_mono ((integrable_const _).indicator hN)
      hF_int.integral_prod_left hpt
    rwa [integral_indicator_const _ hN, smul_eq_mul] at hmono
  have hαN_nn : 0 ≤ α * μ.real N := mul_nonneg hα_nn measureReal_nonneg
  have h1 : Real.exp (-m + b + c) * Real.exp (-(b + c)) = Real.exp (-m) := by
    rw [← Real.exp_add]; congr 1; ring
  calc α * μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν)
      ≤ α * μ.real N * (Real.exp (-m) * ∫ y, ψ y ∂ν) := mul_le_mul_of_nonneg_left hA hαN_nn
    _ = Real.exp (-m + b + c) *
          (μ.real N * (Real.exp (-(b + c)) * (α * ∫ y, ψ y ∂ν))) := by
        rw [← h1]; ring
    _ ≤ Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

/-- **`EHRP2` (`removal_inequality_linkSet_on_goodRest`).**
    Link-slice product-Haar version of `removal_inequality_prod_on_goodRest` for any decidable
    link set `S` and hole predicate `P : Subtype S → Prop`. -/
theorem removal_inequality_linkSet_on_goodRest (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (S : Link4D Nf → Prop) [DecidablePred S]
    (P : Subtype S → Prop) [DecidablePred P]
    {φ : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ} {ψ : ({e // ¬ P e} → G) → ℝ}
    {w : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (({e // P e} → G) × ({e // ¬ P e} → G))} (hE : MeasurableSet E) {m : ℝ}
    (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set ({e // P e} → G)} (hN : MeasurableSet N)
    {G_good : Set ({e // ¬ P e} → G)} (hG : MeasurableSet G_good)
    {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_mass : α * ∫ y, ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
      ∫ y, G_good.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)))
    {b : ℝ} (hfill : ∀ x ∈ N, ∀ y ∈ G_good, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ}
    (hcost : ∀ x ∈ N,
      ∫ y, G_good.indicator ψ y * w (x, y)
          ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
        c * ∫ y, G_good.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G))) :
    α * (Measure.pi (fun _ : {e // P e} ↦ probHaar G)).real N *
        ∫ u : Subtype S → G, E.indicator (fun z ↦ φ z * ψ z.2)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u)
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) ≤
      Real.exp (-m + b + c) *
        ∫ u : Subtype S → G,
          φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
            ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P)
      (Measure.pi (fun _ : Subtype S ↦ probHaar G))
      ((Measure.pi (fun _ : {e // P e} ↦ probHaar G)).prod
        (Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Subtype S ↦ probHaar G) P
  rw [hmp.integral_comp' (fun z ↦ E.indicator (fun z ↦ φ z * ψ z.2) z),
    hmp.integral_comp' (fun z ↦ φ z * ψ z.2)]
  exact removal_inequality_prod_on_goodRest _ _ hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b
    hE hgain hN hG hα_nn hα_mass hfill hcost

/-- **`EHRP2` (`holeTouchDensity`).**
    Hole-touching factor of the block-step density for `Λ_B`: active coarse link kernels of `Λ_B`
    times `exp(-β * ∑_{p ∈ plaqTouchesFinset Λ_B} deficit(W, p))`. -/
def holeTouchDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ_B : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) *
    Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p)))

/-- **`EHRP2` (`holeRestDensity`).**
    Vertex-disjoint remainder factor of the block-step density off `Λ_B`: non-active coarse link
    kernels times `exp(β |plaqTouchesFinset| d + β ∑_{p ∉ plaqTouchesFinset} s(W_p))`. -/
def holeRestDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ_B : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ_B)ᶜ, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) *
    Real.exp (β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) * (d : ℝ) +
      β * ∑ p ∈ (plaqTouchesFinset hNf Λ_B)ᶜ, charPlaq G R (plaquetteHolonomy4D W p))

/-- **`EHRP2` (`holeTouchCost`).**
    Gluing cost on `plaqTouchesFinset hNf Λ_B` and `regActiveCoarseLinks Nc Λ_B`. -/
def holeTouchCost {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ_B : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) : ℝ :=
  β * (∑ p ∈ plaqTouchesFinset hNf Λ_B, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) +
    a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W ℓ (Vc ℓ)

/-- **`EHRP2` (`holeTouchCost_le_regionalCost`).**
    For `0 ≤ β`, `0 ≤ holeTouchCost` (when `0 ≤ a` and `G` is compact second-countable) and
    `holeTouchCost R hNf a β Λ_B Vc W ≤ regionalCost R hNf a β Λ_B Vc W`. -/
theorem holeTouchCost_le_regionalCost (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ_B : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (W : Link4D Nf → G) :
    0 ≤ holeTouchCost R hNf a β Λ_B Vc W ∧
    holeTouchCost R hNf a β Λ_B Vc W ≤ regionalCost R hNf a β Λ_B Vc W := by
  have hd_nn : ∀ p : Plaquette4D Nf,
      0 ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p) := fun p ↦ by
    have h := (abs_le.mp (abs_charPlaq_le_dim G R (plaquetteHolonomy4D W p))).2
    linarith
  have hsub := (cellPlaqFinset_subset_plaqTouchesFinset hNf Λ_B).2
  refine ⟨add_nonneg (mul_nonneg hβ (Finset.sum_nonneg fun p _ ↦ hd_nn p))
    (mul_nonneg ha (Finset.sum_nonneg fun ℓ _ ↦ stapledPathDeficit_nonneg G R W ℓ (Vc ℓ))), ?_⟩
  unfold holeTouchCost regionalCost
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hd_nn p) hβ) le_rfl

/-- **`EHRP2` (`blockStepDensity_eq_holeTouch_mul_holeRest`).**
    Exact factorization of the block-step density into
    `holeTouchDensity * holeRestDensity`. -/
theorem blockStepDensity_eq_holeTouch_mul_holeRest (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ_B : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a W Vc *
        wilsonBoltzmann4D (charPlaq G R) β W =
      holeTouchDensity G R hNf a β Λ_B Vc W * holeRestDensity G R hNf a β Λ_B Vc W := by
  unfold holeTouchDensity holeRestDensity stapledBlockKer wilsonBoltzmann4D wilsonAction4D
  have hker : (∏ ℓ : Link4D Nc, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) =
      (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) *
        ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ_B)ᶜ, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ) :=
    (Finset.prod_mul_prod_compl (regActiveCoarseLinks Nc Λ_B) _).symm
  have hplaq : β * (∑ p : Plaquette4D Nf, charPlaq G R (plaquetteHolonomy4D W p)) =
      (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) +
        (β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) * (d : ℝ) +
          β * ∑ p ∈ (plaqTouchesFinset hNf Λ_B)ᶜ, charPlaq G R (plaquetteHolonomy4D W p)) := by
    rw [← Finset.sum_add_sum_compl (plaqTouchesFinset hNf Λ_B)
      (fun p ↦ charPlaq G R (plaquetteHolonomy4D W p))]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hker, hplaq, Real.exp_add]
  ring

/-- **`EHRP2` (`holeRestDensity_congr_off_endpointHole`).**
    `holeRestDensity` is completely independent of all fine links satisfying
    `endpointHolePred hNf Λ_B`. -/
theorem holeRestDensity_congr_off_endpointHole (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ_B : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {W₁ W₂ : Link4D Nf → G}
    (hW : ∀ e : Link4D Nf, ¬ endpointHolePred hNf Λ_B e → W₁ e = W₂ e) :
    holeRestDensity G R hNf a β Λ_B Vc W₁ = holeRestDensity G R hNf a β Λ_B Vc W₂ := by
  unfold holeRestDensity
  have h1 : (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ_B)ᶜ,
        stapledLinkKer G (charPlaq G R) a W₁ ℓ (Vc ℓ)) =
      ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ_B)ᶜ,
        stapledLinkKer G (charPlaq G R) a W₂ ℓ (Vc ℓ) :=
    Finset.prod_congr rfl fun ℓ hℓ ↦
      stapledLinkKer_congr_off_endpointHole G hNf (charPlaq G R) a Λ_B hW
        (Finset.mem_compl.mp hℓ) (Vc ℓ)
  have h2 : (∑ p ∈ (plaqTouchesFinset hNf Λ_B)ᶜ, charPlaq G R (plaquetteHolonomy4D W₁ p)) =
      ∑ p ∈ (plaqTouchesFinset hNf Λ_B)ᶜ, charPlaq G R (plaquetteHolonomy4D W₂ p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [plaquetteHolonomy4D_congr_off_endpointHole hNf Λ_B hW (Finset.mem_compl.mp hp)]
  rw [h1, h2]

/-- **`EHRP2` (`holeTouchDensity_le_on_badCellSet`).**
    Zero-`exp(+cost)` upper bound on `holeTouchDensity`: globally bounded by `C_K ^ |act(Λ_B)|`,
    and whenever every cell of `B ⊆ Λ_B` is bad at `(δ_f, δ_w)` (`256 * δ_f ≤ δ_w`), bounded by
    `C_K ^ |act(Λ_B)| * exp(-|B| * min(β δ_f, a (δ_w / 2 - 128 δ_f)))` with **no `y`-dependent
    gluing cost factor**. -/
theorem holeTouchDensity_le_on_badCellSet (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ_B : Finset (Site4D Nc)) (Vc : Link4D Nc → G) :
    let CK := Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
    (∀ W : Link4D Nf → G, holeTouchDensity G R hNf a β Λ_B Vc W ≤
      CK ^ (regActiveCoarseLinks Nc Λ_B).card) ∧
    (∀ {B : Finset (Site4D Nc)} (_hB : B ⊆ Λ_B) {δ_f δ_w : ℝ} (_hδf : 0 ≤ δ_f)
      (_hgap : 256 * δ_f ≤ δ_w) (W : Link4D Nf → G),
      (∀ z ∈ B,
        (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
          δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q)) ∨
        (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
          ((longTwoStep W (dblSite4D z) μ)⁻¹ * Vc (z, μ)))) →
      holeTouchDensity G R hNf a β Λ_B Vc W ≤
        CK ^ (regActiveCoarseLinks Nc Λ_B).card *
          Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))))) := by
  intro CK
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hd_nn : ∀ (W : Link4D Nf → G) (p : Plaquette4D Nf),
      0 ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p) := fun W p ↦ by
    have h := (abs_le.mp (abs_charPlaq_le_dim G R (plaquetteHolonomy4D W p))).2
    linarith
  refine ⟨fun W ↦ ?_, fun {B} hB {δ_f δ_w} hδf hgap W hbad ↦ ?_⟩
  · unfold holeTouchDensity
    have hker : (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
          stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) ≤
        CK ^ (regActiveCoarseLinks Nc Λ_B).card := by
      calc (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
              stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ))
          ≤ ∏ _ℓ ∈ regActiveCoarseLinks Nc Λ_B, CK :=
            Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos G hs a W ℓ (Vc ℓ)).le)
              fun ℓ _ ↦ by
                have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a W ℓ (Vc ℓ) (Vc ℓ)
                rw [abs_of_nonneg ha, sub_self, mul_zero, Real.exp_zero, mul_one] at h
                exact h
        _ = CK ^ (regActiveCoarseLinks Nc Λ_B).card := Finset.prod_const CK
    have hexp_le1 : Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have hsum_nn := Finset.sum_nonneg fun p (_ : p ∈ plaqTouchesFinset hNf Λ_B) ↦ hd_nn W p
      nlinarith
    exact (mul_le_mul hker hexp_le1 (Real.exp_pos _).le (by dsimp [CK]; positivity)).trans_eq
      (mul_one _)
  · have hPsub : ∀ z ∈ B, cellPlaqFinset (Nf := Nf) z ⊆ plaqTouchesFinset hNf Λ_B :=
      fun z hz ↦ (cellPlaqFinset_subset_plaqTouchesFinset hNf Λ_B).1 z (hB hz)
    have hAsub : ∀ z ∈ B, ∀ μ : Fin 4, (z, μ) ∈ regActiveCoarseLinks Nc Λ_B :=
      fun z hz μ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hB hz)⟩
    obtain ⟨v₀, hgain⟩ := badCellSet_gain_le G R hNf ha hβ hδf hgap B
      (plaqTouchesFinset hNf Λ_B) (regActiveCoarseLinks Nc Λ_B) hPsub hAsub W Vc hbad
    have hker : (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
          stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) ≤
        CK ^ (regActiveCoarseLinks Nc Λ_B).card *
          Real.exp (-a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
            (stapledPathDeficit R W ℓ (Vc ℓ) - stapledPathDeficit R W ℓ (v₀ ℓ))) := by
      calc (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
              stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ))
          ≤ ∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
              (CK * Real.exp (-a * (stapledPathDeficit R W ℓ (Vc ℓ) -
                stapledPathDeficit R W ℓ (v₀ ℓ)))) :=
            Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos G hs a W ℓ (Vc ℓ)).le)
              fun ℓ _ ↦ by
                have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a W ℓ (Vc ℓ) (v₀ ℓ)
                rwa [abs_of_nonneg ha] at h
        _ = CK ^ (regActiveCoarseLinks Nc Λ_B).card *
              Real.exp (-a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
                (stapledPathDeficit R W ℓ (Vc ℓ) - stapledPathDeficit R W ℓ (v₀ ℓ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]
    unfold holeTouchDensity
    calc (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) *
            Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p)))
        ≤ (CK ^ (regActiveCoarseLinks Nc Λ_B).card *
              Real.exp (-a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
                (stapledPathDeficit R W ℓ (Vc ℓ) - stapledPathDeficit R W ℓ (v₀ ℓ)))) *
            Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) :=
          mul_le_mul_of_nonneg_right hker (Real.exp_pos _).le
      _ = CK ^ (regActiveCoarseLinks Nc Λ_B).card *
            Real.exp (-(β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
                ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p)) +
              a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
                (stapledPathDeficit R W ℓ (Vc ℓ) - stapledPathDeficit R W ℓ (v₀ ℓ)))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ CK ^ (regActiveCoarseLinks Nc Λ_B).card *
            Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (by dsimp [CK]; positivity)

/-- **`EHRP2` (`holeTouchDensity_ge_on_fillingBall`).**
    Lower bound on `holeTouchDensity` across linkwise `ε`-perturbations `W` of a reference
    configuration `W_c`:
    `exp(-((1 + τ)(16 β |plaqTouches| + 112 a |act|) ε + (1 + θ) holeTouchCost(W_c)))
     ≤ holeTouchDensity(W)`. -/
theorem holeTouchDensity_ge_on_fillingBall (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ ε : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) (hε : 0 ≤ ε)
    (Λ_B : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (W W_c : Link4D Nf → G)
    (hlink : ∀ e : Link4D Nf, pairDeficit R (W_c e) (W e) ≤ ε) :
    Real.exp (-(((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
        (1 + θ) * holeTouchCost R hNf a β Λ_B Vc W_c)) ≤
      holeTouchDensity G R hNf a β Λ_B Vc W := by
  have hker_ge : Real.exp (-a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
        stapledPathDeficit R W ℓ (Vc ℓ)) ≤
      ∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
      fun ℓ _ ↦ exp_neg_mul_deficit_le_stapledLinkKer G R ha W ℓ (Vc ℓ)
  have hplaq_le : (∑ p ∈ plaqTouchesFinset hNf Λ_B,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) ≤
      (1 + θ) * (∑ p ∈ plaqTouchesFinset hNf Λ_B,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W_c p))) +
        (1 + τ) * (((plaqTouchesFinset hNf Λ_B).card : ℝ) * (16 * ε)) := by
    calc (∑ p ∈ plaqTouchesFinset hNf Λ_B,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p)))
        ≤ ∑ p ∈ plaqTouchesFinset hNf Λ_B,
            ((1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W_c p)) +
              (1 + τ) * (16 * ε)) :=
          Finset.sum_le_sum fun p _ ↦ plaquetteDeficit_le_of_linkwise R hθ hθτ hlink p
      _ = (1 + θ) * (∑ p ∈ plaqTouchesFinset hNf Λ_B,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W_c p))) +
          (1 + τ) * (((plaqTouchesFinset hNf Λ_B).card : ℝ) * (16 * ε)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hpath_le : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W ℓ (Vc ℓ)) ≤
      (1 + θ) * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W_c ℓ (Vc ℓ)) +
        (1 + τ) * (((regActiveCoarseLinks Nc Λ_B).card : ℝ) * (112 * ε)) := by
    calc (∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W ℓ (Vc ℓ))
        ≤ ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B,
            ((1 + θ) * stapledPathDeficit R W_c ℓ (Vc ℓ) + (1 + τ) * (112 * ε)) :=
          Finset.sum_le_sum fun ℓ _ ↦ stapledPathDeficit_le_of_linkwise R hθ hθτ hε hlink ℓ (Vc ℓ)
      _ = (1 + θ) * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W_c ℓ (Vc ℓ)) +
          (1 + τ) * (((regActiveCoarseLinks Nc Λ_B).card : ℝ) * (112 * ε)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hcost_W : holeTouchCost R hNf a β Λ_B Vc W ≤
      ((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
        (1 + θ) * holeTouchCost R hNf a β Λ_B Vc W_c := by
    unfold holeTouchCost
    have hm1 := mul_le_mul_of_nonneg_left hplaq_le hβ
    have hm2 := mul_le_mul_of_nonneg_left hpath_le ha
    linarith
  unfold holeTouchDensity
  calc Real.exp (-(((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
            112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
          (1 + θ) * holeTouchCost R hNf a β Λ_B Vc W_c))
      ≤ Real.exp (-holeTouchCost R hNf a β Λ_B Vc W) :=
        Real.exp_le_exp.mpr (neg_le_neg hcost_W)
    _ = Real.exp (-a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledPathDeficit R W ℓ (Vc ℓ)) *
          Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) := by
        unfold holeTouchCost; rw [← Real.exp_add]; congr 1; ring
    _ ≤ (∏ ℓ ∈ regActiveCoarseLinks Nc Λ_B, stapledLinkKer G (charPlaq G R) a W ℓ (Vc ℓ)) *
          Real.exp (-β * ∑ p ∈ plaqTouchesFinset hNf Λ_B,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D W p))) :=
        mul_le_mul_of_nonneg_right hker_ge (Real.exp_pos _).le

private def unsplitLinks_ehrp {G : Type*} {Nf : Fin 4 → ℕ}
    (S : Link4D Nf → Prop) [DecidablePred S] (P : Subtype S → Prop) [DecidablePred P]
    (x : {e : Subtype S // P e} → G) (y : {e : Subtype S // ¬ P e} → G) :
    Subtype S → G :=
  fun e ↦ if h : P e then x ⟨e, h⟩ else y ⟨e, h⟩

private lemma continuous_unsplitLinks_ehrp (G : Type*) [TopologicalSpace G] {Nf : Fin 4 → ℕ}
    (S : Link4D Nf → Prop) [DecidablePred S] (P : Subtype S → Prop) [DecidablePred P] :
    Continuous (fun z : ({e : Subtype S // P e} → G) × ({e : Subtype S // ¬ P e} → G) ↦
      unsplitLinks_ehrp S P z.1 z.2) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : P e
  · have hfn : (fun z : ({e // P e} → G) × ({e // ¬ P e} → G) ↦
        unsplitLinks_ehrp S P z.1 z.2 e) = fun z ↦ z.1 ⟨e, h⟩ := by
      funext z; simp [unsplitLinks_ehrp, h]
    rw [hfn]
    exact (continuous_apply (⟨e, h⟩ : {e : Subtype S // P e})).comp continuous_fst
  · have hfn : (fun z : ({e // P e} → G) × ({e // ¬ P e} → G) ↦
        unsplitLinks_ehrp S P z.1 z.2 e) = fun z ↦ z.2 ⟨e, h⟩ := by
      funext z; simp [unsplitLinks_ehrp, h]
    rw [hfn]
    exact (continuous_apply (⟨e, h⟩ : {e : Subtype S // ¬ P e})).comp continuous_snd

private lemma unsplitLinks_piEquiv_ehrp {G : Type*} [MeasurableSpace G] {Nf : Fin 4 → ℕ}
    (S : Link4D Nf → Prop) [DecidablePred S] (P : Subtype S → Prop) [DecidablePred P]
    (u : Subtype S → G) :
    unsplitLinks_ehrp S P
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).1
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2 = u := by
  funext e
  unfold unsplitLinks_ehrp
  by_cases h : P e <;> { simp only [h, ↓reduceDIte]; rfl }

set_option maxHeartbeats 800000 in
-- Good-remainder endpoint-hole Peierls weld threads 19 measure and locality hypotheses.
/-- **`EHRP2` (`endpointHole_badCellSet_stepSetCondExpect_le`).**
    Slice-size-free (`|S|`-independent!) one-rung Peierls bound on `stepSetCondExpect`:
    for any decidable slice `S : Link4D Nf → Prop` (however large!), any pocket `B ⊆ Λ_B`,
    any hole centre patch `c_H` on `P_H(e) := endpointHolePred hNf Λ_B e.1`, and any measurable
    good remainder event `G_good` of `holeRestDensity`-mass fraction at least `α > 0` on which
    the linear mean of `holeTouchCost(W(c_H, y))` is at most `C_mean`,
    `stepSetCondExpect S 1_A` is bounded purely in terms of `Λ_B.card`, `B.card`, `1 / α`,
    and `C_mean`, with **zero dependence on `|S|` and zero `exp(+cost)` factor**. -/
theorem endpointHole_badCellSet_stepSetCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (Λ_B B : Finset (Site4D Nc)) (hB : B ⊆ Λ_B)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c_H : {e : Subtype S // endpointHolePred hNf Λ_B e.1} → G)
    {G_good : Set ({e : Subtype S // ¬ endpointHolePred hNf Λ_B e.1} → G)}
    (hG : MeasurableSet G_good) {α C_mean : ℝ} (hα : 0 < α)
    (hα_mass :
      let P_H : Subtype S → Prop := fun e ↦ endpointHolePred hNf Λ_B e.1
      let ψ : ({e : Subtype S // ¬ P_H e} → G) → ℝ := fun y ↦
        holeRestDensity G R hNf a β Λ_B Vc (patchLinks S (unsplitLinks_ehrp S P_H c_H y) U)
      α * ∫ y, ψ y ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G)) ≤
        ∫ y, G_good.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G)))
    (hcost_mean :
      let P_H : Subtype S → Prop := fun e ↦ endpointHolePred hNf Λ_B e.1
      let ψ : ({e : Subtype S // ¬ P_H e} → G) → ℝ := fun y ↦
        holeRestDensity G R hNf a β Λ_B Vc (patchLinks S (unsplitLinks_ehrp S P_H c_H y) U)
      let w_c : ({e : Subtype S // ¬ P_H e} → G) → ℝ := fun y ↦
        holeTouchCost R hNf a β Λ_B Vc (patchLinks S (unsplitLinks_ehrp S P_H c_H y) U)
      ∫ y, G_good.indicator ψ y * w_c y
          ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G)) ≤
        C_mean * ∫ y, G_good.indicator ψ y
          ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G))) :
    let CK := Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
    let b₀ := (1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
      112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε
    let m_gain := (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (1 / α) * CK ^ (regActiveCoarseLinks Nc Λ_B).card *
        (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card)) *
        Real.exp (b₀ + (1 + θ) * C_mean - m_gain) := by
  intro CK b₀ m_gain
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hε_pos : 0 < ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := not_lt.mp hneg
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  let P_H : Subtype S → Prop := fun e ↦ endpointHolePred hNf Λ_B e.1
  let W_of : (({e // P_H e} → G) × ({e // ¬ P_H e} → G)) → (Link4D Nf → G) :=
    fun z ↦ patchLinks S (unsplitLinks_ehrp S P_H z.1 z.2) U
  have hW_c : Continuous W_of :=
    ((continuous_patchLinks_pair G S).comp
      (continuous_const.prodMk (continuous_unsplitLinks_ehrp G S P_H)))
  have hCK_pos : 0 < CK ^ (regActiveCoarseLinks Nc Λ_B).card := by
    dsimp only [CK]; positivity
  let φ : (({e // P_H e} → G) × ({e // ¬ P_H e} → G)) → ℝ :=
    fun z ↦ (CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
      holeTouchDensity G R hNf a β Λ_B Vc (W_of z)
  let ψ : ({e // ¬ P_H e} → G) → ℝ :=
    fun y ↦ holeRestDensity G R hNf a β Λ_B Vc (W_of (c_H, y))
  let w_fn : (({e // P_H e} → G) × ({e // ¬ P_H e} → G)) → ℝ :=
    fun z ↦ (1 + θ) * holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, z.2))
  have hpl_c : ∀ p : Plaquette4D Nf,
      Continuous (fun W : Link4D Nf → G ↦ plaquetteHolonomy4D W p) := fun p ↦ by
    unfold plaquetteHolonomy4D
    exact (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  have htd_c : Continuous (holeTouchDensity G R hNf a β Λ_B Vc) := by
    unfold holeTouchDensity
    exact (continuous_finsetProd _ fun ℓ _ ↦ continuous_stapledLinkKer_left G hs a ℓ (Vc ℓ)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun p _ ↦ continuous_const.sub (hs.comp (hpl_c p)))))
  have hrd_c : Continuous (holeRestDensity G R hNf a β Λ_B Vc) := by
    unfold holeRestDensity
    exact (continuous_finsetProd _ fun ℓ _ ↦ continuous_stapledLinkKer_left G hs a ℓ (Vc ℓ)).mul
      (Real.continuous_exp.comp (continuous_const.add (continuous_const.mul
        (continuous_finsetSum _ fun p _ ↦ hs.comp (hpl_c p)))))
  have htc_c : Continuous (holeTouchCost R hNf a β Λ_B Vc) := by
    unfold holeTouchCost
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs.comp (hpl_c p)))).add
      (continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
        continuous_stapledPathDeficit R ℓ (Vc ℓ)))
  have hφ_c : Continuous φ := continuous_const.mul (htd_c.comp hW_c)
  have hψ_c : Continuous ψ := hrd_c.comp (hW_c.comp (continuous_const.prodMk continuous_id))
  have hw_c : Continuous w_fn :=
    continuous_const.mul (htc_c.comp (hW_c.comp (continuous_const.prodMk continuous_snd)))
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦
    mul_nonneg (inv_nonneg.mpr hCK_pos.le)
      (mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ (stapledLinkKer_pos G hs a _ ℓ _).le)
        (Real.exp_pos _).le)
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦
    mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ (stapledLinkKer_pos G hs a _ ℓ _).le)
      (Real.exp_pos _).le
  have hφ_bd : ∀ z, φ z ≤ 1 := fun z ↦ by
    dsimp only [φ]
    rw [inv_mul_le_iff₀ hCK_pos, mul_one]
    exact (holeTouchDensity_le_on_badCellSet G R hd hNf ha hβ Λ_B Vc).1 (W_of z)
  obtain ⟨Bψ, hψ_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_c.continuousOn
  obtain ⟨Bw, hw_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hw_c.continuousOn
  let E_prod : Set (({e // P_H e} → G) × ({e // ¬ P_H e} → G)) := W_of ⁻¹' A
  have hE_m : MeasurableSet E_prod := hA.preimage hW_c.measurable
  have hgain_E : ∀ z ∈ E_prod, φ z ≤ Real.exp (-m_gain) := fun z hz ↦ by
    dsimp only [φ]
    rw [inv_mul_le_iff₀ hCK_pos]
    exact (holeTouchDensity_le_on_badCellSet G R hd hNf ha hβ Λ_B Vc).2 hB hδf hgap (W_of z)
      (hAbad (W_of z) hz)
  let N_ball : Set ({e // P_H e} → G) :=
    {x | ∀ i : {e // P_H e}, (d : ℝ) - charPlaq G R ((c_H i)⁻¹ * x i) < ε}
  have hN_m : MeasurableSet N_ball := by
    have hEq : N_ball = ⋂ i : {e // P_H e},
        {x : {e // P_H e} → G | (d : ℝ) - charPlaq G R ((c_H i)⁻¹ * x i) < ε} := by
      ext x; simp [N_ball]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_const.sub
        (hs.measurable.comp (measurable_const.mul (measurable_pi_apply i)))) measurable_const
  let b_tot := Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) + b₀
  have hfill_N : ∀ x ∈ N_ball, ∀ y ∈ G_good, Real.exp (-(b_tot + w_fn (x, y))) ≤ φ (x, y) :=
    fun x hx y _ ↦ by
      have hlink : ∀ e : Link4D Nf, pairDeficit R (W_of (c_H, y) e) (W_of (x, y) e) ≤ ε :=
        fun e ↦ by
          by_cases hS : S e
          · dsimp only [W_of]
            rw [patchLinks_of_pos S _ U hS, patchLinks_of_pos S _ U hS]
            by_cases hP : P_H ⟨e, hS⟩
            · simp only [unsplitLinks_ehrp, hP, ↓reduceDIte]
              exact (hx ⟨⟨e, hS⟩, hP⟩).le
            · simp only [unsplitLinks_ehrp, hP, ↓reduceDIte, pairDeficit_self]
              exact hε_pos.le
          · dsimp only [W_of]
            rw [patchLinks_of_neg S _ U hS, patchLinks_of_neg S _ U hS, pairDeficit_self]
            exact hε_pos.le
      have hge := holeTouchDensity_ge_on_fillingBall G R hNf ha hβ hθ hθτ hε_pos.le Λ_B Vc
        (W_of (x, y)) (W_of (c_H, y)) hlink
      dsimp only [φ, b_tot, w_fn, b₀]
      have hexp_split : Real.exp (-(Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) +
            ((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
            (1 + θ) * holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, y)))) =
          (CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
            Real.exp (-(((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
              (1 + θ) * holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, y)))) := by
        have hr : -(Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) +
              ((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
                112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
              (1 + θ) * holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, y))) =
            -Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) +
              (-(((1 + τ) * (16 * β * ((plaqTouchesFinset hNf Λ_B).card : ℝ) +
                112 * a * ((regActiveCoarseLinks Nc Λ_B).card : ℝ)) * ε) +
                (1 + θ) * holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, y)))) := by ring
        rw [hr, Real.exp_add, Real.exp_neg, Real.exp_log hCK_pos]
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hCK_pos.le)
  have hcost_w : ∀ x ∈ N_ball,
      ∫ y, G_good.indicator ψ y * w_fn (x, y)
          ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G)) ≤
        ((1 + θ) * C_mean) *
          ∫ y, G_good.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P_H e} ↦ probHaar G)) :=
    fun _ _ ↦ by
      have hfn : (fun y ↦ G_good.indicator ψ y * w_fn (c_H, y)) =
          fun y ↦ (1 + θ) * (G_good.indicator ψ y *
            holeTouchCost R hNf a β Λ_B Vc (W_of (c_H, y))) := by
        funext y; dsimp only [w_fn]; ring
      change ∫ y, G_good.indicator ψ y * w_fn (c_H, y) ∂_ ≤ _
      rw [hfn, integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcost_mean (by linarith)
  have hrem := removal_inequality_linkSet_on_goodRest G S P_H
    hφ_c.measurable hψ_c.measurable hw_c.measurable hφ_nn hψ_nn
    hφ_bd
    (fun y ↦ (le_abs_self (ψ y)).trans (by simpa only [Real.norm_eq_abs] using hψ_bd y trivial))
    (fun z ↦ by simpa only [Real.norm_eq_abs] using hw_bd z trivial)
    hE_m hgain_E hN_m hG hα.le hα_mass hfill_N hcost_w
  -- Identify `φ * ψ` with `CK^(-|act|) * (stapledBlockKer * wilsonBoltzmann4D)`
  have hprod_id : ∀ u : Subtype S → G,
      φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P_H u) *
        ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P_H u).2 =
      (CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U)) := fun u ↦ by
    set z := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P_H u
    have hWu : W_of z = patchLinks S u U := by
      dsimp only [W_of, z]
      rw [unsplitLinks_piEquiv_ehrp S P_H u]
    have hrest_eq : ψ z.2 = holeRestDensity G R hNf a β Λ_B Vc (patchLinks S u U) := by
      dsimp only [ψ]
      refine holeRestDensity_congr_off_endpointHole G R hNf a β Λ_B Vc fun e he ↦ ?_
      by_cases hS : S e
      · dsimp only [W_of]
        rw [patchLinks_of_pos S _ U hS, patchLinks_of_pos S u U hS]
        have hnotP : ¬ P_H ⟨e, hS⟩ := he
        simp only [unsplitLinks_ehrp, hnotP, ↓reduceDIte]
        rfl
      · dsimp only [W_of]
        rw [patchLinks_of_neg S _ U hS, patchLinks_of_neg S u U hS]
    dsimp only [φ]
    rw [hWu, hrest_eq, mul_assoc, ← blockStepDensity_eq_holeTouch_mul_holeRest G R hNf a β Λ_B Vc]
  have hind_id : ∀ u : Subtype S → G,
      E_prod.indicator (fun z ↦ φ z * ψ z.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P_H u) =
      (CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
          A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)) := fun u ↦ by
    set z := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P_H u
    have hWu : W_of z = patchLinks S u U := by
      dsimp only [W_of, z]; rw [unsplitLinks_piEquiv_ehrp S P_H u]
    by_cases hmem : patchLinks S u U ∈ A
    · have hzE : z ∈ E_prod := by change W_of z ∈ A; rwa [hWu]
      rw [Set.indicator_of_mem hzE, Set.indicator_of_mem hmem, mul_one, hprod_id u]
    · have hzE : z ∉ E_prod := by change W_of z ∉ A; rwa [hWu]
      rw [Set.indicator_of_notMem hzE, Set.indicator_of_notMem hmem, mul_zero, mul_zero]
  simp_rw [hind_id, hprod_id] at hrem
  rw [integral_const_mul, integral_const_mul] at hrem
  have hZ_pos : 0 < stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U :=
    stepSetPartition_pos G hs a β S Vc U
  have hball := pi_ball_mass_ge G R hM hMε c_H
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (d * (d * 2)) :=
    one_le_pow₀ (by exact_mod_cast hM)
  have hM_pos : 0 < (M : ℝ) ^ (d * (d * 2)) := lt_of_lt_of_le zero_lt_one hM_ge1
  have hcard_hole : Fintype.card {e : Subtype S // P_H e} ≤ 128 * Λ_B.card :=
    (card_endpointHole_le hNf Λ_B).2 S
  have hpow_le : (((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card {e : Subtype S // P_H e}) ≤
      ((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card) :=
    pow_le_pow_right₀ hM_ge1 hcard_hole
  have hmass_ge : (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ ≤
      (Measure.pi (fun _ : {e // P_H e} ↦ probHaar G)).real N_ball := by
    have hinv1 : (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ ≤
        (((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card {e : Subtype S // P_H e})⁻¹ :=
      inv_anti₀ (pow_pos hM_pos _) hpow_le
    have hball' : ((M : ℝ) ^ (d * (d * 2)))⁻¹ ^ Fintype.card {e : Subtype S // P_H e} ≤
        (Measure.pi (fun _ : {e // P_H e} ↦ probHaar G)).real N_ball := by
      simpa only [Measure.real, P_H, N_ball] using hball
    rw [inv_pow] at hball'
    exact hinv1.trans hball'
  have hN_pos : 0 < (Measure.pi (fun _ : {e // P_H e} ↦ probHaar G)).real N_ball :=
    lt_of_lt_of_le (inv_pos.mpr (pow_pos hM_pos _)) hmass_ge
  -- Cancel `(CK ^ |act|)⁻¹` and divide by `α * mass(N_ball) * stepSetPartition`
  rw [stepSetCondExpect_eq_div]
  have hInt_nn : 0 ≤ ∫ u : Subtype S → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
        wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
        A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
      ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    integral_nonneg fun u ↦ mul_nonneg
      (mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos _ β _).le)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hrem2 : α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ *
        ((CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
          ∫ u : Subtype S → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
              wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
              A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
            ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))) ≤
      Real.exp (-m_gain + b_tot + (1 + θ) * C_mean) *
        ((CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
          stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U) := by
    calc α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ * _
        ≤ α * (Measure.pi (fun _ : {e // P_H e} ↦ probHaar G)).real N_ball * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass_ge hα.le)
            (mul_nonneg (inv_nonneg.mpr hCK_pos.le) hInt_nn)
      _ ≤ _ := hrem
  have hexp_b : Real.exp (-m_gain + b_tot + (1 + θ) * C_mean) =
      CK ^ (regActiveCoarseLinks Nc Λ_B).card *
        Real.exp (b₀ + (1 + θ) * C_mean - m_gain) := by
    dsimp only [b_tot]
    have hr : -m_gain + (Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) + b₀) +
          (1 + θ) * C_mean =
        Real.log (CK ^ (regActiveCoarseLinks Nc Λ_B).card) +
          (b₀ + (1 + θ) * C_mean - m_gain) := by ring
    rw [hr, Real.exp_add, Real.exp_log hCK_pos]
  rw [hexp_b] at hrem2
  have hmul_ck := mul_le_mul_of_nonneg_left hrem2 hCK_pos.le
  have hlhs_eq : CK ^ (regActiveCoarseLinks Nc Λ_B).card *
      (α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ *
        ((CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
          ∫ u : Subtype S → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
              wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
              A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
            ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)))) =
      (α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹) *
        ∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
            wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
            A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
    field_simp [hCK_pos.ne']
  have hrhs_eq : CK ^ (regActiveCoarseLinks Nc Λ_B).card *
      ((CK ^ (regActiveCoarseLinks Nc Λ_B).card *
          Real.exp (b₀ + (1 + θ) * C_mean - m_gain)) *
        ((CK ^ (regActiveCoarseLinks Nc Λ_B).card)⁻¹ *
          stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U)) =
      (CK ^ (regActiveCoarseLinks Nc Λ_B).card *
        Real.exp (b₀ + (1 + θ) * C_mean - m_gain)) *
        stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := by
    field_simp [hCK_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hmul_ck
  rw [div_le_iff₀ hZ_pos]
  unfold stepSetIntegral
  have hcoef_pos : 0 < α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹ :=
    mul_pos hα (inv_pos.mpr (pow_pos hM_pos _))
  have hm_final := mul_le_mul_of_nonneg_left hmul_ck
    (mul_nonneg (div_nonneg zero_le_one hα.le) (pow_pos hM_pos (128 * Λ_B.card)).le)
  have h1_cancel : ((1 / α) * ((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card)) *
      ((α * (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card))⁻¹) *
        ∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
            wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
            A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))) =
      ∫ u : Subtype S → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
          A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
    have hpow_ne : (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card)) ≠ 0 :=
      (pow_pos hM_pos (128 * Λ_B.card)).ne'
    field_simp [hα.ne', hpow_ne]
  have h2_eq : ((1 / α) * ((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card)) *
      ((CK ^ (regActiveCoarseLinks Nc Λ_B).card *
        Real.exp (b₀ + (1 + θ) * C_mean - m_gain)) *
        stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U) =
      (1 / α) * CK ^ (regActiveCoarseLinks Nc Λ_B).card *
        (((M : ℝ) ^ (d * (d * 2))) ^ (128 * Λ_B.card)) *
        Real.exp (b₀ + (1 + θ) * C_mean - m_gain) *
        stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := by
    ring
  rw [h1_cancel, h2_eq] at hm_final
  exact hm_final

/-!
## Section 3 (EHRP3): Equipartition on the Chart Box — Mean Coordinate Displacement at a
   Curved Coarse Field and Dimension-Free Link Pair-Deficit and Gluing-Cost Equipartition
-/

private lemma boxIterIntegral_neg_symm_ehrp :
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
        exact boxIterIntegral_neg_symm_ehrp D r (fun xs ↦ f (Fin.cons (-x₀) xs))
      simp_rw [hstep]
      have hint := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons u xs))) (a := -r) (b := r)
      simpa only [neg_neg] using hint

private lemma boxProbExpect_finsetSum_ehrp {D : ℕ} {r : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hr : 0 < r) (hW_c : Continuous W) {ι : Type*} (J : Finset ι)
    {g : ι → (Fin D → ℝ) → ℝ} (hg_c : ∀ i ∈ J, Continuous (g i)) :
    boxProbExpect D (-r) r W (fun x ↦ ∑ i ∈ J, g i x) =
      ∑ i ∈ J, boxProbExpect D (-r) r W (g i) := by
  classical
  have hlt : -r < r := by linarith
  induction J using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW_c 0
  | @insert k s hk ih =>
      have hk_c : Continuous (g k) := hg_c k (Finset.mem_insert_self k s)
      have hs_c : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg_c i (Finset.mem_insert_of_mem hi)
      have hsum_c : Continuous (fun x ↦ ∑ i ∈ s, g i x) :=
        continuous_finsetSum s fun i hi ↦ hs_c i hi
      have hfn : (fun x ↦ ∑ i ∈ insert k s, g i x) = fun x ↦ g k x + ∑ i ∈ s, g i x :=
        funext fun _ ↦ Finset.sum_insert hk
      have had := boxProbExpect_add (a := -r) (b := r)
        (φ := g k) (ψ := fun x ↦ ∑ i ∈ s, g i x) hW_c hk_c hsum_c
      rw [hfn, had, ih hs_c, Finset.sum_insert hk]

/-- **`EHRP3` (`chartBox_coord_mean_displacement_and_sq_le`).**
    Mean coordinate displacement and `β`-scaled second moment under any continuous
    `(c_κ * β)`-strongly midpoint-convex chart log-density `W` on `[-r, r]^D` (`0 < r`,
    `0 < c_κ`, `0 < β`) with parity-asymmetry slope `2 * ℓ_asym`:
    `|E_W[x i]| ≤ ℓ_asym / (c_κ * β)` and
    `β * E_W[(x i)^2] ≤ 1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)`,
    completely independent of total box dimension `D`. -/
theorem chartBox_coord_mean_displacement_and_sq_le {D : ℕ} {r c_κ β ℓ_asym : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hℓ : 0 ≤ ℓ_asym)
    {W : (Fin D → ℝ) → ℝ} (hW_c : Continuous W)
    (hW_sc : MidConvexOn D (-r) r W (c_κ * β))
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2))
    (i : Fin D) :
    |boxProbExpect D (-r) r W (fun x ↦ x i)| ≤ ℓ_asym / (c_κ * β) ∧
    β * boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2) ≤
      1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β) := by
  have hlt : -r < r := by linarith
  have hκ : 0 < c_κ * β := mul_pos hcκ hβ
  have hxi_c : Continuous (fun x : Fin D → ℝ ↦ x i) := continuous_apply i
  have hxi_lip : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |x i - y i| ≤ (1 : ℝ) * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) := fun x y _ _ ↦ by
    rw [one_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin D ↦ (x j - y j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  -- 1. Mean displacement via even-to-W interpolation
  let W_fam : ℝ → (Fin D → ℝ) → ℝ :=
    fun τ x ↦ (1 - τ) * ((W x + W (-x)) / 2) + τ * W x
  have hfam_c : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Continuous (W_fam τ) := fun τ _ ↦
    (continuous_const.mul ((hW_c.add (hW_c.comp continuous_neg)).div_const 2)).add
      (continuous_const.mul hW_c)
  have hneg_box : ∀ {x : Fin D → ℝ}, (∀ j, x j ∈ Set.Icc (-r) r) →
      ∀ j, (-x) j ∈ Set.Icc (-r) r := fun {x} hx j ↦ by
    change -x j ∈ Set.Icc (-r) r
    exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
  have hfam_sc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      W_fam τ (fun j ↦ (x j + y j) / 2) ≤
        (W_fam τ x + W_fam τ y) / 2 - ((c_κ * β) / 8) * ∑ j : Fin D, (x j - y j) ^ 2 := by
    intro τ hτ x y hx hy
    have h1 := hW_sc x y hx hy
    have h2 := hW_sc (-x) (-y) (hneg_box hx) (hneg_box hy)
    have hmid_neg : (fun j : Fin D ↦ ((-x) j + (-y) j) / 2) =
        -(fun j : Fin D ↦ (x j + y j) / 2) := by
      funext j; change (-x j + -y j) / 2 = -((x j + y j) / 2); ring
    have hsq_neg : (∑ j : Fin D, ((-x) j - (-y) j) ^ 2) = ∑ j : Fin D, (x j - y j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by change (-x j - -y j) ^ 2 = _; ring
    rw [hmid_neg, hsq_neg] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith [hτ.1] : 0 ≤ (1 + τ) / 2)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith [hτ.2] : 0 ≤ (1 - τ) / 2)
    dsimp only [W_fam]; linarith
  have hfam_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y)| ≤
        ℓ_asym * |s' - s| * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) := by
    intro s _ s' _ x y hx hy
    have hid : (W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y) =
        ((s' - s) / 2) * ((W x - W (-x)) - (W y - W (-y))) := by
      dsimp only [W_fam]; ring
    rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hm := mul_le_mul_of_nonneg_left (hW_asym x y hx hy)
      (div_nonneg (abs_nonneg (s' - s)) zero_le_two)
    linarith [show (|s' - s| / 2) * (2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2)) =
      ℓ_asym * |s' - s| * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) by ring]
  have hresp := boxProbExpect_mean_response_le_of_family hlt hκ zero_le_one hℓ
    hfam_c hxi_c hfam_sc hxi_lip hfam_cross
  have h0_zero : boxProbExpect D (-r) r (W_fam 0) (fun x ↦ x i) = 0 := by
    unfold boxProbExpect
    have hnum : boxIterIntegral D (-r) r (fun x ↦ x i * Real.exp (-W_fam 0 x)) = 0 := by
      have hsym := boxIterIntegral_neg_symm_ehrp D r (fun x ↦ x i * Real.exp (-W_fam 0 x))
      have hev : ∀ x, W_fam 0 (-x) = W_fam 0 x := fun x ↦ by
        dsimp only [W_fam]; rw [neg_neg]; ring
      have hneg_fn : (fun x : Fin D → ℝ ↦ (-x) i * Real.exp (-W_fam 0 (-x))) =
          fun x ↦ -(x i * Real.exp (-W_fam 0 x)) := by
        funext x; change -x i * Real.exp (-W_fam 0 (-x)) = _; rw [hev x, neg_mul]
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
  rw [h0_zero, h1_eq, sub_zero, one_mul] at hresp
  -- 2. Variance + squared mean
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ zero_le_one hW_c hxi_c
    hW_sc hxi_lip
  have hmean_sq : (boxProbExpect D (-r) r W (fun x ↦ x i)) ^ 2 ≤
      (ℓ_asym / (c_κ * β)) ^ 2 := by
    rw [← sq_abs (boxProbExpect D (-r) r W (fun x ↦ x i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hresp 2
  have hsq_le : boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2) ≤
      1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2 := by
    rw [one_pow] at hvar
    linarith
  refine ⟨hresp, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsq_le hβ.le
  have halg : β * (1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2) =
      1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β) := by
    field_simp [hcκ.ne', hβ.ne']
  exact hmul.trans_eq halg

/-- **`EHRP3` (`chartBox_pairDeficit_equipartition_le`).**
    Dimension-`D`-free chart-box equipartition for any continuous observable `g_def` (such as a
    link `pairDeficit` from `canonicalCoarseBg`) quadratically controlled on `[-r, r]^D` by a
    local coordinate subset `J : Finset (Fin D)`:
    `β * E_W[g_def] ≤ (C_exp ^ 2 / 2) * |J| * (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β))`. -/
theorem chartBox_pairDeficit_equipartition_le {D : ℕ} {r c_κ β ℓ_asym C_exp : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hℓ : 0 ≤ ℓ_asym)
    {W g_def : (Fin D → ℝ) → ℝ} (hW_c : Continuous W) (hg_c : Continuous g_def)
    (hW_sc : MidConvexOn D (-r) r W (c_κ * β))
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2))
    (J : Finset (Fin D))
    (hg_quad : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      g_def x ≤ (C_exp ^ 2 / 2) * ∑ i ∈ J, (x i) ^ 2) :
    β * boxProbExpect D (-r) r W g_def ≤
      (C_exp ^ 2 / 2) * (J.card : ℝ) * (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)) := by
  have hlt : -r < r := by linarith
  have hsum_c : Continuous (fun x : Fin D → ℝ ↦ ∑ i ∈ J, (x i) ^ 2) :=
    continuous_finsetSum J fun i _ ↦ (continuous_apply i).pow 2
  have hmono := boxProbExpect_mono hlt hW_c hg_c
    (φ := g_def) (ψ := fun x ↦ (C_exp ^ 2 / 2) * ∑ i ∈ J, (x i) ^ 2)
    (by exact continuous_const.mul hsum_c) hg_quad
  rw [boxProbExpect_const_mul (a := -r) (b := r) (φ := fun x ↦ ∑ i ∈ J, (x i) ^ 2)
      hW_c hsum_c (C_exp ^ 2 / 2),
    boxProbExpect_finsetSum_ehrp hr hW_c J (g := fun i x ↦ (x i) ^ 2)
      (fun i _ ↦ (continuous_apply i).pow 2)] at hmono
  have hm := mul_le_mul_of_nonneg_left hmono hβ.le
  have hterm : ∑ i ∈ J, β * boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2) ≤
      (J.card : ℝ) * (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)) := by
    calc ∑ i ∈ J, β * boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2)
        ≤ ∑ _i ∈ J, (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)) :=
          Finset.sum_le_sum fun i _ ↦
            (chartBox_coord_mean_displacement_and_sq_le hr hcκ hβ hℓ hW_c hW_sc hW_asym i).2
      _ = (J.card : ℝ) * (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrew : β * ((C_exp ^ 2 / 2) * ∑ i ∈ J, boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2)) =
      (C_exp ^ 2 / 2) * ∑ i ∈ J, β * boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2) := by
    rw [← mul_assoc, mul_comm β (C_exp ^ 2 / 2), mul_assoc, Finset.mul_sum]
  exact hm.trans ((le_of_eq hrew).trans
    ((mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq (by ring)))

/-- **`EHRP3` (`chartBox_regionalCost_canonicalPatch_equipartition_le`).**
    Full chart-box `(EQ)` bound for `regionalCost` / `holeTouchCost` around the canonical patch
    at a curved coarse field (`0 ≤ T`, parity-asymmetry tilt `ℓ_asym ≤ C_tilt * β * √T`):
    for any cost functional `Cost` on `[-r, r]^D` bounded on the box by
    `C_T * β * n_B * T + K_ring * β * g_def x` where `g_def` is controlled by a `d_ring`-coordinate
    subset `J` (`|J| ≤ d_ring * n_B`), `E_W[Cost]` is bounded by
    `n_B * ((C_exp ^ 2 * K_ring * (d_ring : ℝ)) / (2 * c_κ) +
      (C_T + (C_exp ^ 2 * K_ring * (d_ring : ℝ) * C_tilt ^ 2) / (2 * c_κ ^ 2)) * β * T)`,
    strictly linear in `n_B` and `O(1 + β T)` with zero dependence on `D` or `|Λ|`. -/
theorem chartBox_regionalCost_canonicalPatch_equipartition_le
    {D : ℕ} {r c_κ β T ℓ_asym C_tilt C_exp C_T K_ring : ℝ}
    {n_B d_ring : ℕ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hT : 0 ≤ T)
    (hℓ0 : 0 ≤ ℓ_asym) (_hCtilt : 0 ≤ C_tilt) (hK : 0 ≤ K_ring)
    (hℓ_bd : ℓ_asym ≤ C_tilt * β * Real.sqrt T)
    {W Cost g_def : (Fin D → ℝ) → ℝ}
    (hW_c : Continuous W) (hCost_c : Continuous Cost) (hg_c : Continuous g_def)
    (hW_sc : MidConvexOn D (-r) r W (c_κ * β))
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2))
    (J : Finset (Fin D)) (hJ_card : J.card ≤ d_ring * n_B)
    (hg_quad : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      g_def x ≤ (C_exp ^ 2 / 2) * ∑ i ∈ J, (x i) ^ 2)
    (hCost_le : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      Cost x ≤ C_T * β * (n_B : ℝ) * T + K_ring * (β * g_def x)) :
    boxProbExpect D (-r) r W Cost ≤
      (n_B : ℝ) *
        ((C_exp ^ 2 * K_ring * (d_ring : ℝ)) / (2 * c_κ) +
          (C_T + (C_exp ^ 2 * K_ring * (d_ring : ℝ) * C_tilt ^ 2) / (2 * c_κ ^ 2)) *
            (β * T)) := by
  have hlt : -r < r := by linarith
  have hc0 : Continuous (fun _ : Fin D → ℝ ↦ C_T * β * (n_B : ℝ) * T) := continuous_const
  have hmono := boxProbExpect_mono hlt hW_c hCost_c
    (φ := Cost) (ψ := fun x ↦ C_T * β * (n_B : ℝ) * T + K_ring * (β * g_def x))
    (by exact hc0.add (continuous_const.mul (continuous_const.mul hg_c))) hCost_le
  have had := boxProbExpect_add (a := -r) (b := r)
    (φ := fun _ ↦ C_T * β * (n_B : ℝ) * T)
    (ψ := fun x ↦ K_ring * (β * g_def x))
    hW_c hc0 (continuous_const.mul (continuous_const.mul hg_c))
  have hm1 := boxProbExpect_const_mul (a := -r) (b := r)
    (φ := fun x ↦ β * g_def x) hW_c (continuous_const.mul hg_c) K_ring
  have hm2 := boxProbExpect_const_mul (a := -r) (b := r) (φ := g_def) hW_c hg_c β
  rw [had, boxProbExpect_const hlt hW_c, hm1, hm2] at hmono
  have heq_g := chartBox_pairDeficit_equipartition_le (C_exp := C_exp) hr hcκ hβ hℓ0 hW_c hg_c
    hW_sc hW_asym J hg_quad
  have hJ_r : (J.card : ℝ) ≤ (d_ring : ℝ) * (n_B : ℝ) := by exact_mod_cast hJ_card
  have hℓ_sq : ℓ_asym ^ 2 / (c_κ ^ 2 * β) ≤ (C_tilt ^ 2 / c_κ ^ 2) * (β * T) := by
    have hsq := pow_le_pow_left₀ hℓ0 hℓ_bd 2
    have hrt : (C_tilt * β * Real.sqrt T) ^ 2 = C_tilt ^ 2 * β ^ 2 * T := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hT]
    rw [hrt] at hsq
    calc ℓ_asym ^ 2 / (c_κ ^ 2 * β)
        ≤ (C_tilt ^ 2 * β ^ 2 * T) / (c_κ ^ 2 * β) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = (C_tilt ^ 2 / c_κ ^ 2) * (β * T) := by
          field_simp [hcκ.ne', hβ.ne']
  have hfactor_nn : 0 ≤ 1 / c_κ + (C_tilt ^ 2 / c_κ ^ 2) * (β * T) := by positivity
  have hg_bound : K_ring * (β * boxProbExpect D (-r) r W g_def) ≤
      K_ring * ((C_exp ^ 2 / 2) * ((d_ring : ℝ) * (n_B : ℝ)) *
        (1 / c_κ + (C_tilt ^ 2 / c_κ ^ 2) * (β * T))) := by
    refine mul_le_mul_of_nonneg_left ?_ hK
    calc β * boxProbExpect D (-r) r W g_def
        ≤ (C_exp ^ 2 / 2) * (J.card : ℝ) * (1 / c_κ + ℓ_asym ^ 2 / (c_κ ^ 2 * β)) := heq_g
      _ ≤ (C_exp ^ 2 / 2) * (J.card : ℝ) *
            (1 / c_κ + (C_tilt ^ 2 / c_κ ^ 2) * (β * T)) :=
          mul_le_mul_of_nonneg_left (by linarith [hℓ_sq]) (by positivity)
      _ ≤ (C_exp ^ 2 / 2) * ((d_ring : ℝ) * (n_B : ℝ)) *
            (1 / c_κ + (C_tilt ^ 2 / c_κ ^ 2) * (β * T)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_r (by positivity)) hfactor_nn
  have hstep_sum : C_T * β * (n_B : ℝ) * T + K_ring * (β * boxProbExpect D (-r) r W g_def) ≤
      C_T * β * (n_B : ℝ) * T +
        K_ring * ((C_exp ^ 2 / 2) * ((d_ring : ℝ) * (n_B : ℝ)) *
          (1 / c_κ + (C_tilt ^ 2 / c_κ ^ 2) * (β * T))) := by
    linarith [hg_bound]
  refine hmono.trans (hstep_sum.trans_eq ?_)
  ring

/-!
## Section 4 (EHRP4): Connected-Pocket Geometric Series and Good-Remainder Induction Step
-/

/-- **`EHRP4` (`pocketAnimalSum_geom_le`).**
    Uniform geometric connected-pocket series bound: whenever `0 ≤ A_adj`, `0 ≤ q`, and
    `A_adj * q ≤ 1 / 2`, `∑_{m < M_max} (A_adj * q) ^ (m + 1) ≤ 2 * (A_adj * q)` uniformly
    across every pocket size ceiling `M_max : ℕ` (independent of slice size). -/
theorem pocketAnimalSum_geom_le {A_adj q : ℝ} (hA : 0 ≤ A_adj) (hq : 0 ≤ q)
    (hAq : A_adj * q ≤ 1 / 2) (M_max : ℕ) :
    (∑ m ∈ Finset.range M_max, (A_adj * q) ^ (m + 1)) ≤ 2 * (A_adj * q) := by
  set r := A_adj * q
  have hr0 : 0 ≤ r := mul_nonneg hA hq
  have h1mr : 1 / 2 ≤ 1 - r := by linarith
  have htel : (1 - r) * (∑ m ∈ Finset.range M_max, r ^ (m + 1)) = r * (1 - r ^ M_max) := by
    induction M_max with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hpow_nn : 0 ≤ r ^ M_max := pow_nonneg hr0 M_max
  have hrhs_le : (1 - r) * (∑ m ∈ Finset.range M_max, r ^ (m + 1)) ≤ r := by
    rw [htel]; nlinarith
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range M_max, r ^ (m + 1) :=
    Finset.sum_nonneg fun m _ ↦ pow_nonneg hr0 (m + 1)
  have hhalf_le : (1 / 2 : ℝ) * (∑ m ∈ Finset.range M_max, r ^ (m + 1)) ≤ r :=
    (mul_le_mul_of_nonneg_right h1mr hsum_nn).trans hrhs_le
  linarith

/-- **`EHRP4` (`goodRemainder_step_of_pocketPeierls`).**
    Inductive pocket-to-good-remainder step (`(c-v)`): if at every cell `z` of a finite buffer
    `Buf` (`Buf.card ≤ N_buf`), the bad weight `p_bad z ≥ 0` is bounded by the connected-pocket
    sum `K_0 * ∑_{m < M_max} (A_adj * q) ^ (m + 1)` (`0 ≤ K_0`, `0 ≤ A_adj`, `0 ≤ q`,
    `A_adj * q ≤ 1 / 2`), then:
    (1) every single cell `z ∈ Buf` satisfies `p_bad z ≤ 2 * K_0 * (A_adj * q)` uniformly in
        `M_max` (discharging the single-cell ring sum in Root 932 `WSR3`); and
    (2) whenever `2 * (N_buf : ℝ) * K_0 * (A_adj * q) ≤ 1 / 2`, the complementary good-buffer
        mass `1 - ∑_{z ∈ Buf} p_bad z` is at least `1 / 2` (discharging `α = 1 / 2` in
        `endpointHole_badCellSet_stepSetCondExpect_le`). -/
theorem goodRemainder_step_of_pocketPeierls {ι : Type*} (Buf : Finset ι)
    {N_buf M_max : ℕ} (hcard : Buf.card ≤ N_buf)
    {p_bad : ι → ℝ} (hp_nn : ∀ z ∈ Buf, 0 ≤ p_bad z)
    {K_0 A_adj q : ℝ} (hK : 0 ≤ K_0) (hA : 0 ≤ A_adj) (hq : 0 ≤ q)
    (hAq : A_adj * q ≤ 1 / 2)
    (hpocket : ∀ z ∈ Buf, p_bad z ≤ K_0 * ∑ m ∈ Finset.range M_max, (A_adj * q) ^ (m + 1)) :
    (∀ z ∈ Buf, p_bad z ≤ 2 * K_0 * (A_adj * q)) ∧
    (2 * (N_buf : ℝ) * K_0 * (A_adj * q) ≤ 1 / 2 →
      (1 / 2 : ℝ) ≤ 1 - ∑ z ∈ Buf, p_bad z) := by
  have hsingle : ∀ z ∈ Buf, p_bad z ≤ 2 * K_0 * (A_adj * q) := fun z hz ↦
    (hpocket z hz).trans
      ((mul_le_mul_of_nonneg_left (pocketAnimalSum_geom_le hA hq hAq M_max) hK).trans_eq
        (by ring))
  refine ⟨hsingle, fun hsmall ↦ ?_⟩
  have hcard_r : (Buf.card : ℝ) ≤ (N_buf : ℝ) := by exact_mod_cast hcard
  have hsum_le : (∑ z ∈ Buf, p_bad z) ≤ 2 * (N_buf : ℝ) * K_0 * (A_adj * q) := by
    calc (∑ z ∈ Buf, p_bad z)
        ≤ ∑ _z ∈ Buf, (2 * K_0 * (A_adj * q)) := Finset.sum_le_sum hsingle
      _ = (Buf.card : ℝ) * (2 * K_0 * (A_adj * q)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N_buf : ℝ) * (2 * K_0 * (A_adj * q)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 2 * (N_buf : ℝ) * K_0 * (A_adj * q) := by ring
  have _ := hp_nn
  linarith

end

end Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
