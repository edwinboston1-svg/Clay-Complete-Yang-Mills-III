/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/-!
# The right move in the block tree gauge, and a plaquette's first difference from the curl

## What it binds

The right move `configRightMul` of a fine field by a field of turns, the gauge change
`gaugeTransform4D`, the block tree gauge `intraBlockTreeGauge` with the tree links
`treeLinkFinset`, the skew right multiplication of root 1014 with its Haar law, Wilson's action
`wilsonAction4D`, the stapled link action `stapledLinkAct` and the block kernel
`stapledBlockKer`, the second difference of the integrated slice along any pair of moves
(root 1017, `APM2`), the terms `rightMovePlaqTerm`, `plaqTurnDist`, `pathTurnDist` of root
1017, the character `charPlaq` of a continuous unitary representation, and the fibre mean
`softFibreMean`.

## What it proves

* `TGM1` (`endConj`, `configRightMul_gaugeTransform4D`,
  `wilsonAction4D_configRightMul_gaugeTransform4D`, `endConj_eq_self_of_commute`). THE RIGHT
  MOVE UNDER A GAUGE CHANGE: the right move by a fixed field `S` of the gauge-changed field
  `g U` is the gauge change by `g` of the right move of `U` by the field
  `e ↦ g(end e)⁻¹ S(e) g(end e)`. So Wilson's action of the moved field at `g U` is Wilson's
  action of the move by the CONJUGATED turns at `U`: a right move by a fixed field commutes
  with the gauge changes where the turns commute with the gauge, and only there.
* `TGM2` (`treeGaugeConfig`, `treeRightField`, `treeRightMove`,
  `gaugeTransform4D_treeRightMove`, `continuous_treeRightMove`,
  `measurePreserving_treeRightMove_linkHaar4D`, `treeGaugeConfig_eq_one_of_mem_treeLinkFinset`).
  THE MOVE: every fine link is multiplied on the right by the turn of `S` carried to its end
  site along the field's own tree of its block. In the block tree gauge it IS the right move
  by `S`. It is continuous, and it preserves the Haar measure of the fine links FROM `S` being
  the unit on the tree links; the tree-gauge form of any field is such a field.
* `TGM3` (`stapledLinkAct_gaugeTransform4D_of_coarseGauge_one`,
  `wilsonAction4D_treeRightMove`, `stapledLinkAct_treeRightMove`). Wilson's action and the
  kernel's link action at the moved field are those of the right move by `S` at the
  tree-gauge field.
* `TGM4` (`MixClose`, `mixClose_mul_right`, `mixClose_mul`, `mixClose_inv`,
  `mixClose_plaquetteHolonomy4D_rightMove`, `frobNorm_plaquette_rightMove_firstDifference_le`).
  THE FIRST DIFFERENCE OF A PLAQUETTE FROM THE CURL: for any fields `Y`, `S`,
  `‖ρ(p(Y S)) − ρ(p(Y)) − ρ(p(S)) + 1‖ ≤ τ T`, with `τ` and `T` the sums over the four links
  of the plaquette of the distances from the unit of `Y` and of `S`. So the first difference
  of the plaquette under the right move is at most the distance of the plaquette of `S` from
  the unit, the curl of the move, plus `τ T`.
* `TGM5` (`PairMixClose`, `pairMixClose_mul_right`, `pairMixClose_mul`, `pairMixClose_inv`,
  `pairMixClose_plaquetteHolonomy4D_rightMove`, `plaqMixedMatrix`,
  `frobNorm_plaqMixedMatrix_le`, `frobNorm_plaqMixedMatrix_pair_le`,
  `abs_re_trace_plaqMixedMatrix_pair_le`). THE MIXED MATRICES OF THE TWO SIGNS: with
  `M(Y, S) = ρ(p(Y S)) − ρ(p(Y)) − ρ(p(S)) + 1`, the sum `M(Y, S) + M(Y, S⁻¹)` is at most
  `τ T²`: of the second order in the turns and of the first order in the field.
* `TGM6` (`charPlaq_plaquette_rightMove_secondDifference_eq`,
  `wilsonAction4D_rightMove_secondDifference_eq`,
  `stapled_integratedSlice_secondDifference_le_of_treeRightMove`,
  `frobNorm_rho_plaquette_treeGaugeConfig_sub_one`). WILSON'S HALF, EXACTLY: under the right
  moves by `S` and `S⁻¹` the second difference of the character of a plaquette is
  `½ ‖ρ(p(S)) − 1‖² + ½ ‖ρ(p(S⁻¹)) − 1‖²` minus the real trace of `M(Y, S) + M(Y, S⁻¹)`: the
  energy of the move, which does not read the field, and a term LINEAR in the mixed
  matrices. So, for a field `S` that is the unit on the tree links and every coarse field `W`,
  `F(V W) + F(V W⁻¹) − 2 F(V)` is at most `β` times the sum over the fine plaquettes of the
  half squares of the curls of `S` and of `S⁻¹`, minus the fibre mean at `V` of `β` times the
  real traces of the mixed matrices at the tree-gauge field, plus root 1017's kernel terms
  (stated with the three parts inside one fibre mean).

## How it meets the other roots

Root 1017 holds the right move by a fixed field (`RM1` to `RM4`, the move of the smooth lift
`smoothLiftMove`). By `TGM1` that move's Wilson half at a gauge-changed fine field is the
half of the conjugated turns, and the fibre law does not see a gauge change inside the
blocks: for turns that do not commute with the group the fixed move's bound reads the sizes
of the turns. Here the same calculus is carried to the move that commutes with those gauge
changes. Root 1014's transported move puts the turn on the exit links; this move takes any
field that is the unit on the tree, so the tree-gauge form of root 929's smooth field, whose
curls are those of the smooth field (`TGM6`'s last statement). Root 1017's `UW5` bounds the
second difference of a character with a term linear in the distance of the plaquette of the
fine field from the unit; `TGM6` is the identity behind it, in which the fine field enters
through the mixed matrices alone, linearly, so that a fibre mean may be taken inside the
trace (root 1038 holds the fibre mean of the squares of the plaquette distances). It is act
(3a) of the list under root 1004's entry in the plan of the seven statements in its
gauge-covariant form, and the first part of the upper side of part (d1) on smooth modes
(Stage 1, item 2 of the operator's route of 2026-12-10). The count read from root 961 stays
seven.

## Its strength

`TGM1` to `TGM5` and the two identities of `TGM6` are identities and word bounds with no
hypothesis beyond the standing ones. `TGM2`'s Haar law and `TGM6`'s inequality take the field
as the unit on the tree links. `TGM6` bounds the kernel's terms by the sizes of the turns, as
root 1017 does; the meeting of the turns of a wire with the coarse turn is not read here. No
statement reads the fibre mean of a mixed matrix.

## The domain of the theorems

`TGM1`: every group, every torus. `TGM2`: every group and every doubled torus for the
identities; every compact second countable Hausdorff group for the Haar law. `TGM4`, `TGM5`
and the identities of `TGM6`: every continuous unitary representation, every pair of fields,
every plaquette. `TGM6`'s inequality: every such group and representation, every doubled
torus, every sharpness and every coupling.
-/

set_option autoImplicit false

namespace Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

noncomputable section

/-! ## Section 1 (`TGM1`). The right move under a gauge change -/

/-- **`TGM1` (`endConj`).** A field of turns conjugated at the end site of each link by a site
    field `g`: on the link `e` it is `g(end e)⁻¹ S(e) g(end e)`. -/
def endConj {G : Type*} [Group G] {N : Fin 4 → ℕ} (g : Site4D N → G) (S : Link4D N → G) :
    Link4D N → G :=
  fun e ↦ (g (shiftSite4D e.1 e.2))⁻¹ * S e * g (shiftSite4D e.1 e.2)

/-- **`TGM1` (`endConj_apply`).** The conjugated field at one link. -/
theorem endConj_apply {G : Type*} [Group G] {N : Fin 4 → ℕ} (g : Site4D N → G)
    (S : Link4D N → G) (e : Link4D N) :
    endConj g S e = (g (shiftSite4D e.1 e.2))⁻¹ * S e * g (shiftSite4D e.1 e.2) := rfl

/-- **`TGM1` (`endConj_of_eq_one`).** Where the field is the unit, its conjugate is the unit. -/
theorem endConj_of_eq_one {G : Type*} [Group G] {N : Fin 4 → ℕ} (g : Site4D N → G)
    {S : Link4D N → G} {e : Link4D N} (h : S e = 1) : endConj g S e = 1 := by
  rw [endConj_apply, h, mul_one, inv_mul_cancel]

/-- **`TGM1` (`endConj_eq_self_of_commute`).** Turns that commute with the gauge at their end
    sites are kept by the conjugation. -/
theorem endConj_eq_self_of_commute {G : Type*} [Group G] {N : Fin 4 → ℕ} (g : Site4D N → G)
    (S : Link4D N → G) (h : ∀ e : Link4D N, Commute (g (shiftSite4D e.1 e.2)) (S e)) :
    endConj g S = S := by
  funext e
  rw [endConj_apply, mul_assoc, ← (h e).eq, inv_mul_cancel_left]

/-- **`TGM1` (`configRightMul_gaugeTransform4D`).** THE RIGHT MOVE UNDER A GAUGE CHANGE: the
    right move by `S` of the gauge-changed field is the gauge change of the right move by the
    turns conjugated at the end sites. -/
theorem configRightMul_gaugeTransform4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (g : Site4D N → G) (S U : Link4D N → G) :
    configRightMul S (gaugeTransform4D g U) =
      gaugeTransform4D g (configRightMul (endConj g S) U) := by
  funext e
  change g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹ * S e =
    g e.1 * (U e * ((g (shiftSite4D e.1 e.2))⁻¹ * S e * g (shiftSite4D e.1 e.2))) *
      (g (shiftSite4D e.1 e.2))⁻¹
  group

/-- **`TGM1` (`wilsonAction4D_configRightMul_gaugeTransform4D`).** WILSON'S ACTION OF THE RIGHT
    MOVE AT A GAUGE-CHANGED FIELD is Wilson's action of the right move by the conjugated turns
    at the field: for a class function, the fixed right move reads the gauge of the fine
    field through the conjugation of its turns. -/
theorem wilsonAction4D_configRightMul_gaugeTransform4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (g : Site4D N → G) (S U : Link4D N → G) :
    wilsonAction4D s β (configRightMul S (gaugeTransform4D g U)) =
      wilsonAction4D s β (configRightMul (endConj g S) U) := by
  rw [configRightMul_gaugeTransform4D, wilsonAction4D_gauge_invariant s hs_conj]

/-! ## Section 2 (`TGM2`). The tree-gauge field and the move -/

/-- **`TGM2` (`treeGaugeConfig`).** The fine field in its block tree gauge: the gauge change
    of the field by its own tree transports. -/
def treeGaugeConfig {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) : Link4D Nf → G :=
  gaugeTransform4D (intraBlockTreeGauge hNf U) U

/-- **`TGM2` (`treeGaugeConfig_eq_one_of_mem_treeLinkFinset`).** The tree-gauge form of any
    field is the unit on the tree links. -/
theorem treeGaugeConfig_eq_one_of_mem_treeLinkFinset {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) :
    ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), treeGaugeConfig hNf U e = 1 := by
  intro e he
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
  exact intraBlockTreeGauge_fixes_tree hNf U t

/-- **`TGM2` (`treeRightField`).** The turns of `S` carried to the end sites of the links along
    the tree of the field `U`. -/
def treeRightField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S U : Link4D Nf → G) : Link4D Nf → G :=
  endConj (intraBlockTreeGauge hNf U) S

/-- **`TGM2` (`treeRightMove`).** THE RIGHT MOVE IN THE BLOCK TREE GAUGE: the right move of the
    fine field by its own carried turn field. -/
def treeRightMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S U : Link4D Nf → G) : Link4D Nf → G :=
  configRightMul (treeRightField hNf S U) U

/-- **`TGM2` (`gaugeTransform4D_treeRightMove`).** In the block tree gauge of the field the
    move is the right move by `S` of the tree-gauge field. -/
theorem gaugeTransform4D_treeRightMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S U : Link4D Nf → G) :
    gaugeTransform4D (intraBlockTreeGauge hNf U) (treeRightMove hNf S U) =
      configRightMul S (treeGaugeConfig hNf U) :=
  (configRightMul_gaugeTransform4D (intraBlockTreeGauge hNf U) S U).symm

/-- **`TGM2` (`continuous_intraBlockTreeGauge_apply`).** The tree gauge at a site is continuous
    in the field. -/
theorem continuous_intraBlockTreeGauge_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) :
    Continuous fun U : Link4D Nf → G ↦ intraBlockTreeGauge hNf U y := by
  change Continuous fun U : Link4D Nf → G ↦
    fwdTransPath U (dblSite4D ((blockSiteEquiv hNf).symm y).1) ((blockSiteEquiv hNf).symm y).2 1
  exact continuous_fwdTransPath' _ _ _

/-- **`TGM2` (`continuous_treeGaugeConfig`).** The tree-gauge field is continuous in the
    field. -/
theorem continuous_treeGaugeConfig {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (treeGaugeConfig hNf : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_pi fun e ↦ by
    change Continuous fun U : Link4D Nf → G ↦
      intraBlockTreeGauge hNf U e.1 * U e * (intraBlockTreeGauge hNf U (shiftSite4D e.1 e.2))⁻¹
    exact ((continuous_intraBlockTreeGauge_apply hNf e.1).mul (continuous_apply e)).mul
      (continuous_intraBlockTreeGauge_apply hNf (shiftSite4D e.1 e.2)).inv

/-- **`TGM2` (`continuous_treeRightField`).** The carried turn field is continuous in the
    field. -/
theorem continuous_treeRightField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Link4D Nf → G) :
    Continuous (treeRightField hNf S : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_pi fun e ↦ by
    change Continuous fun U : Link4D Nf → G ↦
      (intraBlockTreeGauge hNf U (shiftSite4D e.1 e.2))⁻¹ * S e *
        intraBlockTreeGauge hNf U (shiftSite4D e.1 e.2)
    exact ((continuous_intraBlockTreeGauge_apply hNf _).inv.mul continuous_const).mul
      (continuous_intraBlockTreeGauge_apply hNf _)

/-- **`TGM2` (`continuous_treeRightMove`).** The move is continuous in the field. -/
theorem continuous_treeRightMove {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Link4D Nf → G) :
    Continuous (treeRightMove hNf S : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_pi fun e ↦ by
    change Continuous fun U : Link4D Nf → G ↦ U e * treeRightField hNf S U e
    exact (continuous_apply e).mul ((continuous_apply e).comp (continuous_treeRightField hNf S))

/-- **`TGM2` (`measurePreserving_treeRightMove_linkHaar4D`).** THE MOVE PRESERVES THE HAAR
    MEASURE of the fine links, FROM the field `S` being the unit on the tree links: the
    carried turn field is the unit on the tree links and reads the tree links only. -/
theorem measurePreserving_treeRightMove_linkHaar4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {S : Link4D Nf → G}
    (hS : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), S e = 1) :
    MeasurePreserving (treeRightMove hNf S) (linkHaar4D G Nf) (linkHaar4D G Nf) :=
  measurePreserving_skewRightMul_linkHaar4D
    (fun e : Link4D Nf ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (continuous_treeRightField hNf S)
    (fun U e he ↦ endConj_of_eq_one (intraBlockTreeGauge hNf U) (hS e he))
    (fun U U' h ↦ by
      unfold treeRightField
      rw [intraBlockTreeGauge_eq_of_tree_eq hNf h])

/-! ## Section 3 (`TGM3`). Wilson's action and the link action at the move -/

/-- **`TGM3` (`stapledLinkAct_gaugeTransform4D_of_coarseGauge_one`).** A gauge change that is
    the unit at the doubled sites keeps the stapled link action. -/
theorem stapledLinkAct_gaugeTransform4D_of_coarseGauge_one {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a : ℝ) {g : Site4D Nf → G} (hgc : coarseGaugeOf (Nc := Nc) g = 1)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (gaugeTransform4D g U) ℓ v = stapledLinkAct s a U ℓ v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  have hw : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy (gaugeTransform4D g U) ℓ η σ = stapledPathHolonomy U ℓ η σ := by
    intro η σ
    rw [stapledPathHolonomy_gaugeTransform hNf g U ℓ η σ, hgc]
    simp only [Pi.one_apply, one_mul, inv_one, mul_one]
  simp only [hw]

/-- **`TGM3` (`stapledLinkAct_treeGaugeConfig`).** The stapled link action at the tree-gauge
    field is the action at the field. -/
theorem stapledLinkAct_treeGaugeConfig {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (treeGaugeConfig hNf U) ℓ v = stapledLinkAct s a U ℓ v :=
  stapledLinkAct_gaugeTransform4D_of_coarseGauge_one hNf s a
    (coarseGaugeOf_intraBlockTreeGauge hNf U) U ℓ v

/-- **`TGM3` (`stapledLinkAct_treeRightMove`).** The stapled link action at the moved field is
    the action at the right move by `S` of the tree-gauge field. -/
theorem stapledLinkAct_treeRightMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    (S U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (treeRightMove hNf S U) ℓ v =
      stapledLinkAct s a (configRightMul S (treeGaugeConfig hNf U)) ℓ v := by
  rw [← gaugeTransform4D_treeRightMove hNf S U,
    stapledLinkAct_gaugeTransform4D_of_coarseGauge_one hNf s a
      (coarseGaugeOf_intraBlockTreeGauge hNf U)]

/-- **`TGM3` (`wilsonAction4D_treeGaugeConfig`).** Wilson's action at the tree-gauge field is
    Wilson's action at the field. -/
theorem wilsonAction4D_treeGaugeConfig {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ) (U : Link4D Nf → G) :
    wilsonAction4D s β (treeGaugeConfig hNf U) = wilsonAction4D s β U :=
  wilsonAction4D_gauge_invariant s hs_conj β (intraBlockTreeGauge hNf U) U

/-- **`TGM3` (`wilsonAction4D_treeRightMove`).** Wilson's action at the moved field is Wilson's
    action at the right move by `S` of the tree-gauge field. -/
theorem wilsonAction4D_treeRightMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (S U : Link4D Nf → G) :
    wilsonAction4D s β (treeRightMove hNf S U) =
      wilsonAction4D s β (configRightMul S (treeGaugeConfig hNf U)) := by
  rw [← gaugeTransform4D_treeRightMove hNf S U, wilsonAction4D_gauge_invariant s hs_conj]

/-! ## Section 4 (`TGM4`). The first difference of a plaquette from the curl -/

/-- **`TGM4` (`MixClose`).** THE MIXED DISTANCE of a word `u` from its two specialisations
    `u₁` (the turns set to the unit) and `u₂` (the field set to the unit): `u₁` within `τ` of
    the unit, `u₂` within `T`, `u` within `T` of `u₁` and within `τ` of `u₂`, and the mixed
    difference `ρ(u) − ρ(u₁) − ρ(u₂) + 1` at most `τ T`. -/
def MixClose {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (u u₁ u₂ : G) (τ T : ℝ) : Prop :=
  frobNorm (R.ρ u₁ - 1) ≤ τ ∧ frobNorm (R.ρ u₂ - 1) ≤ T ∧
    frobNorm (R.ρ u - R.ρ u₁) ≤ T ∧ frobNorm (R.ρ u - R.ρ u₂) ≤ τ ∧
    frobNorm (R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) ≤ τ * T

/-- **`TGM4` (`mixClose_mul_right`).** THE ELEMENTARY BLOCK: a link `x` with the right factor
    `s` is at the mixed distance `(‖ρ(x) − 1‖, ‖ρ(s) − 1‖)` of `x` and `s`. -/
theorem mixClose_mul_right {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x s : G) :
    MixClose R (x * s) x s (frobNorm (R.ρ x - 1)) (frobNorm (R.ρ s - 1)) := by
  unfold MixClose
  have e1 : R.ρ (x * s) - R.ρ x = R.ρ x * (R.ρ s - 1) := by
    rw [R.ρ_mul]
    noncomm_ring
  have e2 : R.ρ (x * s) - R.ρ s = (R.ρ x - 1) * R.ρ s := by
    rw [R.ρ_mul]
    noncomm_ring
  have e3 : R.ρ (x * s) - R.ρ x - R.ρ s + 1 = (R.ρ x - 1) * (R.ρ s - 1) := by
    rw [R.ρ_mul]
    noncomm_ring
  have n1 : frobNorm (R.ρ x * (R.ρ s - 1)) = frobNorm (R.ρ s - 1) :=
    frobNorm_unitary_mul_left (rhoUnitary R x) _
  have n2 : frobNorm ((R.ρ x - 1) * R.ρ s) = frobNorm (R.ρ x - 1) := frobNorm_mul_rho R _ s
  refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩
  · exact ((congrArg frobNorm e1).trans n1).le
  · exact ((congrArg frobNorm e2).trans n2).le
  · exact (congrArg frobNorm e3).le.trans (frobNorm_mul_le _ _)

/-- **`TGM4` (`mixClose_mul`).** THE PRODUCT RULE: mixed distances add under products. -/
theorem mixClose_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {u u₁ u₂ v v₁ v₂ : G} {τ T τ' T' : ℝ}
    (h : MixClose R u u₁ u₂ τ T) (h' : MixClose R v v₁ v₂ τ' T') :
    MixClose R (u * v) (u₁ * v₁) (u₂ * v₂) (τ + τ') (T + T') := by
  unfold MixClose at h h' ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  have hτ : 0 ≤ τ := (frobNorm_nonneg _).trans a1
  have hT : 0 ≤ T := (frobNorm_nonneg _).trans a2
  have p1 := frobNorm_rho_mul_sub_le R u₁ 1 v₁ 1
  rw [mul_one, R.ρ_one] at p1
  have p2 := frobNorm_rho_mul_sub_le R u₂ 1 v₂ 1
  rw [mul_one, R.ρ_one] at p2
  have p3 := frobNorm_rho_mul_sub_le R u u₁ v v₁
  have p4 := frobNorm_rho_mul_sub_le R u u₂ v v₂
  have hid : R.ρ (u * v) - R.ρ (u₁ * v₁) - R.ρ (u₂ * v₂) + 1 =
      (R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v + (R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁) +
        (R.ρ u₂ - 1) * (R.ρ v - R.ρ v₂) + (R.ρ v - R.ρ v₁ - R.ρ v₂ + 1) := by
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul]
    noncomm_ring
  have t1 := frobNorm_add_le
    ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v + (R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁) +
      (R.ρ u₂ - 1) * (R.ρ v - R.ρ v₂)) (R.ρ v - R.ρ v₁ - R.ρ v₂ + 1)
  have t2 := frobNorm_add_le
    ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v + (R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁))
    ((R.ρ u₂ - 1) * (R.ρ v - R.ρ v₂))
  have t3 := frobNorm_add_le ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v)
    ((R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁))
  have u1 : frobNorm ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v) =
      frobNorm (R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) := frobNorm_mul_rho R _ v
  have m1 := frobNorm_mul_le (R.ρ u₁ - 1) (R.ρ v - R.ρ v₁)
  have m2 := frobNorm_mul_le (R.ρ u₂ - 1) (R.ρ v - R.ρ v₂)
  have q1 : frobNorm (R.ρ u₁ - 1) * frobNorm (R.ρ v - R.ρ v₁) ≤ τ * T' :=
    mul_le_mul a1 b3 (frobNorm_nonneg _) hτ
  have q2 : frobNorm (R.ρ u₂ - 1) * frobNorm (R.ρ v - R.ρ v₂) ≤ T * τ' :=
    mul_le_mul a2 b4 (frobNorm_nonneg _) hT
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [hid]
  have hsum : frobNorm ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v +
        (R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁) + (R.ρ u₂ - 1) * (R.ρ v - R.ρ v₂) +
        (R.ρ v - R.ρ v₁ - R.ρ v₂ + 1)) ≤ τ * T + τ * T' + T * τ' + τ' * T' := by
    linarith
  calc frobNorm ((R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) * R.ρ v +
        (R.ρ u₁ - 1) * (R.ρ v - R.ρ v₁) + (R.ρ u₂ - 1) * (R.ρ v - R.ρ v₂) +
        (R.ρ v - R.ρ v₁ - R.ρ v₂ + 1)) ≤ τ * T + τ * T' + T * τ' + τ' * T' := hsum
    _ = (τ + τ') * (T + T') := by ring

/-- **`TGM4` (`mixClose_inv`).** A mixed distance is kept by the inverses. -/
theorem mixClose_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {u u₁ u₂ : G} {τ T : ℝ} (h : MixClose R u u₁ u₂ τ T) :
    MixClose R u⁻¹ u₁⁻¹ u₂⁻¹ τ T := by
  unfold MixClose at h ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have e3 : R.ρ u⁻¹ - R.ρ u₁⁻¹ = (R.ρ u - R.ρ u₁)ᴴ := by
    rw [Matrix.conjTranspose_sub, R.ρ_inv, R.ρ_inv]
  have e4 : R.ρ u⁻¹ - R.ρ u₂⁻¹ = (R.ρ u - R.ρ u₂)ᴴ := by
    rw [Matrix.conjTranspose_sub, R.ρ_inv, R.ρ_inv]
  have e5 : R.ρ u⁻¹ - R.ρ u₁⁻¹ - R.ρ u₂⁻¹ + 1 = (R.ρ u - R.ρ u₁ - R.ρ u₂ + 1)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, R.ρ_inv, R.ρ_inv, R.ρ_inv]
  have n3 : frobNorm (R.ρ u⁻¹ - R.ρ u₁⁻¹) = frobNorm (R.ρ u - R.ρ u₁) := by
    rw [e3, frobNorm_conjTranspose]
  have n4 : frobNorm (R.ρ u⁻¹ - R.ρ u₂⁻¹) = frobNorm (R.ρ u - R.ρ u₂) := by
    rw [e4, frobNorm_conjTranspose]
  have n5 : frobNorm (R.ρ u⁻¹ - R.ρ u₁⁻¹ - R.ρ u₂⁻¹ + 1) =
      frobNorm (R.ρ u - R.ρ u₁ - R.ρ u₂ + 1) := by
    rw [e5, frobNorm_conjTranspose]
  exact ⟨(frobNorm_rho_inv_sub_one R u₁).le.trans a1,
    (frobNorm_rho_inv_sub_one R u₂).le.trans a2, n3.le.trans a3, n4.le.trans a4,
    n5.le.trans a5⟩

/-- **`TGM4` (`mixClose_plaquetteHolonomy4D_rightMove`).** A plaquette of the right move of `Y`
    by `S` is at the mixed distance `(plaqTurnDist Y, plaqTurnDist S)` of the plaquette of `Y`
    and the plaquette of `S`. -/
theorem mixClose_plaquetteHolonomy4D_rightMove {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S Y : Link4D N → G)
    (p : Plaquette4D N) :
    MixClose R (plaquetteHolonomy4D (configRightMul S Y) p) (plaquetteHolonomy4D Y p)
      (plaquetteHolonomy4D S p) (plaqTurnDist R Y p) (plaqTurnDist R S p) := by
  exact mixClose_mul R (mixClose_mul R (mixClose_mul R
    (mixClose_mul_right R (Y _) (S _)) (mixClose_mul_right R (Y _) (S _)))
    (mixClose_inv R (mixClose_mul_right R (Y _) (S _))))
    (mixClose_inv R (mixClose_mul_right R (Y _) (S _)))

/-- **`TGM4` (`frobNorm_plaquette_rightMove_firstDifference_le`).** THE FIRST DIFFERENCE OF A
    PLAQUETTE FROM THE CURL: under the right move of `Y` by `S` a plaquette moves by at most
    the distance of the plaquette of `S` from the unit plus the product of the sizes of `Y`
    and of `S` on its four links. -/
theorem frobNorm_plaquette_rightMove_firstDifference_le {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (S Y : Link4D N → G) (p : Plaquette4D N) :
    frobNorm (R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) -
        R.ρ (plaquetteHolonomy4D Y p)) ≤
      frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) +
        plaqTurnDist R Y p * plaqTurnDist R S p := by
  have h := mixClose_plaquetteHolonomy4D_rightMove R S Y p
  unfold MixClose at h
  have hid : R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) -
        R.ρ (plaquetteHolonomy4D Y p) =
      (R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) - R.ρ (plaquetteHolonomy4D Y p) -
          R.ρ (plaquetteHolonomy4D S p) + 1) +
        (R.ρ (plaquetteHolonomy4D S p) - 1) := by
    abel
  rw [hid]
  have ht := frobNorm_add_le
    (R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) - R.ρ (plaquetteHolonomy4D Y p) -
      R.ρ (plaquetteHolonomy4D S p) + 1)
    (R.ρ (plaquetteHolonomy4D S p) - 1)
  linarith [h.2.2.2.2]

/-! ## Section 5 (`TGM5`). The mixed difference of a pair of moves -/

/-- **`TGM5` (`PairMixClose`).** THE MIXED DISTANCE OF A PAIR: the words `up`, `um` of the field
    with the turns and with the inverse turns, the word `u₁` of the field alone, the words
    `sp`, `sm` of the turns and of the inverse turns alone. Both signs are at the mixed
    distance `(τ, T)`, the two pairs `(up, u₁, um)` and `(sp, 1, sm)` have second differences
    at most `T²`, and the sum of the two mixed differences is at most `τ T²`. -/
def PairMixClose {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (up um u₁ sp sm : G) (τ T : ℝ) : Prop :=
  MixClose R up u₁ sp τ T ∧ MixClose R um u₁ sm τ T ∧
    frobNorm (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁)) ≤ T ^ 2 ∧
    frobNorm (R.ρ sp + R.ρ sm - (1 + 1)) ≤ T ^ 2 ∧
    frobNorm (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1))) ≤ τ * T ^ 2

/-- The Frobenius norm of a sum of eight matrices is at most the sum of the norms. -/
theorem frobNorm_add_eight_le {d : ℕ} (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (X₁ + X₂ + X₃ + X₄ + X₅ + X₆ + X₇ + X₈) ≤
      frobNorm X₁ + frobNorm X₂ + frobNorm X₃ + frobNorm X₄ + frobNorm X₅ + frobNorm X₆ +
        frobNorm X₇ + frobNorm X₈ := by
  have h1 := frobNorm_add_le (X₁ + X₂ + X₃ + X₄ + X₅ + X₆ + X₇) X₈
  have h2 := frobNorm_add_le (X₁ + X₂ + X₃ + X₄ + X₅ + X₆) X₇
  have h3 := frobNorm_add_le (X₁ + X₂ + X₃ + X₄ + X₅) X₆
  have h4 := frobNorm_add_le (X₁ + X₂ + X₃ + X₄) X₅
  have h5 := frobNorm_add_le (X₁ + X₂ + X₃) X₄
  have h6 := frobNorm_add_le (X₁ + X₂) X₃
  have h7 := frobNorm_add_le X₁ X₂
  linarith

/-- **`TGM5` (`pairMixClose_mul_right`).** THE ELEMENTARY BLOCK: a link `x` with the right
    factors `s` and `s⁻¹`. The sum of its two mixed differences is
    `(ρ(x) − 1) (ρ(s) + ρ(s⁻¹) − 2)`. -/
theorem pairMixClose_mul_right {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x s : G) :
    PairMixClose R (x * s) (x * s⁻¹) x s s⁻¹ (frobNorm (R.ρ x - 1))
      (frobNorm (R.ρ s - 1)) := by
  have hm := mixClose_mul_right R x s⁻¹
  rw [frobNorm_rho_inv_sub_one R s] at hm
  have h2 := frobNorm_rho_add_inv_sub_two_le R s
  have e3 : R.ρ (x * s) + R.ρ (x * s⁻¹) - (R.ρ x + R.ρ x) =
      R.ρ x * (R.ρ s + R.ρ s⁻¹ - (1 + 1)) := by
    rw [R.ρ_mul, R.ρ_mul]
    noncomm_ring
  have n3 : frobNorm (R.ρ x * (R.ρ s + R.ρ s⁻¹ - (1 + 1))) =
      frobNorm (R.ρ s + R.ρ s⁻¹ - (1 + 1)) := frobNorm_unitary_mul_left (rhoUnitary R x) _
  have e5 : R.ρ (x * s) + R.ρ (x * s⁻¹) - (R.ρ x + R.ρ x) - (R.ρ s + R.ρ s⁻¹ - (1 + 1)) =
      (R.ρ x - 1) * (R.ρ s + R.ρ s⁻¹ - (1 + 1)) := by
    rw [R.ρ_mul, R.ρ_mul]
    noncomm_ring
  have m5 := frobNorm_mul_le (R.ρ x - 1) (R.ρ s + R.ρ s⁻¹ - (1 + 1))
  refine ⟨mixClose_mul_right R x s, hm, ?_, h2, ?_⟩
  · exact ((congrArg frobNorm e3).trans n3).le.trans h2
  · exact (congrArg frobNorm e5).le.trans
      (m5.trans (mul_le_mul_of_nonneg_left h2 (frobNorm_nonneg _)))

/-- **`TGM5` (`pairMixClose_mul`).** THE PRODUCT RULE: the mixed distance of a pair adds under
    products, with the bound `τ T²` of the sum of the two mixed differences kept. -/
theorem pairMixClose_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {up um u₁ sp sm vp vm v₁ tp tm : G} {τ T τ' T' : ℝ}
    (h : PairMixClose R up um u₁ sp sm τ T) (h' : PairMixClose R vp vm v₁ tp tm τ' T') :
    PairMixClose R (up * vp) (um * vm) (u₁ * v₁) (sp * tp) (sm * tm) (τ + τ') (T + T') := by
  obtain ⟨hp, hm, hd, hs, hn⟩ := h
  obtain ⟨hp', hm', hd', hs', hn'⟩ := h'
  have gp := mixClose_mul R hp hp'
  have gm := mixClose_mul R hm hm'
  unfold MixClose at hp hm hp' hm'
  obtain ⟨a1, a2, a3, -, a5⟩ := hp
  obtain ⟨-, c2, c3, -, c5⟩ := hm
  obtain ⟨b1, b2, b3, -, b5⟩ := hp'
  obtain ⟨-, d2, d3, -, d5⟩ := hm'
  have hτ : 0 ≤ τ := (frobNorm_nonneg _).trans a1
  have hT : 0 ≤ T := (frobNorm_nonneg _).trans a2
  have hτ' : 0 ≤ τ' := (frobNorm_nonneg _).trans b1
  have hT' : 0 ≤ T' := (frobNorm_nonneg _).trans b2
  have q1 := frobNorm_rho_mul_pair_le R up u₁ um vp v₁ vm
  have q2 := frobNorm_rho_mul_pair_le R sp 1 sm tp 1 tm
  rw [mul_one, R.ρ_one] at q2
  have r1 : frobNorm (R.ρ up - R.ρ u₁) * frobNorm (R.ρ vp - R.ρ v₁) ≤ T * T' :=
    mul_le_mul a3 b3 (frobNorm_nonneg _) hT
  have r2 : frobNorm (R.ρ um - R.ρ u₁) * frobNorm (R.ρ vm - R.ρ v₁) ≤ T * T' :=
    mul_le_mul c3 d3 (frobNorm_nonneg _) hT
  have r3 : frobNorm (R.ρ sp - 1) * frobNorm (R.ρ tp - 1) ≤ T * T' :=
    mul_le_mul a2 b2 (frobNorm_nonneg _) hT
  have r4 : frobNorm (R.ρ sm - 1) * frobNorm (R.ρ tm - 1) ≤ T * T' :=
    mul_le_mul c2 d2 (frobNorm_nonneg _) hT
  have hid : R.ρ (up * vp) + R.ρ (um * vm) - (R.ρ (u₁ * v₁) + R.ρ (u₁ * v₁)) -
        (R.ρ (sp * tp) + R.ρ (sm * tm) - (1 + 1)) =
      (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1))) * R.ρ v₁ +
        (R.ρ up - R.ρ u₁ - R.ρ sp + 1) * (R.ρ vp - R.ρ v₁) +
        (R.ρ um - R.ρ u₁ - R.ρ sm + 1) * (R.ρ vm - R.ρ v₁) +
        (R.ρ u₁ - 1) * (R.ρ vp + R.ρ vm - (R.ρ v₁ + R.ρ v₁)) +
        (R.ρ sp + R.ρ sm - (1 + 1)) * (R.ρ v₁ - 1) +
        (R.ρ sp - 1) * (R.ρ vp - R.ρ v₁ - R.ρ tp + 1) +
        (R.ρ sm - 1) * (R.ρ vm - R.ρ v₁ - R.ρ tm + 1) +
        (R.ρ vp + R.ρ vm - (R.ρ v₁ + R.ρ v₁) - (R.ρ tp + R.ρ tm - (1 + 1))) := by
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul, R.ρ_mul, R.ρ_mul]
    noncomm_ring
  have k1 : frobNorm ((R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1))) *
      R.ρ v₁) ≤ τ * T ^ 2 := (frobNorm_mul_rho R _ v₁).le.trans hn
  have k2 : frobNorm ((R.ρ up - R.ρ u₁ - R.ρ sp + 1) * (R.ρ vp - R.ρ v₁)) ≤ τ * T * T' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul a5 b3 (frobNorm_nonneg _) (mul_nonneg hτ hT))
  have k3 : frobNorm ((R.ρ um - R.ρ u₁ - R.ρ sm + 1) * (R.ρ vm - R.ρ v₁)) ≤ τ * T * T' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul c5 d3 (frobNorm_nonneg _) (mul_nonneg hτ hT))
  have k4 : frobNorm ((R.ρ u₁ - 1) * (R.ρ vp + R.ρ vm - (R.ρ v₁ + R.ρ v₁))) ≤ τ * T' ^ 2 :=
    (frobNorm_mul_le _ _).trans (mul_le_mul a1 hd' (frobNorm_nonneg _) hτ)
  have k5 : frobNorm ((R.ρ sp + R.ρ sm - (1 + 1)) * (R.ρ v₁ - 1)) ≤ T ^ 2 * τ' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hs b1 (frobNorm_nonneg _) (pow_nonneg hT 2))
  have k6 : frobNorm ((R.ρ sp - 1) * (R.ρ vp - R.ρ v₁ - R.ρ tp + 1)) ≤ T * (τ' * T') :=
    (frobNorm_mul_le _ _).trans (mul_le_mul a2 b5 (frobNorm_nonneg _) hT)
  have k7 : frobNorm ((R.ρ sm - 1) * (R.ρ vm - R.ρ v₁ - R.ρ tm + 1)) ≤ T * (τ' * T') :=
    (frobNorm_mul_le _ _).trans (mul_le_mul c2 d5 (frobNorm_nonneg _) hT)
  refine ⟨gp, gm, ?_, ?_, ?_⟩
  · calc frobNorm (R.ρ (up * vp) + R.ρ (um * vm) - (R.ρ (u₁ * v₁) + R.ρ (u₁ * v₁)))
        ≤ T ^ 2 + T' ^ 2 + T * T' + T * T' := by linarith
      _ = (T + T') ^ 2 := by ring
  · calc frobNorm (R.ρ (sp * tp) + R.ρ (sm * tm) - (1 + 1))
        ≤ T ^ 2 + T' ^ 2 + T * T' + T * T' := by linarith
      _ = (T + T') ^ 2 := by ring
  · rw [hid]
    refine (frobNorm_add_eight_le _ _ _ _ _ _ _ _).trans ?_
    calc frobNorm ((R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1))) *
            R.ρ v₁) +
          frobNorm ((R.ρ up - R.ρ u₁ - R.ρ sp + 1) * (R.ρ vp - R.ρ v₁)) +
          frobNorm ((R.ρ um - R.ρ u₁ - R.ρ sm + 1) * (R.ρ vm - R.ρ v₁)) +
          frobNorm ((R.ρ u₁ - 1) * (R.ρ vp + R.ρ vm - (R.ρ v₁ + R.ρ v₁))) +
          frobNorm ((R.ρ sp + R.ρ sm - (1 + 1)) * (R.ρ v₁ - 1)) +
          frobNorm ((R.ρ sp - 1) * (R.ρ vp - R.ρ v₁ - R.ρ tp + 1)) +
          frobNorm ((R.ρ sm - 1) * (R.ρ vm - R.ρ v₁ - R.ρ tm + 1)) +
          frobNorm (R.ρ vp + R.ρ vm - (R.ρ v₁ + R.ρ v₁) - (R.ρ tp + R.ρ tm - (1 + 1)))
        ≤ τ * T ^ 2 + τ * T * T' + τ * T * T' + τ * T' ^ 2 + T ^ 2 * τ' + T * (τ' * T') +
            T * (τ' * T') + τ' * T' ^ 2 := by linarith
      _ = (τ + τ') * (T + T') ^ 2 := by ring

/-- **`TGM5` (`pairMixClose_inv`).** The mixed distance of a pair is kept by the inverses. -/
theorem pairMixClose_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {up um u₁ sp sm : G} {τ T : ℝ}
    (h : PairMixClose R up um u₁ sp sm τ T) :
    PairMixClose R up⁻¹ um⁻¹ u₁⁻¹ sp⁻¹ sm⁻¹ τ T := by
  obtain ⟨hp, hm, hd, hs, hn⟩ := h
  have e3 : R.ρ up⁻¹ + R.ρ um⁻¹ - (R.ρ u₁⁻¹ + R.ρ u₁⁻¹) =
      (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁))ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      R.ρ_inv, R.ρ_inv, R.ρ_inv]
  have e4 : R.ρ sp⁻¹ + R.ρ sm⁻¹ - (1 + 1) = (R.ρ sp + R.ρ sm - (1 + 1))ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, R.ρ_inv, R.ρ_inv]
  have e5 : R.ρ up⁻¹ + R.ρ um⁻¹ - (R.ρ u₁⁻¹ + R.ρ u₁⁻¹) - (R.ρ sp⁻¹ + R.ρ sm⁻¹ - (1 + 1)) =
      (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1)))ᴴ := by
    rw [e3, e4, ← Matrix.conjTranspose_sub]
  have n3 : frobNorm (R.ρ up⁻¹ + R.ρ um⁻¹ - (R.ρ u₁⁻¹ + R.ρ u₁⁻¹)) =
      frobNorm (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁)) := by
    rw [e3, frobNorm_conjTranspose]
  have n4 : frobNorm (R.ρ sp⁻¹ + R.ρ sm⁻¹ - (1 + 1)) =
      frobNorm (R.ρ sp + R.ρ sm - (1 + 1)) := by
    rw [e4, frobNorm_conjTranspose]
  have n5 : frobNorm (R.ρ up⁻¹ + R.ρ um⁻¹ - (R.ρ u₁⁻¹ + R.ρ u₁⁻¹) -
        (R.ρ sp⁻¹ + R.ρ sm⁻¹ - (1 + 1))) =
      frobNorm (R.ρ up + R.ρ um - (R.ρ u₁ + R.ρ u₁) - (R.ρ sp + R.ρ sm - (1 + 1))) := by
    rw [e5, frobNorm_conjTranspose]
  exact ⟨mixClose_inv R hp, mixClose_inv R hm, n3.le.trans hd, n4.le.trans hs,
    n5.le.trans hn⟩

/-- **`TGM5` (`pairMixClose_plaquetteHolonomy4D_rightMove`).** The plaquettes of the right moves
    of `Y` by `S` and by `S⁻¹` are at the mixed distance of a pair
    `(plaqTurnDist Y, plaqTurnDist S)` of the plaquette of `Y` and the plaquettes of `S` and
    of `S⁻¹`. -/
theorem pairMixClose_plaquetteHolonomy4D_rightMove {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (S Y : Link4D N → G) (p : Plaquette4D N) :
    PairMixClose R (plaquetteHolonomy4D (configRightMul S Y) p)
      (plaquetteHolonomy4D (configRightMul S⁻¹ Y) p) (plaquetteHolonomy4D Y p)
      (plaquetteHolonomy4D S p) (plaquetteHolonomy4D S⁻¹ p)
      (plaqTurnDist R Y p) (plaqTurnDist R S p) := by
  exact pairMixClose_mul R (pairMixClose_mul R (pairMixClose_mul R
    (pairMixClose_mul_right R (Y _) (S _)) (pairMixClose_mul_right R (Y _) (S _)))
    (pairMixClose_inv R (pairMixClose_mul_right R (Y _) (S _))))
    (pairMixClose_inv R (pairMixClose_mul_right R (Y _) (S _)))

/-- **`TGM5` (`plaqMixedMatrix`).** THE MIXED MATRIX of a plaquette under the right move of the
    field `Y` by the turns `S`: `ρ(p(Y S)) − ρ(p(Y)) − ρ(p(S)) + 1`. It vanishes where the
    field is the unit and where the turns are the unit. -/
def plaqMixedMatrix {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S Y : Link4D N → G) (p : Plaquette4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) - R.ρ (plaquetteHolonomy4D Y p) -
    R.ρ (plaquetteHolonomy4D S p) + 1

/-- **`TGM5` (`frobNorm_plaqMixedMatrix_le`).** The mixed matrix is at most the product of the
    sizes of the field and of the turns on the four links. -/
theorem frobNorm_plaqMixedMatrix_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S Y : Link4D N → G) (p : Plaquette4D N) :
    frobNorm (plaqMixedMatrix R S Y p) ≤ plaqTurnDist R Y p * plaqTurnDist R S p := by
  have h := mixClose_plaquetteHolonomy4D_rightMove R S Y p
  unfold MixClose at h
  exact h.2.2.2.2

/-- **`TGM5` (`frobNorm_plaqMixedMatrix_pair_le`).** THE MIXED MATRICES OF THE TWO SIGNS SUM TO
    THE SECOND ORDER IN THE TURNS: the sum of the mixed matrices of `S` and of `S⁻¹` is at
    most the size of the field on the four links times the square of the size of the
    turns. -/
theorem frobNorm_plaqMixedMatrix_pair_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S Y : Link4D N → G) (p : Plaquette4D N) :
    frobNorm (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p) ≤
      plaqTurnDist R Y p * plaqTurnDist R S p ^ 2 := by
  have h := (pairMixClose_plaquetteHolonomy4D_rightMove R S Y p).2.2.2.2
  have hid : plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p =
      R.ρ (plaquetteHolonomy4D (configRightMul S Y) p) +
          R.ρ (plaquetteHolonomy4D (configRightMul S⁻¹ Y) p) -
          (R.ρ (plaquetteHolonomy4D Y p) + R.ρ (plaquetteHolonomy4D Y p)) -
        (R.ρ (plaquetteHolonomy4D S p) + R.ρ (plaquetteHolonomy4D S⁻¹ p) - (1 + 1)) := by
    unfold plaqMixedMatrix
    abel
  rw [hid]
  exact h

/-- **`TGM5` (`abs_re_trace_plaqMixedMatrix_pair_le`).** The real trace of the sum of the two
    mixed matrices is at most `‖1‖ τ T²`. -/
theorem abs_re_trace_plaqMixedMatrix_pair_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S Y : Link4D N → G)
    (p : Plaquette4D N) :
    |(Matrix.trace (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p)).re| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (plaqTurnDist R Y p * plaqTurnDist R S p ^ 2) := by
  have h := abs_re_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)
    (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p)
  rw [Matrix.one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (frobNorm_plaqMixedMatrix_pair_le R S Y p)
    (frobNorm_nonneg _))

/-! ## Section 6 (`TGM6`). The second difference of Wilson's action and of the integrated
slice at the move -/

/-- **`TGM6` (`charPlaq_plaquette_rightMove_secondDifference_eq`).** THE SECOND DIFFERENCE OF A
    PLAQUETTE'S CHARACTER UNDER A RIGHT MOVE, EXACTLY: half the square of the distance from
    the unit of the plaquette of `S`, plus the same for `S⁻¹`, minus the real trace of the
    sum of the two mixed matrices. The first two terms do not read the field. -/
theorem charPlaq_plaquette_rightMove_secondDifference_eq {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (S Y : Link4D N → G) (p : Plaquette4D N) :
    2 * charPlaq G R (plaquetteHolonomy4D Y p) -
        charPlaq G R (plaquetteHolonomy4D (configRightMul S Y) p) -
        charPlaq G R (plaquetteHolonomy4D (configRightMul S⁻¹ Y) p) =
      (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
        (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2 -
        (Matrix.trace (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p)).re := by
  have hcp : ∀ x : G, charPlaq G R x = (Matrix.trace (R.ρ x)).re := fun _ ↦ rfl
  have hC := re_trace_rho_sub_one R (plaquetteHolonomy4D S p)
  have hC' := re_trace_rho_sub_one R (plaquetteHolonomy4D S⁻¹ p)
  rw [Matrix.trace_sub, Complex.sub_re] at hC hC'
  unfold plaqMixedMatrix
  rw [hcp, hcp, hcp]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  linarith

/-- **`TGM6` (`wilsonAction4D_rightMove_secondDifference_eq`).** THE SECOND DIFFERENCE OF
    WILSON'S ACTION UNDER A RIGHT MOVE, EXACTLY: `β` times the sum over the plaquettes of the
    half squares of the distances from the unit of the plaquettes of `S` and of `S⁻¹`, minus
    the real traces of the sums of the mixed matrices. -/
theorem wilsonAction4D_rightMove_secondDifference_eq {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (β : ℝ) (S Y : Link4D N → G) :
    2 * wilsonAction4D (charPlaq G R) β Y -
        wilsonAction4D (charPlaq G R) β (configRightMul S Y) -
        wilsonAction4D (charPlaq G R) β (configRightMul S⁻¹ Y) =
      β * ∑ p : Plaquette4D N,
        ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
          (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2 -
          (Matrix.trace (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p)).re) := by
  unfold wilsonAction4D
  have hring : ∀ S₀ S₁ S₂ : ℝ,
      2 * (β * S₀) - β * S₁ - β * S₂ = β * (2 * S₀ - S₁ - S₂) := fun S₀ S₁ S₂ ↦ by ring
  rw [hring, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦
    charPlaq_plaquette_rightMove_secondDifference_eq R S Y p

/-- **`TGM6` (`stapled_integratedSlice_secondDifference_le_of_treeRightMove`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W` UNDER THE RIGHT MOVE IN THE
    BLOCK TREE GAUGE by a field `S` that is the unit on the tree links, and by `S⁻¹`: it is at
    most the fibre mean at `V` of Wilson's half, which is EXACTLY `β` times the sum over the
    fine plaquettes of the half squares of the curls of `S` and of `S⁻¹` minus the real
    traces of the mixed matrices at the tree-gauge field, plus root 1017's kernel terms. -/
theorem stapled_integratedSlice_secondDifference_le_of_treeRightMove
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) {S : Link4D Nf → G}
    (hS : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), S e = 1) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          β * ∑ p : Plaquette4D Nf,
            ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
              (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2 -
              (Matrix.trace (plaqMixedMatrix R S (treeGaugeConfig hNf U) p +
                plaqMixedMatrix R S⁻¹ (treeGaugeConfig hNf U) p)).re) +
          ∑ ℓ : Link4D Nc,
            (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
              ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1))) ^ 2)) := by
  have hs := continuous_charPlaq G R
  have hconj : ∀ h u : G, charPlaq G R (h * u * h⁻¹) = charPlaq G R u := charPlaq_conj G R
  have hSinv : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), S⁻¹ e = 1 := fun e he ↦ by
    rw [Pi.inv_apply, hS e he, inv_one]
  have h := stapled_integratedSlice_secondDifference_le_of_pairOfMoves G hs a β
    (continuous_treeRightMove hNf S) (continuous_treeRightMove hNf S⁻¹)
    (measurePreserving_treeRightMove_linkHaar4D hNf hS)
    (measurePreserving_treeRightMove_linkHaar4D hNf hSinv) V W W⁻¹
    (ε₁ := fun ℓ _ ↦ (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)))
    (ε₂ := fun ℓ _ ↦ (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun ℓ _ ↦ mul_nonneg (div_nonneg (abs_nonneg a) (by norm_num))
      (Finset.sum_nonneg fun η _ ↦ Finset.sum_nonneg fun σ _ ↦
        mul_nonneg (frobNorm_nonneg _)
          (add_nonneg (pathTurnDist_nonneg R S ℓ η σ) (frobNorm_nonneg _))))
    (fun ℓ U v ↦ by
      rw [stapledLinkAct_treeRightMove hNf (charPlaq G R) a S U ℓ (v * W ℓ),
        ← stapledLinkAct_treeGaugeConfig hNf (charPlaq G R) a U ℓ v]
      exact stapledLinkAct_rightMove_sub_abs_le R a S (treeGaugeConfig hNf U) ℓ v (W ℓ))
    (fun ℓ U v ↦ by
      rw [stapledLinkAct_treeRightMove hNf (charPlaq G R) a S U ℓ (v * W ℓ),
        stapledLinkAct_treeRightMove hNf (charPlaq G R) a S⁻¹ U ℓ (v * W⁻¹ ℓ),
        ← stapledLinkAct_treeGaugeConfig hNf (charPlaq G R) a U ℓ v]
      exact stapledLinkAct_rightMove_pair_abs_le R a S (treeGaugeConfig hNf U) ℓ v (W ℓ))
  refine h.trans_eq (congrArg (softFibreMean G (charPlaq G R) β
    (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V))
    (funext fun U ↦ ?_))
  show _ + _ = _ + _
  rw [wilsonAction4D_treeRightMove hNf (charPlaq G R) hconj β S U,
    wilsonAction4D_treeRightMove hNf (charPlaq G R) hconj β S⁻¹ U,
    ← wilsonAction4D_treeGaugeConfig hNf (charPlaq G R) hconj β U,
    wilsonAction4D_rightMove_secondDifference_eq R β S (treeGaugeConfig hNf U)]

/-- **`TGM6` (`frobNorm_rho_conj_sub_one`).** A conjugate is at the same distance from the unit
    as the element. -/
theorem frobNorm_rho_conj_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g u : G) :
    frobNorm (R.ρ (g * u * g⁻¹) - 1) = frobNorm (R.ρ u - 1) := by
  have hgg : R.ρ g * R.ρ g⁻¹ = 1 := by rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  have hid : R.ρ (g * u * g⁻¹) - 1 = R.ρ g * ((R.ρ u - 1) * R.ρ g⁻¹) := by
    rw [R.ρ_mul, R.ρ_mul]
    calc R.ρ g * R.ρ u * R.ρ g⁻¹ - 1
        = R.ρ g * R.ρ u * R.ρ g⁻¹ - R.ρ g * R.ρ g⁻¹ := by rw [hgg]
      _ = R.ρ g * ((R.ρ u - 1) * R.ρ g⁻¹) := by noncomm_ring
  have h1 : frobNorm (R.ρ g * ((R.ρ u - 1) * R.ρ g⁻¹)) =
      frobNorm ((R.ρ u - 1) * R.ρ g⁻¹) := frobNorm_unitary_mul_left (rhoUnitary R g) _
  have h2 : frobNorm ((R.ρ u - 1) * R.ρ g⁻¹) = frobNorm (R.ρ u - 1) :=
    frobNorm_mul_rho R _ g⁻¹
  rw [hid, h1, h2]

/-- **`TGM6` (`frobNorm_rho_plaquette_treeGaugeConfig_sub_one`).** A plaquette of the tree-gauge
    form of a field is at the same distance from the unit as the plaquette of the field: the
    curl of the tree-gauge form of a field of turns is the curl of the field of turns. -/
theorem frobNorm_rho_plaquette_treeGaugeConfig_sub_one {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (p : Plaquette4D Nf) :
    frobNorm (R.ρ (plaquetteHolonomy4D (treeGaugeConfig hNf U) p) - 1) =
      frobNorm (R.ρ (plaquetteHolonomy4D U p) - 1) := by
  unfold treeGaugeConfig
  rw [plaquetteHolonomy4D_gaugeTransform, frobNorm_rho_conj_sub_one]

end

end Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
