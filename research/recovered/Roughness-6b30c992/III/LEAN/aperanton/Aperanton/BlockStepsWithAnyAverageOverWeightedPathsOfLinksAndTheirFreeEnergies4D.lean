/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
import Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D

/-!
# Block steps with any average over weighted paths of links, their free energies and their ladders

Namespace `Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D`.

## What it binds

`LinkPath N`: a list of links of a box with the direction in which each is run over; `RunsFrom`,
`revPath`, `runsOver`, `pathHol`: its two ends, its reverse, the number of times it runs over a link
and the product of a link field along it. `PathAverage`: AN AVERAGE OVER WEIGHTED PATHS OF LINKS: at
most 3072 paths for a coarse link, of at most ten links each, from the doubled site of its source to
the doubled site of its target, all within three steps of the first, with weights that are not
negative and have the sum one; a fine link is run over at most 245760 times by all of them together.
`pathMean a U ℓ`: the average of the products of the matrix field `U` along the paths, times the
sharpness `a`. `jointPotential a φ ρ F`, `stepFree S a φ ρ F`: the joint potential of a coarse and a
fine field for the step with this average and the fine potential `F`, and the free energy of the
step, the fine links of `S` held at the unit. `chainKernel`, `chainPotential`, `chainFree`: a chain
of `m` steps with a function `R j` of the field at every level `j` between. `levelPot φ ρ aSeq Nc
Top R n k`: the potential of the level `k` of a ladder, `n` steps up from the finest level `Top`,
every step adding the function `R k` of its coarse level; `ladderPot`: the ladder of Wilson's
potential with no function; `levelWeight`, `ladderWeight`: the exponentials of minus them on fields
of the group. The free energies `paramFree` are those of root 2694, the moves of links and the
means over the reflections those of root 2799, the kernels of links those of root 2803.

## What it proves

1. THE CLASS HOLDS THE AVERAGES IN USE: `viewAverage`, `mixAverage`: the stapled average, its mean
   over the sixteen reflections of the axes and every average between them (`pathMean_mixAverage`,
   `ladderPot_mixAverage`: the ladder with the share `t` is the ladder `mixPot` of root 2799).
2. THE STEP. `contDiff_stepFree`, `exp_neg_stepFree`: the weight of the coarse field is the
   exponential of minus a smooth function of matrix fields. `crude_stepFree`: AT EVERY coarse field
   that does not raise a norm its second and third derivative at a link are at most `A + A²` and
   `A + 3 A² + 4 A³`, `A = ‖φ‖ ‖1‖ |a|`: they read the sharpness of the step and nothing of the fine
   potential. `gaugeFun_stepFree`: it is a gauge function in the sense of root 2688.
   `stepFree_treeLinks`: the links of the trees of the blocks may be held at the unit.
3. THE CHAIN. `chainFree_eq_paramFree`, `chainFree_treeFrozen`: `m` steps one after the other with a
   function at every level are one free energy over all the fields between, with the trees of the
   blocks of every level at the unit.
4. THE LADDER. `levelPot_eq_paramFree`, `gaugeFun_levelPot`: every level is one free energy over the
   `m` levels below it, and a gauge function. `levelWeight_succ`: the weight of a level is the
   factor of its function times the step of the weight below it.
5. `linkKernel_ladder`: the kernel of every step has the laws of a link kernel (root 2803) with
   the blocks within two steps, so that the statements there on the means over sets of links at any
   outside hold for these ladders.

## The proof

A path is a word in the letters of the fine field, so the exponent of the kernel is a function of
the words of root 2702, and its derivatives at every order are read at the runs of the paths over
the links. A gauge change of the fine field that is `g` at the doubled sites changes the average by
the two values of `g` at the ends of the coarse link, because the products along the paths change
so; the free energy of the step is then gauge invariant, and the trees can be removed by the
invariance of the Haar measure. The chain is Fubini, step after step, with the function of each
level inside the free energy of the step above it. The reflected stapled paths are the stapled
paths of the reflected coarse link, read with the reflection of the box; it takes a path to a path
and moves a site by at most one step.

## The row

Roots 2741 and 2762 hold the free energy of a stapled step and of a chain of stapled steps, with
no function at the levels; root 2799 defines the ladders whose averages are symmetric under the
reflections by moves of links. Here one text has all of these averages and a function at every
level, which is where the factors of an explicit cost enter.

## The constants at the values the hypotheses force

3072 = 16 * 192 paths and 245760 = 16 * 15360 runs over a link: the sixteen reflections of the
stapled paths, whose numbers are 192 paths of at most ten links. For SU(2) with the Wilson weight
`φ` is the real part of the trace over the dimension, and `A` is a number times `|a|`. AGAINST THE
QUANTITY THEY ARE USED WITH: the crude bounds are used at fields that are far from the unit, whose
weight falls faster than every power of the sharpness, against their first and third powers.

## The controls

`a = 0`: the free energy of the step is a constant and the crude bounds are zero. `R = 0`: the
ladder of root 2799. `mixAverage` at the share one is the stapled average. The forged claim gives
the second derivative the bound `A` in the place of `A + A²`.

## The field it works towards

The class of a level (the members two, three, form, gauge and crude of the local bounds of a level)
for the ladder with the symmetric average and a function at every level, at every level; through
`su2_chartModulusOfLevelWeights` (root 2727) the chart modulus of the weight of every level, for
the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end
theorem of SU(2) (root 2769).

## The names it supplies

`LinkPath`; `RunsFrom`; `RunsFrom.append`; `revPath`; `RunsFrom.rev`; `length_revPath`;
`mem_revPath`; `runsOver`; `runsOver_append`; `runsOver_revPath`; `pathHol`; `pathHol_gauge`;
`pathHol_congr`; `continuous_pathHol`; `pathLetters`; `pathLetters_append`;
`fixedSize_pathLetters`; `wordCount_pathLetters_le`; `wordCount_pathLetters_at`;
`letterCount_pathLetters`; `starWord_pathLetters`; `fieldWordVal_pathLetters`;
`fieldWordVal_pathLetters_at`; `PathTerm`; `pathTerms`; `pathWeight`; `pathWeight_nonneg`;
`sum_pathWeight`; `card_pathTerms_le`; `sum_abs_weight`; `pathWord`; `length_pathWord_le`;
`fixedSize_pathWord`; `wordCount_pathWord_le`; `wordCount_pathWord_at`; `letterCount_pathWord`;
`fieldWordVal_pathWord`; `fieldWordVal_pathWord_at`; `linkExponent`; `contDiff_linkExponent`;
`contDiff_linkExponent_join`; `contDiff_linkExponent_end`; `pathMean`;
`abs_rightDers_linkExponent_le`; `linkExponent_eq`; `linkFree`; `contDiff_linkFree`;
`linkFree_eq`; `jointPotential`; `contDiff_jointPotential`; `jointPotential_eq_linkLog`;
`stepFree`; `contDiff_stepFree`; `exp_neg_stepFree`; `stepFree_eq_stepPot`;
`rightDers_jointPotential`; `abs_rightDers_coarse_le`; `crude_stepFree`; `pathMean_gauge`;
`carriesMove_pathMean_gauge`; `moveInvariant_stepFree`; `stepFree_gauge`; `gaugeFun_stepFree`;
`jointPotential_gauge_one`; `stepFree_treeLinks`; `chainKernel`; `chainPotential`; `chainFree`;
`jointPotential_eq_add`; `treeFrozen`; `contDiff_chainKernel`; `contDiff_chainPotential`;
`chainFree_eq_paramFree`; `chainFree_treeFrozen`; `levelPot`; `levelPot_succ`; `ladderPot`;
`levelPot_gauge`; `ladderPot_eq_levelPot`; `ladderPot_succ`; `ladderPot_gauge`;
`contDiff_levelPot`; `contDiff_ladderPot`; `levelPot_eq_chainFree`; `levelPot_eq_paramFree`;
`ladderPot_eq_paramFree`; `gaugeFun_levelPot`; `gaugeFun_ladderPot`; `stepPath`;
`runsFrom_stepPath`; `fwdPath`; `runsFrom_fwdPath`; `stapledPath`; `runsFrom_stapledPath`;
`stapledWord_eq`; `length_stapledPath_le`; `fwdPath_block`; `stapledPath_block`;
`stapledPath_near`; `sum_runsOver_stapledPath_le`; `flipSite_backSite`; `flipLink_flipLink`;
`flipLinkEquiv`; `flipLink_fst`; `shift_flipLink`; `flipPath`; `RunsFrom.flip`;
`runsOver_flipPath`; `siteInfDist_flipSite`; `fieldWordVal_flipField`; `viewPath`;
`length_viewPath_le`; `mem_viewPath`; `runsOver_viewPath`; `runsFrom_viewPath`; `viewPath_near`;
`sum_runsOver_viewPath_le`; `viewAverage`; `shareWeight`; `shareWeight_nonneg`; `sum_shareWeight`;
`mixAverage`; `flipMean_eq_sum_views`; `pathMean_viewAverage`; `pathMean_mixAverage`;
`ladderPot_mixAverage`; `pathAct`; `nearBlocks`; `block_mem_nearBlocks`; `linkAction_path`;
`lpair_pathMean`; `exp_linkLog_pathMean`; `exp_neg_stepFree_group`; `ladderWeight`;
`ladderWeight_pos`; `levelWeight`; `levelWeight_pos`; `ladderWeight_gauge`;
`continuous_ladderWeight`; `ladderWeight_succ`; `levelWeight_succ`; `linkKernel_ladder`.

## The domain of the statements

Every compact group with a homomorphism into the units of a finite dimensional real star algebra
that takes the inverse to the star (`UnitaryHom`), every trace on the algebra, every pair of boxes
with `Nf = 2 Nc`, every sharpness, every number of steps, every smooth potential of the finest level
and all smooth functions of the levels, gauge invariant where the trees are held.
-/

set_option autoImplicit false

namespace Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.LatticeGroup4D (backSite backSite_shiftSite4D shiftSite4D_backSite)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (towerLevelWeight towerLevelWeight_top towerLevelWeight_step)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDers_cons contDiff_rightDers hasDerivAt_rightMove rightDers_sub_fun
    rightDer_zero_dir
    gaugeExp GaugeInvariantOn brk)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun atLink atLink_same atLink_ne)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potInt_pos)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree contDiff_paramFree bddMeas_param unitOn continuous_unitOn)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter fieldLetterVal fieldWordVal wordCount fixedSize wordCount_nonneg wordFun wordsFun
    contDiff_wordsFun contDiff_fieldWordVal rightDers_wordsFun abs_rightDers_wordsFun_le
    ContractiveField wilsonFieldPotential contDiff_wilsonFieldPotential wilsonFieldPotential_group)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (carrierSet)
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
  (lpair linkMass linkMass_pos linkLog stepPot stapledMean betweenAverages)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (fieldWordVal_append fixedSize_append wordCount_append starLetter starWord fieldWordVal_starWord
    fixedSize_starWord wordCount_starWord rightDers_comp_hom rightDers_sum_fun rightDers_add_fun
    joinCLM joinCLM_mul contDiff_join endCLM contDiff_end abs_rightDers_paramFree_le UnitaryHom
    phi_conj unitOn_empty measurePreserving_nonTree contractive_join sum_norm_atLink matrixHom
    unitaryHom_matrixHom carrier_letters)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (paramFree_comp ChainIdx chainIdxFintype chainIdxDecidableEq lastField chainFrozen
    contDiff_lastField contDiff_chainInit rightDers_congr_group)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
  (letterCount letterCount_append letterCount_starWord sum_letterCount_le wordCount_eq_sum
    length_starWord_eq)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open private condStepSite_four_eq_add_fineOffset shiftSite4D_shiftSite4D_dblSite4D
  shiftSite4D_shiftSite4D_blockSite4D from Aperanton.CovariantStapledBlockGauge4D
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
  (fineBlock4D_stepSites)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  renaming pathTerms → stapledTerms, card_pathTerms → card_stapledTerms, pathWord → stapledWord,
    stepWord → stapledStep, fwdWord → stapledFwd
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
  renaming length_pathWord_le → length_stapledWord_le, pathCount → stapledCount,
    sum_pathCount_col_le → sum_stapledCount_col_le
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D

noncomputable section

/-! ## Section 1. Paths of links -/

/-- **A path of links**: a list of links, each with the word whether it is run backwards. -/
abbrev LinkPath (N : Fin 4 → ℕ) := List (Link4D N × Bool)

section Runs

variable {N : Fin 4 → ℕ}

/-- **The path `p` runs from the site `x` to the site `y`.** -/
def RunsFrom : Site4D N → LinkPath N → Site4D N → Prop
  | x, [], y => x = y
  | x, (e, false) :: p, y => e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) p y
  | x, (e, true) :: p, y => shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 p y

/-- One path after another. -/
theorem RunsFrom.append {x y z : Site4D N} {p q : LinkPath N} (hp : RunsFrom x p y)
    (hq : RunsFrom y q z) : RunsFrom x (p ++ q) z := by
  induction p generalizing x with
  | nil =>
    have h : x = y := hp
    rw [h]
    exact hq
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false =>
      have h : e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) p y := hp
      change e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) (p ++ q) z
      exact And.intro h.1 (ih h.2)
    | true =>
      have h : shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 p y := hp
      change shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 (p ++ q) z
      exact And.intro h.1 (ih h.2)

/-- **The path run from its end.** -/
def revPath : LinkPath N → LinkPath N
  | [] => []
  | s :: p => revPath p ++ [(s.1, !s.2)]

theorem RunsFrom.rev {x y : Site4D N} {p : LinkPath N} (hp : RunsFrom x p y) :
    RunsFrom y (revPath p) x := by
  induction p generalizing x with
  | nil =>
    have h : x = y := hp
    exact h.symm
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false =>
      have h : e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) p y := hp
      refine (ih h.2).append ?_
      change shiftSite4D e.1 e.2 = shiftSite4D e.1 e.2 ∧ e.1 = x
      exact And.intro rfl h.1
    | true =>
      have h : shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 p y := hp
      refine (ih h.2).append ?_
      change e.1 = e.1 ∧ shiftSite4D e.1 e.2 = x
      exact And.intro rfl h.1

theorem length_revPath (p : LinkPath N) : (revPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (revPath p ++ [(s.1, !s.2)]).length = p.length + 1
    rw [List.length_append, ih]
    rfl

theorem mem_revPath {p : LinkPath N} {s : Link4D N × Bool} (h : s ∈ revPath p) :
    ∃ s' ∈ p, s'.1 = s.1 := by
  induction p with
  | nil => exact absurd h List.not_mem_nil
  | cons s₀ p ih =>
    have h1 : s ∈ revPath p ++ [(s₀.1, !s₀.2)] := h
    rcases List.mem_append.mp h1 with h2 | h2
    · obtain ⟨s', h3, h4⟩ := ih h2
      exact ⟨s', List.mem_cons_of_mem _ h3, h4⟩
    · rw [List.mem_singleton] at h2
      exact ⟨s₀, List.mem_cons_self, by rw [h2]⟩

/-- **How often a path runs over the link `e`**, in either sense. -/
def runsOver (e : Link4D N) : LinkPath N → ℕ
  | [] => 0
  | s :: p => (if s.1 = e then 1 else 0) + runsOver e p

theorem runsOver_append (e : Link4D N) (p q : LinkPath N) :
    runsOver e (p ++ q) = runsOver e p + runsOver e q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons s p ih =>
    change (if s.1 = e then 1 else 0) + runsOver e (p ++ q) =
      (if s.1 = e then 1 else 0) + runsOver e p + runsOver e q
    rw [ih, add_assoc]

theorem runsOver_revPath (e : Link4D N) (p : LinkPath N) :
    runsOver e (revPath p) = runsOver e p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change runsOver e (revPath p ++ [(s.1, !s.2)]) = (if s.1 = e then 1 else 0) + runsOver e p
    rw [runsOver_append, ih, add_comm]
    rfl

section Holonomy

variable {G : Type*} [Group G]

/-- **The product of a field of a group along a path.** -/
def pathHol (U : Link4D N → G) : LinkPath N → G
  | [] => 1
  | s :: p => (bif s.2 then (U s.1)⁻¹ else U s.1) * pathHol U p

/-- **A gauge change reads the two ends of a path alone.** -/
theorem pathHol_gauge (g : Site4D N → G) (U : Link4D N → G) {x y : Site4D N} {p : LinkPath N}
    (h : RunsFrom x p y) :
    pathHol (gaugeTransform4D g U) p = g x * pathHol U p * (g y)⁻¹ := by
  induction p generalizing x with
  | nil =>
    have h0 : x = y := h
    rw [h0]
    change (1 : G) = g y * 1 * (g y)⁻¹
    rw [mul_one, mul_inv_cancel]
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false =>
      have h0 : e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) p y := h
      change g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹ * pathHol (gaugeTransform4D g U) p =
        g x * (U e * pathHol U p) * (g y)⁻¹
      rw [ih h0.2, h0.1]
      group
    | true =>
      have h0 : shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 p y := h
      change (g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹)⁻¹ * pathHol (gaugeTransform4D g U) p =
        g x * ((U e)⁻¹ * pathHol U p) * (g y)⁻¹
      rw [ih h0.2, h0.1]
      group

/-- The product along a path reads the links of the path alone. -/
theorem pathHol_congr {U U' : Link4D N → G} {p : LinkPath N} (h : ∀ s ∈ p, U s.1 = U' s.1) :
    pathHol U p = pathHol U' p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (bif s.2 then (U s.1)⁻¹ else U s.1) * pathHol U p =
      (bif s.2 then (U' s.1)⁻¹ else U' s.1) * pathHol U' p
    rw [h s List.mem_cons_self, ih fun s' hs' ↦ h s' (List.mem_cons_of_mem s hs')]

theorem continuous_pathHol [TopologicalSpace G] [IsTopologicalGroup G] (p : LinkPath N) :
    Continuous fun U : Link4D N → G ↦ pathHol U p := by
  induction p with
  | nil => exact continuous_const
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false => exact (continuous_apply e).mul ih
    | true => exact (continuous_apply e).inv.mul ih

end Holonomy

section Letters

variable {J M : Type*}

/-- **The word of a path**; `j` places the links in the index set of the field. -/
def pathLetters (j : Link4D N → J) (p : LinkPath N) : List (FieldLetter J M) :=
  p.map fun s ↦ bif s.2 then .starLink (j s.1) else .link (j s.1)

theorem pathLetters_append (j : Link4D N → J) (p q : LinkPath N) :
    pathLetters (M := M) j (p ++ q) = pathLetters j p ++ pathLetters j q :=
  List.map_append

variable [NormedRing M]

theorem fixedSize_pathLetters (j : Link4D N → J) (p : LinkPath N) :
    fixedSize (pathLetters (M := M) j p) = 1 := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false => exact ih
    | true => exact ih

/-- **A direction along the word of a path**: at most the length of the path times its size at the
    links. -/
theorem wordCount_pathLetters_le (X : J → M) (j : Link4D N → J) {c : ℝ}
    (hX : ∀ e, ‖X (j e)‖ ≤ c) (p : LinkPath N) :
    wordCount X (pathLetters j p) ≤ p.length * c := by
  induction p with
  | nil =>
    change (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * c
    rw [Nat.cast_zero, zero_mul]
  | cons s p ih =>
    have h1 : wordCount X (pathLetters j (s :: p)) =
        ‖X (j s.1)‖ + wordCount X (pathLetters j p) := by
      obtain ⟨e, b⟩ := s
      cases b <;> rfl
    have h2 := hX s.1
    rw [h1, List.length_cons]
    push_cast
    linarith

theorem wordCount_pathLetters_at (X : J → M) (j : Link4D N → J) (p : LinkPath N) :
    wordCount X (pathLetters j p) = wordCount (fun e ↦ X (j e)) (pathLetters id p) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false => exact congrArg (‖X (j e)‖ + ·) ih
    | true => exact congrArg (‖X (j e)‖ + ·) ih

omit [NormedRing M] in
/-- The number of the letters of the word that read a link. -/
theorem letterCount_pathLetters (e : Link4D N) (p : LinkPath N) :
    letterCount e (pathLetters (M := M) id p) = (runsOver e p : ℝ) := by
  induction p with
  | nil => exact Nat.cast_zero.symm
  | cons s p ih =>
    have h1 : letterCount e (pathLetters (M := M) id (s :: p)) =
        (if s.1 = e then 1 else 0) + letterCount e (pathLetters (M := M) id p) := by
      obtain ⟨e', b⟩ := s
      cases b <;> rfl
    change _ = (((if s.1 = e then 1 else 0) + runsOver e p : ℕ) : ℝ)
    rw [h1, ih]
    push_cast
    rfl

variable [StarRing M]

/-- The word of the path run from its end is the word read backwards. -/
theorem starWord_pathLetters (j : Link4D N → J) (p : LinkPath N) :
    starWord (pathLetters (M := M) j p) = pathLetters j (revPath p) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    have h1 : starWord (pathLetters (M := M) j (s :: p)) =
        starWord (pathLetters j p) ++ pathLetters j [(s.1, !s.2)] := by
      obtain ⟨e, b⟩ := s
      cases b <;> rfl
    change _ = pathLetters j (revPath p ++ [(s.1, !s.2)])
    rw [h1, ih, pathLetters_append]

/-- **The value of the word is the value of the product along the path**, at a field that has the
    values `ρ (U e)` at the places of the links. -/
theorem fieldWordVal_pathLetters {G : Type*} [Group G] {ρ : G →* M}
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {j : Link4D N → J} {f : J → M} {U : Link4D N → G}
    (hf : ∀ e, f (j e) = ρ (U e)) (p : LinkPath N) :
    fieldWordVal f (pathLetters j p) = ρ (pathHol U p) := by
  induction p with
  | nil => exact (map_one ρ).symm
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false =>
      change f (j e) * fieldWordVal f (pathLetters j p) = ρ (U e * pathHol U p)
      rw [ih, hf, map_mul]
    | true =>
      change star (f (j e)) * fieldWordVal f (pathLetters j p) = ρ ((U e)⁻¹ * pathHol U p)
      rw [ih, hf, map_mul, hρ]

theorem fieldWordVal_pathLetters_at (U : J → M) (j : Link4D N → J) (p : LinkPath N) :
    fieldWordVal U (pathLetters j p) = fieldWordVal (fun e ↦ U (j e)) (pathLetters id p) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    cases b with
    | false => exact congrArg (U (j e) * ·) ih
    | true => exact congrArg (star (U (j e)) * ·) ih

end Letters

end Runs

/-! ## Section 2. An average over weighted paths -/

/-- **`PathAverage`: AN AVERAGE OVER WEIGHTED PATHS OF LINKS**, for the block steps between any two
    boxes. A coarse link `ℓ` along the axis `μ` has the terms `terms μ`, at most `3072` of them,
    with weights that are not negative and have the sum one; the term `t` is a path of at most ten
    fine links from the doubled site of `ℓ.1` to the doubled site of the other end of `ℓ`, all of
    its links within three steps of the first of these sites; and a fine link is run over at most
    `245760` times by the paths of all the coarse links together. The stapled average (192 paths),
    its mean over the sixteen reflections (3072 paths) and the averages between them are of this
    kind, with the same four numbers. -/
class PathAverage where
  Term : Type
  terms : Fin 4 → Finset Term
  weight : Term → ℝ
  path : ∀ {Nc Nf : Fin 4 → ℕ}, Link4D Nc → Term → LinkPath Nf
  weight_nonneg : ∀ t, 0 ≤ weight t
  weight_sum : ∀ μ, ∑ t ∈ terms μ, weight t = 1
  card_terms : ∀ μ, (terms μ).card ≤ 3072
  length_path : ∀ {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) (t : Term),
    (path (Nf := Nf) ℓ t).length ≤ 10
  runs : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
    (∀ μ, Nf μ = 2 * Nc μ) → ∀ (ℓ : Link4D Nc), ∀ t ∈ terms ℓ.2,
      RunsFrom (dblSite4D (Nf := Nf) ℓ.1) (path ℓ t) (dblSite4D (shiftSite4D ℓ.1 ℓ.2))
  near : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
    (∀ μ, Nf μ = 2 * Nc μ) → ∀ (ℓ : Link4D Nc), ∀ t ∈ terms ℓ.2, ∀ s ∈ path (Nf := Nf) ℓ t,
      siteInfDist s.1.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3
  reads : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
    (∀ μ, Nf μ = 2 * Nc μ) → ∀ e : Link4D Nf,
      ∑ ℓ : Link4D Nc, ∑ t ∈ terms ℓ.2, runsOver e (path ℓ t) ≤ 245760

section Average

variable [P : PathAverage]

/-- The terms of an average over weighted paths. -/
abbrev PathTerm : Type := PathAverage.Term

/-- The terms of a coarse link along `μ`. -/
def pathTerms (μ : Fin 4) : Finset PathTerm := PathAverage.terms μ

/-- The weight of a term. -/
def pathWeight (t : PathTerm) : ℝ := PathAverage.weight t

theorem pathWeight_nonneg (t : PathTerm) : 0 ≤ pathWeight t := PathAverage.weight_nonneg t

theorem sum_pathWeight (μ : Fin 4) : ∑ t ∈ pathTerms μ, pathWeight t = 1 :=
  PathAverage.weight_sum μ

theorem card_pathTerms_le (μ : Fin 4) : (pathTerms μ).card ≤ 3072 := PathAverage.card_terms μ

/-- The weights times a number have the sum of their sizes `|a|`. -/
theorem sum_abs_weight (μ : Fin 4) (a : ℝ) : ∑ t ∈ pathTerms μ, |a * pathWeight t| = |a| := by
  have h : ∀ t : PathTerm, |a * pathWeight t| = |a| * pathWeight t := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (pathWeight_nonneg t)]
  simp only [h]
  rw [← Finset.mul_sum, sum_pathWeight, mul_one]

variable {Nc Nf : Fin 4 → ℕ} {J M : Type*}

/-- **The word of a path of the average**; `j` places the fine links in the index set of the
    field. -/
def pathWord (j : Link4D Nf → J) (ℓ : Link4D Nc) (t : PathTerm) : List (FieldLetter J M) :=
  pathLetters j (PathAverage.path ℓ t)

variable [NormedRing M]

omit [NormedRing M] in
theorem length_pathWord_le (j : Link4D Nf → J) (ℓ : Link4D Nc) (t : PathTerm) :
    (pathWord (M := M) j ℓ t).length ≤ 10 := by
  unfold pathWord pathLetters
  rw [List.length_map]
  exact PathAverage.length_path ℓ t

theorem fixedSize_pathWord (j : Link4D Nf → J) (ℓ : Link4D Nc) (t : PathTerm) :
    fixedSize (pathWord (M := M) j ℓ t) = 1 := fixedSize_pathLetters j _

/-- **A direction along the word of a path**: at most ten times its size at the fine links. -/
theorem wordCount_pathWord_le (X : J → M) (j : Link4D Nf → J) {c : ℝ}
    (hX : ∀ e, ‖X (j e)‖ ≤ c) (ℓ : Link4D Nc) (t : PathTerm) :
    wordCount X (pathWord j ℓ t) ≤ 10 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hX (fun _ ↦ 0, 0))
  have h : ((PathAverage.path (Nf := Nf) ℓ t).length : ℝ) ≤ 10 := by
    exact_mod_cast PathAverage.length_path (Nf := Nf) ℓ t
  exact (wordCount_pathLetters_le X j hX _).trans (mul_le_mul_of_nonneg_right h hc)

theorem wordCount_pathWord_at (X : J → M) (j : Link4D Nf → J) (ℓ : Link4D Nc) (t : PathTerm) :
    wordCount X (pathWord j ℓ t) = wordCount (fun e ↦ X (j e)) (pathWord id ℓ t) :=
  wordCount_pathLetters_at X j _

omit [NormedRing M] in
/-- The number of the letters of the word that read a fine link. -/
theorem letterCount_pathWord (ℓ : Link4D Nc) (t : PathTerm) (e : Link4D Nf) :
    letterCount e (pathWord (M := M) id ℓ t) =
      (runsOver e (PathAverage.path (Nf := Nf) ℓ t) : ℝ) :=
  letterCount_pathLetters e _

variable [StarRing M]

/-- **The value of the word is the product along the path**, at a field that has the values
    `ρ (U e)` at the places of the fine links. -/
theorem fieldWordVal_pathWord {G : Type*} [Group G] {ρ : G →* M}
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {j : Link4D Nf → J} {f : J → M} {U : Link4D Nf → G}
    (hf : ∀ e, f (j e) = ρ (U e)) (ℓ : Link4D Nc) (t : PathTerm) :
    fieldWordVal f (pathWord j ℓ t) = ρ (pathHol U (PathAverage.path ℓ t)) :=
  fieldWordVal_pathLetters hρ hf _

theorem fieldWordVal_pathWord_at (U : J → M) (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : PathTerm) :
    fieldWordVal U (pathWord j ℓ t) = fieldWordVal (fun e ↦ U (j e)) (pathWord id ℓ t) :=
  fieldWordVal_pathLetters_at U j _

end Average

/-! ## Section 3. The exponent of a coarse link and its normaliser on matrix fields -/

section Exponent

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} {J M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M]

/-- **The exponent of the kernel at a coarse link**: `a` times the weighted sum over the paths of
    `φ (path* v)`, the coarse variable `v` at the index `i`. -/
def linkExponent (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    (J → M) → ℝ :=
  wordsFun (pathTerms ℓ.2) (fun t ↦ a * pathWeight t) φ fun t ↦
    starWord (pathWord j ℓ t) ++ [.link i]

theorem contDiff_linkExponent [Fintype J] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ (linkExponent a φ j i ℓ) := contDiff_wordsFun _ _ _ _

/-- The exponent as a function of a coarse and a fine field is smooth. -/
theorem contDiff_linkExponent_join [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M]
    [StarModule ℝ M] (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) :=
  ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nc ⊕ Link4D Nf) a φ Sum.inr
    (Sum.inl ℓ) ℓ) (contDiff_linkExponent a φ _ _ ℓ) contDiff_join

/-- The exponent as a function of a fine field and of the variable of its link is smooth. -/
theorem contDiff_linkExponent_end [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M]
    (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ fun p : (Link4D Nf → M) × M ↦
      linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p) :=
  ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nf ⊕ Unit) a φ Sum.inl
    (Sum.inr ()) ℓ) (contDiff_linkExponent a φ _ _ ℓ) contDiff_end

/-- **THE AVERAGE OF A MATRIX FIELD OVER THE PATHS OF A COARSE LINK**, times `a`. -/
def pathMean (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) : M :=
  ∑ t ∈ pathTerms ℓ.2, (a * pathWeight t) • fieldWordVal U (pathWord id ℓ t)

/-- **The derivatives of the exponent of a coarse link at every order**, along any directions, at
    every contractive field. -/
theorem abs_rightDers_linkExponent_le [Fintype J] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (l : List (J → M)) {U : J → M}
    (hU : ContractiveField U) :
    |rightDers l (linkExponent a φ j i ℓ) U| ≤ ‖φ‖ * ‖(1 : M)‖ * ∑ t ∈ pathTerms ℓ.2,
      |a * pathWeight t| * (l.map fun X ↦ wordCount X (pathWord j ℓ t) + ‖X i‖).prod := by
  refine (abs_rightDers_wordsFun_le _ _ φ _ l hU).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : fixedSize (starWord (pathWord (M := M) j ℓ t) ++ [.link i]) = 1 := by
    rw [fixedSize_append, fixedSize_starWord, fixedSize_pathWord, one_mul]
    rfl
  have h2 : ∀ X : J → M, wordCount X (starWord (pathWord j ℓ t) ++ [.link i]) =
      wordCount X (pathWord j ℓ t) + ‖X i‖ := fun X ↦ by
    rw [wordCount_append, wordCount_starWord]
    congr 1
    exact add_zero _
  simp only [h1, h2, mul_one]

end Exponent

section Pairing

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} {J : Type*} {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

/-- **The exponent is `φ (b* v)`**, `b` the average of the fine field at the coarse link. -/
theorem linkExponent_eq [StarModule ℝ M] (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J)
    (ℓ : Link4D Nc) (f : J → M) :
    linkExponent a φ j i ℓ f = lpair φ (pathMean a (fun e ↦ f (j e)) ℓ) (f i) := by
  unfold linkExponent wordsFun lpair pathMean
  rw [star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold wordFun
  have h1 : fieldWordVal f ([.link i] : List (FieldLetter J M)) = f i := by
    change f i * 1 = f i
    exact mul_one _
  rw [fieldWordVal_append, fieldWordVal_starWord, h1, fieldWordVal_pathWord_at, star_smul,
    star_trivial (a * pathWeight t), smul_mul_assoc, map_smul, smul_eq_mul]

end Pairing

section Normaliser

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Minus the logarithm of the normaliser of a coarse link** as a function of the matrix field of
    the fine links: a free energy over one variable of the group. -/
def linkFree (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) : (Link4D Nf → M) → ℝ :=
  paramFree (probHaar G) ρ fun p : (Link4D Nf → M) × M ↦
    -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p)

theorem contDiff_linkFree {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    (ℓ : Link4D Nc) : ContDiff ℝ ∞ (linkFree (Nf := Nf) a φ ρ ℓ) :=
  contDiff_paramFree hρ (contDiff_linkExponent_end a φ ℓ).neg

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- **It is minus the logarithm of the mass of the link** at the average of the fine field. -/
theorem linkFree_eq (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) (U : Link4D Nf → M) :
    linkFree a φ ρ ℓ U = -Real.log (linkMass φ ρ (pathMean a U ℓ)) := by
  have h1 : ∀ v : G, -(-linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM (U, ρ v))) =
      lpair φ (pathMean a U ℓ) (ρ v) := fun v ↦ by
    rw [neg_neg]
    exact linkExponent_eq a φ Sum.inl (Sum.inr ()) ℓ (endCLM (U, ρ v))
  change -Real.log (∫ v : G, Real.exp (-(-linkExponent a φ Sum.inl (Sum.inr ()) ℓ
    (endCLM (U, ρ v)))) ∂(probHaar G)) = _
  simp only [h1]
  rfl

end Normaliser

/-! ## Section 4. The joint potential of a step and its free energy -/

section Step

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **THE JOINT POTENTIAL OF A BLOCK STEP** on pairs (coarse matrix field, fine matrix field): the
    fine potential, less the exponents of the kernel, plus the logarithms of its normalisers. -/
def jointPotential (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : ℝ :=
  F z.2 - ∑ ℓ : Link4D Nc,
    (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) + linkFree a φ ρ ℓ z.2)

omit [T2Space G] [SecondCountableTopology G] in
theorem contDiff_jointPotential {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointPotential (Nc := Nc) a φ ρ F) := by
  have c0 : ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ F z.2 :=
    hF.comp contDiff_snd
  have c1 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkFree a φ ρ ℓ z.2 := fun ℓ ↦ (contDiff_linkFree hρ a φ ℓ).comp contDiff_snd
  exact c0.sub (ContDiff.sum fun ℓ _ ↦ (contDiff_linkExponent_join a φ ℓ).add (c1 ℓ))

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [FiniteDimensional ℝ M] [T2Space G]
  [SecondCountableTopology G] in
/-- **The joint potential through the logarithms of the densities of the links** (root 2792). -/
theorem jointPotential_eq_linkLog (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) :
    jointPotential a φ ρ F z =
      F z.2 - ∑ ℓ : Link4D Nc, linkLog φ ρ (pathMean a z.2 ℓ, z.1 ℓ) := by
  unfold jointPotential
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h1 : linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) =
      lpair φ (pathMean a z.2 ℓ) (z.1 ℓ) :=
    linkExponent_eq a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z)
  rw [h1, linkFree_eq]
  exact (sub_eq_add_neg _ _).symm

/-- **THE FREE ENERGY OF A BLOCK STEP ON MATRIX FIELDS**, the fine links of the set `S` held at the
    unit: `S` empty is the whole step, `S` the links of the trees of the blocks its form in the
    gauge of the trees, `S` with the links off a region the step of the region. -/
def stepFree (S : Finset (Link4D Nf)) (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (F : (Link4D Nf → M) → ℝ) : (Link4D Nc → M) → ℝ :=
  paramFree (Measure.pi fun _ : Link4D Nf ↦ probHaar G) (unitOn S ρ) (jointPotential a φ ρ F)

omit [T2Space G] in
/-- **It is a smooth function of the coarse matrix field.** -/
theorem contDiff_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (stepFree (Nc := Nc) S a φ ρ F) :=
  contDiff_paramFree (continuous_unitOn S hρ) (contDiff_jointPotential hρ a φ hF)

omit [T2Space G] in
theorem exp_neg_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) (V : Link4D Nc → M) :
    Real.exp (-stepFree S a φ ρ F V) = ∫ U : Link4D Nf → G,
      Real.exp (-jointPotential a φ ρ F (V, unitOn S ρ U)) ∂(linkHaar4D G Nf) := by
  change Real.exp (-(-Real.log (∫ U : Link4D Nf → G,
    Real.exp (-jointPotential a φ ρ F (V, unitOn S ρ U)) ∂(linkHaar4D G Nf)))) = _
  rw [neg_neg, Real.exp_log]
  exact potInt_pos (linkHaar4D G Nf) (bddMeas_param (continuous_unitOn S hρ)
    (contDiff_jointPotential hρ a φ hF).continuous V)

omit [NormedStarGroup M] [FiniteDimensional ℝ M] [T2Space G] [SecondCountableTopology G] in
/-- **With no link held it is the step of root 2792 with the average `pathMean a`.** -/
theorem stepFree_eq_stepPot (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ) :
    stepFree (Nc := Nc) ∅ a φ ρ F = stepPot φ ρ (pathMean a) F := by
  funext V
  have h1 : ∀ U : Link4D Nf → G, jointPotential (Nc := Nc) a φ ρ F (V, unitOn ∅ ρ U) =
      F (fun e ↦ ρ (U e)) - ∑ ℓ, linkLog φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ, V ℓ) := fun U ↦ by
    rw [jointPotential_eq_linkLog, unitOn_empty]
  change -Real.log (∫ U : Link4D Nf → G, Real.exp (-jointPotential a φ ρ F (V, unitOn ∅ ρ U)) ∂_) =
    -Real.log (∫ U : Link4D Nf → G, Real.exp (-(F (fun e ↦ ρ (U e)) -
      ∑ ℓ, linkLog φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ, V ℓ))) ∂_)
  simp only [h1]

/-! ## Section 5. The derivatives of the joint potential, and the crude bounds of the step -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE DERIVATIVES OF THE JOINT POTENTIAL ALONG RIGHT MOVES OF BOTH FIELDS**, at every order: the
    ones of the fine potential, less those of the exponents and of the free energies of the
    normalisers. -/
theorem rightDers_jointPotential {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (l : List ((Link4D Nc → M) × (Link4D Nf → M))) :
    rightDers l (jointPotential a φ ρ F) = fun z ↦ rightDers (l.map Prod.snd) F z.2 -
      ∑ ℓ : Link4D Nc, (rightDers (l.map joinCLM) (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ)
        (joinCLM z) + rightDers (l.map Prod.snd) (linkFree a φ ρ ℓ) z.2) := by
  have s1 : ∀ {H : (Link4D Nf → M) → ℝ}, ContDiff ℝ ∞ H →
      rightDers l (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ H z.2) =
        fun z ↦ rightDers (l.map Prod.snd) H z.2 := fun hH ↦
    rightDers_comp_hom hH (ContinuousLinearMap.snd ℝ (Link4D Nc → M) (Link4D Nf → M))
      (fun _ _ ↦ rfl) l
  have s2 : ∀ ℓ : Link4D Nc, rightDers l (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z)) = fun z ↦
        rightDers (l.map joinCLM) (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ) (joinCLM z) := fun ℓ ↦
    rightDers_comp_hom (contDiff_linkExponent a φ _ _ ℓ) joinCLM joinCLM_mul l
  have c1 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) := contDiff_linkExponent_join a φ
  have c2 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkFree a φ ρ ℓ z.2 := fun ℓ ↦ (contDiff_linkFree hρ a φ ℓ).comp contDiff_snd
  have c3 : ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ F z.2 :=
    hF.comp contDiff_snd
  have h1 := rightDers_sub_fun c3 (ContDiff.sum (s := Finset.univ) fun ℓ _ ↦ (c1 ℓ).add (c2 ℓ)) l
  refine Eq.trans h1 (funext fun z ↦ ?_)
  rw [s1 hF, rightDers_sum_fun Finset.univ (fun ℓ ↦ (c1 ℓ).add (c2 ℓ)) l]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [rightDers_add_fun (c1 ℓ) (c2 ℓ) l, s1 (contDiff_linkFree hρ a φ ℓ), s2]

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE DERIVATIVES IN THE COARSE FIELD ALONE READ THE KERNEL ALONE**: at every order at most
    `‖φ‖ ‖1‖ |a|` times the sum over the coarse links of the products of the sizes. -/
theorem abs_rightDers_coarse_le {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) (X : Link4D Nc → M)
    (l : List (Link4D Nc → M)) {z : (Link4D Nc → M) × (Link4D Nf → M)}
    (hz : ContractiveField (joinCLM z)) :
    |rightDers ((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))) (jointPotential a φ ρ F) z| ≤
      ‖φ‖ * ‖(1 : M)‖ * |a| * ∑ ℓ : Link4D Nc, ((X :: l).map fun Y ↦ ‖Y ℓ‖).prod := by
  have z1 : ∀ H : (Link4D Nf → M) → ℝ,
      rightDers (((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))).map Prod.snd) H z.2 = 0 :=
    fun H ↦ rightDer_zero_dir _ _
  have w0 : ∀ (Y : Link4D Nc → M) (ℓ : Link4D Nc) (t : PathTerm),
      wordCount (joinCLM (Y, (0 : Link4D Nf → M))) (pathWord Sum.inr ℓ t) = 0 := fun Y ℓ t ↦
    le_antisymm ((wordCount_pathWord_le _ _ (c := 0) (fun _ ↦ le_of_eq norm_zero) ℓ t).trans
      (le_of_eq (mul_zero _))) (wordCount_nonneg _ _)
  have w1 : ∀ (ℓ : Link4D Nc) (t : PathTerm),
      (((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))).map joinCLM).map (fun Z ↦
        wordCount Z (pathWord Sum.inr ℓ t) + ‖Z (Sum.inl ℓ)‖) = (X :: l).map fun Y ↦ ‖Y ℓ‖ :=
    fun ℓ t ↦ by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun Y _ ↦ ?_
      change wordCount (joinCLM (Y, (0 : Link4D Nf → M))) (pathWord Sum.inr ℓ t) + ‖Y ℓ‖ = ‖Y ℓ‖
      rw [w0, zero_add]
  rw [rightDers_jointPotential hρ a φ hF]
  simp only [z1, add_zero, zero_sub, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  refine (abs_rightDers_linkExponent_le a φ _ _ ℓ _ hz).trans (le_of_eq ?_)
  simp only [w1]
  rw [← Finset.sum_mul, sum_abs_weight]
  ring

omit [T2Space G] in
/-- **THE CRUDE BOUNDS OF THE STEP ARE FRESH AT EVERY LEVEL**: at every coarse field that does not
    raise a norm the second and the third derivative of the free energy at one coarse link are at
    most `A + A²` and `A + 3 A² + 4 A³`, `A = ‖φ‖ ‖1‖ |a|`: they read the sharpness of the kernel
    and nothing of the fine weight, whatever fine links are held at the unit. -/
theorem crude_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) {A : ℝ}
    (hA : ‖φ‖ * ‖(1 : M)‖ * |a| = A) {V : Link4D Nc → M} (hV : ContractiveField V)
    (ℓ ℓ' : Link4D Nc) (x y : M) :
    |rightDers [atLink ℓ x, atLink ℓ x] (stepFree S a φ ρ F) V| ≤ (A + A ^ 2) * ‖x‖ ^ 2 ∧
      |rightDers [atLink ℓ x, atLink ℓ x, atLink ℓ' y] (stepFree S a φ ρ F) V| ≤
        (A + 3 * A ^ 2 + 4 * A ^ 3) * ‖x‖ ^ 2 * ‖y‖ := by
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg a)
  have hP := contDiff_jointPotential (Nc := Nc) hρ.cont a φ hF
  have hle : ∀ (e : Link4D Nc) (u : M) (k : Link4D Nc), ‖atLink e u k‖ ≤ ‖u‖ := fun e u k ↦ by
    rw [← sum_norm_atLink e u]
    exact Finset.single_le_sum (f := fun k ↦ ‖atLink e u k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  have d1 : ∀ (e : Link4D Nc) (u : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M))] (jointPotential a φ ρ F)
        (V, unitOn S ρ U)| ≤ A * ‖u‖ := fun e u U ↦ by
    refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) []
      (contractive_join hρ S hV U)).trans ?_
    rw [hA]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hA0
    rw [← sum_norm_atLink e u]
    exact Finset.sum_congr rfl fun k _ ↦ mul_one _
  have d2 : ∀ (e e' : Link4D Nc) (u u' : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M)), (atLink e' u', 0)] (jointPotential a φ ρ F)
        (V, unitOn S ρ U)| ≤ A * (‖u‖ * ‖u'‖) := fun e e' u u' U ↦ by
    refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) [atLink e' u']
      (contractive_join hρ S hV U)).trans ?_
    rw [hA]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    rw [← sum_norm_atLink e u, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change ‖atLink e u k‖ * (‖atLink e' u' k‖ * 1) ≤ _
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hle e' u' k) (norm_nonneg _)
  have d3 : ∀ (e e' e'' : Link4D Nc) (u u' u'' : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M)), (atLink e' u', 0), (atLink e'' u'', 0)]
        (jointPotential a φ ρ F) (V, unitOn S ρ U)| ≤ A * (‖u‖ * (‖u'‖ * ‖u''‖)) :=
    fun e e' e'' u u' u'' U ↦ by
      refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) [atLink e' u', atLink e'' u'']
        (contractive_join hρ S hV U)).trans ?_
      rw [hA]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      rw [← sum_norm_atLink e u, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change ‖atLink e u k‖ * (‖atLink e' u' k‖ * (‖atLink e'' u'' k‖ * 1)) ≤ _
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hle e' u' k) (hle e'' u'' k) (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _)
  have n1 : ∀ u : M, 0 ≤ A * ‖u‖ := fun u ↦ mul_nonneg hA0 (norm_nonneg u)
  have n2 : ∀ u u' : M, 0 ≤ A * (‖u‖ * ‖u'‖) := fun u u' ↦
    mul_nonneg hA0 (mul_nonneg (norm_nonneg u) (norm_nonneg u'))
  have hι := continuous_unitOn S hρ.cont
  constructor
  · refine (abs_rightDers_paramFree_le _ hι hP V (atLink ℓ x) (atLink ℓ x) (atLink ℓ x)
      (n1 x) (n1 x) (n1 x) (n2 x x) (n2 x x) (n2 x x) (d1 ℓ x) (d1 ℓ x) (d1 ℓ x) (d2 ℓ ℓ x x)
      (d2 ℓ ℓ x x) (d2 ℓ ℓ x x) (d3 ℓ ℓ ℓ x x x)).2.1.trans (le_of_eq ?_)
    ring
  · refine (abs_rightDers_paramFree_le _ hι hP V (atLink ℓ' y) (atLink ℓ x) (atLink ℓ x)
      (n1 y) (n1 x) (n1 x) (n2 x y) (n2 x y) (n2 x x) (d1 ℓ' y) (d1 ℓ x) (d1 ℓ x) (d2 ℓ ℓ' x y)
      (d2 ℓ ℓ' x y) (d2 ℓ ℓ x x) (d3 ℓ ℓ ℓ' x x y)).2.2.trans (le_of_eq ?_)
    ring

end Step

/-! ## Section 6. The averages under gauge changes, and the gauge of the trees of the blocks -/

section Gauge

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G]

/-- **The average of a gauge changed field**: the values of the gauge function at the two ends of
    the coarse link act on the two sides of the average. -/
theorem pathMean_gauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ρ : G →* M}
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (g : Site4D Nf → G) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) :
    pathMean a (fun e ↦ ρ (gaugeTransform4D g U e)) ℓ = ρ (g (dblSite4D ℓ.1)) *
      pathMean a (fun e ↦ ρ (U e)) ℓ * ρ ((g (dblSite4D (shiftSite4D ℓ.1 ℓ.2)))⁻¹) := by
  unfold pathMean
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have h1 : fieldWordVal (fun e ↦ ρ (gaugeTransform4D g U e)) (pathWord id ℓ t) =
      ρ (pathHol (gaugeTransform4D g U) (PathAverage.path ℓ t)) :=
    fieldWordVal_pathWord (j := id) (f := fun e ↦ ρ (gaugeTransform4D g U e)) hρ (fun _ ↦ rfl) ℓ t
  have h2 : fieldWordVal (fun e ↦ ρ (U e)) (pathWord id ℓ t) =
      ρ (pathHol U (PathAverage.path ℓ t)) :=
    fieldWordVal_pathWord (j := id) (f := fun e ↦ ρ (U e)) hρ (fun _ ↦ rfl) ℓ t
  rw [h1, h2, pathHol_gauge g U (PathAverage.runs hNf ℓ t ht), map_mul, map_mul, mul_smul_comm,
    smul_mul_assoc]

/-- **The average carries a gauge change to its values at the doubled sites.** -/
theorem carriesMove_pathMean_gauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ρ : G →* M}
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (γ : Site4D Nf → G) :
    CarriesMove ρ (pathMean (Nf := Nf) (Nc := Nc) a) (gaugeMove γ)
      (gaugeMove fun x ↦ γ (dblSite4D x)) := by
  intro U
  funext ℓ
  exact pathMean_gauge hNf hρ a γ U ℓ

variable [StarModule ℝ M] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The free energy of a step under the moves that the average carries** (root 2799). -/
theorem moveInvariant_stepFree {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {a : ℝ}
    {F : (Link4D Nf → M) → ℝ} {m : LinkMove (Link4D Nf) G} {m' : LinkMove (Link4D Nc) G}
    (hb : CarriesMove ρ (pathMean a) m m') (hF : MoveInvariant ρ F m) :
    MoveInvariant ρ (stepFree ∅ a φ ρ F) m' := by
  rw [stepFree_eq_stepPot]
  exact moveInvariant_stepPot hφ hs hρ hb hF

/-- The free energy of a step does not change under the gauge changes of the coarse field when the
    fine potential does not change under those of the fine field. -/
theorem stepFree_gauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) {F : (Link4D Nf → M) → ℝ}
    (hF : ∀ γ : Site4D Nf → G, MoveInvariant ρ F (gaugeMove γ)) (γ : Site4D Nc → G) :
    MoveInvariant ρ (stepFree (Nc := Nc) ∅ a φ ρ F) (gaugeMove γ) := by
  have h1 : (fun x : Site4D Nc ↦ fineLiftGauge (Nf := Nf) γ (dblSite4D x)) = γ :=
    coarseGaugeOf_fineLiftGauge hNf γ
  have h2 := moveInvariant_stepFree hφ hs hρ
    (carriesMove_pathMean_gauge hNf hρ a (fineLiftGauge (Nf := Nf) γ))
    (hF (fineLiftGauge (Nf := Nf) γ))
  rwa [h1] at h2

variable [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G]

/-- **THE FREE ENERGY OF THE STEP IS A GAUGE FUNCTION** of the coarse matrix field in the sense of
    root 2688, for a gauge invariant fine potential. -/
theorem gaugeFun_stepFree (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ) (a : ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFi : ∀ γ : Site4D Nf → G, MoveInvariant ρ F (gaugeMove γ)) {S₀ : Set M}
    {T₀ : Submodule ℝ M} (hS : ∀ m, m ∈ S₀ ↔ ∃ g, ρ g = m)
    (hT : ∀ x ∈ T₀, ∃ g, ρ g = NormedSpace.exp x) (hbrk : ∀ x ∈ T₀, ∀ y ∈ T₀, brk x y ∈ T₀) :
    GaugeFun (stepFree (Nc := Nc) ∅ a φ ρ F) S₀ T₀ := by
  have _ : CompleteSpace M := FiniteDimensional.complete ℝ M
  exact gaugeFun_of_moves (contDiff_stepFree ∅ hρ.cont a φ hF)
    (fun γ ↦ stepFree_gauge hNf hφ hs hρ.inv a hFi γ) hS hT hbrk

omit [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- A gauge change that is the unit at the doubled sites does not change the joint potential, at
    any coarse matrix field. -/
theorem jointPotential_gauge_one (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : M →L[ℝ] ℝ)
    {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) {F : (Link4D Nf → M) → ℝ}
    (hFi : ∀ γ : Site4D Nf → G, MoveInvariant ρ F (gaugeMove γ)) (V : Link4D Nc → M)
    {g : Site4D Nf → G} (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    jointPotential a φ ρ F (V, fun e ↦ ρ (gaugeTransform4D g U e)) =
      jointPotential a φ ρ F (V, fun e ↦ ρ (U e)) := by
  have h1 : ∀ x : Site4D Nc, g (dblSite4D x) = 1 := fun x ↦ congrFun hg x
  have h2 : ∀ ℓ : Link4D Nc, pathMean a (fun e ↦ ρ (gaugeTransform4D g U e)) ℓ =
      pathMean a (fun e ↦ ρ (U e)) ℓ := fun ℓ ↦ by
    rw [pathMean_gauge hNf hρ, h1, h1, inv_one, map_one, one_mul, mul_one]
  have h3 : F (fun e ↦ ρ (gaugeTransform4D g U e)) = F fun e ↦ ρ (U e) := hFi g U
  rw [jointPotential_eq_linkLog, jointPotential_eq_linkLog]
  simp only [h2, h3]

/-- **THE FREE ENERGY OF THE STEP IN THE GAUGE OF THE TREES**: for a gauge invariant fine potential
    the links of the trees of the blocks may be held at the unit, at every coarse matrix field. -/
theorem stepFree_treeLinks [T2Space G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : M →L[ℝ] ℝ)
    {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFi : ∀ γ : Site4D Nf → G, MoveInvariant ρ F (gaugeMove γ)) :
    stepFree (treeLinkFinset (Nc := Nc)) a φ ρ F = stepFree (Nc := Nc) ∅ a φ ρ F := by
  funext V
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Link4D Nf → G) → ℝ,
      Φ = fun U ↦ Real.exp (-jointPotential a φ ρ F (V, fun e ↦ ρ (U e))) := ⟨_, rfl⟩
  have hΦc : Continuous Φ := by
    rw [hΦ]
    exact Real.continuous_exp.comp ((contDiff_jointPotential hρ.cont a φ hF).continuous.comp
      (continuous_const.prodMk (continuous_pi fun e ↦
        hρ.cont.comp (continuous_apply e)))).neg
  have hΦi : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Φ (gaugeTransform4D g U) = Φ U := fun g hg U ↦ by
    rw [hΦ]
    change Real.exp (-jointPotential a φ ρ F (V, fun e ↦ ρ (gaugeTransform4D g U e))) =
      Real.exp (-jointPotential a φ ρ F (V, fun e ↦ ρ (U e)))
    rw [jointPotential_gauge_one hNf φ hρ.inv a hFi V hg U]
  have hA := integral_linkHaar4D_eq_nonTree_integral G hNf hΦc hΦi
  have hext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hm := measurePreserving_nonTree (G := G) (Nc := Nc) (Nf := Nf)
  have hB := integral_map (μ := linkHaar4D G Nf) hm.measurable.aemeasurable
    (hΦc.comp hext).aestronglyMeasurable
  rw [hm.map_eq] at hB
  have hu : ∀ U : Link4D Nf → G, unitOn (treeLinkFinset (Nc := Nc)) ρ U =
      fun e ↦ ρ (extendTreeOne (fun e : NonTreeLink4D Nc Nf ↦ U e.1) e) := fun U ↦ by
    funext e
    unfold unitOn extendTreeOne
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, ↓reduceIte, not_true_eq_false, ↓reduceDIte, map_one]
    · simp only [he, ↓reduceIte, not_false_eq_true, ↓reduceDIte]
  refine neg_injective (Real.exp_injective ?_)
  rw [exp_neg_stepFree _ hρ.cont a φ hF, exp_neg_stepFree _ hρ.cont a φ hF]
  have h1 : ∫ U : Link4D Nf → G, Real.exp (-jointPotential a φ ρ F (V, unitOn ∅ ρ U))
      ∂(linkHaar4D G Nf) = ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change Real.exp (-jointPotential a φ ρ F (V, unitOn ∅ ρ U)) = Φ U
    rw [unitOn_empty, hΦ]
  rw [h1, hA]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)) hB.symm
  change Real.exp (-jointPotential a φ ρ F (V, unitOn (treeLinkFinset (Nc := Nc)) ρ U)) =
    Φ (extendTreeOne fun e : NonTreeLink4D Nc Nf ↦ U e.1)
  rw [hu U, hΦ]

end Gauge

/-! ## Section 7. A chain of block steps with a function at every level -/

section Chain

variable [P : PathAverage] (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The sum of the kernels of a chain and of the functions `R j` of its levels**, the finest level
    left out: a function of the coarse field and of the fields of the levels below it. -/
def chainKernel (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (R : (j : ℕ) → (Link4D (N j) → M) → ℝ)
    (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => fun z ↦ chainKernel a φ ρ R k m (z.1, fun i ↦ z.2 (Sum.inl i)) +
      (R (k + m) (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i))) +
        jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) (a (k + m)) φ ρ (fun _ ↦ 0)
          (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i)), fun e ↦ z.2 (Sum.inr e)))

/-- **THE JOINT POTENTIAL OF A CHAIN**: the potential of the finest level at the finest field, plus
    the kernels between and the functions of the other levels. -/
def chainPotential (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (R : (j : ℕ) → (Link4D (N j) → M) → ℝ) (k m : ℕ) (F : (Link4D (N (k + m)) → M) → ℝ)
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) : ℝ :=
  chainKernel N a φ ρ R k m z + F (lastField N k m z)

/-- The free energy after `m` block steps, one step after the other from the finest level up, the
    function `R j` of a level added when the level is reached. -/
def chainFree (S : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (R : (j : ℕ) → (Link4D (N j) → M) → ℝ) (k : ℕ) :
    (m : ℕ) → ((Link4D (N (k + m)) → M) → ℝ) → (Link4D (N k) → M) → ℝ
  | 0 => fun F ↦ F
  | m + 1 => fun F ↦ chainFree S a φ ρ R k m fun V ↦ R (k + m) V +
      stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) (S (k + m + 1)) (a (k + m)) φ ρ F V

/-- The fine potential enters the joint potential of a step as a summand. -/
theorem jointPotential_eq_add {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (φ : M →L[ℝ] ℝ)
    (ρ : G →* M) (F : (Link4D Nf → M) → ℝ) (z : (Link4D Nc → M) × (Link4D Nf → M)) :
    jointPotential a φ ρ F z = jointPotential a φ ρ (fun _ ↦ 0) z + F z.2 := by
  unfold jointPotential
  ring

/-- The links of the trees of the blocks at every level below the coarsest. -/
def treeFrozen : (j : ℕ) → Finset (Link4D (N j))
  | 0 => ∅
  | j + 1 => treeLinkFinset (Nc := N j) (Nf := N (j + 1))

variable [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {R : (j : ℕ) → (Link4D (N j) → M) → ℝ}

theorem contDiff_chainKernel (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (hR : ∀ j, ContDiff ℝ ∞ (R j)) (k m : ℕ) : ContDiff ℝ ∞ (chainKernel N a φ ρ R k m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih =>
    have h1 := contDiff_chainInit (M := M) N k m
    have h2 : ContDiff ℝ ∞ fun z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M) ↦
        fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e) := contDiff_lastField N k (m + 1)
    have h3 := contDiff_jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) hρ (a (k + m)) φ
      (F := fun _ ↦ 0) contDiff_const
    have h4 := (contDiff_lastField (M := M) N k m).comp h1
    exact (ih.comp h1).add (((hR (k + m)).comp h4).add (h3.comp (h4.prodMk h2)))

theorem contDiff_chainPotential (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (hR : ∀ j, ContDiff ℝ ∞ (R j)) (k m : ℕ) {F : (Link4D (N (k + m)) → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (chainPotential N a φ ρ R k m F) :=
  (contDiff_chainKernel N a φ hρ hR k m).add (hF.comp (contDiff_lastField N k m))

variable [SecondCountableTopology G]

/-- **THE FREE ENERGY OF A CHAIN OF BLOCK STEPS IS THE FREE ENERGY OF ITS JOINT POTENTIAL**, at
    every coarse matrix field, with any links held at the unit and any function at every level. -/
theorem chainFree_eq_paramFree (S : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ)
    (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ) (hR : ∀ j, ContDiff ℝ ∞ (R j)) (k m : ℕ) :
    ∀ {F : (Link4D (N (k + m)) → M) → ℝ}, ContDiff ℝ ∞ F → ∀ V : Link4D (N k) → M,
      chainFree N S a φ ρ R k m F V =
        paramFree (Measure.pi fun _ : ChainIdx N k m ↦ probHaar G)
          (unitOn (chainFrozen N S k m) ρ) (chainPotential N a φ ρ R k m F) V := by
  induction m with
  | zero =>
    intro F _ V
    change F V = -Real.log (∫ _ : ChainIdx N k 0 → G, Real.exp (-(0 + F V))
      ∂(Measure.pi fun _ : ChainIdx N k 0 ↦ probHaar G))
    rw [integral_const, probReal_univ, one_smul, Real.log_exp, zero_add, neg_neg]
  | succ m ih =>
    intro F hF V
    have h1 := ih ((hR (k + m)).add (contDiff_stepFree (Nc := N (k + m)) (Nf := N (k + m + 1))
      (S (k + m + 1)) hρ (a (k + m)) φ hF)) V
    have hA : Continuous fun z : (Link4D (N k) → M) × (ChainIdx N k m → M) ↦
        chainKernel N a φ ρ R k m z + R (k + m) (lastField N k m z) :=
      (contDiff_chainKernel N a φ hρ hR k m).continuous.add
        ((hR (k + m)).continuous.comp (contDiff_lastField N k m).continuous)
    have hB : Continuous fun q : ((Link4D (N k) → M) × (ChainIdx N k m → M)) ×
        (Link4D (N (k + m + 1)) → M) ↦ jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1))
          (a (k + m)) φ ρ F (lastField N k m q.1, q.2) :=
      (contDiff_jointPotential hρ (a (k + m)) φ hF).continuous.comp
        (((contDiff_lastField N k m).continuous.comp continuous_fst).prodMk continuous_snd)
    have h2 := paramFree_comp hρ (chainFrozen N S k m) (S (k + m + 1)) hA hB V
    refine (h1.trans (Eq.trans ?_ h2)).trans ?_
    · refine congrArg (fun P ↦ paramFree (Measure.pi fun _ : ChainIdx N k m ↦ probHaar G)
        (unitOn (chainFrozen N S k m) ρ) P V) (funext fun z ↦ ?_)
      exact (add_assoc _ _ _).symm
    · refine congrArg (fun P ↦ paramFree
        (Measure.pi fun _ : ChainIdx N k m ⊕ Link4D (N (k + m + 1)) ↦ probHaar G)
        (unitOn ((chainFrozen N S k m).disjSum (S (k + m + 1))) ρ) P V) (funext fun z ↦ ?_)
      have h3 := jointPotential_eq_add (Nc := N (k + m)) (Nf := N (k + m + 1)) (a (k + m)) φ ρ F
        (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i)), fun e ↦ z.2 (Sum.inr e))
      change chainKernel N a φ ρ R k m (z.1, fun i ↦ z.2 (Sum.inl i)) +
          R (k + m) (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i))) +
          jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) (a (k + m)) φ ρ F
            (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i)), fun e ↦ z.2 (Sum.inr e)) =
        chainKernel N a φ ρ R k m (z.1, fun i ↦ z.2 (Sum.inl i)) +
          (R (k + m) (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i))) +
            jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) (a (k + m)) φ ρ (fun _ ↦ 0)
              (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i)), fun e ↦ z.2 (Sum.inr e))) +
          F fun e ↦ z.2 (Sum.inr e)
      rw [h3]
      have h4 : ∀ p q r s : ℝ, p + q + (r + s) = p + (q + r) + s := fun p q r s ↦ by ring
      exact h4 _ _ _ _

/-- **THE TREES OF THE BLOCKS MAY BE HELD AT THE UNIT AT EVERY LEVEL OF A CHAIN**, for a gauge
    invariant finest potential and gauge invariant functions of the levels, at every coarse matrix
    field. -/
theorem chainFree_treeFrozen [T2Space G] (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (a : ℕ → ℝ)
    {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ) (hR : ∀ j, ContDiff ℝ ∞ (R j))
    (hRi : ∀ (j : ℕ) (γ : Site4D (N j) → G), MoveInvariant ρ (R j) (gaugeMove γ)) (k m : ℕ) :
    ∀ {F : (Link4D (N (k + m)) → M) → ℝ}, ContDiff ℝ ∞ F →
      (∀ γ : Site4D (N (k + m)) → G, MoveInvariant ρ F (gaugeMove γ)) →
        chainFree N (treeFrozen N) a φ ρ R k m F = chainFree N (fun _ ↦ ∅) a φ ρ R k m F := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro F hF hFi
    have h1 : stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) (treeFrozen N (k + m + 1))
        (a (k + m)) φ ρ F = stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) ∅ (a (k + m)) φ ρ F :=
      stepFree_treeLinks (hN (k + m)) φ hρ (a (k + m)) hF hFi
    change chainFree N (treeFrozen N) a φ ρ R k m (fun V ↦ R (k + m) V +
      stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) (treeFrozen N (k + m + 1)) (a (k + m)) φ ρ
        F V) = chainFree N (fun _ ↦ ∅) a φ ρ R k m fun V ↦ R (k + m) V +
          stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) ∅ (a (k + m)) φ ρ F V
    rw [h1]
    refine ih ((hR (k + m)).add (contDiff_stepFree ∅ hρ.cont (a (k + m)) φ hF)) fun γ U ↦ ?_
    exact congrArg₂ (· + ·) (hRi (k + m) γ U)
      (stepFree_gauge (hN (k + m)) hφ hs hρ.inv (a (k + m)) hFi γ U)

end Chain

/-! ## Section 8. The levels of a ladder with the averages of the class -/

section Ladder

variable [P : PathAverage] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- **THE POTENTIAL OF THE LEVEL `k` OF A LADDER WITH A FUNCTION AT EVERY LEVEL**, over the box `Nc`
    and `n` block steps up from the finest level, with the averages of the class: `Top k` is the
    potential of a finest level `k`, and every step adds the function `R k` of its coarse level. -/
def levelPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ) :
    ℕ → (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ
  | 0, k => Top k
  | n + 1, k => fun V ↦ R k V + stepFree (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) ∅
      (aSeq k) φ ρ (levelPot φ ρ aSeq Nc Top R n (k + 1)) V

/-- One more block step at the coarse end. -/
theorem levelPot_succ (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ) (n k : ℕ) :
    levelPot φ ρ aSeq Nc Top R (n + 1) k = fun V ↦ R k V +
      stepFree (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) ∅ (aSeq k) φ ρ
        (levelPot φ ρ aSeq Nc Top R n (k + 1)) V := rfl

/-- **The potential of the level `k` of the ladder over the box `Nc` with the averages of the
    class**, `n` block steps up from the finest level, Wilson's potential at the coupling `β` on the
    finest links and no function at the other levels. -/
def ladderPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) : (Link4D (scaleBox4D k Nc) → M) → ℝ :=
  climbPot (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ (fun k ↦ pathMean (aSeq k))
    (fun _ ↦ wilsonFieldPotential β φ) n k

variable [StarModule ℝ M]

/-- **EVERY LEVEL OF THE LADDER IS UNCHANGED BY THE GAUGE CHANGES OF ITS BOX**, for gauge invariant
    functions at every level. -/
theorem levelPot_gauge {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ}
    (hT : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (Top k) (gaugeMove γ))
    (hR : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (R k) (gaugeMove γ)) :
    ∀ (n k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G),
      MoveInvariant ρ (levelPot φ ρ aSeq Nc Top R n k) (gaugeMove γ)
  | 0, k, γ => hT k γ
  | n + 1, k, γ => fun U ↦ congrArg₂ (· + ·) (hR k γ U) (stepFree_gauge (fun _ ↦ rfl) hφ hs hρ
      (aSeq k) (levelPot_gauge hφ hs hρ aSeq Nc hT hR n (k + 1)) γ U)

/-- Without functions at the levels it is the ladder of root 2799. -/
theorem ladderPot_eq_levelPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ∀ n k : ℕ, ladderPot φ ρ aSeq β Nc n k =
      levelPot φ ρ aSeq Nc (fun _ ↦ wilsonFieldPotential β φ) (fun _ _ ↦ 0) n k
  | 0, _ => rfl
  | n + 1, k => by
    have h1 := stepFree_eq_stepPot (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (aSeq k)
      φ ρ (ladderPot φ ρ aSeq β Nc n (k + 1))
    refine h1.symm.trans ?_
    rw [ladderPot_eq_levelPot φ ρ aSeq β Nc n (k + 1), levelPot_succ]
    exact funext fun V ↦ (zero_add _).symm

/-- One more block step at the coarse end. -/
theorem ladderPot_succ (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) : ladderPot φ ρ aSeq β Nc (n + 1) k =
      stepFree (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) ∅ (aSeq k) φ ρ
        (ladderPot φ ρ aSeq β Nc n (k + 1)) :=
  (stepFree_eq_stepPot (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (aSeq k) φ ρ
    (ladderPot φ ρ aSeq β Nc n (k + 1))).symm

theorem ladderPot_gauge {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G) :
    MoveInvariant ρ (ladderPot φ ρ aSeq β Nc n k) (gaugeMove γ) := by
  rw [ladderPot_eq_levelPot]
  exact levelPot_gauge hφ hs hρ aSeq Nc (fun _ γ' ↦ wilson_gauge hφ hρ β γ') (fun _ _ _ ↦ rfl) n k γ

variable [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G]

/-- **Every level of the ladder is smooth**, for smooth functions at every level. -/
theorem contDiff_levelPot (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ} (hT : ∀ k, ContDiff ℝ ∞ (Top k))
    (hR : ∀ k, ContDiff ℝ ∞ (R k)) :
    ∀ n k : ℕ, ContDiff ℝ ∞ (levelPot φ ρ aSeq Nc Top R n k)
  | 0, k => hT k
  | n + 1, k => (hR k).add
      (contDiff_stepFree ∅ hρ (aSeq k) φ (contDiff_levelPot φ hρ aSeq Nc hT hR n (k + 1)))

theorem contDiff_ladderPot (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) :
    ContDiff ℝ ∞ (ladderPot φ ρ aSeq β Nc n k) := by
  rw [ladderPot_eq_levelPot]
  exact contDiff_levelPot φ hρ aSeq Nc (fun _ ↦ contDiff_wilsonFieldPotential β φ)
    (fun _ ↦ contDiff_const) n k

omit [StarModule ℝ M] [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- A level `n + m` steps up from the finest one through the chain of the `m` steps next below
    it. -/
theorem levelPot_eq_chainFree (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ) (k m : ℕ) :
    ∀ n : ℕ, levelPot φ ρ aSeq Nc Top R (n + m) k =
      chainFree (fun j ↦ scaleBox4D j Nc) (fun _ ↦ ∅) aSeq φ ρ R k m
        (levelPot φ ρ aSeq Nc Top R n (k + m)) := by
  induction m with
  | zero => exact fun _ ↦ rfl
  | succ m ih =>
    intro n
    have h1 := ih (n + 1)
    rw [show n + (m + 1) = n + 1 + m by omega]
    exact h1

/-- **EVERY LEVEL OF THE LADDER AS ONE FREE ENERGY OVER THE `m` LEVELS BELOW IT**, at every matrix
    field: the free energy of the joint potential of the chain of the `m` steps, with the functions
    of the levels, the potential of the level `k + m` at the finest field and the links of the trees
    of the blocks at the unit at every level. -/
theorem levelPot_eq_paramFree [T2Space G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ} (hT : ∀ k, ContDiff ℝ ∞ (Top k))
    (hTi : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (Top k) (gaugeMove γ))
    (hR : ∀ k, ContDiff ℝ ∞ (R k))
    (hRi : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (R k) (gaugeMove γ))
    (k m n : ℕ) (V : Link4D (scaleBox4D k Nc) → M) :
    levelPot φ ρ aSeq Nc Top R (n + m) k V =
      paramFree (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦ probHaar G)
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) (treeFrozen fun j ↦ scaleBox4D j Nc) k m) ρ)
        (chainPotential (fun j ↦ scaleBox4D j Nc) aSeq φ ρ R k m
          (levelPot φ ρ aSeq Nc Top R n (k + m))) V := by
  have h1 := contDiff_levelPot φ hρ.cont aSeq Nc hT hR n (k + m)
  rw [← chainFree_eq_paramFree (fun j ↦ scaleBox4D j Nc) _ aSeq φ hρ.cont hR k m h1 V,
    chainFree_treeFrozen (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) aSeq hφ hs hρ hR hRi k m h1
      (levelPot_gauge hφ hs hρ.inv aSeq Nc hTi hRi n (k + m)), levelPot_eq_chainFree]

/-- The same for the ladder without functions at the levels. -/
theorem ladderPot_eq_paramFree [T2Space G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (k m n : ℕ)
    (V : Link4D (scaleBox4D k Nc) → M) :
    ladderPot φ ρ aSeq β Nc (n + m) k V =
      paramFree (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦ probHaar G)
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) (treeFrozen fun j ↦ scaleBox4D j Nc) k m) ρ)
        (chainPotential (fun j ↦ scaleBox4D j Nc) aSeq φ ρ (fun _ _ ↦ 0) k m
          (ladderPot φ ρ aSeq β Nc n (k + m))) V := by
  rw [ladderPot_eq_levelPot φ ρ aSeq β Nc (n + m) k, ladderPot_eq_levelPot φ ρ aSeq β Nc n (k + m)]
  exact levelPot_eq_paramFree hφ hs hρ aSeq Nc (fun _ ↦ contDiff_wilsonFieldPotential β φ)
    (fun _ γ ↦ wilson_gauge hφ hρ.inv β γ) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) k m n V

/-- **Every level of the ladder is a gauge function** in the sense of root 2688. -/
theorem gaugeFun_levelPot {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ}
    (hT : ∀ k, ContDiff ℝ ∞ (Top k))
    (hTi : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (Top k) (gaugeMove γ))
    (hR : ∀ k, ContDiff ℝ ∞ (R k))
    (hRi : ∀ (k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G), MoveInvariant ρ (R k) (gaugeMove γ))
    {S₀ : Set M} {T₀ : Submodule ℝ M} (hS : ∀ m, m ∈ S₀ ↔ ∃ g, ρ g = m)
    (hE : ∀ x ∈ T₀, ∃ g, ρ g = NormedSpace.exp x) (hbrk : ∀ x ∈ T₀, ∀ y ∈ T₀, brk x y ∈ T₀)
    (n k : ℕ) : GaugeFun (levelPot φ ρ aSeq Nc Top R n k) S₀ T₀ := by
  have _ : CompleteSpace M := FiniteDimensional.complete ℝ M
  exact gaugeFun_of_moves (contDiff_levelPot φ hρ.cont aSeq Nc hT hR n k)
    (levelPot_gauge hφ hs hρ.inv aSeq Nc hTi hRi n k) hS hE hbrk

theorem gaugeFun_ladderPot {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : UnitaryHom ρ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {S₀ : Set M} {T₀ : Submodule ℝ M} (hS : ∀ m, m ∈ S₀ ↔ ∃ g, ρ g = m)
    (hE : ∀ x ∈ T₀, ∃ g, ρ g = NormedSpace.exp x) (hbrk : ∀ x ∈ T₀, ∀ y ∈ T₀, brk x y ∈ T₀)
    (n k : ℕ) : GaugeFun (ladderPot φ ρ aSeq β Nc n k) S₀ T₀ := by
  rw [ladderPot_eq_levelPot]
  exact gaugeFun_levelPot hφ hs hρ aSeq Nc (fun _ ↦ contDiff_wilsonFieldPotential β φ)
    (fun _ γ ↦ wilson_gauge hφ hρ.inv β γ) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) hS hE hbrk
    n k

end Ladder

/-! ## Section 9. The stapled paths and their reflections as paths of links -/

section StapledPaths

variable {Nc Nf : Fin 4 → ℕ}

/-- The path of a conditional step: the link of the step, or no link. -/
def stepPath (y : Site4D Nf) (ν : Fin 4) (b : Bool) : LinkPath Nf :=
  bif b then [((y, ν), false)] else []

theorem runsFrom_stepPath (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    RunsFrom y (stepPath y ν b) (condStepSite y ν b) := by
  cases b with
  | false => exact rfl
  | true => exact ⟨rfl, rfl⟩

/-- The path inside a block to the offset `η`, the axes in the order `σ`. -/
def fwdPath (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : LinkPath Nf :=
  stepPath z (σ 0) (η (σ 0)) ++
    stepPath (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) ++
    stepPath (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) ++
    stepPath (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))) (σ 3) (η (σ 3))

theorem runsFrom_fwdPath (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    RunsFrom z (fwdPath z η σ) (z + fineOffset (Nf := Nf) η) := by
  rw [← condStepSite_four_eq_add_fineOffset z η σ]
  exact (((runsFrom_stepPath _ _ _).append (runsFrom_stepPath _ _ _)).append
    (runsFrom_stepPath _ _ _)).append (runsFrom_stepPath _ _ _)

/-- **THE STAPLED PATH** of the coarse link `ℓ` with the offset `t.1` and the order of the axes
    `t.2`: to the offset, two links along the axis of `ℓ`, and back. -/
def stapledPath (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : LinkPath Nf :=
  fwdPath (dblSite4D ℓ.1) t.1 t.2 ++
    [((blockSite4D ℓ.1 t.1, ℓ.2), false),
      ((shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2), false)] ++
    revPath (fwdPath (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2)

/-- **It runs from the doubled site to the doubled site of the other end.** -/
theorem runsFrom_stapledPath [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    RunsFrom (dblSite4D (Nf := Nf) ℓ.1) (stapledPath ℓ t)
      (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) := by
  have h1 : RunsFrom (dblSite4D (Nf := Nf) ℓ.1) (fwdPath (dblSite4D ℓ.1) t.1 t.2)
      (blockSite4D ℓ.1 t.1) := runsFrom_fwdPath _ _ _
  have h2 : RunsFrom (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
      (fwdPath (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2)
        (blockSite4D (shiftSite4D ℓ.1 ℓ.2) t.1) := runsFrom_fwdPath _ _ _
  refine (h1.append ?_).append h2.rev
  exact ⟨rfl, rfl, shiftSite4D_shiftSite4D_blockSite4D hNf ℓ.1 t.1 ℓ.2⟩

/-- **The word of the path is the word of root 2741.** -/
theorem stapledWord_eq {J M : Type*} [NormedRing M] [StarRing M] (j : Link4D Nf → J)
    (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    stapledWord (M := M) j ℓ t = pathLetters j (stapledPath ℓ t) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      stapledStep (M := M) j y ν b = pathLetters j (stepPath y ν b) := fun y ν b ↦ by
    cases b <;> rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledFwd (M := M) j z η σ = pathLetters j (fwdPath z η σ) := fun z η σ ↦ by
    unfold stapledFwd fwdPath
    rw [pathLetters_append, pathLetters_append, pathLetters_append, h1, h1, h1, h1]
  unfold stapledWord stapledPath
  rw [pathLetters_append, pathLetters_append, h2, h2, starWord_pathLetters]
  rfl

theorem length_stapledPath_le (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    (stapledPath (Nf := Nf) ℓ t).length ≤ 10 := by
  have h := length_stapledWord_le (M := ℝ) (id : Link4D Nf → Link4D Nf) ℓ t
  have h1 := congrArg List.length (stapledWord_eq (M := ℝ) (id : Link4D Nf → Link4D Nf) ℓ t)
  have h2 : (pathLetters (M := ℝ) (id : Link4D Nf → Link4D Nf) (stapledPath ℓ t)).length =
      (stapledPath (Nf := Nf) ℓ t).length := List.length_map _
  exact (h2.symm.trans h1.symm).le.trans h

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- Both ends of a link of the path inside a block lie in the block. -/
theorem fwdPath_block (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) {s : Link4D Nf × Bool}
    (hs : s ∈ fwdPath (dblSite4D (Nf := Nf) w) η σ) :
    fineBlock4D hNf s.1.1 = w ∧ fineBlock4D hNf (shiftSite4D s.1.1 s.1.2) = w := by
  obtain ⟨n0, n1, n2, n3⟩ := fineBlock4D_stepSites hNf w η σ
  have n4 : fineBlock4D hNf (condStepSite (condStepSite (condStepSite (condStepSite
      (dblSite4D (Nf := Nf) w) (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)))
        (σ 3) (η (σ 3))) = w := by
    rw [condStepSite_four_eq_add_fineOffset]
    exact fineBlock4D_blockSite4D hNf w η
  have k : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), fineBlock4D hNf y = w →
      fineBlock4D hNf (condStepSite y ν b) = w → s ∈ stepPath y ν b →
        fineBlock4D hNf s.1.1 = w ∧ fineBlock4D hNf (shiftSite4D s.1.1 s.1.2) = w :=
    fun y ν b h1 h2 h3 ↦ by
      cases b with
      | false => exact absurd h3 List.not_mem_nil
      | true =>
        have h4 : s = ((y, ν), false) := List.mem_singleton.mp h3
        rw [h4]
        exact ⟨h1, h2⟩
  unfold fwdPath at hs
  rcases List.mem_append.mp hs with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact k _ (σ 0) (η (σ 0)) n0 n1 h
      · exact k _ (σ 1) (η (σ 1)) n1 n2 h
    · exact k _ (σ 2) (η (σ 2)) n2 n3 h
  · exact k _ (σ 3) (η (σ 3)) n3 n4 h

/-- Both ends of a link of a stapled path lie in the two blocks of the coarse link. -/
theorem stapledPath_block (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} (ht : t ∈ stapledTerms ℓ.2)
    {s : Link4D Nf × Bool} (hs : s ∈ stapledPath ℓ t) {y : Site4D Nf}
    (hy : y = s.1.1 ∨ y = shiftSite4D s.1.1 s.1.2) :
    fineBlock4D hNf y = ℓ.1 ∨ fineBlock4D hNf y = shiftSite4D ℓ.1 ℓ.2 := by
  have hη : t.1 ℓ.2 = false := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2
  have c0 : fineBlock4D hNf (blockSite4D (Nf := Nf) ℓ.1 t.1) = ℓ.1 :=
    fineBlock4D_blockSite4D hNf ℓ.1 t.1
  have c1 : fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2) = ℓ.1 := by
    rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hη]
    exact fineBlock4D_blockSite4D hNf ℓ.1 _
  have c2 : fineBlock4D hNf (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2)
      ℓ.2) = shiftSite4D ℓ.1 ℓ.2 := by
    rw [shiftSite4D_shiftSite4D_blockSite4D hNf ℓ.1 t.1 ℓ.2]
    exact fineBlock4D_blockSite4D hNf _ _
  unfold stapledPath at hs
  rcases List.mem_append.mp hs with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨h1, h2⟩ := fwdPath_block hNf ℓ.1 t.1 t.2 h
      rcases hy with rfl | rfl
      · exact Or.inl h1
      · exact Or.inl h2
    · rcases List.mem_cons.mp h with h | h
      · rw [h] at hy
        rcases hy with rfl | rfl
        · exact Or.inl c0
        · exact Or.inl c1
      · rw [List.mem_singleton.mp h] at hy
        rcases hy with rfl | rfl
        · exact Or.inl c1
        · exact Or.inr c2
  · obtain ⟨s', h1, h2⟩ := mem_revPath h
    obtain ⟨h3, h4⟩ := fwdPath_block hNf (shiftSite4D ℓ.1 ℓ.2) t.1 t.2 h1
    rw [← h2] at hy
    rcases hy with rfl | rfl
    · exact Or.inr h3
    · exact Or.inr h4

/-- **The ends of the links of a stapled path are within three steps of both of its ends.** -/
theorem stapledPath_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} (ht : t ∈ stapledTerms ℓ.2)
    {s : Link4D Nf × Bool} (hs : s ∈ stapledPath ℓ t) {y : Site4D Nf}
    (hy : y = s.1.1 ∨ y = shiftSite4D s.1.1 s.1.2) :
    siteInfDist y (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 ∧
      siteInfDist y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) ≤ 3 := by
  have h1 : ∀ w : Site4D Nc, fineBlock4D hNf y = w →
      siteInfDist y (dblSite4D (Nf := Nf) w) ≤ 1 := fun w hw ↦ by
    have h := siteInfDist_le_two_mul_fineBlock4D_add_one hNf y (dblSite4D (Nf := Nf) w)
    rw [fineBlock4D_dblSite4D hNf, hw, siteInfDist_self] at h
    omega
  have h2 : siteInfDist (dblSite4D (Nf := Nf) ℓ.1)
      (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) ≤ 2 := by
    rw [← shiftSite4D_shiftSite4D_dblSite4D hNf ℓ.1 ℓ.2]
    have k1 := siteInfDist_shiftSite4D_le_one (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
    have k2 := siteInfDist_shiftSite4D_le_one (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ℓ.2
    have k3 := siteInfDist_triangle (dblSite4D (Nf := Nf) ℓ.1)
      (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)
        (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ℓ.2)
    omega
  rcases stapledPath_block hNf ℓ ht hs hy with h | h
  · have k1 := h1 _ h
    have k2 := siteInfDist_triangle y (dblSite4D (Nf := Nf) ℓ.1)
      (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
    omega
  · have k1 := h1 _ h
    have k2 := siteInfDist_triangle y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
      (dblSite4D (Nf := Nf) ℓ.1)
    rw [siteInfDist_symm (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))] at k2
    omega

/-- A fine link is run over at most `15360` times by the stapled paths of all the coarse links. -/
theorem sum_runsOver_stapledPath_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ∑ ℓ : Link4D Nc, ∑ t ∈ stapledTerms ℓ.2, runsOver e (stapledPath ℓ t) ≤ 15360 := by
  have h := sum_stapledCount_col_le (M := ℝ) hNf e
  have h1 : ∀ ℓ : Link4D Nc, stapledCount ℝ ℓ e =
      ((∑ t ∈ stapledTerms ℓ.2, runsOver e (stapledPath (Nf := Nf) ℓ t) : ℕ) : ℝ) := fun ℓ ↦ by
    unfold stapledCount
    push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (congrArg (letterCount e) (stapledWord_eq (M := ℝ) id ℓ t)).trans
      (letterCount_pathLetters e _)
  simp only [h1] at h
  exact_mod_cast h

end StapledPaths

section Reflected

variable {N : Fin 4 → ℕ}

theorem flipSite_backSite (f : Fin 4 → Bool) (x : Site4D N) (μ : Fin 4) :
    flipSite f (backSite x μ) =
      bif f μ then shiftSite4D (flipSite f x) μ else backSite (flipSite f x) μ := by
  have h := flipSite_shift f (backSite x μ) μ
  rw [shiftSite4D_backSite] at h
  cases hf : f μ with
  | false =>
    rw [hf] at h
    change flipSite f x = shiftSite4D (flipSite f (backSite x μ)) μ at h
    change flipSite f (backSite x μ) = backSite (flipSite f x) μ
    rw [h, backSite_shiftSite4D]
  | true =>
    rw [hf] at h
    change flipSite f x = backSite (flipSite f (backSite x μ)) μ at h
    change flipSite f (backSite x μ) = shiftSite4D (flipSite f x) μ
    rw [h, shiftSite4D_backSite]

theorem flipLink_flipLink (f : Fin 4 → Bool) (ℓ : Link4D N) : flipLink f (flipLink f ℓ) = ℓ := by
  obtain ⟨x, μ⟩ := ℓ
  change ((bif f μ then backSite (flipSite f (bif f μ then backSite (flipSite f x) μ
    else flipSite f x)) μ else flipSite f (bif f μ then backSite (flipSite f x) μ
      else flipSite f x), μ) : Link4D N) = (x, μ)
  cases hf : f μ with
  | false =>
    simp only [Bool.cond_false, flipSite_flipSite]
  | true =>
    simp only [Bool.cond_true, flipSite_backSite, hf, flipSite_flipSite, backSite_shiftSite4D]

/-- The reflection of the links as a permutation. -/
def flipLinkEquiv (f : Fin 4 → Bool) : Equiv.Perm (Link4D N) where
  toFun := flipLink f
  invFun := flipLink f
  left_inv := flipLink_flipLink f
  right_inv := flipLink_flipLink f

/-- The base of the reflected link is the reflection of one of the ends of the link. -/
theorem flipLink_fst (f : Fin 4 → Bool) (e : Link4D N) :
    (flipLink f e).1 = flipSite f (bif f e.2 then shiftSite4D e.1 e.2 else e.1) := by
  change (bif f e.2 then backSite (flipSite f e.1) e.2 else flipSite f e.1) = _
  cases hf : f e.2 with
  | false => rfl
  | true =>
    change backSite (flipSite f e.1) e.2 = flipSite f (shiftSite4D e.1 e.2)
    simp only [flipSite_shift, hf, Bool.cond_true]

/-- The other end of the reflected link. -/
theorem shift_flipLink (f : Fin 4 → Bool) (e : Link4D N) :
    shiftSite4D (flipLink f e).1 e.2 =
      flipSite f (bif f e.2 then e.1 else shiftSite4D e.1 e.2) := by
  change shiftSite4D (bif f e.2 then backSite (flipSite f e.1) e.2 else flipSite f e.1) e.2 = _
  cases hf : f e.2 with
  | false =>
    change shiftSite4D (flipSite f e.1) e.2 = flipSite f (shiftSite4D e.1 e.2)
    simp only [flipSite_shift, hf, Bool.cond_false]
  | true => exact shiftSite4D_backSite _ _

/-- **THE REFLECTED PATH**: every link is reflected, and run in the other sense where the axis of
    the link is one of those of the reflection. -/
def flipPath (f : Fin 4 → Bool) (p : LinkPath N) : LinkPath N :=
  p.map fun s ↦ (flipLink f s.1, s.2.xor (f s.1.2))

theorem RunsFrom.flip (f : Fin 4 → Bool) {x y : Site4D N} {p : LinkPath N}
    (hp : RunsFrom x p y) : RunsFrom (flipSite f x) (flipPath f p) (flipSite f y) := by
  induction p generalizing x with
  | nil =>
    have h : x = y := hp
    change flipSite f x = flipSite f y
    rw [h]
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    have a1 := flipLink_fst f e
    have a2 := shift_flipLink f e
    cases b with
    | false =>
      have h : e.1 = x ∧ RunsFrom (shiftSite4D e.1 e.2) p y := hp
      have h2 := ih h.2
      change RunsFrom (flipSite f x) ((flipLink f e, false.xor (f e.2)) :: flipPath f p)
        (flipSite f y)
      cases hf : f e.2 with
      | false =>
        rw [hf] at a1 a2
        change (flipLink f e).1 = flipSite f x ∧
          RunsFrom (shiftSite4D (flipLink f e).1 e.2) (flipPath f p) (flipSite f y)
        rw [a2, a1]
        exact ⟨congrArg (flipSite f) h.1, h2⟩
      | true =>
        rw [hf] at a1 a2
        change shiftSite4D (flipLink f e).1 e.2 = flipSite f x ∧
          RunsFrom (flipLink f e).1 (flipPath f p) (flipSite f y)
        rw [a2, a1]
        exact ⟨congrArg (flipSite f) h.1, h2⟩
    | true =>
      have h : shiftSite4D e.1 e.2 = x ∧ RunsFrom e.1 p y := hp
      have h2 := ih h.2
      change RunsFrom (flipSite f x) ((flipLink f e, true.xor (f e.2)) :: flipPath f p)
        (flipSite f y)
      cases hf : f e.2 with
      | false =>
        rw [hf] at a1 a2
        change shiftSite4D (flipLink f e).1 e.2 = flipSite f x ∧
          RunsFrom (flipLink f e).1 (flipPath f p) (flipSite f y)
        rw [a2, a1]
        exact ⟨congrArg (flipSite f) h.1, h2⟩
      | true =>
        rw [hf] at a1 a2
        change (flipLink f e).1 = flipSite f x ∧
          RunsFrom (shiftSite4D (flipLink f e).1 e.2) (flipPath f p) (flipSite f y)
        rw [a2, a1]
        exact ⟨congrArg (flipSite f) h.1, h2⟩

theorem runsOver_flipPath (f : Fin 4 → Bool) (e : Link4D N) (p : LinkPath N) :
    runsOver e (flipPath f p) = runsOver (flipLink f e) p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (if flipLink f s.1 = e then 1 else 0) + runsOver e (flipPath f p) =
      (if s.1 = flipLink f e then 1 else 0) + runsOver (flipLink f e) p
    have h : flipLink f s.1 = e ↔ s.1 = flipLink f e := by
      constructor
      · intro h
        rw [← h, flipLink_flipLink]
      · intro h
        rw [h, flipLink_flipLink]
    exact congrArg₂ (· + ·) (if_congr h rfl rfl) ih

/-- The distance of two sites does not change under a reflection. -/
theorem siteInfDist_flipSite (f : Fin 4 → Bool) (x y : Site4D N) :
    siteInfDist (flipSite f x) (flipSite f y) = siteInfDist x y := by
  unfold siteInfDist
  refine Finset.sup_congr rfl fun μ _ ↦ ?_
  change torusCoordDist (N μ) (bif f μ then -x μ else x μ) (bif f μ then -y μ else y μ) =
    torusCoordDist (N μ) (x μ) (y μ)
  cases f μ with
  | false => rfl
  | true =>
    change min (-x μ - -y μ).val (-y μ - -x μ).val = min (x μ - y μ).val (y μ - x μ).val
    rw [show -x μ - -y μ = y μ - x μ by ring, show -y μ - -x μ = x μ - y μ by ring, min_comm]

variable {M : Type*} [NormedRing M] [StarRing M]

/-- The value of a word of a path at the reflected field is the value of the word of the reflected
    path at the field. -/
theorem fieldWordVal_flipField (f : Fin 4 → Bool) (U : Link4D N → M) (p : LinkPath N) :
    fieldWordVal (flipField f U) (pathLetters id p) =
      fieldWordVal U (pathLetters id (flipPath f p)) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    obtain ⟨e, b⟩ := s
    have h1 : fieldLetterVal (flipField f U)
        ((bif b then FieldLetter.starLink (id e) else FieldLetter.link (id e)) :
          FieldLetter (Link4D N) M) =
        fieldLetterVal U (bif b.xor (f e.2) then FieldLetter.starLink (id (flipLink f e))
          else FieldLetter.link (id (flipLink f e))) := by
      cases b with
      | false =>
        change flipField f U e = _
        unfold flipField
        cases f e.2 <;> rfl
      | true =>
        change star (flipField f U e) = _
        unfold flipField
        cases f e.2 with
        | false => rfl
        | true => exact star_star _
    exact congrArg₂ (· * ·) h1 ih

end Reflected

/-! ## Section 10. The averages between the stapled one and its mean over the reflections -/

section Views

variable {Nc Nf : Fin 4 → ℕ}

/-- **THE STAPLED PATH OF A COARSE LINK SEEN IN THE BOX REFLECTED IN THE AXES WHERE `f` IS TRUE**,
    run from the doubled site of the base of the link. -/
def viewPath (f : Fin 4 → Bool) (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    LinkPath Nf :=
  bif f ℓ.2 then revPath (flipPath f (stapledPath (flipLink f ℓ) t))
    else flipPath f (stapledPath (flipLink f ℓ) t)

theorem length_viewPath_le (f : Fin 4 → Bool) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : (viewPath (Nf := Nf) f ℓ t).length ≤ 10 := by
  have h : (flipPath f (stapledPath (Nf := Nf) (flipLink f ℓ) t)).length ≤ 10 := by
    unfold flipPath
    rw [List.length_map]
    exact length_stapledPath_le _ _
  unfold viewPath
  cases f ℓ.2 with
  | false => exact h
  | true => exact (length_revPath _).le.trans h

/-- Every link of the view is the reflection of a link of the stapled path. -/
theorem mem_viewPath {f : Fin 4 → Bool} {ℓ : Link4D Nc}
    {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} {s : Link4D Nf × Bool} (hs : s ∈ viewPath f ℓ t) :
    ∃ s' ∈ stapledPath (Nf := Nf) (flipLink f ℓ) t, s.1 = flipLink f s'.1 := by
  have h : ∀ s : Link4D Nf × Bool, s ∈ flipPath f (stapledPath (Nf := Nf) (flipLink f ℓ) t) →
      ∃ s' ∈ stapledPath (Nf := Nf) (flipLink f ℓ) t, s.1 = flipLink f s'.1 := fun s hs ↦ by
    obtain ⟨s', h1, h2⟩ := List.mem_map.mp hs
    exact ⟨s', h1, by rw [← h2]⟩
  unfold viewPath at hs
  cases hf : f ℓ.2 with
  | false =>
    rw [hf] at hs
    exact h s hs
  | true =>
    rw [hf] at hs
    obtain ⟨s₁, h1, h2⟩ := mem_revPath hs
    rw [← h2]
    exact h s₁ h1

/-- How often the view runs over a fine link. -/
theorem runsOver_viewPath (f : Fin 4 → Bool) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) (e : Link4D Nf) :
    runsOver e (viewPath f ℓ t) = runsOver (flipLink f e) (stapledPath (flipLink f ℓ) t) := by
  unfold viewPath
  cases f ℓ.2 with
  | false => exact runsOver_flipPath f e _
  | true => exact (runsOver_revPath e _).trans (runsOver_flipPath f e _)

section Boxes

variable [∀ μ, NeZero (Nc μ)]

/-- **The view runs from the doubled site to the doubled site of the other end.** -/
theorem runsFrom_viewPath (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    RunsFrom (dblSite4D (Nf := Nf) ℓ.1) (viewPath f ℓ t) (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) := by
  have h := (runsFrom_stapledPath hNf (flipLink f ℓ) t).flip f
  have a1 := flipLink_fst f ℓ
  have a2 : shiftSite4D (flipLink f ℓ).1 (flipLink f ℓ).2 =
      flipSite f (bif f ℓ.2 then ℓ.1 else shiftSite4D ℓ.1 ℓ.2) := shift_flipLink f ℓ
  rw [a2, a1, ← dblSite4D_flipSite hNf, ← dblSite4D_flipSite hNf, flipSite_flipSite,
    flipSite_flipSite] at h
  unfold viewPath
  cases hf : f ℓ.2 with
  | false =>
    rw [hf] at h
    exact h
  | true =>
    rw [hf] at h
    exact h.rev

variable [∀ μ, NeZero (Nf μ)]

/-- **The bases of the links of a view are within three steps of the doubled site.** -/
theorem viewPath_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool) (ℓ : Link4D Nc)
    {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} (ht : t ∈ stapledTerms ℓ.2)
    {s : Link4D Nf × Bool} (hs : s ∈ viewPath f ℓ t) :
    siteInfDist s.1.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 := by
  obtain ⟨s', h1, h2⟩ := mem_viewPath hs
  have h3 : s.1.1 = flipSite f (bif f s'.1.2 then shiftSite4D s'.1.1 s'.1.2 else s'.1.1) := by
    rw [h2, flipLink_fst]
  have hy : (bif f s'.1.2 then shiftSite4D s'.1.1 s'.1.2 else s'.1.1) = s'.1.1 ∨
      (bif f s'.1.2 then shiftSite4D s'.1.1 s'.1.2 else s'.1.1) =
        shiftSite4D s'.1.1 s'.1.2 := by
    cases f s'.1.2 with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  obtain ⟨h4, h5⟩ := stapledPath_near hNf (flipLink f ℓ) (t := t) ht h1 hy
  have a1 := flipLink_fst f ℓ
  have a2 : shiftSite4D (flipLink f ℓ).1 (flipLink f ℓ).2 =
      flipSite f (bif f ℓ.2 then ℓ.1 else shiftSite4D ℓ.1 ℓ.2) := shift_flipLink f ℓ
  have h6 : siteInfDist s.1.1 (dblSite4D (Nf := Nf) ℓ.1) =
      siteInfDist (bif f s'.1.2 then shiftSite4D s'.1.1 s'.1.2 else s'.1.1)
        (dblSite4D (Nf := Nf) (flipSite f ℓ.1)) := by
    rw [h3, ← siteInfDist_flipSite f _ (dblSite4D (Nf := Nf) ℓ.1), flipSite_flipSite,
      dblSite4D_flipSite hNf]
  rw [h6]
  cases hf : f ℓ.2 with
  | false =>
    rw [hf] at a1
    rw [a1] at h4
    exact h4
  | true =>
    rw [hf] at a2
    rw [a2] at h5
    exact h5

/-- **A fine link is run over at most `245760` times by the views of all the coarse links.** -/
theorem sum_runsOver_viewPath_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ∑ ℓ : Link4D Nc, ∑ t ∈ (Finset.univ : Finset (Fin 4 → Bool)) ×ˢ stapledTerms ℓ.2,
      runsOver e (viewPath t.1 ℓ t.2) ≤ 245760 := by
  have h1 : ∀ f : Fin 4 → Bool, ∑ ℓ : Link4D Nc, ∑ t ∈ stapledTerms ℓ.2,
      runsOver e (viewPath f ℓ t) ≤ 15360 := fun f ↦ by
    have h2 : ∑ ℓ : Link4D Nc, ∑ t ∈ stapledTerms ℓ.2, runsOver e (viewPath f ℓ t) =
        ∑ ℓ : Link4D Nc, ∑ t ∈ stapledTerms ℓ.2, runsOver (flipLink f e) (stapledPath ℓ t) := by
      rw [← Equiv.sum_comp (flipLinkEquiv f) fun ℓ : Link4D Nc ↦ ∑ t ∈ stapledTerms ℓ.2,
        runsOver (flipLink f e) (stapledPath ℓ t)]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun t _ ↦
        runsOver_viewPath f ℓ t e
    rw [h2]
    exact sum_runsOver_stapledPath_le hNf _
  have h3 : ∑ ℓ : Link4D Nc, ∑ t ∈ (Finset.univ : Finset (Fin 4 → Bool)) ×ˢ stapledTerms ℓ.2,
      runsOver e (viewPath t.1 ℓ t.2) = ∑ f : Fin 4 → Bool, ∑ ℓ : Link4D Nc,
        ∑ t ∈ stapledTerms ℓ.2, runsOver e (viewPath f ℓ t) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_product _ _ _
  rw [h3]
  refine (Finset.sum_le_sum fun f _ ↦ h1 f).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

end Boxes

end Views

/-- **THE AVERAGE OF THE VIEWS WITH THE WEIGHT `w f` OF THE REFLECTION `f`**: the terms are the
    sixteen reflections times the 192 stapled paths. -/
@[reducible]
def viewAverage (w : (Fin 4 → Bool) → ℝ) (h0 : ∀ f, 0 ≤ w f) (h1 : ∑ f, w f = 1) :
    PathAverage where
  Term := (Fin 4 → Bool) × (Fin 4 → Bool) × Equiv.Perm (Fin 4)
  terms μ := Finset.univ ×ˢ stapledTerms μ
  weight t := w t.1 / 192
  path ℓ t := viewPath t.1 ℓ t.2
  weight_nonneg t := div_nonneg (h0 t.1) (by norm_num)
  weight_sum μ := by
    rw [Finset.sum_product]
    refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) h1
    change ∑ _t ∈ stapledTerms μ, w f / 192 = w f
    rw [Finset.sum_const, card_stapledTerms, nsmul_eq_mul]
    push_cast
    ring
  card_terms μ := by
    rw [Finset.card_product, card_stapledTerms, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
  length_path ℓ t := length_viewPath_le t.1 ℓ t.2
  runs hNf ℓ t _ := runsFrom_viewPath hNf t.1 ℓ t.2
  near hNf ℓ _ ht _ hs := viewPath_near hNf _ ℓ (Finset.mem_product.mp ht).2 hs
  reads hNf e := sum_runsOver_viewPath_le hNf e

/-- The weights of the reflections in the average with the share `t` of the stapled one: `1 - t` in
    equal parts for the sixteen reflections, and `t` more for the one that leaves every axis
    alone. -/
def shareWeight (t : ℝ) (f : Fin 4 → Bool) : ℝ :=
  (1 - t) / 16 + if f = fun _ ↦ false then t else 0

theorem shareWeight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : Fin 4 → Bool) :
    0 ≤ shareWeight t f := by
  have h1 : 0 ≤ (1 - t) / 16 := div_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
  have h2 : (0 : ℝ) ≤ if f = fun _ ↦ false then t else 0 := by
    split_ifs
    · exact ht.1
    · exact le_rfl
  exact add_nonneg h1 h2

theorem sum_shareWeight (t : ℝ) : ∑ f, shareWeight t f = 1 := by
  unfold shareWeight
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

/-- **THE AVERAGE WITH THE SHARE `t` OF THE STAPLED ONE AND THE SHARE `1 - t` OF ITS MEAN OVER THE
    SIXTEEN REFLECTIONS** as an average over weighted paths. -/
@[reducible]
def mixAverage (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : PathAverage :=
  viewAverage (shareWeight t) (shareWeight_nonneg ht) (sum_shareWeight t)

section Identified

variable {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [StarModule ℝ M]

/-- **The stapled average seen in the reflected box is the sum over the views.** -/
theorem flipMean_eq_sum_views (f : Fin 4 → Bool) (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) :
    flipMean f a U ℓ =
      (a / 192) • ∑ t ∈ stapledTerms ℓ.2, fieldWordVal U (pathLetters id (viewPath f ℓ t)) := by
  have h1 : stapledMean a (flipField f U) (flipLink f ℓ) = (a / 192) •
      ∑ t ∈ stapledTerms ℓ.2,
        fieldWordVal U (pathLetters id (flipPath f (stapledPath (flipLink f ℓ) t))) := by
    change (a / 192) • ∑ t ∈ stapledTerms ℓ.2,
      fieldWordVal (flipField f U) (stapledWord (fun e ↦ e) (flipLink f ℓ) t) = _
    refine congrArg ((a / 192) • ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [stapledWord_eq]
    exact fieldWordVal_flipField f U _
  change (bif f ℓ.2 then star (stapledMean a (flipField f U) (flipLink f ℓ))
    else stapledMean a (flipField f U) (flipLink f ℓ)) = _
  rw [h1]
  unfold viewPath
  cases f ℓ.2 with
  | false => rfl
  | true =>
    change star ((a / 192) • ∑ t ∈ stapledTerms ℓ.2,
        fieldWordVal U (pathLetters id (flipPath f (stapledPath (flipLink f ℓ) t)))) =
      (a / 192) • ∑ t ∈ stapledTerms ℓ.2,
        fieldWordVal U (pathLetters id (revPath (flipPath f (stapledPath (flipLink f ℓ) t))))
    rw [star_smul, star_trivial (a / 192), star_sum]
    refine congrArg ((a / 192) • ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← starWord_pathLetters, fieldWordVal_starWord]

/-- The average of the views is the sum of the reflected averages with the weights. -/
theorem pathMean_viewAverage (w : (Fin 4 → Bool) → ℝ) (h0 : ∀ f, 0 ≤ w f) (h1 : ∑ f, w f = 1)
    (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) :
    pathMean (P := viewAverage w h0 h1) a U ℓ = ∑ f, w f • flipMean f a U ℓ := by
  change ∑ t ∈ (Finset.univ : Finset (Fin 4 → Bool)) ×ˢ stapledTerms ℓ.2,
    (a * (w t.1 / 192)) • fieldWordVal U (pathLetters id (viewPath t.1 ℓ t.2)) = _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [flipMean_eq_sum_views, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show w f * (a / 192) = a * (w f / 192) by ring]

/-- **THE AVERAGES BETWEEN THE STAPLED ONE AND ITS MEAN OVER THE REFLECTIONS (ROOT 2799) ARE
    AVERAGES OVER WEIGHTED PATHS**, with the same numbers for every share. -/
theorem pathMean_mixAverage {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    pathMean (P := mixAverage t ht) (Nc := Nc) (Nf := Nf) (M := M) a = mixMean a t := by
  funext U ℓ
  rw [pathMean_viewAverage]
  change _ = (1 - t) • symMean a U ℓ + t • stapledMean a U ℓ
  have h1 : (stapledMean a U ℓ : M) = flipMean (fun _ ↦ false) a U ℓ := rfl
  unfold symMean shareWeight
  simp only [add_smul]
  rw [Finset.sum_add_distrib, Finset.smul_sum, h1]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ ↦ ?_) ?_
  · rw [smul_smul]
    congr 1
    ring
  · simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **EVERY LEVEL OF THE JOINED LADDERS OF ROOT 2799 IS A LEVEL OF A LADDER OF THE CLASS.** -/
theorem ladderPot_mixAverage {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) :
    ladderPot (P := mixAverage t ht) φ ρ aSeq β Nc n k = mixPot φ ρ aSeq β Nc t n k := by
  have h : (fun k ↦ pathMean (P := mixAverage t ht) (Nc := scaleBox4D k Nc)
      (Nf := scaleBox4D (k + 1) Nc) (M := M) (aSeq k)) = fun k ↦ mixMean (aSeq k) t :=
    funext fun k ↦ pathMean_mixAverage ht (aSeq k)
  exact congrArg (fun b ↦ climbPot (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ b
    (fun _ ↦ wilsonFieldPotential β φ) n k) h

end Identified

/-! ## Section 11. The kernel of an average over weighted paths has the laws of a link kernel, and
every level of its ladder is the weight of a step with that kernel -/

open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (LinkKernel LinkAction actNorm actFactor kerOf kerStepWeight)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)

section Kernel

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **The action of a coarse link under an average over weighted paths**: `a` times the weighted
    sum over its paths of `s (path⁻¹ v)`. -/
def pathAct (s : G → ℝ) (a : ℝ) (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) : ℝ :=
  ∑ t ∈ pathTerms ℓ.2, a * pathWeight t * s ((pathHol U (PathAverage.path ℓ t))⁻¹ * v)

/-- The blocks within two steps of the block of a coarse link. -/
def nearBlocks [∀ μ, NeZero (Nc μ)] (ℓ : Link4D Nc) : Finset (Site4D Nc) :=
  Finset.univ.filter fun x ↦ siteInfDist x ℓ.1 ≤ 2

/-- The fine links of the paths of a coarse link lie in the blocks within two steps of its
    block. -/
theorem block_mem_nearBlocks [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) {t : PathTerm} (ht : t ∈ pathTerms ℓ.2)
    {s : Link4D Nf × Bool} (hs : s ∈ PathAverage.path ℓ t) :
    fineBlock4D hNf s.1.1 ∈ nearBlocks ℓ := by
  have h1 := PathAverage.near hNf ℓ t ht s hs
  have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf s.1.1 (dblSite4D (Nf := Nf) ℓ.1)
  rw [fineBlock4D_dblSite4D hNf] at h2
  have h3 : siteInfDist (fineBlock4D hNf s.1.1) ℓ.1 ≤ 2 := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩

/-- **THE ACTION OF AN AVERAGE OVER WEIGHTED PATHS HAS THE LAWS OF A LINK ACTION** (root 2803), for
    every continuous function `s` of the group: at a coarse link it reads the blocks within two
    steps. -/
theorem linkAction_path [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [TopologicalSpace G]
    [IsTopologicalGroup G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) : LinkAction hNf (pathAct (Nc := Nc) (Nf := Nf) s a) nearBlocks where
  cont ℓ := by
    unfold pathAct
    exact continuous_finsetSum _ fun t _ ↦ continuous_const.mul
      (hs.comp (((continuous_pathHol (PathAverage.path ℓ t)).comp continuous_fst).inv.mul
        continuous_snd))
  gauge ℓ g hg U v := by
    have h1 : ∀ x : Site4D Nc, g (dblSite4D x) = 1 := fun x ↦ congrFun hg x
    unfold pathAct
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [pathHol_gauge g U (PathAverage.runs hNf ℓ t ht), h1, h1, inv_one, one_mul, mul_one]
  congr ℓ U U' hU v := by
    unfold pathAct
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have h1 : pathHol U (PathAverage.path ℓ t) = pathHol U' (PathAverage.path ℓ t) :=
      pathHol_congr fun s' hs' ↦ hU s'.1 (block_mem_nearBlocks hNf ℓ ht hs')
    rw [h1]

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [StarModule ℝ M]

/-- At the fields of the group the pairing of a coarse link with its average is the action. -/
theorem lpair_pathMean (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    lpair φ (pathMean a (fun e ↦ ρ (U e)) ℓ) (ρ v) = pathAct (fun g ↦ φ (ρ g)) a ℓ U v := by
  unfold lpair pathMean pathAct
  rw [star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : fieldWordVal (fun e ↦ ρ (U e)) (pathWord id ℓ t) =
      ρ (pathHol U (PathAverage.path ℓ t)) :=
    fieldWordVal_pathWord (j := id) (f := fun e ↦ ρ (U e)) hρ (fun _ ↦ rfl) ℓ t
  rw [h1, star_smul, star_trivial (a * pathWeight t), smul_mul_assoc, map_smul, smul_eq_mul, ← hρ,
    ← map_mul]

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The density of a coarse link at the fields of the group is the link factor of the action.** -/
theorem exp_linkLog_pathMean (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : M →L[ℝ] ℝ) {ρ : G →* M}
    (hρ : UnitaryHom ρ) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    Real.exp (linkLog φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ, ρ v)) =
      actFactor G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a) ℓ U v := by
  have hA := linkAction_path (Nc := Nc) (Nf := Nf) hNf (φ.continuous.comp hρ.cont) a
  have h1 : linkMass φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ) =
      actNorm G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a) ℓ U := by
    unfold linkMass actNorm
    simp only [lpair_pathMean φ hρ.inv]
  have h2 : 0 < actNorm G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a) ℓ U :=
    hA.actNorm_pos G ℓ U
  change Real.exp (lpair φ (pathMean a (fun e ↦ ρ (U e)) ℓ) (ρ v) -
    Real.log (linkMass φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ))) = _
  rw [lpair_pathMean φ hρ.inv, h1, Real.exp_sub, Real.exp_log h2]
  rfl

variable [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G]

/-- **THE WEIGHT OF A BLOCK STEP AT THE FIELDS OF THE GROUP IS THE WEIGHT OF THE STEP WITH THE LINK
    KERNEL OF THE ACTION** (root 2803), for every average of the class and every smooth fine
    potential. -/
theorem exp_neg_stepFree_group (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : M →L[ℝ] ℝ) {ρ : G →* M}
    (hρ : UnitaryHom ρ) (a : ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (V : Link4D Nc → G) :
    Real.exp (-stepFree ∅ a φ ρ F fun ℓ ↦ ρ (V ℓ)) =
      kerStepWeight G (actFactor G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a))
        (fun U ↦ Real.exp (-F fun e ↦ ρ (U e))) V := by
  rw [exp_neg_stepFree ∅ hρ.cont a φ hF]
  unfold kerStepWeight kerOf
  refine congrArg (fun f : (Link4D Nf → G) → ℝ ↦ ∫ U, f U ∂(linkHaar4D G Nf)) (funext fun U ↦ ?_)
  have h1 : ∀ ℓ : Link4D Nc, actFactor G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a) ℓ U
      (V ℓ) = Real.exp (linkLog φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ, ρ (V ℓ))) := fun ℓ ↦
    (exp_linkLog_pathMean hNf φ hρ a U ℓ (V ℓ)).symm
  have h2 : jointPotential (Nc := Nc) a φ ρ F (fun ℓ ↦ ρ (V ℓ), unitOn ∅ ρ U) =
      F (fun e ↦ ρ (U e)) - ∑ ℓ, linkLog φ ρ (pathMean a (fun e ↦ ρ (U e)) ℓ, ρ (V ℓ)) := by
    rw [jointPotential_eq_linkLog, unitOn_empty]
  simp only [h1]
  rw [h2, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  ring

end Kernel

section Weights

variable [P : PathAverage] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- **THE WEIGHT OF A LEVEL OF THE LADDER** on the fields of the group. -/
def ladderWeight (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) (U : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  Real.exp (-ladderPot φ ρ aSeq β Nc n k fun e ↦ ρ (U e))

theorem ladderWeight_pos (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) (U : Link4D (scaleBox4D k Nc) → G) :
    0 < ladderWeight φ ρ aSeq β Nc n k U := Real.exp_pos _

/-- **THE WEIGHT OF A LEVEL OF THE LADDER WITH A FUNCTION AT EVERY LEVEL** on the fields of the
    group. -/
def levelWeight (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ) (n k : ℕ)
    (U : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  Real.exp (-levelPot φ ρ aSeq Nc Top R n k fun e ↦ ρ (U e))

theorem levelWeight_pos (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ) (n k : ℕ)
    (U : Link4D (scaleBox4D k Nc) → G) : 0 < levelWeight φ ρ aSeq Nc Top R n k U :=
  Real.exp_pos _

variable [StarModule ℝ M]

/-- **The weight of a level does not change under the gauge changes of its box.** -/
theorem ladderWeight_gauge {φ : M →L[ℝ] ℝ} {ρ : G →* M} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) (g : Site4D (scaleBox4D k Nc) → G)
    (U : Link4D (scaleBox4D k Nc) → G) :
    ladderWeight φ ρ aSeq β Nc n k (gaugeTransform4D g U) = ladderWeight φ ρ aSeq β Nc n k U := by
  have h1 : ladderPot φ ρ aSeq β Nc n k (fun e ↦ ρ (gaugeTransform4D g U e)) =
      ladderPot φ ρ aSeq β Nc n k fun e ↦ ρ (U e) :=
    ladderPot_gauge hφ hs hρ aSeq β Nc n k g U
  unfold ladderWeight
  rw [h1]

variable [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G]

theorem continuous_ladderWeight (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : UnitaryHom ρ) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) :
    Continuous (ladderWeight φ ρ aSeq β Nc n k) :=
  Real.continuous_exp.comp ((contDiff_ladderPot φ hρ.cont aSeq β Nc n k).continuous.comp
    (continuous_pi fun e ↦ hρ.cont.comp (continuous_apply e))).neg

/-- **EVERY LEVEL OF THE LADDER IS THE STEP WITH THE LINK KERNEL OF ITS ACTION AT THE WEIGHT OF THE
    NEXT FINER LEVEL.** -/
theorem ladderWeight_succ (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : UnitaryHom ρ) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) (V : Link4D (scaleBox4D k Nc) → G) :
    ladderWeight φ ρ aSeq β Nc (n + 1) k V =
      kerStepWeight G (actFactor G (pathAct (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc)
        (fun g ↦ φ (ρ g)) (aSeq k))) (ladderWeight φ ρ aSeq β Nc n (k + 1)) V := by
  unfold ladderWeight
  rw [ladderPot_succ]
  exact exp_neg_stepFree_group (fun _ ↦ rfl) φ hρ (aSeq k)
    (contDiff_ladderPot φ hρ.cont aSeq β Nc n (k + 1)) V

/-- **EVERY LEVEL OF THE LADDER WITH A FUNCTION AT EVERY LEVEL IS THE STEP WITH THE LINK KERNEL OF
    ITS ACTION AT THE WEIGHT OF THE NEXT FINER LEVEL, TIMES THE WEIGHT OF ITS OWN FUNCTION.** -/
theorem levelWeight_succ (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : UnitaryHom ρ) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Top R : (k : ℕ) → (Link4D (scaleBox4D k Nc) → M) → ℝ} (hT : ∀ k, ContDiff ℝ ∞ (Top k))
    (hR : ∀ k, ContDiff ℝ ∞ (R k)) (n k : ℕ) (V : Link4D (scaleBox4D k Nc) → G) :
    levelWeight φ ρ aSeq Nc Top R (n + 1) k V =
      Real.exp (-R k fun ℓ ↦ ρ (V ℓ)) *
        kerStepWeight G (actFactor G (pathAct (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc)
          (fun g ↦ φ (ρ g)) (aSeq k))) (levelWeight φ ρ aSeq Nc Top R n (k + 1)) V := by
  unfold levelWeight
  rw [levelPot_succ, neg_add, Real.exp_add]
  exact congrArg (fun x : ℝ ↦ Real.exp (-R k fun ℓ ↦ ρ (V ℓ)) * x)
    (exp_neg_stepFree_group (fun _ ↦ rfl) φ hρ (aSeq k)
      (contDiff_levelPot φ hρ.cont aSeq Nc hT hR n (k + 1)) V)

omit [StarModule ℝ M] [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- **THE KERNEL OF EVERY STEP OF THE LADDER HAS THE LAWS OF A LINK KERNEL**, with the blocks within
    two steps: every statement of root 2803 holds for the ladders of every average of the class. -/
theorem linkKernel_ladder (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    LinkKernel hNf (actFactor G (pathAct (Nc := Nc) (Nf := Nf) (fun g ↦ φ (ρ g)) a)) nearBlocks :=
  (linkAction_path hNf (φ.continuous.comp hρ.cont) a).linkKernel G

end Weights

end

end Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
