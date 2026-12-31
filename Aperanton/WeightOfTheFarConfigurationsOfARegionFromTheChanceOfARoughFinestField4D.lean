/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
import Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
import Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
import Aperanton.StapledLinkKernelPathDeficitTwoSided4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
import Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
import Aperanton.LatticeStressSliceAndWard4D
import Aperanton.QuotientContinuumUniversality4D
import Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D

/-!
# The configurations of a region far from the lifts of its coarse field are the rough ones, up to
a small weight

Namespace
`Aperanton.WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D`.

## What it binds

`m` stapled block steps with the sharpnesses `a j` in `[a₀, A]` between a coarse field `V` and a
finest field that has the potential `F`, for the carrier of a compact connected simple group; the
links of the trees of the blocks and any further links are frozen at the unit (`chainFrozen`), and
the law is the one of the free links given `V` (`heldPot`, `heldMean`), the law of `regionFar` in
root 2879. `gd` is the distance of two values of the group in the norm of their matrices.
`PlaqsWithin L U s`: every plaquette of `U` is within `s` of the unit.

## What it proves

1. ONE STEP (`near_blockLift`, `plaqs_of_corner`). The lift of a coarse field is the unit inside
   the blocks and the coarse link between two blocks (`blockLift`); its stapled paths are the
   coarse links and its plaquettes are coarse plaquettes and units. A fine field with plaquettes
   within `s` of the unit and the unit on the trees is within `9 s + c` of the lift of every
   coarse field within `c` of its corner paths, and such a coarse field has plaquettes within `4 s
   + 4 c`.
2. THE KERNEL OF A COARSE LINK (`linkCost_near_lift`, `neg_peakLog_le`, `linkCost_of_mismatch`).
   Minus the logarithm of the density is at most `61 a c²` within `c` of the lift, never below `-
   peakLog a`, and at a fine field with plaquettes within `s` it is at least `a (c² / 4 - 64 s²) -
   peakLog a` when the coarse link is `c` away from the corner path.
3. A CHAIN OF STEPS (`near_or_cost`). If the plaquettes of the finest field are within `s` of the
   unit, then EITHER every link of every level is within `liftDist m · s` of the lifts of `V`, a
   bound that reads neither the box nor the number of the links, OR the kernels cost `192 a₀ s²`
   more than at the lifts, up to a multiple of `peakLog A` for each link that differs.
4. THE FAR CONFIGURATIONS (`far_le_rough_add`). Let `F` be at most `c + δ₀` at the finest fields
   with plaquettes within `s₀` and at least `c - δ` at the ones with plaquettes within `s`;
   nothing is asked at a field with a plaquette farther than `s` from the unit. For a coarse field
   with plaquettes within `sV`, `sV + 4 ρ ≤ s₀`, and `b ≥ liftDist m · s`:

       P(a free link of some level is farther than b from the lifts of V)
         ≤ P(a plaquette of the finest field is farther than s from the unit)
           + exp (n linkPrice + δ₀ + δ - 192 a₀ s²) ,

   `n` the number of the free links, `linkPrice` the spread of the kernels in the ball of the
   radius `ρ` and minus the logarithm of its measure.
5. THE THIRD ORDER OF THE NEXT LEVEL (`exists_third_step_of_rough`). In root 2879 the third
   order of a level comes back with half its constant if the configurations farther than `r₀ / 32`
   from the background have a small mean. Here that hypothesis is replaced by the chance of a
   rough finest field and the spread of `F` at clean fields, for the coarse fields within `ϱ r₀`
   of the unit, `ϱ` a number of the depth of the chain and of the interval of the sharpnesses.
6. BELOW WILSON'S LATTICE (`wilson_regionFar_le`). Wilson's potential of the coupling `β` has both
   bounds, with `δ₀ = 3 β n s₀²` and `δ = 0` (`cleanBounds_wilson`), and is larger by `β s² / 2`
   at a field with a plaquette farther than `s` (`gap_wilson`). So with Wilson's weight at the
   finest level the mean of the far configurations is at most half of the third power of `1 / κ ^
   (p + 4)`, with no hypothesis on a potential or on the chance of a rough field.

## The proof

The corner path of a coarse link is the holonomy of two fine links; with small plaquettes all
stapled paths are near it, and in the gauge of the trees every fine link is near the corner path
of its coarse link or near the unit. So a clean fine field is the lift of its corner field up to
`9 s`, and a coarse value away from the corner path is paid by the kernel. Down the chain the
plaquettes grow by the factor 132 in each step if no mismatch is paid, which gives the number
`liftDist`. The weights are compared with the weight of the configurations within `ρ` of the
lifts, whose potential is known from above by item 2 and whose measure is the power `n` of the
measure of a ball of the group.

## The row

Root 2879 takes the mean of the far configurations as a hypothesis (`regionFar`). This module
turns it into the chance of a rough plaquette of the finest field of the region given `V`, the
event that the recursion over the levels bounds at every outside.

## The constants at the values the hypotheses force

`liftDist 1 = 41`, `liftDist 2 = 5453`, `liftDist 12 = 8.8 · 10 ^ 24`: a number of the depth of
the chain alone. For SU(2) with `amax = 1`, `m = 12` and `p = 6`: `roughNumber = 2943 +
smallBallConst`, so the price of a mismatch is above the price of the free links from `κ amin s² ≥
(15.4 + smallBallConst / 192) (1 + log κ) ^ (A + 1)` on: `s` may be as small as a power of the
logarithm over the root of the sharpness. AGAINST THE QUANTITY IT IS USED WITH: root 2879 asks
the radius `r₀ / 32`, fixed before the sharpness. The coarse field has to be clean on a smaller
scale than the finest one: for Wilson's weight `3 β n s₀²` has to stay below `β s² / 4`, so `sV ≤
s / (4 √n)`, `n` at most a power of the logarithm of the sharpness.

## The controls

At the unit coarse field the lifts are the unit field and `sV = 0`. Nothing is asked of `F` at
rough fields, and there the first term of item 4 is needed: a potential that is very low at one
rough field puts its whole weight there; the forged claim leaves this term out. A coarse field
with one rough plaquette has no clean fine field without a mismatch above it, and item 3 gives the
price.

## The field it works towards

The step of the class of the levels, from the level `j + m` to the level `j`, once rough places
are rare: for the first clause of the statement on annulus orders (root 2371), the second
premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`gd`; `gd_nonneg`; `gd_self`; `gd_comm`; `gd_triangle`; `deficit_eq`; `deficit_one_eq`;
`PlaqsWithin`; `PlaqsWithin.mono`; `PlaqsWithin.deficit`; `PlaqsWithin.wilson`;
`PlaqsWithin.of_near`; `sqrt_two_mul_half`; `cornerField`; `blockLift`; `blockLift_tree`;
`blockLift_value`; `gd_blockLift_le`; `blockLift_path`; `plaqs_blockLift`;
`extendTreeOne_restrict`; `near_blockLift`; `plaqs_of_corner`; `linkCost`; `peakLog`;
`one_le_repDim`; `one_le_peakArg`; `peakLog_nonneg`; `peakLog_mono`; `log_peak`;
`stapledLinkKer_pos'`; `neg_peakLog_le`; `linkCost_le`; `stapledPathDeficit_le_of_paths`;
`linkCost_near_lift`; `linkCost_of_mismatch`; `linkCost_congr`; `card_readers_le`;
`sum_ge_of_agree`; `sum_ge_of_agree_add`; `diffs`; `mem_diffs`; `stepDiffs`; `card_stepDiffs_le`;
`linkCost_eq_of_notMem`; `stepCost`; `linkCost_lift_nonpos`; `stepCost_ge`;
`stepCost_ge_of_mismatch`; `stepCost_le_near`; `chainLift`; `chainCost`; `TreesOne`; `liftDist`;
`liftDist_nonneg`; `gd_last_le`; `card_diffs_last_le`; `card_diffs_succ`; `count_step`;
`chainCost_ge`; `near_or_cost`; `chainCost_le_near`; `plaqs_last_chainLift`;
`gd_chainLift_one_le`; `jointPotential_zero_group`; `lastField_chainPoint`; `chainKernel_group`;
`heldPot`; `heldMean`; `heldLast`; `cleanSet`; `heldPot_eq`; `bddMeas_heldPot`; `treesOne_held`;
`continuous_heldField`; `continuous_heldLast`; `measurableSet_cleanSet`; `heldMean_mono`;
`heldMean_nonneg`; `heldMean_union_le`; `CleanBounds`; `LiftSetting`; `linkPrice`;
`LiftSetting.card_le`; `LiftSetting.count_le`; `weight_le_of_potential_ge`; `cleanFar_le`;
`far_le_rough_add`; `rough_le_of_gap`; `lastLift_place`; `chainLift_place`; `chainLift_tree`;
`liftSetting_region`; `peakSize`; `roughNumber`; `peakLog_le_log`; `peakSize_nonneg`; `price_le`;
`exp_le_quarter`; `backDir_mono`; `two_mul_le`; `contDiff_slicePot`; `regionFar_le_rough_add`;
`exists_third_step_of_rough`; `wilsonLow`; `wilson_eq`; `gd_plaq_of_links`; `cleanBounds_wilson`;
`gap_wilson`; `card_diffs_heldLast_le`; `wilson_regionFar_le`.

## The domain of the statements

Every compact connected simple group with its carrier, every torus, every set of frozen links that
holds the trees, any depth of the chain, every smooth function `F` of the finest matrix field.
-/

namespace Aperanton.WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D

open MeasureTheory Finset Function
open scoped ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.KoteckyPreissSymanzikDress4D (cellPlaqFinset)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
  (faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq longTwoStepPlaq4D
    longTwoStepPlaq4D_frobNorm_le_four_fine)
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
  (coarseBlockBg coarseBlockBg_stapledPathHolonomy_eq
    extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le)
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D (coarseBlockBg_plaquetteHolonomy_eq)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D fineBlock4D_shiftSite4D_dblSite4D)
open Aperanton.StapledLinkKernelUniformSupBound4D (stapledLinkKer_le_poly_const)
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
  (exp_neg_mul_deficit_le_stapledLinkKer stapledLinkKer_le_of_misaligned stapledPathDeficit)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (stapledPathDeficit_corner_le)
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D (frobNorm_stapledPathHolonomy_sub_le)
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
  (frobNorm_inv_mul_sub_one frobNorm_plaquetteHolonomy4D_sub_le)
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
  (stapledLinkKer_congr_pair)
open Aperanton.QuotientContinuumUniversality4D (carrierRangeFaithfulCarrier)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (contDiff_wilsonFieldPotential shiftSite4D_injective' wilsonFieldPotential
    wilsonFieldPotential_group)
open Aperanton.LatticeStressSliceAndWard4D (card_linkStaplePlaquettes linkStaplePlaquettes)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_add potMean potMean_add)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (exp_neg_jointPotential jointPotential matrixHom unitaryHom_matrixHom)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainKernel chainPotential contDiff_chainPotential lastField)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
  (chainPoint lastGroup)
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (heldField heldField_of_mem heldField_of_notMem topCorner unitOn_eq_heldField)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (bddMeas_indicator bddMeas_potential indicator_one_mem measure_freeBall potMean_indicator_le
    potMean_le_of_le smallBallConst smallBallConst_nonneg smallBallLog smallBallLog_le)
open Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D
  (freeBall potMean_ballCompl_mono)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (chainCorner chainRow chainRow_pos siteInfDist_dbl_dbl_le)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
  (tailNum tailNum_nonneg treeSet)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (treeW)
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
  (BackDir backPoint exists_backDir norm_backPoint_sub_one_le)
open Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
  (AtDepth RegionStep StepBack exists_third_step regionFar regionFree)

noncomputable section
/-! ## Section 1. A fine field in the tree gauge of its blocks against the lift of a coarse field -/

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- The distance of two values of the group in the norm of their matrices. -/
def gd (g h : carrierRange L) : ℝ := frobNorm (g.1.1 - h.1.1)

theorem gd_nonneg (g h : carrierRange L) : 0 ≤ gd L g h := frobNorm_nonneg _

theorem gd_self (g : carrierRange L) : gd L g g = 0 := by
  unfold gd
  rw [sub_self, frobNorm_zero]

theorem gd_comm (g h : carrierRange L) : gd L g h = gd L h g := by
  unfold gd
  rw [← frobNorm_neg, neg_sub]

theorem gd_triangle (g h k : carrierRange L) : gd L g k ≤ gd L g h + gd L h k := by
  unfold gd
  rw [← sub_add_sub_cancel g.1.1 h.1.1 k.1.1]
  exact frobNorm_add_le _ _

/-- The deficit of `g⁻¹ h` is half the square of the distance. -/
theorem deficit_eq (g h : carrierRange L) :
    (L.repDim : ℝ) - charPlaq (carrierRange L) (carrierRangeRep L) (g⁻¹ * h) =
      1 / 2 * gd L h g ^ 2 := by
  have h1 := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq (carrierRangeFaithfulCarrier L)
    (g⁻¹ * h)
  have h2 : (carrierRangeFaithfulCarrier L).wilsonPlaq 1 = (L.repDim : ℝ) :=
    charPlaq_one_dim (carrierRangeFaithfulCarrier L).rep
  have h3 : frobNorm ((carrierRangeFaithfulCarrier L).rep.ρ (g⁻¹ * h) - 1) = gd L h g :=
    frobNorm_inv_mul_sub_one L g h
  rw [h2, h3] at h1
  exact h1

/-- The deficit of a value is half the square of its distance from the unit. -/
theorem deficit_one_eq (g : carrierRange L) :
    (L.repDim : ℝ) - charPlaq (carrierRange L) (carrierRangeRep L) g = 1 / 2 * gd L g 1 ^ 2 := by
  have h := deficit_eq L 1 g
  rwa [inv_one, one_mul] at h

/-- **(1) `PlaqsWithin`.** Every plaquette of the field is within `s` of the unit. -/
def PlaqsWithin {N : Fin 4 → ℕ} (U : Link4D N → carrierRange L) (s : ℝ) : Prop :=
  ∀ p : Plaquette4D N, gd L (plaquetteHolonomy4D U p) 1 ≤ s

variable {L}

theorem PlaqsWithin.mono {N : Fin 4 → ℕ} {U : Link4D N → carrierRange L} {s s' : ℝ}
    (h : PlaqsWithin L U s) (hs : s ≤ s') : PlaqsWithin L U s' := fun p ↦ (h p).trans hs

theorem PlaqsWithin.deficit {N : Fin 4 → ℕ} {U : Link4D N → carrierRange L} {s : ℝ}
    (h : PlaqsWithin L U s) (p : Plaquette4D N) :
    (L.repDim : ℝ) - charPlaq (carrierRange L) (carrierRangeRep L) (plaquetteHolonomy4D U p) ≤
      s ^ 2 / 2 := by
  rw [deficit_one_eq]
  have h1 := pow_le_pow_left₀ (gd_nonneg L _ _) (h p) 2
  linarith

theorem PlaqsWithin.wilson {N : Fin 4 → ℕ} {U : Link4D N → carrierRange L} {s : ℝ}
    (h : PlaqsWithin L U s) (p : Plaquette4D N) :
    (carrierRangeFaithfulCarrier L).wilsonPlaq 1 -
      (carrierRangeFaithfulCarrier L).wilsonPlaq (plaquetteHolonomy4D U p) ≤ s ^ 2 / 2 := by
  have h2 : (carrierRangeFaithfulCarrier L).wilsonPlaq 1 = (L.repDim : ℝ) :=
    charPlaq_one_dim (carrierRangeFaithfulCarrier L).rep
  rw [h2]
  exact h.deficit p

theorem PlaqsWithin.of_near {N : Fin 4 → ℕ} {U U' : Link4D N → carrierRange L} {s c : ℝ}
    (h : PlaqsWithin L U s) (hc : ∀ e, gd L (U' e) (U e) ≤ c) : PlaqsWithin L U' (s + 4 * c) :=
  fun p ↦ by
    have h1 := gd_triangle L (plaquetteHolonomy4D U' p) (plaquetteHolonomy4D U p) 1
    have h2 : gd L (plaquetteHolonomy4D U' p) (plaquetteHolonomy4D U p) ≤ 4 * c :=
      frobNorm_plaquetteHolonomy4D_sub_le L U' U hc p
    linarith [h p]

theorem sqrt_two_mul_half {s : ℝ} (hs : 0 ≤ s) : Real.sqrt (2 * (s ^ 2 / 2)) = s := by
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sqrt_sq hs]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **(1) `cornerField`.** The coarse field of the corner paths: at a coarse link the product of the
    two fine links on the line through the corners of its blocks. -/
def cornerField (U : Link4D Nf → carrierRange L) : Link4D Nc → carrierRange L :=
  fun ℓ ↦ longTwoStep U (dblSite4D ℓ.1) ℓ.2

/-- **(1) `blockLift`.** The lift of a coarse field: the unit at the links inside the blocks, the
    coarse link at the links between two blocks. -/
def blockLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → carrierRange L) :
    Link4D Nf → carrierRange L := extendTreeOne (coarseBlockBg hNf V)

omit [∀ μ, NeZero (Nf μ)] in
theorem blockLift_tree (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → carrierRange L)
    {e : Link4D Nf} (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    blockLift hNf V e = 1 := by
  unfold blockLift extendTreeOne
  exact dite_eq_right (not_not.2 he)

omit [∀ μ, NeZero (Nf μ)] in
/-- The lift at a fine link is the unit for every coarse field, or the value of the coarse field at
    the link of the block in the same direction. -/
theorem blockLift_value (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    (∀ V : Link4D Nc → carrierRange L, blockLift hNf V e = 1) ∨
      ∀ V : Link4D Nc → carrierRange L,
        blockLift hNf V e = V (((blockSiteEquiv hNf).symm e.1).1, e.2) := by
  by_cases h1 : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · exact Or.inl fun V ↦ blockLift_tree hNf V h1
  · have k : ∀ V : Link4D Nc → carrierRange L,
        blockLift hNf V e = coarseBlockBg hNf V ⟨e, h1⟩ := fun V ↦ dite_eq_left h1
    have k' : ∀ V : Link4D Nc → carrierRange L, coarseBlockBg hNf V ⟨e, h1⟩ =
        if ((blockSiteEquiv hNf).symm e.1).2 e.2 then
          V (((blockSiteEquiv hNf).symm e.1).1, e.2) else 1 := fun V ↦ rfl
    by_cases h2 : ((blockSiteEquiv hNf).symm e.1).2 e.2 = true
    · exact Or.inr fun V ↦ ((k V).trans (k' V)).trans (ite_eq_left h2)
    · exact Or.inl fun V ↦ ((k V).trans (k' V)).trans (ite_eq_right h2)

omit [∀ μ, NeZero (Nf μ)] in
/-- The lift does not raise the distance of two coarse fields. -/
theorem gd_blockLift_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {V V' : Link4D Nc → carrierRange L}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ ℓ, gd L (V ℓ) (V' ℓ) ≤ c) (e : Link4D Nf) :
    gd L (blockLift hNf V e) (blockLift hNf V' e) ≤ c := by
  rcases blockLift_value (L := L) hNf e with h1 | h1
  · rw [h1 V, h1 V', gd_self]
    exact hc
  · rw [h1 V, h1 V']
    exact h _

omit [∀ μ, NeZero (Nf μ)] in
/-- **(1) The lift has the paths of the coarse field**: every stapled path of a coarse link is the
    coarse link. -/
theorem blockLift_path (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → carrierRange L)
    (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (blockLift hNf V) ℓ η σ = V ℓ :=
  (coarseBlockBg_stapledPathHolonomy_eq hNf V ℓ).2 η hη σ

omit [∀ μ, NeZero (Nf μ)] in
/-- **(1) The plaquettes of the lift** are the ones of the coarse field and units. -/
theorem plaqs_blockLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {V : Link4D Nc → carrierRange L}
    {s : ℝ} (hs : 0 ≤ s) (h : PlaqsWithin L V s) : PlaqsWithin L (blockLift hNf V) s := fun p ↦ by
  obtain ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  obtain ⟨⟨x, η⟩, hy⟩ := (blockSiteEquiv hNf).surjective y
  have hy' : y = blockSite4D x η := hy.symm
  subst hy'
  have e : plaquetteHolonomy4D (blockLift hNf V) (blockSite4D x η, ⟨(μ, ν), hlt⟩) =
      if η μ && η ν then plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩) else 1 :=
    coarseBlockBg_plaquetteHolonomy_eq hNf V x η hlt
  rw [e]
  split_ifs
  · exact h _
  · rwa [gd_self]

omit [∀ μ, NeZero (Nf μ)] in
/-- A fine field with the unit at the links of the trees is the extension of its other links. -/
theorem extendTreeOne_restrict {U : Link4D Nf → carrierRange L}
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1) :
    extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦ U w.1) = U := by
  funext e
  unfold extendTreeOne
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_eq_right (not_not.2 he), htr e he]
  · rw [dite_eq_left he]

omit [∀ μ, NeZero (Nf μ)] in
/-- **(1) `near_blockLift`: A FINE FIELD WITH SMALL PLAQUETTES IN THE TREE GAUGE OF ITS BLOCKS IS
    NEAR THE LIFT OF EVERY COARSE FIELD NEAR ITS CORNER PATHS.** -/
theorem near_blockLift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {U : Link4D Nf → carrierRange L}
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1) {s c : ℝ} (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hU : PlaqsWithin L U s) {V : Link4D Nc → carrierRange L}
    (hV : ∀ ℓ, gd L (cornerField U ℓ) (V ℓ) ≤ c) (e : Link4D Nf) :
    gd L (U e) (blockLift hNf V e) ≤ 9 * s + c := by
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [htr e he, blockLift_tree hNf V he, gd_self]
    positivity
  · have h1 := extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le (carrierRangeFaithfulCarrier L)
      hNf (W := fun w : NonTreeLink4D Nc Nf ↦ U w.1) (δ_f := s ^ 2 / 2)
      (by rw [extendTreeOne_restrict htr]; exact hU.wilson) V ⟨e, he⟩
    dsimp only at h1
    rw [sqrt_two_mul_half hs, extendTreeOne_restrict htr] at h1
    have e1 : blockLift hNf V e = coarseBlockBg hNf V ⟨e, he⟩ := by
      unfold blockLift extendTreeOne
      exact dite_eq_left he
    have e2 : gd L (U e) (blockLift hNf V e) = frobNorm ((carrierRangeFaithfulCarrier L).rep.ρ
        ((coarseBlockBg hNf V ⟨e, he⟩)⁻¹ * U e) - 1) := by
      rw [e1]
      exact (frobNorm_inv_mul_sub_one L _ _).symm
    rw [e2]
    cases hp : ((blockSiteEquiv hNf).symm e.1).2 e.2
    · exact (h1.1 hp).trans (by linarith)
    · refine (h1.2 hp).trans (add_le_add le_rfl ?_)
      refine (le_of_eq (frobNorm_inv_mul_sub_one L _ _)).trans ?_
      have h2 := hV (((blockSiteEquiv hNf).symm e.1).1, e.2)
      rw [gd_comm] at h2
      exact h2

omit [∀ μ, NeZero (Nf μ)] in
/-- **(1) `plaqs_of_corner`: THE PLAQUETTES OF A COARSE FIELD NEAR THE CORNER PATHS** of a fine
    field with small plaquettes. -/
theorem plaqs_of_corner (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {U : Link4D Nf → carrierRange L}
    {s c : ℝ} (hs : 0 ≤ s) (hU : PlaqsWithin L U s) {V : Link4D Nc → carrierRange L}
    (hV : ∀ ℓ, gd L (cornerField U ℓ) (V ℓ) ≤ c) : PlaqsWithin L V (4 * s + 4 * c) := by
  have h1 : PlaqsWithin L (cornerField (Nc := Nc) U) (4 * s) := fun p ↦ by
    have h2 := longTwoStepPlaq4D_frobNorm_le_four_fine (carrierRangeFaithfulCarrier L) hNf
      hU.wilson p
    rw [sqrt_two_mul_half hs] at h2
    exact h2
  exact h1.of_near fun ℓ ↦ (gd_comm L _ _).trans_le (hV ℓ)

end Group

/-! ## Section 2. The potential of the kernel of a coarse link -/

section Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {Nc Nf : Fin 4 → ℕ}

/-- **(2) `linkCost`.** Minus the logarithm of the density of the coarse link `ℓ` at the value `v`
    above the fine field `U`. -/
def linkCost (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) : ℝ :=
  -Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v)

variable (L) in
/-- **(2) `peakLog`.** The logarithm of the largest value that the density of a coarse link has at
    the sharpness `a`, a number of the group times `1 + log (1 + a)`. -/
def peakLog (a : ℝ) : ℝ :=
  1 + ((L.repDim * (L.repDim * 2) : ℕ) : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a))

theorem one_le_repDim (L : IsCompactConnectedSimpleLieGroup G) : 1 ≤ L.repDim :=
  (by norm_num : 1 ≤ 2).trans L.hrepDim

theorem one_le_peakArg {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 4 * (L.repDim : ℝ) ^ 3 * (1 + a) := by
  have h1 : (1 : ℝ) ≤ L.repDim := by exact_mod_cast one_le_repDim L
  have h2 : (1 : ℝ) ≤ (L.repDim : ℝ) ^ 3 := one_le_pow₀ h1
  nlinarith

theorem peakLog_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ peakLog L a :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_peakArg ha)))

theorem peakLog_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : peakLog L a ≤ peakLog L b := by
  unfold peakLog
  have h1 : (0 : ℝ) < 4 * (L.repDim : ℝ) ^ 3 * (1 + a) := zero_lt_one.trans_le (one_le_peakArg ha)
  have h2 : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 3 := by positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log h1 ?_) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (by linarith) h2

theorem log_peak {a : ℝ} (ha : 0 ≤ a) :
    Real.log (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) =
      peakLog L a := by
  have h1 : (0 : ℝ) < 4 * (L.repDim : ℝ) ^ 3 * (1 + a) := zero_lt_one.trans_le (one_le_peakArg ha)
  rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos h1 _).ne', Real.log_exp, Real.log_pow]
  rfl

theorem stapledLinkKer_pos' {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) : 0 < stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v :=
  (Real.exp_pos _).trans_le (exp_neg_mul_deficit_le_stapledLinkKer (carrierRange L)
    (carrierRangeRep L) ha U ℓ v)

/-- **(2) The density has a largest value**, at every fine field. -/
theorem neg_peakLog_le {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) : -peakLog L a ≤ linkCost a U ℓ v := by
  have h1 := stapledLinkKer_le_poly_const (carrierRange L) (carrierRangeRep L) (one_le_repDim L) a
    U ℓ v
  rw [abs_of_nonneg ha] at h1
  have h2 := Real.log_le_log (stapledLinkKer_pos' ha U ℓ v) h1
  rw [log_peak ha] at h2
  exact neg_le_neg h2

/-- **(2) The potential from above**: the sharpness times the mean deficit of the paths. -/
theorem linkCost_le {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) : linkCost a U ℓ v ≤ a * stapledPathDeficit (carrierRangeRep L) U ℓ v := by
  have h1 := Real.log_le_log (Real.exp_pos _) (exp_neg_mul_deficit_le_stapledLinkKer
    (carrierRange L) (carrierRangeRep L) ha U ℓ v)
  rw [Real.log_exp] at h1
  have h2 := neg_le_neg h1
  rwa [neg_mul, neg_neg] at h2

/-- The mean deficit of the paths is at most a bound of the deficits of the paths. -/
theorem stapledPathDeficit_le_of_paths {U : Link4D Nf → carrierRange L} {ℓ : Link4D Nc}
    {v : carrierRange L} {c : ℝ} (h : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      gd L v (stapledPathHolonomy U ℓ η σ) ≤ c) :
    stapledPathDeficit (carrierRangeRep L) U ℓ v ≤ c ^ 2 / 2 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum : ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
      ((L.repDim : ℝ) - c ^ 2 / 2) ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq (carrierRange L) (carrierRangeRep L) ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
    sum_le_sum fun η hη ↦ sum_le_sum fun σ _ ↦ by
      have h1 := deficit_eq L (stapledPathHolonomy U ℓ η σ) v
      have h2 := pow_le_pow_left₀ (gd_nonneg L _ _) (h η hη σ) 2
      linarith
  have hR : ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ((L.repDim : ℝ) - c ^ 2 / 2) =
      192 * ((L.repDim : ℝ) - c ^ 2 / 2) := by
    simp only [sum_const, card_univ, hcard, card_faceOffsets4D ℓ.2, nsmul_eq_mul]
    push_cast
    ring
  rw [hR] at hsum
  unfold stapledPathDeficit
  linarith

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nf μ)] in
/-- **(2) `linkCost_near_lift`: THE POTENTIAL NEAR THE LIFT.** A fine field within `c` of the lift
    of a coarse field and a value within `c` of the coarse link. -/
theorem linkCost_near_lift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    {U : Link4D Nf → carrierRange L} {V : Link4D Nc → carrierRange L} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ e, gd L (U e) (blockLift hNf V e) ≤ c) (ℓ : Link4D Nc) {v : carrierRange L}
    (hv : gd L v (V ℓ) ≤ c) : linkCost a U ℓ v ≤ 61 * a * c ^ 2 := by
  have h1 : stapledPathDeficit (carrierRangeRep L) U ℓ v ≤ (11 * c) ^ 2 / 2 :=
    stapledPathDeficit_le_of_paths fun η hη σ ↦ by
      have h2 : gd L (stapledPathHolonomy U ℓ η σ) (stapledPathHolonomy (blockLift hNf V) ℓ η σ) ≤
          10 * c := frobNorm_stapledPathHolonomy_sub_le L U _ hc hU ℓ η σ
      rw [blockLift_path hNf V ℓ hη σ, gd_comm] at h2
      have h3 := gd_triangle L v (V ℓ) (stapledPathHolonomy U ℓ η σ)
      linarith
  have h2 := (linkCost_le ha U ℓ v).trans (mul_le_mul_of_nonneg_left h1 ha)
  have h3 : 0 ≤ a * c ^ 2 := mul_nonneg ha (sq_nonneg c)
  nlinarith

omit [∀ μ, NeZero (Nf μ)] in
/-- **(2) `linkCost_of_mismatch`: THE PRICE OF A MISMATCH** at a fine field with small
    plaquettes. -/
theorem linkCost_of_mismatch (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    {U : Link4D Nf → carrierRange L} {s c : ℝ} (hU : PlaqsWithin L U s) (hc : 0 ≤ c)
    (ℓ : Link4D Nc) {v : carrierRange L} (hv : c ≤ gd L (cornerField U ℓ) v) :
    a * (c ^ 2 / 4 - 64 * s ^ 2) - peakLog L a ≤ linkCost a U ℓ v := by
  have h1 := stapledLinkKer_le_of_misaligned (carrierRange L) (carrierRangeRep L)
    (one_le_repDim L) ha U ℓ v (cornerField U ℓ)
  have h2 := Real.log_le_log (stapledLinkKer_pos' ha U ℓ v) h1
  have h0 : (0 : ℝ) < 4 * (L.repDim : ℝ) ^ 3 * (1 + a) := zero_lt_one.trans_le (one_le_peakArg ha)
  rw [Real.log_mul (mul_pos (Real.exp_pos 1) (pow_pos h0 _)).ne' (Real.exp_pos _).ne', log_peak ha,
    Real.log_exp, deficit_eq] at h2
  have h3 : stapledPathDeficit (carrierRangeRep L) U ℓ (cornerField U ℓ) ≤ 64 * (s ^ 2 / 2) :=
    stapledPathDeficit_corner_le (carrierRangeRep L) hNf (by positivity) ℓ fun q _ ↦ hU.deficit q
  have h4 := pow_le_pow_left₀ hc hv 2
  rw [gd_comm] at h4
  have h5 : c ^ 2 / 4 - 64 * s ^ 2 ≤ 1 / 2 * gd L v (cornerField U ℓ) ^ 2 / 2 -
      2 * stapledPathDeficit (carrierRangeRep L) U ℓ (cornerField U ℓ) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 ha
  unfold linkCost
  have h7 : Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v) ≤ peakLog L a +
      -a * (1 / 2 * gd L v (cornerField U ℓ) ^ 2 / 2 -
        2 * stapledPathDeficit (carrierRangeRep L) U ℓ (cornerField U ℓ)) := h2
  linarith

/-- The fine links that the kernel of a coarse link reads lie in its two blocks. -/
theorem linkCost_congr (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    {U U' : Link4D Nf → carrierRange L} (ℓ : Link4D Nc)
    (h : ∀ e : Link4D Nf, (fineBlock4D hNf e.1 = ℓ.1 ∨
      fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) → U e = U' e) (v : carrierRange L) :
    linkCost a U ℓ v = linkCost a U' ℓ v := by
  unfold linkCost
  rw [(stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ h v).2.2]

/-- **(2) A fine link is read by eight coarse links or less.** -/
theorem card_readers_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    (univ.filter fun ℓ : Link4D Nc ↦ fineBlock4D hNf e.1 = ℓ.1 ∨
      fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2).card ≤ 8 := by
  have h1 : (univ.filter fun ℓ : Link4D Nc ↦ fineBlock4D hNf e.1 = ℓ.1).card ≤ 4 := by
    have h : (univ.filter fun ℓ : Link4D Nc ↦ fineBlock4D hNf e.1 = ℓ.1).card ≤
        (univ : Finset (Fin 4)).card :=
      card_le_card_of_injOn (fun ℓ ↦ ℓ.2) (fun _ _ ↦ mem_univ _) fun ℓ hℓ ℓ' hℓ' hh ↦
        Prod.ext ((mem_filter.1 hℓ).2.symm.trans (mem_filter.1 hℓ').2) hh
    rwa [card_univ, Fintype.card_fin] at h
  have h2 : (univ.filter fun ℓ : Link4D Nc ↦
      fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2).card ≤ 4 := by
    have h : (univ.filter fun ℓ : Link4D Nc ↦ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2).card ≤
        (univ : Finset (Fin 4)).card :=
      card_le_card_of_injOn (fun ℓ ↦ ℓ.2) (fun _ _ ↦ mem_univ _) fun ℓ hℓ ℓ' hℓ' hh ↦ by
        have k1 := (mem_filter.1 hℓ).2.symm.trans (mem_filter.1 hℓ').2
        have hh' : ℓ.2 = ℓ'.2 := hh
        rw [hh'] at k1
        exact Prod.ext (shiftSite4D_injective' ℓ'.2 k1) hh'
    rwa [card_univ, Fintype.card_fin] at h
  rw [filter_or]
  exact (card_union_le _ _).trans (by omega)

end Kernel

/-! ## Section 3. The potential of the kernel of one block step against its value at the lift -/

section Sums

variable {I : Type*} [Fintype I]

/-- Two sums whose terms agree off a set, from below. -/
theorem sum_ge_of_agree {f g : I → ℝ} (D : Finset I) (h : ∀ i, i ∉ D → f i = g i) {c : ℝ}
    (hc : ∀ i ∈ D, -c ≤ f i - g i) : ∑ i, g i - D.card * c ≤ ∑ i, f i := by
  classical
  have h1 : ∑ i, (f i - g i) = ∑ i ∈ D, (f i - g i) :=
    (sum_subset (subset_univ D) fun i _ hi ↦ by rw [h i hi, sub_self]).symm
  have h2 : ∑ _i ∈ D, (-c) ≤ ∑ i ∈ D, (f i - g i) := sum_le_sum hc
  rw [sum_const, nsmul_eq_mul] at h2
  rw [sum_sub_distrib] at h1
  linarith

/-- Two sums whose terms agree off a set, with one place where the first term is larger. -/
theorem sum_ge_of_agree_add {f g : I → ℝ} (D : Finset I) (h : ∀ i, i ∉ D → f i = g i) {c b : ℝ}
    (hc : ∀ i ∈ D, -c ≤ f i - g i) {j : I} (hj : j ∈ D) (hb : b - c ≤ f j - g j) :
    ∑ i, g i + b - D.card * c ≤ ∑ i, f i := by
  classical
  have h1 : ∑ i, (f i - g i) = ∑ i ∈ D, (f i - g i) :=
    (sum_subset (subset_univ D) fun i _ hi ↦ by rw [h i hi, sub_self]).symm
  have h2 : ∑ i ∈ D, ((if i = j then b else 0) - c) ≤ ∑ i ∈ D, (f i - g i) :=
    sum_le_sum fun i hi ↦ by
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij]
        exact hb
      · rw [ite_eq_right hij, zero_sub]
        exact hc i hi
  rw [sum_sub_distrib, sum_ite_eq' D j fun _ ↦ b, ite_eq_left hj, sum_const, nsmul_eq_mul] at h2
  rw [sum_sub_distrib] at h1
  linarith

end Sums

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

open Classical in
/-- **(3) `diffs`.** The links where two configurations differ. -/
def diffs {J : Type*} [Fintype J] (U U' : J → carrierRange L) : Finset J :=
  univ.filter fun j ↦ U j ≠ U' j

theorem mem_diffs {J : Type*} [Fintype J] {U U' : J → carrierRange L} {j : J} :
    j ∈ diffs U U' ↔ U j ≠ U' j := by
  classical
  unfold diffs
  exact ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨mem_univ j, h⟩⟩

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

open Classical in
/-- The coarse links whose kernels read a link where two fine fields differ, or whose values
    differ. -/
def stepDiffs (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U' : Link4D Nf → carrierRange L)
    (v v' : Link4D Nc → carrierRange L) : Finset (Link4D Nc) :=
  diffs v v' ∪ (diffs U U').biUnion fun e ↦ univ.filter fun ℓ : Link4D Nc ↦
    fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2

theorem card_stepDiffs_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U' : Link4D Nf → carrierRange L)
    (v v' : Link4D Nc → carrierRange L) :
    (stepDiffs hNf U U' v v').card ≤ (diffs v v').card + 8 * (diffs U U').card := by
  classical
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine (card_biUnion_le_card_mul _ _ 8 fun e _ ↦ ?_).trans (le_of_eq (Nat.mul_comm _ _))
  exact (le_of_eq (by congr)).trans (card_readers_le hNf e)

theorem linkCost_eq_of_notMem (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    {U U' : Link4D Nf → carrierRange L} {v v' : Link4D Nc → carrierRange L} {ℓ : Link4D Nc}
    (h : ℓ ∉ stepDiffs hNf U U' v v') : linkCost a U ℓ (v ℓ) = linkCost a U' ℓ (v' ℓ) := by
  classical
  unfold stepDiffs at h
  rw [mem_union, not_or] at h
  have h1 : v ℓ = v' ℓ := not_not.1 fun hn ↦ h.1 (mem_diffs.2 hn)
  rw [h1]
  refine linkCost_congr hNf a ℓ (fun e he ↦ ?_) (v' ℓ)
  by_contra hn
  exact h.2 (mem_biUnion.2 ⟨e, mem_diffs.2 hn, mem_filter.2 ⟨mem_univ ℓ, he⟩⟩)

/-- **(3) `stepCost`.** The potential of the kernels of one block step. -/
def stepCost (a : ℝ) (U : Link4D Nf → carrierRange L) (v : Link4D Nc → carrierRange L) : ℝ :=
  ∑ ℓ, linkCost a U ℓ (v ℓ)

omit [∀ μ, NeZero (Nf μ)] in
/-- The potential of a coarse link at the lift is not positive. -/
theorem linkCost_lift_nonpos (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    (V : Link4D Nc → carrierRange L) (ℓ : Link4D Nc) :
    linkCost a (blockLift hNf V) ℓ (V ℓ) ≤ 0 := by
  have h := linkCost_near_lift hNf ha (V := V) le_rfl (fun e ↦ (gd_self L _).le) ℓ (gd_self L _).le
  rwa [zero_pow two_ne_zero, mul_zero] at h

/-- **(3) `stepCost_ge`: THE POTENTIAL OF ONE STEP FROM BELOW**, at every fine field: it is lower
    than at the lift by the logarithm of the peak at the coarse links that read a difference. -/
theorem stepCost_ge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → carrierRange L) (v V : Link4D Nc → carrierRange L) :
    stepCost a (blockLift hNf V) V - ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) *
      peakLog L a ≤ stepCost a U v := by
  have h1 := sum_ge_of_agree (f := fun ℓ ↦ linkCost a U ℓ (v ℓ))
    (g := fun ℓ ↦ linkCost a (blockLift hNf V) ℓ (V ℓ)) (stepDiffs hNf U (blockLift hNf V) v V)
    (fun ℓ hℓ ↦ linkCost_eq_of_notMem hNf a hℓ) (c := peakLog L a) fun ℓ _ ↦ by
      have k1 := neg_peakLog_le ha U ℓ (v ℓ)
      have k2 := linkCost_lift_nonpos hNf ha V ℓ
      linarith
  have h2 : ((stepDiffs hNf U (blockLift hNf V) v V).card : ℝ) ≤
      ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) := by
    exact_mod_cast card_stepDiffs_le hNf U (blockLift hNf V) v V
  have h3 := mul_le_mul_of_nonneg_right h2 (peakLog_nonneg (L := L) ha)
  unfold stepCost
  linarith

/-- **(3) `stepCost_ge_of_mismatch`: ONE MISMATCH IS PAID.** The fine field has plaquettes within
    `s` of the unit, and one coarse value is farther than `32 s` from its corner path. -/
theorem stepCost_ge_of_mismatch (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    {U : Link4D Nf → carrierRange L} {s : ℝ} (hs : 0 ≤ s) (hU : PlaqsWithin L U s)
    {v : Link4D Nc → carrierRange L} (V : Link4D Nc → carrierRange L) {ℓ₀ : Link4D Nc}
    (hℓ : 32 * s < gd L (cornerField U ℓ₀) (v ℓ₀)) :
    stepCost a (blockLift hNf V) V + 192 * a * s ^ 2 -
      ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) * peakLog L a ≤
        stepCost a U v := by
  have hmem : ℓ₀ ∈ stepDiffs hNf U (blockLift hNf V) v V := by
    by_contra hn
    classical
    unfold stepDiffs at hn
    rw [mem_union, not_or] at hn
    have h1 : v ℓ₀ = V ℓ₀ := not_not.1 fun h ↦ hn.1 (mem_diffs.2 h)
    have h2 : ∀ e : Link4D Nf, (fineBlock4D hNf e.1 = ℓ₀.1 ∨
        fineBlock4D hNf e.1 = shiftSite4D ℓ₀.1 ℓ₀.2) → U e = blockLift hNf V e := fun e he ↦ by
      by_contra h
      exact hn.2 (mem_biUnion.2 ⟨e, mem_diffs.2 h, mem_filter.2 ⟨mem_univ ℓ₀, he⟩⟩)
    have h3 : cornerField U ℓ₀ = cornerField (Nc := Nc) (blockLift hNf V) ℓ₀ := by
      unfold cornerField longTwoStep
      rw [h2 _ (Or.inl (fineBlock4D_dblSite4D hNf ℓ₀.1)),
        h2 _ (Or.inl (fineBlock4D_shiftSite4D_dblSite4D hNf ℓ₀.1 ℓ₀.2))]
    have h4 : cornerField (Nc := Nc) (blockLift hNf V) ℓ₀ = V ℓ₀ :=
      (coarseBlockBg_stapledPathHolonomy_eq hNf V ℓ₀).1
    rw [h3, h4, h1, gd_self] at hℓ
    linarith
  have h1 := sum_ge_of_agree_add (f := fun ℓ ↦ linkCost a U ℓ (v ℓ))
    (g := fun ℓ ↦ linkCost a (blockLift hNf V) ℓ (V ℓ)) (stepDiffs hNf U (blockLift hNf V) v V)
    (fun ℓ hℓ ↦ linkCost_eq_of_notMem hNf a hℓ) (c := peakLog L a) (b := 192 * a * s ^ 2)
    (fun ℓ _ ↦ by
      have k1 := neg_peakLog_le ha U ℓ (v ℓ)
      have k2 := linkCost_lift_nonpos hNf ha V ℓ
      linarith) hmem (by
      have k1 := linkCost_of_mismatch hNf ha hU (by positivity) ℓ₀ hℓ.le
      have k2 := linkCost_lift_nonpos hNf ha V ℓ₀
      nlinarith)
  have h2 : ((stepDiffs hNf U (blockLift hNf V) v V).card : ℝ) ≤
      ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) := by
    exact_mod_cast card_stepDiffs_le hNf U (blockLift hNf V) v V
  have h3 := mul_le_mul_of_nonneg_right h2 (peakLog_nonneg (L := L) ha)
  unfold stepCost
  linarith

/-- **(3) `stepCost_le_near`: THE POTENTIAL OF ONE STEP NEAR THE LIFT**, from above. -/
theorem stepCost_le_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    {U : Link4D Nf → carrierRange L} {v V : Link4D Nc → carrierRange L} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ e, gd L (U e) (blockLift hNf V e) ≤ c) (hv : ∀ ℓ, gd L (v ℓ) (V ℓ) ≤ c) :
    stepCost a U v ≤ stepCost a (blockLift hNf V) V +
      ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) *
        (61 * a * c ^ 2 + peakLog L a) := by
  have h0 : 0 ≤ 61 * a * c ^ 2 + peakLog L a := add_nonneg (by positivity) (peakLog_nonneg ha)
  have h1 := sum_ge_of_agree (g := fun ℓ ↦ linkCost a U ℓ (v ℓ))
    (f := fun ℓ ↦ linkCost a (blockLift hNf V) ℓ (V ℓ)) (stepDiffs hNf U (blockLift hNf V) v V)
    (fun ℓ hℓ ↦ (linkCost_eq_of_notMem hNf a hℓ).symm) (c := 61 * a * c ^ 2 + peakLog L a)
    fun ℓ _ ↦ by
      have k1 := neg_peakLog_le ha (blockLift hNf V) ℓ (V ℓ)
      have k2 := linkCost_near_lift hNf ha hc hU ℓ (hv ℓ)
      linarith
  have h2 : ((stepDiffs hNf U (blockLift hNf V) v V).card : ℝ) ≤
      ((diffs v V).card + 8 * (diffs U (blockLift hNf V)).card : ℕ) := by
    exact_mod_cast card_stepDiffs_le hNf U (blockLift hNf V) v V
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  unfold stepCost
  linarith

end Step

/-! ## Section 4. A chain of block steps against the lifts of its coarse field -/

section Chain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- **(4) `chainLift`.** THE LIFTS OF A COARSE FIELD THROUGH A CHAIN OF BLOCK STEPS: at every finer
    level the lift of the field of the level before. -/
def chainLift (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) (V : Link4D (N k) → carrierRange L) :
    (m : ℕ) → ChainIdx N k m → carrierRange L
  | 0 => fun _ ↦ 1
  | m + 1 => fun i ↦ Sum.elim (chainLift hN k V m)
      (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m))) i

/-- **(4) `chainCost`.** The potential of all the kernels of a chain, a function of the group
    fields. -/
def chainCost (a : ℕ → ℝ) (k : ℕ) : (m : ℕ) → (Link4D (N k) → carrierRange L) →
    (ChainIdx N k m → carrierRange L) → ℝ
  | 0 => fun _ _ ↦ 0
  | m + 1 => fun V U ↦ chainCost a k m V (fun i ↦ U (Sum.inl i)) +
      stepCost (a (k + m)) (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (lastGroup L N k m V fun i ↦ U (Sum.inl i))

/-- The links of the trees of the blocks stand at the unit at every level of a chain. -/
def TreesOne (k : ℕ) : (m : ℕ) → (ChainIdx N k m → carrierRange L) → Prop
  | 0 => fun _ ↦ True
  | m + 1 => fun U ↦ TreesOne k m (fun i ↦ U (Sum.inl i)) ∧
      ∀ e ∈ treeLinkFinset (Nc := N (k + m)) (Nf := N (k + m + 1)), U (Sum.inr e) = 1

/-- **(4) `liftDist`.** The distance from the lifts of a chain of `m` steps whose finest plaquettes
    are within `s` of the unit and whose mismatches are not paid, in units of `s`. -/
def liftDist : ℕ → ℝ
  | 0 => 0
  | m + 1 => 132 * liftDist m + 41

theorem liftDist_nonneg : ∀ m, 0 ≤ liftDist m
  | 0 => le_rfl
  | m + 1 => add_nonneg (mul_nonneg (by norm_num) (liftDist_nonneg m)) (by norm_num)

omit [∀ k μ, NeZero (N k μ)] in
theorem gd_last_le {k m : ℕ} (V : Link4D (N k) → carrierRange L)
    {U U' : ChainIdx N k m → carrierRange L} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, gd L (U i) (U' i) ≤ c)
    (ℓ : Link4D (N (k + m))) :
    gd L (lastGroup L N k m V U ℓ) (lastGroup L N k m V U' ℓ) ≤ c := by
  cases m with
  | zero => exact (gd_self L (V ℓ)).trans_le hc
  | succ m => exact h (Sum.inr ℓ)

theorem card_diffs_last_le {k m : ℕ} (V : Link4D (N k) → carrierRange L)
    (U U' : ChainIdx N k m → carrierRange L) :
    (diffs (lastGroup L N k m V U) (lastGroup L N k m V U')).card ≤ (diffs U U').card := by
  cases m with
  | zero =>
    have h : diffs (lastGroup L N k 0 V U) (lastGroup L N k 0 V U') = ∅ :=
      eq_empty_of_forall_notMem fun ℓ hℓ ↦ mem_diffs.1 hℓ rfl
    rw [h, card_empty]
    exact Nat.zero_le _
  | succ m =>
    refine card_le_card_of_injOn (fun ℓ ↦ (Sum.inr ℓ : ChainIdx N k (m + 1))) (fun ℓ hℓ ↦ ?_)
      fun ℓ _ ℓ' _ h ↦ Sum.inr_injective h
    have h1 : ℓ ∈ diffs (lastGroup L N k (m + 1) V U) (lastGroup L N k (m + 1) V U') := hℓ
    have h2 := mem_diffs.1 h1
    have h3 : U (Sum.inr ℓ) ≠ U' (Sum.inr ℓ) := h2
    exact mem_coe.2 (mem_diffs.2 h3)

theorem card_diffs_succ {k m : ℕ} (U U' : ChainIdx N k (m + 1) → carrierRange L) :
    (diffs U U').card = (diffs (fun i ↦ U (Sum.inl i)) fun i ↦ U' (Sum.inl i)).card +
      (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e)) fun e ↦ U' (Sum.inr e)).card := by
  classical
  unfold diffs
  rw [card_filter, card_filter, card_filter]
  exact Fintype.sum_sum_type _

theorem count_step {n w d T p m : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hdn : d ≤ n) (hp : 0 ≤ p)
    (hpT : p ≤ T) (hm : 0 ≤ m) :
    (8 + m) * n * T + (d + 8 * w) * p ≤ (8 + (m + 1)) * (n + w) * T := by
  have h1 : (d + 8 * w) * p ≤ (n + 8 * w) * T :=
    mul_le_mul (by linarith) hpT hp (by linarith)
  have h2 : 0 ≤ (m + 1) * w * T :=
    mul_nonneg (mul_nonneg (by linarith) hw) (hp.trans hpT)
  linarith [(by ring : (8 + (m + 1)) * (n + w) * T - (8 + m) * n * T - (n + 8 * w) * T =
    (m + 1) * w * T)]

/-- **(4) `chainCost_ge`: THE POTENTIAL OF THE KERNELS FROM BELOW**, at every configuration: it is
    lower than at the lifts by a multiple of the number of the links that differ. -/
theorem chainCost_ge (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A) (k : ℕ) (V : Link4D (N k) → carrierRange L) :
    ∀ (m : ℕ) (U : ChainIdx N k m → carrierRange L),
      chainCost a k m V (chainLift hN k V m) -
        (8 + m) * (diffs U (chainLift hN k V m)).card * peakLog L A ≤ chainCost a k m V U := by
  have hT : 0 ≤ peakLog L A := peakLog_nonneg ((ha 0).trans (hA 0))
  intro m
  induction m with
  | zero =>
    intro U
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hT)
  | succ m ih =>
    intro U
    have h1 := ih fun i ↦ U (Sum.inl i)
    have h2 := stepCost_ge (hN (k + m)) (ha (k + m))
      (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
      (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (lastGroup L N k m V (chainLift hN k V m))
    have h3 := card_diffs_succ U (chainLift hN k V (m + 1))
    have h4 := card_diffs_last_le V (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)
    have h5 := count_step (m := m)
      (Nat.cast_nonneg (α := ℝ) (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card)
      (Nat.cast_nonneg _) (Nat.cast_le.2 h4) (peakLog_nonneg (L := L) (ha (k + m)))
      (peakLog_mono (ha (k + m)) (hA (k + m))) (Nat.cast_nonneg _)
    rw [h3]
    push_cast at h2 h5 ⊢
    change chainCost a k m V (chainLift hN k V m) + stepCost (a (k + m))
      (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))
        (lastGroup L N k m V (chainLift hN k V m)) -
      (8 + ((m : ℝ) + 1)) * ((diffs (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)).card +
        (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
          (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card) *
        peakLog L A ≤ chainCost a k m V (fun i ↦ U (Sum.inl i)) +
      stepCost (a (k + m)) (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (lastGroup L N k m V fun i ↦ U (Sum.inl i))
    linarith

/-- **(4) `near_or_cost`: A CONFIGURATION WITH SMALL FINEST PLAQUETTES IS NEAR THE LIFTS OR PAYS A
    MISMATCH.** The links of the trees stand at the unit, and the plaquettes of the finest field are
    within `s` of the unit. Then every link of every level is within `liftDist m · s` of the lifts
    of the coarse field, a bound that reads neither the box nor the number of the links, or the
    potential of the kernels is larger than at the lifts by `192 a₀ s²` up to a multiple of the
    number of the links that differ. -/
theorem near_or_cost (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {a : ℕ → ℝ} {a₀ A : ℝ} (h0 : 0 ≤ a₀)
    (ha : ∀ j, a₀ ≤ a j) (hA : ∀ j, a j ≤ A) (k : ℕ) (V : Link4D (N k) → carrierRange L) :
    ∀ (m : ℕ) (U : ChainIdx N k m → carrierRange L) {s : ℝ}, 0 ≤ s → TreesOne k m U →
      PlaqsWithin L (lastGroup L N k m V U) s →
        (∀ i, gd L (U i) (chainLift hN k V m i) ≤ liftDist m * s) ∨
          chainCost a k m V (chainLift hN k V m) + 192 * a₀ * s ^ 2 -
            (8 + m) * (diffs U (chainLift hN k V m)).card * peakLog L A ≤ chainCost a k m V U := by
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ h0.trans (ha j)
  intro m
  induction m with
  | zero => exact fun U s _ _ _ ↦ Or.inl fun i ↦ Empty.elim i
  | succ m ih =>
    intro U s hs ht hP
    obtain ⟨ht1, ht2⟩ := ht
    have hP' : PlaqsWithin L (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e)) s := hP
    have h3 := card_diffs_succ U (chainLift hN k V (m + 1))
    have h4 := card_diffs_last_le V (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)
    have h5 := count_step (m := m)
      (Nat.cast_nonneg (α := ℝ) (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card)
      (Nat.cast_nonneg _) (Nat.cast_le.2 h4) (peakLog_nonneg (L := L) (ha0 (k + m)))
      (peakLog_mono (ha0 (k + m)) (hA (k + m))) (Nat.cast_nonneg _)
    -- the statement of the second case in the numbers of the two parts
    have fin : chainCost a k m V (chainLift hN k V m) + 192 * a₀ * s ^ 2 -
        (8 + m) * (diffs (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)).card * peakLog L A +
        (stepCost (a (k + m)) (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))
          (lastGroup L N k m V (chainLift hN k V m)) -
        ((diffs (lastGroup L N k m V fun i ↦ U (Sum.inl i))
          (lastGroup L N k m V (chainLift hN k V m))).card +
          8 * (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
            (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card) *
              peakLog L (a (k + m))) ≤
        chainCost a k m V (fun i ↦ U (Sum.inl i)) +
          stepCost (a (k + m)) (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
            (lastGroup L N k m V fun i ↦ U (Sum.inl i)) →
        chainCost a k (m + 1) V (chainLift hN k V (m + 1)) + 192 * a₀ * s ^ 2 -
          (8 + (m + 1 : ℕ)) * (diffs U (chainLift hN k V (m + 1))).card * peakLog L A ≤
            chainCost a k (m + 1) V U := fun h ↦ by
      rw [h3]
      push_cast
      change chainCost a k m V (chainLift hN k V m) + stepCost (a (k + m))
        (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))
          (lastGroup L N k m V (chainLift hN k V m)) + 192 * a₀ * s ^ 2 -
        (8 + ((m : ℝ) + 1)) * ((diffs (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)).card +
          (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
            (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card) *
          peakLog L A ≤ chainCost a k m V (fun i ↦ U (Sum.inl i)) +
        stepCost (a (k + m)) (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
          (lastGroup L N k m V fun i ↦ U (Sum.inl i))
      linarith
    by_cases hm : ∀ ℓ, gd L (cornerField (Nc := N (k + m)) (fun e : Link4D (N (k + m + 1)) ↦
        U (Sum.inr e)) ℓ) (lastGroup L N k m V (fun i ↦ U (Sum.inl i)) ℓ) ≤ 32 * s
    · -- every mismatch is small: the field of the level before has small plaquettes
      have hP1 : PlaqsWithin L (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (132 * s) :=
        (plaqs_of_corner (hN (k + m)) hs hP' hm).mono (by linarith)
      rcases ih (fun i ↦ U (Sum.inl i)) (by positivity : 0 ≤ 132 * s) ht1 hP1 with h1 | h1
      · refine Or.inl fun i ↦ ?_
        have hd : 0 ≤ liftDist m * (132 * s) := mul_nonneg (liftDist_nonneg m) (by positivity)
        have hs1 : liftDist (m + 1) * s = liftDist m * (132 * s) + 41 * s := by
          change (132 * liftDist m + 41) * s = _
          ring
        rw [hs1]
        rcases i with i | e
        · exact (h1 i).trans (by linarith)
        · have k1 := near_blockLift (hN (k + m)) ht2 hs (by positivity : 0 ≤ 32 * s) hP' hm e
          have k2 := gd_blockLift_le (hN (k + m)) hd (gd_last_le V hd h1) e
          have k3 := gd_triangle L (U (Sum.inr e))
            (blockLift (hN (k + m)) (lastGroup L N k m V fun i ↦ U (Sum.inl i)) e)
            (chainLift hN k V (m + 1) (Sum.inr e))
          have k4 : gd L (blockLift (hN (k + m)) (lastGroup L N k m V fun i ↦ U (Sum.inl i)) e)
            (chainLift hN k V (m + 1) (Sum.inr e)) ≤ liftDist m * (132 * s) := k2
          linarith
      · refine Or.inr (fin ?_)
        have h2 := stepCost_ge (hN (k + m)) (ha0 (k + m))
          (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
          (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (lastGroup L N k m V (chainLift hN k V m))
        have h6 : 192 * a₀ * s ^ 2 ≤ 192 * a₀ * (132 * s) ^ 2 := by
          have q := mul_nonneg h0 (sq_nonneg s)
          nlinarith
        push_cast at h2
        linarith
    · obtain ⟨ℓ, hℓ⟩ := not_forall.1 hm
      refine Or.inr (fin ?_)
      have h1 := chainCost_ge hN ha0 hA k V m fun i ↦ U (Sum.inl i)
      have h2 := stepCost_ge_of_mismatch (hN (k + m)) (ha0 (k + m)) hs hP'
        (lastGroup L N k m V (chainLift hN k V m)) (not_le.1 hℓ)
      have h6 : 192 * a₀ * s ^ 2 ≤ 192 * a (k + m) * s ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [ha (k + m)]) (sq_nonneg s)
      push_cast at h2
      linarith

/-- **(4) `chainCost_le_near`: THE POTENTIAL OF THE KERNELS NEAR THE LIFTS**, from above. -/
theorem chainCost_le_near (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A) (k : ℕ) (V : Link4D (N k) → carrierRange L) {c : ℝ}
    (hc : 0 ≤ c) : ∀ (m : ℕ) (U : ChainIdx N k m → carrierRange L),
      (∀ i, gd L (U i) (chainLift hN k V m i) ≤ c) →
        chainCost a k m V U ≤ chainCost a k m V (chainLift hN k V m) +
          (8 + m) * (diffs U (chainLift hN k V m)).card * (61 * A * c ^ 2 + peakLog L A) := by
  have hA0 : 0 ≤ A := (ha 0).trans (hA 0)
  have hT : 0 ≤ 61 * A * c ^ 2 + peakLog L A := add_nonneg (by positivity) (peakLog_nonneg hA0)
  intro m
  induction m with
  | zero =>
    intro U _
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hT)
  | succ m ih =>
    intro U hU
    have hU1 : ∀ i, gd L (U (Sum.inl i)) (chainLift hN k V m i) ≤ c := fun i ↦ hU (Sum.inl i)
    have h1 := ih (fun i ↦ U (Sum.inl i)) hU1
    have h2 := stepCost_le_near (hN (k + m)) (ha (k + m)) hc
      (U := fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
      (V := lastGroup L N k m V (chainLift hN k V m)) (fun e ↦ hU (Sum.inr e))
      (gd_last_le V hc hU1)
    have h3 := card_diffs_succ U (chainLift hN k V (m + 1))
    have h4 := card_diffs_last_le V (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)
    have hp : 61 * a (k + m) * c ^ 2 + peakLog L (a (k + m)) ≤ 61 * A * c ^ 2 + peakLog L A :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith [hA (k + m)]) (sq_nonneg c))
        (peakLog_mono (ha (k + m)) (hA (k + m)))
    have hp0 : 0 ≤ 61 * a (k + m) * c ^ 2 + peakLog L (a (k + m)) :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha _)) (sq_nonneg c))
        (peakLog_nonneg (ha _))
    have h5 := count_step (m := m)
      (Nat.cast_nonneg (α := ℝ) (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card)
      (Nat.cast_nonneg _) (Nat.cast_le.2 h4) hp0 hp (Nat.cast_nonneg _)
    rw [h3]
    push_cast at h2 h5 ⊢
    change chainCost a k m V (fun i ↦ U (Sum.inl i)) +
      stepCost (a (k + m)) (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
        (lastGroup L N k m V fun i ↦ U (Sum.inl i)) ≤ chainCost a k m V (chainLift hN k V m) +
      stepCost (a (k + m)) (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))
        (lastGroup L N k m V (chainLift hN k V m)) +
      (8 + ((m : ℝ) + 1)) * ((diffs (fun i ↦ U (Sum.inl i)) (chainLift hN k V m)).card +
        (diffs (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e))
          (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)))).card) *
        (61 * A * c ^ 2 + peakLog L A)
    linarith

/-- **(4) The plaquettes of the finest lift** are the ones of the coarse field and units. -/
theorem plaqs_last_chainLift (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ)
    {V : Link4D (N k) → carrierRange L} {s : ℝ} (hs : 0 ≤ s) (h : PlaqsWithin L V s) :
    ∀ m, PlaqsWithin L (lastGroup L N k m V (chainLift hN k V m)) s := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih => exact plaqs_blockLift (hN (k + m)) hs ih

/-- The lifts of a coarse field near the unit are near the unit. -/
theorem gd_chainLift_one_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ)
    {V : Link4D (N k) → carrierRange L} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ℓ, gd L (V ℓ) 1 ≤ c) :
    ∀ (m : ℕ) (i : ChainIdx N k m), gd L (chainLift hN k V m i) 1 ≤ c := by
  have h1 : gd L (1 : carrierRange L) 1 ≤ c := (gd_self L 1).trans_le hc
  intro m
  induction m with
  | zero => exact fun i ↦ Empty.elim i
  | succ m ih =>
    have h2 : ∀ ℓ, gd L (lastGroup L N k m V (chainLift hN k V m) ℓ) 1 ≤ c := by
      cases m with
      | zero => exact h
      | succ m => exact fun ℓ ↦ ih (Sum.inr ℓ)
    rintro (i | e)
    · exact ih i
    · change gd L (blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)) e) 1 ≤ c
      rcases blockLift_value (L := L) (hN (k + m)) e with h3 | h3
      · rw [h3]
        exact h1
      · rw [h3]
        exact h2 _

end Chain

/-! ## Section 5. The joint potential of a chain at the fields of the group -/

section Held

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "Rt" => reTraceCLM L.repDim

/-- At the fields of the group the joint potential of a step with no fine potential is the potential
    of its kernels. -/
theorem jointPotential_zero_group {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {a : ℝ} (ha : 0 ≤ a) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L) :
    jointPotential a Rt (matrixHom L) (fun _ ↦ 0) (carrierMatField L V, carrierMatField L U) =
      stepCost a U V := by
  have h1 := exp_neg_jointPotential (unitaryHom_matrixHom L) a Rt (fun _ ↦ 0) V U
  have h2 : stapledBlockKer (carrierRange L) (matrixPlaq L) a U V =
      Real.exp (-stepCost a U V) := by
    unfold stapledBlockKer stepCost linkCost
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun ℓ _ ↦ ?_
    rw [neg_neg, Real.exp_log (stapledLinkKer_pos' ha U ℓ (V ℓ))]
  have h3 : Real.exp (-jointPotential a Rt (matrixHom L) (fun _ ↦ 0)
      (carrierMatField L V, carrierMatField L U)) = Real.exp (-stepCost a U V) := by
    refine Eq.trans h1 ?_
    rw [neg_zero, Real.exp_zero, mul_one]
    exact h2
  exact neg_injective (Real.exp_injective h3)

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

omit [∀ k μ, NeZero (N k μ)] in
theorem lastField_chainPoint (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) :
    lastField N k m (chainPoint L N k m V U) = carrierMatField L (lastGroup L N k m V U) := by
  cases m <;> rfl

/-- **(5) The kernels of a chain at the fields of the group.** -/
theorem chainKernel_group {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ)
    (V : Link4D (N k) → carrierRange L) : ∀ (m : ℕ) (U : ChainIdx N k m → carrierRange L),
      chainKernel N a Rt (matrixHom L) k m (chainPoint L N k m V U) = chainCost a k m V U := by
  intro m
  induction m with
  | zero => exact fun _ ↦ rfl
  | succ m ih =>
    intro U
    have h1 := ih fun i ↦ U (Sum.inl i)
    have h2 := jointPotential_zero_group L (Nc := N (k + m)) (Nf := N (k + m + 1)) (ha (k + m))
      (lastGroup L N k m V fun i ↦ U (Sum.inl i)) fun e ↦ U (Sum.inr e)
    rw [← lastField_chainPoint L N k m V fun i ↦ U (Sum.inl i)] at h2
    exact congrArg₂ (fun x y : ℝ ↦ x + y) h1 h2

/-- **(5) `heldPot`.** The potential of a chain above the coarse field `V` at a configuration, the
    frozen links at the unit. -/
def heldPot (a : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (N j))) (k m : ℕ)
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) : ℝ :=
  chainPotential N a Rt (matrixHom L) k m F
    (carrierMatField L V, unitOn (chainFrozen N S k m) (matrixHom L) U)

/-- **(5) `heldMean`.** The chance of a set of configurations under the law of the finer fields
    above the coarse field `V`, the frozen links at the unit. -/
def heldMean (a : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (N j))) (k m : ℕ)
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (V : Link4D (N k) → carrierRange L)
    (E : Set (ChainIdx N k m → carrierRange L)) : ℝ :=
  potMean (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
    (heldPot L N a S k m F V) (E.indicator fun _ ↦ (1 : ℝ))

/-- The finest field of a configuration, the frozen links at the unit. -/
def heldLast (S : (j : ℕ) → Finset (Link4D (N j))) (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) : Link4D (N (k + m)) → carrierRange L :=
  lastGroup L N k m V (heldField L (chainFrozen N S k m) U)

/-- **(5) `cleanSet`.** The configurations whose finest field has every plaquette within `s` of the
    unit. -/
def cleanSet (S : (j : ℕ) → Finset (Link4D (N j))) (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (s : ℝ) : Set (ChainIdx N k m → carrierRange L) :=
  {U | PlaqsWithin L (heldLast L N S k m V U) s}

variable {L N} {a : ℕ → ℝ} {S : (j : ℕ) → Finset (Link4D (N j))} {k m : ℕ}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {V : Link4D (N k) → carrierRange L}

/-- **(5) The potential of a chain at the fields of the group**: the potential of the kernels, and
    the potential of the finest level at the finest field. -/
theorem heldPot_eq (ha : ∀ j, 0 ≤ a j) (U : ChainIdx N k m → carrierRange L) :
    heldPot L N a S k m F V U = chainCost a k m V (heldField L (chainFrozen N S k m) U) +
      F (carrierMatField L (heldLast L N S k m V U)) := by
  unfold heldPot
  rw [unitOn_eq_heldField]
  exact congrArg₂ (fun x y : ℝ ↦ x + y)
    (chainKernel_group L N ha k V m (heldField L (chainFrozen N S k m) U))
    (congrArg F (lastField_chainPoint L N k m V (heldField L (chainFrozen N S k m) U)))

theorem bddMeas_heldPot (a : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (N j)))
    (hF : ContDiff ℝ ∞ F) (V : Link4D (N k) → carrierRange L) :
    BddMeas (heldPot L N a S k m F V) :=
  bddMeas_potential L (chainFrozen N S k m)
    (Q := fun z ↦ chainPotential N a (reTraceCLM L.repDim) (matrixHom L) k m F
      (carrierMatField L V, z))
    ((contDiff_chainPotential N a _ (unitaryHom_matrixHom L).cont k m hF).comp
      (contDiff_const.prodMk contDiff_id))

/-- The links of the trees among the frozen ones stand at the unit in every configuration. -/
theorem treesOne_held (hS : ∀ j, treeLinkFinset (Nc := N j) (Nf := N (j + 1)) ⊆ S (j + 1))
    (k : ℕ) : ∀ (m : ℕ) (U : ChainIdx N k m → carrierRange L),
      TreesOne k m (heldField L (chainFrozen N S k m) U) := by
  intro m
  induction m with
  | zero => exact fun _ ↦ trivial
  | succ m ih =>
    intro U
    have e1 : (fun i ↦ heldField L (chainFrozen N S k (m + 1)) U (Sum.inl i)) =
        heldField L (chainFrozen N S k m) fun i ↦ U (Sum.inl i) := by
      funext i
      by_cases hi : i ∈ chainFrozen N S k m
      · rw [heldField_of_mem L (fun i ↦ U (Sum.inl i)) hi]
        exact heldField_of_mem L U (inl_mem_disjSum.2 hi)
      · rw [heldField_of_notMem L (fun i ↦ U (Sum.inl i)) hi]
        exact heldField_of_notMem L U fun h ↦ hi (inl_mem_disjSum.1 h)
    refine ⟨?_, fun e he ↦ heldField_of_mem L U (inr_mem_disjSum.2 (hS (k + m) he))⟩
    rw [e1]
    exact ih fun i ↦ U (Sum.inl i)

theorem continuous_heldField {J : Type*} [DecidableEq J] (S₀ : Finset J) :
    Continuous (heldField L S₀) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ S₀
  · have e : (fun U : J → carrierRange L ↦ heldField L S₀ U j) = fun _ ↦ 1 :=
      funext fun U ↦ heldField_of_mem L U hj
    rw [e]
    exact continuous_const
  · have e : (fun U : J → carrierRange L ↦ heldField L S₀ U j) = fun U ↦ U j :=
      funext fun U ↦ heldField_of_notMem L U hj
    rw [e]
    exact continuous_apply j

omit [∀ k μ, NeZero (N k μ)] in
theorem continuous_heldLast (e : Link4D (N (k + m))) :
    Continuous fun U : ChainIdx N k m → carrierRange L ↦ heldLast L N S k m V U e := by
  unfold heldLast
  cases m with
  | zero => exact continuous_const
  | succ m => exact (continuous_apply (Sum.inr e)).comp (continuous_heldField _)

theorem measurableSet_cleanSet (s : ℝ) : MeasurableSet (cleanSet L N S k m V s) := by
  have h2 : ∀ p : Plaquette4D (N (k + m)), Continuous fun U : ChainIdx N k m → carrierRange L ↦
      gd L (plaquetteHolonomy4D (heldLast L N S k m V U) p) 1 := fun p ↦
    continuous_frobNorm.comp (((continuous_subtype_val.comp continuous_subtype_val).comp
      ((continuous_plaquetteHolonomy4D _ p).comp (continuous_pi fun e ↦
        continuous_heldLast e))).sub continuous_const)
  have e : cleanSet L N S k m V s = ⋂ p : Plaquette4D (N (k + m)),
      {U | gd L (plaquetteHolonomy4D (heldLast L N S k m V U) p) 1 ≤ s} := by
    ext U
    rw [Set.mem_iInter]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun p ↦ measurableSet_le (h2 p).measurable measurable_const

theorem heldMean_mono (hF : ContDiff ℝ ∞ F) {E E' : Set (ChainIdx N k m → carrierRange L)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (h : E ⊆ E') :
    heldMean L N a S k m F V E ≤ heldMean L N a S k m F V E' :=
  potMean_le_of_le (bddMeas_heldPot a S hF V) (bddMeas_indicator hE) (bddMeas_indicator hE')
    fun U ↦ Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) U

theorem heldMean_nonneg (hF : ContDiff ℝ ∞ F) {E : Set (ChainIdx N k m → carrierRange L)}
    (hE : MeasurableSet E) : 0 ≤ heldMean L N a S k m F V E := by
  have h := heldMean_mono (a := a) (S := S) (V := V) hF MeasurableSet.empty hE (Set.empty_subset E)
  refine le_trans (le_of_eq ?_) h
  unfold heldMean potMean
  simp only [Set.indicator_empty, mul_zero, integral_zero, zero_div]

theorem heldMean_union_le (hF : ContDiff ℝ ∞ F) {E E' : Set (ChainIdx N k m → carrierRange L)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') :
    heldMean L N a S k m F V (E ∪ E') ≤
      heldMean L N a S k m F V E + heldMean L N a S k m F V E' := by
  have hP := bddMeas_heldPot a S hF V
  have h1 := potMean_add (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) hP
    (bddMeas_indicator hE) (bddMeas_indicator hE')
  refine le_trans ?_ (le_of_eq h1)
  refine potMean_le_of_le hP (bddMeas_indicator (hE.union hE'))
    (bddMeas_add (bddMeas_indicator hE) (bddMeas_indicator hE')) fun U ↦ ?_
  have k1 := (indicator_one_mem E U).1
  have k2 := (indicator_one_mem E' U).1
  by_cases hU : U ∈ E
  · rw [Set.indicator_of_mem (Set.mem_union_left E' hU), Set.indicator_of_mem hU]
    linarith
  · by_cases hU' : U ∈ E'
    · rw [Set.indicator_of_mem (Set.mem_union_right E hU'), Set.indicator_of_mem hU']
      linarith
    · rw [Set.indicator_of_notMem fun h ↦ h.elim hU hU']
      linarith

end Held

/-! ## Section 6. The configurations far from the lifts are the ones with a rough finest field, up
    to a small weight -/

section Weight

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ

/-- **(6) `CleanBounds`: A POTENTIAL AT ITS CLEAN FIELDS**, on the fields of a set `Y`. At a field
    with all plaquettes within `s₀` of the unit it is at most `c + δ₀`, at a field with all
    plaquettes within `s` at least `c - δ`. Nothing is asked at a field with a plaquette farther
    than `s` from the unit. -/
structure CleanBounds {Nf : Fin 4 → ℕ} (F : (Link4D Nf → 𝓜) → ℝ)
    (Y : Set (Link4D Nf → carrierRange L)) (s₀ s c δ₀ δ : ℝ) : Prop where
  above : ∀ W ∈ Y, PlaqsWithin L W s₀ → F (carrierMatField L W) ≤ c + δ₀
  below : ∀ W ∈ Y, PlaqsWithin L W s → c - δ ≤ F (carrierMatField L W)

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **(6) `LiftSetting`.** The sharpnesses of the steps lie between `a₀` and `A`, the links of the
    trees of the blocks are among the frozen ones, and the lifts of the coarse field `V` stand at
    the unit on the frozen links. -/
structure LiftSetting (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (a : ℕ → ℝ) (a₀ A : ℝ)
    (S : (j : ℕ) → Finset (Link4D (N j))) (k m : ℕ) (V : Link4D (N k) → carrierRange L) :
    Prop where
  low_nonneg : 0 ≤ a₀
  low : ∀ j, a₀ ≤ a j
  high : ∀ j, a j ≤ A
  tree : ∀ j, treeLinkFinset (Nc := N j) (Nf := N (j + 1)) ⊆ S (j + 1)
  lift : ∀ i ∈ chainFrozen N S k m, chainLift hN k V m i = 1

/-- **(6) `linkPrice`.** What one free link costs in the comparison with the configurations within
    `ρ` of the lifts: the spread of the kernels and the measure of a ball of the group. -/
def linkPrice (A ρ : ℝ) (m : ℕ) : ℝ :=
  (8 + m) * (61 * A * ρ ^ 2 + 2 * peakLog L A) + smallBallLog L ρ

variable {L N} {hN : ∀ j μ, N (j + 1) μ = 2 * N j μ} {a : ℕ → ℝ} {a₀ A : ℝ}
  {S : (j : ℕ) → Finset (Link4D (N j))} {k m : ℕ}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {V : Link4D (N k) → carrierRange L}

/-- The free links where a configuration differs from the lifts are free links. -/
theorem LiftSetting.card_le (H : LiftSetting L N hN a a₀ A S k m V)
    (U : ChainIdx N k m → carrierRange L) :
    ((diffs (heldField L (chainFrozen N S k m) U) (chainLift hN k V m)).card : ℝ) ≤
      ((chainFrozen N S k m)ᶜ.card : ℝ) := by
  refine Nat.cast_le.2 (card_le_card fun i hi ↦ mem_compl.2 fun hS ↦ mem_diffs.1 hi ?_)
  rw [heldField_of_mem L U hS, H.lift i hS]

theorem LiftSetting.count_le (H : LiftSetting L N hN a a₀ A S k m V)
    (U : ChainIdx N k m → carrierRange L) {x : ℝ} (hx : 0 ≤ x) :
    (8 + (m : ℝ)) * (diffs (heldField L (chainFrozen N S k m) U) (chainLift hN k V m)).card * x ≤
      (8 + m) * ((chainFrozen N S k m)ᶜ.card : ℝ) * x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H.card_le U)
    (add_nonneg (by norm_num) (Nat.cast_nonneg m))) hx

/-- **(6) `weight_le_of_potential_ge`: A SET OF CONFIGURATIONS WITH A LARGE POTENTIAL HAS A SMALL
    WEIGHT**, by the comparison with the configurations within `ρ` of the lifts. -/
theorem weight_le_of_potential_ge (H : LiftSetting L N hN a a₀ A S k m V) (hF : ContDiff ℝ ∞ F)
    {s₀ sV ρ c δ₀ h : ℝ} (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hρ : 0 < ρ)
    (hs₀ : sV + 4 * ρ ≤ s₀) (habove : ∀ U, PlaqsWithin L (heldLast L N S k m V U) s₀ →
      F (carrierMatField L (heldLast L N S k m V U)) ≤ c + δ₀)
    {E : Set (ChainIdx N k m → carrierRange L)} (hE : MeasurableSet E)
    (hlow : ∀ U ∈ E, chainCost a k m V (chainLift hN k V m) + c + h ≤ heldPot L N a S k m F V U) :
    heldMean L N a S k m F V E ≤ Real.exp (((chainFrozen N S k m)ᶜ.card : ℝ) *
      ((8 + m) * (61 * A * ρ ^ 2 + peakLog L A) + smallBallLog L ρ) + δ₀ - h) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ H.low_nonneg.trans (H.low j)
  have hA0 : 0 ≤ A := (ha0 0).trans (H.high 0)
  have hx : 0 ≤ 61 * A * ρ ^ 2 + peakLog L A := add_nonneg (by positivity) (peakLog_nonneg hA0)
  obtain ⟨hB, hBm⟩ := measure_freeBall L (chainFrozen N S k m) (chainLift hN k V m) hρ
  have h2 : ∀ U ∈ {U : ChainIdx N k m → carrierRange L | ∀ j ∉ chainFrozen N S k m,
      frobNorm ((U j).1.1 - (chainLift hN k V m j).1.1) ≤ ρ}, heldPot L N a S k m F V U ≤
        chainCost a k m V (chainLift hN k V m) + c +
          ((8 + m) * ((chainFrozen N S k m)ᶜ.card : ℝ) * (61 * A * ρ ^ 2 + peakLog L A) + δ₀) :=
    fun U hU ↦ by
      have hn : ∀ i, gd L (heldField L (chainFrozen N S k m) U i) (chainLift hN k V m i) ≤ ρ :=
        fun i ↦ by
          by_cases hi : i ∈ chainFrozen N S k m
          · rw [heldField_of_mem L U hi, H.lift i hi, gd_self]
            exact hρ.le
          · rw [heldField_of_notMem L U hi]
            exact hU i hi
      have k1 := chainCost_le_near hN ha0 H.high k V hρ.le m _ hn
      have k2 := H.count_le U hx
      have k3 : PlaqsWithin L (heldLast L N S k m V U) s₀ :=
        ((plaqs_last_chainLift hN k hsV hV m).of_near (gd_last_le V hρ.le hn)).mono hs₀
      have k4 := habove U k3
      rw [heldPot_eq ha0]
      linarith
  have hq : 0 < (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)).real
      {U : ChainIdx N k m → carrierRange L | ∀ j ∉ chainFrozen N S k m,
        frobNorm ((U j).1.1 - (chainLift hN k V m j).1.1) ≤ ρ} := by
    rw [hBm]
    exact Real.exp_pos _
  have h3 := potMean_indicator_le (bddMeas_heldPot a S hF V) hE hB hlow h2 hq
  refine h3.trans (le_of_eq ?_)
  rw [hBm, ← Real.exp_sub]
  congr 1
  ring

/-- **(6) `cleanFar_le`: A CLEAN CONFIGURATION FAR FROM THE LIFTS PAYS A MISMATCH.** The chance that
    the finest field has all plaquettes within `s` of the unit while a free link is farther than `b`
    from the lifts of the coarse field, `b` at least `liftDist m · s`. -/
theorem cleanFar_le (H : LiftSetting L N hN a a₀ A S k m V) (hF : ContDiff ℝ ∞ F)
    {s₀ s sV ρ b c δ₀ δ : ℝ}
    (hc : CleanBounds L F (Set.range (heldLast L N S k m V)) s₀ s c δ₀ δ) (hs : 0 ≤ s)
    (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hρ : 0 < ρ) (hs₀ : sV + 4 * ρ ≤ s₀) (hb : 0 < b)
    (hsb : liftDist m * s ≤ b) :
    heldMean L N a S k m F V
        (cleanSet L N S k m V s ∩ (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ) ≤
      Real.exp (((chainFrozen N S k m)ᶜ.card : ℝ) * linkPrice L A ρ m + δ₀ + δ -
        192 * a₀ * s ^ 2) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ H.low_nonneg.trans (H.low j)
  have hA0 : 0 ≤ A := (ha0 0).trans (H.high 0)
  have hT : 0 ≤ peakLog L A := peakLog_nonneg hA0
  have hE : MeasurableSet (cleanSet L N S k m V s ∩
      (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ) :=
    (measurableSet_cleanSet s).inter (measure_freeBall L _ _ hb).1.compl
  have h1 := weight_le_of_potential_ge H hF hsV hV hρ hs₀ (c := c) (δ₀ := δ₀)
    (h := 192 * a₀ * s ^ 2 - (8 + m) * ((chainFrozen N S k m)ᶜ.card : ℝ) * peakLog L A - δ)
    (fun U hU ↦ hc.above _ ⟨U, rfl⟩ hU) hE fun U hU ↦ by
      have k1 := hc.below _ ⟨U, rfl⟩ hU.1
      have k2 := H.count_le U hT
      rcases near_or_cost hN H.low_nonneg H.low H.high k V m _ hs (treesOne_held H.tree k m U)
        hU.1 with h | h
      · refine absurd (fun j hj ↦ ?_) hU.2
        have k3 := h j
        rw [heldField_of_notMem L U hj] at k3
        exact k3.trans hsb
      · rw [heldPot_eq ha0]
        linarith
  refine h1.trans (le_of_eq ?_)
  unfold linkPrice
  congr 1
  ring

/-- **(6) `far_le_rough_add`: THE CONFIGURATIONS FAR FROM THE LIFTS ARE THE ONES WITH A ROUGH FINEST
    FIELD, UP TO A SMALL WEIGHT.** `V` is any coarse field with its plaquettes within `sV` of the
    unit whose lifts stand at the unit on the frozen links. The chance that a free link of any level
    is farther than `b` from the lifts of `V` is at most the chance that a plaquette of the finest
    field is farther than `s` from the unit, and `exp (n linkPrice + δ₀ + δ - 192 a₀ s²)`, `n` the
    number of the free links. -/
theorem far_le_rough_add (H : LiftSetting L N hN a a₀ A S k m V) (hF : ContDiff ℝ ∞ F)
    {s₀ s sV ρ b c δ₀ δ : ℝ}
    (hc : CleanBounds L F (Set.range (heldLast L N S k m V)) s₀ s c δ₀ δ) (hs : 0 ≤ s)
    (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hρ : 0 < ρ) (hs₀ : sV + 4 * ρ ≤ s₀) (hb : 0 < b)
    (hsb : liftDist m * s ≤ b) :
    heldMean L N a S k m F V (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ ≤
      heldMean L N a S k m F V (cleanSet L N S k m V s)ᶜ +
        Real.exp (((chainFrozen N S k m)ᶜ.card : ℝ) * linkPrice L A ρ m + δ₀ + δ -
          192 * a₀ * s ^ 2) := by
  have hC := measurableSet_cleanSet (L := L) (N := N) (S := S) (k := k) (m := m) (V := V) s
  have hB : MeasurableSet (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ :=
    (measure_freeBall L _ _ hb).1.compl
  have h1 : (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ ⊆
      (cleanSet L N S k m V s)ᶜ ∪ (cleanSet L N S k m V s ∩
        (freeBall L (chainFrozen N S k m) (chainLift hN k V m) b)ᶜ) := fun U hU ↦ by
    by_cases h : U ∈ cleanSet L N S k m V s
    · exact Or.inr ⟨h, hU⟩
    · exact Or.inl h
  exact ((heldMean_mono hF hB (hC.compl.union (hC.inter hB)) h1).trans
    (heldMean_union_le hF hC.compl (hC.inter hB))).trans
      (add_le_add le_rfl (cleanFar_le H hF hc hs hsV hV hρ hs₀ hb hsb))

/-- **(6) `rough_le_of_gap`: THE CHANCE OF A ROUGH FINEST FIELD FROM A GAP OF THE POTENTIAL.** If
    the potential of the finest level is at least `c + Γ` at every field with a plaquette farther
    than `s` from the unit, such a field has at most the chance `exp (n linkPrice + δ₀ - Γ)`. -/
theorem rough_le_of_gap (H : LiftSetting L N hN a a₀ A S k m V) (hF : ContDiff ℝ ∞ F)
    {s₀ s sV ρ c δ₀ Γ : ℝ} (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hρ : 0 < ρ)
    (hs₀ : sV + 4 * ρ ≤ s₀) (habove : ∀ U, PlaqsWithin L (heldLast L N S k m V U) s₀ →
      F (carrierMatField L (heldLast L N S k m V U)) ≤ c + δ₀)
    (hgap : ∀ U, ¬PlaqsWithin L (heldLast L N S k m V U) s →
      c + Γ ≤ F (carrierMatField L (heldLast L N S k m V U))) :
    heldMean L N a S k m F V (cleanSet L N S k m V s)ᶜ ≤
      Real.exp (((chainFrozen N S k m)ᶜ.card : ℝ) * linkPrice L A ρ m + δ₀ - Γ) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ H.low_nonneg.trans (H.low j)
  have hT : 0 ≤ peakLog L A := peakLog_nonneg ((ha0 0).trans (H.high 0))
  have h1 := weight_le_of_potential_ge H hF hsV hV hρ hs₀ (c := c) (δ₀ := δ₀)
    (h := Γ - (8 + m) * ((chainFrozen N S k m)ᶜ.card : ℝ) * peakLog L A) habove
    (measurableSet_cleanSet s).compl fun U hU ↦ by
      have k1 := hgap U hU
      have k2 := H.count_le U hT
      have k3 := chainCost_ge hN ha0 H.high k V m (heldField L (chainFrozen N S k m) U)
      rw [heldPot_eq ha0]
      linarith
  refine h1.trans (le_of_eq ?_)
  unfold linkPrice
  congr 1
  ring

end Weight

/-! ## Section 7. The place of the lifts, and the numbers at one sharpness -/

section Place

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- The finest lift stands at the unit, or at the value of a coarse link other than the unit whose
    corner is near. -/
theorem lastLift_place (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ)
    (V : Link4D (N k) → carrierRange L) : ∀ (m : ℕ) (e : Link4D (N (k + m))),
      lastGroup L N k m V (chainLift hN k V m) e ≠ 1 →
        ∃ ℓ, V ℓ ≠ 1 ∧ siteInfDist (topCorner N k m ℓ.1) e.1 + 1 ≤ 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro e h
    refine ⟨e, h, ?_⟩
    change siteInfDist e.1 e.1 + 1 ≤ 1
    rw [siteInfDist_self]
  | succ m ih =>
    intro e h
    have hne : lastGroup L N k m V (chainLift hN k V m) (fineBlock4D (hN (k + m)) e.1, e.2) ≠ 1 :=
      fun hone ↦ h (by
        change blockLift (hN (k + m)) (lastGroup L N k m V (chainLift hN k V m)) e = 1
        rcases blockLift_value (L := L) (hN (k + m)) e with h3 | h3
        · exact h3 _
        · exact (h3 _).trans hone)
    obtain ⟨ℓ, hℓ, hd⟩ := ih _ hne
    refine ⟨ℓ, hℓ, ?_⟩
    have hd' : siteInfDist (topCorner N k m ℓ.1) (fineBlock4D (hN (k + m)) e.1) + 1 ≤ 2 ^ m := hd
    have h1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN (k + m))
      (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m ℓ.1)) e.1
    rw [fineBlock4D_dblSite4D (hN (k + m))] at h1
    change siteInfDist (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m ℓ.1)) e.1 + 1 ≤ 2 ^ (m + 1)
    rw [pow_succ]
    omega

/-- **(7) `chainLift_place`.** A lift other than the unit has, within `2 ^ m` sites of the finest
    lattice, the corner of a coarse link other than the unit. -/
theorem chainLift_place (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ)
    (V : Link4D (N k) → carrierRange L) : ∀ (m : ℕ) (i : ChainIdx N k m),
      chainLift hN k V m i ≠ 1 →
        ∃ ℓ, V ℓ ≠ 1 ∧ siteInfDist (topCorner N k m ℓ.1) (chainCorner N k m i) + 1 ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => exact fun i ↦ Empty.elim i
  | succ m ih =>
    rintro (i | e) h
    · obtain ⟨ℓ, hℓ, hd⟩ := ih i h
      refine ⟨ℓ, hℓ, ?_⟩
      have h1 := siteInfDist_dbl_dbl_le (Nf := N (k + m + 1)) (hN (k + m)) (topCorner N k m ℓ.1)
        (chainCorner N k m i)
      change siteInfDist (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m ℓ.1))
        (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m i)) + 1 ≤ 2 ^ (m + 1)
      rw [pow_succ]
      omega
    · exact lastLift_place hN k V (m + 1) e h

/-- The lifts stand at the unit on the links of the trees. -/
theorem chainLift_tree {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k : ℕ)
    (V : Link4D (scaleBox4D k Nc) → carrierRange L) :
    ∀ (m : ℕ), ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m,
      chainLift (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m i = 1 := by
  intro m
  induction m with
  | zero => exact fun i ↦ Empty.elim i
  | succ m ih =>
    rintro (i | e) hi
    · exact ih i (inl_mem_disjSum.1 hi)
    · exact blockLift_tree _ _ (inr_mem_disjSum.1 hi)

/-- **(7) `liftSetting_region`.** For a ladder with the sharpnesses `κ b`, `b` in `[amin, amax]`,
    the trees frozen, and a coarse field whose links other than the unit are at the depth `2 ^ m`
    of the region, the lifts are in the setting of the comparison. -/
theorem liftSetting_region {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax κ : ℝ}
    (h0 : 0 ≤ amin) (hκ : 0 ≤ κ) {bSeq : ℕ → ℝ} (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (r : ℕ) {k m : ℕ} {V : Link4D (scaleBox4D k Nc) → carrierRange L} {D : ℝ}
    (hD : (2 : ℝ) ^ m ≤ D) (hV : ∀ ℓ, V ℓ ≠ 1 → AtDepth S k m D ℓ) :
    LiftSetting L (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) (fun j ↦ κ * bSeq (r - 1 - j))
      (κ * amin) (κ * amax) S k m V where
  low_nonneg := mul_nonneg hκ h0
  low := fun j ↦ mul_le_mul_of_nonneg_left (hb _).1 hκ
  high := fun j ↦ mul_le_mul_of_nonneg_left (hb _).2 hκ
  tree := hS
  lift := fun i hi ↦ by
    by_contra hne
    by_cases ht : i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m
    · exact hne (chainLift_tree k V m i ht)
    · obtain ⟨ℓ, hℓ, hd⟩ := chainLift_place (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m i
        hne
      have h1 := hV ℓ hℓ i hi ht
      have h2 : (siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i) : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hd
      linarith

variable (L)

/-- The number of `peakLog` in units of one plus the logarithm of the sharpness. -/
def peakSize (amax : ℝ) : ℝ :=
  1 + ((L.repDim * (L.repDim * 2) : ℕ) : ℝ) * (Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + amax)) + 1)

/-- **(7) `roughNumber`.** The number of the comparison in units of a power of one plus the
    logarithm of the sharpness: what the free links cost, and the power `3 (p + 4)` of the
    sharpness. -/
def roughNumber (amax : ℝ) (m p : ℕ) : ℝ :=
  (8 + m) * (61 * amax + 2 * peakSize L amax) + smallBallConst L + 3 * (p + 4) + 2

variable {L}

theorem peakLog_le_log {amax κ : ℝ} (ha : 0 ≤ amax) (hκ : 1 ≤ κ) :
    peakLog L (κ * amax) ≤ peakSize L amax * (1 + Real.log κ) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have h1 := one_le_peakArg (L := L) ha
  have h2 : 4 * (L.repDim : ℝ) ^ 3 * (1 + κ * amax) ≤ 4 * (L.repDim : ℝ) ^ 3 * (1 + amax) * κ := by
    have k : 0 ≤ 4 * (L.repDim : ℝ) ^ 3 := by positivity
    have k2 := mul_le_mul_of_nonneg_left (by linarith : 1 + κ * amax ≤ (1 + amax) * κ) k
    linarith
  have h3 : 0 < 4 * (L.repDim : ℝ) ^ 3 * (1 + κ * amax) :=
    zero_lt_one.trans_le (one_le_peakArg (mul_nonneg hκ0.le ha))
  have h4 := Real.log_le_log h3 h2
  rw [Real.log_mul (zero_lt_one.trans_le h1).ne' hκ0.ne'] at h4
  have hx := Real.log_nonneg hκ
  have hy := Real.log_nonneg h1
  have hD : (0 : ℝ) ≤ ((L.repDim * (L.repDim * 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h4 hD
  have h6 : 0 ≤ ((L.repDim * (L.repDim * 2) : ℕ) : ℝ) *
      Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + amax)) * Real.log κ :=
    mul_nonneg (mul_nonneg hD hy) hx
  unfold peakLog peakSize
  nlinarith

theorem peakSize_nonneg {amax : ℝ} (ha : 0 ≤ amax) : 0 ≤ peakSize L amax :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Real.log_nonneg (one_le_peakArg ha)) zero_le_one))

/-- What the free links cost with `ρ` the inverse root of the sharpness. -/
theorem price_le {amax κ n : ℝ} (ha : 0 ≤ amax) (hκ : 1 ≤ κ) (m A : ℕ) (hn0 : 0 ≤ n)
    (hn : n ≤ (1 + Real.log κ) ^ A) : n * linkPrice L (κ * amax) (1 / √κ) m ≤
      ((8 + m) * (61 * amax + 2 * peakSize L amax) + smallBallConst L) *
        (1 + Real.log κ) ^ (A + 1) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hq : 1 ≤ √κ := Real.one_le_sqrt.mpr hκ
  have hq0 : 0 < √κ := zero_lt_one.trans_le hq
  have hx := Real.log_nonneg hκ
  have h1 : 61 * (κ * amax) * (1 / √κ) ^ 2 = 61 * amax := by
    rw [div_pow, Real.sq_sqrt hκ0.le, one_pow]
    field_simp
  have h2 := peakLog_le_log (L := L) ha hκ
  have h3 : smallBallLog L (1 / √κ) ≤ smallBallConst L * (1 + Real.log κ) := by
    refine (smallBallLog_le L (one_div_pos.2 hq0) ((div_le_one hq0).2 hq)).trans
      (mul_le_mul_of_nonneg_left ?_ (smallBallConst_nonneg L))
    rw [one_div_one_div, Real.log_sqrt hκ0.le]
    linarith
  have h4 : linkPrice L (κ * amax) (1 / √κ) m ≤
      ((8 + m) * (61 * amax + 2 * peakSize L amax) + smallBallConst L) * (1 + Real.log κ) := by
    have k1 : 61 * amax ≤ 61 * amax * (1 + Real.log κ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have k2 : 61 * (κ * amax) * (1 / √κ) ^ 2 + 2 * peakLog L (κ * amax) ≤
        (61 * amax + 2 * peakSize L amax) * (1 + Real.log κ) := by
      rw [h1]
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 8 + m)
    unfold linkPrice
    linarith
  have h5 : 0 ≤ ((8 + (m : ℝ)) * (61 * amax + 2 * peakSize L amax) + smallBallConst L) *
      (1 + Real.log κ) :=
    mul_nonneg (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg zero_le_two (peakSize_nonneg ha))))
        (smallBallConst_nonneg L)) (by linarith)
  calc n * linkPrice L (κ * amax) (1 / √κ) m ≤
      n * (((8 + m) * (61 * amax + 2 * peakSize L amax) + smallBallConst L) *
        (1 + Real.log κ)) := mul_le_mul_of_nonneg_left h4 hn0
    _ ≤ (1 + Real.log κ) ^ A * (((8 + m) * (61 * amax + 2 * peakSize L amax) + smallBallConst L) *
        (1 + Real.log κ)) := mul_le_mul_of_nonneg_right hn h5
    _ = _ := by rw [pow_succ]; ring

/-- An exponent below a multiple of the power of the logarithm is below a power of the sharpness. -/
theorem exp_le_quarter {κ E : ℝ} (hκ : 1 ≤ κ) (p A : ℕ)
    (hE : E ≤ -((3 * (p + 4) + 2) * (1 + Real.log κ) ^ (A + 1))) :
    Real.exp E ≤ ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 4 := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hx := Real.log_nonneg hκ
  have h1 : 1 + Real.log κ ≤ (1 + Real.log κ) ^ (A + 1) :=
    le_self_pow₀ (by linarith) (Nat.succ_ne_zero A)
  have h2 : (3 * ((p : ℝ) + 4) + 2) * (1 + Real.log κ) ≤
      (3 * (p + 4) + 2) * (1 + Real.log κ) ^ (A + 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : E ≤ -(((3 * (p + 3 + 1) : ℕ) : ℝ) * Real.log κ) + -2 := by
    push_cast
    nlinarith
  have h4 : Real.exp (-2) ≤ 1 / 4 := by
    have k := Real.add_one_le_exp (1 : ℝ)
    have k2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by rw [k2]; nlinarith)
  have h5 : Real.exp (-(((3 * (p + 3 + 1) : ℕ) : ℝ) * Real.log κ)) =
      ((κ ^ (p + 3 + 1))⁻¹) ^ 3 := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hκ0, inv_pow, ← pow_mul, mul_comm 3]
  calc Real.exp E ≤ Real.exp (-(((3 * (p + 3 + 1) : ℕ) : ℝ) * Real.log κ) + -2) :=
        Real.exp_le_exp.2 h3
    _ = ((κ ^ (p + 3 + 1))⁻¹) ^ 3 * Real.exp (-2) := by rw [Real.exp_add, h5]
    _ ≤ ((κ ^ (p + 3 + 1))⁻¹) ^ 3 * (1 / 4) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end Place

/-! ## Section 8. The third order of the next level from the chance of a rough finest field -/

section Step

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

/-- Larger numbers keep a background. -/
theorem backDir_mono {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {κ : ℝ} {b : ℕ → ℝ} {k m : ℕ}
    {S : Finset (ChainIdx N k m)} {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
    {V : Link4D (N k) → carrierRange L}
    {X : (Link4D (N k) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
      (ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
    {ψ : Site4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    {c σ τ ν c' σ' τ' ν' : ℝ} (h : BackDir L N κ b k m S q V X ψ c σ τ ν) (hκ : 0 ≤ κ)
    (hc : c ≤ c') (hσ : σ ≤ σ') (hτ : τ ≤ τ') (hν : ν ≤ ν') :
    BackDir L N κ b k m S q V X ψ c' σ' τ' ν' where
  dir := h.dir
  siteDir := h.siteDir
  sizeNonneg := h.sizeNonneg.trans hc
  siteNonneg := h.siteNonneg.trans hσ
  nearNonneg := h.nearNonneg.trans hτ
  coarse := h.coarse
  held := h.held
  sizeCoarse := fun ℓ ↦ (h.sizeCoarse ℓ).trans hc
  sizeFine := fun j ↦ (h.sizeFine j).trans hc
  site := fun x ↦ (h.site x).trans hσ
  near := fun e ↦ (h.near e).trans hτ
  model := fun y hy ↦ (h.model y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hν hκ) (sum_nonneg fun _ _ ↦ norm_nonneg _))

theorem two_mul_le {ρ r x : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) (hx : 0 ≤ 2 * ρ * x) :
    2 * ρ * x ≤ 2 * r * x :=
  mul_le_mul_of_nonneg_right (by linarith) (nonneg_of_mul_nonneg_right hx (by linarith))

theorem contDiff_slicePot {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] (a : ℕ → ℝ) {k m : ℕ}
    {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (V : Link4D (N k) → carrierRange L) :
    ContDiff ℝ ∞ fun z : ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ ↦
      chainPotential N a (reTraceCLM L.repDim) (matrixHom L) k m F (carrierMatField L V, z) :=
  (contDiff_chainPotential N a _ (unitaryHom_matrixHom L).cont k m hF).comp
    (contDiff_const.prodMk contDiff_id)

/-- **(8) `regionFar_le_rough_add`.** The mean of the configurations of a region with a free link
    farther than `b` from a configuration `U₀` within `d` of the lifts of the coarse field: at most
    the chance of a rough finest field and half of the half of the third power of `1 / κ ^ (p + 4)`,
    if the spread of the potential at its clean fields and the price of the free links stay below
    the price of a mismatch. -/
theorem regionFar_le_rough_add {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax κ : ℝ}
    (hκ : 1 ≤ κ) (ha : 0 ≤ amax) {bSeq : ℕ → ℝ}
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m p A : ℕ}
    {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hF : ContDiff ℝ ∞ F) {V : Link4D (scaleBox4D k Nc) → carrierRange L}
    (H : LiftSetting L (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) (fun j ↦ κ * bSeq (r - 1 - j))
      (κ * amin) (κ * amax) S k m V)
    (hn : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) ≤ (1 + Real.log κ) ^ A)
    {s₀ s sV c δ₀ δ d b : ℝ}
    (hc : CleanBounds L F (Set.range (heldLast L (fun j ↦ scaleBox4D j Nc) S k m V)) s₀ s c δ₀ δ)
    (hs : 0 ≤ s) (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV) (hs₀ : sV + 4 * (1 / √κ) ≤ s₀)
    (hδ : δ₀ + δ + roughNumber L amax m p * (1 + Real.log κ) ^ (A + 1) ≤
      192 * (κ * amin) * s ^ 2)
    {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L} (hd : 0 ≤ d)
    (hU₀ : ∀ i, gd L (U₀ i)
      (chainLift (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m i) ≤ d)
    (hdb : d < b) (hsb : liftDist m * s + d ≤ b) :
    regionFar L κ bSeq S r k m F V U₀ b ≤
      heldMean L (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) S k m F V
        (cleanSet L (fun j ↦ scaleBox4D j Nc) S k m V s)ᶜ + ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 4 := by
  have hq : 0 < 1 / √κ := one_div_pos.2 (Real.sqrt_pos.2 (zero_lt_one.trans_le hκ))
  have h1 := far_le_rough_add H hF hc hs hsV hV hq hs₀ (b := b - d) (by linarith) (by linarith)
  have h2 := potMean_ballCompl_mono (S := chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
    (contDiff_slicePot (L := L) (N := fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) hF V)
    (U₀ := chainLift (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m) (U₁ := U₀)
    (b₀ := b - d) (b := b) (d := d) (by linarith) (by linarith) hU₀ (by linarith)
  have h3 := price_le (L := L) ha hκ m A (Nat.cast_nonneg _) hn
  refine h2.trans (h1.trans (add_le_add le_rfl (exp_le_quarter hκ p A ?_)))
  unfold roughNumber at hδ
  linarith

variable (L)

local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(8) `exists_third_step_of_rough`: THE THIRD ORDER OF THE NEXT LEVEL WITH HALF ITS CONSTANT,
    FROM THE LEVEL BELOW, ITS SPREAD AT CLEAN FIELDS AND THE CHANCE OF A ROUGH FINEST FIELD.** The
    constants are chosen in the order of `exists_third_step`, with one more number `ϱ` after the
    number `m` of the steps. Let the coarse field `V` be within `ϱ r₀` of the unit, its links
    other than the unit at the depth `D`, its plaquettes within `sV` of the unit. If the potential
    of the finer level is at most `c + δ₀` at the finest fields with plaquettes within `s₀` and at
    least `c - δ` at the ones with plaquettes within `ϱ r₀`, if `δ₀ + δ` and the price of the free
    links stay below the price of one mismatch, and if under the law of the finer fields above `V`
    a plaquette of the finest field is farther than `ϱ r₀` from the unit with at most a quarter of
    the third power of `1 / κ ^ (p + 4)`, then the third derivative of the free energy of the
    finer fields at `V` obeys the bound of the level with half the constant. -/
theorem exists_third_step_of_rough {amin amax Λ : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hΛ : 0 ≤ Λ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ θ D₀ K₃ ϱ : ℝ, 0 < θ ∧ 0 ≤ K₃ ∧ 0 < ϱ ∧
      ∀ C₂ C₃ : ℝ, 0 ≤ C₂ → K₃ * (C₂ + 1) ≤ C₃ → ∃ r₁ : ℝ, 0 < r₁ ∧
        ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∀ p A : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
          ∀ ε : ℝ, ε ≤ θ → ∀ D : ℝ, D₀ ≤ D → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
            (bSeq : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k : ℕ)
            (F : (Link4D (scaleBox4D (k + m) Nc) →
              Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ),
            RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F →
            ∀ V : Link4D (scaleBox4D k Nc) → carrierRange L, (∀ ℓ, gd L (V ℓ) 1 ≤ ϱ * r₀) →
              (∀ ℓ, V ℓ ≠ 1 → AtDepth S k m D ℓ) →
              ∀ sV s₀ c δ₀ δ : ℝ, 0 ≤ sV → PlaqsWithin L V sV → sV + 4 * (1 / √κ) ≤ s₀ →
                CleanBounds L F (Set.range (heldLast L (fun j ↦ scaleBox4D j Nc) S k m V)) s₀
                  (ϱ * r₀) c δ₀ δ →
                δ₀ + δ + roughNumber L amax m p * (1 + Real.log κ) ^ (A + 1) ≤
                  192 * (κ * amin) * (ϱ * r₀) ^ 2 →
                heldMean L (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) S k m F V
                    (cleanSet L (fun j ↦ scaleBox4D j Nc) S k m V (ϱ * r₀))ᶜ ≤
                  ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 4 →
                ∀ (R₀ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : Link4D (scaleBox4D k Nc)),
                  1 + R₀ ≤ (1 + Real.log κ) ^ A →
                  (∀ ℓ₀ ∈ [ℓ₁, ℓ₂, ℓ₃], AtDepth S k m D ℓ₀) →
                  (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ R₀ → (siteInfDist ℓ₁.1 ℓ₃.1 : ℝ) ≤ R₀ →
                  ∀ c₁ ∈ 𝔤, ∀ c₂ ∈ 𝔤, ∀ c₃ ∈ 𝔤, ‖c₁‖ ≤ 1 → ‖c₂‖ ≤ 1 → ‖c₃‖ ≤ 1 →
                    |rightDers [atLink ℓ₁ c₁, atLink ℓ₂ c₂, atLink ℓ₃ c₃]
                        (regionFree L κ bSeq S r k m F) (carrierMatField L V)| ≤
                      κ * (C₃ / 2) * treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 := by
  obtain ⟨m₀, hm₀⟩ := exists_third_step L h0 h01 hΛ
  refine ⟨max 1 m₀, fun m hm ↦ ?_⟩
  obtain ⟨θ, D₀, K₃, hθ, hK₃, h⟩ := hm₀ m ((le_max_right _ _).trans hm)
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hT := tailNum_nonneg h0 h01 m
  have hLd := liftDist_nonneg m
  have hden : 0 < 64 * (3 + 256 * tailNum amin amax m + liftDist m) := by positivity
  obtain ⟨ϱ, hϱ⟩ : ∃ x, x = 1 / (64 * (3 + 256 * tailNum amin amax m + liftDist m)) := ⟨_, rfl⟩
  have hϱ0 : 0 < ϱ := by
    rw [hϱ]
    exact one_div_pos.2 hden
  have hϱ1 : ϱ * (64 * (3 + 256 * tailNum amin amax m + liftDist m)) = 1 := by
    rw [hϱ]
    exact one_div_mul_cancel hden.ne'
  have hϱT := mul_nonneg hϱ0.le hT
  have hϱL := mul_nonneg hϱ0.le hLd
  refine ⟨θ, max D₀ (2 ^ m), K₃, ϱ, hθ, hK₃, hϱ0, fun C₂ C₃ hC₂ hC₃ ↦ ?_⟩
  obtain ⟨r₁, hr₁, h⟩ := h C₂ C₃ hC₂ hC₃
  refine ⟨min r₁ (expSurjDelta L), lt_min hr₁ (expSurjDelta_pos L), fun r₀ hr₀ hr p A ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, h⟩ := h r₀ hr₀ (hr.trans (min_le_left _ _)) p A
  refine ⟨κ₀, hκ₀, fun κ hκ ε hε D hD Nc _ bSeq S r k F H V hV hVD sV s₀ c δ₀ δ hsV hVp hs₀ hc hδ
    hrough ↦ ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have hρ0 : 0 < ϱ * r₀ := mul_pos hϱ0 hr₀
  have hϱ2 : ϱ * 3 ≤ 1 / 64 := by linarith
  have hρr : ϱ * r₀ < r₀ := mul_lt_of_lt_one_left hr₀ (by linarith)
  obtain ⟨X, ψ, hB⟩ := exists_backDir (L := L) (S := S) (r := r) (k := k) (m := m) h0 H.sharp hm1
    H.depth hκ0 hρ0.le (hρr.trans_le (hr.trans (min_le_right _ _))) (V := V)
    (fun ℓ ↦ (ringNorm_eq_frobNorm _).trans_le (hV ℓ)) (D := D) fun ℓ hℓ ↦ hVD ℓ hℓ
  have hrow := (chainRow_pos h0 h01 m).le
  have hX : StepBack L amin amax κ r₀ D bSeq S r k m V X ψ :=
    backDir_mono hB hκ0.le (two_mul_le hρ0 hρr.le hB.sizeNonneg)
      (two_mul_le hρ0 hρr.le hB.siteNonneg) (two_mul_le hρ0 hρr.le hB.nearNonneg)
      (two_mul_le hρ0 hρr.le (by positivity))
  have hset := liftSetting_region (L := L) h0.le hκ0.le H.sharp H.tree r
    ((le_max_right _ _).trans hD) hVD
  have hfar : regionFar L κ bSeq S r k m F V (backPoint hX) (r₀ / 32) ≤
      ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 2 := by
    refine (regionFar_le_rough_add hκ1 (h0.le.trans h01) H.level.gauge.smooth hset H.free hc
      hρ0.le hsV hVp hs₀ hδ (d := r₀ / 64) (b := r₀ / 32) (by linarith) (fun i ↦ ?_) (by linarith)
        ?_).trans (by linarith)
    · have k1 : gd L (backPoint hX i) 1 ≤ 2 * (ϱ * r₀) * (1 + 128 * tailNum amin amax m) :=
        (ringNorm_eq_frobNorm _).symm.trans_le (norm_backPoint_sub_one_le hB i)
      have k2 := gd_chainLift_one_le (L := L) (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k
        hρ0.le hV m i
      have k3 := gd_triangle L (backPoint hX i) 1
        (chainLift (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m i)
      rw [gd_comm L 1] at k3
      have k4 : ϱ * (3 + 256 * tailNum amin amax m) ≤ 1 / 64 := by linarith
      have k5 := mul_le_mul_of_nonneg_right k4 hr₀.le
      linarith
    · have k4 : ϱ * liftDist m ≤ 1 / 64 := by linarith
      have k5 := mul_le_mul_of_nonneg_right k4 hr₀.le
      linarith
  exact h κ hκ ε hε D ((le_max_left _ _).trans hD) Nc bSeq S r k F H V X ψ hX hfar

end Step

/-! ## Section 9. The finest level: Wilson's weight has the bounds at its clean fields and a gap at
    its rough ones -/

section Wilson

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- The value of Wilson's potential of the coupling `β` at the unit field. -/
def wilsonLow (L : IsCompactConnectedSimpleLieGroup G) (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    (β : ℝ) : ℝ := -(β * ((Fintype.card (Plaquette4D Nf) : ℝ) * L.repDim))

/-- **(9) Wilson's potential** is its value at the unit field and half the coupling times the sum of
    the squares of the distances of the plaquettes from the unit. -/
theorem wilson_eq (β : ℝ) (U : Link4D Nf → carrierRange L) :
    wilsonFieldPotential β (reTraceCLM L.repDim) (carrierMatField L U) = wilsonLow L Nf β +
      β * ∑ p : Plaquette4D Nf, 1 / 2 * gd L (plaquetteHolonomy4D U p) 1 ^ 2 := by
  have h := wilsonFieldPotential_group β (reTraceCLM L.repDim) (matrixHom L)
    (unitaryHom_matrixHom L).inv U
  have h1 : ∀ p : Plaquette4D Nf, reTraceCLM L.repDim (matrixHom L (plaquetteHolonomy4D U p)) =
      (L.repDim : ℝ) - 1 / 2 * gd L (plaquetteHolonomy4D U p) 1 ^ 2 := fun p ↦ by
    rw [← deficit_one_eq, sub_sub_cancel]
    rfl
  refine Eq.trans h ?_
  unfold wilsonAction4D wilsonLow
  rw [sum_congr rfl fun p _ ↦ h1 p, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- A plaquette whose four links stand at the unit is the unit. -/
theorem gd_plaq_of_links {U : Link4D Nf → carrierRange L} {p : Plaquette4D Nf}
    (h : ∀ e, p ∈ linkStaplePlaquettes Nf e → U e = 1) : gd L (plaquetteHolonomy4D U p) 1 = 0 := by
  have hm : ∀ e, ((p.1, p.2.1.1) = e ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e ∨
      (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e ∨ (p.1, p.2.1.2) = e) → U e = 1 := fun e he ↦
    h e (mem_filter.2 ⟨mem_univ p, he⟩)
  have e : plaquetteHolonomy4D U p = 1 := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hm _ (Or.inl rfl), hm _ (Or.inr (Or.inl rfl)), hm _ (Or.inr (Or.inr (Or.inl rfl))),
      hm _ (Or.inr (Or.inr (Or.inr rfl))), one_mul, inv_one, one_mul, one_mul]
  rw [e, gd_self]

/-- **(9) `cleanBounds_wilson`.** At the fields with at most `n` links other than the unit Wilson's
    potential is at least its value at the unit field, and at most `3 β n s₀²` more if every
    plaquette is within `s₀` of the unit. -/
theorem cleanBounds_wilson (h2 : ∀ μ, 2 ≤ Nf μ) {β : ℝ} (hβ : 0 ≤ β)
    {Y : Set (Link4D Nf → carrierRange L)} {n : ℝ}
    (hY : ∀ W ∈ Y, ((diffs W fun _ ↦ 1).card : ℝ) ≤ n) (s₀ s : ℝ) :
    CleanBounds L (wilsonFieldPotential β (reTraceCLM L.repDim)) Y s₀ s (wilsonLow L Nf β)
      (3 * β * n * s₀ ^ 2) 0 where
  above := fun W hW hP ↦ by
    classical
    have h1 : ∑ p : Plaquette4D Nf, 1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 =
        ∑ p ∈ (diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf),
          1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 :=
      (sum_subset (subset_univ _) fun p _ hp ↦ by
        rw [gd_plaq_of_links fun e he ↦ by_contra fun hne ↦
          hp (mem_biUnion.2 ⟨e, mem_diffs.2 hne, he⟩), zero_pow two_ne_zero, mul_zero]).symm
    have h3 : ∑ p ∈ (diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf),
        1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 ≤
          (((diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf)).card : ℝ) *
            (1 / 2 * s₀ ^ 2) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (gd_nonneg L _ _) (hP p) 2) (by norm_num)
    have h4 : (((diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf)).card : ℝ) ≤ n * 6 := by
      have k : ((diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf)).card ≤
          (diffs W fun _ ↦ 1).card * 6 :=
        card_biUnion_le_card_mul _ _ 6 fun e _ ↦ (card_linkStaplePlaquettes h2 e).le
      have k2 : (((diffs W fun _ ↦ 1).biUnion (linkStaplePlaquettes Nf)).card : ℝ) ≤
          ((diffs W fun _ ↦ 1).card : ℝ) * 6 := by exact_mod_cast k
      linarith [hY W hW]
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1 / 2 * s₀ ^ 2)
    have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) hβ
    rw [wilson_eq, h1]
    linarith
  below := fun W _ _ ↦ by
    have h : 0 ≤ β * ∑ p : Plaquette4D Nf, 1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 :=
      mul_nonneg hβ (sum_nonneg fun p _ ↦ by positivity)
    rw [wilson_eq]
    linarith

/-- **(9) `gap_wilson`.** With one plaquette farther than `s` from the unit Wilson's potential is
    larger than at the unit field by `β s² / 2`. -/
theorem gap_wilson {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {W : Link4D Nf → carrierRange L}
    (hW : ¬PlaqsWithin L W s) : wilsonLow L Nf β + β * s ^ 2 / 2 ≤
      wilsonFieldPotential β (reTraceCLM L.repDim) (carrierMatField L W) := by
  obtain ⟨p, hp⟩ := not_forall.1 hW
  have h1 := pow_le_pow_left₀ hs (not_le.1 hp).le 2
  have h2 : 1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 ≤
      ∑ p : Plaquette4D Nf, 1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2 :=
    single_le_sum (f := fun p : Plaquette4D Nf ↦ 1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2)
      (fun q _ ↦ by positivity) (mem_univ p)
  have h3 := mul_le_mul_of_nonneg_left ((by linarith : s ^ 2 / 2 ≤
    1 / 2 * gd L (plaquetteHolonomy4D W p) 1 ^ 2).trans h2) hβ
  rw [wilson_eq]
  linarith

/-- The finest field of a configuration of a region differs from the unit at the free links
    alone. -/
theorem card_diffs_heldLast_le {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
    (S : (j : ℕ) → Finset (Link4D (N j))) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (V : Link4D (N k) → carrierRange L) (U : ChainIdx N k m → carrierRange L) :
    (diffs (heldLast L N S k m V U) fun _ ↦ 1).card ≤ (chainFrozen N S k m)ᶜ.card := by
  cases m with
  | zero => exact absurd hm (by norm_num)
  | succ m =>
    refine card_le_card_of_injOn (fun e ↦ (Sum.inr e : ChainIdx N k (m + 1))) (fun e he ↦ ?_)
      fun e _ e' _ h ↦ Sum.inr_injective h
    refine mem_coe.2 (mem_compl.2 fun hS ↦ mem_diffs.1 (mem_coe.1 he) ?_)
    exact heldField_of_mem L U hS

/-- **(9) `wilson_regionFar_le`: BELOW WILSON'S LATTICE THE FAR CONFIGURATIONS ARE RARE, WITH NO
    HYPOTHESIS ON THE POTENTIAL.** The finest field has Wilson's weight of the coupling `β`, and `m`
    block steps with sharpnesses in `κ [amin, amax]` lead from it to the coarse field `V`; at most
    `(1 + log κ) ^ A` links of the region are free. If the plaquettes of `V` are within `sV` of the
    unit and `sV + 4 / √κ ≤ s₀`, and if the spread `3 β n s₀²` of the potential at clean fields and
    the price of the free links stay below the price `192 κ amin s²` of a mismatch and the price
    `β s² / 2` of a rough plaquette, then under the law of the finer fields above `V` a free link of
    any level is farther than `b` from the lifts of `V` with at most the chance
    `(1 / κ ^ (p + 4)) ^ 3 / 2`, for every `b` above `liftDist m · s`. -/
theorem wilson_regionFar_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax κ β : ℝ}
    (hκ : 1 ≤ κ) (ha : 0 ≤ amax) (hβ : 0 ≤ β) {bSeq : ℕ → ℝ}
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m p A : ℕ} (hm : 1 ≤ m)
    {V : Link4D (scaleBox4D k Nc) → carrierRange L}
    (H : LiftSetting L (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) (fun j ↦ κ * bSeq (r - 1 - j))
      (κ * amin) (κ * amax) S k m V)
    (hn : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) ≤ (1 + Real.log κ) ^ A)
    {s₀ s sV d b : ℝ} (hs : 0 ≤ s) (hsV : 0 ≤ sV) (hV : PlaqsWithin L V sV)
    (hs₀ : sV + 4 * (1 / √κ) ≤ s₀)
    (h1 : 3 * β * (1 + Real.log κ) ^ A * s₀ ^ 2 +
      roughNumber L amax m p * (1 + Real.log κ) ^ (A + 1) ≤ 192 * (κ * amin) * s ^ 2)
    (h2 : 3 * β * (1 + Real.log κ) ^ A * s₀ ^ 2 +
      roughNumber L amax m p * (1 + Real.log κ) ^ (A + 1) ≤ β * s ^ 2 / 2)
    {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L} (hd : 0 ≤ d)
    (hU₀ : ∀ i, gd L (U₀ i)
      (chainLift (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k V m i) ≤ d)
    (hdb : d < b) (hsb : liftDist m * s + d ≤ b) :
    regionFar L κ bSeq S r k m (wilsonFieldPotential β (reTraceCLM L.repDim)) V U₀ b ≤
      ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 2 := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hq : 0 < 1 / √κ := one_div_pos.2 (Real.sqrt_pos.2 hκ0)
  have hF := contDiff_wilsonFieldPotential (N := scaleBox4D (k + m) Nc) β (reTraceCLM L.repDim)
  have hside : ∀ μ, 2 ≤ scaleBox4D (k + m) Nc μ := fun μ ↦ by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have k1 : scaleBox4D (k + (m' + 1)) Nc μ = 2 * scaleBox4D (k + m') Nc μ := rfl
    have k2 : scaleBox4D (k + m') Nc μ ≠ 0 := NeZero.ne _
    omega
  have hc := cleanBounds_wilson (L := L) hside hβ
    (Y := Set.range (heldLast L (fun j ↦ scaleBox4D j Nc) S k m V)) (n := (1 + Real.log κ) ^ A)
    (by
      rintro _ ⟨U, rfl⟩
      exact (Nat.cast_le.2 (card_diffs_heldLast_le (N := fun j ↦ scaleBox4D j Nc) S k hm V U)).trans
        hn) s₀ s
  have k1 := regionFar_le_rough_add hκ ha hF H hn hc hs hsV hV hs₀ (by linarith) hd hU₀ hdb hsb
  have k2 := rough_le_of_gap H hF (s := s) hsV hV hq hs₀ (fun U hU ↦ hc.above _ ⟨U, rfl⟩ hU)
    (Γ := β * s ^ 2 / 2) fun U hU ↦ gap_wilson hβ hs hU
  have k3 := price_le (L := L) ha hκ m A (Nat.cast_nonneg _) hn
  have k4 : heldMean L (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) S k m
      (wilsonFieldPotential β (reTraceCLM L.repDim)) V
        (cleanSet L (fun j ↦ scaleBox4D j Nc) S k m V s)ᶜ ≤ ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 4 := by
    refine k2.trans (exp_le_quarter hκ p A ?_)
    unfold roughNumber at h2
    linarith
  linarith

end Wilson

end

end Aperanton.WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D
