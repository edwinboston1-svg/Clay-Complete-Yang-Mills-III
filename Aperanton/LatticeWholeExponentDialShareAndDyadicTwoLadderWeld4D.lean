/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
import Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-!
# Whole-Exponent Regional Dial Free Energy, Co-Moving Lift Second-Difference Share, and Dyadic
# Two-Ladder `S1` / `S3'` Finish-Line Weld
(`Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D`, `LWED1`--`LWED3`)

Connects the real-lattice ladder dial derivative (`dialledCoarseWeight`, Root 981), the Haar
co-moving lift second-difference upper bound (`haarFreeEnergy_secondDifference_le_of_lift`,
Root 998), and the two-ladder `blockAlong` base-weight comparison (`ColdTiltTransfer`, Root 818)
to the four finish-line structures (`FinishLineFromEndpointBoundsAndOneColdBox4D`, Root 972):

1. **Whole-exponent regional dial derivative, co-moving lift second-difference bound, and 4D
   `1 / 16` block share (`LWED1`: `wholeDialledOneRungWeight`,
   `wholeDialledOneRungWeight_pos`, `neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy`,
   `hasDerivAt_log_wholeDialledOneRungWeight_zero`,
   `hasDerivAt_secondDiff_neg_log_dialledCoarseWeight_zero`,
   `wholeDialled_secondDifference_le_of_coMovingLift`,
   `sixteen_subSquares_quarterAngle_symanzik_share`)**:
   * Defines `wholeDialledOneRungWeight` on the real 4D lattice (`linkHaar4D`), where the dial `τ`
     multiplies a joint fine-and-coarse regional exponent observable `ψ V U` (covering both the
     regional fine plaquette deficit sum and the regional stapled kernel action when `a = a_ker β`).
   * Identifies `-log (wholeDialledOneRungWeight)` with `haarFreeEnergy` and proves its exact
     `τ = 0` derivative `softFibreMean (stapledBlockKer) (ψ V)` on `ymExpect4D`.
   * Differentiates the three-point coarse second difference of `-log (dialledCoarseWeight)` across
     an `r`-rung ladder at `τ = 0`, yielding `2 * pinnedBlock φ V - pinnedBlock φ Vp -
     pinnedBlock φ Vm`.
   * Applies Root 998's `haarFreeEnergy_secondDifference_le_of_lift` to
     `wholeDialledOneRungWeight` along any Haar-preserving co-moving fine moves `(Tp, Tm)`,
     eliminating all chart face terms at every dial `τ`.
   * Proves the exact 4D `2 ^ 4` (`16` sub-square) classical share and fourth-order cosine Symanzik
     bound `|(1 - cos(θ / 4)) - (1 / 16) * (1 - cos θ)| ≤ θ ^ 4 / 384`.

2. **Bulk-cancelled two-ladder `blockAlong` defect comparison and Task `B3` endpoint bounds on a
   fixed base box (`LWED2`: `expMean_const`, `expMean_add`, `expMean_abs_le`,
   `logPairDefect_sub_abs_le_of_bulkCancelled_osc`,
   `twoLadder_swapDefect4D_diff_le_of_baseLogRatio`,
   `twoLadder_swapDefect4D_endpoints_of_baseTilt_and_rem`)**:
   * Proves on `(boxHalf4D M₀, boxFull4D M₀)` that when two log-weight pairs differ by a shared
     per-cell bulk constant `c₀` (`8 M₀^4 c₀` on the half box vs `16 M₀^4 c₀` on the full box) plus
     oscillation remainders bounded by `δ_osc`, `2 * 8 M₀^4 c₀ - 16 M₀^4 c₀ = 0` cancels along the
     `[0, 1]` geometric interpolation and `|Δ logPairDefect| ≤ 3 * δ_osc`.
   * Specializes to **two stapled ladders** (`blockAlong` of length `r` at `(b, 2 ^ r * M₀)` vs
     `blockAlong` of length `r + 1` at `(β', 2 * (2 ^ r * M₀))` descending to the same base box
     `M₀`), transferring base-weight tilt ordering + `3 * δ_osc` remainder directly into both lower
     and upper `swapDefect4D` endpoint bounds on `2 * (2 ^ r * M₀)`.

3. **Odd-side zero-rung arithmetic bed and dyadic finish-line master welds (`LWED3`:
   `odd_side_no_positive_rung_ladder`, `DyadicLadderEndpointBoundsAboveHyp`,
   `dyadicLadderEndpoints_of_allSides_hend`,
   `clayComplete4D_of_dyadicLadderEndpoints_anchor_and_rungTerms`,
   `clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_rungTerms`)**:
   * Proves `2 * k + 1 ≠ 2 ^ (r + 1) * M` and `scaleBox4D (r + 1) (boxHalf4D M) 0 ≠ 2 * k + 1`:
     no odd box side `N = 2 k + 1` has a positive-height (`r + 1 ≥ 1`) coarsening ladder.
   * Defines `DyadicLadderEndpointBoundsAboveHyp` asking the two endpoint bounds of `S1` **solely**
     on dyadic boxes `N_m = 2 ^ m * M₀` with `m ≥ r_min` (each having `m ≥ r_min` rungs down to
     base `M₀`), and proves that together with `S2` (either a dyadic anchor `m_anchor` or one cold
     box strictly above `uvTwoLoopEntranceThreshold`), `S3'` (`RungTermsAlongReadSchedulesHyp`),
     and `S4`--`S7`, all four Clay-complete 4D structures are inhabited.

## Hypotheses and domain

`LWED1`, `LWED2`, and `odd_side_no_positive_rung_ladder` carry zero custom `...Hyp` inputs and hold
across all compact second-countable groups, continuous plaquette functions, couplings, and boxes
with nonzero sides. The two finish-line welds in `LWED3` bind `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`, and
`ClayCompleteCorrelatorYangMills4D` for simply connected compact connected simple Lie groups with a
faithful carrier.
GRADE AT ENTRY (2026-12-09, the desk; root 1013; the text read has the digest
1771750378 53816). THE MODULE ENTERS AS A TOOL AND A WELD: THE DIAL OF THE WHOLE EXPONENT
ON THE LATTICE WITH ROOT 998'S SECOND-DIFFERENCE BOUND, THE COMPARISON OF TWO LADDERS OVER
ONE BASE BOX, AND A WELD OF THE FINISH LINE THAT ASKS S1 ON THE DYADIC SIDES ONLY.

WHAT IT BINDS. The dialled coarse weight and the pinned block of a ladder (root 981), the
second difference of a Haar free energy along two moves that preserve the Haar measure
(root 998), the pair defect of two weight pairs and its transfer under a cold tilt
(root 818), the ladder of block steps blockAlong on the boxes boxHalf4D and boxFull4D, the
swap defect swapDefect4D, the last cold coupling lastColdOf, the named statement
RungTermsAlongReadSchedulesHyp (root 967) and the finish-line theorem of root 972.

WHAT IT PROVES.
(1) LWED1 (wholeDialledOneRungWeight, wholeDialledOneRungWeight_pos,
    neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy,
    hasDerivAt_log_wholeDialledOneRungWeight_zero,
    hasDerivAt_secondDiff_neg_log_dialledCoarseWeight_zero,
    wholeDialled_secondDifference_le_of_coMovingLift,
    sixteen_subSquares_quarterAngle_symanzik_share): the one-rung weight with a dial tau
    on a joint observable psi V U of the coarse and the fine field; minus its logarithm is
    a Haar free energy; its dial derivative at 0 is the fibre mean of psi V under the
    stapled kernel; the dial derivative at 0 of the three-point second difference of the
    ladder's free energy is 2 pinnedBlock(V) - pinnedBlock(Vp) - pinnedBlock(Vm); AT EVERY
    DIAL the second difference between three coarse fields is at most the fibre mean of
    the second difference of the dialled exponent along ANY two moves that preserve the
    Haar measure; |(1 - cos(theta / 4)) - (1/16)(1 - cos theta)| <= theta^4 / 384.
(2) LWED2 (expMean_const, expMean_add, expMean_abs_le,
    logPairDefect_sub_abs_le_of_bulkCancelled_osc,
    twoLadder_swapDefect4D_diff_le_of_baseLogRatio,
    twoLadder_swapDefect4D_endpoints_of_baseTilt_and_rem): FROM two logarithmic weight
    pairs on the half box and the full box of side M_0 that differ by one constant per
    cell (8 M_0^4 c_0 and 16 M_0^4 c_0) plus remainders bounded by delta: the pair defects
    differ by at most 3 delta; for two stapled ladders that end on the same base box (r
    rungs at the side 2^r M_0, r + 1 rungs at twice that side), FROM the order of the base
    weights under a tilt and that remainder: the lower and the upper endpoint bound of the
    swap defect on the side 2 (2^r M_0).
(3) LWED3 (odd_side_no_positive_rung_ladder, DyadicLadderEndpointBoundsAboveHyp,
    dyadicLadderEndpoints_of_allSides_hend,
    clayComplete4D_of_dyadicLadderEndpoints_anchor_and_rungTerms,
    clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_rungTerms): an odd side
    2 k + 1 is not 2^(r + 1) M and is not the side of a box with r + 1 rungs; the named
    statement of S1's endpoint bounds on the sides 2^m M_0 with m >= r_min; root 972's
    endpoint bounds at every side give it. THE WELDS: FROM the dyadic endpoint bounds, one
    dyadic anchor at or above the entrance threshold (or one box strictly above it, with
    M_0 >= 13728), RungTermsAlongReadSchedulesHyp and the named statements S4 to S7 as
    root 972 reads them: the four finish-line structures.

HOW IT MEETS THE OTHER ROOTS. (1)'s bound is root 998's theorem at a dialled exponent: the
moves of roots 1004 and 1007 enter it as they enter root 998. (2) is the transfer that
Task B3 reads: two ladders over one base box, the bulk constant cancelled in the pair
defect. (3) lowers what the finish line asks of S1: the endpoint bounds at the dyadic
sides above r_min in the place of every side. S1 IS CARRIED IN THAT FORM from this root on
for the weld that reads the rung terms at the origin; root 1009's weld reads the rung
terms at the Walsh site with the endpoint bounds at every side; no weld on file reads the
dyadic endpoints and the Walsh rung terms together. The count read from root 961 stays
seven: the dyadic endpoint bounds are a hypothesis of the welds.

ITS STRENGTH. (1) takes no named hypothesis (the moves are any continuous moves that
preserve the Haar measure). (2) takes the per-cell constant, the remainder bounds and the
order of the base weights as hypotheses. The welds take the named statements. PUT ON ITS
BED AT ENTRY: the dyadic statement is implied by root 972's endpoint bounds at every side
(dyadicLadderEndpoints_of_allSides_hend, read in full: the instance of the all-sides
statement at the side 2^m M_0), so the welds ask less than root 972 does. READ AT THE DESK
AT ENTRY: the header, the statements of (1)'s bound, of (2)'s last theorem and of (3) in
full, the hypotheses and the conclusion of the two welds; the 1 private declaration at its
name.

THE DOMAIN OF THE THEOREMS. (1) for every compact second countable group, every continuous
plaquette function and every doubled torus; (2) on the boxes of every side M_0 and every
ladder length; (3)'s arithmetic on the naturals, its welds for simply connected compact
connected simple Lie groups with a faithful carrier.

THE CONTROL WORKS: the false claim (2 * 6 + 1 = 2^(0 + 1) * 6, that is 13 = 12) is
rejected with a type mismatch at the claim, after the statement that the two are not equal
is taken from the module's law. The probe takes instances of the module's statements. The
probe's first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.GradedBridgeReduction4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

noncomputable section

/-! ## Section 1 (`LWED1`): Whole-Exponent Regional Dial & Co-Moving Lift Second Difference -/

/-- One-rung coarse Boltzmann weight on `Link4D Nc → G` with a dial `τ` multiplying a joint
    regional exponent observable `ψ V U` (such as regional fine plaquettes plus `a_ker` times the
    regional stapled kernel action). -/
def wholeDialledOneRungWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ)
    (ψ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ) (τ : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
      wilsonBoltzmann4D s β U * Real.exp (τ * ψ V U) ∂(linkHaar4D G Nf)

/-- **`LWED1a` (`wholeDialledOneRungWeight_pos`).**
    Positivity of `wholeDialledOneRungWeight` at every coarse field `V` and dial `τ`. -/
theorem wholeDialledOneRungWeight_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ψ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ} (V : Link4D Nc → G)
    (hψ : Continuous (ψ V)) (τ : ℝ) :
    0 < wholeDialledOneRungWeight s a β ψ τ V := by
  unfold wholeDialledOneRungWeight
  have hcont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β U * Real.exp (τ * ψ V U) :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul
      (Real.continuous_exp.comp (continuous_const.mul hψ))
  exact integral_pos_linkHaar G hcont fun U ↦
    mul_pos (mul_pos (stapledBlockKer_pos G hs a U V) (wilsonBoltzmann4D_pos s β U))
      (Real.exp_pos _)

/-- **`LWED1b` (`neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy`).**
    Exact bridge identifying `-log (wholeDialledOneRungWeight)` with Root 995's `haarFreeEnergy`
    of `-log (stapledBlockKer * wilsonBoltzmann4D) - τ * ψ V`. -/
theorem neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (ψ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ) (τ : ℝ) (V : Link4D Nc → G) :
    -Real.log (wholeDialledOneRungWeight s a β ψ τ V) =
      haarFreeEnergy (fun U : Link4D Nf → G ↦
        -Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          wilsonBoltzmann4D s β U) - τ * ψ V U) := by
  unfold wholeDialledOneRungWeight haarFreeEnergy
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have hpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
    mul_pos (stapledBlockKer_pos G hs a U V) (wilsonBoltzmann4D_pos s β U)
  have hneg : -(-Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
      wilsonBoltzmann4D s β U) - τ * ψ V U) =
      Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β U) + τ * ψ V U := by ring
  rw [hneg, Real.exp_add, Real.exp_log hpos]

/-- **`LWED1c` (`hasDerivAt_log_wholeDialledOneRungWeight_zero`).**
    At `τ = 0`, the dial derivative of `log (wholeDialledOneRungWeight s a β ψ τ V)` is the
    one-rung fibre mean `softFibreMean` of the whole regional observable `ψ V`. -/
theorem hasDerivAt_log_wholeDialledOneRungWeight_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ψ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ} (V : Link4D Nc → G)
    (hψ : Continuous (ψ V)) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (wholeDialledOneRungWeight s a β ψ τ V))
      (softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (ψ V)) 0 := by
  set S₀ : (Link4D Nf → G) → ℝ := fun U ↦
    Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U)
  have hBW_cont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hBW_pos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
    fun U ↦ mul_pos (stapledBlockKer_pos G hs a U V) (wilsonBoltzmann4D_pos s β U)
  have hS₀ : Continuous S₀ := hBW_cont.log fun U ↦ (hBW_pos U).ne'
  have hd := hasDerivAt_log_expZ_tilt G hS₀ hψ 0
  have hfun : (fun τ : ℝ ↦ Real.log (expZ G (fun U ↦ S₀ U + τ * ψ V U))) =
      fun τ : ℝ ↦ Real.log (wholeDialledOneRungWeight s a β ψ τ V) := by
    funext τ
    unfold expZ wholeDialledOneRungWeight
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [S₀]
    rw [Real.exp_add, Real.exp_log (hBW_pos U)]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  unfold expMean expZ softFibreMean ymExpect4D
  simp only [zero_mul, add_zero]
  have hnum : (∫ U : Link4D Nf → G, Real.exp (S₀ U) * ψ V U ∂(linkHaar4D G Nf)) =
      ∫ U : Link4D Nf → G,
        wilsonBoltzmann4D s β U *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ψ V U) ∂(linkHaar4D G Nf) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [S₀]
    rw [Real.exp_log (hBW_pos U)]
    ring
  have hden : (∫ U : Link4D Nf → G, Real.exp (S₀ U) ∂(linkHaar4D G Nf)) =
      ∫ U : Link4D Nf → G,
        wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V ∂(linkHaar4D G Nf) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [S₀]
    rw [Real.exp_log (hBW_pos U), mul_comm]
  have hZ : 0 < wilsonPartition4D G s β Nf := wilsonPartition4D_pos G hs β Nf
  rw [hnum, hden]
  field_simp [hZ.ne']

/-- **`LWED1d` (`hasDerivAt_secondDiff_neg_log_dialledCoarseWeight_zero`).**
    Across any `r`-rung `iterTrajBoltzmann` ladder (Root 981), differentiating the three-point
    second difference of `-log (dialledCoarseWeight)` in the dial `τ` at `τ = 0` yields the
    negative second difference of `pinnedBlock` across `(Vp, Vm, V)`. -/
theorem hasDerivAt_secondDiff_neg_log_dialledCoarseWeight_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (Vp Vm V : Link4D Nc → G) :
    HasDerivAt
      (fun τ : ℝ ↦
        -Real.log (dialledCoarseWeight s aSeq β Nc r φ τ Vp) +
        -Real.log (dialledCoarseWeight s aSeq β Nc r φ τ Vm) -
        2 * (-Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V)))
      (2 * pinnedBlock s aSeq β Nc r φ V -
        pinnedBlock s aSeq β Nc r φ Vp -
        pinnedBlock s aSeq β Nc r φ Vm) 0 := by
  have hp := (hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc r hφ Vp).neg
  have hm := (hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc r hφ Vm).neg
  have h0 := ((hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc r hφ V).neg).const_mul 2
  refine ((hp.add hm).sub h0).congr_deriv ?_
  ring

/-- **`LWED1e` (`wholeDialled_secondDifference_le_of_coMovingLift`).**
    Real-lattice upper bound on the second difference of `-log (wholeDialledOneRungWeight)` at
    every dial `τ` along ANY Haar-preserving co-moving fine moves `(Tp, Tm)` (Root 998 `SDS0`),
    with zero chart face terms. -/
theorem wholeDialled_secondDifference_le_of_coMovingLift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ψ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ}
    (Vp Vm V : Link4D Nc → G)
    (hψp : Continuous (ψ Vp)) (hψm : Continuous (ψ Vm)) (hψ : Continuous (ψ V))
    {Tp Tm : (Link4D Nf → G) → (Link4D Nf → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hTm : MeasurePreserving Tm (linkHaar4D G Nf) (linkHaar4D G Nf)) (τ : ℝ) :
    let Φ_of := fun (W : Link4D Nc → G) (U : Link4D Nf → G) ↦
      -Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U W *
        wilsonBoltzmann4D s β U) - τ * ψ W U
    (-Real.log (wholeDialledOneRungWeight s a β ψ τ Vp)) +
      (-Real.log (wholeDialledOneRungWeight s a β ψ τ Vm)) -
      2 * (-Real.log (wholeDialledOneRungWeight s a β ψ τ V)) ≤
      haarFibreMean (Φ_of V)
        (fun U ↦ Φ_of Vp (Tp U) + Φ_of Vm (Tm U) - 2 * Φ_of V U) := by
  intro Φ_of
  have hcont_Φ : ∀ {W : Link4D Nc → G}, Continuous (ψ W) → Continuous (Φ_of W) :=
    fun {W} hW ↦ by
      dsimp only [Φ_of]
      have hBW : Continuous fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U W * wilsonBoltzmann4D s β U :=
        (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a W).mul
          (continuous_wilsonBoltzmann4D G hs β)
      have hpos : ∀ U : Link4D Nf → G,
          0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U W * wilsonBoltzmann4D s β U :=
        fun U ↦ mul_pos (stapledBlockKer_pos G hs a U W) (wilsonBoltzmann4D_pos s β U)
      exact ((hBW.log fun U ↦ (hpos U).ne').neg).sub (continuous_const.mul hW)
  rw [neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy hs a β ψ τ Vp,
    neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy hs a β ψ τ Vm,
    neg_log_wholeDialledOneRungWeight_eq_haarFreeEnergy hs a β ψ τ V]
  exact haarFreeEnergy_secondDifference_le_of_lift hTpc hTmc hTp hTm
    (hcont_Φ hψp) (hcont_Φ hψm) (hcont_Φ hψ)

private lemma one_sub_cos_sandwich (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hhalf : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : x = 2 * (x / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hup : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsin_tay : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
    intro u hu
    let g : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
    let g' : ℝ → ℝ := fun t ↦ Real.cos t - 1 + t ^ 2 / 2
    have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (t ^ 2 / 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
        ring
      have hsub := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub hp3)
      refine hsub.congr_deriv ?_
      dsimp only [g']
      ring
    have hg'_nn : ∀ t : ℝ, 0 ≤ g' t := fun t ↦ by
      dsimp only [g']
      have hh : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have h2 : t = 2 * (t / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have hs : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      linarith
    rcases hu.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hg_d t)
      have hc_nn := hg'_nn c
      have hpos : 0 < u - 0 := by linarith
      rw [eq_div_iff hpos.ne'] at hc_eq
      have hg0 : g 0 = 0 := by simp [g]
      dsimp only [g] at hg0 hc_eq
      nlinarith
  have hlo : x ^ 2 / 2 - x ^ 4 / 24 ≤ 2 * Real.sin (x / 2) ^ 2 := by
    set u : ℝ := |x| / 2
    have hu_nn : 0 ≤ u := by positivity
    have hsin_eq : Real.sin (x / 2) ^ 2 = Real.sin u ^ 2 := by
      rcases le_total 0 x with hx | hx
      · dsimp only [u]
        rw [abs_of_nonneg hx]
      · have hneg : x / 2 = -u := by dsimp only [u]; rw [abs_of_nonpos hx]; ring
        rw [hneg, Real.sin_neg, neg_sq]
    have hu_sq : x ^ 2 = 4 * u ^ 2 := by
      dsimp only [u]
      have ha : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hu_p4 : x ^ 4 = 16 * u ^ 4 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (4 * u ^ 2) ^ 2 := by rw [hu_sq]
        _ = 16 * u ^ 4 := by ring
    rw [hsin_eq, hu_sq, hu_p4]
    rcases le_or_gt (u - u ^ 3 / 6) 0 with hcase | hcase
    · have h1 : 0 ≤ 2 * Real.sin u ^ 2 := by positivity
      nlinarith [hu_nn]
    · have hst := hsin_tay u hu_nn
      have hsq : (u - u ^ 3 / 6) ^ 2 ≤ Real.sin u ^ 2 :=
        pow_le_pow_left₀ hcase.le hst 2
      have h6 : 0 ≤ u ^ 6 := pow_nonneg hu_nn 6
      nlinarith
  rw [hhalf]
  exact ⟨hlo, by linarith⟩

/-- **`LWED1f` (`sixteen_subSquares_quarterAngle_symanzik_share`).**
    Exact 4D `2 ^ 4` (`16` sub-square) classical share and fourth-order Symanzik bound (`PoC-1`):
    1. `16 * ((1 / 16) * Q) = Q` identically on quadratic forms,
    2. Each quarter-angle sub-square satisfies
       `|(1 - cos(θ / 4)) - (1 / 16) * (1 - cos θ)| ≤ θ ^ 4 / 384`, and
    3. Summing all `16` sub-squares matches the coarse square deficit within `θ ^ 4 / 24`. -/
theorem sixteen_subSquares_quarterAngle_symanzik_share (Q θ : ℝ) :
    (16 : ℝ) * ((1 / 16 : ℝ) * Q) = Q ∧
    |(1 - Real.cos (θ / 4)) - (1 / 16 : ℝ) * (1 - Real.cos θ)| ≤ θ ^ 4 / 384 ∧
    |(16 : ℝ) * (1 - Real.cos (θ / 4)) - (1 - Real.cos θ)| ≤ θ ^ 4 / 24 := by
  obtain ⟨hlo1, hhi1⟩ := one_sub_cos_sandwich θ
  obtain ⟨hlo4, hhi4⟩ := one_sub_cos_sandwich (θ / 4)
  have h1 : |(1 - Real.cos (θ / 4)) - (1 / 16 : ℝ) * (1 - Real.cos θ)| ≤ θ ^ 4 / 384 := by
    have hp4 : 0 ≤ θ ^ 4 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h16 : |(16 : ℝ) * (1 - Real.cos (θ / 4)) - (1 - Real.cos θ)| ≤ θ ^ 4 / 24 := by
    have heq : (16 : ℝ) * (1 - Real.cos (θ / 4)) - (1 - Real.cos θ) =
        16 * ((1 - Real.cos (θ / 4)) - (1 / 16 : ℝ) * (1 - Real.cos θ)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  exact ⟨by ring, h1, h16⟩

/-! ## Section 2 (`LWED2`): Two-Ladder `blockAlong` Base-Weight Comparison & `B3` Endpoints -/

/-- Constant expectation under `expMean G S`. -/
theorem expMean_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (c : ℝ) :
    expMean G S (fun _ ↦ c) = c := by
  have hZ : 0 < expZ G S := expZ_pos G hS
  unfold expMean expZ
  rw [MeasureTheory.integral_mul_const]
  exact mul_div_cancel_left₀ c hZ.ne'

/-- Linearity `expMean G S (F₁ + F₂) = expMean G S F₁ + expMean G S F₂`. -/
theorem expMean_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S F₁ F₂ : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    expMean G S (fun V ↦ F₁ V + F₂ V) = expMean G S F₁ + expMean G S F₂ := by
  have he : Continuous fun V : Link4D N → G ↦ Real.exp (S V) := Real.continuous_exp.comp hS
  have i1 : Integrable (fun V ↦ Real.exp (S V) * F₁ V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (he.mul hF₁)
  have i2 : Integrable (fun V ↦ Real.exp (S V) * F₂ V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (he.mul hF₂)
  unfold expMean
  have hdist : (fun V : Link4D N → G ↦ Real.exp (S V) * (F₁ V + F₂ V)) =
      fun V ↦ Real.exp (S V) * F₁ V + Real.exp (S V) * F₂ V := funext fun _ ↦ by ring
  rw [hdist, MeasureTheory.integral_add i1 i2, add_div]

/-- Sup bound `|expMean G S F| ≤ B` whenever `|F V| ≤ B` everywhere. -/
theorem expMean_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S F : (Link4D N → G) → ℝ} (hS : Continuous S) (hF : Continuous F)
    {B : ℝ} (hB : ∀ V : Link4D N → G, |F V| ≤ B) :
    |expMean G S F| ≤ B := by
  have hZ : 0 < expZ G S := expZ_pos G hS
  have he : Continuous fun V : Link4D N → G ↦ Real.exp (S V) := Real.continuous_exp.comp hS
  have iF : Integrable (fun V ↦ Real.exp (S V) * F V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (he.mul hF)
  have iB : Integrable (fun V ↦ Real.exp (S V) * B) (linkHaar4D G N) :=
    (integrable_continuous_linkHaar4D G he).mul_const B
  have iNB : Integrable (fun V ↦ Real.exp (S V) * (-B)) (linkHaar4D G N) :=
    (integrable_continuous_linkHaar4D G he).mul_const (-B)
  have hup := integral_mono iF iB fun V ↦
    mul_le_mul_of_nonneg_left (abs_le.mp (hB V)).2 (Real.exp_pos _).le
  have hlo := integral_mono iNB iF fun V ↦
    mul_le_mul_of_nonneg_left (abs_le.mp (hB V)).1 (Real.exp_pos _).le
  rw [MeasureTheory.integral_mul_const] at hup hlo
  have hZ_def : (∫ a : Link4D N → G, Real.exp (S a) ∂(linkHaar4D G N)) = expZ G S := rfl
  rw [hZ_def] at hup hlo
  unfold expMean
  rw [abs_le, le_div_iff₀ hZ, div_le_iff₀ hZ]
  exact ⟨by linarith, by linarith⟩

/-- **`LWED2a` (`logPairDefect_sub_abs_le_of_bulkCancelled_osc`).**
    Two-sided perturbation bound on `logPairDefect` across `(boxHalf4D M₀, boxFull4D M₀)`: when
    `Rh V = 8 * M₀ ^ 4 * c₀ + r_h V` and `Rf V = 16 * M₀ ^ 4 * c₀ + r_f V` with `|r_h V| ≤ δ_osc`
    and `|r_f V| ≤ δ_osc`, the bulk constant `c₀` cancels identically (`2 * 8 - 16 = 0`) and
    `|logPairDefect (S + R) - logPairDefect S| ≤ 3 * δ_osc`. -/
theorem logPairDefect_sub_abs_le_of_bulkCancelled_osc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M₀ : ℕ} [NeZero M₀]
    {Sh Rh r_h : (Link4D (boxHalf4D M₀) → G) → ℝ}
    {Sf Rf r_f : (Link4D (boxFull4D M₀) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hr_h : Continuous r_h)
    (hSf : Continuous Sf) (hRf : Continuous Rf) (hr_f : Continuous r_f)
    (c₀ : ℝ) {δ_osc : ℝ}
    (hRh_eq : ∀ V, Rh V = 8 * (M₀ : ℝ) ^ 4 * c₀ + r_h V)
    (hRf_eq : ∀ V, Rf V = 16 * (M₀ : ℝ) ^ 4 * c₀ + r_f V)
    (hb_h : ∀ V, |r_h V| ≤ δ_osc) (hb_f : ∀ V, |r_f V| ≤ δ_osc) :
    |logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) -
      logPairDefect G Sh Sf| ≤ 3 * δ_osc := by
  let g : ℝ → ℝ := tiltPairDefect G Sh Rh Sf Rf
  let g' : ℝ → ℝ := tiltPairSlope G Sh Rh Sf Rf
  have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    fun t ↦ hasDerivAt_tiltPairDefect G hSh hRh hSf hRf t
  have hg_c : ContinuousOn g (Set.Icc 0 1) :=
    fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt
  obtain ⟨t_star, _, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_c
    (fun t _ ↦ hg_d t)
  rw [sub_zero, div_one] at hslope
  have hg0 : g 0 = logPairDefect G Sh Sf := tiltPairDefect_zero G Sh Rh Sf Rf
  have hg1 : g 1 = logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) :=
    tiltPairDefect_one G Sh Rh Sf Rf
  have hSht : Continuous fun V : Link4D (boxHalf4D M₀) → G ↦ Sh V + t_star * Rh V :=
    hSh.add (continuous_const.mul hRh)
  have hSft : Continuous fun V : Link4D (boxFull4D M₀) → G ↦ Sf V + t_star * Rf V :=
    hSf.add (continuous_const.mul hRf)
  have hEh : expMean G (fun V ↦ Sh V + t_star * Rh V) Rh =
      8 * (M₀ : ℝ) ^ 4 * c₀ + expMean G (fun V ↦ Sh V + t_star * Rh V) r_h := by
    have hRh_fun : Rh = fun V ↦ (8 * (M₀ : ℝ) ^ 4 * c₀) + r_h V := funext hRh_eq
    calc expMean G (fun V ↦ Sh V + t_star * Rh V) Rh
        = expMean G (fun V ↦ Sh V + t_star * Rh V)
            (fun V ↦ (8 * (M₀ : ℝ) ^ 4 * c₀) + r_h V) := by rw [← hRh_fun]
      _ = 8 * (M₀ : ℝ) ^ 4 * c₀ + expMean G (fun V ↦ Sh V + t_star * Rh V) r_h := by
          rw [expMean_add G hSht continuous_const hr_h, expMean_const G hSht]
  have hEf : expMean G (fun V ↦ Sf V + t_star * Rf V) Rf =
      16 * (M₀ : ℝ) ^ 4 * c₀ + expMean G (fun V ↦ Sf V + t_star * Rf V) r_f := by
    have hRf_fun : Rf = fun V ↦ (16 * (M₀ : ℝ) ^ 4 * c₀) + r_f V := funext hRf_eq
    calc expMean G (fun V ↦ Sf V + t_star * Rf V) Rf
        = expMean G (fun V ↦ Sf V + t_star * Rf V)
            (fun V ↦ (16 * (M₀ : ℝ) ^ 4 * c₀) + r_f V) := by rw [← hRf_fun]
      _ = 16 * (M₀ : ℝ) ^ 4 * c₀ + expMean G (fun V ↦ Sf V + t_star * Rf V) r_f := by
          rw [expMean_add G hSft continuous_const hr_f, expMean_const G hSft]
  have hcancel : g' t_star =
      2 * expMean G (fun V ↦ Sh V + t_star * Rh V) r_h -
        expMean G (fun V ↦ Sf V + t_star * Rf V) r_f := by
    dsimp only [g', tiltPairSlope]
    rw [hEh, hEf]
    ring
  have habs_h := abs_le.mp (expMean_abs_le G hSht hr_h hb_h)
  have habs_f := abs_le.mp (expMean_abs_le G hSft hr_f hb_f)
  rw [← hg1, ← hg0, ← hslope, hcancel, abs_le]
  constructor <;> linarith

/-- **`LWED2b` (`twoLadder_swapDefect4D_diff_le_of_baseLogRatio`).**
    Real-lattice two-ladder comparison (`PoC-2` / Task `B3` mechanism): comparing `as₀` (length
    `r`, from `(b, 2 ^ r * M₀)`) and `as₁` (length `r + 1`, from `(β', 2 * (2 ^ r * M₀))`) down to
    the same base box `M₀`, a bulk-cancelled base log-weight difference bounded by `δ_osc` bounds
    `|swapDefect4D G s β' (2 * (2 ^ r * M₀)) - swapDefect4D G s b (2 ^ r * M₀)| ≤ 3 * δ_osc`. -/
theorem twoLadder_swapDefect4D_diff_le_of_baseLogRatio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    {M₀ : ℕ} [NeZero M₀] (r : ℕ)
    (as₀ as₁ : List ℝ) (hlen₀ : as₀.length = r) (hlen₁ : as₁.length = r + 1)
    {b β' : ℝ} (hb : 0 ≤ b) (hβ' : 0 ≤ β')
    {r_h : (Link4D (boxHalf4D M₀) → G) → ℝ} {r_f : (Link4D (boxFull4D M₀) → G) → ℝ}
    (hr_h : Continuous r_h) (hr_f : Continuous r_f)
    (c₀ : ℝ) {δ_osc : ℝ}
    (hlog_h : ∀ V : Link4D (boxHalf4D M₀) → G,
      Real.log ((blockAlong G hs as₁ (wilsonTheory G hs β') M₀).half V) -
        Real.log ((blockAlong G hs as₀ (wilsonTheory G hs b) M₀).half V) =
        8 * (M₀ : ℝ) ^ 4 * c₀ + r_h V)
    (hlog_f : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.log ((blockAlong G hs as₁ (wilsonTheory G hs β') M₀).full V) -
        Real.log ((blockAlong G hs as₀ (wilsonTheory G hs b) M₀).full V) =
        16 * (M₀ : ℝ) ^ 4 * c₀ + r_f V)
    (hb_h : ∀ V, |r_h V| ≤ δ_osc) (hb_f : ∀ V, |r_f V| ≤ δ_osc) :
    have : NeZero (2 * (2 ^ r * M₀)) :=
      ⟨Nat.mul_ne_zero two_ne_zero
        (Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M₀))⟩
    |swapDefect4D G s β' (2 * (2 ^ r * M₀)) - swapDefect4D G s b (2 ^ r * M₀)| ≤
      3 * δ_osc := by
  have : NeZero (2 ^ r * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M₀)⟩
  have : NeZero (2 * (2 ^ r * M₀)) :=
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 ^ r * M₀))⟩
  set P := blockAlong G hs as₀ (wilsonTheory G hs b) M₀
  set Q := blockAlong G hs as₁ (wilsonTheory G hs β') M₀
  have hP_pos := posTheory_blockAlong G hs as₀ (posTheory_wilsonTheory G hs b) M₀
  have hQ_pos := posTheory_blockAlong G hs as₁ (posTheory_wilsonTheory G hs β') M₀
  have hPh_c : Continuous fun V ↦ Real.log (P.half V) := P.half_cont.log fun V ↦ (hP_pos.1 V).ne'
  have hPf_c : Continuous fun V ↦ Real.log (P.full V) := P.full_cont.log fun V ↦ (hP_pos.2 V).ne'
  have hQh_c : Continuous fun V ↦ Real.log (Q.half V) := Q.half_cont.log fun V ↦ (hQ_pos.1 V).ne'
  have hQf_c : Continuous fun V ↦ Real.log (Q.full V) := Q.full_cont.log fun V ↦ (hQ_pos.2 V).ne'
  have he0 : pairDefect G P = swapDefect4D G s b (2 ^ r * M₀) := by
    have h1 := (theoryDefect_blockAlong G hs as₀ (wilsonTheory G hs b) M₀).trans
      (theoryDefect_wilsonTheory G hs hb (2 ^ as₀.length * M₀))
    change pairDefect G P = swapDefect4D G s b (2 ^ as₀.length * M₀) at h1
    simpa only [hlen₀] using h1
  have he1 : pairDefect G Q = swapDefect4D G s β' (2 * (2 ^ r * M₀)) := by
    have h1 := (theoryDefect_blockAlong G hs as₁ (wilsonTheory G hs β') M₀).trans
      (theoryDefect_wilsonTheory G hs hβ' (2 ^ as₁.length * M₀))
    have hlen_eq : 2 ^ as₁.length * M₀ = 2 * (2 ^ r * M₀) := by
      rw [hlen₁, pow_succ]
      ring
    change pairDefect G Q = swapDefect4D G s β' (2 ^ as₁.length * M₀) at h1
    simpa only [hlen_eq] using h1
  have hlogP := pairDefect_eq_logPairDefect G P hP_pos.1 hP_pos.2
  have hlogQ := pairDefect_eq_logPairDefect G Q hQ_pos.1 hQ_pos.2
  have hsum_h : (fun V ↦ Real.log (Q.half V)) =
      fun V ↦ Real.log (P.half V) + (Real.log (Q.half V) - Real.log (P.half V)) :=
    funext fun _ ↦ by ring
  have hsum_f : (fun V ↦ Real.log (Q.full V)) =
      fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V)) :=
    funext fun _ ↦ by ring
  rw [← he0, ← he1, hlogP, hlogQ, hsum_h, hsum_f]
  exact logPairDefect_sub_abs_le_of_bulkCancelled_osc G hPh_c (hQh_c.sub hPh_c) hr_h
    hPf_c (hQf_c.sub hPf_c) hr_f c₀ hlog_h hlog_f hb_h hb_f

/-- **`LWED2c` (`twoLadder_swapDefect4D_endpoints_of_baseTilt_and_rem`).**
    Task `B3` endpoint deduction on `2 * (2 ^ r * M₀)` from base-pair tilt ordering plus
    `3 * δ_osc` log-ratio remainder:
    1. If a disordered-tilted intermediate pair `P_lo` on `M₀` has `pairDefect G P_lo ≤
       1 / 80 - 3 * δ_lo` and `Q_lo = blockAlong as₁ (wilsonTheory β_lo) M₀` is within
       `3 * δ_lo` of `P_lo`, then `swapDefect4D G s β_lo (2 * (2 ^ r * M₀)) ≤ 1 / 80`.
    2. If an ordered-tilted intermediate pair `P_hi` on `M₀` has `1 / 80 + 3 * δ_hi <
       pairDefect G P_hi` and `Q_hi = blockAlong as₁ (wilsonTheory β') M₀` is within
       `3 * δ_hi` of `P_hi`, then `1 / 80 < swapDefect4D G s β' (2 * (2 ^ r * M₀))`. -/
theorem twoLadder_swapDefect4D_endpoints_of_baseTilt_and_rem
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    {M₀ : ℕ} [NeZero M₀] (r : ℕ)
    (as₁ : List ℝ) (hlen₁ : as₁.length = r + 1)
    {β' : ℝ} (hβ' : 0 ≤ β')
    (P_ref : BoxPair G M₀)
    (hPh : ∀ V, 0 < P_ref.half V) (hPf : ∀ V, 0 < P_ref.full V)
    {r_h : (Link4D (boxHalf4D M₀) → G) → ℝ} {r_f : (Link4D (boxFull4D M₀) → G) → ℝ}
    (hr_h : Continuous r_h) (hr_f : Continuous r_f)
    (c₀ : ℝ) {δ_osc : ℝ}
    (hlog_h : ∀ V : Link4D (boxHalf4D M₀) → G,
      Real.log ((blockAlong G hs as₁ (wilsonTheory G hs β') M₀).half V) -
        Real.log (P_ref.half V) = 8 * (M₀ : ℝ) ^ 4 * c₀ + r_h V)
    (hlog_f : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.log ((blockAlong G hs as₁ (wilsonTheory G hs β') M₀).full V) -
        Real.log (P_ref.full V) = 16 * (M₀ : ℝ) ^ 4 * c₀ + r_f V)
    (hb_h : ∀ V, |r_h V| ≤ δ_osc) (hb_f : ∀ V, |r_f V| ≤ δ_osc) :
    have : NeZero (2 * (2 ^ r * M₀)) :=
      ⟨Nat.mul_ne_zero two_ne_zero
        (Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M₀))⟩
    |swapDefect4D G s β' (2 * (2 ^ r * M₀)) - pairDefect G P_ref| ≤ 3 * δ_osc ∧
    (pairDefect G P_ref ≤ 1 / 80 - 3 * δ_osc →
      swapDefect4D G s β' (2 * (2 ^ r * M₀)) ≤ 1 / 80) ∧
    (1 / 80 + 3 * δ_osc < pairDefect G P_ref →
      1 / 80 < swapDefect4D G s β' (2 * (2 ^ r * M₀))) := by
  have : NeZero (2 ^ r * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M₀)⟩
  have : NeZero (2 * (2 ^ r * M₀)) :=
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 ^ r * M₀))⟩
  set Q := blockAlong G hs as₁ (wilsonTheory G hs β') M₀
  have hQ_pos := posTheory_blockAlong G hs as₁ (posTheory_wilsonTheory G hs β') M₀
  have hPh_c : Continuous fun V ↦ Real.log (P_ref.half V) := P_ref.half_cont.log fun V ↦ (hPh V).ne'
  have hPf_c : Continuous fun V ↦ Real.log (P_ref.full V) := P_ref.full_cont.log fun V ↦ (hPf V).ne'
  have hQh_c : Continuous fun V ↦ Real.log (Q.half V) := Q.half_cont.log fun V ↦ (hQ_pos.1 V).ne'
  have hQf_c : Continuous fun V ↦ Real.log (Q.full V) := Q.full_cont.log fun V ↦ (hQ_pos.2 V).ne'
  have he1 : pairDefect G Q = swapDefect4D G s β' (2 * (2 ^ r * M₀)) := by
    have h1 := (theoryDefect_blockAlong G hs as₁ (wilsonTheory G hs β') M₀).trans
      (theoryDefect_wilsonTheory G hs hβ' (2 ^ as₁.length * M₀))
    have hlen_eq : 2 ^ as₁.length * M₀ = 2 * (2 ^ r * M₀) := by
      rw [hlen₁, pow_succ]
      ring
    change pairDefect G Q = swapDefect4D G s β' (2 ^ as₁.length * M₀) at h1
    simpa only [hlen_eq] using h1
  have hlogP := pairDefect_eq_logPairDefect G P_ref hPh hPf
  have hlogQ := pairDefect_eq_logPairDefect G Q hQ_pos.1 hQ_pos.2
  have hsum_h : (fun V ↦ Real.log (Q.half V)) =
      fun V ↦ Real.log (P_ref.half V) + (Real.log (Q.half V) - Real.log (P_ref.half V)) :=
    funext fun _ ↦ by ring
  have hsum_f : (fun V ↦ Real.log (Q.full V)) =
      fun V ↦ Real.log (P_ref.full V) + (Real.log (Q.full V) - Real.log (P_ref.full V)) :=
    funext fun _ ↦ by ring
  have hdiff : |swapDefect4D G s β' (2 * (2 ^ r * M₀)) - pairDefect G P_ref| ≤ 3 * δ_osc := by
    rw [← he1, hlogP, hlogQ, hsum_h, hsum_f]
    exact logPairDefect_sub_abs_le_of_bulkCancelled_osc G hPh_c (hQh_c.sub hPh_c) hr_h
      hPf_c (hQf_c.sub hPf_c) hr_f c₀ hlog_h hlog_f hb_h hb_f
  have habs := abs_le.mp hdiff
  exact ⟨hdiff, fun hle ↦ by linarith, fun hgt ↦ by linarith⟩

/-! ## Section 3 (`LWED3`): Odd-Side Rung Arithmetic Bed & Dyadic Finish-Line Master Welds -/

/-- **`LWED3a` (`odd_side_no_positive_rung_ladder`).**
    Odd-side arithmetic bed (`PoC-3`): no odd side `2 * k + 1` equals `2 ^ (r + 1) * M` or
    `scaleBox4D (r + 1) (boxHalf4D M) 0`, proving why a two-ladder proof of `S1` with `r + 1 ≥ 1`
    rungs requires dyadic sides `2 ^ m * M₀` rather than all `N : ℕ`. -/
theorem odd_side_no_positive_rung_ladder (k r M : ℕ) :
    2 * k + 1 ≠ 2 ^ (r + 1) * M ∧
    scaleBox4D (r + 1) (boxHalf4D M) 0 ≠ 2 * k + 1 := by
  have h1 : 2 * k + 1 ≠ 2 ^ (r + 1) * M := by
    intro heq
    have h2 : 2 ^ (r + 1) * M = 2 * (2 ^ r * M) := by
      rw [pow_succ]
      ring
    rw [h2] at heq
    omega
  refine ⟨h1, ?_⟩
  intro heq
  rw [scaleBox4D_apply] at heq
  change 2 ^ (r + 1) * M = 2 * k + 1 at heq
  exact h1 heq.symm

/-- Dyadic-ladder form of Task `B3`'s `hend` (`S1`): asks the two endpoint bounds **exclusively** on
    dyadic sides `N_m = 2 ^ m * M₀` at ladder heights `m ≥ r_min` (where `N_m` always has `m` rungs
    down to the fixed base box `M₀`). -/
def DyadicLadderEndpointBoundsAboveHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    (M₀ : ℕ) [NeZero M₀] (r_min : ℕ) (C_rem : ℝ) : Prop :=
  ∀ m : ℕ, r_min ≤ m →
    have : NeZero (2 ^ m * M₀) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero m two_ne_zero) (NeZero.ne M₀)⟩
    have : NeZero (2 * (2 ^ m * M₀)) :=
      ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 ^ m * M₀))⟩
    uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L (2 ^ m * M₀) →
    let b := lastColdOf G L (2 ^ m * M₀)
    let Δ₂ := caswellJonesDyadicIncrement F_sc b
    swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * (2 ^ m * M₀)) ≤
      1 / 80 ∧
    ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
      1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * (2 ^ m * M₀))

/-- Every all-`N` `hend` trivially implies `DyadicLadderEndpointBoundsAboveHyp` at any `r_min`. -/
theorem dyadicLadderEndpoints_of_allSides_hend
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    (M₀ : ℕ) [NeZero M₀] (r_min : ℕ) (C_rem : ℝ)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F_sc b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    DyadicLadderEndpointBoundsAboveHyp L F_sc M₀ r_min C_rem :=
  fun m _ ↦ by
    have : NeZero (2 ^ m * M₀) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero m two_ne_zero) (NeZero.ne M₀)⟩
    exact hend (2 ^ m * M₀)

/-- **`LWED3b` (`clayComplete4D_of_dyadicLadderEndpoints_anchor_and_rungTerms`).**
    Dyadic finish-line weld (`FEB3'`): inhabits all four Clay-complete 4D structures from
    `DyadicLadderEndpointBoundsAboveHyp` (asking `S1` ONLY on `2 ^ m * M₀` at `m ≥ r_min`), one
    dyadic anchor `m_anchor` at or above `uvTwoLoopEntranceThreshold` (`S2`), `S3'`
    (`RungTermsAlongReadSchedulesHyp`), and `S4` to `S7`. -/
theorem clayComplete4D_of_dyadicLadderEndpoints_anchor_and_rungTerms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {r_min m_anchor : ℕ} {C_rem : ℝ}
    (hanchor :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hend_dyad :
      DyadicLadderEndpointBoundsAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ r_min C_rem)
    (hrung :
      RungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀_pos
  set m_anc := max m_anchor r_min
  have hm_anc_ge : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
      dyadicLastColdSchedule G L M₀ m_anc :=
    hanchor.trans (hmono (le_max_left m_anchor r_min))
  obtain ⟨huv_pos, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L.repDim C_rem
  have hstep_invSq : ∀ m ≥ m_anc,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ) := by
    intro m hm
    have hm_rmin : r_min ≤ m := (le_max_right m_anchor r_min).trans hm
    have hLm_ge : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
        dyadicLastColdSchedule G L M₀ m := hm_anc_ge.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have : NeZero N_m := ⟨Nat.mul_ne_zero (pow_ne_zero m two_ne_zero) (NeZero.ne M₀)⟩
    have h1pow : dyadicLastColdSchedule G L M₀ m = lastColdOf G L N_m := rfl
    have h2pow : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    obtain ⟨hlo, hhi⟩ := hend_dyad m hm_rmin hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_endpoint_defects L F_sc rfl hlo hhi
    dsimp only at hsand ⊢
    rwa [h2pow, h1pow]
  have hanc_c1 : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anc :=
    hc₁_le.trans hm_anc_ge
  have hanc_uv :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anc) ^ (2 : ℕ) := by
    have hsq : (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) ^ (2 : ℕ) ≤
        (dyadicLastColdSchedule G L M₀ m_anc) ^ (2 : ℕ) :=
      pow_le_pow_left₀ huv_pos.le hm_anc_ge 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hc1_pos : 0 < faithfulOneLoopSlope F_sc := by
        unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
      nlinarith
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  obtain ⟨hunb, ⟨Λ, ⟨hΛ_pos, hhasymp⟩, _⟩⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀_pos
      hanc_c1 hanc_uv hstep_invSq
  have htend_lc : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀_pos).mp hunb
  unfold RungTermsAlongReadSchedulesHyp at hrung
  refine clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_hpyr_large L hfaith hℓ
    htend_lc hΛ_pos hhasymp ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungTerms _ (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`LWED3c` (`clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_rungTerms`).**
    Variant taking any one box `N₁ > 0` strictly above `uvTwoLoopEntranceThreshold` (`S2` with
    `M₀ ≥ 13728`) together with `DyadicLadderEndpointBoundsAboveHyp` (`S1` on `2 ^ m * M₀` only,
    without calling `hend` at arbitrary non-dyadic `N₁`). -/
theorem clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_rungTerms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (hM₀_ge : 13728 ≤ M₀)
    {r_min N₁ : ℕ} (hN₁ : 0 < N₁) {C_rem : ℝ}
    (hbox_gt :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem < lastColdOf G L N₁)
    (hend_dyad :
      DyadicLadderEndpointBoundsAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ r_min C_rem)
    (hrung :
      RungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have : NeZero N₁ := ⟨hN₁.ne'⟩
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  obtain ⟨hdob_pos, hdob_win, _, _⟩ := simple_dobrushin_cold_window G L
  have hcold_dob : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq)
      (dobrushinColdCeiling L.repDim) :=
    ⟨M₀, hM₀_pos, (hdob_win hdob_pos.le le_rfl).2 hM₀_ge⟩
  have hcross := compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) C_rem hN₁ hbox_gt
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_compactWindow_coldGain L hM₀_pos hcold_dob _ hcross
  exact clayComplete4D_of_dyadicLadderEndpoints_anchor_and_rungTerms L hfaith hℓ
    hm_anchor hend_dyad hrung hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
