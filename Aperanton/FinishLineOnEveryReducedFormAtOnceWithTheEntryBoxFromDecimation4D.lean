/-
  Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
  The grounded theory with the gap log (20 / 17) / ℓ_conf from every reduced form on file taken
  at once, each asked only along the cold faithful two-loop schedules: one cold sequence of
  couplings in the place of the first two statements, the two products of one sign in the place
  of the third, the floor of Wilson's own four-point cumulant in the place of the fourth, the
  test-free midpoint statement in the place of the fifth, the two-loop matching of Wilson's own
  two-point function in the place of the sixth; and, for SU(2), the entry box of the first two
  statements from the decimation bound, so that the one-sided matching of the defects of
  consecutive boxes along one orbit of the explicit two-loop step stands alone in their place;
  and the second statement of SU(2) from the coarse step with the loss 7 / 720 above the window.
  For every compact connected simple Lie group: the entry box from the one-link bound; the gap
  from the one-sided matching and from the coarse step; cold boxes at unbounded couplings from
  the coarse step; with no hypothesis, the mass gap of the datum of the time-slice fields along
  the last cold couplings, the floor of those couplings and the alternative on their limit; and
  that gap with the direction of the couplings from the coarse step alone. The last cold
  couplings of every group with no hypothesis: their boxes exactly at the bar, their strict
  growth under doubling, their limit. Pairs of groups: the pair is at least as hot as each of
  its two groups, and the entry box of a pair of simple groups. The gap from ONE cold faithful
  two-loop schedule: the four reduced forms are asked at that schedule alone, on its base side,
  on the tori above a chosen exponent; and the complete theory from one cold schedule, with the
  thirteen clauses of the tower asked at that schedule alone; and the two statements of the
  target from one cold schedule for each group.
-/
import Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
import Aperanton.FloorClauseOfTheStepLawFromPositivity4D
import Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
import Aperanton.ShortDistanceBundlesFromTheTestFreeMidpointStatement4D
import Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
import Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D
import Aperanton.PerfectDecimation
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.UnboundedColdDichotomy4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D

set_option linter.style.header false

/-!
# The finish line on every reduced form at once, with the entry box from the decimation bound

## What it binds
The swap defect `swapDefect4D` of Wilson's weight of the faithful carrier on the dyadic sides
`dyadicConfBase`; the explicit two-loop step `carrierTwoLoopStep` and the cold sequences
`ColdSequenceWithSummableTwoLoopSteps` of root 1235; the faithful two-loop schedules
`faithfulTwoLoopBetaSchedule`; the third statement as the two products of one sign
`RungMomentSignProductsUVWindowHyp` (root 1180); the floor `CubeFieldFourPointFloorHyp` of
Wilson's own four-point cumulant of the cell field (root 1224); the test-free midpoint
statement `TestFreeOffDiagMidpointHyp` (root 1228); the two-loop matching
`WilsonTwoLoopTwoPointMatch` of Wilson's own two-point function (root 1234); the bundle
`CoverSubExpMGFLayer2AHyp` and the grounded theory `GroundedYangMills4D` with its gap; the
decimation bound `swapDefect4D_le_decimated` of SU(2) on the window `β ≤ 241 / 2000`; the cold
window `simple_dobrushin_cold_window` of every compact connected simple Lie group (root 474)
with its ceiling `dobrushinColdCeiling d = 1 / (24 d)`; the last cold couplings
`lastColdScheduleOf`, the mass gap `OSHasMassGap` of the Osterwalder–Schrader datum of the
time-slice fields along them, the cold boxes at unbounded couplings `UnboundedCold` and the
alternative `critical_dichotomy`; the last cold coupling `lastColdOf` of a side, at the bar
(`lastColdOf_bar`), strictly growing under doubling (root 701's `lastColdOf_lt_double`), with
its limit (`lastColdOf_tendsto_dichotomy`); root 1248's Wilson measure of a pair of gauge groups
with the sum `sumAction` of the two actions, whose swap defect is the sum of the two.

## What it proves
* `ERF1` (`add_mul_le_iterate_carrierTwoLoopStep`, `iterate_carrierTwoLoopStep_pos`,
  `coldSequence_of_cold_orbit_of_pos`,
  `coldSequence_of_entry_and_oneSided_matching_of_pos`). THE ORBIT OF THE EXPLICIT STEP FROM
  ANY POSITIVE COUPLING. The `k`-th point of the orbit of `x₀ > 0` is at least
  `x₀ + k c₁ log 2`, so it is positive; by root 1243's `coldSequence_of_pos` (positivity in
  the place of the floor) a cold orbit from a positive coupling is a cold sequence with
  summable two-loop steps, and so is the orbit of an entry box with a one-sided matching.
  Root 1235 asks `c₁ ≤ x₀`; here `0 < x₀` is enough, which admits a start inside a
  strong-coupling window.
* `ERF2` (`su2_entry_box_of_decimation`, `entry_box_of_cold_box`). THE ENTRY BOX. For SU(2)
  on its defining representation and every margin `Δ < 1 / 80` there is a side at which every
  coupling `0 ≤ β ≤ 241 / 2000` has its box under the bar by `Δ`: the decimation bound falls
  to zero with the side. For every carrier a cold box at a side `N` gives the box of the same
  coupling at every side `M ≥ 32 N` under the bar by `31 / 2800` (the enlargement law).
* `ERF3` (`su2_coldSequence_of_oneSided_matching`). FOR SU(2) THE FIRST TWO STATEMENTS IN ONE
  FORM: for every `Δ < 1 / 80` there is a base side `M > 0` such that, from every coupling
  `0 < x₀ ≤ 241 / 2000`, the one-sided matching of the defects of consecutive boxes along the
  orbit of `x₀`, with losses whose partial sums stay at most `Δ`, gives a cold sequence with
  summable two-loop steps on the base `M`. No entry box is asked.
* `ERF4` (`coverSubExpMGFLayer2A_of_reduced_forms`,
  `coverSubExpMGFLayer2A_along_cold_twoLoop_of_reduced_forms`). THE SHORT-DISTANCE BUNDLE FROM
  THE FOUR REDUCED FORMS AT ONE SCHEDULE that tends to infinity: the two products of one
  sign, the floor of the four-point cumulant, the test-free midpoint statement and the
  two-loop matching of Wilson's own two-point function give `CoverSubExpMGFLayer2AHyp`; the
  same along every cold faithful two-loop schedule.
* `ERF5` (`groundedGap_of_coldSequence_and_reduced_forms`,
  `groundedGap_of_entry_oneSided_matching_and_reduced_forms`). THE GAP FROM EVERY REDUCED
  FORM AT ONCE. For a compact connected simple Lie group whose carrier is
  faithful: FROM one cold sequence with summable two-loop steps (or one entry box at a
  positive coupling with a one-sided matching along its orbit) and the four reduced forms
  asked along every cold faithful two-loop schedule: a grounded theory whose gap is
  `log (20 / 17) / ℓ_conf`. The seventh statement is not asked.
* `ERF6` (`clayComplete4D_of_coldSequence_and_reduced_forms`). With the seventh statement in
  its two-loop form as root 961 takes it: the grounded theory, the complete theory and the
  complete theory of a faithful carrier.
* `ERF7` (`su2_groundedGap_of_oneSided_matching_and_reduced_forms`). FOR SU(2): for every
  `Δ < 1 / 80` there is a base side such that, from every coupling `0 < x₀ ≤ 241 / 2000`, the
  one-sided matching along the orbit of `x₀` with total loss at most `Δ` and the four
  reduced forms along the cold faithful two-loop schedules give the grounded theory of SU(2)
  with the gap `log (20 / 17) / ℓ_conf`.

* `ERF8` (`su2_unboundedCold_of_coarse_step`). THE SECOND STATEMENT OF SU(2) FROM THE COARSE
  STEP ALONE. There is a side `M₀ > 0` of the cold window such that, for every blocking ratio
  `b ≥ 1`, the coarse step with the loss `7 / 720` above the window (at every coupling
  `β_f ≥ 241 / 2000` and every side `N ≥ 32 M₀`, some `β_c` between `β_f - 241 / 2000` and
  `β_f - 241 / 4000` with `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`) gives cold boxes at unbounded
  couplings: root 756's composition on the window of the decimation bound. The losses are not
  asked to be summable.
* `ERF9` (`su2_carrierTwoLoopStep_ge`). WHERE THE ORBIT GOES AT ITS FIRST STEP. For SU(2),
  from every positive coupling the next point of the orbit of the explicit two-loop step is at
  or above `8 / 25`, outside the window `β ≤ 241 / 2000`: the first comparison of the
  one-sided matching of `ERF3` is between a box of the window and a box at a coupling of at
  least `0.32`.
* `ERF10` (`su2_groundedGap_of_coarse_step_uvSandwich_and_reduced_forms`). FOR SU(2): FROM
  the coarse step (in the place of the second statement), the sandwich by cold tilts above a
  threshold with its size condition (the first statement as root 961 takes it) and the four
  reduced forms: the grounded theory with the gap `log (20 / 17) / ℓ_conf`. The anchor is not
  asked.

* `ERF11` (`simple_entry_box_of_oneLink`). THE ENTRY BOX OF EVERY COMPACT CONNECTED SIMPLE LIE
  GROUP. At every side `M ≥ 13728` every coupling `0 ≤ β ≤ 1 / (24 d)` has its box under the
  bar by `31 / 2800`: the one-link bound makes the box of side `429` cold on that window, and
  the enlargement law carries it to every side `M ≥ 32 · 429`.
* `ERF12` (`simple_groundedGap_of_oneSided_matching_and_reduced_forms`,
  `simple_groundedGap_of_cold_orbit_and_reduced_forms`). THE GAP OF EVERY
  COMPACT CONNECTED SIMPLE LIE GROUP WHOSE CARRIER IS FAITHFUL. On every base side
  `M ≥ 13728` and from every coupling `0 < x₀ ≤ 1 / (24 d)`: the one-sided matching along the
  orbit of `x₀`, with losses whose partial sums are at most `31 / 2800`, and the four reduced
  forms along the cold faithful two-loop schedules give a grounded theory whose gap is
  `log (20 / 17) / ℓ_conf`; no entry box is asked. The same from a cold orbit of any positive
  coupling on any base side.
* `ERF13` (`simple_unboundedCold_of_coarse_step`). COLD BOXES AT UNBOUNDED COUPLINGS FOR EVERY
  COMPACT CONNECTED SIMPLE LIE GROUP FROM THE COARSE STEP ALONE. With `c = 1 / (24 d)`: for one
  blocking ratio `b ≥ 1`, the coarse step with the loss `7 / 720` above the window (at every
  coupling `β_f ≥ c` and every side `N ≥ 32 · 13728`, some `β_c` between `β_f - c` and
  `β_f - c / 2` with `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`) gives cold boxes at unbounded
  couplings. The losses are not asked to be summable.
* `ERF14` (`simple_groundedGap_of_coarse_step_uvSandwich_and_reduced_forms`). FOR EVERY
  COMPACT CONNECTED SIMPLE LIE GROUP WHOSE CARRIER IS FAITHFUL: FROM the coarse step,
  the sandwich by cold tilts above a threshold with its size condition and the four reduced
  forms: a grounded theory with the gap `log (20 / 17) / ℓ_conf`. The anchor is not asked.
* `ERF15` (`sun_groundedGap_of_oneSided_matching_and_reduced_forms`). FOR SU(N) AT EVERY
  `N ≥ 2`: on every base side `M ≥ 13728` and from every coupling `0 < x₀ ≤ 1 / (24 N)`, the
  one-sided matching and the four reduced forms give the grounded theory of SU(N) with the
  gap `log (20 / 17) / ℓ_conf`.
* `ERF16` (`simple_gap_along_lastCold_floor_and_dichotomy`). WHAT HOLDS FOR EVERY COMPACT
  CONNECTED SIMPLE LIE GROUP WITH NO HYPOTHESIS ON WILSON'S WEIGHT. On every base side
  `M ≥ 13728` and at every spacing `a_UV > 0`: (i) the Osterwalder–Schrader datum of the
  time-slice fields along the last cold couplings of the base has the mass gap
  `(13 / 80) / (M a_UV)`; (ii) every one of those couplings is at least `1 / (24 d)`;
  (iii) those couplings tend to infinity exactly when there are cold boxes at unbounded
  couplings; (iv) either there are cold boxes at unbounded couplings, or there is a critical
  coupling `βc > 0` at and above which every box of every side is hot, below which cold boxes
  accumulate, and near which every cold box is large.
* `ERF17` (`simple_gap_along_lastCold_and_tendsto_of_coarse_step`). THE GAP AND THE DIRECTION
  OF THE COUPLINGS FROM ONE INEQUALITY, FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP. FROM the
  coarse step alone: the datum of the time-slice fields along the last cold couplings has the
  mass gap `(13 / 80) / (M a_UV)`, and those couplings tend to infinity.

* `ERF18` (`simple_lastCold_at_the_bar_increasing_and_limit`). THE LAST COLD COUPLINGS OF EVERY
  COMPACT CONNECTED SIMPLE LIE GROUP, WITH NO HYPOTHESIS ON WILSON'S WEIGHT. On every base side
  `M > 0`: (i) at every rung the box of the rung at its last cold coupling is exactly at the
  bar `1 / 80`; (ii) along the schedule that is identically zero the same boxes have defect
  `0`, so the two schedules, which carry the same gap statement, are told apart by the defect
  of the rung's box; (iii) the last cold coupling of a side is strictly below that of the
  doubled side; (iv) the last cold couplings tend to infinity, or they tend to a critical
  coupling `βc > 0` at and above which every box of every side is hot and near which every
  cold box is large.
* `ERF19` (`swapDefect4D_fst_le_pair`, `swapDefect4D_snd_le_pair`,
  `unboundedCold_fst_and_snd_of_pair`). A PAIR OF GAUGE GROUPS IS AT LEAST AS HOT AS EACH OF ITS
  TWO GROUPS. With the sum of the two actions, the swap defect of each group is at most the
  swap defect of the pair; so cold boxes at unbounded couplings pass from a pair to each of
  its two groups.
* `ERF20` (`pair_entry_box_of_oneLink`). THE ENTRY BOX OF A PAIR OF COMPACT CONNECTED SIMPLE
  LIE GROUPS. At every side `M ≥ 13728` every coupling `β ≥ 0` that is at most `1 / (24 d)`
  for both carriers has the box of the pair under the bar by `27 / 2800`.

* `ERF21` (`twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup`). AT THE IDENTITY COVER THE TWO
  SCHEDULES ARE ONE. For a compact connected simple Lie group whose carrier is faithful, the
  two-loop schedule of the group and the faithful two-loop schedule of its carrier are the
  same couplings at every rung, and the two one-loop slopes are one number.
* `ERF22` (`ReducedFormsAtScheduleOnLargeTori`,
  `groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms`). THE GAP FROM ONE COLD
  SCHEDULE. For a compact connected simple Lie group whose carrier is faithful: FROM one
  faithful two-loop schedule whose boxes of sides `2 ^ m * M₁` are cold,
  and the four reduced forms AT THAT SCHEDULE, on that base side, on every torus exponent that
  tends to infinity and is at least a chosen `K_min`: a grounded theory whose gap is
  `log (20 / 17) / ℓ_conf`. No other schedule, no other base side and no torus below `K_min`
  is asked; `ERF5` asks the four forms along every cold faithful two-loop schedule, on every
  base side and on every torus exponent that tends to infinity.
* `ERF23` (`reducedFormsAtSchedule_of_along`, `ReducedFormsAtScheduleOnLargeTori.mono`). The
  hypothesis of `ERF22` at a cold schedule follows from the four forms of `ERF5`, with
  `K_min = 0`; and it passes from an exponent `K_min` to every larger one, so a larger
  `K_min` asks less.
* `ERF24` (`Layer3BSubExpMGFAtScheduleHyp`, `layer3BSubExpMGFAtSchedule_of_atLatticeLimit`).
  THE LAYER 3B STATEMENT OF THE WELD AT ONE SCHEDULE: root 625's statement with the base side,
  the two schedules and the torus exponent fixed; the statement along every schedule gives it.
* `ERF25` (`clayComplete4D_of_subExpMGF_fourLayer_at`). THE WELD OF THE COMPLETE THEORY READS
  ONE SCHEDULE. FROM one cold faithful two-loop schedule of the cover, one two-loop schedule
  of the group matched to it, and the Layer 2A bundle, the Layer 3A transfer and the Layer 3B
  statement at that schedule on the tori above `K_min`: the grounded theory, the complete
  theory and the complete theory of a faithful carrier. Root 625's weld asks the three along
  every cold schedule.
* `ERF26` (`layer3BSubExpMGFAtSchedule_of_freeBaseTowerClass_at`). At the identity cover the
  thirteen dynamical clauses of the free-base tower class at one schedule give the Layer 3B
  statement at that schedule (roots 960, 669 and 659, each at the one schedule).
* `ERF27` (`clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms`). THE COMPLETE
  THEORY FROM ONE COLD SCHEDULE. For a simply connected compact connected simple Lie group
  whose carrier is faithful: FROM one cold faithful two-loop schedule, the four reduced forms
  at it on the tori above `K_min`, and the thirteen clauses of the tower at it: the grounded
  theory, the complete theory and the complete theory of a faithful carrier. `ERF6` asks the
  four forms and the thirteen clauses along every cold schedule, on every base side.
* `ERF28` (`clayStatements4D_of_one_cold_schedule_per_group`). THE CLAY STATEMENTS FROM ONE
  COLD SCHEDULE PER GROUP. If every compact connected simple Lie group has a simply connected
  cover with a faithful carrier, a homomorphism onto it with finite kernel, ONE cold faithful
  two-loop schedule of the cover matched to a two-loop schedule of the group, and the Layer 2A
  bundle, the Layer 3A transfer and the Layer 3B statement at that schedule on the tori above
  an exponent `K_min`, then `ClayYangMillsUniformCarrierStatement4D` and
  `ClayYangMillsStatement4D` hold. Root 625's `subExpMGF_allSimple_clayStatements4D` asks the
  three along every cold schedule of the cover.

## From which hypotheses
`ERF1` and `ERF2` take the hypotheses each names and no statement on Wilson's weight beyond
them. `ERF3` takes the one-sided matching. `ERF4` takes the four reduced forms at its
schedule. `ERF5` to `ERF7` are welds: the cold sequence (or the matching) and the four
reduced forms are their hypotheses, and each conclusion is stated with them. `ERF8` takes the
coarse step; `ERF9` takes no hypothesis beyond `0 < x₀`; `ERF10` takes the coarse step, the
sandwich with its size condition and the four reduced forms. `ERF11` and `ERF16` take no
hypothesis on Wilson's weight. `ERF12`, `ERF14` and `ERF15` are welds: the one-sided matching
(or the cold orbit, or the coarse step with the sandwich) and the four reduced forms are their
hypotheses, and each conclusion is stated with them. `ERF13` takes the coarse step. `ERF17`
takes the coarse step for its second clause; its first clause takes no hypothesis. `ERF18`
and `ERF20` take no hypothesis on Wilson's weight. `ERF19` takes the cold boxes of the pair.
`ERF21` takes no hypothesis on Wilson's weight. `ERF22` is a weld: the cold schedule and the
four reduced forms at it are its hypotheses, and its conclusion is stated with them. `ERF23`
takes the four forms along the cold schedules for its first statement and the forms above
`K_min` for its second. `ERF24` takes the statement along every schedule. `ERF25` to `ERF27`
are welds: the cold schedule, the four forms (or the bundle and the transfer) and the
thirteen clauses (or the Layer 3B statement) at it are their hypotheses, and each conclusion
is stated with them. `ERF28` takes one hypothesis: for every group, the cover with its one
cold schedule and the three statements at it.

## How it meets the other roots
Root 1235 put one cold sequence in the place of the first two statements and kept the other
five as root 961 takes them, along every read schedule; root 1243 gave a cold sequence from
positivity in the place of the floor. Roots 1180, 1224, 1228 and 1234 each
changed the form of one statement on the anchor-and-sandwich form of the first two. Here the
five changes are taken together: the cold sequence gives one cold faithful two-loop schedule
(root 1235's `CSQ2`), the four reduced forms give the bundle along every such schedule
(`ERF4`), and root 1150's `groundedGap_of_subExpMGF_fourLayer` gives the grounded theory with
its gap from the two. The last cold schedule is not named by any hypothesis.

Root 474 gives every compact connected simple Lie group a cold box of side `429` on the window
`0 ≤ β ≤ 1 / (24 d)` from the one-link bound. With the enlargement law it is the entry box of
`ERF11`, so the statements of Sections 6 and 7, made there for SU(2), hold for every group
(`ERF12` to `ERF14`), and for SU(N) at every `N ≥ 2` (`ERF15`).
The module `SimpleLieMatrixReduction4D` holds the mass gap of the datum
along the last cold couplings with no hypothesis (`general_slice_gap_along_lastCold`), the
module `UnboundedColdCouplings4D` the equivalence of cold boxes at unbounded couplings with
the divergence of the last cold couplings, and the module `UnboundedColdDichotomy4D` the
alternative of a critical coupling; `ERF16` states the four together and `ERF17` joins the
first with root 756's composition of coarse steps.

`ERF18` puts beside them what the library holds on the last cold couplings themselves: the
bar (`lastColdOf_bar`), the strict growth under doubling (root 701) and the limit
(`lastColdOf_tendsto_dichotomy`). The zero schedule has the same gap statement and defect `0`
at every rung; the last cold couplings have defect `1 / 80` at every rung. What separates the
two branches of the limit is the size of the growth. Root 701 holds that the couplings diverge
exactly when, below every finite ceiling, the slope of the defect in the coupling on the cold
stretch of the sides `2^k M` is bounded by numbers `K_k` whose reciprocals have a divergent
sum (`unboundedCold_iff_compact_ceiling_divergent_slopes`). For SU(2) the library holds the
growth `1 / (2700000000 N⁴)` per factor thirteen, from the volume bound of the slope
(`lastCold_thirteen_gain`); its sum converges. Root 1248 holds the Wilson measure of a
pair of gauge groups as the product of the two; `ERF19` and `ERF20` carry its sum law of the
swap defect to the cold boxes.

Root 1150's weld draws one schedule and then reads the bundle and the transfer at that
schedule and at one torus exponent; its statement `groundedGap_of_subExpMGF_fourLayer_at`
says so. `ERF22` is that statement at the identity cover: `ERF21` matches the group's
schedule to the carrier's, `ERF4` gives the bundle from the four forms at the schedule, and
root 961's same-carrier transfer (`layer3A_transfer_of_same_plaq_and_killing`) gives the
transfer. The four forms of `ERF5` are quantified over every cold schedule, every base side
and every torus exponent; `ERF23` shows that they give the hypothesis of `ERF22`.

Simple connectivity. Root 1150's weld does not use the simple connectivity of the group, in
its statement or in its proof, so `ERF5`, `ERF12`, `ERF14` and `ERF22` do not ask it. `ERF6`
asks it: root 625's weld of the complete theory names it in its Layer 3B hypothesis.

## The domain of the theorems
`ERF1`: every compact second countable Hausdorff group with a faithful carrier. `ERF2`:
SU(2) on its defining representation; every compact non-abelian gauge carrier. `ERF4`:
compact connected simple groups whose carrier is faithful, `ℓ_conf > 0`, a base side that is
not zero. `ERF5`: compact connected simple Lie groups whose carrier is faithful,
`ℓ_conf > 0`. `ERF6`: those of them that are simply connected.
`ERF3`, `ERF7` to `ERF10`: SU(2). `ERF11`, `ERF13`, `ERF16`,
`ERF17`: every compact connected simple Lie group. `ERF12`, `ERF14`: compact connected simple
Lie groups whose carrier is faithful, `ℓ_conf > 0`. `ERF15`: SU(N), `N ≥ 2`.
`ERF18`: every compact connected simple Lie group. `ERF19`: every two compact non-abelian
gauge carriers. `ERF20`: every two compact connected simple Lie groups. `ERF21`: compact
connected simple Lie groups whose carrier is faithful. `ERF22`, `ERF23`: the same groups,
`ℓ_conf > 0`, a base side that is not zero. `ERF24`, `ERF25`: a simply connected compact
connected simple cover with a faithful carrier and a compact connected simple group.
`ERF26`, `ERF27`: simply connected compact connected simple Lie groups whose carrier is
faithful, `ℓ_conf > 0`, a base side that is not zero. `ERF28`: every compact connected simple
Lie group, each with every datum.
-/

set_option autoImplicit false

namespace Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section

/-! ## Section 1 (`ERF1`). The orbit of the explicit step from a positive coupling -/

/-- **`ERF1`.** From a positive coupling, the `k`-th point of the orbit of the explicit
    two-loop step is at least `x₀ + k c₁ log 2`. -/
theorem add_mul_le_iterate_carrierTwoLoopStep {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {x₀ : ℝ} (hx₀ : 0 < x₀) (k : ℕ) :
    x₀ + (k : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ≤ (carrierTwoLoopStep F)^[k] x₀ := by
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (carrierTwoLoopStep F)^[k + 1] x₀ =
        carrierTwoLoopStep F ((carrierTwoLoopStep F)^[k] x₀) :=
      Function.iterate_succ_apply' (carrierTwoLoopStep F) k x₀
    rw [h1]
    have hpos : 0 < (carrierTwoLoopStep F)^[k] x₀ := by
      have h0 : 0 ≤ (k : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by positivity
      linarith
    generalize (carrierTwoLoopStep F)^[k] x₀ = a at ih hpos ⊢
    have h2 : 0 ≤ ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / a :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le) hpos.le
    unfold carrierTwoLoopStep
    push_cast
    linarith

/-- **`ERF1`.** From a positive coupling the orbit of the explicit two-loop step stays
    positive. -/
theorem iterate_carrierTwoLoopStep_pos {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {x₀ : ℝ} (hx₀ : 0 < x₀) (k : ℕ) :
    0 < (carrierTwoLoopStep F)^[k] x₀ := by
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := add_mul_le_iterate_carrierTwoLoopStep F hx₀ k
  have h0 : 0 ≤ (k : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by positivity
  linarith

/-- **`ERF1`.** FROM one positive coupling whose orbit under the explicit two-loop step keeps
    the dyadic boxes cold: a cold sequence with summable two-loop steps, by root 1243's
    `coldSequence_of_pos`. -/
theorem coldSequence_of_cold_orbit_of_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcold : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
        1 / 80) :
    ColdSequenceWithSummableTwoLoopSteps F M := by
  have hst : ∀ k : ℕ,
      |(carrierTwoLoopStep F)^[k + 1] x₀ - (carrierTwoLoopStep F)^[k] x₀ -
          faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) /
            (carrierTwoLoopStep F)^[k] x₀| ≤ (0 : ℝ) := by
    intro k
    have h1 : (carrierTwoLoopStep F)^[k + 1] x₀ =
        carrierTwoLoopStep F ((carrierTwoLoopStep F)^[k] x₀) :=
      Function.iterate_succ_apply' (carrierTwoLoopStep F) k x₀
    rw [h1]
    generalize (carrierTwoLoopStep F)^[k] x₀ = a
    unfold carrierTwoLoopStep
    exact le_of_eq (abs_eq_zero.mpr (by ring))
  exact Aperanton.FloorClauseOfTheStepLawFromPositivity4D.coldSequence_of_pos F hM
    (y := fun k => (carrierTwoLoopStep F)^[k] x₀) (err := fun _ => 0) summable_zero
    (Eventually.of_forall fun k => iterate_carrierTwoLoopStep_pos F hx₀ k)
    (Eventually.of_forall hst) (Eventually.of_forall hcold)

/-- **`ERF1`.** FROM one box under the bar by `Δ` at a positive coupling and the one-sided
    matching of the defects of consecutive boxes along its orbit, with losses whose partial
    sums are at most `Δ`: a cold sequence with summable two-loop steps. -/
theorem coldSequence_of_entry_and_oneSided_matching_of_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : 0 < x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) +
          δ k) :
    ColdSequenceWithSummableTwoLoopSteps F M :=
  coldSequence_of_cold_orbit_of_pos F hM hx₀
    (cold_orbit_of_entry_and_oneSided_matching F hΔ hentry hmatch)

/-! ## Section 2 (`ERF2`, `ERF3`). The entry box -/

/-- **`ERF2`.** THE ENTRY BOX OF SU(2) FROM THE DECIMATION BOUND. For every margin
    `Δ < 1 / 80` there is a side at which every coupling `0 ≤ β ≤ 241 / 2000` has its box
    under the bar by `Δ`. -/
theorem su2_entry_box_of_decimation {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ j : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (4 * j + 7 + 1) + Δ ≤ 1 / 80 := by
  have h80 : 0 < 80 * (1 / 80 - Δ) := by linarith
  obtain ⟨j, hj⟩ := Aperanton.PerfectCoverDecimation4D.exists_decBound_le
    (A := 241 / 2000 * 393216 / (80 * (1 / 80 - Δ))) (α := 9973 / 10000)
    (div_nonneg (by norm_num) h80.le) (by norm_num) (by norm_num)
  refine ⟨j, fun β hβ hβ' => ?_⟩
  have h := Aperanton.PerfectCoverDecimation4D.swapDefect4D_le_decimated j hβ hβ'
  have hC : (0 : ℝ) ≤ 393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
      ((9973 / 10000) ^ j / (1 - 9973 / 10000)) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 12))
      (div_nonneg (pow_nonneg (by norm_num) j) (by norm_num))
  have k2 := mul_le_mul_of_nonneg_right hβ' hC
  have e : 241 / 2000 * 393216 / (80 * (1 / 80 - Δ)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
      ((9973 / 10000 : ℝ) ^ j / (1 - 9973 / 10000)) =
      (241 / 2000 * (393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        ((9973 / 10000) ^ j / (1 - 9973 / 10000)))) / (80 * (1 / 80 - Δ)) := by
    ring
  rw [e, div_le_iff₀ h80] at hj
  linarith

/-- **`ERF2`.** THE ENTRY BOX FROM ANY COLD BOX. For every compact non-abelian gauge carrier a
    cold box at a side `N > 0` gives the box of the same coupling at every side `M ≥ 32 N`
    under the bar by `31 / 2800`. -/
theorem entry_box_of_cold_box {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) {N : ℕ} (hN : 0 < N)
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) {M : ℕ} (hM : 32 * N ≤ M) :
    swapDefect4D G C.wilsonPlaq β M + 31 / 2800 ≤ 1 / 80 := by
  have hfar := (Aperanton.SwapDefectEnlargement.carrier_far C β hN h hM).2
  linarith

/-- **`ERF3`.** FOR SU(2) THE FIRST TWO STATEMENTS IN ONE FORM. For every margin `Δ < 1 / 80`
    there is a base side `M > 0` such that, from every coupling `0 < x₀ ≤ 241 / 2000`, the
    one-sided matching of the defects of consecutive boxes along the orbit of `x₀` under the
    explicit two-loop step, with losses whose partial sums are at most `Δ`, gives a cold
    sequence with summable two-loop steps on the base `M`. -/
theorem su2_coldSequence_of_oneSided_matching {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M : ℕ, 0 < M ∧ ∀ {x₀ : ℝ} {δ : ℕ → ℝ}, 0 < x₀ → x₀ ≤ 241 / 2000 →
      (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) →
      (∀ k : ℕ,
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k + 1] x₀)
            (dyadicConfBase M (k + 1)) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k] x₀)
            (dyadicConfBase M k) + δ k) →
      ColdSequenceWithSummableTwoLoopSteps
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) M := by
  obtain ⟨j, hj⟩ := su2_entry_box_of_decimation hΔ
  refine ⟨4 * j + 7 + 1, by omega, ?_⟩
  intro x₀ δ hx₀ hx₀' hsum hmatch
  refine coldSequence_of_entry_and_oneSided_matching_of_pos _ (by omega) hx₀ hsum ?_ hmatch
  have h0 : dyadicConfBase (4 * j + 7 + 1) 0 = 4 * j + 7 + 1 := by
    simp [dyadicConfBase]
  rw [h0]
  exact hj x₀ hx₀.le hx₀'

/-! ## Section 3 (`ERF4`). The short-distance bundle from the four reduced forms -/

/-- **`ERF4`.** THE SHORT-DISTANCE BUNDLE FROM THE FOUR REDUCED FORMS, at one schedule that
    tends to infinity: the two products of one sign (the third statement), the floor of
    Wilson's own four-point cumulant of the cell field (the fourth), the test-free midpoint
    statement (the fifth) and the two-loop matching of Wilson's own two-point function (the
    sixth) give the bundle `CoverSubExpMGFLayer2AHyp`. -/
theorem coverSubExpMGFLayer2A_of_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (h3 : RungMomentSignProductsUVWindowHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (h4 : CubeFieldFourPointFloorHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (h5 : TestFreeOffDiagMidpointHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (h6 : WilsonTwoLoopTwoPointMatch L ℓ_conf M₁ K β_sc) :
    CoverSubExpMGFLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K
      β_sc := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  obtain ⟨C_ann₀, M₁_pyr, δ_uv, ε₀, R_small, hC₀, hC_sm, hM_nn, huv, huv1, hε₀, hpyr'⟩ :=
    largeRadius_pyramid_bounds_of_rungMomentSignProducts F_sc h3
  obtain ⟨C_lf_b, G_good, hClf_pos, h1_le_M, hG_meas, hmgf_good, hlf_good⟩ :=
    bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid F_sc
      (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hε₀ hC₀ hM_nn R_small hC_sm K hβ_top hpyr'
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ := hUrs_of_cubeFieldFourPointFloor F_sc ℓ_conf M₁ K β_sc h4
  have hmid := hmid_tendsto_of_testFree_shellC2_kernel F_sc h5
  obtain ⟨Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L F_sc rfl hℓ M₁ K hβ_top
      (logSubgridTwoLoopCoarse_of_latticeTwoPointMatch L F_sc ℓ_conf M₁ K β_sc h6)
  obtain ⟨aSeq_af, s₁, hcoarse_af⟩ :=
    hcoarse_af_of_hmatch_uvWindow L F_sc rfl rfl ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
  exact ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
    hC₀, h1_le_M, hClf_pos.le, huv, huv1, hδ4, hG_meas,
    Or.inl hmgf_good,
    by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
    hmid, hcoarse_af, hUrs⟩

/-! ## Section 4. The four reduced forms along the cold faithful two-loop schedules -/

/-- The third statement as the two products of one sign, asked along every cold faithful
    two-loop schedule (every base side, every torus exponent that tends to infinity). -/
def SignProductsAlongColdTwoLoopSchedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
    Tendsto K atTop atTop → 2 * faithfulOneLoopSlope F ≤ β₁ →
    (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) → Tendsto δβ atTop (𝓝 0) →
    (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
      (dyadicConfBase M₁ m) ≤ 1 / 80) →
    RungMomentSignProductsUVWindowHyp F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β₁ δβ)

/-- The floor of Wilson's own four-point cumulant of the cell field, asked along every cold
    faithful two-loop schedule. -/
def FourPointFloorAlongColdTwoLoopSchedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
    Tendsto K atTop atTop → 2 * faithfulOneLoopSlope F ≤ β₁ →
    (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) → Tendsto δβ atTop (𝓝 0) →
    (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
      (dyadicConfBase M₁ m) ≤ 1 / 80) →
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β₁ δβ)

/-- The test-free midpoint statement, asked along every cold faithful two-loop schedule. -/
def TestFreeMidpointAlongColdTwoLoopSchedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
    Tendsto K atTop atTop → 2 * faithfulOneLoopSlope F ≤ β₁ →
    (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) → Tendsto δβ atTop (𝓝 0) →
    (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
      (dyadicConfBase M₁ m) ≤ 1 / 80) →
    TestFreeOffDiagMidpointHyp F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β₁ δβ)

/-- The two-loop matching of Wilson's own two-point function, asked along every cold faithful
    two-loop schedule of the faithful carrier of the group. -/
def WilsonTwoPointMatchAlongColdTwoLoopSchedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
    Tendsto K atTop atTop → 2 * faithfulOneLoopSlope F ≤ β₁ →
    (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) → Tendsto δβ atTop (𝓝 0) →
    (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
      (dyadicConfBase M₁ m) ≤ 1 / 80) →
    WilsonTwoLoopTwoPointMatch L ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β₁ δβ)

/-- The bundle along every cold faithful two-loop schedule, FROM the four reduced forms along
    those schedules. -/
theorem coverSubExpMGFLayer2A_along_cold_twoLoop_of_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_sc₁ →
        (∀ m : ℕ,
          -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤
            δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            β_sc₁ δβ_sc₁) := by
  intro M₁ _ K hK β₁ δβ₁ hβ₁ hδ₁ hδ₁0 hcold₁
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hM₁ hβ₁ hδ₁).1
  exact coverSubExpMGFLayer2A_of_reduced_forms L hfaith hℓ M₁ K hβ_top
    (hS3 K β₁ δβ₁ hK hβ₁ hδ₁ hδ₁0 hcold₁) (hS4 K β₁ δβ₁ hK hβ₁ hδ₁ hδ₁0 hcold₁)
    (hS5 K β₁ δβ₁ hK hβ₁ hδ₁ hδ₁0 hcold₁) (hS6 K β₁ δβ₁ hK hβ₁ hδ₁ hδ₁0 hcold₁)

/-! ## Section 5 (`ERF5`, `ERF6`). The gap from every reduced form at once -/

/-- **`ERF5`.** THE GAP FROM EVERY REDUCED FORM AT ONCE. For a compact connected simple Lie
    group whose carrier is faithful: FROM one cold sequence of couplings
    with summable two-loop steps (in the place of the first two statements) and, along every
    cold faithful two-loop schedule, the two products of one sign, the floor of the four-point
    cumulant, the test-free midpoint statement and the two-loop matching of Wilson's own
    two-point function: a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. -/
theorem groundedGap_of_coldSequence_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M_c : ℕ}
    (hseq : ColdSequenceWithSummableTwoLoopSteps
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M_c)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hMc : 0 < M_c := hseq.1
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, hcold⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hseq
  have hMc' : 0 < dyadicConfBase M_c m₀ := dyadicConfBase_pos hMc m₀
  have : NeZero (dyadicConfBase M_c m₀) := ⟨hMc'.ne'⟩
  exact groundedGap_of_subExpMGF_fourLayer L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L hℓ
    (M₀ := dyadicConfBase M_c m₀) hβ₀ hδlo hδ0 hcold
    (coverSubExpMGFLayer2A_along_cold_twoLoop_of_reduced_forms L hfaith hℓ hS3 hS4 hS5 hS6) 0
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf)

/-- **`ERF5`.** THE GAP FROM ONE ENTRY BOX, A ONE-SIDED MATCHING AND THE FOUR REDUCED FORMS.
    The cold sequence of the weld is the orbit of the explicit two-loop step from a positive
    coupling whose box is under the bar by `Δ`, with the one-sided matching of the defects of
    consecutive boxes along it. -/
theorem groundedGap_of_entry_oneSided_matching_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M) {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : 0 < x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq x₀
      (dyadicConfBase M 0) + Δ ≤ 1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k] x₀)
          (dyadicConfBase M k) + δ k)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
  groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ
    (coldSequence_of_entry_and_oneSided_matching_of_pos _ hM hx₀ hΔ hentry hmatch)
    hS3 hS4 hS5 hS6

/-- **`ERF6`.** THE THREE STRUCTURES FROM EVERY REDUCED FORM AT ONCE AND THE SEVENTH
    STATEMENT. With the seventh statement in its two-loop form, as root 961 takes it: the
    grounded theory, the complete theory and the complete theory of a faithful carrier. -/
theorem clayComplete4D_of_coldSequence_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M_c : ℕ}
    (hseq : ColdSequenceWithSummableTwoLoopSteps
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M_c)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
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
          (twoLoopBetaSchedule G L β_cross δβ_G)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hMc : 0 < M_c := hseq.1
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, hcold⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hseq
  have hMc' : 0 < dyadicConfBase M_c m₀ := dyadicConfBase_pos hMc m₀
  have : NeZero (dyadicConfBase M_c m₀) := ⟨hMc'.ne'⟩
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0' hcold'
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0' hcold'
  exact subExpMGF_fourLayer_clayComplete4D L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ (M₀ := dyadicConfBase M_c m₀) hβ₀ hδlo hδ0 hcold
    (coverSubExpMGFLayer2A_along_cold_twoLoop_of_reduced_forms L hfaith hℓ hS3 hS4 hS5 hS6) 0
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf)
    (layer3B_atLatticeLimit_of_identityCover_reduced L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ
      (reducedAtLatticeLimit_of_clusterFree L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hlayer3B_cf))

/-! ## Section 6 (`ERF7`). SU(2) -/

/-- **`ERF7`.** THE GAP OF SU(2) FROM THE ONE-SIDED MATCHING AND THE FOUR REDUCED FORMS. For
    every margin `Δ < 1 / 80` there is a base side `M > 0` such that, from every coupling
    `0 < x₀ ≤ 241 / 2000`, the one-sided matching of the defects of consecutive boxes along the
    orbit of `x₀` under the explicit two-loop step, with losses whose partial sums are at most
    `Δ`, and the four reduced forms along the cold faithful two-loop schedules give the
    grounded theory of SU(2) with the gap `log (20 / 17) / ℓ_conf`. The entry box is the
    decimation bound's. -/
theorem su2_groundedGap_of_oneSided_matching_and_reduced_forms
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M : ℕ, 0 < M ∧ ∀ {x₀ : ℝ} {δ : ℕ → ℝ}, 0 < x₀ → x₀ ≤ 241 / 2000 →
      (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) →
      (∀ k : ℕ,
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k + 1] x₀)
            (dyadicConfBase M (k + 1)) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k] x₀)
            (dyadicConfBase M k) + δ k) →
      SignProductsAlongColdTwoLoopSchedules
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) ℓ_conf →
      FourPointFloorAlongColdTwoLoopSchedules
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) ℓ_conf →
      TestFreeMidpointAlongColdTwoLoopSchedules
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) ℓ_conf →
      WilsonTwoPointMatchAlongColdTwoLoopSchedules su2IsCompactConnectedSimpleLieGroup
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) ℓ_conf →
      ∃ T : GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
        T.Δ = Real.log (20 / 17) / ℓ_conf := by
  obtain ⟨M, hM, hseq⟩ := su2_coldSequence_of_oneSided_matching hΔ
  refine ⟨M, hM, ?_⟩
  intro x₀ δ hx₀ hx₀' hsum hmatch hS3 hS4 hS5 hS6
  exact groundedGap_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ (hseq hx₀ hx₀' hsum hmatch) hS3 hS4 hS5 hS6

/-! ## Section 7 (`ERF8` to `ERF10`). SU(2): the second statement from the coarse step -/

open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D in
open Aperanton.UnboundedCold in
/-- **`ERF8`.** THE SECOND STATEMENT OF SU(2) FROM THE COARSE STEP ALONE. There is a side
    `M₀ > 0` (a side of the cold window `β ≤ 241 / 2000`) such that, for every blocking ratio
    `b ≥ 1`, the coarse step with the loss `7 / 720` above the window (at every coupling
    `β_f ≥ 241 / 2000` and every side `N ≥ 32 M₀`, some coupling `β_c` between
    `β_f - 241 / 2000` and `β_f - 241 / 4000` with
    `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`) gives cold boxes at unbounded couplings. The losses
    of the steps are not asked to be summable (root 756). -/
theorem su2_unboundedCold_of_coarse_step :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ {b : ℕ}, 1 ≤ b →
      (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
        ∃ β_c : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f
              (b * N) ≤
            swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
              7 / 720) →
      UnboundedCold
        (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  obtain ⟨N₁, hN₁⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  have hM : 0 < max N₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max N₁ 1, hM, ?_⟩
  intro b hb hstep
  refine (unboundedCold_of_selfResettingStep_without_summability SU2Group
    su2IsCompactConnectedSimpleLieGroup).1 (M₀ := max N₁ 1) (b_step := b)
    (β_floor := 0) (β_IR := 241 / 2000) (Δ := 241 / 4000) hM hb (by norm_num) (by norm_num)
    ?_ ?_
  · intro γ hγ hγ'
    exact hN₁ (max N₁ 1) (le_max_left _ _) γ hγ hγ'
  · intro β_f N hN hβ
    obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
    exact ⟨β_c, by linarith, h2, h3⟩

/-- **`ERF9`.** WHERE THE ORBIT GOES AT ITS FIRST STEP. For SU(2), from every positive
    coupling the next point of the orbit of the explicit two-loop step is at or above
    `8 / 25`: outside the window `β ≤ 241 / 2000`, whatever the start. The first comparison
    of the one-sided matching is between a box of the window and a box at a coupling of at
    least `0.32`. -/
theorem su2_carrierTwoLoopStep_ge {x₀ : ℝ} (hx₀ : 0 < x₀) :
    8 / 25 ≤ carrierTwoLoopStep
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) x₀ := by
  have hcR : (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful).c_R = 4 := killingRatio_su2_eq_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hπ2 : Real.pi ^ 2 < 9.9225 := by nlinarith
  have hc : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope
    rw [hcR]
    field_simp
    ring
  generalize faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
    su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) = c at hc
  have hc_lo : (0.1847 : ℝ) ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    linarith
  have h1 : (0.128 : ℝ) ≤ c * Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc_lo) (sub_nonneg.mpr hlog.le)]
  have hsq : (0.1847 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc_lo 2
  have h2 : (99 / 1000 : ℝ) ^ 2 ≤ (51 / 121 : ℝ) * c ^ 2 * Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hlog.le)]
  have h4 : (99 / 1000 : ℝ) ^ 2 / x₀ ≤ ((51 / 121 : ℝ) * c ^ 2 * Real.log 2) / x₀ :=
    div_le_div_of_nonneg_right h2 hx₀.le
  have h5 : 2 * (99 / 1000 : ℝ) ≤ x₀ + (99 / 1000 : ℝ) ^ 2 / x₀ := by
    have e : x₀ + (99 / 1000 : ℝ) ^ 2 / x₀ - 2 * (99 / 1000) = (x₀ - 99 / 1000) ^ 2 / x₀ := by
      field_simp
      ring
    have h6 : 0 ≤ (x₀ - 99 / 1000) ^ 2 / x₀ := by positivity
    linarith
  unfold carrierTwoLoopStep
  rw [show faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
    su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) = c from by
      rw [hc]
      unfold faithfulOneLoopSlope
      rw [hcR]
      field_simp
      ring]
  linarith

open Aperanton.UnboundedCold in
/-- **`ERF10`.** THE GAP OF SU(2) FROM THE COARSE STEP, THE SANDWICH AND THE FOUR REDUCED
    FORMS. With the side `M₀` of `ERF8`: FROM the coarse step with the loss `7 / 720` above
    the window (in the place of the second statement), the sandwich by cold tilts above a
    threshold with its size condition (the first statement as root 961 takes it), and the
    four reduced forms along the cold faithful two-loop schedules: the grounded theory of
    SU(2) with the gap `log (20 / 17) / ℓ_conf`. The anchor is not asked: the coarse step
    gives a cold box above every threshold. -/
theorem su2_groundedGap_of_coarse_step_uvSandwich_and_reduced_forms
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ {b : ℕ}, 1 ≤ b →
      (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
        ∃ β_c : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f
              (b * N) ≤
            swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
              7 / 720) →
      ∀ {β_uv C_rem : ℝ},
        faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ≤ β_uv →
        C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) * Real.log 2) *
            β_uv ^ (2 : ℕ) →
        UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) β_uv C_rem →
        SignProductsAlongColdTwoLoopSchedules
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) ℓ_conf →
        FourPointFloorAlongColdTwoLoopSchedules
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) ℓ_conf →
        TestFreeMidpointAlongColdTwoLoopSchedules
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) ℓ_conf →
        WilsonTwoPointMatchAlongColdTwoLoopSchedules su2IsCompactConnectedSimpleLieGroup
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) ℓ_conf →
        ∃ T : GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
          T.Δ = Real.log (20 / 17) / ℓ_conf := by
  obtain ⟨M₀, hM₀, hU⟩ := su2_unboundedCold_of_coarse_step
  refine ⟨M₀, hM₀, ?_⟩
  intro b hb hstep β_uv C_rem hc1 hrem hsand hS3 hS4 hS5 hS6
  have htop := (unboundedCold_iff_tendsto_dyadicLastColdSchedule SU2Group
    su2IsCompactConnectedSimpleLieGroup (M₀ := 1) one_pos).mp (hU hb hstep)
  obtain ⟨m_anchor, hm⟩ := (htop.eventually_ge_atTop β_uv).exists
  have hseq := coldSequence_of_uvSandwich_and_anchor su2IsCompactConnectedSimpleLieGroup
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful) rfl (M₀ := 1) hm hc1 hrem hsand
  exact groundedGap_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hseq hS3 hS4 hS5 hS6

/-! ## Section 8 (`ERF11` to `ERF16`). Every compact connected simple Lie group -/

open Aperanton.SimplyConnectedHeatKernelBridge4D in
/-- **`ERF11`.** THE ENTRY BOX OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP. At every side
    `M ≥ 13728` every coupling `0 ≤ β ≤ 1 / (24 d)`, `d` the dimension of the carrier, has its
    box under the bar by `31 / 2800`: the one-link bound makes the box of side `429` cold on
    that window (root 474), and the enlargement law carries it to every side `M ≥ 32 · 429`. -/
theorem simple_entry_box_of_oneLink
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β ≤ dobrushinColdCeiling L.repDim) {M : ℕ} (hM : 13728 ≤ M) :
    swapDefect4D G L.carrier.wilsonPlaq β M + 31 / 2800 ≤ 1 / 80 :=
  entry_box_of_cold_box L.carrier β (N := 429) (by norm_num)
    ((simple_dobrushin_cold_window G L).2.1 hβ hβ').1 (by omega)

open Aperanton.SimplyConnectedHeatKernelBridge4D in
/-- **`ERF12`.** THE GAP OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP WHOSE
    CARRIER IS FAITHFUL, FROM THE ONE-SIDED MATCHING AND THE FOUR REDUCED FORMS. On every base
    side `M ≥ 13728` and from every coupling `0 < x₀ ≤ 1 / (24 d)`: the one-sided matching of
    the defects of consecutive boxes along the orbit of `x₀` under the explicit two-loop step,
    with losses whose partial sums are at most `31 / 2800`, and the four reduced forms along
    the cold faithful two-loop schedules give a grounded theory whose gap is
    `log (20 / 17) / ℓ_conf`. No entry box is asked: it is `ERF11`. -/
theorem simple_groundedGap_of_oneSided_matching_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 13728 ≤ M) {x₀ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ dobrushinColdCeiling L.repDim)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ 31 / 2800)
    (hmatch : ∀ k : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k] x₀)
          (dyadicConfBase M k) + δ k)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have h0 : dyadicConfBase M 0 = M := by simp [dyadicConfBase]
  have hentry : swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq x₀
      (dyadicConfBase M 0) + 31 / 2800 ≤ 1 / 80 := by
    rw [h0]
    exact simple_entry_box_of_oneLink L hx₀.le hx₀' hM
  exact groundedGap_of_entry_oneSided_matching_and_reduced_forms L hfaith hℓ (by omega) hx₀ hΔ
    hentry hmatch hS3 hS4 hS5 hS6

/-- **`ERF12`.** THE SAME FROM A COLD ORBIT. For a compact connected simple
    Lie group whose carrier is faithful, on every base side `M > 0` and from every coupling
    `x₀ > 0`: if every box of the orbit of `x₀` under the explicit two-loop step is cold on
    the dyadic sides of the base, the four reduced forms along the cold faithful two-loop
    schedules give a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. -/
theorem simple_groundedGap_of_cold_orbit_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcold : ∀ k : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))^[k] x₀)
        (dyadicConfBase M k) ≤ 1 / 80)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
  groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ
    (coldSequence_of_cold_orbit_of_pos _ hM hx₀ hcold) hS3 hS4 hS5 hS6

open Aperanton.SimplyConnectedHeatKernelBridge4D in
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D in
open Aperanton.UnboundedCold in
/-- **`ERF13`.** COLD BOXES AT UNBOUNDED COUPLINGS FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP
    FROM THE COARSE STEP ALONE. With `c = 1 / (24 d)`: for every blocking ratio `b ≥ 1`, the
    coarse step with the loss `7 / 720` above the window (at every coupling `β_f ≥ c` and
    every side `N ≥ 32 · 13728`, some coupling `β_c` between `β_f - c` and `β_f - c / 2` with
    `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`) gives cold boxes at unbounded couplings. The losses of
    the steps are not asked to be summable. -/
theorem simple_unboundedCold_of_coarse_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {b : ℕ} (hb : 1 ≤ b)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, β_f - dobrushinColdCeiling L.repDim ≤ β_c ∧
        β_c ≤ β_f - dobrushinColdCeiling L.repDim / 2 ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 7 / 720) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hw := simple_dobrushin_cold_window G L
  have hc : 0 < dobrushinColdCeiling L.repDim := hw.1
  refine (unboundedCold_of_selfResettingStep_without_summability G L).1 (M₀ := 13728)
    (b_step := b) (β_floor := 0) (β_IR := dobrushinColdCeiling L.repDim)
    (Δ := dobrushinColdCeiling L.repDim / 2) (by norm_num) hb (by linarith) (by linarith)
    ?_ ?_
  · intro γ hγ hγ'
    exact (hw.2.1 hγ hγ').2 le_rfl
  · intro β_f N hN hβ
    obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
    exact ⟨β_c, by linarith, h2, h3⟩

open Aperanton.SimplyConnectedHeatKernelBridge4D in
open Aperanton.UnboundedCold in
/-- **`ERF14`.** THE GAP OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP WHOSE
    CARRIER IS FAITHFUL, FROM THE COARSE STEP, THE SANDWICH AND THE FOUR REDUCED FORMS. FROM
    the coarse step with the loss `7 / 720` above the window `β ≤ 1 / (24 d)` (in the place of
    the second statement), the sandwich by cold tilts above a threshold with its size
    condition (the first statement) and the four reduced forms along the cold faithful
    two-loop schedules: a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. The anchor is
    not asked: the coarse step gives a cold box above every threshold. -/
theorem simple_groundedGap_of_coarse_step_uvSandwich_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {b : ℕ} (hb : 1 ≤ b)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, β_f - dobrushinColdCeiling L.repDim ≤ β_c ∧
        β_c ≤ β_f - dobrushinColdCeiling L.repDim / 2 ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 7 / 720)
    {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hU := simple_unboundedCold_of_coarse_step L hb hstep
  have htop := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L (M₀ := 1) one_pos).mp hU
  obtain ⟨m_anchor, hm⟩ := (htop.eventually_ge_atTop β_uv).exists
  have hseq := coldSequence_of_uvSandwich_and_anchor L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl (M₀ := 1) hm hc1 hrem hsand
  exact groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq hS3 hS4 hS5 hS6

open Aperanton.SUNCompactSimpleLieGroup4D in
/-- **`ERF15`.** THE GAP OF SU(N), FOR EVERY `N ≥ 2`, FROM THE ONE-SIDED MATCHING AND THE FOUR
    REDUCED FORMS. On every base side `M ≥ 13728` and from every coupling
    `0 < x₀ ≤ 1 / (24 N)`: the one-sided matching along the orbit of `x₀` under the explicit
    two-loop step of the defining carrier, with losses whose partial sums are at most
    `31 / 2800`, and the four reduced forms along the cold faithful two-loop schedules give
    the grounded theory of SU(N) with the gap `log (20 / 17) / ℓ_conf`. -/
theorem sun_groundedGap_of_oneSided_matching_and_reduced_forms
    (N : ℕ) (hN : 2 ≤ N) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 13728 ≤ M)
    {x₀ : ℝ} {δ : ℕ → ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1 / (24 * (N : ℝ)))
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ 31 / 2800)
    (hmatch : ∀ k : ℕ,
      swapDefect4D (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq
          ((carrierTwoLoopStep (sunFaithfulGaugeCarrier N hN))^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq
          ((carrierTwoLoopStep (sunFaithfulGaugeCarrier N hN))^[k] x₀)
          (dyadicConfBase M k) + δ k)
    (hS3 : SignProductsAlongColdTwoLoopSchedules (sunFaithfulGaugeCarrier N hN) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules (sunFaithfulGaugeCarrier N hN) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules (sunFaithfulGaugeCarrier N hN) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules
      (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN) ℓ_conf) :
    ∃ T : GroundedYangMills4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN),
      T.Δ = Real.log (20 / 17) / ℓ_conf :=
  simple_groundedGap_of_oneSided_matching_and_reduced_forms
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN).faithful hℓ hM
    hx₀ hx₀' hΔ hmatch hS3 hS4 hS5 hS6

open Aperanton.SimplyConnectedHeatKernelBridge4D in
open Aperanton.UnboundedCold in
/-- **`ERF16`.** WHAT HOLDS FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP WITH NO HYPOTHESIS ON
    WILSON'S WEIGHT. On every base side `M ≥ 13728` and at every spacing `a_UV > 0`:
    (i) the Osterwalder–Schrader datum of the time-slice fields along the last cold couplings
    of the base has the mass gap `(13 / 80) / (M a_UV)` (root 395's
    `general_slice_gap_along_lastCold`);
    (ii) every one of those couplings is at least `1 / (24 d)`;
    (iii) those couplings tend to infinity exactly when there are cold boxes at unbounded
    couplings;
    (iv) and either there are cold boxes at unbounded couplings, or there is a critical
    coupling `βc > 0` at and above which every box of every side is hot, below which cold
    boxes accumulate, and near which every cold box is large. -/
theorem simple_gap_along_lastCold_floor_and_dichotomy
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] (hM : 13728 ≤ M)
    {a_UV : ℝ} (ha : 0 < a_UV) :
    Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      (∀ m : ℕ, dobrushinColdCeiling L.repDim ≤ lastColdScheduleOf G L M m) ∧
      (UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
        Tendsto (lastColdScheduleOf G L M) atTop atTop) ∧
      (UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∨
        ∃ βc : ℝ, 0 < βc ∧
          (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N →
            1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
          (∀ ε : ℝ, 0 < ε → ∃ β : ℝ, βc - ε < β ∧ β < βc ∧
            ∃ N : ℕ, 0 < N ∧ swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∧
          (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc →
            ∀ N : ℕ, 0 < N → N ≤ K → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N)) := by
  refine ⟨general_slice_gap_along_lastCold L M ha, fun m ↦ ?_,
    unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M),
    Aperanton.UnboundedColdDichotomy.critical_dichotomy L.carrier⟩
  have hr : 13728 ≤ Aperanton.rungN M m := by
    have h13 : 1 ≤ 13 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have : M ≤ 13 ^ m * M := Nat.le_mul_of_pos_left M (by omega)
    unfold Aperanton.rungN
    omega
  exact (simple_dobrushin_cold_window G L).2.2.1 hr

open Aperanton.SimplyConnectedHeatKernelBridge4D in
/-- **`ERF17`.** THE GAP AND THE DIRECTION OF THE COUPLINGS FROM ONE INEQUALITY, FOR EVERY
    COMPACT CONNECTED SIMPLE LIE GROUP. On every base side `M > 0` and at every spacing
    `a_UV > 0`: FROM the coarse step alone (for one blocking ratio `b ≥ 1`, at every coupling
    `β_f ≥ 1 / (24 d)` and every side `N ≥ 32 · 13728`, some coupling `β_c` between
    `β_f - 1 / (24 d)` and `β_f - 1 / (48 d)` with `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`): the
    Osterwalder–Schrader datum of the time-slice fields along the last cold couplings of the
    base has the mass gap `(13 / 80) / (M a_UV)`, and those couplings tend to infinity. The
    gap is `ERF16` (i) and takes no hypothesis; the coarse step is asked for the second
    clause alone. -/
theorem simple_gap_along_lastCold_and_tendsto_of_coarse_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {b : ℕ} (hb : 1 ≤ b)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, β_f - dobrushinColdCeiling L.repDim ≤ β_c ∧
        β_c ≤ β_f - dobrushinColdCeiling L.repDim / 2 ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 7 / 720) :
    Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop :=
  ⟨general_slice_gap_along_lastCold L M ha,
    (Aperanton.UnboundedCold.unboundedCold_iff_tendsto_lastColdScheduleOf G L
      (NeZero.pos M)).mp (simple_unboundedCold_of_coarse_step L hb hstep)⟩

/-! ## Section 9 (`ERF18` to `ERF20`). The last cold couplings; pairs of groups -/

open Aperanton.UnboundedColdDichotomy in
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D in
/-- **`ERF18`.** THE LAST COLD COUPLINGS OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP, WITH NO
    HYPOTHESIS ON WILSON'S WEIGHT. On every base side `M > 0`:
    (i) at every rung the box of the rung at its last cold coupling is exactly at the bar
    `1 / 80`;
    (ii) along the schedule that is identically zero the same boxes have defect `0`: the two
    schedules carry the same gap statement and are told apart by the defect of the rung's box;
    (iii) the last cold coupling of a side is strictly below the last cold coupling of the
    doubled side;
    (iv) the last cold couplings tend to infinity, or they tend to a critical coupling
    `βc > 0` at and above which every box of every side is hot and near which every cold box
    is large. -/
theorem simple_lastCold_at_the_bar_increasing_and_limit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
        (Aperanton.rungN M m) = 1 / 80) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq 0 (Aperanton.rungN M m) = 0) ∧
      (∀ N : ℕ, 0 < N → lastColdOf G L N < lastColdOf G L (2 * N)) ∧
      (Tendsto (lastColdOf G L) atTop atTop ∨
        ∃ βc : ℝ, 0 < βc ∧ Tendsto (lastColdOf G L) atTop (𝓝 βc) ∧
          (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N →
            1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
          (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc →
            ∀ N : ℕ, 0 < N → N ≤ K → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N)) :=
  ⟨fun m ↦ lastColdOf_bar G L (Aperanton.rungN_pos hM m),
    fun m ↦ swapDefect4D_beta_zero G L.carrier.wilsonPlaq (Aperanton.rungN M m),
    fun _ hN ↦ lastColdOf_lt_double G L hN,
    lastColdOf_tendsto_dichotomy G L⟩

section Pairs

open Aperanton.WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **`ERF19`.** A PAIR OF GAUGE GROUPS IS AT LEAST AS HOT AS EACH OF ITS TWO GROUPS. For two
    compact non-abelian gauge carriers, the swap defect of the first is at most the swap defect
    of the pair with the sum of the two actions (root 1248: the defect of the pair is the sum
    of the two; each is nonnegative). -/
theorem swapDefect4D_fst_le_pair {d e : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (D : CompactNonAbelianGaugeCarrier H e) (β : ℝ) (N : ℕ) :
    swapDefect4D G C.wilsonPlaq β N ≤
      swapDefect4D (G × H) (sumAction C.wilsonPlaq D.wilsonPlaq) β N := by
  rw [swapDefect4D_prod G H C.continuous_wilsonPlaq D.continuous_wilsonPlaq]
  have h := (D.interfaceICrit_swapDefect4D).hA_nonneg β N
  linarith

/-- **`ERF19`.** The same for the second group of the pair. -/
theorem swapDefect4D_snd_le_pair {d e : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (D : CompactNonAbelianGaugeCarrier H e) (β : ℝ) (N : ℕ) :
    swapDefect4D H D.wilsonPlaq β N ≤
      swapDefect4D (G × H) (sumAction C.wilsonPlaq D.wilsonPlaq) β N := by
  rw [swapDefect4D_prod G H C.continuous_wilsonPlaq D.continuous_wilsonPlaq]
  have h := (C.interfaceICrit_swapDefect4D).hA_nonneg β N
  linarith

/-- **`ERF19`.** COLD BOXES AT UNBOUNDED COUPLINGS PASS FROM A PAIR TO EACH OF ITS TWO GROUPS.
    If the pair of two gauge groups, with the sum of the two actions, has cold boxes at
    unbounded couplings, so has each group alone. -/
theorem unboundedCold_fst_and_snd_of_pair {d e : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (D : CompactNonAbelianGaugeCarrier H e)
    (h : UnboundedCold (swapDefect4D (G × H) (sumAction C.wilsonPlaq D.wilsonPlaq))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ∧ UnboundedCold (swapDefect4D H D.wilsonPlaq) := by
  refine ⟨fun B ↦ ?_, fun B ↦ ?_⟩
  · obtain ⟨β, hB, N, hN, hc⟩ := h B
    exact ⟨β, hB, N, hN, (swapDefect4D_fst_le_pair C D β N).trans hc⟩
  · obtain ⟨β, hB, N, hN, hc⟩ := h B
    exact ⟨β, hB, N, hN, (swapDefect4D_snd_le_pair C D β N).trans hc⟩

/-- **`ERF20`.** THE ENTRY BOX OF A PAIR OF COMPACT CONNECTED SIMPLE LIE GROUPS. With the sum
    of the two Wilson actions, at every side `M ≥ 13728` every coupling `β ≥ 0` that is at most
    `1 / (24 d)` for both carriers has the box of the pair under the bar by `27 / 2800`: each
    group's box is under `1 / 700` (`ERF11`) and the defect of the pair is their sum. -/
theorem pair_entry_box_of_oneLink
    (L₁ : IsCompactConnectedSimpleLieGroup G) (L₂ : IsCompactConnectedSimpleLieGroup H)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ dobrushinColdCeiling L₁.repDim)
    (hβ₂ : β ≤ dobrushinColdCeiling L₂.repDim) {M : ℕ} (hM : 13728 ≤ M) :
    swapDefect4D (G × H) (sumAction L₁.carrier.wilsonPlaq L₂.carrier.wilsonPlaq) β M +
      27 / 2800 ≤ 1 / 80 := by
  rw [swapDefect4D_prod G H L₁.carrier.continuous_wilsonPlaq L₂.carrier.continuous_wilsonPlaq]
  have h₁ := simple_entry_box_of_oneLink L₁ hβ hβ₁ hM
  have h₂ := simple_entry_box_of_oneLink L₂ hβ hβ₂ hM
  linarith

end Pairs

/-! ## Section 10 (`ERF21` to `ERF23`). The gap from one cold schedule -/

open Aperanton.UVOctaveScales4D in
open Aperanton.UVPlanarSquareCumulantDischarge4D in
/-- **`ERF21`.** AT THE IDENTITY COVER THE TWO SCHEDULES ARE ONE. For a compact connected simple
    Lie group whose carrier is faithful: the two-loop schedule of the group, multiplied by the
    ratio of the two normalisations of the coupling (which is `1`) and shifted by `0`, is the
    faithful two-loop schedule of the carrier at every rung; and the one-loop slope of the
    carrier is the one-loop slope of the group. -/
theorem twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (β₁ : ℝ) (δβ : ℕ → ℝ) (m : ℕ) :
    killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L *
          twoLoopBetaSchedule G L β₁ δβ m + 0 =
        faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m ∧
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) =
        oneLoopBetaSlope4D G L := by
  have hc : killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1 :=
    (killingRatios_eq_one_of_same_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl).1
  have h := killingCouplingRatio_pos_and_schedule_eq
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (fun _ ↦ 1) β₁ δβ m
  have hsl : (11 / (24 * Real.pi ^ 2)) * (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R =
      killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L *
        oneLoopBetaSlope4D G L := h.2.1
  have hsched := h.2.2.2
  rw [hc, one_mul] at hsl
  refine ⟨?_, hsl⟩
  rw [add_zero, hsched, hc]
  simp only [faithfulTwoLoopBetaSchedule, faithfulOneLoopSlope, one_mul]

/-- **`ERF22`.** THE FOUR REDUCED FORMS AT ONE SCHEDULE, ON LARGE TORI. At the schedule `β_sc`
    on the base side `M₁`, on every torus exponent `K` that tends to infinity and is at least
    `K_min`: the two products of one sign, the floor of Wilson's own four-point cumulant of the
    cell field, the test-free midpoint statement and the two-loop matching of Wilson's own
    two-point function. -/
def ReducedFormsAtScheduleOnLargeTori
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K_min : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
    RungMomentSignProductsUVWindowHyp F ℓ_conf M₁ K β_sc ∧
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K β_sc ∧
    TestFreeOffDiagMidpointHyp F ℓ_conf M₁ K β_sc ∧
    WilsonTwoLoopTwoPointMatch L ℓ_conf M₁ K β_sc

/-- **`ERF22`.** THE GAP FROM ONE COLD SCHEDULE. For a compact connected simple Lie group
    whose carrier is faithful: FROM one faithful two-loop schedule whose boxes of
    sides `2 ^ m * M₁` are cold, and the four reduced forms at that schedule on the tori above
    `K_min`: a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. Nothing is asked of any
    other schedule, of any other base side, or of a torus below `K_min`. -/
theorem groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β₁ : ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁)
    {δβ : ℕ → ℝ}
    (hδlo : ∀ m : ℕ,
      -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m)
    (hδ0 : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (K_min : ℕ → ℕ)
    (hforms : ReducedFormsAtScheduleOnLargeTori L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K_min
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) (NeZero.pos M₁) hβ₁ hδlo).1
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith β₁ δβ
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β₁ := by
    rw [← hslope]
    exact hβ₁
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m := fun m ↦ by
    rw [← hslope]
    exact hδlo m
  exact groundedGap_of_subExpMGF_fourLayer_at L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L hℓ hβ₁ hδlo hcold hβc hδG hδ0
    (fun m ↦ (hid m).1) K_min
    (fun K hK hK_top ↦
      coverSubExpMGFLayer2A_of_reduced_forms L hfaith hℓ M₁ K hβ_top
        (hforms K hK hK_top).1 (hforms K hK hK_top).2.1 (hforms K hK hK_top).2.2.1
        (hforms K hK hK_top).2.2.2)
    (fun K _ hK_top ↦
      layer3A_transfer_of_same_plaq_and_killing L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG hδ0 K hK_top
        fun m ↦ by
          rw [(hid m).1]
          exact hcold m)

/-- **`ERF23`.** THE FOUR FORMS ALONG THE COLD SCHEDULES GIVE THE FOUR FORMS AT EACH ONE. The
    four reduced forms asked along every cold faithful two-loop schedule (the hypotheses of
    `ERF5`) give, at each such schedule and on each base side, the hypothesis of `ERF22` with
    `K_min = 0`. -/
theorem reducedFormsAtSchedule_of_along
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ}
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    {M₁ : ℕ} [NeZero M₁] {β₁ : ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁)
    {δβ : ℕ → ℝ}
    (hδlo : ∀ m : ℕ,
      -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m)
    (hδ0 : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ReducedFormsAtScheduleOnLargeTori L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ (fun _ ↦ 0)
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ) :=
  fun K _ hK ↦
    ⟨hS3 K β₁ δβ hK hβ₁ hδlo hδ0 hcold, hS4 K β₁ δβ hK hβ₁ hδlo hδ0 hcold,
      hS5 K β₁ δβ hK hβ₁ hδlo hδ0 hcold, hS6 K β₁ δβ hK hβ₁ hδlo hδ0 hcold⟩

/-- **`ERF23`.** A LARGER `K_min` ASKS LESS. The four forms on the tori above `K_min` give the
    four forms on the tori above every exponent that is at least `K_min`. -/
theorem ReducedFormsAtScheduleOnLargeTori.mono
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {d : ℕ} {F : FaithfulGaugeCarrier G d}
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K_min K_min' : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : ReducedFormsAtScheduleOnLargeTori L F ℓ_conf M₁ K_min β_sc)
    (hle : ∀ m : ℕ, K_min m ≤ K_min' m) :
    ReducedFormsAtScheduleOnLargeTori L F ℓ_conf M₁ K_min' β_sc :=
  fun K hK hK_top ↦ h K (fun m ↦ (hle m).trans (hK m)) hK_top

/-! ## Section 11 (`ERF24` to `ERF27`). The complete theory from one cold schedule -/

section CompleteTheoryAtOneSchedule

open Filter Topology MeasureTheory Finset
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

/-- **`ERF24`.** THE LAYER 3B STATEMENT OF THE FOUR-LAYER WELD AT ONE SCHEDULE: root 625's
    `Layer3BSubExpMGFAtLatticeLimitHyp` with the base side `M₁`, the schedule `(β_cross, δβ_G)`
    of the group, the couplings `β_sc` of the cover and the torus exponent `K` fixed. The
    statement along every schedule quantifies over these five. -/
def Layer3BSubExpMGFAtScheduleHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (Δβ_1loop : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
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
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BSubExpMGFWardOPEHyp F_sc π_G L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf)

/-- **`ERF24`.** The Layer 3B statement along every schedule gives the statement at each one. -/
theorem layer3BSubExpMGFAtSchedule_of_atLatticeLimit
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} {Δβ_1loop : ℝ}
    (h : Layer3BSubExpMGFAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    Layer3BSubExpMGFAtScheduleHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop M₁ β_cross δβ_G β_sc K := by
  intro d_F F_faith C₀ hC₀ S hlaws ho4 hreal ν₀
  exact h (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀

/-- **`ERF25`.** THE WELD OF THE COMPLETE THEORY READS ONE SCHEDULE. FROM one faithful two-loop
    schedule of the cover whose boxes of sides `2 ^ m * M₁` are cold, one two-loop schedule of
    the group matched to it at every rung, and the Layer 2A bundle, the Layer 3A transfer and
    the Layer 3B statement at that schedule, each asked on every torus exponent that tends to
    infinity and is at least `K_min`: the grounded theory, the complete theory and the
    complete theory of a faithful carrier. The proof is root 625's
    `subExpMGF_fourLayer_clayComplete4D` after its schedule is drawn; it reads the three
    hypotheses at one exponent, `max (max (K₀ m) m) (K_min m)`. -/
theorem clayComplete4D_of_subExpMGF_fourLayer_at
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ_G : ℕ → ℝ} (hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
    (hδG_zero : Tendsto δβ_G atTop (𝓝 0))
    {Δβ_1loop : ℝ}
    (hβ_match : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
    (K_min : ℕ → ℕ)
    (hlayer2A_at : ∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
      CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3A_at : ∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_at : ∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
      Layer3BSubExpMGFAtScheduleHyp (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
        Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨d_F, ⟨F_faith⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  obtain ⟨K₀, hK_spec⟩ := exists_rescaled_doublings (fun m : ℕ ↦ 1 + |Z_F m|)
  obtain ⟨K, hK_ge, hK_level, hK_min⟩ :
      ∃ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) ∧ (∀ m : ℕ, m ≤ K m) ∧ ∀ m : ℕ, K_min m ≤ K m :=
    ⟨fun m ↦ max (max (K₀ m) m) (K_min m),
      fun m ↦ (le_max_left _ _).trans (le_max_left _ _),
      fun m ↦ (le_max_right _ _).trans (le_max_left _ _), fun m ↦ le_max_right _ _⟩
  obtain ⟨hK_top, hdecay_raw⟩ := hK_spec K hK_ge
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) := by
    intro p
    refine (hdecay_raw p).congr fun m ↦ ?_
    have hnn : 0 ≤ 1 + |Z_F m| := by linarith [abs_nonneg (Z_F m)]
    rw [abs_of_nonneg hnn]
  obtain ⟨C_ann₀, M_mgf, C_lf, δ_uv, aSeq, s₁, G_good, T₀, δ4, hC₀_ann, hM_mgf, hClf_nn,
    huv_pos, huv_le1, hδ4, hG_meas, hmgf_branch, hlf_sc, hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    hlayer2A_at K hK_min hK_top
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    rcases hmgf_branch with hmgf_rigid | ⟨stopCentred, hstop_meas, hstop_bdd, hstop_shift,
        hstop_tower, hmgf_stop⟩
    · obtain ⟨_hCann, hClin_ge1, hcAF_sc_pos, _hann, hoffB_lin, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf huv_pos huv_le1 hK_top β_sc aSeq s₁ G_good hG_meas
          hmgf_rigid hlf_sc hmid_tendsto hcoarse_af
      refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
        hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
      intro k δ hδ
      refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
      have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
        nlinarith
      have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
        pow_nonneg (le_trans zero_le_one hClin_ge1) k
      have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
      exact (hm y hy_sh hy_bl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)
    · obtain ⟨hCstop_ge1, hcAF_sc_pos, hoffB_sq, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf hClf_nn huv_pos huv_le1 hK_top β_sc aSeq s₁ stopCentred
          hstop_meas hstop_bdd hstop_shift hstop_tower G_good hG_meas
          hmgf_stop hlf_sc hmid_tendsto hcoarse_af
      exact ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ)), hCstop_ge1,
        hcAF_sc_pos, hoffB_sq, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L_sc := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ := hlayer3A_at K hK_min hK_top
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    set δ_eff : ℝ := min δ r_UV_3A
    have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv_3A
    have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV_3A
    have hδ_eff_le_uv : δ_eff ≤ r_UV_3A := min_le_right δ r_UV_3A
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk hδ_eff_pos hδ_eff_le_uv
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k δ_eff := fun i j hij ↦
      le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'
    rw [hβ_match m] at hm'
    exact hm'
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦
    faithfulTwoLoopBetaSchedule_pos_of_floor F_sc hβ_sc₁ hδ_sc₁_lo m
  obtain ⟨_hΛ_pos, ν₀, hν₀, _hN'_pos, _ha'_pos, _ha'_0, _hIR', _hβ'_pos, _hβ'_top,
    _hgi, _hsh, _hr0, _hloc, _hcont, _h2l, _h1l,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hβ_sc_pos Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]
      unfold twoPointRadialAF
      ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul :
        ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ :=
    hlayer3B_at K hK_min hK_top F_faith hC₀_ge1 S hlaws ho4 hreal ν₀
      hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
      hSchw1_zero hUrs
      hLat_af_ν₀
  obtain ⟨hcc, hccf⟩ :=
    layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope (iFinKerG := hπG_ker_fin.fintype)
      F_sc π_G L F_faith hℓ hβc hδG_lo
      hδG_zero K hK_top hν₀ hC₀_ge1 S hlaws hconv_G ho4 hEuclid hgap hUrs
      hcAF_G_pos hLat_af_ν₀ base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm β_sc r_max_sc
      hr_sc_zero
      hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
      hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed
      hbridge1_loc hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hΔ_full_le hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
      SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar
      secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress
      secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_lat_eq
      D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
      M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
      hrot_sc_mc hward_G hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp
      hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos hrefl_st q_norm hSpec_witnesses
      r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound C_ope hsite_ope_sc
  exact ⟨hgrounded, hcc, ⟨d_F, F_faith, hccf⟩⟩

end CompleteTheoryAtOneSchedule

section TowerStatementAtOneSchedule

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D

/-- **`ERF26`.** THE LAYER 3B STATEMENT AT ONE SCHEDULE FROM THE TOWER STATEMENT AT THAT
    SCHEDULE, at the identity cover. For a simply connected compact connected simple Lie
    group with a faithful carrier of its own plaquette function and Killing ratio: the
    thirteen dynamical clauses of the free-base tower class at the schedule
    `(M₁, β_cross, δβ_G, K)`, for every faithful carrier of the tower, give the Layer 3B
    statement of the weld at that schedule. The proof is root 960's passage to the
    cluster-free form after its schedule is fixed, then roots 669 and 659 at that schedule. -/
theorem layer3BSubExpMGFAtSchedule_of_freeBaseTowerClass_at
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hfb : Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F),
        FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G K) :
    Layer3BSubExpMGFAtScheduleHyp (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0 M₁ β_cross δβ_G β_sc K := by
  intro d_F F_faith C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch_β hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
    have hkL : 0 < killingRatio L := killingRatio_pos L
    have hrat1 : killingCouplingRatio F_sc L = 1 := by
      unfold killingCouplingRatio; rw [hcR]; exact div_self hkL.ne'
    have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ_G := by
      funext m
      have hm := hmatch_β m
      rw [hrat1, one_mul, add_zero] at hm
      exact hm.symm
    subst hβ_eq
    have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
      unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    have hsched :
        FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G K :=
      hfb hK_top hKm F_faith
    obtain ⟨b, z_tr, p_uv, γ_lf, M_mgf, r_UV, L_weib, c_weib,
      R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
      opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
      hz_ne, hZ_tr, hpoly, hwired,
      h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
      hsched hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    refine layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses F_sc L F_faith
      hplaq hℓ hz_ne M₁ β_cross δβ_G (twoLoopBetaSchedule G L β_cross δβ_G) K hK_top ν₀ hC₀ S
      hlaws ho4 hreal b hZ_tr hpoly p_uv hwired γ_lf M_mgf r_UV L_weib c_weib
      R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
      offScalarIdentityC wilsonC logPower ampBound C_ope
      ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
    intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    obtain ⟨ε_ope, hε0, hev⟩ := h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
    have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a' b') z) =
        (if a' = .scalar0pp ∧ b' = .scalar0pp then
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
        else offScalarIdentityC a' b' z) := by
      by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
    rw [hcid]
    exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  exact layer3B_bundle_of_identityCover_reduced L F_sc hplaq hcR hℓ F_faith β_cross δβ_G β_sc
    K ν₀ hC₀ S hlaws ho4 hreal _ hmatch_β
    (reduced_of_clusterFree L F_sc hcR hℓ F_faith β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal
      hβc hδ_lo hK_top hKm hmatch_β hcold hcf)

end TowerStatementAtOneSchedule

/-- **`ERF27`.** THE COMPLETE THEORY FROM ONE COLD SCHEDULE. For a simply connected compact
    connected simple Lie group whose carrier is faithful: FROM one faithful two-loop schedule
    whose boxes of sides `2 ^ m * M₁` are cold, the four reduced forms at that schedule on the
    tori above `K_min`, and the thirteen dynamical clauses of the free-base tower class at
    that schedule, for every faithful carrier and every torus exponent that tends to infinity
    with `K_min m ≤ K m` and `m ≤ K m`: the grounded theory, the complete theory and the
    complete theory of a faithful carrier. `ERF6` asks the four forms and the thirteen
    clauses along every cold schedule, on every base side. -/
theorem clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β₁ : ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁)
    {δβ : ℕ → ℝ}
    (hδlo : ∀ m : ℕ,
      -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m)
    (hδ0 : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (K_min : ℕ → ℕ)
    (hforms : ReducedFormsAtScheduleOnLargeTori L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K_min
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ))
    (hfb : ∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
      (∀ m : ℕ, m ≤ K m) → ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F),
        FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ β₁ δβ K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) (NeZero.pos M₁) hβ₁ hδlo).1
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith β₁ δβ
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β₁ := by
    rw [← hslope]
    exact hβ₁
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m := fun m ↦ by
    rw [← hslope]
    exact hδlo m
  exact clayComplete4D_of_subExpMGF_fourLayer_at L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hβ₁ hδlo hcold hβc hδG hδ0
    (fun m ↦ (hid m).1) K_min
    (fun K hK hK_top ↦
      coverSubExpMGFLayer2A_of_reduced_forms L hfaith hℓ M₁ K hβ_top
        (hforms K hK hK_top).1 (hforms K hK hK_top).2.1 (hforms K hK hK_top).2.2.1
        (hforms K hK hK_top).2.2.2)
    (fun K _ hK_top ↦
      layer3A_transfer_of_same_plaq_and_killing L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG hδ0 K hK_top
        fun m ↦ by
          rw [(hid m).1]
          exact hcold m)
    (fun K hK hK_top ↦
      layer3BSubExpMGFAtSchedule_of_freeBaseTowerClass_at L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ β₁ δβ _ K
        fun hK_top' hKm ↦ fun F_faith ↦ hfb K hK hK_top' hKm F_faith)

section EveryGroupAtOneSchedule

open Filter Topology MeasureTheory Finset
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

/-- **`ERF28`.** THE CLAY STATEMENTS FROM ONE COLD SCHEDULE PER GROUP. Suppose every compact
    connected simple Lie group `(G, L)` has a simply connected compact connected simple cover
    with a faithful carrier, a homomorphism onto `G` with finite kernel, a length `ℓ_conf > 0`,
    ONE faithful two-loop schedule of the cover whose boxes of sides `2 ^ m * M₁` are cold, one
    two-loop schedule of the group matched to it at every rung, and an exponent `K_min` such
    that, on every torus exponent that tends to infinity and is at least `K_min`, the Layer 2A
    bundle, the Layer 3A transfer and the Layer 3B statement hold AT THAT SCHEDULE. Then the
    uniform-carrier statement and the statement of the target hold. Root 625's
    `subExpMGF_allSimple_clayStatements4D` asks the three along every cold schedule of the
    cover, on every base side and every torus exponent. -/
theorem clayStatements4D_of_one_cold_schedule_per_group
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (M₁ : ℕ) (_ : NeZero M₁)
        (β_sc₁ : ℝ) (_hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
        (δβ_sc₁ : ℕ → ℝ) (_hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
        (β_cross : ℝ) (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        (δβ_G : ℕ → ℝ) (_hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
        (_hδG_zero : Tendsto δβ_G atTop (𝓝 0)) (Δβ_1loop : ℝ) (K_min : ℕ → ℕ),
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
        (∀ m : ℕ,
          killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
            faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) ∧
        (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
          CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) ∧
        (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
                let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let Z_sc := killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField F_sc Z_sc β_sc
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
        (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
          Layer3BSubExpMGFAtScheduleHyp (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L
            ℓ_conf Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K)) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  have hunif : ClayYangMillsUniformCarrierStatement4D := by
    intro G _ _ _ _ _ _ _ _ L
    obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
      ℓ_conf, hℓ, M₁, hM₁, β_sc₁, hβ_sc₁, δβ_sc₁, hδ_sc₁_lo, β_cross, hβc, δβ_G, hδG_lo,
      hδG_zero, Δβ_1loop, K_min, hcold₁, hβ_match, hlayer2A_at, hlayer3A_at, hlayer3B_at⟩ :=
      hall G L
    exact (clayComplete4D_of_subExpMGF_fourLayer_at L_sc F_sc L π_G hπG_ker_fin
      hℓ hβ_sc₁ hδ_sc₁_lo hcold₁ hβc hδG_lo hδG_zero hβ_match K_min
      hlayer2A_at hlayer3A_at hlayer3B_at).2.1
  exact ⟨hunif, clayYangMillsUniformCarrier_implies_statement4D hunif⟩

end EveryGroupAtOneSchedule

end

end Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
