/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SparseWilsonResponse4D
import Aperanton.RepairedWall1ClayCompleteBridge4D
import Aperanton.OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D
import Aperanton.ClayMasterAssembly4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.FluxSurfaceGasStarTableAndColdWindowStatement4D

/-!
# Coupling-interpolation bounds of the comparison, and the bridge from the cold window to the
# threshold of the two-loop sandwich as one interpolation bound

Namespace
`Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D`.
The module imports root 1405 (`SparseWilsonResponse4D`, for the nodes `node y h n i = y + i (h / n)`
of a mesh of couplings and the telescoping sum over them), root 1406
(`RepairedWall1ClayCompleteBridge4D`), root 1283
(`OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D`), root 1264 (`ClayMasterAssembly4D`),
root 701 (`FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`) and root 1305
(`FluxSurfaceGasStarTableAndColdWindowStatement4D`), and uses their statements by name.

## What it binds
`A(β, N) = swapDefect4D G s β N` is the comparison of the side `N` at the coupling `β`.
`E_h(β, N) = meanActionHalf s β N` and `E_f(β, N) = meanActionFull s β N` are the mean actions of
the half box and of the full box under Wilson's weight; `defectSlope = 2 E_h - E_f` is the
derivative of the comparison in the coupling at `β > 0` (`SwapDefectSlope4D`). A box `(β, N)` is
cold when `A(β, N) ≤ 1 / 80`; `ColdCoupling A b` (root 800) says that some box is cold at `b`;
`UnboundedCold A` (`UnboundedColdCouplings4D`) says that there are cold boxes at couplings as
large as asked; `lastColdOf G L N` is the last cold coupling of the side `N`. The cold windows
on file are `[0, 1 / (24 d)]` at every side `N ≥ 13728`, for every compact connected simple Lie
group with a carrier of dimension `d` (root 474), and `[0, 241 / 2000]` from some side on for
SU(2) (root 497). A threshold `β_uv` is a coupling at which root 1264 asks the anchor of its
Route B: the sandwich by cold tilts of root 942 with its two size conditions, the first of
which is that `β_uv` is at least the one-loop slope of the carrier.

## What it proves
* `CIB1` (`swapDefect4D_sub_le_mixed_means`, `mixed_means_le_swapDefect4D_sub`,
  `swapDefect4D_sub_eq_integral_defectSlope`, `swapDefect4D_eq_integral_defectSlope`,
  `swapDefect4D_sub_le_of_defectSlope_le`). THE RISE BETWEEN TWO COUPLINGS. For every compact
  group, every continuous plaquette function, every side and all couplings `y, y' ≥ 0`, in
  either order:
  `(y' - y) (2 E_h(y) - E_f(y')) ≤ A(y') - A(y) ≤ (y' - y) (2 E_h(y') - E_f(y))`.
  Each bound is the tangent line of `log Z` taken for the half box at one coupling and for the
  full box at the other. For `0 ≤ y ≤ y'` the rise is the integral of the slope over `[y, y']`,
  and `A(y)` is the integral of the slope over `[0, y]`. If the slope is at most `S` on
  `[y, y + h]`, `y, h ≥ 0`, the rise over the step is at most `S h`.
* `CIB2` (`upperMeanSum`, `lowerMeanSum`, `node_nonneg`, `meanSums_enclose`,
  `upperMeanSum_sub_lowerMeanSum`, `lowerMeanSum_le_upperMeanSum`, `abs_meanActionHalf_le`,
  `abs_meanActionFull_le`, `upperMeanSum_sub_lowerMeanSum_le`, `exists_meanSums_width_lt`,
  `sub_lt_iff_exists_upperMeanSum_lt`, `lt_sub_iff_exists_lt_lowerMeanSum`,
  `tendsto_upperMeanSum`, `tendsto_lowerMeanSum`, `upperMeanSum_zero_step`,
  `lowerMeanSum_zero_step`, `carrier_upperMeanSum_le`). THE MESH. For a step `h` cut in `n` equal
  parts, with the nodes `t_i = y + i h / n`:
  `upperMeanSum s N y h n = ∑_{i < n} (h / n) (2 E_h(t_{i+1}) - E_f(t_i))` and
  `lowerMeanSum s N y h n = ∑_{i < n} (h / n) (2 E_h(t_i) - E_f(t_{i+1}))`.
  For `y, h ≥ 0` and `n > 0` the rise `A(y + h) - A(y)` lies between the lower sum and the upper
  sum. The upper sum minus the lower sum is exactly
  `(h / n) (2 (E_h(y + h) - E_h(y)) + (E_f(y + h) - E_f(y)))`: it is nonnegative for `h ≥ 0`, at
  most `384 B N⁴ h / n` for `|s| ≤ B`, and below every `ε > 0` from some `n` on. So the sums are
  exact: the rise is below a number `r` if and only if some upper sum is, it is above `r` if and
  only if some lower sum is, and both sums tend to the rise as `n` grows. At `h = 0` both sums
  are `0`. For a gauge carrier of dimension `d` the upper sum is at most `96 d N⁴ h`. (The mean
  actions do not decrease with the coupling, so the two sums are the upper and the lower sum of
  the slope written as a difference of two nondecreasing functions.)
* `CIB3` (`cold_double_of_upperMeanSum_add_le`, `cold_double_of_upperMeanSum`,
  `cold_double_of_base_box_and_upperMeanSum`, `cold_double_of_base_box_and_defectSlope_le`,
  `cold_ladder_of_upperMeanSums`, `carrier_cold_double_of_step_le`, `onePartStep`,
  `onePartStep_nonneg`, `carrier_cold_ladder_of_onePartSteps`, `sum_onePartStep`,
  `lastColdOf_add_le_double_of_upperMeanSum`, `lastColdOf_dyadic_ge_of_upperMeanSums`). THE
  DOUBLING FROM ONE UPPER SUM. For the real part of the character of a continuous unitary
  representation of a compact group, `y, h ≥ 0` and `n > 0`: if the comparison of the box
  `(y, N)` plus one upper sum of the side `N` from `y` over the step `h` is at most `1 / 75`,
  the box `(y + h, 2 N)` is cold. From a cold box `(y, N)` the upper sum is asked at most
  `1 / 1200`; from a cold box `(β₀, N₀)` of a smaller side, `N ≥ 32 N₀`, it is asked at most
  `1 / 84`, and a bound `S` of the slope of the side `N` on `[β₀, β₀ + h]` with `S h ≤ 1 / 84`
  does in its place. Finitely many steps along the sides `2 ^ k M`, each with an upper sum at
  most `1 / 1200`, give the cold box `(y₀ + h_0 + ... + h_{K-1}, 2 ^ K M)`. For a gauge
  carrier of dimension `d` and a cold box `(y, N)`, the mesh of one part gives the cold box
  `(y + h, 2 N)` at every step with `115200 d N⁴ h ≤ 1`: no upper sum is asked. So from a cold
  box `(y₀, M)` the ladder of the steps `1 / (115200 d (2 ^ k M)⁴)` asks nothing: the box of
  the side `2 ^ K M` is cold at `y₀` plus the sum of the first `K` of them, and for `d, M > 0`
  that sum is `(1 - (1 / 16) ^ K) / (108000 d M⁴)`. For a compact connected simple Lie group,
  with `b_N` the last cold coupling of the side `N`: an upper sum at most `1 / 1200` from `b_N`
  over the step `h` gives `b_N + h ≤ b_{2N}`, and finitely many doublings add their steps.
* `CIB4` (`exists_side_swapDefect4D_lt`, `CouplingInterpolationBound`, `interpolationBound_mono`,
  `exists_coldCoupling_ge_of_interpolationBound`, `interpolationBound_of_coldCoupling_ge`,
  `exists_coldCoupling_ge_iff_interpolationBound`, `interpolationBound_iff_of_levels`,
  `interpolationBound_of_defectSlope_le`, `unboundedCold_iff_forall_interpolationBound`,
  `exists_coldCoupling_ge_iff_interpolationBound_from_zero`,
  `unboundedCold_iff_forall_interpolationBound_from_zero`,
  `simple_exists_coldCoupling_ge_iff_interpolationBound`,
  `simple_unboundedCold_iff_forall_interpolationBound`,
  `su2_exists_coldCoupling_ge_iff_interpolationBound`, `su2_step_gt_of_firstSizeCondition`).
  THE BRIDGE IS THE INTERPOLATION BOUND. `CouplingInterpolationBound s β₀ N₀ β_uv r` is the
  statement: there are a side `N ≥ 32 N₀`, a step `h ≥ 0` with `β_uv ≤ β₀ + h` and `n > 0`
  with `upperMeanSum s N β₀ h n < r`. It passes to every smaller threshold, every smaller `N₀`
  and every larger level. For the real part of the character of a continuous unitary
  representation: a coupling with a cold box has, for every `r > 0`, a box whose comparison is
  below `r`. So, for `β₀ ≥ 0`, a cold coupling at or above `β_uv` gives the bound from `β₀` at
  every level `r > 0` and every `N₀`; and FROM A COLD BOX `(β₀, N₀)`, `N₀ > 0`, the bound at a
  level `r ≤ 1 / 84` gives a cold coupling at or above `β_uv`. Hence, from a cold box
  `(β₀, N₀)` and at every level `0 < r ≤ 1 / 84`: SOME COUPLING AT OR ABOVE `β_uv` IS COLD IF
  AND ONLY IF THE BOUND HOLDS; the bound at one such level is the bound at every such level;
  and THERE ARE COLD BOXES AT COUPLINGS AS LARGE AS ASKED IF AND ONLY IF THE BOUND HOLDS TO
  EVERY THRESHOLD. For every compact group and every continuous plaquette function, a bound
  `S` of the slope of one side `N ≥ 32 N₀` on `[β₀, β₀ + h]` with `S h < r` gives the bound.
  The cold box is on file in three cases, in which it is not asked: from the coupling `0` (the
  box `(0, 1)`); for a compact connected simple Lie group from `1 / (24 d)` (root 474's box
  `(1 / (24 d), 429)`, so the sides are `N ≥ 13728`); for SU(2) from `241 / 2000` (a box
  `(241 / 2000, N₀)` of root 497). For SU(2), a faithful carrier whose constant is the Killing
  ratio of the group and a threshold that meets the first size condition, every step from
  `241 / 2000` to the threshold is longer than `31 / 500`. `1 / 84` is `1 / 75 - 1 / 700`:
  `1 / 75` is the bar of the doubling law of root 122's module, and `1 / 700` bounds the
  comparison of every side from thirty-two times a cold side on, at the same coupling.
* `CIB5` (`anchor_of_interpolationBound`, `anchor_iff_interpolationBound`,
  `freeLanding_iff_interpolationBound`, `sandwichRoute_of_interpolationBound`,
  `groundedTheory_of_interpolationBound_and_sandwich`,
  `completeTheory_of_interpolationBound_and_sandwich`,
  `wall1GroundedColdRoute_of_interpolationBound`). THE WELDS. For a compact connected simple Lie
  group, FROM a cold box `(β₀, N₀)` and the bound from it to `β_uv` at a level `r ≤ 1 / 84`:
  `β_uv` is at most the last cold schedule of some base side at the index `0` (root 1283's
  anchor), and at a level `0 < r ≤ 1 / 84` the anchor at some base side holds if and only if
  the bound does; with the two size conditions and the sandwich above `β_uv` this is Route B
  of root 1264 on that base side; with the four statements on the fields it gives a grounded
  theory whose gap is `log (20 / 17) / ℓ_conf`, and for a simply connected group, with the
  statement on the tower, the complete theory (root 1283's `OCA8`, `OCA9`). Root 945's free
  landing on `[β_anchor, β_uv)` from a cold coupling `β_anchor` holds if and only if the bound
  from a cold box `(β₀, N₀)` to `β_uv` holds (root 1283's `OCA6`, then `CIB4`). For a faithful
  carrier: FROM a cold box, the bound from it to the threshold of root 1406 and root 1406's
  step: root 1406's route from one anchor.
* `CIB6` (`exists_band_slope_gt_of_lastColdOf_lt`,
  `exists_band_slope_gt_of_not_interpolationBound`). WHAT A BRIDGE THAT IS NOT CROSSED FORCES,
  WITH THE RATE. For a compact connected simple Lie group, a base side `M > 0` and `n ≥ 1`,
  with `b_k` the last cold coupling of the side `2 ^ k M`: if `b_n < β_uv`, then at some rung
  `k < n` there is a coupling `c` with `b_k ≤ c < β_uv`, `A(c, 2 ^ k M) ≤ 1 / 75` and
  `defectSlope` above `n / (1200 (β_uv - b_0))`. If the bound from a coupling `β₀ ≥ 0` to
  `β_uv` fails at one level `r > 0`, this holds at every base side and every `n ≥ 1`.

## From which hypotheses
Every statement takes the hypotheses it names and no other: a compact group with a continuous
plaquette function, or the real part of the character of a continuous unitary representation,
or a gauge carrier, or a compact connected simple Lie group. A bound of the slope is a
hypothesis of `swapDefect4D_sub_le_of_defectSlope_le`,
`cold_double_of_base_box_and_defectSlope_le` and `interpolationBound_of_defectSlope_le`, and of
no other statement. In `CIB3` the upper sums are hypotheses; `carrier_cold_double_of_step_le`
asks a cold box and a bound of the step, and `carrier_cold_ladder_of_onePartSteps` asks a cold
box: neither asks an upper sum. In `CIB4` the cold box at the start is a hypothesis of the
general statements, and it is on file in the three cases named;
`su2_step_gt_of_firstSizeCondition` asks the first size condition. The statements of `CIB5`
take a cold box and the interpolation bound as hypotheses, and with them the sandwich, the
four statements on the fields and the statement on the tower where they name them;
`anchor_iff_interpolationBound` and `freeLanding_iff_interpolationBound` are equivalences and
take none of these three.

## What is on file and what is added
On file: the tangent line of `log Z` and the bounds of the slope on a window
(`SwapDefectSlope4D`); the constant `192 d N⁴` of the comparison in the coupling and a cold box
kept over a step of the order `N⁻⁴` (`ColdSetStructure4D`); the mean value form of the rise
(root 753) and the rise from a bound of the slope, for a faithful carrier at a positive
coupling (root 1411); the step from the slope at one coupling and a bound of the curvature,
`s δ + (K / 2) δ² ≤ 1 / 1200` (root 1400, `MUV7`); the gain of a doubling from a bound of the
slope on the band, its series form and the couplings of large slope where cold boxes at
unbounded couplings fail (roots 122, 673, 701); one cold coupling at or above the threshold
as the anchor and as the free landing (root 1283); cold boxes at unbounded couplings as the
gain of root 800, as the limit of the last cold couplings (`UnboundedColdCouplings4D`) and as
the anchor at every threshold (root 1264); for SU(2), the window up to `241 / 2000` as a
statement, `73 / 400` below every threshold that meets the first size condition (root 1305),
and the anchor from a family of interdependences on a window (root 1407); the mesh of
couplings, used for the logarithm of the fibre integral at a fixed coarse field (root 1405).
Added here: the two-sided bound of the rise of the comparison by mean actions at the two
ends; the mesh sums with their exact difference and their exactness; the doubling from an
upper sum, which asks first moments only, and from a bound of the slope of one side over the
whole step; the ladder that asks nothing, with the sum of its steps; the interpolation bound
and its equivalence with a cold coupling at or above the threshold, with the anchor, with the
free landing and, taken to every threshold, with cold boxes at unbounded couplings; the welds
from the bound; the length of the step for SU(2); and the rate of `CIB6`, which is the finite
form of root 673's `FS6` with the constant of root 122.

## What it does not prove
No mean action of Wilson's weight is computed or bounded at any coupling of any group, beyond
the bounds by the number of plaquettes. The one cold box above a given cold box that is proved
here with no hypothesis is that of the ladder that asks nothing, and its couplings stay within
`1 / (108000 d M⁴)` of the coupling of its box of the side `M`. THE CROSSING FROM THE COLD
WINDOW TO THE THRESHOLD OF THE SANDWICH IS NOT PROVED HERE, for any group; in the modules
named above it is a hypothesis, in each of its forms. For SU(2) the step it asks is longer
than `31 / 500`. By `CIB4` the crossing is the bound, and the bound is one finite list: `2 n`
mean actions of Wilson's weight on boxes of one side `N`, at the nodes of a mesh from the end
of the cold window to the threshold, with one weighted difference below `1 / 84`. That is an
equivalence, not a shorter road: the list holds mean actions at couplings above the cold
window, where the one bound of `2 E_h - E_f` used in this module is of the order `N⁴`, and by
the width of `CIB2` a mesh that resolves the rise of the side `N` to a fixed accuracy over a
step `h` is known to need at most the order `N⁴ h` nodes and is not known to need fewer.
`CIB6` computes no slope; it says that where the bridge is not crossed the slope on the band
is above a multiple of the number of doublings at some rung, and it gives no bound of a slope
from above. The welds of `CIB5` take the sandwich, the four statements on the fields and the
statement on the tower as hypotheses: none of them is proved here.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D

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
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.OneColdBoxAnchor
open Aperanton.ClayMasterAssembly4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.SparseResponse (node node_succ mesh_tel)
open Aperanton.UnboundedCold (UnboundedCold)

noncomputable section

/-! ## Section 1 (`CIB1`). The rise of the comparison between two couplings -/

section CIB1RiseBetweenTwoCouplings

/-- The algebra of the upper bound of the rise. -/
private lemma rise_algebra_upper {a a' b b' Eh' Ef y y' : ℝ}
    (h1 : a' + (y - y') * Eh' ≤ a) (h2 : b + (y' - y) * Ef ≤ b') :
    2 * a' - b' - (2 * a - b) ≤ (y' - y) * (2 * Eh' - Ef) := by
  linarith

/-- The algebra of the lower bound of the rise. -/
private lemma rise_algebra_lower {a a' b b' Eh Ef' y y' : ℝ}
    (h1 : a + (y' - y) * Eh ≤ a') (h2 : b' + (y - y') * Ef' ≤ b) :
    (y' - y) * (2 * Eh - Ef') ≤ 2 * a' - b' - (2 * a - b) := by
  linarith

/-- **`CIB1a` (`swapDefect4D_sub_le_mixed_means`). THE RISE FROM ABOVE.** For every compact group,
    every continuous plaquette function, every side `N` and all couplings `y, y' ≥ 0`, in either
    order: the comparison at `y'` minus the comparison at `y` is at most `y' - y` times twice
    the mean action of the half box at `y'` minus the mean action of the full box at `y`. The
    tangent line of `log Z` is taken at `y'` for the half box and at `y` for the full box. -/
theorem swapDefect4D_sub_le_mixed_means
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) :
    swapDefect4D G s y' N - swapDefect4D G s y N ≤
      (y' - y) * (2 * Klitys.meanActionHalf s y' N - Klitys.meanActionFull s y N) := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    have h1 := Klitys.log_wilsonPartition4D_tangent hs y' y (boxHalf4D N)
    have h2 := Klitys.log_wilsonPartition4D_tangent hs y y' (boxFull4D N)
    rw [swapDefect4D_of_nonneg G s hy' hN, swapDefect4D_of_nonneg G s hy hN,
      Klitys.meanActionHalf_of_pos s y' hN, Klitys.meanActionFull_of_pos s y hN]
    exact rise_algebra_upper h1 h2
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [swapDefect4D, Klitys.meanActionHalf, Klitys.meanActionFull]

/-- **`CIB1a` (`mixed_means_le_swapDefect4D_sub`). THE RISE FROM BELOW.** For every compact group,
    every continuous plaquette function, every side `N` and all couplings `y, y' ≥ 0`, in either
    order: the comparison at `y'` minus the comparison at `y` is at least `y' - y` times twice
    the mean action of the half box at `y` minus the mean action of the full box at `y'`. -/
theorem mixed_means_le_swapDefect4D_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) :
    (y' - y) * (2 * Klitys.meanActionHalf s y N - Klitys.meanActionFull s y' N) ≤
      swapDefect4D G s y' N - swapDefect4D G s y N := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    have h1 := Klitys.log_wilsonPartition4D_tangent hs y y' (boxHalf4D N)
    have h2 := Klitys.log_wilsonPartition4D_tangent hs y' y (boxFull4D N)
    rw [swapDefect4D_of_nonneg G s hy' hN, swapDefect4D_of_nonneg G s hy hN,
      Klitys.meanActionHalf_of_pos s y hN, Klitys.meanActionFull_of_pos s y' hN]
    exact rise_algebra_lower h1 h2
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [swapDefect4D, Klitys.meanActionHalf, Klitys.meanActionFull]

/-- **`CIB1b` (`swapDefect4D_sub_eq_integral_defectSlope`). THE RISE IS THE INTEGRAL OF THE
    SLOPE.** For every compact group, every continuous plaquette function, every side and
    `0 ≤ y ≤ y'`: the comparison at `y'` minus the comparison at `y` is the integral over
    `[y, y']` of twice the mean action of the half box minus the mean action of the full box. -/
theorem swapDefect4D_sub_eq_integral_defectSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y') (N : ℕ) :
    swapDefect4D G s y' N - swapDefect4D G s y N =
      ∫ t in y..y', Klitys.defectSlope s t N := by
  by_cases hN : 0 < N
  · have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun b : ℝ ↦ swapDefect4D G s b N) (f' := fun t : ℝ ↦ Klitys.defectSlope s t N) hyy'
      (Aperanton.Ekpyrosis.continuous_swapDefect4D G hs N).continuousOn
      (fun x hx ↦ Klitys.hasDerivAt_swapDefect4D hs (lt_of_le_of_lt hy hx.1) hN)
      ((Klitys.continuous_defectSlope hs N).intervalIntegrable y y')
    exact hF.symm
  · have hN0 : N = 0 := by omega
    subst hN0
    have h0 : ∀ t : ℝ, Klitys.defectSlope s t 0 = 0 := fun t ↦ by
      unfold Klitys.defectSlope
      rw [Klitys.meanActionHalf_side_zero, Klitys.meanActionFull_side_zero]
      ring
    simp [swapDefect4D, h0]

/-- **`CIB1b` (`swapDefect4D_eq_integral_defectSlope`).** For every compact group, every
    continuous plaquette function, every side and `y ≥ 0`: the comparison at `y` is the integral
    of the slope over `[0, y]`. The comparison vanishes at the coupling `0`. -/
theorem swapDefect4D_eq_integral_defectSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    swapDefect4D G s y N = ∫ t in (0 : ℝ)..y, Klitys.defectSlope s t N := by
  have hrise := swapDefect4D_sub_eq_integral_defectSlope hs (le_refl (0 : ℝ)) hy N
  rw [swapDefect4D_beta_zero, sub_zero] at hrise
  exact hrise

/-- **`CIB1c` (`swapDefect4D_sub_le_of_defectSlope_le`). THE RISE FROM A BOUND OF THE SLOPE.** For
    every compact group, every continuous plaquette function, every side, `y ≥ 0` and `h ≥ 0`:
    if twice the mean action of the half box minus the mean action of the full box is at most
    `S` at every coupling of `[y, y + h]`, the comparison at `y + h` minus the comparison at `y`
    is at most `S h`. Root 1411 holds this for a faithful carrier at a positive coupling and a
    positive side; here the coupling `0` and the side `0` are allowed. -/
theorem swapDefect4D_sub_le_of_defectSlope_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h S : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ)
    (hS : ∀ t ∈ Set.Icc y (y + h), Klitys.defectSlope s t N ≤ S) :
    swapDefect4D G s (y + h) N - swapDefect4D G s y N ≤ S * h := by
  have hle : y ≤ y + h := le_add_of_nonneg_right hh
  calc swapDefect4D G s (y + h) N - swapDefect4D G s y N
      = ∫ t in y..(y + h), Klitys.defectSlope s t N :=
        swapDefect4D_sub_eq_integral_defectSlope hs hy hle N
    _ ≤ ∫ _t in y..(y + h), S :=
        intervalIntegral.integral_mono_on hle
          ((Klitys.continuous_defectSlope hs N).intervalIntegrable y (y + h))
          intervalIntegrable_const hS
    _ = S * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end CIB1RiseBetweenTwoCouplings

/-! ## Section 2 (`CIB2`). The mesh: two sums of mean actions that enclose the rise -/

section CIB2Mesh

/-- **`CIB2` (`upperMeanSum`). THE UPPER SUM.** For a plaquette function `s`, a side `N`, a
    coupling `y`, a step `h` and `n` parts, with the nodes `t_i = y + i h / n`: the sum over
    `i < n` of `h / n` times twice the mean action of the half box at `t_{i+1}` minus the mean
    action of the full box at `t_i`. -/
def upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : ℕ) (y h : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, h / (n : ℝ) *
    (2 * Klitys.meanActionHalf s (node y h n (i + 1)) N -
      Klitys.meanActionFull s (node y h n i) N)

/-- **`CIB2` (`lowerMeanSum`). THE LOWER SUM.** The sum over `i < n` of `h / n` times twice the
    mean action of the half box at `t_i` minus the mean action of the full box at `t_{i+1}`. -/
def lowerMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : ℕ) (y h : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, h / (n : ℝ) *
    (2 * Klitys.meanActionHalf s (node y h n i) N -
      Klitys.meanActionFull s (node y h n (i + 1)) N)

/-- **`CIB2` (`node_nonneg`).** The nodes of a mesh from a coupling `y ≥ 0` over a step `h ≥ 0`
    are nonnegative. -/
lemma node_nonneg {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (n i : ℕ) : 0 ≤ node y h n i := by
  unfold node
  have h1 : (0 : ℝ) ≤ (i : ℝ) * (h / (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg i) (div_nonneg hh (Nat.cast_nonneg n))
  linarith

/-- **`CIB2a` (`meanSums_enclose`). THE TWO SUMS ENCLOSE THE RISE.** For every compact group,
    every continuous plaquette function, every side, `y, h ≥ 0` and `n > 0`: the comparison at
    `y + h` minus the comparison at `y` is at least the lower sum and at most the upper sum. -/
theorem meanSums_enclose
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ) {n : ℕ}
    (hn : 0 < n) :
    lowerMeanSum s N y h n ≤ swapDefect4D G s (y + h) N - swapDefect4D G s y N ∧
      swapDefect4D G s (y + h) N - swapDefect4D G s y N ≤ upperMeanSum s N y h n := by
  have htel : (∑ i ∈ Finset.range n,
      (swapDefect4D G s (node y h n (i + 1)) N - swapDefect4D G s (node y h n i) N)) =
      swapDefect4D G s (y + h) N - swapDefect4D G s y N :=
    mesh_tel (fun t ↦ swapDefect4D G s t N) y h hn
  have hstep : ∀ i : ℕ, node y h n (i + 1) - node y h n i = h / (n : ℝ) := fun i ↦ by
    rw [node_succ]
    ring
  rw [← htel]
  constructor
  · unfold lowerMeanSum
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ht := mixed_means_le_swapDefect4D_sub hs (node_nonneg hy hh n i)
      (node_nonneg hy hh n (i + 1)) N
    rw [hstep i] at ht
    exact ht
  · unfold upperMeanSum
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ht := swapDefect4D_sub_le_mixed_means hs (node_nonneg hy hh n i)
      (node_nonneg hy hh n (i + 1)) N
    rw [hstep i] at ht
    exact ht

/-- **`CIB2b` (`upperMeanSum_sub_lowerMeanSum`). THE EXACT DIFFERENCE OF THE TWO SUMS.** For
    `n > 0`: the upper sum minus the lower sum is `h / n` times twice the rise of the mean action
    of the half box over the step plus the rise of the mean action of the full box over the
    step. The sum telescopes; no derivative is taken. -/
theorem upperMeanSum_sub_lowerMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : ℕ) (y h : ℝ) {n : ℕ} (hn : 0 < n) :
    upperMeanSum s N y h n - lowerMeanSum s N y h n =
      h / (n : ℝ) * (2 * (Klitys.meanActionHalf s (y + h) N - Klitys.meanActionHalf s y N) +
        (Klitys.meanActionFull s (y + h) N - Klitys.meanActionFull s y N)) := by
  have htel : (∑ i ∈ Finset.range n,
      (h / (n : ℝ) * (2 * Klitys.meanActionHalf s (node y h n (i + 1)) N +
          Klitys.meanActionFull s (node y h n (i + 1)) N) -
        h / (n : ℝ) * (2 * Klitys.meanActionHalf s (node y h n i) N +
          Klitys.meanActionFull s (node y h n i) N))) =
      h / (n : ℝ) * (2 * Klitys.meanActionHalf s (y + h) N +
          Klitys.meanActionFull s (y + h) N) -
        h / (n : ℝ) * (2 * Klitys.meanActionHalf s y N + Klitys.meanActionFull s y N) :=
    mesh_tel (fun t ↦ h / (n : ℝ) * (2 * Klitys.meanActionHalf s t N +
      Klitys.meanActionFull s t N)) y h hn
  have hsum : upperMeanSum s N y h n - lowerMeanSum s N y h n =
      ∑ i ∈ Finset.range n,
        (h / (n : ℝ) * (2 * Klitys.meanActionHalf s (node y h n (i + 1)) N +
            Klitys.meanActionFull s (node y h n (i + 1)) N) -
          h / (n : ℝ) * (2 * Klitys.meanActionHalf s (node y h n i) N +
            Klitys.meanActionFull s (node y h n i) N)) := by
    unfold upperMeanSum lowerMeanSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, htel]
  ring

/-- **`CIB2b` (`lowerMeanSum_le_upperMeanSum`).** For every compact group, every continuous
    plaquette function, every side, every coupling `y`, `h ≥ 0` and `n > 0`: the lower sum is at
    most the upper sum. The mean actions do not decrease with the coupling. -/
theorem lowerMeanSum_le_upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (N : ℕ) (y : ℝ) {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 0 < n) :
    lowerMeanSum s N y h n ≤ upperMeanSum s N y h n := by
  have hw := upperMeanSum_sub_lowerMeanSum s N y h hn
  have h1 := Klitys.meanActionHalf_mono hs (le_add_of_nonneg_right hh : y ≤ y + h) N
  have h2 := Klitys.meanActionFull_mono hs (le_add_of_nonneg_right hh : y ≤ y + h) N
  have hq : (0 : ℝ) ≤ h / (n : ℝ) := div_nonneg hh (Nat.cast_nonneg n)
  have hnn : 0 ≤ h / (n : ℝ) *
      (2 * (Klitys.meanActionHalf s (y + h) N - Klitys.meanActionHalf s y N) +
        (Klitys.meanActionFull s (y + h) N - Klitys.meanActionFull s y N)) :=
    mul_nonneg hq (by linarith)
  linarith

/-- **`CIB2c` (`abs_meanActionHalf_le`).** For `|s| ≤ B`: the mean action of the half box of the
    side `N` is at most `48 B N⁴` in absolute value, at every coupling. -/
theorem abs_meanActionHalf_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) (N : ℕ) :
    |Klitys.meanActionHalf s β N| ≤ 48 * B * (N : ℝ) ^ 4 := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    rw [Klitys.meanActionHalf_of_pos s β hN]
    have hb := Klitys.abs_ymExpect4D_plaqSum_le hs hB β (boxHalf4D N)
    rw [Klitys.boxHalf4D_prod] at hb
    linarith
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [Klitys.meanActionHalf_side_zero, abs_zero]
    simp

/-- **`CIB2c` (`abs_meanActionFull_le`).** For `|s| ≤ B`: the mean action of the full box of the
    side `N` is at most `96 B N⁴` in absolute value, at every coupling. -/
theorem abs_meanActionFull_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) (N : ℕ) :
    |Klitys.meanActionFull s β N| ≤ 96 * B * (N : ℝ) ^ 4 := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    rw [Klitys.meanActionFull_of_pos s β hN]
    have hb := Klitys.abs_ymExpect4D_plaqSum_le hs hB β (boxFull4D N)
    rw [Klitys.boxFull4D_prod] at hb
    linarith
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [Klitys.meanActionFull_side_zero, abs_zero]
    simp

/-- **`CIB2c` (`upperMeanSum_sub_lowerMeanSum_le`). THE WIDTH.** For `|s| ≤ B`, `h ≥ 0` and
    `n > 0`: the upper sum minus the lower sum is at most `384 B N⁴ (h / n)`. -/
theorem upperMeanSum_sub_lowerMeanSum_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (N : ℕ) (y : ℝ) {h : ℝ}
    (hh : 0 ≤ h) {n : ℕ} (hn : 0 < n) :
    upperMeanSum s N y h n - lowerMeanSum s N y h n ≤
      384 * B * (N : ℝ) ^ 4 * (h / (n : ℝ)) := by
  rw [upperMeanSum_sub_lowerMeanSum s N y h hn]
  have h1 := abs_le.mp (abs_meanActionHalf_le hs hB (y + h) N)
  have h2 := abs_le.mp (abs_meanActionHalf_le hs hB y N)
  have h3 := abs_le.mp (abs_meanActionFull_le hs hB (y + h) N)
  have h4 := abs_le.mp (abs_meanActionFull_le hs hB y N)
  have hq : (0 : ℝ) ≤ h / (n : ℝ) := div_nonneg hh (Nat.cast_nonneg n)
  have hbr : 2 * (Klitys.meanActionHalf s (y + h) N - Klitys.meanActionHalf s y N) +
      (Klitys.meanActionFull s (y + h) N - Klitys.meanActionFull s y N) ≤
      384 * B * (N : ℝ) ^ 4 := by
    linarith [h1.2, h2.1, h3.2, h4.1]
  calc h / (n : ℝ) * (2 * (Klitys.meanActionHalf s (y + h) N - Klitys.meanActionHalf s y N) +
        (Klitys.meanActionFull s (y + h) N - Klitys.meanActionFull s y N))
      ≤ h / (n : ℝ) * (384 * B * (N : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hbr hq
    _ = 384 * B * (N : ℝ) ^ 4 * (h / (n : ℝ)) := by ring

/-- A continuous function on a compact group is bounded. -/
private lemma exists_abs_le_of_continuous
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {s : G → ℝ} (hs : Continuous s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : G, |s u| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn hs.continuousOn
  have hB : ∀ u : G, |s u| ≤ C := fun u ↦ by simpa using hC u (Set.mem_univ u)
  exact ⟨C, le_trans (abs_nonneg _) (hB 1), hB⟩

/-- **`CIB2d` (`exists_meanSums_width_lt`). THE WIDTH IS BELOW EVERY POSITIVE NUMBER FROM SOME
    MESH ON.** For every compact group, every continuous plaquette function, every side, every
    coupling `y`, `h ≥ 0` and `ε > 0`: there is `n₀ > 0` such that at every `n ≥ n₀` the upper
    sum minus the lower sum is below `ε`. -/
theorem exists_meanSums_width_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (N : ℕ) (y : ℝ) {h : ℝ} (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      upperMeanSum s N y h n - lowerMeanSum s N y h n < ε := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_continuous hs
  have hC0 : 0 ≤ 384 * B * (N : ℝ) ^ 4 * h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (by positivity)) hh
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (384 * B * (N : ℝ) ^ 4 * h / ε)
  have hn₀pos : (0 : ℝ) < (n₀ : ℝ) := lt_of_le_of_lt (div_nonneg hC0 hε.le) hn₀
  refine ⟨n₀, by exact_mod_cast hn₀pos, fun n hn ↦ ?_⟩
  have hle : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hn₀pos hle
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have hw := upperMeanSum_sub_lowerMeanSum_le hs hB N y hh hn0
  have h1 : 384 * B * (N : ℝ) ^ 4 * h < (n : ℝ) * ε := by
    have h2 := (div_lt_iff₀ hε).mp hn₀
    have h3 : (n₀ : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hle hε.le
    linarith
  have h4 : 384 * B * (N : ℝ) ^ 4 * (h / (n : ℝ)) < ε := by
    have e : 384 * B * (N : ℝ) ^ 4 * (h / (n : ℝ)) =
        384 * B * (N : ℝ) ^ 4 * h / (n : ℝ) := by ring
    rw [e, div_lt_iff₀ hnpos]
    linarith
  linarith

/-- **`CIB2e` (`sub_lt_iff_exists_upperMeanSum_lt`). THE UPPER SUMS ARE EXACT.** For every compact
    group, every continuous plaquette function, every side, `y, h ≥ 0` and every number `r`: the
    comparison at `y + h` minus the comparison at `y` is below `r` if and only if some upper sum
    is below `r`. -/
theorem sub_lt_iff_exists_upperMeanSum_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ) (r : ℝ) :
    swapDefect4D G s (y + h) N - swapDefect4D G s y N < r ↔
      ∃ n : ℕ, 0 < n ∧ upperMeanSum s N y h n < r := by
  constructor
  · intro hlt
    obtain ⟨n₀, hn₀, hw⟩ := exists_meanSums_width_lt hs N y hh
      (sub_pos.mpr hlt : 0 < r - (swapDefect4D G s (y + h) N - swapDefect4D G s y N))
    have hlow := (meanSums_enclose hs hy hh N hn₀).1
    have hw0 := hw n₀ le_rfl
    exact ⟨n₀, hn₀, by linarith⟩
  · rintro ⟨n, hn, hU⟩
    have hup := (meanSums_enclose hs hy hh N hn).2
    linarith

/-- **`CIB2e` (`lt_sub_iff_exists_lt_lowerMeanSum`). THE LOWER SUMS ARE EXACT.** For every compact
    group, every continuous plaquette function, every side, `y, h ≥ 0` and every number `r`: the
    comparison at `y + h` minus the comparison at `y` is above `r` if and only if some lower sum
    is above `r`. -/
theorem lt_sub_iff_exists_lt_lowerMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ) (r : ℝ) :
    r < swapDefect4D G s (y + h) N - swapDefect4D G s y N ↔
      ∃ n : ℕ, 0 < n ∧ r < lowerMeanSum s N y h n := by
  constructor
  · intro hlt
    obtain ⟨n₀, hn₀, hw⟩ := exists_meanSums_width_lt hs N y hh
      (sub_pos.mpr hlt : 0 < swapDefect4D G s (y + h) N - swapDefect4D G s y N - r)
    have hup := (meanSums_enclose hs hy hh N hn₀).2
    have hw0 := hw n₀ le_rfl
    exact ⟨n₀, hn₀, by linarith⟩
  · rintro ⟨n, hn, hL⟩
    have hlow := (meanSums_enclose hs hy hh N hn).1
    linarith

/-- **`CIB2e` (`tendsto_upperMeanSum`).** For every compact group, every continuous plaquette
    function, every side and `y, h ≥ 0`: the upper sums tend to the rise of the comparison over
    the step as the number of parts grows. -/
theorem tendsto_upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ upperMeanSum s N y h n) atTop
      (𝓝 (swapDefect4D G s (y + h) N - swapDefect4D G s y N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀, hw⟩ := exists_meanSums_width_lt hs N y hh hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := meanSums_enclose hs hy hh N (lt_of_lt_of_le hn₀ hn)
  have hw0 := hw n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **`CIB2e` (`tendsto_lowerMeanSum`).** For every compact group, every continuous plaquette
    function, every side and `y, h ≥ 0`: the lower sums tend to the rise of the comparison over
    the step as the number of parts grows. -/
theorem tendsto_lowerMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ lowerMeanSum s N y h n) atTop
      (𝓝 (swapDefect4D G s (y + h) N - swapDefect4D G s y N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀, hw⟩ := exists_meanSums_width_lt hs N y hh hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := meanSums_enclose hs hy hh N (lt_of_lt_of_le hn₀ hn)
  have hw0 := hw n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **`CIB2f` (`upperMeanSum_zero_step`).** Over the step `0` the upper sum is `0`. -/
theorem upperMeanSum_zero_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : ℕ) (y : ℝ) (n : ℕ) : upperMeanSum s N y 0 n = 0 := by
  unfold upperMeanSum
  simp

/-- **`CIB2f` (`lowerMeanSum_zero_step`).** Over the step `0` the lower sum is `0`. -/
theorem lowerMeanSum_zero_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : ℕ) (y : ℝ) (n : ℕ) : lowerMeanSum s N y 0 n = 0 := by
  unfold lowerMeanSum
  simp

/-- **`CIB2g` (`carrier_upperMeanSum_le`). THE UPPER SUM OF A GAUGE CARRIER, WITH NO
    HYPOTHESIS.** For a gauge carrier of dimension `d`, `y, h ≥ 0` and `n > 0`: the upper sum of
    the side `N` is at most `96 d N⁴ h`. The mean action of the half box is at most `48 d N⁴`
    and the mean action of the full box is nonnegative. -/
theorem carrier_upperMeanSum_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) {n : ℕ}
    (hn : 0 < n) :
    upperMeanSum C.wilsonPlaq N y h n ≤ 96 * (d : ℝ) * (N : ℝ) ^ 4 * h := by
  have hq : (0 : ℝ) ≤ h / (n : ℝ) := div_nonneg hh (Nat.cast_nonneg n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hterm : ∀ i ∈ Finset.range n,
      h / (n : ℝ) * (2 * Klitys.meanActionHalf C.wilsonPlaq (node y h n (i + 1)) N -
        Klitys.meanActionFull C.wilsonPlaq (node y h n i) N) ≤
      h / (n : ℝ) * (96 * (d : ℝ) * (N : ℝ) ^ 4) := by
    intro i _
    have h1 := Klitys.carrier_meanActionHalf_le C (node y h n (i + 1)) N
    have h2 := Klitys.carrier_meanActionFull_nonneg C (node_nonneg hy hh n i) N
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  calc upperMeanSum C.wilsonPlaq N y h n
      ≤ ∑ _i ∈ Finset.range n, h / (n : ℝ) * (96 * (d : ℝ) * (N : ℝ) ^ 4) := by
        unfold upperMeanSum
        exact Finset.sum_le_sum hterm
    _ = 96 * (d : ℝ) * (N : ℝ) ^ 4 * h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have e : (n : ℝ) * (h / (n : ℝ) * (96 * (d : ℝ) * (N : ℝ) ^ 4)) =
            (n : ℝ) / (n : ℝ) * (96 * (d : ℝ) * (N : ℝ) ^ 4 * h) := by ring
        rw [e, div_self hn', one_mul]

end CIB2Mesh

/-! ## Section 3 (`CIB3`). The doubling from one upper sum -/

section CIB3Doubling

/-- **`CIB3a` (`cold_double_of_upperMeanSum_add_le`). THE DOUBLING FROM ONE UPPER SUM.** For every
    compact group and every continuous unitary representation `R`, with the plaquette function
    `Re tr R`, `y, h ≥ 0` and `n > 0`: if the comparison of the box `(y, N)` plus the upper sum
    of the side `N` from `y` over the step `h` is at most `1 / 75`, the box `(y + h, 2 N)` is
    cold. The statement asks mean actions at the nodes and no variance. -/
theorem cold_double_of_upperMeanSum_add_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) {N n : ℕ} (hn : 0 < n)
    (hsum : swapDefect4D G (charPlaq G R) y N + upperMeanSum (charPlaq G R) N y h n ≤ 1 / 75) :
    swapDefect4D G (charPlaq G R) (y + h) (2 * N) ≤ 1 / 80 := by
  refine Klitys.swapDefect4D_double_of_le_seventy_five G R (y + h) N ?_
  have hup := (meanSums_enclose (continuous_charPlaq G R) hy hh N hn).2
  linarith

/-- **`CIB3a` (`cold_double_of_upperMeanSum`). FROM A COLD BOX.** A cold box `(y, N)`, `y, h ≥ 0`,
    and one upper sum of the side `N` from `y` over the step `h` at most `1 / 1200` give the
    cold box `(y + h, 2 N)`. -/
theorem cold_double_of_upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) {N n : ℕ} (hn : 0 < n)
    (hcold : swapDefect4D G (charPlaq G R) y N ≤ 1 / 80)
    (hU : upperMeanSum (charPlaq G R) N y h n ≤ 1 / 1200) :
    swapDefect4D G (charPlaq G R) (y + h) (2 * N) ≤ 1 / 80 :=
  cold_double_of_upperMeanSum_add_le R hy hh hn (by linarith)

/-- **`CIB3a` (`cold_double_of_base_box_and_upperMeanSum`). FROM A COLD BOX OF A SMALLER SIDE.**
    For every compact group and every continuous unitary representation: a cold box `(β₀, N₀)`
    with `β₀ ≥ 0` and `N₀ > 0`, a side `N ≥ 32 N₀`, `h ≥ 0` and one upper sum of the side `N`
    from `β₀` over the step `h` at most `1 / 84` give the cold box `(β₀ + h, 2 N)`. The
    comparison of the side `N` at `β₀` is at most `1 / 700`, and `1 / 700 + 1 / 84 = 1 / 75`. -/
theorem cold_double_of_base_box_and_upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) {N : ℕ} (hN : 32 * N₀ ≤ N) {h : ℝ}
    (hh : 0 ≤ h) {n : ℕ} (hn : 0 < n)
    (hU : upperMeanSum (charPlaq G R) N β₀ h n ≤ 1 / 84) :
    swapDefect4D G (charPlaq G R) (β₀ + h) (2 * N) ≤ 1 / 80 := by
  have hfar : swapDefect4D G (charPlaq G R) β₀ N ≤ 1 / 700 :=
    (far_of_laws (interfaceICrit_swapDefect4D_char G R) (enlargementLaws_swapDefect4D_char R) β₀
      hN₀ hbase hN).2
  exact cold_double_of_upperMeanSum_add_le R hβ₀ hh hn (by linarith)

/-- **`CIB3a` (`cold_double_of_base_box_and_defectSlope_le`). FROM A COLD BOX OF A SMALLER SIDE AND
    A BOUND OF THE SLOPE OF ONE SIDE.** For every compact group and every continuous unitary
    representation: a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, a side `N ≥ 32 N₀`,
    `h ≥ 0` and a number `S` with `S h ≤ 1 / 84` such that the slope of the comparison of the
    side `N` is at most `S` at every coupling of `[β₀, β₀ + h]` give the cold box
    `(β₀ + h, 2 N)`. The bound of the slope is asked of the one side `N`, over the whole
    step. -/
theorem cold_double_of_base_box_and_defectSlope_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) {N : ℕ} (hN : 32 * N₀ ≤ N)
    {h S : ℝ} (hh : 0 ≤ h)
    (hS : ∀ t ∈ Set.Icc β₀ (β₀ + h), Klitys.defectSlope (charPlaq G R) t N ≤ S)
    (hSh : S * h ≤ 1 / 84) :
    swapDefect4D G (charPlaq G R) (β₀ + h) (2 * N) ≤ 1 / 80 := by
  have hfar : swapDefect4D G (charPlaq G R) β₀ N ≤ 1 / 700 :=
    (far_of_laws (interfaceICrit_swapDefect4D_char G R) (enlargementLaws_swapDefect4D_char R) β₀
      hN₀ hbase hN).2
  have hrise := swapDefect4D_sub_le_of_defectSlope_le (continuous_charPlaq G R) hβ₀ hh N hS
  refine Klitys.swapDefect4D_double_of_le_seventy_five G R (β₀ + h) N ?_
  linarith

/-- **`CIB3b` (`cold_ladder_of_upperMeanSums`). FINITELY MANY STEPS.** For every compact group and
    every continuous unitary representation, a base side `M`, a coupling `y₀ ≥ 0` whose box of
    the side `M` is cold, and `K` steps `h_k ≥ 0`: if at every rung `k < K` one upper sum of the
    side `2 ^ k M` from `y₀ + h_0 + ... + h_{k-1}` over the step `h_k` is at most `1 / 1200`,
    the box of the side `2 ^ K M` at `y₀ + h_0 + ... + h_{K-1}` is cold. -/
theorem cold_ladder_of_upperMeanSums
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {M : ℕ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (h : ℕ → ℝ) (n : ℕ → ℕ) (K : ℕ)
    (hh : ∀ k < K, 0 ≤ h k) (hn : ∀ k < K, 0 < n k)
    (hcold : swapDefect4D G (charPlaq G R) y₀ M ≤ 1 / 80)
    (hU : ∀ k < K, upperMeanSum (charPlaq G R) (2 ^ k * M)
      (y₀ + ∑ j ∈ Finset.range k, h j) (h k) (n k) ≤ 1 / 1200) :
    swapDefect4D G (charPlaq G R) (y₀ + ∑ j ∈ Finset.range K, h j) (2 ^ K * M) ≤ 1 / 80 := by
  induction K with
  | zero => simpa using hcold
  | succ K ih =>
    have h1 := ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hn k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hU k (Nat.lt_succ_of_lt hk))
    have hsum : 0 ≤ y₀ + ∑ j ∈ Finset.range K, h j :=
      add_nonneg hy₀ (Finset.sum_nonneg fun j hj ↦
        hh j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have h2 := cold_double_of_upperMeanSum R hsum (hh K (Nat.lt_succ_self K))
      (hn K (Nat.lt_succ_self K)) h1 (hU K (Nat.lt_succ_self K))
    have e : 2 ^ (K + 1) * M = 2 * (2 ^ K * M) := by ring
    rw [e, Finset.sum_range_succ, ← add_assoc]
    exact h2

/-- **`CIB3c` (`carrier_cold_double_of_step_le`). THE STEP WITH NO HYPOTHESIS.** For a gauge
    carrier of dimension `d`: a cold box `(y, N)`, `y ≥ 0`, and a step `h ≥ 0` with
    `115200 d N⁴ h ≤ 1` give the cold box `(y + h, 2 N)`. It is the mesh of one part: the upper
    sum is at most `96 d N⁴ h`. -/
theorem carrier_cold_double_of_step_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) {N : ℕ}
    (hcold : swapDefect4D G C.wilsonPlaq y N ≤ 1 / 80)
    (hstep : 115200 * (d : ℝ) * (N : ℝ) ^ 4 * h ≤ 1) :
    swapDefect4D G C.wilsonPlaq (y + h) (2 * N) ≤ 1 / 80 := by
  have hU : upperMeanSum (charPlaq G C.rep) N y h 1 ≤ 96 * (d : ℝ) * (N : ℝ) ^ 4 * h :=
    carrier_upperMeanSum_le C N hy hh one_pos
  exact cold_double_of_upperMeanSum C.rep hy hh one_pos hcold (by linarith)

/-- **`CIB3c` (`onePartStep`). THE STEP OF THE RUNG `k` THAT ASKS NOTHING.** For a carrier of
    dimension `d` and a base side `M`: `1 / (115200 d (2 ^ k M)⁴)`, the largest step that
    `carrier_cold_double_of_step_le` takes at the side `2 ^ k M` when `d` and `M` are not
    zero. -/
def onePartStep (d M k : ℕ) : ℝ := 1 / (115200 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4)

/-- **`CIB3c` (`onePartStep_nonneg`).** The steps that ask nothing are nonnegative. -/
lemma onePartStep_nonneg (d M k : ℕ) : 0 ≤ onePartStep d M k := by
  unfold onePartStep
  positivity

/-- **`CIB3c` (`carrier_cold_ladder_of_onePartSteps`). THE LADDER THAT ASKS NOTHING.** For a gauge
    carrier of dimension `d`, a base side `M` and a coupling `y₀ ≥ 0` whose box of the side `M`
    is cold: for every `K` the box of the side `2 ^ K M` is cold at
    `y₀ + ∑_{k < K} 1 / (115200 d (2 ^ k M)⁴)`. No mean action is asked at any rung. -/
theorem carrier_cold_ladder_of_onePartSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {M : ℕ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hcold : swapDefect4D G C.wilsonPlaq y₀ M ≤ 1 / 80) (K : ℕ) :
    swapDefect4D G C.wilsonPlaq (y₀ + ∑ k ∈ Finset.range K, onePartStep d M k) (2 ^ K * M) ≤
      1 / 80 := by
  induction K with
  | zero => simpa using hcold
  | succ K ih =>
    have hsum : 0 ≤ y₀ + ∑ k ∈ Finset.range K, onePartStep d M k :=
      add_nonneg hy₀ (Finset.sum_nonneg fun k _ ↦ onePartStep_nonneg d M k)
    have hstep : 115200 * (d : ℝ) * ((2 ^ K * M : ℕ) : ℝ) ^ 4 * onePartStep d M K ≤ 1 := by
      unfold onePartStep
      by_cases h0 : 115200 * (d : ℝ) * ((2 ^ K * M : ℕ) : ℝ) ^ 4 = 0
      · rw [h0, zero_mul]
        exact zero_le_one
      · exact le_of_eq (mul_one_div_cancel h0)
    have h2 := carrier_cold_double_of_step_le C hsum (onePartStep_nonneg d M K) ih hstep
    have e : 2 ^ (K + 1) * M = 2 * (2 ^ K * M) := by ring
    rw [e, Finset.sum_range_succ, ← add_assoc]
    exact h2

/-- **`CIB3c` (`sum_onePartStep`). THE SUM OF THE STEPS THAT ASK NOTHING.** For `d, M > 0` and
    every `K`: `∑_{k < K} 1 / (115200 d (2 ^ k M)⁴) = (1 - (1 / 16) ^ K) / (108000 d M⁴)`. So
    the ladder that asks nothing moves the coupling by less than `1 / (108000 d M⁴)`, however
    many doublings are taken. -/
theorem sum_onePartStep {d M : ℕ} (hd : 0 < d) (hM : 0 < M) (K : ℕ) :
    ∑ k ∈ Finset.range K, onePartStep d M k =
      (1 - (1 / 16 : ℝ) ^ K) / (108000 * (d : ℝ) * (M : ℝ) ^ 4) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : (108000 : ℝ) * (d : ℝ) * (M : ℝ) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd0) (pow_ne_zero 4 hM0)
  have h2 : (115200 : ℝ) * (d : ℝ) * (M : ℝ) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd0) (pow_ne_zero 4 hM0)
  have hterm : ∀ k : ℕ, onePartStep d M k =
      (1 / 16 : ℝ) ^ k / (115200 * (d : ℝ) * (M : ℝ) ^ 4) := by
    intro k
    unfold onePartStep
    have hc : ((2 ^ k * M : ℕ) : ℝ) = (2 : ℝ) ^ k * (M : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have e16 : ((2 : ℝ) ^ k) ^ 4 = (16 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hc, mul_pow, e16, one_div_pow, div_div]
    congr 1
    ring
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 / 16 : ℝ) ^ K := ⟨_, rfl⟩
    rw [Finset.sum_range_succ, ih, hterm K, pow_succ (1 / 16 : ℝ) K, ← hq,
      div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h1]
    ring

/-- **`CIB3d` (`lastColdOf_add_le_double_of_upperMeanSum`). ONE DOUBLING OF THE LAST COLD
    COUPLING.** For a compact connected simple Lie group, a side `N > 0` with last cold coupling
    `b`, `h ≥ 0` and `n > 0`: if one upper sum of the side `N` from `b` over the step `h` is at
    most `1 / 1200`, then `b + h` is at most the last cold coupling of the side `2 N`. -/
theorem lastColdOf_add_le_double_of_upperMeanSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h) {n : ℕ}
    (hn : 0 < n)
    (hU : upperMeanSum L.carrier.wilsonPlaq N (lastColdOf G L N) h n ≤ 1 / 1200) :
    lastColdOf G L N + h ≤ lastColdOf G L (2 * N) := by
  refine Klitys.lastColdOf_add_le_double G L hN ?_
  have hup := (meanSums_enclose L.carrier.continuous_wilsonPlaq (lastColdOf_pos G L hN).le hh N
    hn).2
  rw [lastColdOf_bar G L hN] at hup
  linarith

/-- **`CIB3d` (`lastColdOf_dyadic_ge_of_upperMeanSums`). FINITELY MANY DOUBLINGS OF THE LAST COLD
    COUPLING.** For a compact connected simple Lie group, a base side `M > 0` and `K` doublings:
    if at every rung `k < K`, with `b_k` the last cold coupling of the side `2 ^ k M`, one upper
    sum of that side from `b_k` over the step `h_k ≥ 0` is at most `1 / 1200`, then the last
    cold coupling of the side `2 ^ K M` is at least `b_0 + h_0 + ... + h_{K-1}`. -/
theorem lastColdOf_dyadic_ge_of_upperMeanSums
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (K : ℕ) {h : ℕ → ℝ}
    {n : ℕ → ℕ} (hh : ∀ k < K, 0 ≤ h k) (hn : ∀ k < K, 0 < n k)
    (hU : ∀ k < K, upperMeanSum L.carrier.wilsonPlaq (2 ^ k * M)
      (lastColdOf G L (2 ^ k * M)) (h k) (n k) ≤ 1 / 1200) :
    lastColdOf G L M + ∑ k ∈ Finset.range K, h k ≤ lastColdOf G L (2 ^ K * M) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpos : 0 < 2 ^ K * M := Nat.mul_pos (pow_pos two_pos K) hM
    have h1 := ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hn k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hU k (Nat.lt_succ_of_lt hk))
    have h2 := lastColdOf_add_le_double_of_upperMeanSum L hpos (hh K (Nat.lt_succ_self K))
      (hn K (Nat.lt_succ_self K)) (hU K (Nat.lt_succ_self K))
    have e : 2 ^ (K + 1) * M = 2 * (2 ^ K * M) := by ring
    rw [e, Finset.sum_range_succ]
    linarith

end CIB3Doubling

/-! ## Section 4 (`CIB4`). The bridge is the interpolation bound -/

section CIB4BridgeIsTheInterpolationBound

/-- **`CIB4a` (`exists_side_swapDefect4D_lt`). A COLD COUPLING HAS BOXES BELOW EVERY LEVEL.** For
    every compact group and every continuous unitary representation: a coupling `b` with a cold
    box of a side `N > 0` has, for every `r > 0`, a side `N' > 0` whose comparison at `b` is
    below `r`. Along the doublings of a cold side the comparison is squared. -/
theorem exists_side_swapDefect4D_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {b : ℝ} {N : ℕ} (hN : 0 < N)
    (hcold : swapDefect4D G (charPlaq G R) b N ≤ 1 / 80) {r : ℝ} (hr : 0 < r) :
    ∃ N' : ℕ, 0 < N' ∧ swapDefect4D G (charPlaq G R) b N' < r := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (mul_pos (by norm_num : (0 : ℝ) < 68) hr)
    (by norm_num : (17 / 20 : ℝ) < 1)
  have hdec := Aperanton.Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G R) hcold m
  have hle : (17 / 20 : ℝ) ^ (2 ^ m) ≤ (17 / 20 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact ⟨2 ^ m * N, Nat.mul_pos (pow_pos two_pos m) hN, by linarith⟩

/-- **`CIB4` (`CouplingInterpolationBound`). THE COUPLING-INTERPOLATION BOUND.** For a plaquette
    function `s`, a coupling `β₀`, a side `N₀`, a threshold `β_uv` and a level `r`: there are a
    side `N ≥ 32 N₀`, a step `h ≥ 0` with `β_uv ≤ β₀ + h` and a number `n > 0` of parts such
    that the upper sum of the side `N` from `β₀` over the step `h` is below `r`. It is one
    inequality among `2 n` mean actions of Wilson's weight on boxes of the side `N`, at the
    nodes of a mesh from `β₀` to a coupling at or above `β_uv`. -/
def CouplingInterpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (N₀ : ℕ) (β_uv r : ℝ) : Prop :=
  ∃ N : ℕ, 32 * N₀ ≤ N ∧ ∃ h : ℝ, 0 ≤ h ∧ β_uv ≤ β₀ + h ∧ ∃ n : ℕ, 0 < n ∧
    upperMeanSum s N β₀ h n < r

/-- **`CIB4` (`interpolationBound_mono`). THE BOUND PASSES DOWN.** The interpolation bound from
    `(β₀, N₀)` to `β_uv` at the level `r` gives the bound to every threshold `β_uv' ≤ β_uv`,
    from every `N₀' ≤ N₀`, at every level `r' ≥ r`. -/
theorem interpolationBound_mono
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} {β₀ : ℝ} {N₀ N₀' : ℕ} {β_uv β_uv' r r' : ℝ} (hN : N₀' ≤ N₀)
    (hβ : β_uv' ≤ β_uv) (hr : r ≤ r') (hI : CouplingInterpolationBound s β₀ N₀ β_uv r) :
    CouplingInterpolationBound s β₀ N₀' β_uv' r' := by
  obtain ⟨N, hN32, h, hh, hle, n, hn, hU⟩ := hI
  unfold CouplingInterpolationBound
  exact ⟨N, by omega, h, hh, by linarith, n, hn, by linarith⟩

/-- **`CIB4b` (`exists_coldCoupling_ge_of_interpolationBound`). THE BOUND GIVES A COLD COUPLING AT
    OR ABOVE THE THRESHOLD.** For every compact group and every continuous unitary
    representation: FROM a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, and the interpolation
    bound from it to `β_uv` at a level `r ≤ 1 / 84`: some coupling at or above `β_uv` is cold.
    The coupling is `β₀ + h` and its cold box has the side `2 N`. -/
theorem exists_coldCoupling_ge_of_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) {β_uv r : ℝ} (hr84 : r ≤ 1 / 84)
    (hI : CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r) :
    ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G (charPlaq G R)) b := by
  obtain ⟨N, hN, h, hh, hβ, n, hn, hU⟩ := hI
  have hU' : upperMeanSum (charPlaq G R) N β₀ h n ≤ 1 / 84 := by linarith
  have hcold := cold_double_of_base_box_and_upperMeanSum R hβ₀ hN₀ hbase hN hh hn hU'
  exact ⟨β₀ + h, hβ, 2 * N, by omega, hcold⟩

/-- **`CIB4c` (`interpolationBound_of_coldCoupling_ge`). A COLD COUPLING AT OR ABOVE THE THRESHOLD
    GIVES THE BOUND AT EVERY POSITIVE LEVEL.** For every compact group and every continuous
    unitary representation, a coupling `β₀ ≥ 0`, every side `N₀` and every `r > 0`: if some
    coupling at or above `β_uv` is cold, the interpolation bound from `β₀` to `β_uv` holds at
    the level `r`. A cold coupling has boxes whose comparison is below `r`, and the upper sums
    are exact. No cold box at `β₀` is asked. -/
theorem interpolationBound_of_coldCoupling_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} {β_uv : ℝ}
    (hex : ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G (charPlaq G R)) b) {r : ℝ}
    (hr : 0 < r) :
    CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r := by
  unfold CouplingInterpolationBound
  obtain ⟨b, hb, N₁, hN₁, hc⟩ := hex
  rcases le_or_gt β₀ b with hle | hgt
  · obtain ⟨N', hN', hlt⟩ := exists_side_swapDefect4D_lt R hN₁ hc
      (lt_min hr (by norm_num : (0 : ℝ) < 1 / 80))
    have hlt_r : swapDefect4D G (charPlaq G R) b N' < r := lt_of_lt_of_le hlt (min_le_left _ _)
    have hc' : swapDefect4D G (charPlaq G R) b N' ≤ 1 / 80 :=
      (lt_of_lt_of_le hlt (min_le_right _ _)).le
    have hfar : swapDefect4D G (charPlaq G R) b (32 * (N' + N₀)) ≤
        swapDefect4D G (charPlaq G R) b N' :=
      (far_of_laws (interfaceICrit_swapDefect4D_char G R) (enlargementLaws_swapDefect4D_char R) b
        hN' hc' (M := 32 * (N' + N₀)) (by omega)).1
    have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β₀ (32 * (N' + N₀)) :=
      (interfaceICrit_swapDefect4D_char G R).hA_nonneg β₀ (32 * (N' + N₀))
    have hrise : swapDefect4D G (charPlaq G R) (β₀ + (b - β₀)) (32 * (N' + N₀)) -
        swapDefect4D G (charPlaq G R) β₀ (32 * (N' + N₀)) < r := by
      have e : β₀ + (b - β₀) = b := by ring
      rw [e]
      linarith
    obtain ⟨n, hn, hU⟩ := (sub_lt_iff_exists_upperMeanSum_lt (continuous_charPlaq G R) hβ₀
      (sub_nonneg.mpr hle) (32 * (N' + N₀)) r).mp hrise
    exact ⟨32 * (N' + N₀), by omega, b - β₀, sub_nonneg.mpr hle, by linarith, n, hn, hU⟩
  · refine ⟨32 * N₀, le_rfl, 0, le_rfl, by linarith, 1, one_pos, ?_⟩
    rw [upperMeanSum_zero_step]
    exact hr

/-- **`CIB4d` (`exists_coldCoupling_ge_iff_interpolationBound`). THE BRIDGE IS THE INTERPOLATION
    BOUND.** For every compact group and every continuous unitary representation, a cold box
    `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, every threshold `β_uv` and every level
    `0 < r ≤ 1 / 84`: some coupling at or above `β_uv` is cold if and only if the interpolation
    bound from `(β₀, N₀)` to `β_uv` holds at the level `r`. -/
theorem exists_coldCoupling_ge_iff_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) (β_uv : ℝ) {r : ℝ} (hr : 0 < r)
    (hr84 : r ≤ 1 / 84) :
    (∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G (charPlaq G R)) b) ↔
      CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r :=
  ⟨fun hex ↦ interpolationBound_of_coldCoupling_ge R hβ₀ hex hr,
    fun hI ↦ exists_coldCoupling_ge_of_interpolationBound R hβ₀ hN₀ hbase hr84 hI⟩

/-- **`CIB4d` (`interpolationBound_iff_of_levels`). ONE LEVEL IS EVERY LEVEL.** From a cold box
    `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`: the interpolation bound to `β_uv` at one level
    `0 < r ≤ 1 / 84` holds if and only if it holds at any other level `0 < r' ≤ 1 / 84`. -/
theorem interpolationBound_iff_of_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) (β_uv : ℝ) {r r' : ℝ} (hr : 0 < r)
    (hr84 : r ≤ 1 / 84) (hr' : 0 < r') (hr'84 : r' ≤ 1 / 84) :
    CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r ↔
      CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r' :=
  (exists_coldCoupling_ge_iff_interpolationBound R hβ₀ hN₀ hbase β_uv hr hr84).symm.trans
    (exists_coldCoupling_ge_iff_interpolationBound R hβ₀ hN₀ hbase β_uv hr' hr'84)

/-- **`CIB4f` (`interpolationBound_of_defectSlope_le`). THE BOUND FROM A BOUND OF THE SLOPE OF ONE
    SIDE.** For every compact group and every continuous plaquette function, a coupling
    `β₀ ≥ 0`, a side `N ≥ 32 N₀` and a step `h ≥ 0` with `β_uv ≤ β₀ + h`: if the slope of the
    comparison of the side `N` is at most `S` at every coupling of `[β₀, β₀ + h]` and
    `S h < r`, the interpolation bound from `(β₀, N₀)` to `β_uv` holds at the level `r`. The
    rise is at most `S h`, and the upper sums are exact. -/
theorem interpolationBound_of_defectSlope_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ N : ℕ} (hN : 32 * N₀ ≤ N)
    {h S β_uv r : ℝ} (hh : 0 ≤ h) (hβ : β_uv ≤ β₀ + h)
    (hS : ∀ t ∈ Set.Icc β₀ (β₀ + h), Klitys.defectSlope s t N ≤ S) (hSr : S * h < r) :
    CouplingInterpolationBound s β₀ N₀ β_uv r := by
  have hrise := swapDefect4D_sub_le_of_defectSlope_le hs hβ₀ hh N hS
  obtain ⟨n, hn, hU⟩ := (sub_lt_iff_exists_upperMeanSum_lt hs hβ₀ hh N r).mp
    (lt_of_le_of_lt hrise hSr)
  unfold CouplingInterpolationBound
  exact ⟨N, hN, h, hh, hβ, n, hn, hU⟩

/-- **`CIB4g` (`unboundedCold_iff_forall_interpolationBound`). COLD BOXES AT UNBOUNDED COUPLINGS
    ARE THE INTERPOLATION BOUND TO EVERY THRESHOLD.** For every compact group and every
    continuous unitary representation, a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, and
    every level `0 < r ≤ 1 / 84`: there are cold boxes at couplings as large as asked
    (`UnboundedCold`) if and only if the interpolation bound from `(β₀, N₀)` holds to every
    threshold at the level `r`. -/
theorem unboundedCold_iff_forall_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G (charPlaq G R) β₀ N₀ ≤ 1 / 80) {r : ℝ} (hr : 0 < r)
    (hr84 : r ≤ 1 / 84) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) ↔
      ∀ β_uv : ℝ, CouplingInterpolationBound (charPlaq G R) β₀ N₀ β_uv r := by
  constructor
  · intro hU β_uv
    obtain ⟨b, hb, N, hN, hc⟩ := hU β_uv
    exact interpolationBound_of_coldCoupling_ge R hβ₀ ⟨b, hb, N, hN, hc⟩ hr
  · intro hall B
    obtain ⟨b, hb, N, hN, hc⟩ :=
      exists_coldCoupling_ge_of_interpolationBound R hβ₀ hN₀ hbase hr84 (hall B)
    exact ⟨b, hb, N, hN, hc⟩

/-- **`CIB4e` (`exists_coldCoupling_ge_iff_interpolationBound_from_zero`). FROM THE COUPLING
    ZERO.** For every compact group and every continuous unitary representation, every threshold
    `β_uv` and every level `0 < r ≤ 1 / 84`: some coupling at or above `β_uv` is cold if and
    only if the interpolation bound from the box `(0, 1)` to `β_uv` holds at the level `r`. The
    comparison vanishes at the coupling `0`: no cold box is asked. -/
theorem exists_coldCoupling_ge_iff_interpolationBound_from_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β_uv : ℝ) {r : ℝ} (hr : 0 < r) (hr84 : r ≤ 1 / 84) :
    (∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G (charPlaq G R)) b) ↔
      CouplingInterpolationBound (charPlaq G R) 0 1 β_uv r := by
  have hbase : swapDefect4D G (charPlaq G R) 0 1 ≤ 1 / 80 := by
    rw [swapDefect4D_beta_zero]
    norm_num
  exact exists_coldCoupling_ge_iff_interpolationBound R (le_refl (0 : ℝ)) one_pos hbase β_uv hr
    hr84

/-- **`CIB4g` (`unboundedCold_iff_forall_interpolationBound_from_zero`). FROM THE COUPLING ZERO.**
    For every compact group and every continuous unitary representation, and every level
    `0 < r ≤ 1 / 84`: there are cold boxes at couplings as large as asked if and only if the
    interpolation bound from the box `(0, 1)` holds to every threshold at the level `r`. No
    cold box is asked. -/
theorem unboundedCold_iff_forall_interpolationBound_from_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {r : ℝ} (hr : 0 < r) (hr84 : r ≤ 1 / 84) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) ↔
      ∀ β_uv : ℝ, CouplingInterpolationBound (charPlaq G R) 0 1 β_uv r := by
  have hbase : swapDefect4D G (charPlaq G R) 0 1 ≤ 1 / 80 := by
    rw [swapDefect4D_beta_zero]
    norm_num
  exact unboundedCold_iff_forall_interpolationBound R (le_refl (0 : ℝ)) one_pos hbase hr hr84

/-- **`CIB4e` (`simple_exists_coldCoupling_ge_iff_interpolationBound`). EVERY COMPACT CONNECTED
    SIMPLE LIE GROUP, FROM THE END OF ITS COLD WINDOW.** With `d` the dimension of the carrier,
    every threshold `β_uv` and every level `0 < r ≤ 1 / 84`: some coupling at or above `β_uv` is
    cold if and only if the interpolation bound from the box `(1 / (24 d), 429)` to `β_uv`
    holds at the level `r`; its sides are `N ≥ 13728`. The cold box is root 474's. -/
theorem simple_exists_coldCoupling_ge_iff_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_uv : ℝ) {r : ℝ} (hr : 0 < r)
    (hr84 : r ≤ 1 / 84) :
    (∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b) ↔
      CouplingInterpolationBound L.carrier.wilsonPlaq (dobrushinColdCeiling L.repDim) 429 β_uv
        r := by
  have hw := simple_dobrushin_cold_window G L
  have hbase : swapDefect4D G (charPlaq G L.carrier.rep) (dobrushinColdCeiling L.repDim) 429 ≤
      1 / 80 := (hw.2.1 hw.1.le le_rfl).1
  exact exists_coldCoupling_ge_iff_interpolationBound L.carrier.rep hw.1.le
    (by norm_num : 0 < 429) hbase β_uv hr hr84

/-- **`CIB4g` (`simple_unboundedCold_iff_forall_interpolationBound`). EVERY COMPACT CONNECTED SIMPLE
    LIE GROUP.** With `d` the dimension of the carrier and every level `0 < r ≤ 1 / 84`: there
    are cold boxes at couplings as large as asked if and only if the interpolation bound from
    the box `(1 / (24 d), 429)` holds to every threshold at the level `r`. -/
theorem simple_unboundedCold_iff_forall_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {r : ℝ} (hr : 0 < r) (hr84 : r ≤ 1 / 84) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ β_uv : ℝ, CouplingInterpolationBound L.carrier.wilsonPlaq
        (dobrushinColdCeiling L.repDim) 429 β_uv r := by
  have hw := simple_dobrushin_cold_window G L
  have hbase : swapDefect4D G (charPlaq G L.carrier.rep) (dobrushinColdCeiling L.repDim) 429 ≤
      1 / 80 := (hw.2.1 hw.1.le le_rfl).1
  exact unboundedCold_iff_forall_interpolationBound L.carrier.rep hw.1.le
    (by norm_num : 0 < 429) hbase hr hr84

/-- **`CIB4e` (`su2_exists_coldCoupling_ge_iff_interpolationBound`). SU(2), FROM THE END OF ITS
    COLD WINDOW.** There is a side `N₀ > 0` whose box is cold at the coupling `241 / 2000` and
    such that, for every threshold `β_uv` and every level `0 < r ≤ 1 / 84`: some coupling at or
    above `β_uv` is cold if and only if the interpolation bound from the box
    `(241 / 2000, N₀)` to `β_uv` holds at the level `r`. The cold box is root 497's. -/
theorem su2_exists_coldCoupling_ge_iff_interpolationBound :
    ∃ N₀ : ℕ, 0 < N₀ ∧
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (241 / 2000)
        N₀ ≤ 1 / 80 ∧
      ∀ (β_uv r : ℝ), 0 < r → r ≤ 1 / 84 →
        ((∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling
            (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) b) ↔
          CouplingInterpolationBound su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (241 / 2000) N₀ β_uv r) := by
  obtain ⟨N₁, hN₁⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  have hM : 0 < max N₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbase : swapDefect4D SU2Group
      (charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) (241 / 2000)
      (max N₁ 1) ≤ 1 / 80 :=
    hN₁ (max N₁ 1) (le_max_left _ _) (241 / 2000) (by norm_num) le_rfl
  exact ⟨max N₁ 1, hM, hbase, fun β_uv r hr hr84 ↦
    exists_coldCoupling_ge_iff_interpolationBound
      su2IsCompactConnectedSimpleLieGroup.carrier.rep (by norm_num) hM hbase β_uv hr hr84⟩

/-- **`CIB4h` (`su2_step_gt_of_firstSizeCondition`). THE LENGTH OF THE STEP FOR SU(2).** For a
    faithful carrier of SU(2) whose constant is the Killing ratio of the group, a threshold
    `β_uv` that meets the first size condition (the one-loop slope of the carrier is at most
    `β_uv`) and a step `h` from the end `241 / 2000` of the cold window with
    `β_uv ≤ 241 / 2000 + h`: the step is longer than `31 / 500`. Root 1305 puts every such
    threshold above `73 / 400`. -/
theorem su2_step_gt_of_firstSizeCondition {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) {β_uv h : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv) (hβ : β_uv ≤ 241 / 2000 + h) :
    31 / 500 < h := by
  have h1 : Aperanton.FluxSurfaceGasTable.recordThreshold < β_uv :=
    Aperanton.FluxSurfaceGasTable.su2_recordThreshold_lt_of_firstSizeCondition F hcR hc1
  unfold Aperanton.FluxSurfaceGasTable.recordThreshold at h1
  linarith

end CIB4BridgeIsTheInterpolationBound

/-! ## Section 5 (`CIB5`). The welds: from the interpolation bound to the anchor and the theories -/

section CIB5Welds

/-- **`CIB5a` (`anchor_of_interpolationBound`). THE ANCHOR FROM THE BOUND.** For a compact
    connected simple Lie group: FROM a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, and the
    interpolation bound from it to `β_uv` at a level `r ≤ 1 / 84`: there is a base side `M₀ > 0`
    whose last cold schedule is at or above `β_uv` at the index `0` (root 1283's `OCA1`). -/
theorem anchor_of_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) {β_uv r : ℝ}
    (hr84 : r ≤ 1 / 84) (hI : CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ β_uv ≤ dyadicLastColdSchedule G L M₀ 0 := by
  obtain ⟨b, hb, M₀, hM₀, hc⟩ :=
    exists_coldCoupling_ge_of_interpolationBound L.carrier.rep hβ₀ hN₀ hbase hr84 hI
  exact ⟨M₀, hM₀, anchor_of_one_cold_box L hM₀ hb hc⟩

/-- **`CIB5a` (`anchor_iff_interpolationBound`). THE ANCHOR IS THE INTERPOLATION BOUND.** For a
    compact connected simple Lie group, a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, every
    threshold `β_uv` and every level `0 < r ≤ 1 / 84`: some base side `M₀ > 0` has its last
    cold schedule at or above `β_uv` at the index `0` if and only if the interpolation bound
    from `(β₀, N₀)` to `β_uv` holds at the level `r`. The last cold schedule of the base side
    `M₀` at the index `0` is the last cold coupling of the side `M₀`, which is a cold
    coupling. -/
theorem anchor_iff_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) (β_uv : ℝ) {r : ℝ}
    (hr : 0 < r) (hr84 : r ≤ 1 / 84) :
    (∃ M₀ : ℕ, 0 < M₀ ∧ β_uv ≤ dyadicLastColdSchedule G L M₀ 0) ↔
      CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r := by
  constructor
  · rintro ⟨M₀, hM₀, hle⟩
    have h0 : dyadicLastColdSchedule G L M₀ 0 = lastColdOf G L M₀ := by
      simp [dyadicLastColdSchedule, dyadicConfBase]
    rw [h0] at hle
    have hex : ∃ b : ℝ, β_uv ≤ b ∧
        ColdCoupling (swapDefect4D G (charPlaq G L.carrier.rep)) b :=
      ⟨lastColdOf G L M₀, hle, M₀, hM₀, (lastColdOf_bar G L hM₀).le⟩
    exact interpolationBound_of_coldCoupling_ge L.carrier.rep hβ₀ hex hr
  · exact fun hI ↦ anchor_of_interpolationBound L hβ₀ hN₀ hbase hr84 hI

/-- **`CIB5b` (`freeLanding_iff_interpolationBound`). THE FREE LANDING ON A BOUNDED WINDOW IS THE
    INTERPOLATION BOUND.** For a compact connected simple Lie group, a cold coupling `β_anchor`,
    a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, every `β_uv` and every level
    `0 < r ≤ 1 / 84`: root 945's free landing on `[β_anchor, β_uv)` holds if and only if the
    interpolation bound from `(β₀, N₀)` to `β_uv` holds at the level `r` (root 1283's `OCA6`,
    then `CIB4d`). -/
theorem freeLanding_iff_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor : ℝ}
    (hanchor : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor) {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) (β_uv : ℝ) {r : ℝ}
    (hr : 0 < r) (hr84 : r ≤ 1 / 84) :
    CompactWindowColdGainHyp L β_anchor β_uv ↔
      CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r :=
  (compactWindowColdGainHyp_iff_exists_coldCoupling_ge L hanchor).trans
    (exists_coldCoupling_ge_iff_interpolationBound L.carrier.rep hβ₀ hN₀ hbase β_uv hr hr84)

/-- **`CIB5c` (`sandwichRoute_of_interpolationBound`). ROUTE B FROM THE BOUND AND THE SANDWICH.**
    For a compact connected simple Lie group and a faithful carrier: FROM a cold box, the
    interpolation bound from it to `β_uv` at a level `r ≤ 1 / 84`, the two size conditions on
    `β_uv` and the sandwich by cold tilts above `β_uv`: Route B of root 1264 on some base side
    `M₀ > 0`. No anchor is asked. -/
theorem sandwichRoute_of_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) {β_uv C_rem r : ℝ}
    (hr84 : r ≤ 1 / 84) (hI : CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ SandwichRoute L F M₀ := by
  obtain ⟨M₀, hM₀, hanchor⟩ := anchor_of_interpolationBound L hβ₀ hN₀ hbase hr84 hI
  refine ⟨M₀, hM₀, ?_⟩
  unfold SandwichRoute
  exact ⟨β_uv, C_rem, 0, hanchor, hc1, hrem, hsand⟩

/-- **`CIB5d` (`groundedTheory_of_interpolationBound_and_sandwich`). THE GROUNDED THEORY WITH THE
    GAP FROM THE BOUND.** For a compact connected simple Lie group whose carrier is faithful:
    FROM a cold box `(β₀, N₀)`, the interpolation bound from it to `β_uv` at a level
    `r ≤ 1 / 84`, the two size conditions on `β_uv`, the sandwich above `β_uv` and the four
    statements on the fields: a grounded theory whose gap is `log (20 / 17) / ℓ_conf` (root
    1283's `OCA8`). -/
theorem groundedTheory_of_interpolationBound_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) {β_uv C_rem r : ℝ}
    (hr84 : r ≤ 1 / 84) (hI : CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  obtain ⟨b, hb, M₀, hM₀, hc⟩ :=
    exists_coldCoupling_ge_of_interpolationBound L.carrier.rep hβ₀ hN₀ hbase hr84 hI
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  exact groundedTheory_of_one_cold_box_and_sandwich L hfaith hℓ hM₀ hb hc hc1 hrem hsand hS3 hS4
    hS5 hS6

/-- **`CIB5e` (`completeTheory_of_interpolationBound_and_sandwich`). THE TARGET FROM THE BOUND.**
    For a simply connected compact connected simple Lie group whose carrier is faithful: FROM a
    cold box `(β₀, N₀)`, the interpolation bound from it to `β_uv` at a level `r ≤ 1 / 84`, the
    two size conditions on `β_uv`, the sandwich above `β_uv`, the four statements on the fields
    and the statement on the tower: the grounded theory, the complete theory and the complete
    theory of a faithful carrier (root 1283's `OCA9`). -/
theorem completeTheory_of_interpolationBound_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq β₀ N₀ ≤ 1 / 80) {β_uv C_rem r : ℝ}
    (hr84 : r ≤ 1 / 84) (hI : CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  obtain ⟨b, hb, M₀, hM₀, hc⟩ :=
    exists_coldCoupling_ge_of_interpolationBound L.carrier.rep hβ₀ hN₀ hbase hr84 hI
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  unfold TowerStatement at htower
  exact completeTheory_of_one_cold_box_and_sandwich L hfaith hℓ hM₀ hb hc hc1 hrem hsand hS3 hS4
    hS5 hS6 htower

/-- **`CIB5f` (`wall1GroundedColdRoute_of_interpolationBound`). THE ROUTE OF ROOT 1406 FROM THE
    BOUND.** For a faithful carrier: FROM a cold box `(β₀, N₀)` with `β₀ ≥ 0` and `N₀ > 0`, the
    interpolation bound from it to the threshold of root 1406 at a level `r ≤ 1 / 84`, and root
    1406's step: root 1406's route from one anchor. -/
theorem wall1GroundedColdRoute_of_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hbase : swapDefect4D G F.wilsonPlaq β₀ N₀ ≤ 1 / 80) {β_uv₀ C_β C₂ C_bd κ_KP r : ℝ}
    (hr84 : r ≤ 1 / 84)
    (hI : CouplingInterpolationBound F.wilsonPlaq β₀ N₀
      (RepairedWall1ClayCompleteBridge4D.section5ThresholdOf F β_uv₀ C_β C₂ C_bd κ_KP) r)
    (hsec5 : RepairedWall1ClayCompleteBridge4D.GroundedSection5RGPolymerStep4D F β_uv₀ C_β C₂
      C_bd κ_KP) :
    RepairedWall1ClayCompleteBridge4D.Wall1GroundedColdRoute4D F := by
  obtain ⟨b, hb, M₀, hM₀, hc⟩ :=
    exists_coldCoupling_ge_of_interpolationBound F.rep hβ₀ hN₀ hbase hr84 hI
  exact RepairedWall1ClayCompleteBridge4D.Wall1GroundedColdRoute4D.from_crossover_anchor_and_rgStep
    β_uv₀ C_β C₂ C_bd κ_KP b M₀ (Nat.succ_le_of_lt hM₀) hc hb hsec5

end CIB5Welds

/-! ## Section 6 (`CIB6`). What a bridge that is not crossed forces, with the rate -/

section CIB6Necessity

/-- The last cold couplings of the sides `2 ^ k M` increase strictly (root 701's `FCCP1c` at
    every doubling). -/
private lemma lastColdOf_dyadic_strictMono
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    StrictMono (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
  change lastColdOf G L (2 ^ k * M) < lastColdOf G L (2 ^ (k + 1) * M)
  rw [e]
  exact lastColdOf_lt_double G L (Nat.mul_pos (pow_pos two_pos k) hM)

/-- **`CIB6a` (`exists_band_slope_gt_of_lastColdOf_lt`). A RUNG THAT HAS NOT REACHED THE
    THRESHOLD FORCES A SLOPE, WITH THE RATE.** For a compact connected simple Lie group, a base
    side `M > 0` and `n ≥ 1`, with `b_k` the last cold coupling of the side `2 ^ k M`: if
    `b_n < β_uv`, then at some rung `k < n` there is a coupling `c` with `b_k ≤ c < β_uv` at
    which the comparison of the side `2 ^ k M` is at most `1 / 75` and its slope is above
    `n / (1200 (β_uv - b_0))`. One of the `n` doublings gains less than `(β_uv - b_0) / n`,
    and root 122's gain from a bound of the slope on the band gives the coupling. -/
theorem exists_band_slope_gt_of_lastColdOf_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    {β_uv : ℝ} (hlt : lastColdOf G L (2 ^ n * M) < β_uv) :
    ∃ k : ℕ, k < n ∧ ∃ c : ℝ, lastColdOf G L (2 ^ k * M) ≤ c ∧ c < β_uv ∧
      swapDefect4D G L.carrier.wilsonPlaq c (2 ^ k * M) ≤ 1 / 75 ∧
      (n : ℝ) / (1200 * (β_uv - lastColdOf G L M)) <
        Klitys.defectSlope L.carrier.wilsonPlaq c (2 ^ k * M) := by
  have hpos_k : ∀ k : ℕ, 0 < 2 ^ k * M := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  have hsucc_eq : ∀ k : ℕ, 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := fun k ↦ by ring
  have hmono := (lastColdOf_dyadic_strictMono L hM).monotone
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h0M : lastColdOf G L (2 ^ 0 * M) ≤ lastColdOf G L (2 ^ n * M) := hmono (Nat.zero_le n)
  rw [pow_zero, one_mul] at h0M
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = β_uv - lastColdOf G L M := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; linarith
  rw [← hDdef]
  have htel : (∑ k ∈ Finset.range n,
      (lastColdOf G L (2 ^ (k + 1) * M) - lastColdOf G L (2 ^ k * M))) =
      lastColdOf G L (2 ^ n * M) - lastColdOf G L (2 ^ 0 * M) :=
    Finset.sum_range_sub (fun k ↦ lastColdOf G L (2 ^ k * M)) n
  rw [pow_zero, one_mul] at htel
  have hex : ∃ k ∈ Finset.range n,
      lastColdOf G L (2 ^ (k + 1) * M) - lastColdOf G L (2 ^ k * M) < D / (n : ℝ) := by
    by_contra hcon
    have hall : ∀ k ∈ Finset.range n,
        D / (n : ℝ) ≤ lastColdOf G L (2 ^ (k + 1) * M) - lastColdOf G L (2 ^ k * M) :=
      fun k hk ↦ by
        by_contra hlt'
        exact hcon ⟨k, hk, not_le.mp hlt'⟩
    have hsum := Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel] at hsum
    have e : (n : ℝ) * (D / (n : ℝ)) = D := by
      have e1 : (n : ℝ) * (D / (n : ℝ)) = D * ((n : ℝ) / (n : ℝ)) := by ring
      rw [e1, div_self hn', mul_one]
    rw [e] at hsum
    linarith
  obtain ⟨k, hk, hgap⟩ := hex
  have hkn : k < n := Finset.mem_range.mp hk
  refine ⟨k, hkn, ?_⟩
  obtain ⟨Kb, hKdef⟩ : ∃ Kb : ℝ, Kb = (n : ℝ) / (1200 * D) := ⟨_, rfl⟩
  have h12 : (0 : ℝ) < 1200 * D := mul_pos (by norm_num) hD
  have hKb : 0 < Kb := by rw [hKdef]; exact div_pos hnpos h12
  rw [← hKdef]
  have hstep : 1 / (1200 * Kb) = D / (n : ℝ) := by
    have hK12 : (1200 * Kb) ≠ 0 := (mul_pos (by norm_num) hKb).ne'
    rw [div_eq_div_iff hK12 hn', hKdef]
    have e3 : D * (1200 * ((n : ℝ) / (1200 * D))) =
        (n : ℝ) * ((1200 * D) / (1200 * D)) := by ring
    rw [e3, div_self h12.ne', one_mul, mul_one]
  by_contra hno
  have hslope : ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ Kb := by
    intro β h1 h2
    by_contra hgt
    refine hno ⟨β, h1, ?_, h2, not_le.mp hgt⟩
    have h3 := sublevel_le_lastColdOf_double G L (hpos_k k) h2
    rw [← hsucc_eq k] at h3
    have h4 : lastColdOf G L (2 ^ (k + 1) * M) ≤ lastColdOf G L (2 ^ n * M) :=
      hmono (Nat.succ_le_of_lt hkn)
    linarith
  have hgain := Klitys.lastColdOf_double_of_sublevel_slope G L (hpos_k k) hKb hslope
  rw [hstep, ← hsucc_eq k] at hgain
  linarith

/-- **`CIB6b` (`exists_band_slope_gt_of_not_interpolationBound`). IF THE INTERPOLATION BOUND
    FAILS.** For a compact connected simple Lie group, a coupling `β₀ ≥ 0`, a side `N₀` and a
    level `r > 0`: if the interpolation bound from `β₀` to `β_uv` fails at the level `r`, then
    for every base side `M > 0` and every `n ≥ 1` some rung `k < n` has a coupling `c` with
    `b_k ≤ c < β_uv` at which the comparison of the side `2 ^ k M` is at most `1 / 75` and its
    slope is above `n / (1200 (β_uv - b_0))`. A last cold coupling at or above `β_uv` would give
    the bound (`CIB4c`). -/
theorem exists_band_slope_gt_of_not_interpolationBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {N₀ : ℕ} {β_uv r : ℝ}
    (hr : 0 < r) (hno : ¬ CouplingInterpolationBound L.carrier.wilsonPlaq β₀ N₀ β_uv r)
    {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, k < n ∧ ∃ c : ℝ, lastColdOf G L (2 ^ k * M) ≤ c ∧ c < β_uv ∧
      swapDefect4D G L.carrier.wilsonPlaq c (2 ^ k * M) ≤ 1 / 75 ∧
      (n : ℝ) / (1200 * (β_uv - lastColdOf G L M)) <
        Klitys.defectSlope L.carrier.wilsonPlaq c (2 ^ k * M) := by
  refine exists_band_slope_gt_of_lastColdOf_lt L hM hn ?_
  by_contra hge
  have hpos : 0 < 2 ^ n * M := Nat.mul_pos (pow_pos two_pos n) hM
  have hex : ∃ b : ℝ, β_uv ≤ b ∧
      ColdCoupling (swapDefect4D G (charPlaq G L.carrier.rep)) b :=
    ⟨lastColdOf G L (2 ^ n * M), not_lt.mp hge, 2 ^ n * M, hpos, (lastColdOf_bar G L hpos).le⟩
  exact hno (interpolationBound_of_coldCoupling_ge L.carrier.rep hβ₀ hex hr)

end CIB6Necessity

end

end Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D
