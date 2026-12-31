/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
/-!
# The value of the chain of a current is the curl form of its potential within its squared norm

Namespace
`Aperanton.ValueOfTheChainOfACurrentIsTheCurlFormOfItsPotentialWithinItsSquaredNorm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`trilinearHalfLinkLift4D`, `transversePlaqAvg4D`, `maskAnd4D`,
`trilinearHalfLinkLift4D_cochain_plaqCurl_eq` (the curl of the trilinear lift at a site of a
block is a quarter of an average of the coarse curl),
`trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le` (its curl form is at most the coarse
one), `linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl` (its two links at the corner of a
block sum to the coarse link) of root 864; `linStapledAvg`, `linOrientedCurl`, `linPlaqCurl` of
root 485; `stapAvg`, `StapContracts` of root 2477; `ribbonTerm`, `condStepVec`,
`norm_sq_avg16_le`, `coarseCurlForm` of root 2466; `stapAvg_sub_corner_eq`,
`face_avg_cornerSum_eq`, `ribDiff`, `ribDiff3`, `curlJump`, `curlDiffSq`, `Sparse`,
`sum_curlJump_two_le`, `norm_sq_avg192_le`, `gradCurlForm_eq_sum_curlDiffSq` of root 2601;
`curlDiff`, `curlDiff_bianchi`, `gradCurlForm`, `gradCurlPlaq`, `linkNormSq_eq_gradCurlPlaq`,
`two_mul_linkNormSq_eq_gradCurlForm` of root 2600; `linkPair`, `curlPair`, `IsPotential`,
`IsPull`, `PotChain`, `ClosedNull`, `exists_base_potential`, `closedNull_of_isPull`,
`exists_isPotential_iterBlockSchurForm4D` of root 2499; `two_curlPair_le`, `two_linkPair_le`,
`closedNull_of_curlPair`, `linkNormSq_pull_le`, `compBound`, `compBound_le` of root 2524;
`coarseCurlForm_potential_pull_le`, `potChain_value_le`, `pullGeom`, `pullGeom_le`,
`const_at_seventeen` of root 2608; `iterBlockSchurForm4D` of root 872; `stapContracts_real`,
`stapContracts_euclidean` of root 2482; `sum_cube_split` of root 1544; `fineOffset`,
`blockSite4D`, `faceOffsets4D` of root 469; `dblSite4D` of root 458; `unitSite` of root 1068;
`linkNormSq` of root 2417; `scaleBox4D` of root 491.

## What it proves

For a lattice `Nc` and the lattice `Nf` of the doubled sides (`Nf μ = 2 * Nc μ`).

1. THE ROW SUMS OF THE CURL AND THE MAXWELL CURRENT. `rowCurl Y` is, at the link `(x, μ)`, the
   sum over the directions `k` of the oriented curl of the plane `(μ, k)` at `x`.
   `linOrientedCurl_rowCurl`: its oriented curl of the plane `(a, b)` at `x` is minus the sum
   over the four directions `k` of the first differences along `k` of the oriented curl of
   that plane. `linkPair_rowCurl`: IF `h` is the Maxwell current of `Y` (`⟨h, B⟩ =
   curlPair Y B` at every `B`) THEN `linkPair h (rowCurl Y) = (1/2) * linkNormSq h`.
   With them `sum_inner_self_sub_add` (`Σ ⟪f x, f x - f (x + u)⟫ = (1/2) Σ ‖f (x + u) - f x‖²`)
   and `sum_comm3`.
2. OFFSETS AND JUMPS. `fineOffset_allFalse`, `blockSite4D_allFalse`, `fineOffset_update`,
   `blockSite4D_add_unitSite_of_false`, `fineOffset_eq_four` (the offset of four flags as four
   conditional steps); `sum_curlJump_mask_le`: the jump of an oriented curl over the offset of
   any four flags, summed over the sites, is at most four times the sum over the four
   directions of its squared first differences. `clearTwo` (the flags with those of the two
   directions of a plane set to `false`), `clearTwo_comm`, `clearTwo_update_left`,
   `clearTwo_allFalse`, `maskAnd4D_allFalse`.
3. THE CURL AND THE RIBBONS OF THE TRILINEAR LIFT (`triLift hNf Y`, the lift of root 864).
   `linOrientedCurl_lift`: for EVERY ordered pair `(μ, ν)` the oriented curl of the lift at
   the site `blockSite4D z ξ` is `1/64` of the sum over the sixteen flags `ζ` of the coarse
   oriented curl at `z + fineOffset (maskAnd4D (clearTwo ξ μ ν) ζ)`. `ribbonTerm_lift_block`;
   `ribbonTerm_lift_corner` (a taken step of the ribbon of the lift at the corner of a block is
   minus half the coarse oriented curl); `ribbonTerm_lift_sub`,
   `norm_sq_ribbonTerm_lift_sub_le`, `sum_norm_sq_ribbonTerm_lift_sub_le` (a step of the ribbon
   at a site of a block less the same step at the corner, summed over the blocks, is at most the
   sum over the four directions of the squared first differences of the COARSE curl).
4. THE STAPLED AVERAGE OF THE LIFT. `liftRem hNf Y` is the average over the eight offsets of a
   face and the twenty-four orders of the differences of the ribbons of the lift against the
   corner. `sum_ribDiff3_lift_sq_le`, `sum_ribDiff_lift_sq_le`; `linkNormSq_liftRem_le`:
   `linkNormSq (liftRem hNf Y) ≤ 3 * gradCurlForm Y`; `linStapledAvg_lift_eq`,
   `stapAvg_lift_eq`:

       stapAvg (triLift hNf Y) = Y - (1/4) • rowCurl Y + liftRem hNf Y.

5. ONE LEVEL DOWN, FROM BELOW. `coarseCurlForm_potential_pull_ge`: IF `h'` is the pull of the
   current `h`, `⟨h, A⟩ = curlPair Y A` at every `A` and `⟨h', A⟩ = curlPair Y' A` at every
   fine `A` THEN

       coarseCurlForm Y - (103/20) * linkNormSq h ≤ coarseCurlForm Y'.

   `coarseCurlForm_potential_pull_two_sided`: with root 2608 also
   `coarseCurlForm Y' ≤ coarseCurlForm Y + 6980 * linkNormSq h'`.
6. EVERY DEPTH. `lowGeom b J` is `1 + b + … + b^(J-1)` (`lowGeom_zero`, `lowGeom_succ`,
   `lowGeom_nonneg`, `lowGeom_le`: at most `1 / (1 - b)`). `potChain_value_ge`: the value `d`
   of every chain of the depth `J` of the Maxwell current `h` of `Y` has
   `coarseCurlForm Y - (103/20) * lowGeom b J * linkNormSq h ≤ d`. `isPotential_value_unique`:
   two potentials of one current under one form have one value.
   `isPotential_iterBlockSchurForm4D_two_sided`, `isPotential_iterBlockSchurForm4D_two_sided_of_le`:
   for ANY potential `u` of `h` under the form of `J` block steps with the value `d`
   (`2 ⟨h, Z⟩ - Q_J (Z) ≤ d` at every field `Z`, `Q_J (u) = d`, `⟨h, u⟩ = d`):

       coarseCurlForm Y - (103/20) lowGeom b J |h|² ≤ d
         ≤ coarseCurlForm Y + (6980 pullGeom b J + compBound b aSeq J) |h|².

   `lowConst_at_seventeen`; `isPotential_real_two_sided`, `isPotential_euclidean_two_sided`:
   for real fields and for fields with values in a Euclidean space, sharpnesses at least
   `amin > 0`, at every depth:

       coarseCurlForm Y - (927/95) |h|² ≤ d ≤ coarseCurlForm Y + (118660/19 + 36 / (19 amin)) |h|².

   `exists_isPotential_real_two_sided`: such a potential exists for every real field `Y`.

## The argument of statement 5

The potential `Y'` of the pulled current is paired with the trilinear lift of `Y`:
`curlPair Y' (triLift hNf Y) = ⟨h', triLift hNf Y⟩ = ⟨h, stapAvg (triLift hNf Y)⟩`, and
`2 curlPair Y' X ≤ curl (Y') + curl (X)` with `curl (triLift hNf Y) ≤ curl (Y)` (root 864)
gives `curl (Y') ≥ 2 ⟨h, stapAvg (triLift hNf Y)⟩ - curl (Y)`. By statements 4 and 1 that
pairing is `curl (Y) - (1/8) |h|² + ⟨h, liftRem hNf Y⟩`, and
`2 ⟨h, liftRem hNf Y⟩ ≥ -(5/2) |h|² - (2/5) |liftRem hNf Y|² ≥ -(49/10) |h|²` by statement 4
and the lattice identity `2 |h|² = gradCurlForm Y` of root 2600. The identity of statement 1:
the curl of the row sums is minus the sum of the first differences of the curl (the Bianchi
identity), so `curlPair Y (rowCurl Y)` is the sum over the planes, the directions and the sites
of `⟪F x, F x - F (x + e_k)⟫`, half the sum of the squared first differences, which root 2600
identifies with `|h|²`.

## From which hypotheses

Statements 1 to 4: no hypothesis beyond the two lattices. Statement 5: the three pairings (`h`
the Maxwell current of `Y`, `h'` that of `Y'`, `h'` the pull of `h`). Statement 6: a
finite-dimensional real inner product space, the contraction `StapContracts` of the stapled
average between every lattice and its double with a constant `b > 0`, positive sharpnesses;
for the constants free of the depth `b < 1` and sharpnesses at least `amin > 0`; for real
and Euclidean fields the contraction is root 2482 with `b = 17/36`, and the hypotheses are
the sharpnesses alone.

## The row

On file before this module (a search by name over the statement index of 2026-12-22, 356371
statements, and of the files of the library that hold `PotChain` or `IsPull`, on 2026-12-25
at 14:20 EST): the chain of the potentials of a current with its exact dual (root 2499), its
pairing at a separation (root 2503), the value of a chain from above with the coefficients
`1 - s` (root 2524) and one (root 2608), the chain of a profile of one coordinate in closed
form (root 2547), the exact law of the iterated pull (root 2588), the dual on the currents of
two plaquettes at a separation (roots 2614, 2615); for the trilinear lift, its stapled average
against the coarse field within `256` times the curl form (root 864). Here the stapled
average of the lift is written to the second order (statement 4), the lower side joins the
upper side of root 2608 (statement 5), and the value of a potential under the form of `J`
block steps stands between two bounds that hold the depth in no constant (statement 6).

## The constants at the values the hypotheses force

`103/20 = 5.15` at one level and `927/95 = 9.758` at every depth, on the lower side;
`118660/19 + 36 / (19 amin) = 6245.3 + 1.895 / amin` on the upper side. On a profile of one
coordinate the exact value is on file: root 2547 gives the value of the chain of a profile as
`incSq - dualGain J * inc2Sq` plus the compliances `compBound (1/4) aSeq J * inc2Sq`, with
`|h|² = inc2Sq`, `dualGain 1 = 1/8` and `dualGain J` below `1/6` (its recursion is
`1/8 + dualGain J / 4` from `0`); here `103/20` stands at one level and `927/95` at every
depth in the place of `1/8` and `1/6`: the factors `41.2` and `58.5`.
On a field of the wave number `k` the squared norm of the Maxwell current is at most `k²`
times the curl form, so the value is the curl form times a factor between `1 - 9.758 k²` and
`1 + (6245.3 + 1.895 / amin) k²`; at the lowest wave number `k = 2π/n` of a lattice of the
side `n` the lower factor is `1 - 385.2 / n²` (above `0.99` from `n = 197` on) and, at
`amin = 1`, the upper factor is `1 + 246628 / n²` (below `1.01` from `n = 4967` on).

## The controls

At the desk (`proofplan_1219/hb/curl2/desk_lift2.cjs`, floating point; the coarse sides `3`
and `4`; three random fields and six plane waves at each side). Statement 1:
`⟨h, rowCurl Y⟩ - |h|² / 2` is at most `2.5e-11` in absolute value, with `|h|²` between `88`
and `5109`. Statement 4: `|liftRem hNf Y|² / gradCurlForm Y` is at most `0.0017` (the statement
has `3`). Statement 5: the quotient
`(2 ⟨h, stapAvg (triLift hNf Y)⟩ - curl (triLift hNf Y) - curl (Y)) / |h|²`, the value that
the pairing gives for `(curl (Y') - curl (Y)) / |h|²` from below, lies between `-0.2500` (the
wave along one axis; on a profile of one coordinate the exact value is `-1/8`, root 2547) and
`-0.1168` (the statement has `-103/20`); with the other sign of the row sums the quotient
would be positive on every field.
Depth `0`: `lowGeom = 0`, `pullGeom = 0`, `compBound = 0`, and the two sides read
`curl (Y) ≤ d ≤ curl (Y)`: two potentials of one current under the curl form have one curl
form. A closed field `Y`: `h = 0` and the two sides read `0 ≤ d ≤ 0`.

## The field it works towards

THE CLASSICAL CLAUSE OF THE CLASS OF A LEVEL (`wall2_1221/PLAN.md` section 24.65: the one-step
Coulomb defect from below, and the dual of the form of `J` block steps against the Coulomb
form of the lattice from both sides). The value `d` is the dual form of the form of `J` block
steps at the current `h`; statement 6 places it within `|h|²` times constants free of the
depth of the curl form of the potential of `h`, at coinciding points and with no window (roots
2614 and 2615 give the dual on the currents of two plaquettes at a separation). It is the
leading covariance of the Gaussian part of the weight of every level, which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level, for the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.ValueOfTheChainOfACurrentIsTheCurlFormOfItsPotentialWithinItsSquaredNorm4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
open Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (sum_cube_split)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)

/-! ## Section 1. The row sums of the curl and their pairing with the Maxwell current -/

/-- THE ROW SUMS OF THE CURL: at the link `(x, μ)` the sum over the directions `k` of the
    oriented curl of the plane `(μ, k)` at the site `x`. -/
def rowCurl {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) : Link4D N → E :=
  fun ℓ ↦ ∑ k : Fin 4, linOrientedCurl Y ℓ.1 ℓ.2 k

/-- The oriented curl of the row sums is minus the sum over the four directions of the first
    differences of the oriented curl (the Bianchi identity of root 2600). -/
theorem linOrientedCurl_rowCurl {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (Y : Link4D N → E) (x : Site4D N) (a b : Fin 4) :
    linOrientedCurl (rowCurl Y) x a b = -∑ k : Fin 4, curlDiff Y k a b x := by
  have hk : ∀ k : Fin 4,
      linOrientedCurl Y x a k + linOrientedCurl Y (x + unitSite a) b k -
          linOrientedCurl Y (x + unitSite b) a k - linOrientedCurl Y x b k =
        -curlDiff Y k a b x := by
    intro k
    have hb := curlDiff_bianchi Y k a b x
    rw [curlDiff_swap Y b a k x] at hb
    have e1 : linOrientedCurl Y x a k + linOrientedCurl Y (x + unitSite a) b k -
          linOrientedCurl Y (x + unitSite b) a k - linOrientedCurl Y x b k =
        curlDiff Y a b k x + -curlDiff Y b a k x := by
      unfold curlDiff
      abel
    rw [e1]
    exact eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact hb)
  rw [linOrientedCurl_eq_add]
  change (∑ k : Fin 4, linOrientedCurl Y x a k) +
        (∑ k : Fin 4, linOrientedCurl Y (x + unitSite a) b k) -
        (∑ k : Fin 4, linOrientedCurl Y (x + unitSite b) a k) -
        (∑ k : Fin 4, linOrientedCurl Y x b k) = -∑ k : Fin 4, curlDiff Y k a b x
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hk k

/-- A function of the sites of a lattice against its own forward difference along a vector:
    `Σ ⟪f x, f x - f (x + u)⟫ = (1/2) Σ ‖f (x + u) - f x‖²`. -/
theorem sum_inner_self_sub_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Site4D N → E) (u : Site4D N) :
    ∑ x : Site4D N, ⟪f x, f x - f (x + u)⟫_ℝ =
      (1 / 2 : ℝ) * ∑ x : Site4D N, ‖f (x + u) - f x‖ ^ 2 := by
  have hshift : ∑ x : Site4D N, ‖f (x + u)‖ ^ 2 = ∑ x : Site4D N, ‖f x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight u) (fun x : Site4D N ↦ ‖f x‖ ^ 2)
  have h1 : ∀ x : Site4D N,
      ⟪f x, f x - f (x + u)⟫_ℝ = ‖f x‖ ^ 2 - ⟪f x, f (x + u)⟫_ℝ := fun x ↦ by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h2 : ∀ x : Site4D N, ‖f (x + u) - f x‖ ^ 2 =
      ‖f (x + u)‖ ^ 2 - 2 * ⟪f x, f (x + u)⟫_ℝ + ‖f x‖ ^ 2 := fun x ↦ by
    rw [norm_sub_sq_real, real_inner_comm (f x) (f (x + u))]
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_congr rfl fun x _ ↦ h2 x,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hshift]
  ring

/-- Three sums in the reverse order. -/
theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, F a b c = ∑ c : γ, ∑ b : β, ∑ a : α, F a b c :=
  calc ∑ a : α, ∑ b : β, ∑ c : γ, F a b c
      = ∑ b : β, ∑ a : α, ∑ c : γ, F a b c := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, F a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, F a b c := Finset.sum_comm

/-- **THE PAIRING OF THE MAXWELL CURRENT OF A FIELD WITH THE ROW SUMS OF ITS CURL IS HALF THE
    SQUARED NORM OF THE CURRENT.** -/
theorem linkPair_rowCurl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h Y : Link4D N → E}
    (hh : ∀ B : Link4D N → E, linkPair h B = curlPair Y B) :
    linkPair h (rowCurl Y) = (1 / 2 : ℝ) * linkNormSq h := by
  have hP : ∀ (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      ⟪linPlaqCurl Y (y, pq), linPlaqCurl (rowCurl Y) (y, pq)⟫_ℝ =
        ∑ k : Fin 4, ⟪linPlaqCurl Y (y, pq),
          linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq)⟫_ℝ := by
    intro y pq
    rw [linPlaqCurl_eq_linOrientedCurl (rowCurl Y) y pq, linOrientedCurl_rowCurl,
      ← Finset.sum_neg_distrib, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have e : -curlDiff Y k pq.1.1 pq.1.2 y =
        linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq) := by
      unfold curlDiff
      rw [linPlaqCurl_eq_linOrientedCurl, linPlaqCurl_eq_linOrientedCurl, neg_sub]
    rw [e]
  have hsum : ∀ (k : Fin 4) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      ∑ y : Site4D N, ⟪linPlaqCurl Y (y, pq),
          linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq)⟫_ℝ =
        (1 / 2 : ℝ) * ∑ y : Site4D N,
          ‖linPlaqCurl Y (y + unitSite k, pq) - linPlaqCurl Y (y, pq)‖ ^ 2 :=
    fun k pq ↦ sum_inner_self_sub_add (fun y : Site4D N ↦ linPlaqCurl Y (y, pq)) (unitSite k)
  rw [hh, linkNormSq_eq_gradCurlPlaq hh]
  unfold curlPair gradCurlPlaq
  calc ∑ P : Plaquette4D N, ⟪linPlaqCurl Y P, linPlaqCurl (rowCurl Y) P⟫_ℝ
      = ∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ k : Fin 4,
          ⟪linPlaqCurl Y (y, pq),
            linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq)⟫_ℝ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun pq _ ↦ hP y pq
    _ = ∑ k : Fin 4, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D N,
          ⟪linPlaqCurl Y (y, pq),
            linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq)⟫_ℝ :=
        sum_comm3 (fun (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
          (k : Fin 4) ↦ ⟪linPlaqCurl Y (y, pq),
            linPlaqCurl Y (y, pq) - linPlaqCurl Y (y + unitSite k, pq)⟫_ℝ)
    _ = (1 / 2 : ℝ) * ∑ k : Fin 4, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ y : Site4D N,
            ‖linPlaqCurl Y (y + unitSite k, pq) - linPlaqCurl Y (y, pq)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun pq _ ↦ hsum k pq

/-! ## Section 2. Offsets, flags and the jump of a curl over an offset -/

/-- The offset of the flags that are all `false` is zero. -/
theorem fineOffset_allFalse {N : Fin 4 → ℕ} : fineOffset (Nf := N) (fun _ ↦ false) = 0 := by
  funext ρ
  simp [fineOffset, boolStep]

/-- The site of a block at the flags that are all `false` is the doubled site. -/
theorem blockSite4D_allFalse {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) :
    blockSite4D (Nf := Nf) x (fun _ ↦ false) = dblSite4D (Nf := Nf) x := by
  unfold blockSite4D
  rw [fineOffset_allFalse, add_zero]

/-- A flag that is `false` is set: the offset gains the conditional step of that direction. -/
theorem fineOffset_update {N : Fin 4 → ℕ} {m : Fin 4 → Bool} {k : Fin 4} (hm : m k = false)
    (b : Bool) :
    fineOffset (Nf := N) (Function.update m k b) =
      fineOffset (Nf := N) m + condStepVec k b := by
  funext ρ
  by_cases h : ρ = k
  · subst h
    cases b
    · simp [fineOffset, condStepVec, boolStep, hm]
    · simp [fineOffset, condStepVec, unitSite, boolStep, hm]
  · cases b
    · simp [fineOffset, condStepVec, Function.update_of_ne h]
    · simp [fineOffset, condStepVec, unitSite, h]

/-- A step along a direction whose flag is `false` stays in the block. -/
theorem blockSite4D_add_unitSite_of_false {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc)
    {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) :
    blockSite4D (Nf := Nf) x ξ + unitSite μ =
      blockSite4D (Nf := Nf) x (Function.update ξ μ true) := by
  have hc : (condStepVec μ true : Site4D Nf) = unitSite μ := rfl
  unfold blockSite4D
  rw [fineOffset_update hξ true, hc, add_assoc]

/-- The offset of four flags as four conditional steps. -/
theorem fineOffset_eq_four {N : Fin 4 → ℕ} (m : Fin 4 → Bool) :
    fineOffset (Nf := N) m =
      (condStepVec 0 (m 0) + condStepVec 1 (m 1)) +
        (condStepVec 2 (m 2) + condStepVec 3 (m 3)) := by
  funext ρ
  have h : ∀ (k : Fin 4) (b : Bool), (condStepVec k b : Site4D N) ρ =
      if ρ = k then ((boolStep b : ℕ) : ZMod (N ρ)) else 0 := by
    intro k b
    cases b
    · simp [condStepVec, boolStep]
    · simp [condStepVec, unitSite, boolStep]
  simp only [Pi.add_apply, h, fineOffset]
  fin_cases ρ <;> simp

/-- **THE JUMP OF A CURL OVER THE OFFSET OF ANY FLAGS, SUMMED OVER THE SITES,** is at most four
    times the sum over the four directions of the squared first differences of that curl. -/
theorem sum_curlJump_mask_le {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (Y : Link4D N → E) (μ ν : Fin 4) (m : Fin 4 → Bool) :
    ∑ x : Site4D N, curlJump Y μ ν x (fineOffset (Nf := N) m) ≤
      4 * ∑ k : Fin 4, curlDiffSq Y k μ ν := by
  have hp0 : Sparse (fun x : Site4D N ↦ x) := fun g _ v ↦
    (Equiv.sum_comp (Equiv.addRight v) g).le
  have hp1 : Sparse (fun x : Site4D N ↦ x + (condStepVec 0 (m 0) + condStepVec 1 (m 1))) :=
    sparse_add hp0 _
  have a : ∑ x : Site4D N, curlJump Y μ ν x (condStepVec 0 (m 0) + condStepVec 1 (m 1)) ≤
      2 * (curlDiffSq Y 0 μ ν + curlDiffSq Y 1 μ ν) :=
    sum_curlJump_two_le hp0 Y μ ν 0 1 (m 0) (m 1)
  have c : ∑ x : Site4D N, curlJump Y μ ν (x + (condStepVec 0 (m 0) + condStepVec 1 (m 1)))
        (condStepVec 2 (m 2) + condStepVec 3 (m 3)) ≤
      2 * (curlDiffSq Y 2 μ ν + curlDiffSq Y 3 μ ν) :=
    sum_curlJump_two_le hp1 Y μ ν 2 3 (m 2) (m 3)
  have hs := Finset.sum_le_sum fun (x : Site4D N)
    (_ : x ∈ (Finset.univ : Finset (Site4D N))) ↦
      curlJump_add_le Y μ ν x (condStepVec 0 (m 0) + condStepVec 1 (m 1))
        (condStepVec 2 (m 2) + condStepVec 3 (m 3))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [fineOffset_eq_four, Fin.sum_univ_four]
  linarith [hs, a, c]

/-- The flags of an offset with the flags of the two directions of a plane set to `false`. -/
def clearTwo (ξ : Fin 4 → Bool) (μ ν : Fin 4) : Fin 4 → Bool :=
  Function.update (Function.update ξ μ false) ν false

theorem clearTwo_comm (ξ : Fin 4 → Bool) (μ ν : Fin 4) : clearTwo ξ μ ν = clearTwo ξ ν μ := by
  funext ρ
  unfold clearTwo
  by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [Function.update_apply, h1, h2]

theorem clearTwo_update_left (ξ : Fin 4 → Bool) (μ ν : Fin 4) (b : Bool) :
    clearTwo (Function.update ξ μ b) μ ν = clearTwo ξ μ ν := by
  unfold clearTwo
  rw [Function.update_idem]

theorem clearTwo_allFalse (μ ν : Fin 4) : clearTwo (fun _ ↦ false) μ ν = fun _ ↦ false := by
  funext ρ
  unfold clearTwo
  by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [Function.update_apply, h1, h2]

theorem maskAnd4D_allFalse (ζ : Fin 4 → Bool) :
    maskAnd4D (fun _ ↦ false) ζ = fun _ ↦ false := by
  funext ρ
  simp [maskAnd4D]

/-! ## Section 3. The oriented curl and the ribbons of the trilinear lift -/

/-- The trilinear half-link lift of root 864 under a short name. -/
abbrev triLift {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) :
    Link4D Nf → E :=
  trilinearHalfLinkLift4D hNf Y

/-- **THE ORIENTED CURL OF THE TRILINEAR LIFT AT A SITE OF A BLOCK, FOR EVERY ORDERED PAIR OF
    DIRECTIONS:** a sixty-fourth of the sum over the sixteen flags `ζ` of the coarse oriented
    curl at the site of the block moved by the flags of the site outside the plane, taken
    with `ζ`. -/
theorem linOrientedCurl_lift {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ ν : Fin 4) :
    linOrientedCurl (triLift hNf Y) (blockSite4D (Nf := Nf) z ξ) μ ν =
      (1 / 64 : ℝ) • ∑ ζ : Fin 4 → Bool,
        linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν := by
  have key : ∀ (a b : Fin 4) (_ : a < b),
      linOrientedCurl (triLift hNf Y) (blockSite4D (Nf := Nf) z ξ) a b =
        (1 / 64 : ℝ) • ∑ ζ : Fin 4 → Bool,
          linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ a b) ζ)) a b := by
    intro a b hab
    have h := trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y z ξ ⟨(a, b), hab⟩
    have e64 : (1 / 4 : ℝ) * (1 / 16) = 1 / 64 := by norm_num
    have e : (1 / 4 : ℝ) • transversePlaqAvg4D (linPlaqCurl Y) z ξ ⟨(a, b), hab⟩ =
        (1 / 64 : ℝ) • ∑ ζ : Fin 4 → Bool,
          linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ a b) ζ)) a b := by
      change (1 / 4 : ℝ) • ((1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool,
          linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ a b) ζ)) a b) = _
      rw [smul_smul, e64]
    exact h.trans e
  rcases lt_trichotomy μ ν with hlt | heq | hgt
  · exact key μ ν hlt
  · subst heq
    simp only [linOrientedCurl_self, Finset.sum_const_zero, smul_zero]
  · have e : ∀ ζ : Fin 4 → Bool,
        -linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) ν μ =
          linOrientedCurl Y (z + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν :=
      fun ζ ↦ (linOrientedCurl_swap Y _ ν μ).symm
    rw [linOrientedCurl_swap _ _ ν μ, key ν μ hgt, clearTwo_comm ξ ν μ, ← smul_neg,
      ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun ζ _ ↦ e ζ]

/-- A taken step of the ribbon of the lift at a site of a block whose flag of the direction
    `μ` is `false`. -/
theorem ribbonTerm_lift_block {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) (ν : Fin 4) :
    ribbonTerm (triLift hNf Y) (blockSite4D (Nf := Nf) x ξ) μ ν true =
      -((1 / 32 : ℝ) • ∑ ζ : Fin 4 → Bool,
        linOrientedCurl Y (x + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν) := by
  rw [ribbonTerm_true, blockSite4D_add_unitSite_of_false x hξ,
    linOrientedCurl_lift hNf Y x ξ μ ν,
    linOrientedCurl_lift hNf Y x (Function.update ξ μ true) μ ν, clearTwo_update_left,
    ← add_smul]
  norm_num

/-- A taken step of the ribbon of the lift at the corner of a block: minus half the coarse
    oriented curl. -/
theorem ribbonTerm_lift_corner {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (x : Site4D Nc) (μ ν : Fin 4) :
    ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν true =
      -((1 / 2 : ℝ) • linOrientedCurl Y x μ ν) := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [← blockSite4D_allFalse (Nf := Nf) x,
    ribbonTerm_lift_block hNf Y x (ξ := fun _ ↦ false) (μ := μ) rfl ν, clearTwo_allFalse]
  simp only [maskAnd4D_allFalse, fineOffset_allFalse, add_zero, Finset.sum_const,
    Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul]
  norm_num

/-- **A STEP OF THE RIBBON OF THE LIFT AT A SITE OF A BLOCK LESS THE SAME STEP AT THE CORNER:**
    minus a thirty-second of the sum over the sixteen flags of the jumps of the coarse
    oriented curl. -/
theorem ribbonTerm_lift_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) (ν : Fin 4) :
    ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ) μ ν true -
        ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν true =
      -((1 / 32 : ℝ) • ∑ ζ : Fin 4 → Bool,
        (linOrientedCurl Y (x + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν -
          linOrientedCurl Y x μ ν)) := by
  have hb : dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ = blockSite4D (Nf := Nf) x ξ :=
    rfl
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h16 : (1 / 32 : ℝ) * ((16 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hb, ribbonTerm_lift_block hNf Y x hξ ν, ribbonTerm_lift_corner hNf Y x μ ν,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hc16,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, h16]
  abel

/-- The squared norm of that difference against the jumps of the coarse curl. -/
theorem norm_sq_ribbonTerm_lift_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false)
    (ν : Fin 4) (b : Bool) :
    ‖ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ) μ ν b -
        ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν b‖ ^ 2 ≤
      (1 / 64 : ℝ) * ∑ ζ : Fin 4 → Bool,
        curlJump Y μ ν x (fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) := by
  cases b
  · rw [ribbonTerm_false, ribbonTerm_false, sub_zero, norm_zero, zero_pow two_ne_zero]
    unfold curlJump
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ζ _ ↦ sq_nonneg _)
  · have e : (1 / 32 : ℝ) • ∑ ζ : Fin 4 → Bool,
          (linOrientedCurl Y (x + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν -
            linOrientedCurl Y x μ ν) =
        (1 / 2 : ℝ) • ((1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool,
          (linOrientedCurl Y (x + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν -
            linOrientedCurl Y x μ ν)) := by
      rw [smul_smul]
      norm_num
    have h16 := norm_sq_avg16_le (fun ζ : Fin 4 → Bool ↦
      linOrientedCurl Y (x + fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) μ ν -
        linOrientedCurl Y x μ ν)
    have hn : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [ribbonTerm_lift_sub hNf Y x hξ ν, norm_neg, e, norm_smul, mul_pow, hn]
    unfold curlJump
    linarith [h16]

/-- The same summed over the blocks: at most the sum over the four directions of the squared
    first differences of the coarse oriented curl of the plane `(μ, ν)`. -/
theorem sum_norm_sq_ribbonTerm_lift_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) {ξ : Fin 4 → Bool} {μ : Fin 4}
    (hξ : ξ μ = false) (ν : Fin 4) (b : Bool) :
    ∑ x : Site4D Nc,
        ‖ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ) μ ν b -
          ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν b‖ ^ 2 ≤
      ∑ k : Fin 4, curlDiffSq Y k μ ν := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hx := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦
      norm_sq_ribbonTerm_lift_sub_le (Nf := Nf) hNf Y x hξ ν b
  rw [← Finset.mul_sum, Finset.sum_comm] at hx
  have hζ : ∑ ζ : Fin 4 → Bool, ∑ x : Site4D Nc,
      curlJump Y μ ν x (fineOffset (Nf := Nc) (maskAnd4D (clearTwo ξ μ ν) ζ)) ≤
      ∑ _ζ : Fin 4 → Bool, 4 * ∑ k : Fin 4, curlDiffSq Y k μ ν :=
    Finset.sum_le_sum fun ζ _ ↦ sum_curlJump_mask_le Y μ ν _
  rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, Nat.cast_ofNat] at hζ
  linarith [hx, hζ]

/-! ## Section 4. The remainder of the stapled average of the lift -/

/-- The differences of the ribbons of three steps of the lift against the corner, summed over
    the blocks. -/
theorem sum_ribDiff3_lift_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (μ k0 k1 k2 k3 : Fin 4) (b0 b1 b2 b3 : Bool) (h01 : k0 ≠ k1)
    (h02 : k0 ≠ k2) (h12 : k1 ≠ k2) (hb0 : k0 = μ → b0 = false) (hb1 : k1 = μ → b1 = false)
    (hb2 : k2 = μ → b2 = false) :
    ∑ x : Site4D Nc,
        ‖ribDiff3 (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ k0 k1 k2 k3 b0 b1 b2 b3‖ ^ 2 ≤
      3 * ((∑ k : Fin 4, curlDiffSq Y k μ k1) + (∑ k : Fin 4, curlDiffSq Y k μ k2) +
        ∑ k : Fin 4, curlDiffSq Y k μ k3) := by
  obtain ⟨ξ1, hξ1⟩ : ∃ ξ1 : Fin 4 → Bool, ξ1 = Function.update (fun _ ↦ false) k0 b0 :=
    ⟨_, rfl⟩
  obtain ⟨ξ2, hξ2⟩ : ∃ ξ2 : Fin 4 → Bool, ξ2 = Function.update ξ1 k1 b1 := ⟨_, rfl⟩
  obtain ⟨ξ3, hξ3⟩ : ∃ ξ3 : Fin 4 → Bool, ξ3 = Function.update ξ2 k2 b2 := ⟨_, rfl⟩
  have e1 : (condStepVec k0 b0 : Site4D Nf) = fineOffset (Nf := Nf) ξ1 := by
    rw [hξ1, fineOffset_update (m := fun _ ↦ false) (k := k0) rfl b0, fineOffset_allFalse,
      zero_add]
  have hξ1k1 : ξ1 k1 = false := by
    rw [hξ1, Function.update_of_ne h01.symm]
  have e2 : (condStepVec k0 b0 + condStepVec k1 b1 : Site4D Nf) = fineOffset (Nf := Nf) ξ2 := by
    rw [hξ2, fineOffset_update hξ1k1 b1, e1]
  have hξ2k2 : ξ2 k2 = false := by
    rw [hξ2, Function.update_of_ne h12.symm, hξ1, Function.update_of_ne h02.symm]
  have e3 : (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2 : Site4D Nf) =
      fineOffset (Nf := Nf) ξ3 := by
    rw [hξ3, fineOffset_update hξ2k2 b2, e2]
  have m1 : ξ1 μ = false := by
    rw [hξ1]
    by_cases hk : μ = k0
    · rw [hk, Function.update_self]
      exact hb0 hk.symm
    · rw [Function.update_of_ne hk]
  have m2 : ξ2 μ = false := by
    rw [hξ2]
    by_cases hk : μ = k1
    · rw [hk, Function.update_self]
      exact hb1 hk.symm
    · rw [Function.update_of_ne hk]
      exact m1
  have m3 : ξ3 μ = false := by
    rw [hξ3]
    by_cases hk : μ = k2
    · rw [hk, Function.update_self]
      exact hb2 hk.symm
    · rw [Function.update_of_ne hk]
      exact m2
  have s1 := sum_norm_sq_ribbonTerm_lift_sub_le (Nf := Nf) hNf Y m1 k1 b1
  have s2 := sum_norm_sq_ribbonTerm_lift_sub_le (Nf := Nf) hNf Y m2 k2 b2
  have s3 := sum_norm_sq_ribbonTerm_lift_sub_le (Nf := Nf) hNf Y m3 k3 b3
  have hx : ∀ x : Site4D Nc,
      ‖ribDiff3 (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ k0 k1 k2 k3 b0 b1 b2 b3‖ ^ 2 ≤
        3 * (‖ribbonTerm (triLift hNf Y)
                (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ1) μ k1 b1 -
              ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ k1 b1‖ ^ 2 +
            ‖ribbonTerm (triLift hNf Y)
                (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ2) μ k2 b2 -
              ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ k2 b2‖ ^ 2 +
            ‖ribbonTerm (triLift hNf Y)
                (dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) ξ3) μ k3 b3 -
              ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ k3 b3‖ ^ 2) := by
    intro x
    unfold ribDiff3
    rw [e3, e2, e1]
    exact norm_add_three_sq_le _ _ _
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hx x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linarith [hs, s1, s2, s3]

/-- **THE DIFFERENCES OF THE RIBBONS OF A PATH OF THE LIFT AGAINST THE CORNER, SUMMED OVER THE
    BLOCKS,** are at most three times the sum of the squared first differences of the COARSE
    curls of the planes of `μ`, for every offset of the face of `μ` and every order of the
    axes. -/
theorem sum_ribDiff_lift_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ)
    (σ : Equiv.Perm (Fin 4)) :
    ∑ x : Site4D Nc, ‖ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
      3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  have hne : ∀ i j : Fin 4, i ≠ j → σ i ≠ σ j := fun i j hij h ↦ hij (σ.injective h)
  have hb : ∀ i : Fin 4, σ i = μ → η (σ i) = false := fun i hi ↦ by
    rw [hi]
    exact hημ
  have h := sum_ribDiff3_lift_sq_le (Nf := Nf) hNf Y μ (σ 0) (σ 1) (σ 2) (σ 3) (η (σ 0))
    (η (σ 1)) (η (σ 2)) (η (σ 3)) (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide)) (hb 0) (hb 1) (hb 2)
  have hre : ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν =
      ∑ i : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ (σ i) :=
    (Equiv.sum_comp σ (fun ν : Fin 4 ↦ ∑ k : Fin 4, curlDiffSq Y k μ ν)).symm
  have hnn : 0 ≤ ∑ k : Fin 4, curlDiffSq Y k μ (σ 0) :=
    Finset.sum_nonneg fun k _ ↦ curlDiffSq_nonneg Y k μ (σ 0)
  rw [hre, Fin.sum_univ_four]
  unfold ribDiff
  linarith [h, hnn]

/-- THE REMAINDER OF THE STAPLED AVERAGE OF THE LIFT: at the link `(x, μ)` the average over
    the eight offsets of the face of `μ` and the twenty-four orders of the differences of the
    ribbons of the lift against the corner of the block of `x`. -/
def liftRem {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) : Link4D Nc → E :=
  fun ℓ ↦ (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 η σ

/-- **THE REMAINDER IS OF THE ORDER OF THE FIRST DIFFERENCES OF THE COARSE CURLS:**
    `linkNormSq (liftRem hNf Y) ≤ 3 * gradCurlForm Y`. -/
theorem linkNormSq_liftRem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) : linkNormSq (liftRem (Nf := Nf) hNf Y) ≤ 3 * gradCurlForm Y := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, ‖liftRem (Nf := Nf) hNf Y (x, μ)‖ ^ 2 ≤
      3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν := by
    intro μ
    have hpt : ∀ x : Site4D Nc, ‖liftRem (Nf := Nf) hNf Y (x, μ)‖ ^ 2 ≤
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ‖ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 :=
      fun x ↦ norm_sq_avg192_le μ
        (fun η σ ↦ ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ)
    have hA : ∑ x : Site4D Nc, ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ‖ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
        192 * (3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν) := by
      have hη : ∀ η ∈ faceOffsets4D μ, ∑ x : Site4D Nc, ∑ σ : Equiv.Perm (Fin 4),
          ‖ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
          24 * (3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν) := by
        intro η hηm
        have hc : ∑ _σ : Equiv.Perm (Fin 4), 3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν =
            24 * (3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_perm, nsmul_eq_mul, Nat.cast_ofNat]
        refine le_of_eq_of_le Finset.sum_comm ?_
        exact (Finset.sum_le_sum fun σ _ ↦
          sum_ribDiff_lift_sq_le (Nf := Nf) hNf Y μ hηm σ).trans (le_of_eq hc)
      have hc8 : ∑ _η ∈ faceOffsets4D μ,
          24 * (3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν) =
          192 * (3 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq Y k μ ν) := by
        rw [Finset.sum_const, card_faceOffsets4D, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      refine le_of_eq_of_le Finset.sum_comm ?_
      exact (Finset.sum_le_sum hη).trans (le_of_eq hc8)
    have hs := Finset.sum_le_sum fun (x : Site4D Nc)
      (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
    rw [← Finset.mul_sum] at hs
    linarith [hs, hA]
  have e : linkNormSq (liftRem (Nf := Nf) hNf Y) =
      ∑ μ : Fin 4, ∑ x : Site4D Nc, ‖liftRem (Nf := Nf) hNf Y (x, μ)‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun ℓ : Link4D Nc ↦ ‖liftRem (Nf := Nf) hNf Y ℓ‖ ^ 2)
  rw [e, gradCurlForm_eq_sum_curlDiffSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ hμ μ

/-- **THE STAPLED AVERAGE OF THE TRILINEAR LIFT OF A FIELD** at a link: the field less a
    quarter of the row sums of its curl plus the remainder. -/
theorem linStapledAvg_lift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) (x : Site4D Nc) (μ : Fin 4) :
    linStapledAvg (Nc := Nc) (triLift hNf Y) (x, μ) =
      Y (x, μ) - (1 / 4 : ℝ) • rowCurl Y (x, μ) + liftRem (Nf := Nf) hNf Y (x, μ) := by
  have hcorner : linLongTwoStep (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ = Y (x, μ) :=
    (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf Y).1 (x, μ)
  have hν : ∀ ν : Fin 4, ∑ η : Fin 4 → Bool,
      ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν) =
      (8 : ℝ) • -((1 / 2 : ℝ) • linOrientedCurl Y x μ ν) := by
    intro ν
    have hsplit : ∑ η : Fin 4 → Bool,
        ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν) =
        ∑ η ∈ faceOffsets4D ν,
          (ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν) +
            ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν
              (Function.update η ν true ν)) :=
      sum_cube_split ν (fun η : Fin 4 → Bool ↦
        ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν))
    have hin : ∀ η ∈ faceOffsets4D ν,
        ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν) +
            ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν
              (Function.update η ν true ν) =
          -((1 / 2 : ℝ) • linOrientedCurl Y x μ ν) := by
      intro η hη
      rw [(Finset.mem_filter.mp hη).2, Function.update_self, ribbonTerm_false, zero_add,
        ribbonTerm_lift_corner hNf Y x μ ν]
    rw [hsplit, Finset.sum_congr rfl hin, Finset.sum_const, card_faceOffsets4D,
      ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  have hrib : (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, ∑ ν : Fin 4,
      ribbonTerm (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ ν (η ν) =
      -((1 / 4 : ℝ) • rowCurl Y (x, μ)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun ν _ ↦ hν ν]
    change (1 / 16 : ℝ) • ∑ ν : Fin 4, (8 : ℝ) • -((1 / 2 : ℝ) • linOrientedCurl Y x μ ν) =
      -((1 / 4 : ℝ) • ∑ k : Fin 4, linOrientedCurl Y x μ k)
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [smul_neg, smul_neg, smul_smul, smul_smul]
    norm_num
  have h1 := stapAvg_sub_corner_eq hNf (triLift hNf Y) x μ
  rw [hcorner, face_avg_cornerSum_eq, hrib] at h1
  have e : liftRem (Nf := Nf) hNf Y (x, μ) = (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ,
      ∑ σ : Equiv.Perm (Fin 4), ribDiff (triLift hNf Y) (dblSite4D (Nf := Nf) x) μ η σ := rfl
  rw [e, sub_eq_iff_eq_add.mp h1]
  abel

/-- The same as an identity of link fields. -/
theorem stapAvg_lift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) :
    stapAvg (Nc := Nc) (triLift hNf Y) =
      Y - (1 / 4 : ℝ) • rowCurl Y + liftRem (Nf := Nf) hNf Y := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  exact linStapledAvg_lift_eq hNf Y x μ

/-! ## Section 5. One level down, from below -/

/-- **ONE LEVEL DOWN, FROM BELOW.** If `h'` is the pull of the current `h`, the current `h`
    pairs with every field as the curls of `Y` pair with its curls, and `h'` pairs with every
    fine field as the curls of the fine field `Y'` pair with its curls, then the curl form of
    `Y'` is at least the curl form of `Y` less `103/20` times the squared norm of `h`. -/
theorem coarseCurlForm_potential_pull_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h Y : Link4D Nc → E} {h' Y' : Link4D Nf → E}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hh' : ∀ A : Link4D Nf → E, linkPair h' A = curlPair Y' A) (hpull : IsPull h h') :
    coarseCurlForm Y - (103 / 20 : ℝ) * linkNormSq h ≤ coarseCurlForm Y' := by
  have hW : coarseCurlForm (triLift hNf Y) ≤ coarseCurlForm Y :=
    (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1
  have h1 := two_curlPair_le (by norm_num : (0 : ℝ) < 1) Y' (triLift hNf Y)
  have e0 : curlPair Y' (triLift hNf Y) = linkPair h (stapAvg (Nc := Nc) (triLift hNf Y)) := by
    rw [← hh' (triLift hNf Y), hpull (triLift hNf Y)]
  have e1 : linkPair h (stapAvg (Nc := Nc) (triLift hNf Y)) =
      coarseCurlForm Y - (1 / 4 : ℝ) * ((1 / 2 : ℝ) * linkNormSq h) +
        linkPair h (liftRem (Nf := Nf) hNf Y) := by
    rw [stapAvg_lift_eq hNf Y, linkPair_add_right, linkPair_sub_right, linkPair_smul_right,
      linkPair_rowCurl hh, hh Y, curlPair_self]
  have hrem := linkNormSq_liftRem_le (Nf := Nf) hNf Y
  have hG := two_mul_linkNormSq_eq_gradCurlForm hh
  have h2 := two_linkPair_le (by norm_num : (0 : ℝ) < 5 / 2) h (-(liftRem (Nf := Nf) hNf Y))
  have hneg : linkPair h (-(liftRem (Nf := Nf) hNf Y)) =
      -linkPair h (liftRem (Nf := Nf) hNf Y) := by
    have hm := linkPair_smul_right h (liftRem (Nf := Nf) hNf Y) (-1)
    rw [neg_one_smul] at hm
    rw [hm]
    ring
  have hnorm : linkNormSq (-(liftRem (Nf := Nf) hNf Y)) =
      linkNormSq (liftRem (Nf := Nf) hNf Y) := by
    unfold linkNormSq
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Pi.neg_apply, norm_neg]
  rw [hneg, hnorm] at h2
  rw [e0, e1] at h1
  have h3 : linkNormSq (liftRem (Nf := Nf) hNf Y) / (5 / 2) ≤ (12 / 5 : ℝ) * linkNormSq h := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)]
    linarith
  linarith

/-- **THE CURL FORM OF THE POTENTIAL OF THE PULLED CURRENT, FROM BOTH SIDES.** Under the same
    hypotheses: `curl (Y) - (103/20) |h|² ≤ curl (Y') ≤ curl (Y) + 6980 |h'|²`. -/
theorem coarseCurlForm_potential_pull_two_sided {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h Y : Link4D Nc → E} {h' Y' : Link4D Nf → E}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hh' : ∀ A : Link4D Nf → E, linkPair h' A = curlPair Y' A) (hpull : IsPull h h') :
    coarseCurlForm Y - (103 / 20 : ℝ) * linkNormSq h ≤ coarseCurlForm Y' ∧
      coarseCurlForm Y' ≤ coarseCurlForm Y + 6980 * linkNormSq h' :=
  ⟨coarseCurlForm_potential_pull_ge hNf hh hh' hpull,
    coarseCurlForm_potential_pull_le hNf hh hh' hpull⟩

/-! ## Section 6. The value of every chain of a current, from below and from both sides -/

/-- The sum `1 + b + … + b^(J-1)`, by the recursion of a chain: `0` at the depth `0` and
    `1 + b * lowGeom b J` at the depth `J + 1`. -/
def lowGeom (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => 1 + b * lowGeom b J

theorem lowGeom_zero (b : ℝ) : lowGeom b 0 = 0 := by
  simp only [lowGeom]

theorem lowGeom_succ (b : ℝ) (J : ℕ) : lowGeom b (J + 1) = 1 + b * lowGeom b J := by
  simp only [lowGeom]

theorem lowGeom_nonneg {b : ℝ} (hb : 0 ≤ b) : ∀ J : ℕ, 0 ≤ lowGeom b J
  | 0 => (lowGeom_zero b).ge
  | J + 1 => by
      rw [lowGeom_succ]
      exact add_nonneg zero_le_one (mul_nonneg hb (lowGeom_nonneg hb J))

/-- For `0 ≤ b < 1`: `lowGeom b J ≤ 1 / (1 - b)` at every depth. -/
theorem lowGeom_le {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) : ∀ J : ℕ, lowGeom b J ≤ 1 / (1 - b)
  | 0 => by
      have h1b : 0 ≤ 1 - b := by linarith
      rw [lowGeom_zero]
      exact div_nonneg zero_le_one h1b
  | J + 1 => by
      have h1b : 0 < 1 - b := by linarith
      have ih := lowGeom_le hb hb1 J
      have hy : (1 - b) * (1 / (1 - b)) = 1 := mul_one_div_cancel h1b.ne'
      have e : 1 + b * (1 / (1 - b)) = 1 / (1 - b) := by
        linear_combination (-1 : ℝ) * hy
      have h2 := mul_le_mul_of_nonneg_left ih hb
      rw [lowGeom_succ]
      linarith

/-- **THE VALUE OF EVERY CHAIN OF THE MAXWELL CURRENT OF A FIELD, FROM BELOW.** For a
    finite-dimensional `E`, under the contraction `b > 0` of the stapled average between every
    lattice and its double, for positive sharpnesses: the value `d` of a chain of the depth
    `J` of a current `h` that pairs with every field as the curls of `Y` pair with its curls
    is at least the curl form of `Y` less `(103/20) * lowGeom b J * |h|²`. -/
theorem potChain_value_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u Y : Link4D Nc → E) (d : ℝ),
      PotChain E aSeq J Nc h u d → (∀ A : Link4D Nc → E, linkPair h A = curlPair Y A) →
        coarseCurlForm Y - (103 / 20 : ℝ) * lowGeom b J * linkNormSq h ≤ d
  | 0, Nc, _, h, u, Y, d, hc, hh => by
      obtain ⟨hY, hd⟩ := (potChain_zero aSeq Nc h u d).mp hc
      have e : coarseCurlForm Y = curlPair u Y := by
        rw [← curlPair_self, ← hh Y, hY]
      have h1 := two_curlPair_le (by norm_num : (0 : ℝ) < 1) u Y
      rw [← e] at h1
      rw [lowGeom_zero, hd]
      linarith
  | J + 1, Nc, _, h, u, Y, d, hc, hh => by
      obtain ⟨h', u', d', hpull, hch, -, hd⟩ := (potChain_succ aSeq J Nc h u d).mp hc
      have hcl : ClosedNull h := closedNull_of_curlPair hh
      have hcl' : ClosedNull h' :=
        closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hcl hpull
      obtain ⟨Y', hY'⟩ := exists_base_potential h' hcl'
      have ih := potChain_value_ge hb hcon ha J (scaleBox4D 1 Nc) h' u' Y' d' hch hY'
      have hone := coarseCurlForm_potential_pull_ge (Nc := Nc) (Nf := scaleBox4D 1 Nc)
        (fun _ ↦ rfl) hh hY' hpull
      have hnorm : linkNormSq h' ≤ b * linkNormSq h :=
        linkNormSq_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb (hcon Nc)
          hcl hpull
      have hG : 0 ≤ lowGeom b J := lowGeom_nonneg hb.le J
      have hN : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hapos : 0 ≤ linkNormSq h / aSeq J := div_nonneg hN (ha J).le
      have h1 : (103 / 20 : ℝ) * lowGeom b J * linkNormSq h' ≤
          (103 / 20 : ℝ) * lowGeom b J * (b * linkNormSq h) :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) hG)
      have e : (103 / 20 : ℝ) * lowGeom b (J + 1) * linkNormSq h =
          (103 / 20 : ℝ) * linkNormSq h + (103 / 20 : ℝ) * lowGeom b J * (b * linkNormSq h) := by
        rw [lowGeom_succ]
        ring
      rw [hd, e]
      linarith [ih, hone, h1, hapos]

/-- The value of a potential of a current under a form is the same for every potential. -/
theorem isPotential_value_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {q : (Link4D N → E) → ℝ} {h u u0 : Link4D N → E}
    {d d0 : ℝ} (hp : IsPotential q h u d) (hp0 : IsPotential q h u0 d0) : d = d0 := by
  have h1 := hp.1 u0
  have h2 := hp0.1 u
  rw [hp0.2.1, hp0.2.2] at h1
  rw [hp.2.1, hp.2.2] at h2
  linarith

/-- **THE VALUE OF THE POTENTIAL OF A CURRENT UNDER THE FORM OF `J` BLOCK STEPS IS THE CURL FORM
    OF ITS POTENTIAL UNDER THE CURL FORM, WITHIN A MULTIPLE OF ITS SQUARED NORM.** For a
    finite-dimensional `E`, under the contraction `b > 0` of the stapled average between every
    lattice and its double, for positive sharpnesses, a current `h` that pairs with every
    field as the curls of `Y` pair with its curls, and a potential `u` of `h` under the form
    of `J` block steps with the value `d` (`2 ⟨h, Z⟩ - Q_J (Z) ≤ d` at every field `Z`,
    `Q_J (u) = d`, `⟨h, u⟩ = d`):

        curl (Y) - (103/20) lowGeom b J |h|² ≤ d
          ≤ curl (Y) + (6980 pullGeom b J + compBound b aSeq J) |h|². -/
theorem isPotential_iterBlockSchurForm4D_two_sided {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y u : Link4D Nc → E} {d : ℝ}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hp : IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d) :
    coarseCurlForm Y - (103 / 20 : ℝ) * lowGeom b J * linkNormSq h ≤ d ∧
      d ≤ coarseCurlForm Y + (6980 * pullGeom b J + compBound b aSeq J) * linkNormSq h := by
  have hcl : ClosedNull h := closedNull_of_curlPair hh
  obtain ⟨u0, d0, hc, hp0⟩ := exists_isPotential_iterBlockSchurForm4D ha J Nc h hcl
  have e : d = d0 := isPotential_value_unique hp hp0
  rw [e]
  exact ⟨potChain_value_ge hb hcon ha J Nc h u0 Y d0 hc hh,
    potChain_value_le hb hcon ha J Nc h u0 Y d0 hc hh⟩

/-- The same with constants free of the depth: for `b < 1` and sharpnesses at least
    `amin > 0`,
    `curl (Y) - (103/20) / (1 - b) |h|² ≤ d ≤ curl (Y) + (6980 b / (1 - b) + 1 / (amin (1 - b)))
    |h|²` at every depth. -/
theorem isPotential_iterBlockSchurForm4D_two_sided_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h Y u : Link4D Nc → E} {d : ℝ}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hp : IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d) :
    coarseCurlForm Y - (103 / 20 : ℝ) * (1 / (1 - b)) * linkNormSq h ≤ d ∧
      d ≤ coarseCurlForm Y + (6980 * (b / (1 - b)) + 1 / (amin * (1 - b))) * linkNormSq h := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  obtain ⟨h1, h2⟩ := isPotential_iterBlockSchurForm4D_two_sided hb hcon ha0 J Nc hh hp
  have hN : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL := lowGeom_le hb.le hb1 J
  have hG := pullGeom_le hb.le hb1 J
  have hB := compBound_le hb.le hb1 hamin ha J
  have hK1 : (103 / 20 : ℝ) * lowGeom b J ≤ (103 / 20 : ℝ) * (1 / (1 - b)) := by linarith
  have hK2 : 6980 * pullGeom b J + compBound b aSeq J ≤
      6980 * (b / (1 - b)) + 1 / (amin * (1 - b)) := by linarith
  have h3 := mul_le_mul_of_nonneg_right hK1 hN
  have h4 := mul_le_mul_of_nonneg_right hK2 hN
  exact ⟨by linarith, by linarith⟩

/-- The constant of the lower side at the contraction `17/36`. -/
theorem lowConst_at_seventeen : (103 / 20 : ℝ) * (1 / (1 - 17 / 36)) = 927 / 95 := by
  norm_num

/-- **THE SAME FOR REAL FIELDS, WITH NO HYPOTHESIS ON THE READING.** With sharpnesses at least
    `amin > 0`, a real current `h` that pairs with every field as the curls of `Y` pair with
    its curls, and a potential `u` of `h` under the form of `J` block steps with the value `d`,
    at every depth:

        curl (Y) - (927/95) |h|² ≤ d ≤ curl (Y) + (118660/19 + 36 / (19 amin)) |h|². -/
theorem isPotential_real_two_sided {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y u : Link4D Nc → ℝ} {d : ℝ} (hh : ∀ A : Link4D Nc → ℝ, linkPair h A = curlPair Y A)
    (hp : IsPotential (iterBlockSchurForm4D ℝ aSeq J Nc) h u d) :
    coarseCurlForm Y - (927 / 95 : ℝ) * linkNormSq h ≤ d ∧
      d ≤ coarseCurlForm Y + (118660 / 19 + 36 / (19 * amin)) * linkNormSq h := by
  have h1 := isPotential_iterBlockSchurForm4D_two_sided_of_le (E := ℝ) (b := 17 / 36)
    (by norm_num) (by norm_num) (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) hamin ha J Nc hh
    hp
  rw [const_at_seventeen amin hamin, lowConst_at_seventeen] at h1
  exact h1

/-- **THE SAME FOR FIELDS WITH VALUES IN A EUCLIDEAN SPACE.** -/
theorem isPotential_euclidean_two_sided {ι : Type*} [Fintype ι] {aSeq : ℕ → ℝ} {amin : ℝ}
    (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {h Y u : Link4D Nc → EuclideanSpace ℝ ι} {d : ℝ}
    (hh : ∀ A : Link4D Nc → EuclideanSpace ℝ ι, linkPair h A = curlPair Y A)
    (hp : IsPotential (iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc) h u d) :
    coarseCurlForm Y - (927 / 95 : ℝ) * linkNormSq h ≤ d ∧
      d ≤ coarseCurlForm Y + (118660 / 19 + 36 / (19 * amin)) * linkNormSq h := by
  have h1 := isPotential_iterBlockSchurForm4D_two_sided_of_le (E := EuclideanSpace ℝ ι)
    (b := 17 / 36) (by norm_num) (by norm_num)
    (fun M _ ↦ stapContracts_euclidean (stapContracts_real (fun _ ↦ rfl))) hamin ha J Nc hh hp
  rw [const_at_seventeen amin hamin, lowConst_at_seventeen] at h1
  exact h1

/-- **A POTENTIAL WITH THAT VALUE EXISTS**, for real fields: for a real field `Y` with its
    Maxwell current `h` there are a field `u` and a number `d` with `2 ⟨h, Z⟩ - Q_J (Z) ≤ d`
    at every field `Z`, `Q_J (u) = d`, `⟨h, u⟩ = d`, and
    `curl (Y) - (927/95) |h|² ≤ d ≤ curl (Y) + (118660/19 + 36 / (19 amin)) |h|²`. -/
theorem exists_isPotential_real_two_sided {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y : Link4D Nc → ℝ} (hh : ∀ A : Link4D Nc → ℝ, linkPair h A = curlPair Y A) :
    ∃ (u : Link4D Nc → ℝ) (d : ℝ), IsPotential (iterBlockSchurForm4D ℝ aSeq J Nc) h u d ∧
      coarseCurlForm Y - (927 / 95 : ℝ) * linkNormSq h ≤ d ∧
        d ≤ coarseCurlForm Y + (118660 / 19 + 36 / (19 * amin)) * linkNormSq h := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  obtain ⟨u, d, -, hp⟩ :=
    exists_isPotential_iterBlockSchurForm4D ha0 J Nc h (closedNull_of_curlPair hh)
  exact ⟨u, d, hp, isPotential_real_two_sided hamin ha J Nc hh hp⟩

end

end Aperanton.ValueOfTheChainOfACurrentIsTheCurlFormOfItsPotentialWithinItsSquaredNorm4D
