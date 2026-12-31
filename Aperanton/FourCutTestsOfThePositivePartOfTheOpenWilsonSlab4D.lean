/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Mathlib
import Aperanton.ASingleOpenWilsonSlabForTheMixedMeanAndTheSignedConditionalVariance4D
import Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
import Aperanton.TheCubicUpperBoundOnColdCouplingsAndTheWilsonActionJump4D

/-!
# Four-cut tests of the positive part of the open Wilson slab

The same continuous measurement, squared, is made on the four slices spaced N
apart. Let F(t) be the mean of their product, a the defect at side 2N, and Φ
the integral of W max(1+B/r,0) from the open slab of root 2791.

For even N, at every positive t and every positive r, we prove

  t² ((a'' + (a')²/2) F - F'') ≤ 4 exp(3a/4) r Φ,
  t² (a - F)'' ≤ 8 exp(3a/4) r Φ.

The bounds are simultaneous in the endpoint field. The three reflection planes
give three squares before the projection onto a pair of slices. The proof
averages both orientations of the conditional second moment. It takes the
positive part only after this average.

Three measurements give one coupling at which the second divided difference
bounds Φ from below, for every endpoint field and every depth. In particular,
a rise of 3/4 within 4η in the tested interval, with another 8η available,
forces a² log²(a) ≤ 768 η² exp(3a/4) Φ somewhere on that interval.
The last sections prove the first-crossing interval under an upper bound,
the integrated multiaffine gradient inequality, and the parity and spectral
estimates for the diagonal comparison. The gluing of the two period lattices
and the application of those estimates to winding and spatial plaquette
observables are given in ThePositivePartInTheOpenWilsonSlabTest4D.md.
-/

namespace Aperanton.WilsonOpenProbes

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (rows_total)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (cuts integral_cuts circle circle_pos closed_square)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.WilsonCutVariance Aperanton.WilsonCutRows
open Aperanton.WilsonMixedCuts Aperanton.WilsonArcBalance
open private cut_form from
  Aperanton.CancellationOfSingleEndpointEnergiesInTheSignedWilsonTail4D
open Aperanton.WilsonSlabLog
open private density_mean density_ct field_ct mid_ct kernel_pos coupled_ct angular_ct from
  Aperanton.TheLogarithmOfTheWilsonSlabAndTheJointSignedResponseAtTwoCuts4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open private periods from
  Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D
open private read from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

open Aperanton.WilsonOpenTest
open private second_ct from
  Aperanton.ASingleOpenWilsonSlabForTheMixedMeanAndTheSignedConditionalVariance4D
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.SiteReflectionSchwarz4D (not_isNegHalfLink_of_time)
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)
open Finset
noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "W" => su2GaugeCarrier
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * H)
local notation "P" => cons4 H M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)
local notation "Q" => cons4 L M
local notation "Λ" => (Link4D Q → G)
local notation "R" => su2FundRep
local notation "T" => ZMod L
local notation "𝓕" => C(Λ, ℝ)
local notation "𝓗" => C(Ξ, ℝ)

private def atTime (g : 𝓗) (s : T) : 𝓕 :=
  ⟨fun U ↦ g (sliceAt s U), g.continuous.comp (continuous_sliceAt _)⟩

private def score (t : ℝ) (s : T) : 𝓕 :=
  ⟨fun U ↦ (∑ j ∈ range N, lay G R t L M (s + ↑j) U) - centre N t,
    (continuous_finsetSum _ fun _ _ ↦ continuous_lay G R t _).sub continuous_const⟩

omit [NeZero N] in
private theorem atTime_move (g : 𝓗) (s : T) (j : ℤ) (U : Λ) :
    atTime N g s (shift0Conf j U) = atTime N g (s + ↑j) U := by
  simp only [atTime, ContinuousMap.coe_mk, sliceAt_shift0Conf]

private theorem score_move (t : ℝ) (s : T) (j : ℤ) (U : Λ) :
    score N t s (shift0Conf j U) = score N t (s + ↑j) U := by
  simp only [score, ContinuousMap.coe_mk, lay_shift0Conf, add_right_comm s _ (j : T)]

omit [NeZero N] in
private theorem atTime_rev (g : 𝓗) (s : T) (U : Λ) :
    atTime N g s (reflLinkConfig0 U) = atTime N g (-s) U := by
  simp only [atTime, ContinuousMap.coe_mk, sliceAt_reflLinkConfig0]

private theorem score_rev (t : ℝ) (s : T) (U : Λ) :
    score N t s (reflLinkConfig0 U) = score N t (-s - N) U := by
  have hr (k : T) : lay G R t L M k (reflLinkConfig0 U) =
      lay G R t L M (-1 + -k) U := by
    have he := lay_shift0Conf G R t (k.val : ℤ) (0 : T) (reflLinkConfig0 U)
    rw [zero_add, Int.cast_natCast, ZMod.natCast_zmod_val, shift0Conf_reflLinkConfig0,
      lay_reflLinkConfig0, lay_shift0Conf, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_zmod_val] at he
    exact he.symm
  simp only [score, ContinuousMap.coe_mk]
  refine congrArg (· - centre N t) ?_
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [hr, Nat.cast_sub (by omega : j ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  congr 1
  ring

private theorem atTime_support (g : 𝓗) (k : ℕ) (hk : k ≤ H) (U V : Λ)
    (hv : ∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) :
    atTime N g (k : T) U = atTime N g (k : T) V := by
  refine congrArg g (show sliceAt (k : T) U = sliceAt (k : T) V from ?_)
  funext e
  apply hv
  apply not_isNegHalfLink_of_time (show Q 0 = 2 * H from rfl) (NeZero.pos _)
    (m := (k : ℤ)) (by omega) (by omega)
  · rw [Int.cast_natCast]
    rfl
  · intro he
    exact (Fin.succ_ne_zero e.2 he).elim

private theorem score_support (t : ℝ) (k : ℕ) (hk : k ≤ N) (U V : Λ)
    (hv : ∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) :
    score N t (k : T) U = score N t (k : T) V := by
  have hs (e : Link4D Q) (he : slabClosed (k : T) N e) : U e = V e := by
    apply hv
    obtain ⟨j,hj,heq,htl⟩ : ∃ j : ℕ, j ≤ N ∧ linkTime e = (k : T) + ↑j ∧
        (e.2 = 0 → j < N) := by
      rcases he with ⟨_,j,hj,heq⟩|⟨hne,j,hj,heq⟩
      · exact ⟨j,hj.le,heq,fun _ ↦ hj⟩
      · exact ⟨j,by omega,heq,fun h₀ ↦ (hne h₀).elim⟩
    apply not_isNegHalfLink_of_time (show Q 0 = 2 * H from rfl) (NeZero.pos _)
      (m := ((k+j : ℕ) : ℤ)) (by omega) (by omega)
    · rw [Int.cast_natCast, Nat.cast_add]
      exact heq
    · intro h₀
      have := htl h₀
      omega
  simp only [score, ContinuousMap.coe_mk]
  refine congrArg (· - centre N t) (sum_congr rfl fun j hj ↦ ?_)
  exact lay_congr_of_slabClosed G R t _ N j (mem_range.mp hj) hs

/-- Weight the four equally spaced slices by the same nonnegative test. -/
def mark (g : 𝓗) (s : T) : 𝓕 :=
  (atTime N g s * atTime N g (s + N) * atTime N g (s + 2*N) *
    atTime N g (s + 3*N)) ^ 2

omit [NeZero N] in
private theorem wrap : 4 * (N : T) = 0 := by
  have h := ZMod.natCast_self L
  push_cast at h
  linear_combination h

omit [NeZero N] in
private theorem mark_move (g : 𝓗) (j : ℤ) (U : Λ) :
    mark N g 0 (shift0Conf j U) = mark N g (↑j : T) U := by
  simp only [mark, ContinuousMap.pow_apply, ContinuousMap.mul_apply, atTime_move, zero_add]
  rw [add_comm (N : T), add_comm (2 * (N : T)), add_comm (3 * (N : T))]

omit [NeZero N] in
private theorem mark_step (g : 𝓗) (s : T) : mark N g (s + N) = mark N g s := by
  unfold mark
  rw [show s + N + 3 * N = s by linear_combination wrap N,
    show s + N + 2 * N = s + 3 * N by ring, show s + N + N = s + 2 * N by ring]
  ring

private def test (t : ℝ) (g : 𝓗) : 𝓕 →ₗ[ℝ] ℝ :=
  (read N t L).comp (LinearMap.mul ℝ 𝓕 (mark N g 0))

private theorem test_val (t : ℝ) (g : 𝓗) (X : 𝓕) :
    test N t g X = E t Q (fun U ↦ mark N g 0 U * X U) := rfl

private theorem reflect (t : ℝ) (g : 𝓗) (X F : 𝓕) (j : ℤ)
    (hf : ∀ U V : Λ, (∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) → F U = F V)
    (he : ∀ U : Λ, mark N g (↑j : T) U * X (shift0Conf j U) = F (reflLinkConfig0 U) * F U) :
    0 ≤ test N t g X := by
  rw [test_val, ← ymExpect4D_shift0Conf G χ t Q j]
  simp_rw [mark_move, he]
  exact ymExpect4D_site_reflection_positive G (show Q 0 = 2 * H from rfl)
    (NeZero.pos H) (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R)
    t F.continuous hf

private theorem near (t : ℝ) (g h : 𝓗) :
    0 ≤ test N t g ((score N t (3*N) - atTime N h 0) * (score N t 0 - atTime N h 0)) := by
  let F := atTime N g 0 * atTime N g (N : T) ^ 2 * atTime N g (H : T) *
    (score N t 0 - atTime N h 0)
  apply reflect N t g _ F 0
  · intro U V hv
    have eu (f : 𝓗) := atTime_support N f 0 (by omega) U V hv
    have ex := score_support N t 0 (by omega) U V hv
    have eb := atTime_support N g H le_rfl U V hv
    simp only [Nat.cast_mul, Nat.cast_ofNat] at eb
    simp only [Nat.cast_zero] at eu ex
    simp only [F, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.sub_apply,
      eu, ex, atTime_support N g N (by omega) U V hv, eb]
  · intro U
    simp only [mark, F, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.sub_apply,
      atTime_rev, score_rev, score_move, atTime_move, Int.cast_zero, zero_add, add_zero, neg_zero,
      zero_sub]
    rw [show -(N : T) = 3*N by linear_combination -(wrap N),
      show -(2 * (N : T)) = 2 * N by linear_combination -(wrap N)]
    ring

private theorem middle (t : ℝ) (g : 𝓗) (l : ℕ) (hl : N = 2 * l) (X Y F : 𝓕)
    (hf : ∀ U V : Λ, (∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) → F U = F V)
    (he : ∀ U : Λ, X (shift0Conf (l : ℤ) U) = F U)
    (hr : ∀ U : Λ, Y (shift0Conf (l : ℤ) U) = F (reflLinkConfig0 U)) :
    0 ≤ test N t g (X * Y) := by
  let V := atTime N g (l : T) ^ 2 * atTime N g ((l + N : ℕ) : T) ^ 2 * F
  apply reflect N t g _ V (l : ℤ)
  · intro U W' hv
    simp only [V, ContinuousMap.mul_apply, ContinuousMap.pow_apply, hf U W' hv,
      atTime_support N g l (by omega) U W' hv, atTime_support N g (l+N) (by omega) U W' hv]
  · intro U
    have hn : (N : T) = 2 * l := by
      have hh := congrArg (Nat.cast : ℕ → T) hl
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
    simp only [mark, V, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      atTime_rev, he, hr, Int.cast_natCast, Nat.cast_add]
    rw [show -(l : T) = l + 3 * N by linear_combination -(wrap N) + hn,
      show -((l : T) + N) = l + 2 * N by linear_combination -(wrap N) + hn]
    ring

private theorem opposite_weighted (t : ℝ) (g : 𝓗) (hn : Even N) :
    0 ≤ test N t g (score N t 0 * score N t (2*N)) := by
  obtain ⟨l,hl⟩ := hn
  apply middle N t g l (by omega) _ _ (score N t (l : T))
    (score_support N t l (by omega))
  · intro U
    rw [score_move, Int.cast_natCast, zero_add]
  · intro U
    have h : (N : T) = l + l := by rw [← Nat.cast_add, ← hl]
    rw [score_move, score_rev, Int.cast_natCast]
    rw [show 2 * (N : T) + l = -↑l - N by linear_combination wrap N - h]

private theorem shared (t : ℝ) (g h : 𝓗) (hn : Even N) :
    0 ≤ test N t g (atTime N h 0 * atTime N h (3*N)) := by
  obtain ⟨l,hl⟩ := hn
  apply middle N t g l (by omega) _ _ (atTime N h (l : T))
    (atTime_support N h l (by omega))
  · intro U
    rw [atTime_move, Int.cast_natCast, zero_add]
  · intro U
    have e : (N : T) = l + l := by rw [← Nat.cast_add, ← hl]
    rw [atTime_move, atTime_rev, Int.cast_natCast]
    rw [show 3 * (N : T) + l = -↑l by linear_combination wrap N - e]

private def pairTest (t : ℝ) (g h : 𝓗) (s : T) :=
  let x := score N t (s - N)
  let y := score N t s
  let u := atTime N h (s - N)
  let v := atTime N h s
  test N t g ((x - v) * (y - v) + u * v)

private theorem pair_pos (t : ℝ) (g h : 𝓗) (hn : Even N) (s : T)
    (hs : mark N g s = mark N g 0) : 0 ≤ pairTest N t g h s := by
  have he : 0 ≤ pairTest N t g h 0 := by
    simp only [pairTest, zero_sub, show -(N : T) = 3*N by linear_combination -(wrap N),
      map_add]
    rw [mul_comm (atTime N h (3*N))]
    exact add_nonneg (near N t g h) (shared N t g h hn)
  unfold pairTest at *
  dsimp only at he ⊢
  rw [test_val, ← ymExpect4D_shift0Conf G χ t Q (s.val : ℤ)] at he
  rw [test_val]
  simp only [mark_move, Int.cast_natCast, ZMod.natCast_zmod_val, hs, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.sub_apply, score_move, atTime_move,
    show (0 : T) - N + s = s - N by ring, zero_add] at he
  exact he

private theorem other_pos (t : ℝ) (g : 𝓗) (hn : Even N) :
    0 ≤ test N t g (score N t N * score N t (3*N)) := by
  have he := opposite_weighted N t g hn
  have hs : mark N g (↑N : T) = mark N g 0 := by simpa only [zero_add] using mark_step N g 0
  rw [test_val, ← ymExpect4D_shift0Conf G χ t Q (N : ℤ)] at he
  simp only [mark_move, Int.cast_natCast, hs, ContinuousMap.mul_apply, score_move, zero_add,
    show 2 * (N : T) + ↑N = 3 * ↑N by ring] at he
  exact he

private def interior (t : ℝ) (h : 𝓗) (s : T) : 𝓕 :=
  let x := score N t s
  let a := atTime N h s + atTime N h (s+N)
  x ^ 2 + (x * a + x * a) - a ^ 2

private theorem same (t : ℝ) (g h : 𝓗) (s : T) (hs : mark N g s = mark N g 0) :
    test N t g (interior N t h s) = test N t g (interior N t h 0) := by
  rw [test_val, test_val, ← ymExpect4D_shift0Conf G χ t Q (s.val : ℤ)
    (fun U ↦ mark N g 0 U * interior N t h 0 U)]
  refine congrArg (E t Q) ?_
  funext U
  simp only [mark_move, Int.cast_natCast, ZMod.natCast_zmod_val, hs, interior,
    ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply,
    ContinuousMap.sub_apply, score_move, atTime_move, zero_add, add_comm (↑N : T) s]

set_option maxHeartbeats 1400000 in
-- Normalize the sum of twelve reflected products of continuous functions.
/-- The four arcs are tested before averaging over their boundary slices. -/
theorem four_cuts (t : ℝ) (g h : 𝓗) (hn : Even N) :
    4 * E t Q (fun U ↦ mark N g 0 U *
      (arc N t (centre N t) L 0 U ^ 2 +
        2 * arc N t (centre N t) L 0 U * (h (sliceAt 0 U) + h (sliceAt (N : T) U)) -
        (h (sliceAt 0 U) + h (sliceAt (N : T) U)) ^ 2)) ≤
      E t Q (fun U ↦ mark N g 0 U * (arc N t (centre N t) L 0 U +
        arc N t (centre N t) L 1 U + arc N t (centre N t) L 2 U +
        arc N t (centre N t) L 3 U) ^ 2) := by
  have h1 : mark N g (↑N : T) = mark N g 0 := by simpa only [zero_add] using mark_step N g 0
  have h2 : mark N g (2*N) = mark N g 0 := by
    rw [two_mul (N : T), mark_step, h1]
  have h3 : mark N g (3*N) = mark N g 0 := by
    rw [show 3 * (N : T) = 2*N + N by ring, mark_step, h2]
  let X := score N t
  let J := atTime N h
  let R₀ := fun s ↦ (X (s - N) - J s) * (X s - J s) + J (s - N) * J s
  let I := interior N t h
  let V := R₀ 0 + R₀ N + R₀ (2*N) + R₀ (3*N) + X 0 * X (2*N) + X N * X (3*N)
  have hv : 0 ≤ test N t g V := by
    simp only [V, map_add]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (pair_pos N t g h hn 0 rfl) (pair_pos N t g h hn _ h1))
      (pair_pos N t g h hn _ h2)) (pair_pos N t g h hn _ h3))
      (opposite_weighted N t g hn)) (other_pos N t g hn)
  have eq : (X 0 + X N + X (2*N) + X (3*N)) ^ 2 =
      I 0 + I N + I (2*N) + I (3*N) + (V + V) := by
    dsimp only [V, R₀, I, interior, X, J]
    rw [show (0 : T) - N = 3*N by linear_combination -(wrap N),
      sub_self, show 2 * (N : T) - N = N by ring, show 3 * (N : T) - N = 2*N by ring,
      zero_add, show (N : T) + N = 2*N by ring, show 2 * (N : T) + N = 3*N by ring,
      show 3 * (N : T) + N = 0 by linear_combination wrap N]
    ring
  have hi : 4 * test N t g (I 0) ≤ test N t g ((X 0 + X N + X (2*N) + X (3*N)) ^ 2) := by
    rw [eq]
    simp only [I, map_add, same N t g h _ h1, same N t g h _ h2, same N t g h _ h3]
    linarith only [hv]
  have hi' : (⇑(I 0) : Λ → ℝ) = fun U ↦ (arc N t (centre N t) L 0 U ^ 2 +
        2 * arc N t (centre N t) L 0 U * (h (sliceAt 0 U) + h (sliceAt (N : T) U)) -
        (h (sliceAt 0 U) + h (sliceAt (N : T) U)) ^ 2) := by
    funext U
    simp only [I, interior, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.pow_apply, ContinuousMap.mul_apply, atTime, score, ContinuousMap.coe_mk,
      arc, zero_mul, Nat.cast_zero, zero_add]
    ring
  rw [test_val, test_val] at hi
  simp only [hi', ContinuousMap.pow_apply, ContinuousMap.add_apply, X, score, ContinuousMap.coe_mk]
    at hi
  simp only [arc, Nat.cast_mul, Nat.cast_ofNat, zero_mul, one_mul, Nat.cast_zero] at hi ⊢
  exact hi

open private separate arc_ct arc_loc_at proj_ct local_at_cuts short_energy localTerm
    raw edge from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open private contact_value from
  Aperanton.TheLogarithmOfTheWilsonSlabAndTheJointSignedResponseAtTwoCuts4D
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
  (pullConfig slabTwoSliceFn_pullConfig)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D (contrast_integral)

set_option maxHeartbeats 750000 in
-- Compare the short second moment with the mean in both arc orientations.
theorem center_eq (t : ℝ) :
    4 * E t P (second N t) = t ^ 2 *
      (2 * Klitys.actionVariance χ t P + slope N t ^ 2 / 2) := by
  have hf := short_energy N t
  rw [local_at_cuts N t _ H le_rfl] at hf
  have hw : (fun U ↦ (proj N t (centre N t) H 0 U - proj N t (centre N t) H 1 U) ^ 2) =
      gap N t := by
    funext U
    rw [gap, reading_form, reading_form, back]
    simp only [proj, leftCut, turn, sliceAt_shift0Conf, zero_add, Int.cast_natCast, zero_mul,
      Nat.cast_zero, one_mul, show 1 + 1 = (2 : ℕ) by rfl, ZMod.natCast_self]
  rw [hw] at hf
  change _ = 2 * E t P (response N t) - E t P (gap N t) at hf
  have hr : Continuous (response N t) := by
    rw [show response N t = _ from funext (contact_value N t)]
    exact (fluctuation_cont N t).add (continuous_const.mul ((reading_ct N t).pow 2))
  let b : C(Ω, ℝ) := ⟨response N t, hr⟩
  let c : C(Ω, ℝ) := ⟨fun U ↦ response N t (turn N U),hr.comp (turn_cont N)⟩
  let d : C(Ω, ℝ) := ⟨second N t, second_ct N t⟩
  let a : C(Ω, ℝ) := ⟨gap N t,
    ((reading_ct N t).sub ((reading_ct N t).comp (turn_cont N))).pow 2⟩
  have eq : d + d = b + c - a := by
    ext U
    change second N t U + second N t U =
      response N t U + response N t (turn N U) - gap N t U
    rw [contact_value, contact_value]
    unfold second mid gap
    ring
  have hh := congrArg (read N t H) eq
  have hc : read N t H c = read N t H b := turn_mean N t (response N t)
  rw [map_add, map_sub, map_add, hc] at hh
  change _ = 2 * read N t H b - read N t H a at hf
  change 4 * read N t H d = _
  linarith only [hh,hf]

private theorem outer_slices (U V : Λ)
    (hv : ∀ e, ¬ slabInterior (0 : T) N e → U e = V e) :
    sliceAt (0 : T) U = sliceAt (0 : T) V ∧ sliceAt (N : T) U = sliceAt (N : T) V ∧
    sliceAt (2 * (N : T)) U = sliceAt (2 * (N : T)) V ∧
    sliceAt (3 * (N : T)) U = sliceAt (3 * (N : T)) V := by
  have hf (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 3) (k : ℕ) (hk : k ≤ N) :
      sliceAt (((i * N : ℕ) : T) + (k : T)) U = sliceAt (((i * N : ℕ) : T) + (k : T)) V := by
    have ha : (i+1)*N ≤ L := by
      have := Nat.mul_le_mul_right N (show i+1 ≤ 4 by omega)
      omega
    funext e
    apply hv
    have h := separate N L i 0 ha (by omega) (by omega) _
      ((slabClosed_spatial _ _ _ e.1 e.2).mpr ⟨k, by omega, rfl⟩)
    simpa only [zero_mul, Nat.cast_zero] using h
  have h₀ := hf 3 (by decide) le_rfl N le_rfl
  have h₁ := hf 1 le_rfl (by decide) 0 (Nat.zero_le _)
  have h₂ := hf 2 (by decide) (by decide) 0 (Nat.zero_le _)
  have h₃ := hf 3 (by decide) le_rfl 0 (Nat.zero_le _)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, one_mul, add_zero,
    show 3 * (N : T) + N = 0 by linear_combination wrap N] at h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

private def boundary (t : ℝ) (h : 𝓗) : C(Ξ × Ξ, ℝ) :=
  let a : C(Ξ × Ξ, ℝ) := ⟨fun p ↦ h p.1 + h p.2,
    (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)⟩
  let x : C(Ξ × Ξ, ℝ) := ⟨Function.uncurry (face N t (centre N t)),
    continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N
      (arc_ct N t (centre N t) H 0)⟩
  let y : C(Ξ × Ξ, ℝ) := ⟨Function.uncurry (slabTwoSliceFn G χ t (0 : ZMod H) N
      (fun U ↦ arc N t (centre N t) H 0 U ^ 2)),
    continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N
      ((arc_ct N t (centre N t) H 0).pow 2)⟩
  y + (x * a + x * a) - a ^ 2

private def pull (b : C(Ξ × Ξ, ℝ)) : 𝓕 :=
  ⟨fun U ↦ b (sliceAt (0 : T) U, sliceAt (N : T) U),
    b.continuous.comp ((continuous_sliceAt _).prodMk (continuous_sliceAt _))⟩

set_option maxHeartbeats 1300000 in
-- Transport both conditional moments through the two periodic configurations.
private theorem conditional (t : ℝ) (g h : 𝓗) :
    test N t g (interior N t h 0) = test N t g (pull N (boundary N t h)) := by
  let a := atTime N h 0 + atTime N h N
  let x := score N t 0
  let p := mark N g 0
  let z := fun U : Ω ↦ arc N t (centre N t) H 0 U
  have hx : (⇑x : Λ → ℝ) = arc N t (centre N t) L 0 := by
    funext U
    simp only [x, score, ContinuousMap.coe_mk, arc, zero_mul, Nat.cast_zero]
  have hp (U V : Λ) (hv : ∀ e, ¬ slabInterior (0 : T) N e → U e = V e) :
      p U = p V ∧ a U = a V := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := outer_slices N U V hv
    simp only [p, a, mark, atTime, ContinuousMap.add_apply, ContinuousMap.pow_apply,
      ContinuousMap.mul_apply, ContinuousMap.coe_mk, zero_add, h₀, h₁, h₂, h₃, and_self]
  have hn := NeZero.pos N
  have hf (U V : Λ) (hv : ∀ e, slabClosed (0 : T) N e → U e = V e) : x U = x V := by
    have hr := arc_loc_at N t (centre N t) L 0 U V
    simp only [zero_mul, Nat.cast_zero] at hr
    exact (congrFun hx U).trans ((hr hv).trans (congrFun hx V).symm)
  have hc := continuous_charPlaq G R
  let w := fun U : Λ ↦ pullConfig (0 : ZMod H) (0 : T) U
  have hw : (⇑x : Λ → ℝ) = fun U ↦ z (w U) := by
    rw [hx]
    funext U
    have ht := arc_pull N t (centre N t) L 0 U
    rw [zero_mul, Nat.cast_zero] at ht
    exact ht.symm
  have hs := ymExpect4D_mul_slab_eq G hc t (0 : T) hn (by omega)
    p.continuous (x.continuous.pow 2) (fun U V hv ↦ (hp U V hv).1)
    (fun U V hv ↦ congrArg (· ^ 2) (hf U V hv))
  have hh := ymExpect4D_mul_slab_eq G hc t (0 : T) hn (by omega)
    (p * a).continuous x.continuous (fun U V hv ↦ by
      simp only [ContinuousMap.mul_apply, (hp U V hv).1, (hp U V hv).2]) hf
  let b : C(Ξ × Ξ, ℝ) := ⟨Function.uncurry (face N t (centre N t)),
    continuous_slabTwoSliceFn G hc t _ _ (arc_ct N t (centre N t) H 0)⟩
  let c : C(Ξ × Ξ, ℝ) := ⟨Function.uncurry (slabTwoSliceFn G χ t (0 : ZMod H) N
      (fun U ↦ z U ^ 2)), continuous_slabTwoSliceFn G hc t _ _
        ((arc_ct N t (centre N t) H 0).pow 2)⟩
  have hb : slabTwoSliceFn G χ t (0 : T) N x = fun y u ↦ b (y,u) := by
    rw [hw]
    funext y u
    exact slabTwoSliceFn_pullConfig G χ t _ _ hn (by omega) (by omega)
      (arc_local N t (centre N t)) y u
  have hd : slabTwoSliceFn G χ t (0 : T) N (fun U ↦ x U ^ 2) = fun y u ↦ c (y,u) := by
    rw [hw]
    funext y u
    exact slabTwoSliceFn_pullConfig G χ t _ _ hn (by omega) (by omega)
      (F := fun U ↦ z U ^ 2) (fun U V hv ↦ congrArg (· ^ 2)
        (arc_local N t (centre N t) U V hv)) y u
  have hd' : slabTwoSliceFn G χ t (0 : T) N (⇑x ^ 2) = fun y u ↦ c (y,u) := hd
  rw [hd', zero_add] at hs
  rw [hb, zero_add] at hh
  change read N t L (p * x ^ 2) = read N t L (p * pull N c) at hs
  change read N t L (p * a * x) = read N t L (p * a * pull N b) at hh
  have e : p * interior N t h 0 = p * x ^ 2 + (p * a * x + p * a * x) - p * a ^ 2 := by
    simp only [a, interior, x, zero_add]
    ring
  have e' : p * pull N (boundary N t h) =
      p * pull N c + (p * a * pull N b + p * a * pull N b) - p * a ^ 2 := by
    ext U
    change p U * (pull N c U + (pull N b U * a U + pull N b U * a U) - a U ^ 2) =
      p U * pull N c U + (p U * a U * pull N b U + p U * a U * pull N b U) - p U * a U ^ 2
    ring
  change read N t L (p * interior N t h 0) = read N t L (p * pull N (boundary N t h))
  rw [e, e']
  simp only [map_sub, map_add, hs, hh]

/-- The normalized test, with the positive part outside the sum. -/
def openPositive (t : ℝ) (h : Ξ → ℝ) (r : ℝ) :=
  E t P (fun U ↦ bridge N t U * max (1 + deficit N t h U / r) 0)

theorem paid (t : ℝ) {h : Ξ → ℝ} (hh : Continuous h) {r : ℝ} (hr : 0 < r) :
    openMean N t h r = r * (openPositive N t h r - 1) := by
  let b : C(Ω, ℝ) := ⟨bridge N t, bridge_ct N t⟩
  let z : C(Ω, ℝ) := ⟨deficit N t h, deficit_ct N t hh⟩
  let u : C(Ω, ℝ) := ⟨fun U ↦ max (1 + z U / r) 0,
    (continuous_const.add (z.continuous.div_const r)).max continuous_const⟩
  have he : (fun U ↦ bridge N t U * max (deficit N t h U) (-r)) =
      (⇑(r • (b * u - b)) : Ω → ℝ) := by
    funext U
    change b U * max (z U) (-r) = r * (b U * max (1 + z U / r) 0 - b U)
    rcases le_total (-r) (z U) with h|h
    · rw [max_eq_left h, max_eq_left (show 0 ≤ 1 + z U / r by
        linarith only [(le_div_iff₀ hr).2 (show -1 * r ≤ z U by linarith only [h])])]
      field_simp
      ring
    · rw [max_eq_right h, max_eq_right (show 1 + z U / r ≤ 0 by
        linarith only [(div_le_iff₀ hr).2 (show z U ≤ -1 * r by linarith only [h])])]
      ring
  rw [openMean, he]
  change read N t H (r • (b * u - b)) - r * (1 - read N t H b) =
    r * (read N t H (b * u) - 1)
  rw [map_smul, map_sub, smul_eq_mul]
  ring

theorem positive_cost {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    {h : Ξ → ℝ} (hh : Continuous h) {r : ℝ} (hr : 0 < r) :
    E t P (fun U ↦ density N t U * max (deficit N t h U) 0) ≤
      Real.exp (3*a/4) * (r * openPositive N t h r) := by
  let b : C(Ω, ℝ) := ⟨bridge N t, bridge_ct N t⟩
  let z : C(Ω, ℝ) := ⟨deficit N t h, deficit_ct N t hh⟩
  let u : C(Ω, ℝ) := ⟨fun U ↦ max (1 + z U / r) 0,
    (continuous_const.add (z.continuous.div_const r)).max continuous_const⟩
  have hf := (density_ct N t).mul (z.continuous.max (continuous_const (y := (0 : ℝ))))
  let c := Real.exp (3*a/4)
  have hv : E t P (fun U ↦ density N t U * max (z U) 0) ≤
      read N t H (c • r • (b * u)) := by
    apply ymExpect4D_mono G (continuous_charPlaq G R) t P hf (c • r • (b * u)).continuous
    intro U
    have hd : density N t U ≤ c * b U := bridge_dominates N ht.le he U
    have hu : max (z U) 0 ≤ r * u U := by
      apply max_le
      · rw [mul_comm r (u U), ← div_le_iff₀ hr]
        exact (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)
      · exact mul_nonneg hr.le (le_max_right _ _)
    change density N t U * max (z U) 0 ≤ c * (r * (b U * u U))
    exact (mul_le_mul hd hu (le_max_right _ _) ((density_pos N t U).le.trans hd)).trans_eq
      (by ring)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv
  exact hv

theorem raw_upper (hn : 2 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (hu : a ≤ 1 / 80) {h : Ξ → ℝ} (hh : Continuous h)
    {c : ℝ} (hc : 0 ≤ c)
    (hyp : openPositive N t h (depth t a) ≤ 1 + c * a) :
    factor a * weightedShift N t ≤ 4 + 8*c := by
  have hf := WilsonSmallSlope.factor_pos ha (by linarith)
  have hr : 0 < depth t a := div_pos (by positivity) (mul_pos ha hf)
  have hx := weighted_open N hn ht he ha hu hh
  rw [paid N t hh hr] at hx
  have he' : Real.exp (3*a/4) ≤ 2 := by
    have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(3*a/4)))
      (Real.exp_pos (3*a/4)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hs
    nlinarith only [hs, mul_nonneg (Real.exp_pos (3*a/4)).le
      (show 0 ≤ 1/2-3*a/4 by linarith only [hu])]
  calc
    _ ≤ factor a * (weightedShift N t + slope N t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hf.le
    _ ≤ _ := hx
    _ ≤ 4 + 4 * (factor a / t ^ 2) * Real.exp (3*a/4) * (depth t a * (c*a)) := by
      gcongr
      linarith only [hyp]
    _ = 4 + 4 * Real.exp (3*a/4) * c := by
      unfold depth
      field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he' hc]

private def swapPair (b : C(Ξ × Ξ, ℝ)) : C(Ξ × Ξ, ℝ) :=
  ⟨fun p ↦ b p.swap, b.continuous.comp continuous_swap⟩

private theorem equal_test (t : ℝ) (g : 𝓗) (b : C(Ξ × Ξ, ℝ)) :
    test N t g (pull N b) = test N t g (pull N (swapPair N b)) := by
  rw [test_val, test_val, ← ymExpect4D_reflLinkConfig0 G (charPlaq_conj G R)
    (charPlaq_inv G R) t Q (fun U ↦ mark N g 0 U * pull N b U)]
  rw [← ymExpect4D_shift0Conf G χ t Q (N : ℤ)
    (fun U ↦ mark N g 0 (reflLinkConfig0 U) * pull N b (reflLinkConfig0 U))]
  refine congrArg (E t Q) ?_
  funext U
  simp only [mark, ContinuousMap.pow_apply, ContinuousMap.mul_apply, atTime_rev, atTime_move,
    pull, swapPair, ContinuousMap.coe_mk, sliceAt_reflLinkConfig0, sliceAt_shift0Conf,
    Int.cast_natCast, zero_add, neg_zero, neg_add_cancel, Prod.swap_prod_mk]
  rw [show -(2 * (N : T)) + N = 3*N by linear_combination -(wrap N),
    show -(3 * (N : T)) + N = 2*N by linear_combination -(wrap N)]
  ring

private def onShort (b : C(Ξ × Ξ, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U ↦ b (cuts M (N-1) H U),
    b.continuous.comp ((continuous_sliceAt _).prodMk (continuous_sliceAt _))⟩

private theorem transfer (t : ℝ) (b : C(Ξ × Ξ, ℝ)) :
    E t Q (pull N b) = E t P (fun U ↦ density N t U * onShort N b U) := by
  have hf := contrast_integral W t M (N-1) H (periods N).1 b.continuous
  have hn := NeZero.pos N
  have he : (fun U : Λ ↦ b (cuts M (N-1) L U)) = ⇑(pull N b) := by
    funext U
    simp only [pull, ContinuousMap.coe_mk, cuts, show N-1+1 = N by omega]
  rw [he] at hf
  let e : C(Ω, ℝ) := ⟨density N t, density_ct N t⟩
  have hd : (fun U ↦ delta N t U * onShort N b U) = ⇑(e * onShort N b - onShort N b) := by
    funext U
    change delta N t U * onShort N b U = (1 + delta N t U) * onShort N b U - onShort N b U
    ring
  change E t P (fun U ↦ delta N t U * onShort N b U) =
    E t Q (pull N b) - read N t H (onShort N b) at hf
  rw [hd] at hf
  change read N t H (e * onShort N b - onShort N b) = _ at hf
  rw [map_sub] at hf
  exact (sub_left_inj.mp hf).symm

private theorem pair_le (t : ℝ) (h : 𝓗) (U : Ω) :
    let b := boundary N t h
    E t P (second N t) - (onShort N b U + onShort N (swapPair N b) U) / 2 ≤
      deficit N t h U := by
  have f (V : Ω) : onShort N (boundary N t h) V =
      fluctuation N t V + reading N t V ^ 2 + 2 * reading N t V * ends N h V -
        ends N h V ^ 2 := by
    let s := fun U ↦ arc N t (centre N t) H 0 U ^ 2
    let y := slabTwoSliceFn G χ t (0 : ZMod H) N s
    let p := cuts M (N-1) H V
    let u := h p.1 + h p.2
    change y p.1 p.2 + (reading N t V * u + reading N t V * u) - u ^ 2 =
      y p.1 p.2 - reading N t V ^ 2 + reading N t V ^ 2 +
        2 * reading N t V * ends N h V - ends N h V ^ 2
    have hu : u = ends N h V := by simp only [u, p, cut_form, ends]
    rw [hu]
    ring
  have h₀ : onShort N (swapPair N (boundary N t h)) U =
      onShort N (boundary N t h) (turn N U) := by
    simp only [onShort, swapPair, ContinuousMap.coe_mk, cut_form, back, Prod.swap_prod_mk]
  dsimp only
  rw [h₀, f, f]
  unfold deficit variance mid ends
  rw [back]
  linarith only [sq_nonneg (reading N t U - reading N t (turn N U))]

set_option maxHeartbeats 750000 in
-- Normalize products of the mark and the two continuous boundary functions.
private theorem measured (t : ℝ) (g h : 𝓗) (hg : ∀ x, |g x| ≤ 1) :
    E t P (second N t) * E t Q (mark N g 0) - test N t g (interior N t h 0) ≤
      E t P (fun U ↦ density N t U * max (deficit N t h U) 0) := by
  let b := boundary N t h
  let c := E t P (second N t)
  let f : C(Ξ × Ξ, ℝ) :=
    ⟨fun x ↦ max (c - (b x + swapPair N b x) / 2) 0,
      (continuous_const.sub ((b.continuous.add (swapPair N b).continuous).div_const 2)).max
        continuous_const⟩
  have hu : E t Q (pull N f) ≤ E t P (fun U ↦ density N t U * max (deficit N t h U) 0) := by
    rw [transfer]
    apply ymExpect4D_mono G (continuous_charPlaq G R) t P
      ((density_ct N t).mul (onShort N f).continuous)
      ((density_ct N t).mul ((deficit_ct N t h.continuous).max continuous_const))
    intro U
    exact mul_le_mul_of_nonneg_left (max_le_max (pair_le N t h U) le_rfl)
      (density_pos N t U).le
  have hm (U : Λ) : mark N g 0 U ∈ Set.Icc (0 : ℝ) 1 := by
    have ha (s : T) : |atTime N g s U| ≤ 1 := hg _
    simp only [mark, ContinuousMap.pow_apply, ContinuousMap.mul_apply]
    refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr ?_⟩
    simp only [abs_mul]
    have join {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hw : v ≤ 1) : u * v ≤ 1 :=
      (mul_le_of_le_one_left hv hu).trans hw
    exact join (join (join (ha _) (abs_nonneg _) (ha _)) (abs_nonneg _) (ha _))
      (abs_nonneg _) (ha _)
  let a := mark N g 0
  let y := pull N b
  let z := pull N (swapPair N b)
  have hv : read N t L (c • a - (1/2 : ℝ) • (a*y+a*z)) ≤ read N t L (pull N f) := by
    apply ymExpect4D_mono G (continuous_charPlaq G R) t Q
      (c • a - (1/2 : ℝ) • (a*y+a*z)).continuous (pull N f).continuous
    intro U
    change c * a U - (1/2 : ℝ) * (a U*y U+a U*z U) ≤ max (c - (y U + z U)/2) 0
    rw [show c * a U - (1/2 : ℝ) * (a U*y U+a U*z U) =
      a U * (c - (y U + z U)/2) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hm U).1).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hm U).2)
  have he : read N t L (a*y) = read N t L (a*z) := equal_test N t g b
  simp only [map_smul, map_sub, map_add, smul_eq_mul, ← he] at hv
  rw [conditional]
  apply le_trans _ hu
  change c * read N t L a - read N t L (a*y) ≤ read N t L (pull N f)
  linarith only [hv]

open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (signed_variance)
open private centre_total from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

def readingMean (g : 𝓗) (t : ℝ) := E t Q (mark N g 0)

theorem dial (g : 𝓗) (t : ℝ) :
    HasDerivAt (deriv (readingMean N g)) (wCum3 χ t Q (mark N g 0) (plaqSum χ) (plaqSum χ)) t := by
  have hs := continuous_charPlaq G R
  have he : deriv (readingMean N g) = fun u ↦ wCov χ u Q (mark N g 0) (plaqSum χ) :=
    funext fun u ↦ (hasDerivAt_ymExpect4D hs u Q (mark N g 0).continuous).deriv
  rw [he]
  exact hasDerivAt_wCov hs t Q (mark N g 0).continuous (continuous_plaqSum hs)

private theorem sum_center (t : ℝ) (U : Λ) :
    arc N t (centre N t) L 0 U + arc N t (centre N t) L 1 U +
      arc N t (centre N t) L 2 U + arc N t (centre N t) L 3 U =
      t * (plaqSum χ U - E t Q (plaqSum χ)) := by
  let f := fun j : ℕ ↦ lay G R t L M (j : T) U
  have hblocks (m : ℕ) : ∑ i ∈ range m, arc N t (centre N t) L i U =
      (∑ j ∈ range (m*N), f j) - m * centre N t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.succ_mul m N, sum_range_add, Nat.cast_succ]
      simp only [f, arc, Nat.cast_add]
      ring
  have hw := hblocks 4
  rw [show 4 * N = L by omega] at hw
  have he := sum_zmod_eq_sum_range L (fun i ↦ lay G R t L M i U)
  rw [sum_lay G R t U, sum_plaqW G R t U] at he
  unfold f at hw
  rw [← he] at hw
  simp only [sum_range_succ, sum_range_zero, zero_add] at hw
  have hc := centre_total N t
  push_cast at hw
  linarith only [hc, hw]

set_option maxHeartbeats 750000 in
-- Expand the centered square into Wilson moments.
private theorem second_dial (t : ℝ) (g : 𝓗) :
    E t Q (fun U ↦ mark N g 0 U * (arc N t (centre N t) L 0 U +
        arc N t (centre N t) L 1 U + arc N t (centre N t) L 2 U +
        arc N t (centre N t) L 3 U) ^ 2) =
    t^2 * (deriv (deriv (readingMean N g)) t +
      Klitys.actionVariance χ t Q * readingMean N g t) := by
  simp_rw [sum_center]
  rw [(dial N g t).deriv]
  let b := mark N g 0
  let x : 𝓕 := ⟨plaqSum χ, continuous_plaqSum (continuous_charPlaq G R)⟩
  let m := read N t L x
  let y : 𝓕 := (t^2) • (b*x*x - (2*m) • (b*x) + (m^2) • b)
  have h : (fun U ↦ mark N g 0 U * (t * (plaqSum χ U - E t Q (plaqSum χ))) ^ 2) = ⇑y := by
    funext U
    change b U * (t * (x U - m)) ^ 2 =
      t^2 * (b U * x U * x U - 2*m*(b U * x U) + m^2 * b U)
    ring
  rw [h]
  change read N t L y = t^2 * (read N t L (b*x*x) - read N t L (b*x) * m -
    read N t L (b*x) * m - read N t L (x*x) * read N t L b + 2 * read N t L b * m * m +
    (read N t L (x^2) - m^2) * read N t L b)
  simp only [y, map_smul, map_add, map_sub, smul_eq_mul, sq x]
  ring

set_option maxHeartbeats 750000 in
-- Combine the four-arc and conditional moment identities in the two volumes.
/-- A lower bound on the positive-part integral for every endpoint field.
The observable g is fixed in both coupling derivatives. -/
theorem positive_lower (hn : Even N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (g h : 𝓗) (hg : ∀ x, |g x| ≤ 1) {r : ℝ} (hr : 0 < r) :
    t^2 * ((weightedShift N t + slope N t ^ 2 / 2) * readingMean N g t -
      deriv (deriv (readingMean N g)) t) ≤
      4 * Real.exp (3*a/4) * r * openPositive N t h r := by
  have hq : weightedShift N t =
      2 * Klitys.actionVariance χ t P - Klitys.actionVariance χ t Q := by
    rw [signed_variance]
    exact defectCurvature_eq_two_mul_actionVariance_sub G R ht N
  have hs := measured N t g h hg
  have hb := four_cuts N t g h hn
  rw [second_dial] at hb
  have hc := positive_cost N ht he h.continuous hr
  have hx : E t Q (fun U ↦ mark N g 0 U *
      (arc N t (centre N t) L 0 U ^ 2 +
        2 * arc N t (centre N t) L 0 U * (h (sliceAt 0 U) + h (sliceAt (N : T) U)) -
        (h (sliceAt 0 U) + h (sliceAt (N : T) U)) ^ 2)) = test N t g (interior N t h 0) := by
    rw [test_val]
    refine congrArg (E t Q) ?_
    funext U
    simp only [interior, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.pow_apply, ContinuousMap.mul_apply, atTime, score, ContinuousMap.coe_mk,
      arc, zero_mul, Nat.cast_zero, zero_add]
    ring
  rw [hx] at hb
  rw [hq]
  have hd := congrArg (· * readingMean N g t) (center_eq N t)
  change E t P (second N t) * readingMean N g t - _ ≤ _ at hs
  linarith only [hd,hb,hs,hc]

def observed (g : 𝓗) (t : ℝ) := A t H - readingMean N g t

private theorem observed_deriv (g : 𝓗) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (observed N g) (slope N t - deriv (readingMean N g) t) t := by
  have hu : HasDerivAt (fun s ↦ A s H) (slope N t) t :=
    Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos _)
  have hv : DifferentiableAt ℝ (readingMean N g) t :=
    (hasDerivAt_ymExpect4D (continuous_charPlaq G R) t Q (mark N g 0).continuous).differentiableAt
  exact hu.sub hv.hasDerivAt

private theorem mean_bounds (g : 𝓗) (hg : ∀ x, |g x| ≤ 1) (t : ℝ) :
    readingMean N g t ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := continuous_charPlaq G R
  have hm (U : Λ) : mark N g 0 U ∈ Set.Icc (0 : ℝ) 1 := by
    have ha (s : T) : |atTime N g s U| ≤ 1 := hg _
    simp only [mark, ContinuousMap.pow_apply, ContinuousMap.mul_apply]
    refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr ?_⟩
    simp only [abs_mul]
    have join {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hw : v ≤ 1) : u * v ≤ 1 :=
      (mul_le_of_le_one_left hv hu).trans hw
    exact join (join (join (ha _) (abs_nonneg _) (ha _)) (abs_nonneg _) (ha _))
      (abs_nonneg _) (ha _)
  refine ⟨ymExpect4D_nonneg G hc t Q (fun U ↦ (hm U).1), ?_⟩
  exact (ymExpect4D_mono G hc t Q (mark N g 0).continuous continuous_const
    (fun U ↦ (hm U).2)).trans_eq (ymExpect4D_const G hc t Q 1)

set_option maxHeartbeats 750000 in
-- Keep both differentiated tests in a single polynomial inequality.
theorem observed_upper (hn : Even N) {t : ℝ} (ht : 0 < t)
    (g h : 𝓗) (hg : ∀ x, |g x| ≤ 1) {r : ℝ} (hr : 0 < r) :
    t^2 * (weightedShift N t - deriv (deriv (readingMean N g)) t) ≤
      8 * Real.exp (3 * A t H / 4) * r * openPositive N t h r := by
  have hv := positive_lower N hn ht rfl g h hg hr
  have hc := positive_lower N hn ht rfl 1 h (by intro x; simp) hr
  have ho : readingMean N 1 = fun _ ↦ (1 : ℝ) := by
    funext b
    have he : ⇑(mark N 1 0) = fun _ ↦ (1 : ℝ) := by
      funext U
      simp [mark, atTime]
    rw [readingMean, he]
    exact ymExpect4D_const G (continuous_charPlaq G R) b Q 1
  rw [ho, deriv_const', deriv_const', mul_one, sub_zero] at hc
  have h₀ : 0 ≤ openPositive N t h r :=
    ymExpect4D_nonneg G (continuous_charPlaq G R) t P
      (F := fun U ↦ bridge N t U * max (1 + deficit N t h U / r) 0)
      (fun U ↦ mul_nonneg (bridge_pos N t U).le (le_max_right _ _))
  have hd := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (mean_bounds N g hg t).2)
  have hp := mul_nonneg (show 0 ≤ 4 * Real.exp (3 * A t H / 4) * r * openPositive N t h r
    by positivity) (mean_bounds N g hg t).1
  linarith only [hv,hd,hp, mul_nonneg (sq_nonneg t) (sq_nonneg (slope N t))]

open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (derivative)

/-- A single witness coupling from three measurements. It works simultaneously
for all choices of the endpoint field and every positive truncation depth. -/
theorem three_couplings (hn : Even N) (g : 𝓗) (hg : ∀ x, |g x| ≤ 1)
    {u v w : ℝ} (hu : 0 < u) (hv : u < v) (hw : v < w) :
    ∃ t ∈ Set.Ioo u w, ∀ (h : 𝓗) (r : ℝ), 0 < r →
      t^2 * ((observed N g w - observed N g v) / (w - v) -
        (observed N g v - observed N g u) / (v - u)) ≤
      (w-u) * (8 * Real.exp (3 * A t H / 4) * r * openPositive N t h r) := by
  let f := observed N g
  let d := fun t ↦ slope N t - deriv (readingMean N g) t
  let j := fun t ↦ weightedShift N t - deriv (deriv (readingMean N g)) t
  have h₁ (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := observed_deriv N g ht
  have h₂ (t : ℝ) : HasDerivAt d (j t) t :=
    (derivative N t).sub (dial N g t).differentiableAt.hasDerivAt
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f d hv
    (fun t h ↦ (h₁ t (hu.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun t h ↦ h₁ t (hu.trans h.1))
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f d hw
    (fun t h ↦ (h₁ t ((hu.trans hv).trans_le h.1)).continuousAt.continuousWithinAt)
    (fun t h ↦ h₁ t ((hu.trans hv).trans h.1))
  have hxy := hx.2.trans hy.1
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope d j hxy
    (fun t _ ↦ (h₂ t).continuousAt.continuousWithinAt) (fun t _ ↦ h₂ t)
  refine ⟨z, ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, ?_⟩
  intro h r hr
  have ht := hu.trans (hx.1.trans hz.1)
  have hb := observed_upper N hn ht g h hg hr
  have h₀ : 0 ≤ openPositive N z h r :=
    ymExpect4D_nonneg G (continuous_charPlaq G R) z P
      (F := fun U ↦ bridge N z U * max (1 + deficit N z h U / r) 0)
      (fun U ↦ mul_nonneg (bridge_pos N z U).le (le_max_right _ _))
  have hz'' : j z * (y-x) = d y - d x := (eq_div_iff (sub_pos.mpr hxy).ne').mp hz'
  rw [hx', hy'] at hz''
  change z^2 * ((f w - f v) / (w - v) - (f v - f u) / (v - u)) ≤ _
  rw [← hz'', ← mul_assoc, mul_comm _ (y-x)]
  exact (mul_le_mul_of_nonneg_left hb (sub_pos.mpr hxy).le).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub hy.2.le hx.1.le) (by positivity))

set_option maxHeartbeats 750000 in
-- Clear the exact depth and the two secant denominators together.
/-- The price of a change by 3/4 in a four-cut measurement.
One coupling works for every endpoint field at the exact depth of root 2791. -/
theorem price (hn : Even N) (g : 𝓗) (hg : ∀ x, |g x| ≤ 1)
    {u v η : ℝ} (hu : 0 < u) (hv : u < v) (hη : 0 < η) (hl : v - u ≤ 4 * η)
    (ha : ∀ t ∈ Set.Icc u (v + 8 * η), 0 < A t H ∧ A t H ≤ 1 / 80)
    (hs : 3 / 4 ≤ readingMean N g v - readingMean N g u) :
    ∃ t ∈ Set.Ioo u (v + 8 * η), ∀ h : 𝓗,
      A t H * factor (A t H) ≤ 768 * η^2 * Real.exp (3 * A t H / 4) *
        openPositive N t h (depth t (A t H)) := by
  let w := v + 8 * η
  have hw : v < w := by unfold w; linarith
  have h₁ : observed N g v - observed N g u ≤ -(7/10) := by
    unfold observed
    linarith only [hs,(ha u ⟨le_rfl,(hv.trans hw).le⟩).1,(ha v ⟨hv.le,hw.le⟩).2]
  have h₂ : -(3/10) ≤ observed N g w - observed N g v := by
    unfold observed
    linarith only [hs,(ha v ⟨hv.le,hw.le⟩).2,(ha w ⟨(hv.trans hw).le,le_rfl⟩).1,
      (mean_bounds N g hg u).1,(mean_bounds N g hg w).2]
  have h₃ : (observed N g v - observed N g u) / (v-u) ≤ -(7/40) / η := by
    rw [div_le_div_iff₀ (sub_pos.mpr hv) hη]
    linarith only [mul_le_mul_of_nonneg_right h₁ hη.le, hl]
  have h₄ : -(3/80) / η ≤ (observed N g w - observed N g v) / (w-v) := by
    rw [div_le_div_iff₀ hη (sub_pos.mpr hw)]
    rw [show w - v = 8 * η by unfold w; ring]
    linarith only [mul_le_mul_of_nonneg_right h₂ hη.le]
  have h₅ : (1/8)/η ≤ (observed N g w - observed N g v)/(w-v) -
      (observed N g v - observed N g u)/(v-u) := by
    refine le_trans ?_ (sub_le_sub h₄ h₃)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by norm_num) hη.le
  obtain ⟨t,ht,hb⟩ := three_couplings N hn g hg hu hv hw
  refine ⟨t,ht,?_⟩
  intro h
  have ht' := hu.trans ht.1
  obtain ⟨hap,hau⟩ := ha t (Set.Ioo_subset_Icc_self ht)
  have hf := WilsonSmallSlope.factor_pos hap (by linarith)
  have hr : 0 < depth t (A t H) := div_pos (by positivity) (mul_pos hap hf)
  have h₀ : 0 ≤ openPositive N t h (depth t (A t H)) :=
    ymExpect4D_nonneg G (continuous_charPlaq G R) t P
      (F := fun U ↦ bridge N t U * max (1 + deficit N t h U / depth t (A t H)) 0)
      (fun U ↦ mul_nonneg (bridge_pos N t U).le (le_max_right _ _))
  have hx : t^2 * ((1/8)/η) ≤
      12 * η * (8 * Real.exp (3 * A t H / 4) * depth t (A t H) *
        openPositive N t h (depth t (A t H))) :=
    (mul_le_mul_of_nonneg_left h₅ (sq_nonneg t)).trans ((hb h _ hr).trans
      (mul_le_mul_of_nonneg_right (show w-u ≤ 12*η by unfold w; linarith only [hl])
        (by positivity)))
  rw [depth] at hx ⊢
  field_simp at hx
  linarith only [hx]

end
end Aperanton.WilsonOpenProbes

/-!
The signed curvature hypothesis forces a fixed interval ending at an actual
first crossing.  No monotonicity of the Wilson defect is assumed.
-/

namespace Aperanton.WilsonOpenProbes.Band

open Filter Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first_eq dyadic_start successor closed_interval starting_sides)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
open Aperanton.WilsonSmallSlope (factor factor_pos later_box)
open private deriv_a positive energy rate changeRate from
  Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D

noncomputable section
set_option autoImplicit false
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
variable (N : ℕ) [NeZero N]
local notation "S" => slope N
local notation "Y" => fun t : ℝ ↦ A t (2 * N)

/-- Start the energy comparison at the last passage through slope one. -/
private theorem upper {C u x : ℝ} (hc : 0 < C) (hu : 0 < u) (hx : u ≤ x)
    (hs : S u < 1) (ha : ∀ t ∈ Icc u x, Y t ≤ 1 / 80)
    (hq : ∀ t ∈ Icc u x, 0 < Y t → factor (Y t) * weightedShift N t ≤ C) :
    S x ≤ 1 + 1280 * C := by
  rcases le_or_gt (S x) 1 with h|h
  · linarith
  have hS := slope_cont N
  have hn : (Icc u x ∩ {z | S z = 1}).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx hS.continuousOn
      (show (1 : ℝ) ∈ Icc (S u) (S x) from ⟨hs.le,h.le⟩)
    exact ⟨z,hz,hz'⟩
  obtain ⟨l,⟨hl,he⟩,hmax⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hS continuous_const)).exists_isGreatest hn
  change S l = 1 at he
  have hlx : l < x := hl.2.lt_of_ne (by rintro rfl; linarith)
  have hsub : Icc l x ⊆ Icc u x := Icc_subset_Icc_left hl.1
  have hp (t : ℝ) (ht : t ∈ Icc l x) : 0 < S t := by
    by_contra! hneg
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht.2 hS.continuousOn
      (show (1 : ℝ) ∈ Icc (S t) (S x) from ⟨by linarith,h.le⟩)
    have htl := hz.1.trans (hmax ⟨⟨(hsub ht).1.trans hz.1,hz.2⟩,hz'⟩)
    rw [htl.antisymm ht.1,he] at hneg
    norm_num at hneg
  have hpos (t : ℝ) (ht : t ∈ Icc l x) := positive N (hu.trans_le (hsub ht).1) (hp t ht)
  have hub (t : ℝ) (ht : t ∈ Icc l x) : Y t < 1 :=
    (ha t (hsub ht)).trans_lt (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Icc l x) :=
    rate N C (hu.trans_le (hsub ht).1) (hpos t ht) (hub t ht)
  obtain ⟨t,ht,hder⟩ := exists_hasDerivAt_eq_slope (energy N C) (changeRate N C) hlx
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  have ht' := Ioo_subset_Icc_self ht
  have hq' : weightedShift N t ≤ C / factor (Y t) := by
    rw [le_div_iff₀ (factor_pos (hpos t ht') (hub t ht')),mul_comm]
    exact hq t (hsub ht') (hpos t ht')
  have hE : energy N C x ≤ energy N C l := by
    have hh : changeRate N C t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos (hp t ht')).le (sub_nonpos.mpr hq')
    rw [hder,div_le_iff₀ (sub_pos.mpr hlx),zero_mul] at hh
    exact sub_nonpos.mp hh
  have h0 := neg_pos.mpr (Real.log_neg (hpos l ⟨le_rfl,hlx.le⟩) (hub l ⟨le_rfl,hlx.le⟩))
  have h1 : 1 / 2 ≤ -Real.log (Y x) := by
    linarith only [Real.log_le_sub_one_of_pos (hpos x ⟨hlx.le,le_rfl⟩),ha x ⟨hx,le_rfl⟩]
  have h2 : 2 * C / (-Real.log (Y x)) ≤ 4 * C := by
    rw [div_le_iff₀ (by linarith : 0 < -Real.log (Y x))]
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le]
  unfold energy at hE
  rw [he] at hE
  have hsq : S x ≤ S x ^ 2 := by nlinarith only [h]
  linarith only [hE,h2,div_pos (mul_pos two_pos hc) h0,hsq,hc]

/-- A one-sided curvature bound suffices here. From any interior point
the defect has a nonnegative secant slope to the right endpoint. -/
private theorem lower {C a b : ℝ} (hc : 0 < C) (ha : 0 < a)
    (hab : a < b) (hlen : b - a ≤ 1) (he : Y b = 1 / 80)
    (hband : ∀ t ∈ Icc a b, Y t ∈ Icc (1 / 320 : ℝ) (1 / 80))
    (hq : ∀ t ∈ Icc a b, factor (Y t) * weightedShift N t ≤ C) :
    ∀ t ∈ Icc a b, -(1 + 1280 * C) ≤ S t := by
  suffices h : Ico a b ⊆ {t | -(1 + 1280 * C) ≤ S t} by
    have hcl := closure_minimal h (isClosed_le continuous_const (slope_cont N))
    rw [closure_Ico hab.ne] at hcl
    exact fun _ ht ↦ hcl ht
  intro t ht
  change -(1 + 1280 * C) ≤ S t
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope Y S ht.2
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)).continuousOn
    (fun _ h ↦ deriv_a N ((ha.trans_le ht.1).trans h.1))
  have hv0 : 0 ≤ S v := by
    change A b (2 * N) = 1 / 80 at he
    rw [hv',he]
    exact div_nonneg (sub_nonneg.mpr (hband t ⟨ht.1,ht.2.le⟩).2) (sub_nonneg.mpr ht.2.le)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope S (weightedShift N) hv.1
    (slope_cont N).continuousOn (fun z _ ↦ derivative N z)
  have hz0 : z ∈ Icc a b := ⟨ht.1.trans hz.1.le,hz.2.le.trans hv.2.le⟩
  have hF : 1 / 1280 ≤ factor (Y z) := by
    obtain ⟨hl,hu⟩ := hband z hz0
    have hlog : Real.log (Y z) ≤ -(1/2) := by
      linarith only [hu,Real.log_le_sub_one_of_pos (by linarith : 0 < Y z)]
    have hh : 1 / 4 ≤ Real.log (Y z) ^ 2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by linarith only [hlog] : 1 / 2 ≤ -Real.log (Y z)) 2]
    exact le_trans (by norm_num : (1:ℝ)/1280 ≤ 1 / 320 * (1/4))
      (mul_le_mul hl hh (by norm_num) (by linarith))
  have hQ : weightedShift N z ≤ 1280 * C := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) hF)
    refine (hq z hz0).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hF hc.le]
  rw [hz',div_le_iff₀ (sub_pos.mpr hv.1)] at hQ
  have hv1 : v - t ≤ 1 := by linarith only [hv.2,ht.1,hlen]
  linarith only [hv0,hQ,mul_le_mul_of_nonneg_left hv1 hc.le]

/-- The side does not enter either the interval length or the slope bound. -/
private theorem local_band {C u b d : ℝ} (hc : 0 < C) (hu : base ≤ u)
    (hb : u < b) (hd : 0 < d) (hd' : (1 + 1280 * C) * (4 * d) = 1 / 160)
    (hs : S u < 1) (hy : Y u < 1 / 320) (he : Y b = 1 / 80)
    (ha : ∀ t ∈ Icc u b, Y t ≤ 1 / 80)
    (hq : ∀ t ∈ Icc u b, 0 < Y t → factor (Y t) * weightedShift N t ≤ C) :
    base + 4 * d < b ∧
      ∀ t ∈ Icc (b - 4 * d) b, Y t ∈ Icc (1 / 320 : ℝ) (1 / 80) ∧
        |S t| ≤ 1 + 1280 * C := by
  have hu0 : 0 < u := by linarith
  have hp : 0 < 1 + 1280 * C := by positivity
  have hS (x : ℝ) (hx : x ∈ Icc u b) : S x ≤ 1 + 1280 * C :=
    upper N hc hu0 hx.1 hs (fun t ht ↦ ha t ⟨ht.1,ht.2.trans hx.2⟩)
      (fun t ht ↦ hq t ⟨ht.1,ht.2.trans hx.2⟩)
  have hsec (t : ℝ) (ht : t ∈ Icc u b) :
      1 / 80 - Y t ≤ (1 + 1280 * C) * (b - t) := by
    rcases ht.2.eq_or_lt with h|h
    · rw [h,he,sub_self,sub_self,mul_zero]
    obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope Y S h
      (Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)).continuousOn
      (fun _ h' ↦ deriv_a N ((hu0.trans_le ht.1).trans h'.1))
    have hh := hS v ⟨ht.1.trans hv.1.le,hv.2.le⟩
    change A b (2 * N) = 1 / 80 at he
    rw [hv',he,div_le_iff₀ (sub_pos.mpr h)] at hh
    exact hh
  have hwidth : u < b - 4 * d := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (by linarith : b - u ≤ 4 * d) hp.le
    linarith only [hh,hsec u ⟨le_rfl,hb.le⟩,hy,hd']
  have hsub : Icc (b - 4 * d) b ⊆ Icc u b := Icc_subset_Icc_left hwidth.le
  have hband (t : ℝ) (ht : t ∈ Icc (b - 4 * d) b) :
      Y t ∈ Icc (1 / 320 : ℝ) (1 / 80) := by
    have hh := mul_le_mul_of_nonneg_left (by linarith only [ht.1] : b - t ≤ 4 * d) hp.le
    exact ⟨by linarith only [hsec t (hsub ht),hh,hd'],ha t (hsub ht)⟩
  have hlen : b - (b - 4 * d) ≤ 1 := by linarith only [hd',mul_pos hc hd]
  have hl := lower N hc (hu0.trans hwidth) (by linarith) hlen he hband
    (fun t ht ↦ hq t (hsub ht) (lt_of_lt_of_le (by norm_num) (hband t ht).1))
  exact ⟨by linarith only [hu,hwidth],fun t ht ↦
    ⟨hband t ht,abs_le.mpr ⟨hl t ht,hS t (hsub ht)⟩⟩⟩

/-- Under the one-sided estimate, arbitrarily large even sides have
a full interval in the cold band, with uniformly bounded signed slope. -/
theorem band {C : ℝ} (hc : 0 < C)
    (hq : ∀ n : ℕ, ∀ [NeZero n], 8 ≤ n → ∀ t : ℝ, 1 / 10 ≤ t →
      0 < A t (2 * n) → A t (2 * n) ≤ 1 / 80 →
        factor (A t (2 * n)) * weightedShift n t ≤ C) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, ∃ n : ℕ, ∃ _ : NeZero n, m ≤ n ∧ 8 ≤ n ∧ Even n ∧
      ∃ b : ℝ, base + 4 * d < b ∧ A b (2 * n) = 1 / 80 ∧
        ∀ t ∈ Icc (b - 4 * d) b, A t (2 * n) ∈ Icc (1 / 320 : ℝ) (1 / 80) ∧
          |slope n t| ≤ 1 + 1280 * C := by
  let d := 1 / (640 * (1 + 1280 * C))
  have hd : 0 < d := by unfold d; positivity
  have hd' : (1 + 1280 * C) * (4 * d) = 1 / 160 := by
    have hh : 640 * (1 + 1280 * C) * d = 1 := mul_div_cancel₀ _ (by positivity)
    linarith only [hh]
  refine ⟨d,hd,?_⟩
  intro m
  obtain ⟨s,hs,hs'⟩ := starting_sides.exists
  let _ : NeZero s := ⟨hs.ne'⟩
  obtain ⟨k,⟨hS,hA⟩,hkm,hk8⟩ :=
    ((later_box s hs' 0 (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 / 320 by norm_num)).and
      ((eventually_ge_atTop m).and (eventually_ge_atTop 8))).exists
  have hsk : k ≤ dyadicConfBase s k := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hs)
  have hn : 8 ≤ dyadicConfBase s k := hk8.trans hsk
  have hev : Even (dyadicConfBase s k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [successor]
    exact even_two_mul _
  have hb : start s 0 < start s (k+1) :=
    strictMono_nat_of_lt_succ (start_growth s hs') (Nat.zero_lt_succ k)
  have hstart : A base (2 * dyadicConfBase s k) ≤ 1 / 80 := by
    rw [← successor]
    exact dyadic_start hs' (k + 1)
  have hpos : 0 < 2 * dyadicConfBase s k := by omega
  have he : A (start s (k+1)) (2 * dyadicConfBase s k) = 1 / 80 := by
    unfold start
    rw [successor]
    exact first_eq hpos hstart
  have ha (t : ℝ) (ht : t ∈ Icc (start s 0) (start s (k+1))) :
      A t (2 * dyadicConfBase s k) ≤ 1 / 80 := by
    have ht' := ht.2
    unfold start at ht'
    rw [successor] at ht'
    exact closed_interval hpos hstart ⟨(start_floor s 0).trans ht.1,ht'⟩
  obtain ⟨h₁,h₂⟩ := local_band (dyadicConfBase s k) hc (start_floor s 0) hb
    hd hd' hS hA he ha (fun t ht hp ↦
      hq (dyadicConfBase s k) hn t (by linarith only [start_floor s 0,ht.1]) hp (ha t ht))
  exact ⟨dyadicConfBase s k,inferInstance,hkm.trans hsk,hn,hev,start s (k+1),h₁,he,h₂⟩

end
end Aperanton.WilsonOpenProbes.Band

/-!
# A positive kernel bound for multiaffine observables

The Gram expansion uses the exponential series and its first derivatives.
A product over real coordinates controls the squared difference of any real
multiaffine polynomial. For the Wilson interaction the parameter is twice
the coupling. The estimate also holds after integration against two copies
of a probability measure on a compact space with continuous endpoint weights.
-/

namespace Aperanton.WilsonOpenProbes.Polynomial

open Matrix Finset
noncomputable section
set_option autoImplicit false

private def wt (s : ℝ) (n : ℕ) : ℝ := s ^ n / n.factorial

private def jet (s x : ℝ) (n : ℕ) : ℝ := n / s * x ^ (n - 1)

private lemma plain (s x y : ℝ) :
    HasSum (fun n ↦ wt s n * x ^ n * y ^ n) (Real.exp (s*x*y)) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (s*x*y)).congr_fun fun n ↦ ?_
  simp only [wt, mul_pow]
  ring

private lemma one_jet {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    HasSum (fun n ↦ wt s n * jet s x n * y ^ n) (Real.exp (s*x*y) * y) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, jet, Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero]
  refine ((plain s x y).mul_right y).congr_fun fun n ↦ ?_
  simp only [wt, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private lemma two_jet {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    HasSum (fun n ↦ wt s n * jet s x n * jet s y n)
      (Real.exp (s*x*y) * (s⁻¹ + y*x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, jet, Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero]
  rw [mul_add, ← mul_assoc _ y x]
  refine (((plain s x y).mul_right s⁻¹).add
    ((one_jet hs x y).mul_right x)).congr_fun fun n ↦ ?_
  rw [Nat.add_sub_cancel, jet, wt, wt, Nat.factorial_succ, pow_succ]
  push_cast
  have hp : (n : ℝ) * x ^ (n-1) * x = n * x ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  field_simp
  rw [hp]
  ring

private def atom (s x : ℝ) (b : Bool) (n : ℕ) := if b then jet s x n else x ^ n
private def val (b : Bool) (x : ℝ) : ℝ := if b then x else 1
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def entry (s x y : ℝ) (b c : Bool) :=
  Real.exp (s*x*y) * (s⁻¹ * bit b * bit c + val b y * val c x)

private lemma gram {s : ℝ} (hs : 0 < s) (x y : ℝ) (b c : Bool) :
    HasSum (fun n ↦ wt s n * atom s x b n * atom s y c n) (entry s x y b c) := by
  cases b <;> cases c
  · simpa [atom, entry, val, bit] using plain s x y
  · simp only [atom, entry, val, bit, Bool.false_eq_true, ↓reduceIte, mul_zero,
      zero_mul, zero_add, one_mul]
    rw [show s*x*y=s*y*x by ring]
    refine (one_jet hs y x).congr_fun fun n ↦ ?_
    ring
  · simpa [atom, entry, val, bit] using one_jet hs x y
  · simpa [atom, entry, val, bit] using two_jet hs x y

variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem single [Finite I] {s : ℝ} (hs : 0 < s) (x : I → ℝ) (b : I → Bool) :
    (Matrix.of fun i j ↦ entry s (x i) (x j) (b i) (b j)).PosSemidef := by
  let _ := Fintype.ofFinite I
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial, entry]
    rw [show s*x j*x i=s*x i*x j by ring]
    ring
  intro v
  simp only [dotProduct, mulVec, of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
  have h := hasSum_sum (s := univ) fun i _ ↦ hasSum_sum (s := univ) fun j _ ↦
    ((gram hs (x i) (x j) (b i) (b j)).mul_right (v j)).mul_left (v i)
  refine hasSum_le (fun n ↦ ?_) hasSum_zero h
  refine (mul_nonneg (show 0 ≤ wt s n by unfold wt; positivity)
    (sq_nonneg (∑ i, v i * atom s (x i) (b i) n))).trans_eq ?_
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]

omit [Fintype D] [DecidableEq D] [Fintype I] in
private theorem block [Finite I] {s : ℝ} (hs : 0 < s) (x : I → D → ℝ) (b : I → D → Bool)
    (u : Finset D) :
    (Matrix.of fun i j ↦ ∏ d ∈ u, entry s (x i d) (x j d) (b i d) (b j d)).PosSemidef := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa [entry, val, bit] using single hs (fun _ : I ↦ 0) (fun _ ↦ false)
  | @insert d u hd ih =>
    convert (single hs (fun i ↦ x i d) (fun i ↦ b i d)).hadamard ih using 1
    ext i j
    simp only [Matrix.of_apply, prod_insert hd, Matrix.hadamard_apply]

/-- A mixed partial of a square-free coordinate monomial. -/
def monomial (b : D → Bool) (u : Finset D) (x : D → ℝ) :=
  (∏ d ∈ u, bit (b d)) * ∏ d ∈ univ \ u, val (b d) (x d)

/-- Mixed derivative of the coordinate polynomial. The empty subset
evaluates the polynomial itself. -/
def gradient (b : K → D → Bool) (c : K → ℝ) (u : Finset D) (x : D → ℝ) :=
  ∑ k, c k * monomial (b k) u x

def kernel (s : ℝ) (x y : D → ℝ) := Real.exp (∑ d, s * x d * y d)

private theorem expand (s : ℝ) (x y : D → ℝ) (b c : D → Bool) :
    (∏ d, entry s (x d) (y d) (b d) (c d)) =
      kernel s x y * ∑ u ∈ (univ : Finset D).powerset,
        s⁻¹ ^ u.card * monomial b u y * monomial c u x := by
  unfold entry kernel
  rw [prod_mul_distrib, Real.exp_sum, prod_add]
  congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [prod_mul_distrib, prod_const, monomial]
  ring

private theorem contract (s : ℝ) (x y : D → ℝ) (b : K → D → Bool)
    (c d : K → ℝ) :
    (∑ k, ∑ l, c k * ((∏ j, entry s (x j) (y j) (b k j) (b l j)) * d l)) =
    kernel s x y * ∑ u ∈ (univ : Finset D).powerset,
      s⁻¹ ^ u.card * gradient b c u y * gradient b d u x := by
  simp only [expand, Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ k, ∑ l, ∑ u ∈ (univ : Finset D).powerset,
      c k * (kernel s x y * (s⁻¹ ^ u.card * monomial (b k) u y * monomial (b l) u x) * d l))
      = ∑ u ∈ (univ : Finset D).powerset, ∑ k, ∑ l,
      c k * (kernel s x y * (s⁻¹ ^ u.card * monomial (b k) u y * monomial (b l) u x) * d l) by
        rw [sum_comm (s := (univ : Finset D).powerset)]
        exact sum_congr rfl fun _ _ ↦ sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold gradient
  rw [Finset.mul_sum _ _ (s⁻¹ ^ u.card), Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The exponential kernel paired with all mixed gradients is positive
even when each row has a different polynomial. -/
theorem mixed_nonneg {s : ℝ} (hs : 0 < s) (x : I → D → ℝ)
    (b : K → D → Bool) (c : I → K → ℝ) :
    0 ≤ ∑ i, ∑ j, kernel s (x i) (x j) * ∑ u ∈ (univ : Finset D).powerset,
      s⁻¹ ^ u.card * gradient b (c i) u (x j) * gradient b (c j) u (x i) := by
  have h := (block hs (fun p : I × K ↦ x p.1)
    (fun p ↦ b p.2) univ).dotProduct_mulVec_nonneg (fun p ↦ c p.1 p.2)
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum] at h
  refine h.trans_eq ?_
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ contract s (x i) (x j) b (c i) (c j)

private def augmented (b : K → D → Bool) : Option K → D → Bool
  | none => fun _ ↦ false
  | some k => b k

private def centered (b : K → D → Bool) (c : K → ℝ) (x : D → ℝ)
    (w : ℝ) : Option K → ℝ
  | none => -w * gradient b c ∅ x
  | some k => w * c k

private lemma gradient_centered (b : K → D → Bool) (c : K → ℝ) (x y : D → ℝ)
    (w : ℝ) (u : Finset D) :
    gradient (augmented b) (centered b c x w) u y =
      w * (gradient b c u y - if u = ∅ then gradient b c ∅ x else 0) := by
  have hm : monomial (augmented b none) u y = if u = ∅ then 1 else 0 := by
    by_cases hu : u = ∅
    · simp [hu, monomial, augmented, val, bit]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hu
      rw [ite_eq_right hu, monomial, prod_eq_zero hj (by simp [augmented, bit]), zero_mul]
  unfold gradient
  rw [Fintype.sum_option, hm]
  simp only [centered, augmented, gradient, mul_assoc, ← Finset.mul_sum]
  split_ifs <;> ring

/-- The bilinear correction to a squared change of observable. -/
def response (s : ℝ) (b : K → D → Bool) (c : K → ℝ) (x y : D → ℝ) :=
  ∑ u ∈ (univ : Finset D).powerset.erase ∅,
    s⁻¹ ^ u.card * gradient b c u y * gradient b c u x

private lemma isolate (s : ℝ) (b : K → D → Bool) (c : K → ℝ)
    (x y : D → ℝ) (v w : ℝ) :
    (∑ u ∈ (univ : Finset D).powerset,
      s⁻¹ ^ u.card * gradient (augmented b) (centered b c x v) u y *
        gradient (augmented b) (centered b c y w) u x) =
      v * w * (response s b c x y - (gradient b c ∅ x - gradient b c ∅ y)^2) := by
  rw [← Finset.sum_erase_add _ _ (show ∅ ∈ (univ : Finset D).powerset by simp),
    mul_sub, response, Finset.mul_sum, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun u hu ↦ ?_
    rw [gradient_centered, gradient_centered, ite_eq_right (mem_erase.mp hu).1,
      ite_eq_right (mem_erase.mp hu).1]
    ring
  · simp only [gradient_centered, ite_true, card_empty, pow_zero]
    ring

/-- Exact mixed-gradient estimate for the finite exponential kernel.
The sample weights may be signed. -/
theorem gradient_bound {s : ℝ} (hs : 0 < s) (x : I → D → ℝ) (w : I → ℝ)
    (b : K → D → Bool) (c : K → ℝ) :
    (∑ i, ∑ j, w i * w j * kernel s (x i) (x j) *
      (gradient b c ∅ (x i) - gradient b c ∅ (x j)) ^ 2) ≤
    ∑ i, ∑ j, w i * w j * kernel s (x i) (x j) * response s b c (x i) (x j) := by
  have h := mixed_nonneg hs x (augmented b) (fun i ↦ centered b c (x i) (w i))
  rw [← sub_nonneg]
  simp only [← Finset.sum_sub_distrib]
  refine h.trans_eq ?_
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [isolate]
  ring

open MeasureTheory

section Compact
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

set_option maxHeartbeats 600000 in
-- Expand every pair of copies in the finite sample before taking the integral.
/-- Integration preserves a finite quadratic lower bound. Taking more
independent samples eliminates the diagonal with its exact multiplicity. -/
private theorem integrate_product {F : X × X → ℝ} (hc : Continuous F)
    (h : ∀ (n : ℕ) (z : Fin (n + 1) → X), 0 ≤ ∑ i, ∑ j, F (z i, z j)) :
    0 ≤ ∫ p, F p ∂μ.prod μ := by
  let A := ∫ p, F p ∂μ.prod μ
  let B := ∫ x, F (x,x) ∂μ
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (-A))
  have ha : 0 < -A := neg_pos.mpr hneg
  have hbad := (div_lt_iff₀ ha).mp hn
  let ν := Measure.infinitePi (fun _ : Fin (n + 1) ↦ μ)
  have hi (i j : Fin (n + 1)) :
      Integrable (fun z : Fin (n + 1) → X ↦ F (z i,z j)) ν :=
    (hc.comp ((continuous_apply i).prodMk (continuous_apply j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hev (i : Fin (n + 1)) : Measurable (fun z : Fin (n + 1) → X ↦ z i) :=
    measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ X) i
  have hp (i j : Fin (n + 1)) :
      (∫ z : Fin (n + 1) → X, F (z i,z j) ∂ν) = A + if i = j then B-A else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, show A + (B-A)=B by ring]
      have hmap : ν.map (fun z ↦ z i) = μ := Measure.infinitePi_map_eval (fun _ ↦ μ) i
      have hd : Continuous (fun x ↦ F (x,x)) := hc.comp (continuous_id.prodMk continuous_id)
      have hh := integral_map (μ := ν) (φ := fun z ↦ z i) (f := fun x ↦ F (x,x))
        (hev i).aemeasurable hd.measurable.aestronglyMeasurable
      rw [hmap] at hh
      exact hh.symm
    rw [ite_eq_right hij, add_zero]
    have hmap : ν.map (fun z ↦ (z i,z j)) = μ.prod μ :=
      Measure.infinitePi_map_eval_prod (P := fun _ ↦ μ) hij
    have hh := integral_map (μ := ν) (φ := fun z ↦ (z i,z j)) (f := F)
      ((hev i).prodMk (hev j)).aemeasurable hc.measurable.aestronglyMeasurable
    rw [hmap] at hh
    exact hh.symm
  have h0 : 0 ≤ ∫ z : Fin (n + 1) → X, ∑ i, ∑ j, F (z i,z j) ∂ν :=
    integral_nonneg (h n)
  rw [integral_finsetSum univ (fun i _ ↦ integrable_finsetSum univ (fun j _ ↦ hi i j))] at h0
  simp_rw [fun i ↦ integral_finsetSum univ (fun j _ ↦ hi i j), hp] at h0
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul] at h0
  push_cast at h0
  linarith only [h0, mul_neg_of_pos_of_neg (show 0 < (n:ℝ)+1 by positivity)
    (show (n:ℝ)*A+B < 0 by linarith only [hbad])]

/-- Integrated exponential kernel estimate with an arbitrary continuous
embedding and two copies of the same continuous endpoint weight. -/
theorem integrated_gradient_bound {s : ℝ} (hs : 0 < s)
    {x : X → D → ℝ} (hx : Continuous x) {w : X → ℝ} (hw : Continuous w)
    (b : K → D → Bool) (c : K → ℝ) :
    0 ≤ ∫ p : X × X, w p.1 * w p.2 * kernel s (x p.1) (x p.2) *
      (response s b c (x p.1) (x p.2) -
        (gradient b c ∅ (x p.1) - gradient b c ∅ (x p.2)) ^ 2) ∂μ.prod μ := by
  apply integrate_product μ
  · have hv (k : Bool) : Continuous (val k) := by
      cases k
      · exact continuous_const
      · exact continuous_id
    have hg (u : Finset D) : Continuous (gradient b c u) := by
      unfold gradient monomial
      refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_const.mul ?_)
      exact continuous_finsetProd _ fun d _ ↦ (hv (b k d)).comp (continuous_apply d)
    have hx₁ : Continuous (fun p : X × X ↦ x p.1) := hx.comp continuous_fst
    have hx₂ : Continuous (fun p : X × X ↦ x p.2) := hx.comp continuous_snd
    have hk : Continuous (fun p : X × X ↦ kernel s (x p.1) (x p.2)) := by
      unfold kernel
      exact Real.continuous_exp.comp (continuous_finsetSum _ fun d _ ↦
        (continuous_const.mul ((continuous_apply d).comp hx₁)).mul ((continuous_apply d).comp hx₂))
    have hr : Continuous (fun p : X × X ↦ response s b c (x p.1) (x p.2)) := by
      unfold response
      exact continuous_finsetSum _ fun u _ ↦
        (continuous_const.mul ((hg u).comp hx₂)).mul ((hg u).comp hx₁)
    exact (((hw.comp continuous_fst).mul (hw.comp continuous_snd)).mul hk).mul
      (hr.sub ((((hg ∅).comp hx₁).sub ((hg ∅).comp hx₂)).pow 2))
  intro n z
  have h := gradient_bound hs (x ∘ z) (w ∘ z) b c
  simpa only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib] using sub_nonneg.mpr h

end Compact

end
end Aperanton.WilsonOpenProbes.Polynomial

/-!
# Diagonal correlations and alternating transfer sums

Compare unnormalised second moments before dividing by either partition
function. The difference between a uniform and an alternating square
only uses pairs of opposite parity. At those pairs the comparison is
an inner product against an isometry, priced by the squared norm.

In the spectral calculation the even alternating sum is paired with
its transpose. Its value lies between zero and half the one-step
square. This includes repeated and vanishing eigenvalues.

The arguments below are algebraic. Applying them to Wilson integrals
requires the reflected Gram representation and the transfer expansion.
-/

namespace Aperanton.WilsonOpenProbes.Diagonal

open Finset

noncomputable section
set_option autoImplicit false

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- Unnormalised second moment of the weighted sum from its correlations. -/
def quadratic (p : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * p i j

theorem quadratic_one (p : ι → ι → ℝ) :
    quadratic p 1 = ∑ i, ∑ j, p i j := by simp [quadratic]

/-- No comparison of the diagonal terms is required. -/
theorem cancel (p d : ι → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, |w i| ≤ 1)
    (hodd : ∀ i j, w i * w j ≠ 1 → p i j ≤ -d i j) :
    quadratic p 1 + quadratic d 1 ≤ quadratic p w + quadratic d w := by
  rw [quadratic_one, quadratic_one]
  unfold quadratic
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases e : w i * w j = 1
  · simp [e]
  have hw' : w i * w j ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul (hw i) (hw j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [← mul_add]
  have hsum : p i j + d i j ≤ 0 := by linarith only [hodd i j e]
  simpa using mul_le_mul_of_nonpos_right hw' hsum

/-- At an odd separation the boundary permutation preserves the norm. -/
theorem cancel_of_gram (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p d : ι → ι → ℝ) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hodd : ∀ i j, w i * w j ≠ 1 → ∃ u v : E,
      p i j = -(inner ℝ u v) ∧ d i j = -(‖u‖ ^ 2) ∧ ‖v‖ = ‖u‖)
    (hd : 0 ≤ quadratic d 1) :
    quadratic p 1 ≤ quadratic p w + quadratic d w := by
  refine (le_add_of_nonneg_right hd).trans (cancel p d w hw ?_)
  intro i j hij
  obtain ⟨u, v, hp, hq, hv⟩ := hodd i j hij
  rw [hp, hq, neg_neg, sq]
  have h := abs_real_inner_le_norm u v
  rw [hv] at h
  exact (neg_le_abs _).trans h

end Diagonal

section Circle

variable {L : ℕ} [NeZero L]

def signAt (i : ZMod L) : ℝ := (-1) ^ i.val

/-- The slab beginning at i ends at i+1. Its reflected slab begins at
2c−1−i. Opposite parities always give an integral axis of reflection. -/
theorem reflection_index {i j : ZMod L} (h : signAt i * signAt j ≠ 1) :
    ∃ c : ZMod L, 2 * c - 1 - i = j := by
  rcases Nat.even_or_odd' (i.val + j.val) with ⟨k,hk|hk⟩
  · exfalso
    apply h
    rw [signAt, signAt, ← pow_add, hk, pow_mul]
    norm_num
  · have e := congrArg (fun n : ℕ ↦ (n : ZMod L)) hk
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      ZMod.natCast_zmod_val] at e
    refine ⟨(k : ZMod L) + 1, ?_⟩
    linear_combination -e

theorem diagonal_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p d : ZMod L → ZMod L → ℝ)
    (hgram : ∀ c i : ZMod L, ∃ u v : E,
      p i (2 * c - 1 - i) = -(inner ℝ u v) ∧
      d i (2 * c - 1 - i) = -(‖u‖ ^ 2) ∧ ‖v‖ = ‖u‖)
    (hd : 0 ≤ quadratic d 1) :
    quadratic p 1 ≤ quadratic p signAt + quadratic d signAt := by
  refine cancel_of_gram E p d signAt (fun i ↦ ?_) ?_ hd
  · simp [signAt, abs_pow]
  · intro i j hij
    obtain ⟨c, hc⟩ := reflection_index hij
    rw [← hc]
    exact hgram c i

end Circle

section Pair

/-- One directed spectral entry in a circle of length m. -/
def directed (m : ℕ) (a b : ℝ) : ℝ :=
  ∑ r ∈ range m, (-1 : ℝ) ^ r * a ^ (m - r) * b ^ r

/-- Both orders are kept. -/
def alternating (m : ℕ) (a b : ℝ) : ℝ := directed m a b + directed m b a

/-- The sum of both ordered one-step squared differences divided by two. -/
def adjacent (m : ℕ) (a b : ℝ) : ℝ := (a - b) * (a ^ (m - 1) - b ^ (m - 1))

theorem directed_mul {m : ℕ} (hm : Even m) (a b : ℝ) :
    directed m a b * (a + b) = a * (a ^ m - b ^ m) := by
  have e : directed m a b = a * ∑ r ∈ range m, (-b) ^ r * a ^ (m - 1 - r) := by
    unfold directed
    rw [mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have h := mem_range.mp hr
    rw [show m - r = m - 1 - r + 1 by omega, pow_succ, show -b = (-1 : ℝ) * b by ring,
      mul_pow]
    ring
  have h := geom_sum₂_mul (-b) a m
  rw [hm.neg_pow] at h
  rw [e, mul_assoc, show a + b = -(-b - a) by ring, mul_neg, h]
  ring

/-- The polynomial identity also holds at a vanishing denominator. -/
theorem alternating_mul {m : ℕ} (hm : Even m) (a b : ℝ) :
    alternating m a b * (a + b) = (a - b) * (a ^ m - b ^ m) := by
  unfold alternating
  rw [add_mul, directed_mul hm, add_comm a b, directed_mul hm]
  ring

theorem alternating_zero (m : ℕ) : alternating m 0 0 = 0 := by
  have e : directed m 0 0 = 0 := by
    refine sum_eq_zero fun r hr ↦ ?_
    rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hr)).ne', mul_zero, zero_mul]
  simp [alternating, e]

theorem alternating_eq {m : ℕ} (hm : Even m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    alternating m a b = (a - b) * (a ^ m - b ^ m) / (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · rw [show a = 0 by linarith, show b = 0 by linarith, alternating_zero]
    simp
  exact (eq_div_iff h.ne').mpr (alternating_mul hm a b)

private theorem ordered {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    0 ≤ alternating m a b ∧ alternating m a b ≤ adjacent m a b := by
  have ha := hb.trans h
  rw [alternating_eq hm ha hb]
  unfold adjacent
  rcases (add_nonneg ha hb).eq_or_lt with hz|hz
  · rw [show a = 0 by linarith, show b = 0 by linarith]
    simp
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))) hz.le, (div_le_iff₀ hz).mpr ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h)
  have hk := mul_nonneg (mul_nonneg ha hb)
    (sub_nonneg.mpr (pow_le_pow_left₀ hb h (m - 2)))
  have e (x : ℝ) : x ^ m = x ^ (m - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have e' (x : ℝ) : x ^ (m - 1) = x ^ (m - 2) * x := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  rw [e a, e b, e' a, e' b]
  linarith only [hk]

theorem alternating_bounds {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ alternating m a b ∧ alternating m a b ≤ adjacent m a b := by
  rcases le_total b a with h|h
  · exact ordered hm hp hb h
  rw [show alternating m a b = alternating m b a by unfold alternating; ring,
    show adjacent m a b = adjacent m b a by unfold adjacent; ring]
  exact ordered hm hp ha h

end Pair

section Sector

variable {ι : Type*}

/-- An ordered term of the alternating square, with m choices of origin. -/
def traceTerm (m : ℕ) (x : ι → ℝ) (w : ι → ι → ℝ) (p : ι × ι) : ℝ :=
  m * w p.1 p.2 * directed m (x p.1) (x p.2)

/-- An ordered term of the one-step square. -/
def stepTerm (m : ℕ) (x : ι → ℝ) (w : ι → ι → ℝ) (p : ι × ι) : ℝ :=
  2 * w p.1 p.2 * (x p.1 ^ m - x p.1 ^ (m - 1) * x p.2)

theorem transpose_terms {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {w : ι → ι → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) (p : ι × ι) :
    0 ≤ traceTerm m x w p + traceTerm m x w p.swap ∧
      traceTerm m x w p + traceTerm m x w p.swap ≤
        (m : ℝ) / 2 * (stepTerm m x w p + stepTerm m x w p.swap) := by
  rcases p with ⟨i,j⟩
  have h := alternating_bounds hm hp (hx i) (hx j)
  have hmw : 0 ≤ (m : ℝ) * w i j := mul_nonneg (Nat.cast_nonneg _) (hw i j)
  have e (a : ℝ) : a ^ m = a ^ (m - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  simp only [traceTerm, stepTerm, Prod.swap, hs j i, ← mul_add]
  refine ⟨mul_nonneg hmw h.1, (mul_le_mul_of_nonneg_left h.2 hmw).trans_eq ?_⟩
  rw [adjacent, e (x i), e (x j)]
  ring

/-- Summation on the entire ordered spectrum. HasSum allows infinite sectors. -/
theorem sector_bounds {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {w : ι → ι → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    {s d : ℝ} (hsum : HasSum (traceTerm m x w) s)
    (hd : HasSum (stepTerm m x w) d) :
    0 ≤ s ∧ s ≤ (m : ℝ) / 2 * d := by
  let e := Equiv.prodComm ι ι
  have h₁ := hsum.add (e.hasSum_iff.mpr hsum)
  have h₂ := (hd.add (e.hasSum_iff.mpr hd)).mul_left ((m : ℝ) / 2)
  have h₀ : HasSum (fun _ : ι × ι ↦ (0 : ℝ)) 0 := hasSum_zero
  have lo := hasSum_le (fun p ↦ (transpose_terms hm hp hx hw hs p).1) h₀ h₁
  have hi := hasSum_le (fun p ↦ (transpose_terms hm hp hx hw hs p).2) h₁ h₂
  constructor <;> linarith only [lo, hi]

/-- An involution commuting with both operators changes a sector sum
to a sector difference. The estimate uses the ordinary one-step square. -/
theorem twisted_bounds {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {x : Bool → ι → ℝ} (hx : ∀ b i, 0 ≤ x b i) {w : Bool → ι → ι → ℝ}
    (hw : ∀ b i j, 0 ≤ w b i j) (hs : ∀ b i j, w b i j = w b j i)
    {s d : Bool → ℝ} (hsum : ∀ b, HasSum (traceTerm m (x b) (w b)) (s b))
    (hd : ∀ b, HasSum (stepTerm m (x b) (w b)) (d b)) :
    |s true - s false| ≤ s true + s false ∧
      s true + s false ≤ (m : ℝ) / 2 * (d true + d false) := by
  have a := sector_bounds hm hp (hx true) (hw true) (hs true) (hsum true) (hd true)
  have b := sector_bounds hm hp (hx false) (hw false) (hs false) (hsum false) (hd false)
  rw [abs_le, mul_add]
  exact ⟨⟨by linarith only [a.1], by linarith only [b.1]⟩, add_le_add a.2 b.2⟩

end Sector

section Twist

variable {σ : Type*} [Fintype σ] {κ : σ → Type*}

/-- The real parts of the phases of a unitary seam are contractions.
For an order-four shift the four multipliers are 1, 0, -1, 0.
The sector index sets may have different cardinalities. -/
theorem phase_bounds {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {x : (b : σ) → κ b → ℝ} (hx : ∀ b i, 0 ≤ x b i)
    {w : (b : σ) → κ b → κ b → ℝ}
    (hw : ∀ b i j, 0 ≤ w b i j) (hs : ∀ b i j, w b i j = w b j i)
    {s d : σ → ℝ} (hsum : ∀ b, HasSum (traceTerm m (x b) (w b)) (s b))
    (hd : ∀ b, HasSum (stepTerm m (x b) (w b)) (d b))
    {r : σ → ℝ} (hr : ∀ b, |r b| ≤ 1) :
    |∑ b, r b * s b| ≤ ∑ b, s b ∧
      ∑ b, s b ≤ (m : ℝ) / 2 * ∑ b, d b := by
  have H (b : σ) := sector_bounds hm hp (hx b) (hw b) (hs b) (hsum b) (hd b)
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (H b).1]
    exact mul_le_of_le_one_left (H b).1 (hr b)
  · rw [mul_sum]
    exact sum_le_sum fun b _ ↦ (H b).2

end Twist

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two marks on a circle in an eigenbasis of the transfer. -/
def marks (x : ι → ℝ) (A : Matrix ι ι ℝ) (u v : ℕ) : ℝ :=
  Matrix.trace (Matrix.diagonal x ^ u * A * Matrix.diagonal x ^ v * A)

theorem marks_eq (x : ι → ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i)
    (u v : ℕ) :
    marks x A u v = ∑ p : ι × ι, A p.1 p.2 ^ 2 * x p.1 ^ u * x p.2 ^ v := by
  rw [marks, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.trace, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, Pi.pow_apply, hA j i]
  dsimp
  ring

def circleSum (m : ℕ) (x : ι → ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  m * ∑ r ∈ range m, (-1 : ℝ) ^ r * marks x A (m - r) r

def circleStep (m : ℕ) (x : ι → ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  2 * (marks x A m 0 - marks x A (m - 1) 1)

theorem circleSum_eq (m : ℕ) (x : ι → ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) :
    circleSum m x A = ∑ p, traceTerm m x (fun i j ↦ A i j ^ 2) p := by
  unfold circleSum
  simp_rw [marks_eq x hA, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [traceTerm, directed, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

theorem circleStep_eq (m : ℕ) (x : ι → ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) :
    circleStep m x A = ∑ p, stepTerm m x (fun i j ↦ A i j ^ 2) p := by
  rw [circleStep, marks_eq x hA, marks_eq x hA, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [stepTerm]
  ring

/-- Finite traces need no summability premise. -/
theorem matrix_bounds {m : ℕ} (hm : Even m) (hp : 2 ≤ m)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) :
    0 ≤ circleSum m x A ∧ circleSum m x A ≤ (m : ℝ) / 2 * circleStep m x A := by
  rw [circleSum_eq m x hA, circleStep_eq m x hA]
  exact sector_bounds hm hp hx (w := fun i j ↦ A i j ^ 2)
    (fun i j ↦ sq_nonneg _) (fun i j ↦ congrArg (· ^ 2) (hA i j))
    (hasSum_fintype _) (hasSum_fintype _)

end Matrix

end
end Aperanton.WilsonOpenProbes.Diagonal
