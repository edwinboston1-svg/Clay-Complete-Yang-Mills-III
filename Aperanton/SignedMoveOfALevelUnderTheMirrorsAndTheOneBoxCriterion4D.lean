/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D
import Aperanton.WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D
import Aperanton.SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D

/-!
# The signed move of a level under the mirrors, and the criterion of one box
(`Aperanton.SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D`)

`weightedMove s β k N` is the integral over the tilt `t` of `1 - t` times twice the variance of the
energy of the move in the half box less its variance in the full box, at the level `k` of the
hierarchy. It is exactly what the box of side `N` keeps at the level `k + 1` less what the box of
side `2 N` keeps at the level `k` (`weightedMove_eq`). This module reads that signed number against
the bar `31/200` of the mirrors.

## What it proves

1. `signedMove_le`: the upper side is free, `weightedMove s β k N ≤ levelDefect s β (k + 1) N`.
2. `level_cold_iff_one_box`: a level has a cold box exactly if ONE box has
   `levelDefect s β (k + 1) N - weightedMove s β k N < 31/200`. No side goes to infinity in it.
3. `signedMove_gap`: above a cold level the signed move either tends to zero with the side, and then
   the level `k` is cold, or it stays under `-31/200` plus what the level `k + 1` keeps, in every
   box. There is nothing in between.
4. `level_cold_of_signedMoves`, `levelLoses_of_signedMoves`: above a cold level it is enough that
   the signed move is at least `-ℓ`, for one `ℓ < 31/200`, in boxes as large as we like.
5. `signedMove_ge_of_layer`, `level_cold_of_layer`: a curvature down to `-w` for `t < 1 - δ` and
   down to `-K` for the last tilts `t > 1 - δ` costs `(w (1 - δ ^ 2) + K δ ^ 2) / 2`.
6. `chainMove_eq`: the signed moves along the boxes `2 ^ (n - 1 - k) N`, `k < n`, add up to
   `levelDefect s β n N - swapDefect4D G s β (2 ^ n N)`, with no error term.
7. `wilson_cold_iff_chainMove`, `wilson_chainMove_gap`: for every compact simple group, every
   setting `β ≥ 0` and every side `N`, there is a cold box at `β` exactly if these sums tend to
   zero; if there is none, every one of them is at most `levelDefect n N - 31/200`.
8. `wilson_cold_levels_of_signedMoves`, `unboundedCold_of_signedMoves`: the levels of Wilson's
   weight, and settings beyond every bound.
9. `signedMove_ge_of_returns`, `level_cold_of_returns`, `wilson_cold_of_returns`: the grouped
   returns of the two seams (`weightedMove_of_returns`) carried with their premise. At ONE side
   `N ≥ 6`, fixed before the seam parameters, for every pair `(τ, u)` at cofinally many common
   numbers of rounds the four bounds add up to at most `w τ u`; only the MEAN of `w` over the square
   counts. For all settings up to a bound the premise is asked at finitely many levels.
10. `one_signedMove_stays_below`, `returns_stay_large`: the controls. Where no box is cold there is
   a level whose signed move is under `-31/200 + ε` in every large box, for every `ε > 0`, and at
   which every admissible `w` of (9) has a mean of at least `31/200 - ε`.

THE PROOF. (1) is the sign of what a box keeps. (2) and (4) are the doubling law of the mirrors at
the box of side `2 N`. (5) splits the integral at `1 - δ`. (6) telescopes: the box of the move at
the level `k` is the box of the move at the level `k - 1` halved. (7) uses that at a fixed side the
levels tend to zero.

WHAT (9) TAKES AND WHAT IT DOES NOT TAKE. At a fixed side the four series converge and their
energies are bounded for all numbers of rounds at once (`limit_through`, `uniform_in_rounds`),
with a constant that grows with the number of links: this gives a finite `w` in every box and no
small one. The premise is the smallness, at a side that does not depend on `(τ, u)`; the inequality
`3/20 < 31/200` compares two numbers and does not supply it.

THE CONSTANTS. `31/200` is the bar of the mirrors, `32/5 * 31/200 = 124/125 < 1`. In (5) a layer of
width `δ = a / β` with `K = C β ^ 2` costs `C a ^ 2 / 2`, a number free of `β`. A mean square of one
response with a floor in that layer is not a bound of the signed difference of the two boxes; at
`t = 1` this difference is `9 β ^ 2` times that of the coarse boxes (`moveCurv_one`).

THE CONTROLS. (10), for light at a high setting. Two equal states keep `log 2 = 0.693`, above the
bar. At `β = 0` all signed moves are zero.

THE FIELD IT WORKS TOWARDS. The cold boxes of the cold schedule, the first premise of the end
statement of SU(2): one signed number in one box at each level.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.SignedMoveUnderTheMirrors4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BarThirtyOneTwoHundredths4D Aperanton.EachZoom4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.WilsonSignedReturns (pairBound finite_pair)
open Aperanton.WilsonPropagation (seamSlope seamResponse)
open private seam_calculus from
  Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq continuous_moveCurv
  wilson_paidTail tailWeight tailWeight_sum)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelFun levelSet_nonneg continuous_levelFun levelDefect levelDefect_zero)

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## One level -/

section OneLevel

variable {s : G → ℝ} {β : ℝ}

/-- the box of twice the side at the level `k`, by the signed move -/
lemma sub_weightedMove (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] :
    levelDefect s β (k + 1) N - weightedMove s β k N = levelDefect s β k (2 * N) := by
  rw [weightedMove_eq hc hsc hβ, sub_sub_cancel]

/-- what a box keeps at a level is not negative -/
lemma level_nonneg (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k N : ℕ) :
    0 ≤ levelDefect s β k N := by
  rw [levelDefect_eq s hβ]
  exact defect_nonneg (reached_zoomLog hs k) N

/-- what the boxes of a cold level keep dies out with the side -/
lemma level_dies (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h : ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80) :
    Tendsto (fun N : ℕ ↦ levelDefect s β k N) atTop (𝓝 0) := by
  have h1 := ((cold_level_iff hβ hs k).mpr h).dies (reached_zoomLog hs k)
  simp only [levelDefect_eq s hβ]
  exact h1

/-- the same along the boxes of twice the side -/
lemma level_dies_two_mul (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h : ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80) :
    Tendsto (fun N : ℕ ↦ levelDefect s β k (2 * N)) atTop (𝓝 0) :=
  (level_dies hβ hs k h).comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))

/-- **THE UPPER SIDE OF THE SIGNED MOVE IS FREE.** It is at most what the same box keeps one level
later. -/
theorem signedMove_le (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k N : ℕ) [NeZero N] :
    weightedMove s β k N ≤ levelDefect s β (k + 1) N := by
  have h := sub_weightedMove hc hsc hβ k N
  have h0 := level_nonneg hβ hs k (2 * N)
  linarith

/-- **ONE BOX DECIDES A LEVEL.** The level `k` has a cold box exactly if one box has
`levelDefect s β (k + 1) N - weightedMove s β k N < 31/200`. -/
theorem level_cold_iff_one_box (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ) :
    (∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80) ↔
      ∃ N : ℕ, ∃ _ : NeZero N, levelDefect s β (k + 1) N - weightedMove s β k N < 31 / 200 := by
  constructor
  · intro h
    obtain ⟨N, h2, h3⟩ := (((level_dies_two_mul hβ hs k h).eventually_lt_const
      (show (0 : ℝ) < 31 / 200 by norm_num)).and (eventually_gt_atTop 0)).exists
    have i : NeZero N := ⟨h3.ne'⟩
    exact ⟨N, i, by rw [sub_weightedMove hc hsc hβ]; exact h2⟩
  · rintro ⟨N, i, h⟩
    rw [sub_weightedMove hc hsc hβ, levelDefect_eq s hβ] at h
    exact (cold_level_iff hβ hs k).mp (cold_of_box_under_the_mirrors (reached_zoomLog hs k)
      (Nat.mul_pos two_pos (Nat.pos_of_ne_zero i.out)) h)

/-- **THE SIGNED MOVE ABOVE A COLD LEVEL HAS A GAP.** Either the level `k` is cold and its signed
move tends to zero with the side, or it is not and the signed move stays under `-31/200` plus what
the level `k + 1` keeps, in every box. -/
theorem signedMove_gap (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ M : ℕ, 0 < M ∧ levelDefect s β (k + 1) M ≤ 1 / 80) :
    ((∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80) ∧
        Tendsto (fun N : ℕ ↦ weightedMove s β k (N + 1)) atTop (𝓝 0)) ∨
      ((¬ ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80) ∧
        ∀ N : ℕ, weightedMove s β k (N + 1) ≤ levelDefect s β (k + 1) (N + 1) - 31 / 200) := by
  by_cases h : ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80
  · refine Or.inl ⟨h, ?_⟩
    have h2 := (level_dies hβ hs (k + 1) h1).comp (tendsto_add_atTop_nat 1)
    have h3 := (level_dies_two_mul hβ hs k h).comp (tendsto_add_atTop_nat 1)
    have h4 := h2.sub h3
    rw [sub_zero] at h4
    refine h4.congr fun N ↦ ?_
    exact (weightedMove_eq hc hsc hβ k (N + 1)).symm
  · refine Or.inr ⟨h, fun N ↦ ?_⟩
    by_contra h2
    rw [not_le] at h2
    exact h ((level_cold_iff_one_box hc hsc hβ hs k).mpr ⟨N + 1, inferInstance, by linarith⟩)

/-- **A LOWER BOUND OF THE SIGNED MOVE IN SOME LARGE BOXES IS ENOUGH.** With a cold box at the level
`k + 1`: one `ℓ < 31/200` with the signed move at least `-ℓ` in boxes as large as we like gives a
cold box at the level `k`. -/
theorem level_cold_of_signedMoves (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ M : ℕ, 0 < M ∧ levelDefect s β (k + 1) M ≤ 1 / 80) {ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, -ℓ ≤ weightedMove s β k N) :
    ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80 := by
  have h2 := (level_dies hβ hs (k + 1) h1).eventually_lt_const
    (show (0 : ℝ) < 31 / 200 - ℓ by linarith)
  obtain ⟨N, ⟨i, h3⟩, h4⟩ := (h.and_eventually h2).exists
  exact (level_cold_iff_one_box hc hsc hβ hs k).mpr ⟨N, i, by linarith⟩

/-- the same, as the loss of the zoom at the level `k` -/
theorem levelLoses_of_signedMoves (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ M : ℕ, 0 < M ∧ levelDefect s β (k + 1) M ≤ 1 / 80) {ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, -ℓ ≤ weightedMove s β k N) :
    LevelLosesLessThanATenth s β k := by
  refine levelLoses_of_mirrors hβ hs k h1 (c := 1) hℓ (h.mono fun N ⟨i, hN⟩ ↦ ?_)
  have h2 := sub_weightedMove hc hsc hβ k N
  linarith

/-- the integral of the Taylor weight times a constant -/
lemma integral_taylor (a b c : ℝ) :
    ∫ t in a..b, (1 - t) * -c = -c * (b - b ^ 2 / 2) - -c * (a - a ^ 2 / 2) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -c * (x - x ^ 2 / 2)) ((1 - t) * -c) t := by
    have h := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).const_mul (-c)
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (((continuous_const.sub continuous_id').mul continuous_const).intervalIntegrable a b)

/-- **THE LAST TILTS WEIGH LITTLE.** If the curvature along the move is at least `-w` for the tilts
under `1 - δ` and at least `-K` for the others, the signed move is at least
`-(w (1 - δ ^ 2) + K δ ^ 2) / 2`. -/
theorem signedMove_ge_of_layer (hc : Continuous s) (k N : ℕ) [NeZero N] {w K δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1)
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) (1 - δ),
      -w ≤ moveCurv G (levelFun s β k) (levelSet β k) N t)
    (hK : ∀ t ∈ Set.Ioo (1 - δ) (1 : ℝ),
      -K ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) :
    -(w * (1 - δ ^ 2) + K * δ ^ 2) / 2 ≤ weightedMove s β k N := by
  have hf : Continuous fun t : ℝ ↦
      (1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t :=
    (continuous_const.sub continuous_id').mul
      (continuous_moveCurv (continuous_levelFun hc β k) (levelSet β k) N)
  have hg (c : ℝ) : Continuous fun t : ℝ ↦ (1 - t) * -c :=
    (continuous_const.sub continuous_id').mul continuous_const
  have h2 : ∫ t in (0 : ℝ)..(1 - δ), (1 - t) * -w ≤
      ∫ t in (0 : ℝ)..(1 - δ), (1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) ((hg w).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun t ht ↦
        mul_le_mul_of_nonneg_left (hw t ht) (by linarith [ht.2])
  have h3 : ∫ t in (1 - δ)..(1 : ℝ), (1 - t) * -K ≤
      ∫ t in (1 - δ)..(1 : ℝ), (1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) ((hg K).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun t ht ↦
        mul_le_mul_of_nonneg_left (hK t ht) (by linarith [ht.2])
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (0 : ℝ) (1 - δ)) (hf.intervalIntegrable (1 - δ) (1 : ℝ))
  rw [integral_taylor] at h2 h3
  unfold weightedMove
  rw [← h4]
  nlinarith only [h2, h3]

/-- **A COLD LEVEL FROM A CURVATURE WITH A LAYER AT THE END OF THE MOVE.** -/
theorem level_cold_of_layer (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ M : ℕ, 0 < M ∧ levelDefect s β (k + 1) M ≤ 1 / 80) {w K δ : ℝ} (h0 : 0 ≤ δ)
    (h2 : δ ≤ 1) (hℓ : w * (1 - δ ^ 2) + K * δ ^ 2 < 31 / 100)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N,
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 - δ),
        -w ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) ∧
      ∀ t ∈ Set.Ioo (1 - δ) (1 : ℝ),
        -K ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) :
    ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80 :=
  level_cold_of_signedMoves hc hsc hβ hs k h1 (ℓ := (w * (1 - δ ^ 2) + K * δ ^ 2) / 2)
    (by linarith) (h.mono fun N ⟨i, hN⟩ ↦ ⟨i, by
      have h3 := signedMove_ge_of_layer hc k N h0 h2 hN.1 hN.2
      linarith⟩)

/-! ## The chain of boxes -/

/-- the signed moves of the levels `k < n`, each in the box of side `2 ^ (n - 1 - k) * N` -/
def chainMove (s : G → ℝ) (β : ℝ) (n N : ℕ) [NeZero N] : ℝ :=
  ∑ k ∈ range n, weightedMove s β k (2 ^ (n - 1 - k) * N)

/-- **THE SIGNED MOVES ADD UP WITH NO ERROR TERM.** -/
theorem chainMove_eq (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hβ : 0 ≤ β)
    (n N : ℕ) [NeZero N] :
    chainMove s β n N = levelDefect s β n N - swapDefect4D G s β (2 ^ n * N) := by
  have h : ∀ k ∈ range n, weightedMove s β k (2 ^ (n - 1 - k) * N) =
      levelDefect s β (k + 1) (2 ^ (n - (k + 1)) * N) - levelDefect s β k (2 ^ (n - k) * N) := by
    intro k hk
    have h1 := mem_range.mp hk
    have e1 : n - 1 - k = n - (k + 1) := by omega
    have e2 : 2 * (2 ^ (n - 1 - k) * N) = 2 ^ (n - k) * N := by
      rw [← mul_assoc, ← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [weightedMove_eq hc hsc hβ, e2, e1]
  refine (sum_congr rfl h).trans
    ((sum_range_sub (fun k ↦ levelDefect s β k (2 ^ (n - k) * N)) n).trans ?_)
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, levelDefect_zero]

end OneLevel

/-! ## The grouped returns of the two seams at one side -/

section Returns

variable {s : G → ℝ} {β : ℝ}

/-- A function whose derivative is at least `-w`, for a continuous `w`, falls from `0` to `1` by
at most the integral of `w`. -/
lemma fall_le_integral {p q w : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (q x) x) (hw : Continuous w)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -w x ≤ q x) : p 0 - p 1 ≤ ∫ x in (0 : ℝ)..1, w x := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ p y + ∫ t in (0 : ℝ)..y, w t) (q x + w x) x :=
    (hp x).add (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 x)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt)
  have hm : MonotoneOn (fun y ↦ p y + ∫ t in (0 : ℝ)..y, w t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    linarith [h x hx]
  have h1 : p 0 + ∫ t in (0 : ℝ)..0, w t ≤ p 1 + ∫ t in (0 : ℝ)..1, w t :=
    hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [intervalIntegral.integral_same, add_zero] at h1
  linarith

/-- **THE GROUPED RETURNS OF ONE MOVE, THEIR PREMISE IN THE ORDER OF ITS QUANTIFIERS.** The side
`N ≥ 6` is fixed first; `w` is any continuous function of the two seam parameters, and it may
depend on `N`. The premise `h`: for EVERY pair `(τ, u)` of the open square, at cofinally many
numbers of rounds `r`, THE SAME `r` for the four boxes, the bounds of the grouped returns add up to
at most `w τ u`. Then the signed move at the side `N` is at least minus THE MEAN of `w` over the
square. For a constant `w` this is `weightedMove_of_returns`; there the pair `(τ, u)` comes from a
mean value and moves with `N`, so the bound is asked uniformly, here only its mean counts. -/
theorem signedMove_ge_of_returns (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (k N : ℕ) [NeZero N] (hN : 6 ≤ N) {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w))
    (h : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ r : ℕ in atTop,
      pairBound (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u r +
        pairBound (levelFun s β k) (levelSet β k) (2 * N) τ u r ≤ w τ u) :
    -(∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, w τ u) ≤ weightedMove s β k N := by
  obtain ⟨p, p0, p1, hp, ep, dp⟩ :=
    seam_calculus hN (continuous_levelFun hc β (k + 1)) (levelSet_nonneg hβ (k + 1))
  obtain ⟨q, q0, q1, hq, eq, dq⟩ :=
    seam_calculus (L := 2 * N) (by omega) (continuous_levelFun hc β k) (levelSet_nonneg hβ k)
  -- the response at one pair of the parameters
  have h1 (τ : ℝ) (ht : τ ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      -w τ u ≤ seamResponse (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u -
        seamResponse (levelFun s β k) (levelSet β k) (2 * N) τ u := by
    obtain ⟨x, hx, hx1⟩ :=
      finite_pair (continuous_levelFun hc β (k + 1)) (levelSet β (k + 1)) N τ u
    obtain ⟨y, hy, hy1⟩ := finite_pair (continuous_levelFun hc β k) (levelSet β k) (2 * N) τ u
    refine ge_of_tendsto_of_frequently (hx.sub hy) ((h τ ht u hu).mono fun r hr ↦ ?_)
    have h2 := (abs_le.mp (hx1 r)).1
    have h3 := (abs_le.mp (hy1 r)).2
    change -w τ u ≤ x r - y r
    linarith
  -- the slope in the first parameter, the mean over the second one
  have h2 (τ : ℝ) (ht : τ ∈ Set.Ioo (0 : ℝ) 1) : -(∫ u in (0 : ℝ)..1, w τ u) ≤
      seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ 1 -
        seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ 1 := by
    have hwt : Continuous (w τ) := hw.comp (Continuous.prodMk_right τ)
    have h3 : seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ 0 -
          seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ 0 -
        (seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ 1 -
          seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ 1) ≤ ∫ u in (0 : ℝ)..1, w τ u :=
      fall_le_integral
        (p := fun u ↦ seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u -
          seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ u)
        (q := fun u ↦ seamResponse (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u -
          seamResponse (levelFun s β k) (levelSet β k) (2 * N) τ u)
        (fun u ↦ (dp τ u).sub (dq τ u)) hwt (h1 τ ht)
    rw [ep τ, eq τ] at h3
    linarith
  -- the mean over the first one
  have hv : Continuous fun τ : ℝ ↦ ∫ u in (0 : ℝ)..1, w τ u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hw 0 1
  have h4 : p 0 - q 0 - (p 1 - q 1) ≤ ∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, w τ u :=
    fall_le_integral (p := fun τ ↦ p τ - q τ)
      (q := fun τ ↦ seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ 1 -
        seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ 1)
      (fun τ ↦ (hp τ).sub (hq τ)) hv h2
  have h5 : weightedMove s β k N = p 1 - q 1 := by
    rw [weightedMove_eq hc hsc hβ, p1, q1]
    rfl
  rw [p0, q0] at h4
  linarith

/-- **ONE SIDE OF THE GROUPED RETURNS BRINGS A COLD LEVEL DOWN.** The premise `h` of
`signedMove_ge_of_returns` is carried as it stands: one side `N ≥ 6`, then every pair of the seam
parameters, then cofinally many common numbers of rounds. If what the level `k + 1` keeps in the box
of side `N` plus the mean of `w` is under `31/200`, the level `k` is cold. The numbers `3/20` and
`1/200` are one choice; the premise itself is not a comparison of numbers and stays with the
theorem. -/
theorem level_cold_of_returns (hc : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hβ : 0 ≤ β) (hs : Reached fun u ↦ Real.exp (β * s u)) (k N : ℕ) [NeZero N] (hN : 6 ≤ N)
    {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    (h : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ r : ℕ in atTop,
      pairBound (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u r +
        pairBound (levelFun s β k) (levelSet β k) (2 * N) τ u r ≤ w τ u)
    (hsum : levelDefect s β (k + 1) N +
      (∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, w τ u) < 31 / 200) :
    ∃ M : ℕ, 0 < M ∧ levelDefect s β k M ≤ 1 / 80 := by
  have h1 := signedMove_ge_of_returns hc hsc hβ k N hN hw h
  exact (level_cold_iff_one_box hc hsc hβ hs k).mpr ⟨N, inferInstance, by linarith⟩

end Returns

/-! ## Wilson's weight for every compact simple group -/

/-- at a fixed side the levels of Wilson's weight tend to zero -/
lemma wilson_level_tends (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ levelDefect L.carrier.wilsonPlaq β n N) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := wilson_paidTail L hβ
  have h := (hm β hβ le_rfl).2.2
  have ht : Tendsto tailWeight atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ 3 * 1548288 * (1 / 3456 / 131072 * (1 / 2 : ℝ) ^ j)) atTop
        (𝓝 (3 * 1548288 * (1 / 3456 / 131072 * 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h1
    exact h1
  have h2 : Tendsto (fun n : ℕ ↦ levelDefect L.carrier.wilsonPlaq β (n + m) N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) ht
    rw [Real.norm_eq_abs, add_comm n m]
    linarith [h n N, tailWeight_sum n]
  exact (tendsto_add_atTop_iff_nat m).mp h2

/-- the weight of Wilson's law is reached -/
lemma wilson_reached (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β) :
    Reached fun u ↦ Real.exp (β * L.carrier.wilsonPlaq u) := reached_wilson L.carrier.rep hβ

/-- the sides `2 ^ n * N` pass every bound -/
lemma tendsto_two_pow_mul (N : ℕ) [NeZero N] : Tendsto (fun n : ℕ ↦ 2 ^ n * N) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos N))) tendsto_id

/-- **ONE CHAIN OF BOXES DECIDES A SETTING.** For every compact simple group, every setting `β ≥ 0`
and every side `N`: there is a cold box at `β` exactly if the sums of the signed moves along the
boxes `2 ^ (n - 1 - k) * N` tend to zero. -/
theorem wilson_cold_iff_chainMove (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] :
    ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β ↔
      Tendsto (fun n : ℕ ↦ chainMove L.carrier.wilsonPlaq β n N) atTop (𝓝 0) := by
  have e (n : ℕ) := chainMove_eq (β := β) L.carrier.continuous_wilsonPlaq
    L.carrier.wilsonPlaq_conj hβ n N
  have hl := wilson_level_tends L hβ N
  constructor
  · rintro ⟨M, hM, h⟩
    have h1 := (level_dies hβ (wilson_reached L hβ) 0
      ⟨M, hM, by rw [levelDefect_zero]; exact h⟩).comp (tendsto_two_pow_mul N)
    have h2 := hl.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [e n, ← levelDefect_zero]
    rfl
  · intro h
    have h2 := hl.sub h
    rw [sub_zero] at h2
    obtain ⟨n, hn⟩ := (h2.eventually_le_const (show (0 : ℝ) < 1 / 80 by norm_num)).exists
    rw [e n, sub_sub_cancel] at hn
    exact ⟨2 ^ n * N, Nat.mul_pos (Nat.two_pow_pos n) (NeZero.pos N), hn⟩

/-- **THE SUMS HAVE A GAP TOO.** Where there is no cold box at `β`, the signed moves along every
chain of boxes add up to at most `levelDefect n N - 31/200`. -/
theorem wilson_chainMove_gap (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β) (n N : ℕ) [NeZero N] :
    chainMove L.carrier.wilsonPlaq β n N ≤
      levelDefect L.carrier.wilsonPlaq β n N - 31 / 200 := by
  by_contra h1
  rw [not_le, chainMove_eq L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj hβ] at h1
  exact h (wilson_box_under_the_mirrors L.carrier.rep hβ
    (Nat.mul_pos (Nat.two_pow_pos n) (NeZero.pos N)) (by
      change swapDefect4D G L.carrier.wilsonPlaq β (2 ^ n * N) < 31 / 200
      linarith)).2

/-- **ALL LEVELS ARE COLD WHEN EACH SIGNED MOVE STAYS ABOVE `-31/200`** in boxes as large as we
like, for every compact simple group and every setting `β ≥ 0`. -/
theorem wilson_cold_levels_of_signedMoves (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ k, ∃ ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N,
      -ℓ ≤ weightedMove L.carrier.wilsonPlaq β k N) :
    ∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect L.carrier.wilsonPlaq β k N ≤ 1 / 80 := by
  refine wilson_cold_levels_mirrors L hβ fun k ↦ ?_
  obtain ⟨ℓ, hℓ, h1⟩ := h k
  refine ⟨1, ℓ, hℓ, h1.mono fun N ⟨i, hN⟩ ↦ ?_⟩
  have h2 := sub_weightedMove (β := β) L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
    hβ k N
  linarith

/-- **COLD BOXES AT SETTINGS BEYOND EVERY BOUND, FROM ONE SIDE OF ONE SIGNED NUMBER A LEVEL.** -/
theorem unboundedCold_of_signedMoves (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∀ k, ∃ ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop,
      ∃ _ : NeZero N, -ℓ ≤ weightedMove L.carrier.wilsonPlaq β k N) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := fun B ↦ by
  obtain ⟨β, hB, hβ, hk⟩ := h B
  obtain ⟨N, hN, h1⟩ := wilson_cold_levels_of_signedMoves L hβ hk 0
  exact ⟨β, hB, N, hN, by rwa [levelDefect_zero] at h1⟩

/-- **WHAT STAYS CONDITIONAL, LEVEL BY LEVEL.** For every compact simple group and every bound `B`
of the settings there is a number `m` of levels, the same for all `0 ≤ β ≤ B`: the levels from `m`
on are cold with no premise. For each of the `m` levels `k < m` the premise is, in this order: one
`ℓ < 31/200`; sides `N` as large as we like; at each such side a continuous `w` on the square of
the seam parameters with mean at most `ℓ`; and for EVERY pair `(τ, u)`, at cofinally many common
numbers of rounds, the four bounds of the grouped returns at that side add up to at most `w τ u`.
Under it there is a cold box at `β`. -/
theorem wilson_cold_of_returns (L : IsCompactConnectedSimpleLieGroup G) {B : ℝ} (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ B →
      (∀ k < m, ∃ ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∃ w : ℝ → ℝ → ℝ,
        Continuous (Function.uncurry w) ∧
        (∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, w τ u) ≤ ℓ ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ r : ℕ in atTop,
          pairBound (levelFun L.carrier.wilsonPlaq β (k + 1)) (levelSet β (k + 1)) N τ u r +
            pairBound (levelFun L.carrier.wilsonPlaq β k) (levelSet β k) (2 * N) τ u r ≤ w τ u) →
      ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β := by
  obtain ⟨m, hm⟩ := wilson_paidTail L hB
  refine ⟨m, fun β hβ hb h ↦ ?_⟩
  have hs := wilson_reached L hβ
  have hcold : ∀ j ≤ m, ∃ M : ℕ, 0 < M ∧
      levelDefect L.carrier.wilsonPlaq β (m - j) M ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := (hm β hβ hb).2.2 0 1
      rw [Finset.range_zero, Finset.sum_empty, zero_div, add_zero, add_zero] at h1
      have h2 := le_abs_self (levelDefect L.carrier.wilsonPlaq β m 1)
      exact ⟨1, one_pos, by rw [Nat.sub_zero]; linarith⟩
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      rw [show m - j = m - (j + 1) + 1 by omega] at h2
      obtain ⟨ℓ, hℓ, h1⟩ := h (m - (j + 1)) (by omega)
      refine level_cold_of_signedMoves L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
        hβ hs _ h2 hℓ ((h1.and_eventually (eventually_ge_atTop 6)).mono fun N hN ↦ ?_)
      obtain ⟨⟨i, w, hw, h3, h4⟩, h6⟩ := hN
      have h5 := signedMove_ge_of_returns L.carrier.continuous_wilsonPlaq
        L.carrier.wilsonPlaq_conj hβ (m - (j + 1)) N h6 hw h4
      exact ⟨i, by linarith⟩
  obtain ⟨N, hN, h1⟩ := hcold m le_rfl
  rw [Nat.sub_self, levelDefect_zero] at h1
  exact ⟨N, hN, h1⟩

/-- **THE CONTROL: ONE SIGNED MOVE STAYS UNDER `-31/200`.** No box is cold at the setting `β`, as
for light at a high setting. Then at one level the signed move is under `-31/200 + ε` in every large
box, for every `ε > 0`. -/
theorem one_signedMove_stays_below [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G (charPlaq G R)) β) :
    ∃ k, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      weightedMove (charPlaq G R) β k (N + 1) ≤ -(31 / 200) + ε := by
  obtain ⟨k, h1, h2⟩ := one_zoom_keeps_thirty_one_two_hundredths R hR hβ h
  refine ⟨k, fun ε hε ↦ ?_⟩
  filter_upwards [(h2.comp (tendsto_add_atTop_nat 1)).eventually_le_const hε] with N hN
  have h3 := h1 (2 * (N + 1)) (by omega)
  have h4 := sub_weightedMove (β := β) (continuous_charPlaq G R) (charPlaq_conj G R) hβ k (N + 1)
  simp only [Function.comp_apply] at hN
  linarith

/-- **THE CONTROL FOR THE PREMISE OF THE GROUPED RETURNS.** No box is cold at the setting `β`, as
for light at a high setting. Then there is a level at which, at every large side, EVERY admissible
`w` has a mean of at least `31/200 - ε`: the premise fails there. So it does not follow from the
projections, the order of the updates and the geometry of the two seams alone, which are the same
for every group. -/
theorem returns_stay_large [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G (charPlaq G R)) β) :
    ∃ k, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ w : ℝ → ℝ → ℝ, Continuous (Function.uncurry w) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ r : ℕ in atTop,
        pairBound (levelFun (charPlaq G R) β (k + 1)) (levelSet β (k + 1)) (N + 1) τ u r +
          pairBound (levelFun (charPlaq G R) β k) (levelSet β k) (2 * (N + 1)) τ u r ≤ w τ u) →
      31 / 200 - ε ≤ ∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, w τ u := by
  obtain ⟨k, hk⟩ := one_signedMove_stays_below R hR hβ h
  refine ⟨k, fun ε hε ↦ ?_⟩
  filter_upwards [hk ε hε, eventually_ge_atTop 5] with N h1 h2 w hw h3
  have h4 := signedMove_ge_of_returns (continuous_charPlaq G R) (charPlaq_conj G R) hβ k (N + 1)
    (by omega) hw h3
  linarith

end

end Aperanton.SignedMoveUnderTheMirrors4D
