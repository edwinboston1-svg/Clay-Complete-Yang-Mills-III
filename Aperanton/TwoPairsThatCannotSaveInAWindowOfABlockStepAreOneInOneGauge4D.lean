/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
/-!
# Two pairs that cannot save in a window of a block step are one, in one gauge

Namespace `Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D`.

## What it binds

One block step of the side `L = 2 ^ J` in SU(2) with frames on a torus of four dimensions: a fine
field `U`, frames `r (y, z)` of the coarse sites at the fine sites near them, and a coarse field
`V`. The energy of a coarse site is that of the plaquettes of its block, `α₁` times the noises of
its coarse links, and `α₂ / L ^ 2` times what its frames are above the least ones.
`CannotSave α₁ α₂ L y₀ m δ U r V` says that no change of the links and frames inside a window of `m`
coarse sites a side lowers its energy by more than `δ`. `turnedField g U` and `turnedFrames g r` are
the field and the frames after the turn `g` of the fine sites.

## What it proves

1. `closing_numbers`: THE SUM OF THE SQUARED CLOSENESS BOUNDS ITSELF: a small multiple of it pays
   for what the exchange gives, so only the remainder is left.
2. `closeSq_sum_le_of`: THE CLOSING INEQUALITY FROM ITS TWO INPUTS, what an exchange pays for the
   plaquettes and the means and what the framed fields cost, each with one number and one remainder.
   The pairs of Wilson's energy and those of the action of a level read it.
3. `closeSq_sum_le`, `closeSq_centre_le`: THE CLOSENESS OF TWO CALM PAIRS at a coarse site at a
   distance `R` from the wall is at most a number for `α₁` and `α₂` times
   `(J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 decay ^ (L R))`, in the square.
4. `two_pairs_one`: TWO PAIRS THAT CANNOT SAVE ARE ONE. There is a number `C` for `α₁` and `α₂`
   alone: if two pairs over one coarse field cannot save more than `δ` in a window, and their
   energies at its coarse sites are at most `e` with `C (J + 1) ^ 6 (e + δ L ^ 2) ≤ 1`, then one
   turn of the fine lattice carries the second pair to the first, up to `s` in the frames and in the
   links of a cube (in the fourth powers), with
   `s ^ 2 ≤ C (J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (C (J + 1) ^ 2)))`.

## The proof

The two pairs exchange a part that is one half at a centre and falls slowly towards the wall.
Neither can save more than `δ`, so what the exchange gives, the differences of the plaquettes and
the gains of the means, is at most the errors, `2 δ` and the cost of the wall. The errors are the
squared closeness times a small number. The closeness is bounded by the gains and by the differences
of the framed fields, and these by the differences of the plaquettes and the gains, because the
frames of either pair cannot be lowered. The sums close on themselves. The proof goes by this
exchange alone, for every choice of the frames.

## The row

`TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D` bounds the energy of
one pair that cannot save, deep in a window. This module compares two such pairs.
`TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D` has the exchange at one coarse
site and the bounds that are summed here.

## The constants at the values the hypotheses force

For `α₁ = α₂ = 1` the number `C` of the proof lies between `10 ^ 124` and `10 ^ 125`, so the
energies `e` have to be below `10 ^ (-125) / (J + 1) ^ 6`. The slope of the parts is
`1 / (30 c ^ 3 (J + 1) ^ 2)` with a number `c` below `6 * 10 ^ 13` for the same `α₁` and `α₂`.
AGAINST THE QUANTITY IT STANDS BESIDE: with `δ = 0` what is left is the wall alone, exponentially
small in the distance from it on the scale `(J + 1) ^ 2`; with `δ > 0` the bound is of use for `δ`
below a power of `1 / (m L)`.

## The controls

A pair and its turn: `g` is the turn and `s = 0` is allowed. The forged claim leaves the turn out of
4: a pair and its turn by a function of the fine sites refute it.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`closing_numbers`; `first_numbers`; `second_numbers`; `third_numbers`; `winSum`; `winSum_nonneg`;
`winSum_mono`; `sum_weight_const_le`; `winSum_le_of`; `winSum_near`; `Ready`; `closeSq`;
`closeSq_nonneg`; `smallNumber`; `partNumber_ge`; `closeSq_le`; `nearPair_crude`; `close_le`;
`nearPair_close`; `paid_le`; `diff_le_of`; `diff_le`; `step_le`; `closeNumber`; `closeNumber_parts`;
`remainder`; `remainder_parts`; `size_window_nonneg`; `closeSq_sum_le_of`; `closeSq_sum_le`;
`closeSq_centre_of`; `closeSq_centre_le`; `sqrt_mul_le_one`; `crude_numbers`; `slope_numbers`;
`decay_pow_le`; `ready_of_small`; `part_of_one`; `wall_slope`; `calm_of_low`; `pairs_numbers`;
`near_of_close`; `near_at_depth`; `two_pairs_one`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L = 2 ^ J` with `J ≥ 1`, windows of `m` coarse sites a side with
`m + 4 ≤ Nc`, every coarse field, every two pairs of a fine field and frames with small energies in
the window; `α₁, α₂ > 0`.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.LeastFramesOnABox4D (size)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBox)
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D

/-! ## Section 1. The closing inequality, in numbers -/

section Numbers

/-- **(1) `closing_numbers`.** THE SUM OF THE SQUARED CLOSENESS BOUNDS ITSELF. The differences of
    the plaquettes and the gains `b + g` are paid by the exchange, the difference `d` of the framed
    fields by them, and the closeness `S` by the gains and the difference; if the small number `ε`
    of the exchange is below the inverse of `10 c ^ 3 j`, only the remainder `ρ` is left. -/
theorem closing_numbers {c j ε b g d S ρ : ℝ} (c1 : 1 ≤ c) (j1 : 1 ≤ j) (b0 : 0 ≤ b) (_ : 0 ≤ g)
    (d0 : 0 ≤ d) (S0 : 0 ≤ S) (ε0 : 0 ≤ ε) (ρ0 : 0 ≤ ρ) (h1 : b + g ≤ c * (ε * S + ρ))
    (h2 : d ≤ c * (b + g + ε * S + ε * (j * d) + ρ)) (h3 : S ≤ c * j * (g + d + ρ))
    (h4 : 10 * (c ^ 3 * j * ε) ≤ 1) : S ≤ 10 * (c ^ 3 * j * ρ) := by
  have c0 : 0 ≤ c := zero_le_one.trans c1
  have j0 : 0 ≤ j := zero_le_one.trans j1
  have q1 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ c1
  have q2 : c ≤ c ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left c1 c0
    rw [mul_one, ← sq] at h5
    exact h5
  have q3 : c ≤ c ^ 3 := by
    have h5 := mul_le_mul_of_nonneg_left q1 c0
    have h6 : c * c ^ 2 = c ^ 3 := by ring
    rw [mul_one, h6] at h5
    exact h5
  obtain ⟨T, hT⟩ : ∃ T, T = ε * S + ρ := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by
    rw [hT]
    exact add_nonneg (mul_nonneg ε0 S0) ρ0
  have hρ : ρ ≤ T := by
    rw [hT]
    exact le_add_of_nonneg_left (mul_nonneg ε0 S0)
  rw [← hT] at h1
  have h5 : c * (ε * (j * d)) ≤ 1 / 10 * d := by
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q3 j0) ε0
    have h7 := mul_le_mul_of_nonneg_right (by linarith only [h4, h6] : c * j * ε ≤ 1 / 10) d0
    have h8 : c * (ε * (j * d)) = c * j * ε * d := by ring
    rw [h8]
    exact h7
  have h6 := mul_le_mul_of_nonneg_right q2 T0
  have h7 : c * (b + g) ≤ c ^ 2 * T := by
    have h8 := mul_le_mul_of_nonneg_left h1 c0
    have h9 : c * (c * T) = c ^ 2 * T := by ring
    rwa [h9] at h8
  have h8 : d ≤ 20 / 9 * (c ^ 2 * T) := by
    have h9 : c * (b + g + ε * S + ε * (j * d) + ρ) =
        c * (b + g) + c * (ε * S + ρ) + c * (ε * (j * d)) := by ring
    rw [h9, ← hT] at h2
    linarith only [h2, h5, h6, h7]
  have h9 := mul_le_mul_of_nonneg_right q1 T0
  have h11 : g + d + ρ ≤ 5 * (c ^ 2 * T) := by
    linarith only [h1, h6, h8, h9, hρ, b0, T0]
  have h12 := mul_le_mul_of_nonneg_left h11 (mul_nonneg c0 j0)
  have h13 : c * j * (5 * (c ^ 2 * T)) = 5 * (c ^ 3 * j * ε) * S + 5 * (c ^ 3 * j * ρ) := by
    rw [hT]
    ring
  have h14 := mul_le_mul_of_nonneg_right h4 S0
  rw [h13] at h12
  linarith only [h3, h12, h14]

theorem first_numbers {α b g X : ℝ} (a0 : 0 < α) (b0 : 0 ≤ b) (g0 : 0 ≤ g)
    (h : b + α * g ≤ X) : b + g ≤ (1 + 1 / α) * X := by
  have h1 : b ≤ X := (le_add_of_nonneg_right (mul_nonneg a0.le g0)).trans h
  have h2 : g ≤ 1 / α * X := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ a0, mul_comm]
    exact (le_add_of_nonneg_left b0).trans h
  rw [add_mul, one_mul]
  exact add_le_add h1 h2

theorem second_numbers {b g d S ρ ε e τ j a k NB NG ND : ℝ} (b0 : 0 ≤ b) (g0 : 0 ≤ g)
    (d0 : 0 ≤ d) (S0 : 0 ≤ S) (ρ0 : 0 ≤ ρ) (ε0 : 0 ≤ ε) (j0 : 0 ≤ j) (a0 : 0 ≤ a) (k0 : 0 ≤ k)
    (τ0 : 0 ≤ τ) (he : e ≤ ε) (hτ : τ ≤ ε) (hj : ε * j ≤ 1) (hB : NB ≤ 81 * (3 * b + ρ))
    (hG : NG ≤ 81 * (3 * g + ρ)) (hD : ND ≤ 81 * (3 * d + ρ))
    (h : d ≤ 640 * NB + 212336640 * (e * S) + a * (72 * NG + 46720000 * (τ * (j * ND))) +
      k * ρ) :
    d ≤ (212544000 + 15137303328 * a + k) * (b + g + ε * S + ε * (j * d) + ρ) := by
  have h1 := mul_le_mul_of_nonneg_right he S0
  have p1 := mul_nonneg ε0 S0
  have p2 := mul_nonneg ε0 (mul_nonneg j0 d0)
  have h2 : τ * (j * ND) ≤ 243 * (ε * (j * d)) + 81 * ρ := by
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD j0) τ0
    have h6 : 0 ≤ j * (81 * (3 * d + ρ)) := mul_nonneg j0 (by linarith only [d0, ρ0])
    have h7 := mul_le_mul_of_nonneg_right hτ h6
    have h8 := mul_le_mul_of_nonneg_right hj ρ0
    have h9 : ε * (j * (81 * (3 * d + ρ))) = 243 * (ε * (j * d)) + 81 * (ε * j * ρ) := by ring
    rw [h9] at h7
    linarith only [h5, h7, h8]
  obtain ⟨T, hT⟩ : ∃ T, T = b + g + ε * S + ε * (j * d) + ρ := ⟨_, rfl⟩
  rw [← hT]
  have h3 : 640 * NB + 212336640 * (e * S) ≤ 212544000 * T := by
    rw [hT]
    linarith only [hB, h1, b0, g0, p1, p2, ρ0]
  have h5 : a * (72 * NG + 46720000 * (τ * (j * ND))) ≤ a * (15137303328 * T) := by
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [hT]
    linarith only [hG, h2, b0, g0, p1, p2, ρ0]
  have h6 : k * ρ ≤ k * T := by
    refine mul_le_mul_of_nonneg_left ?_ k0
    rw [hT]
    linarith only [b0, g0, p1, p2]
  have h7 : (212544000 + 15137303328 * a + k) * T =
      212544000 * T + a * (15137303328 * T) + k * T := by ring
  rw [h7]
  linarith only [h, h3, h5, h6]

theorem third_numbers {g d S ρ j x ND : ℝ} (g0 : 0 ≤ g) (d0 : 0 ≤ d) (ρ0 : 0 ≤ ρ) (j1 : 1 ≤ j)
    (hS : S ≤ 625 * (3 * x + 471 * ρ))
    (hx : x ≤ 128 * g + 1440000 * (j * d) + 1440000 * (j * ND))
    (hD : ND ≤ 81 * (3 * d + ρ)) : S ≤ 1000000000000 * j * (g + d + ρ) := by
  have j0 : 0 ≤ j := zero_le_one.trans j1
  have h1 := mul_le_mul_of_nonneg_left hD j0
  have h2 : j * (81 * (3 * d + ρ)) = 243 * (j * d) + 81 * (j * ρ) := by ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right j1 g0
  have h5 := mul_le_mul_of_nonneg_right j1 ρ0
  have h6 := mul_nonneg j0 d0
  have h7 : 1000000000000 * j * (g + d + ρ) = 1000000000000 * (j * g) +
      1000000000000 * (j * d) + 1000000000000 * (j * ρ) := by ring
  rw [h7]
  linarith only [hS, hx, h1, h3, h5, h6, g0, ρ0]

end Numbers

/-! ## Section 2. Weighted sums over the window -/

section Sums

variable {Nc : Fin 4 → ℕ} {L m R n : ℕ} {κ x F₁ : ℝ} {y₀ : Site4D Nc} {b₀ c₀ : Pt}
  {F G : Site4D Nc → ℝ}

/-- **(2) `winSum`.** The sum of a function of the coarse sites over the inner window, with the
    weight of the exchange. -/
def winSum (κ : ℝ) (L m : ℕ) (y₀ : Site4D Nc) (b₀ : Pt) (F : Site4D Nc → ℝ) : ℝ :=
  ∑ c ∈ Win 6 (m - 6), swapWeight κ L m y₀ b₀ c * F (pt y₀ c)

theorem winSum_nonneg (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (F0 : ∀ y, 0 ≤ F y) :
    0 ≤ winSum κ L m y₀ b₀ F :=
  sum_nonneg fun c _ ↦ mul_nonneg (swapWeight_nonneg k0 k1 hL c) (F0 _)

theorem winSum_mono (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L)
    (h : ∀ c ∈ Win 6 (m - 6), F (pt y₀ c) ≤ G (pt y₀ c)) :
    winSum κ L m y₀ b₀ F ≤ winSum κ L m y₀ b₀ G :=
  sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (h c hc) (swapWeight_nonneg k0 k1 hL c)

theorem sum_weight_const_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (x0 : 0 ≤ x) :
    ∑ c ∈ Win 6 (m - 6), swapWeight κ L m y₀ b₀ c * x ≤ (m : ℝ) ^ 4 * x := by
  refine (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
    ((swapWeight_le k0 k1 hL c).trans ((placePart_bounds k0 k1 hL _).2.trans
      (by norm_num : (1 : ℝ) / 2 ≤ 1))) x0).trans ?_
  rw [sum_const, nsmul_eq_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (card_inner_le m) x0

/-- **(2) `winSum_le_of`.** A bound by four functions and a constant, summed over the window. -/
theorem winSum_le_of (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (x0 : 0 ≤ x) {a₁ a₂ a₃ a₄ : ℝ}
    {F₁ F₂ F₃ F₄ : Site4D Nc → ℝ}
    (h : ∀ c ∈ Win 6 (m - 6), F (pt y₀ c) ≤ a₁ * F₁ (pt y₀ c) + a₂ * F₂ (pt y₀ c) +
      a₃ * F₃ (pt y₀ c) + a₄ * F₄ (pt y₀ c) + x) :
    winSum κ L m y₀ b₀ F ≤ a₁ * winSum κ L m y₀ b₀ F₁ + a₂ * winSum κ L m y₀ b₀ F₂ +
      a₃ * winSum κ L m y₀ b₀ F₃ + a₄ * winSum κ L m y₀ b₀ F₄ + (m : ℝ) ^ 4 * x := by
  have h1 := sum_le_sum fun c hc ↦
    mul_le_mul_of_nonneg_left (h c hc) (swapWeight_nonneg (m := m) (y₀ := y₀) (b₀ := b₀) k0 k1 hL c)
  have h2 : ∑ c ∈ Win 6 (m - 6), swapWeight κ L m y₀ b₀ c * (a₁ * F₁ (pt y₀ c) +
      a₂ * F₂ (pt y₀ c) + a₃ * F₃ (pt y₀ c) + a₄ * F₄ (pt y₀ c) + x) =
        a₁ * winSum κ L m y₀ b₀ F₁ + a₂ * winSum κ L m y₀ b₀ F₂ + a₃ * winSum κ L m y₀ b₀ F₃ +
          a₄ * winSum κ L m y₀ b₀ F₄ + ∑ c ∈ Win 6 (m - 6), swapWeight κ L m y₀ b₀ c * x := by
    unfold winSum
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [h2] at h1
  exact h1.trans (add_le_add le_rfl (sum_weight_const_le k0 k1 hL x0))

/-- **(2) `winSum_near`.** The sum over the neighbours, summed over the window. -/
theorem winSum_near (hn : n ≤ 2) (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hL : 0 < L)
    (hm : ∀ μ, m + 4 ≤ Nc μ) (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (F0 : ∀ y, 0 ≤ F y)
    (F₁0 : 0 ≤ F₁) (hF : ∀ c ∈ Win 4 (m - 4), F (pt y₀ c) ≤ F₁) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (nearSum n F) ≤ (2 * (n : ℝ) + 1) ^ 4 *
      (3 * winSum κ L m y₀ (fun i ↦ L * c₀ i) F +
        (m : ℝ) ^ 4 * (1 / 2 * decay κ L ^ (L * R) * F₁)) := by
  have k2 : κ ≤ 1 := k1.trans (by norm_num)
  exact sum_weight_nearSum_le hn (fun c ↦ swapWeight_nonneg k0 k2 hL c) F0
    (mul_nonneg (by norm_num) (pow_nonneg (decay_facts k0 k2 hL).1.le _)) F₁0 hF
      (fun c hc c' hc' h ↦ swapWeight_beside k0 k1 hL hm hc hc' h)
        fun c hc c' hc' h ↦ swapWeight_rim k0 k2 hL hm hc₀ hc hc' h

end Sums

/-! ## Section 3. The closeness of two pairs at the sites of the window -/

section Closeness

variable {Nf Nc : Fin 4 → ℕ} {L J m R : ℕ} {y₀ : Site4D Nc} {c c₀ : Pt}
  {α₁ α₂ δ e σ κ s₁ : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- **(3) `Ready`.** THE NUMBERS OF AN EXCHANGE of two calm pairs in one gauge: `κ` is the slope of
    the parts, `s₁` the crude closeness of the pairs in the window. -/
structure Ready (α₁ α₂ : ℝ) (L J m : ℕ) (y₀ : Site4D Nc) (δ e σ κ s₁ : ℝ)
    (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) : Prop where
  pairs : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V
  two : 2 ≤ L
  k0 : 0 < κ
  k1 : κ ≤ 1 / 2
  gauge : InGauge L r₁ r₂
  crude : 625 * (2048 * (slipNumber α₁ α₂ * e) + 17280000 * (((J : ℝ) + 1) ^ 2 * σ)) ≤ s₁ ^ 2
  s0 : 0 ≤ s₁
  s1 : 500 * s₁ ≤ 1 / 2
  q1 : partNumber α₁ α₂ * e ≤ 1
  low : 162 * e + 419904 * (500 * s₁) ^ 2 ≤ 1 / 100000000

/-- **(3) `closeSq`.** The square of the closeness of two pairs at a coarse site. -/
def closeSq (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) :
    Site4D Nc → ℝ := nearSum 2 (stepBound J L U₁ U₂ r₁ r₂)

theorem closeSq_nonneg (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ closeSq J L U₁ U₂ r₁ r₂ y :=
  nearSum_nonneg (fun y ↦ stepBound_nonneg J L U₁ U₂ r₁ r₂ y) y

/-- The small number of the exchange. -/
def smallNumber (α₁ α₂ e κ s₁ : ℝ) : ℝ := √(partNumber α₁ α₂ * e) + κ + 500 * s₁

theorem partNumber_ge (a₁ : 0 < α₁) (a₂ : 0 < α₂) (e0 : 0 ≤ e) (q1 : partNumber α₁ α₂ * e ≤ 1) :
    0 ≤ partNumber α₁ α₂ * e ∧ e ≤ √(partNumber α₁ α₂ * e) ∧ e / α₁ ≤ √(partNumber α₁ α₂ * e) := by
  have h1 : partNumber α₁ α₂ * e = e + e / α₁ + (87480 + 1 / α₂) * e := by
    unfold partNumber
    ring
  have h2 : 0 ≤ e / α₁ := div_nonneg e0 a₁.le
  have h3 : 0 ≤ (87480 + 1 / α₂) * e :=
    mul_nonneg (add_nonneg (by norm_num) (one_div_pos.mpr a₂).le) e0
  have h0 : 0 ≤ partNumber α₁ α₂ * e := by
    rw [h1]
    exact add_nonneg (add_nonneg e0 h2) h3
  have h5 : partNumber α₁ α₂ * e ≤ √(partNumber α₁ α₂ * e) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_of_le_one_right h0 q1
  refine ⟨h0, ?_, ?_⟩
  · linarith only [h1, h2, h3, h5]
  · linarith only [h1, e0, h3, h5]

variable [∀ μ, NeZero (Nc μ)]

/-- The crude bound of the closeness. -/
theorem closeSq_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (hc : c ∈ Win 4 (m - 4)) :
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c) ≤ s₁ ^ 2 := by
  have h1 := mem_win.mp hc 0
  refine (nearSum_le (n := 2) (B := 2048 * (slipNumber α₁ α₂ * e) +
    17280000 * (((J : ℝ) + 1) ^ 2 * σ)) fun y' hy' ↦ ?_).trans (le_trans (le_of_eq ?_) Q.crude)
  · obtain ⟨c', hc', rfl, -⟩ := within_win (by norm_num) hc hy'
    exact stepBound_at_le Q.pairs (win_mono (by norm_num) (by omega) hc')
  · norm_num

/-- The pairs are near one another in the whole window, by the crude number. -/
theorem nearPair_crude (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 4 (m - 4)) : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s₁ := by
  have h1 := Q.s1
  have h2 := Q.s0
  exact nearPair_at Q.pairs hc (closeSq_le Q hc) h2 (by linarith only [h1, h2])

theorem close_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (hc : c ∈ Win 4 (m - 4)) :
    √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) ≤ s₁ :=
  Real.sqrt_le_iff.mpr ⟨Q.s0, closeSq_le Q hc⟩

/-- **(3) `nearPair_close`.** The pairs are near one another by their own closeness. -/
theorem nearPair_close (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 4 (m - 4)) :
    NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) (√(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) := by
  have h1 := Q.s1
  have h2 := Q.s0
  have h3 := close_le Q hc
  exact nearPair_at Q.pairs hc (Real.sq_sqrt (closeSq_nonneg J L U₁ U₂ r₁ r₂ _)).ge
    (Real.sqrt_nonneg _) (by linarith only [h1, h2, h3])

/-! ## Section 4. The three inequalities -/

/-- **(4) `paid_le`.** WHAT THE EXCHANGE PAYS over the window: the differences of the plaquettes and
    the gains of the means are at most the closeness times the small number, what the pairs can
    save, and the walls of the window. -/
theorem paid_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) +
        α₁ * winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) ≤
      500000 * (10368 + 24000 * α₁ + 600000 * α₂) * (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) + 4 * δ +
          16 * (256 + 24 * α₁ + 5184 * α₂) *
            ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) := by
  have P := Q.pairs
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have hL := pairs_side P
  have C0 : 0 ≤ 10368 + 24000 * α₁ + 600000 * α₂ := by
    have h1 := P.a₁
    have h2 := P.a₂
    linarith only [h1, h2]
  have inn : ∀ c ∈ Win 6 (m - 6), c ∈ Win 4 (m - 4) := fun c hc ↦
    win_mono (by norm_num) (by omega) hc
  have h1 := exchange_in_window P.a₁.le P.a₂.le Q.k0 k2 hL P.grid P.room hc₀ P.first.save
    P.second.save (G := fun c ↦ 1 / 2 * swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
      (blockGap L U₁ U₂ (pt y₀ c) + α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c)))
    (E := fun c ↦ (10368 + 24000 * α₁ + 600000 * α₂) *
      (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
        (500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) ^ 2 *
          (√(partNumber α₁ α₂ * e) + κ + 500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))))
    fun c hc ↦ exchange_at P Q.two Q.k0 Q.k1 Q.gauge (fun c' hc' ↦ nearPair_crude Q hc') Q.s1
      Q.q1 Q.low hc (nearPair_close Q (inn c hc)) (close_le Q (inn c hc))
  have h2 : ∑ c ∈ Win 6 (m - 6), 1 / 2 * swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
      (blockGap L U₁ U₂ (pt y₀ c) + α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c)) =
        1 / 2 * (winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) +
          α₁ * winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂)) := by
    unfold winSum
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  have h3 : ∑ c ∈ Win 6 (m - 6), (10368 + 24000 * α₁ + 600000 * α₂) *
      (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
        (500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) ^ 2 *
          (√(partNumber α₁ α₂ * e) + κ + 500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) ≤
        250000 * (10368 + 24000 * α₁ + 600000 * α₂) * (smallNumber α₁ α₂ e κ s₁ *
          winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) := by
    unfold winSum
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun c hc ↦ ?_
    have w0 := swapWeight_nonneg (m := m) (y₀ := y₀) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL c
    have n0 := closeSq_nonneg J L U₁ U₂ r₁ r₂ (pt y₀ c)
    have h5 : (500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) ^ 2 =
        250000 * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c) := by
      rw [mul_pow, Real.sq_sqrt n0]
      norm_num
    have h6 : √(partNumber α₁ α₂ * e) + κ + 500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) ≤
        smallNumber α₁ α₂ e κ s₁ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (close_le Q (inn c hc)) (by norm_num))
    rw [h5]
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6
      (mul_nonneg w0 (mul_nonneg (by norm_num) n0 :
        0 ≤ 250000 * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) C0
    refine h7.trans (le_of_eq ?_)
    ring
  rw [h2] at h1
  have h5 : 2 * (m : ℝ) ^ 4 * ((256 + 24 * α₁ + 5184 * α₂) *
      ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R)))) = 8 * (256 + 24 * α₁ + 5184 * α₂) *
        ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) := by ring
  rw [h5] at h1
  linarith only [h1, h3]

omit [∀ μ, NeZero (Nc μ)] in
/-- **(4) `diff_le_of`.** The differences of the framed fields over the window, from their bound at
    the coarse sites with any number `d` for what the pairs can save. -/
theorem diff_le_of (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (b₀ : Pt) {d : ℝ}
    (d0 : 0 ≤ d) (h : ∀ c ∈ Win 6 (m - 6), fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) ≤
      640 * nearSum 1 (blockGap L U₁ U₂) (pt y₀ c) +
        212336640 * (e * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) + 3840 * (α₁ / α₂) ^ 2 *
          (72 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 46720000 * (e / α₁ *
            (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c)))) +
              7464960 * (1 + α₁ / α₂) * (L : ℝ) ^ 4 * (d * ((L : ℝ) ^ 2 / α₂))) :
    winSum κ L m y₀ b₀ (fieldDiff L U₁ U₂ r₁ r₂) ≤
      640 * winSum κ L m y₀ b₀ (nearSum 1 (blockGap L U₁ U₂)) +
        212336640 * (e * winSum κ L m y₀ b₀ (closeSq J L U₁ U₂ r₁ r₂)) +
          3840 * (α₁ / α₂) ^ 2 *
            (72 * winSum κ L m y₀ b₀ (nearSum 1 (siteGain L U₁ U₂ r₁ r₂)) + 46720000 * (e / α₁ *
              (((J : ℝ) + 1) ^ 2 * winSum κ L m y₀ b₀ (nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))))) +
                7464960 * (1 + α₁ / α₂) / α₂ * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d)) := by
  have P := Q.pairs
  have hL := pairs_side P
  have x0 : 0 ≤ 7464960 * (1 + α₁ / α₂) * (L : ℝ) ^ 4 * (d * ((L : ℝ) ^ 2 / α₂)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (div_pos P.a₁ P.a₂).le)) (pow_nonneg (Nat.cast_nonneg L) 4))
        (mul_nonneg d0 (div_nonneg (sq_nonneg _) P.a₂.le))
  have h1 := winSum_le_of (m := m) (y₀ := y₀) (b₀ := b₀) (F := fieldDiff L U₁ U₂ r₁ r₂)
    (a₁ := 640) (a₂ := 212336640 * e) (a₃ := 3840 * (α₁ / α₂) ^ 2 * 72)
    (a₄ := 3840 * (α₁ / α₂) ^ 2 * (46720000 * (e / α₁ * ((J : ℝ) + 1) ^ 2)))
    (F₁ := nearSum 1 (blockGap L U₁ U₂)) (F₂ := closeSq J L U₁ U₂ r₁ r₂)
    (F₃ := nearSum 1 (siteGain L U₁ U₂ r₁ r₂)) (F₄ := nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))
    Q.k0 (Q.k1.trans (by norm_num)) hL x0 fun c hc ↦ (h c hc).trans (le_of_eq (by ring))
  refine h1.trans (le_of_eq ?_)
  ring

/-- **(4) `diff_le`.** The differences of the framed fields over the window. -/
theorem diff_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (b₀ : Pt) :
    winSum κ L m y₀ b₀ (fieldDiff L U₁ U₂ r₁ r₂) ≤
      640 * winSum κ L m y₀ b₀ (nearSum 1 (blockGap L U₁ U₂)) +
        212336640 * (e * winSum κ L m y₀ b₀ (closeSq J L U₁ U₂ r₁ r₂)) +
          3840 * (α₁ / α₂) ^ 2 *
            (72 * winSum κ L m y₀ b₀ (nearSum 1 (siteGain L U₁ U₂ r₁ r₂)) + 46720000 * (e / α₁ *
              (((J : ℝ) + 1) ^ 2 * winSum κ L m y₀ b₀ (nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))))) +
                7464960 * (1 + α₁ / α₂) / α₂ * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ)) := by
  refine diff_le_of Q b₀ Q.pairs.d0 fun c hc ↦ ?_
  have c1 : c ∈ Win 4 (m - 4) := win_mono (by norm_num) (by omega) hc
  have h2 := fieldDiff_at Q.pairs Q.gauge c1 (nearPair_close Q c1)
  rwa [Real.sq_sqrt (closeSq_nonneg J L U₁ U₂ r₁ r₂ _)] at h2

omit [∀ μ, NeZero (Nc μ)] in
/-- **(4) `step_le`.** The sum of `stepBound` over the window. -/
theorem step_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (b₀ : Pt) :
    winSum κ L m y₀ b₀ (stepBound J L U₁ U₂ r₁ r₂) ≤
      128 * winSum κ L m y₀ b₀ (siteGain L U₁ U₂ r₁ r₂) +
        1440000 * (((J : ℝ) + 1) ^ 2 * winSum κ L m y₀ b₀ (fieldDiff L U₁ U₂ r₁ r₂)) +
          1440000 * (((J : ℝ) + 1) ^ 2 *
            winSum κ L m y₀ b₀ (nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))) := by
  have P := Q.pairs
  have h1 := winSum_le_of (m := m) (y₀ := y₀) (b₀ := b₀) (F := stepBound J L U₁ U₂ r₁ r₂)
    (a₁ := 128) (a₂ := 1440000 * ((J : ℝ) + 1) ^ 2) (a₃ := 1440000 * ((J : ℝ) + 1) ^ 2) (a₄ := 0)
    (F₁ := siteGain L U₁ U₂ r₁ r₂) (F₂ := fieldDiff L U₁ U₂ r₁ r₂)
    (F₃ := nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂)) (F₄ := siteGain L U₁ U₂ r₁ r₂)
    Q.k0 (Q.k1.trans (by norm_num)) (pairs_side P) le_rfl fun c _ ↦ by
      have h2 : ∑ ν, (fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) +
          fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D (pt y₀ c) ν)) ≤
            4 * (fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) +
              nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c)) := by
        refine (sum_le_sum fun ν _ ↦ add_le_add le_rfl (le_nearSum
          (fun y ↦ fieldDiff_nonneg L U₁ U₂ r₁ r₂ y) (within_shift (pt y₀ c) ν))).trans
            (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 360000 * ((J : ℝ) + 1) ^ 2)
      unfold stepBound
      linarith only [h3]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **(4) `closeNumber`.** The number of the closing inequality, for `α₁` and `α₂` alone. -/
def closeNumber (α₁ α₂ : ℝ) : ℝ :=
  1000000000000 + (1 + 1 / α₁) * (500000 * (10368 + 24000 * α₁ + 600000 * α₂) + 4 +
    16 * (256 + 24 * α₁ + 5184 * α₂)) + (212544000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) +
      7464960 * (1 + α₁ / α₂) / α₂)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem closeNumber_parts (a₁ : 0 < α₁) (a₂ : 0 < α₂) :
    0 ≤ 500000 * (10368 + 24000 * α₁ + 600000 * α₂) + 4 + 16 * (256 + 24 * α₁ + 5184 * α₂) ∧
      0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ ∧ 1000000000000 ≤ closeNumber α₁ α₂ ∧
        (1 + 1 / α₁) * (500000 * (10368 + 24000 * α₁ + 600000 * α₂) + 4 +
          16 * (256 + 24 * α₁ + 5184 * α₂)) ≤ closeNumber α₁ α₂ ∧
            212544000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) +
              7464960 * (1 + α₁ / α₂) / α₂ ≤ closeNumber α₁ α₂ := by
  have h1 : 0 ≤ 500000 * (10368 + 24000 * α₁ + 600000 * α₂) + 4 +
      16 * (256 + 24 * α₁ + 5184 * α₂) := by linarith only [a₁, a₂]
  have h2 : 0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ := div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg zero_le_one (div_pos a₁ a₂).le)) a₂.le
  have h3 := mul_nonneg (add_nonneg zero_le_one (one_div_pos.mpr a₁).le) h1
  have h5 := sq_nonneg (α₁ / α₂)
  unfold closeNumber
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · linarith only [h2, h3, h5]
  · linarith only [h2, h5]
  · linarith only [h3]

/-- **(4) `remainder`.** What is left of the closeness: what the pairs can save, and the wall of the
    window at the distance `R`. -/
def remainder (κ : ℝ) (L m R : ℕ) (δ : ℝ) : ℝ :=
  (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * decay κ L ^ (L * R))

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem remainder_parts {q : ℝ} (hL : 1 ≤ L) (hm : 1 ≤ m) (d0 : 0 ≤ δ) (q0 : 0 ≤ q) :
    δ ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * q) ∧
      (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ) ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * q) ∧
        (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * q) ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * q) ∧
          (m : ℝ) ^ 4 * q ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * q) := by
  have l1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have m1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hm)
  have m0 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := zero_le_one.trans m1
  have p1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 6) l1) d0
  have p2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) l1) q0
  have q1 : 0 ≤ (L : ℝ) ^ 6 * δ := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 6) d0
  have q2 : 0 ≤ (L : ℝ) ^ 4 * q := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4) q0
  rw [one_mul] at p1 p2
  refine ⟨?_, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right q2) m0,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left q1) m0,
      mul_le_mul_of_nonneg_left (p2.trans (le_add_of_nonneg_left q1)) m0⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m1 (add_nonneg q1 q2))
  linarith only [p1, q2]

omit [∀ μ, NeZero (Nc μ)] in
theorem size_window_nonneg (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 2 (m - 1)) : 0 ≤ σ := by
  have h1 := fieldDiff_at_le P hc
  have h2 := fieldDiff_nonneg L U₁ U₂ r₁ r₂ (pt y₀ c)
  linarith only [h1, h2]

/-- **(4) `closeSq_sum_le_of`.** THE CLOSING INEQUALITY from its two inputs: what an exchange pays
    for the plaquettes and the means, and what the framed fields cost, each with a number at most
    `C` and one remainder `ρ`. If the small number of the exchange is below a power of the inverse
    of `C`, the weighted sum of the squared closeness over the window is at most a number times the
    remainder. -/
theorem closeSq_sum_le_of (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) {C ρ k : ℝ} (c1 : 1000000000000 ≤ C) (ρ0 : 0 ≤ ρ)
    (ρ4 : (m : ℝ) ^ 4 * decay κ L ^ (L * R) ≤ ρ) (k0 : 0 ≤ k)
    (c3 : 212544000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) + k ≤ C)
    (paid : winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) +
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) ≤
      C * (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) + ρ))
    (cost : winSum κ L m y₀ (fun i ↦ L * c₀ i) (fieldDiff L U₁ U₂ r₁ r₂) ≤
      640 * winSum κ L m y₀ (fun i ↦ L * c₀ i) (nearSum 1 (blockGap L U₁ U₂)) +
        212336640 * (e * winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) +
          3840 * (α₁ / α₂) ^ 2 * (72 * winSum κ L m y₀ (fun i ↦ L * c₀ i)
            (nearSum 1 (siteGain L U₁ U₂ r₁ r₂)) + 46720000 * (e / α₁ * (((J : ℝ) + 1) ^ 2 *
              winSum κ L m y₀ (fun i ↦ L * c₀ i) (nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))))) + k * ρ)
    (hs : 10 * (C ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) ≤
      10 * (C ^ 3 * ((J : ℝ) + 1) ^ 2 * ρ) := by
  have P := Q.pairs
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have hL := pairs_side P
  have w1 := mem_win.mp hc₀ 0
  have cen : c₀ ∈ Win 2 (m - 1) := win_mono (by omega) (by omega) hc₀
  have σ0 := size_window_nonneg P cen
  obtain ⟨n0, n1, n2⟩ := partNumber_ge P.a₁ P.a₂ P.e0 Q.q1
  have s0 := Q.s0
  have κ0 := Q.k0.le
  have he : e ≤ smallNumber α₁ α₂ e κ s₁ := by
    unfold smallNumber
    linarith only [n1, s0, κ0]
  have hτ : e / α₁ ≤ smallNumber α₁ α₂ e κ s₁ := by
    unfold smallNumber
    linarith only [n2, s0, κ0]
  have ε0 := P.e0.trans he
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have j1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hJ])
  have c4 : 1 ≤ C := le_trans (by norm_num) c1
  have hj : smallNumber α₁ α₂ e κ s₁ * ((J : ℝ) + 1) ^ 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) c4)
      (mul_nonneg ε0 (zero_le_one.trans j1))
    have h2 : C ^ 3 * (smallNumber α₁ α₂ e κ s₁ * ((J : ℝ) + 1) ^ 2) =
        C ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁ := by ring
    have h3 := mul_nonneg ε0 (zero_le_one.trans j1)
    rw [h2, one_mul] at h1
    linarith only [h1, h3, hs]
  -- the sums over neighbours
  have near : ∀ F : Site4D Nc → ℝ, (∀ y, 0 ≤ F y) → (∀ c ∈ Win 4 (m - 4), F (pt y₀ c) ≤ 1) →
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (nearSum 1 F) ≤
        81 * (3 * winSum κ L m y₀ (fun i ↦ L * c₀ i) F + ρ) := fun F F0 hF ↦ by
    have h1 := winSum_near (n := 1) one_le_two Q.k0 Q.k1 hL P.room hc₀ F0 zero_le_one hF
    have h2 : (2 * ((1 : ℕ) : ℝ) + 1) ^ 4 = 81 := by norm_num
    have h3 : (m : ℝ) ^ 4 * (1 / 2 * decay κ L ^ (L * R) * 1) =
        1 / 2 * ((m : ℝ) ^ 4 * decay κ L ^ (L * R)) := by ring
    rw [h2, h3] at h1
    linarith only [h1, ρ4, ρ0]
  have w4 : ∀ c ∈ Win 4 (m - 4), c ∈ Win 2 (m - 1) := fun c hc ↦
    win_mono (by norm_num) (by omega) hc
  have hB := near (blockGap L U₁ U₂) (fun y ↦ blockGap_nonneg L U₁ U₂ y) fun c hc ↦ by
    have h1 := blockGap_at_le P (win_mono (by norm_num) (by omega) hc)
    have h2 := P.e1
    linarith only [h1, h2]
  have hG := near (siteGain L U₁ U₂ r₁ r₂) (fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y) fun c hc ↦ by
    have h1 := siteGain_at_le P (w4 c hc)
    have h2 := P.e2
    linarith only [h1, h2]
  have hD := near (fieldDiff L U₁ U₂ r₁ r₂) (fun y ↦ fieldDiff_nonneg L U₁ U₂ r₁ r₂ y)
    fun c hc ↦ by
      have h1 := fieldDiff_at_le P (w4 c hc)
      have h2 := P.s2
      linarith only [h1, h2]
  have hS : winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) ≤
      625 * (3 * winSum κ L m y₀ (fun i ↦ L * c₀ i) (stepBound J L U₁ U₂ r₁ r₂) + 471 * ρ) := by
    have h1 := winSum_near (n := 2) (F := stepBound J L U₁ U₂ r₁ r₂) (F₁ := 471) le_rfl Q.k0 Q.k1
      hL P.room hc₀ (fun y ↦ stepBound_nonneg J L U₁ U₂ r₁ r₂ y) (by norm_num) fun c hc ↦ by
        have h2 := stepBound_at_le P (win_mono (by norm_num) (by omega) hc)
        have h3 := P.e2
        have h5 := pow_le_one₀ (n := 2) (mul_nonneg (mul_nonneg (by norm_num)
          (by linarith only [hJ] : 0 ≤ (J : ℝ) + 1)) (Real.sqrt_nonneg σ)) P.s1
        have h6 : (192 * ((J : ℝ) + 1) * √σ) ^ 2 = 36864 * (((J : ℝ) + 1) ^ 2 * σ) := by
          rw [mul_pow, Real.sq_sqrt σ0]
          ring
        rw [h6] at h5
        linarith only [h2, h3, h5]
    have h2 : (2 * ((2 : ℕ) : ℝ) + 1) ^ 4 = 625 := by norm_num
    have h3 : (m : ℝ) ^ 4 * (1 / 2 * decay κ L ^ (L * R) * 471) =
        471 / 2 * ((m : ℝ) ^ 4 * decay κ L ^ (L * R)) := by ring
    rw [h2, h3] at h1
    refine h1.trans ?_
    linarith only [ρ4, ρ0]
  -- the sums themselves
  have b0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ blockGap_nonneg L U₁ U₂ y
  have g0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y
  have d0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (fieldDiff L U₁ U₂ r₁ r₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ fieldDiff_nonneg L U₁ U₂ r₁ r₂ y
  have S0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y
  have p1 := mul_nonneg ε0 S0
  refine closing_numbers c4 j1 b0 g0 d0 S0 ε0 ρ0 paid ?_ ?_ hs
  · have h3 := second_numbers b0 g0 d0 S0 ρ0 ε0 (zero_le_one.trans j1)
      (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 3840 * (α₁ / α₂) ^ 2) k0
        (div_nonneg P.e0 P.a₁.le) he hτ hj hB hG hD cost
    refine h3.trans (mul_le_mul_of_nonneg_right c3 ?_)
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg b0 g0) p1)
      (mul_nonneg ε0 (mul_nonneg (zero_le_one.trans j1) d0))) ρ0
  · have h1 := third_numbers g0 d0 ρ0 j1 hS (step_le Q fun i ↦ L * c₀ i) hD
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1
      (zero_le_one.trans j1)) (add_nonneg (add_nonneg g0 d0) ρ0))

/-- **(4) `closeSq_sum_le`.** The closing inequality for two pairs that cannot save: the small
    number of the exchange is below a number for `α₁`, `α₂` and the logarithm of the side, and the
    remainder is what the pairs can save and the wall of the window. -/
theorem closeSq_sum_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    (hs : 10 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) ≤
      10 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2 * remainder κ L m R δ) := by
  have P := Q.pairs
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have hL := pairs_side P
  have w1 := mem_win.mp hc₀ 0
  have hm : 1 ≤ m := by omega
  have z0 : 0 ≤ decay κ L ^ (L * R) := pow_nonneg (decay_facts Q.k0 k2 hL).1.le _
  obtain ⟨ρ1, ρ2, ρ3, ρ4⟩ := remainder_parts (L := L) hL hm P.d0 z0
  change δ ≤ remainder κ L m R δ at ρ1
  change _ ≤ remainder κ L m R δ at ρ2
  change _ ≤ remainder κ L m R δ at ρ3
  change _ ≤ remainder κ L m R δ at ρ4
  have ρ0 : 0 ≤ remainder κ L m R δ := P.d0.trans ρ1
  obtain ⟨x0, k0, c1, c2, c3⟩ := closeNumber_parts P.a₁ P.a₂
  have b0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ blockGap_nonneg L U₁ U₂ y
  have g0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y
  have S0 : 0 ≤ winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) :=
    winSum_nonneg Q.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y
  have p1 : 0 ≤ smallNumber α₁ α₂ e κ s₁ *
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) := by
    refine mul_nonneg ?_ S0
    have s0 := Q.s0
    have κ0 := Q.k0.le
    have q0 := Real.sqrt_nonneg (partNumber α₁ α₂ * e)
    unfold smallNumber
    linarith only [s0, κ0, q0]
  refine closeSq_sum_le_of Q hc₀ c1 ρ0 ρ4 k0 c3 ?_ ?_ hs
  · have h1 := paid_le Q hc₀
    have h2 := first_numbers P.a₁ b0 g0 h1
    refine h2.trans ?_
    have h3 : 500000 * (10368 + 24000 * α₁ + 600000 * α₂) * (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) + 4 * δ +
          16 * (256 + 24 * α₁ + 5184 * α₂) *
            ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) ≤
        (500000 * (10368 + 24000 * α₁ + 600000 * α₂) + 4 +
          16 * (256 + 24 * α₁ + 5184 * α₂)) * (smallNumber α₁ α₂ e κ s₁ *
            winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) +
              remainder κ L m R δ) := by
      have t1 := P.a₁.le
      have t2 := P.a₂.le
      have h5 : 0 ≤ 500000 * (10368 + 24000 * α₁ + 600000 * α₂) := by linarith only [t1, t2]
      have h6 : 0 ≤ 16 * (256 + 24 * α₁ + 5184 * α₂) := by linarith only [t1, t2]
      have h7 := mul_le_mul_of_nonneg_left ρ3 h6
      have h8 := mul_nonneg h5 ρ0
      have h9 := mul_nonneg h6 p1
      linarith only [h7, h8, h9, ρ1, p1]
    have h5 := mul_le_mul_of_nonneg_left h3
      (add_nonneg zero_le_one (one_div_pos.mpr P.a₁).le : 0 ≤ 1 + 1 / α₁)
    refine h5.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c2 (add_nonneg p1 ρ0)
  · exact (diff_le Q fun i ↦ L * c₀ i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ρ2 k0))

omit [∀ μ, NeZero (Nc μ)] in
/-- **(4) `closeSq_centre_of`.** The closeness at one coarse site, deep in the window, by the
    weighted sum. -/
theorem closeSq_centre_of (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) {X : ℝ}
    (h : winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) ≤ X) :
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤ 4 * X := by
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have hL := pairs_side Q.pairs
  have hc : c₀ ∈ Win 6 (m - 6) := win_mono (by omega) (by omega) hc₀
  have h2 := single_le_sum (f := fun c ↦ swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) (fun c _ ↦ mul_nonneg (swapWeight_nonneg Q.k0 k2 hL c)
      (closeSq_nonneg J L U₁ U₂ r₁ r₂ _)) hc
  have h3 : 1 / 4 * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) := by
    rw [← swapWeight_centre (κ := κ) (y₀ := y₀) hL Q.pairs.room hc₀]
    exact h2
  linarith only [h, h3]

/-- **(4) `closeSq_centre_le`.** The closeness of the two pairs at one coarse site, deep in the
    window. -/
theorem closeSq_centre_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    (hs : 10 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1) :
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤
      40 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2 * remainder κ L m R δ) := by
  have h1 := closeSq_centre_of Q hc₀ (closeSq_sum_le Q hc₀ hs)
  linarith only [h1]

end Closeness

/-! ## Section 5. The numbers, and the theorem -/

section Final

variable {Nf Nc : Fin 4 → ℕ} {L J m R : ℕ} {y₀ : Site4D Nc} {α₁ α₂ δ e : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

theorem sqrt_mul_le_one {a x : ℝ} (x0 : 0 ≤ x) (h : a ^ 2 * x ≤ 1) : a * √x ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt x0, one_pow]
  exact h

/-- The crude closeness and the small number, in numbers: `t` is the logarithm of the side, `D`
    stands for the third power of the number of the closing inequality times `t ^ 2`. -/
theorem crude_numbers {N Cs M D t x e : ℝ} (N0 : 0 ≤ N) (Cs0 : 0 ≤ Cs) (t1 : 1 ≤ t)
    (e0 : 0 ≤ e) (hx : e ≤ x) (M0 : 0 ≤ M) (hM : M ≤ Cs * (t ^ 2 * x)) {b : ℝ} (b1 : 1 ≤ b)
    (hD : D = b * t ^ 2) (n1 : 32400000000 * (t ^ 6 * x) ≤ 1)
    (n4 : 20995200000000000000 * Cs * (t ^ 6 * x) ≤ 1) (n6 : 900 * b ^ 2 * N * (t ^ 6 * x) ≤ 1)
    (n7 : 225000000 * b ^ 2 * Cs * (t ^ 6 * x) ≤ 1) :
    500 * √M ≤ 1 / 2 ∧ N * e ≤ 1 ∧ 162 * e + 419904 * (500 * √M) ^ 2 ≤ 1 / 100000000 ∧
      30 * D * √(N * e) ≤ 1 ∧ 15000 * D * √M ≤ 1 := by
  have x0 : 0 ≤ x := e0.trans hx
  have t0 : 0 ≤ t := zero_le_one.trans t1
  have q1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 6) t1) x0
  have q2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 6)) x0
  have q3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (by norm_num : 4 ≤ 6)) x0
  rw [one_mul] at q1
  have b2 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ b1
  have M1 : M ≤ Cs * (t ^ 6 * x) := hM.trans (mul_le_mul_of_nonneg_left q2 Cs0)
  have h1 : 20995200000000000000 * M ≤ 1 := by linarith only [M1, n4]
  have h2 : 1000 * √M ≤ 1 := sqrt_mul_le_one M0 (by linarith only [h1, M0])
  have h3 : N * e ≤ N * (t ^ 6 * x) := mul_le_mul_of_nonneg_left (hx.trans q1) N0
  have h5 : N * (t ^ 6 * x) ≤ b ^ 2 * (N * (t ^ 6 * x)) :=
    le_mul_of_one_le_left (mul_nonneg N0 (mul_nonneg (pow_nonneg t0 6) x0)) b2
  have p0 : 0 ≤ N * e := mul_nonneg N0 e0
  refine ⟨by linarith only [h2], ?_, ?_, ?_, ?_⟩
  · have h6 : 900 * b ^ 2 * N * (t ^ 6 * x) = 900 * (b ^ 2 * (N * (t ^ 6 * x))) := by ring
    rw [h6] at n6
    linarith only [n6, h3, h5, p0]
  · rw [mul_pow, Real.sq_sqrt M0]
    linarith only [h1, n1, hx, q1]
  · refine sqrt_mul_le_one p0 ?_
    have h6 : (30 * D) ^ 2 * (N * e) = 900 * b ^ 2 * N * (t ^ 4 * e) := by
      rw [hD]
      ring
    rw [h6]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) n6
    · exact (mul_le_mul_of_nonneg_left hx (pow_nonneg t0 4)).trans q3
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) N0
  · refine sqrt_mul_le_one M0 ?_
    have h6 : (15000 * D) ^ 2 * M = 225000000 * b ^ 2 * (t ^ 4 * M) := by
      rw [hD]
      ring
    have h7 : 225000000 * b ^ 2 * Cs * (t ^ 6 * x) =
        225000000 * b ^ 2 * (t ^ 4 * (Cs * (t ^ 2 * x))) := by ring
    rw [h6]
    rw [h7] at n7
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (pow_nonneg t0 4))
      (mul_nonneg (by norm_num) (sq_nonneg b))).trans n7

/-- The slope of the parts against the number of the closing inequality. -/
theorem slope_numbers {D κ q s : ℝ} (D1 : 1 ≤ D) (hκ : κ = 1 / (30 * D)) (h1 : 30 * D * q ≤ 1)
    (h2 : 15000 * D * s ≤ 1) : 0 < κ ∧ κ ≤ 1 / 2 ∧ 10 * (D * (q + κ + 500 * s)) ≤ 1 := by
  have D0 : 0 < D := lt_of_lt_of_le zero_lt_one D1
  have h3 : D * κ = 1 / 30 := by
    rw [hκ, one_div, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ D0.ne', mul_one, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [hκ]
    exact one_div_pos.mpr (mul_pos (by norm_num) D0)
  · rw [hκ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [D1])
  · have h5 : 10 * (D * (q + κ + 500 * s)) =
        1 / 3 * (30 * D * q) + 10 * (D * κ) + 1 / 3 * (15000 * D * s) := by ring
    rw [h5, h3]
    linarith only [h1, h2]

/-- The wall of the window, by an exponential. -/
theorem decay_pow_le {κ C : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (C0 : 0 < C)
    (hC : 32 ≤ C * κ) (R : ℕ) : decay κ L ^ (L * R) ≤ Real.exp (-((R : ℝ) / C)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : decay κ L ≤ Real.exp (-(κ / (32 * L))) := Real.one_sub_le_exp_neg _
  refine (pow_le_pow_left₀ (decay_facts k0 k1 hL).1.le h1 _).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h2 : ((L * R : ℕ) : ℝ) * -(κ / (32 * L)) = -(R * (κ / 32)) * ((L : ℝ) / L) := by
    push_cast
    ring
  rw [h2, div_self hL'.ne', mul_one]
  refine neg_le_neg ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
  rw [inv_le_iff_one_le_mul₀ C0]
  linarith only [hC]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nc μ)] in
/-- **(5) `ready_of_small`.** Two calm pairs in one gauge, with a small energy, are ready for the
    exchange, with a slope of the parts by any number `C₀ ≥ 1`. -/
theorem ready_of_small {C₀ Cr x : ℝ} (hC₀ : 1 ≤ C₀) (Cr0 : 0 ≤ Cr) (hx : e ≤ x)
    (P : Pairs α₁ α₂ L J m y₀ δ e (Cr * x) U₁ U₂ r₁ r₂ V) (h2 : 2 ≤ L) (hG : InGauge L r₁ r₂)
    (n1 : 32400000000 * (((J : ℝ) + 1) ^ 6 * x) ≤ 1)
    (n4 : 20995200000000000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) *
      (((J : ℝ) + 1) ^ 6 * x) ≤ 1)
    (n6 : 900 * (C₀ ^ 3) ^ 2 * partNumber α₁ α₂ * (((J : ℝ) + 1) ^ 6 * x) ≤ 1)
    (n7 : 225000000 * (C₀ ^ 3) ^ 2 *
      (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) * (((J : ℝ) + 1) ^ 6 * x) ≤ 1) :
    ∃ κ s₁ : ℝ, κ = 1 / (30 * (C₀ ^ 3 * ((J : ℝ) + 1) ^ 2)) ∧
      Ready α₁ α₂ L J m y₀ δ e (Cr * x) κ s₁ U₁ U₂ r₁ r₂ V ∧
        10 * (C₀ ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1 := by
  have b1 : (1 : ℝ) ≤ C₀ ^ 3 := one_le_pow₀ hC₀
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have t1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith only [hJ]
  have u1 := (one_div_pos.mpr P.a₁).le
  have u2 := (one_div_pos.mpr P.a₂).le
  have sl0 : 0 ≤ slipNumber α₁ α₂ := by
    unfold slipNumber
    linarith only [u1, u2]
  have N0 : 0 ≤ partNumber α₁ α₂ := by
    unfold partNumber
    linarith only [u1, u2]
  have x0 : 0 ≤ x := P.e0.trans hx
  have t2 : x ≤ ((J : ℝ) + 1) ^ 2 * x := le_mul_of_one_le_left x0 (one_le_pow₀ t1)
  obtain ⟨M, hM⟩ : ∃ M, M = 625 * (2048 * (slipNumber α₁ α₂ * e) +
      17280000 * (((J : ℝ) + 1) ^ 2 * (Cr * x))) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg sl0 P.e0))
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg Cr0 x0))))
  have M1 : M ≤ 625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr) * (((J : ℝ) + 1) ^ 2 * x) := by
    have h3 := mul_le_mul_of_nonneg_left (hx.trans t2) sl0
    have h5 : 625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr) * (((J : ℝ) + 1) ^ 2 * x) =
        625 * (2048 * (slipNumber α₁ α₂ * (((J : ℝ) + 1) ^ 2 * x)) +
          17280000 * (((J : ℝ) + 1) ^ 2 * (Cr * x))) := by ring
    rw [h5, hM]
    linarith only [h3]
  obtain ⟨g1, g2, g3, g5, g6⟩ := crude_numbers N0
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) sl0)
      (mul_nonneg (by norm_num) Cr0))) t1 P.e0 hx M0 M1 b1 rfl n1 n4 n6 n7
  have D1 : 1 ≤ C₀ ^ 3 * ((J : ℝ) + 1) ^ 2 := one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ t1)
  obtain ⟨k0, k1, k2⟩ := slope_numbers D1 rfl g5 g6
  refine ⟨_, √M, rfl, ⟨P, h2, k0, k1, hG, ?_, Real.sqrt_nonneg M, g1, g2, g3⟩, k2⟩
  rw [Real.sq_sqrt M0, hM]

end Final

/-! ## Section 6. Two pairs that cannot save are one -/

section One

variable {Nf Nc : Fin 4 → ℕ} {L J m R : ℕ} {y₀ : Site4D Nc} {α₁ α₂ δ e σ : ℝ}
  {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

theorem part_of_one {K C X : ℝ} (X0 : 0 ≤ X) (hK : K ≤ C) (hC : C * X ≤ 1) : K * X ≤ 1 :=
  (mul_le_mul_of_nonneg_right hK X0).trans hC

theorem wall_slope {C b j κ : ℝ} (b0 : 0 < b) (j0 : 0 < j) (hκ : κ = 1 / (30 * (b * j)))
    (hC : 960 * b ≤ C) : 32 ≤ C * j * κ := by
  rw [hκ, mul_one_div, le_div_iff₀ (mul_pos (by norm_num) (mul_pos b0 j0))]
  have h1 := mul_le_mul_of_nonneg_right hC j0.le
  linarith only [h1]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nc μ)] in
/-- A pair that cannot save, with small energies, is calm, once the frames of such pairs are known
    to be regular. -/
theorem calm_of_low (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hreg : ∀ y : Site4D Nc, (∀ y', Within 2 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) →
      (∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
        siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) →
          size (cubeBox L) (framedField L U r y) ≤ σ)
    (hs : CannotSave α₁ α₂ L y₀ m δ U r V)
    (hl : ∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ e) :
    Calm α₁ α₂ L m y₀ δ e σ U r V := by
  refine ⟨hs, hl, fun c hc ↦ hreg _ (fun y' hy' ↦ ?_) fun r' hr ↦ ?_⟩
  · have h1 := mem_win.mp hc 0
    obtain ⟨c', hc', rfl, -⟩ := within_win le_rfl hc hy'
    exact hl c' (win_mono (Nat.zero_le _) (by omega) hc')
  · exact siteCost_le_of_cannotSave (fun μ ↦ lt_of_lt_of_le (by omega) (hm μ)) hs hc hr

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The numbers of two calm pairs, from one smallness. -/
theorem pairs_numbers {Cr C x X t : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (Cr0 : 0 ≤ Cr) (e0 : 0 ≤ e)
    (hx : e ≤ x) (t1 : 1 ≤ t) (hX : X = t ^ 6 * x) (hC : C * X ≤ 1) (c1 : 32400000000 ≤ C)
    (c2 : 1024 * slipNumber α₁ α₂ ≤ C) (c3 : 36864 * Cr ≤ C) :
    81 * e ≤ 1 / 200000000 ∧ slipNumber α₁ α₂ * e ≤ 1 / 1024 ∧ 192 * t * √(Cr * x) ≤ 1 ∧
      Cr * x + Cr * x ≤ 1 / 2560 ∧ Cr * e ≤ 1 := by
  have x0 : 0 ≤ x := e0.trans hx
  have q1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 6) t1) x0
  have q2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 6)) x0
  rw [one_mul, ← hX] at q1
  rw [← hX] at q2
  have X0 : 0 ≤ X := x0.trans q1
  have u1 := (one_div_pos.mpr a₁).le
  have u2 := (one_div_pos.mpr a₂).le
  have sl0 : 0 ≤ slipNumber α₁ α₂ := by
    unfold slipNumber
    linarith only [u1, u2]
  have h1 := part_of_one X0 c1 hC
  have h2 := part_of_one X0 c2 hC
  have h3 := part_of_one X0 c3 hC
  have h5 := mul_le_mul_of_nonneg_left (hx.trans q1) sl0
  have h6 := mul_le_mul_of_nonneg_left q1 Cr0
  have h7 := mul_le_mul_of_nonneg_left (hx.trans q1) Cr0
  have h8 := mul_le_mul_of_nonneg_left q2 Cr0
  refine ⟨by linarith only [h1, hx, q1], by linarith only [h2, h5], ?_,
    by linarith only [h3, h6], by linarith only [h3, h7, mul_nonneg Cr0 X0]⟩
  refine sqrt_mul_le_one (mul_nonneg Cr0 x0) ?_
  have h9 : (192 * t) ^ 2 * (Cr * x) = 36864 * (Cr * (t ^ 2 * x)) := by ring
  rw [h9]
  linarith only [h3, h8]

/-- **(6) `near_of_close`.** Two pairs that are ready for the exchange, at a coarse site where the
    square of their closeness is at most `B`: frames and links differ by at most `500` times the
    root of `B`. -/
theorem near_of_close {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    {κ s₁ B : ℝ} (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) {c₀ : Pt}
    (hc : c₀ ∈ Win 4 (m - 4)) (h1 : closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤ B) : ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ 250000 * B ∧
      (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
        ‖quat (r₁ (y', z)) - quat (r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks L (pt y₀ c₀), ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  have P := Q.pairs
  have hn := nearPair_close Q hc
  have n0 := closeSq_nonneg J L U₁ U₂ r₁ r₂ (pt y₀ c₀)
  refine ⟨500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀)),
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_, fun y' z hz hy' ↦ ?_,
      links_near (pairs_side P) P.grid (pairs_four P) Q.gauge hn⟩
  · rw [mul_pow, Real.sq_sqrt n0]
    linarith only [h1]
  · have h2 := frames_near Q.gauge hn hz hy'
    have h3 := Real.sqrt_nonneg (closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀))
    linarith only [h2, h3]

/-- **(6) `near_at_depth`.** Two pairs that are ready for the exchange, at the distance `R` from
    the wall of the window. -/
theorem near_at_depth {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    {κ s₁ C : ℝ} (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hκ : κ = 1 / (30 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2)))
    (hs : 10 * (closeNumber α₁ α₂ ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1)
    (c1 : 960 * closeNumber α₁ α₂ ^ 3 ≤ C) (c2 : 10000000 * closeNumber α₁ α₂ ^ 3 ≤ C) {c₀ : Pt}
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) : ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ +
        (L : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ∧
      (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
        ‖quat (r₁ (y', z)) - quat (r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks L (pt y₀ c₀), ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  have P := Q.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  obtain ⟨-, -, c3, -, -⟩ := closeNumber_parts P.a₁ P.a₂
  have b1 : (1 : ℝ) ≤ closeNumber α₁ α₂ ^ 3 := one_le_pow₀ (le_trans (by norm_num) c3)
  have b0 : 0 < closeNumber α₁ α₂ ^ 3 := lt_of_lt_of_le zero_lt_one b1
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have j0 : 0 < ((J : ℝ) + 1) ^ 2 := pow_pos (by linarith only [hJ]) 2
  have C0 : 0 < C := lt_of_lt_of_le (mul_pos (by norm_num) b0) c1
  have hc : c₀ ∈ Win 4 (m - 4) := win_mono (by omega) (by omega) hc₀
  obtain ⟨s, s0, h1, hf, hl⟩ := near_of_close Q hc (closeSq_centre_le Q hc₀ hs)
  refine ⟨s, s0, ?_, hf, hl⟩
  · have h2 := decay_pow_le Q.k0 k2 hL (mul_pos C0 j0) (wall_slope b0 j0 hκ c1) R
    have q1 : 0 ≤ (L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 * decay κ L ^ (L * R) :=
      add_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 6) P.d0)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4)
          (pow_nonneg (decay_facts Q.k0 k2 hL).1.le _))
    have h3 : remainder κ L m R δ ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ + (L : ℝ) ^ 4 *
        Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2
        (pow_nonneg (Nat.cast_nonneg L) 4))) (pow_nonneg (Nat.cast_nonneg m) 4)
    have h5 : 0 ≤ remainder κ L m R δ := mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) q1
    have h6 := mul_le_mul_of_nonneg_left h3 j0.le
    have h7 := mul_le_mul c2 h6 (mul_nonneg j0.le h5) C0.le
    refine le_trans ?_ h7
    linarith only [h1]

end One

section Statement

/-- **(6) `two_pairs_one`.** TWO PAIRS THAT CANNOT SAVE ARE ONE. There is a number `C` for `α₁` and
    `α₂` alone. Let two pairs of a fine field and frames lie over one coarse field, for a block step
    of the side `L = 2 ^ J`. In a window of `m` coarse sites a side neither can save more than `δ`,
    and their energies at the coarse sites are at most `e`, with
    `C (J + 1) ^ 6 (e + δ L ^ 2) ≤ 1`. Then one turn `g` of the fine lattice carries the second pair
    to the first: at every coarse site at a distance `R` from the wall of the window the frames
    differ by at most `s`, and the links of the cube by at most `s` in the fourth powers, where
    `s ^ 2` is at most `C (J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (C (J + 1) ^ 2)))`. No
    choice of the frames enters. -/
theorem two_pairs_one {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (J L m : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (δ e : ℝ), L = 2 ^ J → 0 < J →
        (∀ μ, Nf μ = L * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ δ → 0 ≤ e →
          C * (((J : ℝ) + 1) ^ 6 * (e + δ * (L : ℝ) ^ 2)) ≤ 1 →
            CannotSave α₁ α₂ L y₀ m δ U₁ r₁ V → CannotSave α₁ α₂ L y₀ m δ U₂ r₂ V →
              (∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) ≤ e) →
                (∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c) ≤ e) →
                  ∃ g : Site4D Nf → SU2Group, ∀ (R : ℕ) (c₀ : Pt),
                    c₀ ∈ Win (7 + R) (m - 7 - R) → ∃ s : ℝ, 0 ≤ s ∧
                      s ^ 2 ≤ C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * δ +
                        (L : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ∧
                      (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
                        ‖quat (r₁ (y', z)) - quat (turnedFrames g r₂ (y', z))‖ ≤ s) ∧
                      ∑ l ∈ cubeLinks L (pt y₀ c₀),
                        ‖quat (U₁ l) - quat (turnedField g U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  obtain ⟨Cr, Cr0, hCr⟩ := exists_regular_const a₁ a₂
  obtain ⟨-, -, c0, -, -⟩ := closeNumber_parts a₁ a₂
  have b1 : (1 : ℝ) ≤ closeNumber α₁ α₂ ^ 3 := one_le_pow₀ (le_trans (by norm_num) c0)
  have b0 : 0 ≤ closeNumber α₁ α₂ ^ 3 := zero_le_one.trans b1
  have u1 := (one_div_pos.mpr a₁).le
  have u2 := (one_div_pos.mpr a₂).le
  have sl0 : 0 ≤ slipNumber α₁ α₂ := by
    unfold slipNumber
    linarith only [u1, u2]
  have N0 : 0 ≤ partNumber α₁ α₂ := by
    unfold partNumber
    linarith only [u1, u2]
  have s0 : 0 ≤ 625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr) := by linarith only [sl0, Cr0]
  have p4 : 0 ≤ 900 * (closeNumber α₁ α₂ ^ 3) ^ 2 * partNumber α₁ α₂ :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) N0
  have p5 : 0 ≤ 225000000 * (closeNumber α₁ α₂ ^ 3) ^ 2 *
      (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) s0
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 32400000000 + 1024 * slipNumber α₁ α₂ + 36864 * Cr +
      20995200000000000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) +
        900 * (closeNumber α₁ α₂ ^ 3) ^ 2 * partNumber α₁ α₂ +
          225000000 * (closeNumber α₁ α₂ ^ 3) ^ 2 *
            (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) +
              10000000 * closeNumber α₁ α₂ ^ 3 := ⟨_, rfl⟩
  have c1 : 32400000000 ≤ C := by linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c2 : 1024 * slipNumber α₁ α₂ ≤ C := by linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c3 : 36864 * Cr ≤ C := by linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c4 : 20995200000000000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) ≤ C := by
    linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c5 : 900 * (closeNumber α₁ α₂ ^ 3) ^ 2 * partNumber α₁ α₂ ≤ C := by
    linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c6 : 225000000 * (closeNumber α₁ α₂ ^ 3) ^ 2 *
      (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) ≤ C := by
    linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c7 : 10000000 * closeNumber α₁ α₂ ^ 3 ≤ C := by
    linarith only [hC, sl0, Cr0, s0, p4, p5, b0]
  have c8 : 960 * closeNumber α₁ α₂ ^ 3 ≤ C := by linarith only [c7, b0]
  refine ⟨C, lt_of_lt_of_le (by norm_num) c1, ?_⟩
  intro J L m Nf Nc _ _ U₁ U₂ r₁ r₂ V y₀ δ e hL hJ hNf hm d0 e0 hX s₁ s₂ l₁ l₂
  have hL0 : 0 < L := by
    rw [hL]
    exact Nat.two_pow_pos J
  have hL2 : 2 ≤ L := by
    rw [hL]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hJ)
  have h4 : ∀ μ, 4 ≤ Nc μ := fun μ ↦ (Nat.le_add_left 4 m).trans (hm μ)
  have t1 : (1 : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hx : e ≤ e + δ * (L : ℝ) ^ 2 := le_add_of_nonneg_right (mul_nonneg d0 (sq_nonneg _))
  have X0 : 0 ≤ ((J : ℝ) + 1) ^ 6 * (e + δ * (L : ℝ) ^ 2) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans t1) 6) (e0.trans hx)
  obtain ⟨m1, m2, m3, m4, m5⟩ := pairs_numbers a₁ a₂ Cr0.le e0 hx t1 rfl hX c1 c2 c3
  obtain ⟨g, hG⟩ := exists_inGauge hL0 hNf r₁ r₂
  have q₁ := calm_of_low hm (fun y h1 h2 ↦
    hCr L Nf Nc U₁ r₁ V y e δ hL0 hNf h4 e0 d0 m5 h1 h2) s₁ l₁
  have q₂ := calm_of_low hm (fun y h1 h2 ↦
    hCr L Nf Nc (turnedField g U₂) (turnedFrames g r₂) V y e δ hL0 hNf h4 e0 d0 m5 h1 h2)
      (cannotSave_turned s₂ g) fun c hc ↦ (siteEnergy_turned g α₁ α₂ L U₂ r₂ V _).le.trans (l₂ c hc)
  obtain ⟨κ, s, hκ, Q, hs⟩ := ready_of_small (le_trans (by norm_num) c0) Cr0.le hx
    ⟨a₁, a₂, hL, hNf, hm, d0, e0, m1, m2, m3, m4, q₁, q₂⟩ hL2 hG (part_of_one X0 c1 hX)
      (part_of_one X0 c4 hX) (part_of_one X0 c5 hX) (part_of_one X0 c6 hX)
  exact ⟨g, fun R c₀ hc₀ ↦ near_at_depth Q hκ hs c8 c7 hc₀⟩

end Statement

end

end Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
