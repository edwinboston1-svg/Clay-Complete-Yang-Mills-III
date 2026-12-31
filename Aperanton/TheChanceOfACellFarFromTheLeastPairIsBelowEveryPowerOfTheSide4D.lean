/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D
/-!
# The chance of a cell far from the least pair is below every power of the side

Namespace `Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D`.

## What it binds

One block step of SU(2) with frames over a held coarse field `V`, on Wilson's weight at the coupling
`κ`: the law of the fine links and the frames with the density of the frames and the coarse links,
and a pull of the sharpness `κ` on every own frame. The side of the blocks is `L = 2 ^ J`, a window
has at most `L ^ D` coarse sites a side, and the plaquettes of `V` in it are at most
`1 / L ^ (2 D + 40)`. The reference `p` is a pair that cannot save `1 / L ^ (4 D + 80)` in the
window and whose own frames are the unit.

## What it proves

1. `reference_in_powers`: every defect of the reference at the coarse places at least `L` inside the
   wall is at most `1 / (2 L ^ 30)`.
2. `chance_far_in_powers`: AT EVERY OUTSIDE all links and frames at these places are within
   `1 / L ^ 33` of the reference, except with a chance of at most `exp (- L)`, for every coupling
   between `L ^ (8 D + 90)` and `exp L`.

## The proof

`exists_doublings`: any number times a power of `J + 1` is at most `2 ^ J` from some `J` on. The
decay from the wall is `θ ^ k` with `k = L / 32`, and the decay of the exchange of two pairs is
`exp (- L / (2 C (J + 1) ^ 2))`; both are below every power of `L`. With `m ^ 4 ≤ L ^ (4 D)` every
condition of the two theorems on a window becomes an inequality between powers of `L`.

## The row

This is the first of the two statements on one ball of cells by which outsides are exchanged across
a clean layer of the coarse field: the cells near the least pair are what stays when all else is
free. The second, the gap of the potential at such cells, asks the same powers of the side.

## The constants at the values the hypotheses force

`J₀` depends on `α₁`, `α₂` and `D` alone. AGAINST THE QUANTITIES THEY STAND BESIDE: the chance
`exp (- L)` is below `L ^ (- (24 D + 51))`, the number of the cells of a window of `L ^ D` coarse
sites a side is at most a fixed power of `L`, and the coupling `L ^ (8 D + 90)` is a fixed power of
the side, so the statement holds for a side that is a small power of the coupling.

## The controls

The coarse field one: the field one with frames one has the energy zero and is the reference. The
forged claim drops the side of the window: without `m ≤ L ^ D` the number of the cells is free.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`exists_doublings`; `side_pow_le_exp`; `exp_neg_mul_pow_le`; `pow_le_exp_gap`; `exists_part`;
`part_le`; `window_pow_le`; `threshold_le`; `saving_le`; `decay_le`; `first_small`; `second_small`;
`third_small`; `reference_in_powers`; `exists_room`; `chance_number_le`; `nearRef_mono`;
`chance_far_in_powers`.

## The domain of the statements

SU(2) in four dimensions; every torus with `Nf = 2 ^ J Nc`, `m + 4 ≤ Nc μ`; every coarse field with
the bound on its plaquettes in the window; every outside `x₀`; every `D`, and `J` from `J₀` on.
-/

set_option autoImplicit false

namespace Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D



noncomputable section

open MeasureTheory
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf cellWeight innerCells)
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D (win_mono)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D (ownFrame held
  TouchedBy)
open Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
  (SmallSite)
open Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
  (NearRef innerSites card_innerSites_le chance_off_reference)
open Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D
  (smallSite_of_cannotSave)

/-! ## 1. The side against powers of the number of its doublings -/

section Growth

/-- A power of the number of the doublings, times any number, is at most the side `2 ^ J` from some
number of doublings on. -/
theorem exists_doublings (A : ℝ) (n : ℕ) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → A * ((J : ℝ) + 1) ^ n ≤ ((2 ^ J : ℕ) : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |A| * 2 ^ n + 1 := ⟨_, rfl⟩
  have B0 : 0 < B := by
    rw [hB]
    positivity
  have h := (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt n
    (one_lt_two : (1 : ℝ) < 2))).2 (1 / B) (one_div_pos.mpr B0)
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max J₁ 1, fun J hJ ↦ ?_⟩
  have j1 : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr ((le_max_right J₁ 1).trans hJ)
  have j2 : (J : ℝ) ^ n / 2 ^ J < 1 / B := hJ₁ J ((le_max_left J₁ 1).trans hJ)
  have j3 : (J : ℝ) ^ n * B < 1 * 2 ^ J := (div_lt_div_iff₀ (pow_pos two_pos J) B0).mp j2
  have j4 : ((J : ℝ) + 1) ^ n ≤ 2 ^ n * (J : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [j1]) n
  have j5 : 0 ≤ (J : ℝ) ^ n := by positivity
  have j6 : A * ((J : ℝ) + 1) ^ n ≤ |A| * (2 ^ n * (J : ℝ) ^ n) :=
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans
      (mul_le_mul_of_nonneg_left j4 (abs_nonneg A))
  have e : |A| * (2 ^ n * (J : ℝ) ^ n) = (J : ℝ) ^ n * B - (J : ℝ) ^ n := by
    rw [hB]
    ring
  rw [e] at j6
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith only [j3, j5, j6]

/-- The side `2 ^ J` is at most `exp J`, and so are its powers. -/
theorem side_pow_le_exp (J n : ℕ) : ((2 ^ J : ℕ) : ℝ) ^ n ≤ Real.exp ((n : ℝ) * J) := by
  have h1 : ((2 ^ J : ℕ) : ℝ) ≤ Real.exp J := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h3 := pow_le_pow_left₀ zero_le_two h2 J
    rw [← Real.exp_nat_mul, mul_one] at h3
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact h3
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n).trans_eq (Real.exp_nat_mul (J : ℝ) n).symm

/-- An exponential whose number is above `n J` pays for the `n`-th power of the side `2 ^ J`. -/
theorem exp_neg_mul_pow_le {J n : ℕ} {y : ℝ} (h : (n : ℝ) * J ≤ y) :
    Real.exp (-y) * ((2 ^ J : ℕ) : ℝ) ^ n ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (side_pow_le_exp J n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith only [h])

/-- A power of a number below one is at most an exponential. -/
theorem pow_le_exp_gap {θ : ℝ} (h0 : 0 ≤ θ) (k : ℕ) : θ ^ k ≤ Real.exp (-((1 - θ) * k)) := by
  have h1 : θ ≤ Real.exp (-(1 - θ)) := by
    have h := Real.add_one_le_exp (-(1 - θ))
    linarith only [h]
  refine (pow_le_pow_left₀ h0 h1 k).trans_eq ?_
  rw [← Real.exp_nat_mul]
  exact congrArg Real.exp (by ring)

/-- The side has a thirty-second part of at least two. -/
theorem exists_part {J : ℕ} (hJ : 6 ≤ J) : ∃ k : ℕ, 2 ^ J = 32 * k ∧ 2 ≤ k := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hJ
  refine ⟨2 ^ (i + 1), ?_, ?_⟩
  · rw [hi, pow_add, pow_add]
    ring
  · rw [pow_succ]
    exact Nat.le_mul_of_pos_left 2 (pow_pos two_pos i)

/-- One part of a number `A` with a lower power of `X` is at most what `A X ^ 6` is. -/
theorem part_le {A P X l : ℝ} {j : ℕ} (hX : 1 ≤ X) (hj : j ≤ 6) (h0 : 0 ≤ P) (hP : P ≤ A)
    (h : A * X ^ 6 ≤ l) : P * X ^ j ≤ l :=
  ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hj) h0).trans
    (mul_le_mul_of_nonneg_right hP (pow_nonneg (zero_le_one.trans hX) 6))).trans h

end Growth

/-! ## 2. The small numbers of a window, as powers of the side -/

section Small

variable {l u m T C X a b c : ℝ} {D : ℕ}

/-- The fourth power of the side of the window as a power of the side of the blocks. -/
theorem window_pow_le (m0 : 0 ≤ m) (h : m ≤ l ^ D) : m ^ 4 ≤ l ^ (4 * D) := by
  refine (pow_le_pow_left₀ m0 h 4).trans_eq ?_
  rw [← pow_mul, mul_comm D 4]

/-- The threshold of the coarse plaquettes in a window. -/
theorem threshold_le (hu : l * u = 1) (u0 : 0 < u) (hm : m ^ 4 ≤ l ^ (4 * D)) :
    (u ^ (2 * D + 40)) ^ 2 * m ^ 4 ≤ u ^ 80 := by
  have h := mul_le_mul_of_nonneg_left hm (pow_nonneg (pow_nonneg u0.le (2 * D + 40)) 2)
  have e : (u ^ (2 * D + 40)) ^ 2 * l ^ (4 * D) = (l * u) ^ (4 * D) * u ^ 80 := by ring
  rwa [e, hu, one_pow, one_mul] at h

/-- The saving in a window. -/
theorem saving_le (hu : l * u = 1) (u0 : 0 < u) (hm : m ^ 4 ≤ l ^ (4 * D)) :
    u ^ (4 * D + 80) * m ^ 4 ≤ u ^ 80 := by
  have h := mul_le_mul_of_nonneg_left hm (pow_nonneg u0.le (4 * D + 80))
  have e : u ^ (4 * D + 80) * l ^ (4 * D) = (l * u) ^ (4 * D) * u ^ 80 := by ring
  rwa [e, hu, one_pow, one_mul] at h

/-- What decays below every power of the side, in a window. -/
theorem decay_le (hu : l * u = 1) (u0 : 0 < u) (hm : m ^ 4 ≤ l ^ (4 * D)) (T0 : 0 ≤ T)
    (hT : T * l ^ (4 * D + 100) ≤ 1) : T * m ^ 4 ≤ u ^ 100 := by
  have h1 := mul_le_mul_of_nonneg_left hm T0
  have h2 := mul_le_mul_of_nonneg_right hT (pow_nonneg u0.le 100)
  have e : T * l ^ (4 * D + 100) * u ^ 100 = T * l ^ (4 * D) * (l * u) ^ 100 := by ring
  rw [e, hu, one_pow, mul_one, one_mul] at h2
  exact h1.trans h2

/-- The first condition of the exchange of two pairs. -/
theorem first_small (hu : l * u = 1) (u0 : 0 < u) (C0 : 0 ≤ C) (X0 : 0 ≤ X)
    (h : 6 * C * X ^ 6 ≤ l) (ha : a ≤ u) (hb : b ≤ u) (hc : c ≤ u) :
    C * (X ^ 6 * (a + b + c)) ≤ 1 := by
  have j1 : C * (X ^ 6 * (a + b + c)) ≤ C * (X ^ 6 * (3 * u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [ha, hb, hc])
      (pow_nonneg X0 6)) C0
  have j2 := mul_le_mul_of_nonneg_right h u0.le
  rw [hu] at j2
  linarith only [j1, j2]

/-- The second condition of the exchange of two pairs. -/
theorem second_small (hu : l * u = 1) (u0 : 0 < u) (u1 : u ≤ 1) (C0 : 0 ≤ C) (X0 : 0 ≤ X)
    (h : 2 * C * X ^ 2 ≤ l) (ha : a ≤ u ^ 74) (hb : b ≤ u ^ 74) :
    C * (X ^ 2 * (a + b)) ≤ (u ^ 34) ^ 2 := by
  have j1 : C * (X ^ 2 * (a + b)) ≤ C * (X ^ 2 * (2 * u ^ 74)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [ha, hb])
      (pow_nonneg X0 2)) C0
  have j2 := mul_le_mul_of_nonneg_right h (pow_nonneg u0.le 74)
  have e : l * u ^ 74 = l * u * u ^ 73 := by ring
  rw [e, hu, one_mul] at j2
  have j3 : u ^ 73 ≤ (u ^ 34) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one u0.le u1 (by norm_num)
  linarith only [j1, j2, j3]

/-- The condition of the defects of the least pair. -/
theorem third_small (hu : l * u = 1) (u0 : 0 < u) (u1 : u ≤ 1) (C0 : 0 ≤ C) (h : 12 * C ≤ l)
    (ha : a ≤ u ^ 76) (hb : b ≤ u ^ 76) (hc : c ≤ u ^ 76) :
    C * (a + b + c) ≤ (u ^ 30 / 2) ^ 2 := by
  have j1 : C * (a + b + c) ≤ C * (3 * u ^ 76) :=
    mul_le_mul_of_nonneg_left (by linarith only [ha, hb, hc]) C0
  have j2 := mul_le_mul_of_nonneg_right h (pow_nonneg u0.le 76)
  have e : l * u ^ 76 = l * u * u ^ 75 := by ring
  rw [e, hu, one_mul] at j2
  have j3 : u ^ 75 ≤ u ^ 60 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have e2 : (u ^ 30 / 2) ^ 2 = u ^ 60 / 4 := by ring
  rw [e2]
  linarith only [j1, j2, j3]

end Small

/-! ## 3. The least pair -/

section Least

/-- **THE DEFECTS OF A LEAST PAIR, IN POWERS OF THE SIDE.** For every `D` there is a number of
doublings from which on the following holds for the side `L = 2 ^ J` of the blocks. The coarse field
has plaquettes of at most `1 / L ^ (2 D + 40)` in a window of at most `L ^ D` coarse sites a side,
and the pair `p`, whose own frames are the unit, cannot save `1 / L ^ (4 D + 80)` in it. Then every
defect of `p` at the coarse places at least `L` inside the wall is at most `1 / (2 L ^ 30)`. -/
theorem reference_in_powers {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (D : ℕ) :
    ∃ J₀ : ℕ, ∀ (J m : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (p : StepCell Nf Nc → SU2Group), J₀ ≤ J →
        (m : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) ^ D → (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) →
          (∀ c ∈ Win 1 m, ∀ κ i,
            cell quatHom V (pt y₀ c) κ i ≤ ((2 ^ J : ℕ) : ℝ)⁻¹ ^ (2 * D + 40)) →
            CannotSave α₁ α₂ (2 ^ J) y₀ m (((2 ^ J : ℕ) : ℝ)⁻¹ ^ (4 * D + 80)) (fieldOf p)
              (framesOf p) V → (∀ z, ownFrame (2 ^ J) p z = 1) →
                ∀ c ∈ Win (2 ^ J) (m - 2 ^ J), SmallSite (2 ^ J) V (fieldOf p) (framesOf p)
                  (((2 ^ J : ℕ) : ℝ)⁻¹ ^ 30 / 2) (pt y₀ c) := by
  obtain ⟨C, θ, C0, θ0, θ1, hC⟩ := smallSite_of_cannotSave a₁ a₂
  have g0 : 0 < 1 - θ := sub_pos.mpr θ1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 32 * ((4 * D + 100 : ℕ) : ℝ) / (1 - θ) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP]
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) g0.le
  obtain ⟨J₀, hJ₀⟩ := exists_doublings (12 * C + P + 1) 6
  refine ⟨max J₀ 6, ?_⟩
  intro J m Nf Nc _ _ V y₀ p hJ hm hNf hN hV hs hp c hc
  have hJ6 : 6 ≤ J := (le_max_right J₀ 6).trans hJ
  have big := hJ₀ J ((le_max_left J₀ 6).trans hJ)
  obtain ⟨k, hk, hk2⟩ := exists_part hJ6
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (J : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = l⁻¹ := ⟨_, rfl⟩
  have hlk : l = 32 * (k : ℝ) := by rw [hl, hk, Nat.cast_mul, Nat.cast_ofNat]
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr (pow_pos two_pos J)
  have hu : l * u = 1 := by
    rw [hu']
    exact mul_inv_cancel₀ l0.ne'
  have u0 : 0 < u := by
    rw [hu']
    exact inv_pos.mpr l0
  have X1 : 1 ≤ X := by
    rw [hX]
    exact le_add_of_nonneg_left (Nat.cast_nonneg J)
  have JX : (J : ℝ) ≤ X := by
    rw [hX]
    exact (lt_add_one _).le
  rw [← hX, ← hl] at big
  have b1 : 12 * C ≤ l := by
    have h := part_le (j := 0) X1 (by norm_num) (by linarith only [C0] : 0 ≤ 12 * C)
      (by linarith only [P0]) big
    rwa [pow_zero, mul_one] at h
  have b2 : 1 ≤ l := by
    have h := part_le (j := 0) X1 (by norm_num) zero_le_one (by linarith only [P0, C0]) big
    rwa [pow_zero, mul_one] at h
  have b3 : P * X ≤ l := by
    have h := part_le (j := 1) X1 (by norm_num) P0 (by linarith only [C0]) big
    rwa [pow_one] at h
  have u1 : u ≤ 1 := by
    rw [hu']
    exact inv_le_one_of_one_le₀ b2
  -- the decay from the wall
  have T0 : 0 ≤ θ ^ k := pow_nonneg θ0 k
  have hT : θ ^ k * l ^ (4 * D + 100) ≤ 1 := by
    have h1 : ((4 * D + 100 : ℕ) : ℝ) * J ≤ (1 - θ) * k := by
      rw [hP, div_mul_eq_mul_div, div_le_iff₀ g0, hlk] at b3
      have h2 := mul_le_mul_of_nonneg_left JX (Nat.cast_nonneg (α := ℝ) (4 * D + 100))
      linarith only [b3, h2]
    rw [hl]
    exact (mul_le_mul_of_nonneg_right (pow_le_exp_gap θ0 k)
      (pow_nonneg (Nat.cast_nonneg _) _)).trans (exp_neg_mul_pow_le h1)
  rw [← hl] at hm hV hs ⊢
  rw [← hu'] at hV hs ⊢
  have hm4 : (m : ℝ) ^ 4 ≤ l ^ (4 * D) := window_pow_le (Nat.cast_nonneg m) hm
  -- the three parts
  have p1 : l ^ 4 * ((u ^ (2 * D + 40)) ^ 2 * (m : ℝ) ^ 4) ≤ u ^ 76 := by
    have h := mul_le_mul_of_nonneg_left (threshold_le hu u0 hm4) (pow_nonneg l0.le 4)
    have e : l ^ 4 * u ^ 80 = (l * u) ^ 4 * u ^ 76 := by ring
    rwa [e, hu, one_pow, one_mul] at h
  have p2 : l ^ 4 * u ^ (4 * D + 80) ≤ u ^ 76 := by
    have h : u ^ (4 * D + 80) ≤ u ^ 80 := pow_le_pow_of_le_one u0.le u1 (Nat.le_add_left 80 _)
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg l0.le 4)
    have e : l ^ 4 * u ^ 80 = (l * u) ^ 4 * u ^ 76 := by ring
    rwa [e, hu, one_pow, one_mul] at h'
  have p3 : l ^ 4 * (θ ^ k * ((m : ℝ) ^ 4 * l ^ 4)) ≤ u ^ 76 := by
    have h := mul_le_mul_of_nonneg_left (decay_le hu u0 hm4 T0 hT) (pow_nonneg l0.le 8)
    have e : l ^ 8 * u ^ 100 = (l * u) ^ 8 * u ^ 92 := by ring
    rw [e, hu, one_pow, one_mul] at h
    have h2 : u ^ 92 ≤ u ^ 76 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
    have e2 : l ^ 4 * (θ ^ k * ((m : ℝ) ^ 4 * l ^ 4)) = l ^ 8 * (θ ^ k * (m : ℝ) ^ 4) := by ring
    rw [e2]
    exact h.trans h2
  have small : C * (l ^ 4 * ((u ^ (2 * D + 40)) ^ 2 * (m : ℝ) ^ 4 + u ^ (4 * D + 80) +
      θ ^ k * ((m : ℝ) ^ 4 * l ^ 4))) ≤ (u ^ 30 / 2) ^ 2 := by
    refine (le_of_eq ?_).trans (third_small hu u0 u1 C0.le b1 p1 p2 p3)
    ring
  have η0 : 0 ≤ u ^ 30 / 2 := div_nonneg (pow_nonneg u0.le 30) zero_le_two
  have η1 : u ^ 30 / 2 ≤ 1 := by linarith only [pow_le_one₀ (n := 30) u0.le u1]
  rw [hl] at small
  refine hC J m k Nf Nc (fieldOf p) (framesOf p) V y₀ (u ^ (2 * D + 40)) (u ^ (4 * D + 80))
    (u ^ 30 / 2) (by omega) hNf hN (pow_nonneg u0.le _) (pow_nonneg u0.le _) hV hs η0 η1 small
    (fun z ↦ ?_) c (win_mono ?_ ?_ hc)
  · have h : framesOf p ((coarseOf (2 ^ J) z : Site4D Nc), z) = 1 := hp z
    rw [h, quat_one, sub_self, norm_zero]
    exact η0
  · rw [hk]
    omega
  · rw [hk]
    omega

end Least

/-! ## 4. The numbers of the chance -/

section Number

variable {J D m n M : ℕ} {l u κ c₀ w : ℝ}

/-- A natural number above what the comparison of the weights asks, and at most `exp (2 l)`. -/
theorem exists_room (hl : l = ((2 ^ J : ℕ) : ℝ)) (l2 : 2 ≤ l) (c0 : 0 ≤ c₀) (h₁ : 4 * c₀ + 1 ≤ l)
    (h₂ : ((4 * D + 6 : ℕ) : ℝ) * J ≤ l) (hκ : 1 ≤ κ) (hκ' : κ ≤ Real.exp l)
    (hw : w ≤ l ^ (4 * D + 4)) : ∃ M : ℕ, 4 * (κ * c₀ * w) < M ∧ κ ≤ (M : ℝ) ^ 2 ∧
      (M : ℝ) ≤ Real.exp (2 * l) := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = κ * ((4 * c₀ + 1) * l ^ (4 * D + 4)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊Y⌋₊ + 1 := ⟨_, rfl⟩
  have cM : (M : ℝ) = (⌊Y⌋₊ : ℝ) + 1 := by rw [hM, Nat.cast_add_one]
  have l1 : 1 ≤ l := one_le_two.trans l2
  have κ0 : 0 ≤ κ := zero_le_one.trans hκ
  have p1 : 1 ≤ l ^ (4 * D + 4) := one_le_pow₀ l1
  have p2 : 1 ≤ (4 * c₀ + 1) * l ^ (4 * D + 4) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [c0]) p1
  have Y1 : κ ≤ Y := by
    rw [hY]
    exact le_mul_of_one_le_right κ0 p2
  have m1 : Y < M := by
    rw [cM]
    exact Nat.lt_floor_add_one Y
  have m2 : (M : ℝ) ≤ Y + 1 := by
    rw [cM]
    linarith only [Nat.floor_le (κ0.trans Y1)]
  refine ⟨M, ?_, ?_, ?_⟩
  · have j := mul_le_mul_of_nonneg_left hw (mul_nonneg κ0 c0)
    have j2 : 0 ≤ κ * l ^ (4 * D + 4) := mul_nonneg κ0 (zero_le_one.trans p1)
    refine lt_of_le_of_lt ?_ m1
    rw [hY]
    linarith only [j, j2]
  · exact (Y1.trans m1.le).trans (le_self_pow₀ (hκ.trans (Y1.trans m1.le)) two_ne_zero)
  · have j1 : 2 * (4 * c₀ + 1) ≤ l * l :=
      mul_le_mul l2 h₁ (by linarith only [c0]) (zero_le_one.trans l1)
    have j2 := mul_le_mul_of_nonneg_left j1 (mul_nonneg κ0 (zero_le_one.trans p1))
    have e1 : κ * l ^ (4 * D + 4) * (2 * (4 * c₀ + 1)) = 2 * Y := by
      rw [hY]
      ring
    have e2 : κ * l ^ (4 * D + 4) * (l * l) = κ * l ^ (4 * D + 6) := by ring
    rw [e1, e2] at j2
    have j3 : l ^ (4 * D + 6) ≤ Real.exp l := by
      rw [hl]
      exact (side_pow_le_exp J (4 * D + 6)).trans (Real.exp_le_exp.mpr (h₂.trans_eq hl))
    have j4 := mul_le_mul hκ' j3 (pow_nonneg (zero_le_one.trans l1) _) (Real.exp_pos l).le
    rw [← Real.exp_add, ← two_mul] at j4
    linarith only [m2, j2, j4, Y1, hκ]

/-- **THE TWO CHANCES TOGETHER ARE AT MOST `exp (- L)`**: the chance that the energy can be lowered,
and the chance that an own frame is far from the unit. -/
theorem chance_number_le (hl : l = ((2 ^ J : ℕ) : ℝ)) (hu : l * u = 1) (u0 : 0 < u)
    (l4 : 10000 ≤ l) (h₂ : ((4 * D + 5 : ℕ) : ℝ) * J ≤ l) (hm : (m : ℝ) ^ 4 ≤ l ^ (4 * D))
    (hκ : l ^ (8 * D + 90) ≤ κ) (hM : (M : ℝ) ≤ Real.exp (2 * l))
    (hn : n ≤ 85 * (m ^ 4 * (2 ^ J) ^ 4)) :
    Real.exp (12 * (m : ℝ) ^ 4 - κ / 2 * u ^ (4 * D + 80)) *
        (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4)) +
      (n : ℝ) * (Real.exp (32 - κ * (u ^ 34) ^ 2) * (M : ℝ) ^ 8) ≤ Real.exp (-l) := by
  have l1 : 1 ≤ l := by linarith only [l4]
  have l0 : 0 ≤ l := zero_le_one.trans l1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = l ^ (4 * D) := ⟨_, rfl⟩
  have Q1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_pow₀ l1
  have Q0 : 0 ≤ Q := zero_le_one.trans Q1
  rw [← hQ] at hm
  have pow5 : l ≤ l ^ 5 := le_self_pow₀ l1 (by norm_num)
  -- the first chance
  have f1 : Real.exp (12 * (m : ℝ) ^ 4 - κ / 2 * u ^ (4 * D + 80)) *
      (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4)) ≤ Real.exp (-(l + 1)) := by
    have c1 : ((2040 * (m ^ 4 * (2 ^ J) ^ 4) : ℕ) : ℝ) = 2040 * ((m : ℝ) ^ 4 * l ^ 4) := by
      rw [hl]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have c2 := (pow_le_pow_left₀ (Nat.cast_nonneg M) hM (2040 * (m ^ 4 * (2 ^ J) ^ 4))).trans_eq
      (Real.exp_nat_mul (2 * l) _).symm
    rw [c1] at c2
    refine (mul_le_mul_of_nonneg_left c2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have d1 : Q * l ^ 5 * l ^ 5 ≤ κ * u ^ (4 * D + 80) := by
      have h := mul_le_mul_of_nonneg_right hκ (pow_nonneg u0.le (4 * D + 80))
      have e : l ^ (8 * D + 90) * u ^ (4 * D + 80) =
          (l * u) ^ (4 * D + 80) * (l ^ (4 * D) * l ^ 5 * l ^ 5) := by ring
      rwa [e, hu, one_pow, one_mul, ← hQ] at h
    have d2 : 0 ≤ Q * l ^ 5 := mul_nonneg Q0 (pow_nonneg l0 5)
    have d3 : 10000 * (Q * l ^ 5) ≤ Q * l ^ 5 * l ^ 5 := by
      have h := mul_le_mul_of_nonneg_left (l4.trans pow5) d2
      linarith only [h]
    have d4 : (m : ℝ) ^ 4 * l ^ 5 ≤ Q * l ^ 5 := mul_le_mul_of_nonneg_right hm (pow_nonneg l0 5)
    have d5 : Q ≤ Q * l ^ 5 := le_mul_of_one_le_right Q0 (one_le_pow₀ l1)
    have d6 : l ≤ Q * l ^ 5 := pow5.trans (le_mul_of_one_le_left (pow_nonneg l0 5) Q1)
    have e : 2040 * ((m : ℝ) ^ 4 * l ^ 4) * (2 * l) = 4080 * ((m : ℝ) ^ 4 * l ^ 5) := by ring
    rw [e]
    linarith only [d1, d3, d4, d5, d6, hm, l1]
  -- the second chance
  have f2 : (n : ℝ) * (Real.exp (32 - κ * (u ^ 34) ^ 2) * (M : ℝ) ^ 8) ≤
      Real.exp (-(l + 1)) := by
    have c1 : (n : ℝ) ≤ Real.exp l := by
      have h1 : (n : ℝ) ≤ 85 * ((m : ℝ) ^ 4 * l ^ 4) := by
        have h := Nat.cast_le (α := ℝ).mpr hn
        rw [hl]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      have h2 : (m : ℝ) ^ 4 * l ^ 4 ≤ Q * l ^ 4 := mul_le_mul_of_nonneg_right hm (pow_nonneg l0 4)
      have h3 : 85 * (Q * l ^ 4) ≤ l * (Q * l ^ 4) :=
        mul_le_mul_of_nonneg_right (by linarith only [l4]) (mul_nonneg Q0 (pow_nonneg l0 4))
      have h4 : l * (Q * l ^ 4) = l ^ (4 * D + 5) := by
        rw [hQ]
        ring
      have h5 : l ^ (4 * D + 5) ≤ Real.exp l := by
        rw [hl]
        exact (side_pow_le_exp J (4 * D + 5)).trans (Real.exp_le_exp.mpr (h₂.trans_eq hl))
      linarith only [h1, h2, h3, h4, h5]
    have c2 : (M : ℝ) ^ 8 ≤ Real.exp (16 * l) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg M) hM 8).trans_eq ?_
      rw [← Real.exp_nat_mul]
      refine congrArg Real.exp ?_
      rw [Nat.cast_ofNat]
      ring
    have c3 : l * l ≤ κ * (u ^ 34) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hκ (pow_nonneg u0.le 68)
      have e : l ^ (8 * D + 90) * u ^ 68 = (l * u) ^ 68 * (l ^ (8 * D + 20) * (l * l)) := by ring
      rw [e, hu, one_pow, one_mul] at h
      have h2 : l * l ≤ l ^ (8 * D + 20) * (l * l) :=
        le_mul_of_one_le_left (mul_nonneg l0 l0) (one_le_pow₀ l1)
      have e2 : (u ^ 34) ^ 2 = u ^ 68 := by ring
      rw [e2]
      exact h2.trans h
    have c4 : Real.exp (32 - κ * (u ^ 34) ^ 2) * (M : ℝ) ^ 8 ≤
        Real.exp (32 - l * l) * Real.exp (16 * l) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith only [c3])) c2
        (pow_nonneg (Nat.cast_nonneg M) 8) (Real.exp_pos _).le
    refine (mul_le_mul c1 c4 (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg M) 8))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_right l4 l0
    linarith only [h, l4]
  -- both
  have f3 : Real.exp (-(l + 1)) * 2 ≤ Real.exp (-l) := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(l + 1))).le
    rw [← Real.exp_add] at h2
    have e : -(l + 1) + 1 = -l := by ring
    rwa [e] at h2
  linarith only [f1, f2, f3]

end Number

/-! ## 5. The chance in powers of the side -/

section Chance

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- A configuration near a reference is near it with every larger number. -/
theorem nearRef_mono {L : ℕ} {y : Site4D Nc} {ε ε' : ℝ} {x p : StepCell Nf Nc → SU2Group}
    (hε : ε ≤ ε') (h : NearRef L y ε x p) : NearRef L y ε' x p :=
  ⟨fun l hl ↦ (h.1 l hl).trans hε, fun y' z h1 h2 ↦ (h.2 y' z h1 h2).trans hε⟩

/-- **A CELL OF A BLOCK STEP IS FAR FROM THE LEAST PAIR WITH A CHANCE BELOW EVERY POWER OF THE SIDE,
AT EVERY OUTSIDE.** For every `D` there is a number of doublings from which on the following holds
for the side `L = 2 ^ J` of the blocks and every coupling `κ` between `L ^ (8 D + 90)` and `exp L`.
The coarse field has plaquettes of at most `1 / L ^ (2 D + 40)` in a window of at most `L ^ D`
coarse sites a side, and the pair `p`, whose own frames are the unit, cannot save
`1 / L ^ (4 D + 80)` in it. The law has Wilson's weight at the coupling `κ`, the density of the
frames and the coarse links, and a pull of the sharpness `κ` on every own frame. Then at every
outside of a set `S` of cells that holds the inner cells of the window and all that the turns of
their fine sites touch, all links and frames at the coarse places at least `L` inside the wall are
within `1 / L ^ 33` of `p`, except with a chance of at most `exp (- L)`. -/
theorem chance_far_in_powers {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (D : ℕ) :
    ∃ J₀ : ℕ, ∀ (J m : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (p : StepCell Nf Nc → SU2Group) (κ : ℝ)
      (S : Finset (StepCell Nf Nc)) (x₀ : StepCell Nf Nc → SU2Group), J₀ ≤ J → 0 < m →
        (m : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) ^ D → (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) →
          (∀ c ∈ Win 1 m, ∀ κ' i,
            cell quatHom V (pt y₀ c) κ' i ≤ ((2 ^ J : ℕ) : ℝ)⁻¹ ^ (2 * D + 40)) →
            CannotSave α₁ α₂ (2 ^ J) y₀ m (((2 ^ J : ℕ) : ℝ)⁻¹ ^ (4 * D + 80)) (fieldOf p)
              (framesOf p) V → (∀ z, ownFrame (2 ^ J) p z = 1) →
                ((2 ^ J : ℕ) : ℝ) ^ (8 * D + 90) ≤ κ → κ ≤ Real.exp ((2 ^ J : ℕ) : ℝ) →
                  innerCells Nf (2 ^ J) y₀ m ⊆ S →
                    (∀ z ∈ innerSites Nf (2 ^ J) y₀ m, ∀ i : StepCell Nf Nc,
                      TouchedBy z i → i ∈ S) →
        (∫⋯∫⁻_S, {x | ¬ ∀ c ∈ Win (2 ^ J) (m - 2 ^ J),
            NearRef (2 ^ J) (pt y₀ c) (((2 ^ J : ℕ) : ℝ)⁻¹ ^ 33) x p}.indicator
              (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ κ (2 ^ J) V x) *
                held (2 ^ J) κ Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
          ENNReal.ofReal (Real.exp (-((2 ^ J : ℕ) : ℝ))) *
            (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ κ (2 ^ J) V x) *
              held (2 ^ J) κ Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C, θ, C0, θ0, θ1, hC⟩ := chance_off_reference a₁ a₂
  have g0 : 0 < 1 - θ := sub_pos.mpr θ1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 128 + 12 * α₁ + 2592 * α₂ := ⟨_, rfl⟩
  have c0 : 0 ≤ c₀ := by
    rw [hc₀]
    positivity
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = ((4 * D + 100 : ℕ) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by
    rw [hN']
    exact Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 32 * N / (1 - θ) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP]
    exact div_nonneg (mul_nonneg (by norm_num) N0) g0.le
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = 2 * C * N := ⟨_, rfl⟩
  have P0' : 0 ≤ P' := by
    rw [hP']
    exact mul_nonneg (mul_nonneg zero_le_two C0.le) N0
  obtain ⟨J₀, hJ₀⟩ := exists_doublings (10000 + 6 * C + P + P' + (4 * c₀ + 1) + N) 6
  refine ⟨max J₀ 6, ?_⟩
  intro J m Nf Nc _ _ V y₀ p κ S x₀ hJ m0 hm hNf hN hV hs hp hκ hκ' hS hT
  have hJ6 : 6 ≤ J := (le_max_right J₀ 6).trans hJ
  have big := hJ₀ J ((le_max_left J₀ 6).trans hJ)
  obtain ⟨k, hk, hk2⟩ := exists_part hJ6
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (J : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = l⁻¹ := ⟨_, rfl⟩
  have hlk : l = 32 * (k : ℝ) := by rw [hl, hk, Nat.cast_mul, Nat.cast_ofNat]
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr (pow_pos two_pos J)
  have hu : l * u = 1 := by
    rw [hu']
    exact mul_inv_cancel₀ l0.ne'
  have u0 : 0 < u := by
    rw [hu']
    exact inv_pos.mpr l0
  have X1 : 1 ≤ X := by
    rw [hX]
    exact le_add_of_nonneg_left (Nat.cast_nonneg J)
  have X0 : 0 ≤ X := zero_le_one.trans X1
  have JX : (J : ℝ) ≤ X := by
    rw [hX]
    exact (lt_add_one _).le
  rw [← hX, ← hl] at big
  -- what the side exceeds
  have b1 : 10000 ≤ l := by
    have h := part_le (P := 10000) (j := 0) X1 (by norm_num) (by norm_num)
      (by linarith only [C0, P0, P0', c0, N0]) big
    rwa [pow_zero, mul_one] at h
  have b2 : 6 * C * X ^ 6 ≤ l := part_le X1 le_rfl (by linarith only [C0])
    (by linarith only [C0, P0, P0', c0, N0]) big
  have b3 : 2 * C * X ^ 2 ≤ l := part_le X1 (by norm_num) (by linarith only [C0])
    (by linarith only [C0, P0, P0', c0, N0]) big
  have b4 : P * X ^ 1 ≤ l := part_le X1 (by norm_num) P0
    (by linarith only [C0, P0, P0', c0, N0]) big
  have b5 : P' * X ^ 3 ≤ l := part_le X1 (by norm_num) P0'
    (by linarith only [C0, P0, P0', c0, N0]) big
  have b6 : 4 * c₀ + 1 ≤ l := by
    have h := part_le (P := 4 * c₀ + 1) (j := 0) X1 (by norm_num) (by linarith only [c0])
      (by linarith only [C0, P0, P0', c0, N0]) big
    rwa [pow_zero, mul_one] at h
  have b7 : N * X ^ 1 ≤ l := part_le X1 (by norm_num) N0
    (by linarith only [C0, P0, P0', c0, N0]) big
  rw [pow_one] at b4 b7
  have l1 : 1 ≤ l := by linarith only [b1]
  have u1 : u ≤ 1 := by
    rw [hu']
    exact inv_le_one_of_one_le₀ l1
  have d6 : ((4 * D + 6 : ℕ) : ℝ) * J ≤ l := by
    have h1 : ((4 * D + 6 : ℕ) : ℝ) ≤ N := by
      rw [hN']
      exact Nat.cast_le.mpr (by omega)
    exact (mul_le_mul h1 JX (Nat.cast_nonneg J) N0).trans b7
  have d5 : ((4 * D + 5 : ℕ) : ℝ) * J ≤ l := by
    have h1 : ((4 * D + 5 : ℕ) : ℝ) ≤ ((4 * D + 6 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg J)).trans d6
  -- the decay from the wall
  have T0 : 0 ≤ θ ^ k := pow_nonneg θ0 k
  have hT1 : θ ^ k * l ^ (4 * D + 100) ≤ 1 := by
    have h1 : ((4 * D + 100 : ℕ) : ℝ) * J ≤ (1 - θ) * k := by
      rw [hP, div_mul_eq_mul_div, div_le_iff₀ g0, hlk] at b4
      have h2 := mul_le_mul_of_nonneg_left JX N0
      rw [← hN']
      linarith only [b4, h2]
    rw [hl]
    exact (mul_le_mul_of_nonneg_right (pow_le_exp_gap θ0 k)
      (pow_nonneg (Nat.cast_nonneg _) _)).trans (exp_neg_mul_pow_le h1)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 16 * k := ⟨_, rfl⟩
  have hR' : (R : ℝ) = 16 * (k : ℝ) := by rw [hR, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-((R : ℝ) / (C * X ^ 2))) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  have hE1 : E * l ^ (4 * D + 100) ≤ 1 := by
    have h1 : ((4 * D + 100 : ℕ) : ℝ) * J ≤ (R : ℝ) / (C * X ^ 2) := by
      rw [le_div_iff₀ (mul_pos C0 (pow_pos (zero_lt_one.trans_le X1) 2)), hR', ← hN']
      rw [hP', hlk] at b5
      have h2 := mul_le_mul_of_nonneg_left JX N0
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg C0.le (pow_nonneg X0 2))
      have e : N * X * (C * X ^ 2) = C * N * X ^ 3 := by ring
      rw [e] at h3
      linarith only [b5, h3]
    rw [hE, hl]
    exact exp_neg_mul_pow_le h1
  rw [← hl] at hm hV hs hκ hκ' ⊢
  rw [← hu'] at hV hs ⊢
  have hm4 : (m : ℝ) ^ 4 ≤ l ^ (4 * D) := window_pow_le (Nat.cast_nonneg m) hm
  have κ1 : 1 ≤ κ := (one_le_pow₀ l1).trans hκ
  -- the first condition
  have p1 : (u ^ (2 * D + 40)) ^ 2 * (m : ℝ) ^ 4 ≤ u :=
    (threshold_le hu u0 hm4).trans (pow_le_of_le_one u0.le u1 (by norm_num))
  have p2 : u ^ (4 * D + 80) * l ^ 2 ≤ u := by
    have h : u ^ (4 * D + 80) ≤ u ^ 80 := pow_le_pow_of_le_one u0.le u1 (Nat.le_add_left 80 _)
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg l0.le 2)
    have e : u ^ 80 * l ^ 2 = (l * u) ^ 2 * u ^ 78 := by ring
    rw [e, hu, one_pow, one_mul] at h'
    exact h'.trans (pow_le_of_le_one u0.le u1 (by norm_num))
  have p3 : θ ^ k * ((m : ℝ) ^ 4 * l ^ 4) ≤ u := by
    have h := mul_le_mul_of_nonneg_right (decay_le hu u0 hm4 T0 hT1) (pow_nonneg l0.le 4)
    have e : u ^ 100 * l ^ 4 = (l * u) ^ 4 * u ^ 96 := by ring
    rw [e, hu, one_pow, one_mul, mul_assoc] at h
    exact h.trans (pow_le_of_le_one u0.le u1 (by norm_num))
  have cond1 := first_small hu u0 C0.le X0 b2 p1 p2 p3
  -- the second condition
  have q1 : l ^ 6 * (u ^ (4 * D + 80) * (m : ℝ) ^ 4) ≤ u ^ 74 := by
    have h := mul_le_mul_of_nonneg_left (saving_le hu u0 hm4) (pow_nonneg l0.le 6)
    have e : l ^ 6 * u ^ 80 = (l * u) ^ 6 * u ^ 74 := by ring
    rwa [e, hu, one_pow, one_mul] at h
  have q2 : l ^ 4 * (E * (m : ℝ) ^ 4) ≤ u ^ 74 := by
    have h := mul_le_mul_of_nonneg_left (decay_le hu u0 hm4 E0 hE1) (pow_nonneg l0.le 4)
    have e : l ^ 4 * u ^ 100 = (l * u) ^ 4 * u ^ 96 := by ring
    rw [e, hu, one_pow, one_mul] at h
    exact h.trans (pow_le_pow_of_le_one u0.le u1 (by norm_num))
  have cond2 : C * (X ^ 2 * ((m : ℝ) ^ 4 * (l ^ 6 * u ^ (4 * D + 80) + l ^ 4 * E))) ≤
      (u ^ 34) ^ 2 := by
    refine (le_of_eq ?_).trans (second_small hu u0 u1 C0.le X0 b3 q1 q2)
    ring
  -- the number of the comparison of the weights
  have hw : (m : ℝ) ^ 4 * l ^ 4 ≤ l ^ (4 * D + 4) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hm4 (pow_nonneg l0.le 4)
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_room hl (by linarith only [b1]) c0 b6 d6 κ1 hκ' hw
  have hnum := chance_number_le hl hu u0 b1 d5 hm4 hκ hM3
    (card_innerSites_le (pow_pos two_pos J) hNf y₀ m)
  rw [hE, hX, hl] at cond2
  rw [hX, hl] at cond1
  rw [hc₀, hl] at hM1
  have main := hC J m k Nf Nc V y₀ (u ^ (2 * D + 40)) (u ^ (4 * D + 80)) p (by omega) m0 hNf hN
    (pow_nonneg u0.le _) (pow_nonneg u0.le _) hV cond1 hs hp M R κ κ (u ^ 34) (u ^ 34) S x₀ κ1 hM1
    (zero_le_one.trans κ1) hM2 (pow_nonneg u0.le _) (pow_nonneg u0.le _) cond2 hS hT
  have hnum' : ENNReal.ofReal (Real.exp (12 * (m : ℝ) ^ 4 - κ / 2 * u ^ (4 * D + 80)) *
      (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) + (innerSites Nf (2 ^ J) y₀ m).card *
        ENNReal.ofReal (Real.exp (32 - κ * (u ^ 34) ^ 2) * (M : ℝ) ^ 8) ≤
      ENNReal.ofReal (Real.exp (-l)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg M) _))
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg M) _)))]
    exact ENNReal.ofReal_le_ofReal hnum
  have hrad : 3 * (u ^ 34 + u ^ 34) ≤ u ^ 33 := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [b1] : (6 : ℝ) ≤ l)
      (pow_nonneg u0.le 34)
    have e : l * u ^ 34 = l * u * u ^ 33 := by ring
    rw [e, hu, one_mul] at h
    linarith only [h]
  refine le_trans ?_ (main.trans (mul_le_mul' hnum' le_rfl))
  refine lmarginal_mono (fun x ↦ ?_) x₀
  refine Set.indicator_le_indicator_of_subset (fun x hx ↦ ?_) (fun _ ↦ zero_le) x
  exact fun h ↦ hx fun c hc ↦ nearRef_mono hrad (h c (win_mono (by rw [hR, hk]; omega)
    (by rw [hR, hk]; omega) hc))

end Chance

end

end Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D
