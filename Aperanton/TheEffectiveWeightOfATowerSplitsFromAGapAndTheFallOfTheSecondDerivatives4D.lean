/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheEffectiveWeightOfATowerOfSU2OverWilsonsWeightSplitsFromTwoRatesInOneBall4D
/-!
# The effective weight of a tower splits from a gap and the fall of the second derivatives

Namespace `Aperanton.GapAndFallOfTheSecondDerivatives4D`.

## What it binds

The exchange on a tower of block steps over Wilson's weight with all numbers (roots 3100 and 3102)
asks for two properties of the law over one coarsest field in one ball: a rough ball is rare, and
the effective potential of a ball has a gap in a form that carries the weights
`cosh ((ρ i - ρ j) / 2)` of a profile `ρ` between the middle and the rim (root 3091). Here the
second property is supplied by a gap WITHOUT weights together with the fall of the second
derivatives with the distance.

## What it proves

1. THE PROFILE (`profile`, `cosh_half_sub_one_le`, `abs_profile_sub_le`). It is `m` at the middle
   and `-m` from the distance `t` on. Let it change by at most `ε u` over a distance where the
   entries of the form have the weight `exp u`. Then its weights differ from one by at most
   `4 ε ^ 2 exp u`.
2. A TWISTED GAP FROM A GAP AND A FALL (`GapAndFall.twistedGap`). Let the second derivatives be at
   least `g` in the directions that vanish on the rim, and let their rows with the weights
   `exp (δ d)`, `d` the distance, be at most `h`. If `8 ε ^ 2 h ≤ g`, half the gap stays under the
   profile of the height `ε δ t / 2`, with an error of at most `exp (-ε δ t / 2)` times powers of
   the sizes.
3. ONE BALL OF A TOWER (`RareAndConvex.rareAndCurved`): the two properties that roots 3099, 3100 and
   3102 ask, from those without a profile.
4. POWERS OF THE SIDE (`LawInPowers`, `LawInPowers.rareAndCurved`). For a fixed power `P` let the
   gap be `K i / L i ^ P`, the rows `K i * L i ^ P`, and the rate of their fall `L i ^ (-P)` for
   each block. Then a radius of at least `L i ^ (2 P + 2)` blocks is enough.
5. THE EFFECTIVE WEIGHT SPLITS (`effWeight_exchange_of_gap_and_fall`, and for SU(2) and Wilson's
   character `su2_effWeight_exchange_of_gap_and_fall`), with the bound and the distances of roots
   3100 and 3102.

## The use

A level of the tower has to supply the chance of a rough ball, a lower bound of the curvature of its
effective potential that is a power of the side below its sharpness, and the exponential fall of the
second derivatives, at any rate that is a power of the side. No weighted form of the lower bound is
asked.

## The proof

The weights of the profile change the form by `|H i j| (cosh ((ρ i - ρ j) / 2) - 1)`. This is of the
second order in the slope, so a slope of the size of the square root of `g / h` loses at most half
the gap. The price is the radius: the height of the profile is the slope times the radius, and it
has to beat the logarithms of all sizes.

## The row

Root 3102 has the same conclusion from a twisted gap.

## The constants at the values the hypotheses force

The sharpness `K i` times the square of the half side of a box is asked to be at most `exp (L i)`,
so sides of the size of the logarithm of the sharpness are admitted. The radius lies between the
powers `2 P + 2` and `D` of the side, and the side is at least `28 D + P + 61`.

## The controls

With the slope one the first inequality of item 2 fails for every form whose rows are above an
eighth of its gap. The forged claim has the fourth power of the slope in the place of the square in
item 1.

## The names it supplies

`cosh_le_exp_abs`; `cosh_sub_one_le`; `cosh_half_sub_one_le`; `profile`; `profile_centre`;
`profile_far`; `abs_profile_sub_le`; `sum_weight_le`; `GapAndFall`; `GapAndFall.twistedGap`;
`card_seat`; `card_cellCoord_le`; `card_coord_le`; `RareAndConvex`; `RareAndConvex.rareAndCurved`;
`pow_le_exp_sq`; `profile_error_le`; `LawInPowers`; `LawInPowers.rareAndCurved`;
`effWeight_exchange_of_gap_and_fall`; `su2_effWeight_exchange_of_gap_and_fall`.

## The domain of the statements

Functions on boxes with coordinates at places of a metric space; towers over tori of four dimensions
with values in a closed subgroup of the unitary matrices, and SU(2) with Wilson's character. The two
properties of the law in one ball are hypotheses of items 3 to 5.
-/

set_option autoImplicit false

namespace Aperanton.GapAndFallOfTheSecondDerivatives4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LieExpHaarJacobian4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells (mem_ball)
open Aperanton.FourFunctionsOfInterpolatedPoints4D (box)
open Aperanton.TwistedSecondDerivative4D
open Aperanton.CleanBallInCharts4D
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D
open Aperanton.EffectiveWeightOfATowerInAnyGauge4D
open Aperanton.FinerWeightInTheMiddleOfABall4D
open Aperanton.SecondInputFromTheFinestLevelDown4D
open Aperanton.EffectiveWeightOfATowerFromBowls4D
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D
open Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D
open Aperanton.NumbersOfTheStepsFit4D
open Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D

noncomputable section

/-! ## 1. A twisted gap from a gap and the fall of the second derivatives -/

section Weights

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.exp_le_exp.2 (neg_le_self (abs_nonneg x))
  linarith

theorem cosh_sub_one_le (x : ℝ) : Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.exp |x| := by
  obtain ⟨y, hy⟩ : ∃ y, y = |x| := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact abs_nonneg x
  rw [← Real.cosh_abs, ← sq_abs x, ← hy]
  have h1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (-(y / 2)) = Real.exp (y / 2) * Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos (y / 2)).le
  have h7 : Real.exp (y / 2) - Real.exp (-(y / 2)) ≤ Real.exp (y / 2) * y := by
    rw [h4]
    linarith
  have h8 : 0 ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have h9 := pow_le_pow_left₀ h8 h7 2
  have e1 : (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 = Real.exp y + Real.exp (-y) - 2 := by
    linear_combination h1 + h2 - 2 * h3
  have e2 : (Real.exp (y / 2) * y) ^ 2 = Real.exp y * y ^ 2 := by
    linear_combination y ^ 2 * h1
  rw [e1, e2] at h9
  rw [Real.cosh_eq]
  linarith

/-- THE COST OF A PROFILE that changes by at most `ε u` over a distance where the entries of the
form have the weight `exp u`: it is of the second order in `ε`. -/
theorem cosh_half_sub_one_le {r u ε : ℝ} (hu : 0 ≤ u) (_ : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hr : |r| ≤ ε * u) : Real.cosh (r / 2) - 1 ≤ 4 * ε ^ 2 * Real.exp u := by
  have h1 := cosh_sub_one_le (r / 2)
  have h2 : |r / 2| ≤ u / 2 := by
    have h3 := mul_le_mul_of_nonneg_right hε1 hu
    rw [abs_div, abs_two]
    linarith
  have h3 : r ^ 2 ≤ ε ^ 2 * u ^ 2 := by
    rw [← mul_pow, ← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have h4 : u ^ 2 / 32 + (1 + u / 4) ≤ Real.exp (u / 4) :=
    (le_of_eq (by ring)).trans (Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 4 by linarith))
  have h5 : u ^ 2 ≤ 32 * Real.exp (u / 4) := by linarith
  have h6 : Real.exp (u / 4) * Real.exp (u / 2) ≤ Real.exp u := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ε)
  calc Real.cosh (r / 2) - 1 ≤ (r / 2) ^ 2 / 2 * Real.exp |r / 2| := h1
    _ ≤ (r / 2) ^ 2 / 2 * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
    _ = r ^ 2 / 8 * Real.exp (u / 2) := by ring
    _ ≤ ε ^ 2 * (32 * Real.exp (u / 4)) / 8 * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 4 * ε ^ 2 * (Real.exp (u / 4) * Real.exp (u / 2)) := by ring
    _ ≤ 4 * ε ^ 2 * Real.exp u := mul_le_mul_of_nonneg_left h6 (by positivity)

variable {ι X : Type*} [PseudoMetricSpace X]

/-- THE PROFILE of the height `m` round the place `y`: it is `m` at `y`, it falls with the distance
from `y`, and it is `-m` from the distance `t` on. The coordinate `i` sits at the place `x i`. -/
def profile (m t : ℝ) (y : X) (x : ι → X) (i : ι) : ℝ := m * (1 - 2 * min (dist (x i) y / t) 1)

theorem profile_centre (m t : ℝ) {y : X} {x : ι → X} {i : ι} (h : x i = y) :
    profile m t y x i = m := by
  unfold profile
  rw [h, dist_self, zero_div, min_eq_left zero_le_one, mul_zero, sub_zero, mul_one]

theorem profile_far (m : ℝ) {t : ℝ} (ht : 0 < t) {y : X} {x : ι → X} {i : ι}
    (h : t ≤ dist (x i) y) : profile m t y x i = -m := by
  unfold profile
  rw [min_eq_right ((one_le_div ht).2 h)]
  ring

theorem abs_profile_sub_le {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (y : X) (x : ι → X) (i j : ι) :
    |profile m t y x i - profile m t y x j| ≤ 2 * m / t * dist (x i) (x j) := by
  have h1 := abs_min_sub_min_le_max (dist (x j) y / t) 1 (dist (x i) y / t) 1
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos ht] at h1
  have h2 := abs_dist_sub_le (x j) (x i) y
  have h3 : profile m t y x i - profile m t y x j =
      2 * m * (min (dist (x j) y / t) 1 - min (dist (x i) y / t) 1) := by
    unfold profile
    ring
  have h4 : |dist (x j) y - dist (x i) y| / t ≤ dist (x j) (x i) / t := by gcongr
  have h5 : 0 ≤ 2 * m := by linarith
  rw [h3, abs_mul, abs_of_nonneg h5]
  calc 2 * m * |min (dist (x j) y / t) 1 - min (dist (x i) y / t) 1| ≤
        2 * m * (dist (x j) (x i) / t) := mul_le_mul_of_nonneg_left (h1.trans h4) h5
    _ = 2 * m / t * dist (x i) (x j) := by
        rw [dist_comm]
        ring

variable [Fintype ι]

/-- Rows with the weight `exp (δ d)` bound the sum of all entries with the weights of a profile and
the sides of a box. -/
theorem sum_weight_le {c : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j) {x : ι → X} {δ q : ℝ}
    (hq : ∀ i, ∑ j, c i j * Real.exp (δ * dist (x i) (x j)) ≤ q) {ρ : ι → ℝ}
    (hρ : ∀ i j, |ρ i - ρ j| ≤ δ * dist (x i) (x j)) {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {D : ℝ}
    (hD : ∀ i, b i - a i ≤ D) :
    ∑ i, ∑ j, c i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤
      Fintype.card ι * D ^ 2 * q := by
  have h0 : ∀ i, 0 ≤ b i - a i := fun i ↦ sub_nonneg.2 (hab i)
  have h1 : ∀ i, ∑ j, c i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤
      D ^ 2 * q := by
    intro i
    have h2 : ∀ j, c i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤
        D ^ 2 * (c i j * Real.exp (δ * dist (x i) (x j))) := by
      intro j
      have e1 := Real.exp_le_exp.2 (hρ i j)
      have e2 : (b i - a i) * (b j - a j) ≤ D * D :=
        mul_le_mul (hD i) (hD j) (h0 j) ((h0 i).trans (hD i))
      have e3 := mul_le_mul_of_nonneg_left
        (mul_le_mul e1 e2 (mul_nonneg (h0 i) (h0 j)) (Real.exp_pos _).le) (hc i j)
      refine e3.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ ↦ h2 j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hq i) (sq_nonneg D)
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [DecidableEq ι]

/-- A GAP AND A FALL of a function `U` on a box. The function is a smooth part `V` and a rest `G`,
and the coordinate `i` sits at the place `x i`. The second derivatives of `V` are at least `g` in
the directions that vanish on the rim; the rows of their sizes, with the weight `exp (δ d)` for two
places with the distance `d`, are at most `h`; the mixed differences of `G` have a table `k` whose
rows with the same weights are at most `k₀`. -/
structure GapAndFall (U : (ι → ℝ) → ℝ) (a b : ι → ℝ) (rim : Finset ι) (x : ι → X)
    (δ g h k₀ : ℝ) where
  /-- the smooth part -/
  V : (ι → ℝ) → ℝ
  /-- the rest -/
  G : (ι → ℝ) → ℝ
  /-- the table of the rest -/
  k : ι → ι → ℝ
  parts : ∀ z ∈ box a b, U z = V z + G z
  smooth : ∀ z ∈ box a b, ContDiffAt ℝ 2 V z
  gap : ∀ z ∈ box a b, ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) →
    g * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, hess V z i j * (w i * w j)
  fall : ∀ z ∈ box a b, ∀ i, ∑ j, |hess V z i j| * Real.exp (δ * dist (x i) (x j)) ≤ h
  table_nonneg : ∀ i j, 0 ≤ k i j
  table_symm : ∀ i j, k i j = k j i
  mixed : MixedLe G a b k
  table_fall : ∀ i, ∑ j, k i j * Real.exp (δ * dist (x i) (x j)) ≤ k₀

/-- **A TWISTED GAP FROM A GAP AND A FALL.** The core sits at one place `y`, the rim at the distance
`t` from it or farther. A profile whose slope is the part `ε` of the rate `δ` costs the gap
`4 ε ^ 2 h`, and its height `ε δ t / 2` makes the error as small as `exp (-ε δ t / 2)` times the
number of the coordinates, the square of the sides and the bounds of the rows. -/
theorem GapAndFall.twistedGap {U : (ι → ℝ) → ℝ} {a b : ι → ℝ} {core rim : Finset ι} {x : ι → X}
    {δ g h k₀ : ℝ} (H : GapAndFall U a b rim x δ g h k₀) (y : X) {t ε D e : ℝ} (ht : 0 < t)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hcore : ∀ i ∈ core, x i = y)
    (hrim : ∀ i ∈ rim, t ≤ dist (x i) y) (hab : ∀ i, a i ≤ b i) (hD : ∀ i, b i - a i ≤ D)
    (hh : 8 * ε ^ 2 * h ≤ g) (hk : 2 * k₀ ≤ g)
    (he : 2 * Real.exp (-(ε * δ * t / 2)) * (Fintype.card ι * D ^ 2 * (h + k₀)) ≤ e) :
    Nonempty (TwistedGap U a b core rim e) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ε * δ * t / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = profile m t y x := ⟨_, rfl⟩
  have hslope : 2 * m / t = ε * δ := by
    rw [hm, div_eq_iff ht.ne']
    ring
  have hu : ∀ i j, 0 ≤ δ * dist (x i) (x j) := fun i j ↦ mul_nonneg hδ.le dist_nonneg
  have hρ : ∀ i j, |ρ i - ρ j| ≤ ε * (δ * dist (x i) (x j)) := fun i j ↦ by
    have h1 := abs_profile_sub_le hm0.le ht y x i j
    rw [hslope, ← hρd, mul_assoc] at h1
    exact h1
  have hρ' : ∀ i j, |ρ i - ρ j| ≤ δ * dist (x i) (x j) := fun i j ↦
    (hρ i j).trans (mul_le_of_le_one_left (hu i j) hε1)
  have hcost : ∀ z ∈ box a b, ∀ i,
      ∑ j, |hess H.V z i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) ≤ 4 * ε ^ 2 * h := by
    intro z hz i
    have h1 : ∀ j, |hess H.V z i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) ≤
        4 * ε ^ 2 * (|hess H.V z i j| * Real.exp (δ * dist (x i) (x j))) := fun j ↦ by
      refine (mul_le_mul_of_nonneg_left (cosh_half_sub_one_le (hu i j) hε.le hε1 (hρ i j))
        (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H.fall z hz i) (by positivity)
  refine ⟨{
    ρ := ρ
    m := m
    g := g / 2
    B := Fintype.card ι * D ^ 2 * h
    B' := Fintype.card ι * D ^ 2 * k₀
    V := H.V
    G := H.G
    k := H.k
    pos := hm0
    core_le := fun i hi ↦ ?_
    rim_le := fun i hi ↦ ?_
    parts := H.parts
    smooth := H.smooth
    gap := fun z hz w hw ↦ ?_
    hess_le := fun z hz ↦
      sum_weight_le (fun i j ↦ abs_nonneg _) (fun i ↦ H.fall z hz i) hρ' hab hD
    table_nonneg := H.table_nonneg
    table_symm := H.table_symm
    mixed := H.mixed
    rows := fun i ↦ ?_
    table_le := sum_weight_le H.table_nonneg H.table_fall hρ' hab hD
    error_le := ?_ }⟩
  · rw [hρd, profile_centre m t (hcore i hi)]
  · rw [hρd, profile_far m ht (hrim i hi)]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (twisted_ge_of_gap (fun i j ↦ hess_symm (H.smooth z hz) i j) (H.gap z hz) (hcost z hz) hw)
    linarith
  · have h1 : ∀ j, H.k i j * Real.cosh ((ρ i - ρ j) / 2) ≤
        H.k i j * Real.exp (δ * dist (x i) (x j)) := fun j ↦ by
      refine mul_le_mul_of_nonneg_left ((cosh_le_exp_abs _).trans (Real.exp_le_exp.2 ?_))
        (H.table_nonneg i j)
      have h2 := hρ' i j
      have h3 := abs_nonneg (ρ i - ρ j)
      rw [abs_div, abs_two]
      linarith
    refine ((Finset.sum_le_sum fun j _ ↦ h1 j).trans (H.table_fall i)).trans ?_
    linarith
  · rw [hm]
    refine le_trans (le_of_eq ?_) he
    ring

end Weights

/-! ## 2. One ball of a tower: a gap without a profile -/

section Tower

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}

theorem card_seat : Fintype.card Seat = 81 := by norm_num [Fintype.card_fun, Fintype.card_fin]

/-- A cell has at most `81 n` coordinates. -/
theorem card_cellCoord_le (n : ℕ) (c : SiteCell N L T) : Fintype.card (CellCoord n c) ≤ 81 * n := by
  obtain ⟨j, h, z | e⟩ := c
  · change Fintype.card ((_ : Seat) × Fin n) ≤ 81 * n
    refine le_of_eq ?_
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, card_seat, Fintype.card_fin,
      smul_eq_mul]
  · change Fintype.card (Fin n) ≤ 81 * n
    rw [Fintype.card_fin]
    omega

theorem card_coord_le (n : ℕ) (Y : Finset (SiteCell N L T)) :
    Fintype.card (Coord Y (CellCoord n)) ≤ 81 * n * Y.card := by
  rw [Fintype.card_sigma]
  have h : ∑ j : Y, Fintype.card (CellCoord n (j : SiteCell N L T)) ≤ ∑ _j : Y, 81 * n :=
    Finset.sum_le_sum fun j _ ↦ card_cellCoord_le n (j : SiteCell N L T)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ} {C : Cells (SiteCell N L T)}
  {J : Set (SiteCell N L T)} {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}

/-- **WHAT IS ASKED OF THE LAW OVER ONE COARSEST FIELD `W` IN ONE BALL, WITHOUT A PROFILE**, in the
exponential charts round the reference values `p`, at every good cell `c`.
* A ball is rarely rough: over every outside that is clean at the coarser cells next to the ball,
  the chance that a cell of the ball is not in its box is at most `q`.
* A ball is convex: whatever cells of the ball are known, the effective potential, that is, the
  potential of the charts less the logarithm of the weight integrated over the finer cells, is a
  smooth part and a rest. The second derivatives of the smooth part are at least `g` in the
  directions that vanish at the cells beyond the distance `t`, and their rows, with the weight
  `exp (δ d)` for two cells with the distance `d`, are at most `h`; the rows of a table of the
  mixed differences of the rest are at most `k₀`. -/
structure RareAndConvex (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ c, Good C c → ∀ j ∈ C.ball c, j ∈ J) (s : H → ℝ) (β : ℝ)
    (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H) (t δ g h k₀ : ℕ → ℝ) (q : ℕ → ℝ≥0∞) : Prop where
  rare : ∀ y, Good C y → RareHere (X := fun _ : SiteCell N L T ↦ Seat → H) C
    (cellLaw (turnDensity u)) (cleanCells hc ρ J p) (siteWeight s β m a W) y (q (C.lev y))
  convex : ∀ c (hg : Good C c), ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : SiteCell N L T → Seat → H,
    (∀ i ∈ Q ∪ C.low c, x ∈ cleanCells hc ρ J p i) → Nonempty (GapAndFall
      (fun z ↦ chartPot (ballCharts hρ hu hp (hJ c hg) Q x) z -
        finerLog (X := fun _ : SiteCell N L T ↦ Seat → H) (cellLaw (turnDensity u))
          (logFactor s β m a W) (C.fine c) (put (ballCharts hρ hu hp (hJ c hg) Q x) x z))
      (lower (ballCharts hρ hu hp (hJ c hg) Q x)) (upper (ballCharts hρ hu hp (hJ c hg) Q x))
      (rimOf C c Q (CellCoord (lieDimSubgroup H hc)) (t (C.lev c)))
      (fun i ↦ (i.1 : SiteCell N L T)) (δ (C.lev c)) (g (C.lev c)) (h (C.lev c)) (k₀ (C.lev c)))

/-- **THE TWO PROPERTIES WITH A PROFILE FROM THOSE WITHOUT ONE.** At every step a slope `ε` is
chosen whose square times `8 h` is at most the gap; `M` is a bound of the number of the cells of a
ball. The error of the profile is `exp (-ε δ t / 2)` times powers of the sizes. -/
theorem RareAndConvex.rareAndCurved {hρ : ∀ j, SmallSide H hc (ρ j)}
    {hu : ∀ j z, Continuous (u j z)} {hp : Reference C p}
    {hJ : ∀ c, Good C c → ∀ j ∈ C.ball c, j ∈ J} {s : H → ℝ} {β : ℝ} {m a : ℕ → ℝ}
    {W : Link4D (side N L 0) → H} {t δ g h k₀ : ℕ → ℝ} {q : ℕ → ℝ≥0∞}
    (hW : RareAndConvex hρ hu hp hJ s β m a W t δ g h k₀ q) {ε e : ℕ → ℝ} {M : ℕ → ℕ}
    (hl : ∀ c, C.lev c = c.step) (ht : ∀ i, 0 < t i) (hδ : ∀ i, 0 < δ i) (hε : ∀ i, 0 < ε i)
    (hε1 : ∀ i, ε i ≤ 1) (hh : ∀ i, 8 * ε i ^ 2 * h i ≤ g i) (hk : ∀ i, 2 * k₀ i ≤ g i)
    (h0 : ∀ i, 0 ≤ h i + k₀ i) (hM : ∀ c, (C.ball c).card ≤ M (C.lev c))
    (he : ∀ i, 2 * Real.exp (-(ε i * δ i * t i / 2)) *
      ((81 * lieDimSubgroup H hc * M i : ℕ) * (2 * ρ i) ^ 2 * (h i + k₀ i)) ≤ e i) :
    RareAndCurved hρ hu hp hJ s β m a W t e q where
  rare := hW.rare
  gap c hg Q hQ hcQ x hx := by
    obtain ⟨G⟩ := hW.convex c hg Q hQ hcQ x hx
    have hside : ∀ i, upper (ballCharts hρ hu hp (hJ c hg) Q x) i -
        lower (ballCharts hρ hu hp (hJ c hg) Q x) i ≤ 2 * ρ (C.lev c) := by
      rintro ⟨j, k⟩
      have h1 : C.lev j = C.lev c := (mem_ball.1 (Finset.mem_sdiff.1 j.2).1).1
      refine (cellChart_side hρ hu (j : SiteCell N L T) (p j x) k).le.trans (le_of_eq ?_)
      rw [← h1, hl]
    have hcard : Fintype.card (Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc))) ≤
        81 * lieDimSubgroup H hc * M (C.lev c) :=
      (card_coord_le _ _).trans (Nat.mul_le_mul_left _
        ((Finset.card_le_card Finset.sdiff_subset).trans (hM c)))
    have hcard' : (Fintype.card (Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc))) : ℝ) ≤
        (81 * lieDimSubgroup H hc * M (C.lev c) : ℕ) := Nat.cast_le.2 hcard
    refine G.twistedGap c (ht (C.lev c)) (hδ (C.lev c)) (hε (C.lev c)) (hε1 (C.lev c))
      (fun i hi ↦ (Finset.mem_filter.1 hi).2) (fun i hi ↦ (Finset.mem_filter.1 hi).2.le)
      (fun i ↦ (lower_lt _ i).le) hside (hh (C.lev c)) (hk (C.lev c))
      (le_trans ?_ (he (C.lev c)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)) (h0 _))
      (mul_nonneg two_pos.le (Real.exp_pos _).le)

end Tower

/-! ## 3. Numbers in powers of the side -/

section Numbers

theorem pow_le_exp_sq {y : ℝ} (hy : 1200 ≤ y) {k : ℕ} (hk : (k : ℝ) ≤ y) :
    y ^ k ≤ Real.exp (y ^ 2 / 50) := by
  have hy0 : 0 < y := by linarith
  have h1 := Real.pow_div_factorial_le_exp (x := y / 50) (by positivity) 3
  have h2 : y ≤ Real.exp (y / 50) := by
    refine le_trans ?_ h1
    have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    have h4 : (1200 : ℝ) * 1200 ≤ y * y := mul_le_mul hy hy (by norm_num) hy0.le
    have h5 := mul_le_mul_of_nonneg_right h4 hy0.le
    have h6 : (y / 50) ^ 3 / 6 = y * y * y / 750000 := by ring
    rw [h3, h6]
    linarith
  calc y ^ k ≤ Real.exp (y / 50) ^ k := pow_le_pow_left₀ hy0.le h2 k
    _ = Real.exp (k * (y / 50)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (y ^ 2 / 50) := by
        refine Real.exp_le_exp.2 ?_
        have h7 := mul_le_mul_of_nonneg_right hk hy0.le
        have h8 : (k : ℝ) * (y / 50) = k * y / 50 := by ring
        have h9 : y ^ 2 / 50 = y * y / 50 := by ring
        rw [h8, h9]
        linarith

/-- THE ERROR OF A PROFILE IS SMALL. The side is `y`, the group has `n` coordinates, a ball has `M`
cells with `8 M ≤ y ^ (4 D + 8)`, the boxes have the half side `r`, the form has the sharpness `K`,
its gap is a power `P` of the side below `K` and its rows the same power above it. A profile of a
height `b` of at least `y ^ 2 / 6` leaves a fourth of one over the power `24 D + 51` of the side. -/
theorem profile_error_le {y r K b : ℝ} {n M D P : ℕ} (hy : 1200 ≤ y)
    (hP : ((28 * D + P + 61 : ℕ) : ℝ) ≤ y) (hn : 486 * n ≤ 1200 ^ 2)
    (hM : 8 * (M : ℝ) ≤ y ^ (4 * D + 8)) (hK : 0 < K) (hKr : K * r ^ 2 ≤ Real.exp y)
    (hb : y ^ 2 / 6 ≤ b) :
    2 * Real.exp (-b) * ((81 * n * M : ℕ) * (2 * r) ^ 2 * (K * y ^ P + K / (2 * y ^ P))) ≤
      (y ^ (24 * D + 51))⁻¹ / 4 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = y ^ (4 * D + 8) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = y ^ P := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y ^ (24 * D + 51) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-b) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp y := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact pow_pos hy0 _
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_pow₀ (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hY0 : 0 < Y := by
    rw [hY]
    exact pow_pos hy0 _
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hF0 : 0 < F := by
    rw [hF]
    exact Real.exp_pos _
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [← hA] at hM
  rw [← hF] at hKr
  -- the second bound of the rows is not above half the first one
  have h1 : K * Q + K / (2 * Q) ≤ 3 / 2 * (K * Q) := by
    have e1 : K / (2 * Q) ≤ K / 2 := div_le_div_of_nonneg_left hK.le two_pos (by linarith)
    have e2 : K * 1 ≤ K * Q := mul_le_mul_of_nonneg_left hQ1 hK.le
    linarith
  have h2 : 2 * E * ((81 * n * M : ℕ) * (2 * r) ^ 2 * (K * Q + K / (2 * Q))) ≤
      243 / 2 * n * (A * Q) * (F * E) := by
    have e1 : ((81 * n * M : ℕ) : ℝ) = 81 * n * M := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have e3 : 8 * (M : ℝ) * (K * r ^ 2) ≤ A * F :=
      mul_le_mul hM hKr (mul_nonneg hK.le (sq_nonneg r)) hA0.le
    have e4 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 81 * (n : ℝ) * M * (2 * r) ^ 2 by positivity)
    have e5 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 2 * E by positivity)
    have e6 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 243 / 2 * (n : ℝ) * Q * E by positivity)
    rw [e1]
    refine e5.trans (le_trans (le_of_eq ?_) (e6.trans (le_of_eq ?_)))
    · ring
    · ring
  have h3 : 486 * (n : ℝ) ≤ y ^ 2 := by
    have e1 : ((486 * n : ℕ) : ℝ) ≤ ((1200 ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 hn
    have e2 : (1200 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at e1
    exact e1.trans e2
  have h4 : y ^ 2 * (A * Q) * Y ≤ Real.exp (y ^ 2 / 50) := by
    have e1 : y ^ 2 * (A * Q) * Y = y ^ (28 * D + P + 61) := by
      rw [hA, hQ, hY]
      ring
    rw [e1]
    exact pow_le_exp_sq hy hP
  have h5 : Real.exp (y ^ 2 / 50) * (F * E) ≤ 1 := by
    rw [hE, hF, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have e1 : 1200 * y ≤ y * y := mul_le_mul_of_nonneg_right hy hy0.le
    have e2 : y ^ 2 = y * y := sq y
    rw [e2] at hb ⊢
    linarith
  have h6 : 0 ≤ F * E := (mul_pos hF0 hE0).le
  have h7 : 0 ≤ A * Q * Y * (F * E) := by positivity
  rw [← hQ, ← hY, ← hE, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← one_div, le_div_iff₀ hY0]
  calc 2 * E * ((81 * n * M : ℕ) * (2 * r) ^ 2 * (K * Q + K / (2 * Q))) * 4 * Y ≤
        243 / 2 * n * (A * Q) * (F * E) * 4 * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by norm_num)) hY0.le
    _ = 486 * n * (A * Q * Y * (F * E)) := by ring
    _ ≤ y ^ 2 * (A * Q * Y * (F * E)) := mul_le_mul_of_nonneg_right h3 h7
    _ = y ^ 2 * (A * Q) * Y * (F * E) := by ring
    _ ≤ Real.exp (y ^ 2 / 50) * (F * E) := mul_le_mul_of_nonneg_right h4 h6
    _ ≤ 1 := h5

end Numbers

/-! ## 4. The effective weight splits, from a gap and the fall of the second derivatives -/

section Exchange

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}
  [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ} {D P : ℕ} {w : ℕ → ℕ}
  {A B : Finset (Site4D (side N L 0))}

/-- **THE LAW OVER ONE COARSEST FIELD IN ONE BALL, IN POWERS OF THE SIDE.** The number `K i` is the
sharpness of the step `i`, and `P` is a fixed power.
* A ball of two spacings is rough with a chance of at most `L i ^ (-(24 D + 51))`, over every
  outside of its surroundings of three spacings that is clean next to it.
* The second derivatives of its effective potential are at least `K i / L i ^ P` in the directions
  that vanish at the cells beyond one spacing. Their rows are at most `K i * L i ^ P`, with a weight
  that grows with the rate `L i ^ (-P)` for each block of the distance. The rest has a table with
  rows of at most half the gap. -/
def LawInPowers (D P : ℕ) (K : ℕ → ℝ) {J : Set (SiteCell N L T)}
    {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}
    (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference (siteTower (radii L w) A B 2 3) p)
    (hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
      ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J)
    (s : H → ℝ) (β : ℝ) (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H) : Prop :=
  RareAndConvex hρ hu hp hJ s β m a W (spacing L (radii L w))
    (fun i ↦ (scale L i : ℝ) / (L i : ℝ) ^ P) (fun i ↦ K i / (L i : ℝ) ^ P)
    (fun i ↦ K i * (L i : ℝ) ^ P) (fun i ↦ K i / (2 * (L i : ℝ) ^ P))
    (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3)

/-- THE TWO PROPERTIES WITH A PROFILE FROM THE LAW IN POWERS OF THE SIDE, if the radius of every
step is at least the power `2 P + 2` of its side. -/
theorem LawInPowers.rareAndCurved {J : Set (SiteCell N L T)}
    {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}
    {hρ : ∀ j, SmallSide H hc (ρ j)} {hu : ∀ j z, Continuous (u j z)}
    {hp : Reference (siteTower (radii L w) A B 2 3) p}
    {hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
      ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J}
    {s : H → ℝ} {β : ℝ} {m a : ℕ → ℝ} {W : Link4D (side N L 0) → H} {K : ℕ → ℝ}
    (hW : LawInPowers D P K hρ hu hp hJ s β m a W) (h : SlowSides D L w)
    (hP : ∀ i, 28 * D + P + 61 ≤ L i) (hw : ∀ i, L i ^ (2 * P + 2) ≤ w i)
    (hn : 486 * lieDimSubgroup H hc ≤ 1200 ^ 2) (hK : ∀ i, 0 < K i)
    (hKρ : ∀ i, K i * ρ i ^ 2 ≤ Real.exp (L i)) :
    RareAndCurved hρ hu hp hJ s β m a W (spacing L (radii L w)) (gapError D L)
      (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3) := by
  have hL : ∀ i, (1200 : ℝ) ≤ L i := fun i ↦
    (by norm_num : (1200 : ℝ) ≤ 1500).trans (by exact_mod_cast h.large i)
  have hL0 : ∀ i, (0 : ℝ) < L i := fun i ↦ by linarith [hL i]
  have hq0 : ∀ i, (0 : ℝ) < (L i : ℝ) ^ P := fun i ↦ pow_pos (hL0 i) P
  have hq1 : ∀ i, (1 : ℝ) ≤ (L i : ℝ) ^ P := fun i ↦ one_le_pow₀ (by linarith [hL i])
  have hS : ∀ i, (0 : ℝ) < scale L i := fun i ↦ scale_pos i
  have hR : ∀ i, 0 < radii L w i := fun i ↦ by
    have e1 := h.three_le i
    have e2 := h.large i
    exact Nat.mul_pos (by omega) (by omega)
  -- the height of the profile is at least the square of the side
  have hb : ∀ i, (L i : ℝ) ^ 2 / 6 ≤ (3 * (L i : ℝ) ^ P)⁻¹ * ((scale L i : ℝ) / (L i : ℝ) ^ P) *
      spacing L (radii L w) i / 2 := fun i ↦ by
    have e1 : ((L i : ℝ) ^ P) ^ 2 * (L i : ℝ) ^ 2 ≤ w i := by
      have e2 : ((L i : ℝ) ^ P) ^ 2 * (L i : ℝ) ^ 2 = ((L i ^ (2 * P + 2) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        ring
      rw [e2]
      exact Nat.cast_le.2 (hw i)
    have e3 : spacing L (radii L w) i = (w i : ℝ) / (scale L i : ℝ) := by
      unfold spacing radii
      rw [scale_cast_succ, Nat.cast_mul]
      exact mul_div_mul_right _ _ (hL0 i).ne'
    have e4 := hq0 i
    have e5 := hS i
    have e6 : (3 * (L i : ℝ) ^ P)⁻¹ * ((scale L i : ℝ) / (L i : ℝ) ^ P) *
        ((w i : ℝ) / (scale L i : ℝ)) / 2 =
          (scale L i : ℝ) / (scale L i : ℝ) * ((w i : ℝ) / ((L i : ℝ) ^ P) ^ 2 / 6) := by ring
    have e7 : (L i : ℝ) ^ 2 ≤ (w i : ℝ) / ((L i : ℝ) ^ P) ^ 2 := by
      rw [le_div_iff₀ (pow_pos e4 2), mul_comm]
      exact e1
    rw [e3, e6, div_self e5.ne', one_mul]
    linarith
  refine RareAndConvex.rareAndCurved (ε := fun i ↦ (3 * (L i : ℝ) ^ P)⁻¹)
    (M := matesCount (radii L w) 3 1) hW (fun _ ↦ rfl) (fun i ↦ spacing_pos hR i)
    (fun i ↦ div_pos (hS i) (hq0 i)) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_) (fun c ↦ card_siteBall_le (radii L w) A B (Nat.le_succ 2) c) (fun i ↦ ?_)
  · exact inv_pos.2 (mul_pos three_pos (hq0 i))
  · exact inv_le_one_of_one_le₀ (by linarith [hq1 i])
  · have e1 := hq0 i
    have e2 := div_pos (hK i) e1
    have e3 : 8 * (3 * (L i : ℝ) ^ P)⁻¹ ^ 2 * (K i * (L i : ℝ) ^ P) =
        (L i : ℝ) ^ P / (L i : ℝ) ^ P * (8 / 9 * (K i / (L i : ℝ) ^ P)) := by ring
    rw [div_self e1.ne', one_mul] at e3
    refine (le_of_eq e3).trans ?_
    linarith
  · refine le_of_eq ?_
    ring
  · exact add_nonneg (mul_pos (hK i) (hq0 i)).le
      (div_pos (hK i) (mul_pos two_pos (hq0 i))).le
  · have e1 : 8 * (matesCount (radii L w) 3 1 i : ℝ) ≤ (L i : ℝ) ^ (4 * D + 8) := by
      exact_mod_cast h.eight_mates_le i
    exact profile_error_le (hL i) (Nat.cast_le.2 (hP i)) hn e1 (hK i) (hKρ i) (hb i)

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, FROM THE CHANCE OF A
ROUGH BALL, A GAP AND THE FALL OF THE SECOND DERIVATIVES.** `T` block steps with random frames over
Wilson's weight, with values in a closed subgroup of the unitary matrices, with slowly growing
sides `L i ≥ 1500` and with radii of `w i` blocks between the powers `2 P + 2` and `D` of the side.
Four coarsest fields agree off `A` and `B`, where they are one field `V₀₀`. For every pair of
coarsest fields that are `V₀₀` there and differ from each other only next to `B` let there be common
reference values for which the law over each of the two fields has, in one ball, the two properties
of `LawInPowers`. Then the mixed difference of the logarithm of the effective weight is at most
`16 a₀ c₀ |A| ^ 2 L₀ ^ (-(4 D + 9) (n₀ + 1))`, if `A` and `B` are farther apart than
`75 w₀ (n₀ + 1) + 78 w₀` links of the coarsest lattice. The number of the steps does not enter. -/
theorem effWeight_exchange_of_gap_and_fall (h : SlowSides D L w)
    (hP : ∀ i, 28 * D + P + 61 ≤ L i) (hw : ∀ i, L i ^ (2 * P + 2) ≤ w i)
    (hn : 486 * lieDimSubgroup H hc ≤ 1200 ^ 2) {s : H → ℝ} (hs : Continuous s)
    (hs' : ∀ g v, s (g * v * g⁻¹) = s v) {k k₀ : ℝ} (hk : 0 ≤ k) (hk₀ : 0 < k₀)
    (hk₁ : chartSlope hc k ≤ k₀)
    (hs1 : ∀ v v' : H, |s v - s v'| ≤ matrixSize k v v') (β : ℝ) {m a : ℕ → ℝ}
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a 0) (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (hψ : ∀ j z, TurnWeight (turnDensity u j z)) (hT : 0 < T)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpath : ShortPaths s c₀)
    (hroom : ∀ i, weightSlope T β m a i * k₀ * ρ i ≤ (L i : ℝ) ^ strides L i)
    {K : ℕ → ℝ} (hK : ∀ i, 0 < K i) (hKρ : ∀ i, K i * ρ i ^ 2 ≤ Real.exp (L i))
    (hA : A.Nonempty) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → H}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ)
    (hin : ∀ W W' : Link4D (side N L 0) → H, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H)
        (hp : Reference (siteTower (radii L w) A B 2 3) p)
        (hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
          ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J),
          LawInPowers D P K hρ hu hp hJ s β m a W ∧ LawInPowers D P K hρ hu hp hJ s β m a W')
    {n₀ : ℕ} (hAB : ∀ b ∈ B, ∀ a' ∈ A, ((n₀ : ℝ) + 1) * (75 * w 0) + 78 * w 0 <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c₀ * A.card) * (A.card * ((L 0 : ℝ) ^ ((4 * D + 9) * (n₀ + 1)))⁻¹) :=
  effWeight_exchange_of_slow_sides h hs hs' hk hk₀ hk₁ hs1 β hm ha ha₀ hρ hu hψ hT hc₀ hpath hroom
    hA h1 h1' h2 h2' (fun W W' hW hW' ↦ by
      obtain ⟨J, p, hp, hJ, h3, h4⟩ := hin W W' hW hW'
      exact ⟨J, p, hp, hJ, h3.rareAndCurved h hP hw hn hK hKρ,
        h4.rareAndCurved h hP hw hn hK hKρ⟩) hAB

/-- **SU(2) WITH WILSON'S WEIGHT: THE EFFECTIVE WEIGHT SPLITS ACROSS A CLEAN LAYER, FROM THE CHANCE
OF A ROUGH BALL, A GAP AND THE FALL OF THE SECOND DERIVATIVES**, at every coupling `β`, with a bound
that sees neither `β` nor the number of the steps. The boxes have half sides `ρ i` of at most a
third of the radius of the exponential chart. The sharpness `K i` of the law in one ball times the
square of `ρ i` is at most the exponential of the side `L i`. The other letters are those of
`effWeight_exchange_of_gap_and_fall`; the frames of a fine site are pulled to the unit with any
numbers `b`. -/
theorem su2_effWeight_exchange_of_gap_and_fall (h : SlowSides D L w)
    (hP : ∀ i, 28 * D + P + 61 ≤ L i) (hw : ∀ i, L i ^ (2 * P + 2) ≤ w i) (β : ℝ) {m a : ℕ → ℝ}
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a 0) (h0 : ∀ j, 0 < ρ j)
    (h1 : ∀ j, ρ j ≤ haarChartRadius su2Subgroup isClosed_su2Subgroup / 3)
    (b : (j : ℕ) → Site4D (side N L (j + 1)) → Seat → ℝ) (hT : 0 < T)
    (hroom : ∀ i, weightSlope T β m a i * 6 * ρ i ≤ (L i : ℝ) ^ strides L i)
    {K : ℕ → ℝ} (hK : ∀ i, 0 < K i) (hKρ : ∀ i, K i * ρ i ^ 2 ≤ Real.exp (L i))
    (hA : A.Nonempty) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → SU2Group}
    (hV : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (hV' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (hW : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (hW' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ)
    (hin : ∀ W W' : Link4D (side N L 0) → SU2Group, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → su2Subgroup) → Seat → su2Subgroup)
        (hp : Reference (siteTower (radii L w) A B 2 3) p)
        (hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
          ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J),
          LawInPowers D P K (fun j ↦ smallSide_su2 (h0 j) (h1 j))
              (fun j z ↦ (tracePull_weight (b j z)).1) hp hJ trace2 β m a W ∧
            LawInPowers D P K (fun j ↦ smallSide_su2 (h0 j) (h1 j))
              (fun j z ↦ (tracePull_weight (b j z)).1) hp hJ trace2 β m a W') {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, ((n₀ : ℝ) + 1) * (75 * w 0) + 78 * w 0 <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight trace2 β m a T V₁₁) - Real.log (effWeight trace2 β m a T V₁₀) -
      Real.log (effWeight trace2 β m a T V₀₁) + Real.log (effWeight trace2 β m a T V₀₀)| ≤
        16 * (a 0 * (2 * Real.pi) * A.card) *
          (A.card * ((L 0 : ℝ) ^ ((4 * D + 9) * (n₀ + 1)))⁻¹) := by
  have hn : 486 * lieDimSubgroup su2Subgroup isClosed_su2Subgroup ≤ 1200 ^ 2 :=
    (Nat.mul_le_mul_left 486 lieDim_su2_le).trans (by norm_num)
  refine su2_effWeight_exchange h β hm ha ha₀ h0 h1 b hT hroom hA hV hV' hW hW'
    (fun W W' h3 h4 ↦ ?_) hAB
  obtain ⟨J, p, hp, hJ, h5, h6⟩ := hin W W' h3 h4
  exact ⟨J, p, hp, hJ, h5.rareAndCurved h hP hw hn hK hKρ, h6.rareAndCurved h hP hw hn hK hKρ⟩

end Exchange

end

end Aperanton.GapAndFallOfTheSecondDerivatives4D
