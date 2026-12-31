/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevelAgainstWeightsOfTheLevels4D

/-!
# A block through a chain of means reads a region, at the near fields of every depth

Namespace `Aperanton.ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D`.

## What it binds

`IsMean E` (root 2845): a functional that is additive, homogeneous and monotone on the bounded
measurable functions (`BddMeas`, root 2680) and one at the function one; `MeanChain` (root 2845): a
mean at every level and, for each step, a mean of the functions of the level `i + 1` at every point
of the level `i`.

## What it holds

The levels are the fields of a ladder of steps, the level `r` the last one. `N i` is the set of the
fields of the level `i` that are near the unit round one place, whatever they are elsewhere, `C i`
the set of those with enough clean collars round it. The blocks `A i` are the conditional means of a
function of the last level.

1. LINEAR FUNCTIONALS of bounded measurable functions (`bddMeas_sum`, `indicator_one_bounds`,
   `bddMeas_indicator_one`, `IsLin`, `isLin_of_isMean`, `lin_sum`); the mean of the product of two
   functions with values in `[0, 1]` is at most `t s` when their means are at most `t ^ 2` and
   `s ^ 2` (`mean_mul_le`).
2. STEPS IN A ROW AND RUNS OF ROUGH LEVELS (`StepChain`, `stepChain_of_meanChain`, `stepsTo`,
   `StepChain.stepsTo_meas`, `StepChain.stepsTo_isMean`, `StepChain.telescope`, `runs`,
   `runs_succ`, `runs_bounds`): the mean of the product of the indicators of the rough fields at
   `k` levels in a row; THE WEIGHT OF THE RUNS, a run of `k` levels with the factor `(2 g) ^ k`,
   and its value under a linear functional (`runWeight`, `bddMeas_runWeight`, `one_le_runWeight`,
   `lin_runWeight`, `lin_runWeight_le`, `runWeight_step`). RUNS FROM ANY DEPTH: a bound of the runs
   right behind a near field gives one of the runs that begin at any later level (`roughOf`,
   `roughOf_bounds`, `StepChain.runs_behind_le`, `sum_run_le`).
3. THE BLOCK AGAINST A FUNCTION GIVEN LEVEL BY LEVEL (`Shares`, `Shares.v_le`, `LevelWeight`,
   `LevelBlocks`): let `a r = A r`; at the clean fields let `a i` be the one-step mean of
   `a (i + 1)` within the share `δ i` of `H (i + 1) Θ i`, off them the number `m i`; behind the
   start level let `|a i - m i| ≤ H i W i`, for a weight `W` of the levels whose one-step means are
   at most `Θ`. When the means of `Θ` from a near clean field are at most three, and at most
   `3 u i` over the fields of the level `i` that are not clean, and `2 g u (i + 1) ≤ u i`, then at
   the near clean fields of the start level `|A - a| ≤ 24 g u H`, whatever the number of levels
   (`LevelBlocks.abs_sub_le`).
4. RELATIVE SHARES AND RARE RUNS GIVE THESE HYPOTHESES (`NearBlocks`, `RareRuns`, `Shares.mono`,
   `NearBlocks.dist_meas`, `RareRuns.run_behind`, `runW`, `NearBlocks.abs_le_runWeight`,
   `RareRuns.mean_runWeight_le`, `RareRuns.mean_dirty_runWeight_le`, `RareRuns.levelWeight`,
   `NearBlocks.abs_block_sub_le`): the share is one of the mean of `|a (i + 1) - m (i + 1)|`; from
   EVERY NEAR FIELD, WHATEVER IT IS ELSEWHERE, `k` rough levels right behind it have at most the
   mean `(v ^ k) ^ 2 / 2`; nothing is asked from a rough field, and the block is asked to be near
   its number only at the levels behind the start level.
5. ONE STEP SEES THE FUNCTION OF THE REGION (`cutPart`, `NearBlocks.abs_cutPart_le`,
   `NearBlocks.abs_step_sub_cutPart_le`): at a near clean field of the start level

       |A - m (i + 1) - (one-step mean of (a (i + 1) - m (i + 1)) at the near clean fields)|
         ≤ (25 g u (i + 1) + 3 v) H (i + 1) ,

   the function under the mean being at most `H (i + 1) / 2`.
6. THE RECURSION OVER THE LEVELS CLOSES (`near_of_steps`): each level is the start level once, with
   its own functions and clean sets, and what is asked of it reads the bound of the block at the
   levels behind it alone.
7. WHAT A FLOOR LEAVES, AND THE BOUNDARY CASES (`Shares.share_le`, `shares_of_fall`,
   `floor_of_running`, `bddMeas_bool`, `isMean_two`, `isMean_at`, `floor_carried`, `kept_rough`):
   the shares that are allowed are those that fall by `2 g` from a level to the next; a floor
   `exp (- c κ i)` falls so when `c b ≥ log (2 g)`, `b` the growth of the sharpness from a level to
   the next; a share `ε` of the last step alone is carried to the start level as
   `ε g ^ (n + 1) / 4`; and a rough field that the steps keep, of the probability `p` at every
   single level, gives the block `p s g ^ (n + 1)`.

## The names that this module holds

`bddMeas_sum`; `indicator_one_bounds`; `bddMeas_indicator_one`; `IsLin`; `isLin_of_isMean`;
`lin_sum`; `mean_mul_le`; `StepChain`; `stepChain_of_meanChain`; `stepsTo`;
`StepChain.stepsTo_meas`; `StepChain.stepsTo_isMean`; `StepChain.telescope`; `runs`; `runs_succ`;
`runs_bounds`; `runWeight`; `bddMeas_runWeight`; `one_le_runWeight`; `lin_runWeight`;
`lin_runWeight_le`; `runWeight_step`; `roughOf`; `roughOf_bounds`; `StepChain.runs_behind_le`;
`sum_run_le`; `Shares`; `LevelWeight`; `LevelBlocks`; `Shares.v_le`; `LevelBlocks.abs_sub_le`;
`NearBlocks`; `RareRuns`; `Shares.mono`; `NearBlocks.dist_meas`; `RareRuns.run_behind`; `runW`;
`NearBlocks.abs_le_runWeight`; `RareRuns.mean_runWeight_le`; `RareRuns.mean_dirty_runWeight_le`;
`RareRuns.levelWeight`; `NearBlocks.abs_block_sub_le`; `cutPart`; `NearBlocks.abs_cutPart_le`;
`NearBlocks.abs_step_sub_cutPart_le`; `near_of_steps`; `Shares.share_le`; `shares_of_fall`;
`floor_of_running`; `bddMeas_bool`; `isMean_two`; `isMean_at`; `floor_carried`; `kept_rough`.

## The domain of the statement

Every sequence of measurable spaces, every chain of steps between them, every number of steps. No
topology, no group and no lattice enters.

## The proof

The difference `A i - a i` is its own one-step mean plus an error; the error of a level is at most
the share of the level, or the indicator of the fields that are not clean, times the weight of the
step. All means are taken from a near clean field: a run and a level that is not clean have together
at most the product of the roots of their means. The statement goes from the last level back: at a
level it reads the statements at the levels behind it. For the runs: either the last level before a
run is near, or the run is longer by one.

## The constants at the values the hypotheses force

For the mean of one cell of the last level the sizes `H` grow by the factor `g = 32` from a level
to the next, sixteen for the volume and two for all else. With the coupling `κ` large, near fields
up to a power of `log κ` times `κ ^ (-1/2)` and `n + C k` clean collars asked at the depth `k`,
the numbers `v` and `u` fall faster than every power of `κ`, and `2 g u (i + 1) ≤ u i` is a lower
bound of `C`; a floor that runs asks `c b ≥ log 64`. The clean fields are therefore those with a
NUMBER of clean collars. The event that one given block is not near has no such floor: a gauge
transformation constant on the block moves it out of the near set at the price of the eight coarse
links at the block, so its exponent is at most `(a/κ) r₀²/128`, and `c b ≥ log 64` would ask
`(a/κ) r₀² ≥ 4134` at `b = 0.1288`, the growth of the sharpness of SU(2) for one doubling. AGAINST
THE QUANTITY IT STANDS BESIDE: the share is asked to be small against the relative size
`κ ^ (-1/2)` of the first correction to the quadratic part of the block.

## The row

Root 2843 makes the block of a function constant along a hole at every level within a relative error
times the mean of its absolute value, and root 2845 pairs blocks with functions of the outside
against weights of the levels. Here every level has its own number `m i`, and the error is a share
of the distance of the block to that number, which falls with the depth of the last level. The
relative shares are what a relative mixing across rings of blocks (roots 2624, 2738, 2857) gives.

## The controls

With `C i` every field, `δ = 0` and `a = A` the difference is zero. With no step the statement is
`a r = A r`. `floor_carried` and `kept_rough` are chains on two fields at which one hypothesis is
left out and the conclusion fails at a finite depth. The forged claim puts the number `v` of the
runs in the place of the growth `g` in the share.

## The field it works towards

The mean of a cell field given the field of a level is a number plus a quadratic function of the
field near the cell plus a small rest, uniformly in the number of levels between the cell and the
field: the four-point member and the moment clause of the second premise of the end theorem of SU(2)
(root 2769). `cutPart` is the function that the law of a cluster of links reads (the module
TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D).
-/

set_option autoImplicit false

namespace Aperanton.ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D

open MeasureTheory Finset
open scoped BigOperators
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_add bddMeas_const_mul)
open Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D
  (IsMean bddMeas_abs bddMeas_sub MeanChain)

noncomputable section

/-! ## Section 1. Linear functionals of bounded measurable functions -/

section Functional

variable {X : Type*} [MeasurableSpace X] {E L : (X → ℝ) → ℝ}

theorem bddMeas_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, BddMeas (f i)) :
    BddMeas fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bddMeas_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact bddMeas_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [MeasurableSpace X] in
theorem indicator_one_bounds (s : Set X) (x : X) :
    0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) x ∧ s.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

theorem bddMeas_indicator_one {s : Set X} (hs : MeasurableSet s) :
    BddMeas (s.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨measurable_const.indicator hs, 1, fun x ↦ abs_le.mpr
    ⟨by linarith [(indicator_one_bounds s x).1], (indicator_one_bounds s x).2⟩⟩

/-- **(1) `IsLin`.** A functional that is additive on the bounded measurable functions and
    homogeneous. -/
structure IsLin (L : (X → ℝ) → ℝ) : Prop where
  add : ∀ f g : X → ℝ, BddMeas f → BddMeas g → L (fun x ↦ f x + g x) = L f + L g
  smul : ∀ (c : ℝ) (f : X → ℝ), L (fun x ↦ c * f x) = c * L f

theorem isLin_of_isMean (h : IsMean E) : IsLin E := ⟨h.add, h.smul⟩

theorem lin_sum (h : IsLin L) {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, BddMeas (f i)) : L (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have k := h.smul 0 fun _ ↦ 0
    simp only [zero_mul] at k
    exact k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ∀ i ∈ s, BddMeas (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h.add (f a) (fun x ↦ ∑ i ∈ s, f i x) (hf a (Finset.mem_insert_self a s))
      (bddMeas_sum s hs)).trans (congrArg (fun y ↦ L (f a) + y) (ih hs))

/-- **(1) `mean_mul_le`.** The mean of the product of two functions with values in `[0, 1]`, from
    the squares of two numbers above their means. -/
theorem mean_mul_le (h : IsMean E) {a b : X → ℝ} (ha : BddMeas a) (hb : BddMeas b)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hat : E a ≤ t ^ 2) (hbs : E b ≤ s ^ 2) :
    E (fun x ↦ a x * b x) ≤ t * s := by
  have k1 : E (fun x ↦ a x * b x) ≤ t ^ 2 :=
    (h.mono _ _ (bddMeas_mul ha hb) ha fun x ↦ mul_le_of_le_one_right (ha0 x) (hb1 x)).trans hat
  have k2 : E (fun x ↦ a x * b x) ≤ s ^ 2 :=
    (h.mono _ _ (bddMeas_mul ha hb) hb fun x ↦ mul_le_of_le_one_left (hb0 x) (ha1 x)).trans hbs
  rcases le_total t s with hts | hts
  · have k := mul_le_mul_of_nonneg_left hts ht
    rw [sq] at k1
    exact k1.trans k
  · have k := mul_le_mul_of_nonneg_right hts hs
    rw [sq] at k2
    exact k2.trans k

end Functional

/-! ## Section 2. A chain of steps, and the runs of rough levels -/

section Chain

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **(2) `StepChain`.** `r` STEPS: for each `i < r` a mean of the functions of the level `i + 1` at
    every point of the level `i`, that takes bounded measurable functions to such functions. -/
structure StepChain (r : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) : Prop where
  isMean : ∀ i < r, ∀ x : Ω i, IsMean fun f ↦ step i f x
  meas : ∀ i < r, ∀ f : Ω (i + 1) → ℝ, BddMeas f → BddMeas (step i f)

variable {r : ℕ} {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ}

/-- The steps of a chain of means (root 2845). -/
theorem stepChain_of_meanChain {mean : (i : ℕ) → (Ω i → ℝ) → ℝ} (h : MeanChain r mean step) :
    StepChain r step := ⟨h.step_isMean, h.step_meas⟩

/-- **(2) `stepsTo`.** `k` steps in a row: the mean at a point of the level `i` of a function of the
    level `i + k`. -/
def stepsTo (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) (i : ℕ) :
    (k : ℕ) → (Ω (i + k) → ℝ) → Ω i → ℝ
  | 0, f => f
  | k + 1, f => stepsTo step i k (step (i + k) f)

theorem StepChain.stepsTo_meas (h : StepChain r step) (i : ℕ) : ∀ k, i + k ≤ r →
    ∀ f : Ω (i + k) → ℝ, BddMeas f → BddMeas (stepsTo step i k f) := by
  intro k
  induction k with
  | zero => exact fun _ f hf ↦ hf
  | succ k ih => exact fun hk f hf ↦ ih (by omega) _ (h.meas (i + k) (by omega) f hf)

/-- **(2) `StepChain.stepsTo_isMean`.** Steps in a row are a mean at every point. -/
theorem StepChain.stepsTo_isMean (h : StepChain r step) (i : ℕ) : ∀ k, i + k ≤ r →
    ∀ x : Ω i, IsMean fun f : Ω (i + k) → ℝ ↦ stepsTo step i k f x := by
  intro k
  induction k with
  | zero => exact fun _ x ↦ ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ hfg ↦ hfg x, rfl⟩
  | succ k ih =>
    intro hk x
    have hE := ih (by omega) x
    have hs := h.isMean (i + k) (by omega)
    have hm := h.meas (i + k) (by omega)
    refine ⟨fun f g hf hg ↦ ?_, fun c f ↦ ?_, fun f g hf hg hfg ↦ ?_, ?_⟩
    · have e : step (i + k) (fun y ↦ f y + g y) =
          fun z ↦ step (i + k) f z + step (i + k) g z := funext fun z ↦ (hs z).add f g hf hg
      change stepsTo step i k (step (i + k) fun y ↦ f y + g y) x = _
      rw [e]
      exact hE.add _ _ (hm f hf) (hm g hg)
    · have e : step (i + k) (fun y ↦ c * f y) = fun z ↦ c * step (i + k) f z :=
        funext fun z ↦ (hs z).smul c f
      change stepsTo step i k (step (i + k) fun y ↦ c * f y) x = _
      rw [e]
      exact hE.smul c _
    · exact hE.mono _ _ (hm f hf) (hm g hg) fun z ↦ (hs z).mono f g hf hg hfg
    · have e : step (i + k) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := funext fun z ↦ (hs z).one
      change stepsTo step i k (step (i + k) fun _ ↦ 1) x = 1
      rw [e]
      exact hE.one

/-- **(2) `StepChain.telescope`.** A function of every level that is its one-step mean plus an error
    is the sum of the means of the errors behind it and the mean of the function at a later
    level. -/
theorem StepChain.telescope (h : StepChain r step) {D e : (i : ℕ) → Ω i → ℝ}
    (mD : ∀ i ≤ r, BddMeas (D i)) (me : ∀ i < r, BddMeas (e i))
    (hD : ∀ i < r, ∀ x, D i x = step i (D (i + 1)) x + e i x) (i : ℕ) (x : Ω i) :
    ∀ n, i + n ≤ r → D i x =
      ∑ j ∈ range n, stepsTo step i j (e (i + j)) x + stepsTo step i n (D (i + n)) x := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero, zero_add]
    rfl
  | succ n ih =>
    intro hn
    have hE := h.stepsTo_isMean i n (by omega) x
    have k1 : stepsTo step i n (D (i + n)) x =
        stepsTo step i n (step (i + n) (D (i + n + 1))) x + stepsTo step i n (e (i + n)) x := by
      have e1 : D (i + n) = fun y ↦ step (i + n) (D (i + n + 1)) y + e (i + n) y :=
        funext fun y ↦ hD (i + n) (by omega) y
      have k2 := hE.add (step (i + n) (D (i + n + 1))) (e (i + n))
        (h.meas (i + n) (by omega) _ (mD (i + n + 1) (by omega))) (me (i + n) (by omega))
      rw [← k2, ← e1]
    have k3 : stepsTo step i (n + 1) (D (i + (n + 1))) x =
        stepsTo step i n (step (i + n) (D (i + n + 1))) x := rfl
    rw [ih (by omega), k1, k3, Finset.sum_range_succ]
    ring

/-- **(2) `runs`.** A RUN OF `k` ROUGH LEVELS: for a function `R i` of every level with values in
    `[0, 1]`, one at the rough fields, the mean at a field of the level `i` of the product of `R` at
    the levels `i, …, i + k - 1`. -/
def runs (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) (R : (i : ℕ) → Ω i → ℝ) :
    (k : ℕ) → (i : ℕ) → Ω i → ℝ
  | 0, _ => fun _ ↦ 1
  | 1, i => R i
  | k + 2, i => fun x ↦ R i x * step i (runs step R (k + 1) (i + 1)) x

variable {R : (i : ℕ) → Ω i → ℝ}

/-- **(2) `runs_succ`.** A run begins with a rough field and goes on at the next level. -/
theorem runs_succ (h : StepChain r step) {i : ℕ} (hi : i < r) (k : ℕ) (x : Ω i) :
    runs step R (k + 1) i x = R i x * step i (runs step R k (i + 1)) x := by
  cases k with
  | zero =>
    have e : step i (runs step R 0 (i + 1)) x = 1 := (h.isMean i hi x).one
    rw [e, mul_one]
    rfl
  | succ k => rfl

theorem runs_bounds (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) : ∀ k i, i + k ≤ r + 1 →
      BddMeas (runs step R k i) ∧ ∀ x, 0 ≤ runs step R k i x ∧ runs step R k i x ≤ 1 := by
  intro k
  induction k with
  | zero => exact fun i _ ↦ ⟨bddMeas_const 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  | succ k ih =>
    intro i hk
    rcases Nat.lt_or_ge i r with hir | hir
    · obtain ⟨m1, b1⟩ := ih (i + 1) (by omega)
      have e : runs step R (k + 1) i = fun x ↦ R i x * step i (runs step R k (i + 1)) x :=
        funext fun x ↦ runs_succ h hir k x
      have hb : ∀ x, 0 ≤ step i (runs step R k (i + 1)) x ∧
          step i (runs step R k (i + 1)) x ≤ 1 := fun x ↦
        ⟨(h.isMean i hir x).nonneg m1 fun y ↦ (b1 y).1,
          (h.isMean i hir x).le_const m1 fun y ↦ (b1 y).2⟩
      rw [e]
      exact ⟨bddMeas_mul (mR i hir.le) (h.meas i hir _ m1), fun x ↦
        ⟨mul_nonneg (hR i hir.le x).1 (hb x).1,
          (mul_le_of_le_one_right (hR i hir.le x).1 (hb x).2).trans (hR i hir.le x).2⟩⟩
    · obtain rfl : k = 0 := by omega
      have hi : i ≤ r := by omega
      exact ⟨mR i hi, hR i hi⟩

/-- **(2) `runWeight`.** THE WEIGHT OF THE RUNS behind a field of the level `i` with `n` levels
    behind it: a run of `k` rough levels with the factor `(2 g) ^ k`, and one more factor `s` for a
    run that reaches the last level. -/
def runWeight (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) (R : (i : ℕ) → Ω i → ℝ) (g s : ℝ)
    (n i : ℕ) (x : Ω i) : ℝ :=
  ∑ k ∈ range (n + 1), (2 * g) ^ k * runs step R k i x +
    (2 * g) ^ n * s * runs step R (n + 1) i x

variable {g s : ℝ}

theorem bddMeas_runWeight (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) {n i : ℕ} (hn : i + n ≤ r) :
    BddMeas (runWeight step R g s n i) := by
  have m : ∀ k, k ≤ n + 1 → BddMeas (runs step R k i) := fun k hk ↦
    (runs_bounds h mR hR k i (by omega)).1
  exact bddMeas_add (bddMeas_sum _ fun k hk ↦ bddMeas_const_mul _
    (m k (by have := Finset.mem_range.mp hk; omega))) (bddMeas_const_mul _ (m (n + 1) le_rfl))

/-- The weight of the runs is at least one. -/
theorem one_le_runWeight (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) (hg : 0 ≤ g) (hs : 0 ≤ s) {n i : ℕ}
    (hn : i + n ≤ r) (x : Ω i) : 1 ≤ runWeight step R g s n i x := by
  have b : ∀ k, k ≤ n + 1 → 0 ≤ runs step R k i x := fun k hk ↦
    ((runs_bounds h mR hR k i (by omega)).2 x).1
  have hg2 : ∀ k : ℕ, 0 ≤ (2 * g) ^ k := fun k ↦ pow_nonneg (mul_nonneg zero_le_two hg) k
  unfold runWeight
  have k1 : (1 : ℝ) ≤ ∑ k ∈ range (n + 1), (2 * g) ^ k * runs step R k i x := by
    have k2 := Finset.single_le_sum (s := range (n + 1))
      (f := fun k ↦ (2 * g) ^ k * runs step R k i x)
      (fun k hk ↦ mul_nonneg (hg2 k) (b k (by have := Finset.mem_range.mp hk; omega)))
      (Finset.mem_range.mpr (Nat.succ_pos n))
    refine le_trans (le_of_eq ?_) k2
    change (1 : ℝ) = (2 * g) ^ 0 * 1
    rw [pow_zero, mul_one]
  have k3 := mul_nonneg (mul_nonneg (hg2 n) hs) (b (n + 1) le_rfl)
  linarith

/-- **(2) `lin_runWeight`.** A linear functional of the weight of the runs. -/
theorem lin_runWeight (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) {n i : ℕ} (hn : i + n ≤ r) {L : (Ω i → ℝ) → ℝ}
    (hL : IsLin L) : L (runWeight step R g s n i) =
      ∑ k ∈ range (n + 1), (2 * g) ^ k * L (runs step R k i) +
        (2 * g) ^ n * s * L (runs step R (n + 1) i) := by
  have m : ∀ k, k ≤ n + 1 → BddMeas (runs step R k i) := fun k hk ↦
    (runs_bounds h mR hR k i (by omega)).1
  have m' : ∀ k ∈ range (n + 1), BddMeas fun x ↦ (2 * g) ^ k * runs step R k i x := fun k hk ↦
    bddMeas_const_mul _ (m k (by have := Finset.mem_range.mp hk; omega))
  have k1 := hL.add (fun x ↦ ∑ k ∈ range (n + 1), (2 * g) ^ k * runs step R k i x)
    (fun x ↦ (2 * g) ^ n * s * runs step R (n + 1) i x) (bddMeas_sum _ m')
    (bddMeas_const_mul _ (m (n + 1) le_rfl))
  rw [lin_sum hL _ m', hL.smul] at k1
  refine k1.trans (congrArg (fun y ↦ y + _) (Finset.sum_congr rfl fun k _ ↦ ?_))
  exact hL.smul _ _

/-- **(2) `lin_runWeight_le`.** When the runs of `k` levels have at most the value `b v ^ k` with
    `4 g v ≤ 1` and `v s ≤ 1`, their weight has at most the value `3 b`. -/
theorem lin_runWeight_le (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) {n i : ℕ} (hn : i + n ≤ r) {L : (Ω i → ℝ) → ℝ}
    (hL : IsLin L) (hg : 0 ≤ g) (hs : 0 ≤ s) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hgv : 4 * g * v ≤ 1) (hvs : v * s ≤ 1)
    (hr : ∀ k, k ≤ n + 1 → L (runs step R k i) ≤ b * v ^ k) :
    L (runWeight step R g s n i) ≤ 3 * b := by
  have hg2 : 0 ≤ 2 * g := mul_nonneg zero_le_two hg
  have ht0 : 0 ≤ 2 * g * v := mul_nonneg hg2 hv
  have ht : 2 * g * v ≤ 1 / 2 := by linarith
  have k1 : ∀ k ∈ range (n + 1), (2 * g) ^ k * L (runs step R k i) ≤ b * (1 / 2) ^ k :=
    fun k hk ↦ by
      refine (mul_le_mul_of_nonneg_left (hr k (by have := Finset.mem_range.mp hk; omega))
        (pow_nonneg hg2 k)).trans ?_
      have e : (2 * g) ^ k * (b * v ^ k) = b * (2 * g * v) ^ k := by
        rw [mul_pow (2 * g) v k]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht k) hb
  have k2 : (2 * g) ^ n * s * L (runs step R (n + 1) i) ≤ b := by
    refine (mul_le_mul_of_nonneg_left (hr (n + 1) le_rfl)
      (mul_nonneg (pow_nonneg hg2 n) hs)).trans ?_
    have e : (2 * g) ^ n * s * (b * v ^ (n + 1)) = b * ((2 * g * v) ^ n * (v * s)) := by
      rw [mul_pow (2 * g) v n, pow_succ]
      ring
    rw [e]
    refine mul_le_of_le_one_right hb ((mul_le_of_le_one_right (pow_nonneg ht0 n) hvs).trans
      (pow_le_one₀ ht0 (by linarith)))
  rw [lin_runWeight h mR hR hn hL]
  have k3 := Finset.sum_le_sum k1
  rw [← Finset.mul_sum] at k3
  have k4 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (n + 1)) hb
  linarith

/-- **(2) `runWeight_step`.** The weight of the runs from a level to the next. -/
theorem runWeight_step (h : StepChain r step) (mR : ∀ i ≤ r, BddMeas (R i))
    (hR : ∀ i ≤ r, ∀ x, 0 ≤ R i x ∧ R i x ≤ 1) {n i : ℕ} (hn : i + (n + 1) ≤ r) (x : Ω i) :
    runWeight step R g s (n + 1) i x =
      1 + 2 * g * (R i x * step i (runWeight step R g s n (i + 1)) x) := by
  have hir : i < r := by omega
  have e := lin_runWeight (g := g) (s := s) h mR hR (n := n) (i := i + 1) (by omega)
    (isLin_of_isMean (h.isMean i hir x))
  have e1 : ∀ k ∈ range (n + 1), (2 * g) ^ (k + 1) * runs step R (k + 1) i x =
      2 * g * R i x * ((2 * g) ^ k * step i (runs step R k (i + 1)) x) := fun k _ ↦ by
    rw [runs_succ h hir k x, pow_succ]
    ring
  have e2 : (2 * g) ^ 0 * runs step R 0 i x = 1 := by
    change (2 * g) ^ 0 * 1 = 1
    rw [pow_zero, mul_one]
  have e3 : ∑ k ∈ range (n + 1 + 1), (2 * g) ^ k * runs step R k i x =
      ∑ k ∈ range (n + 1), (2 * g) ^ (k + 1) * runs step R (k + 1) i x +
        (2 * g) ^ 0 * runs step R 0 i x := Finset.sum_range_succ' _ _
  change ∑ k ∈ range (n + 1 + 1), (2 * g) ^ k * runs step R k i x +
    (2 * g) ^ (n + 1) * s * runs step R (n + 1 + 1) i x = _
  rw [e, e3, runs_succ h hir (n + 1) x, Finset.sum_congr rfl e1, ← Finset.mul_sum, e2]
  ring

/-- The rough fields of a level: one off the near set. -/
def roughOf (N : (i : ℕ) → Set (Ω i)) (i : ℕ) : Ω i → ℝ := (N i)ᶜ.indicator fun _ ↦ 1

omit [∀ i, MeasurableSpace (Ω i)] in
theorem roughOf_bounds (N : (i : ℕ) → Set (Ω i)) (i : ℕ) (x : Ω i) :
    0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := indicator_one_bounds _ x

/-- **(2) `StepChain.runs_behind_le`.** RUNS FROM ANY DEPTH. When, from every near field and
    whatever the field is elsewhere, `k` rough levels right behind it have at most the mean `b k`,
    then from a near field `k` rough levels that begin `j` levels deeper have at most the mean
    `b k + b (k + 1) + … + b (k + j)`: the last level before the run is near, or the run is longer
    by one. -/
theorem StepChain.runs_behind_le (h : StepChain r step) {N : (i : ℕ) → Set (Ω i)} {i₀ : ℕ}
    (mN : ∀ i ≤ r, MeasurableSet (N i)) {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hb : ∀ i, i₀ ≤ i → i < r → ∀ x ∈ N i, ∀ k, 1 ≤ k → i + k ≤ r →
      step i (runs step (roughOf N) k (i + 1)) x ≤ b k) :
    ∀ j k i, 1 ≤ k → i₀ ≤ i → i + j < r → i + j + k ≤ r → ∀ x ∈ N i,
      stepsTo step i (j + 1) (runs step (roughOf N) k (i + (j + 1))) x ≤
        ∑ p ∈ range (j + 1), b (k + p) := by
  have mR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦ bddMeas_indicator_one (mN i hi).compl
  have hR : ∀ i ≤ r, ∀ x, 0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := fun i _ x ↦
    roughOf_bounds N i x
  intro j
  induction j with
  | zero =>
    intro k i hk1 hi hir hk x hx
    have e : ∑ p ∈ range (0 + 1), b (k + p) = b k := Finset.sum_range_one _
    rw [e]
    exact hb i hi (by omega) x hx k hk1 (by omega)
  | succ j ih =>
    intro k i hk1 hi hir hk x hx
    have hl : i + (j + 1) < r := by omega
    have hE := h.stepsTo_isMean i (j + 1) hl.le x
    obtain ⟨m1, b1⟩ := runs_bounds h mR hR k (i + (j + 1) + 1) (by omega)
    obtain ⟨m2, b2⟩ := runs_bounds h mR hR (k + 1) (i + (j + 1)) (by omega)
    have ms := h.meas (i + (j + 1)) hl _ m1
    have hpt : ∀ y, step (i + (j + 1)) (runs step (roughOf N) k (i + (j + 1) + 1)) y ≤
        b k + runs step (roughOf N) (k + 1) (i + (j + 1)) y := fun y ↦ by
      by_cases hy : y ∈ N (i + (j + 1))
      · have k1 := hb (i + (j + 1)) (by omega) hl y hy k hk1 (by omega)
        linarith [(b2 y).1]
      · have e : roughOf N (i + (j + 1)) y = 1 := Set.indicator_of_mem hy _
        rw [runs_succ h hl k y, e, one_mul]
        linarith [hb0 k]
    have k1 := hE.mono _ _ ms (bddMeas_add (bddMeas_const (b k)) m2) hpt
    have k2 := hE.add (fun _ ↦ b k) (runs step (roughOf N) (k + 1) (i + (j + 1)))
      (bddMeas_const _) m2
    rw [hE.const] at k2
    have k3 := ih (k + 1) i (by omega) hi (by omega) (by omega) x hx
    have e : ∑ p ∈ range (j + 1 + 1), b (k + p) =
        ∑ p ∈ range (j + 1), b (k + 1 + p) + b k := by
      rw [Finset.sum_range_succ' (fun p ↦ b (k + p)) (j + 1)]
      exact congrArg (fun z ↦ z + b k)
        (Finset.sum_congr rfl fun p _ ↦ congrArg b (by omega))
    rw [e]
    change stepsTo step i (j + 1)
      (step (i + (j + 1)) (runs step (roughOf N) k (i + (j + 1) + 1))) x ≤ _
    linarith

/-- The sum of the bounds of the runs that begin at a given level or before it. -/
theorem sum_run_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) (k n : ℕ) :
    ∑ p ∈ range n, (v ^ (k + p)) ^ 2 / 2 ≤ (v ^ k) ^ 2 := by
  have h1 : ∀ p ∈ range n, (v ^ (k + p)) ^ 2 / 2 ≤ (v ^ k) ^ 2 / 2 * (1 / 2) ^ p := fun p _ ↦ by
    have a1 : (v ^ p) ^ 2 ≤ (1 / 2) ^ p := by
      have a2 : v ^ p ≤ (1 / 2) ^ p := pow_le_pow_left₀ hv0 hv p
      have a3 : v ^ p ≤ 1 := pow_le_one₀ hv0 (hv.trans (by norm_num))
      have a4 := mul_le_mul_of_nonneg_left a3 (pow_nonneg hv0 p)
      rw [sq]
      linarith
    have a5 := mul_le_mul_of_nonneg_left a1 (div_nonneg (sq_nonneg (v ^ k)) zero_le_two)
    have e : (v ^ (k + p)) ^ 2 / 2 = (v ^ k) ^ 2 / 2 * (v ^ p) ^ 2 := by
      rw [pow_add]
      ring
    rw [e]
    exact a5
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
    (div_nonneg (sq_nonneg (v ^ k)) zero_le_two)
  linarith

end Chain

/-! ## Section 3. A block and a function given level by level, against a weight of the levels -/

section Compare

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **(3) `Shares`.** THE NUMBERS OF THE LEVELS from the start level `i₀` on: the growth `g` of the
    sizes, the largest value `s` of the function against its size, the root `v` of the rare runs,
    and the shares `u i`, that FALL BY THE FACTOR `2 g` FROM A LEVEL TO THE NEXT. -/
structure Shares (r i₀ : ℕ) (δ u : ℕ → ℝ) (g s v : ℝ) : Prop where
  size : 0 ≤ s
  rough : 4 * g * v ≤ 1
  top : v * s ≤ 1
  share : ∀ i, i₀ ≤ i → i < r → δ i ≤ u i
  fall : ∀ i, i₀ ≤ i → i < r → 2 * g * u (i + 1) ≤ u i
  small : ∀ i, i₀ ≤ i → i ≤ r → 96 * g * u i ≤ 1

/-- **(3) `LevelWeight`.** A WEIGHT `W` OF THE LEVELS and a weight `Θ` of one step, at least one and
    at least the one-step mean of `W`: from every near and clean field of the start level the means
    of `Θ` at all levels are at most three, and at most `3 u i` over the fields of the level `i`
    that are not clean. -/
structure LevelWeight (r i₀ : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ)
    (N C : (i : ℕ) → Set (Ω i)) (W Θ : (i : ℕ) → Ω i → ℝ) (u : ℕ → ℝ) : Prop where
  W_meas : ∀ i ≤ r, BddMeas (W i)
  Θ_meas : ∀ i < r, BddMeas (Θ i)
  one_le : ∀ i < r, ∀ y, 1 ≤ Θ i y
  step_le : ∀ i < r, ∀ y, step i (W (i + 1)) y ≤ Θ i y
  mean : ∀ x ∈ N i₀, x ∈ C i₀ → ∀ j, i₀ + j < r → stepsTo step i₀ j (Θ (i₀ + j)) x ≤ 3
  dirty : ∀ x ∈ N i₀, x ∈ C i₀ → ∀ j, i₀ + j < r → stepsTo step i₀ j
    (fun y ↦ (C (i₀ + j))ᶜ.indicator (fun _ ↦ 1) y * Θ (i₀ + j) y) x ≤ 3 * u (i₀ + j)

/-- **(3) `LevelBlocks`.** THE BLOCKS `A i` of a function of the last level `r`, and FUNCTIONS `a i`
    GIVEN LEVEL BY LEVEL from the start level `i₀` on, `a r = A r`: at the clean fields `C i` the
    function `a i` is the one-step mean of `a (i + 1)` within the share `δ i` of the size of the
    next level times the weight `Θ i`, off them it is the number `m i`; behind the start level it is
    within `H i W i` of its number. -/
structure LevelBlocks (r i₀ : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ)
    (A a : (i : ℕ) → Ω i → ℝ) (C : (i : ℕ) → Set (Ω i)) (W Θ : (i : ℕ) → Ω i → ℝ)
    (m H δ : ℕ → ℝ) (g : ℝ) : Prop where
  A_meas : ∀ i ≤ r, BddMeas (A i)
  a_meas : ∀ i ≤ r, BddMeas (a i)
  C_meas : ∀ i ≤ r, MeasurableSet (C i)
  A_step : ∀ i < r, ∀ x, A i x = step i (A (i + 1)) x
  top : ∀ x, a r x = A r x
  size : ∀ i, i₀ < i → i ≤ r → ∀ y, |a i y - m i| ≤ H i * W i y
  shift : ∀ i < r, |m (i + 1) - m i| ≤ H i / 4
  off : ∀ i, i₀ ≤ i → i < r → ∀ y ∉ C i, a i y = m i
  on : ∀ i, i₀ ≤ i → i < r → ∀ y ∈ C i, |step i (a (i + 1)) y - a i y| ≤
    δ i * (H (i + 1) * Θ i y)
  pos : ∀ i ≤ r, 0 ≤ H i
  grow : ∀ i < r, H (i + 1) ≤ g * H i
  one_le : 1 ≤ g
  share : ∀ i, i₀ ≤ i → i < r → 0 ≤ δ i

variable {r i₀ : ℕ} {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ} {A a : (i : ℕ) → Ω i → ℝ}
  {N C : (i : ℕ) → Set (Ω i)} {W Θ : (i : ℕ) → Ω i → ℝ} {m H δ u : ℕ → ℝ} {g S s v : ℝ}

theorem Shares.v_le (Q : Shares r i₀ δ u g s v) (hg : 1 ≤ g) (hv : 0 ≤ v) : v ≤ 1 / 4 := by
  have k1 := Q.rough
  have k2 := mul_le_mul_of_nonneg_right hg hv
  linarith

/-- **(3) `LevelBlocks.abs_sub_le`.** AT THE NEAR CLEAN FIELDS OF THE START LEVEL THE BLOCK IS THE
    FUNCTION GIVEN LEVEL BY LEVEL, within the share `24 g u i₀` of its size, whatever the number of
    levels behind it. -/
theorem LevelBlocks.abs_sub_le (h : StepChain r step)
    (B : LevelBlocks r i₀ step A a C W Θ m H δ g) (K : LevelWeight r i₀ step N C W Θ u)
    (Q : Shares r i₀ δ u g s v) (hu0 : ∀ i ≤ r, 0 ≤ u i) (hi : i₀ ≤ r) {x : Ω i₀} (hN : x ∈ N i₀)
    (hC : x ∈ C i₀) : |A i₀ x - a i₀ x| ≤ 24 * g * u i₀ * H i₀ := by
  have hg : 0 ≤ g := zero_le_one.trans B.one_le
  have mD : ∀ l ≤ r, BddMeas fun y ↦ A l y - a l y := fun l hl ↦
    bddMeas_sub (B.A_meas l hl) (B.a_meas l hl)
  have me : ∀ l < r, BddMeas fun y ↦ step l (a (l + 1)) y - a l y := fun l hl ↦
    bddMeas_sub (h.meas l hl _ (B.a_meas (l + 1) hl)) (B.a_meas l hl.le)
  have hD : ∀ l < r, ∀ y, A l y - a l y =
      step l (fun z ↦ A (l + 1) z - a (l + 1) z) y + (step l (a (l + 1)) y - a l y) :=
    fun l hl y ↦ by
      rw [(h.isMean l hl y).sub (B.A_meas (l + 1) hl) (B.a_meas (l + 1) hl), ← B.A_step l hl y]
      ring
  have hz : ∀ l, l = r → (fun y ↦ A l y - a l y) = fun _ ↦ 0 := fun l hl ↦ by
    subst hl
    exact funext fun y ↦ by rw [B.top y, sub_self]
  have k1 := h.telescope mD me hD i₀ x (r - i₀) (by omega)
  have k2 : stepsTo step i₀ (r - i₀)
      (fun y ↦ A (i₀ + (r - i₀)) y - a (i₀ + (r - i₀)) y) x = 0 := by
    rw [hz (i₀ + (r - i₀)) (by omega)]
    exact (h.stepsTo_isMean i₀ (r - i₀) (by omega) x).const 0
  rw [k2, add_zero] at k1
  -- the products of the sizes and of the numbers of the levels
  have hprod : ∀ j, i₀ + j ≤ r → H (i₀ + j) * u (i₀ + j) ≤ (1 / 2) ^ j * (H i₀ * u i₀) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ by rw [pow_zero, one_mul, add_zero]
    | succ j ih =>
      intro hj
      have a1 := ih (by omega)
      have a2 : H (i₀ + j + 1) * u (i₀ + j + 1) ≤ g * H (i₀ + j) * u (i₀ + j + 1) :=
        mul_le_mul_of_nonneg_right (B.grow (i₀ + j) (by omega)) (hu0 _ (by omega))
      have a3 := mul_le_mul_of_nonneg_left (Q.fall (i₀ + j) (by omega) (by omega))
        (B.pos (i₀ + j) (by omega))
      change H (i₀ + j + 1) * u (i₀ + j + 1) ≤ _
      rw [pow_succ]
      linarith
  -- the mean of one error
  have hterm : ∀ j ∈ range (r - i₀), |stepsTo step i₀ j
      (fun y ↦ step (i₀ + j) (a (i₀ + j + 1)) y - a (i₀ + j) y) x| ≤
        12 * g * (H i₀ * u i₀) * (1 / 2) ^ j := fun j hj ↦ by
    have hj' : i₀ + j < r := by have := Finset.mem_range.mp hj; omega
    have hE := h.stepsTo_isMean i₀ j hj'.le x
    have hst := h.isMean (i₀ + j) hj'
    have hH := B.pos (i₀ + j) hj'.le
    have hδ0 := B.share (i₀ + j) (by omega) hj'
    have mΘ := K.Θ_meas (i₀ + j) hj'
    have hΘ1 := K.one_le (i₀ + j) hj'
    have mc : BddMeas ((C (i₀ + j))ᶜ.indicator fun _ ↦ (1 : ℝ)) :=
      bddMeas_indicator_one (B.C_meas (i₀ + j) hj'.le).compl
    have md : BddMeas fun z ↦ a (i₀ + j + 1) z - m (i₀ + j + 1) :=
      bddMeas_sub (B.a_meas (i₀ + j + 1) hj') (bddMeas_const _)
    have hpt : ∀ y, |step (i₀ + j) (a (i₀ + j + 1)) y - a (i₀ + j) y| ≤
        2 * g * H (i₀ + j) * (δ (i₀ + j) * Θ (i₀ + j) y +
          (C (i₀ + j))ᶜ.indicator (fun _ ↦ 1) y * Θ (i₀ + j) y) := fun y ↦ by
      have b1 : H (i₀ + j + 1) * Θ (i₀ + j) y ≤ g * H (i₀ + j) * Θ (i₀ + j) y :=
        mul_le_mul_of_nonneg_right (B.grow (i₀ + j) hj') (zero_le_one.trans (hΘ1 y))
      have b0 : 0 ≤ g * H (i₀ + j) * Θ (i₀ + j) y :=
        mul_nonneg (mul_nonneg hg hH) (zero_le_one.trans (hΘ1 y))
      by_cases hy : y ∈ C (i₀ + j)
      · have e : (C (i₀ + j))ᶜ.indicator (fun _ ↦ (1 : ℝ)) y = 0 :=
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy) _
        rw [e, zero_mul, add_zero]
        refine (B.on (i₀ + j) (by omega) hj' y hy).trans
          ((mul_le_mul_of_nonneg_left b1 hδ0).trans ?_)
        have b3 := mul_nonneg hδ0 b0
        have e2 : 2 * g * H (i₀ + j) * (δ (i₀ + j) * Θ (i₀ + j) y) =
            2 * (δ (i₀ + j) * (g * H (i₀ + j) * Θ (i₀ + j) y)) := by ring
        rw [e2]
        linarith
      · have e : (C (i₀ + j))ᶜ.indicator (fun _ ↦ (1 : ℝ)) y = 1 := Set.indicator_of_mem hy _
        rw [e, one_mul, B.off (i₀ + j) (by omega) hj' y hy]
        have b2 : |step (i₀ + j) (a (i₀ + j + 1)) y - m (i₀ + j + 1)| ≤
            H (i₀ + j + 1) * Θ (i₀ + j) y := by
          have e2 := (hst y).sub (B.a_meas (i₀ + j + 1) hj') (bddMeas_const (m (i₀ + j + 1)))
          rw [(hst y).const] at e2
          rw [← e2]
          have b4 := (hst y).mono _ _ (bddMeas_abs md)
            (bddMeas_const_mul (H (i₀ + j + 1)) (K.W_meas (i₀ + j + 1) hj'))
            (B.size (i₀ + j + 1) (by omega) hj')
          rw [(hst y).smul] at b4
          exact ((hst y).abs_le md).trans (b4.trans
            (mul_le_mul_of_nonneg_left (K.step_le (i₀ + j) hj' y) (B.pos (i₀ + j + 1) hj')))
        have b3 := B.shift (i₀ + j) hj'
        have b4 : H (i₀ + j) ≤ g * H (i₀ + j) * Θ (i₀ + j) y := by
          have b5 := mul_le_mul_of_nonneg_right B.one_le hH
          have b6 := mul_le_mul_of_nonneg_left (hΘ1 y) (mul_nonneg hg hH)
          linarith
        have b7 := mul_nonneg hδ0 b0
        have e3 : step (i₀ + j) (a (i₀ + j + 1)) y - m (i₀ + j) =
            (step (i₀ + j) (a (i₀ + j + 1)) y - m (i₀ + j + 1)) +
              (m (i₀ + j + 1) - m (i₀ + j)) := by ring
        have e4 : 2 * g * H (i₀ + j) * (δ (i₀ + j) * Θ (i₀ + j) y + Θ (i₀ + j) y) =
            2 * (δ (i₀ + j) * (g * H (i₀ + j) * Θ (i₀ + j) y)) +
              2 * (g * H (i₀ + j) * Θ (i₀ + j) y) := by ring
        rw [e3, e4]
        refine (abs_add_le _ _).trans ?_
        linarith
    have c1 := K.mean x hN hC j hj'
    have c2 := K.dirty x hN hC j hj'
    have c3 : |stepsTo step i₀ j
        (fun y ↦ step (i₀ + j) (a (i₀ + j + 1)) y - a (i₀ + j) y) x| ≤
        2 * g * H (i₀ + j) * (δ (i₀ + j) * stepsTo step i₀ j (Θ (i₀ + j)) x + stepsTo step i₀ j
          (fun y ↦ (C (i₀ + j))ᶜ.indicator (fun _ ↦ 1) y * Θ (i₀ + j) y) x) := by
      refine (hE.abs_le (me (i₀ + j) hj')).trans ?_
      have k := hE.mono _ _ (bddMeas_abs (me (i₀ + j) hj')) (bddMeas_const_mul
        (2 * g * H (i₀ + j)) (bddMeas_add (bddMeas_const_mul (δ (i₀ + j)) mΘ)
          (bddMeas_mul mc mΘ))) hpt
      refine k.trans (le_of_eq ?_)
      have k3 := hE.smul (2 * g * H (i₀ + j)) fun y ↦ δ (i₀ + j) * Θ (i₀ + j) y +
        (C (i₀ + j))ᶜ.indicator (fun _ ↦ 1) y * Θ (i₀ + j) y
      have k4 := hE.add (fun y ↦ δ (i₀ + j) * Θ (i₀ + j) y)
        (fun y ↦ (C (i₀ + j))ᶜ.indicator (fun _ ↦ 1) y * Θ (i₀ + j) y)
        (bddMeas_const_mul (δ (i₀ + j)) mΘ) (bddMeas_mul mc mΘ)
      have k5 := hE.smul (δ (i₀ + j)) (Θ (i₀ + j))
      rw [k4, k5] at k3
      exact k3
    have hu1 := hu0 (i₀ + j) hj'.le
    have d1 : δ (i₀ + j) * stepsTo step i₀ j (Θ (i₀ + j)) x ≤ u (i₀ + j) * 3 :=
      (mul_le_mul_of_nonneg_left c1 hδ0).trans
        (mul_le_mul_of_nonneg_right (Q.share (i₀ + j) (by omega) hj') (by norm_num))
    refine c3.trans ((mul_le_mul_of_nonneg_left (add_le_add d1 c2)
      (mul_nonneg (mul_nonneg zero_le_two hg) hH)).trans ?_)
    have d2 := mul_le_mul_of_nonneg_left (hprod j hj'.le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hg)
    have e1 : 2 * g * H (i₀ + j) * (u (i₀ + j) * 3 + 3 * u (i₀ + j)) =
        12 * g * (H (i₀ + j) * u (i₀ + j)) := by ring
    have e2 : 12 * g * (H i₀ * u i₀) * (1 / 2) ^ j =
        12 * g * ((1 / 2) ^ j * (H i₀ * u i₀)) := by ring
    rw [e1, e2]
    exact d2
  rw [k1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hHu := mul_nonneg (B.pos i₀ hi) (hu0 i₀ hi)
  have k3 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (r - i₀))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hg) hHu)
  refine k3.trans (le_of_eq ?_)
  ring

end Compare

/-! ## Section 4. The weight of the runs, for shares of the mean of the function -/

section Runs

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **(4) `NearBlocks`.** THE BLOCKS `A i` of a function of the last level `r`, and FUNCTIONS `a i`
    GIVEN LEVEL BY LEVEL from the start level `i₀` on, with RELATIVE shares: at the clean fields
    `C i` the function `a i` is the one-step mean of `a (i + 1)` within the share `δ i` of the mean
    of `|a (i + 1) - m (i + 1)|`, off them it is the number `m i`. At the near fields `N i` of the
    levels BEHIND THE START LEVEL the block is within `H i / 4` of `m i`; at every field of the last
    level it is within `S`. -/
structure NearBlocks (r i₀ : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ)
    (A a : (i : ℕ) → Ω i → ℝ) (N C : (i : ℕ) → Set (Ω i)) (m H δ : ℕ → ℝ) (g S : ℝ) : Prop where
  A_meas : ∀ i ≤ r, BddMeas (A i)
  a_meas : ∀ i ≤ r, BddMeas (a i)
  N_meas : ∀ i ≤ r, MeasurableSet (N i)
  C_meas : ∀ i ≤ r, MeasurableSet (C i)
  A_step : ∀ i < r, ∀ x, A i x = step i (A (i + 1)) x
  top : ∀ x, a r x = A r x
  top_le : ∀ x, |A r x - m r| ≤ S
  near : ∀ i, i₀ < i → i ≤ r → ∀ x ∈ N i, |A i x - m i| ≤ H i / 4
  shift : ∀ i < r, |m (i + 1) - m i| ≤ H i / 4
  off : ∀ i, i₀ ≤ i → i < r → ∀ x ∉ C i, a i x = m i
  on : ∀ i, i₀ ≤ i → i < r → ∀ x ∈ C i, |step i (a (i + 1)) x - a i x| ≤
    δ i * step i (fun y ↦ |a (i + 1) y - m (i + 1)|) x
  pos : ∀ i ≤ r, 0 ≤ H i
  grow : ∀ i < r, H (i + 1) ≤ g * H i
  one_le : 1 ≤ g
  share : ∀ i, i₀ ≤ i → i < r → 0 ≤ δ i ∧ δ i ≤ 1

/-- **(4) `RareRuns`.** ROUGH FIELDS ARE RARE FROM THE NEAR ONES, whatever the field is elsewhere:
    from every near field `k` rough levels right behind it have at most the mean `(v ^ k) ^ 2 / 2`;
    from every near and clean field the fields of the level `i` that are not clean have at most the
    mean `u i ^ 2`. Nothing is asked from a rough field. -/
structure RareRuns (r i₀ : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ)
    (N C : (i : ℕ) → Set (Ω i)) (u : ℕ → ℝ) (v : ℝ) : Prop where
  run : ∀ i, i₀ ≤ i → i < r → ∀ x ∈ N i, ∀ k, 1 ≤ k → i + k ≤ r →
    step i (runs step (roughOf N) k (i + 1)) x ≤ (v ^ k) ^ 2 / 2
  dirty : ∀ i, i₀ ≤ i → ∀ x ∈ N i, x ∈ C i → ∀ j, i + j ≤ r →
    stepsTo step i j ((C (i + j))ᶜ.indicator fun _ ↦ 1) x ≤ u (i + j) ^ 2
  v_nonneg : 0 ≤ v
  u_nonneg : ∀ i ≤ r, 0 ≤ u i

variable {r i₀ : ℕ} {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ} {A a : (i : ℕ) → Ω i → ℝ}
  {N C : (i : ℕ) → Set (Ω i)} {m H δ u : ℕ → ℝ} {g S s v : ℝ}

theorem Shares.mono (Q : Shares r i₀ δ u g s v) {i : ℕ} (hi : i₀ ≤ i) : Shares r i δ u g s v :=
  ⟨Q.size, Q.rough, Q.top, fun l hl ↦ Q.share l (hi.trans hl), fun l hl ↦ Q.fall l (hi.trans hl),
    fun l hl ↦ Q.small l (hi.trans hl)⟩

theorem NearBlocks.dist_meas (B : NearBlocks r i₀ step A a N C m H δ g S) {i : ℕ} (hi : i ≤ r) :
    BddMeas fun y ↦ |a i y - m i| :=
  bddMeas_abs (bddMeas_sub (B.a_meas i hi) (bddMeas_const (m i)))

/-- **(4) `RareRuns.run_behind`.** The runs from any depth, from a near field: a mean of at most
    `(v ^ k) ^ 2`. -/
theorem RareRuns.run_behind (P : RareRuns r i₀ step N C u v) (h : StepChain r step)
    (mN : ∀ i ≤ r, MeasurableSet (N i)) (hv : v ≤ 1 / 2) {i j k : ℕ} (hi : i₀ ≤ i) {x : Ω i}
    (hx : x ∈ N i) (hj : i + j < r) (hk : i + j + k ≤ r) :
    stepsTo step i (j + 1) (runs step (roughOf N) k (i + (j + 1))) x ≤ (v ^ k) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    have k1 : stepsTo step i (j + 1) (runs step (roughOf N) 0 (i + (j + 1))) x = 1 :=
      (h.stepsTo_isMean i (j + 1) (by omega) x).one
    rw [k1, pow_zero, one_pow]
  · exact (h.runs_behind_le mN (b := fun k ↦ (v ^ k) ^ 2 / 2)
      (fun k ↦ div_nonneg (sq_nonneg _) zero_le_two) P.run j k i hk0 hi hj hk x hx).trans
        (sum_run_le P.v_nonneg hv k (j + 1))

/-- The weight of the runs of a level with all levels behind it. -/
def runW (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) (N : (i : ℕ) → Set (Ω i)) (g s : ℝ)
    (r i : ℕ) : Ω i → ℝ := runWeight step (roughOf N) g s (r - i) i

/-- **(4) `NearBlocks.abs_le_runWeight`.** THE FUNCTIONS OF THE LEVELS AT EVERY FIELD, the rough
    ones among them: from the distance of the function to the block at the near clean fields of the
    levels behind, the function is within `H` times the weight of the runs of its number. -/
theorem NearBlocks.abs_le_runWeight (h : StepChain r step)
    (B : NearBlocks r i₀ step A a N C m H δ g S) (hs : 0 ≤ s) (hS : S ≤ s * H r) :
    ∀ n i, i + n = r → i₀ < i →
      (∀ l, i ≤ l → l ≤ r → ∀ x ∈ N l, x ∈ C l → |A l x - a l x| ≤ H l / 4) →
      ∀ y, |a i y - m i| ≤ H i * runWeight step (roughOf N) g s n i y := by
  have mR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦
    bddMeas_indicator_one (B.N_meas i hi).compl
  have hR : ∀ i ≤ r, ∀ x, 0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := fun i _ x ↦
    roughOf_bounds N i x
  have hg : 0 ≤ g := zero_le_one.trans B.one_le
  intro n
  induction n with
  | zero =>
    intro i hi hi0 _ y
    obtain rfl : i = r := by omega
    have hH := B.pos i le_rfl
    have e : runWeight step (roughOf N) g s 0 i y = 1 + s * roughOf N i y := by
      unfold runWeight
      rw [Finset.sum_range_one]
      change (2 * g) ^ 0 * 1 + (2 * g) ^ 0 * s * roughOf N i y = _
      rw [pow_zero]
      ring
    rw [e, B.top y]
    by_cases hy : y ∈ N i
    · have k := mul_nonneg hH (mul_nonneg hs (hR i le_rfl y).1)
      have k2 := B.near i hi0 le_rfl y hy
      linarith
    · have e2 : roughOf N i y = 1 := Set.indicator_of_mem hy _
      rw [e2]
      have k := B.top_le y
      linarith
  | succ n ih =>
    intro i hi hi0 hD y
    have hir : i < r := by omega
    have hH := B.pos i hir.le
    have hE := h.isMean i hir y
    have ih' := ih (i + 1) (by omega) (by omega) fun l hl hlr ↦ hD l (by omega) hlr
    have mW := bddMeas_runWeight (g := g) (s := s) h mR hR (n := n) (i := i + 1) (by omega)
    have hW1 := one_le_runWeight (g := g) h mR hR hg hs (n := n) (i := i + 1) (by omega)
    have hW2 : 1 ≤ step i (runWeight step (roughOf N) g s n (i + 1)) y := by
      have k := hE.mono (fun _ ↦ 1) _ (bddMeas_const 1) mW hW1
      rwa [hE.one] at k
    rw [runWeight_step h mR hR (by omega) y]
    have k0 : 0 ≤ 2 * g * (roughOf N i y * step i (runWeight step (roughOf N) g s n (i + 1)) y) :=
      mul_nonneg (mul_nonneg zero_le_two hg) (mul_nonneg (hR i hir.le y).1 (by linarith))
    by_cases hC : y ∈ C i
    · by_cases hN : y ∈ N i
      · have k1 := B.near i hi0 hir.le y hN
        have k2 := hD i le_rfl hir.le y hN hC
        have e : a i y - m i = (A i y - m i) - (A i y - a i y) := by ring
        rw [e]
        have k3 := mul_nonneg hH k0
        refine (abs_sub _ _).trans ?_
        linarith
      · have e : roughOf N i y = 1 := Set.indicator_of_mem hN _
        rw [e, one_mul]
        have k1 : step i (fun z ↦ |a (i + 1) z - m (i + 1)|) y ≤
            H (i + 1) * step i (runWeight step (roughOf N) g s n (i + 1)) y := by
          rw [← hE.smul]
          exact hE.mono _ _ (B.dist_meas hir) (bddMeas_const_mul _ mW) ih'
        have k2 : |step i (a (i + 1)) y - m (i + 1)| ≤
            step i (fun z ↦ |a (i + 1) z - m (i + 1)|) y := by
          have e2 := hE.sub (B.a_meas (i + 1) hir) (bddMeas_const (m (i + 1)))
          rw [hE.const] at e2
          rw [← e2]
          exact hE.abs_le (bddMeas_sub (B.a_meas (i + 1) hir) (bddMeas_const (m (i + 1))))
        have k3 := B.on i hi0.le hir y hC
        have k4 := B.shift i hir
        have k5 : 0 ≤ step i (fun z ↦ |a (i + 1) z - m (i + 1)|) y :=
          hE.nonneg (B.dist_meas hir) fun z ↦ abs_nonneg _
        have k6 := mul_le_of_le_one_left k5 (B.share i hi0.le hir).2
        have k7 : H (i + 1) * step i (runWeight step (roughOf N) g s n (i + 1)) y ≤
            g * H i * step i (runWeight step (roughOf N) g s n (i + 1)) y :=
          mul_le_mul_of_nonneg_right (B.grow i hir) (by linarith)
        have e3 : a i y - m i = -(step i (a (i + 1)) y - a i y) +
            (step i (a (i + 1)) y - m (i + 1)) + (m (i + 1) - m i) := by ring
        rw [e3]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg]
        have e4 : H i * (1 + 2 * g * step i (runWeight step (roughOf N) g s n (i + 1)) y) =
            H i + 2 * (g * H i * step i (runWeight step (roughOf N) g s n (i + 1)) y) := by ring
        rw [e4]
        linarith
    · rw [B.off i hi0.le hir y hC, sub_self, abs_zero]
      exact mul_nonneg hH (by linarith)

/-- **(4) `RareRuns.mean_runWeight_le`.** The mean of the weight of the runs from a near field. -/
theorem RareRuns.mean_runWeight_le (P : RareRuns r i₀ step N C u v) (h : StepChain r step)
    (mN : ∀ i ≤ r, MeasurableSet (N i)) (Q : Shares r i₀ δ u g s v) (hg : 1 ≤ g) {i j n : ℕ}
    (hi : i₀ ≤ i) (hn : i + (j + 1) + n = r) {x : Ω i} (hN : x ∈ N i) :
    stepsTo step i (j + 1) (runWeight step (roughOf N) g s n (i + (j + 1))) x ≤ 3 := by
  have mR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦ bddMeas_indicator_one (mN i hi).compl
  have hv := Q.v_le hg P.v_nonneg
  have k := lin_runWeight_le h mR (fun i _ x ↦ roughOf_bounds N i x) (n := n)
    (i := i + (j + 1)) hn.le (isLin_of_isMean (h.stepsTo_isMean i (j + 1) (by omega) x))
    (zero_le_one.trans hg) Q.size P.v_nonneg zero_le_one Q.rough Q.top fun k hk ↦ by
      refine (P.run_behind h mN (by linarith) hi hN (by omega) (by omega)).trans ?_
      rw [one_mul, sq]
      exact mul_le_of_le_one_left (pow_nonneg P.v_nonneg k)
        (pow_le_one₀ P.v_nonneg (by linarith))
  linarith

/-- **(4) `RareRuns.mean_dirty_runWeight_le`.** The same mean where the field one level before the
    runs is not clean. -/
theorem RareRuns.mean_dirty_runWeight_le (P : RareRuns r i₀ step N C u v) (h : StepChain r step)
    (mN : ∀ i ≤ r, MeasurableSet (N i)) (mC : ∀ i ≤ r, MeasurableSet (C i))
    (Q : Shares r i₀ δ u g s v) (hg : 1 ≤ g) {i j n : ℕ} (hi : i₀ ≤ i)
    (hn : i + (j + 1) + n = r) {x : Ω i} (hN : x ∈ N i) (hC : x ∈ C i) :
    stepsTo step i j (fun y ↦ (C (i + j))ᶜ.indicator (fun _ ↦ 1) y *
      step (i + j) (runWeight step (roughOf N) g s n (i + j + 1)) y) x ≤ 3 * u (i + j) := by
  have mR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦ bddMeas_indicator_one (mN i hi).compl
  have hR : ∀ i ≤ r, ∀ x, 0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := fun i _ x ↦
    roughOf_bounds N i x
  have hv := Q.v_le hg P.v_nonneg
  have hE := h.stepsTo_isMean i j (by omega) x
  have hst := h.isMean (i + j) (by omega)
  have mc : BddMeas ((C (i + j))ᶜ.indicator fun _ ↦ (1 : ℝ)) :=
    bddMeas_indicator_one (mC (i + j) (by omega)).compl
  have hL : IsLin fun f : Ω (i + j + 1) → ℝ ↦ stepsTo step i j
      (fun y ↦ (C (i + j))ᶜ.indicator (fun _ ↦ 1) y * step (i + j) f y) x := by
    refine ⟨fun f f' hf hf' ↦ ?_, fun c f ↦ ?_⟩
    · have e : (fun y ↦ (C (i + j))ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
          step (i + j) (fun z ↦ f z + f' z) y) = fun y ↦
            (C (i + j))ᶜ.indicator (fun _ ↦ 1) y * step (i + j) f y +
              (C (i + j))ᶜ.indicator (fun _ ↦ 1) y * step (i + j) f' y := funext fun y ↦ by
        rw [(hst y).add f f' hf hf', mul_add]
      rw [e]
      exact hE.add _ _ (bddMeas_mul mc (h.meas (i + j) (by omega) f hf))
        (bddMeas_mul mc (h.meas (i + j) (by omega) f' hf'))
    · have e : (fun y ↦ (C (i + j))ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
          step (i + j) (fun z ↦ c * f z) y) = fun y ↦
            c * ((C (i + j))ᶜ.indicator (fun _ ↦ 1) y * step (i + j) f y) := funext fun y ↦ by
        rw [(hst y).smul c f]
        ring
      rw [e]
      exact hE.smul c _
  refine lin_runWeight_le h mR hR (n := n) (i := i + j + 1) (by omega) hL
    (zero_le_one.trans hg) Q.size P.v_nonneg (P.u_nonneg (i + j) (by omega)) Q.rough Q.top
    fun k hk ↦ ?_
  obtain ⟨m1, b1⟩ := runs_bounds h mR hR k (i + j + 1) (by omega)
  exact mean_mul_le hE mc (h.meas (i + j) (by omega) _ m1)
    (fun y ↦ (indicator_one_bounds _ y).1) (fun y ↦ (indicator_one_bounds _ y).2)
    (fun y ↦ (hst y).nonneg m1 fun z ↦ (b1 z).1) (fun y ↦ (hst y).le_const m1 fun z ↦ (b1 z).2)
    (P.u_nonneg (i + j) (by omega)) (pow_nonneg P.v_nonneg k)
    (P.dirty i hi x hN hC j (by omega))
    (P.run_behind h mN (by linarith) hi hN (by omega) (by omega))

/-- **(4) `RareRuns.levelWeight`.** THE WEIGHT OF THE RUNS IS A WEIGHT OF THE LEVELS, from every
    level behind the start level on. -/
theorem RareRuns.levelWeight (P : RareRuns r i₀ step N C u v) (h : StepChain r step)
    (mN : ∀ i ≤ r, MeasurableSet (N i)) (mC : ∀ i ≤ r, MeasurableSet (C i))
    (Q : Shares r i₀ δ u g s v) (hg : 1 ≤ g) {i : ℕ} (hi : i₀ ≤ i) :
    LevelWeight r i step N C (runW step N g s r)
      (fun l ↦ step l (runW step N g s r (l + 1))) u := by
  have mR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦ bddMeas_indicator_one (mN i hi).compl
  have hR : ∀ i ≤ r, ∀ x, 0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := fun i _ x ↦
    roughOf_bounds N i x
  have mW : ∀ l ≤ r, BddMeas (runW step N g s r l) := fun l hl ↦
    bddMeas_runWeight h mR hR (by omega)
  have hW1 : ∀ l ≤ r, ∀ y, 1 ≤ runW step N g s r l y := fun l hl ↦
    one_le_runWeight h mR hR (zero_le_one.trans hg) Q.size (by omega)
  refine ⟨mW, fun l hl ↦ h.meas l hl _ (mW (l + 1) hl), fun l hl y ↦ ?_, fun _ _ _ ↦ le_rfl,
    fun x hN _ j hj ↦ ?_, fun x hN hC j hj ↦ ?_⟩
  · have k := (h.isMean l hl y).mono (fun _ ↦ 1) _ (bddMeas_const 1) (mW (l + 1) hl)
      (hW1 (l + 1) hl)
    rwa [(h.isMean l hl y).one] at k
  · exact P.mean_runWeight_le h mN Q hg (n := r - (i + j + 1)) hi (by omega) hN
  · exact P.mean_dirty_runWeight_le h mN mC Q hg (n := r - (i + j + 1)) hi (by omega) hN hC

/-- **(4) `NearBlocks.abs_block_sub_le`.** AT THE NEAR CLEAN FIELDS OF EVERY LEVEL THE BLOCK IS THE
    FUNCTION GIVEN LEVEL BY LEVEL, within the share `24 g u i` of its size, whatever the number of
    levels behind it; and at every field of the levels behind the start level the function is
    within `H` times the weight of the runs of its number. -/
theorem NearBlocks.abs_block_sub_le (h : StepChain r step)
    (B : NearBlocks r i₀ step A a N C m H δ g S) (P : RareRuns r i₀ step N C u v)
    (Q : Shares r i₀ δ u g s v) (hS : S ≤ s * H r) : ∀ n i, i + n = r → i₀ ≤ i →
      (∀ x ∈ N i, x ∈ C i → |A i x - a i x| ≤ 24 * g * u i * H i) ∧
        (i₀ < i → ∀ y, |a i y - m i| ≤ H i * runW step N g s r i y) := by
  have hsmall : ∀ l, i₀ ≤ l → l ≤ r → 24 * g * u l * H l ≤ H l / 4 := fun l h0 hl ↦ by
    have k := mul_le_mul_of_nonneg_right (Q.small l h0 hl) (B.pos l hl)
    linarith
  -- the block at one level, from the functions of the levels behind it
  have lev : ∀ i, i₀ ≤ i → i ≤ r →
      (∀ l, i < l → l ≤ r → ∀ y, |a l y - m l| ≤ H l * runW step N g s r l y) →
      ∀ x ∈ N i, x ∈ C i → |A i x - a i x| ≤ 24 * g * u i * H i := fun i hi hir hsize x hN hC ↦ by
    have K := P.levelWeight h B.N_meas B.C_meas Q B.one_le hi
    have B' : LevelBlocks r i step A a C (runW step N g s r)
        (fun l ↦ step l (runW step N g s r (l + 1))) m H δ g :=
      { A_meas := B.A_meas
        a_meas := B.a_meas
        C_meas := B.C_meas
        A_step := B.A_step
        top := B.top
        size := hsize
        shift := B.shift
        off := fun l hl hlr ↦ B.off l (hi.trans hl) hlr
        on := fun l hl hlr y hy ↦ by
          refine (B.on l (hi.trans hl) hlr y hy).trans
            (mul_le_mul_of_nonneg_left ?_ (B.share l (hi.trans hl) hlr).1)
          have k := (h.isMean l hlr y).mono _ _ (B.dist_meas hlr)
            (bddMeas_const_mul (H (l + 1)) (K.W_meas (l + 1) hlr)) (hsize (l + 1) (by omega) hlr)
          rwa [(h.isMean l hlr y).smul] at k
        pos := B.pos
        grow := B.grow
        one_le := B.one_le
        share := fun l hl hlr ↦ (B.share l (hi.trans hl) hlr).1 }
    exact B'.abs_sub_le h K (Q.mono hi) P.u_nonneg hir hN hC
  -- both statements at all levels from `i` on
  have key : ∀ n i, i + n = r → i₀ ≤ i → ∀ l, i ≤ l → l ≤ r →
      (∀ x ∈ N l, x ∈ C l → |A l x - a l x| ≤ 24 * g * u l * H l) ∧
        (i₀ < l → ∀ y, |a l y - m l| ≤ H l * runW step N g s r l y) := by
    intro n
    induction n with
    | zero =>
      intro i hi hi0 l hl hlr
      have hD := lev l (hi0.trans hl) hlr fun l' h1 h2 ↦ by omega
      refine ⟨hD, fun h0 ↦ B.abs_le_runWeight h Q.size hS (r - l) l (by omega) h0
        fun l' h1 h2 x hN hC ↦ ?_⟩
      obtain rfl : l' = l := by omega
      exact (hD x hN hC).trans (hsmall l' h0.le h2)
    | succ n ih =>
      intro i hi hi0 l hl hlr
      have ih' := ih (i + 1) (by omega) (by omega)
      rcases Nat.lt_or_ge i l with hil | hil
      · exact ih' l hil hlr
      · obtain rfl : l = i := by omega
        have hD := lev l hi0 hlr fun l' h1 h2 ↦ (ih' l' h1 h2).2 (by omega)
        refine ⟨hD, fun h0 ↦ B.abs_le_runWeight h Q.size hS (r - l) l (by omega) h0
          fun l' h1 h2 x hN hC ↦ ?_⟩
        rcases Nat.lt_or_ge l l' with h3 | h3
        · exact ((ih' l' h3 h2).1 x hN hC).trans (hsmall l' (by omega) h2)
        · obtain rfl : l' = l := by omega
          exact (hD x hN hC).trans (hsmall l' hi0 h2)
  exact fun n i hi hi0 ↦ key n i hi hi0 i le_rfl (by omega)

end Runs

/-! ## Section 5. One step sees the function of the region -/

section Step

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {r i₀ : ℕ}
  {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ} {A a : (i : ℕ) → Ω i → ℝ}
  {N C : (i : ℕ) → Set (Ω i)} {m H δ u : ℕ → ℝ} {g S s v : ℝ}

/-- **(5) `cutPart`.** THE FUNCTION OF THE REGION LESS ITS NUMBER, at the near clean fields. -/
def cutPart (a : (i : ℕ) → Ω i → ℝ) (N C : (i : ℕ) → Set (Ω i)) (m : ℕ → ℝ) (i : ℕ) :
    Ω i → ℝ := (N i ∩ C i).indicator fun y ↦ a i y - m i

/-- **(5) `NearBlocks.abs_cutPart_le`.** It is at most half of the size of the level. -/
theorem NearBlocks.abs_cutPart_le (B : NearBlocks r i₀ step A a N C m H δ g S) {i : ℕ}
    (h0 : i₀ < i) (hi : i ≤ r) (hD : ∀ x ∈ N i, x ∈ C i → |A i x - a i x| ≤ H i / 4) (y : Ω i) :
    |cutPart a N C m i y| ≤ H i / 2 := by
  unfold cutPart
  by_cases hy : y ∈ N i ∩ C i
  · rw [Set.indicator_of_mem hy]
    have k1 := B.near i h0 hi y hy.1
    have k2 := hD y hy.1 hy.2
    have e : a i y - m i = (A i y - m i) - (A i y - a i y) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  · rw [Set.indicator_of_notMem hy, abs_zero]
    exact div_nonneg (B.pos i hi) zero_le_two

/-- **(5) `NearBlocks.abs_step_sub_cutPart_le`.** ONE STEP SEES THE FUNCTION OF THE REGION: at a
    near clean field of the start level the block is the number of the next level plus the one-step
    mean of the function of the region cut off to the near clean fields, within the share
    `25 g u (i₀ + 1) + 3 v` of the size of the next level. The runs of rough levels and all that the
    function does not read are in the share. Nothing is asked of the block at the start level. -/
theorem NearBlocks.abs_step_sub_cutPart_le (h : StepChain r step)
    (B : NearBlocks r i₀ step A a N C m H δ g S) (P : RareRuns r i₀ step N C u v)
    (Q : Shares r i₀ δ u g s v) (hS : S ≤ s * H r) (hi : i₀ < r) {x : Ω i₀} (hN : x ∈ N i₀)
    (hC : x ∈ C i₀) :
    |A i₀ x - m (i₀ + 1) - step i₀ (cutPart a N C m (i₀ + 1)) x| ≤
      (25 * g * u (i₀ + 1) + 3 * v) * H (i₀ + 1) := by
  have mRR : ∀ i ≤ r, BddMeas (roughOf N i) := fun i hi ↦
    bddMeas_indicator_one (B.N_meas i hi).compl
  have hR : ∀ i ≤ r, ∀ x, 0 ≤ roughOf N i x ∧ roughOf N i x ≤ 1 := fun i _ x ↦
    roughOf_bounds N i x
  have hg : 0 ≤ g := zero_le_one.trans B.one_le
  have hv := Q.v_le B.one_le P.v_nonneg
  have hH := B.pos (i₀ + 1) hi
  have hu0 := P.u_nonneg (i₀ + 1) hi
  have hE := h.isMean i₀ hi x
  obtain ⟨n, hn⟩ : ∃ n, n = r - (i₀ + 1) := ⟨_, rfl⟩
  have hn' : i₀ + 1 + n = r := by omega
  -- the block itself is a function given level by level
  have BA : NearBlocks r i₀ step A A N (fun _ ↦ Set.univ) m H (fun _ ↦ 0) g S :=
    { A_meas := B.A_meas
      a_meas := B.A_meas
      N_meas := B.N_meas
      C_meas := fun _ _ ↦ MeasurableSet.univ
      A_step := B.A_step
      top := fun _ ↦ rfl
      top_le := B.top_le
      near := B.near
      shift := B.shift
      off := fun _ _ _ y hy ↦ absurd (Set.mem_univ y) hy
      on := fun l _ hl y _ ↦ by rw [← B.A_step l hl y, sub_self, abs_zero, zero_mul]
      pos := B.pos
      grow := B.grow
      one_le := B.one_le
      share := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
  have hAW := BA.abs_le_runWeight h Q.size hS n (i₀ + 1) hn' (by omega) fun l _ hl y _ _ ↦ by
    rw [sub_self, abs_zero]
    exact div_nonneg (B.pos l hl) (by norm_num)
  have hnear := (B.abs_block_sub_le h P Q hS n (i₀ + 1) hn' (by omega)).1
  have hs1 := Q.small (i₀ + 1) (by omega) hi
  have mW := bddMeas_runWeight (g := g) (s := s) h mRR hR (n := n) (i := i₀ + 1) hn'.le
  have mR := mRR (i₀ + 1) hi
  have mc : BddMeas ((C (i₀ + 1))ᶜ.indicator fun _ ↦ (1 : ℝ)) :=
    bddMeas_indicator_one (B.C_meas (i₀ + 1) hi).compl
  have mcut : BddMeas (cutPart a N C m (i₀ + 1)) := by
    have hD : ∀ y ∈ N (i₀ + 1), y ∈ C (i₀ + 1) →
        |A (i₀ + 1) y - a (i₀ + 1) y| ≤ H (i₀ + 1) / 4 := fun y h1 h2 ↦ (hnear y h1 h2).trans (by
          have k := mul_le_mul_of_nonneg_right hs1 hH
          linarith)
    exact ⟨((B.a_meas (i₀ + 1) hi).1.sub measurable_const).indicator
      ((B.N_meas (i₀ + 1) hi).inter (B.C_meas (i₀ + 1) hi)), H (i₀ + 1) / 2,
        B.abs_cutPart_le (Nat.lt_succ_self i₀) hi hD⟩
  -- the difference at every field of the next level
  have hpt : ∀ y, |A (i₀ + 1) y - m (i₀ + 1) - cutPart a N C m (i₀ + 1) y| ≤
      24 * g * u (i₀ + 1) * H (i₀ + 1) +
        (H (i₀ + 1) * (C (i₀ + 1))ᶜ.indicator (fun _ ↦ 1) y + H (i₀ + 1) *
          (roughOf N (i₀ + 1) y * runWeight step (roughOf N) g s n (i₀ + 1) y)) := fun y ↦ by
    have z1 : 0 ≤ 24 * g * u (i₀ + 1) * H (i₀ + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg) hu0) hH
    have z2 := mul_nonneg hH (indicator_one_bounds (C (i₀ + 1))ᶜ y).1
    have z3 := one_le_runWeight (g := g) h mRR hR hg Q.size (n := n) (i := i₀ + 1) hn'.le y
    have z4 := mul_nonneg hH (mul_nonneg (hR (i₀ + 1) hi y).1 (zero_le_one.trans z3))
    by_cases h1 : y ∈ N (i₀ + 1)
    · by_cases h2 : y ∈ C (i₀ + 1)
      · have e : cutPart a N C m (i₀ + 1) y = a (i₀ + 1) y - m (i₀ + 1) :=
          Set.indicator_of_mem (Set.mem_inter h1 h2) _
        have e2 : A (i₀ + 1) y - m (i₀ + 1) - (a (i₀ + 1) y - m (i₀ + 1)) =
            A (i₀ + 1) y - a (i₀ + 1) y := by ring
        rw [e, e2]
        have k := hnear y h1 h2
        linarith
      · have e : cutPart a N C m (i₀ + 1) y = 0 :=
          Set.indicator_of_notMem (fun k ↦ h2 (Set.mem_of_mem_inter_right k)) _
        have e2 : (C (i₀ + 1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) y = 1 :=
          Set.indicator_of_mem (Set.mem_compl h2) _
        rw [e2, mul_one] at z2 ⊢
        rw [e, sub_zero]
        have k := B.near (i₀ + 1) (Nat.lt_succ_self i₀) hi y h1
        linarith
    · have e : cutPart a N C m (i₀ + 1) y = 0 :=
        Set.indicator_of_notMem (fun k ↦ h1 (Set.mem_of_mem_inter_left k)) _
      have e2 : roughOf N (i₀ + 1) y = 1 := Set.indicator_of_mem (Set.mem_compl h1) _
      rw [e2, one_mul]
      rw [e, sub_zero]
      have k := hAW y
      linarith
  -- the means of the three parts
  have c1 : step i₀ ((C (i₀ + 1))ᶜ.indicator fun _ ↦ 1) x ≤ u (i₀ + 1) ^ 2 :=
    P.dirty i₀ le_rfl x hN hC 1 hi
  have hLin : IsLin fun f : Ω (i₀ + 1) → ℝ ↦
      step i₀ (fun y ↦ roughOf N (i₀ + 1) y * f y) x := by
    refine ⟨fun f f' hf hf' ↦ ?_, fun c f ↦ ?_⟩
    · have e : (fun y ↦ roughOf N (i₀ + 1) y * (f y + f' y)) =
          fun y ↦ roughOf N (i₀ + 1) y * f y + roughOf N (i₀ + 1) y * f' y :=
        funext fun y ↦ mul_add _ _ _
      rw [e]
      exact hE.add _ _ (bddMeas_mul mR hf) (bddMeas_mul mR hf')
    · have e : (fun y ↦ roughOf N (i₀ + 1) y * (c * f y)) =
          fun y ↦ c * (roughOf N (i₀ + 1) y * f y) := funext fun y ↦ by ring
      rw [e]
      exact hE.smul c _
  have c2 : step i₀ (fun y ↦ roughOf N (i₀ + 1) y *
      runWeight step (roughOf N) g s n (i₀ + 1) y) x ≤ 3 * v := by
    refine lin_runWeight_le h mRR hR (n := n) (i := i₀ + 1) hn'.le hLin hg Q.size P.v_nonneg
      P.v_nonneg Q.rough Q.top fun k hk ↦ ?_
    obtain ⟨m1, b1⟩ := runs_bounds h mRR hR k (i₀ + 1) (by omega)
    have r1 : step i₀ (roughOf N (i₀ + 1)) x ≤ v ^ 2 := by
      have k := P.run_behind h B.N_meas (by linarith) le_rfl hN (j := 0) (k := 1) (by omega)
        (by omega)
      rw [pow_one] at k
      exact k
    exact mean_mul_le hE mR m1 (fun y ↦ (hR (i₀ + 1) hi y).1) (fun y ↦ (hR (i₀ + 1) hi y).2)
      (fun y ↦ (b1 y).1) (fun y ↦ (b1 y).2) P.v_nonneg (pow_nonneg P.v_nonneg k) r1
      (P.run_behind h B.N_meas (by linarith) le_rfl hN (j := 0) (by omega) (by omega))
  have mRW := bddMeas_mul mR mW
  have mAm : BddMeas fun y ↦ A (i₀ + 1) y - m (i₀ + 1) :=
    bddMeas_sub (B.A_meas (i₀ + 1) hi) (bddMeas_const _)
  have e1 : A i₀ x - m (i₀ + 1) - step i₀ (cutPart a N C m (i₀ + 1)) x =
      step i₀ (fun y ↦ A (i₀ + 1) y - m (i₀ + 1) - cutPart a N C m (i₀ + 1) y) x := by
    rw [hE.sub mAm mcut, hE.sub (B.A_meas (i₀ + 1) hi) (bddMeas_const _), hE.const,
      ← B.A_step i₀ hi x]
  rw [e1]
  refine (hE.abs_le (bddMeas_sub mAm mcut)).trans ((hE.mono _ _
    (bddMeas_abs (bddMeas_sub mAm mcut)) (bddMeas_add (bddMeas_const _)
      (bddMeas_add (bddMeas_const_mul _ mc) (bddMeas_const_mul _ mRW))) hpt).trans ?_)
  have k1 := hE.add (fun _ ↦ 24 * g * u (i₀ + 1) * H (i₀ + 1))
    (fun y ↦ H (i₀ + 1) * (C (i₀ + 1))ᶜ.indicator (fun _ ↦ 1) y + H (i₀ + 1) *
      (roughOf N (i₀ + 1) y * runWeight step (roughOf N) g s n (i₀ + 1) y))
    (bddMeas_const _) (bddMeas_add (bddMeas_const_mul _ mc) (bddMeas_const_mul _ mRW))
  have k2 := hE.add (fun y ↦ H (i₀ + 1) * (C (i₀ + 1))ᶜ.indicator (fun _ ↦ 1) y)
    (fun y ↦ H (i₀ + 1) * (roughOf N (i₀ + 1) y * runWeight step (roughOf N) g s n (i₀ + 1) y))
    (bddMeas_const_mul _ mc) (bddMeas_const_mul _ mRW)
  have k3 := hE.smul (H (i₀ + 1)) ((C (i₀ + 1))ᶜ.indicator fun _ ↦ 1)
  have k4 := hE.smul (H (i₀ + 1)) fun y ↦
    roughOf N (i₀ + 1) y * runWeight step (roughOf N) g s n (i₀ + 1) y
  rw [hE.const, k2, k3, k4] at k1
  rw [k1]
  have q1 := mul_le_mul_of_nonneg_left c1 hH
  have q2 := mul_le_mul_of_nonneg_left c2 hH
  have q3 : u (i₀ + 1) ^ 2 ≤ g * u (i₀ + 1) := by
    have q5 := mul_le_mul_of_nonneg_right B.one_le hu0
    have q6 : u (i₀ + 1) ≤ 1 := by linarith
    have q7 := mul_le_mul_of_nonneg_right q6 hu0
    rw [sq]
    linarith
  have q8 := mul_le_mul_of_nonneg_left q3 hH
  linarith

/-! ## Section 6. The recursion over the levels closes -/

/-- **(6) `near_of_steps`.** THE BLOCK IS NEAR ITS NUMBER AT THE NEAR FIELDS OF EVERY LEVEL. Each
    level is taken as the start level once, with its own functions, clean sets and shares; what is
    asked of it reads the bound of the block at the levels behind it alone: the locality of the
    functions (`hB`) and the one-step estimate of `cutPart` (`hone`). -/
theorem near_of_steps (h : StepChain r step) {a : ℕ → (i : ℕ) → Ω i → ℝ}
    {C : ℕ → (i : ℕ) → Set (Ω i)} {δ u : ℕ → ℕ → ℝ}
    (hlast : ∀ x ∈ N r, |A r x - m r| ≤ H r / 4) (hS : S ≤ s * H r)
    (hB : ∀ i₀ < r, (∀ i, i₀ < i → i ≤ r → ∀ x ∈ N i, |A i x - m i| ≤ H i / 4) →
      NearBlocks r i₀ step A (a i₀) N (C i₀) m H (δ i₀) g S)
    (hP : ∀ i₀ < r, RareRuns r i₀ step N (C i₀) (u i₀) v)
    (hQ : ∀ i₀ < r, Shares r i₀ (δ i₀) (u i₀) g s v) (hC : ∀ i₀ < r, N i₀ ⊆ C i₀ i₀)
    (hone : ∀ i₀ < r, (∀ i, i₀ < i → i ≤ r → ∀ x ∈ N i, |A i x - m i| ≤ H i / 4) →
      ∀ x ∈ N i₀, |m (i₀ + 1) + step i₀ (cutPart (a i₀) N (C i₀) m (i₀ + 1)) x - m i₀| ≤
        H i₀ / 8)
    (hnum : ∀ i₀ < r, (25 * g * u i₀ (i₀ + 1) + 3 * v) * H (i₀ + 1) ≤ H i₀ / 8) :
    ∀ i ≤ r, ∀ x ∈ N i, |A i x - m i| ≤ H i / 4 := by
  have key : ∀ n i, i + n = r → ∀ l, i ≤ l → l ≤ r → ∀ x ∈ N l, |A l x - m l| ≤ H l / 4 := by
    intro n
    induction n with
    | zero =>
      intro i hi l hl hlr
      have e : l = r := by omega
      subst e
      exact hlast
    | succ n ih =>
      intro i hi l hl hlr x hx
      have ih' := ih (i + 1) (by omega)
      rcases Nat.lt_or_ge i l with hil | hil
      · exact ih' l hil hlr x hx
      · obtain rfl : l = i := by omega
        have hlt : l < r := by omega
        have hb : ∀ i, l < i → i ≤ r → ∀ x ∈ N i, |A i x - m i| ≤ H i / 4 := fun i h1 h2 ↦
          ih' i h1 h2
        have k1 := (hB l hlt hb).abs_step_sub_cutPart_le h (hP l hlt) (hQ l hlt) hS hlt hx
          (hC l hlt hx)
        have k2 := hone l hlt hb x hx
        have k3 := hnum l hlt
        have e : A l x - m l =
            (A l x - m (l + 1) - step l (cutPart (a l) N (C l) m (l + 1)) x) +
              (m (l + 1) + step l (cutPart (a l) N (C l) m (l + 1)) x - m l) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        linarith
  exact fun i hi ↦ key (r - i) i (by omega) i le_rfl hi

end Step

/-! ## Section 7. What a floor leaves, and the two boundary cases -/

section Cases

/-- **(7) `Shares.share_le`.** THE SHARES THAT ARE ALLOWED FALL BY `2 g` FROM A LEVEL TO THE NEXT:
    a floor of the shares has to fall so with the depth. -/
theorem Shares.share_le {r i₀ : ℕ} {δ u : ℕ → ℝ} {g s v : ℝ} (Q : Shares r i₀ δ u g s v)
    (hg : 1 ≤ g) (k : ℕ) (hk : i₀ + k < r) : δ (i₀ + k) ≤ u i₀ / (2 * g) ^ k := by
  have hg2 : 0 < 2 * g := by linarith
  have h1 : ∀ k, i₀ + k ≤ r → (2 * g) ^ k * u (i₀ + k) ≤ u i₀ := by
    intro k
    induction k with
    | zero => exact fun _ ↦ by rw [pow_zero, one_mul, add_zero]
    | succ k ih =>
      intro hk
      have a1 := ih (by omega)
      have a2 := mul_le_mul_of_nonneg_left (Q.fall (i₀ + k) (by omega) (by omega))
        (pow_nonneg hg2.le k)
      have e : (2 * g) ^ (k + 1) * u (i₀ + (k + 1)) =
          (2 * g) ^ k * (2 * g * u (i₀ + k + 1)) := by
        rw [pow_succ]
        ring_nf
      rw [e]
      exact a2.trans a1
  rw [le_div_iff₀ (pow_pos hg2 k)]
  have a1 := mul_le_mul_of_nonneg_right (Q.share (i₀ + k) (by omega) hk) (pow_nonneg hg2.le k)
  have a2 := h1 k hk.le
  linarith

/-- **(7) `shares_of_fall`.** Shares that fall so are allowed. -/
theorem shares_of_fall {r i₀ : ℕ} {δ : ℕ → ℝ} {g s v ε : ℝ} (hg : 1 ≤ g) (hε0 : 0 ≤ ε)
    (hε : 96 * g * ε ≤ 1) (hs : 0 ≤ s) (hv : 4 * g * v ≤ 1) (hvs : v * s ≤ 1)
    (hδ : ∀ k, i₀ + k < r → δ (i₀ + k) ≤ ε / (2 * g) ^ k) :
    Shares r i₀ δ (fun i ↦ ε / (2 * g) ^ (i - i₀)) g s v := by
  have hg2 : 0 < 2 * g := by linarith
  refine ⟨hs, hv, hvs, fun i hi hir ↦ ?_, fun i hi _ ↦ ?_, fun i _ _ ↦ ?_⟩
  · have k := hδ (i - i₀) (by omega)
    have e : i₀ + (i - i₀) = i := by omega
    rwa [e] at k
  · have e : i + 1 - i₀ = i - i₀ + 1 := by omega
    rw [e, pow_succ, ← mul_div_assoc, div_le_div_iff₀ (mul_pos (pow_pos hg2 _) hg2)
      (pow_pos hg2 _)]
    exact le_of_eq (by ring)
  · have k : ε / (2 * g) ^ (i - i₀) ≤ ε :=
      div_le_self hε0 (one_le_pow₀ (by linarith))
    have k2 := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ 96 * g)
    exact k2.trans hε

/-- **(7) `floor_of_running`.** A FLOOR `exp (- c κ i)` FALLS ENOUGH when the sharpness grows by at
    least `b` from a level to the next and `c b ≥ log (2 g)`. -/
theorem floor_of_running {i₀ : ℕ} {κ : ℕ → ℝ} {g c b κ₀ : ℝ} (hg : 1 ≤ g) (hc : 0 ≤ c)
    (hκ : ∀ k : ℕ, κ₀ + b * k ≤ κ (i₀ + k)) (hcb : Real.log (2 * g) ≤ c * b) (k : ℕ) :
    Real.exp (-(c * κ (i₀ + k))) ≤ Real.exp (-(c * κ₀)) / (2 * g) ^ k := by
  have hg2 : 0 < 2 * g := by linarith
  have e : (2 * g) ^ k = Real.exp (k * Real.log (2 * g)) := by
    rw [Real.exp_nat_mul, Real.exp_log hg2]
  rw [e, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have a1 := mul_le_mul_of_nonneg_left (hκ k) hc
  have a2 := mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- Every function of two fields is measurable and bounded. -/
theorem bddMeas_bool (f : Bool → ℝ) : BddMeas f :=
  ⟨measurable_of_finite f, |f true| + |f false|, fun b ↦ by
    cases b
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)⟩

/-- The mean of a function of two fields with the weight `p` at one of them. -/
theorem isMean_two {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsMean fun f : Bool → ℝ ↦ p * f true + (1 - p) * f false :=
  ⟨fun f g _ _ ↦ by ring, fun c f ↦ by ring, fun f g _ _ hfg ↦ by
    have a1 := mul_le_mul_of_nonneg_left (hfg true) h0
    have a2 := mul_le_mul_of_nonneg_left (hfg false) (sub_nonneg.mpr h1)
    exact add_le_add a1 a2, by ring⟩

theorem isMean_at (x : Bool) : IsMean fun f : Bool → ℝ ↦ f x :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ h ↦ h x, rfl⟩

/-- **(7) `floor_carried`.** A SHARE THAT DOES NOT FALL WITH THE DEPTH IS CARRIED TO THE START LEVEL
    WHOLE. Two fields at every level, all near and clean; the last step alone has the share `ε`, the
    steps before it keep the field. All clauses of `NearBlocks` hold as long as `ε g ^ n ≤ 1`, and
    at the start level, of the size one, the block differs from the function by
    `ε g ^ (n + 1) / 4`. -/
theorem floor_carried {g ε : ℝ} (hg : 1 ≤ g) (h0 : 0 ≤ ε) (n : ℕ) (h1 : ε * g ^ n ≤ 1) :
    ∃ (step : ℕ → (Bool → ℝ) → Bool → ℝ) (A a : ℕ → Bool → ℝ) (δ : ℕ → ℝ),
      StepChain (Ω := fun _ ↦ Bool) (n + 1) step ∧
      NearBlocks (Ω := fun _ ↦ Bool) (n + 1) 0 step A a (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
        (fun _ ↦ 0) (fun i ↦ g ^ i) δ g (g ^ (n + 1) / 4) ∧
      δ n = ε ∧ (∀ i, i ≠ n → δ i = 0) ∧ ∀ x, |A 0 x - a 0 x| = ε * g ^ (n + 1) / 4 := by
  have hgn : 1 ≤ g ^ n := one_le_pow₀ hg
  have hε1 : ε ≤ 1 := (le_mul_of_one_le_right h0 hgn).trans h1
  obtain ⟨G, hG⟩ : ∃ G, G = g ^ (n + 1) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    positivity
  obtain ⟨φ, hφt, hφf⟩ : ∃ φ : Bool → ℝ, φ true = G / 4 ∧ φ false = -(G / 4) :=
    ⟨fun x ↦ match x with
      | true => G / 4
      | false => -(G / 4), rfl, rfl⟩
  obtain ⟨σ, hσt, hσf⟩ : ∃ σ : Bool → ℝ, σ true = ε ∧ σ false = -ε :=
    ⟨fun x ↦ match x with
      | true => ε
      | false => -ε, rfl, rfl⟩
  have hφ : ∀ x, |φ x| = G / 4 := fun x ↦ by
    cases x
    · rw [hφf, abs_neg, abs_of_nonneg (by linarith)]
    · rw [hφt, abs_of_nonneg (by linarith)]
  have hσ : ∀ x, |σ x| = ε := fun x ↦ by
    cases x
    · rw [hσf, abs_neg, abs_of_nonneg h0]
    · rw [hσt, abs_of_nonneg h0]
  have hσ1 : ∀ x, 0 ≤ (1 + σ x) / 2 ∧ (1 + σ x) / 2 ≤ 1 := fun x ↦ by
    have k := abs_le.mp ((hσ x).le.trans hε1)
    constructor <;> linarith [k.1, k.2]
  obtain ⟨st, hs1, hs2⟩ : ∃ st : ℕ → (Bool → ℝ) → Bool → ℝ,
      (∀ f x, st n f x = (1 + σ x) / 2 * f true + (1 - (1 + σ x) / 2) * f false) ∧
        ∀ i, i ≠ n → ∀ f x, st i f x = f x :=
    ⟨fun i f x ↦ if i = n then (1 + σ x) / 2 * f true + (1 - (1 + σ x) / 2) * f false else f x,
      fun f x ↦ ite_eq_left rfl, fun i hi f x ↦ ite_eq_right hi⟩
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ → Bool → ℝ, (∀ x, A (n + 1) x = φ x) ∧
      ∀ i, i ≠ n + 1 → ∀ x, A i x = σ x * (G / 4) :=
    ⟨fun i x ↦ if i = n + 1 then φ x else σ x * (G / 4), fun x ↦ ite_eq_left rfl,
      fun i hi x ↦ ite_eq_right hi⟩
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ → Bool → ℝ, (∀ x, a (n + 1) x = φ x) ∧
      ∀ i, i ≠ n + 1 → ∀ x, a i x = 0 :=
    ⟨fun i x ↦ if i = n + 1 then φ x else 0, fun x ↦ ite_eq_left rfl,
      fun i hi x ↦ ite_eq_right hi⟩
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℕ → ℝ, δ n = ε ∧ ∀ i, i ≠ n → δ i = 0 :=
    ⟨fun i ↦ if i = n then ε else 0, ite_eq_left rfl, fun i hi ↦ ite_eq_right hi⟩
  have hAs : ∀ x, |σ x * (G / 4)| = ε * (G / 4) := fun x ↦ by
    rw [abs_mul, hσ, abs_of_nonneg (by linarith)]
  have hstep : ∀ x, st n φ x = σ x * (G / 4) := fun x ↦ by
    rw [hs1, hφt, hφf]
    ring
  have hmean : ∀ i, ∀ x : Bool, IsMean fun f : Bool → ℝ ↦ st i f x := fun i x ↦ by
    by_cases hi : i = n
    · subst hi
      have e : (fun f : Bool → ℝ ↦ st i f x) =
          fun f ↦ (1 + σ x) / 2 * f true + (1 - (1 + σ x) / 2) * f false :=
        funext fun f ↦ hs1 f x
      rw [e]
      exact isMean_two (hσ1 x).1 (hσ1 x).2
    · have e : (fun f : Bool → ℝ ↦ st i f x) = fun f ↦ f x := funext fun f ↦ hs2 i hi f x
      rw [e]
      exact isMean_at x
  have hAf : A (n + 1) = φ := funext hA1
  have haf : a (n + 1) = φ := funext ha1
  refine ⟨st, A, a, δ, ⟨fun i _ x ↦ hmean i x, fun i _ f _ ↦ bddMeas_bool _⟩, ?_, hδ1, hδ2,
    fun x ↦ ?_⟩
  · exact
      { A_meas := fun i _ ↦ bddMeas_bool _
        a_meas := fun i _ ↦ bddMeas_bool _
        N_meas := fun _ _ ↦ MeasurableSet.univ
        C_meas := fun _ _ ↦ MeasurableSet.univ
        A_step := fun i hi (x : Bool) ↦ by
          by_cases h2 : i = n
          · rw [h2, hAf, hstep, hA2 n (by omega)]
          · rw [hs2 i h2, hA2 i (by omega), hA2 (i + 1) (by omega)]
        top := fun (x : Bool) ↦ by rw [ha1, hA1]
        top_le := fun (x : Bool) ↦ by rw [hA1, sub_zero, hφ, hG]
        near := fun i hi hir (x : Bool) _ ↦ by
          rw [sub_zero]
          by_cases h2 : i = n + 1
          · rw [h2, hA1, hφ, hG]
          · rw [hA2 i h2, hAs]
            have k1 : g ≤ g ^ i := le_self_pow₀ hg (by omega)
            have k2 : ε * G ≤ g := by
              have e : ε * G = ε * g ^ n * g := by
                rw [hG, pow_succ]
                ring
              rw [e]
              exact mul_le_of_le_one_left (by linarith) h1
            linarith
        shift := fun i _ ↦ by
          rw [sub_zero, abs_zero]
          positivity
        off := fun _ _ _ x hx ↦ absurd (Set.mem_univ x) hx
        on := fun i _ hi (x : Bool) _ ↦ by
          by_cases h2 : i = n
          · rw [h2, haf, hstep, ha2 n (by omega), sub_zero, hAs, hδ1, hs1]
            simp only [sub_zero, hφ]
            exact le_of_eq (by ring)
          · have e1 := ha2 i (by omega) x
            have e2 := ha2 (i + 1) (by omega) x
            rw [hs2 i h2, hs2 i h2]
            simp [e1, e2]
        pos := fun i _ ↦ by positivity
        grow := fun i _ ↦ le_of_eq (pow_succ' g i)
        one_le := hg
        share := fun i _ _ ↦ by
          by_cases h2 : i = n
          · rw [h2, hδ1]
            exact ⟨h0, hε1⟩
          · rw [hδ2 i h2]
            exact ⟨le_rfl, zero_le_one⟩ }
  · rw [hA2 0 (by omega), ha2 0 (by omega), sub_zero, hAs, hG]
    ring

/-- **(7) `kept_rough`.** A ROUGH FIELD THAT THE STEPS KEEP: rare at every single level from the
    near fields (`p`), and yet every run has the mean `p`, not a power of it. All clauses of
    `NearBlocks` hold, with the block itself as the function, and at the near field of the start
    level, of the size one, the block is `p s g ^ (n + 1)`: a run has to pay at every level. -/
theorem kept_rough {g p s : ℝ} (hg : 1 ≤ g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (n : ℕ) :
    ∃ (step : ℕ → (Bool → ℝ) → Bool → ℝ) (A : ℕ → Bool → ℝ),
      StepChain (Ω := fun _ ↦ Bool) (n + 1) step ∧
      NearBlocks (Ω := fun _ ↦ Bool) (n + 1) 0 step A A (fun _ ↦ {false}) (fun _ ↦ Set.univ)
        (fun _ ↦ 0) (fun i ↦ g ^ i) (fun _ ↦ 0) g (s * g ^ (n + 1)) ∧
      (∀ i, step i (roughOf (Ω := fun _ ↦ Bool) (fun _ ↦ {false}) (i + 1)) false ≤ p) ∧
      (∀ k, 1 ≤ k → step 0
        (runs (Ω := fun _ ↦ Bool) step (roughOf fun _ ↦ {false}) k 1) false = p) ∧
      A 0 false = p * (s * g ^ (n + 1)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = s * g ^ (n + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    positivity
  obtain ⟨q, hqt, hqf⟩ : ∃ q : Bool → ℝ, q true = 1 ∧ q false = p :=
    ⟨fun x ↦ match x with
      | true => 1
      | false => p, rfl, rfl⟩
  have hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x ↦ by
    cases x
    · rw [hqf]
      exact ⟨hp0, hp1⟩
    · rw [hqt]
      exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨st, hs1, hs2⟩ : ∃ st : ℕ → (Bool → ℝ) → Bool → ℝ,
      (∀ f x, st 0 f x = q x * f true + (1 - q x) * f false) ∧
        ∀ i, i ≠ 0 → ∀ f x, st i f x = f x :=
    ⟨fun i f x ↦ if i = 0 then q x * f true + (1 - q x) * f false else f x,
      fun f x ↦ ite_eq_left rfl, fun i hi f x ↦ ite_eq_right hi⟩
  obtain ⟨z, hzt, hzf⟩ : ∃ z : Bool → ℝ, z true = S ∧ z false = 0 :=
    ⟨fun x ↦ match x with
      | true => S
      | false => 0, rfl, rfl⟩
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ → Bool → ℝ, (∀ x, A 0 x = q x * S) ∧ ∀ i, i ≠ 0 → A i = z :=
    ⟨fun i ↦ if i = 0 then fun x ↦ q x * S else z, fun x ↦ congrFun (ite_eq_left rfl) x,
      fun i hi ↦ ite_eq_right hi⟩
  have hmean : ∀ i, ∀ x : Bool, IsMean fun f : Bool → ℝ ↦ st i f x := fun i x ↦ by
    by_cases hi : i = 0
    · subst hi
      have e : (fun f : Bool → ℝ ↦ st 0 f x) = fun f ↦ q x * f true + (1 - q x) * f false :=
        funext fun f ↦ hs1 f x
      rw [e]
      exact isMean_two (hq x).1 (hq x).2
    · have e : (fun f : Bool → ℝ ↦ st i f x) = fun f ↦ f x := funext fun f ↦ hs2 i hi f x
      rw [e]
      exact isMean_at x
  have hAst : ∀ i, ∀ x : Bool, A i x = st i (A (i + 1)) x := fun i x ↦ by
    by_cases hi : i = 0
    · rw [hi, hs1, hA1, hA2 (0 + 1) (by omega), hzt, hzf]
      ring
    · rw [hs2 i hi, hA2 i hi, hA2 (i + 1) (by omega)]
  have hz : ∀ x, |z x| ≤ S := fun x ↦ by
    cases x
    · rw [hzf, abs_zero]
      exact hS0
    · rw [hzt, abs_of_nonneg hS0]
  have hRt : ∀ i, roughOf (Ω := fun _ ↦ Bool) (fun _ ↦ {false}) i true = 1 := fun i ↦
    Set.indicator_of_mem (by simp) _
  have hRf : ∀ i, roughOf (Ω := fun _ ↦ Bool) (fun _ ↦ {false}) i false = 0 := fun i ↦
    Set.indicator_of_notMem (by simp) _
  have hrun : ∀ k i, i ≠ 0 →
      runs (Ω := fun _ ↦ Bool) st (roughOf fun _ ↦ {false}) (k + 1) i true = 1 ∧
        runs (Ω := fun _ ↦ Bool) st (roughOf fun _ ↦ {false}) (k + 1) i false = 0 := by
    intro k
    induction k with
    | zero => exact fun i _ ↦ ⟨hRt i, hRf i⟩
    | succ k ih =>
      intro i hi
      obtain ⟨i1, i2⟩ := ih (i + 1) (by omega)
      constructor
      · change roughOf (Ω := fun _ ↦ Bool) (fun _ ↦ {false}) i true *
          st i (runs (Ω := fun _ ↦ Bool) st (roughOf fun _ ↦ {false}) (k + 1) (i + 1)) true = 1
        rw [hRt, hs2 i hi, i1, mul_one]
      · change roughOf (Ω := fun _ ↦ Bool) (fun _ ↦ {false}) i false *
          st i (runs (Ω := fun _ ↦ Bool) st (roughOf fun _ ↦ {false}) (k + 1) (i + 1)) false = 0
        rw [hRf, zero_mul]
  refine ⟨st, A, ⟨fun i _ x ↦ hmean i x, fun i _ f _ ↦ bddMeas_bool _⟩, ?_, fun i ↦ ?_,
    fun k hk ↦ ?_, ?_⟩
  · exact
      { A_meas := fun i _ ↦ bddMeas_bool _
        a_meas := fun i _ ↦ bddMeas_bool _
        N_meas := fun _ _ ↦ MeasurableSet.singleton _
        C_meas := fun _ _ ↦ MeasurableSet.univ
        A_step := fun i _ (x : Bool) ↦ hAst i x
        top := fun _ ↦ rfl
        top_le := fun (x : Bool) ↦ by
          rw [sub_zero, hA2 (n + 1) (by omega), ← hS]
          exact hz x
        near := fun i hi _ (x : Bool) hx ↦ by
          have e : x = false := hx
          rw [e, sub_zero, hA2 i (by omega), hzf, abs_zero]
          positivity
        shift := fun i _ ↦ by
          rw [sub_zero, abs_zero]
          positivity
        off := fun _ _ _ x hx ↦ absurd (Set.mem_univ x) hx
        on := fun i _ _ (x : Bool) _ ↦ by rw [← hAst i x, sub_self, abs_zero, zero_mul]
        pos := fun i _ ↦ by positivity
        grow := fun i _ ↦ le_of_eq (pow_succ' g i)
        one_le := hg
        share := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
  · by_cases hi : i = 0
    · rw [hi, hs1, hRt, hRf, hqf]
      linarith
    · rw [hs2 i hi, hRf]
      exact hp0
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨i1, i2⟩ := hrun k' 1 (by omega)
    rw [hs1, i1, i2, hqf]
    ring
  · rw [hA1, hqf, hS]

end Cases

end

end Aperanton.ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D
