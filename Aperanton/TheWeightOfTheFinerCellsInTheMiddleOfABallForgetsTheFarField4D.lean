/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheFinerCellsAroundABallAreCellsOfManyLevelsWithTheSameInputs4D
/-!
# The weight of the finer cells, in the middle of a ball, forgets the far field

Namespace `Aperanton.FinerWeightInTheMiddleOfABall4D`.

## What it binds

The cells of many levels of root 2982 and two laws whose factors are exponentials `expo ψ` and
`expo ψ'` that differ only within the range of the coarsest level from the set `B` (`LogPair`).
`finerLog μ ψ F x` is the logarithm of the weight with the logarithms `ψ`, integrated over the cells
`F`, at the field `x`. In the ball of a cell `c` the values are read in charts of its cells (`put`,
from the module on clean balls in charts). `Numbers` lists what is asked of the numbers of the
levels, `loss θ N J n i` is the loss of the exchange on the finer cells around a cell of the level
`i`, and `Finer` says that both inputs of the exchange hold at the cells off `B` of all finer
levels.

## What it proves

1. ONE SHORT STEP (`step_le`): let the values in the middle of the ball of `c` change a little, for
   two outside fields that are equal and clean within the ball. The change of `finerLog` is the same
   for both outside fields and both laws up to `(exp (2 η) - 1) E`, where `η` bounds the change of
   the logarithm of the weight and `E` the loss of the exchange on the finer cells.
2. THE MIDDLE OF A BALL FORGETS WHAT IS BEYOND THE BALL (`mixed_le`): for two points of the box of
   the charts that agree at the rim the change of `finerLog` is the same for both outside fields and
   both laws up to `4 Λ D E`, with the constant `Λ` of the logarithm of the weight in the charts and
   the largest side `D` of the box.
3. `finerLog` HAS THE CONSTANT `Λ` IN THE CHARTS (`abs_finerLog_sub_le`), like the logarithm of the
   weight itself.

## The use

The effective potential of a ball is the potential of its charts less `finerLog`. For two outside
fields the two potentials then differ by a function that changes little while the values at the rim
are held. With a gap of the twisted form of the second derivatives of one of them this gives the
inequality between four values, and so the second input of the exchange.

## The proof

The line between the two points is cut into `m` equal steps. In one step the change of `finerLog` is
the logarithm of the mean of the exponential of the DRIFT, the change of the logarithm of the
weight. The drift reads finer cells near the middle of the ball alone and is the same in both laws.
Its exponential is brought to the interval from zero to one, and the exchange on the finer cells
(root 3088) compares the two means. The `m` steps add up to `m (exp (2 Λ D / m) - 1) E`.

## The row

Root 3088 holds the exchange on the finer cells around a cell for functions with values between zero
and one. Here it bounds the mixed difference of the logarithm of the integrated weight.

## The constants at the values the hypotheses force

`Λ` is of the size of the coupling times the number of the links of a ball; `E` is a power of the
number `θ` of the next level with the exponent `n + 1`. The product is small for a suitable `n`,
that is, for a large ratio of two spacings.

## The controls

For equal outside fields and equal laws the mixed difference is zero. The forged claim says that it
is zero in general.

## The names it supplies

`abs_log_sub_log_le`; `squash`; `squash_width_pos`; `squash_mem`; `exp_eq_squash`;
`log_exp_mean_eq`; `abs_log_exp_mean_sub_le`; `abs_chain_le`; `Numbers`; `loss`; `expo`;
`expo_eq_iff`; `prod_expo`; `measurable_of_expo`; `finerLog`; `finer_ne_zero`; `LogPair`;
`LogPair.symm`; `LogPair.read`; `Touch`; `dist_le_of_touch`; `eq_of_touch`; `drift`; `Moves`;
`eq_of_not_touch`; `drift_eq`; `driftReads`; `mem_driftReads`; `drift_congr`;
`dist_le_of_mem_driftReads`; `measurable_drift`; `finerLog_eq`; `Finer`; `step_le`; `onLine`;
`onLine_zero`; `onLine_last`; `onLine_mem`; `onLine_of_eq`; `norm_onLine_sub_le`; `put_glue`;
`same_put`; `moves_put`; `LogLipschitz`; `mixed_le`; `abs_finerLog_sub_le`.

## The domain of the statements

All cells of root 2982 with `Sits` and `r ≤ 21 S`, probability measures on the cells, factors that
are exponentials, measurable and linked, with a bounded product, and charts of the clean sets of the
cells of a ball.
-/

set_option autoImplicit false

namespace Aperanton.FinerWeightInTheMiddleOfABall4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.FourFunctionsOfInterpolatedPoints4D
open Aperanton.CleanBallInCharts4D
open Aperanton.FinerCellsAroundABall4D

noncomputable section

/-! ## 1. The logarithm of the mean of an exponential, under two laws -/

section Log

theorem abs_log_sub_log_le {p q D b : ℝ} (hb : 0 < b) (hp : b ≤ p) (hq : b ≤ q)
    (h : |p - q| ≤ D) : |Real.log p - Real.log q| ≤ D / b := by
  have key : ∀ p q : ℝ, b ≤ p → b ≤ q → |p - q| ≤ D → Real.log p - Real.log q ≤ D / b := by
    intro p q hp hq h
    have hp0 := hb.trans_le hp
    have hq0 := hb.trans_le hq
    have h1 : p / q - 1 = (p - q) / q := by rw [sub_div, div_self hq0.ne']
    rw [← Real.log_div hp0.ne' hq0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)).trans ?_
    rw [h1]
    exact div_le_div₀ ((abs_nonneg _).trans h) ((le_abs_self _).trans h) hb hq
  have h1 := key p q hp hq h
  have h2 := key q p hq hp (by rwa [abs_sub_comm])
  exact abs_le.2 ⟨by linarith, h1⟩

/-- The exponential of a number between `-η` and `η`, brought to the interval from zero to one. -/
def squash (η r : ℝ) : ℝ := (Real.exp r - Real.exp (-η)) / (Real.exp η - Real.exp (-η))

theorem squash_width_pos {η : ℝ} (hη : 0 < η) : 0 < Real.exp η - Real.exp (-η) :=
  sub_pos.2 (Real.exp_lt_exp.2 (by linarith))

theorem squash_mem {η r : ℝ} (hη : 0 < η) (hr : |r| ≤ η) : 0 ≤ squash η r ∧ squash η r ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h3 := squash_width_pos hη
  refine ⟨div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h1)) h3.le, (div_le_one h3).2 ?_⟩
  linarith [Real.exp_le_exp.2 h2]

theorem exp_eq_squash {η : ℝ} (hη : 0 < η) (r : ℝ) :
    Real.exp r = Real.exp (-η) + (Real.exp η - Real.exp (-η)) * squash η r := by
  unfold squash
  rw [mul_div_cancel₀ _ (squash_width_pos hη).ne']
  ring

/-- The logarithm of the mean of the exponential of a small function under one law, by the mean of a
function between zero and one. -/
theorem log_exp_mean_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {V : Ω → ℝ≥0∞}
    (hV : Measurable V) (k0 : ∫⁻ u, V u ∂ν ≠ 0) (k1 : ∫⁻ u, V u ∂ν ≠ ∞) {g : Ω → ℝ}
    (hg : Measurable g) {η : ℝ} (hη : 0 < η) (hb : ∀ u, |g u| ≤ η) :
    Real.log (∫⁻ u, ENNReal.ofReal (Real.exp (g u)) * V u ∂ν).toReal -
        Real.log (∫⁻ u, V u ∂ν).toReal =
      Real.log (Real.exp (-η) + (Real.exp η - Real.exp (-η)) *
        ((∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν) / ∫⁻ u, V u ∂ν).toReal) ∧
      (∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν) / ∫⁻ u, V u ∂ν ≠ ∞ := by
  have hD := squash_width_pos hη
  have hs : Measurable fun u ↦ ENNReal.ofReal (squash η (g u)) :=
    ((((Real.measurable_exp.comp hg).sub_const _).div_const _)).ennreal_ofReal
  have k2 : ∫⁻ u, ENNReal.ofReal (Real.exp (g u)) * V u ∂ν =
      ENNReal.ofReal (Real.exp (-η)) * ∫⁻ u, V u ∂ν +
        ENNReal.ofReal (Real.exp η - Real.exp (-η)) *
          ∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν := by
    have hsV : Measurable fun u ↦ ENNReal.ofReal (squash η (g u)) * V u := hs.mul hV
    have hcV : Measurable fun u ↦ ENNReal.ofReal (Real.exp (-η)) * V u := hV.const_mul _
    rw [← lintegral_const_mul _ hV, ← lintegral_const_mul _ hsV, ← lintegral_add_left hcV]
    refine lintegral_congr fun u ↦ ?_
    have k3 : ENNReal.ofReal (Real.exp (g u)) = ENNReal.ofReal (Real.exp (-η)) +
        ENNReal.ofReal (Real.exp η - Real.exp (-η)) * ENNReal.ofReal (squash η (g u)) := by
      rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_add (Real.exp_pos _).le
        (mul_nonneg hD.le (squash_mem hη (hb u)).1), ← exp_eq_squash hη]
    rw [k3, add_mul, mul_assoc]
  have k4 : ∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν ≤ ∫⁻ u, V u ∂ν :=
    lintegral_mono fun u ↦
      (mul_le_mul' (ENNReal.ofReal_le_one.2 (squash_mem hη (hb u)).2) le_rfl).trans_eq (one_mul _)
  have k5 := ne_top_of_le_ne_top k1 k4
  have k6 : 0 < (∫⁻ u, V u ∂ν).toReal := ENNReal.toReal_pos k0 k1
  refine ⟨?_, ENNReal.div_ne_top k5 k0⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
    M = ((∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν) / ∫⁻ u, V u ∂ν).toReal := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact ENNReal.toReal_nonneg
  have k7 : (∫⁻ u, V u ∂ν).toReal * M =
      (∫⁻ u, ENNReal.ofReal (squash η (g u)) * V u ∂ν).toReal := by
    rw [hM, ENNReal.toReal_div, mul_div_cancel₀ _ k6.ne']
  have k8 : (∫⁻ u, ENNReal.ofReal (Real.exp (g u)) * V u ∂ν).toReal =
      (∫⁻ u, V u ∂ν).toReal * (Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M) := by
    rw [k2, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k5), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hD.le, ← k7]
    ring
  have k9 : 0 < Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hD.le hM0)
  rw [← hM, k8, Real.log_mul k6.ne' k9.ne', add_sub_cancel_left]

/-- ONE SHORT STEP. If the means of a function between zero and one differ by at most `E` in two
laws, the logarithms of the means of the exponential of a function between `-η` and `η` differ by
at most `(exp (2 η) - 1) E`. -/
theorem abs_log_exp_mean_sub_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {W W' : Ω → ℝ≥0∞}
    (hW : Measurable W) (hW' : Measurable W') (h0 : ∫⁻ u, W u ∂ν ≠ 0) (h1 : ∫⁻ u, W u ∂ν ≠ ∞)
    (h0' : ∫⁻ u, W' u ∂ν ≠ 0) (h1' : ∫⁻ u, W' u ∂ν ≠ ∞) {g : Ω → ℝ} (hg : Measurable g)
    {η E : ℝ} (hη : 0 < η) (hb : ∀ u, |g u| ≤ η) (hE : 0 ≤ E)
    (h : (∫⁻ u, ENNReal.ofReal (squash η (g u)) * W u ∂ν) / ∫⁻ u, W u ∂ν ≤
      (∫⁻ u, ENNReal.ofReal (squash η (g u)) * W' u ∂ν) / ∫⁻ u, W' u ∂ν + ENNReal.ofReal E)
    (h' : (∫⁻ u, ENNReal.ofReal (squash η (g u)) * W' u ∂ν) / ∫⁻ u, W' u ∂ν ≤
      (∫⁻ u, ENNReal.ofReal (squash η (g u)) * W u ∂ν) / ∫⁻ u, W u ∂ν + ENNReal.ofReal E) :
    |(Real.log (∫⁻ u, ENNReal.ofReal (Real.exp (g u)) * W u ∂ν).toReal -
        Real.log (∫⁻ u, W u ∂ν).toReal) -
      (Real.log (∫⁻ u, ENNReal.ofReal (Real.exp (g u)) * W' u ∂ν).toReal -
        Real.log (∫⁻ u, W' u ∂ν).toReal)| ≤ (Real.exp (2 * η) - 1) * E := by
  have hD := squash_width_pos hη
  obtain ⟨e1, mt⟩ := log_exp_mean_eq hW h0 h1 hg hη hb
  obtain ⟨e1', mt'⟩ := log_exp_mean_eq hW' h0' h1' hg hη hb
  have a1 := ENNReal.toReal_le_add h mt' ENNReal.ofReal_ne_top
  have a2 := ENNReal.toReal_le_add h' mt ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hE] at a1 a2
  rw [e1, e1']
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
    M = ((∫⁻ u, ENNReal.ofReal (squash η (g u)) * W u ∂ν) / ∫⁻ u, W u ∂ν).toReal := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ,
    M' = ((∫⁻ u, ENNReal.ofReal (squash η (g u)) * W' u ∂ν) / ∫⁻ u, W' u ∂ν).toReal := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact ENNReal.toReal_nonneg
  have hM0' : 0 ≤ M' := by
    rw [hM']
    exact ENNReal.toReal_nonneg
  rw [← hM, ← hM'] at a1 a2 ⊢
  have a3 : |(Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M) -
      (Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M')| ≤
        (Real.exp η - Real.exp (-η)) * E := by
    have a4 : (Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M) -
        (Real.exp (-η) + (Real.exp η - Real.exp (-η)) * M') =
          (Real.exp η - Real.exp (-η)) * (M - M') := by ring
    rw [a4, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hD.le
  refine (abs_log_sub_log_le (Real.exp_pos (-η))
    (le_add_of_nonneg_right (mul_nonneg hD.le hM0))
    (le_add_of_nonneg_right (mul_nonneg hD.le hM0')) a3).trans (le_of_eq ?_)
  have h5 : Real.exp (2 * η) = Real.exp η * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : (Real.exp η)⁻¹ * Real.exp η = 1 := inv_mul_cancel₀ (Real.exp_pos η).ne'
  rw [h5, Real.exp_neg, div_inv_eq_mul]
  linear_combination (-E) * h6

/-- A chain of steps: the bounds of the steps add up. -/
theorem abs_chain_le {L L' : ℕ → ℝ} {D : ℝ} : ∀ m : ℕ,
    (∀ k < m, |(L (k + 1) - L k) - (L' (k + 1) - L' k)| ≤ D) →
      |(L m - L 0) - (L' m - L' 0)| ≤ m * D
  | 0, _ => by simp
  | m + 1, h => by
    have h1 := abs_chain_le m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have h2 := h m (Nat.lt_succ_self m)
    have h3 : (L (m + 1) - L 0) - (L' (m + 1) - L' 0) =
        ((L m - L 0) - (L' m - L' 0)) + ((L (m + 1) - L m) - (L' (m + 1) - L' m)) := by ring
    have h4 : ((m + 1 : ℕ) : ℝ) * D = m * D + D := by
      push_cast
      ring
    rw [h3, h4]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Log

/-! ## 2. The numbers of the levels, and factors that are exponentials -/

section Numbers

variable {δ : Type*} [Fintype δ] [PseudoMetricSpace δ]

/-- THE NUMBERS OF THE LEVELS. `θ` is the number of a level whose cube bounds the two inputs, `K`
and `N` count the cells of the next level and of the same level next to a cell, `J` the first finer
cells near the middle of a ball. `t` is the radius of the middle of a ball. The middle keeps the
range of the factors away from the rim, and `n + 1` steps of the next level fit between them. -/
structure Numbers (C : Cells δ) (t : ℕ → ℝ) (θ : ℕ → ℝ≥0∞) (K N J n : ℕ → ℕ) : Prop where
  le_one : ∀ i, θ i ≤ 1
  kids : ∀ m, (C.kids m).card ≤ K (C.lev m)
  mates : ∀ y, (C.mates y).card ≤ N (C.lev y)
  step : ∀ i, 16 * K i * N (i + 1) * θ (i + 1) ^ 2 ≤ θ i
  marks : ∀ c, (Finset.univ.filter fun m ↦ C.lev m = C.lev c + 1 ∧
    dist m c ≤ t (C.lev c) + (19 * C.wide (C.lev c + 1) + 2 * C.ell (C.lev c + 1))).card ≤
      J (C.lev c)
  range : ∀ i, t i + C.r * C.ell i ≤ C.s * C.ell i
  steps : ∀ i, t i + (19 * C.wide (i + 1) + 2 * C.ell (i + 1)) +
    (n i + 1) * C.reach (i + 1) < C.s * C.ell i

/-- The loss of the exchange on the finer cells around a cell of the level `i`. -/
def loss (θ : ℕ → ℝ≥0∞) (N J n : ℕ → ℕ) (i : ℕ) : ℝ≥0∞ :=
  J i * (8 * θ (i + 1) * (8 * N (i + 1) * θ (i + 1)) ^ n i)

end Numbers

section Exponentials

variable {δ : Type*} {X : δ → Type*} {A : Type*}

/-- The factors with the logarithms `ψ`. -/
def expo (ψ : A → (∀ i, X i) → ℝ) (a : A) (y : ∀ i, X i) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ψ a y))

theorem expo_eq_iff {ψ ψ' : A → (∀ i, X i) → ℝ} {a : A} {y z : ∀ i, X i} :
    expo ψ a y = expo ψ' a z ↔ ψ a y = ψ' a z := by
  unfold expo
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp]

theorem prod_expo [Fintype A] (ψ : A → (∀ i, X i) → ℝ) (y : ∀ i, X i) :
    ∏ a, expo ψ a y = ENNReal.ofReal (Real.exp (∑ a, ψ a y)) := by
  unfold expo
  rw [← ENNReal.ofReal_prod_of_nonneg fun a _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]

variable [∀ i, MeasurableSpace (X i)]

theorem measurable_of_expo {ψ : A → (∀ i, X i) → ℝ} {a : A} (h : Measurable (expo ψ a)) :
    Measurable (ψ a) := by
  have h1 : (fun y ↦ Real.log (expo ψ a y).toReal) = ψ a := funext fun y ↦ by
    unfold expo
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [← h1]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp h)

variable [DecidableEq δ] [Fintype A]

/-- The logarithm of the weight with the factors `expo ψ`, integrated over the cells `F`. -/
def finerLog (μ : ∀ i, Measure (X i)) (ψ : A → (∀ i, X i) → ℝ) (F : Finset δ) (x : ∀ i, X i) :
    ℝ := Real.log ((∫⋯∫⁻_F, (fun y ↦ ∏ a, expo ψ a y) ∂μ) x).toReal

theorem finer_ne_zero {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ψ : A → (∀ i, X i) → ℝ} (h : Measurable fun y ↦ ∏ a, expo ψ a y) (F : Finset δ)
    (x : ∀ i, X i) : (∫⋯∫⁻_F, (fun y ↦ ∏ a, expo ψ a y) ∂μ) x ≠ 0 := by
  intro h1
  have h2 := (lintegral_eq_zero_iff (h.comp (measurable_updateFinset (x := x) (s := F)))).1 h1
  obtain ⟨u, hu⟩ := h2.exists
  have h3 : ∏ a, expo ψ a (updateFinset x F u) = 0 := hu
  rw [prod_expo] at h3
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h3

end Exponentials

/-! ## 3. One short step in the middle of a ball -/

section Step

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {cl : δ → Set (∀ i, X i)} {c : δ} {A : Type*}
  [Fintype A] {ψ ψ' : A → (∀ i, X i) → ℝ} {rd : A → Finset δ}

/-- What is asked of the two laws: a pair of laws of the exchange theorem with factors that are
exponentials and that differ only within the range of the coarsest level from `B`. -/
structure LogPair (C : Cells δ) (cl : δ → Set (∀ i, X i)) (ψ ψ' : A → (∀ i, X i) → ℝ)
    (rd : A → Finset δ) : Prop where
  pair : Pair C cl (expo ψ) (expo ψ') rd
  near : ∀ a, expo ψ a ≠ expo ψ' a → ∀ i ∈ rd a, C.far i ≤ C.r * C.ell 0

omit [DecidableEq δ] in
theorem LogPair.symm (h : LogPair C cl ψ ψ' rd) : LogPair C cl ψ' ψ rd :=
  ⟨h.pair.symm, fun a ha ↦ h.near a (Ne.symm ha)⟩

omit [DecidableEq δ] in
theorem LogPair.read (h : LogPair C cl ψ ψ' rd) {a : A} {y z : ∀ i, X i}
    (hyz : ∀ i ∈ rd a, y i = z i) : ψ a y = ψ a z := expo_eq_iff.1 (h.pair.read a y z hyz)

/-- A factor touches the middle of the ball of `c` if it reads a cell of the level of `c` there. -/
def Touch (C : Cells δ) (c : δ) (t : ℝ) (S : Finset δ) : Prop :=
  ∃ j ∈ S, C.lev j = C.lev c ∧ dist j c ≤ t

variable {t : ℕ → ℝ} {θ : ℕ → ℝ≥0∞} {K N J n : ℕ → ℕ}

omit [DecidableEq δ] in
/-- A factor that touches the middle of the ball reads cells within the ball alone. -/
theorem dist_le_of_touch (hC : C.Sits) (hN : Numbers C t θ K N J n)
    (hP : LogPair C cl ψ ψ' rd) {a : A} (h : Touch C c (t (C.lev c)) (rd a)) {i : δ}
    (hi : i ∈ rd a) : dist i c ≤ C.s * C.ell (C.lev c) := by
  obtain ⟨j, hj, hl, hd⟩ := h
  have h1 := hP.pair.link a i hi j hj
  have h2 := (hC.anti (show C.lev c ≤ max (C.lev i) (C.lev j) from
    hl.ge.trans (le_max_right _ _))).2.2
  have h3 := hN.range (C.lev c)
  have h4 := dist_triangle i j c
  unfold Link at h1
  linarith

omit [DecidableEq δ] in
/-- The two factors at a place that touches the middle of the ball are equal. -/
theorem eq_of_touch (hC : C.Sits) (hN : Numbers C t θ K N J n) (hc : Off C c)
    (hP : LogPair C cl ψ ψ' rd) {a : A} (h : Touch C c (t (C.lev c)) (rd a)) : ψ a = ψ' a := by
  by_contra h1
  obtain ⟨j, hj, hl, hd⟩ := h
  have h2 : expo ψ a ≠ expo ψ' a := fun h3 ↦ h1 (funext fun y ↦ expo_eq_iff.1 (congrFun h3 y))
  have h3 := hP.near a h2 j hj
  have h4 := hN.range (C.lev c)
  have h5 := hC.far_le c j
  have h6 := ball_le hC (C.lev c)
  have h7 := hC.facts (C.lev c)
  rw [dist_comm] at h5
  unfold Off at hc
  linarith [h7.1, h7.2.2.2.2.2]

/-- THE DRIFT: the change of the logarithm of the weight between two fields `x₁` and `x₂`, with the
values `u` at the finer cells around `c`. -/
def drift (C : Cells δ) (c : δ) (ψ : A → (∀ i, X i) → ℝ) (x₁ x₂ : ∀ i, X i)
    (u : ∀ i : ↥(C.fine c), X i) : ℝ :=
  ∑ a, (ψ a (updateFinset x₂ (C.fine c) u) - ψ a (updateFinset x₁ (C.fine c) u))

/-- The two fields differ only in the middle of the ball of `c`, at cells of its level. -/
def Moves (C : Cells δ) (c : δ) (t : ℝ) (x₁ x₂ : ∀ i, X i) : Prop :=
  ∀ i, x₂ i = x₁ i ∨ (C.lev i = C.lev c ∧ dist i c ≤ t)

variable {x₁ x₂ x₁' x₂' : ∀ i, X i}

/-- A factor that does not touch the middle of the ball does not see the change. -/
theorem eq_of_not_touch (hP : LogPair C cl ψ ψ' rd) {s : ℝ} (hm : Moves C c s x₁ x₂) {a : A}
    (h : ¬ Touch C c s (rd a)) (u : ∀ i : ↥(C.fine c), X i) :
    ψ a (updateFinset x₂ (C.fine c) u) = ψ a (updateFinset x₁ (C.fine c) u) := by
  refine hP.read fun i hi ↦ ?_
  by_cases hiF : i ∈ C.fine c
  · rw [glue_mem x₂ u hiF, glue_mem x₁ u hiF]
  · rw [updateFinset_off x₂ u hiF, updateFinset_off x₁ u hiF]
    rcases hm i with h1 | ⟨h1, h2⟩
    · exact h1
    · exact (h ⟨i, hi, h1, h2⟩).elim

/-- THE DRIFT IS THE SAME IN BOTH LAWS: it reads only cells within the ball, where the two outside
fields and the two sets of factors agree. -/
theorem drift_eq (hC : C.Sits) (hN : Numbers C t θ K N J n) (hc : Off C c)
    (hP : LogPair C cl ψ ψ' rd) (hs₁ : Same C cl c x₁ x₁') (hs₂ : Same C cl c x₂ x₂')
    (hm : Moves C c (t (C.lev c)) x₁ x₂) (hm' : Moves C c (t (C.lev c)) x₁' x₂')
    (u : ∀ i : ↥(C.fine c), X i) : drift C c ψ' x₁' x₂' u = drift C c ψ x₁ x₂ u := by
  unfold drift
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : Touch C c (t (C.lev c)) (rd a)
  · have h1 := eq_of_touch hC hN hc hP h
    have h2 : ψ a (updateFinset x₂ (C.fine c) u) = ψ a (updateFinset x₂' (C.fine c) u) :=
      hP.read fun i hi ↦ hs₂.glue hC u (dist_le_of_touch hC hN hP h hi)
    have h3 : ψ a (updateFinset x₁ (C.fine c) u) = ψ a (updateFinset x₁' (C.fine c) u) :=
      hP.read fun i hi ↦ hs₁.glue hC u (dist_le_of_touch hC hN hP h hi)
    rw [h2, h3, h1]
  · rw [eq_of_not_touch hP hm h u, eq_of_not_touch hP.symm hm' h u, sub_self, sub_self]

open scoped Classical in
/-- The finer cells that the drift reads. -/
def driftReads (C : Cells δ) (c : δ) (t : ℝ) (rd : A → Finset δ) : Finset ↥(C.fine c) :=
  Finset.univ.filter fun i ↦ ∃ a, Touch C c t (rd a) ∧ (i : δ) ∈ rd a

theorem mem_driftReads {s : ℝ} {i : ↥(C.fine c)} :
    i ∈ driftReads C c s rd ↔ ∃ a, Touch C c s (rd a) ∧ (i : δ) ∈ rd a := by
  simp [driftReads]

theorem drift_congr (hP : LogPair C cl ψ ψ' rd) {s : ℝ} (hm : Moves C c s x₁ x₂)
    {u v : ∀ i : ↥(C.fine c), X i} (h : ∀ i ∈ driftReads C c s rd, u i = v i) :
    drift C c ψ x₁ x₂ u = drift C c ψ x₁ x₂ v := by
  unfold drift
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : Touch C c s (rd a)
  · have h1 : ∀ x : ∀ i, X i, ψ a (updateFinset x (C.fine c) u) =
        ψ a (updateFinset x (C.fine c) v) := fun x ↦ hP.read fun i hi ↦ by
      by_cases hiF : i ∈ C.fine c
      · rw [glue_mem x u hiF, glue_mem x v hiF]
        exact h ⟨i, hiF⟩ (mem_driftReads.2 ⟨a, ha, hi⟩)
      · rw [updateFinset_off x u hiF, updateFinset_off x v hiF]
    rw [h1 x₂, h1 x₁]
  · rw [eq_of_not_touch hP hm ha u, eq_of_not_touch hP hm ha v, sub_self, sub_self]

/-- The drift reads finer cells within one width of the middle of the ball. -/
theorem dist_le_of_mem_driftReads (hC : C.Sits) (hP : LogPair C cl ψ ψ' rd) {s : ℝ}
    {i : ↥(C.fine c)} (h : i ∈ driftReads C c s rd) :
    dist (i : δ) c ≤ s + C.wide (C.lev c + 1) := by
  obtain ⟨a, ⟨j, hj, hl, hd⟩, hi⟩ := mem_driftReads.1 h
  have h1 := hP.pair.link a i hi j hj
  have h0 := (mem_fine.1 i.2).1
  have h2 := (hC.anti (show C.lev c + 1 ≤ max (C.lev (i : δ)) (C.lev j) from
    h0.trans_le (le_max_left _ _))).2.2
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c + 1)
  have h4 := dist_triangle (i : δ) j c
  unfold Link at h1
  linarith

theorem measurable_drift (hP : LogPair C cl ψ ψ' rd) (x₁ x₂ : ∀ i, X i) :
    Measurable (drift C c ψ x₁ x₂) := by
  have h : Measurable fun u : ∀ i : ↥(C.fine c), X i ↦
      ∑ a, (ψ a (updateFinset x₂ (C.fine c) u) - ψ a (updateFinset x₁ (C.fine c) u)) :=
    Finset.measurable_fun_sum _ fun a _ ↦
      ((measurable_of_expo (hP.pair.meas a)).comp measurable_updateFinset).sub
        ((measurable_of_expo (hP.pair.meas a)).comp measurable_updateFinset)
  exact h

variable {μ : ∀ i, Measure (X i)}

/-- The integrated weight at the second field, by the drift. -/
theorem finerLog_eq (ψ : A → (∀ i, X i) → ℝ) (x₁ x₂ : ∀ i, X i) :
    finerLog μ ψ (C.fine c) x₂ = Real.log (∫⁻ u, ENNReal.ofReal (Real.exp (drift C c ψ x₁ x₂ u)) *
      ∏ a, expo ψ a (updateFinset x₁ (C.fine c) u)
        ∂Measure.pi fun i : ↥(C.fine c) ↦ μ i).toReal := by
  have h : ∀ u : ∀ i : ↥(C.fine c), X i, ∏ a, expo ψ a (updateFinset x₂ (C.fine c) u) =
      ENNReal.ofReal (Real.exp (drift C c ψ x₁ x₂ u)) *
        ∏ a, expo ψ a (updateFinset x₁ (C.fine c) u) := fun u ↦ by
    rw [prod_expo, prod_expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    unfold drift
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  exact congrArg (fun r : ℝ≥0∞ ↦ Real.log r.toReal) (lintegral_congr h)

variable [∀ i, IsProbabilityMeasure (μ i)] {T : ℕ} {p q : ℕ → ℝ≥0∞}

/-- What is asked of the levels finer than the one of `c`: the two inputs of the exchange at the
cells off `B`, in both laws. -/
structure Finer (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (ψ ψ' : A → (∀ i, X i) → ℝ) (p q : ℕ → ℝ≥0∞) (i : ℕ) : Prop where
  rare : ∀ y, Off C y → i < C.lev y →
    RareHere C μ cl (fun z ↦ ∏ a, expo ψ a z) y (q (C.lev y))
  rare' : ∀ y, Off C y → i < C.lev y →
    RareHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) y (q (C.lev y))
  forgets : ∀ y, Off C y → i < C.lev y →
    ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ a z) (fun z ↦ ∏ a, expo ψ' a z) y (p (C.lev y))
  forgets' : ∀ y, Off C y → i < C.lev y →
    ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) (fun z ↦ ∏ a, expo ψ a z) y (p (C.lev y))

/-- **ONE SHORT STEP IN THE MIDDLE OF A BALL.** Let the values in the middle of the ball of `c`
change from `x₁` to `x₂`, for two outside fields that are equal and clean within the ball, and let
the drift be at most `η`. Then the change of the logarithm of the weight integrated over the finer
cells is the same for the two outside fields up to `(exp (2 η) - 1) E`, where `E` bounds the loss
of the exchange on the finer cells. -/
theorem step_le (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T) (hc : Off C c)
    (hP : LogPair C cl ψ ψ' rd) (hN : Numbers C t θ K N J n) (hp : ∀ i, p i ≤ θ i ^ 3)
    (hq : ∀ i, q i ≤ θ i ^ 3) (hF : Finer C μ cl ψ ψ' p q (C.lev c))
    (hs₁ : Same C cl c x₁ x₁') (hs₂ : Same C cl c x₂ x₂') (hm : Moves C c (t (C.lev c)) x₁ x₂)
    (hm' : Moves C c (t (C.lev c)) x₁' x₂') {η E : ℝ} (hη : 0 < η)
    (hb : ∀ u, |drift C c ψ x₁ x₂ u| ≤ η) (hE : 0 ≤ E)
    (hJ : loss θ N J n (C.lev c) ≤ ENNReal.ofReal E) :
    |(finerLog μ ψ (C.fine c) x₂ - finerLog μ ψ (C.fine c) x₁) -
      (finerLog μ ψ' (C.fine c) x₂' - finerLog μ ψ' (C.fine c) x₁')| ≤
        (Real.exp (2 * η) - 1) * E := by
  have hd := measurable_drift (c := c) hP x₁ x₂
  have hd' : drift C c ψ' x₁' x₂' = drift C c ψ x₁ x₂ :=
    funext fun u ↦ drift_eq hC hN hc hP hs₁ hs₂ hm hm' u
  have hw := hP.pair.weight
  have hw' := hP.pair.weight'
  have hf : Measurable fun u ↦ ENNReal.ofReal (squash η (drift C c ψ x₁ x₂ u)) :=
    ((((Real.measurable_exp.comp hd).sub_const _).div_const _)).ennreal_ofReal
  obtain ⟨k1, k2⟩ := exchange_around (t := t (C.lev c)) (n := n (C.lev c)) (K := K) (N := N)
    (J := J (C.lev c)) (rf := driftReads C c (t (C.lev c)) rd) hC hS hT hc hP.pair hP.near hs₁
    hF.rare hF.rare' hF.forgets hF.forgets' (fun i _ ↦ hp i) (fun i _ ↦ hq i)
    (fun i _ ↦ hN.le_one i) hN.kids hN.mates (fun i _ ↦ hN.step i) (hN.marks c)
    (hN.steps (C.lev c)) hf (fun u ↦ ENNReal.ofReal_le_one.2 (squash_mem hη (hb u)).2)
    (fun u v huv ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal (squash η r)) (drift_congr hP hm huv))
    (fun i hi ↦ dist_le_of_mem_driftReads hC hP hi)
    (finer_ne_zero hw.measurable _ x₁) (finer_ne_zero hw'.measurable _ x₁')
  have e1 := finerLog_eq (μ := μ) (C := C) (c := c) ψ x₁ x₂
  have e2 := finerLog_eq (μ := μ) (C := C) (c := c) ψ' x₁' x₂'
  rw [hd'] at e2
  rw [e1, e2]
  exact abs_log_exp_mean_sub_le (weight_glue hw _ x₁).measurable (weight_glue hw' _ x₁').measurable
    (finer_ne_zero hw.measurable _ x₁) (lmarginal_ne_top_of_weight hw _ x₁)
    (finer_ne_zero hw'.measurable _ x₁') (lmarginal_ne_top_of_weight hw' _ x₁') hd hη hb hE
    (k1.trans (add_le_add le_rfl hJ)) (k2.trans (add_le_add le_rfl hJ))

end Step

/-! ## 4. The straight line between two points of a box, in charts -/

section Line

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

/-- The points of the line from `z` to `z'` in `m` equal steps. -/
def onLine (z z' : ι → ℝ) (m k : ℕ) (q : ι) : ℝ := z q + (k : ℝ) / m * (z' q - z q)

omit [Fintype ι] in
theorem onLine_zero (z z' : ι → ℝ) (m : ℕ) : onLine z z' m 0 = z := funext fun q ↦ by
  unfold onLine
  rw [Nat.cast_zero, zero_div, zero_mul, add_zero]

omit [Fintype ι] in
theorem onLine_last (z z' : ι → ℝ) {m : ℕ} (hm : 0 < m) : onLine z z' m m = z' :=
  funext fun q ↦ by
    unfold onLine
    rw [div_self (Nat.cast_pos.2 hm).ne', one_mul, add_sub_cancel]

omit [Fintype ι] in
theorem onLine_mem {z z' : ι → ℝ} (hz : z ∈ box a b) (hz' : z' ∈ box a b) {m k : ℕ} (hm : 0 < m)
    (hk : k ≤ m) : onLine z z' m k ∈ box a b := fun q ↦ by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg k) hm'.le
  have h1 : (k : ℝ) / m ≤ 1 := (div_le_one hm').2 (Nat.cast_le.2 hk)
  obtain ⟨a1, a2⟩ := hz q
  obtain ⟨b1, b2⟩ := hz' q
  unfold onLine
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a2)]

omit [Fintype ι] in
theorem onLine_of_eq {z z' : ι → ℝ} {q : ι} (h : z' q = z q) (m k : ℕ) :
    onLine z z' m k q = z q := by
  unfold onLine
  rw [h, sub_self, mul_zero, add_zero]

/-- One step of the line is short. -/
theorem norm_onLine_sub_le {z z' : ι → ℝ} (hz : z ∈ box a b) (hz' : z' ∈ box a b) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ q, b q - a q ≤ D) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖onLine z z' m (k + 1) - onLine z z' m k‖ ≤ D / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hD0 hm'.le)).2 fun q ↦ ?_
  have h1 : (onLine z z' m (k + 1) - onLine z z' m k) q = (z' q - z q) / m := by
    change onLine z z' m (k + 1) q - onLine z z' m k q = (z' q - z q) / m
    unfold onLine
    push_cast
    ring
  have h2 : |z' q - z q| ≤ D := by
    have h3 := hD q
    exact abs_le.2 ⟨by linarith [(hz q).2, (hz' q).1], by linarith [(hz q).1, (hz' q).2]⟩
  rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right h2 hm'.le

end Line

section Charts

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {cl : δ → Set (∀ i, X i)} {c : δ} {A : Type*}
  [Fintype A] {ψ ψ' : A → (∀ i, X i) → ℝ} {rd : A → Finset δ} {t : ℕ → ℝ} {θ : ℕ → ℝ≥0∞}
  {K N J n : ℕ → ℕ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {T : ℕ}
  {p q : ℕ → ℝ≥0∞} {Q : Finset δ} {x x' : ∀ i, X i} {κ : δ → Type*} [∀ i, Fintype (κ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The values of the charts and those at the finer cells are put in in either order. -/
theorem put_glue (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j))
    (y : ∀ i, X i) (z : Coord (C.ball c \ Q) κ → ℝ) (u : ∀ i : ↥(C.fine c), X i) :
    updateFinset (put Ch y z) (C.fine c) u = put Ch (updateFinset y (C.fine c) u) z := by
  funext i
  by_cases hi : i ∈ C.fine c
  · have h1 : i ∉ C.ball c \ Q := fun h ↦ by
      have h2 := (mem_ball.1 (Finset.mem_sdiff.1 h).1).1
      have h3 := (mem_fine.1 hi).1
      omega
    rw [glue_mem _ u hi, put_off Ch _ h1, glue_mem _ u hi]
  · rw [updateFinset_off _ u hi]
    by_cases h1 : i ∈ C.ball c \ Q
    · exact (put_mem Ch y ⟨i, h1⟩).trans (put_mem Ch _ ⟨i, h1⟩).symm
    · rw [put_off Ch _ h1, put_off Ch _ h1, updateFinset_off _ u hi]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- With clean values of the charts in the ball the two outside fields are equal and clean there. -/
theorem same_put (hC : C.Sits) (hread : ∀ j, ReadOff (C.reads j) (cl j))
    (hx : ∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i)
    (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j))
    {z : Coord (C.ball c \ Q) κ → ℝ} (hz : z ∈ box (lower Ch) (upper Ch)) :
    Same C cl c (put Ch x z) (put Ch x' z) := by
  have hball : ∀ y : ∀ i, X i, (∀ i ∈ Q ∪ C.low c, x i = y i ∧ x ∈ cl i ∧ y ∈ cl i) →
      put Ch y z ∈ allClean cl (C.ball c) := fun y hy ↦
    (allClean_ball_iff hC hread hy fun i hi _ ↦ put_off Ch y hi).2 fun j ↦ put_mem_set Ch y hz j
  have hlow : ∀ y : ∀ i, X i, ∀ i ∈ C.low c, y ∈ cl i → put Ch y z ∈ cl i := fun y i hi hy ↦ by
    refine hread i y _ (fun k hk ↦ (put_off Ch y fun h ↦ ?_).symm) hy
    have h1 := (mem_ball.1 (Finset.mem_sdiff.1 h).1).1
    have h2 := (mem_low.1 hi).1
    rcases mem_reads.1 hk with h3 | ⟨h3, -⟩
    · rw [h3] at h1
      omega
    · omega
  have hxx : ∀ i ∈ Q ∪ C.low c, x i = x i ∧ x ∈ cl i ∧ x ∈ cl i := fun i hi ↦
    ⟨rfl, (hx i hi).2.1, (hx i hi).2.1⟩
  intro i hi
  have he : put Ch x z i = put Ch x' z i := by
    by_cases h1 : i ∈ C.ball c \ Q
    · exact (put_mem Ch x ⟨i, h1⟩).trans (put_mem Ch x' ⟨i, h1⟩).symm
    · rw [put_off Ch x h1, put_off Ch x' h1]
      refine (hx i ?_).1
      rcases Finset.mem_union.1 hi with h2 | h2
      · refine Finset.mem_union_left _ ?_
        by_contra h3
        exact h1 (Finset.mem_sdiff.2 ⟨h2, h3⟩)
      · exact Finset.mem_union_right _ h2
  rcases Finset.mem_union.1 hi with h2 | h2
  · exact ⟨he, hball x hxx i h2, hball x' hx i h2⟩
  · have h3 := hx i (Finset.mem_union_right _ h2)
    exact ⟨he, hlow x i h2 h3.2.1, hlow x' i h2 h3.2.2⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Two points that agree at the coordinates of the rim give fields that differ in the middle. -/
theorem moves_put (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j))
    (y : ∀ i, X i) {s : ℝ} {z z' : Coord (C.ball c \ Q) κ → ℝ}
    (h : ∀ k, s < dist (k.1 : δ) c → z' k = z k) : Moves C c s (put Ch y z) (put Ch y z') := by
  intro i
  by_cases h1 : i ∈ C.ball c \ Q
  · by_cases h2 : dist i c ≤ s
    · exact Or.inr ⟨(mem_ball.1 (Finset.mem_sdiff.1 h1).1).1, h2⟩
    · left
      refine (put_mem Ch y ⟨i, h1⟩).trans (Eq.trans ?_ (put_mem Ch y ⟨i, h1⟩).symm)
      exact congrArg (Ch ⟨i, h1⟩).χ (funext fun k ↦ h ⟨⟨i, h1⟩, k⟩ (not_le.1 h2))
  · left
    rw [put_off Ch y h1, put_off Ch y h1]

/-- The logarithm of the weight in the charts of a ball changes at most by `Λ` times the length of a
step, whatever the other cells are. -/
def LogLipschitz (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j))
    (ψ : A → (∀ i, X i) → ℝ) (Λ : ℝ) : Prop :=
  ∀ y : ∀ i, X i, ∀ z ∈ box (lower Ch) (upper Ch), ∀ z' ∈ box (lower Ch) (upper Ch),
    |∑ a, (ψ a (put Ch y z') - ψ a (put Ch y z))| ≤ Λ * ‖z' - z‖

/-- **THE MIDDLE OF A BALL FORGETS WHAT IS BEYOND THE BALL, IN THE WEIGHT OF THE FINER CELLS.** Let
two points of the box of the charts agree at the coordinates of the rim. The change of the
logarithm of the weight integrated over the finer cells between them is the same for two outside
fields and the two laws up to `4 Λ D E`, with the constant `Λ` of the logarithm of the weight, the
largest side `D` of the box and the loss `E` of the exchange on the finer cells. -/
theorem mixed_le (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T) (hc : Off C c)
    (hP : LogPair C cl ψ ψ' rd) (hN : Numbers C t θ K N J n) (hp : ∀ i, p i ≤ θ i ^ 3)
    (hq : ∀ i, q i ≤ θ i ^ 3) (hF : Finer C μ cl ψ ψ' p q (C.lev c))
    (hx : ∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i)
    (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j)) {Λ D E : ℝ}
    (hΛ : 0 < Λ) (hD0 : 0 < D) (hD : ∀ k, upper Ch k - lower Ch k ≤ D)
    (hlip : LogLipschitz Ch ψ Λ) (hE : 0 ≤ E) (hJ : loss θ N J n (C.lev c) ≤ ENNReal.ofReal E)
    {z z' : Coord (C.ball c \ Q) κ → ℝ} (hz : z ∈ box (lower Ch) (upper Ch))
    (hz' : z' ∈ box (lower Ch) (upper Ch))
    (hrim : ∀ k, t (C.lev c) < dist (k.1 : δ) c → z' k = z k) :
    |(finerLog μ ψ (C.fine c) (put Ch x z') - finerLog μ ψ (C.fine c) (put Ch x z)) -
      (finerLog μ ψ' (C.fine c) (put Ch x' z') - finerLog μ ψ' (C.fine c) (put Ch x' z))| ≤
        4 * (Λ * D) * E := by
  obtain ⟨m, hm, hm2⟩ : ∃ m : ℕ, 0 < m ∧ 2 * (Λ * D) ≤ m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * (Λ * D))
    exact ⟨m + 1, Nat.succ_pos m, by
      push_cast
      linarith⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hΛD : 0 < Λ * D := mul_pos hΛ hD0
  have hη : 0 < Λ * D / m := div_pos hΛD hm'
  have hbox : ∀ k ≤ m, onLine z z' m k ∈ box (lower Ch) (upper Ch) := fun k hk ↦
    onLine_mem hz hz' hm hk
  have hstep : ∀ k < m,
      |(finerLog μ ψ (C.fine c) (put Ch x (onLine z z' m (k + 1))) -
          finerLog μ ψ (C.fine c) (put Ch x (onLine z z' m k))) -
        (finerLog μ ψ' (C.fine c) (put Ch x' (onLine z z' m (k + 1))) -
          finerLog μ ψ' (C.fine c) (put Ch x' (onLine z z' m k)))| ≤
        (Real.exp (2 * (Λ * D / m)) - 1) * E := by
    intro k hk
    have hr : ∀ j : Coord (C.ball c \ Q) κ, t (C.lev c) < dist (j.1 : δ) c →
        onLine z z' m (k + 1) j = onLine z z' m k j := fun j hj ↦ by
      rw [onLine_of_eq (hrim j hj), onLine_of_eq (hrim j hj)]
    refine step_le hC hS hT hc hP hN hp hq hF
      (same_put hC hP.pair.clean_read hx Ch (hbox k hk.le))
      (same_put hC hP.pair.clean_read hx Ch (hbox (k + 1) hk)) (moves_put Ch x hr)
      (moves_put Ch x' hr) hη (fun u ↦ ?_) hE hJ
    unfold drift
    rw [put_glue, put_glue]
    refine (hlip _ _ (hbox k hk.le) _ (hbox (k + 1) hk)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (norm_onLine_sub_le hz hz' hD0.le hD hm k) hΛ.le
  have h := abs_chain_le (L := fun k ↦ finerLog μ ψ (C.fine c) (put Ch x (onLine z z' m k)))
    (L' := fun k ↦ finerLog μ ψ' (C.fine c) (put Ch x' (onLine z z' m k))) m hstep
  rw [onLine_zero, onLine_last z z' hm] at h
  refine h.trans ?_
  have h1 : |2 * (Λ * D / m)| ≤ 1 := by
    rw [abs_of_pos (mul_pos two_pos hη), ← mul_div_assoc]
    exact (div_le_one hm').2 hm2
  have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_le h1)
  rw [abs_of_pos (mul_pos two_pos hη)] at h2
  have h3 : (m : ℝ) * (2 * (2 * (Λ * D / m))) = 4 * (Λ * D) := by
    have h4 : (m : ℝ) * (Λ * D / m) = Λ * D := mul_div_cancel₀ _ hm'.ne'
    linear_combination 4 * h4
  calc (m : ℝ) * ((Real.exp (2 * (Λ * D / m)) - 1) * E)
      ≤ m * ((2 * (2 * (Λ * D / m))) * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hE) hm'.le
    _ = 4 * (Λ * D) * E := by rw [← mul_assoc, h3]

/-- The logarithm of the integrated weight is continuous in the charts, as the logarithm of the
weight has a constant that does not depend on the finer cells. -/
theorem abs_finerLog_sub_le (hw : Weight fun y : ∀ i, X i ↦ ∏ a, expo ψ a y)
    (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j)) {Λ : ℝ}
    (hlip : LogLipschitz Ch ψ Λ) (y : ∀ i, X i) {z z' : Coord (C.ball c \ Q) κ → ℝ}
    (hz : z ∈ box (lower Ch) (upper Ch)) (hz' : z' ∈ box (lower Ch) (upper Ch)) :
    |finerLog μ ψ (C.fine c) (put Ch y z') - finerLog μ ψ (C.fine c) (put Ch y z)| ≤
      Λ * ‖z' - z‖ := by
  have key : ∀ z ∈ box (lower Ch) (upper Ch), ∀ z' ∈ box (lower Ch) (upper Ch),
      finerLog μ ψ (C.fine c) (put Ch y z') ≤
        Λ * ‖z' - z‖ + finerLog μ ψ (C.fine c) (put Ch y z) := by
    intro z hz z' hz'
    have h1 : (∫⋯∫⁻_(C.fine c), (fun y ↦ ∏ a, expo ψ a y) ∂μ) (put Ch y z') ≤
        ENNReal.ofReal (Real.exp (Λ * ‖z' - z‖)) *
          (∫⋯∫⁻_(C.fine c), (fun y ↦ ∏ a, expo ψ a y) ∂μ) (put Ch y z) := by
      have h2 : ∀ u : ∀ i : ↥(C.fine c), X i,
          ∏ a, expo ψ a (updateFinset (put Ch y z') (C.fine c) u) ≤
            ENNReal.ofReal (Real.exp (Λ * ‖z' - z‖)) *
              ∏ a, expo ψ a (updateFinset (put Ch y z) (C.fine c) u) := fun u ↦ by
        rw [prod_expo, prod_expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h3 := (le_abs_self _).trans (hlip (updateFinset y (C.fine c) u) z hz z' hz')
        rw [Finset.sum_sub_distrib, ← put_glue, ← put_glue] at h3
        linarith
      refine (lintegral_mono fun u ↦ h2 u).trans_eq ?_
      exact lintegral_const_mul _ (weight_glue hw _ _).measurable
    have h4 := finer_ne_zero (μ := μ) hw.measurable (C.fine c) (put Ch y z)
    have h5 := lmarginal_ne_top_of_weight (μ := μ) hw (C.fine c) (put Ch y z)
    have h6 := finer_ne_zero (μ := μ) hw.measurable (C.fine c) (put Ch y z')
    have h7 := lmarginal_ne_top_of_weight (μ := μ) hw (C.fine c) (put Ch y z')
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h5) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h8
    have h9 := Real.log_le_log (ENNReal.toReal_pos h6 h7) h8
    rw [Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h4 h5).ne', Real.log_exp] at h9
    exact h9
  have h1 := key z hz z' hz'
  have h2 := key z' hz' z hz
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Charts

end

end Aperanton.FinerWeightInTheMiddleOfABall4D
