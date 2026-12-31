/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.TheFinestFieldOfATowerOfBlockStepsHasWilsonsLaw4D
import Aperanton.TheNumbersOfTheExchangeOnATowerFitForSidesThatGrowSlowly4D
/-!
# The effective weight of a tower of SU(2) over Wilson's weight splits from two rates in one ball

Namespace `Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D`.

## What it binds

The exchange on a tower with all numbers (root 3100) and Wilson's law as the law of the finest field
of a tower (root 3101), at the group SU(2) and Wilson's character, the real trace. The reference
values, the clean sets and the charts are those of root 3098; the frames of a fine site are pulled
to the unit by the exponential of a sum of traces with any numbers `b` at the seats (`tracePull`).

## What it proves

1. THE CONSTANTS OF SU(2) (`lieDim_su2_le`, `chartSlope_su2_le`, `smallSide_su2`): the constant of
   the exponential charts for the real trace is at most six, and boxes with half sides of at most a
   third of the radius of the chart are admitted.
2. THE EFFECTIVE WEIGHT SPLITS (`su2_effWeight_exchange`). The mixed difference of the logarithm of
   the effective weight, for a change next to `A` and a change next to `B`, is at most
   `32 π a₀ |A| ^ 2 L₀ ^ (-(4 D + 9) (n₀ + 1))` if `A` and `B` are farther apart than
   `75 w₀ (n₀ + 1) + 78 w₀` links of the coarsest lattice. The radius of a step is at most the power
   `D` of its side, for any fixed `D`.
3. WHAT THIS WEIGHT IS (`su2_integral_effWeight`, `su2_swapDefect4D_eq_effWeight`): its integral is
   Wilson's partition function of the finest torus, and the defect of the free energy at the side
   `n L 0 L 1 ... L (T - 1)` is read from the effective weights of two coarsest tori.

## The use

What the exchange still asks of SU(2) is stated in item 2 for the actual law, with rates: over one
coarsest field a ball of two spacings is rough with a chance of at most `L i ^ (-(24 D + 51))`, over
every clean outside of its surroundings of three spacings, and its effective potential has a twisted
gap with an error of at most a fourth of this.

## The proof

The Lie algebra of SU(2) lies in the eight real dimensions of the complex matrices with two rows, so
the constant of the charts is at most `sqrt 2 * (3 / 2) * sqrt 8`. The real trace is a class
function with the constant `sqrt 2` in the distance of matrices, and arcs of great circles are its
short paths.

## The row

Root 3100 is for closed groups of unitary matrices with a class function and any weight for the
turns of the sites. Here all of this is supplied for SU(2).

## The constants at the values the hypotheses force

For the couplings of a tower the slope of a step is at most `10 ^ 3` times the largest sharpness of
this step and the next, and `24 β` at the last step. The condition on the half sides asks this times
`6 ρ` to be at most `L ^ (L / 150 - 3)`, at least the seventh power of the side: `10 ^ 22` for the
side 1500.

## The controls

`A` and `B` close: nothing is claimed. The number of the steps and the coupling do not enter the
bound. The forged claim has the number one in the place of six in item 1.

## The names it supplies

`trace2`; `lieDim_su2_le`; `chartSlope_su2_le`; `smallSide_su2`; `matrixSets`;
`borelSpace_matrixSets`; `tracePull`; `continuous_seatExp_trace2`; `tracePull_weight`;
`su2_effWeight_exchange`; `su2_integral_effWeight`; `su2_swapDefect4D_eq_effWeight`.

## The domain of the statements

SU(2) on tori of four dimensions, every coupling and every number of steps, sides of at least 1500
that do not fall. The two properties of the law in one ball are hypotheses of item 2.
-/

set_option autoImplicit false

namespace Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
  (frobNorm_one)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D
open Aperanton.EffectiveWeightOfATowerInAnyGauge4D
open Aperanton.SecondInputFromTheFinestLevelDown4D
open Aperanton.EffectiveWeightOfATowerFromBowls4D
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D
open Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D
open Aperanton.NumbersOfTheStepsFit4D
open Aperanton.FinestFieldOfATowerHasWilsonsLaw4D

noncomputable section

/-! ## 1. The constants of SU(2) -/

section Constants

/-- Wilson's character of SU(2), the real trace. -/
abbrev trace2 : SU2Group → ℝ := charPlaq SU2Group su2FundRep

/-- The Lie algebra is a space of complex matrices with two rows and two columns. -/
theorem lieDim_su2_le : lieDimSubgroup su2Subgroup isClosed_su2Subgroup ≤ 8 := by
  have h : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 2 * 2 * 2 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex, Fintype.card_fin]
  exact (Submodule.finrank_le _).trans (le_of_eq h)

/-- THE CONSTANT OF THE CHARTS for Wilson's character is at most six. -/
theorem chartSlope_su2_le :
    chartSlope isClosed_su2Subgroup (frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 6 := by
  have h0 : (lieDimSubgroup su2Subgroup isClosed_su2Subgroup : ℝ) ≤ 8 := by
    exact_mod_cast lieDim_su2_le
  have h1 := Real.sqrt_le_sqrt h0
  have h2 : Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt 8 = 4 := by
    have h3 : ((2 : ℕ) : ℝ) * 8 = 4 ^ 2 := by norm_num
    rw [← Real.sqrt_mul (Nat.cast_nonneg 2), h3, Real.sqrt_sq (by norm_num)]
  unfold chartSlope
  rw [frobNorm_one]
  calc Real.sqrt ((2 : ℕ) : ℝ) *
        (3 / 2 * Real.sqrt (lieDimSubgroup su2Subgroup isClosed_su2Subgroup)) ≤
        Real.sqrt ((2 : ℕ) : ℝ) * (3 / 2 * Real.sqrt 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.sqrt_nonneg _)
    _ = 3 / 2 * (Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt 8) := by ring
    _ = 6 := by
        rw [h2]
        norm_num

/-- Boxes with half sides of at most a third of the radius of the chart. -/
theorem smallSide_su2 {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ haarChartRadius su2Subgroup isClosed_su2Subgroup / 3) :
    SmallSide su2Subgroup isClosed_su2Subgroup ρ := by
  have hr := haarChartRadius_pos su2Subgroup isClosed_su2Subgroup
  have h2 : (lieDimSubgroup su2Subgroup isClosed_su2Subgroup : ℝ) ≤ 8 := by
    exact_mod_cast lieDim_su2_le
  have h3 := pow_le_pow_left₀ h0.le h1 2
  refine ⟨h0, (mul_le_mul h2 h3 (sq_nonneg _) (by norm_num)).trans_lt ?_⟩
  have h4 := pow_pos hr 2
  have h5 : 8 * (haarChartRadius su2Subgroup isClosed_su2Subgroup / 3) ^ 2 =
      8 / 9 * haarChartRadius su2Subgroup isClosed_su2Subgroup ^ 2 := by ring
  rw [h5]
  linarith

/-- The measurable sets that a group of unitary matrices has as a set of matrices. -/
abbrev matrixSets {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) : MeasurableSpace H :=
  inferInstance

theorem borelSpace_matrixSets {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) :
    @BorelSpace H _ (matrixSets H) := inferInstance

/-- THE PULL OF THE FRAMES OF A SITE TO THE UNIT, with the numbers `b` at the seats: the exponential
of the sum of `b o` times the trace of the frame at the seat `o`, divided by its mean over all turns
of the site; here its negative logarithm. -/
def tracePull (b : Seat → ℝ) : (Seat → su2Subgroup) → ℝ := turnLog (seatExp trace2 b)

theorem continuous_seatExp_trace2 (b : Seat → ℝ) :
    Continuous (seatExp trace2 b : (Seat → su2Subgroup) → ℝ) := by
  unfold seatExp
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun o _ ↦
    continuous_const.mul ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_apply o)))

/-- The pull is a weight for the turns of a site, for the measurable sets of matrices. -/
theorem tracePull_weight (b : Seat → ℝ) : Continuous (tracePull b) ∧
    @TurnWeight su2Subgroup _ _ _ _ (matrixSets su2Subgroup) (borelSpace_matrixSets su2Subgroup)
      fun t ↦ ENNReal.ofReal (Real.exp (-tracePull b t)) :=
  turnLog_weight (H := su2Subgroup) (f := seatExp trace2 b) (continuous_seatExp_trace2 b)
    fun _ ↦ Real.exp_pos _

end Constants

/-! ## 2. The effective weight of the coarsest field -/

section Exchange

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {ρ : ℕ → ℝ} {D : ℕ} {w : ℕ → ℕ} {A B : Finset (Site4D (side N L 0))}

/-- **SU(2) WITH WILSON'S WEIGHT: THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN
LAYER, FROM TWO RATES FOR ONE LAW IN ONE BALL.** `T` block steps with random frames over Wilson's
weight at the coupling `β`, with sides `L i ≥ 1500` that do not fall and radii of `w i` blocks,
`w i` at most the power `D` of the side. The boxes have half sides `ρ i` of at most a third of the
radius of the exponential chart. The slope of the logarithm of the weight at the step `i` times
`6 ρ i` is at most the power `L i / 150 - 3` of the side. The frames of a fine site are pulled to
the unit with any numbers `b`. Four coarsest fields agree off `A` and `B`, where they are one field
`V₀₀`. For every pair of coarsest fields that are `V₀₀` there and differ from each other only next
to `B` let there be common reference values for which, over each of the two fields,
* a ball with the radius of two spacings is rough with a chance of at most
  `L i ^ (-(24 D + 51))`, over every outside of its surroundings of three spacings that is clean
  next to it;
* its effective potential has a twisted gap between its middle cell and the cells beyond one
  spacing, with an error of at most `L i ^ (-(24 D + 51)) / 4`.
Then the mixed difference of the logarithm of the effective weight is at most
`32 π a₀ |A| ^ 2 L₀ ^ (-(4 D + 9) (n₀ + 1))`, if `A` and `B` are farther apart than
`75 w₀ (n₀ + 1) + 78 w₀` links of the coarsest lattice. Neither `β` nor the number of the steps
enters the bound. -/
theorem su2_effWeight_exchange (h : SlowSides D L w) (β : ℝ) {m a : ℕ → ℝ} (hm : ∀ j, 0 < m j)
    (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a 0) (h0 : ∀ j, 0 < ρ j)
    (h1 : ∀ j, ρ j ≤ haarChartRadius su2Subgroup isClosed_su2Subgroup / 3)
    (b : (j : ℕ) → Site4D (side N L (j + 1)) → Seat → ℝ) (hT : 0 < T)
    (hroom : ∀ i, weightSlope T β m a i * 6 * ρ i ≤ (L i : ℝ) ^ strides L i)
    (hA : A.Nonempty) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → SU2Group}
    (hV : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (hV' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (hW : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (hW' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ)
    (hin : ∀ W W' : Link4D (side N L 0) → SU2Group, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → su2Subgroup) → Seat → su2Subgroup)
        (hp : Reference (siteTower (radii L w) A B 2 3) p)
        (hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
          ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J),
          RareAndCurved (fun j ↦ smallSide_su2 (h0 j) (h1 j))
              (fun j z ↦ (tracePull_weight (b j z)).1) hp hJ trace2 β m a W
              (spacing L (radii L w)) (gapError D L) (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3) ∧
            RareAndCurved (fun j ↦ smallSide_su2 (h0 j) (h1 j))
              (fun j z ↦ (tracePull_weight (b j z)).1) hp hJ trace2 β m a W'
              (spacing L (radii L w)) (gapError D L) (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3)) {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, ((n₀ : ℝ) + 1) * (75 * w 0) + 78 * w 0 <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight trace2 β m a T V₁₁) - Real.log (effWeight trace2 β m a T V₁₀) -
      Real.log (effWeight trace2 β m a T V₀₁) + Real.log (effWeight trace2 β m a T V₀₀)| ≤
        16 * (a 0 * (2 * Real.pi) * A.card) *
          (A.card * ((L 0 : ℝ) ^ ((4 * D + 9) * (n₀ + 1)))⁻¹) := by
  have key : ∀ (ms : MeasurableSpace SU2Group) (_ : BorelSpace SU2Group),
      |Real.log (effWeight trace2 β m a T V₁₁) - Real.log (effWeight trace2 β m a T V₁₀) -
        Real.log (effWeight trace2 β m a T V₀₁) + Real.log (effWeight trace2 β m a T V₀₀)| ≤
          16 * (a 0 * (2 * Real.pi) * A.card) *
            (A.card * ((L 0 : ℝ) ^ ((4 * D + 9) * (n₀ + 1)))⁻¹) := by
    intro ms hb
    have e : ms = matrixSets su2Subgroup :=
      hb.measurable_eq.trans (borelSpace_matrixSets su2Subgroup).measurable_eq.symm
    subst e
    exact effWeight_exchange_of_slow_sides (H := su2Subgroup) (hc := isClosed_su2Subgroup)
      (u := fun j z ↦ tracePull (b j z)) h (continuous_charPlaq SU2Group su2FundRep)
      (fun g v ↦ charPlaq_conj SU2Group su2FundRep g v) (frobNorm_nonneg _) (by norm_num)
      chartSlope_su2_le (fun v v' ↦ abs_trace_sub_le v v') β hm ha ha₀
      (fun j ↦ smallSide_su2 (h0 j) (h1 j)) (fun j z ↦ (tracePull_weight (b j z)).1)
      (fun j z ↦ (tracePull_weight (b j z)).2) hT (mul_pos two_pos Real.pi_pos) su2_shortPaths
      hroom hA hV hV' hW hW' hin hAB
  exact key _ _

/-- The effective weight of the coarsest field is its density under Wilson's law of SU(2), up to the
partition function of the finest lattice. -/
theorem su2_integral_effWeight (β : ℝ) (m a : ℕ → ℝ) :
    ∫ V, effWeight trace2 β m a T V ∂linkHaar4D SU2Group (side N L 0) =
      wilsonPartition4D SU2Group trace2 β (side N L T) :=
  integral_effWeight (continuous_charPlaq SU2Group su2FundRep) β m a

/-- The defect of the free energy of SU(2) at the side `n L₀ L₁ ... L_(T-1)` is read from the
effective weights of two coarsest tori. -/
theorem su2_swapDefect4D_eq_effWeight {β : ℝ} (hβ : 0 ≤ β) (m a : ℕ → ℝ) (n : ℕ) [NeZero n] :
    swapDefect4D SU2Group trace2 β (n * scale L T) =
      2 * Real.log (∫ V, effWeight (N := boxHalf4D n) (L := L) trace2 β m a T V
        ∂linkHaar4D SU2Group (side (boxHalf4D n) L 0)) -
      Real.log (∫ V, effWeight (N := boxFull4D n) (L := L) trace2 β m a T V
        ∂linkHaar4D SU2Group (side (boxFull4D n) L 0)) :=
  swapDefect4D_eq_effWeight (continuous_charPlaq SU2Group su2FundRep) hβ m a n

end Exchange

end

end Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D
