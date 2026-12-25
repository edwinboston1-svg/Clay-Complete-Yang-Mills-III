/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D
import Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
import Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
import Aperanton.OneStepCubeInequality4D

/-!
# The excess at the large rungs with the stress field, from the laws of the cells of the rungs

Namespace `Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D`.

## What it binds

The three numbers of the excess at a rung as sums over the cells (`rungPairing_eq_sum`,
`rungStressPairing_eq_sum`, `rungStressThird_eq_sum`, root 2519); the excess over the pairs for
weighted sums over cells (`excess_of_cell_bounds`, `wsum2_ge`); the excess at the large rungs
as one statement (`StressExcessAtLargeRungs`, root 2489); the cell reflection as a permutation
of the cells (`cellRefl0Equiv`) and the sign of the cell integrals of a nonnegative test
function (`cellCoeffR_nonneg`).

## What it holds

1. THE NUMBERS OF THE CELLS OF A RUNG (`rungCell`, `rungCubePair`, `rungStressPair`,
   `rungTriple`). At the rung `m` of the two-loop schedule, with `Z` the scale of the rung:
   `rungCell x σ` is the cell integral of the symbol `x` over the cell `σ`; `rungCubePair σ τ`
   is `Z²` times the covariance of the cube fields of `σ` and `τ`; `rungStressPair σ τ` is `Z²`
   times the mean of the product of the stress fields `T₀₀` of `σ` and `τ`; `rungTriple σ τ ρ`
   is the third cumulant of the rescaled cube fields of `σ`, `τ` and `Z` times the stress
   field of `ρ`.
2. THE THREE NUMBERS OF A RUNG AS WEIGHTED SUMS (`rungPairing_eq_wsum`,
   `rungStressPairing_eq_wsum`, `rungStressThird_eq_wsum`, `sum_rungCell_refl`,
   `rungCell_nonneg`). With `θ` the reflection of the cells:
   `rungPairing x y = ∑ σ, rungCell x (θ σ) ∑ τ, rungCell y τ · rungCubePair σ τ`, the same for
   the stress pairing with `rungStressPair`, and
   `rungStressThird x₀ x₁ x₂ = ∑ ρ, rungCell x₂ ρ ∑ τ, rungCell x₁ (θ τ) ∑ σ, rungCell x₀ (θ σ)
   · rungTriple σ τ ρ`; the sum of the cell integrals over the reflected cells is the sum over
   the cells; a symbol with nonnegative real part has nonnegative cell integrals.
3. THE LAWS OF THE CELLS OF A RUNG (`RungCellLaws`). For three symbols, a constant `δ₄` and a
   rung `m`: there are scales `ua`, `ub`, `uc`, `w`, `P > 0`, a stiffness unit `α ≥ 0`, numbers
   `lam`, `κ`, `Fl ≥ 0`, `dl > 0`, `cf` and `δ'` with `Fl² = cf² α³`, `δ' uc² = κ`,
   `δ₄ ≤ δ' α² (W₀ W₁)²` for the totals `W₀`, `W₁` of the cell integrals of the first two
   symbols, a positive total of the third, nonnegative cell integrals of the three, and at the
   cells where the cell integrals do not vanish: the pair of two cube fields is nonnegative
   with `ua` (first symbol with itself) or `ub` (second with itself) times it at most `lam α`;
   `uc` times the pair is at most `lam α` in absolute value (first with second, both orders);
   the pair of two stress fields is at least `dl` and `w` times it at most `10 α` (third with
   itself); `Fl ≤ 2 P` times the triple; and
   `40 P² (κ ua ub + lam² (ua ub + uc²)) ≤ cf² ua ub uc² w`.
4. THE EXCESS AT A RUNG (`rung_excess_of_cellLaws`). Under `RungCellLaws … δ₄ m` and
   `0 < ℓ_conf`: `0 < rungStressPairing x₂ m` and
   `(δ₄ + rungPairing x₀ x₀ m · rungPairing x₁ x₁ m + rungPairing x₀ x₁ m · rungPairing x₁ x₀ m)
   · rungStressPairing x₂ m ≤ rungStressThird x₀ x₁ x₂ m ²`.
5. THE EXCESS AT THE LARGE RUNGS (`stressExcessAtLargeRungs_of_cellLaws`). For three symbols
   supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, the first two at a
   positive distance from each other, and `δ₄ > 0`: if `RungCellLaws … δ₄ m` holds at every
   large rung `m`, then `StressExcessAtLargeRungs` holds.

## The constants at the values their hypotheses force

The statements hold no numeral beyond those of the excess over cells: the `10` of the pair of
the stress fields and the `40` of the comparison. The constant of the excess at a rung is
`δ' α² (W₀ W₁)²`; with `ua`, `ub`, `uc` the eighth powers of the least distances of the
supports in cells and `α` the constant of the pair law in the units of the rung, `δ' α²` is the
square of that constant over the sixteenth power of the distance of the mixed pairs.

## The controls

For symbols whose cell integrals vanish off one cell each, the three weighted sums of 2 have
one term each and 4 is the excess of the numbers of single cells (`scaled_excess`, root 2518).
With `δ₄ = 0` the statement 4 keeps its content: the pairs times the pair of the stress field
are at most the square of the third cumulant. The laws ask nothing at a pair or a triple of
cells with a vanishing cell integral.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451; the hypothesis
`StressExcessAtLargeRungs` of the end theorem of SU(2), root 2489): by 5 that hypothesis
follows from the laws of the cells of the large rungs for one triple of symbols, a statement
on pairs and triples of cells in the supports of the symbols alone.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D

noncomputable section

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D
  (rungPairing_eq_sum rungStressPairing_eq_sum rungStressThird_eq_sum)
open Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D (excess_of_cell_bounds wsum2_ge)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (StressExcessAtLargeRungs)
open Aperanton.OneStep4D (cellCoeffR_nonneg)

/-! ## Section 1. The numbers of the cells of a rung -/

/-- **The cell integral of a symbol at a rung.** -/
def rungCell (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym)
    (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : ℝ :=
  cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 σ

/-- **The pair of the cube fields of two cells of a rung**: the square of the scale of the
    rung times the covariance of the two cube fields. -/
def rungCubePair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : ℝ :=
  canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2 *
    cubeCubeCov G F.wilsonPlaq (β_sc m) σ τ

/-- **The pair of the stress fields of two cells of a rung**: the square of the scale of the
    rung times the mean of the product of the two stress fields `T₀₀`. -/
def rungStressPair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : ℝ :=
  canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2 *
    ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun U ↦ plaqStressTensorField F.wilsonPlaq 0 0 σ U *
        plaqStressTensorField F.wilsonPlaq 0 0 τ U)

/-- **The triple of two cube fields and a stress field of three cells of a rung**: the third
    cumulant of the rescaled cube fields of `σ`, `τ` and the scale of the rung times the
    stress field `T₀₀` of `ρ`. -/
def rungTriple {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (σ τ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : ℝ :=
  wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) σ)
    (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) τ)
    (fun V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
      plaqStressTensorField F.wilsonPlaq 0 0 ρ V)

/-- **THE PAIRING OF TWO SYMBOLS AT A RUNG AS A WEIGHTED SUM OVER THE CELLS.** -/
theorem rungPairing_eq_wsum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x y : Sym) :
    rungPairing F ℓ_conf M₁ K β_sc x y m =
      ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        rungCell ℓ_conf M₁ K m x (cellRefl0 σ) *
          ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            rungCell ℓ_conf M₁ K m y τ * rungCubePair F ℓ_conf M₁ K β_sc m σ τ := by
  rw [rungPairing_eq_sum F hℓ M₁ K β_sc m x y]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  unfold rungCell rungCubePair
  ring

/-- **THE PAIRING OF THE STRESS FIELD OF A SYMBOL WITH ITSELF AT A RUNG AS A WEIGHTED SUM OVER
    THE CELLS.** -/
theorem rungStressPairing_eq_wsum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : Sym) :
    rungStressPairing F ℓ_conf M₁ K β_sc x m =
      ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        rungCell ℓ_conf M₁ K m x (cellRefl0 σ) *
          ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            rungCell ℓ_conf M₁ K m x τ * rungStressPair F ℓ_conf M₁ K β_sc m σ τ := by
  rw [rungStressPairing_eq_sum F hℓ M₁ K β_sc m x]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  unfold rungCell rungStressPair
  ring

/-- **THE THIRD CUMULANT OF THE REFLECTED PAIR WITH THE STRESS FIELD AT A RUNG AS A WEIGHTED
    SUM OVER THE CELLS.** -/
theorem rungStressThird_eq_wsum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ x₂ : Sym) :
    rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      ∑ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        rungCell ℓ_conf M₁ K m x₂ ρ *
          ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            rungCell ℓ_conf M₁ K m x₁ (cellRefl0 τ) *
              ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
                rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ) *
                  rungTriple F ℓ_conf M₁ K β_sc m σ τ ρ :=
  (rungStressThird_eq_sum F hℓ M₁ K β_sc m x₀ x₁ x₂).trans rfl

/-- The sum of the cell integrals of a symbol over the reflected cells is the sum over the
    cells. -/
theorem sum_rungCell_refl (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym) :
    ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x (cellRefl0 σ) =
      ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x σ :=
  Equiv.sum_comp cellRefl0Equiv (rungCell ℓ_conf M₁ K m x)

/-- A symbol with nonnegative real part has nonnegative cell integrals at every rung. -/
theorem rungCell_nonneg (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : 0 ≤ rungCell ℓ_conf M₁ K m x σ :=
  cellCoeffR_nonneg (twoLoopSpacing ℓ_conf M₁ m) x.1 hre σ

/-! ## Section 2. The laws of the cells of a rung and the excess at the rung -/

/-- **THE LAWS OF THE CELLS OF A RUNG**, for three symbols and a constant `δ₄`: scales, a
    stiffness unit and numbers with `Fl² = cf² α³`, `δ' uc² = κ`, `δ₄ ≤ δ' α² (W₀ W₁)²`, a
    positive total of the cell integrals of the third symbol, nonnegative cell integrals, the
    bounds of the pairs of cube fields, of the pairs of stress fields and of the triples at the
    cells where the cell integrals do not vanish, and the comparison of the scales. -/
def RungCellLaws {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x₀ x₁ x₂ : Sym) (δ₄ : ℝ)
    (m : ℕ) : Prop :=
  ∃ δ' κ lam α cf ua ub uc w P Fl dl : ℝ,
    0 < ua ∧ 0 < ub ∧ 0 < uc ∧ 0 < w ∧ 0 < P ∧ 0 ≤ α ∧ 0 ≤ lam ∧ 0 ≤ κ ∧ 0 ≤ Fl ∧ 0 < dl ∧
    Fl ^ 2 = cf ^ 2 * α ^ 3 ∧ δ' * uc ^ 2 = κ ∧
    δ₄ ≤ δ' * α ^ 2 *
      ((∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₀ σ) *
        ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₁ σ) ^ 2 ∧
    (0 < ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₂ σ) ∧
    (∀ σ, 0 ≤ rungCell ℓ_conf M₁ K m x₀ σ) ∧ (∀ σ, 0 ≤ rungCell ℓ_conf M₁ K m x₁ σ) ∧
    (∀ σ, 0 ≤ rungCell ℓ_conf M₁ K m x₂ σ) ∧
    (∀ σ τ, rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ) ≠ 0 → rungCell ℓ_conf M₁ K m x₀ τ ≠ 0 →
      0 ≤ rungCubePair F ℓ_conf M₁ K β_sc m σ τ ∧
        ua * rungCubePair F ℓ_conf M₁ K β_sc m σ τ ≤ lam * α) ∧
    (∀ σ τ, rungCell ℓ_conf M₁ K m x₁ (cellRefl0 σ) ≠ 0 → rungCell ℓ_conf M₁ K m x₁ τ ≠ 0 →
      0 ≤ rungCubePair F ℓ_conf M₁ K β_sc m σ τ ∧
        ub * rungCubePair F ℓ_conf M₁ K β_sc m σ τ ≤ lam * α) ∧
    (∀ σ τ, rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ) ≠ 0 → rungCell ℓ_conf M₁ K m x₁ τ ≠ 0 →
      |uc * rungCubePair F ℓ_conf M₁ K β_sc m σ τ| ≤ lam * α) ∧
    (∀ σ τ, rungCell ℓ_conf M₁ K m x₁ (cellRefl0 σ) ≠ 0 → rungCell ℓ_conf M₁ K m x₀ τ ≠ 0 →
      |uc * rungCubePair F ℓ_conf M₁ K β_sc m σ τ| ≤ lam * α) ∧
    (∀ σ τ, rungCell ℓ_conf M₁ K m x₂ (cellRefl0 σ) ≠ 0 → rungCell ℓ_conf M₁ K m x₂ τ ≠ 0 →
      dl ≤ rungStressPair F ℓ_conf M₁ K β_sc m σ τ ∧
        w * rungStressPair F ℓ_conf M₁ K β_sc m σ τ ≤ 10 * α) ∧
    (∀ σ τ ρ, rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ) ≠ 0 →
      rungCell ℓ_conf M₁ K m x₁ (cellRefl0 τ) ≠ 0 → rungCell ℓ_conf M₁ K m x₂ ρ ≠ 0 →
        Fl ≤ 2 * P * rungTriple F ℓ_conf M₁ K β_sc m σ τ ρ) ∧
    40 * P ^ 2 * (κ * (ua * ub) + lam ^ 2 * (ua * ub + uc ^ 2)) ≤
      cf ^ 2 * (ua * ub * uc ^ 2 * w)

/-- **THE EXCESS AT A RUNG FROM THE LAWS OF ITS CELLS.** Under the laws of the cells of the
    rung `m` with the constant `δ₄`, the pairing of the stress field of the third symbol is
    positive, and `δ₄` plus the product of the two pairings of a symbol with itself plus the
    product of the two mixed pairings, times the pairing of the stress field, is at most the
    square of the third cumulant of the reflected pair with the stress field. -/
theorem rung_excess_of_cellLaws {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ x₂ : Sym) {δ₄ : ℝ} {m : ℕ}
    (h : RungCellLaws F ℓ_conf M₁ K β_sc x₀ x₁ x₂ δ₄ m) :
    0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ∧
      (δ₄ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2 := by
  obtain ⟨δ', κ, lam, α, cf, ua, ub, uc, w, P, Fl, dl, hua, hub, huc, hw, hP, hα, hlam, hκ0,
    hFl0, hdl, hFl, hκ, hδ, hW₂, n₀, n₁, n₂, hA, hB, hC, hC', hD, hK, hG⟩ := h
  rw [rungPairing_eq_wsum F hℓ M₁ K β_sc m x₀ x₀, rungPairing_eq_wsum F hℓ M₁ K β_sc m x₁ x₁,
    rungPairing_eq_wsum F hℓ M₁ K β_sc m x₀ x₁, rungPairing_eq_wsum F hℓ M₁ K β_sc m x₁ x₀,
    rungStressPairing_eq_wsum F hℓ M₁ K β_sc m x₂,
    rungStressThird_eq_wsum F hℓ M₁ K β_sc m x₀ x₁ x₂]
  obtain ⟨hD0, hmain⟩ := excess_of_cell_bounds Finset.univ
    (fun σ ↦ rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ))
    (fun σ ↦ rungCell ℓ_conf M₁ K m x₁ (cellRefl0 σ))
    (rungCell ℓ_conf M₁ K m x₀) (rungCell ℓ_conf M₁ K m x₁) (rungCell ℓ_conf M₁ K m x₂)
    (fun σ ↦ rungCell ℓ_conf M₁ K m x₂ (cellRefl0 σ))
    (rungCubePair F ℓ_conf M₁ K β_sc m) (rungStressPair F ℓ_conf M₁ K β_sc m)
    (rungTriple F ℓ_conf M₁ K β_sc m)
    hua hub huc hw hP hα hlam hκ0 hFl0 hFl hκ
    (fun σ _ ↦ n₀ (cellRefl0 σ)) (fun σ _ ↦ n₁ (cellRefl0 σ)) (fun σ _ ↦ n₀ σ)
    (fun σ _ ↦ n₁ σ) (fun σ _ ↦ n₂ σ) (fun σ _ ↦ n₂ (cellRefl0 σ))
    (sum_rungCell_refl ℓ_conf M₁ K m x₀) rfl (sum_rungCell_refl ℓ_conf M₁ K m x₁) rfl
    rfl (sum_rungCell_refl ℓ_conf M₁ K m x₂)
    (fun σ _ τ _ ↦ hA σ τ) (fun σ _ τ _ ↦ hB σ τ) (fun σ _ τ _ ↦ hC σ τ)
    (fun σ _ τ _ ↦ hC' σ τ)
    (fun σ _ τ _ h1 h2 ↦ ⟨hdl.le.trans (hD σ τ h1 h2).1, (hD σ τ h1 h2).2⟩)
    (fun σ _ τ _ ρ _ ↦ hK σ τ ρ) hG
  -- the positivity of the pairing of the stress field
  have hlow := wsum2_ge Finset.univ (fun σ ↦ rungCell ℓ_conf M₁ K m x₂ (cellRefl0 σ))
    (rungCell ℓ_conf M₁ K m x₂) (rungStressPair F ℓ_conf M₁ K β_sc m) (m := dl)
    (fun σ _ ↦ n₂ (cellRefl0 σ)) (fun σ _ ↦ n₂ σ) (fun σ _ τ _ h1 h2 ↦ (hD σ τ h1 h2).1)
  rw [sum_rungCell_refl ℓ_conf M₁ K m x₂] at hlow
  exact ⟨lt_of_lt_of_le (mul_pos hW₂ (mul_pos hW₂ hdl)) hlow,
    le_trans (mul_le_mul_of_nonneg_right (add_le_add (add_le_add hδ le_rfl) le_rfl) hD0) hmain⟩

/-! ## Section 3. The excess at the large rungs -/

/-- **THE EXCESS AT THE LARGE RUNGS FROM THE LAWS OF THE CELLS OF THE RUNGS.** For three
    symbols supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, the first
    two at a positive distance from each other, and `δ₄ > 0`: if the laws of the cells hold at
    every large rung with the constant `δ₄`, then the excess of the third cumulant with the
    stress field holds at the large rungs. -/
theorem stressExcessAtLargeRungs_of_cellLaws {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ x₂ : Sym) {R t₀ δ₀₁ δ₄ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hRℓ : R < ℓ_conf) (hδ₄ : 0 < δ₄)
    (s₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (p₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (p₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (p₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (sep : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlaws : ∀ᶠ m : ℕ in atTop, RungCellLaws F ℓ_conf M₁ K β_sc x₀ x₁ x₂ δ₄ m) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc := by
  unfold StressExcessAtLargeRungs
  exact ⟨x₀, x₁, x₂, R, t₀, δ₀₁, δ₄, hR, ht₀, hδ₀₁, hRℓ, hδ₄, s₀, s₁, s₂, p₀, p₁, p₂, sep,
    hlaws.mono fun _ hm ↦ rung_excess_of_cellLaws F hℓ M₁ K β_sc x₀ x₁ x₂ hm⟩

end

end Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
