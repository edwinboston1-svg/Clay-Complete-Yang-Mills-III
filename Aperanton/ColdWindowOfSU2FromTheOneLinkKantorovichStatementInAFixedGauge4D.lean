/-
  Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D
  The cold window of SU(2) from the one-link Kantorovich statement in the fixed gauge:
  `TiltKR k (6 β_max)` with `110 (2 k β_max)² < 1` gives `SU2ColdWindowUpTo β_max`. Root 1525 asks
  `156 (2 k β_max)² < 1`.
-/
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
import Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

set_option linter.style.header false

/-!
# The cold window of SU(2) from the one-link Kantorovich statement in a fixed gauge

## What it binds
`TiltKR` of root 1522; `rowC`, `rowC_nonneg`, `su2_decimated_krInterdep` of root 1524;
`tiltKR_mono`, `rowC_eq_zero_of_decimC` of root 1525; `rangeOne_decimC` of root 497;
`su2ColdWindowUpTo_of_krInterdep_fixed`, `Fixable` of
`Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D`;
`frozenSet`, `fixable_frozenSet` of
`Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D`;
`rowC_free_row_le` of
`Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D`;
root 1305's `SU2ColdWindowUpTo`.

## The statement it supplies
`su2ColdWindowUpTo_of_tiltKR_fixed` takes the one-link statement `TiltKR k (6 β_max)` to the
window `SU2ColdWindowUpTo β_max` under `110 (2 k β_max)² < 1`.
`Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D`
enters it at `β_max = 187/1000`, `k = 2549/10000`.

## What it proves
* `row_lt_one_fixed`, `row_le_of_le_fixed`: the row `104 γ² / (1 - 6 γ²)` is below one when
  `110 γ² < 1`, and is monotone in `γ ≥ 0`.
* `exists_rowC_fixed`: on an even box, the matrix `rowC k t`, the set `frozenSet` with
  `Fixable frozenSet`, and the row sums over the free links, at most the row at `γ = 2 k β_max`.
* `su2ColdWindowUpTo_of_tiltKR_fixed`: the window.

## From which hypotheses
`TiltKR k (6 β_max)` and `110 (2 k β_max)² < 1`.

## The domain of the theorems
SU(2) with its fundamental character; the couplings `0 ≤ β ≤ β_max`.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
open Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## The row -/

/-- The row `104 γ² / (1 - 6 γ²)` is below one when `110 γ² < 1`. -/
theorem row_lt_one_fixed {γ : ℝ} (h : 110 * γ ^ 2 < 1) : 104 * γ ^ 2 / (1 - 6 * γ ^ 2) < 1 := by
  have hpos : 0 < 1 - 6 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  rw [div_lt_one hpos]
  linarith

/-- The row is monotone in `γ ≥ 0` where `6 γ² < 1`. -/
theorem row_le_of_le_fixed {γ γ' : ℝ} (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h' : 6 * γ' ^ 2 < 1) :
    104 * γ ^ 2 / (1 - 6 * γ ^ 2) ≤ 104 * γ' ^ 2 / (1 - 6 * γ' ^ 2) := by
  have hsq : γ ^ 2 ≤ γ' ^ 2 := by nlinarith
  have hpos' : 0 < 1 - 6 * γ' ^ 2 := by linarith
  have hpos : 0 < 1 - 6 * γ ^ 2 := by linarith
  rw [div_le_div_iff₀ hpos hpos']
  nlinarith [sq_nonneg γ, sq_nonneg γ']

/-! ## The window -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The family asked by the gate in the fixed gauge, from (K).** On an even box: the matrix
`rowC` of root 1524, the frozen links of the forest, which a gauge transformation sets to one,
and the row sums over the free links, at most `104 γ² / (1 - 6 γ²)` at `γ = 2 k β_max`. -/
theorem exists_rowC_fixed (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {κ : ℕ}
    (hN0 : N 0 = 2 * κ + 2) {β_max k t : ℝ} (hk : 0 ≤ k) (hK : TiltKR k (6 * β_max))
    (hrow : 110 * (2 * k * β_max) ^ 2 < 1) (ht0 : 0 ≤ t) (htβ : t ≤ β_max) :
    ∃ C : KeptLink N → KeptLink N → ℝ, (∀ x y, 0 ≤ C x y) ∧
      KrInterdep (probHaar SU2Group) su2ChordDist
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
      (∃ A : Finset (KeptLink N), Fixable A ∧
        ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) ≤
          104 * (2 * k * β_max) ^ 2 / (1 - 6 * (2 * k * β_max) ^ 2)) ∧
      RangeOne C (fun x : KeptLink N ↦ lev κ x.1 / 2) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hβ0 : 0 ≤ β_max := le_trans ht0 htβ
  have hg0 : 0 ≤ 2 * k * t := by positivity
  have hgle : 2 * k * t ≤ 2 * k * β_max := mul_le_mul_of_nonneg_left htβ (by positivity)
  have h6' : 6 * (2 * k * β_max) ^ 2 < 1 := by nlinarith [sq_nonneg (2 * k * β_max)]
  have hsq : (2 * k * t) ^ 2 ≤ (2 * k * β_max) ^ 2 := by nlinarith
  have h6 : 6 * (2 * k * t) ^ 2 < 1 := by linarith
  have h12 : 12 * k * t < 1 := by
    by_contra hcon
    have h1 : 1 / 6 ≤ 2 * k * β_max := by linarith [not_lt.mp hcon]
    nlinarith [mul_le_mul h1 h1 (by norm_num : (0 : ℝ) ≤ 1 / 6) (le_trans hg0 hgle)]
  refine ⟨rowC k t, rowC_nonneg h6,
    su2_decimated_krInterdep h3 hE ht0 hk (tiltKR_mono hK (by linarith)) h12,
    ⟨frozenSet, fixable_frozenSet h2 hE, fun x hx ↦
      le_trans (rowC_free_row_le h2 hE h6 x hx) (row_le_of_le_fixed hg0 hgle h6')⟩, ?_⟩
  intro x y hlev
  exact rowC_eq_zero_of_decimC (rangeOne_decimC hN0 1 x y hlev)

/-- **THE COLD WINDOW FROM (K) IN THE FIXED GAUGE.** The one-link statement `TiltKR k (6 β_max)`
with `110 (2 k β_max)² < 1` gives `SU2ColdWindowUpTo β_max`: the condition `156 (2 k β_max)² < 1`
of root 1525 with `110` in the place of `156`. -/
theorem su2ColdWindowUpTo_of_tiltKR_fixed {β_max k : ℝ} (hβ : 0 ≤ β_max) (hk : 0 ≤ k)
    (hK : TiltKR k (6 * β_max)) (hrow : 110 * (2 * k * β_max) ^ 2 < 1) :
    SU2ColdWindowUpTo β_max := by
  have hα1 := row_lt_one_fixed hrow
  have h6' : 6 * (2 * k * β_max) ^ 2 < 1 := by nlinarith [sq_nonneg (2 * k * β_max)]
  have hα0 : 0 ≤ 104 * (2 * k * β_max) ^ 2 / (1 - 6 * (2 * k * β_max) ^ 2) :=
    div_nonneg (by positivity) (by linarith)
  refine su2ColdWindowUpTo_of_krInterdep_fixed hβ hα0 hα1 fun j t ht0 htβ ↦ ?_
  let Ms := spaceSides (4 * j + 7)
  let N := cons4 (4 * j + 7 + 1) Ms
  have hMs : ∀ a : Fin 3, 3 ≤ Ms a := fun _ ↦ by change 3 ≤ 2 * (4 * j + 7 + 1); omega
  have hMsE : ∀ a : Fin 3, Even (Ms a) := fun _ ↦ by
    change Even (2 * (4 * j + 7 + 1)); exact even_two_mul _
  have hN0 : N 0 = 2 * (2 * j + 3) + 2 := by dsimp [N]; omega
  have h3 : ∀ μ : Fin 4, 3 ≤ N μ := fun μ ↦
    Fin.cases (by dsimp [N]; omega) (fun a ↦ hMs a) μ
  have hE : ∀ μ : Fin 4, Even (N μ) := fun μ ↦
    Fin.cases (by dsimp [N]; exact ⟨2 * j + 4, by omega⟩) (fun a ↦ hMsE a) μ
  exact exists_rowC_fixed (N := N) h3 hE hN0 hk hK hrow ht0 htβ

end

end Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D
