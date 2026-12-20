/-
  Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
  The cold window of SU(2) from the statement `TiltKR` on tilted one-link laws:
  `TiltKR k (6 β_max)` and `156 (2 k β_max)² < 1` give `SU2ColdWindowUpTo β_max`, by the
  Kantorovich row of the decimated weight and root 1407's passage from a row below one to the
  window.
-/
import Aperanton.CrossoverColdWindowKantorovichEngine4D
import Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D

set_option linter.style.header false

/-!
# The cold window of SU(2) from the one-link Kantorovich statement

## What it binds
Root 1407's `su2ColdWindowUpTo_of_krInterdep`; root 497's `decimC`, `rangeOne_decimC`; root
25's `RangeOne`; root 464's `lev`; root 459's `spaceSides`; root 1305's `SU2ColdWindowUpTo`;
root 482's `cDir`, `cMed`, `rhoW`, `etaD`, `mbar`; `TiltKR` of
`Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D`; `rowC`,
`su2_decimated_krInterdep`, `rowC_nonneg`, `rowC_row_le` of
`Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D`.

## The statement it supplies
`su2ColdWindowUpTo_of_tiltKR` is applied by
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D` at
`k = 307/1000`, `β_max = 13/100`.

## What it proves
* `row_lt_one`, `row_le_of_le`: `150 γ² / (1 - 6 γ²) < 1` when `156 γ² < 1`; the expression is
  monotone in `γ ≥ 0` where `6 γ² < 1`.
* `tiltKR_mono`: `TiltKR k R` gives `TiltKR k R'` for `R' ≤ R`.
* `rhoW_pos_one`, `cMed_pos_one`, `cDir_pos_one`, `rowC_eq_zero_of_decimC`: the constants of
  root 482 at `t = 1` are positive, so the matrix `rowC` vanishes where the matrix `decimC 1`
  of root 497 vanishes.
* `exists_rowC`: on a box with every side even and at least three and time extent `2 κ + 2`,
  at `0 ≤ t ≤ β_max`, under `TiltKR k (6 β_max)` with `k ≥ 0` and `156 (2 k β_max)² < 1`: a
  nonnegative matrix with `KrInterdep` for the decimated weight at `t`, row sums at most
  `150 (2 k β_max)² / (1 - 6 (2 k β_max)²)` and `RangeOne` for the levels of the kept links.
* `su2ColdWindowUpTo_of_tiltKR`: for `β_max ≥ 0` and `k ≥ 0`, `TiltKR k (6 β_max)` and
  `156 (2 k β_max)² < 1` give `SU2ColdWindowUpTo β_max`.

## From which hypotheses
`TiltKR k (6 β_max)` is a hypothesis of `exists_rowC` and of `su2ColdWindowUpTo_of_tiltKR`.

## The domain of the theorems
SU(2) with its fundamental character; the boxes of root 1407's passage, of time extent
`4 j + 8` and sides of space `2 (4 j + 8)`.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D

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

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## The row -/

/-- The row `150 γ² / (1 - 6 γ²)` is below one when `156 γ² < 1`. -/
theorem row_lt_one {γ : ℝ} (h : 156 * γ ^ 2 < 1) : 150 * γ ^ 2 / (1 - 6 * γ ^ 2) < 1 := by
  have hpos : 0 < 1 - 6 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  rw [div_lt_one hpos]
  linarith

/-- The row is monotone in `γ ≥ 0` where `6 γ² < 1`. -/
theorem row_le_of_le {γ γ' : ℝ} (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h' : 6 * γ' ^ 2 < 1) :
    150 * γ ^ 2 / (1 - 6 * γ ^ 2) ≤ 150 * γ' ^ 2 / (1 - 6 * γ' ^ 2) := by
  have hsq : γ ^ 2 ≤ γ' ^ 2 := by nlinarith
  have hpos' : 0 < 1 - 6 * γ' ^ 2 := by linarith
  have hpos : 0 < 1 - 6 * γ ^ 2 := by linarith
  rw [div_le_div_iff₀ hpos hpos']
  nlinarith [sq_nonneg γ, sq_nonneg γ']

/-! ## The window -/

/-- (K) at a larger radius gives (K) at a smaller one. -/
lemma tiltKR_mono {k R R' : ℝ} (h : TiltKR k R) (hR : R' ≤ R) : TiltKR k R' :=
  fun B B' hB hB' hq hq' ↦ h B B' hB hB' (le_trans hq hR) (le_trans hq' hR)

lemma rhoW_pos_one : 0 < rhoW (12 * etaD 1) :=
  lt_of_lt_of_le one_pos (one_le_rhoW (by
    have h := etaD_nonneg (t := 1) zero_le_one
    linarith))

lemma cMed_pos_one : 0 < cMed 1 := by
  unfold cMed
  have h1 := rhoW_pos_one
  have h2 := etaD_nonneg (t := 1) zero_le_one
  have h3 : (0 : ℝ) < 4 / (3 * Real.pi) * 1 ^ 2 := by positivity
  have h4 := mul_pos h1 h3
  linarith

lemma cDir_pos_one : 0 < cDir 1 := by
  unfold cDir
  have h1 := rhoW_pos_one
  have h2 := etaD_nonneg (t := 1) zero_le_one
  have hm : (0 : ℝ) < mbar (10 * 1) := by
    unfold mbar
    positivity
  have hπ : (0 : ℝ) < 8 / (3 * Real.pi) := by positivity
  have h4 := mul_pos h1 (mul_pos hπ (mul_pos one_pos hm))
  linarith

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The matrix `rowC` vanishes where the matrix `decimC 1` of the library vanishes. -/
lemma rowC_eq_zero_of_decimC {k t : ℝ} {x y : KeptLink N}
    (h : decimC (N := N) 1 x y = 0) : rowC k t x y = 0 := by
  unfold rowC
  unfold decimC at h
  split_ifs at h ⊢ with hxy
  · rfl
  · have hD0 : (0 : ℝ) ≤ ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have p1 := mul_nonneg cDir_pos_one.le hD0
    have p2 := mul_nonneg cMed_pos_one.le hM0
    have e1 : cDir 1 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) = 0 :=
      le_antisymm (by linarith) p1
    have e2 : cMed 1 * ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) = 0 :=
      le_antisymm (by linarith) p2
    have hD : ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) = 0 :=
      (mul_eq_zero.mp e1).resolve_left cDir_pos_one.ne'
    have hM : ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) = 0 :=
      (mul_eq_zero.mp e2).resolve_left cMed_pos_one.ne'
    rw [hD, hM]
    ring

/-- **The family asked by the gate of root 1407, from (K).** -/
theorem exists_rowC (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {κ : ℕ}
    (hN0 : N 0 = 2 * κ + 2) {β_max k t : ℝ} (hk : 0 ≤ k) (hK : TiltKR k (6 * β_max))
    (hrow : 156 * (2 * k * β_max) ^ 2 < 1) (ht0 : 0 ≤ t) (htβ : t ≤ β_max) :
    ∃ C : KeptLink N → KeptLink N → ℝ, (∀ x y, 0 ≤ C x y) ∧
      KrInterdep (probHaar SU2Group) su2ChordDist
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
      (∀ x, ∑ y, C x y ≤ 150 * (2 * k * β_max) ^ 2 / (1 - 6 * (2 * k * β_max) ^ 2)) ∧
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
    fun x ↦ le_trans (rowC_row_le h2 hE h6 x) (row_le_of_le hg0 hgle h6'), ?_⟩
  intro x y hlev
  exact rowC_eq_zero_of_decimC (rangeOne_decimC hN0 1 x y hlev)

/-- **THE COLD WINDOW FROM (K).** -/
theorem su2ColdWindowUpTo_of_tiltKR {β_max k : ℝ} (hβ : 0 ≤ β_max) (hk : 0 ≤ k)
    (hK : TiltKR k (6 * β_max)) (hrow : 156 * (2 * k * β_max) ^ 2 < 1) :
    SU2ColdWindowUpTo β_max := by
  have hα1 := row_lt_one hrow
  have h6' : 6 * (2 * k * β_max) ^ 2 < 1 := by nlinarith [sq_nonneg (2 * k * β_max)]
  have hα0 : 0 ≤ 150 * (2 * k * β_max) ^ 2 / (1 - 6 * (2 * k * β_max) ^ 2) :=
    div_nonneg (by positivity) (by linarith)
  refine su2ColdWindowUpTo_of_krInterdep hβ hα0 hα1 fun j t ht0 htβ ↦ ?_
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
  exact exists_rowC (N := N) h3 hE hN0 hk hK hrow ht0 htβ

end Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
