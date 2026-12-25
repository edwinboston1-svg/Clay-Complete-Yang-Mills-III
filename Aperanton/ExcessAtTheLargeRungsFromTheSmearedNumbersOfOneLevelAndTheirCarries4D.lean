/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D

/-!
# The excess at the large rungs from the smeared numbers of one level and their carries

Namespace `Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D`.

## What it binds

The excess of the third cumulant with the stress field at the large rungs
(`StressExcessAtLargeRungs`, root 2489) and its six numbers of three symbols at a rung: the
reflected pairings of the smeared cube fields (`rungPairing`, root 2416), the pairing of the
smeared stress field and the third cumulant with it (`rungStressPairing`, `rungStressThird`,
root 2451); these numbers as sums over the cells of the rung with the cell integrals of the
symbols as weights (`rungPairing_eq_wsum`, `rungStressPairing_eq_wsum`,
`rungStressThird_eq_wsum`, `rungCell`, root 2532); the excess with weights and the weighted
sums (`weighted_excess`, `wsum2_le`, `wsum2_ge`, `wsum3_ge`, root 2525); the numbers of the
cells of a level, the cells of a rung over a cell of a level and the carries cell by cell
(`levelPair`, `levelStressPair`, `levelTriple`, `Over`, `CubePairCarried`, root 2540;
`StressPairCarriedUpTo`, `TripleCarriedUpTo`, root 2549).

## What it holds

1. WEIGHTED SUMS NEAR A NUMBER (`wsum3_le`, `wsum2_near`, `wsum3_near`). A double or a triple
   sum with nonnegative weights, of numbers within `ε` of `L` at the indices of nonzero
   weight, is within the total weights times `ε` of the total weights times `L`.
2. THE EXCESS FOR SIX CARRIED NUMBERS (`carried_excess`). Six numbers with the bounds of a
   level in the units of total weights `W₀`, `W₁`, `W₂`, and six numbers of which four are
   within `θ < 1` of the first four, the fifth within `θ` of `λ²` times the fifth and the
   sixth within `θ` of `λ` times the sixth, `λ > 0`: under the comparison of the scales of
   root 2549, the fifth carried number is positive and
   `(δ' α² (W₀ W₁)² + A B + C C') D ≤ K²`.
3. THE CARRIES OF THE SMEARED NUMBERS (`PairingCarried`, `StressPairingCarriedUpTo`,
   `StressThirdCarriedUpTo`) AND THE EXCESS FROM THEM
   (`rung_excess_of_level_numbers_and_carries`,
   `stressExcessAtLargeRungs_of_level_numbers_and_carries`). The pairing of two symbols is
   carried from the level `j` to the rung `m` within `θ` when the pairing at the rung differs
   from the pairing at the level by at most `θ` times the size of the latter; the pairing of
   the stress field and the third cumulant are carried up to a factor `λ` when they are within
   `θ` of `λ²` times, and of `λ` times, their values at the level. The bounds of the six
   smeared numbers at one level and the six carries at every large rung, each rung with a
   factor of its own, give `StressExcessAtLargeRungs`.
4. THE SMEARED NUMBERS OF SYMBOLS OF SINGLE CELLS (`wsum2_eq`, `wsum3_eq`,
   `eq_idxSite_of_over`, `sum_rungCell_eq_symInt`, `symInt_nonneg_of_re`,
   `rungPairing_level`, `rungStressPairing_level`, `rungStressThird_level`). For symbols
   supported in single cells of the level `j`, the smeared numbers at the level `j` are the
   products of the integrals of the symbols times the numbers of the cells: the cell integrals
   of a symbol sum to its integral at every rung, and a site of the level over a cell of the
   level is the site of that cell.
5. THE CARRIES CELL BY CELL GIVE THE CARRIES OF THE SMEARED NUMBERS (`near_of_weights2`,
   `near_of_weights3`, `pairingCarried_of_cubePairCarried`,
   `stressPairingCarriedUpTo_of_cells`, `stressThirdCarriedUpTo_of_cells`). For symbols with
   nonnegative real parts supported in single cells of the level, the carries of roots 2540
   and 2549, which speak of every arrangement of cells of the rung over the cells of the
   level, give the carries of the smeared numbers with the same `θ` and the same factor.
6. THE EXCESS FROM THE CELL NUMBERS OF ONE LEVEL AND THE SMEARED CARRIES
   (`stressExcessAtLargeRungs_of_level_and_smeared_carries`). The hypotheses of
   `stressExcessAtLargeRungs_of_level_and_scaled_carries` of root 2549 with the six carries
   cell by cell replaced by the six carries of the smeared numbers of the three symbols, and
   with no sign condition on the symbols, give `StressExcessAtLargeRungs`.

## The constants at the values their hypotheses force

The total weights enter the bounds of the level as `λ α W₀²`, `λ α W₁²`, `λ α W₀ W₁`,
`10 α W₂²` and `Fl W₀ W₁ W₂`, and the constant of the excess as `δ' α² (W₀ W₁)²`; the
comparison of the scales is the one of root 2549 and holds no weight. For symbols of single
cells the weights are the integrals of the symbols, the same at every rung, and the floor of
the pairing of the stress field at the level is `dl (∫ x₂)²`. At each pair of a level and a
rung the carries of this module are statements on six numbers; the carries cell by cell are
statements on as many numbers as there are arrangements of cells of the rung over the cells.

## The controls

With weights of both signs the weighted sums of numbers near `L` are not near the total
weights times `L` (two weights `1` and `-1` with the numbers `L + ε` and `L - ε` give `2 ε`
against the total `0`): statement 5 asks nonnegative real parts, statement 4 asks none. The
carries of the two numbers that hold the stress field share one factor, as in root 2549. The
forged claim offers the carry of the pairing within `θ` from the carry cell by cell within
`2 θ`.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, a hypothesis of the end theorem of SU(2),
root 2489): it follows from six bounds at one level and, at the later rungs, the carries of
six numbers of three fixed symbols, the numbers that stand in the excess. The carries are the
hypotheses.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D

noncomputable section

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClaySpecFlatLimit4D (sum_cellCoeffR symInt)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (StressExcessAtLargeRungs)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird)
open Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
  (weighted_excess wsum2_le wsum2_ge wsum3_ge wsum3_const_mul)
open Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D

/-! ## Section 1. Weighted sums of numbers near a number -/

/-- A weighted triple sum of numbers bounded above at the indices of nonzero weight. -/
theorem wsum3_le {ι : Type*} (s : Finset ι) (e p₁ p₀ : ι → ℝ) (Kc : ι → ι → ι → ℝ) {c : ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) (hp₁ : ∀ i ∈ s, 0 ≤ p₁ i) (hp₀ : ∀ i ∈ s, 0 ≤ p₀ i)
    (hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 → Kc σ τ ρ ≤ c) :
    ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ ≤
      (∑ ρ ∈ s, e ρ) * ((∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * c)) := by
  have h := wsum3_ge s e p₁ p₀ (fun σ τ ρ ↦ (-1) * Kc σ τ ρ) (c := (-1) * c) he hp₁ hp₀
    (fun σ hσ τ hτ ρ hρ h0 h1 h2 ↦ by
      have h3 := hK σ hσ τ hτ ρ hρ h0 h1 h2
      change (-1 : ℝ) * c ≤ (-1) * Kc σ τ ρ
      linarith)
  rw [wsum3_const_mul s e p₁ p₀ Kc (-1)] at h
  linarith

/-- A weighted double sum of numbers within `ε` of `L` at the indices of nonzero weight is
    within the total weights times `ε` of the total weights times `L`. -/
theorem wsum2_near {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (f : ι → ι → ℝ) {L ε : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i ≠ 0 → q j ≠ 0 → |f i j - L| ≤ ε) :
    |∑ i ∈ s, p i * ∑ j ∈ s, q j * f i j - (∑ i ∈ s, p i) * ((∑ j ∈ s, q j) * L)| ≤
      (∑ i ∈ s, p i) * ((∑ j ∈ s, q j) * ε) := by
  have hup := wsum2_le s p q f (M := L + ε) hp hq (fun i hi j hj h1 h2 ↦ by
    have h := (abs_le.mp (hf i hi j hj h1 h2)).2
    linarith)
  have hlo := wsum2_ge s p q f (m := L - ε) hp hq (fun i hi j hj h1 h2 ↦ by
    have h := (abs_le.mp (hf i hi j hj h1 h2)).1
    linarith)
  rw [abs_le]
  constructor <;> linarith

/-- A weighted triple sum of numbers within `ε` of `L` at the indices of nonzero weight. -/
theorem wsum3_near {ι : Type*} (s : Finset ι) (e p₁ p₀ : ι → ℝ) (Kc : ι → ι → ι → ℝ)
    {L ε : ℝ} (he : ∀ i ∈ s, 0 ≤ e i) (hp₁ : ∀ i ∈ s, 0 ≤ p₁ i) (hp₀ : ∀ i ∈ s, 0 ≤ p₀ i)
    (hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 →
      |Kc σ τ ρ - L| ≤ ε) :
    |∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ -
        (∑ ρ ∈ s, e ρ) * ((∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * L))| ≤
      (∑ ρ ∈ s, e ρ) * ((∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * ε)) := by
  have hup := wsum3_le s e p₁ p₀ Kc (c := L + ε) he hp₁ hp₀
    (fun σ hσ τ hτ ρ hρ h0 h1 h2 ↦ by
      have h := (abs_le.mp (hK σ hσ τ hτ ρ hρ h0 h1 h2)).2
      linarith)
  have hlo := wsum3_ge s e p₁ p₀ Kc (c := L - ε) he hp₁ hp₀
    (fun σ hσ τ hτ ρ hρ h0 h1 h2 ↦ by
      have h := (abs_le.mp (hK σ hσ τ hτ ρ hρ h0 h1 h2)).1
      linarith)
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 2. The excess for six carried numbers -/

/-- **THE EXCESS FOR SIX CARRIED NUMBERS.** Six numbers `A₀`, `B₀`, `C₀`, `C₀'`, `D₀`, `K₀` with
    the bounds of a level, in the units of the total weights `W₀`, `W₁`, `W₂`; six numbers `A`,
    `B`, `C`, `C'`, `D`, `Kk` with the first four within `θ` of the first four, `D` within `θ`
    of `λ² D₀` and `Kk` within `θ` of `λ K₀`, for one factor `λ > 0` and `θ < 1`; and the
    comparison of the scales with the factors of the carries. Then `D > 0` and
    `(δ' α² (W₀ W₁)² + A B + C C') D ≤ Kk²`. -/
theorem carried_excess
    {A B C C' D Kk A₀ B₀ C₀ C₀' D₀ K₀ δ' κ lam α cf ua ub uc w P Fl dl θ lamS W₀ W₁ W₂ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hl : 0 < lamS)
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * uc ^ 2 = κ)
    (lA : 0 ≤ A₀ ∧ ua * A₀ ≤ lam * (α * W₀ ^ 2))
    (lB : 0 ≤ B₀ ∧ ub * B₀ ≤ lam * (α * W₁ ^ 2))
    (lC : |uc * C₀| ≤ lam * (α * (W₀ * W₁)))
    (lC' : |uc * C₀'| ≤ lam * (α * (W₀ * W₁)))
    (lD : dl ≤ D₀ ∧ w * D₀ ≤ 10 * α * W₂ ^ 2)
    (lK : Fl * (W₀ * W₁ * W₂) ≤ 2 * P * K₀)
    (cA : |A - A₀| ≤ θ * |A₀|) (cB : |B - B₀| ≤ θ * |B₀|)
    (cC : |C - C₀| ≤ θ * |C₀|) (cC' : |C' - C₀'| ≤ θ * |C₀'|)
    (cD : |D - lamS ^ 2 * D₀| ≤ θ * |lamS ^ 2 * D₀|)
    (cK : |Kk - lamS * K₀| ≤ θ * |lamS * K₀|)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    0 < D ∧ (δ' * α ^ 2 * (W₀ * W₁) ^ 2 + A * B + C * C') * D ≤ Kk ^ 2 := by
  have h1θ : (0 : ℝ) < 1 + θ := by linarith
  have h1θ' : (0 : ℝ) < 1 - θ := by linarith
  have hl2 : (0 : ℝ) < lamS ^ 2 := pow_pos hl 2
  obtain ⟨hA0, hA⟩ := carried_nonneg hθ0 hθ1 hua lA.1 lA.2 cA
  obtain ⟨hB0, hB⟩ := carried_nonneg hθ0 hθ1 hub lB.1 lB.2 cB
  have hC := carried_abs hθ0 huc lC cC
  have hC' := carried_abs hθ0 huc lC' cC'
  obtain ⟨sD1, sD2⟩ := two_sided_under_factor hl lD.1 lD.2
  obtain ⟨hD1, hD2⟩ :=
    carried_two_sided hθ0 hθ1 (div_pos hw hl2) (mul_pos hl2 hdl) sD1 sD2 cD
  have hFlW0 : 0 ≤ Fl * (W₀ * W₁ * W₂) :=
    mul_nonneg hFl0 (mul_nonneg (mul_nonneg hW₀ hW₁) hW₂)
  have hK := carried_floor hθ1 (div_pos hP hl) hFlW0 (floor_under_factor hl lK) cK
  have hDpos : 0 < D := lt_of_lt_of_le (mul_pos h1θ' (mul_pos hl2 hdl)) hD1
  refine ⟨hDpos, ?_⟩
  have hL0 : 0 ≤ (1 + θ) * lam := mul_nonneg h1θ.le hlam
  have hAB : A * B * (ua * ub) ≤ ((1 + θ) * lam) ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 := by
    have h := mul_le_mul hA hB (mul_nonneg hub.le hB0)
      (mul_nonneg hL0 (mul_nonneg hα (sq_nonneg W₀)))
    have e1 : A * B * (ua * ub) = ua * A * (ub * B) := by ring
    have e2 : ((1 + θ) * lam) ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 =
        (1 + θ) * lam * (α * W₀ ^ 2) * ((1 + θ) * lam * (α * W₁ ^ 2)) := by ring
    rw [e1, e2]
    exact h
  have hCC : C * C' * uc ^ 2 ≤ ((1 + θ) * lam) ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 := by
    have h1 : uc * C * (uc * C') ≤ |uc * C| * |uc * C'| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 := mul_le_mul hC hC' (abs_nonneg _)
      (mul_nonneg hL0 (mul_nonneg hα (mul_nonneg hW₀ hW₁)))
    have e1 : C * C' * uc ^ 2 = uc * C * (uc * C') := by ring
    have e2 : ((1 + θ) * lam) ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 =
        (1 + θ) * lam * (α * (W₀ * W₁)) * ((1 + θ) * lam * (α * (W₀ * W₁))) := by ring
    rw [e1, e2]
    exact h1.trans h2
  have hDw : D * (w / lamS ^ 2 / (1 + θ)) ≤ 10 * α * W₂ ^ 2 :=
    (mul_comm _ _).trans_le hD2
  have hKk : (1 - θ) * Fl * (W₀ * W₁ * W₂) ≤ 2 * (P / lamS) * Kk := by
    have e : (1 - θ) * Fl * (W₀ * W₁ * W₂) = (1 - θ) * (Fl * (W₀ * W₁ * W₂)) := by ring
    rw [e]
    exact hK
  have hFlS : ((1 - θ) * Fl) ^ 2 = ((1 - θ) * cf) ^ 2 * α ^ 3 := by
    rw [mul_pow, mul_pow, hFl]
    ring
  exact weighted_excess (lam := (1 + θ) * lam) (cf := (1 - θ) * cf) (u := ua * ub)
    (v := uc ^ 2) (w := w / lamS ^ 2 / (1 + θ)) (P := P / lamS) (Fl := (1 - θ) * Fl)
    (ω := W₀ * W₁) (W := W₂)
    (mul_pos hua hub) (pow_pos huc 2) (div_pos (div_pos hw hl2) h1θ) (div_pos hP hl) hα hκ0
    (mul_nonneg hW₀ hW₁) hW₂ (mul_nonneg h1θ'.le hFl0) hFlS hκ hAB hCC hDpos.le hDw hKk
    (comparison_under_factor hl hG)

/-! ## Section 3. The carries of the smeared numbers of three symbols -/

/-- **THE CARRY OF THE PAIRING OF TWO SYMBOLS** from the level `j` to the rung `m`, within
    `θ`: the reflected pairing of the smeared cube fields of the two symbols at the rung `m`
    differs from the pairing at the level `j` by at most `θ` times the size of the latter. -/
def PairingCarried {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ : ℝ) (j m : ℕ)
    (x y : Sym) : Prop :=
  |rungPairing F ℓ_conf M₁ K β_sc x y m - rungPairing F ℓ_conf M₁ K β_sc x y j| ≤
    θ * |rungPairing F ℓ_conf M₁ K β_sc x y j|

/-- **THE CARRY OF THE PAIRING OF THE STRESS FIELD OF A SYMBOL UP TO A FACTOR** from the level
    `j` to the rung `m`, within `θ`: the pairing at the rung differs from `λ²` times the
    pairing at the level by at most `θ` times the size of the latter. -/
def StressPairingCarriedUpTo {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ lamS : ℝ) (j m : ℕ)
    (x : Sym) : Prop :=
  |rungStressPairing F ℓ_conf M₁ K β_sc x m -
      lamS ^ 2 * rungStressPairing F ℓ_conf M₁ K β_sc x j| ≤
    θ * |lamS ^ 2 * rungStressPairing F ℓ_conf M₁ K β_sc x j|

/-- **THE CARRY OF THE THIRD CUMULANT WITH THE STRESS FIELD UP TO A FACTOR** from the level `j`
    to the rung `m`, within `θ`: the third cumulant of the reflected pair of two symbols with
    the stress field of a third at the rung differs from `λ` times the one at the level by at
    most `θ` times the size of the latter. -/
def StressThirdCarriedUpTo {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ lamS : ℝ) (j m : ℕ)
    (x₀ x₁ x₂ : Sym) : Prop :=
  |rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m -
      lamS * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j| ≤
    θ * |lamS * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j|

/-- **THE EXCESS AT A RUNG FROM THE SIX SMEARED NUMBERS OF A LEVEL AND THEIR CARRIES.** -/
theorem rung_excess_of_level_numbers_and_carries {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j m : ℕ}
    (x₀ x₁ x₂ : Sym)
    {δ' κ lam α cf ua ub uc w P Fl dl θ lamS W₀ W₁ W₂ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hl : 0 < lamS)
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * uc ^ 2 = κ)
    (lA : 0 ≤ rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ j ∧
      ua * rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ j ≤ lam * (α * W₀ ^ 2))
    (lB : 0 ≤ rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ j ∧
      ub * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ j ≤ lam * (α * W₁ ^ 2))
    (lC : |uc * rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ j| ≤ lam * (α * (W₀ * W₁)))
    (lC' : |uc * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ j| ≤ lam * (α * (W₀ * W₁)))
    (lD : dl ≤ rungStressPairing F ℓ_conf M₁ K β_sc x₂ j ∧
      w * rungStressPairing F ℓ_conf M₁ K β_sc x₂ j ≤ 10 * α * W₂ ^ 2)
    (lK : Fl * (W₀ * W₁ * W₂) ≤
      2 * P * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j)
    (cA : PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₀)
    (cB : PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₁)
    (cC : PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₁)
    (cC' : PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₀)
    (cD : StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₂)
    (cK : StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ∧
      (δ' * α ^ 2 * (W₀ * W₁) ^ 2 +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2 := by
  unfold PairingCarried at cA cB cC cC'
  unfold StressPairingCarriedUpTo at cD
  unfold StressThirdCarriedUpTo at cK
  exact carried_excess hua hub huc hw hP hα hlam hκ0 hFl0 hdl hθ0 hθ1 hl hW₀ hW₁ hW₂ hFl hκ
    lA lB lC lC' lD lK cA cB cC cC' cD cK hG

/-- **THE EXCESS AT THE LARGE RUNGS FROM THE SIX SMEARED NUMBERS OF ONE LEVEL AND THEIR
    CARRIES.** For three symbols supported in a ball of a radius `R < ℓ_conf` at times at least
    `t₀ > 0`, the first two apart: the bounds of their six smeared numbers at one level `j`,
    in the units of nonnegative weights `W₀`, `W₁`, `W₂` with `W₀ W₁ > 0`, the comparison of
    the scales with the factors of the carries and, at every large rung, the four carries of
    the pairings within `θ < 1` with the carries of the pairing of the stress field and of the
    third cumulant within `θ` up to a positive factor of the stress field of the rung, give
    the excess of the third cumulant with the stress field at the large rungs. -/
theorem stressExcessAtLargeRungs_of_level_numbers_and_carries {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x₀ x₁ x₂ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁) (hRℓ : R < ℓ_conf)
    (s₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (p₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (p₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (p₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (sep : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    {δ' κ lam α cf ua ub uc w P Fl dl θ W₀ W₁ W₂ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 < α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ' : 0 < δ')
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hW₂ : 0 ≤ W₂)
    (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * uc ^ 2 = κ)
    (lA : 0 ≤ rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ j ∧
      ua * rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ j ≤ lam * (α * W₀ ^ 2))
    (lB : 0 ≤ rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ j ∧
      ub * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ j ≤ lam * (α * W₁ ^ 2))
    (lC : |uc * rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ j| ≤ lam * (α * (W₀ * W₁)))
    (lC' : |uc * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ j| ≤ lam * (α * (W₀ * W₁)))
    (lD : dl ≤ rungStressPairing F ℓ_conf M₁ K β_sc x₂ j ∧
      w * rungStressPairing F ℓ_conf M₁ K β_sc x₂ j ≤ 10 * α * W₂ ^ 2)
    (lK : Fl * (W₀ * W₁ * W₂) ≤
      2 * P * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j)
    (hcar : ∀ᶠ m : ℕ in atTop, ∃ lamS : ℝ, 0 < lamS ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₀ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₀ ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₂ ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc := by
  unfold StressExcessAtLargeRungs
  exact ⟨x₀, x₁, x₂, R, t₀, δ₀₁, δ' * α ^ 2 * (W₀ * W₁) ^ 2, hR, ht₀, hδ₀₁, hRℓ,
    mul_pos (mul_pos hδ' (pow_pos hα 2)) (pow_pos (mul_pos hW₀ hW₁) 2),
    s₀, s₁, s₂, p₀, p₁, p₂, sep,
    hcar.mono fun _ hm ↦ by
      obtain ⟨lamS, hl, cA, cB, cC, cC', cD, cK⟩ := hm
      exact rung_excess_of_level_numbers_and_carries F ℓ_conf M₁ K β_sc x₀ x₁ x₂
        hua hub huc hw hP hα.le hlam hκ0 hFl0 hdl hθ0 hθ1 hl hW₀.le hW₁.le hW₂ hFl hκ
        lA lB lC lC' lD lK cA cB cC cC' cD cK hG⟩

/-! ## Section 4. The smeared numbers of symbols supported in single cells of a level -/

/-- A weighted double sum of numbers equal to `L` at the indices of nonzero weight. -/
theorem wsum2_eq {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (f : ι → ι → ℝ) {L : ℝ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i ≠ 0 → q j ≠ 0 → f i j = L) :
    ∑ i ∈ s, p i * ∑ j ∈ s, q j * f i j = (∑ i ∈ s, p i) * ((∑ j ∈ s, q j) * L) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hp : p i = 0
  · rw [hp, zero_mul, zero_mul]
  · congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hq : q j = 0
    · rw [hq, zero_mul, zero_mul]
    · rw [hf i hi j hj hp hq]

/-- A weighted triple sum of numbers equal to `L` at the indices of nonzero weight. -/
theorem wsum3_eq {ι : Type*} (s : Finset ι) (e p₁ p₀ : ι → ℝ) (Kc : ι → ι → ι → ℝ) {L : ℝ}
    (hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 → Kc σ τ ρ = L) :
    ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ =
      (∑ ρ ∈ s, e ρ) * ((∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * L)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  by_cases he : e ρ = 0
  · rw [he, zero_mul, zero_mul]
  · congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    by_cases hp₁ : p₁ τ = 0
    · rw [hp₁, zero_mul, zero_mul]
    · congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      by_cases hp₀ : p₀ σ = 0
      · rw [hp₀, zero_mul, zero_mul]
      · rw [hK σ hσ τ hτ ρ hρ hp₀ hp₁ he]

/-- A number within `W (W' (θ |L|))` of `W (W' L)`, with `W, W' ≥ 0`, is within
    `θ |W (W' L)|` of it. -/
theorem near_of_weights2 {S W W' L θ : ℝ} (hW : 0 ≤ W) (hW' : 0 ≤ W')
    (h : |S - W * (W' * L)| ≤ W * (W' * (θ * |L|))) :
    |S - W * (W' * L)| ≤ θ * |W * (W' * L)| := by
  have e : θ * |W * (W' * L)| = W * (W' * (θ * |L|)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hW, abs_of_nonneg hW']
    ring
  rw [e]
  exact h

/-- A number within `W₂ (W₁ (W₀ (θ |L|)))` of `W₂ (W₁ (W₀ L))`, with nonnegative weights, is
    within `θ |W₂ (W₁ (W₀ L))|` of it. -/
theorem near_of_weights3 {S W₂ W₁ W₀ L θ : ℝ} (hW₂ : 0 ≤ W₂) (hW₁ : 0 ≤ W₁) (hW₀ : 0 ≤ W₀)
    (h : |S - W₂ * (W₁ * (W₀ * L))| ≤ W₂ * (W₁ * (W₀ * (θ * |L|)))) :
    |S - W₂ * (W₁ * (W₀ * L))| ≤ θ * |W₂ * (W₁ * (W₀ * L))| := by
  have e : θ * |W₂ * (W₁ * (W₀ * L))| = W₂ * (W₁ * (W₀ * (θ * |L|))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hW₂, abs_of_nonneg hW₁, abs_of_nonneg hW₀]
    ring
  rw [e]
  exact h

/-- A site of the level `j` over the cell `n` of the level `j` is the site of `n`. -/
theorem eq_idxSite_of_over (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (j : ℕ)
    {n : Fin 4 → ℤ} {σ : Site4D (cube4 (twoLoopTorusSide M₁ K j))}
    (h : Over ℓ_conf M₁ K j j n σ) :
    σ = idxSite (cube4 (twoLoopTorusSide M₁ K j)) n := by
  unfold Over at h
  obtain ⟨v, hv, hσ⟩ := h
  rw [← hσ]
  unfold cellSite
  exact congrArg (idxSite (cube4 (twoLoopTorusSide M₁ K j))) (funext hv)

/-- The cell integrals of a symbol at a rung sum to the integral of the symbol. -/
theorem sum_rungCell_eq_symInt (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
    (x : Sym) :
    ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x σ = symInt x :=
  sum_cellCoeffR _ _ x

/-- The integral of a symbol with nonnegative real part is nonnegative. -/
theorem symInt_nonneg_of_re (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) : 0 ≤ symInt x := by
  rw [← sum_rungCell_eq_symInt ℓ_conf M₁ K m x]
  exact Finset.sum_nonneg fun σ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x hre σ

/-- **THE PAIRING OF TWO SYMBOLS OF SINGLE CELLS AT THEIR LEVEL.** For symbols supported in
    the cells `n` and `n'` of the level `j`, the reflected pairing of the smeared cube fields
    at the level `j` is the product of the integrals of the symbols times the pair of the two
    cells. -/
theorem rungPairing_level {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (x y : Sym) {n n' : Fin 4 → ℤ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n' μ) :
    rungPairing F ℓ_conf M₁ K β_sc x y j =
      symInt x * (symInt y * levelPair F ℓ_conf M₁ K β_sc j n n') := by
  have h := wsum2_eq Finset.univ (fun σ ↦ rungCell ℓ_conf M₁ K j x (cellRefl0 σ))
    (fun τ ↦ rungCell ℓ_conf M₁ K j y τ) (rungCubePair F ℓ_conf M₁ K β_sc j)
    (L := levelPair F ℓ_conf M₁ K β_sc j n n')
    (fun σ _ τ _ hσ hτ ↦ by
      have e1 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x hx hσ)
      have e2 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j y hy hτ)
      have e3 : σ = cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n) := by
        rw [← e1, cellRefl0_involutive]
      unfold levelPair
      rw [e3, e2])
  rw [sum_rungCell_refl ℓ_conf M₁ K j x, sum_rungCell_eq_symInt ℓ_conf M₁ K j x,
    sum_rungCell_eq_symInt ℓ_conf M₁ K j y] at h
  exact (rungPairing_eq_wsum F hℓ M₁ K β_sc j x y).trans h

/-- **THE PAIRING OF THE STRESS FIELD OF A SYMBOL OF A SINGLE CELL AT ITS LEVEL**: the square
    of the integral of the symbol times the pair of the stress field of the cell. -/
theorem rungStressPairing_level {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (x : Sym) {n : Fin 4 → ℤ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ) :
    rungStressPairing F ℓ_conf M₁ K β_sc x j =
      symInt x * (symInt x * levelStressPair F ℓ_conf M₁ K β_sc j n n) := by
  have h := wsum2_eq Finset.univ (fun σ ↦ rungCell ℓ_conf M₁ K j x (cellRefl0 σ))
    (fun τ ↦ rungCell ℓ_conf M₁ K j x τ) (rungStressPair F ℓ_conf M₁ K β_sc j)
    (L := levelStressPair F ℓ_conf M₁ K β_sc j n n)
    (fun σ _ τ _ hσ hτ ↦ by
      have e1 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x hx hσ)
      have e2 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x hx hτ)
      have e3 : σ = cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n) := by
        rw [← e1, cellRefl0_involutive]
      unfold levelStressPair
      rw [e3, e2])
  rw [sum_rungCell_refl ℓ_conf M₁ K j x, sum_rungCell_eq_symInt ℓ_conf M₁ K j x] at h
  exact (rungStressPairing_eq_wsum F hℓ M₁ K β_sc j x).trans h

/-- **THE THIRD CUMULANT WITH THE STRESS FIELD FOR SYMBOLS OF SINGLE CELLS AT THEIR LEVEL**: the
    product of the three integrals times the triple of the three cells. -/
theorem rungStressThird_level {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (x₀ x₁ x₂ : Sym) {n₀ n₁ n₂ : Fin 4 → ℤ}
    (hx₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₀ μ)
    (hx₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₁ μ)
    (hx₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₂ μ) :
    rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j =
      symInt x₂ * (symInt x₁ * (symInt x₀ * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂)) := by
  have h := wsum3_eq Finset.univ (fun ρ ↦ rungCell ℓ_conf M₁ K j x₂ ρ)
    (fun τ ↦ rungCell ℓ_conf M₁ K j x₁ (cellRefl0 τ))
    (fun σ ↦ rungCell ℓ_conf M₁ K j x₀ (cellRefl0 σ)) (rungTriple F ℓ_conf M₁ K β_sc j)
    (L := levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂)
    (fun σ _ τ _ ρ _ hσ hτ hρ ↦ by
      have e1 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x₀ hx₀ hσ)
      have e2 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x₁ hx₁ hτ)
      have e3 := eq_idxSite_of_over ℓ_conf M₁ K j
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j j x₂ hx₂ hρ)
      have e4 : σ = cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n₀) := by
        rw [← e1, cellRefl0_involutive]
      have e5 : τ = cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n₁) := by
        rw [← e2, cellRefl0_involutive]
      unfold levelTriple
      rw [e4, e5, e3])
  rw [sum_rungCell_refl ℓ_conf M₁ K j x₁, sum_rungCell_refl ℓ_conf M₁ K j x₀,
    sum_rungCell_eq_symInt ℓ_conf M₁ K j x₂, sum_rungCell_eq_symInt ℓ_conf M₁ K j x₁,
    sum_rungCell_eq_symInt ℓ_conf M₁ K j x₀] at h
  exact (rungStressThird_eq_wsum F hℓ M₁ K β_sc j x₀ x₁ x₂).trans h

/-- **THE CARRY OF THE PAIRING FROM THE CARRY OF THE PAIR OF THE CELLS.** For symbols with
    nonnegative real parts supported in the cells `n` and `n'` of the level `j`: the carry of
    the pair of the cube field cell by cell gives the carry of the pairing of the two
    symbols. -/
theorem pairingCarried_of_cubePairCarried {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {θ : ℝ} {j m : ℕ} (x y : Sym) {n n' : Fin 4 → ℤ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n' μ)
    (hxre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) (hyre : ∀ v : Spacetime4, 0 ≤ (y.1 v).re)
    (h : CubePairCarried F ℓ_conf M₁ K β_sc θ j m n n') :
    PairingCarried F ℓ_conf M₁ K β_sc θ j m x y := by
  unfold CubePairCarried at h
  have hWx := symInt_nonneg_of_re ℓ_conf M₁ K m x hxre
  have hWy := symInt_nonneg_of_re ℓ_conf M₁ K m y hyre
  have hnear := wsum2_near Finset.univ (fun σ ↦ rungCell ℓ_conf M₁ K m x (cellRefl0 σ))
    (fun τ ↦ rungCell ℓ_conf M₁ K m y τ) (rungCubePair F ℓ_conf M₁ K β_sc m)
    (L := levelPair F ℓ_conf M₁ K β_sc j n n')
    (ε := θ * |levelPair F ℓ_conf M₁ K β_sc j n n'|)
    (fun σ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x hxre (cellRefl0 σ))
    (fun τ _ ↦ rungCell_nonneg ℓ_conf M₁ K m y hyre τ)
    (fun σ _ τ _ hσ hτ ↦ h σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x hx hσ)
      (over_of_rungCell_ne_zero ℓ_conf M₁ K j m y hy hτ))
  rw [sum_rungCell_refl ℓ_conf M₁ K m x, sum_rungCell_eq_symInt ℓ_conf M₁ K m x,
    sum_rungCell_eq_symInt ℓ_conf M₁ K m y,
    ← rungPairing_eq_wsum F hℓ M₁ K β_sc m x y] at hnear
  unfold PairingCarried
  rw [rungPairing_level F hℓ M₁ K β_sc j x y hx hy]
  exact near_of_weights2 hWx hWy hnear

/-- **THE CARRY OF THE PAIRING OF THE STRESS FIELD FROM THE CARRY CELL BY CELL.** For a symbol
    with nonnegative real part supported in the cell `n` of the level `j`: the carry of the
    pair of the stress field up to a factor, cell by cell, gives the carry of the pairing of
    the smeared stress field up to the same factor. -/
theorem stressPairingCarriedUpTo_of_cells {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {θ lamS : ℝ} {j m : ℕ} (x : Sym) {n : Fin 4 → ℤ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ)
    (hxre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (h : StressPairCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n n) :
    StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x := by
  unfold StressPairCarriedUpTo at h
  have hWx := symInt_nonneg_of_re ℓ_conf M₁ K m x hxre
  have hnear := wsum2_near Finset.univ (fun σ ↦ rungCell ℓ_conf M₁ K m x (cellRefl0 σ))
    (fun τ ↦ rungCell ℓ_conf M₁ K m x τ) (rungStressPair F ℓ_conf M₁ K β_sc m)
    (L := lamS ^ 2 * levelStressPair F ℓ_conf M₁ K β_sc j n n)
    (ε := θ * |lamS ^ 2 * levelStressPair F ℓ_conf M₁ K β_sc j n n|)
    (fun σ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x hxre (cellRefl0 σ))
    (fun τ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x hxre τ)
    (fun σ _ τ _ hσ hτ ↦ h σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x hx hσ)
      (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x hx hτ))
  rw [sum_rungCell_refl ℓ_conf M₁ K m x, sum_rungCell_eq_symInt ℓ_conf M₁ K m x,
    ← rungStressPairing_eq_wsum F hℓ M₁ K β_sc m x] at hnear
  unfold StressPairingCarriedUpTo
  rw [rungStressPairing_level F hℓ M₁ K β_sc j x hx]
  have e : lamS ^ 2 * (symInt x * (symInt x * levelStressPair F ℓ_conf M₁ K β_sc j n n)) =
      symInt x * (symInt x * (lamS ^ 2 * levelStressPair F ℓ_conf M₁ K β_sc j n n)) := by
    ring
  rw [e]
  exact near_of_weights2 hWx hWx hnear

/-- **THE CARRY OF THE THIRD CUMULANT WITH THE STRESS FIELD FROM THE CARRY CELL BY CELL.** For
    symbols with nonnegative real parts supported in the cells `n₀`, `n₁`, `n₂` of the level
    `j`: the carry of the triple up to a factor, cell by cell, gives the carry of the third
    cumulant of the smeared fields up to the same factor. -/
theorem stressThirdCarriedUpTo_of_cells {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {θ lamS : ℝ} {j m : ℕ} (x₀ x₁ x₂ : Sym) {n₀ n₁ n₂ : Fin 4 → ℤ}
    (hx₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₀ μ)
    (hx₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₁ μ)
    (hx₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₂ μ)
    (hre₀ : ∀ v : Spacetime4, 0 ≤ (x₀.1 v).re) (hre₁ : ∀ v : Spacetime4, 0 ≤ (x₁.1 v).re)
    (hre₂ : ∀ v : Spacetime4, 0 ≤ (x₂.1 v).re)
    (h : TripleCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n₀ n₁ n₂) :
    StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂ := by
  unfold TripleCarriedUpTo at h
  have hW₀ := symInt_nonneg_of_re ℓ_conf M₁ K m x₀ hre₀
  have hW₁ := symInt_nonneg_of_re ℓ_conf M₁ K m x₁ hre₁
  have hW₂ := symInt_nonneg_of_re ℓ_conf M₁ K m x₂ hre₂
  have hnear := wsum3_near Finset.univ (fun ρ ↦ rungCell ℓ_conf M₁ K m x₂ ρ)
    (fun τ ↦ rungCell ℓ_conf M₁ K m x₁ (cellRefl0 τ))
    (fun σ ↦ rungCell ℓ_conf M₁ K m x₀ (cellRefl0 σ)) (rungTriple F ℓ_conf M₁ K β_sc m)
    (L := lamS * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂)
    (ε := θ * |lamS * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂|)
    (fun ρ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x₂ hre₂ ρ)
    (fun τ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x₁ hre₁ (cellRefl0 τ))
    (fun σ _ ↦ rungCell_nonneg ℓ_conf M₁ K m x₀ hre₀ (cellRefl0 σ))
    (fun σ _ τ _ ρ _ hσ hτ hρ ↦ h σ τ ρ
      (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ hσ)
      (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ hτ)
      (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ hρ))
  rw [sum_rungCell_refl ℓ_conf M₁ K m x₁, sum_rungCell_refl ℓ_conf M₁ K m x₀,
    sum_rungCell_eq_symInt ℓ_conf M₁ K m x₂, sum_rungCell_eq_symInt ℓ_conf M₁ K m x₁,
    sum_rungCell_eq_symInt ℓ_conf M₁ K m x₀,
    ← rungStressThird_eq_wsum F hℓ M₁ K β_sc m x₀ x₁ x₂] at hnear
  unfold StressThirdCarriedUpTo
  rw [rungStressThird_level F hℓ M₁ K β_sc j x₀ x₁ x₂ hx₀ hx₁ hx₂]
  have e : lamS * (symInt x₂ * (symInt x₁ *
        (symInt x₀ * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂))) =
      symInt x₂ * (symInt x₁ *
        (symInt x₀ * (lamS * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂))) := by
    ring
  rw [e]
  exact near_of_weights3 hW₂ hW₁ hW₀ hnear

/-! ## Section 5. The excess from the cell numbers of one level and the smeared carries -/

/-- **THE EXCESS AT THE LARGE RUNGS FROM THE CELL NUMBERS OF ONE LEVEL AND THE CARRIES OF THE
    SMEARED NUMBERS.** For three symbols with positive integrals, supported in a ball of a
    radius `R < ℓ_conf` at times at least `t₀ > 0`, the first two apart, with supports in the
    cells `n₀`, `n₁`, `n₂` of the level `j`: the bounds of the six numbers of the cells of the
    level, the comparison of the scales with the factors of the carries and, at every large
    rung, the four carries of the pairings of the symbols within `θ < 1` with the carries of
    the pairing of the stress field and of the third cumulant within `θ` up to a positive
    factor of the stress field of the rung, give the excess of the third cumulant with the
    stress field at the large rungs. -/
theorem stressExcessAtLargeRungs_of_level_and_smeared_carries {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x₀ x₁ x₂ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁) (hRℓ : R < ℓ_conf)
    (s₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (s₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (p₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (p₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (p₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (sep : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    {n₀ n₁ n₂ : Fin 4 → ℤ}
    (hx₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₀ μ)
    (hx₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₁ μ)
    (hx₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₂ μ)
    (hint₀ : 0 < symInt x₀) (hint₁ : 0 < symInt x₁) (hint₂ : 0 < symInt x₂)
    {δ' κ lam α cf ua ub uc w P Fl dl θ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 < α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ' : 0 < δ')
    (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * uc ^ 2 = κ)
    (lA : 0 ≤ levelPair F ℓ_conf M₁ K β_sc j n₀ n₀ ∧
      ua * levelPair F ℓ_conf M₁ K β_sc j n₀ n₀ ≤ lam * α)
    (lB : 0 ≤ levelPair F ℓ_conf M₁ K β_sc j n₁ n₁ ∧
      ub * levelPair F ℓ_conf M₁ K β_sc j n₁ n₁ ≤ lam * α)
    (lC : |uc * levelPair F ℓ_conf M₁ K β_sc j n₀ n₁| ≤ lam * α)
    (lC' : |uc * levelPair F ℓ_conf M₁ K β_sc j n₁ n₀| ≤ lam * α)
    (lD : dl ≤ levelStressPair F ℓ_conf M₁ K β_sc j n₂ n₂ ∧
      w * levelStressPair F ℓ_conf M₁ K β_sc j n₂ n₂ ≤ 10 * α)
    (lK : Fl ≤ 2 * P * levelTriple F ℓ_conf M₁ K β_sc j n₀ n₁ n₂)
    (hcar : ∀ᶠ m : ℕ in atTop, ∃ lamS : ℝ, 0 < lamS ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₀ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₀ ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₂ ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc := by
  have eA := rungPairing_level F hℓ M₁ K β_sc j x₀ x₀ hx₀ hx₀
  have eB := rungPairing_level F hℓ M₁ K β_sc j x₁ x₁ hx₁ hx₁
  have eC := rungPairing_level F hℓ M₁ K β_sc j x₀ x₁ hx₀ hx₁
  have eC' := rungPairing_level F hℓ M₁ K β_sc j x₁ x₀ hx₁ hx₀
  have eD := rungStressPairing_level F hℓ M₁ K β_sc j x₂ hx₂
  have eK := rungStressThird_level F hℓ M₁ K β_sc j x₀ x₁ x₂ hx₀ hx₁ hx₂
  have h01 : 0 ≤ symInt x₀ * symInt x₁ := mul_nonneg hint₀.le hint₁.le
  refine stressExcessAtLargeRungs_of_level_numbers_and_carries F M₁ K β_sc (j := j)
    x₀ x₁ x₂ hR ht₀ hδ₀₁ hRℓ s₀ s₁ s₂ p₀ p₁ p₂ sep (lam := lam) (α := α)
    (dl := dl * symInt x₂ ^ 2) (W₀ := symInt x₀) (W₁ := symInt x₁) (W₂ := symInt x₂)
    hua hub huc hw hP hα hlam hκ0 hFl0 (mul_pos hdl (pow_pos hint₂ 2)) hθ0 hθ1 hδ'
    hint₀ hint₁ hint₂.le hFl hκ ?_ ?_ ?_ ?_ ?_ ?_ hcar hG
  · rw [eA]
    have h := mul_le_mul_of_nonneg_left lA.2 (sq_nonneg (symInt x₀))
    exact ⟨mul_nonneg hint₀.le (mul_nonneg hint₀.le lA.1), by linarith⟩
  · rw [eB]
    have h := mul_le_mul_of_nonneg_left lB.2 (sq_nonneg (symInt x₁))
    exact ⟨mul_nonneg hint₁.le (mul_nonneg hint₁.le lB.1), by linarith⟩
  · rw [eC]
    obtain ⟨g1, g2⟩ := abs_le.mp lC
    have h1 := mul_le_mul_of_nonneg_left g1 h01
    have h2 := mul_le_mul_of_nonneg_left g2 h01
    rw [abs_le]
    constructor <;> linarith
  · rw [eC']
    obtain ⟨g1, g2⟩ := abs_le.mp lC'
    have h1 := mul_le_mul_of_nonneg_left g1 h01
    have h2 := mul_le_mul_of_nonneg_left g2 h01
    rw [abs_le]
    constructor <;> linarith
  · rw [eD]
    have h1 := mul_le_mul_of_nonneg_left lD.1 (sq_nonneg (symInt x₂))
    have h2 := mul_le_mul_of_nonneg_left lD.2 (sq_nonneg (symInt x₂))
    exact ⟨by linarith, by linarith⟩
  · rw [eK]
    have h := mul_le_mul_of_nonneg_left lK (mul_nonneg h01 hint₂.le)
    linarith

end

end Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D
