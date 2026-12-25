/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D

/-!
# The laws of the cells of the large rungs from one level with the stress carries up to a factor

Namespace `Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D`.

## What it binds

The laws of the cells of a rung and the excess at the large rungs from them (`RungCellLaws`,
`stressExcessAtLargeRungs_of_cellLaws`, root 2532), whose scales are chosen rung by rung; the
numbers of a level, the cells of a rung over a cell of a level, the carry of the pair of the
cube field and the four statements on a number carried within a factor (`levelPair`,
`levelStressPair`, `levelTriple`, `Over`, `CubePairCarried`, `carried_nonneg`, `carried_abs`,
`carried_two_sided`, `carried_floor`, root 2540).

## What it holds

1. THE BOUNDS UNDER A FACTOR (`two_sided_under_factor`, `floor_under_factor`,
   `comparison_under_factor`). For a factor `λ > 0`: a number `D` with `dl ≤ D` and
   `w D ≤ T` gives `λ² dl ≤ λ² D` and `(w / λ²) (λ² D) ≤ T`; a floor `Fl ≤ 2 P K₀` gives
   `Fl ≤ 2 (P / λ) (λ K₀)`; and the comparison of the scales with `P`, `w` gives the
   comparison with `P / λ`, `w / λ²`.
2. THE CARRIES UP TO A FACTOR (`StressPairCarriedUpTo`, `TripleCarriedUpTo`,
   `stressPairCarriedUpTo_one`, `tripleCarriedUpTo_one`, `stressPairCarried_floor`). The pair
   of the stress field is carried within `θ` up to the factor `λ` when, at every arrangement
   of cells of the rung over the cells of the level, the pair of the rung is within `θ` of
   `λ²` times the pair of the level; the triple, when the triple of the rung is within `θ` of
   `λ` times the triple of the level. The carries of root 2540 are the carries up to the
   factor one. Under the carry with the factor one the pair of the rung is at least `1 - θ`
   times a nonnegative pair of the level.
3. THE LAWS OF THE CELLS OF A RUNG (`rungCellLaws_of_level_and_scaled_carries`). The bounds of
   the six numbers of the level, the four carries of the pair of the cube field within
   `θ < 1`, the carries of the pair of the stress field and of the triple within `θ` up to one
   factor `λ > 0`, and the comparison of the scales give `RungCellLaws` at the rung, with the
   scale of the pair of the stress field `w / λ² / (1 + θ)`, the scale of the triple `P / λ`,
   the floor of the pair of the stress field `(1 - θ) λ² dl`, and the constant
   `δ' α² (∫ x₀ ∫ x₁)²`, in which `λ` does not stand.
4. THE EXCESS AT THE LARGE RUNGS (`stressExcessAtLargeRungs_of_level_and_scaled_carries`).
   With the carries at every large rung, each rung with a factor of its own: the excess of the
   third cumulant with the stress field at the large rungs, `StressExcessAtLargeRungs`.

## Why a factor

The excess `(δ₄ + A B + C C') D ≤ K²` has the pair of the stress field `D` on its left side
and the square of the triple `K`, which holds one stress field, on its right side: both sides
are multiplied by `λ²` when the stress field is multiplied by `λ`. A reading at the desk, with
no statement of the kernel behind it: the stress field of a rung is the plaquette bilinear at
the scale `a⁻⁴`, which is the conserved tensor times one power of the inverse coupling, so
along rungs with growing couplings `β` its pair at a fixed distance falls like `(β_j / β_m)²`
against the pair of the level `j`, and the triple like `β_j / β_m`; the pair of the cube field
does not fall. On such rungs the carry with the factor one fails from a rung on
(`stressPairCarried_floor`), and the carry up to the factor `β_j / β_m` is the statement that
is asked.

## The constants at the values their hypotheses force

The factor enters the laws of the rung through three scales and leaves the comparison as it
is: `comparison_under_factor` divides its two sides by `λ²`. The constant of the excess is
`δ' α² (∫ x₀ ∫ x₁)²` at every rung and every factor. At the factor one the statements 3 and 4
are those of root 2540. No bound of the factor is asked: it may tend to zero along the rungs.

## The controls

With the factor one the carries are those of root 2540 (`stressPairCarriedUpTo_one`,
`tripleCarriedUpTo_one`). The two carries share one factor: with the pair multiplied by `μ²`
and the triple by `λ`, the excess asks `(δ₄ + A B + C C') D ≤ (λ / μ)² K²`, which fails for
`λ / μ` small. The forged claim offers the floor of the triple with its scale divided by the
factor and the number not multiplied by it.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (the hypothesis `StressExcessAtLargeRungs` of the end theorem of SU(2),
root 2489): it follows from six bounds at one level and, at the later rungs, four carries of
the pair of the cube field with the carries of the pair of the stress field and of the triple
up to a factor of the stress field of the rung. The carries are the hypotheses.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D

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
open Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D

/-! ## Section 1. The bounds of a number and of the scales under a factor -/

/-- A number between a floor and a ceiling, multiplied by the square of a positive factor: the
    floor is multiplied by the square and the scale of the ceiling is divided by it. -/
theorem two_sided_under_factor {D dl w T lamS : ℝ} (hl : 0 < lamS) (hD : dl ≤ D)
    (hwD : w * D ≤ T) :
    lamS ^ 2 * dl ≤ lamS ^ 2 * D ∧ w / lamS ^ 2 * (lamS ^ 2 * D) ≤ T := by
  have h2 : (0 : ℝ) < lamS ^ 2 := pow_pos hl 2
  have e : w / lamS ^ 2 * (lamS ^ 2 * D) = w * D := by
    rw [← mul_assoc, div_mul_cancel₀ _ h2.ne']
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_left hD h2.le, hwD⟩

/-- A floor of a number, multiplied by a positive factor: the scale of the floor is divided by
    the factor. -/
theorem floor_under_factor {K₀ P Fl lamS : ℝ} (hl : 0 < lamS) (hK : Fl ≤ 2 * P * K₀) :
    Fl ≤ 2 * (P / lamS) * (lamS * K₀) := by
  have h1 : 2 * (P / lamS) * (lamS * K₀) = 2 * P * K₀ * (lamS / lamS) := by ring
  rw [h1, div_self hl.ne', mul_one]
  exact hK

/-- **The comparison of the scales under a factor of the stress field**: with the scale of the
    triple divided by the factor and the scale of the pair of the stress field divided by its
    square, the two sides of the comparison are divided by the square of the factor. -/
theorem comparison_under_factor {κ ua ub uc w P L C θ lamS : ℝ} (hl : 0 < lamS)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + L ^ 2 * (ua * ub + uc ^ 2)) ≤
      C ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    40 * (P / lamS) ^ 2 * (κ * (ua * ub) + L ^ 2 * (ua * ub + uc ^ 2)) ≤
      C ^ 2 * (ua * ub * uc ^ 2 * (w / lamS ^ 2 / (1 + θ))) := by
  have h2 : (0 : ℝ) < lamS ^ 2 := pow_pos hl 2
  have h := mul_le_mul_of_nonneg_right hG (inv_pos.mpr h2).le
  have e1 : 40 * (P / lamS) ^ 2 * (κ * (ua * ub) + L ^ 2 * (ua * ub + uc ^ 2)) =
      40 * P ^ 2 * (κ * (ua * ub) + L ^ 2 * (ua * ub + uc ^ 2)) * (lamS ^ 2)⁻¹ := by
    ring
  have e2 : C ^ 2 * (ua * ub * uc ^ 2 * (w / lamS ^ 2 / (1 + θ))) =
      C ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ))) * (lamS ^ 2)⁻¹ := by
    ring
  rw [e1, e2]
  exact h

/-! ## Section 2. The carries of the stress pair and of the triple up to a factor -/

/-- **THE CARRY OF THE PAIR OF THE STRESS FIELD UP TO A FACTOR** from the cells `n`, `n'` of
    the level `j` to the rung `m`, within `θ`: at every arrangement of cells of the rung over
    the cells of the level, the pair of the rung is within `θ` of the square of the factor
    times the pair of the level. -/
def StressPairCarriedUpTo {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ lamS : ℝ) (j m : ℕ)
    (n n' : Fin 4 → ℤ) : Prop :=
  ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
    Over ℓ_conf M₁ K j m n (cellRefl0 σ) → Over ℓ_conf M₁ K j m n' τ →
      |rungStressPair F ℓ_conf M₁ K β_sc m σ τ -
          lamS ^ 2 * levelStressPair F ℓ_conf M₁ K β_sc j n n'| ≤
        θ * |lamS ^ 2 * levelStressPair F ℓ_conf M₁ K β_sc j n n'|

/-- **THE CARRY OF THE TRIPLE UP TO A FACTOR** from the cells `n`, `n'`, `n''` of the level `j`
    to the rung `m`, within `θ`: the triple of the rung is within `θ` of the factor times the
    triple of the level. -/
def TripleCarriedUpTo {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ lamS : ℝ) (j m : ℕ)
    (n n' n'' : Fin 4 → ℤ) : Prop :=
  ∀ σ τ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
    Over ℓ_conf M₁ K j m n (cellRefl0 σ) → Over ℓ_conf M₁ K j m n' (cellRefl0 τ) →
      Over ℓ_conf M₁ K j m n'' ρ →
        |rungTriple F ℓ_conf M₁ K β_sc m σ τ ρ -
            lamS * levelTriple F ℓ_conf M₁ K β_sc j n n' n''| ≤
          θ * |lamS * levelTriple F ℓ_conf M₁ K β_sc j n n' n''|

/-- The carry of the pair of the stress field of root 2540 is the carry up to the factor one. -/
theorem stressPairCarriedUpTo_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ : ℝ} {j m : ℕ}
    {n n' : Fin 4 → ℤ} (h : StressPairCarried F ℓ_conf M₁ K β_sc θ j m n n') :
    StressPairCarriedUpTo F ℓ_conf M₁ K β_sc θ 1 j m n n' := by
  unfold StressPairCarriedUpTo
  intro σ τ h1 h2
  rw [one_pow, one_mul]
  exact h σ τ h1 h2

/-- The carry of the triple of root 2540 is the carry up to the factor one. -/
theorem tripleCarriedUpTo_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ : ℝ} {j m : ℕ}
    {n n' n'' : Fin 4 → ℤ} (h : TripleCarried F ℓ_conf M₁ K β_sc θ j m n n' n'') :
    TripleCarriedUpTo F ℓ_conf M₁ K β_sc θ 1 j m n n' n'' := by
  unfold TripleCarriedUpTo
  intro σ τ ρ h1 h2 h3
  rw [one_mul]
  exact h σ τ ρ h1 h2 h3

/-- **The carry with the factor one keeps the pair of the rung above the pair of the level**:
    under the carry of the pair of the stress field within `θ`, at cells of the rung over the
    cells of the level, the pair of the rung is at least `1 - θ` times a nonnegative pair of
    the level. -/
theorem stressPairCarried_floor {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ : ℝ} {j m : ℕ}
    {n n' : Fin 4 → ℤ} (h : StressPairCarried F ℓ_conf M₁ K β_sc θ j m n n')
    (hL : 0 ≤ levelStressPair F ℓ_conf M₁ K β_sc j n n')
    {σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m))}
    (h1 : Over ℓ_conf M₁ K j m n (cellRefl0 σ)) (h2 : Over ℓ_conf M₁ K j m n' τ) :
    (1 - θ) * levelStressPair F ℓ_conf M₁ K β_sc j n n' ≤
      rungStressPair F ℓ_conf M₁ K β_sc m σ τ := by
  have h3 := h σ τ h1 h2
  rw [abs_of_nonneg hL] at h3
  have h4 := (abs_le.mp h3).1
  linarith

/-! ## Section 3. The laws of the cells of a rung from a level and its carries up to a factor -/

/-- **THE LAWS OF THE CELLS OF A RUNG FROM A LEVEL AND ITS CARRIES UP TO A FACTOR.** For three
    symbols with nonnegative real parts whose supports lie in the cells `n₀`, `n₁`, `n₂` of the
    level `j`, the third of positive integral: the bounds of the six numbers of the level, the
    four carries of the pair of the cube field within `θ < 1`, the carries of the pair of the
    stress field and of the triple within `θ` up to one positive factor of the stress field,
    and the comparison of the scales give the laws of the cells of the rung `m`. -/
theorem rungCellLaws_of_level_and_scaled_carries {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j m : ℕ}
    (x₀ x₁ x₂ : Sym) {n₀ n₁ n₂ : Fin 4 → ℤ}
    (hx₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₀ μ)
    (hx₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₁ μ)
    (hx₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n₂ μ)
    (hre₀ : ∀ v : Spacetime4, 0 ≤ (x₀.1 v).re) (hre₁ : ∀ v : Spacetime4, 0 ≤ (x₁.1 v).re)
    (hre₂ : ∀ v : Spacetime4, 0 ≤ (x₂.1 v).re) (hint₂ : 0 < symInt x₂)
    {δ' κ lam α cf ua ub uc w P Fl dl θ lamS : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hl : 0 < lamS)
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
    (cA : CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₀)
    (cB : CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₁)
    (cC : CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₁)
    (cC' : CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₀)
    (cD : StressPairCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n₂ n₂)
    (cK : TripleCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n₀ n₁ n₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    RungCellLaws F ℓ_conf M₁ K β_sc x₀ x₁ x₂
      (δ' * α ^ 2 * (symInt x₀ * symInt x₁) ^ 2) m := by
  have hs₀ : ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₀ σ =
      symInt x₀ := sum_cellCoeffR _ _ x₀
  have hs₁ : ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₁ σ =
      symInt x₁ := sum_cellCoeffR _ _ x₁
  have hs₂ : ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)), rungCell ℓ_conf M₁ K m x₂ σ =
      symInt x₂ := sum_cellCoeffR _ _ x₂
  have h1θ : (0 : ℝ) < 1 + θ := by linarith
  have h1θ' : (0 : ℝ) < 1 - θ := by linarith
  have hl2 : (0 : ℝ) < lamS ^ 2 := pow_pos hl 2
  obtain ⟨sD1, sD2⟩ := two_sided_under_factor hl lD.1 lD.2
  have sK := floor_under_factor hl lK
  unfold RungCellLaws
  refine ⟨δ', κ, (1 + θ) * lam, α, (1 - θ) * cf, ua, ub, uc, w / lamS ^ 2 / (1 + θ),
    P / lamS, (1 - θ) * Fl, (1 - θ) * (lamS ^ 2 * dl), hua, hub, huc,
    div_pos (div_pos hw hl2) h1θ, div_pos hP hl, hα, mul_nonneg h1θ.le hlam, hκ0,
    mul_nonneg h1θ'.le hFl0, mul_pos h1θ' (mul_pos hl2 hdl), ?_, hκ, ?_, ?_,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₀ hre₀ σ,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₁ hre₁ σ,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₂ hre₂ σ, ?_, ?_, ?_, ?_, ?_, ?_,
    comparison_under_factor hl hG⟩
  · rw [mul_pow, mul_pow, hFl]
    ring
  · exact le_of_eq (by rw [hs₀, hs₁])
  · rw [hs₂]
    exact hint₂
  · exact fun σ τ h1 h2 ↦ carried_nonneg hθ0 hθ1 hua lA.1 lA.2
      (cA σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h2))
  · exact fun σ τ h1 h2 ↦ carried_nonneg hθ0 hθ1 hub lB.1 lB.2
      (cB σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h2))
  · exact fun σ τ h1 h2 ↦ carried_abs hθ0 huc lC
      (cC σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h2))
  · exact fun σ τ h1 h2 ↦ carried_abs hθ0 huc lC'
      (cC' σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h2))
  · exact fun σ τ h1 h2 ↦ carried_two_sided hθ0 hθ1 (div_pos hw hl2) (mul_pos hl2 hdl)
      sD1 sD2
      (cD σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h2))
  · exact fun σ τ ρ h1 h2 h3 ↦ carried_floor hθ1 (div_pos hP hl) hFl0 sK
      (cK σ τ ρ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h2)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h3))

/-! ## Section 4. The excess at the large rungs from one level and its carries up to a factor -/

/-- **THE EXCESS AT THE LARGE RUNGS FROM ONE LEVEL AND ITS CARRIES UP TO A FACTOR.** For three
    symbols with nonnegative real parts and positive integrals, supported in a ball of a radius
    `R < ℓ_conf` at times at least `t₀ > 0`, the first two apart, with supports in the cells
    `n₀`, `n₁`, `n₂` of the level `j`: the bounds of the six numbers of the level, the
    comparison of the scales with the factors of the carries and, at every large rung, the four
    carries of the pair of the cube field within `θ < 1` with the carries of the pair of the
    stress field and of the triple within `θ` up to a positive factor of the stress field of
    the rung, give the excess of the third cumulant with the stress field at the large rungs. -/
theorem stressExcessAtLargeRungs_of_level_and_scaled_carries {G : Type*} [Group G]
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
    (hre₀ : ∀ v : Spacetime4, 0 ≤ (x₀.1 v).re) (hre₁ : ∀ v : Spacetime4, 0 ≤ (x₁.1 v).re)
    (hre₂ : ∀ v : Spacetime4, 0 ≤ (x₂.1 v).re)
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
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₀ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₁ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₁ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₀ ∧
      StressPairCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n₂ n₂ ∧
      TripleCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m n₀ n₁ n₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc :=
  stressExcessAtLargeRungs_of_cellLaws F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hδ₀₁ hRℓ
    (mul_pos (mul_pos hδ' (pow_pos hα 2)) (pow_pos (mul_pos hint₀ hint₁) 2))
    s₀ s₁ s₂ p₀ p₁ p₂ sep
    (hcar.mono fun _ hm ↦ by
      obtain ⟨lamS, hl, cA, cB, cC, cC', cD, cK⟩ := hm
      exact rungCellLaws_of_level_and_scaled_carries F ℓ_conf M₁ K β_sc x₀ x₁ x₂
        hx₀ hx₁ hx₂ hre₀ hre₁ hre₂ hint₂ hua hub huc hw hP hα.le hlam hκ0 hFl0 hdl hθ0 hθ1 hl
        hFl hκ lA lB lC lC' lD lK cA cB cC cC' cD cK hG)

end

end Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D
