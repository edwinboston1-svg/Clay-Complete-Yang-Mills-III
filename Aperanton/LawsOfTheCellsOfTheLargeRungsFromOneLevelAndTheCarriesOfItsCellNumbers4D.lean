/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
import Aperanton.ClaySpecFlatLimit4D

/-!
# The laws of the cells of the large rungs from one level and the carries of its cell numbers

Namespace `Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D`.

## What it binds

The laws of the cells of a rung and the excess at the large rungs from them (`RungCellLaws`,
`stressExcessAtLargeRungs_of_cellLaws`, with `rungCell`, `rungCubePair`, `rungStressPair`,
`rungTriple` and `rungCell_nonneg`); a point of the support in a cell of nonzero cell integral
(`cellCoeff_ne_zero_exists`); the total of the cell integrals of a symbol (`sum_cellCoeffR`,
`symInt`).

## What it holds

1. NUMBERS CARRIED WITHIN A FACTOR (`carried_nonneg`, `carried_abs`, `carried_two_sided`,
   `carried_floor`). For `0 ≤ θ < 1` and `|X - A| ≤ θ |A|`: from `0 ≤ A` and `u A ≤ lam α`:
   `0 ≤ X` and `u X ≤ (1 + θ) lam α`; from `|u A| ≤ lam α`: `|u X| ≤ (1 + θ) lam α`; from
   `0 < dl ≤ A` and `w A ≤ T`: `(1 - θ) dl ≤ X` and `w / (1 + θ) · X ≤ T`; from `0 ≤ Fl` and
   `Fl ≤ 2 P A`, `P > 0`: `(1 - θ) Fl ≤ 2 P X`.
2. A CELL OF A RUNG OVER A CELL OF A LEVEL (`Over`, `over_of_rungCell_ne_zero`). The cell `σ` of
   the rung `m` lies over the cell `n` of the level `j` when it is the cell of a point whose
   cell at the level `j` is `n`. For a symbol whose support lies in the cell `n` of the level
   `j`, every cell of a rung with a nonzero cell integral lies over `n`.
3. THE NUMBERS OF A LEVEL AND THEIR CARRIES (`levelPair`, `levelStressPair`, `levelTriple`,
   `CubePairCarried`, `StressPairCarried`, `TripleCarried`). With `θ₀` the reflection of the
   cells: `levelPair j n n'` is `rungCubePair` of the level `j` at the cells `θ₀ n`, `n'`;
   `levelStressPair` the same with `rungStressPair`; `levelTriple j n n' n''` is `rungTriple` at
   `θ₀ n`, `θ₀ n'`, `n''`. `CubePairCarried θ j m n n'`: for all cells `σ`, `τ` of the rung `m`
   with `θ₀ σ` over `n` and `τ` over `n'`, `rungCubePair` at `σ`, `τ` is within `θ` times the
   size of `levelPair j n n'` of it; the two others in the same words.
4. THE LAWS OF THE CELLS OF A RUNG FROM A LEVEL AND ITS CARRIES
   (`rungCellLaws_of_level_and_carries`). For three symbols with nonnegative real parts whose
   supports lie in the cells `n₀`, `n₁`, `n₂` of the level `j`, the third of positive integral:
   if the six numbers of the level have the bounds of the laws (the two pairs of a cube field
   with itself nonnegative with `ua`, `ub` times them at most `lam α`; `uc` times the two mixed
   pairs at most `lam α` in size; the pair of the stress field between `dl > 0` and `10 α / w`;
   `Fl ≤ 2 P` times the triple), the six carries hold within `θ < 1` to the rung `m`, and
   `40 P² (κ ua ub + ((1 + θ) lam)² (ua ub + uc²)) ≤ ((1 - θ) cf)² ua ub uc² w / (1 + θ)`,
   then `RungCellLaws` holds at the rung `m` with the constant
   `δ' α² (symInt x₀ · symInt x₁)²`.
5. THE EXCESS AT THE LARGE RUNGS FROM ONE LEVEL AND ITS CARRIES
   (`stressExcessAtLargeRungs_of_level_and_carries`). With the supports of the three symbols in
   a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, the first two apart, positive
   integrals, `δ' > 0` and `α > 0`: if the six carries hold within `θ` at every large rung,
   then `StressExcessAtLargeRungs` holds.

## The constants at the values their hypotheses force

The carries enter the comparison through three factors: `(1 + θ)²` on the pairs, `(1 - θ)²` on
the square of the floor of the triple and `1 / (1 + θ)` on the scale of the pair of the stress
field. With the entered constants of single cells of SU(2) at the positions `t`, `2 t` (cube
fields) and `t` (stress field) (`cf² = 3.5034`, `lam = 101 / 100`, `κ = 1`), the two sides of
the comparison stand `123.9` apart at `θ = 0`; at `θ = 1 / 2` the left side grows by `1.98`
and the right side falls by `6`, and the two sides stand `10.4` apart; at `θ = 3 / 4` they
stand `1.69` apart.

## The controls

At `θ = 0` the carries say that every cell number of the rung is the number of the level, and
4 is `RungCellLaws` with the constants of the level. At `m = j` a cell lies over `n` exactly
when it is the cell `n`, and the carries hold with `θ = 0`. The statement 4 asks the carries
only for the six arrangements of cells that the three symbols meet.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (the hypothesis `StressExcessAtLargeRungs` of the end theorem of SU(2),
root 2489): by 5 it follows from the laws of six cell numbers at ONE level and from the carry
of the pair of the cube field, of the pair of the stress field and of the triple from that
level to the large rungs, each within a fixed factor.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D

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

/-! ## Section 1. Numbers carried within a factor -/

/-- A nonnegative number with an upper bound, carried within a factor. -/
theorem carried_nonneg {X A θ u lam α : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hu : 0 < u)
    (hA : 0 ≤ A) (huA : u * A ≤ lam * α) (h : |X - A| ≤ θ * |A|) :
    0 ≤ X ∧ u * X ≤ (1 + θ) * lam * α := by
  rw [abs_of_nonneg hA] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : 0 ≤ (1 - θ) * A := mul_nonneg (by linarith) hA
  have h4 : X ≤ (1 + θ) * A := by linarith
  have h5 : u * X ≤ u * ((1 + θ) * A) := mul_le_mul_of_nonneg_left h4 hu.le
  have h6 : (1 + θ) * (u * A) ≤ (1 + θ) * (lam * α) :=
    mul_le_mul_of_nonneg_left huA (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- A number bounded in size, carried within a factor. -/
theorem carried_abs {X C θ u lam α : ℝ} (hθ0 : 0 ≤ θ) (hu : 0 < u)
    (huC : |u * C| ≤ lam * α) (h : |X - C| ≤ θ * |C|) :
    |u * X| ≤ (1 + θ) * lam * α := by
  have h1 : |X| ≤ (1 + θ) * |C| := by
    have h2 := abs_add_le (X - C) C
    rw [sub_add_cancel] at h2
    linarith
  rw [abs_mul, abs_of_pos hu] at huC ⊢
  have h3 : u * |X| ≤ u * ((1 + θ) * |C|) := mul_le_mul_of_nonneg_left h1 hu.le
  have h4 : (1 + θ) * (u * |C|) ≤ (1 + θ) * (lam * α) :=
    mul_le_mul_of_nonneg_left huC (by linarith)
  linarith

/-- A number between a positive floor and a ceiling, carried within a factor. -/
theorem carried_two_sided {X D θ w dl T : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hdl : 0 < dl) (hD : dl ≤ D) (hwD : w * D ≤ T) (h : |X - D| ≤ θ * |D|) :
    (1 - θ) * dl ≤ X ∧ w / (1 + θ) * X ≤ T := by
  have hD0 : 0 ≤ D := hdl.le.trans hD
  rw [abs_of_nonneg hD0] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h1θ : (0 : ℝ) < 1 + θ := by linarith
  have h3 : (1 - θ) * dl ≤ (1 - θ) * D := mul_le_mul_of_nonneg_left hD (by linarith)
  have h4 : X ≤ (1 + θ) * D := by linarith
  have h5 : w / (1 + θ) * X ≤ w / (1 + θ) * ((1 + θ) * D) :=
    mul_le_mul_of_nonneg_left h4 (div_pos hw h1θ).le
  have e : w / (1 + θ) * ((1 + θ) * D) = w * D := by
    rw [← mul_assoc, div_mul_cancel₀ _ h1θ.ne']
  rw [e] at h5
  exact ⟨by linarith, h5.trans hwD⟩

/-- A floor of a number, carried within a factor. -/
theorem carried_floor {X K₀ θ P Fl : ℝ} (hθ1 : θ < 1) (hP : 0 < P)
    (hFl0 : 0 ≤ Fl) (hK : Fl ≤ 2 * P * K₀) (h : |X - K₀| ≤ θ * |K₀|) :
    (1 - θ) * Fl ≤ 2 * P * X := by
  have h2P : (0 : ℝ) < 2 * P := by linarith
  have hK0 : 0 ≤ K₀ := by
    by_contra hneg
    have h1 : 2 * P * K₀ < 0 := mul_neg_of_pos_of_neg h2P (not_le.mp hneg)
    linarith
  rw [abs_of_nonneg hK0] at h
  obtain ⟨h1, -⟩ := abs_le.mp h
  have h3 : (1 - θ) * K₀ ≤ X := by linarith
  have h4 : 2 * P * ((1 - θ) * K₀) ≤ 2 * P * X := mul_le_mul_of_nonneg_left h3 h2P.le
  have h5 : (1 - θ) * Fl ≤ (1 - θ) * (2 * P * K₀) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  linarith

/-! ## Section 2. A cell of a rung over a cell of a level -/

/-- **A cell of the rung `m` over a cell of the level `j`**: the cell `σ` is the cell, at the
    rung `m`, of a point whose cell at the level `j` is `n`. -/
def Over (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (j m : ℕ) (n : Fin 4 → ℤ)
    (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) : Prop :=
  ∃ v : Spacetime4, (∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ) ∧
    cellSite (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) v = σ

/-- For a symbol whose support lies in the cell `n` of the level `j`, a cell of a rung with a
    nonzero cell integral lies over `n`. -/
theorem over_of_rungCell_ne_zero (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (j m : ℕ)
    (x : Sym) {n : Fin 4 → ℤ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ)
    {σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))}
    (h : rungCell ℓ_conf M₁ K m x σ ≠ 0) : Over ℓ_conf M₁ K j m n σ := by
  have hc : cellCoeff (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 σ ≠
      0 := by
    intro h0
    apply h
    unfold rungCell cellCoeffR
    rw [h0, Complex.zero_re]
  obtain ⟨v, hv, hσ⟩ := cellCoeff_ne_zero_exists hc
  unfold Over
  exact ⟨v, hx v hv, hσ⟩

/-! ## Section 3. The numbers of a level and their carries -/

/-- **The pair of the cube fields of two cells of a level**, the first cell reflected. -/
def levelPair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (n n' : Fin 4 → ℤ) : ℝ :=
  rungCubePair F ℓ_conf M₁ K β_sc j
    (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n))
    (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n')

/-- **The pair of the stress fields of two cells of a level**, the first cell reflected. -/
def levelStressPair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (n n' : Fin 4 → ℤ) : ℝ :=
  rungStressPair F ℓ_conf M₁ K β_sc j
    (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n))
    (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n')

/-- **The triple of three cells of a level**, the two cells of the cube fields reflected. -/
def levelTriple {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (n n' n'' : Fin 4 → ℤ) : ℝ :=
  rungTriple F ℓ_conf M₁ K β_sc j
    (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n))
    (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n'))
    (idxSite (cube4 (twoLoopTorusSide M₁ K j)) n'')

/-- **THE CARRY OF THE PAIR OF THE CUBE FIELD** from the cells `n`, `n'` of the level `j` to
    the rung `m`, within `θ`. -/
def CubePairCarried {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ : ℝ) (j m : ℕ)
    (n n' : Fin 4 → ℤ) : Prop :=
  ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
    Over ℓ_conf M₁ K j m n (cellRefl0 σ) → Over ℓ_conf M₁ K j m n' τ →
      |rungCubePair F ℓ_conf M₁ K β_sc m σ τ - levelPair F ℓ_conf M₁ K β_sc j n n'| ≤
        θ * |levelPair F ℓ_conf M₁ K β_sc j n n'|

/-- **THE CARRY OF THE PAIR OF THE STRESS FIELD** from the cells `n`, `n'` of the level `j` to
    the rung `m`, within `θ`. -/
def StressPairCarried {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ : ℝ) (j m : ℕ)
    (n n' : Fin 4 → ℤ) : Prop :=
  ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
    Over ℓ_conf M₁ K j m n (cellRefl0 σ) → Over ℓ_conf M₁ K j m n' τ →
      |rungStressPair F ℓ_conf M₁ K β_sc m σ τ - levelStressPair F ℓ_conf M₁ K β_sc j n n'| ≤
        θ * |levelStressPair F ℓ_conf M₁ K β_sc j n n'|

/-- **THE CARRY OF THE TRIPLE** from the cells `n`, `n'`, `n''` of the level `j` to the rung
    `m`, within `θ`. -/
def TripleCarried {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (θ : ℝ) (j m : ℕ)
    (n n' n'' : Fin 4 → ℤ) : Prop :=
  ∀ σ τ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
    Over ℓ_conf M₁ K j m n (cellRefl0 σ) → Over ℓ_conf M₁ K j m n' (cellRefl0 τ) →
      Over ℓ_conf M₁ K j m n'' ρ →
        |rungTriple F ℓ_conf M₁ K β_sc m σ τ ρ - levelTriple F ℓ_conf M₁ K β_sc j n n' n''| ≤
          θ * |levelTriple F ℓ_conf M₁ K β_sc j n n' n''|

/-! ## Section 4. The laws of the cells of a rung from a level and its carries -/

/-- **THE LAWS OF THE CELLS OF A RUNG FROM A LEVEL AND ITS CARRIES.** For three symbols with
    nonnegative real parts whose supports lie in the cells `n₀`, `n₁`, `n₂` of the level `j`,
    the third of positive integral: the bounds of the six numbers of the level, the six
    carries within `θ < 1` to the rung `m` and the comparison of the scales with the factors of
    the carries give the laws of the cells of the rung `m`. -/
theorem rungCellLaws_of_level_and_carries {G : Type*} [Group G] [TopologicalSpace G]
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
    {δ' κ lam α cf ua ub uc w P Fl dl θ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl) (hdl : 0 < dl)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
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
    (cD : StressPairCarried F ℓ_conf M₁ K β_sc θ j m n₂ n₂)
    (cK : TripleCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₁ n₂)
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
  unfold RungCellLaws
  refine ⟨δ', κ, (1 + θ) * lam, α, (1 - θ) * cf, ua, ub, uc, w / (1 + θ), P, (1 - θ) * Fl,
    (1 - θ) * dl, hua, hub, huc, div_pos hw h1θ, hP, hα, mul_nonneg h1θ.le hlam, hκ0,
    mul_nonneg h1θ'.le hFl0, mul_pos h1θ' hdl, ?_, hκ, ?_, ?_,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₀ hre₀ σ,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₁ hre₁ σ,
    fun σ ↦ rungCell_nonneg ℓ_conf M₁ K m x₂ hre₂ σ, ?_, ?_, ?_, ?_, ?_, ?_, hG⟩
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
  · exact fun σ τ h1 h2 ↦ carried_two_sided hθ0 hθ1 hw hdl lD.1 lD.2
      (cD σ τ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h2))
  · exact fun σ τ ρ h1 h2 h3 ↦ carried_floor hθ1 hP hFl0 lK
      (cK σ τ ρ (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₀ hx₀ h1)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₁ hx₁ h2)
        (over_of_rungCell_ne_zero ℓ_conf M₁ K j m x₂ hx₂ h3))

/-! ## Section 5. The excess at the large rungs from one level and its carries -/

/-- **THE EXCESS AT THE LARGE RUNGS FROM ONE LEVEL AND ITS CARRIES.** For three symbols with
    nonnegative real parts and positive integrals, supported in a ball of a radius
    `R < ℓ_conf` at times at least `t₀ > 0`, the first two apart, with supports in the cells
    `n₀`, `n₁`, `n₂` of the level `j`: the bounds of the six numbers of the level, the six
    carries within `θ < 1` at every large rung and the comparison of the scales with the
    factors of the carries give the excess of the third cumulant with the stress field at the
    large rungs. -/
theorem stressExcessAtLargeRungs_of_level_and_carries {G : Type*} [Group G]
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
    (hcar : ∀ᶠ m : ℕ in atTop,
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₀ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₁ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₁ ∧
      CubePairCarried F ℓ_conf M₁ K β_sc θ j m n₁ n₀ ∧
      StressPairCarried F ℓ_conf M₁ K β_sc θ j m n₂ n₂ ∧
      TripleCarried F ℓ_conf M₁ K β_sc θ j m n₀ n₁ n₂)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + ((1 + θ) * lam) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - θ) * cf) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + θ)))) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc :=
  stressExcessAtLargeRungs_of_cellLaws F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hδ₀₁ hRℓ
    (mul_pos (mul_pos hδ' (pow_pos hα 2)) (pow_pos (mul_pos hint₀ hint₁) 2))
    s₀ s₁ s₂ p₀ p₁ p₂ sep
    (hcar.mono fun _ hm ↦ rungCellLaws_of_level_and_carries F ℓ_conf M₁ K β_sc x₀ x₁ x₂
      hx₀ hx₁ hx₂ hre₀ hre₁ hre₂ hint₂ hua hub huc hw hP hα.le hlam hκ0 hFl0 hdl hθ0 hθ1
      hFl hκ lA lB lC lC' lD lK hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2 hG)

end

end Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D
