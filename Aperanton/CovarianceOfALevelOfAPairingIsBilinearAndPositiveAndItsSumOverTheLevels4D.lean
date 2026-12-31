/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

/-!
# The covariance of a level of a pairing is bilinear and positive, and its sum over the levels

Namespace
`Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D`.

## What it binds

The letters of root 2589 on a ladder of `r` block steps over a box `Nc`: the mean of a level
`levelMean`, the mean of one block step at the weight of a level `levelStep`, the blocks
`towerBlock` of a function of the finest field, the covariance of a level `levelCov`, the rules
`levelMean_succ`, `levelMean_sub`, `towerBlock_top`, `towerBlock_step`, `continuous_towerBlock`,
`levelStep_mul_sub`, and the split `ymExpect4D_mul_sub_eq_sum_levelCov`; the weight of a level
`towerLevelWeight` with `towerLevelWeight_props` (root 845); the block kernel `stapledBlockKer`.

## What it proves

1. A MEAN UNDER A DENSITY (`density_mean_add`, `density_mean_const_mul`, `density_mean_nonneg`,
   `two_mul_mul_abs_le_of_quadratic_nonneg`). The quotient of the integral of `D P` by the
   integral of `D` is additive in `P` for integrable `D P`, homogeneous in `P`, and nonnegative
   for nonnegative `D`, `P`. For real `a`, `b`, `c` with `0 ≤ a + 2 t b + t² c` at every real
   `t`: `2 τ |b| ≤ a + τ² c` at every real `τ`.
2. THE MEAN OF ONE BLOCK STEP (`levelStep_eq_div`, `levelStep_add`, `levelStep_const_mul`,
   `levelStep_nonneg`). `levelStep P X` is the integral of kernel times the weight of the level
   times `P` over the integral of kernel times the weight; it is additive on continuous
   functions, homogeneous, and nonnegative on nonnegative functions.
3. THE BLOCKS (`towerBlock_add`, `towerBlock_const_mul`). At every level `k ≤ r` the block of a
   sum of two continuous functions is the sum of the blocks, and the block of `c F` is `c`
   times the block of `F`.
4. THE MEAN OF A LEVEL (`levelMean_add`, `levelMean_const_mul`, `levelMean_nonneg`).
5. THE COVARIANCE OF A LEVEL IS THE INCREMENT OF THE MEAN OF THE PRODUCT OF THE BLOCKS
   (`levelCov_eq_sub`). For `j < r` and continuous `H`, `F`: `levelCov H F j` is the mean at the
   level `j + 1` of the product of the blocks of `H` and `F` at that level, less the mean at the
   level `j` of the product of their blocks at the level `j`.
6. IT IS SYMMETRIC AND BILINEAR (`levelCov_comm`, `levelCov_add_right`,
   `levelCov_const_mul_right`, `levelCov_sum_right`, `levelCov_weighted_sum_right`,
   `levelCov_weighted_sum_left`). For `j < r` and continuous functions:
   `levelCov H (∑ i, c i φ i) j = ∑ i, c i levelCov H (φ i) j`, and the same in the first place.
7. IT IS POSITIVE (`levelCov_self_nonneg`, `two_mul_mul_abs_levelCov_le`).
   `0 ≤ levelCov F F j` at every level, and for `j < r`, continuous `H`, `F` and every real `τ`:
   `2 τ |levelCov H F j| ≤ levelCov H H j + τ² levelCov F F j`.
8. THE SUM OVER THE LEVELS (`sum_levelCov_self_le`, `two_mul_mul_sum_abs_levelCov_le`). For a
   continuous `F` the sum over `j < r` of `levelCov F F j` is at most Wilson's mean of `F²`; for
   continuous `H`, `F` and every real `τ`: `2 τ ∑_{j < r} |levelCov H F j|` is at most Wilson's
   mean of `H²` plus `τ²` times Wilson's mean of `F²`, whatever the number `r` of block steps.

## From which hypotheses

A continuous plaquette function invariant under conjugation (the two hypotheses of
`towerLevelWeight_props`) and continuous functions of the finest field. Statements 1, 2 (but
for the additivity), 3 (homogeneity) and `levelCov_comm` take no continuity.

## The row

Root 2589 holds the split of Wilson's mean of a product into the term of the level `0` and
the covariances of the levels, with `levelMean_sub`, `levelStep_mul_sub` and the two rules of
the blocks; the increment form of the covariance of a level stands inside its proof of the
split. Roots 2592 and 2596 bound the covariance of the top level for SU(2); root 2597 reads the
three numbers of the excess at a rung as a term of a lower level plus the covariances of the
levels. The smeared fields of those numbers are sums over the cells of the rung of local
fields: by statement 6 the covariance of a level of two such sums is the double sum over the
cells of the covariances of the cell fields, so a bound of the covariance of a level for two
local fields at separated cells passes to the three numbers. Searched on 2026-12-25: no theorem
of the library on `levelCov`, `towerBlock`, `levelStep` or `levelMean` beyond those of roots
2589, 2592 and 2596.

## The constants at the values the hypotheses force

No constant enters statements 1 to 7. In statement 8 at `τ = 1` the sum of the absolute values
of the covariances of the levels is at most half of the sum of the two second moments; at
`τ² = E H² / E F²` it is at most `sqrt (E H²) sqrt (E F²)`: the bound does not grow with the
number of the levels.

## The controls

At `H = F` statement 5 telescopes over `j < r` to Wilson's mean of `F²` less the mean at the
level `0` of the square of the block, the split of root 2589 at `c = 0`. With `c = 0` the
homogeneity gives `levelCov H 0 j = 0`. At `τ = 0` the inequality of statement 7 reads
`0 ≤ levelCov H H j`.

## The field it works towards

The four-point conjunct of the second premise (`StressExcessAtLargeRungs`, root 2489) through
the three numbers of root 2597: the covariances of the levels of two sums over cells, cell by
cell; and the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371) through the same
split of a pairing.

## The names it supplies

`density_mean_add`; `density_mean_const_mul`; `density_mean_nonneg`;
`two_mul_mul_abs_le_of_quadratic_nonneg`; `levelStep_eq_div`; `levelStep_add`;
`levelStep_const_mul`; `levelStep_nonneg`; `towerBlock_add`; `towerBlock_const_mul`;
`levelMean_add`; `levelMean_const_mul`; `levelMean_nonneg`; `levelCov_eq_sub`; `levelCov_comm`;
`levelCov_add_right`; `levelCov_const_mul_right`; `levelCov_sum_right`;
`levelCov_weighted_sum_right`; `levelCov_weighted_sum_left`; `levelCov_self_nonneg`;
`two_mul_mul_abs_levelCov_le`; `sum_levelCov_self_le`; `two_mul_mul_sum_abs_levelCov_le`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous plaquette function invariant
under conjugation, every sharpness sequence, every coupling, every coarsest box with nonzero
sides, every number `r` of block steps.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

/-! ## Section 1. A mean under a density -/

/-- **(1) `density_mean_add`.** The mean under a density is additive: for integrable `D P` and
    `D Q`, the integral of `D (P + Q)` over the integral of `D` is the sum of the two
    quotients. -/
theorem density_mean_add {α : Type*} [MeasurableSpace α] (ν : Measure α) {D P Q : α → ℝ}
    (hDP : Integrable (fun u ↦ D u * P u) ν) (hDQ : Integrable (fun u ↦ D u * Q u) ν) :
    (∫ u, D u * (P u + Q u) ∂ν) / (∫ u, D u ∂ν) =
      (∫ u, D u * P u ∂ν) / (∫ u, D u ∂ν) + (∫ u, D u * Q u ∂ν) / (∫ u, D u ∂ν) := by
  have e : (fun u ↦ D u * (P u + Q u)) = fun u ↦ D u * P u + D u * Q u := by
    funext u
    ring
  rw [e, integral_add hDP hDQ, add_div]

/-- **(1) `density_mean_const_mul`.** The mean under a density is homogeneous. -/
theorem density_mean_const_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (D P : α → ℝ) (c : ℝ) :
    (∫ u, D u * (c * P u) ∂ν) / (∫ u, D u ∂ν) =
      c * ((∫ u, D u * P u ∂ν) / (∫ u, D u ∂ν)) := by
  have e : (fun u ↦ D u * (c * P u)) = fun u ↦ c * (D u * P u) := by
    funext u
    ring
  rw [e, integral_const_mul, mul_div_assoc]

/-- **(1) `density_mean_nonneg`.** The mean of a nonnegative function under a nonnegative
    density is nonnegative. -/
theorem density_mean_nonneg {α : Type*} [MeasurableSpace α] (ν : Measure α) {D P : α → ℝ}
    (hD : ∀ u, 0 ≤ D u) (hP : ∀ u, 0 ≤ P u) :
    0 ≤ (∫ u, D u * P u ∂ν) / (∫ u, D u ∂ν) :=
  div_nonneg (integral_nonneg fun u ↦ mul_nonneg (hD u) (hP u)) (integral_nonneg hD)

/-- **(1) `two_mul_mul_abs_le_of_quadratic_nonneg`.** For real `a`, `b`, `c` with
    `0 ≤ a + t b + t (b + t c)` at every real `t`: `2 τ |b| ≤ a + τ² c` at every real `τ`. -/
theorem two_mul_mul_abs_le_of_quadratic_nonneg {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a + t * b + t * (b + t * c)) (τ : ℝ) :
    2 * τ * |b| ≤ a + τ ^ 2 * c := by
  have h1 := h τ
  have h2 := h (-τ)
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    nlinarith [h1, h2]
  · rw [abs_of_nonpos hb]
    nlinarith [h1, h2]

/-! ## Section 2. The mean of one block step -/

/-- **(2) `levelStep_eq_div`.** The mean of one block step at the weight of the level `k + 1`
    is the integral of kernel times weight times the function over the integral of kernel
    times weight. -/
theorem levelStep_eq_div
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) (R : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) :
    levelStep s aSeq β₀ Nc r k R X =
      (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
              (aSeq k) U X *
            towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * R U
          ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) /
        (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
              (aSeq k) U X *
            towerLevelWeight G s aSeq β₀ Nc r (k + 1) U
          ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) := by
  unfold levelStep weightCondFluctExpect stepStapledWeight
  simp only [mul_assoc]

/-- **(2) `levelStep_add`.** The mean of one block step is additive on continuous functions. -/
theorem levelStep_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {P Q : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (X : Link4D (scaleBox4D k Nc) → G) :
    levelStep s aSeq β₀ Nc r k (fun U ↦ P U + Q U) X =
      levelStep s aSeq β₀ Nc r k P X + levelStep s aSeq β₀ Nc r k Q X := by
  obtain ⟨hW1c, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
  have hDc : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          U X *
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
      (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) hs (aSeq k) X).mul hW1c
  have hiP : Integrable (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          U X *
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U)
      (linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
    integrable_continuous_linkHaar4D G (hDc.mul hP)
  have hiQ : Integrable (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          U X *
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * Q U)
      (linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
    integrable_continuous_linkHaar4D G (hDc.mul hQ)
  rw [levelStep_eq_div s aSeq β₀ Nc r k (fun U ↦ P U + Q U) X,
    levelStep_eq_div s aSeq β₀ Nc r k P X, levelStep_eq_div s aSeq β₀ Nc r k Q X]
  exact density_mean_add (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (D := fun U ↦ stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
        (aSeq k) U X *
      towerLevelWeight G s aSeq β₀ Nc r (k + 1) U) hiP hiQ

/-- **(2) `levelStep_const_mul`.** The mean of one block step is homogeneous. -/
theorem levelStep_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) (c : ℝ) (P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) :
    levelStep s aSeq β₀ Nc r k (fun U ↦ c * P U) X = c * levelStep s aSeq β₀ Nc r k P X := by
  rw [levelStep_eq_div s aSeq β₀ Nc r k (fun U ↦ c * P U) X,
    levelStep_eq_div s aSeq β₀ Nc r k P X]
  exact density_mean_const_mul (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (fun U ↦ stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
        (aSeq k) U X *
      towerLevelWeight G s aSeq β₀ Nc r (k + 1) U) P c

/-- **(2) `levelStep_nonneg`.** The mean of one block step of a nonnegative function is
    nonnegative. -/
theorem levelStep_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : ∀ U, 0 ≤ P U) (X : Link4D (scaleBox4D k Nc) → G) :
    0 ≤ levelStep s aSeq β₀ Nc r k P X := by
  obtain ⟨_, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
  rw [levelStep_eq_div s aSeq β₀ Nc r k P X]
  exact density_mean_nonneg (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (D := fun U ↦ stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
        (aSeq k) U X *
      towerLevelWeight G s aSeq β₀ Nc r (k + 1) U)
    (fun U ↦ (mul_pos (stapledBlockKer_pos G hs (aSeq k) U X) (hW1pos U)).le) hP

/-! ## Section 3. The blocks -/

/-- **(3) `towerBlock_add`.** At every level `k ≤ r` the block of a sum of two continuous
    functions is the sum of the blocks. -/
theorem towerBlock_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (k : ℕ) (hk : k ≤ r)
    (X : Link4D (scaleBox4D k Nc) → G) :
    towerBlock s aSeq β₀ Nc r (fun U ↦ F₁ U + F₂ U) k X =
      towerBlock s aSeq β₀ Nc r F₁ k X + towerBlock s aSeq β₀ Nc r F₂ k X := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · have ih : towerBlock s aSeq β₀ Nc r (fun U ↦ F₁ U + F₂ U) (k + 1) =
        fun Y ↦ towerBlock s aSeq β₀ Nc r F₁ (k + 1) Y +
          towerBlock s aSeq β₀ Nc r F₂ (k + 1) Y :=
      funext fun Y ↦ towerBlock_add hs hs_conj aSeq β₀ Nc r h₁ h₂ (k + 1) hlt Y
    rw [towerBlock_step s aSeq β₀ Nc hlt (fun U ↦ F₁ U + F₂ U), ih,
      towerBlock_step s aSeq β₀ Nc hlt F₁, towerBlock_step s aSeq β₀ Nc hlt F₂]
    exact levelStep_add hs hs_conj aSeq β₀ Nc r k
      (continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₁ (k + 1) hlt)
      (continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₂ (k + 1) hlt) X
  · obtain rfl : k = r := le_antisymm hk hge
    rw [towerBlock_top, towerBlock_top, towerBlock_top]
termination_by r - k

/-- **(3) `towerBlock_const_mul`.** At every level `k ≤ r` the block of `c F` is `c` times the
    block of `F`. -/
theorem towerBlock_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (c : ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (k : ℕ) (hk : k ≤ r) (X : Link4D (scaleBox4D k Nc) → G) :
    towerBlock s aSeq β₀ Nc r (fun U ↦ c * F U) k X =
      c * towerBlock s aSeq β₀ Nc r F k X := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · have ih : towerBlock s aSeq β₀ Nc r (fun U ↦ c * F U) (k + 1) =
        fun Y ↦ c * towerBlock s aSeq β₀ Nc r F (k + 1) Y :=
      funext fun Y ↦ towerBlock_const_mul s aSeq β₀ Nc r c F (k + 1) hlt Y
    rw [towerBlock_step s aSeq β₀ Nc hlt (fun U ↦ c * F U), ih,
      towerBlock_step s aSeq β₀ Nc hlt F]
    exact levelStep_const_mul s aSeq β₀ Nc r k c (towerBlock s aSeq β₀ Nc r F (k + 1)) X
  · obtain rfl : k = r := le_antisymm hk hge
    rw [towerBlock_top, towerBlock_top]
termination_by r - k

/-! ## Section 4. The mean of a level -/

/-- **(4) `levelMean_add`.** The mean of a level is additive on continuous functions. -/
theorem levelMean_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {g₁ g₂ : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ g₁ X + g₂ X) =
      levelMean s aSeq β₀ Nc r k g₁ + levelMean s aSeq β₀ Nc r k g₂ := by
  obtain ⟨hWc, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  have h1 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r k X * g₁ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₁)
  have h2 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r k X * g₂ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₂)
  unfold levelMean
  exact density_mean_add (linkHaar4D G (scaleBox4D k Nc)) h1 h2

/-- **(4) `levelMean_const_mul`.** The mean of a level is homogeneous. -/
theorem levelMean_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) (c : ℝ) (g : (Link4D (scaleBox4D k Nc) → G) → ℝ) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ c * g X) = c * levelMean s aSeq β₀ Nc r k g := by
  unfold levelMean
  exact density_mean_const_mul (linkHaar4D G (scaleBox4D k Nc))
    (towerLevelWeight G s aSeq β₀ Nc r k) g c

/-- **(4) `levelMean_nonneg`.** The mean of a level of a nonnegative function is nonnegative. -/
theorem levelMean_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hg : ∀ X, 0 ≤ g X) : 0 ≤ levelMean s aSeq β₀ Nc r k g := by
  obtain ⟨_, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  unfold levelMean
  exact density_mean_nonneg (linkHaar4D G (scaleBox4D k Nc)) (fun X ↦ (hWpos X).le) hg

/-! ## Section 5. The covariance of a level as an increment -/

/-- **(5) `levelCov_eq_sub`.** THE COVARIANCE OF A LEVEL IS THE INCREMENT OF THE MEAN OF THE
    PRODUCT OF THE BLOCKS: for `j < r` and continuous `H`, `F`, `levelCov H F j` is the mean at
    the level `j + 1` of the product of the blocks of `H` and `F`, less the mean at the level
    `j` of the product of their blocks. -/
theorem levelCov_eq_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    levelCov s aSeq β₀ Nc r H F j =
      levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U *
            towerBlock s aSeq β₀ Nc r F (j + 1) U) -
        levelMean s aSeq β₀ Nc r j
          (fun X ↦ towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F j X) := by
  have hH1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hF1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
  have hHj := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH j hj.le
  have hFj := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF j hj.le
  have eH : ∀ X : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r H (j + 1)) X =
        towerBlock s aSeq β₀ Nc r H j X := fun X ↦ by
    rw [towerBlock_step s aSeq β₀ Nc hj H]
  have eF : ∀ X : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r F (j + 1)) X =
        towerBlock s aSeq β₀ Nc r F j X := fun X ↦ by
    rw [towerBlock_step s aSeq β₀ Nc hj F]
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j
          (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - towerBlock s aSeq β₀ Nc r H j X) *
            (towerBlock s aSeq β₀ Nc r F (j + 1) U - towerBlock s aSeq β₀ Nc r F j X)) X =
        levelStep s aSeq β₀ Nc r j
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U *
              towerBlock s aSeq β₀ Nc r F (j + 1) U) X -
          towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F j X := fun X ↦ by
    have h := levelStep_mul_sub hs hs_conj aSeq β₀ Nc r j hH1 hF1 0 X
    simp only [sub_zero] at h
    rw [eH X, eF X] at h
    linarith [h]
  have hA : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F j X) := hHj.mul hFj
  have hC : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      levelStep s aSeq β₀ Nc r j
        (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U *
          towerBlock s aSeq β₀ Nc r F (j + 1) U) X) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hH1.mul hF1)
  unfold levelCov
  rw [funext hpt, levelMean_sub hs hs_conj aSeq β₀ Nc r j hC hA,
    ← levelMean_succ hs hs_conj aSeq β₀ Nc hj
      (P := fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U *
        towerBlock s aSeq β₀ Nc r F (j + 1) U) (hH1.mul hF1)]

/-! ## Section 6. Symmetry and bilinearity -/

/-- **(6) `levelCov_comm`.** The covariance of a level is symmetric. -/
theorem levelCov_comm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (H F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (j : ℕ) :
    levelCov s aSeq β₀ Nc r H F j = levelCov s aSeq β₀ Nc r F H j := by
  unfold levelCov
  refine congrArg (levelMean s aSeq β₀ Nc r j) (funext fun X ↦ ?_)
  refine congrArg (fun P ↦ levelStep s aSeq β₀ Nc r j P X) (funext fun U ↦ ?_)
  ring

/-- **(6) `levelCov_add_right`.** The covariance of a level is additive in its second place. -/
theorem levelCov_add_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {H F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    levelCov s aSeq β₀ Nc r H (fun U ↦ F₁ U + F₂ U) j =
      levelCov s aSeq β₀ Nc r H F₁ j + levelCov s aSeq β₀ Nc r H F₂ j := by
  have hH1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hHj := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH j hj.le
  have a1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₁ (j + 1) hj
  have a2 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₂ (j + 1) hj
  have b1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₁ j hj.le
  have b2 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r h₂ j hj.le
  have h12 : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ F₁ U + F₂ U) := h₁.add h₂
  have m1 : Continuous (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦
      towerBlock s aSeq β₀ Nc r H (j + 1) U * towerBlock s aSeq β₀ Nc r F₁ (j + 1) U) :=
    hH1.mul a1
  have m2 : Continuous (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦
      towerBlock s aSeq β₀ Nc r H (j + 1) U * towerBlock s aSeq β₀ Nc r F₂ (j + 1) U) :=
    hH1.mul a2
  have n1 : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F₁ j X) := hHj.mul b1
  have n2 : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F₂ j X) := hHj.mul b2
  have e1 : (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦
        towerBlock s aSeq β₀ Nc r H (j + 1) U *
          towerBlock s aSeq β₀ Nc r (fun U ↦ F₁ U + F₂ U) (j + 1) U) =
      fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U * towerBlock s aSeq β₀ Nc r F₁ (j + 1) U +
        towerBlock s aSeq β₀ Nc r H (j + 1) U * towerBlock s aSeq β₀ Nc r F₂ (j + 1) U := by
    funext U
    rw [towerBlock_add hs hs_conj aSeq β₀ Nc r h₁ h₂ (j + 1) hj U]
    ring
  have e0 : (fun X : Link4D (scaleBox4D j Nc) → G ↦
        towerBlock s aSeq β₀ Nc r H j X *
          towerBlock s aSeq β₀ Nc r (fun U ↦ F₁ U + F₂ U) j X) =
      fun X ↦ towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F₁ j X +
        towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F₂ j X := by
    funext X
    rw [towerBlock_add hs hs_conj aSeq β₀ Nc r h₁ h₂ j hj.le X]
    ring
  rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH h12,
    levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH h₁,
    levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH h₂, e1, e0,
    levelMean_add hs hs_conj aSeq β₀ Nc r (j + 1) m1 m2,
    levelMean_add hs hs_conj aSeq β₀ Nc r j n1 n2]
  ring

/-- **(6) `levelCov_const_mul_right`.** The covariance of a level is homogeneous in its second
    place. -/
theorem levelCov_const_mul_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    (c : ℝ) :
    levelCov s aSeq β₀ Nc r H (fun U ↦ c * F U) j = c * levelCov s aSeq β₀ Nc r H F j := by
  have hcF : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ c * F U) :=
    continuous_const.mul hF
  have e1 : (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦
        towerBlock s aSeq β₀ Nc r H (j + 1) U *
          towerBlock s aSeq β₀ Nc r (fun U ↦ c * F U) (j + 1) U) =
      fun U ↦ c * (towerBlock s aSeq β₀ Nc r H (j + 1) U *
        towerBlock s aSeq β₀ Nc r F (j + 1) U) := by
    funext U
    rw [towerBlock_const_mul s aSeq β₀ Nc r c F (j + 1) hj U]
    ring
  have e0 : (fun X : Link4D (scaleBox4D j Nc) → G ↦
        towerBlock s aSeq β₀ Nc r H j X *
          towerBlock s aSeq β₀ Nc r (fun U ↦ c * F U) j X) =
      fun X ↦ c * (towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F j X) := by
    funext X
    rw [towerBlock_const_mul s aSeq β₀ Nc r c F j hj.le X]
    ring
  rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH hcF,
    levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH hF, e1, e0,
    levelMean_const_mul s aSeq β₀ Nc r (j + 1) c, levelMean_const_mul s aSeq β₀ Nc r j c]
  ring

/-- **(6) `levelCov_sum_right`.** The covariance of a level of `H` with a finite sum of
    continuous functions is the sum of the covariances. -/
theorem levelCov_sum_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r) {ι : Type*} (t : Finset ι)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    {Fs : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hFs : ∀ i, Continuous (Fs i)) :
    levelCov s aSeq β₀ Nc r H (fun U ↦ ∑ i ∈ t, Fs i U) j =
      ∑ i ∈ t, levelCov s aSeq β₀ Nc r H (Fs i) j := by
  classical
  refine Finset.induction_on t ?_ ?_
  · have e : (fun U : Link4D (scaleBox4D r Nc) → G ↦ ∑ i ∈ (∅ : Finset ι), Fs i U) =
        fun U ↦ (0 : ℝ) * H U := by
      funext U
      simp
    rw [e, levelCov_const_mul_right hs hs_conj aSeq β₀ Nc hj hH hH 0, zero_mul,
      Finset.sum_empty]
  · intro a t' ha ih
    have e : (fun U : Link4D (scaleBox4D r Nc) → G ↦ ∑ i ∈ insert a t', Fs i U) =
        fun U ↦ Fs a U + ∑ i ∈ t', Fs i U := by
      funext U
      rw [Finset.sum_insert ha]
    rw [e, levelCov_add_right hs hs_conj aSeq β₀ Nc hj hH (hFs a)
        (continuous_finsetSum t' fun i _ ↦ hFs i), ih, Finset.sum_insert ha]

/-- **(6) `levelCov_weighted_sum_right`.** The covariance of a level of `H` with a weighted
    finite sum of continuous functions is the weighted sum of the covariances. -/
theorem levelCov_weighted_sum_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    {φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : ∀ i, Continuous (φ i)) :
    levelCov s aSeq β₀ Nc r H (fun U ↦ ∑ i ∈ t, c i * φ i U) j =
      ∑ i ∈ t, c i * levelCov s aSeq β₀ Nc r H (φ i) j := by
  rw [levelCov_sum_right hs hs_conj aSeq β₀ Nc hj t hH (Fs := fun i U ↦ c i * φ i U)
    (fun i ↦ continuous_const.mul (hφ i))]
  exact Finset.sum_congr rfl fun i _ ↦
    levelCov_const_mul_right hs hs_conj aSeq β₀ Nc hj hH (hφ i) (c i)

/-- **(6) `levelCov_weighted_sum_left`.** The covariance of a level of a weighted finite sum of
    continuous functions with `F` is the weighted sum of the covariances. -/
theorem levelCov_weighted_sum_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    {φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : ∀ i, Continuous (φ i))
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    levelCov s aSeq β₀ Nc r (fun U ↦ ∑ i ∈ t, c i * φ i U) F j =
      ∑ i ∈ t, c i * levelCov s aSeq β₀ Nc r (φ i) F j := by
  rw [levelCov_comm s aSeq β₀ Nc r (fun U ↦ ∑ i ∈ t, c i * φ i U) F j,
    levelCov_weighted_sum_right hs hs_conj aSeq β₀ Nc hj t c hF hφ]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (fun x ↦ c i * x) (levelCov_comm s aSeq β₀ Nc r F (φ i) j)

/-! ## Section 7. Positivity -/

/-- **(7) `levelCov_self_nonneg`.** The covariance of a level of a function with itself is
    nonnegative. -/
theorem levelCov_self_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (j : ℕ) :
    0 ≤ levelCov s aSeq β₀ Nc r F F j := by
  unfold levelCov
  exact levelMean_nonneg hs hs_conj aSeq β₀ Nc r j fun X ↦
    levelStep_nonneg hs hs_conj aSeq β₀ Nc r j (fun U ↦ mul_self_nonneg _) X

/-- **(7) `two_mul_mul_abs_levelCov_le`.** For `j < r`, continuous `H`, `F` and every real `τ`:
    `2 τ |levelCov H F j| ≤ levelCov H H j + τ² levelCov F F j`. -/
theorem two_mul_mul_abs_levelCov_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    (τ : ℝ) :
    2 * τ * |levelCov s aSeq β₀ Nc r H F j| ≤
      levelCov s aSeq β₀ Nc r H H j + τ ^ 2 * levelCov s aSeq β₀ Nc r F F j := by
  refine two_mul_mul_abs_le_of_quadratic_nonneg (fun t ↦ ?_) τ
  have hG : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ H U + t * F U) :=
    hH.add (continuous_const.mul hF)
  have htF : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ t * F U) :=
    continuous_const.mul hF
  have s1 := levelCov_add_right hs hs_conj aSeq β₀ Nc hj hG hH htF
  have s2 := levelCov_const_mul_right hs hs_conj aSeq β₀ Nc hj hG hF t
  have s3 := levelCov_add_right hs hs_conj aSeq β₀ Nc hj hH hH htF
  have s4 := levelCov_const_mul_right hs hs_conj aSeq β₀ Nc hj hH hF t
  have s5 := levelCov_add_right hs hs_conj aSeq β₀ Nc hj hF hH htF
  have s6 := levelCov_const_mul_right hs hs_conj aSeq β₀ Nc hj hF hF t
  have c1 := levelCov_comm s aSeq β₀ Nc r (fun U ↦ H U + t * F U) H j
  have c2 := levelCov_comm s aSeq β₀ Nc r (fun U ↦ H U + t * F U) F j
  have c3 := levelCov_comm s aSeq β₀ Nc r F H j
  have h0 := levelCov_self_nonneg hs hs_conj aSeq β₀ Nc r (fun U ↦ H U + t * F U) j
  rw [s1, s2, c1, c2, s3, s4, s5, s6, c3] at h0
  exact h0

/-! ## Section 8. The sum over the levels -/

/-- **(8) `sum_levelCov_self_le`.** For a continuous `F` the sum over the levels of the
    covariance of `F` with itself is at most Wilson's mean of `F²`. -/
theorem sum_levelCov_self_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) :
    ∑ j ∈ Finset.range r, levelCov s aSeq β₀ Nc r F F j ≤
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F U * F U) := by
  have h := ymExpect4D_mul_sub_eq_sum_levelCov hs hs_conj aSeq β₀ Nc r hF hF 0
  simp only [sub_zero] at h
  have h0 : 0 ≤ levelMean s aSeq β₀ Nc r 0
      (fun X ↦ towerBlock s aSeq β₀ Nc r F 0 X * towerBlock s aSeq β₀ Nc r F 0 X) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r 0 fun X ↦ mul_self_nonneg _
  linarith [h, h0]

/-- **(8) `two_mul_mul_sum_abs_levelCov_le`.** THE SUM OVER THE LEVELS OF THE ABSOLUTE VALUES OF
    THE COVARIANCES: for continuous `H`, `F` and every real `τ`, `2 τ` times the sum over `j < r` of
    `|levelCov H F j|` is at most Wilson's mean of `H²` plus `τ²` times Wilson's mean of
    `F²`. -/
theorem two_mul_mul_sum_abs_levelCov_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F) (τ : ℝ) :
    2 * τ * ∑ j ∈ Finset.range r, |levelCov s aSeq β₀ Nc r H F j| ≤
      ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ H U * H U) +
        τ ^ 2 * ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F U * F U) := by
  have hsum : ∀ j ∈ Finset.range r, 2 * τ * |levelCov s aSeq β₀ Nc r H F j| ≤
      levelCov s aSeq β₀ Nc r H H j + τ ^ 2 * levelCov s aSeq β₀ Nc r F F j := fun j hj ↦
    two_mul_mul_abs_levelCov_le hs hs_conj aSeq β₀ Nc (Finset.mem_range.mp hj) hH hF τ
  have h1 := Finset.sum_le_sum hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hHH := sum_levelCov_self_le hs hs_conj aSeq β₀ Nc r hH
  have hFF := sum_levelCov_self_le hs hs_conj aSeq β₀ Nc r hF
  have hFF' := mul_le_mul_of_nonneg_left hFF (sq_nonneg τ)
  linarith [h1, hHH, hFF']

end

end Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
