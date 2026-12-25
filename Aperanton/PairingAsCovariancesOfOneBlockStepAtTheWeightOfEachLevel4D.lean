/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

/-!
# A pairing of two functions of the finest field as covariances of one block step at each level

Namespace `Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` on the finest lattice `scaleBox4D r Nc` of a ladder of `r` block
steps over a box `Nc`; the weight of the level `k` of that ladder, `towerLevelWeight … r k`
(root 845: Wilson's weight at `k = r`, and at `k < r` one block step `stepStapledWeight` of the
sharpness `aSeq k` over the weight of the level `k + 1`); the mean of one block step at a
general fine weight, `weightCondFluctExpect` (root 845).

## What it defines

1. `levelMean s aSeq β₀ Nc r k g`: THE MEAN OF A FUNCTION `g` OF THE FIELD OF THE LEVEL `k`,
   the density `towerLevelWeight … r k` against the Haar measure, normalised.
2. `levelStep s aSeq β₀ Nc r k P X`: THE MEAN OF ONE BLOCK STEP AT THE WEIGHT OF THE LEVEL
   `k + 1`: the mean of a function `P` of the field of the level `k + 1` given the field `X`
   of the level `k` (`weightCondFluctExpect` of the sharpness `aSeq k` at the weight
   `towerLevelWeight … r (k + 1)`).
3. `towerBlock s aSeq β₀ Nc r F k`: THE BLOCK OF A FUNCTION `F` OF THE FINEST FIELD AT THE
   LEVEL `k`: `F` at `k = r`; at `k < r` the one-step mean `levelStep` of the block at the
   level `k + 1`.
4. `levelCov s aSeq β₀ Nc r H F j`: THE COVARIANCE OF THE LEVEL `j`: the mean over the fields
   `X` of the level `j` of the one-step mean, given `X`, of the product of the blocks of `H`
   and of `F` at the level `j + 1`, each less its block at `X`.

## What it proves

1. `levelMean_top`: at `k = r` the mean of the level is Wilson's mean.
   `levelMean_succ`: ONE STEP. For `k < r` and a continuous `P` of the field of the level
   `k + 1`: the mean of `P` at the level `k + 1` is the mean at the level `k` of the one-step
   mean of `P`.
2. `towerBlock_top`, `towerBlock_step`, `continuous_levelStep`, `continuous_towerBlock`: the
   two rules of the blocks and their continuity. `levelMean_towerBlock`: at every level
   `k ≤ r` the mean of the block of a continuous `F` is Wilson's mean of `F`.
3. `density_mean_mul_sub`, `levelStep_mul_sub`: THE COVARIANCE OF ONE STEP. At every field `X`
   of the level `k` and for continuous `P`, `Q`: the one-step mean of `P (Q - c)` is
   `p (q - c)` plus the one-step mean of `(P - p) (Q - q)`, `p`, `q` the one-step means of `P`
   and `Q` at `X`.
4. `ymExpect4D_mul_sub_eq_sum_levelCov`: THE SPLIT. For continuous `H`, `F` of the finest
   field and every real `c`: Wilson's mean of `H (F - c)` is the mean at the level `0` of
   (the block of `H`) times (the block of `F` less `c`), plus the sum over `j < r` of
   `levelCov H F j`.

## From which hypotheses

A continuous plaquette function invariant under conjugation (the two hypotheses of
`towerLevelWeight_props`); continuous `H`, `F`, `P`, `Q`. Every statement is an identity.

## The row in the library

Root 845 holds the weight of every level with its step rule and its positivity
(`towerLevelWeight`, `towerLevelWeight_step`, `towerLevelWeight_props`), the mean of one block
step at a general weight, its form on the chart event as a mean over a flat box
(`weightCondFluctExpect_chartEvent_eq_boxProbExpect`), and the composition along the levels
of exponential bounds of one step (`iterTowerExpect4D_adapted_subgaussian_mgf_composition`).
The module `PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D` splits the same
pairing in the letters of the ladder's pairs (`levelPairing`, the level blocks of root 2213).
Here every term is in the letters of root 845: a covariance under ONE block step whose fine
weight is the weight of the level. The statements on the ratio of two pickups across the
shells of an annulus (roots 2528, 2536, 2586; their flat forms, roots 2520, 2583) take a
general continuous positive fine weight, of which the weight of a level is an instance
(`towerLevelWeight_props`; in the letters of the matrix group of the carrier,
`towerLevelWeight_carrierOnto_eq`). `levelCov` and `levelPairing` are the terms of one
pairing in two sets of letters.

## The constants at the values the hypotheses force

No constant enters.

## The controls

At `r = 0` the sum is empty and the statement of the split reads: Wilson's mean of
`H (F - c)` is the mean of the level `0` of `H (F - c)` (`towerBlock_top`, `levelMean_top`).
In `levelStep_mul_sub` at `P = 1` the first factor of the covariance is zero and the statement
reads: the one-step mean of `Q - c` is `q - c`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end
theorems: by root 2511 the moments of the annulus mean follow from bounds of the pairings of
the cell field with the functions of the outside; by the split a pairing is the sum over the
levels of covariances of one block step at the weight of the level.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function invariant
under conjugation, every sharpness sequence, every coupling, every coarsest box with nonzero
sides, every number `r` of block steps.
-/

set_option autoImplicit false

namespace Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mean of a level and the mean of one block step -/

/-- **(1) `levelMean`.** THE MEAN OF A FUNCTION OF THE FIELD OF THE LEVEL `k` under the law of
    that level of the ladder of depth `r`: the density `towerLevelWeight … r k` against the
    Haar measure, normalised. -/
def levelMean (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (g : (Link4D (scaleBox4D k Nc) → G) → ℝ) : ℝ :=
  (∫ X : Link4D (scaleBox4D k Nc) → G,
      towerLevelWeight G s aSeq β₀ Nc r k X * g X ∂(linkHaar4D G (scaleBox4D k Nc))) /
    (∫ X : Link4D (scaleBox4D k Nc) → G,
      towerLevelWeight G s aSeq β₀ Nc r k X ∂(linkHaar4D G (scaleBox4D k Nc)))

/-- **(2) `levelStep`.** THE MEAN OF ONE BLOCK STEP AT THE WEIGHT OF THE LEVEL `k + 1`: the
    mean of a function `P` of the field of the level `k + 1` given the field `X` of the level
    `k`. -/
def levelStep (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
    (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) P X

omit [T2Space G] [SecondCountableTopology G] in
/-- **(1) `levelMean_top`.** At the finest level the mean of the level is Wilson's mean. -/
theorem levelMean_top (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (g : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    levelMean s aSeq β₀ Nc r r g = ymExpect4D G s β₀ (scaleBox4D r Nc) g := by
  unfold levelMean ymExpect4D wilsonPartition4D
  rw [towerLevelWeight_top G s aSeq β₀ Nc r]

/-- **(1) `levelMean_succ`.** ONE STEP: for `k < r` and a continuous `P` of the field of the
    level `k + 1`, the mean of `P` at the level `k + 1` is the mean at the level `k` of the
    one-step mean of `P`. -/
theorem levelMean_succ {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r k : ℕ} (hk : k < r)
    {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ} (hP : Continuous P) :
    levelMean s aSeq β₀ Nc r (k + 1) P =
      levelMean s aSeq β₀ Nc r k (fun X ↦ levelStep s aSeq β₀ Nc r k P X) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
  have hstep := towerLevelWeight_step G s aSeq β₀ Nc hk
  have hWP : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U) := hW1c.mul hP
  have hden : (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D k Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r k X ∂(linkHaar4D G (scaleBox4D k Nc)) := by
    rw [hstep]
    exact (integral_stepStapledWeight G hs (aSeq k) hW1c).symm
  have hnum : (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D k Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r k X * levelStep s aSeq β₀ Nc r k P X
        ∂(linkHaar4D G (scaleBox4D k Nc)) := by
    refine (integral_stepStapledWeight G (Nc := scaleBox4D k Nc) hs (aSeq k) hWP).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    have hpos := stepStapledWeight_pos G (Nf := scaleBox4D (k + 1) Nc)
      (Nc := scaleBox4D k Nc) hs (aSeq k) hW1c hW1pos X
    have hWk : towerLevelWeight G s aSeq β₀ Nc r k X =
        stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) X := by
      rw [hstep]
    change stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
        (aSeq k) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U) X =
      towerLevelWeight G s aSeq β₀ Nc r k X *
        (stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
            (aSeq k) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U) X /
          stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s
            (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) X)
    rw [hWk, mul_div_cancel₀ _ hpos.ne']
  unfold levelMean
  rw [hnum, hden]

/-- The difference of two continuous functions of the field of a level has the difference of
    their means. -/
theorem levelMean_sub {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {g₁ g₂ : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ g₁ X - g₂ X) =
      levelMean s aSeq β₀ Nc r k g₁ - levelMean s aSeq β₀ Nc r k g₂ := by
  obtain ⟨hWc, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  have h1 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r k X * g₁ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₁)
  have h2 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r k X * g₂ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₂)
  have e : (fun X : Link4D (scaleBox4D k Nc) → G ↦
        towerLevelWeight G s aSeq β₀ Nc r k X * (g₁ X - g₂ X)) =
      fun X ↦ towerLevelWeight G s aSeq β₀ Nc r k X * g₁ X -
        towerLevelWeight G s aSeq β₀ Nc r k X * g₂ X := by
    funext X
    ring
  unfold levelMean
  rw [e, integral_sub h1 h2, sub_div]

/-- **(2) `continuous_levelStep`.** The one-step mean of a continuous function is continuous
    in the field of the lower level. -/
theorem continuous_levelStep {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Continuous P) :
    Continuous (fun X ↦ levelStep s aSeq β₀ Nc r k P X) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
  have hWP : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r (k + 1) U * P U) := hW1c.mul hP
  exact (continuous_stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc)
      (Nc := scaleBox4D k Nc) hs (aSeq k) hWP).div
    (continuous_stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc)
      (Nc := scaleBox4D k Nc) hs (aSeq k) hW1c)
    (fun X ↦ (stepStapledWeight_pos G hs (aSeq k) hW1c hW1pos X).ne')

/-! ## Section 2. The blocks of a function of the finest field -/

/-- **(3) `towerBlock`.** THE BLOCK OF A FUNCTION OF THE FINEST FIELD AT THE LEVEL `k`: `F` at
    the level `r`, and at a level `k < r` the one-step mean, at the weight of the level
    `k + 1`, of the block at the level `k + 1`. -/
def towerBlock (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (k : ℕ) :
    (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    fun X ↦ levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r F (k + 1)) X
  else if h : k = r then cast (by rw [h]) F
  else fun _ ↦ 0
termination_by r - k

omit [T2Space G] [SecondCountableTopology G] in
/-- **(2) `towerBlock_top`.** The block at the finest level is the function. -/
theorem towerBlock_top (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    towerBlock s aSeq β₀ Nc r F r = F := by
  rw [towerBlock]
  simp

omit [T2Space G] [SecondCountableTopology G] in
/-- **(2) `towerBlock_step`.** Below the finest level the block is the one-step mean of the
    block one level up. -/
theorem towerBlock_step (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r k : ℕ} (hk : k < r) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    towerBlock s aSeq β₀ Nc r F k =
      fun X ↦ levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r F (k + 1)) X := by
  conv_lhs => rw [towerBlock]
  simp [hk]

/-- **(2) `continuous_towerBlock`.** The blocks of a continuous function are continuous. -/
theorem continuous_towerBlock {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) (k : ℕ) (hk : k ≤ r) :
    Continuous (towerBlock s aSeq β₀ Nc r F k) := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [towerBlock_step s aSeq β₀ Nc hlt F]
    exact continuous_levelStep hs hs_conj aSeq β₀ Nc r k
      (continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (k + 1) hlt)
  · obtain rfl : k = r := le_antisymm hk hge
    rw [towerBlock_top]
    exact hF
termination_by r - k

/-- **(2) `levelMean_towerBlock`.** At every level `k ≤ r` the mean of the block of a
    continuous function of the finest field is Wilson's mean of the function. -/
theorem levelMean_towerBlock {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) (k : ℕ) (hk : k ≤ r) :
    levelMean s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r F k) =
      ymExpect4D G s β₀ (scaleBox4D r Nc) F := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [towerBlock_step s aSeq β₀ Nc hlt F,
      ← levelMean_succ hs hs_conj aSeq β₀ Nc hlt
        (continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (k + 1) hlt)]
    exact levelMean_towerBlock hs hs_conj aSeq β₀ Nc r hF (k + 1) hlt
  · obtain rfl : k = r := le_antisymm hk hge
    rw [towerBlock_top, levelMean_top]
termination_by r - k

/-! ## Section 3. The covariance of one block step -/

/-- **(3) `density_mean_mul_sub`.** For a density `D` of positive integral `Z`, with `A`, `B`
    the integrals of `D P`, `D Q`: the mean of `P (Q - c)` is `(A / Z) (B / Z - c)` plus the
    mean of `(P - A / Z) (Q - B / Z)`. -/
theorem density_mean_mul_sub {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {D P Q : α → ℝ} (hD : Integrable D ν) (hDP : Integrable (fun u ↦ D u * P u) ν)
    (hDQ : Integrable (fun u ↦ D u * Q u) ν)
    (hDPQ : Integrable (fun u ↦ D u * (P u * Q u)) ν)
    {Z A B : ℝ} (hZ : 0 < Z) (hZe : ∫ u, D u ∂ν = Z) (hAe : ∫ u, D u * P u ∂ν = A)
    (hBe : ∫ u, D u * Q u ∂ν = B) (c : ℝ) :
    (∫ u, D u * (P u * (Q u - c)) ∂ν) / Z =
      A / Z * (B / Z - c) + (∫ u, D u * ((P u - A / Z) * (Q u - B / Z)) ∂ν) / Z := by
  have hZne : Z ≠ 0 := hZ.ne'
  have h1 : (∫ u, D u * (P u * (Q u - c)) ∂ν) = (∫ u, D u * (P u * Q u) ∂ν) - c * A := by
    have e : (fun u ↦ D u * (P u * (Q u - c))) =
        fun u ↦ D u * (P u * Q u) - c * (D u * P u) := by
      funext u
      ring
    have i0 : Integrable (fun u ↦ c * (D u * P u)) ν := hDP.const_mul c
    rw [e, integral_sub hDPQ i0, integral_const_mul, hAe]
  have h2 : (∫ u, D u * ((P u - A / Z) * (Q u - B / Z)) ∂ν) =
      (∫ u, D u * (P u * Q u) ∂ν) - B / Z * A - A / Z * B + A / Z * B := by
    have e : (fun u ↦ D u * ((P u - A / Z) * (Q u - B / Z))) =
        fun u ↦ D u * (P u * Q u) - B / Z * (D u * P u) - A / Z * (D u * Q u) +
          A / Z * (B / Z) * D u := by
      funext u
      ring
    have i1 : Integrable (fun u ↦ B / Z * (D u * P u)) ν := hDP.const_mul (B / Z)
    have i2 : Integrable (fun u ↦ A / Z * (D u * Q u)) ν := hDQ.const_mul (A / Z)
    have i3 : Integrable (fun u ↦ A / Z * (B / Z) * D u) ν := hD.const_mul (A / Z * (B / Z))
    have i12 : Integrable (fun u ↦ D u * (P u * Q u) - B / Z * (D u * P u)) ν := hDPQ.sub i1
    have i123 : Integrable
        (fun u ↦ D u * (P u * Q u) - B / Z * (D u * P u) - A / Z * (D u * Q u)) ν :=
      i12.sub i2
    rw [e, integral_add i123 i3, integral_sub i12 i2, integral_sub hDPQ i1,
      integral_const_mul, integral_const_mul, integral_const_mul, hAe, hBe, hZe,
      mul_assoc (A / Z) (B / Z) Z, div_mul_cancel₀ B hZne]
  rw [h1, h2]
  ring

/-- **(3) `levelStep_mul_sub`.** THE COVARIANCE OF ONE STEP: at every field `X` of the level
    `k`, the one-step mean of `P (Q - c)` is `p (q - c)` plus the one-step mean of
    `(P - p) (Q - q)`, `p` and `q` the one-step means of `P` and `Q` at `X`. -/
theorem levelStep_mul_sub {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {P Q : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (c : ℝ) (X : Link4D (scaleBox4D k Nc) → G) :
    levelStep s aSeq β₀ Nc r k (fun U ↦ P U * (Q U - c)) X =
      levelStep s aSeq β₀ Nc r k P X * (levelStep s aSeq β₀ Nc r k Q X - c) +
        levelStep s aSeq β₀ Nc r k
          (fun U ↦ (P U - levelStep s aSeq β₀ Nc r k P X) *
            (Q U - levelStep s aSeq β₀ Nc r k Q X)) X := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
  have hKc : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
        U X) :=
    CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
      (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) hs (aSeq k) X
  have hDc : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          U X *
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U) := hKc.mul hW1c
  have hZ : 0 < ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
      stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) s (aSeq k)
          U X *
        towerLevelWeight G s aSeq β₀ Nc r (k + 1) U
      ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
    stepStapledWeight_pos G hs (aSeq k) hW1c hW1pos X
  have hform : ∀ R : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ,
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
    intro R
    unfold levelStep weightCondFluctExpect stepStapledWeight
    simp only [mul_assoc]
  have h := density_mean_mul_sub (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (D := fun U ↦ stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
      s (aSeq k) U X * towerLevelWeight G s aSeq β₀ Nc r (k + 1) U) (P := P) (Q := Q)
    (integrable_continuous_linkHaar4D G hDc)
    (integrable_continuous_linkHaar4D G (hDc.mul hP))
    (integrable_continuous_linkHaar4D G (hDc.mul hQ))
    (integrable_continuous_linkHaar4D G (hDc.mul (hP.mul hQ))) hZ rfl rfl rfl c
  rw [hform (fun U ↦ (P U - levelStep s aSeq β₀ Nc r k P X) *
      (Q U - levelStep s aSeq β₀ Nc r k Q X)),
    hform (fun U ↦ P U * (Q U - c)), hform P, hform Q]
  exact h

/-! ## Section 4. The split of a pairing through the levels -/

/-- **(4) `levelCov`.** THE COVARIANCE OF THE LEVEL `j`: the mean over the fields `X` of the
    level `j` of the one-step mean, given `X`, of the product of the blocks of `H` and of `F`
    at the level `j + 1`, each less its block at `X`. -/
def levelCov (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (H F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (j : ℕ) : ℝ :=
  levelMean s aSeq β₀ Nc r j (fun X ↦ levelStep s aSeq β₀ Nc r j
    (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - towerBlock s aSeq β₀ Nc r H j X) *
      (towerBlock s aSeq β₀ Nc r F (j + 1) U - towerBlock s aSeq β₀ Nc r F j X)) X)

/-- **(4) `ymExpect4D_mul_sub_eq_sum_levelCov`.** THE SPLIT: Wilson's mean of `H (F - c)` is
    the mean at the level `0` of (the block of `H`) times (the block of `F` less `c`), plus
    the sum over `j < r` of the covariances of the levels. -/
theorem ymExpect4D_mul_sub_eq_sum_levelCov {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F) (c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ H U * (F U - c)) =
      levelMean s aSeq β₀ Nc r 0 (fun X ↦ towerBlock s aSeq β₀ Nc r H 0 X *
        (towerBlock s aSeq β₀ Nc r F 0 X - c)) +
        ∑ j ∈ Finset.range r, levelCov s aSeq β₀ Nc r H F j := by
  have hstep : ∀ k, k ≤ r →
      levelMean s aSeq β₀ Nc r k (fun X ↦ towerBlock s aSeq β₀ Nc r H k X *
          (towerBlock s aSeq β₀ Nc r F k X - c)) =
        levelMean s aSeq β₀ Nc r 0 (fun X ↦ towerBlock s aSeq β₀ Nc r H 0 X *
          (towerBlock s aSeq β₀ Nc r F 0 X - c)) +
          ∑ j ∈ Finset.range k, levelCov s aSeq β₀ Nc r H F j := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hk : k < r := Nat.lt_of_succ_le hk1
      have hHk1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (k + 1) hk1
      have hFk1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (k + 1) hk1
      have hHk := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH k hk.le
      have hFk := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF k hk.le
      have h1 := levelMean_succ hs hs_conj aSeq β₀ Nc hk
        (P := fun U ↦ towerBlock s aSeq β₀ Nc r H (k + 1) U *
          (towerBlock s aSeq β₀ Nc r F (k + 1) U - c))
        (hHk1.mul (hFk1.sub continuous_const))
      have eH : ∀ X : Link4D (scaleBox4D k Nc) → G,
          levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r H (k + 1)) X =
            towerBlock s aSeq β₀ Nc r H k X := fun X ↦ by
        rw [towerBlock_step s aSeq β₀ Nc hk H]
      have eF : ∀ X : Link4D (scaleBox4D k Nc) → G,
          levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r F (k + 1)) X =
            towerBlock s aSeq β₀ Nc r F k X := fun X ↦ by
        rw [towerBlock_step s aSeq β₀ Nc hk F]
      have hpt : ∀ X : Link4D (scaleBox4D k Nc) → G,
          levelStep s aSeq β₀ Nc r k
              (fun U ↦ (towerBlock s aSeq β₀ Nc r H (k + 1) U -
                  towerBlock s aSeq β₀ Nc r H k X) *
                (towerBlock s aSeq β₀ Nc r F (k + 1) U -
                  towerBlock s aSeq β₀ Nc r F k X)) X =
            levelStep s aSeq β₀ Nc r k
                (fun U ↦ towerBlock s aSeq β₀ Nc r H (k + 1) U *
                  (towerBlock s aSeq β₀ Nc r F (k + 1) U - c)) X -
              towerBlock s aSeq β₀ Nc r H k X *
                (towerBlock s aSeq β₀ Nc r F k X - c) := fun X ↦ by
        have h := levelStep_mul_sub hs hs_conj aSeq β₀ Nc r k hHk1 hFk1 c X
        rw [eH X, eF X] at h
        linarith [h]
      have hA : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
          towerBlock s aSeq β₀ Nc r H k X * (towerBlock s aSeq β₀ Nc r F k X - c)) :=
        hHk.mul (hFk.sub continuous_const)
      have hC : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
          levelStep s aSeq β₀ Nc r k
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (k + 1) U *
              (towerBlock s aSeq β₀ Nc r F (k + 1) U - c)) X) :=
        continuous_levelStep hs hs_conj aSeq β₀ Nc r k
          (hHk1.mul (hFk1.sub continuous_const))
      have hcov : levelCov s aSeq β₀ Nc r H F k =
          levelMean s aSeq β₀ Nc r k (fun X ↦ levelStep s aSeq β₀ Nc r k
              (fun U ↦ towerBlock s aSeq β₀ Nc r H (k + 1) U *
                (towerBlock s aSeq β₀ Nc r F (k + 1) U - c)) X) -
            levelMean s aSeq β₀ Nc r k (fun X ↦ towerBlock s aSeq β₀ Nc r H k X *
              (towerBlock s aSeq β₀ Nc r F k X - c)) := by
        unfold levelCov
        rw [funext hpt]
        exact levelMean_sub hs hs_conj aSeq β₀ Nc r k hC hA
      rw [Finset.sum_range_succ, ← add_assoc, ← ih hk.le, hcov, ← h1]
      ring
  have hr := hstep r le_rfl
  rw [towerBlock_top s aSeq β₀ Nc r H, towerBlock_top s aSeq β₀ Nc r F, levelMean_top] at hr
  exact hr

end

end Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
