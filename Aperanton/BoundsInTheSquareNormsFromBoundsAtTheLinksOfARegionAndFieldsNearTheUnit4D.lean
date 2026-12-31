/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D
import Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
/-!
# Bounds in the square norms from bounds at the links of a region, and fields near the unit

Namespace
`Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`rightDer`, `rightDers`, `brk` (root 2684); `GroupField`, `atLink`, `rightDers_expand` (root 2688);
`PerfectWith` (root 2712): the directions of a group as sums of brackets with a bound;
`NearUnitBounds`, `carrierMatField`, `regionDirs`, `chartMatFields` (the module
`ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D`);
`killingBilinear_eq_killingRatio` and `canonicalLieBasis` (SimpleLieKillingCasimir4D);
`expSurjDelta`, `expSurjDelta_spec` (PathHomotopyUniversalCover4D): the radius of the logarithm of
the carrier.

## What it proves

1. `sum_sum_mul_le_of_row_col`: a bilinear sum with nonnegative coefficients whose sums over the
   rows and over the columns are at most `A` is at most `A` times the square norms.
2. `LinkBounds F S T₀ Λ h η D₁ D₂ D₃`: bounds of the first two derivatives of `F` with ONE direction
   at a link of the region `Λ`: the first derivative at most `D₁`; the second one at the unit field
   with the weights `h`; its difference to the one at a field of `S` with the weights `η`; the row
   and column sums of `h` over the region at most `D₂`, those of `η` at most `D₃`.
   `nearUnitBounds_of_linkBounds`: these give the three bounds `NearUnitBounds` in the square norms.
3. THE CARRIER OF A COMPACT SIMPLE GROUP: `carrierSet`, the set of its matrices;
   `groupField_carrier`: a field of the carrier is a field of the group in the sense of root
   2688; `sum_brk_brk_canonicalLieBasis`: the sum of the double brackets over an orthonormal
   basis is `-killingRatio L` times the direction; `perfectWith_carrier`: every direction is a
   sum of brackets with the constant `2 dim / killingRatio L`; `exists_carrier_exp`,
   `exists_log_of_near_unit`: a field within `δ` of the unit on a set of links and equal to
   the unit off it is `exp x` with `x` a field of directions of the size at most `2 δ`, zero
   off the set.
4. `regionLinks`, `chartMatFields_near_unit`: over a background within `δ` of the unit at a link the
   chart fields of a region are within `δ + 2 √m r` of the unit there; `nearUnitBounds_regionDirs`:
   the three bounds for the directions of a region from the bounds at its links.

## The row

The chart modulus of a step (the module named above) reads the first two derivatives of the fine
weight in the square norms along the directions of a region; the weight of a level gives bounds with
one direction at a link and a kernel in the distance. This module passes from the second form to the
first one, with row and column sums, and supplies the facts on the group that root 2712 asks.

## The constants at the values the hypotheses force

`D₂` is the largest row or column sum of `h`: with `h (e, e') = κ C₂ w (e, e')` and sums of `w` at
most `S` it is `κ C₂ S`, free of the size of the region. The constant of `perfectWith_carrier` for
SU(2) with the Frobenius norm: the dimension is 3 and `killingRatio` a positive number of the group.
The size `2 δ` of the logarithm stands against the radius `expSurjDelta L` of the hypothesis.

## The controls

A diagonal kernel: the bound of the bilinear sum is the inequality of Cauchy and Schwarz. `Y = 0`:
both sides are zero. `δ = 0`: the field is the unit field and its logarithm is zero. An abelian
group has `killingRatio = 0`, and the hypothesis that the group is simple is what makes it positive.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1),
(d2) of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_sum_mul_le_of_row_col`; `ringNorm_eq_frobNorm`; `rightDers_expand_first`;
`rightDers_atLink_zero`; `rightDers_expand_on`; `sqrt_sum_sq_le_fieldRoot`;
`abs_sum_le_of_link_rows`; `LinkBounds`; `nearUnitBounds_of_linkBounds`; `carrierSet`;
`groupField_carrier`; `sum_brk_brk_canonicalLieBasis`; `perfectWith_carrier`;
`frobNorm_exp_sub_one_le_of_mem`; `exists_carrier_exp`; `exists_log_of_near_unit`; `regionLinks`;
`chartMatFields_near_unit`; `nearUnitBounds_regionDirs`.

## The domain of the statements

Section 1: all finite sets. Section 2: every four-dimensional torus, matrix fields of every size,
all smooth functions. Sections 3 and 4: every compact connected simple Lie group with its carrier,
all pairs of lattices `Nf = 2 Nc`, every region.
-/

set_option autoImplicit false

namespace Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDers_cons rightDer_zero_dir brk)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun GroupField atLink rightDers_expand)
open Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D (PerfectWith)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (fieldRoot fieldRoot_nonneg NearUnitBounds carrierMatField regionDirs chartMatFields
    frobNorm_blockFibreLieField_embed_le blockFibreLieField_mem)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_spec)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open private skew_exp_sub_one_frobNorm_le_csgk
  from Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D

/-! ## Section 1. A bilinear sum with bounded sums over the rows and the columns -/

/-- **A bilinear sum with nonnegative coefficients** whose sums over the rows and over the columns
    are at most `A` is at most `A` times the product of the roots of the sums of the squares. -/
theorem sum_sum_mul_le_of_row_col {ι κ : Type*} (s : Finset ι) (t : Finset κ) {K : ι → κ → ℝ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j) {A : ℝ} (hA : 0 ≤ A) (hr : ∀ i ∈ s, ∑ j ∈ t, K i j ≤ A)
    (hc : ∀ j ∈ t, ∑ i ∈ s, K i j ≤ A) (x : ι → ℝ) (y : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, K i j * (x i * y j) ≤
      A * (Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ j ∈ t, y j ^ 2)) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ t)
    (fun p ↦ Real.sqrt (K p.1 p.2) * x p.1) (fun p ↦ Real.sqrt (K p.1 p.2) * y p.2)
  have e0 : ∑ p ∈ s ×ˢ t, (Real.sqrt (K p.1 p.2) * x p.1) * (Real.sqrt (K p.1 p.2) * y p.2) =
      ∑ i ∈ s, ∑ j ∈ t, K i j * (x i * y j) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have h := Real.mul_self_sqrt (hK i hi j hj)
    change Real.sqrt (K i j) * x i * (Real.sqrt (K i j) * y j) = K i j * (x i * y j)
    linear_combination (x i * y j) * h
  have e1 : ∑ p ∈ s ×ˢ t, (Real.sqrt (K p.1 p.2) * x p.1) ^ 2 ≤ A * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have e : ∑ j ∈ t, (Real.sqrt (K i j) * x i) ^ 2 = (∑ j ∈ t, K i j) * x i ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [mul_pow, Real.sq_sqrt (hK i hi j hj)]
    exact (le_of_eq e).trans (mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _))
  have e2 : ∑ p ∈ s ×ˢ t, (Real.sqrt (K p.1 p.2) * y p.2) ^ 2 ≤ A * ∑ j ∈ t, y j ^ 2 := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have e : ∑ i ∈ s, (Real.sqrt (K i j) * y j) ^ 2 = (∑ i ∈ s, K i j) * y j ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hK i hi j hj)]
    exact (le_of_eq e).trans (mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _))
  rw [e0] at h1
  refine h1.trans ((mul_le_mul (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  rw [Real.sqrt_mul hA, Real.sqrt_mul hA]
  have h := Real.mul_self_sqrt hA
  linear_combination (Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ j ∈ t, y j ^ 2)) * h

/-! ## Section 2. The three bounds of the chart modulus from bounds at the links of a region -/

section Links

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
  {F : (Link4D N → Matrix (Fin d) (Fin d) ℂ) → ℝ} {T₀ : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}

/-- The norm of the ring of matrices is the Frobenius norm. -/
theorem ringNorm_eq_frobNorm (A : Matrix (Fin d) (Fin d) ℂ) :
    @norm (Matrix (Fin d) (Fin d) ℂ) NormedRing.toNorm A = frobNorm A :=
  (frobNorm_eq_frob A).symm

/-- The first entry of a list of directions expanded over the links. -/
theorem rightDers_expand_first (hF : ContDiff ℝ ∞ F)
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) (l : List (Link4D N → Matrix (Fin d) (Fin d) ℂ))
    (U : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    rightDers (Y :: l) F U = ∑ e, rightDers (atLink e (Y e) :: l) F U :=
  congrFun (rightDers_expand hF [] l Y) U

theorem rightDers_atLink_zero (l : List (Link4D N → Matrix (Fin d) (Fin d) ℂ)) (e : Link4D N)
    (U : Link4D N → Matrix (Fin d) (Fin d) ℂ) : rightDers (atLink e 0 :: l) F U = 0 := by
  have h0 : atLink e (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := Pi.single_zero e
  rw [h0, rightDers_cons, rightDer_zero_dir]

/-- The first entry of a list expanded over a set of links that holds its support. -/
theorem rightDers_expand_on (hF : ContDiff ℝ ∞ F) {Λ : Finset (Link4D N)}
    {Y : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hY : ∀ e, e ∉ Λ → Y e = 0)
    (l : List (Link4D N → Matrix (Fin d) (Fin d) ℂ))
    (U : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    rightDers (Y :: l) F U = ∑ e ∈ Λ, rightDers (atLink e (Y e) :: l) F U := by
  rw [rightDers_expand_first hF]
  refine (Finset.sum_subset (Finset.subset_univ Λ) fun e _ he ↦ ?_).symm
  rw [hY e he, rightDers_atLink_zero]

theorem sqrt_sum_sq_le_fieldRoot (Λ : Finset (Link4D N))
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    Real.sqrt (∑ e ∈ Λ, frobNorm (Y e) ^ 2) ≤ fieldRoot Y :=
  Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- **A SUM OVER THE LINKS WITH BOUNDS AT EACH LINK, IN THE SQUARE NORMS**: if the term at the link
    `e` is at most the norm of `Y e` times the sum of the norms of `Y'` with the weights `K e`, and
    the sums of the weights over the rows and the columns of the region are at most `A`, the sum is
    at most `A` times the square norms of the two fields. -/
theorem abs_sum_le_of_link_rows {Λ : Finset (Link4D N)}
    {Y Y' : Link4D N → Matrix (Fin d) (Fin d) ℂ} {Ψ : Link4D N → ℝ}
    {K : Link4D N → Link4D N → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ e ∈ Λ, ∀ e' ∈ Λ, 0 ≤ K e e') (hr : ∀ e ∈ Λ, ∑ e' ∈ Λ, K e e' ≤ A)
    (hc : ∀ e' ∈ Λ, ∑ e ∈ Λ, K e e' ≤ A)
    (hΨ : ∀ e ∈ Λ, |Ψ e| ≤ frobNorm (Y e) * ∑ e' ∈ Λ, K e e' * frobNorm (Y' e')) :
    |∑ e ∈ Λ, Ψ e| ≤ A * (fieldRoot Y * fieldRoot Y') := by
  have h1 : ∀ e ∈ Λ, |Ψ e| ≤ ∑ e' ∈ Λ, K e e' * (frobNorm (Y e) * frobNorm (Y' e')) :=
    fun e he ↦ (hΨ e he).trans (le_of_eq (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e' _ ↦ by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  refine (sum_sum_mul_le_of_row_col Λ Λ hK hA hr hc (fun e ↦ frobNorm (Y e))
    fun e ↦ frobNorm (Y' e)).trans (mul_le_mul_of_nonneg_left ?_ hA)
  exact mul_le_mul (sqrt_sum_sq_le_fieldRoot Λ Y) (sqrt_sum_sq_le_fieldRoot Λ Y')
    (Real.sqrt_nonneg _) (fieldRoot_nonneg Y)

/-- **THE BOUNDS OF A FUNCTION OF MATRIX FIELDS AT THE LINKS OF A REGION** `Λ`, on a set `S` of
    fields: the first derivative at a link is at most `D₁`; the second derivative at the unit field
    with one direction at a link and one supported in the region is bounded with the weights `h`;
    the difference of that second derivative at a field of `S` and at the unit field is bounded with
    the weights `η`. The sums of `h` over the rows and the columns of the region are at most `D₂`,
    those of `η` at most `D₃`. -/
structure LinkBounds (F : (Link4D N → Matrix (Fin d) (Fin d) ℂ) → ℝ)
    (S : Set (Link4D N → Matrix (Fin d) (Fin d) ℂ))
    (T₀ : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) (Λ : Finset (Link4D N))
    (h η : Link4D N → Link4D N → ℝ) (D₁ D₂ D₃ : ℝ) : Prop where
  one : ∀ U ∈ S, ∀ e₀ ∈ Λ, ∀ a ∈ T₀, |rightDer (atLink e₀ a) F U| ≤ D₁ * frobNorm a
  two : ∀ e₀ ∈ Λ, ∀ a ∈ T₀, ∀ W : Link4D N → Matrix (Fin d) (Fin d) ℂ, (∀ e, W e ∈ T₀) →
    (∀ e, e ∉ Λ → W e = 0) →
      |rightDers [atLink e₀ a, W] F 1| ≤ frobNorm a * ∑ e ∈ Λ, h e₀ e * frobNorm (W e)
  near : ∀ U ∈ S, ∀ e₀ ∈ Λ, ∀ a ∈ T₀, ∀ W : Link4D N → Matrix (Fin d) (Fin d) ℂ,
    (∀ e, W e ∈ T₀) → (∀ e, e ∉ Λ → W e = 0) →
      |rightDers [atLink e₀ a, W] F U - rightDers [atLink e₀ a, W] F 1| ≤
        frobNorm a * ∑ e ∈ Λ, η e₀ e * frobNorm (W e)
  h_nonneg : ∀ e ∈ Λ, ∀ e' ∈ Λ, 0 ≤ h e e'
  η_nonneg : ∀ e ∈ Λ, ∀ e' ∈ Λ, 0 ≤ η e e'
  h_row : ∀ e ∈ Λ, ∑ e' ∈ Λ, h e e' ≤ D₂
  h_col : ∀ e' ∈ Λ, ∑ e ∈ Λ, h e e' ≤ D₂
  η_row : ∀ e ∈ Λ, ∑ e' ∈ Λ, η e e' ≤ D₃
  η_col : ∀ e' ∈ Λ, ∑ e ∈ Λ, η e e' ≤ D₃

/-- **THE THREE BOUNDS OF THE CHART MODULUS FROM THE BOUNDS AT THE LINKS OF THE REGION**, along
    every space of directions supported in the region. -/
theorem nearUnitBounds_of_linkBounds (hF : ContDiff ℝ ∞ F)
    {S : Set (Link4D N → Matrix (Fin d) (Fin d) ℂ)} {Λ : Finset (Link4D N)}
    {h η : Link4D N → Link4D N → ℝ} {D₁ D₂ D₃ : ℝ} (hb : LinkBounds F S T₀ Λ h η D₁ D₂ D₃)
    (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃) (hD₁ : 0 ≤ D₁)
    {T : Submodule ℝ (Link4D N → Matrix (Fin d) (Fin d) ℂ)}
    (hT : ∀ Y ∈ T, (∀ e, Y e ∈ T₀) ∧ ∀ e, e ∉ Λ → Y e = 0) :
    NearUnitBounds F S T D₁ D₂ D₃ := by
  refine ⟨fun U hU Z hZ ↦ ?_, fun Y hY Y' hY' ↦ ?_, fun U hU Y hY Y' hY' ↦ ?_⟩
  · have e1 : rightDer Z F U = ∑ e ∈ Λ, rightDer (atLink e (Z e)) F U :=
      rightDers_expand_on hF (hT Z hZ).2 [] U
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e he ↦
      hb.one U hU e he (Z e) ((hT Z hZ).1 e)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ frobNorm_nonneg _) hD₁
  · rw [rightDers_expand_on hF (hT Y hY).2]
    exact abs_sum_le_of_link_rows hD₂ hb.h_nonneg hb.h_row hb.h_col fun e he ↦
      hb.two e he (Y e) ((hT Y hY).1 e) Y' (hT Y' hY').1 (hT Y' hY').2
  · rw [rightDers_expand_on hF (hT Y hY).2, rightDers_expand_on hF (hT Y hY).2,
      ← Finset.sum_sub_distrib]
    exact abs_sum_le_of_link_rows hD₃ hb.η_nonneg hb.η_row hb.η_col fun e he ↦
      hb.near U hU e he (Y e) ((hT Y hY).1 e) Y' (hT Y' hY').1 (hT Y' hY').2

end Links

/-! ## Section 3. The carrier of a compact simple group: its fields, its brackets, its logarithm -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- The matrices of the carrier. -/
def carrierSet : Set (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
  {m | ∃ h : carrierRange L, m = h.1.1}

/-- The matrix field of a field of the carrier is a field of the group in the sense of root 2688. -/
theorem groupField_carrier {N : Fin 4 → ℕ} (U : Link4D N → carrierRange L) :
    GroupField (carrierSet L) (lieTangent (carrierRange L) (isClosed_carrierRange L))
      (carrierMatField L U) (carrierMatField L fun e ↦ (U e)⁻¹) where
  mem e := ⟨U e, rfl⟩
  mul_inv e := congrArg (fun u : carrierRange L ↦ u.1.1) (mul_inv_cancel (U e))
  inv_mul e := congrArg (fun u : carrierRange L ↦ u.1.1) (inv_mul_cancel (U e))
  conj_mem e a ha := by
    have h := lieTangent_ad_mem (hClosed := isClosed_carrierRange L) ((U e)⁻¹).2 ha
    have e1 : (((U e)⁻¹).1.1)ᴴ = (U e).1.1 := by
      change ((U e).1.1ᴴ)ᴴ = (U e).1.1
      exact Matrix.conjTranspose_conjTranspose _
    rw [e1] at h
    exact h
  norm_left e a := le_of_eq (by
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_unitary_mul_left ((U e)⁻¹).1 a)
  norm_right e a := le_of_eq (by
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_unitary_mul_right a (U e).1)

/-- **The Casimir sum of double brackets** over an orthonormal basis of the Lie algebra of the
    carrier is minus `killingRatio L` times the direction. -/
theorem sum_brk_brk_canonicalLieBasis {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    ∑ i, brk (canonicalLieBasis L i).1 (brk (canonicalLieBasis L i).1 X) =
      (-killingRatio L) • X := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i, brk (canonicalLieBasis L i).1
    (brk (canonicalLieBasis L i).1 X) - (-killingRatio L) • X := ⟨_, rfl⟩
  have hmem : W ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := by
    rw [hW]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.smul_mem _ _ hX)
    exact lieTangent_commutator_mem (canonicalLieBasis L i).2
      (lieTangent_commutator_mem (canonicalLieBasis L i).2 hX)
  have hz : ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), frobInner W Y = 0 := by
    intro Y hY
    have h1 : ∀ i, frobInner (brk (canonicalLieBasis L i).1 (brk (canonicalLieBasis L i).1 X)) Y =
        -frobInner ((canonicalLieBasis L i).1 * X - X * (canonicalLieBasis L i).1)
          ((canonicalLieBasis L i).1 * Y - Y * (canonicalLieBasis L i).1) := fun i ↦ by
      have h2 := frobInner_commutator_skew (lieTangent_skew (canonicalLieBasis L i).2)
        ((canonicalLieBasis L i).1 * X - X * (canonicalLieBasis L i).1) Y
      exact eq_neg_of_add_eq_zero_left h2
    have h3 := killingBilinear_eq_killingRatio L (canonicalLieBasis L) (span_canonicalLieBasis L)
      hX hY
    unfold killingBilinear at h3
    rw [hW, frobInner_sub_left, frobInner_sum_left_general, frobInner_smul_left,
      Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_neg_distrib, h3]
    ring
  have h4 := hz W hmem
  rw [frobInner_self_eq_frobNorm_sq] at h4
  have h5 : W = 0 := frobNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h4)
  rw [hW] at h5
  exact sub_eq_zero.mp h5

/-- **THE DIRECTIONS OF A SIMPLE GROUP ARE SUMS OF BRACKETS**, with the constant
    `2 dim / killingRatio L` in the Frobenius norm. -/
theorem perfectWith_carrier :
    PerfectWith (lieTangent (carrierRange L) (isClosed_carrierRange L))
      (2 * (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ) /
        killingRatio L) := by
  intro a ha
  have hκ := killingRatio_pos L
  refine ⟨_, fun j ↦ (canonicalLieBasis L j).1,
    fun j ↦ (-(killingRatio L)⁻¹) • brk (canonicalLieBasis L j).1 a, fun j ↦
      ⟨(canonicalLieBasis L j).2, Submodule.smul_mem _ _
        (lieTangent_commutator_mem (canonicalLieBasis L j).2 ha)⟩, ?_, ?_⟩
  · have e1 : ∀ j, brk (canonicalLieBasis L j).1
        ((-(killingRatio L)⁻¹) • brk (canonicalLieBasis L j).1 a) =
        (-(killingRatio L)⁻¹) • brk (canonicalLieBasis L j).1
          (brk (canonicalLieBasis L j).1 a) := fun j ↦ by
      unfold brk
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine ((Finset.sum_congr rfl fun j _ ↦ e1 j).trans ?_).symm
    rw [← Finset.smul_sum, sum_brk_brk_canonicalLieBasis L ha, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ hκ.ne', one_smul]
  · have h1 : ∀ j, frobNorm (canonicalLieBasis L j).1 *
        frobNorm ((-(killingRatio L)⁻¹) • brk (canonicalLieBasis L j).1 a) ≤
        2 / killingRatio L * frobNorm a := fun j ↦ by
      have h2 : frobNorm (canonicalLieBasis L j).1 = 1 :=
        (isFrobOrthonormal_canonicalLieBasis L).1 j
      have h3 : frobNorm (brk (canonicalLieBasis L j).1 a) ≤ 2 * frobNorm a := by
        refine (frobNorm_sub_le _ _).trans ?_
        have k1 := frobNorm_mul_le (canonicalLieBasis L j).1 a
        have k2 := frobNorm_mul_le a (canonicalLieBasis L j).1
        rw [h2] at k1 k2
        linarith
      rw [h2, one_mul, frobNorm_smul, abs_neg, abs_of_pos (inv_pos.mpr hκ)]
      refine (mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hκ).le).trans (le_of_eq ?_)
      ring
    simp only [ringNorm_eq_frobNorm]
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The exponential of a direction of the carrier is within the norm of the direction of the
    unit. -/
theorem frobNorm_exp_sub_one_le_of_mem {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    frobNorm (NormedSpace.exp X - 1) ≤ frobNorm X :=
  skew_exp_sub_one_frobNorm_le_csgk (lieTangent_skew hX)

/-- **The exponential of a field of directions is a field of the carrier.** -/
theorem exists_carrier_exp {N : Fin 4 → ℕ} {x : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hx : ∀ e, x e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    ∃ u : Link4D N → carrierRange L, carrierMatField L u = fun e ↦ NormedSpace.exp (x e) :=
  ⟨fun e ↦ ⟨expUnitary (x e) (hx e).1, lieTangent_exp_one_mem (hx e)⟩, rfl⟩

/-- **THE LOGARITHM OF A FIELD NEAR THE UNIT ON A SET OF LINKS AND EQUAL TO THE UNIT OFF IT**: with
    the distance `δ` below the radius of the logarithm it is `exp x`, `x` a field of directions of
    the size at most `2 δ` that is zero off the set. -/
theorem exists_log_of_near_unit {N : Fin 4 → ℕ} {B : Set (Link4D N)}
    {U : Link4D N → carrierRange L} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < expSurjDelta L)
    (hU : ∀ e ∈ B, frobNorm ((U e).1.1 - 1) ≤ δ) (hU1 : ∀ e, e ∉ B → U e = 1) :
    ∃ x : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (∀ e, x e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) ∧
      (∀ e, frobNorm (x e) ≤ 2 * δ) ∧ (∀ e, e ∉ B → x e = 0) ∧
      carrierMatField L U = fun e ↦ NormedSpace.exp (x e) := by
  classical
  have hP : ∀ e, ∃ P ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      frobNorm P ≤ 2 * δ ∧ (e ∉ B → P = 0) ∧ (U e).1.1 = NormedSpace.exp P := fun e ↦ by
    by_cases he : e ∈ B
    · obtain ⟨P, hP, h1, h2⟩ := expSurjDelta_spec L (U e) ((hU e he).trans_lt hδ)
      exact ⟨P, hP, h1.trans (mul_le_mul_of_nonneg_left (hU e he) zero_le_two),
        fun h ↦ absurd he h, congrArg Subtype.val h2⟩
    · refine ⟨0, Submodule.zero_mem _, ?_, fun _ ↦ rfl, ?_⟩
      · rw [frobNorm_zero]
        exact mul_nonneg zero_le_two hδ0
      · rw [hU1 e he, NormedSpace.exp_zero]
        rfl
  choose x h1 h2 h3 h4 using hP
  exact ⟨x, h1, h2, h3, funext h4⟩

end Carrier

/-! ## Section 4. The chart fields of a region near the unit -/

section Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))

/-- The links of the blocks of a region. -/
def regionLinks : Finset (Link4D Nf) :=
  Finset.univ.filter fun e ↦ fineBlock4D hNf e.1 ∈ Λ

/-- **The chart fields over a background near the unit are near the unit**: at a link where the
    background is within `δ` of the unit the field of a point of the box of the half side `r` is
    within `δ + 2 √m r`. -/
theorem chartMatFields_near_unit (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) {r δ : ℝ} (hr : 0 ≤ r) {B : Set (Link4D Nf)}
    (hbg : ∀ e ∈ B, frobNorm
      ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ δ)
    {U : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hU : U ∈ chartMatFields L hNf Λ W_bg W_out r) :
    ∃ u : Link4D Nf → carrierRange L, U = carrierMatField L u ∧
      ∀ e ∈ B, frobNorm ((u e).1.1 - 1) ≤ δ + 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  obtain ⟨z, hz, hUz⟩ := hU
  refine ⟨regChartField L hNf Λ W_bg W_out z, hUz, fun e he ↦ ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ z) e := ⟨_, rfl⟩
  have hmem : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := by
    rw [hX]
    exact blockFibreLieField_mem L _ e
  have hXr : frobNorm X ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := by
    rw [hX]
    exact frobNorm_blockFibreLieField_embed_le L hNf Λ hr z hz e
  have e1 : (regChartField L hNf Λ W_bg W_out z e).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 * NormedSpace.exp X := by
    rw [hX]
    rfl
  have e2 : (regChartField L hNf Λ W_bg W_out z e).1.1 - 1 =
      ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) *
        NormedSpace.exp X + (NormedSpace.exp X - 1) := by
    rw [e1, sub_mul, one_mul]
    abel
  have h1 := frobNorm_unitary_mul_right
    ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1)
    ⟨NormedSpace.exp X, exp_mem_unitaryGroup_of_skew (lieTangent_skew hmem)⟩
  rw [e2]
  exact (frobNorm_add_le _ _).trans (add_le_add ((le_of_eq h1).trans (hbg e he))
    ((frobNorm_exp_sub_one_le_of_mem L hmem).trans hXr))

/-- **THE THREE BOUNDS OF THE CHART MODULUS OF A REGION FROM THE BOUNDS AT ITS LINKS.** -/
theorem nearUnitBounds_regionDirs {F : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hF : ContDiff ℝ ∞ F) {S : Set (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
    {h η : Link4D Nf → Link4D Nf → ℝ} {D₁ D₂ D₃ : ℝ}
    (hb : LinkBounds F S (lieTangent (carrierRange L) (isClosed_carrierRange L))
      (regionLinks hNf Λ) h η D₁ D₂ D₃) (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃) (hD₁ : 0 ≤ D₁) :
    NearUnitBounds F S (regionDirs L hNf Λ) D₁ D₂ D₃ :=
  nearUnitBounds_of_linkBounds hF hb hD₂ hD₃ hD₁ fun _ hY ↦ ⟨hY.1, fun e he ↦
    hY.2 e fun h ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)⟩

end Chart

end

end Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
