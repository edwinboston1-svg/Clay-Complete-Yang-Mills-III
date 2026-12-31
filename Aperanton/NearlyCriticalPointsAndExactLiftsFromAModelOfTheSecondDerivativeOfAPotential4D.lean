/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
import Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
import Aperanton.PathHomotopyUniversalCover4D
/-!
# Nearly critical points and exact lifts from a model of the second derivative of a potential

Namespace
`Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`freeDirs`, `expMove`, `offDist`, `exists_segment`, `expSegment_lower`, `NearMinimum` (root 2759):
the directions of the links off a set `S` held at the unit, the exponential segments, a point near
a minimum; `rightDer`, `rightDers` and their rules (root 2684); `unitOn` (root 2694); `fieldRoot`
(root 2724); `sum_sum_mul_le_of_row_col` (root 2726), the test of Schur; `matrixHom` (root 2741);
`expSurjDelta` (root 533).

## What it proves

1. `exists_solve`: a bilinear form on a finite-dimensional space with no null vector in its first
   entry solves every linear equation.
2. `weighted_sum_le`, `sup_absorb_le`, `family_absorb`: THE ABSORPTION OF A SMALL KERNEL: a profile
   with `a ≤ g (l + eᵀ a)`, the rows of `g` summing to at most `γ`, the columns of `e` to at most
   `ε`, `γ ε ≤ 1 / 2`, is at most `2 γ` times the source, in weighted sums, in the sup norm, and in
   the sums over a family of sources with weights that multiply along a path.
3. `ModelForm`: a model `H` of the second derivative along the free links, with a kernel `g` through
   which its solutions are read at every link. `exists_small_slope`: THE CHORD ITERATION: with the
   slope at most `r` at every link of `U₀`, and the second derivative within `δ` of `U₀` equal to
   the model up to a kernel with column sums at most `ε`, `γ ε ≤ 1 / 2`, `2 γ r ≤ δ`: for every `K`
   a configuration within `2 γ r` of `U₀` with the slope at most `r / 2 ^ K` at every link.
4. `exists_exact_lift`: at a point where the second derivative is that near the model, EVERY
   DIRECTION `X` OF THE PARAMETER HAS A DIRECTION `Y` OF THE FREE LINKS for which the force of the
   pair `(X, Y)` has the slope zero along all the free links, and
   `|Y j| ≤ ∑ g j i (l i + ∑ e k i |Y k|)` for every profile `l` of the slope of the force of
   `(X, 0)`.
5. `potential_ge_quad`, `exists_nearMinimum`: A POINT NEAR A MINIMUM: with the model between `c` and
   `C`, `ε < c`, and the potential larger by `h₀` at every configuration with a free link farther
   than `b₀` from `U₀`: within `2 γ r` of `U₀` a point `U₁` with `NearMinimum L S Q U₁ b η (c - ε)
   (C + ε) h` for every `η > 0` and every `h` below `h₀ - η² / (c - ε)` and
   `(c - ε) b² / 4 - η² / (c - ε)`.

## The row

Root 2759 reads the derivatives of a free energy at a point near a minimum, along lifts whose
force has a small slope there; the point and the lifts are its hypotheses. This module has both from
one model of the second derivative and a bound of the kernel of its solutions.

## The constants at the values the hypotheses force

For a potential of the sharpness `κ` with the model of a chain of block steps: `γ = C / κ`,
`c = c₀ κ`, `ε = e₀ κ` with `C e₀ ≤ 1 / 2`, the slope at the base point `r = κ t`, `t` the size of
the coarse field there: the point stands within `2 C t` of the base point. AGAINST THE QUANTITIES
THEY ARE COMPARED WITH: `δ`, the radius within which the second derivative stays near the model, is
a fixed number, so `t` is taken below a fixed number; `h` is of the order `κ b²` against
`h₀` of the order `κ b₀²`. `η` is free: at `η = √κ` the loss `η² / (c - ε)` is a number.

## The controls

`e = 0` and a quadratic potential: the first step of the iteration is the exact minimum. `S` = all
the links: the space of directions is zero and every statement is empty. `γ ε = 1`: the inequality
`a ≤ g (l + eᵀ a)` holds for `l = 0` and every constant profile, so the bound by the source needs
`γ ε < 1`.

## The field it works towards

The members near of the orders two and three, and the form, of the class of a level at the next
level (the plan page of the wall, sections 24.80 and 24.81), for the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights`
(root 2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise
of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`exists_solve`; `rowVal`; `colVal`; `rowVal_nonneg`; `colVal_nonneg`; `rowVal_mono`; `colVal_mono`;
`rowVal_add`; `weighted_sum_le`; `sup_absorb_le`; `family_absorb`; `exists_move`; `ModelForm`;
`model_solve`; `slopeAt`; `exists_small_slope`; `forceSlope`; `rightDer_add_dir_fun`;
`forceSlope_add`; `forceSlope_smul`; `linkHess`; `exists_exact_lift`; `sum_frob_le_fieldRoot`;
`kernel_quad_le`; `potential_ge_quad`; `exists_nearMinimum`.

## The domain of the statements

Section 1: every finite-dimensional real space. Section 2: every finite index type, real kernels and
profiles. Sections 3 to 5: every compact connected simple Lie group with its carrier, every finite
set of links, every set `S` of links at the unit, every smooth potential; Section 4: every real
normed algebra of parameters.
-/

set_option autoImplicit false

namespace Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D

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
  (rightDer rightDers rightDer_add_dir rightDer_smul_dir contDiff_rightDer contDiff_rightDers
    hasDerivAt_rightMove)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (rightDer_add_fun)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (frobNorm_exp_sub_one_le_of_mem sum_sum_mul_le_of_row_col)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs expMove expMove_zero expMove_at offDist offDist_nonneg frob_le_offDist exists_segment
    expSegment_lower NearMinimum)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (fieldRoot fieldRoot_nonneg)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)

/-! ## Section 1. Linear equations on a finite-dimensional space of directions -/

section Solve

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **A bilinear form whose only left null vector is zero solves every equation**: for every linear
    function `ℓ` there is `z` with `B z y = ℓ y` at every `y`. -/
theorem exists_solve [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h0 : ∀ z, (∀ y, B z y = 0) → z = 0) (ℓ : V →ₗ[ℝ] ℝ) : ∃ z, ∀ y, B z y = ℓ y := by
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun z hz ↦ h0 z fun y ↦ ?_
    rw [hz]
    rfl
  have hd : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj ℓ
  exact ⟨z, fun y ↦ by rw [hz]⟩

end Solve

/-! ## Section 2. Profiles and kernels with nonnegative entries -/

section Profiles

variable {J : Type*} [Fintype J]

/-- The value of a profile through a kernel, read along the rows. -/
def rowVal (g : J → J → ℝ) (p : J → ℝ) (j : J) : ℝ := ∑ i, g j i * p i

/-- The value of a profile through a kernel, read along the columns. -/
def colVal (e : J → J → ℝ) (p : J → ℝ) (j : J) : ℝ := ∑ i, e i j * p i

theorem rowVal_nonneg {g : J → J → ℝ} (hg : ∀ i j, 0 ≤ g i j) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (j : J) : 0 ≤ rowVal g p j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg j i) (hp i)

theorem colVal_nonneg {e : J → J → ℝ} (he : ∀ i j, 0 ≤ e i j) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (j : J) : 0 ≤ colVal e p j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (he i j) (hp i)

theorem rowVal_mono {g : J → J → ℝ} (hg : ∀ i j, 0 ≤ g i j) {p q : J → ℝ} (h : ∀ j, p j ≤ q j)
    (j : J) : rowVal g p j ≤ rowVal g q j :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hg j i)

theorem colVal_mono {e : J → J → ℝ} (he : ∀ i j, 0 ≤ e i j) {p q : J → ℝ} (h : ∀ j, p j ≤ q j)
    (j : J) : colVal e p j ≤ colVal e q j :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (he i j)

theorem rowVal_add (g : J → J → ℝ) (p q : J → ℝ) (j : J) :
    rowVal g (fun i ↦ p i + q i) j = rowVal g p j + rowVal g q j := by
  unfold rowVal
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _

/-- **The absorption of a small kernel, in the sum norm with a weight**: if
    `a ≤ g (λ + eᵀ a)` at every link, `g` multiplies the weighted sum by at most `γ` and `eᵀ` by at
    most `ε`, with `γ ε ≤ 1 / 2`, the weighted sum of `a` is at most `2 γ` times that of `λ`. -/
theorem weighted_sum_le {g e : J → J → ℝ} (he : ∀ i j, 0 ≤ e i j)
    {w a l : J → ℝ} (hw : ∀ j, 0 ≤ w j) (ha0 : ∀ j, 0 ≤ a j) (hl0 : ∀ j, 0 ≤ l j) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hγε : γ * ε ≤ 1 / 2) (h1 : ∀ i, ∑ j, w j * g j i ≤ γ * w i)
    (h2 : ∀ i, ∑ j, w j * e i j ≤ ε * w i)
    (ha : ∀ j, a j ≤ rowVal g (fun i ↦ l i + colVal e a i) j) :
    ∑ j, w j * a j ≤ 2 * γ * ∑ j, w j * l j := by
  have k1 : ∀ p : J → ℝ, (∀ j, 0 ≤ p j) →
      ∑ j, w j * rowVal g p j ≤ γ * ∑ i, w i * p i := fun p hp ↦ by
    have e1 : ∑ j, w j * rowVal g p j = ∑ i, (∑ j, w j * g j i) * p i := by
      unfold rowVal
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 i) (hp i)
  have k2 : ∑ i, w i * colVal e a i ≤ ε * ∑ j, w j * a j := by
    have e1 : ∑ i, w i * colVal e a i = ∑ j, (∑ i, w i * e j i) * a j := by
      unfold colVal
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2 i) (ha0 i)
  have k3 : ∑ j, w j * a j ≤ γ * ∑ i, w i * (l i + colVal e a i) :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ha j) (hw j)).trans
      (k1 _ fun j ↦ add_nonneg (hl0 j) (colVal_nonneg he ha0 j))
  have e2 : ∑ i, w i * (l i + colVal e a i) =
      ∑ i, w i * l i + ∑ i, w i * colVal e a i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
  rw [e2, mul_add] at k3
  have k4 := mul_le_mul_of_nonneg_left k2 hγ
  have k5 : 0 ≤ ∑ j, w j * a j := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (ha0 j)
  have k6 : γ * (ε * ∑ j, w j * a j) ≤ 1 / 2 * ∑ j, w j * a j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hγε k5
  linarith

/-- **The absorption of a small kernel, in the sup norm**: with row sums of `g` at most `γ` and
    column sums of `e` at most `ε`, `γ ε ≤ 1 / 2`, a profile with `a ≤ g (λ + eᵀ a)` and `λ ≤ r` is
    at most `2 γ r`. -/
theorem sup_absorb_le {g e : J → J → ℝ} (hg : ∀ i j, 0 ≤ g i j) (he : ∀ i j, 0 ≤ e i j)
    {a l : J → ℝ} (ha0 : ∀ j, 0 ≤ a j) {γ ε r : ℝ} (hr : 0 ≤ r)
    (hγε : γ * ε ≤ 1 / 2) (h1 : ∀ j, ∑ i, g j i ≤ γ) (h2 : ∀ j, ∑ i, e i j ≤ ε)
    (hl : ∀ j, l j ≤ r) (ha : ∀ j, a j ≤ rowVal g (fun i ↦ l i + colVal e a i) j) (j : J) :
    a j ≤ 2 * γ * r := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ a ⟨j, Finset.mem_univ j⟩
  have hB := ha0 m
  have k1 : ∀ i, l i + colVal e a i ≤ r + ε * a m := fun i ↦ by
    refine add_le_add (hl i) ?_
    refine le_trans (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hm k (Finset.mem_univ k)) (he k i)) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h2 i) hB
  have k2 : a m ≤ γ * (r + ε * a m) := by
    refine (ha m).trans ((rowVal_mono hg k1 m).trans ?_)
    unfold rowVal
    rw [← Finset.sum_mul]
    have hε : 0 ≤ ε := (Finset.sum_nonneg fun i _ ↦ he i m).trans (h2 m)
    exact mul_le_mul_of_nonneg_right (h1 m) (add_nonneg hr (mul_nonneg hε hB))
  have k3 := mul_le_mul_of_nonneg_right hγε hB
  have k4 := hm j (Finset.mem_univ j)
  nlinarith

/-- **THE WEIGHTED SUM OVER A FAMILY OF SOURCES**: for profiles `a c`, `l c` of sources `c` with
    `a c ≤ g (l c + eᵀ (a c))` and weights with `σ j c ≤ ρ j i * σ i c`, the sums
    `∑ c, σ j c * a c j` satisfy the same inequality with the kernels `ρ g` and `ρ e`; so
    `sup_absorb_le` bounds them. -/
theorem family_absorb {C : Type*} (s : Finset C) {g e ρ : J → J → ℝ} {σ : J → C → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (he : ∀ i j, 0 ≤ e i j) (hρ0 : ∀ i j, 0 ≤ ρ i j)
    (hσ0 : ∀ j c, 0 ≤ σ j c) (hσ : ∀ j i c, σ j c ≤ ρ j i * σ i c) {a l : C → J → ℝ}
    (ha0 : ∀ c j, 0 ≤ a c j) (hl0 : ∀ c j, 0 ≤ l c j)
    (ha : ∀ c j, a c j ≤ rowVal g (fun i ↦ l c i + colVal e (a c) i) j) (j : J) :
    ∑ c ∈ s, σ j c * a c j ≤ rowVal (fun j i ↦ ρ j i * g j i)
      (fun i ↦ (∑ c ∈ s, σ i c * l c i) +
        colVal (fun k i ↦ ρ i k * e k i) (fun k ↦ ∑ c ∈ s, σ k c * a c k) i) j := by
  have h1 : ∀ c ∈ s, σ j c * a c j ≤ ∑ i, ρ j i * g j i *
      (σ i c * l c i + ∑ k, ρ i k * e k i * (σ k c * a c k)) := fun c _ ↦ by
    refine (mul_le_mul_of_nonneg_left (ha c j) (hσ0 j c)).trans ?_
    unfold rowVal
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 : 0 ≤ l c i + colVal e (a c) i := add_nonneg (hl0 c i) (colVal_nonneg he (ha0 c) i)
    have h3 : σ i c * colVal e (a c) i ≤ ∑ k, ρ i k * e k i * (σ k c * a c k) := by
      unfold colVal
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h4 := mul_le_mul_of_nonneg_right (hσ i k c) (mul_nonneg (he k i) (ha0 c k))
      linarith
    have h5 := mul_le_mul_of_nonneg_right (hσ j i c) (mul_nonneg (hg j i) h2)
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hρ0 j i) (hg j i))
    rw [mul_add]
    linarith
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  unfold rowVal colVal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h7 : ∑ c ∈ s, ∑ k, ρ i k * e k i * (σ k c * a c k) =
      ∑ k, ρ i k * e k i * ∑ c ∈ s, σ k c * a c k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h7]

end Profiles

/-! ## Section 3. A model of the second derivative along the free links -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

/-- **Every move by a direction of the free links is a move of the configurations of the group.** -/
theorem exists_move (S : Finset J) (U : J → carrierRange L)
    {x : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (hx : x ∈ freeDirs L S) (t : ℝ) :
    ∃ V : J → carrierRange L,
      unitOn S (matrixHom L) V = expMove (unitOn S (matrixHom L) U) x t ∧
      ∀ j, frobNorm ((V j).1.1 - (U j).1.1) ≤ |t| * frobNorm (x j) := by
  have hg : ∀ j, ∃ g : carrierRange L, g.1.1 = NormedSpace.exp (t • x j) := fun j ↦
    ⟨⟨expUnitary (t • x j) (Submodule.smul_mem _ t (hx.1 j)).1,
      lieTangent_exp_one_mem (Submodule.smul_mem _ t (hx.1 j))⟩, rfl⟩
  choose g hg using hg
  refine ⟨fun j ↦ U j * g j, ?_, fun j ↦ ?_⟩
  · funext j
    rw [expMove_at]
    unfold unitOn
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      rw [hx.2 j hj, smul_zero, NormedSpace.exp_zero, mul_one]
    · simp only [hj, ↓reduceIte]
      change (U j).1.1 * (g j).1.1 = (U j).1.1 * NormedSpace.exp (t • x j)
      rw [hg j]
  · change frobNorm ((U j).1.1 * (g j).1.1 - (U j).1.1) ≤ |t| * frobNorm (x j)
    have hid : (U j).1.1 * (g j).1.1 - (U j).1.1 = (U j).1.1 * ((g j).1.1 - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hid, hg j, ← frobNorm_smul]
    exact (frobNorm_unitary_mul_left (U j).1 _).le.trans
      (frobNorm_exp_sub_one_le_of_mem L (Submodule.smul_mem _ t (hx.1 j)))

/-- **A MODEL OF THE SECOND DERIVATIVE ALONG THE FREE LINKS**: a bilinear form `H` on the
    directions of the links off `S` whose solutions are read at every link through a kernel `g`: a
    direction `z` with `|H z y| ≤ ∑ l j |y j|` for every `y` has `|z j| ≤ ∑ g j i l i`. -/
structure ModelForm (S : Finset J) (H : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ)
    (g : J → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ g i j
  bound : ∀ (z : freeDirs L S) (l : J → ℝ), (∀ j, 0 ≤ l j) →
    (∀ y : freeDirs L S, |H z y| ≤ ∑ j, l j * frobNorm (y.1 j)) →
    ∀ j, frobNorm (z.1 j) ≤ rowVal g l j

omit [DecidableEq J] in
/-- A model solves every equation. -/
theorem model_solve {S : Finset J} {H : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ} {g : J → J → ℝ}
    (hH : ModelForm L S H g) (l : freeDirs L S →ₗ[ℝ] ℝ) :
    ∃ z : freeDirs L S, ∀ y, H z y = l y := by
  refine exists_solve H (fun z hz ↦ ?_) l
  have h := hH.bound z (fun _ ↦ 0) (fun _ ↦ le_rfl) fun y ↦ by
    rw [hz y, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg le_rfl (frobNorm_nonneg _)
  refine Subtype.ext (funext fun j ↦ ?_)
  have h1 : rowVal g (fun _ ↦ 0) j = 0 := by
    unfold rowVal
    simp only [mul_zero, Finset.sum_const_zero]
  have h2 := h j
  rw [h1] at h2
  exact frobNorm_eq_zero.mp (le_antisymm h2 (frobNorm_nonneg _))

/-- The derivative along the free links as a linear function of the direction. -/
def slopeAt (S : Finset J) (Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (U : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : freeDirs L S →ₗ[ℝ] ℝ where
  toFun y := rightDer y.1 Q U
  map_add' y y' := rightDer_add_dir y.1 y'.1 Q U
  map_smul' c y := rightDer_smul_dir c y.1 Q U

/-- **THE ITERATION OF THE MODEL.** At the configuration `U₀` the slope along the free links is at
    most `r` at every link; within `δ` of `U₀` the second derivative differs from the model by a
    kernel with column sums at most `ε`; the rows of the kernel of the solutions sum to at most
    `γ`, `γ ε ≤ 1 / 2` and `2 γ r ≤ δ`. Then for every `K` there is a configuration within
    `2 γ r` of `U₀` with a slope at most `r / 2 ^ K` at every link. -/
theorem exists_small_slope (S : Finset J)
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {H : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ} {g : J → J → ℝ} (hH : ModelForm L S H g)
    {U₀ : J → carrierRange L} {γ ε r δ : ℝ} (hγ0 : 0 ≤ γ) (hr : 0 ≤ r)
    (hγ : ∀ j, ∑ i, g j i ≤ γ) (hγε : γ * ε ≤ 1 / 2) (hδ : 2 * γ * r ≤ δ)
    (h0 : ∀ y : freeDirs L S,
      |rightDer y.1 Q (unitOn S (matrixHom L) U₀)| ≤ r * ∑ j, frobNorm (y.1 j))
    (hdev : ∀ U : J → carrierRange L, (∀ j, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) →
      ∃ e : J → J → ℝ, (∀ i j, 0 ≤ e i j) ∧ (∀ j, ∑ i, e i j ≤ ε) ∧
        ∀ z y : freeDirs L S, |rightDers [z.1, y.1] Q (unitOn S (matrixHom L) U) - H z y| ≤
          ∑ i, ∑ j, e i j * (frobNorm (z.1 i) * frobNorm (y.1 j))) (K : ℕ) :
    ∃ U : J → carrierRange L,
      (∀ j, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ 2 * γ * r * (1 - (1 / 2) ^ K)) ∧
      ∀ y : freeDirs L S, |rightDer y.1 Q (unitOn S (matrixHom L) U)| ≤
        r * (1 / 2) ^ K * ∑ j, frobNorm (y.1 j) := by
  induction K with
  | zero =>
    refine ⟨U₀, fun j ↦ ?_, fun y ↦ ?_⟩
    · rw [sub_self, frobNorm_zero, pow_zero, sub_self, mul_zero]
    · rw [pow_zero, mul_one]
      exact h0 y
  | succ K ih =>
    obtain ⟨U, hU1, hU2⟩ := ih
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = r * (1 / 2) ^ K := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by
      rw [hq]
      positivity
    have hqr : q ≤ r := by
      rw [hq]
      exact mul_le_of_le_one_right hr (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨z, hz⟩ := model_solve L hH (-slopeAt L S Q (unitOn S (matrixHom L) U))
    have hz1 : ∀ y : freeDirs L S, H z y = -rightDer y.1 Q (unitOn S (matrixHom L) U) :=
      fun y ↦ hz y
    have hzb : ∀ j, frobNorm (z.1 j) ≤ γ * q := fun j ↦ by
      have h1 := hH.bound z (fun _ ↦ q) (fun _ ↦ hq0) (fun y ↦ by
        rw [hz1 y, abs_neg, ← Finset.mul_sum, hq]
        exact hU2 y) j
      refine h1.trans ?_
      unfold rowVal
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hγ j) hq0
    have hnear : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V : J → carrierRange L,
        (∀ j, frobNorm ((V j).1.1 - (U j).1.1) ≤ |t| * frobNorm (z.1 j)) →
        ∀ j, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * γ * r * (1 - (1 / 2) ^ (K + 1)) :=
      fun t ht V hV j ↦ by
        have e1 : (V j).1.1 - (U₀ j).1.1 = ((V j).1.1 - (U j).1.1) + ((U j).1.1 - (U₀ j).1.1) :=
          (sub_add_sub_cancel _ _ _).symm
        rw [e1]
        refine (frobNorm_add_le _ _).trans ?_
        have h1 : |t| * frobNorm (z.1 j) ≤ γ * q := by
          rw [abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) ht.2).trans (hzb j)
        have h2 : γ * q = γ * r * (1 / 2) ^ K := by
          rw [hq]
          ring
        have h3 : 2 * γ * r * (1 - (1 / 2 : ℝ) ^ (K + 1)) =
            γ * r * (1 / 2) ^ K + 2 * γ * r * (1 - (1 / 2) ^ K) := by
          rw [pow_succ]
          ring
        rw [h3, ← h2]
        exact add_le_add ((hV j).trans h1) (hU1 j)
    have hle : 2 * γ * r * (1 - (1 / 2 : ℝ) ^ (K + 1)) ≤ δ := by
      refine le_trans (mul_le_of_le_one_right (by positivity) ?_) hδ
      have : (0 : ℝ) ≤ (1 / 2) ^ (K + 1) := by positivity
      linarith
    obtain ⟨V, hV1, hV2⟩ := exists_move L S U z.2 1
    refine ⟨V, hnear 1 ⟨zero_le_one, le_rfl⟩ V hV2, fun y ↦ ?_⟩
    have hd : ∀ t, HasDerivAt
        (fun t : ℝ ↦ rightDer y.1 Q (expMove (unitOn S (matrixHom L) U) z.1 t) - t * H z y)
        (rightDers [z.1, y.1] Q (expMove (unitOn S (matrixHom L) U) z.1 t) - H z y) t :=
      fun t ↦ by
        have h1 := hasDerivAt_rightMove (contDiff_rightDer hQ y.1) (unitOn S (matrixHom L) U)
          z.1 t
        have h2 := (hasDerivAt_id t).mul_const (H z y)
        rw [one_mul] at h2
        exact h1.sub h2
    have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖rightDers [z.1, y.1] Q (expMove (unitOn S (matrixHom L) U) z.1 t) - H z y‖ ≤
          r * (1 / 2) ^ (K + 1) * ∑ j, frobNorm (y.1 j) := fun t ht ↦ by
      obtain ⟨W, hW1, hW2⟩ := exists_move L S U z.2 t
      obtain ⟨e, he0, he1, he2⟩ := hdev W fun j ↦
        (hnear t ⟨ht.1, ht.2.le⟩ W hW2 j).trans hle
      rw [← hW1, Real.norm_eq_abs]
      refine (he2 z y).trans ?_
      have k1 : ∑ i, ∑ j, e i j * (frobNorm (z.1 i) * frobNorm (y.1 j)) ≤
          ∑ i, ∑ j, e i j * (γ * q * frobNorm (y.1 j)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hzb i) (frobNorm_nonneg _)) (he0 i j)
      refine k1.trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have k2 := mul_le_mul_of_nonneg_right (he1 j)
        (mul_nonneg (mul_nonneg hγ0 hq0) (frobNorm_nonneg (y.1 j)))
      refine k2.trans ?_
      have k3 : ε * (γ * q * frobNorm (y.1 j)) = γ * ε * (q * frobNorm (y.1 j)) := by ring
      have k4 : r * (1 / 2 : ℝ) ^ (K + 1) * frobNorm (y.1 j) =
          1 / 2 * (q * frobNorm (y.1 j)) := by
        rw [hq, pow_succ]
        ring
      rw [k3, k4]
      exact mul_le_mul_of_nonneg_right hγε (mul_nonneg hq0 (frobNorm_nonneg _))
    have k := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ ↦ (hd t).hasDerivWithinAt) hb
    have e0 : rightDer y.1 Q (unitOn S (matrixHom L) V) =
        (rightDer y.1 Q (expMove (unitOn S (matrixHom L) U) z.1 1) - 1 * H z y) -
          (rightDer y.1 Q (expMove (unitOn S (matrixHom L) U) z.1 0) - 0 * H z y) := by
      rw [← hV1, expMove_zero, hz1 y]
      ring
    rw [e0, ← Real.norm_eq_abs]
    exact k

end Model

/-! ## Section 4. The exact lifts at a configuration near the model -/

section Lifts

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J]
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The derivative of the force of the direction `Z` along the free links, as a linear function of
    the direction of the free links. -/
def forceSlope (S : Finset J) (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (Z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) : freeDirs L S →ₗ[ℝ] ℝ where
  toFun x := rightDers [((0 : E), x.1), Z] P z
  map_add' x x' := by
    have e : ((0 : E), (x + x').1) = ((0 : E), x.1) + ((0 : E), x'.1) :=
      Prod.ext (add_zero _).symm rfl
    rw [e]
    exact rightDer_add_dir _ _ _ _
  map_smul' c x := by
    have e : ((0 : E), (c • x).1) = c • ((0 : E), x.1) := Prod.ext (smul_zero _).symm rfl
    rw [e]
    exact rightDer_smul_dir _ _ _ _

theorem rightDer_add_dir_fun (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (Z Z' : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    rightDer (Z + Z') P = fun z ↦ rightDer Z P z + rightDer Z' P z :=
  funext fun _ ↦ rightDer_add_dir _ _ _ _

/-- The force is linear in the direction, so its slope is. -/
theorem forceSlope_add (S : Finset J)
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P)
    (Z Z' z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    forceSlope L S P (Z + Z') z = forceSlope L S P Z z + forceSlope L S P Z' z := by
  ext x
  change rightDer ((0 : E), x.1) (rightDer (Z + Z') P) z =
    rightDer ((0 : E), x.1) (rightDer Z P) z + rightDer ((0 : E), x.1) (rightDer Z' P) z
  rw [rightDer_add_dir_fun]
  exact rightDer_add_fun (contDiff_rightDer hP Z) (contDiff_rightDer hP Z') _ _

theorem forceSlope_smul (S : Finset J)
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) (c : ℝ)
    (Z z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    forceSlope L S P (c • Z) z = c • forceSlope L S P Z z := by
  ext x
  have e : rightDer (c • Z) P = fun z ↦ c * rightDer Z P z :=
    funext fun _ ↦ rightDer_smul_dir _ _ _ _
  change rightDer ((0 : E), x.1) (rightDer (c • Z) P) z =
    c * rightDer ((0 : E), x.1) (rightDer Z P) z
  rw [e]
  have h := ((contDiff_rightDer hP Z).differentiable (by simp) z).hasFDerivAt.const_mul c
  have h2 : fderiv ℝ (fun y ↦ c * rightDer Z P y) z = c • fderiv ℝ (rightDer Z P) z := h.fderiv
  exact DFunLike.congr_fun h2 _

/-- **The second derivative of the potential along the free links**, as a bilinear form: the
    direction of the force first, the direction of its derivative second. -/
def linkHess (S : Finset J) {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hP : ContDiff ℝ ∞ P) (z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ where
  toFun Y := forceSlope L S P ((0 : E), Y.1) z
  map_add' Y Y' := by
    have e : ((0 : E), (Y + Y').1) = ((0 : E), Y.1) + ((0 : E), Y'.1) :=
      Prod.ext (add_zero _).symm rfl
    rw [e, forceSlope_add L S hP]
  map_smul' c Y := by
    have e : ((0 : E), (c • Y).1) = c • ((0 : E), Y.1) := Prod.ext (smul_zero _).symm rfl
    rw [e, forceSlope_smul L S hP]
    rfl

/-- **EXACT LIFTS NEAR A MODEL.** At the point `z` the second derivative of the potential along the
    free links differs from the model by a kernel `e` with column sums at most `ε`, the rows of the
    kernel `g` of the solutions sum to at most `γ`, and `γ ε ≤ 1 / 2`. Then every direction `X` of
    the parameter has a direction `Y` of the free links for which the force of the pair `(X, Y)` has
    the slope zero along all the free links, and for every profile `l` of the slope of the force of
    `(X, 0)`: `|Y j| ≤ ∑ g j i (l i + ∑ e k i |Y k|)`. -/
theorem exists_exact_lift (S : Finset J)
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P)
    {H : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ} {g : J → J → ℝ} (hH : ModelForm L S H g)
    (z : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) {γ ε : ℝ}
    (hγ : ∀ j, ∑ i, g j i ≤ γ) (hγε : γ * ε ≤ 1 / 2) {e : J → J → ℝ} (he0 : ∀ i j, 0 ≤ e i j)
    (he1 : ∀ j, ∑ i, e i j ≤ ε)
    (he2 : ∀ Y x : freeDirs L S, |rightDers [((0 : E), x.1), (0, Y.1)] P z - H Y x| ≤
      ∑ i, ∑ j, e i j * (frobNorm (Y.1 i) * frobNorm (x.1 j))) (X : E) :
    ∃ Y : freeDirs L S, (∀ x : freeDirs L S, rightDers [((0 : E), x.1), (X, Y.1)] P z = 0) ∧
      ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
        (∀ x : freeDirs L S,
          |rightDers [((0 : E), x.1), (X, 0)] P z| ≤ ∑ j, l j * frobNorm (x.1 j)) →
        ∀ j, frobNorm (Y.1 j) ≤
          rowVal g (fun i ↦ l i + colVal e (fun k ↦ frobNorm (Y.1 k)) i) j := by
  have key : ∀ Y x : freeDirs L S, ∑ i, ∑ j, e i j * (frobNorm (Y.1 i) * frobNorm (x.1 j)) =
      ∑ j, colVal e (fun k ↦ frobNorm (Y.1 k)) j * frobNorm (x.1 j) := fun Y x ↦ by
    unfold colVal
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  have hcol : ∀ Y : freeDirs L S, ∀ j, 0 ≤ colVal e (fun k ↦ frobNorm (Y.1 k)) j :=
    fun Y ↦ colVal_nonneg he0 fun _ ↦ frobNorm_nonneg _
  have hnull : ∀ Y : freeDirs L S, (∀ x, linkHess L S hP z Y x = 0) → Y = 0 := fun Y hY ↦ by
    have h1 := hH.bound Y (colVal e fun k ↦ frobNorm (Y.1 k)) (hcol Y) fun x ↦ by
      have h2 := he2 Y x
      have h3 : rightDers [((0 : E), x.1), (0, Y.1)] P z = 0 := hY x
      rw [h3, zero_sub, abs_neg, key] at h2
      exact h2
    refine Subtype.ext (funext fun j ↦ ?_)
    have h4 := sup_absorb_le hH.nonneg he0 (a := fun k ↦ frobNorm (Y.1 k)) (l := fun _ ↦ 0)
      (fun _ ↦ frobNorm_nonneg _) le_rfl hγε hγ he1 (fun _ ↦ le_rfl) (fun i ↦ by
        refine (h1 i).trans (le_of_eq ?_)
        simp only [zero_add]) j
    rw [mul_zero] at h4
    exact frobNorm_eq_zero.mp (le_antisymm h4 (frobNorm_nonneg _))
  obtain ⟨Y, hY⟩ := exists_solve (linkHess L S hP z) hnull (-forceSlope L S P (X, 0) z)
  have hY1 : ∀ x : freeDirs L S, rightDers [((0 : E), x.1), (0, Y.1)] P z =
      -rightDers [((0 : E), x.1), (X, 0)] P z := fun x ↦ hY x
  refine ⟨Y, fun x ↦ ?_, fun l hl0 hl ↦ ?_⟩
  · have e1 : ((X, Y.1) : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) =
        (X, 0) + ((0 : E), Y.1) := Prod.ext (add_zero _).symm (zero_add _).symm
    have h1 := congrArg (fun f : freeDirs L S →ₗ[ℝ] ℝ ↦ f x)
      (forceSlope_add L S hP (X, 0) ((0 : E), Y.1) z)
    rw [← e1] at h1
    have h2 : rightDers [((0 : E), x.1), (X, Y.1)] P z =
        rightDers [((0 : E), x.1), (X, 0)] P z +
          rightDers [((0 : E), x.1), (0, Y.1)] P z := h1
    rw [h2, hY1 x, add_neg_cancel]
  · refine hH.bound Y _ (fun i ↦ add_nonneg (hl0 i) (hcol Y i)) fun x ↦ ?_
    have h1 := he2 Y x
    rw [key] at h1
    have h2 : |rightDers [((0 : E), x.1), (0, Y.1)] P z| ≤ ∑ j, l j * frobNorm (x.1 j) := by
      rw [hY1 x, abs_neg]
      exact hl x
    have h3 : |H Y x| ≤ |rightDers [((0 : E), x.1), (0, Y.1)] P z| +
        |rightDers [((0 : E), x.1), (0, Y.1)] P z - H Y x| := by
      have h4 := abs_add_le (rightDers [((0 : E), x.1), (0, Y.1)] P z)
        (-(rightDers [((0 : E), x.1), (0, Y.1)] P z - H Y x))
      rw [abs_neg] at h4
      refine le_trans (le_of_eq ?_) h4
      congr 1
      ring
    refine h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm

end Lifts

/-! ## Section 5. A point near a minimum from a model and a floor far from a base point -/

section Minimum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The sum of the norms over the links against the root of the sum of their squares. -/
theorem sum_frob_le_fieldRoot (x : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    ∑ j, frobNorm (x j) ≤ Real.sqrt (Fintype.card J : ℝ) * fieldRoot x := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : J ↦ (1 : ℝ))
    fun j ↦ frobNorm (x j)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h

omit [DecidableEq J] in
/-- A kernel with row and column sums at most `ε`, read on one direction twice. -/
theorem kernel_quad_le {e : J → J → ℝ} (he0 : ∀ i j, 0 ≤ e i j) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ i, ∑ j, e i j ≤ ε) (h2 : ∀ j, ∑ i, e i j ≤ ε)
    (x : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    ∑ i, ∑ j, e i j * (frobNorm (x i) * frobNorm (x j)) ≤ ε * fieldRoot x ^ 2 := by
  have h := sum_sum_mul_le_of_row_col Finset.univ Finset.univ (fun i _ j _ ↦ he0 i j) hε
    (fun i _ ↦ h1 i) (fun j _ ↦ h2 j) (fun j ↦ frobNorm (x j)) fun j ↦ frobNorm (x j)
  refine h.trans (le_of_eq ?_)
  rw [pow_two]
  rfl

/-- **The potential from below near a point of small slope**: with the slope at most `η` and the
    second derivative at least `lam` within `2 b` of `U₁`, the potential at a configuration within
    `b` of `U₁` is at least its value there, less `η² / lam`, plus `lam / 4` times the square of
    the distance. -/
theorem potential_ge_quad {S : Finset J}
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {U₁ : J → carrierRange L} {b η lam : ℝ} (hlam : 0 < lam) (hbL : b < expSurjDelta L)
    (hs : ∀ x ∈ freeDirs L S,
      |rightDer x Q (unitOn S (matrixHom L) U₁)| ≤ η * fieldRoot x)
    (hl : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₁ j).1.1) ≤ 2 * b) →
      ∀ x ∈ freeDirs L S, lam * fieldRoot x ^ 2 ≤ rightDers [x, x] Q (unitOn S (matrixHom L) V))
    {V : J → carrierRange L} (hV : ∀ j ∉ S, frobNorm ((V j).1.1 - (U₁ j).1.1) ≤ b) :
    Q (unitOn S (matrixHom L) U₁) - η ^ 2 / lam + lam / 4 * offDist L S U₁ V ^ 2 ≤
      Q (unitOn S (matrixHom L) V) := by
  obtain ⟨x, hx, h1, -, h3, h4⟩ := exists_segment L S hbL hV
  have k := expSegment_lower hQ (unitOn S (matrixHom L) U₁) x (c := lam * fieldRoot x ^ 2)
    fun t ht ↦ by
      obtain ⟨W, hW1, hW2⟩ := h4 t ht
      rw [← hW1]
      exact hl W hW2 x hx
  have k2 := (abs_le.mp (hs x hx)).1
  have k3 : η * fieldRoot x - lam / 4 * fieldRoot x ^ 2 ≤ η ^ 2 / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [sq_nonneg (η - lam / 2 * fieldRoot x)]
  have k5 : lam / 4 * offDist L S U₁ V ^ 2 ≤ lam / 4 * fieldRoot x ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (offDist_nonneg L S U₁ V) h1 2) (by positivity)
  rw [h3]
  linarith

/-- **A POINT NEAR A MINIMUM FROM A MODEL.** Data at a base configuration `U₀`: the slope along the
    free links at most `r` at every link; a model `H` of the second derivative between `c` and `C`,
    with its solutions read through a kernel with row sums at most `γ`; within `δ` of `U₀` the
    second derivative of the potential differs from the model by a kernel with row and column sums
    at most `ε < c`, `γ ε ≤ 1 / 2`; and at every configuration with a free link farther than `b₀`
    from `U₀` the potential is larger by `h₀`. Then within `2 γ r` of `U₀` there is a point near a
    minimum in the sense of `NearMinimum`, with a slope as small as one wants. -/
theorem exists_nearMinimum (S : Finset J)
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {H : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ} {g : J → J → ℝ} (hH : ModelForm L S H g)
    {c C : ℝ} (hc : ∀ x : freeDirs L S, c * fieldRoot x.1 ^ 2 ≤ H x x)
    (hC : ∀ x : freeDirs L S, H x x ≤ C * fieldRoot x.1 ^ 2) {U₀ : J → carrierRange L}
    {γ ε r δ b₀ b h₀ η h : ℝ} (hγ0 : 0 ≤ γ) (hr : 0 ≤ r) (hγ : ∀ j, ∑ i, g j i ≤ γ)
    (hγε : γ * ε ≤ 1 / 2) (hε : 0 ≤ ε) (hεc : ε < c)
    (h0 : ∀ y : freeDirs L S,
      |rightDer y.1 Q (unitOn S (matrixHom L) U₀)| ≤ r * ∑ j, frobNorm (y.1 j))
    (hdev : ∀ U : J → carrierRange L, (∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) →
      ∃ e : J → J → ℝ, (∀ i j, 0 ≤ e i j) ∧ (∀ j, ∑ i, e i j ≤ ε) ∧ (∀ i, ∑ j, e i j ≤ ε) ∧
        ∀ z y : freeDirs L S, |rightDers [z.1, y.1] Q (unitOn S (matrixHom L) U) - H z y| ≤
          ∑ i, ∑ j, e i j * (frobNorm (z.1 i) * frobNorm (y.1 j)))
    (hb₀ : 0 ≤ b₀) (hδ : 2 * (b₀ + 2 * γ * r) + 2 * γ * r ≤ δ)
    (hbL : b₀ + 2 * γ * r < expSurjDelta L) (hb : 0 ≤ b) (hbb : b ≤ b₀ + 2 * γ * r)
    (hfar : ∀ V : J → carrierRange L, (∃ j ∉ S, b₀ < frobNorm ((V j).1.1 - (U₀ j).1.1)) →
      Q (unitOn S (matrixHom L) U₀) + h₀ ≤ Q (unitOn S (matrixHom L) V))
    (hη : 0 < η) (h1 : h ≤ h₀ - η ^ 2 / (c - ε))
    (h2 : h ≤ (c - ε) / 4 * b ^ 2 - η ^ 2 / (c - ε)) :
    ∃ U₁ : J → carrierRange L, (∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ 2 * γ * r) ∧
      NearMinimum L S Q U₁ b η (c - ε) (C + ε) h := by
  have hlam : 0 < c - ε := sub_pos.mpr hεc
  have hγr : 0 ≤ 2 * γ * r := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, r * (1 / 2) ^ K * Real.sqrt (Fintype.card J : ℝ) ≤ η := by
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = r * Real.sqrt (Fintype.card J : ℝ) := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by
      rw [hA]
      positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hη (by linarith : 0 < A + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, ?_⟩
    have k1 : r * (1 / 2) ^ K * Real.sqrt (Fintype.card J : ℝ) = A * (1 / 2) ^ K := by
      rw [hA]
      ring
    have k2 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    have k3 := mul_lt_mul_of_pos_right hK (by linarith : 0 < A + 1)
    rw [div_mul_cancel₀ _ (by linarith : A + 1 ≠ 0)] at k3
    rw [k1]
    nlinarith
  obtain ⟨U₁, hU1, hU2⟩ := exists_small_slope L S hQ hH hγ0 hr hγ hγε
    (by linarith : 2 * γ * r ≤ δ) h0 (fun U hU ↦ by
      obtain ⟨e, e0, e1, -, e3⟩ := hdev U fun j _ ↦ hU j
      exact ⟨e, e0, e1, e3⟩) K
  have hU1' : ∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ 2 * γ * r := fun j ↦ by
    refine (hU1 j).trans (mul_le_of_le_one_right hγr ?_)
    have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    linarith
  have tri : ∀ (A B D : J → carrierRange L) (j : J), frobNorm ((A j).1.1 - (D j).1.1) ≤
      frobNorm ((A j).1.1 - (B j).1.1) + frobNorm ((B j).1.1 - (D j).1.1) := fun A B D j ↦ by
    have e1 : (A j).1.1 - (D j).1.1 = ((A j).1.1 - (B j).1.1) + ((B j).1.1 - (D j).1.1) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [e1]
    exact frobNorm_add_le _ _
  have hslope : ∀ x ∈ freeDirs L S,
      |rightDer x Q (unitOn S (matrixHom L) U₁)| ≤ η * fieldRoot x := fun x hx ↦ by
    refine (hU2 ⟨x, hx⟩).trans ?_
    have k1 := mul_le_mul_of_nonneg_left (sum_frob_le_fieldRoot L x)
      (by positivity : 0 ≤ r * (1 / 2 : ℝ) ^ K)
    refine k1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (fieldRoot_nonneg x)
  have hquad : ∀ V : J → carrierRange L,
      (∀ j ∉ S, frobNorm ((V j).1.1 - (U₁ j).1.1) ≤ 2 * (b₀ + 2 * γ * r)) →
      ∀ x ∈ freeDirs L S, (c - ε) * fieldRoot x ^ 2 ≤
          rightDers [x, x] Q (unitOn S (matrixHom L) V) ∧
        rightDers [x, x] Q (unitOn S (matrixHom L) V) ≤ (C + ε) * fieldRoot x ^ 2 :=
    fun V hV x hx ↦ by
      obtain ⟨e, e0, e1, e2, e3⟩ := hdev V fun j hj ↦
        (tri V U₁ U₀ j).trans ((add_le_add (hV j hj) (hU1' j)).trans hδ)
      have k1 := abs_le.mp ((e3 ⟨x, hx⟩ ⟨x, hx⟩).trans (kernel_quad_le L e0 hε e2 e1 x))
      have k2 := hc ⟨x, hx⟩
      have k3 := hC ⟨x, hx⟩
      have k4 := k1.1
      have k5 := k1.2
      change c * fieldRoot x ^ 2 ≤ H ⟨x, hx⟩ ⟨x, hx⟩ at k2
      change H ⟨x, hx⟩ ⟨x, hx⟩ ≤ C * fieldRoot x ^ 2 at k3
      exact ⟨by linarith, by linarith⟩
  have hge := fun {V : J → carrierRange L} ↦ potential_ge_quad L hQ hlam hbL hslope
    (fun V hV x hx ↦ (hquad V hV x hx).1) (V := V)
  refine ⟨U₁, hU1', hslope, fun V hV x hx ↦ (hquad V (fun j hj ↦ (hV j hj).trans ?_) x hx).1,
    fun V hV x hx ↦ (hquad V (fun j hj ↦ (hV j hj).trans ?_) x hx).2, fun V hV ↦ ?_⟩
  · linarith
  · linarith
  · by_cases hn : ∃ j ∉ S, b₀ < frobNorm ((V j).1.1 - (U₀ j).1.1)
    · have k1 := hfar V hn
      have k2 := hge (V := U₀) fun j _ ↦ by
        have k3 : (U₀ j).1.1 - (U₁ j).1.1 = -((U₁ j).1.1 - (U₀ j).1.1) := (neg_sub _ _).symm
        rw [k3, frobNorm_neg]
        linarith [hU1' j]
      have k4 : 0 ≤ (c - ε) / 4 * offDist L S U₁ U₀ ^ 2 := by positivity
      linarith
    · obtain ⟨j, hj, hjb⟩ := hV
      have hn' : ∀ i ∉ S, frobNorm ((V i).1.1 - (U₀ i).1.1) ≤ b₀ := fun i hi ↦
        not_lt.mp fun hlt ↦ hn ⟨i, hi, hlt⟩
      have k2 := hge (V := V) fun i hi ↦ by
        have k3 : (U₀ i).1.1 - (U₁ i).1.1 = -((U₁ i).1.1 - (U₀ i).1.1) := (neg_sub _ _).symm
        have k4 := tri V U₀ U₁ i
        rw [k3, frobNorm_neg] at k4
        linarith [hn' i hi, hU1' i]
      have k5 : b ^ 2 ≤ offDist L S U₁ V ^ 2 :=
        pow_le_pow_left₀ hb (hjb.le.trans (frob_le_offDist L U₁ V hj)) 2
      have k6 := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ (c - ε) / 4)
      linarith

end Minimum

end

end Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
