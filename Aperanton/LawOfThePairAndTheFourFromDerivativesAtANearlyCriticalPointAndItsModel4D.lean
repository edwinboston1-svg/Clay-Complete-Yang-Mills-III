/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D
import Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D

/-!
# The law of the pair and of the four from derivatives at a nearly critical point, and its model

Namespace `Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D`.

## What it binds

The law of the pair and of the four at a point of a large sharpness for currents with their moves
(`PointMotion`, `SharpPoint`, `SharpQuad`, `QuadAt`, `exists_sharpness_pair_and_four`,
`backConst`, the module
PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D); a point near a minimum
of the potential of a step (`NearMinimum`, `freeDirs`, root 2759); the second derivative along the
free links as a bilinear form and the solution of a linear equation (`linkHess`, `exists_solve`,
root 2760); the covariance and the fourth cumulant as functions of the parameter (`paramCov`,
`paramCumFour`, root 2694).

## What it holds

1. THE MOVE OF A FUNCTION (`exists_move_of_lower`, `exists_functionMove`, `fieldRoot_move_le`,
   `IsMove`): where the second derivative of the potential along the links off `S` is at least
   `lam`, every function `F` with a first derivative at most `Λ` has a direction `Y` with
   `D_x D_Y P = D_x F` for every direction `x` of these links, of a norm at most `Λ / lam`.
2. CENTRES AND NUMBERS (`flowCentre`, `flowNum`, `NearSmooth`, `NearThird`,
   `pointMotion_of_moves`): the functions less their centres are currents of a linear equation of
   motion at the point, and the numbers of the flow are the derivatives of `F j` along `Y i`: the
   inverse of the second derivative of the potential between the slopes of the two functions.
3. THE BACKGROUND IS A LINEAR PART (`quadAt_shift`, `abs_shift_number_le`): a function
   `∑ α i (F i)²` read in the currents has the linear part `∑ 2 α i (flowCentre i) f i`.
4. THE NUMBERS AT A SHARPNESS (`SharpPotential`, `CentredQuad`, `sharp_powers`,
   `sharpPoint_of_moves`, `sharpQuad_of_centredQuad`).
5. THE LAW FROM DERIVATIVES ALONE (`exists_sharpness_of_derivatives`): for every `η > 0` there is a
   sharpness from which on, at every point near a minimum of a potential whose numbers are at most
   `C (1 + log k) ^ a` in units of the sharpness: the covariance of two functions linear plus
   quadratic in the `F i` is `2 ∑ α i α' j (flowNum i j)²`, and the fourth cumulant of four is `16`
   times the weighted sum of the three cycles, within `backConst G₀ B₀ (δ (1 + δ)³) + η`, `δ` the
   sum of the linear weights `β i + 2 α i (flowCentre i)`.
6. AGAINST A MODEL (`FlowModel`, `abs_flowNum_sub_model_le`): for a symmetric form `B` with the
   solutions `Z i` of linear functions `l i`, the number of the pair `(i, j)` is `l j (Z i)` within
   `θ₁ (a₁ + a₀) + θ₂ a₀ a₁`, `θ₂` the difference of the second derivative to `B`, `θ₁` that of the
   slopes to `l`: an exact identity of the two solutions, no series.
7. THE LAW IN THE NUMBERS OF A MODEL (`abs_pair_term_sub_le`, `abs_four_term_sub_le`,
   `exists_sharpness_against_model`).

## From which hypotheses

A compact connected simple Lie group with its carrier; a finite set of links and a set `S` of
links at the unit; a smooth potential with a point near a minimum along the links off `S`, its
third derivative near the point and its first derivative everywhere; smooth functions with their
first two derivatives near the point; functions with their expansion in these at the point. In 5
and 7 every number is at most `C (1 + log k) ^ a` in units of the sharpness, every function and
first derivative at most `k ^ p` everywhere.

## The constants at the values the hypotheses force

At a sharpness `k` with the bound `A`: a move is at most `A² / √k`, the currents are at most `A³`
at the point, the third derivative puts `A³ √k` on the slope of the difference of the force and
the current; the module below is read at the bound `2 A³` and the power `2 p + 1`, and the
sharpness is taken from `30 A⁷ ≤ √k` as well. The numbers of a model stand at the order one: with
the second derivative at least `c k`, the slopes at most `Λ₁ √k` and the differences at most `θ₁
√k` and `θ₂ k`, the difference of the numbers is at most `(2 θ₁ Λ₁ + θ₂ Λ₁² / c) / c`, free of the
sharpness.

## The controls

`F i` a number: its slope is zero, so its move is zero and its numbers are zero. `F i` equal to the
force along a direction `Y` of the links off `S`: the move is `Y` itself, and the number of the pair
`(i, j)` is the second derivative of the potential along the two directions. `B` equal to the second
derivative at the point and `l i` the slope of `F i`, with `θ₁ = θ₂ = 0`: the two sides of 6 agree.

## The row

The module below takes the currents with their moves as data; here a point near a minimum gives
them. Root 2760 solves the same linear equation for the lifts of the directions of a parameter;
here the right side is the slope of any function of the field. Root 2790 has the potentials of the
plaquettes for a form of a level; here the form is the second derivative of the potential itself,
compared with a form at the end.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718) and the law of
a pair at a level (`TwoPointAxisLaw`, the same root): the functions `F i` are the curls at the
plaquettes times the root of the sharpness, the potential is the joint potential of a chain of
block steps with the coarse field held (root 2762), its point near a minimum comes from a model of
its second derivative, and the numbers of the model are the entries of the inverse of the form of
the chain between two curls.

## The names it supplies

`rightDer_add_number`; `rightDer_sub_eq`; `fieldRoot_eq_zero`; `exists_move_of_lower`;
`NearSmooth`; `NearThird`; `IsMove`; `flowCentre`; `flowNum`; `sub_flowCentre_value`;
`exists_functionMove`; `pointMotion_of_moves`; `fieldRoot_move_le`; `nearSlope_add_number`;
`nearSlope_mono`; `nearFlat_mono`; `nearMinimum_mono`; `pointMotion_mono`; `quadAt_shift`;
`abs_shift_number_le`; `SharpPotential`; `CentredQuad`; `sharp_powers`; `sharpPoint_of_moves`;
`sharpQuad_of_centredQuad`; `exists_sharpness_of_derivatives`; `FlowModel`;
`abs_flowNum_sub_model_le`; `abs_square_sub_le`; `abs_four_sub_le`; `abs_threeCycles_sub_le`;
`abs_weighted_pair_sub_le`; `abs_pair_term_sub_le`; `abs_four_term_sub_le`;
`exists_sharpness_against_model`.

## The domain of the statement

Every compact connected simple Lie group with its carrier, every finite set of links, every set `S`
of links at the unit, every real normed algebra of parameters, every set of indices.
-/

set_option autoImplicit false

namespace Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D

open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDer contDiff_rightDers rightDers_sub_fun rightDer_add_dir
    rightDer_smul_dir)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (fieldRoot fieldRoot_nonneg fieldRoot_mul_self)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D
open Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
  (exists_solve linkHess)
open Aperanton.PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D

noncomputable section

/-! ## Section 1. A number added to a function; the move of a linear function -/

section Calculus

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A number added to a function is not seen by its derivatives. -/
theorem rightDer_add_number {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) (X : A) :
    rightDer X (fun U ↦ F U + c) = rightDer X F := by
  funext U
  have h : HasFDerivAt (fun V ↦ F V + c) (fderiv ℝ F U) U :=
    ((hF.differentiable (by simp)) U).hasFDerivAt.add_const c
  change fderiv ℝ (fun V ↦ F V + c) U (U * X) = fderiv ℝ F U (U * X)
  rw [h.fderiv]

theorem rightDer_sub_eq {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (X : A) :
    rightDer X (fun U ↦ F U - H U) = fun U ↦ rightDer X F U - rightDer X H U :=
  rightDers_sub_fun hF hH [X]

end Calculus

/-- A field with the norm zero is zero. -/
theorem fieldRoot_eq_zero {J : Type*} [Fintype J] {d : ℕ} {x : J → Matrix (Fin d) (Fin d) ℂ}
    (h : fieldRoot x = 0) : x = 0 := by
  have h1 := fieldRoot_mul_self x
  rw [h, mul_zero] at h1
  funext j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sq_nonneg (frobNorm (x e))).mp h1.symm j
    (Finset.mem_univ j)
  exact frobNorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

section Point

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (L : IsCompactConnectedSimpleLieGroup H)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ

variable {J : Type} [Fintype J]

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]

/-- **(1) `exists_move_of_lower`.** THE MOVE OF A LINEAR FUNCTION. Where the second derivative of
    the potential along the links off `S` is at least `lam`, every linear function `l` of these
    directions is the derivative of the force along one direction `Y` of them, and `Y` is at most
    the norm of `l` over `lam`. -/
theorem exists_move_of_lower (S : Finset J) {P : E × (J → 𝓜) → ℝ} (hP : ContDiff ℝ ∞ P)
    (z : E × (J → 𝓜)) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hlow : ∀ x ∈ freeDirs L S,
      lam * fieldRoot x ^ 2 ≤ rightDers [((0 : E), x), (0, x)] P z)
    (l : freeDirs L S →ₗ[ℝ] ℝ) (hl : ∀ x : freeDirs L S, |l x| ≤ Λ * fieldRoot x.1) :
    ∃ Y : freeDirs L S,
      (∀ x : freeDirs L S, rightDers [((0 : E), x.1), (0, Y.1)] P z = l x) ∧
        lam * fieldRoot Y.1 ≤ Λ := by
  obtain ⟨Y, hY⟩ := exists_solve (linkHess L S hP z) (fun y hy ↦ by
    have h1 : rightDers [((0 : E), y.1), (0, y.1)] P z = 0 := hy y
    have h2 := hlow y.1 y.2
    rw [h1] at h2
    have h3 : fieldRoot y.1 ^ 2 ≤ 0 := by
      by_contra h4
      exact absurd (mul_pos hlam (not_le.mp h4)) (not_lt.mpr h2)
    exact Subtype.ext (fieldRoot_eq_zero
      (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))))) l
  have hY' : ∀ x : freeDirs L S, rightDers [((0 : E), x.1), (0, Y.1)] P z = l x := hY
  refine ⟨Y, hY', ?_⟩
  have h1 := hlow Y.1 Y.2
  rw [hY' Y] at h1
  have h2 := h1.trans ((le_abs_self _).trans (hl Y))
  rcases (fieldRoot_nonneg Y.1).eq_or_lt with h3 | h3
  · rw [← h3, mul_zero]
    exact hΛ
  · refine le_of_mul_le_mul_right ?_ h3
    calc lam * fieldRoot Y.1 * fieldRoot Y.1 = lam * fieldRoot Y.1 ^ 2 := by ring
      _ ≤ Λ * fieldRoot Y.1 := h2

/-! ## Section 2. Functions near the point, their moves, their centres and their currents -/

variable [DecidableEq J]

/-- **(2) `NearSmooth`.** A smooth function with a first derivative at most `Λ` and a second
    derivative at most `K` along the links off `S` near `U₀`; the function and its first derivative
    are at most `M` everywhere. -/
structure NearSmooth (S : Finset J) (F : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (b Λ K M : ℝ) : Prop where
  /-- the function is smooth -/
  smooth : ContDiff ℝ ∞ F
  /-- the first derivative near the point -/
  one : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S,
      |rightDer ((0 : E), x) F (v, unitOn S (matrixHom L) V)| ≤ Λ * fieldRoot x
  /-- the second derivative near the point -/
  two : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S, ∀ y ∈ freeDirs L S,
      |rightDers [((0 : E), x), (0, y)] F (v, unitOn S (matrixHom L) V)| ≤
        K * (fieldRoot x * fieldRoot y)
  /-- the size everywhere -/
  crude : ∀ V : J → carrierRange L, |F (v, unitOn S (matrixHom L) V)| ≤ M
  /-- the first derivative everywhere -/
  crude_one : ∀ V : J → carrierRange L, ∀ y ∈ freeDirs L S,
    |rightDer ((0 : E), y) F (v, unitOn S (matrixHom L) V)| ≤ M * fieldRoot y

/-- **(2) `NearThird`.** A potential with a third derivative at most `K` along the links off `S`
    near `U₀`, and a first derivative at most `M` everywhere. -/
structure NearThird (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (b K M : ℝ) : Prop where
  /-- the third derivative near the point -/
  three : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S, ∀ y ∈ freeDirs L S,
      |rightDers [((0 : E), x), (0, x), (0, y)] P (v, unitOn S (matrixHom L) V)| ≤
        K * (fieldRoot x ^ 2 * fieldRoot y)
  /-- the first derivative everywhere -/
  crude_one : ∀ V : J → carrierRange L, ∀ y ∈ freeDirs L S,
    |rightDer ((0 : E), y) P (v, unitOn S (matrixHom L) V)| ≤ M * fieldRoot y

/-- **(2) `IsMove`.** THE MOVE OF A FUNCTION AT THE POINT: the direction `Y` of the links off `S`
    along which the force of the potential has the derivatives of `F`. -/
def IsMove (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (F : E × (J → 𝓜) → ℝ) (Y : J → 𝓜) : Prop :=
  Y ∈ freeDirs L S ∧ ∀ x ∈ freeDirs L S,
    rightDers [((0 : E), x), (0, Y)] P (v, unitOn S (matrixHom L) U₀) =
      rightDer ((0 : E), x) F (v, unitOn S (matrixHom L) U₀)

/-- **(2) `flowCentre`.** The centre of a function at the point: its value there less the
    derivative of the potential along its move. -/
def flowCentre (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (F : E × (J → 𝓜) → ℝ) (Y : J → 𝓜) : ℝ :=
  F (v, unitOn S (matrixHom L) U₀) -
    rightDer ((0 : E), Y) P (v, unitOn S (matrixHom L) U₀)

/-- **(2) `flowNum`.** THE NUMBERS OF THE FLOW: the derivative of the function `F j` along the move
    of `F i` at the point. -/
def flowNum {I : Type} (S : Finset J) (v : E) (U₀ : J → carrierRange L)
    (F : I → E × (J → 𝓜) → ℝ) (Y : I → J → 𝓜) (i j : I) : ℝ :=
  rightDer ((0 : E), Y i) (F j) (v, unitOn S (matrixHom L) U₀)

variable {L} {S : Finset J} {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} {v : E}
  {U₀ : J → carrierRange L}
  {b Λ K M K₃ a gs : ℝ}

/-- The function less its centre has at the point the value of the force along its move. -/
theorem sub_flowCentre_value (F : E × (J → 𝓜) → ℝ) (Y : J → 𝓜) :
    F (v, unitOn S (matrixHom L) U₀) + -flowCentre L S P v U₀ F Y =
      rightDer ((0 : E), Y) P (v, unitOn S (matrixHom L) U₀) := by
  unfold flowCentre
  ring

/-- **(2) `exists_functionMove`.** Every function with a first derivative at most `Λ` at the point
    has a move, at most `Λ` over the lower bound of the second derivative of the potential. -/
theorem exists_functionMove (hP : ContDiff ℝ ∞ P) {lam Lam h : ℝ} (hlam : 0 < lam) (hb : 0 ≤ b)
    (hΛ : 0 ≤ Λ) (Hmin : NearMinimum L S (fun U ↦ P (v, U)) U₀ b gs lam Lam h)
    {F : E × (J → 𝓜) → ℝ} (hF : NearSmooth L S F v U₀ b Λ K M) :
    ∃ Y : J → 𝓜, IsMove L S P v U₀ F Y ∧ lam * fieldRoot Y ≤ Λ := by
  have h0 : ∀ j ∉ S, frobNorm ((U₀ j).1.1 - (U₀ j).1.1) ≤ 2 * b := fun j _ ↦ by
    rw [sub_self, frobNorm_zero]
    positivity
  obtain ⟨Y, hY1, hY2⟩ := exists_move_of_lower L S hP (v, unitOn S (matrixHom L) U₀) hlam hΛ
    (fun x hx ↦ by
      have k := Hmin.lower U₀ h0 x hx
      rwa [rightDers_slice hP] at k)
    { toFun := fun x ↦ rightDer ((0 : E), x.1) F (v, unitOn S (matrixHom L) U₀)
      map_add' := fun x x' ↦ by
        have e : ((0 : E), (x + x').1) = ((0 : E), x.1) + ((0 : E), x'.1) :=
          Prod.ext (add_zero _).symm rfl
        rw [e]
        exact rightDer_add_dir _ _ _ _
      map_smul' := fun c x ↦ by
        have e : ((0 : E), (c • x).1) = c • ((0 : E), x.1) :=
          Prod.ext (smul_zero _).symm rfl
        rw [e]
        exact rightDer_smul_dir _ _ _ _ }
    (fun x ↦ hF.one U₀ h0 x.1 x.2)
  exact ⟨Y.1, ⟨Y.2, fun x hx ↦ hY1 ⟨x, hx⟩⟩, hY2⟩

variable {I : Type} {F : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}

/-- **(2) `pointMotion_of_moves`.** THE EQUATION OF MOTION AT THE POINT FROM DERIVATIVES ALONE: the
    functions less their centres are currents, their moves are the moves, and the numbers of the
    flow are the derivatives of the functions along the moves. -/
theorem pointMotion_of_moves (hP : ContDiff ℝ ∞ P)
    (hF : ∀ i, NearSmooth L S (F i) v U₀ b Λ K M) (hT : NearThird L S P v U₀ b K₃ M)
    (hY : ∀ i, IsMove L S P v U₀ (F i) (Y i)) (ha : ∀ i, fieldRoot (Y i) ≤ a) (hgs : 0 ≤ gs)
    (hslope : ∀ x ∈ freeDirs L S,
      |rightDer ((0 : E), x) P (v, unitOn S (matrixHom L) U₀)| ≤ gs * fieldRoot x)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hK₃ : 0 ≤ K₃) {M' : ℝ} (hM' : 2 * M + gs * a + M * a ≤ M')
    (ha0 : 0 ≤ a) :
    PointMotion L S P v U₀ b (fun i z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i)) Y
      (flowNum L S v U₀ F Y) (gs * a) Λ 0 0 (K₃ * a + K) 0 (K * a) M' := by
  have hsm : ∀ i, ContDiff ℝ ∞ fun z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i) := fun i ↦
    (hF i).smooth.add contDiff_const
  have hval : ∀ i, |rightDer ((0 : E), Y i) P (v, unitOn S (matrixHom L) U₀)| ≤ gs * a :=
    fun i ↦ (hslope _ (hY i).1).trans (mul_le_mul_of_nonneg_left (ha i) hgs)
  have hga : 0 ≤ gs * a := mul_nonneg hgs ha0
  have hMa : 0 ≤ M * a := mul_nonneg hM ha0
  have hder : ∀ i x, rightDer ((0 : E), x) (fun z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i)) =
      rightDer ((0 : E), x) (F i) := fun i x ↦ rightDer_add_number (hF i).smooth _ _
  have hcr : ∀ i (V : J → carrierRange L),
      |F i (v, unitOn S (matrixHom L) V) + -flowCentre L S P v U₀ (F i) (Y i)| ≤
        2 * M + gs * a := fun i V ↦ by
    have k1 := (hF i).crude V
    have k2 := (hF i).crude U₀
    have k3 := hval i
    unfold flowCentre
    rw [abs_le] at k1 k2 k3 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  refine ⟨hsm, fun i ↦ (hY i).1, fun i ↦ ?_, fun i ↦ ⟨fun V hV x hx ↦ ?_, fun V ↦ ?_⟩,
    fun i ↦ ?_, fun i ↦ ⟨fun x hx ↦ ?_, fun V hV x hx ↦ ?_, fun V ↦ ?_⟩, fun i j ↦ ?_,
    fun i j ↦ ⟨fun V hV x hx ↦ ?_, fun V ↦ ?_⟩⟩
  · exact (congrArg abs (sub_flowCentre_value (F i) (Y i))).le.trans (hval i)
  · rw [hder i x]
    exact (hF i).one V hV x hx
  · exact (hcr i V).trans (by linarith)
  · rw [sub_flowCentre_value, sub_self, abs_zero]
  · rw [rightDer_sub_eq (contDiff_rightDer hP _) (hsm i), hder i x]
    have k := (hY i).2 x hx
    change |rightDers [((0 : E), x), (0, Y i)] P (v, unitOn S (matrixHom L) U₀) -
      rightDer ((0 : E), x) (F i) (v, unitOn S (matrixHom L) U₀)| ≤ _
    rw [k, sub_self, abs_zero, zero_mul]
  · have e : rightDers [((0 : E), x), (0, x)]
        (fun z ↦ rightDer ((0 : E), Y i) P z - (F i z + -flowCentre L S P v U₀ (F i) (Y i))) =
        fun z ↦ rightDers [((0 : E), x), (0, x), (0, Y i)] P z -
          rightDers [((0 : E), x), (0, x)] (F i) z := by
      rw [rightDers_sub_fun (contDiff_rightDer hP _) (hsm i)]
      funext z
      change _ - rightDer ((0 : E), x)
        (rightDer ((0 : E), x) fun z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i)) z = _
      rw [hder i x]
      rfl
    rw [e]
    have k1 := hT.three V hV x hx (Y i) (hY i).1
    have k2 := (hF i).two V hV x hx x hx
    have k3 : K₃ * (fieldRoot x ^ 2 * fieldRoot (Y i)) ≤ K₃ * (fieldRoot x ^ 2 * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)) hK₃
    refine (abs_sub _ _).trans ((add_le_add (k1.trans k3) k2).trans (le_of_eq ?_))
    ring
  · have k1 := hT.crude_one V (Y i) (hY i).1
    have k2 := mul_le_mul_of_nonneg_left (ha i) hM
    exact (abs_sub _ _).trans ((add_le_add (k1.trans k2) (hcr i V)).trans (by linarith))
  · rw [hder j (Y i)]
    unfold flowNum
    rw [sub_self, abs_zero]
  · rw [hder j (Y i)]
    have k1 := (hF j).two V hV x hx (Y i) (hY i).1
    have k2 : K * (fieldRoot x * fieldRoot (Y i)) ≤ K * (fieldRoot x * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha i) (fieldRoot_nonneg x)) hK
    refine k1.trans (k2.trans (le_of_eq ?_))
    ring
  · rw [hder j (Y i)]
    have k1 := (hF j).crude_one V (Y i) (hY i).1
    have k2 := mul_le_mul_of_nonneg_left (ha i) hM
    exact k1.trans (k2.trans (by linarith))

/-! ## Section 3. Functions that are linear plus quadratic in the functions, about their centres -/

/-- The size of a move from the lower bound of the second derivative. -/
theorem fieldRoot_move_le (hP : ContDiff ℝ ∞ P) {lam Lam h : ℝ} (hlam : 0 < lam) (hb : 0 ≤ b)
    (hΛ : 0 ≤ Λ) (Hmin : NearMinimum L S (fun U ↦ P (v, U)) U₀ b gs lam Lam h)
    {F₀ : E × (J → 𝓜) → ℝ} {Y₀ : J → 𝓜} (hF : NearSmooth L S F₀ v U₀ b Λ K M)
    (hY : IsMove L S P v U₀ F₀ Y₀) : fieldRoot Y₀ ≤ Λ / lam := by
  have h0 : ∀ j ∉ S, frobNorm ((U₀ j).1.1 - (U₀ j).1.1) ≤ 2 * b := fun j _ ↦ by
    rw [sub_self, frobNorm_zero]
    positivity
  have k1 := Hmin.lower U₀ h0 Y₀ hY.1
  rw [rightDers_slice hP, hY.2 Y₀ hY.1] at k1
  have k2 := k1.trans ((le_abs_self _).trans (hF.one U₀ h0 Y₀ hY.1))
  rcases (fieldRoot_nonneg Y₀).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · rw [le_div_iff₀ hlam]
    refine le_of_mul_le_mul_right ?_ h3
    calc fieldRoot Y₀ * lam * fieldRoot Y₀ = lam * fieldRoot Y₀ ^ 2 := by ring
      _ ≤ Λ * fieldRoot Y₀ := k2

/-- A number added to a function with a small slope. -/
theorem nearSlope_add_number {T : E × (J → 𝓜) → ℝ} {ρ c M' : ℝ} (hT : ContDiff ℝ ∞ T)
    (h : NearSlope L S T v U₀ b ρ K M) (hM' : M + |c| ≤ M') :
    NearSlope L S (fun z ↦ T z + c) v U₀ b ρ K M' := by
  have e1 : ∀ x : J → 𝓜, rightDer ((0 : E), x) (fun z ↦ T z + c) = rightDer ((0 : E), x) T :=
    fun x ↦ rightDer_add_number hT c _
  refine ⟨fun x hx ↦ ?_, fun V hV x hx ↦ ?_, fun V ↦ ?_⟩
  · rw [e1 x]
    exact h.slope x hx
  · change |rightDer ((0 : E), x) (rightDer ((0 : E), x) fun z ↦ T z + c)
      (v, unitOn S (matrixHom L) V)| ≤ _
    rw [e1 x]
    exact h.near V hV x hx
  · exact (abs_add_le _ c).trans ((add_le_add (h.crude V) le_rfl).trans hM')

theorem nearSlope_mono {T : E × (J → 𝓜) → ℝ} {ρ ρ' K' M' : ℝ}
    (h : NearSlope L S T v U₀ b ρ K M) (hρ : ρ ≤ ρ') (hK : K ≤ K') (hM : M ≤ M') :
    NearSlope L S T v U₀ b ρ' K' M' :=
  ⟨fun x hx ↦ (h.slope x hx).trans (mul_le_mul_of_nonneg_right hρ (fieldRoot_nonneg x)),
    fun V hV x hx ↦ (h.near V hV x hx).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)),
    fun V ↦ (h.crude V).trans hM⟩

theorem nearFlat_mono {T : E × (J → 𝓜) → ℝ} {K' M' : ℝ} (h : NearFlat L S T v U₀ b K M)
    (hK : K ≤ K') (hM : M ≤ M') : NearFlat L S T v U₀ b K' M' :=
  ⟨fun V hV x hx ↦ (h.near V hV x hx).trans
      (mul_le_mul_of_nonneg_right hK (fieldRoot_nonneg x)),
    fun V ↦ (h.crude V).trans hM⟩

theorem nearMinimum_mono {Q : (J → 𝓜) → ℝ} {gs' lam lam' Lam Lam' h : ℝ}
    (H : NearMinimum L S Q U₀ b gs lam Lam h) (hg : gs ≤ gs') (hl : lam' ≤ lam)
    (hL : Lam ≤ Lam') : NearMinimum L S Q U₀ b gs' lam' Lam' h :=
  ⟨fun x hx ↦ (H.slope x hx).trans (mul_le_mul_of_nonneg_right hg (fieldRoot_nonneg x)),
    fun V hV x hx ↦ (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (H.lower V hV x hx),
    fun V hV x hx ↦ (H.upper V hV x hx).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),
    H.far⟩

theorem pointMotion_mono {f : I → E × (J → 𝓜) → ℝ} {g : I → I → ℝ}
    {t₀ r₀ ρ r₁ K₁ t₀' Λ' r₀' ρ' K' r₁' K₁' M' : ℝ}
    (H : PointMotion L S P v U₀ b f Y g t₀ Λ r₀ ρ K r₁ K₁ M) (h1 : t₀ ≤ t₀') (h2 : Λ ≤ Λ')
    (h3 : r₀ ≤ r₀') (h4 : ρ ≤ ρ') (h5 : K ≤ K') (h6 : r₁ ≤ r₁') (h7 : K₁ ≤ K₁')
    (h8 : M ≤ M') : PointMotion L S P v U₀ b f Y g t₀' Λ' r₀' ρ' K' r₁' K₁' M' :=
  ⟨H.smooth, H.free, fun i ↦ (H.value i).trans h1, fun i ↦ nearFlat_mono (H.flat i) h2 h8,
    fun i ↦ (H.force_value i).trans h3, fun i ↦ nearSlope_mono (H.force i) h4 h5 h8,
    fun i j ↦ (H.flow_value i j).trans h6, fun i j ↦ nearFlat_mono (H.flow i j) h7 h8⟩

/-- **(3) `quadAt_shift`.** A function linear plus quadratic in the functions `F i` is linear plus
    quadratic in the functions less numbers `c i`: the weight of the linear part gains
    `2 α i c i`, the trace of the background. -/
theorem quadAt_shift {u : Finset I} {β α c : I → ℝ} {s σ τ M' : ℝ} {G : E × (J → 𝓜) → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (h : QuadAt S v U₀ F u β α s σ τ M G)
    (hM' : M + |∑ i ∈ u, (β i * c i + α i * c i ^ 2)| ≤ M') :
    QuadAt S v U₀ (fun i z ↦ F i z + -c i) u (fun i ↦ β i + 2 * α i * c i) α s σ τ M' G := by
  refine ⟨h.smooth, ?_⟩
  have e : (fun z ↦ G z - ∑ i ∈ u, (β i + 2 * α i * c i) * (F i z + -c i) -
      ∑ i ∈ u, α i * (F i z + -c i) ^ 2) =
      fun z ↦ (G z - ∑ i ∈ u, β i * F i z - ∑ i ∈ u, α i * F i z ^ 2) +
        ∑ i ∈ u, (β i * c i + α i * c i ^ 2) := by
    funext z
    have k : ∑ i ∈ u, (β i + 2 * α i * c i) * (F i z + -c i) +
        ∑ i ∈ u, α i * (F i z + -c i) ^ 2 + ∑ i ∈ u, (β i * c i + α i * c i ^ 2) =
          ∑ i ∈ u, β i * F i z + ∑ i ∈ u, α i * F i z ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  change NearSlope L S (fun z ↦ G z - ∑ i ∈ u, (β i + 2 * α i * c i) * (F i z + -c i) -
      ∑ i ∈ u, α i * (F i z + -c i) ^ 2) v U₀ s σ τ M'
  rw [e]
  exact nearSlope_add_number ((h.smooth.sub (ContDiff.sum fun i _ ↦ contDiff_const.mul
    (hF i))).sub (ContDiff.sum fun i _ ↦ contDiff_const.mul ((hF i).pow 2))) h.rest hM'

/-- The number that the shift leaves, from the background, the weights and the size of the
    numbers. -/
theorem abs_shift_number_le {u : Finset I} {β α c : I → ℝ} {δ B₀ m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ i, |c i| ≤ m) (hδ : ∑ i ∈ u, |β i + 2 * α i * c i| ≤ δ)
    (hB : ∑ i ∈ u, |α i| ≤ B₀) :
    |∑ i ∈ u, (β i * c i + α i * c i ^ 2)| ≤ δ * m + B₀ * m ^ 2 := by
  have h1 : ∀ i ∈ u, |β i * c i + α i * c i ^ 2| ≤
      |β i + 2 * α i * c i| * m + |α i| * m ^ 2 := fun i _ ↦ by
    have e : β i * c i + α i * c i ^ 2 = (β i + 2 * α i * c i) * c i - α i * c i ^ 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hδ hm)
    (mul_le_mul_of_nonneg_right hB (sq_nonneg m))

/-! ## Section 4. The numbers at a sharpness -/

variable (L) in
/-- **(4) `SharpPotential`.** A POTENTIAL NEAR A MINIMUM AT THE SHARPNESS `k`, its numbers at most
    `A` in units of the sharpness: at most `A` links off `S`; the radius `b` with `1 / b ≤ A`; at
    `U₀` a point near a minimum with the slope at most `A √k`, the second derivative between
    `k / A` and `A k`, the potential larger by a multiple of a power of `A` at the configurations
    farther than `b`; the third derivative near the point at most `A k`; the first derivative at
    most `k ^ p` everywhere. -/
structure SharpPotential (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E)
    (U₀ : J → carrierRange L) (b A k : ℝ) (p : ℕ) : Prop where
  /-- the potential is smooth -/
  pot : ContDiff ℝ ∞ P
  /-- the number of the links off `S` -/
  links : (Sᶜ.card : ℝ) ≤ A
  /-- the radius is positive -/
  radius_pos : 0 < b
  /-- the radius is at most one -/
  radius_one : b ≤ 1
  /-- the exponential reaches the ball of the radius -/
  radius_exp : b < expSurjDelta L
  /-- the radius is at least `1 / A` -/
  radius_inv : 1 / b ≤ A
  /-- the point -/
  minimum : ∃ h : ℝ, (14 + 8 * ((2 * p + 1 : ℕ) : ℝ)) * (2 * A ^ 3) ^ 3 ≤ h ∧
    NearMinimum L S (fun U ↦ P (v, U)) U₀ b (A * Real.sqrt k) (1 / A * k) (A * k) h
  /-- the third derivative -/
  third : NearThird L S P v U₀ b (A * k) (k ^ p)

/-- **(4) `CentredQuad`.** A function linear plus quadratic in the functions `F i` near the point:
    the weights of its linear part, with the trace `2 α i (flowCentre i)` of the background, have
    the sum at most `δ`, those of its quadratic part the sum at most `B₀`. -/
structure CentredQuad (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (F : I → E × (J → 𝓜) → ℝ) (Y : I → J → 𝓜) (u : Finset I) (β α : I → ℝ)
    (A k δ B₀ : ℝ) (p : ℕ) (G : E × (J → 𝓜) → ℝ) : Prop where
  /-- the function near the point -/
  quad : QuadAt S v U₀ F u β α (sharpRadius (2 * p + 1) (2 * A ^ 3) k) A (A * Real.sqrt k)
    (k ^ p) G
  /-- the background -/
  back : ∑ i ∈ u, |β i + 2 * α i * flowCentre L S P v U₀ (F i) (Y i)| ≤ δ
  /-- the weights of the quadratic part -/
  weight : ∑ i ∈ u, |α i| ≤ B₀

/-- The powers of the sharpness against the powers of the bound. -/
theorem sharp_powers {A k : ℝ} (hA : 1 ≤ A) (hk : 1 ≤ k) (hAk : 30 * A ^ 7 ≤ Real.sqrt k)
    (p : ℕ) :
    A * Real.sqrt k * (A ^ 2 / Real.sqrt k) = A ^ 3 ∧
      A * k * (A ^ 2 / Real.sqrt k) = A ^ 3 * Real.sqrt k ∧
      2 * k ^ p + A ^ 3 + k ^ p * (A ^ 2 / Real.sqrt k) ≤ k ^ (2 * p + 1) ∧
      k ^ p + (A * (k ^ p + A ^ 3) + A * (k ^ p + A ^ 3) ^ 2) ≤ k ^ (2 * p + 1) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt k := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr hk
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrr : r * r = k := by
    rw [hr]
    exact Real.mul_self_sqrt hk0.le
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have a3 : A ^ 3 ≤ A ^ 7 := pow_le_pow_right₀ hA (by norm_num)
  have a2 : A ^ 2 ≤ A ^ 7 := pow_le_pow_right₀ hA (by norm_num)
  have b7 : 1 ≤ A ^ 7 := one_le_pow₀ hA
  have hrk : r ≤ k := by
    rw [← hrr]
    exact le_mul_of_one_le_left hr0.le hr1
  rw [← hr] at hAk ⊢
  have h2 : A ^ 2 / r ≤ 1 := by
    rw [div_le_one hr0]
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = k ^ p := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_pow₀ hk
  have hX0 : 0 ≤ X := by linarith
  have eX : k ^ (2 * p + 1) = X ^ 2 * k := by
    rw [hX, pow_succ, mul_comm 2 p, pow_mul]
  have hXX : X ≤ X ^ 2 := le_self_pow₀ hX1 (by norm_num)
  have hk30 : 30 * A ^ 7 ≤ k := hAk.trans hrk
  rw [← hX, eX]
  have hr' : r / r = 1 := div_self hr0.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * r * (A ^ 2 / r) = A ^ 3 * (r / r) := by ring
      _ = A ^ 3 := by rw [hr', mul_one]
  · calc A * k * (A ^ 2 / r) = A ^ 3 * r * (r / r) := by
          rw [← hrr]
          ring
      _ = A ^ 3 * r := by rw [hr', mul_one]
  · have m1 : X * (A ^ 2 / r) ≤ X * 1 := mul_le_mul_of_nonneg_left h2 hX0
    have m2 : 30 * X ^ 2 ≤ X ^ 2 * k := by
      have h := mul_le_mul_of_nonneg_left (by linarith : (30 : ℝ) ≤ k) (sq_nonneg X)
      linarith
    have m3 : k ≤ X ^ 2 * k := le_mul_of_one_le_left hk0.le (one_le_pow₀ hX1)
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, m = X + A ^ 3 := ⟨_, rfl⟩
    have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
    have hm1 : 1 ≤ m := by linarith
    have hm2 : m ≤ 2 * A ^ 3 * X := by
      have h3 : X ≤ A ^ 3 * X := le_mul_of_one_le_left hX0 hA3
      have h4 : A ^ 3 ≤ A ^ 3 * X := le_mul_of_one_le_right (by positivity) hX1
      rw [hm]
      linarith
    have hm3 : m ≤ m ^ 2 := le_self_pow₀ hm1 (by norm_num)
    have hm4 : m ^ 2 ≤ (2 * A ^ 3 * X) ^ 2 := pow_le_pow_left₀ (by linarith) hm2 2
    have hm5 : A * m ^ 2 ≤ 4 * (A ^ 7 * X ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hm4 hA0.le).trans (le_of_eq ?_)
      ring
    have hm6 : A * m ≤ A * m ^ 2 := mul_le_mul_of_nonneg_left hm3 hA0.le
    have hm7 : X ^ 2 ≤ A ^ 7 * X ^ 2 := le_mul_of_one_le_left (sq_nonneg X) b7
    have hm8 : 30 * (A ^ 7 * X ^ 2) ≤ X ^ 2 * k := by
      have h := mul_le_mul_of_nonneg_left hk30 (sq_nonneg X)
      linarith
    have hm9 : 0 ≤ A ^ 7 * X ^ 2 := by positivity
    rw [← hm]
    linarith

/-- **(4) `sharpPoint_of_moves`.** The numbers of the point of the module below from derivatives
    alone. -/
theorem sharpPoint_of_moves {A k : ℝ} {p : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hAk : 30 * A ^ 7 ≤ Real.sqrt k) (HP : SharpPotential L S P v U₀ b A k p)
    (hF : ∀ i, NearSmooth L S (F i) v U₀ b (A * Real.sqrt k) (A * Real.sqrt k) (k ^ p))
    (hY : ∀ i, IsMove L S P v U₀ (F i) (Y i)) :
    (∀ i, |flowCentre L S P v U₀ (F i) (Y i)| ≤ k ^ p + A ^ 3) ∧
      SharpPoint L S P v U₀ (fun i z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i)) Y
        (flowNum L S v U₀ F Y) (2 * A ^ 3) k (2 * p + 1) := by
  obtain ⟨h, hh, Hmin⟩ := HP.minimum
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  obtain ⟨e1, e2, e3, -⟩ := sharp_powers hA hk hAk p
  have hAr : 0 ≤ A * Real.sqrt k := by positivity
  have ha : ∀ i, fieldRoot (Y i) ≤ A ^ 2 / Real.sqrt k := fun i ↦ by
    refine (fieldRoot_move_le HP.pot (by positivity) HP.radius_pos.le hAr Hmin (hF i)
      (hY i)).trans (le_of_eq ?_)
    have hs : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
    have hs' : Real.sqrt k ≠ 0 := hr.ne'
    rw [div_eq_div_iff (by positivity) hs']
    have hA' : A * (1 / A) = 1 := mul_one_div_cancel hA0.ne'
    calc A * Real.sqrt k * Real.sqrt k = A * (Real.sqrt k * Real.sqrt k) := by ring
      _ = A * k * (A * (1 / A)) := by rw [hs, hA', mul_one]
      _ = A ^ 2 * (1 / A * k) := by ring
  have hslope : ∀ x ∈ freeDirs L S,
      |rightDer ((0 : E), x) P (v, unitOn S (matrixHom L) U₀)| ≤
        A * Real.sqrt k * fieldRoot x := fun x hx ↦ by
    have k1 := Hmin.slope x hx
    rwa [rightDer_slice HP.pot] at k1
  have hX : 0 ≤ k ^ p := pow_nonneg hk0.le p
  have hAA : A ≤ 2 * A ^ 3 := by
    have h1 : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
    have h2 : 0 ≤ A ^ 3 := by positivity
    linarith
  have hA3 : 0 < 2 * A ^ 3 := by positivity
  refine ⟨fun i ↦ ?_, HP.pot, HP.links.trans hAA, b, h, HP.radius_pos, HP.radius_one,
    HP.radius_exp, HP.radius_inv.trans hAA, hh,
    nearMinimum_mono Hmin (mul_le_mul_of_nonneg_right hAA hr.le) ?_
      (mul_le_mul_of_nonneg_right hAA hk0.le), ?_⟩
  · have k1 := (hF i).crude U₀
    have k2 := (hslope _ (hY i).1).trans (mul_le_mul_of_nonneg_left (ha i) hAr)
    rw [e1] at k2
    exact (abs_sub _ _).trans (add_le_add k1 k2)
  · refine mul_le_mul_of_nonneg_right ?_ hk0.le
    exact one_div_le_one_div_of_le hA0 hAA
  · have Hm := pointMotion_of_moves HP.pot hF HP.third hY ha hAr hslope hAr hX
      (mul_nonneg hA0.le hk0.le) (M' := k ^ (2 * p + 1)) (by rw [e1]; exact e3)
      (by positivity)
    have h3 : A * Real.sqrt k ≤ A ^ 3 * Real.sqrt k :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by norm_num)) hr.le
    refine pointMotion_mono Hm ?_ (mul_le_mul_of_nonneg_right hAA hr.le) (by positivity)
      (by positivity) ?_ (by positivity) ?_ le_rfl
    · rw [e1]
      linarith
    · rw [e2]
      linarith
    · rw [e1]
      linarith

/-! ## Section 5. The law of the pair and of the four from derivatives alone -/

/-- A function linear plus quadratic in the functions, read in the currents. -/
theorem sharpQuad_of_centredQuad {A k δ B₀ : ℝ} {p : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hAk : 30 * A ^ 7 ≤ Real.sqrt k) (hδ : δ ≤ A) (hB : B₀ ≤ A)
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hc : ∀ i, |flowCentre L S P v U₀ (F i) (Y i)| ≤ k ^ p + A ^ 3) {u : Finset I} {β α : I → ℝ}
    {G : E × (J → 𝓜) → ℝ} (HG : CentredQuad S P v U₀ F Y u β α A k δ B₀ p G) :
    SharpQuad S v U₀ (fun i z ↦ F i z + -flowCentre L S P v U₀ (F i) (Y i)) u
      (fun i ↦ β i + 2 * α i * flowCentre L S P v U₀ (F i) (Y i)) α (2 * A ^ 3) k δ B₀ (2 * p + 1)
        G := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hAA : A ≤ 2 * A ^ 3 := by
    have h1 : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
    have h2 : 0 ≤ A ^ 3 := by positivity
    linarith
  have hm : 0 ≤ k ^ p + A ^ 3 := by positivity
  have k1 := abs_shift_number_le hm hc HG.back HG.weight
  have k2 : δ * (k ^ p + A ^ 3) + B₀ * (k ^ p + A ^ 3) ^ 2 ≤
      A * (k ^ p + A ^ 3) + A * (k ^ p + A ^ 3) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_right hδ hm) (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  have k3 := (sharp_powers hA hk hAk p).2.2.2
  have Q := quadAt_shift (c := fun i ↦ flowCentre L S P v U₀ (F i) (Y i)) (M' := k ^ (2 * p + 1)) hF
    HG.quad ((add_le_add le_rfl (k1.trans k2)).trans k3)
  exact ⟨⟨Q.smooth, nearSlope_mono Q.rest hAA
    (mul_le_mul_of_nonneg_right hAA (Real.sqrt_nonneg k)) le_rfl⟩, HG.back, HG.weight⟩

variable (L) in
/-- **(5) `exists_sharpness_of_derivatives`.** THE LAW OF THE PAIR AND OF THE FOUR AT A POINT NEAR
    A MINIMUM, FROM DERIVATIVES ALONE. For numbers `C`, `a`, `p`, a bound `G₀` of the numbers of
    the flow, a bound `B₀` of the weights and `η > 0` there is a sharpness from which on, at every
    point near a minimum of a potential whose numbers are at most `C (1 + log k) ^ a` in units of
    the sharpness `k`, for smooth functions `F i` with their moves `Y i` and the numbers `flowNum
    i j`, the derivative of `F j` along `Y i`: for functions linear plus quadratic in the `F i`
    with a background at most `δ`, the covariance of two is twice the weighted sum of the squares
    of these numbers, and the fourth cumulant of four is sixteen times the weighted sum of their
    three cycles, within `backConst G₀ B₀ (δ (1 + δ)³) + η`. -/
theorem exists_sharpness_of_derivatives {C : ℝ} (hC : 1 ≤ C) (hCL : smallBallConst L ≤ C) {a : ℕ}
    (ha : 1 ≤ a) (p : ℕ) {G₀ B₀ η : ℝ} (hG : 0 ≤ G₀) (hGC : G₀ ≤ C) (hB : 0 ≤ B₀)
    (hBC : B₀ ≤ C) (hη : 0 < η) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E]
      [NormedAlgebra ℝ E] {I : Type} {S : Finset J} {P : E × (J → 𝓜) → ℝ} {v : E}
      {U₀ : J → carrierRange L} {F : I → E × (J → 𝓜) → ℝ} {Y : I → J → 𝓜} {b k δ : ℝ},
      k₀ ≤ k → 0 ≤ δ → δ ≤ C * (1 + Real.log k) ^ a →
      SharpPotential L S P v U₀ b (C * (1 + Real.log k) ^ a) k p →
      (∀ i, NearSmooth L S (F i) v U₀ b (C * (1 + Real.log k) ^ a * Real.sqrt k)
        (C * (1 + Real.log k) ^ a * Real.sqrt k) (k ^ p)) →
      (∀ i, IsMove L S P v U₀ (F i) (Y i)) → (∀ i j, |flowNum L S v U₀ F Y i j| ≤ G₀) →
      (∀ {u₁ u₂ : Finset I} {β₁ β₂ α₁ α₂ : I → ℝ} {G₁ G₂ : E × (J → 𝓜) → ℝ},
        CentredQuad S P v U₀ F Y u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        CentredQuad S P v U₀ F Y u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        |paramCov (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
            G₁ G₂ v -
            ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * flowNum L S v U₀ F Y i j ^ 2)| ≤
          backConst G₀ B₀ * (δ * (1 + δ) ^ 3) + η) ∧
      (∀ {u₁ u₂ u₃ u₄ : Finset I} {β₁ β₂ β₃ β₄ α₁ α₂ α₃ α₄ : I → ℝ}
        {G₁ G₂ G₃ G₄ : E × (J → 𝓜) → ℝ},
        CentredQuad S P v U₀ F Y u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        CentredQuad S P v U₀ F Y u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        CentredQuad S P v U₀ F Y u₃ β₃ α₃ (C * (1 + Real.log k) ^ a) k δ B₀ p G₃ →
        CentredQuad S P v U₀ F Y u₄ β₄ α₄ (C * (1 + Real.log k) ^ a) k δ B₀ p G₄ →
        |paramCumFour (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
            P G₁ G₂ G₃ G₄ v -
            ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ l ∈ u₄, α₄ l *
              (16 * threeCycles (flowNum L S v U₀ F Y) i j k l)| ≤
          backConst G₀ B₀ * (δ * (1 + δ) ^ 3) + η) := by
  have hC3 : 1 ≤ 2 * C ^ 3 := by linarith [one_le_pow₀ hC (n := 3)]
  have hCC : C ≤ 2 * C ^ 3 := by
    have h1 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
    linarith
  obtain ⟨k₁, hk₁, h₁⟩ := exists_sharpness_pair_and_four L hC3 (hCL.trans hCC) (a := a * 3)
    (by omega) (2 * p + 1) hG (hGC.trans hCC) hB hη
  obtain ⟨k₂, hk₂, h₂⟩ := exists_sharp_pow (30 * C ^ 7) (a * 7) one_pos
  refine ⟨max k₁ k₂, hk₁.trans (le_max_left _ _), ?_⟩
  intro J _ _ E _ _ I S P v U₀ F Y b k δ hk hδ hδ1 HP hF hY hg
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hkk₂ : k₂ ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := hk₁.trans hkk₁
  have hl := Real.log_nonneg hk1
  have hx1 : 1 ≤ (1 + Real.log k) ^ a := one_le_pow₀ (by linarith)
  obtain ⟨A, hAe⟩ : ∃ A, A = C * (1 + Real.log k) ^ a := ⟨_, rfl⟩
  have eA : 2 * C ^ 3 * (1 + Real.log k) ^ (a * 3) = 2 * A ^ 3 := by
    rw [hAe, mul_pow, ← pow_mul, mul_assoc]
  have hCA : C ≤ A := by
    rw [hAe]
    exact le_mul_of_one_le_right (by linarith) hx1
  have hA : 1 ≤ A := hC.trans hCA
  have hAk : 30 * A ^ 7 ≤ Real.sqrt k := by
    have h := h₂ k hkk₂
    rw [one_mul, mul_assoc] at h
    rw [hAe, mul_pow, ← pow_mul]
    exact h
  rw [← hAe] at HP hF hδ1 ⊢
  obtain ⟨hc, HS⟩ := sharpPoint_of_moves hA hk1 hAk HP hF hY
  have hAA : A ≤ 2 * A ^ 3 := by
    have h1 : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
    linarith
  have hsm : ∀ i, ContDiff ℝ ∞ (F i) := fun i ↦ (hF i).smooth
  have R := h₁ (δ := δ) hkk₁ hδ (by rw [eA]; exact hδ1.trans hAA) (by rw [eA]; exact HS) hg
  rw [eA] at R
  exact ⟨fun H₁ H₂ ↦ R.1
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₁)
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₂),
    fun H₁ H₂ H₃ H₄ ↦ R.2
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₁)
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₂)
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₃)
      (sharpQuad_of_centredQuad hA hk1 hAk hδ1 (hBC.trans hCA) hsm hc H₄)⟩

/-! ## Section 6. The numbers of the flow against those of a model -/

variable (L) in
/-- **(6) `FlowModel`.** A MODEL OF THE NUMBERS OF THE FLOW: a symmetric form `B` on the
    directions of the links off `S`, linear functions `l i` and their solutions `Z i`, `B (Z i) =
    l i`; at the point the second derivative of the potential differs from `B` by at most `θ₂`
    times the norms, the derivative of `F i` from `l i` by at most `θ₁` times the norm; the
    solutions are at most `a₀`. -/
structure FlowModel (S : Finset J) (P : E × (J → 𝓜) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (F : I → E × (J → 𝓜) → ℝ) (B : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ)
    (l : I → freeDirs L S →ₗ[ℝ] ℝ) (Z : I → freeDirs L S) (θ₁ θ₂ a₀ : ℝ) : Prop where
  /-- the form is symmetric -/
  symm : ∀ x y, B x y = B y x
  /-- the solutions -/
  solves : ∀ i x, B (Z i) x = l i x
  /-- the second derivative of the potential against the form -/
  two : ∀ x y : freeDirs L S,
    |rightDers [((0 : E), x.1), (0, y.1)] P (v, unitOn S (matrixHom L) U₀) - B y x| ≤
      θ₂ * (fieldRoot x.1 * fieldRoot y.1)
  /-- the derivatives of the functions against the linear functions -/
  one : ∀ i (x : freeDirs L S),
    |rightDer ((0 : E), x.1) (F i) (v, unitOn S (matrixHom L) U₀) - l i x| ≤
      θ₁ * fieldRoot x.1
  /-- the size of the solutions -/
  size : ∀ i, fieldRoot (Z i).1 ≤ a₀

/-- **(6) `abs_flowNum_sub_model_le`.** THE NUMBERS OF THE FLOW AGAINST THOSE OF THE MODEL: with
    moves at most `a₁`, the number of the pair `(i, j)` is `l j (Z i)` within `θ₁ (a₁ + a₀) + θ₂
    a₀ a₁`. -/
theorem abs_flowNum_sub_model_le {B : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ}
    {l : I → freeDirs L S →ₗ[ℝ] ℝ} {Z : I → freeDirs L S} {θ₁ θ₂ a₀ a₁ : ℝ}
    (HM : FlowModel L S P v U₀ F B l Z θ₁ θ₂ a₀) (hY : ∀ i, IsMove L S P v U₀ (F i) (Y i))
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (ha₀ : 0 ≤ a₀) (ha : ∀ i, fieldRoot (Y i) ≤ a₁) (i j : I) :
    |flowNum L S v U₀ F Y i j - l j (Z i)| ≤ θ₁ * (a₁ + a₀) + θ₂ * (a₀ * a₁) := by
  obtain ⟨Yi, hYi⟩ : ∃ Yi : freeDirs L S, Yi = ⟨Y i, (hY i).1⟩ := ⟨_, rfl⟩
  have e0 : Yi.1 = Y i := by rw [hYi]
  have k1 := HM.one j Yi
  have k2 := HM.two (Z j) Yi
  have k3 := HM.one i (Z j)
  have e1 := (hY i).2 (Z j).1 (Z j).2
  have e2 : l j Yi = B Yi (Z j) := by rw [← HM.solves j Yi, HM.symm]
  have e3 : l i (Z j) = l j (Z i) := by
    rw [← HM.solves i (Z j), HM.symm, HM.solves j (Z i)]
  rw [e0] at k1 k2
  rw [e1, ← e2] at k2
  rw [e3] at k3
  have m1 : θ₁ * fieldRoot (Y i) ≤ θ₁ * a₁ := mul_le_mul_of_nonneg_left (ha i) hθ₁
  have m2 : θ₂ * (fieldRoot (Z j).1 * fieldRoot (Y i)) ≤ θ₂ * (a₀ * a₁) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (HM.size j) (ha i) (fieldRoot_nonneg _) ha₀) hθ₂
  have m3 : θ₁ * fieldRoot (Z j).1 ≤ θ₁ * a₀ := mul_le_mul_of_nonneg_left (HM.size j) hθ₁
  unfold flowNum
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end Point

/-! ## Section 7. The main terms when the numbers change -/

section Terms

variable {I : Type*} {g g' : I → I → ℝ} {G₀ θ : ℝ}

theorem abs_square_sub_le (hg : ∀ i j, |g i j| ≤ G₀) (hg' : ∀ i j, |g' i j| ≤ G₀)
    (h : ∀ i j, |g i j - g' i j| ≤ θ) (i j : I) :
    |2 * g i j ^ 2 - 2 * g' i j ^ 2| ≤ 4 * G₀ * θ := by
  have hG : 0 ≤ G₀ := (abs_nonneg _).trans (hg i j)
  have e : 2 * g i j ^ 2 - 2 * g' i j ^ 2 = 2 * ((g i j - g' i j) * (g i j + g' i j)) := by ring
  rw [e, abs_mul, abs_two, abs_mul]
  have h1 := (abs_add_le (g i j) (g' i j)).trans (add_le_add (hg i j) (hg' i j))
  have h2 := mul_le_mul (h i j) h1 (abs_nonneg _) ((abs_nonneg _).trans (h i j))
  linarith

theorem abs_four_sub_le {a b c d a' b' c' d' : ℝ} (ha : |a| ≤ G₀) (hb : |b| ≤ G₀)
    (hc : |c| ≤ G₀) (hb' : |b'| ≤ G₀) (hc' : |c'| ≤ G₀) (hd' : |d'| ≤ G₀)
    (h1 : |a - a'| ≤ θ) (h2 : |b - b'| ≤ θ) (h3 : |c - c'| ≤ θ) (h4 : |d - d'| ≤ θ) :
    |a * b * c * d - a' * b' * c' * d'| ≤ 4 * G₀ ^ 3 * θ := by
  have hG : 0 ≤ G₀ := (abs_nonneg _).trans ha
  have hθ : 0 ≤ θ := (abs_nonneg _).trans h1
  have three : ∀ {x y z w X Y Z W : ℝ}, |x| ≤ X → |y| ≤ Y → |z| ≤ Z → |w| ≤ W →
      |x * y * z * w| ≤ X * Y * Z * W := fun {x y z w X Y Z W} hx hy hz hw ↦ by
    have hX := (abs_nonneg _).trans hx
    have hY := (abs_nonneg _).trans hy
    have hZ := (abs_nonneg _).trans hz
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hX) hz (abs_nonneg _)
      (mul_nonneg hX hY)) hw (abs_nonneg _) (mul_nonneg (mul_nonneg hX hY) hZ)
  have e : a * b * c * d - a' * b' * c' * d' = (a - a') * b' * c' * d' + a * (b - b') * c' * d' +
      a * b * (c - c') * d' + a * b * c * (d - d') := by ring
  rw [e]
  have t1 := three h1 hb' hc' hd'
  have t2 := three ha h2 hc' hd'
  have t3 := three ha hb h3 hd'
  have t4 := three ha hb hc h4
  have s1 := abs_add_le ((a - a') * b' * c' * d' + a * (b - b') * c' * d' +
    a * b * (c - c') * d') (a * b * c * (d - d'))
  have s2 := abs_add_le ((a - a') * b' * c' * d' + a * (b - b') * c' * d')
    (a * b * (c - c') * d')
  have s3 := abs_add_le ((a - a') * b' * c' * d') (a * (b - b') * c' * d')
  have r : θ * G₀ * G₀ * G₀ + G₀ * θ * G₀ * G₀ + G₀ * G₀ * θ * G₀ + G₀ * G₀ * G₀ * θ =
      4 * G₀ ^ 3 * θ := by ring
  linarith

/-- The three cycles when the numbers change by at most `θ`. -/
theorem abs_threeCycles_sub_le (hg : ∀ i j, |g i j| ≤ G₀) (hg' : ∀ i j, |g' i j| ≤ G₀)
    (h : ∀ i j, |g i j - g' i j| ≤ θ) (i j k l : I) :
    |16 * threeCycles g i j k l - 16 * threeCycles g' i j k l| ≤ 192 * G₀ ^ 3 * θ := by
  have t1 := abs_four_sub_le (hg i j) (hg j k) (hg k l) (hg' j k) (hg' k l) (hg' i l)
    (h i j) (h j k) (h k l) (h i l)
  have t2 := abs_four_sub_le (hg i j) (hg j l) (hg k l) (hg' j l) (hg' k l) (hg' i k)
    (h i j) (h j l) (h k l) (h i k)
  have t3 := abs_four_sub_le (hg i k) (hg j k) (hg j l) (hg' j k) (hg' j l) (hg' i l)
    (h i k) (h j k) (h j l) (h i l)
  unfold threeCycles
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- A weighted sum over pairs when its terms change. -/
theorem abs_weighted_pair_sub_le {u₁ u₂ : Finset I} {α₁ α₂ : I → ℝ} {x y : I → I → ℝ} {B₀ t : ℝ}
    (h₁ : ∑ i ∈ u₁, |α₁ i| ≤ B₀) (h₂ : ∑ i ∈ u₂, |α₂ i| ≤ B₀) (ht : 0 ≤ t)
    (h : ∀ i j, |x i j - y i j| ≤ t) :
    |∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * x i j - ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * y i j| ≤
      B₀ * (B₀ * t) := by
  have hB : 0 ≤ B₀ := (Finset.sum_nonneg fun i _ ↦ abs_nonneg (α₂ i)).trans h₂
  have k : ∀ i, |∑ j ∈ u₂, α₂ j * x i j - ∑ j ∈ u₂, α₂ j * y i j| ≤ B₀ * t := fun i ↦ by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      ((Finset.sum_mul u₂ (fun j ↦ |α₂ j|) t).symm.le.trans
        (mul_le_mul_of_nonneg_right h₂ ht)))
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    ((Finset.sum_mul u₁ (fun i ↦ |α₁ i|) (B₀ * t)).symm.le.trans
      (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hB ht))))
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (k i) (abs_nonneg _)

/-- **(7) `abs_pair_term_sub_le`.** The main term of the pair when the numbers change. -/
theorem abs_pair_term_sub_le {u₁ u₂ : Finset I} {α₁ α₂ : I → ℝ} {B₀ : ℝ}
    (h₁ : ∑ i ∈ u₁, |α₁ i| ≤ B₀) (h₂ : ∑ i ∈ u₂, |α₂ i| ≤ B₀) (hG : 0 ≤ G₀) (hθ : 0 ≤ θ)
    (hg : ∀ i j, |g i j| ≤ G₀) (hg' : ∀ i j, |g' i j| ≤ G₀)
    (h : ∀ i j, |g i j - g' i j| ≤ θ) :
    |∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * g i j ^ 2) -
        ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * g' i j ^ 2)| ≤ B₀ * (B₀ * (4 * G₀ * θ)) :=
  abs_weighted_pair_sub_le h₁ h₂ (by positivity) (abs_square_sub_le hg hg' h)

/-- **(7) `abs_four_term_sub_le`.** The main term of the four when the numbers change. -/
theorem abs_four_term_sub_le {u₁ u₂ u₃ u₄ : Finset I} {α₁ α₂ α₃ α₄ : I → ℝ} {B₀ : ℝ}
    (h₁ : ∑ i ∈ u₁, |α₁ i| ≤ B₀) (h₂ : ∑ i ∈ u₂, |α₂ i| ≤ B₀) (h₃ : ∑ i ∈ u₃, |α₃ i| ≤ B₀)
    (h₄ : ∑ i ∈ u₄, |α₄ i| ≤ B₀) (hG : 0 ≤ G₀) (hθ : 0 ≤ θ) (hg : ∀ i j, |g i j| ≤ G₀)
    (hg' : ∀ i j, |g' i j| ≤ G₀) (h : ∀ i j, |g i j - g' i j| ≤ θ) :
    |∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ l ∈ u₄, α₄ l *
          (16 * threeCycles g i j k l) -
        ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ l ∈ u₄, α₄ l *
          (16 * threeCycles g' i j k l)| ≤ B₀ * (B₀ * (B₀ * (B₀ * (192 * G₀ ^ 3 * θ)))) := by
  have hB : 0 ≤ B₀ := (Finset.sum_nonneg fun i _ ↦ abs_nonneg (α₂ i)).trans h₂
  exact abs_weighted_pair_sub_le h₁ h₂ (by positivity) fun i j ↦
    abs_weighted_pair_sub_le h₃ h₄ (by positivity) fun k l ↦ abs_threeCycles_sub_le hg hg' h i j k l

end Terms

/-! ## Section 8. The law of the pair and of the four in the numbers of a model -/

section Model

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (L : IsCompactConnectedSimpleLieGroup H)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ

/-- **(8) `exists_sharpness_against_model`.** THE LAW OF THE PAIR AND OF THE FOUR IN THE NUMBERS
    OF A MODEL. In the setting of `exists_sharpness_of_derivatives`, with a model of the numbers
    of the flow (`FlowModel`) whose numbers `l j (Z i)` are at most `G₀` and from which the
    numbers of the flow differ by at most `θ ≤ 1`: the covariance of two functions linear plus
    quadratic in the `F i` is twice the weighted sum of the squares of the numbers of the model,
    and the fourth cumulant of four is sixteen times the weighted sum of their three cycles,
    within `backConst (G₀ + 1) B₀ (δ (1 + δ)³)`, a multiple of `θ` and `η`. -/
theorem exists_sharpness_against_model {C : ℝ} (hC : 1 ≤ C) (hCL : smallBallConst L ≤ C) {a : ℕ}
    (ha : 1 ≤ a) (p : ℕ) {G₀ B₀ η : ℝ} (hG : 0 ≤ G₀) (hGC : G₀ + 1 ≤ C) (hB : 0 ≤ B₀)
    (hBC : B₀ ≤ C) (hη : 0 < η) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E]
      [NormedAlgebra ℝ E] {I : Type} {S : Finset J} {P : E × (J → 𝓜) → ℝ} {v : E}
      {U₀ : J → carrierRange L} {F : I → E × (J → 𝓜) → ℝ} {Y : I → J → 𝓜}
      {B : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ} {l : I → freeDirs L S →ₗ[ℝ] ℝ}
      {Z : I → freeDirs L S} {b k δ θ₁ θ₂ a₀ a₁ θ : ℝ},
      k₀ ≤ k → 0 ≤ δ → δ ≤ C * (1 + Real.log k) ^ a →
      SharpPotential L S P v U₀ b (C * (1 + Real.log k) ^ a) k p →
      (∀ i, NearSmooth L S (F i) v U₀ b (C * (1 + Real.log k) ^ a * Real.sqrt k)
        (C * (1 + Real.log k) ^ a * Real.sqrt k) (k ^ p)) →
      (∀ i, IsMove L S P v U₀ (F i) (Y i)) → FlowModel L S P v U₀ F B l Z θ₁ θ₂ a₀ →
      (∀ i, fieldRoot (Y i) ≤ a₁) → 0 ≤ θ₁ → 0 ≤ θ₂ → 0 ≤ a₀ →
      θ₁ * (a₁ + a₀) + θ₂ * (a₀ * a₁) ≤ θ → 0 ≤ θ → θ ≤ 1 → (∀ i j, |l j (Z i)| ≤ G₀) →
      (∀ {u₁ u₂ : Finset I} {β₁ β₂ α₁ α₂ : I → ℝ} {G₁ G₂ : E × (J → 𝓜) → ℝ},
        CentredQuad S P v U₀ F Y u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        CentredQuad S P v U₀ F Y u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        |paramCov (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
            G₁ G₂ v - ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * l j (Z i) ^ 2)| ≤
          backConst (G₀ + 1) B₀ * (δ * (1 + δ) ^ 3) + B₀ * (B₀ * (4 * (G₀ + 1) * θ)) + η) ∧
      (∀ {u₁ u₂ u₃ u₄ : Finset I} {β₁ β₂ β₃ β₄ α₁ α₂ α₃ α₄ : I → ℝ}
        {G₁ G₂ G₃ G₄ : E × (J → 𝓜) → ℝ},
        CentredQuad S P v U₀ F Y u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        CentredQuad S P v U₀ F Y u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        CentredQuad S P v U₀ F Y u₃ β₃ α₃ (C * (1 + Real.log k) ^ a) k δ B₀ p G₃ →
        CentredQuad S P v U₀ F Y u₄ β₄ α₄ (C * (1 + Real.log k) ^ a) k δ B₀ p G₄ →
        |paramCumFour (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
            P G₁ G₂ G₃ G₄ v -
            ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ m ∈ u₄, α₄ m *
              (16 * threeCycles (fun i j ↦ l j (Z i)) i j k m)| ≤
          backConst (G₀ + 1) B₀ * (δ * (1 + δ) ^ 3) +
            B₀ * (B₀ * (B₀ * (B₀ * (192 * (G₀ + 1) ^ 3 * θ)))) + η) := by
  have hG1 : 0 ≤ G₀ + 1 := by linarith
  obtain ⟨k₀, hk₀, h₀⟩ := exists_sharpness_of_derivatives L hC hCL ha p hG1 hGC hB hBC hη
  refine ⟨k₀, hk₀, ?_⟩
  intro J _ _ E _ _ I S P v U₀ F Y B l Z b k δ θ₁ θ₂ a₀ a₁ θ hk hδ hδ1 HP hF hY HM ha₁ hθ₁ hθ₂
    ha₀ hθ hθ0 hθ1 hl
  have hd : ∀ i j, |flowNum L S v U₀ F Y i j - l j (Z i)| ≤ θ := fun i j ↦
    (abs_flowNum_sub_model_le HM hY hθ₁ hθ₂ ha₀ ha₁ i j).trans hθ
  have hg : ∀ i j, |flowNum L S v U₀ F Y i j| ≤ G₀ + 1 := fun i j ↦ by
    have k1 := hd i j
    have k2 := hl i j
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hg' : ∀ i j, |(fun i j ↦ l j (Z i)) i j| ≤ G₀ + 1 := fun i j ↦
    (hl i j).trans (by linarith)
  obtain ⟨R₂, R₄⟩ := h₀ hk hδ hδ1 HP hF hY hg
  refine ⟨fun H₁ H₂ ↦ ?_, fun H₁ H₂ H₃ H₄ ↦ ?_⟩
  · have k1 := R₂ H₁ H₂
    have k2 := abs_pair_term_sub_le (g' := fun i j ↦ l j (Z i)) H₁.weight H₂.weight hG1 hθ0 hg hg'
      hd
    refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    ring
  · have k1 := R₄ H₁ H₂ H₃ H₄
    have k2 := abs_four_term_sub_le (g' := fun i j ↦ l j (Z i)) H₁.weight H₂.weight H₃.weight
      H₄.weight hG1 hθ0 hg hg' hd
    refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    ring

end Model

end

end Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D
