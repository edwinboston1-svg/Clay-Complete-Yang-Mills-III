/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D

/-!
# The pair and the fourth cumulant of functions at a nearly critical point of their potential

Namespace `Aperanton.PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D`.

## What it binds

A weight with a linear equation of motion up to errors in moment norms (`LinearMotion`,
`MomentLe`, `NearQuad`, `threeCycles`, the module
MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D); a point near a minimum of
the potential of a step over the links off a set `S`, and the mean of the configurations far from
it (`NearMinimum`, `smallWeight_of_sharp`, `freeDirs`, `NearFlat`, root 2759); functions with a
small slope at the point (`NearSlope`, `FarWeight`, `flatSize`, `slopeSize`, the module
DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D); the covariance and the
fourth cumulant as functions of the parameter (`paramCov`, `paramCumFour`, root 2694).

## What it holds

1. RULES OF THE MOMENT NORM (`momentLe_order`, `momentLe_const_mul`, `momentLe_sum`,
   `momentLe_of_nearTo`).
2. THE SIZE OF A CURRENT IS A NUMBER OF THE FLOW ALONE (`momentLe_current`,
   `linearMotion_resize`): the eighth moment of a current is `105 (g i i)⁴` up to `400 T⁸ ε`, so
   the powers of the logarithm that a bound off a rare event carries leave the size.
3. THE EQUATION OF MOTION AT A POINT (`lawInvariant_right`, `PointMotion`,
   `linearMotion_of_point`): currents `f i` and directions `Y i` of the links off `S` with `D_(Y
   i) D_x P = D_x (f i)` at the point give the weight `exp (-P (v, ·))` a linear equation of
   motion with the numbers `g i j`, the derivative of `f j` along `Y i`.
4. FUNCTIONS LINEAR PLUS QUADRATIC IN THE CURRENTS NEAR THE POINT (`QuadAt`, `restValue`,
   `nearQuad_of_point`): the linear part is the trace of a background, the value of the field at
   the point.
5. THE PAIR AND THE FOUR (`abs_stepCov_sub_squares_le`, `abs_stepCumFour_sub_cycles_le`): under
   the weight of a step the covariance of two such functions is `2 ∑ α i α' j (g i j)²` and the
   fourth cumulant of four is `16` times the weighted sum of the three cycles, with explicit
   errors.
6. THE NUMBERS AT A SHARPNESS `k` (`exists_sharp_pow`, `sharpRadius`, `sharpError`,
   `sharp_changes`, `backConst`, `backConst_nonneg`, `errors_le_backConst`).
7. THE LAW (`SharpPoint`, `SharpQuad`, `sharp_linearMotion`, `exists_sharpness_pair_and_four`):
   for every `η > 0` there is a sharpness from which on, AT EVERY POINT WHOSE NUMBERS ARE AT MOST
   A POWER OF THE LOGARITHM OF THE SHARPNESS IN UNITS OF THE SHARPNESS, the two laws of 5 hold
   within `backConst G₀ B₀ (δ (1 + δ)³) + η`, `δ` the size of the background, any number up to the
   same power of the logarithm. The constant of the background is a number of the bound `G₀` of
   the entries `g i j` and of the bound `B₀` of the weights alone, so the mean of the error over a
   random background is read from the first four moments of the background.

## From which hypotheses

A compact connected simple Lie group with its carrier; a finite set of links and a set `S` of
links at the unit; a smooth potential with a point near a minimum along the links off `S` in the
letters of root 2759; smooth currents and their moves; smooth functions with their expansion at
the point. In 7 the number of the links off `S`, the inverse of the radius, the modulus and every
bound are at most `C (1 + log k) ^ a` in units of the sharpness, every function is at most `k ^
p`, and the size of the background is at most the same power of the logarithm.

## The constants at the values the hypotheses force

With `D = 2 (15 + 8 p)` and `A = C (1 + log k) ^ a` the event has the radius `D A² / √k`, the
crude size of the currents is `(2 D + 3) A³`, the error of the motion `(2 D² + 2 D + 3) A⁵ / √k`;
the size after 2 is `2 (1 + G₀)`. AGAINST THE MAIN TERMS, of the order `G₀²` and `G₀⁴` times the
weights: the error `backConst G₀ B₀ (δ (1 + δ)³)` asks a background small against a number of `G₀`
and `B₀`, chosen before the sharpness; a background of a step over `m` levels is of the order
`4^(-m)` with moments of that order, `m` chosen before the sharpness. For `G₀ = B₀ = 1`:
`backConst = 968 · 4⁸ + 14 · 4⁴ + 108 · 21³ · 5`, below `7 · 10⁷`.

## The controls

`α = 0`: the main terms are zero, and the bound is the one of two, or four, linear functions with
the weights `δ`. One current with `g = 1`, `α = 1`, no background: the covariance of the square
with itself is `2` and the fourth cumulant `48`, those of the square of a standard Gaussian
variable. `S` = all the links: no direction is free, `Y i = 0`, so `g = 0` within the error and
every cumulant is small.

## The row

Root 2759 reads the second and the third derivative of the free energy of a step at such a point,
the cumulants of the forces being errors there; here the cumulants of functions of the field are
the main terms, with their values. Root 2308 holds the law of four cubes at the weight of Wilson
of SU(2) in every box, the coupling above a power of the distance; here the potential is any
potential with a point near a minimum, the joint potential of a chain of block steps above a
weight of a level among them (root 2762), and the sharpness stands above a number of the bounds
alone.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718) and the law
of a pair at a level (`TwoPointAxisLaw`, the same root): under the law of a level conditioned on
the field `m` levels above it the currents are the curls at the plaquettes times the root of the
sharpness, the moves are the potentials of the plaquettes in the joint form of the `m` levels, the
numbers `g i j` are the entries of these potentials, and the background is the field of the level
`m` levels above, seen through the lifts, of the order `4^(-m)`.

## The names it supplies

`momentLe_order`; `momentLe_const_mul`; `momentLe_sum`; `momentLe_of_nearTo`; `momentLe_current`;
`linearMotion_resize`; `lawInvariant_right`; `PointMotion`; `linearMotion_of_point`; `QuadAt`;
`restValue`; `nearQuad_of_point`; `abs_stepCov_sub_squares_le`; `abs_stepCumFour_sub_cycles_le`;
`exists_sharp_pow`; `sharpRadius`; `sharpError`; `sharp_changes`; `backConst`; `backConst_nonneg`;
`errors_le_backConst`; `SharpPoint`; `SharpQuad`; `sharp_linearMotion`;
`exists_sharpness_pair_and_four`.

## The domain of the statement

Every compact connected simple Lie group with its carrier, every finite set of links, every set
`S` of links at the unit, every real normed algebra of parameters, every set of indices. -/

set_option autoImplicit false

namespace Aperanton.PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D

open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer leftField rightField rightDer rightDers contDiff_rightDer contDiff_rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D (fieldRoot)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D
open Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D

noncomputable section

/-! ## Section 1. Rules of the moment norm -/

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Ψ : Ω → ℝ}

/-- **(1) `momentLe_order`.** The norm of a lower order is at most the one of a higher order. -/
theorem momentLe_order (hΨ : BddMeas Ψ) {m n : ℕ} (hn : 0 < n) (hm : m ≤ n) {S : ℝ} {h : Ω → ℝ}
    (H : MomentLe μ Ψ n S h) : MomentLe μ Ψ m S h := by
  have h1 : MomentLe μ Ψ n S fun ξ ↦ |h ξ| :=
    ⟨bddMeas_abs H.meas, H.nonneg, by simpa only [abs_abs] using H.moment⟩
  have h2 := abs_potMean_prod_le μ hΨ hn (A := fun (_ : Unit) ξ ↦ |h ξ|) (S := fun _ ↦ S)
    (List.replicate m ()) (fun _ _ ↦ h1) (by rw [List.length_replicate]; exact hm)
  simp only [List.map_replicate, List.prod_replicate] at h2
  exact ⟨H.meas, H.nonneg, (le_abs_self _).trans h2⟩

omit [IsProbabilityMeasure μ] in
/-- **(1) `momentLe_const_mul`.** The norm of a multiple. -/
theorem momentLe_const_mul {n : ℕ} {S : ℝ} {h : Ω → ℝ} (H : MomentLe μ Ψ n S h) (c : ℝ) :
    MomentLe μ Ψ n (|c| * S) fun ξ ↦ c * h ξ := by
  refine ⟨bddMeas_const_mul c H.meas, mul_nonneg (abs_nonneg c) H.nonneg, ?_⟩
  have e : (fun ξ ↦ |c * h ξ| ^ n) = fun ξ ↦ |c| ^ n * |h ξ| ^ n :=
    funext fun ξ ↦ by rw [abs_mul, mul_pow]
  rw [e, potMean_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left H.moment (pow_nonneg (abs_nonneg c) n)

/-- **(1) `momentLe_sum`.** The norm of a weighted sum. -/
theorem momentLe_sum (hΨ : BddMeas Ψ) {n : ℕ} {I : Type*} (u : Finset I) (β : I → ℝ) {S : ℝ}
    {h : I → Ω → ℝ} (H : ∀ i, MomentLe μ Ψ n S (h i)) :
    MomentLe μ Ψ n ((∑ i ∈ u, |β i|) * S) fun ξ ↦ ∑ i ∈ u, β i * h i ξ := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    refine ⟨bddMeas_const 0, le_rfl, le_of_eq ?_⟩
    simp only [abs_zero]
    exact potMean_const μ hΨ _
  | insert i u hi ih =>
    have k := momentLe_add μ hΨ (momentLe_const_mul μ (H i) (β i)) ih
    rw [← add_mul] at k
    simp only [Finset.sum_insert hi]
    exact k

/-- **(1) `momentLe_of_nearTo`.** A function within `a` of the number `c` off a rare event, `c`
    within `r` of `c'`: its difference to `c'` in the moment norm. -/
theorem momentLe_of_nearTo (hΨ : BddMeas Ψ) {b : Ω → ℝ} {e : ℝ} {n : ℕ}
    (hb : SmallWeight μ Ψ b e n) {a M c c' r : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hr : |c - c'| ≤ r)
    {h : Ω → ℝ} (hh : BddMeas h) (H : NearTo b M a c h) :
    MomentLe μ Ψ n (r + (a + e * M)) fun ξ ↦ h ξ - c' := by
  have k := momentLe_of_event μ hΨ hb (add_nonneg ((abs_nonneg _).trans hr) ha) hM
    (bddMeas_sub_const hh c') fun ξ ↦ by
      have h1 := abs_sub_le (h ξ) c c'
      have h2 := H ξ
      linarith
  rwa [add_assoc] at k

end Norms

/-! ## Section 2. The size of a current from its own number -/

section Size

variable {F Ω I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F} {Φ : F → ℝ} {f : I → F → ℝ}
  {B : I → F →L[ℝ] F} {g : I → I → ℝ} {T ε : ℝ}

/-- **(2) `momentLe_current`.** THE EIGHTH MOMENT OF A CURRENT IS `105` TIMES THE FOURTH POWER OF
    ITS NUMBER `g i i`, up to `400 T⁸ ε`: a size with no trace of the bounds of an event. -/
theorem momentLe_current (hι : Continuous ι) (H : LinearMotion μ ι Φ f B g 8 T ε) {T₁ : ℝ}
    (hT₁ : 0 ≤ T₁) (i : I) (h : 105 * g i i ^ 4 + 400 * (T ^ 8 * ε) ≤ T₁ ^ 8) :
    MomentLe μ (fun ξ ↦ Φ (ι ξ)) 8 T₁ fun ξ ↦ f i (ι ξ) := by
  have hc8 : wickConst 8 = 400 := by norm_num [wickConst]
  have hA : ∀ ξ, |f i (ι ξ)| ^ 8 = listProd f [i, i, i, i, i, i, i, i] (ι ξ) := fun ξ ↦ by
    simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [(by decide : Even 8).pow_abs]
    ring
  have m := mean_of_list hι H [i, i, i, i, i, i, i, i] (by simp) hA (wickSum_eight g i i i i) hc8
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at m
  refine ⟨(H.size i).meas, hT₁, ?_⟩
  have k := (abs_le.mp m.1).2
  unfold threeCycles at k
  linarith

/-- **(2) `linearMotion_resize`.** THE SIZE OF THE CURRENTS IS A NUMBER OF THE FLOW ALONE: with
    `|g i j| ≤ G₀` and `400 T⁸ ε ≤ 1` the equation of motion holds with the size `2 (1 + G₀)`. -/
theorem linearMotion_resize (hι : Continuous ι) (H : LinearMotion μ ι Φ f B g 8 T ε) {G₀ : ℝ}
    (hG : 0 ≤ G₀) (hg : ∀ i j, |g i j| ≤ G₀) (hε : 400 * (T ^ 8 * ε) ≤ 1) :
    LinearMotion μ ι Φ f B g 8 (2 * (1 + G₀)) ε := by
  have h1 : ∀ i, 105 * g i i ^ 4 + 400 * (T ^ 8 * ε) ≤ (2 * (1 + G₀)) ^ 8 := fun i ↦ by
    have h2 : g i i ^ 4 ≤ G₀ ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg i i) 4
    have h3 : (1 + G₀) ^ 4 = 1 + G₀ ^ 4 + (4 * G₀ + 6 * G₀ ^ 2 + 4 * G₀ ^ 3) := by ring
    have h4 : 0 ≤ 4 * G₀ + 6 * G₀ ^ 2 + 4 * G₀ ^ 3 := by positivity
    have h5 : (1 + G₀) ^ 4 ≤ (1 + G₀) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 : (2 * (1 + G₀)) ^ 8 = 256 * (1 + G₀) ^ 8 := by ring
    have h7 : 0 ≤ G₀ ^ 4 := by positivity
    rw [h6]
    linarith
  refine ⟨H.pot, H.smooth, H.law, by linarith, fun i ↦ momentLe_current hι H (by linarith) i (h1 i),
    H.motion, H.flow, fun i j ↦ (hg i j).trans ?_⟩
  have h8 : (2 * (1 + G₀)) ^ 2 = G₀ + (4 + 7 * G₀ + 4 * G₀ ^ 2) := by ring
  have h9 : 0 ≤ 4 + 7 * G₀ + 4 * G₀ ^ 2 := by positivity
  rw [h8]
  linarith

end Size

/-! ## Section 3. The equation of motion at a point near a minimum -/

section Point

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (L : IsCompactConnectedSimpleLieGroup H)
  {J : Type} [Fintype J] [DecidableEq J]

/-- **(3) `lawInvariant_right`.** The law of the links off `S` has no mean derivative along the
    right move of a direction of these links. -/
theorem lawInvariant_right (S : Finset J) {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY : Y ∈ freeDirs L S) :
    LawInvariant (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
      (rightField Y) := by
  have h1 : LawInvariant (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L))
      (leftField (0 : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + rightField Y) :=
    lawInvariant_haar S (unitaryHom_matrixHom L).cont
      (lam := fun _ _ ↦ 1)
      (gam := fun t j ↦ ⟨expUnitary (t • Y j) (Submodule.smul_mem _ t (hY.1 j)).1,
        lieTangent_exp_one_mem (Submodule.smul_mem _ t (hY.1 j))⟩)
      (fun j hj ↦ by rw [hY.2 j hj, Pi.zero_apply, add_zero])
      (fun t j ↦ by rw [map_one, Pi.zero_apply, smul_zero, NormedSpace.exp_zero])
      (fun t j ↦ rfl)
  have e : leftField (0 : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + rightField Y =
      rightField Y := by
    ext1 U
    change 0 * U + U * Y = U * Y
    rw [zero_mul, zero_add]
  rwa [e] at h1

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] {I : Type*}

/-- **(3) `PointMotion`.** CURRENTS AND THEIR MOVES AT A POINT `(v, U₀)` of a potential `P`. Every
    index `i` has a smooth function `f i`, a current, and a direction `Y i` of the links off `S`.
    At the point: the current is at most `t₀`; the force along `Y i` is the current within `r₀`,
    and the slope of the difference is at most `ρ` (the equation of a potential: the second
    derivative of `P` along `Y i` and `x` is the derivative of `f i` along `x`); the derivative of
    `f j` along `Y i` is the number `g i j` within `r₁`. Near the point: the derivatives of the
    currents are at most `Λ`, the second derivatives of the difference at most `K`, the
    derivatives of the functions of the flow at most `K₁`. Every function is at most `M`
    everywhere. -/
structure PointMotion (S : Finset J)
    (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) (v : E)
    (U₀ : J → carrierRange L) (b : ℝ)
    (f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (g : I → I → ℝ)
    (t₀ Λ r₀ ρ K r₁ K₁ M : ℝ) : Prop where
  /-- the currents are smooth -/
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  /-- the moves move the links off `S` -/
  free : ∀ i, Y i ∈ freeDirs L S
  /-- the size of a current at the point -/
  value : ∀ i, |f i (v, unitOn S (matrixHom L) U₀)| ≤ t₀
  /-- the derivatives of a current near the point -/
  flat : ∀ i, NearFlat L S (f i) v U₀ b Λ M
  /-- the force along the move is the current at the point -/
  force_value : ∀ i, |rightDer ((0 : E), Y i) P (v, unitOn S (matrixHom L) U₀) -
    f i (v, unitOn S (matrixHom L) U₀)| ≤ r₀
  /-- the equation of a potential at the point, and the third derivative near it -/
  force : ∀ i, NearSlope L S (fun z ↦ rightDer ((0 : E), Y i) P z - f i z) v U₀ b ρ K M
  /-- the numbers of the flow at the point -/
  flow_value : ∀ i j,
    |rightDer ((0 : E), Y i) (f j) (v, unitOn S (matrixHom L) U₀) - g i j| ≤ r₁
  /-- the derivatives of the functions of the flow near the point -/
  flow : ∀ i j, NearFlat L S (rightDer ((0 : E), Y i) (f j)) v U₀ b K₁ M

variable {L} {S : Finset J} {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} {v : E}
  {U₀ : J → carrierRange L} {b s e T ε : ℝ} {n : ℕ}
  {f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {g : I → I → ℝ}
  {t₀ Λ r₀ ρ K r₁ K₁ M : ℝ}

/-- **(3) `linearMotion_of_point`.** THE WEIGHT `exp (-P (v, ·))` OF THE LINKS OFF `S` HAS A LINEAR
    EQUATION OF MOTION with the currents and the moves of `PointMotion`, when the configurations
    farther than `s` from the point have a mean at most `e ^ n`. -/
theorem linearMotion_of_point (hP : ContDiff ℝ ∞ P)
    (HM : PointMotion L S P v U₀ b f Y g t₀ Λ r₀ ρ K r₁ K₁ M) (hbL : b < expSurjDelta L)
    (hΛ : 0 ≤ Λ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : FarWeight L S P v U₀ s e n) (hT : 1 ≤ T) (hsize : t₀ + flatSize Λ M s e ≤ T)
    (hmotion : r₀ + slopeSize ρ K M s e ≤ ε) (hflow : r₁ + flatSize K₁ M s e ≤ ε)
    (hg : ∀ i j, |g i j| ≤ T ^ 2) :
    LinearMotion (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
      (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U)) (fun i ↦ rightField (Y i)) g n T ε := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have hΨ := bddMeas_param hι hP.continuous v
  have hder : ∀ (x : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Q : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ), ContDiff ℝ ∞ Q →
      ∀ U, linDer (rightField x) (fun U ↦ Q (v, U)) U = rightDer ((0 : E), x) Q (v, U) :=
    fun x Q hQ U ↦ congrFun (rightDer_slice hQ v x) U
  refine ⟨contDiff_slice hP v, fun i ↦ contDiff_slice (HM.smooth i) v,
    fun i ↦ lawInvariant_right L S (HM.free i), hT, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, hg⟩
  · have hM : 0 ≤ 2 * M := mul_nonneg two_pos.le ((abs_nonneg _).trans ((HM.flat i).crude U₀))
    have k := momentLe_of_nearTo _ hΨ hw (by positivity) hM (c' := 0) (r := t₀)
      (by rw [sub_zero]; exact HM.value i) (bddMeas_param hι (HM.smooth i).continuous v)
      (nearTo_flat L (HM.smooth i) (HM.flat i) hbL hΛ hs hsb)
    simp only [sub_zero] at k
    exact momentLe_mono _ k hsize
  · have hm : ContDiff ℝ ∞ fun z ↦ rightDer ((0 : E), Y i) P z - f i z :=
      (contDiff_rightDer hP _).sub (HM.smooth i)
    have hM : 0 ≤ 2 * M := mul_nonneg two_pos.le ((abs_nonneg _).trans ((HM.force i).crude U₀))
    have k := momentLe_of_nearTo _ hΨ hw (by positivity) hM (c' := 0) (r := r₀)
      (by rw [sub_zero]; exact HM.force_value i) (bddMeas_param hι hm.continuous v)
      (nearTo_slope hm (HM.force i) hbL hρ hK hs hsb)
    simp only [sub_zero] at k
    simp only [hder _ _ hP]
    exact momentLe_mono _ k hmotion
  · have hm := contDiff_rightDer (HM.smooth j) ((0 : E), Y i)
    have hM : 0 ≤ 2 * M := mul_nonneg two_pos.le ((abs_nonneg _).trans ((HM.flow i j).crude U₀))
    have k := momentLe_of_nearTo _ hΨ hw (by positivity) hM (HM.flow_value i j)
      (bddMeas_param hι hm.continuous v) (nearTo_flat L hm (HM.flow i j) hbL hK₁ hs hsb)
    simp only [hder _ _ (HM.smooth j)]
    exact momentLe_mono _ k hflow

/-! ## Section 4. Functions that are linear plus quadratic in the currents near the point -/

/-- **(4) `QuadAt`.** A FUNCTION THAT IS LINEAR PLUS QUADRATIC IN THE CURRENTS NEAR THE POINT: a
    smooth function `G` whose difference to `∑ β i (f i) + ∑ α i (f i)²` has at the point a slope
    at most `σ`, within `2 s` of it a second derivative at most `τ`, and everywhere a size at most
    `M`. The linear part is the trace of a background: the value of the field at the point. -/
structure QuadAt (S : Finset J) (v : E) (U₀ : J → carrierRange L)
    (f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) (u : Finset I) (β α : I → ℝ)
    (s σ τ M : ℝ) (G : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) : Prop where
  /-- the function is smooth -/
  smooth : ContDiff ℝ ∞ G
  /-- the rest is small near the point -/
  rest : NearSlope L S
    (fun z ↦ G z - ∑ i ∈ u, β i * f i z - ∑ i ∈ u, α i * f i z ^ 2) v U₀ s σ τ M

/-- The number at the point: the value of the function less that of the linear and of the quadratic
    part. -/
def restValue (S : Finset J) (v : E) (U₀ : J → carrierRange L)
    (f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) (u : Finset I) (β α : I → ℝ)
    (G : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) : ℝ :=
  G (v, unitOn S (matrixHom L) U₀) - ∑ i ∈ u, β i * f i (v, unitOn S (matrixHom L) U₀) -
    ∑ i ∈ u, α i * f i (v, unitOn S (matrixHom L) U₀) ^ 2

/-- **(4) `nearQuad_of_point`.** Such a function is a number plus the quadratic observable of the
    currents in the fourth moment norm, within the norm of its linear part and the change
    `slopeSize σ τ M s e` of the rest. -/
theorem nearQuad_of_point (hP : ContDiff ℝ ∞ P)
    (HL : LinearMotion (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U))
      (fun i ↦ rightField (Y i)) g 8 T ε)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {u : Finset I} {β α : I → ℝ} {σ τ M' ρ' q : ℝ}
    {G : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (HG : QuadAt S v U₀ f u β α s σ τ M' G) (hsL : s < expSurjDelta L) (hσ : 0 ≤ σ)
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hw : FarWeight L S P v U₀ s e 4)
    (hρ' : (∑ i ∈ u, |β i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (hq : (∑ i ∈ u, |α i|) * T ^ 2 ≤ q) :
    NearQuad (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
      (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U)) u α (restValue S v U₀ f u β α G) ρ' q
      fun U ↦ G (v, unitOn S (matrixHom L) U) := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have hΨ := bddMeas_param hι hP.continuous v
  have hR : ContDiff ℝ ∞ fun z ↦ G z - ∑ i ∈ u, β i * f i z - ∑ i ∈ u, α i * f i z ^ 2 :=
    (HG.smooth.sub (ContDiff.sum fun i _ ↦ contDiff_const.mul (hf i))).sub
      (ContDiff.sum fun i _ ↦ contDiff_const.mul ((hf i).pow 2))
  have hM : 0 ≤ 2 * M' := mul_nonneg two_pos.le ((abs_nonneg _).trans (HG.rest.crude U₀))
  have k := momentLe_of_nearTo _ hΨ hw (by positivity) hM (r := 0) (by rw [sub_self, abs_zero])
    (bddMeas_param hι hR.continuous v) (nearTo_slope hR HG.rest hsL hσ hτ hs le_rfl)
  rw [zero_add] at k
  have l := momentLe_sum _ hΨ u β fun i ↦ momentLe_order _ hΨ (by norm_num) (by norm_num : 4 ≤ 8)
    (HL.size i)
  have m := momentLe_mono _ (momentLe_add _ hΨ l k) hρ'
  refine ⟨?_, momentLe_mono _ (momentLe_sqObs hι HL u α) hq⟩
  have e1 : (fun U ↦ G (v, unitOn S (matrixHom L) U) -
      sqObs (fun i U ↦ f i (v, U)) u α (unitOn S (matrixHom L) U) -
        restValue S v U₀ f u β α G) = fun U ↦
      ∑ i ∈ u, β i * f i (v, unitOn S (matrixHom L) U) +
        (G (v, unitOn S (matrixHom L) U) - ∑ i ∈ u, β i * f i (v, unitOn S (matrixHom L) U) -
          ∑ i ∈ u, α i * f i (v, unitOn S (matrixHom L) U) ^ 2 -
          (G (v, unitOn S (matrixHom L) U₀) -
            ∑ i ∈ u, β i * f i (v, unitOn S (matrixHom L) U₀) -
            ∑ i ∈ u, α i * f i (v, unitOn S (matrixHom L) U₀) ^ 2)) := funext fun U ↦ by
    unfold sqObs restValue
    ring
  rw [e1]
  exact m

/-! ## Section 5. The covariance and the fourth cumulant at the point -/

/-- **(5) `abs_stepCov_sub_squares_le`.** THE COVARIANCE OF TWO FUNCTIONS UNDER THE WEIGHT OF A
    STEP, each linear plus quadratic in the currents near the point, is twice the weighted sum of
    the squares of the numbers of the flow. -/
theorem abs_stepCov_sub_squares_le (hP : ContDiff ℝ ∞ P)
    (HL : LinearMotion (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U))
      (fun i ↦ rightField (Y i)) g 8 T ε)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {u₁ u₂ : Finset I} {β₁ β₂ α₁ α₂ : I → ℝ} {σ τ M' ρ' q : ℝ}
    {G₁ G₂ : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (H₁ : QuadAt S v U₀ f u₁ β₁ α₁ s σ τ M' G₁) (H₂ : QuadAt S v U₀ f u₂ β₂ α₂ s σ τ M' G₂)
    (hsL : s < expSurjDelta L) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hw : FarWeight L S P v U₀ s e 4)
    (r₁ : (∑ i ∈ u₁, |β₁ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (r₂ : (∑ i ∈ u₂, |β₂ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (q₁ : (∑ i ∈ u₁, |α₁ i|) * T ^ 2 ≤ q) (q₂ : (∑ i ∈ u₂, |α₂ i|) * T ^ 2 ≤ q) :
    |paramCov (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P G₁ G₂
        v - ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * g i j ^ 2)| ≤
      (∑ i ∈ u₁, |α₁ i|) * ((∑ j ∈ u₂, |α₂ j|) * (14 * (T ^ 4 * ε))) +
        2 * ((ρ' + q) ^ 2 - q ^ 2) := by
  exact abs_potCov_nearQuad_sub_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) HL
    (by norm_num) (nearQuad_of_point hP HL hf H₁ hsL hσ hτ hs hw r₁ q₁)
    (nearQuad_of_point hP HL hf H₂ hsL hσ hτ hs hw r₂ q₂)

/-- **(5) `abs_stepCumFour_sub_cycles_le`.** THE FOURTH CUMULANT OF FOUR FUNCTIONS UNDER THE
    WEIGHT OF A STEP, each linear plus quadratic in the currents near the point, is sixteen times
    the weighted sum of the three cycles of the numbers of the flow through the four functions. -/
theorem abs_stepCumFour_sub_cycles_le (hP : ContDiff ℝ ∞ P)
    (HL : LinearMotion (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U))
      (fun i ↦ rightField (Y i)) g 8 T ε)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {u₁ u₂ u₃ u₄ : Finset I}
    {β₁ β₂ β₃ β₄ α₁ α₂ α₃ α₄ : I → ℝ} {σ τ M' ρ' q : ℝ}
    {G₁ G₂ G₃ G₄ : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (H₁ : QuadAt S v U₀ f u₁ β₁ α₁ s σ τ M' G₁) (H₂ : QuadAt S v U₀ f u₂ β₂ α₂ s σ τ M' G₂)
    (H₃ : QuadAt S v U₀ f u₃ β₃ α₃ s σ τ M' G₃) (H₄ : QuadAt S v U₀ f u₄ β₄ α₄ s σ τ M' G₄)
    (hsL : s < expSurjDelta L) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hw : FarWeight L S P v U₀ s e 4)
    (r₁ : (∑ i ∈ u₁, |β₁ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (r₂ : (∑ i ∈ u₂, |β₂ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (r₃ : (∑ i ∈ u₃, |β₃ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (r₄ : (∑ i ∈ u₄, |β₄ i|) * T + slopeSize σ τ M' s e ≤ ρ')
    (q₁ : (∑ i ∈ u₁, |α₁ i|) * T ^ 2 ≤ q) (q₂ : (∑ i ∈ u₂, |α₂ i|) * T ^ 2 ≤ q)
    (q₃ : (∑ i ∈ u₃, |α₃ i|) * T ^ 2 ≤ q) (q₄ : (∑ i ∈ u₄, |α₄ i|) * T ^ 2 ≤ q) :
    |paramCumFour (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        G₁ G₂ G₃ G₄ v -
        ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ l ∈ u₄, α₄ l *
          (16 * threeCycles g i j k l)| ≤
      (∑ i ∈ u₁, |α₁ i|) * ((∑ j ∈ u₂, |α₂ j|) * ((∑ k ∈ u₃, |α₃ k|) * ((∑ l ∈ u₄, |α₄ l|) *
        (968 * (T ^ 8 * ε))))) + 26 * ((ρ' + q) ^ 4 - q ^ 4) :=
  abs_potCumFour_nearQuad_sub_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) HL le_rfl
    (nearQuad_of_point hP HL hf H₁ hsL hσ hτ hs hw r₁ q₁)
    (nearQuad_of_point hP HL hf H₂ hsL hσ hτ hs hw r₂ q₂)
    (nearQuad_of_point hP HL hf H₃ hsL hσ hτ hs hw r₃ q₃)
    (nearQuad_of_point hP HL hf H₄ hsL hσ hτ hs hw r₄ q₄)

end Point

/-! ## Section 6. The law at a large sharpness -/

section Numbers

/-- **(6) `exists_sharp_pow`.** A power of the logarithm of the sharpness is small against its
    square root. -/
theorem exists_sharp_pow (D : ℝ) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ k : ℝ, k₀ ≤ k → D * (1 + Real.log k) ^ N ≤ η * Real.sqrt k := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul
    (|D| * 2 ^ N * Real.exp (1 / 2))
  rw [mul_zero] at h
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hη))
  refine ⟨max 1 (Real.exp (2 * x₀)), le_max_left _ _, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have h1 : 2 * x₀ ≤ Real.log k := by
    rw [← Real.log_exp (2 * x₀)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hk)
  have hl := Real.log_nonneg hk1
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + Real.log k) / 2 := ⟨_, rfl⟩
  have h2 := hx₀ x (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have h3 : Real.sqrt k = Real.exp x * Real.exp (-(1 / 2)) := by
    have e : x + -(1 / 2) = Real.log k / 2 := by
      rw [hx]
      ring
    rw [← Real.exp_add, e, Real.exp_half, Real.exp_log hk0]
  have h4 : 1 + Real.log k = 2 * x := by linarith
  have e1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : |D| * (2 ^ N * x ^ N) = |D| * 2 ^ N * Real.exp (1 / 2) * (x ^ N * Real.exp (-x)) *
      (Real.exp x * Real.exp (-(1 / 2))) := by
    calc |D| * (2 ^ N * x ^ N) = |D| * (2 ^ N * x ^ N) *
          (Real.exp (1 / 2) * Real.exp (-(1 / 2))) * (Real.exp (-x) * Real.exp x) := by
          rw [e1, e2, mul_one, mul_one]
      _ = _ := by ring
  rw [h4, mul_pow, h3]
  refine (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans ?_
  rw [h5]
  exact mul_le_mul_of_nonneg_right h2.le (by positivity)

/-- **(6) `sharpRadius`.** The radius of the event at the sharpness `k`, the bounds of the point at
    most `A`, the functions at most `k ^ p`. -/
def sharpRadius (p : ℕ) (A k : ℝ) : ℝ := 2 * (15 + 8 * (p : ℝ)) * A ^ 2 / Real.sqrt k

/-- **(6) `sharpError`.** The error of the equation of motion at the sharpness `k`. -/
def sharpError (p : ℕ) (A k : ℝ) : ℝ :=
  (2 * (2 * (15 + 8 * (p : ℝ))) ^ 2 + 2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 5 / Real.sqrt k

/-- The changes of the functions of a point within the radius of the event. -/
theorem sharp_changes {A k : ℝ} (hA : 1 ≤ A) (hk : 1 ≤ k) (p : ℕ) :
    A + flatSize (A * Real.sqrt k) (k ^ p) (sharpRadius p A k) (k ^ (p + 1))⁻¹ ≤
        (2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3 ∧
      A / Real.sqrt k + slopeSize A (A * Real.sqrt k) (k ^ p) (sharpRadius p A k)
        (k ^ (p + 1))⁻¹ ≤ sharpError p A k ∧
      A / Real.sqrt k + flatSize A (k ^ p) (sharpRadius p A k) (k ^ (p + 1))⁻¹ ≤
        sharpError p A k := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt k := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr hk
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrr : r * r = k := by
    rw [hr]
    exact Real.mul_self_sqrt hk0.le
  obtain ⟨w, hw⟩ : ∃ w, w = r⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact inv_pos.mpr hr0
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact inv_le_one_of_one_le₀ hr1
  have hrw : r * w = 1 := by
    rw [hw]
    exact mul_inv_cancel₀ hr0.ne'
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (15 + 8 * (p : ℝ)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hs : sharpRadius p A k = D * A ^ 2 * w := by
    unfold sharpRadius
    rw [← hD, ← hr, hw, div_eq_mul_inv]
  have he : (k ^ (p + 1))⁻¹ * (2 * k ^ p) = 2 * (w * w) := by
    have h1 : k ^ p ≠ 0 := (pow_pos hk0 p).ne'
    have h2 : k⁻¹ = w * w := by rw [← hrr, mul_inv, hw]
    rw [pow_succ, mul_inv, h2]
    field_simp
  have hE : sharpError p A k = (2 * D ^ 2 + 2 * D + 3) * A ^ 5 * w := by
    unfold sharpError
    rw [← hD, ← hr, hw, div_eq_mul_inv]
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have a3 : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
  have a5 : A ≤ A ^ 5 := le_self_pow₀ hA (by norm_num)
  have a35 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA (by norm_num)
  have b3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
  have b5 : 1 ≤ A ^ 5 := one_le_pow₀ hA
  have c5 : D * A ^ 3 ≤ D * A ^ 5 := mul_le_mul_of_nonneg_left a35 hD0
  have d5 : 0 ≤ D ^ 2 * A ^ 5 := by positivity
  have ww' : w * w ≤ w := by
    have h := mul_le_mul_of_nonneg_left hw1 hw0.le
    rwa [mul_one] at h
  have ww : w * w ≤ 1 := ww'.trans hw1
  unfold flatSize slopeSize
  rw [hs, he, hE, ← hr, div_eq_mul_inv A r, ← hw, ← hD]
  refine ⟨?_, ?_, ?_⟩
  · have e : A + (2 * (A * r) * (D * A ^ 2 * w) + 2 * (w * w)) =
        A + 2 * D * A ^ 3 * (r * w) + 2 * (w * w) := by ring
    rw [e, hrw]
    linarith
  · have e : A * w + (2 * A * (D * A ^ 2 * w) + 2 * (A * r) * (D * A ^ 2 * w) ^ 2 + 2 * (w * w)) =
        (A + 2 * (D * A ^ 3) + 2 * (D ^ 2 * A ^ 5) * (r * w)) * w + 2 * (w * w) := by ring
    rw [e, hrw]
    have h : (A + 2 * (D * A ^ 3) + 2 * (D ^ 2 * A ^ 5) * 1 + 2) * w ≤
        (2 * D ^ 2 + 2 * D + 3) * A ^ 5 * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0.le
    linarith
  · have e : A * w + (2 * A * (D * A ^ 2 * w) + 2 * (w * w)) =
        (A + 2 * (D * A ^ 3)) * w + 2 * (w * w) := by ring
    rw [e]
    have h : (A + 2 * (D * A ^ 3) + 2) * w ≤ (2 * D ^ 2 + 2 * D + 3) * A ^ 5 * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0.le
    linarith

/-- **(6) `backConst`.** The constant of the background: a number of the bound `G₀` of the numbers
    of the flow and of the bound `B₀` of the weights alone. -/
def backConst (G₀ B₀ : ℝ) : ℝ :=
  968 * B₀ ^ 4 * (2 * (1 + G₀)) ^ 8 + 14 * B₀ ^ 2 * (2 * (1 + G₀)) ^ 4 +
    108 * (2 * (1 + G₀) + 1 + B₀ * (2 * (1 + G₀)) ^ 2) ^ 3 * (2 * (1 + G₀) + 1)

theorem backConst_nonneg {G₀ B₀ : ℝ} (hG : 0 ≤ G₀) (hB : 0 ≤ B₀) : 0 ≤ backConst G₀ B₀ := by
  unfold backConst
  positivity

/-- The two errors at a size `T`, weights of the sums `B₀` and a background `δ`: a polynomial of
    the background with constants of `G₀` and `B₀` alone, and an error of the motion. -/
theorem errors_le_backConst {G₀ B₀ δ ε T q ρ : ℝ} (hG : 0 ≤ G₀) (hB : 0 ≤ B₀) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hT : T = 2 * (1 + G₀)) (hq : q = B₀ * T ^ 2)
    (hρ : ρ = δ * T + ε) :
    B₀ * (B₀ * (14 * (T ^ 4 * ε))) + 2 * ((ρ + q) ^ 2 - q ^ 2) ≤
        backConst G₀ B₀ * ((δ + ε) * (1 + δ) ^ 3) ∧
      B₀ * (B₀ * (B₀ * (B₀ * (968 * (T ^ 8 * ε))))) + 26 * ((ρ + q) ^ 4 - q ^ 4) ≤
        backConst G₀ B₀ * ((δ + ε) * (1 + δ) ^ 3) := by
  have hT2 : 2 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    positivity
  have hρ1 : ρ ≤ (T + 1) * (δ + ε) := by
    rw [hρ]
    linarith [mul_nonneg hT0 hε]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T + 1 + q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + δ := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hqX : q ≤ Q * d := by
    have h1 := le_mul_of_one_le_right hQ0 hd1
    linarith
  have hX : ρ + q ≤ Q * d := by
    have h1 : Q * d = (T + 1) * δ + q * δ + (T + 1 + q) := by
      rw [hQ, hd]
      ring
    have h2 : 0 ≤ q * δ := mul_nonneg hq0 hδ
    rw [h1, hρ]
    linarith
  have hX1 : 1 ≤ Q * d := one_le_mul_of_one_le_of_one_le hQ1 hd1
  have hX0 : 0 ≤ Q * d := by linarith
  have hx0 : 0 ≤ ρ + q := by linarith
  have hde : 0 ≤ δ + ε := by linarith
  have hC : backConst G₀ B₀ = 968 * B₀ ^ 4 * T ^ 8 + 14 * B₀ ^ 2 * T ^ 4 +
      108 * Q ^ 3 * (T + 1) := by
    unfold backConst
    rw [hQ, hq, ← hT]
  have p4 : (ρ + q) ^ 4 - q ^ 4 ≤ 4 * (Q * d) ^ 3 * ρ := by
    have e : (ρ + q) ^ 4 - q ^ 4 =
        ρ * ((ρ + q) ^ 3 + (ρ + q) ^ 2 * q + (ρ + q) * q ^ 2 + q ^ 3) := by ring
    have t1 : (ρ + q) ^ 3 ≤ (Q * d) ^ 3 := pow_le_pow_left₀ hx0 hX 3
    have t2 : (ρ + q) ^ 2 * q ≤ (Q * d) ^ 3 := by
      have h := mul_le_mul (pow_le_pow_left₀ hx0 hX 2) hqX hq0 (by positivity)
      calc (ρ + q) ^ 2 * q ≤ (Q * d) ^ 2 * (Q * d) := h
        _ = (Q * d) ^ 3 := by ring
    have t3 : (ρ + q) * q ^ 2 ≤ (Q * d) ^ 3 := by
      have h := mul_le_mul hX (pow_le_pow_left₀ hq0 hqX 2) (by positivity) hX0
      calc (ρ + q) * q ^ 2 ≤ Q * d * (Q * d) ^ 2 := h
        _ = (Q * d) ^ 3 := by ring
    have t4 : q ^ 3 ≤ (Q * d) ^ 3 := pow_le_pow_left₀ hq0 hqX 3
    rw [e]
    have h := mul_le_mul_of_nonneg_left (by linarith : (ρ + q) ^ 3 + (ρ + q) ^ 2 * q +
      (ρ + q) * q ^ 2 + q ^ 3 ≤ 4 * (Q * d) ^ 3) hρ0
    linarith
  have p2 : (ρ + q) ^ 2 - q ^ 2 ≤ 2 * (Q * d) ^ 3 * ρ := by
    have e : (ρ + q) ^ 2 - q ^ 2 = ρ * (ρ + q + q) := by ring
    have t : Q * d ≤ (Q * d) ^ 3 := le_self_pow₀ hX1 (by norm_num)
    rw [e]
    have h := mul_le_mul_of_nonneg_left (by linarith : ρ + q + q ≤ 2 * (Q * d) ^ 3) hρ0
    linarith
  have r3 : (Q * d) ^ 3 * ρ ≤ (Q * d) ^ 3 * ((T + 1) * (δ + ε)) :=
    mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have hd3 : 1 ≤ d ^ 3 := one_le_pow₀ hd1
  have hεd : ε ≤ (δ + ε) * d ^ 3 := by
    have h1 := le_mul_of_one_le_right hde hd3
    linarith
  have n5 : 0 ≤ Q ^ 3 * ((T + 1) * ((δ + ε) * d ^ 3)) := by positivity
  have n3 : 968 * B₀ ^ 4 * T ^ 8 * ε ≤ 968 * B₀ ^ 4 * T ^ 8 * ((δ + ε) * d ^ 3) :=
    mul_le_mul_of_nonneg_left hεd (by positivity)
  have n4 : 14 * B₀ ^ 2 * T ^ 4 * ε ≤ 14 * B₀ ^ 2 * T ^ 4 * ((δ + ε) * d ^ 3) :=
    mul_le_mul_of_nonneg_left hεd (by positivity)
  have n1 : 0 ≤ 968 * B₀ ^ 4 * T ^ 8 * ((δ + ε) * d ^ 3) := by positivity
  have n2 : 0 ≤ 14 * B₀ ^ 2 * T ^ 4 * ((δ + ε) * d ^ 3) := by positivity
  have eQ : (Q * d) ^ 3 * ((T + 1) * (δ + ε)) = Q ^ 3 * ((T + 1) * ((δ + ε) * d ^ 3)) := by ring
  have eC : backConst G₀ B₀ * ((δ + ε) * d ^ 3) = 968 * B₀ ^ 4 * T ^ 8 * ((δ + ε) * d ^ 3) +
      14 * B₀ ^ 2 * T ^ 4 * ((δ + ε) * d ^ 3) +
        108 * (Q ^ 3 * ((T + 1) * ((δ + ε) * d ^ 3))) := by
    rw [hC]
    ring
  have e2 : B₀ * (B₀ * (14 * (T ^ 4 * ε))) = 14 * B₀ ^ 2 * T ^ 4 * ε := by ring
  have e4 : B₀ * (B₀ * (B₀ * (B₀ * (968 * (T ^ 8 * ε))))) = 968 * B₀ ^ 4 * T ^ 8 * ε := by ring
  rw [← hd, eC, e2, e4]
  rw [eQ] at r3
  constructor <;> linarith

end Numbers

/-! ## Section 7. The law of the pair and of the four at a large sharpness -/

section Law

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (L : IsCompactConnectedSimpleLieGroup H)

/-- **(7) `SharpPoint`.** A POINT OF A POTENTIAL AT THE SHARPNESS `k`, its numbers at most `A` in
    units of the sharpness: at most `A` links off `S`; a radius `b` with `1 / b ≤ A`; the slope at
    most `A √k`, the second derivative between `k / A` and `A k`, the potential larger by a
    multiple of `A³` at the configurations farther than `b`; currents of the size `A` at the point
    with derivatives at most `A √k`, moves whose force is the current within `A / √k` at the
    point, with a slope at most `A` and second derivatives at most `A √k`; the numbers of the flow
    within `A / √k` at the point, their derivatives at most `A`; every function is at most `k ^ p`
    everywhere. -/
structure SharpPoint {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E]
    [NormedAlgebra ℝ E] {I : Type} (S : Finset J)
    (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) (v : E) (U₀ : J → carrierRange L)
    (f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (g : I → I → ℝ) (A k : ℝ) (p : ℕ) :
    Prop where
  /-- the potential is smooth -/
  pot : ContDiff ℝ ∞ P
  /-- the number of the links off `S` -/
  links : (Sᶜ.card : ℝ) ≤ A
  /-- the point -/
  point : ∃ b h : ℝ, 0 < b ∧ b ≤ 1 ∧ b < expSurjDelta L ∧ 1 / b ≤ A ∧
    (14 + 8 * (p : ℝ)) * A ^ 3 ≤ h ∧
    NearMinimum L S (fun U ↦ P (v, U)) U₀ b (A * Real.sqrt k) (1 / A * k) (A * k) h ∧
    PointMotion L S P v U₀ b f Y g A (A * Real.sqrt k) (A / Real.sqrt k) A (A * Real.sqrt k)
      (A / Real.sqrt k) A (k ^ p)

variable {L} {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
  {I : Type} {S : Finset J} {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} {v : E}
  {U₀ : J → carrierRange L} {f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {g : I → I → ℝ}

/-- **(7) `SharpQuad`.** A function that is linear plus quadratic in the currents at the sharpness
    `k`: weights of the linear part of the sum at most `δ`, the background; weights of the
    quadratic part of the sum at most `B₀`; the rest with a slope at most `A` and second
    derivatives at most `A √k` on the event. -/
structure SharpQuad (S : Finset J) (v : E) (U₀ : J → carrierRange L)
    (f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) (u : Finset I) (β α : I → ℝ)
    (A k δ B₀ : ℝ) (p : ℕ) (G : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) :
    Prop where
  /-- the function near the point -/
  quad : QuadAt S v U₀ f u β α (sharpRadius p A k) A (A * Real.sqrt k) (k ^ p) G
  /-- the background -/
  back : ∑ i ∈ u, |β i| ≤ δ
  /-- the weights of the quadratic part -/
  weight : ∑ i ∈ u, |α i| ≤ B₀

/-- **(7) `sharp_linearMotion`.** AT A LARGE SHARPNESS THE WEIGHT HAS A LINEAR EQUATION OF MOTION
    WITH CURRENTS OF THE SIZE `2 (1 + G₀)`, `G₀` the bound of the numbers of the flow, and the
    error `sharpError p A k`. -/
theorem sharp_linearMotion {A k G₀ : ℝ} {p : ℕ} (HS : SharpPoint L S P v U₀ f Y g A k p)
    (hk : 1 ≤ k) (hA : 1 + Real.log k ≤ A) (hAL : smallBallConst L ≤ A) (hG : 0 ≤ G₀)
    (hGA : G₀ ≤ A) (hg : ∀ i j, |g i j| ≤ G₀) (hsA : sharpRadius p A k * A ≤ 1)
    (hsmall : 400 * (((2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3) ^ 8 * sharpError p A k) ≤ 1) :
    FarWeight L S P v U₀ (sharpRadius p A k) (k ^ (p + 1))⁻¹ 8 ∧
      sharpRadius p A k < expSurjDelta L ∧
      LinearMotion (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
        (fun U ↦ P (v, U)) (fun i U ↦ f i (v, U)) (fun i ↦ rightField (Y i)) g 8 (2 * (1 + G₀))
        (sharpError p A k) := by
  obtain ⟨b, h, hb0, hb1, hbL, hbA, hh, Hmin, Hmot⟩ := HS.point
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hl := Real.log_nonneg hk
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hs0 : 0 ≤ sharpRadius p A k := by
    unfold sharpRadius
    positivity
  have hAb : 1 ≤ A * b := by rwa [div_le_iff₀ hb0] at hbA
  have hsb : sharpRadius p A k ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left hAb hs0
    have h2 := mul_le_mul_of_nonneg_right hsA hb0.le
    calc sharpRadius p A k = sharpRadius p A k * 1 := (mul_one _).symm
      _ ≤ sharpRadius p A k * (A * b) := h1
      _ = sharpRadius p A k * A * b := by ring
      _ ≤ 1 * b := h2
      _ = b := one_mul b
  have he0 : 0 < (k ^ (p + 1))⁻¹ := inv_pos.mpr (pow_pos hk0 _)
  have he1 : (k ^ (p + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
  have hle : Real.log (1 / (k ^ (p + 1))⁻¹) = ((p : ℝ) + 1) * Real.log k := by
    rw [one_div, inv_inv, Real.log_pow]
    push_cast
    rfl
  have hc0 : 0 ≤ smallBallConst L := smallBallConst_nonneg L
  have hb2 : 1 ≤ 1 / b := by
    rw [le_div_iff₀ hb0]
    linarith
  have hb3 : 0 ≤ Real.log (1 / b) := Real.log_nonneg hb2
  have hb4 : Real.log (1 / b) ≤ A := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / b)
    linarith
  have hin : smallBallConst L * (1 + Real.log k + Real.log (1 / b)) + 2 * A + 2 * A ≤
      2 * A ^ 2 + 4 * A := by
    have h1 := mul_le_mul hAL (by linarith : 1 + Real.log k + Real.log (1 / b) ≤ A + A)
      (by linarith) hA0.le
    linarith
  have hin0 : 0 ≤ smallBallConst L * (1 + Real.log k + Real.log (1 / b)) + 2 * A + 2 * A := by
    have h1 := mul_nonneg hc0 (by linarith : 0 ≤ 1 + Real.log k + Real.log (1 / b))
    linarith
  have a2 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
  have a1 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have hW : (Sᶜ.card : ℝ) *
      (smallBallConst L * (1 + Real.log k + Real.log (1 / b)) + 2 * A + 2 * A) +
        ((8 : ℕ) : ℝ) * Real.log (1 / (k ^ (p + 1))⁻¹) ≤ (14 + 8 * (p : ℝ)) * A ^ 3 := by
    have h1 := mul_le_mul HS.links hin hin0 hA0.le
    have h2 : ((p : ℝ) + 1) * Real.log k ≤ ((p : ℝ) + 1) * A ^ 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hle]
    push_cast
    linarith
  have hs2 : 4 / (1 / A * k) * ((14 + 8 * (p : ℝ)) * A ^ 3 + A ^ 2 / (1 / A)) ≤
      sharpRadius p A k ^ 2 := by
    have e1 : 4 / (1 / A * k) * ((14 + 8 * (p : ℝ)) * A ^ 3 + A ^ 2 / (1 / A)) =
        4 * (15 + 8 * (p : ℝ)) * A ^ 4 / k := by
      field_simp
      ring
    have e2 : sharpRadius p A k ^ 2 = 4 * (15 + 8 * (p : ℝ)) ^ 2 * A ^ 4 / k := by
      unfold sharpRadius
      rw [div_pow, Real.sq_sqrt hk0.le]
      ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hk0.le
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith [mul_nonneg hp hp]
  have far : FarWeight L S P v U₀ (sharpRadius p A k) (k ^ (p + 1))⁻¹ 8 :=
    smallWeight_of_sharp L (contDiff_slice HS.pot v) hb0 hb1 hbL hA0.le (by positivity) hA0.le hk
      Hmin he0 he1 8 hW hh hs0 hs2
  obtain ⟨c1, c2, c3⟩ := sharp_changes hA1 hk p
  have hT1 : 1 ≤ (2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3 := by
    have h1 : (1 : ℝ) ≤ 2 * (2 * (15 + 8 * (p : ℝ))) + 3 := by
      have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hA1)
  have hAT : A ≤ (2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3 := by
    refine le_trans (le_trans ?_ (le_refl _)) c1
    have h1 : 0 ≤ flatSize (A * Real.sqrt k) (k ^ p) (sharpRadius p A k) (k ^ (p + 1))⁻¹ := by
      unfold flatSize
      positivity
    linarith
  have crude := linearMotion_of_point HS.pot Hmot hbL (by positivity) hA0.le (by positivity)
    hA0.le hs0 hsb far hT1 c1 c2 c3 fun i j ↦ ((hg i j).trans (hGA.trans hAT)).trans
      (le_self_pow₀ hT1 (by norm_num))
  exact ⟨far, hsb.trans_lt hbL, linearMotion_resize
    (continuous_unitOn S (unitaryHom_matrixHom L).cont) crude hG hg hsmall⟩

variable (L) in
/-- **(7) `exists_sharpness_pair_and_four`.** THE LAW OF THE PAIR AND OF THE FOUR AT A POINT OF A
    LARGE SHARPNESS. For numbers `C`, `a`, `p`, a bound `G₀` of the numbers of the flow, a bound
    `B₀` of the weights and `η > 0` there is a sharpness from which on, at every point whose
    numbers are at most `C (1 + log k) ^ a` in units of the sharpness `k`, for functions that are
    linear plus quadratic in the currents with a background at most `δ ≤ C (1 + log k) ^ a`: the
    covariance of two of them is twice the weighted sum of the squares of the numbers of the flow,
    and the fourth cumulant of four is sixteen times the weighted sum of their three cycles,
    within `backConst G₀ B₀ (δ (1 + δ)³) + η`. The constant of the background holds neither `C`
    nor `a` nor `p`, no box and no number of links. -/
theorem exists_sharpness_pair_and_four {C : ℝ} (hC : 1 ≤ C) (hCL : smallBallConst L ≤ C) {a : ℕ}
    (ha : 1 ≤ a) (p : ℕ) {G₀ B₀ η : ℝ} (hG : 0 ≤ G₀) (hGC : G₀ ≤ C) (hB : 0 ≤ B₀) (hη : 0 < η) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E]
      [NormedAlgebra ℝ E] {I : Type} {S : Finset J}
      {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} {v : E} {U₀ : J → carrierRange L}
      {f : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
      {Y : I → J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {g : I → I → ℝ} {k δ : ℝ},
      k₀ ≤ k → 0 ≤ δ → δ ≤ C * (1 + Real.log k) ^ a →
      SharpPoint L S P v U₀ f Y g (C * (1 + Real.log k) ^ a) k p → (∀ i j, |g i j| ≤ G₀) →
      (∀ {u₁ u₂ : Finset I} {β₁ β₂ α₁ α₂ : I → ℝ}
        {G₁ G₂ : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ},
        SharpQuad S v U₀ f u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        SharpQuad S v U₀ f u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        |paramCov (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
            G₁ G₂ v - ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * g i j ^ 2)| ≤
          backConst G₀ B₀ * (δ * (1 + δ) ^ 3) + η) ∧
      (∀ {u₁ u₂ u₃ u₄ : Finset I} {β₁ β₂ β₃ β₄ α₁ α₂ α₃ α₄ : I → ℝ}
        {G₁ G₂ G₃ G₄ : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ},
        SharpQuad S v U₀ f u₁ β₁ α₁ (C * (1 + Real.log k) ^ a) k δ B₀ p G₁ →
        SharpQuad S v U₀ f u₂ β₂ α₂ (C * (1 + Real.log k) ^ a) k δ B₀ p G₂ →
        SharpQuad S v U₀ f u₃ β₃ α₃ (C * (1 + Real.log k) ^ a) k δ B₀ p G₃ →
        SharpQuad S v U₀ f u₄ β₄ α₄ (C * (1 + Real.log k) ^ a) k δ B₀ p G₄ →
        |paramCumFour (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
            P G₁ G₂ G₃ G₄ v -
            ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * ∑ k ∈ u₃, α₃ k * ∑ l ∈ u₄, α₄ l *
              (16 * threeCycles g i j k l)| ≤
          backConst G₀ B₀ * (δ * (1 + δ) ^ 3) + η) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (15 + 8 * (p : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = 2 * D ^ 2 + 2 * D + 3 := ⟨_, rfl⟩
  have hK := backConst_nonneg hG hB
  have hη' : 0 < min 1 (η / (backConst G₀ B₀ + 1)) := lt_min one_pos (by positivity)
  obtain ⟨k₁, hk₁, h₁⟩ := exists_sharp_pow (D * C ^ 3) (a * 3) one_pos
  obtain ⟨k₂, hk₂, h₂⟩ := exists_sharp_pow (400 * ((2 * D + 3) ^ 8 * D') * C ^ 29) (a * 29) one_pos
  obtain ⟨k₃, hk₃, h₃⟩ := exists_sharp_pow (8 * D' * C ^ 8) (a * 8) hη'
  refine ⟨max k₁ (max k₂ k₃), hk₁.trans (le_max_left _ _), ?_⟩
  intro J _ _ E _ _ I S P v U₀ f Y g k δ hk hδ hδ1 HS hg
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hkk₂ : k₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkk₃ : k₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hk1 : 1 ≤ k := hk₁.trans hkk₁
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hl := Real.log_nonneg hk1
  obtain ⟨A, hAe⟩ : ∃ A, A = C * (1 + Real.log k) ^ a := ⟨_, rfl⟩
  rw [← hAe] at HS hδ1 ⊢
  have hC0 : 0 ≤ C := by linarith
  have hpow : ∀ m : ℕ, A ^ m = C ^ m * (1 + Real.log k) ^ (a * m) := fun m ↦ by
    rw [hAe, mul_pow, ← pow_mul]
  have hx : 1 + Real.log k ≤ (1 + Real.log k) ^ a :=
    le_self_pow₀ (by linarith) (by omega)
  have hAl : 1 + Real.log k ≤ A := by
    rw [hAe]
    have h1 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (1 + Real.log k) ^ a)
    linarith
  have hAC : C ≤ A := by
    rw [hAe]
    exact le_mul_of_one_le_right hC0 (one_le_pow₀ (by linarith))
  have hA1 : 1 ≤ A := hC.trans hAC
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hD'0 : 0 ≤ D' := by
    rw [hD']
    positivity
  have eε : sharpError p A k = D' * A ^ 5 / Real.sqrt k := by
    unfold sharpError
    rw [← hD, ← hD']
  have es : sharpRadius p A k = D * A ^ 2 / Real.sqrt k := by
    unfold sharpRadius
    rw [← hD]
  have s1 : sharpRadius p A k * A ≤ 1 := by
    have e : sharpRadius p A k * A = D * A ^ 3 / Real.sqrt k := by
      rw [es]
      ring
    rw [e, div_le_one hr, hpow 3]
    have h := h₁ k hkk₁
    rw [one_mul] at h
    linarith
  have s2 : 400 * (((2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3) ^ 8 * sharpError p A k) ≤ 1 := by
    have e : 400 * (((2 * (2 * (15 + 8 * (p : ℝ))) + 3) * A ^ 3) ^ 8 * sharpError p A k) =
        400 * ((2 * D + 3) ^ 8 * D') * A ^ 29 / Real.sqrt k := by
      rw [eε, ← hD]
      ring
    rw [e, div_le_one hr, hpow 29]
    have h := h₂ k hkk₂
    rw [one_mul] at h
    linarith
  have hε0 : 0 ≤ sharpError p A k := by
    rw [eε]
    positivity
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hdA : (1 + δ) ^ 3 ≤ 8 * A ^ 3 := by
    have h1 : 1 + δ ≤ 2 * A := by linarith
    refine (pow_le_pow_left₀ (by linarith) h1 3).trans (le_of_eq ?_)
    ring
  have s3 : sharpError p A k * (8 * A ^ 3) ≤ min 1 (η / (backConst G₀ B₀ + 1)) := by
    have e : sharpError p A k * (8 * A ^ 3) = 8 * D' * A ^ 8 / Real.sqrt k := by
      rw [eε]
      ring
    rw [e, div_le_iff₀ hr, hpow 8]
    have h := h₃ k hkk₃
    linarith
  have hε1 : sharpError p A k ≤ 1 := by
    have h1 : 1 ≤ 8 * A ^ 3 := by linarith [one_le_pow₀ hA1 (n := 3)]
    exact (le_mul_of_one_le_right hε0 h1).trans (s3.trans (min_le_left _ _))
  have hεη : backConst G₀ B₀ * (sharpError p A k * (1 + δ) ^ 3) ≤ η := by
    have h1 := (mul_le_mul_of_nonneg_left hdA hε0).trans (s3.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ sharpError p A k * (1 + δ) ^ 3 := by positivity
    linarith
  obtain ⟨far, hsL, HL⟩ := sharp_linearMotion HS hk1 hAl (hCL.trans hAC) hG (hGC.trans hAC) hg s1 s2
  have hs0 : 0 ≤ sharpRadius p A k := by
    rw [es]
    positivity
  have hτ : 0 ≤ A * Real.sqrt k := mul_nonneg hA0 hr.le
  have far4 := farWeight_mono far (by norm_num : 4 ≤ 8)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := by
    obtain ⟨b, h, -, -, -, -, -, -, Hmot⟩ := HS.point
    exact Hmot.smooth
  have hsl : slopeSize A (A * Real.sqrt k) (k ^ p) (sharpRadius p A k) (k ^ (p + 1))⁻¹ ≤
      sharpError p A k := by
    have h1 := (sharp_changes hA1 hk1 p).2.1
    have h2 : 0 ≤ A / Real.sqrt k := div_nonneg hA0 hr.le
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (1 + G₀) := ⟨_, rfl⟩
  rw [← hT] at HL
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  obtain ⟨E₂, E₄⟩ := errors_le_backConst hG hB hδ hε0 hε1 hT rfl rfl
  have hr' : ∀ {β : I → ℝ} {u : Finset I}, ∑ i ∈ u, |β i| ≤ δ → (∑ i ∈ u, |β i|) * T +
      slopeSize A (A * Real.sqrt k) (k ^ p) (sharpRadius p A k) (k ^ (p + 1))⁻¹ ≤
        δ * T + sharpError p A k := fun h ↦
    add_le_add (mul_le_mul_of_nonneg_right h hT0) hsl
  have hq' : ∀ {α : I → ℝ} {u : Finset I}, ∑ i ∈ u, |α i| ≤ B₀ →
      (∑ i ∈ u, |α i|) * T ^ 2 ≤ B₀ * T ^ 2 := fun h ↦
    mul_le_mul_of_nonneg_right h (sq_nonneg T)
  have hsum : ∀ (α : I → ℝ) (u : Finset I), 0 ≤ ∑ i ∈ u, |α i| := fun α u ↦
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have fin : backConst G₀ B₀ * ((δ + sharpError p A k) * (1 + δ) ^ 3) ≤
      backConst G₀ B₀ * (δ * (1 + δ) ^ 3) + η := by
    have e : backConst G₀ B₀ * ((δ + sharpError p A k) * (1 + δ) ^ 3) =
        backConst G₀ B₀ * (δ * (1 + δ) ^ 3) +
          backConst G₀ B₀ * (sharpError p A k * (1 + δ) ^ 3) := by ring
    rw [e]
    linarith
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ β₁ β₂ α₁ α₂ G₁ G₂ H₁ H₂
    refine (abs_stepCov_sub_squares_le HS.pot HL hf H₁.quad H₂.quad hsL hA0 hτ hs0 far4
      (hr' H₁.back) (hr' H₂.back) (hq' H₁.weight) (hq' H₂.weight)).trans ?_
    refine le_trans (add_le_add ?_ le_rfl) (E₂.trans fin)
    have p0 : 0 ≤ 14 * (T ^ 4 * sharpError p A k) := by positivity
    exact mul_le_mul H₁.weight (mul_le_mul_of_nonneg_right H₂.weight p0)
      (mul_nonneg (hsum α₂ u₂) p0) hB
  · intro u₁ u₂ u₃ u₄ β₁ β₂ β₃ β₄ α₁ α₂ α₃ α₄ G₁ G₂ G₃ G₄ H₁ H₂ H₃ H₄
    refine (abs_stepCumFour_sub_cycles_le HS.pot HL hf H₁.quad H₂.quad H₃.quad H₄.quad hsL hA0 hτ
      hs0 far4 (hr' H₁.back) (hr' H₂.back) (hr' H₃.back) (hr' H₄.back) (hq' H₁.weight)
      (hq' H₂.weight) (hq' H₃.weight) (hq' H₄.weight)).trans ?_
    refine le_trans (add_le_add ?_ le_rfl) (E₄.trans fin)
    have p0 : 0 ≤ 968 * (T ^ 8 * sharpError p A k) := by positivity
    have p1 := mul_nonneg (hsum α₄ u₄) p0
    have p2 := mul_nonneg (hsum α₃ u₃) p1
    exact mul_le_mul H₁.weight (mul_le_mul H₂.weight (mul_le_mul H₃.weight
      (mul_le_mul_of_nonneg_right H₄.weight p0) p1 hB) p2 hB)
      (mul_nonneg (hsum α₂ u₂) p2) hB

end Law

end

end Aperanton.PairAndFourthCumulantOfFunctionsAtANearlyCriticalPointOfTheirPotential4D
