/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
import Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
/-!
# The potential of one block step is smooth in the exponential charts

Namespace `Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D`.

## What it binds

`chartE x` is the element of SU(2) with the coordinates `x` in the exponential chart round the unit,
`quat` the unit quaternion of an element, `negLogJac` minus the logarithm of the density of Haar
measure in the chart. `SmoothIn g` says of a family of elements with a parameter that its quaternion
has all continuous derivatives. `stepPot L κ m a b V` is the potential of one block step of the side
`L` over the held coarse field `V`, with the logarithms of the normalisers of the frames and of the
laws of the coarse links, and `chartPoint P z` the configuration with the coordinates `z` round `P`.

## What it proves

1. `contDiff_quat_chartE`: THE EXPONENTIAL CHART IS SMOOTH as a map into the quaternions.
   `contDiffAt_negLogJac`: the density of Haar measure is smooth in the ball of the radius `1 / 10`.
2. `smoothIn_mul`, `smoothIn_inv`, `smoothIn_axisHol`, `smoothIn_framedLine`, `smoothIn_plaquette`:
   words of smooth families are smooth.
3. `contDiff_integral_defects`: the integral of the weight of a sum of squares of distances from the
   unit is a smooth function of the parameter, over any compact space of the other variables.
4. `contDiff_log_siteNorm`, `contDiff_log_linkLaw`: THE LOGARITHMS OF THE NORMALISERS ARE SMOOTH.
5. `contDiff_stepPot`, `contDiffAt_chartPot`: THE POTENTIAL OF ONE BLOCK STEP IS SMOOTH IN THE
   CHARTS, on the whole space of the coordinates, and with the densities of Haar measure where the
   coordinates of the cells lie in the ball of the radius `1 / 10`.

## The proof

The quaternion of a matrix of SU(2) is a linear map of the matrix, and the matrix exponential is
analytic. An integral with a parameter over a compact space is smooth when the integrand is smooth
in the parameter and in a continuous map of the variable jointly; a sum of squares of distances is
such a function of the parameter and of the quaternions of the variable. The integrals are positive,
so their logarithms are smooth.

## The row

The bounds of the second differences of the potential are made for triples of group elements. To
read them as bounds of second derivatives the potential has to have two continuous derivatives, and
this module supplies them for all terms, the integrals included.

## The constants at the values the hypotheses force

None is hidden: no estimate is made. The radius `1 / 10` is that of the ball on which the density of
the chart is known to be positive.

## The controls

A constant family: its word is constant. The forged claim asks the density of Haar measure to be
smooth in the ball of the radius `5`: at the elements opposite to the unit the density is zero and
its logarithm has no limit.

## The field it works towards

The gap and the fall of the Hessian of the potential of one block step, which the exchange of
outsides at every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`smooth_exp_ring`; `quatLin`; `quat_eq_quatLin`; `starLin`; `finite_quaternion`;
`contDiff_quat_chartE`; `contDiffAt_negLogJac`; `SmoothIn`; `smoothIn_const`; `smoothIn_mul`;
`contDiff_star_quat`; `smoothIn_inv`; `contDiff_sq_dev`; `smoothIn_framedLink`; `smoothIn_axisHol`;
`smoothIn_framedLine`; `smoothIn_plaquette`; `contDiff_integral_defects`; `contDiff_log_siteNorm`;
`contDiff_log_linkLaw`; `smoothIn_cell`; `contDiff_plaqTerm`; `contDiff_siteTerm`;
`contDiff_linkTerm`; `contDiff_ownTerm`; `contDiff_stepPot`; `contDiffAt_chartPot`.

## The domain of the statements

SU(2) with its exponential chart; every torus and every side of the blocks; every coarse field and
every real sharpness; the densities of Haar measure in the ball of the radius `1 / 10`.
-/

set_option autoImplicit false

namespace Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D



noncomputable section

open MeasureTheory
open scoped Quaternion ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat chi_entry coord_entry)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw coarseOf cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.SimpleLieMatrixReduction4D (lieTangent frobNorm)
open Aperanton.LieExpHaarJacobian4D (lieDimSubgroup chartToLie frobNorm_chartToLie jacEucl
  haarExpJacobian_pos)
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac contDiff_jacEucl)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (contDiff_integral_param)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D (weight_pos)
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
  (framesAt)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D (stepPart)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D (stepPot
  chartPoint)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The exponential chart in quaternions is smooth -/

section Chart

theorem smooth_exp_ring {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ContDiff ℝ ∞ (NormedSpace.exp : A → A) := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : A → A) Set.univ :=
    fun x _ ↦ NormedSpace.exp_analytic x
  exact h.contDiff

/-- The quaternion that the first column of a two by two matrix gives. -/
def quatLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℍ where
  toFun M := ⟨(M 0 0).re, -(M 1 0).im, (M 1 0).re, -(M 0 0).im⟩
  map_add' A B := by
    apply Quaternion.ext
    · exact Complex.add_re _ _
    · change -(A 1 0 + B 1 0).im = -(A 1 0).im + -(B 1 0).im
      rw [Complex.add_im, neg_add]
    · exact Complex.add_re _ _
    · change -(A 0 0 + B 0 0).im = -(A 0 0).im + -(B 0 0).im
      rw [Complex.add_im, neg_add]
  map_smul' t A := by
    apply Quaternion.ext
    · exact Complex.smul_re t (A 0 0)
    · change -(t • A 1 0).im = t • -(A 1 0).im
      rw [Complex.smul_im, smul_neg]
    · exact Complex.smul_re t (A 1 0)
    · change -(t • A 0 0).im = t • -(A 0 0).im
      rw [Complex.smul_im, smul_neg]

theorem quat_eq_quatLin (g : SU2Group) : quat g = quatLin (mat g) := by
  obtain ⟨h0, h1, h2⟩ := coord_entry g
  have h3 := chi_entry g
  apply Quaternion.ext
  · change χ g / 2 = (g.1.1 0 0).re
    rw [h3]
    ring
  · change -(_ / 2) = -(g.1.1 1 0).im
    rw [h0]
    ring
  · change -(_ / 2) = (g.1.1 1 0).re
    rw [h1]
    ring
  · change -(_ / 2) = -(g.1.1 0 0).im
    rw [h2]
    ring

/-- The conjugate of a quaternion as a linear map. -/
def starLin : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' t q := Quaternion.star_smul t q

theorem finite_quaternion : FiniteDimensional ℝ ℍ := inferInstanceAs (Module.Finite ℝ ℍ[ℝ,-1,0,-1])

attribute [local instance] finite_quaternion

open scoped Matrix.Norms.Frobenius in
/-- **THE EXPONENTIAL CHART IS SMOOTH** as a map into the quaternions. -/
theorem contDiff_quat_chartE : ContDiff ℝ ∞ fun x : Tangent2 ↦ quat (chartE x) := by
  have h1 : (fun x : Tangent2 ↦ quat (chartE x)) = fun x ↦
      quatLin (NormedSpace.exp (chartToLie su2Subgroup isClosed_su2Subgroup x).1) :=
    funext fun x ↦ quat_eq_quatLin (chartE x)
  have h2 : ContDiff ℝ ∞ fun x : Tangent2 ↦
      (chartToLie su2Subgroup isClosed_su2Subgroup x).1 :=
    ((lieTangent su2Subgroup isClosed_su2Subgroup).subtypeL.comp
      (chartToLie su2Subgroup isClosed_su2Subgroup :
        Tangent2 →L[ℝ] lieTangent su2Subgroup isClosed_su2Subgroup)).contDiff
  have h3 : ContDiff ℝ ∞ fun x : Tangent2 ↦
      NormedSpace.exp (chartToLie su2Subgroup isClosed_su2Subgroup x).1 := smooth_exp_ring.comp h2
  rw [h1]
  exact (LinearMap.toContinuousLinearMap quatLin).contDiff.comp h3

/-- The density of Haar measure in the chart is smooth in the ball of the radius `1 / 10`. -/
theorem contDiffAt_negLogJac {x : Tangent2} (hx : ‖x‖ ≤ 1 / 10) :
    ContDiffAt ℝ ∞ (negLogJac su2Subgroup isClosed_su2Subgroup) x := by
  have h1 : frobNorm (chartToLie su2Subgroup isClosed_su2Subgroup x).1 ≤ 1 / 10 := by
    rw [frobNorm_chartToLie]
    exact hx
  have h2 : 0 < jacEucl su2Subgroup isClosed_su2Subgroup x := haarExpJacobian_pos h1
  exact ((contDiff_jacEucl su2Subgroup isClosed_su2Subgroup).contDiffAt.log (ne_of_gt h2)).neg

end Chart

/-! ## 2. Words of elements that depend smoothly on a parameter -/

section Words

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → SU2Group}

/-- A family of elements of SU(2) that depends smoothly on a parameter: its quaternion does. -/
def SmoothIn (g : E → SU2Group) : Prop := ContDiff ℝ ∞ fun z ↦ quat (g z)

theorem smoothIn_const (c : SU2Group) : SmoothIn fun _ : E ↦ c := contDiff_const

theorem smoothIn_mul (hg : SmoothIn g) (hh : SmoothIn h) : SmoothIn fun z ↦ g z * h z := by
  have h1 : (fun z ↦ quat (g z * h z)) = fun z ↦ quat (g z) * quat (h z) :=
    funext fun z ↦ quat_mul _ _
  unfold SmoothIn
  rw [h1]
  exact ContDiff.mul hg hh

theorem contDiff_star_quat {f : E → ℍ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z ↦ star (f z) :=
  (LinearMap.toContinuousLinearMap starLin).contDiff.comp hf

theorem smoothIn_inv (hg : SmoothIn g) : SmoothIn fun z ↦ (g z)⁻¹ := by
  have h1 : (fun z ↦ quat (g z)⁻¹) = fun z ↦ star (quat (g z)) :=
    funext fun z ↦ quat_inv_star _
  unfold SmoothIn
  rw [h1]
  exact contDiff_star_quat hg

/-- The square of the distance from the unit is smooth. -/
theorem contDiff_sq_dev (hg : SmoothIn g) : ContDiff ℝ ∞ fun z ↦ ‖quat (g z) - 1‖ ^ 2 :=
  ContDiff.norm_sq ℝ (ContDiff.sub hg contDiff_const)

variable {Nf Nc : Fin 4 → ℕ} {U : E → Link4D Nf → SU2Group}
  {r : E → Site4D Nc × Site4D Nf → SU2Group}

theorem smoothIn_framedLink {q : E → Site4D Nf → SU2Group} {e : Link4D Nf}
    (h1 : SmoothIn fun z ↦ U z e) (h2 : ∀ x, SmoothIn fun z ↦ q z x) :
    SmoothIn fun z ↦ framedLink (U z) (q z) e :=
  smoothIn_mul (smoothIn_mul (smoothIn_inv (h2 _)) h1) (h2 _)

theorem smoothIn_axisHol (hU : ∀ e, SmoothIn fun z ↦ U z e) (x : Site4D Nf) (ν : Fin 4) (n : ℕ) :
    SmoothIn fun z ↦ axisHol (U z) x ν n := by
  induction n with
  | zero =>
    simp only [axisHol_zero]
    exact smoothIn_const 1
  | succ n ih =>
    simp only [axisHol_succ]
    exact smoothIn_mul ih (hU _)

theorem smoothIn_framedLine (hU : ∀ e, SmoothIn fun z ↦ U z e) (hr : ∀ p, SmoothIn fun z ↦ r z p)
    (L : ℕ) (ℓ : Link4D Nc) (x : Site4D Nf) :
    SmoothIn fun z ↦ framedLine L (U z) (r z) ℓ x :=
  smoothIn_mul (smoothIn_mul (smoothIn_inv (hr _)) (smoothIn_axisHol hU x ℓ.2 L)) (hr _)

theorem smoothIn_plaquette (hU : ∀ e, SmoothIn fun z ↦ U z e) (p : Plaquette4D Nf) :
    SmoothIn fun z ↦ plaquetteHolonomy4D (U z) p :=
  smoothIn_mul (smoothIn_mul (smoothIn_mul (hU _) (hU _)) (smoothIn_inv (hU _)))
    (smoothIn_inv (hU _))

end Words

/-! ## 3. The two normalisers are smooth -/

section Normalisers

attribute [local instance] finite_quaternion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The integral of the weight of a sum of squares of distances from the unit is a smooth function
of a parameter, if the quaternions of the members are smooth functions of the parameter and of the
place, read through a continuous map of the places into a space of finite dimension. -/
theorem contDiff_integral_defects {ι Ω : Type*} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {κ : Ω → F}
    (hκ : Continuous κ) (A : Finset ι) (w : ι → ℝ) {g : E → ι → Ω → SU2Group}
    (Q : ι → E × F → ℍ) (hQ : ∀ a, ContDiff ℝ ∞ (Q a))
    (h : ∀ z a o, quat (g z a o) = Q a (z, κ o)) :
    ContDiff ℝ ∞ fun z ↦ ∫ o, Real.exp (-defects A w (g z) o) ∂μ := by
  have h1 : (fun z ↦ ∫ o, Real.exp (-defects A w (g z) o) ∂μ) = fun z ↦
      ∫ o, (fun p : E × F ↦ Real.exp (-∑ a ∈ A, w a * ‖Q a p - 1‖ ^ 2)) (z, κ o) ∂μ := by
    funext z
    refine integral_congr_ae (Filter.Eventually.of_forall fun o ↦ ?_)
    change Real.exp (-∑ a ∈ A, w a * ‖quat (g z a o) - 1‖ ^ 2) =
      Real.exp (-∑ a ∈ A, w a * ‖Q a (z, κ o) - 1‖ ^ 2)
    simp only [h]
  rw [h1]
  refine contDiff_integral_param μ hκ
    (G := fun p : E × F ↦ Real.exp (-∑ a ∈ A, w a * ‖Q a p - 1‖ ^ 2)) ?_
  have h2 : ContDiff ℝ ∞ fun p : E × F ↦ ∑ a ∈ A, w a * ‖Q a p - 1‖ ^ 2 :=
    ContDiff.sum fun a _ ↦ contDiff_const.mul (ContDiff.norm_sq ℝ ((hQ a).sub contDiff_const))
  exact Real.contDiff_exp.comp h2.neg

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {U : E → Link4D Nf → SU2Group}
  {r : E → Site4D Nc × Site4D Nf → SU2Group}

/-- **THE LOGARITHM OF THE NORMALISER OF THE FRAMES IS SMOOTH.** -/
theorem contDiff_log_siteNorm (hU : ∀ e, SmoothIn fun z ↦ U z e) (m : ℝ)
    (D : Finset (Link4D Nf)) : ContDiff ℝ ∞ fun z ↦ Real.log (siteNorm χ m D (U z)) := by
  simp only [siteNorm_eq]
  have hκ : Continuous fun (q : Site4D Nf → SU2Group) (x : Site4D Nf) ↦ quat (q x) :=
    continuous_pi fun x ↦ continuous_quat.comp (continuous_apply x)
  refine ContDiff.log ?_ fun z ↦ (weight_pos (ν := siteHaar Nf)
    (continuous_defects fun e ↦ continuous_framedLink_right (U z) e)).ne'
  refine contDiff_integral_defects (siteHaar Nf) hκ D (fun _ ↦ m)
    (g := fun z e (q : Site4D Nf → SU2Group) ↦ framedLink (U z) q e)
    (fun e p ↦ star (p.2 e.1) * quat (U p.1 e) * p.2 (shiftSite4D e.1 e.2)) (fun e ↦ ?_)
    fun z e q ↦ ?_
  · have h1 : ∀ x : Site4D Nf, ContDiff ℝ ∞ fun p : E × (Site4D Nf → ℍ) ↦ p.2 x := fun x ↦
      (contDiff_apply ℝ (fun _ : Site4D Nf ↦ ℍ) x).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : E × (Site4D Nf → ℍ) ↦ quat (U p.1 e) :=
      ContDiff.comp (hU e) contDiff_fst
    exact ((contDiff_star_quat (h1 e.1)).mul h2).mul (h1 _)
  · unfold framedLink
    rw [quat_mul, quat_mul, quat_inv_star]

/-- **THE LOGARITHM OF THE LAW OF A COARSE LINK IS SMOOTH.** -/
theorem contDiff_log_linkLaw (hU : ∀ e, SmoothIn fun z ↦ U z e)
    (hr : ∀ p, SmoothIn fun z ↦ r z p) (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (ℓ : Link4D Nc) (V : SU2Group) :
    ContDiff ℝ ∞ fun z ↦ -Real.log (linkLaw χ a L w (U z) (r z) ℓ V) := by
  simp only [neg_log_linkLaw]
  refine ContDiff.add ?_ ?_
  · unfold valueEnergy defects
    exact ContDiff.sum fun x _ ↦ contDiff_const.mul
      (contDiff_sq_dev (smoothIn_mul (smoothIn_const _) (smoothIn_framedLine hU hr L ℓ x)))
  · refine ContDiff.log ?_ fun z ↦ (weight_pos (ν := probHaar SU2Group)
      (continuous_valueEnergy a L w (U z) (r z) ℓ)).ne'
    unfold valueEnergy
    refine contDiff_integral_defects (probHaar SU2Group) continuous_quat (starts w ℓ)
      (fun x ↦ a * w ℓ x) (g := fun z x u ↦ u⁻¹ * framedLine L (U z) (r z) ℓ x)
      (fun x p ↦ star p.2 * quat (framedLine L (U p.1) (r p.1) ℓ x)) (fun x ↦ ?_)
      fun z x u ↦ ?_
    · have h2 : ContDiff ℝ ∞ fun p : E × ℍ ↦ quat (framedLine L (U p.1) (r p.1) ℓ x) :=
        ContDiff.comp (smoothIn_framedLine hU hr L ℓ x) contDiff_fst
      exact (contDiff_star_quat contDiff_snd).mul h2
    · rw [quat_mul, quat_inv_star]

end Normalisers

/-! ## 4. The potential of a block step is smooth in the charts -/

section Potential

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

theorem smoothIn_cell (P : StepCell Nf Nc → SU2Group) (i : StepCell Nf Nc) :
    SmoothIn fun z : StepCell Nf Nc → Tangent2 ↦ chartPoint P z i := by
  have h : ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦ quat (chartE (z i)) :=
    contDiff_quat_chartE.comp (contDiff_apply ℝ (fun _ : StepCell Nf Nc ↦ Tangent2) i)
  exact smoothIn_mul h (smoothIn_const _)

variable (L : ℕ) (κ m a b : ℝ) (V : Link4D Nc → SU2Group) (P : StepCell Nf Nc → SU2Group)

/-- The term of one plaquette. -/
theorem contDiff_plaqTerm (p : Plaquette4D Nf) :
    ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦
      κ * ‖quat (plaquetteHolonomy4D (fieldOf (chartPoint P z)) p) - 1‖ ^ 2 :=
  contDiff_const.mul (contDiff_sq_dev (smoothIn_plaquette (fun e ↦ smoothIn_cell P (Sum.inl e)) p))

/-- The term of one coarse site. -/
theorem contDiff_siteTerm (y : Site4D Nc) :
    ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦
      m * siteEnergy χ (cubeLinks L y) (fieldOf (chartPoint P z))
        (framesAt (framesOf (chartPoint P z)) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (fieldOf (chartPoint P z))) := by
  refine ContDiff.add ?_ (contDiff_log_siteNorm (fun e ↦ smoothIn_cell P (Sum.inl e)) m _)
  simp only [siteEnergy_eq_sum]
  exact contDiff_const.mul (ContDiff.sum fun e _ ↦ contDiff_sq_dev
    (smoothIn_framedLink (smoothIn_cell P (Sum.inl e)) fun x ↦ smoothIn_cell P (Sum.inr (y, x))))

/-- The term of one coarse link. -/
theorem contDiff_linkTerm (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦
      -Real.log (linkLaw χ a L (blockWeight L) (fieldOf (chartPoint P z))
        (framesOf (chartPoint P z)) ℓ (V ℓ)) :=
  contDiff_log_linkLaw (fun e ↦ smoothIn_cell P (Sum.inl e)) (fun p ↦ smoothIn_cell P (Sum.inr p))
    a L _ ℓ (V ℓ)

/-- The term of one frame that is held. -/
theorem contDiff_ownTerm (x : Site4D Nf) :
    ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦
      b * ‖quat (framesOf (chartPoint P z) (coarseOf L x, x)) - 1‖ ^ 2 :=
  contDiff_const.mul (contDiff_sq_dev (smoothIn_cell P (Sum.inr (coarseOf L x, x))))

/-- **THE POTENTIAL OF ONE BLOCK STEP IS SMOOTH IN THE CHARTS**, on the whole space of the
coordinates. -/
theorem contDiff_stepPot : ContDiff ℝ ∞ fun z : StepCell Nf Nc → Tangent2 ↦
    stepPot L κ m a b V (chartPoint P z) := by
  unfold stepPot stepPart
  simp only [Finset.mul_sum]
  exact (ContDiff.sum fun p _ ↦ contDiff_plaqTerm κ P p).add
    (((ContDiff.sum fun y _ ↦ contDiff_siteTerm L m P y).add
      (ContDiff.sum fun ℓ _ ↦ contDiff_linkTerm L a V P ℓ)).add
        (ContDiff.sum fun x _ ↦ contDiff_ownTerm L b P x))

/-- The same with the densities of Haar measure of any set of cells whose coordinates lie in the
ball of the radius `1 / 10`. -/
theorem contDiffAt_chartPot (A : Finset (StepCell Nf Nc)) {z : StepCell Nf Nc → Tangent2}
    (hz : ∀ i ∈ A, ‖z i‖ ≤ 1 / 10) : ContDiffAt ℝ ∞ (fun z : StepCell Nf Nc → Tangent2 ↦
      stepPot L κ m a b V (chartPoint P z) +
        ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i)) z :=
  (contDiff_stepPot L κ m a b V P).contDiffAt.add (ContDiffAt.sum fun i hi ↦
    ContDiffAt.comp (g := negLogJac su2Subgroup isClosed_su2Subgroup)
      (f := fun z : StepCell Nf Nc → Tangent2 ↦ z i) z (contDiffAt_negLogJac (hz i hi))
      (contDiff_apply ℝ (fun _ : StepCell Nf Nc ↦ Tangent2) i).contDiffAt)

end Potential

end

end Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D
